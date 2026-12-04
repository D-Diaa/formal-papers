module

public import PaperLib.Combinatorics.Domination.RegularSet
public import PaperLib.GroupTheory.Coset.Transversal
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Cayley Regular Sets, Cayley Perfect Codes, and Right Transversals

Reusable theory of `(a, b)`-regular sets and perfect codes on right-action Cayley graphs
`SimpleGraph.rightCayley S`, together with subgroup symmetry under left/right Cayley inversion,
right transversals on subsets `Subgroup.IsRightTransversalOn`, construction of inverse-closed
subsets of prescribed cardinality in finite subgroups, transversal criteria for `(a, b)`-regularity
and perfect codes of subgroups, and non-abelian non-normal witnesses on $S_3$.

## Main declarations

- **Cayley regular sets and perfect codes**: `Group.IsCayleyRegularSet`,
  `Group.isCayleyRegularSet_def`, `Group.isCayleyRegularSet_iff`, `Group.IsCayleyPerfectCode`,
  `Group.isCayleyPerfectCode_def`, `Group.isCayleyPerfectCode_iff`,
  `Group.isCayleyRegularSet_zero_one_iff_isCayleyPerfectCode`,
  `Group.IsCayleyPerfectCode.isCayleyRegularSet`, `Group.IsCayleyRegularSet.isCayleyPerfectCode`,
  `Group.not_isCayleyPerfectCode_empty`, `Subgroup.isRegularSet_rightCayley_iff_mulCayley`,
  `Subgroup.isPerfectCode_rightCayley_iff_mulCayley`.
- **Right transversals on subsets**: `Subgroup.IsRightTransversalOn`,
  `Subgroup.isRightTransversalOn_def`, `Subgroup.isRightTransversalOn_iff`,
  `Subgroup.IsRightTransversalOn.subset`,
  `Subgroup.IsRightTransversalOn.existsUnique_mem_rightCoset`,
  `Subgroup.isRightTransversalOn_univ_iff_isComplement`, `Subgroup.IsRightTransversalOn.empty`,
  `Subgroup.IsRightTransversalOn.inv_eq_self_of_mem_rightCoset`,
  `Subgroup.IsRightTransversalOn.inv_closed_of_mem_rightCoset`,
  `Subgroup.IsRightTransversalOn.biUnion_of_pairwiseDisjoint`,
  `Subgroup.IsRightTransversalOn.iUnion_of_pairwiseDisjoint`.
- **Inverse-closed subsets of finite subgroups**: `Subgroup.exists_inv_closed_subset_sdiff_one`,
  `Subgroup.exists_inv_closed_subset_sdiff_one_encard`.
- **Cayley regular-set and perfect-code transversal criteria**:
  `Subgroup.isRegularSet_rightCayley_of_isRightTransversalOn`,
  `Subgroup.isCayleyRegularSet_of_isRightTransversalOn`,
  `Subgroup.isCayleyPerfectCode_iff_exists_inv_closed_isComplement`.
- **Witnesses**: `Subgroup.zpowers_swap_zero_one_ne_bot`,
  `Subgroup.zpowers_swap_zero_one_not_normal`, `Subgroup.isCayleyPerfectCode_zpowers_swap_zero_one`,
  `Subgroup.isCayleyRegularSet_zpowers_swap_zero_one`,
  `Subgroup.perm_fin_three_cayley_regularSet_witness`,
  `Subgroup.not_isCayleyPerfectCode_zpowers_two_zmod_four`.
-/

@[expose] public section

open scoped Pointwise

namespace Group

/-! ### 1. Cayley Regular Sets and Cayley Perfect Codes -/

section CayleyRegularSet

/-- A subset `C ⊆ G` is a **Cayley `(a, b)`-regular set** of a group `G` if there exists an
inverse-closed subset `S ⊆ G \ {1}` such that `C` is `(a, b)`-regular in the right-action
Cayley graph `SimpleGraph.rightCayley S`. -/
def IsCayleyRegularSet (G : Type*) [Group G] (a b : ℕ) (C : Set G) : Prop :=
  ∃ S : Set G, S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).IsRegularSet a b C

/-- Definitional unfolding of `Group.IsCayleyRegularSet`. -/
theorem isCayleyRegularSet_def (G : Type*) [Group G] (a b : ℕ) (C : Set G) :
    IsCayleyRegularSet G a b C =
      (∃ S : Set G, S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).IsRegularSet a b C) :=
  rfl

/-- Logical characterization of `Group.IsCayleyRegularSet`. -/
@[simp, grind =]
theorem isCayleyRegularSet_iff {G : Type*} [Group G] {a b : ℕ} {C : Set G} :
    IsCayleyRegularSet G a b C ↔
      ∃ S : Set G, S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).IsRegularSet a b C :=
  Iff.rfl

/-- A subset `C ⊆ G` is a **Cayley perfect code** of a group `G` if there exists an inverse-closed
subset `S ⊆ G \ {1}` such that `C` is a perfect code in the right-action Cayley graph
`SimpleGraph.rightCayley S`. -/
def IsCayleyPerfectCode (G : Type*) [Group G] (C : Set G) : Prop :=
  ∃ S : Set G, S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).IsPerfectCode C

/-- Definitional unfolding of `Group.IsCayleyPerfectCode`. -/
theorem isCayleyPerfectCode_def (G : Type*) [Group G] (C : Set G) :
    IsCayleyPerfectCode G C =
      (∃ S : Set G, S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).IsPerfectCode C) :=
  rfl

/-- Logical characterization of `Group.IsCayleyPerfectCode`. -/
@[simp, grind =]
theorem isCayleyPerfectCode_iff {G : Type*} [Group G] {C : Set G} :
    IsCayleyPerfectCode G C ↔
      ∃ S : Set G, S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).IsPerfectCode C :=
  Iff.rfl

section CayleyBasic

variable {G : Type*} [Group G]

/-- A subset `C ⊆ G` is a `(0, 1)`-regular set of `G` if and only if `C` is a Cayley perfect code
of `G`. -/
theorem isCayleyRegularSet_zero_one_iff_isCayleyPerfectCode {C : Set G} :
    IsCayleyRegularSet G 0 1 C ↔ IsCayleyPerfectCode G C := by
  simp only [isCayleyRegularSet_iff, isCayleyPerfectCode_iff,
    SimpleGraph.isRegularSet_zero_one_iff_isPerfectCode]

/-- Every Cayley perfect code of `G` is a Cayley `(0, 1)`-regular set of `G`. -/
theorem IsCayleyPerfectCode.isCayleyRegularSet {C : Set G} (h : IsCayleyPerfectCode G C) :
    IsCayleyRegularSet G 0 1 C :=
  isCayleyRegularSet_zero_one_iff_isCayleyPerfectCode.mpr h

/-- Every Cayley `(0, 1)`-regular set of `G` is a Cayley perfect code of `G`. -/
theorem IsCayleyRegularSet.isCayleyPerfectCode {C : Set G} (h : IsCayleyRegularSet G 0 1 C) :
    IsCayleyPerfectCode G C :=
  isCayleyRegularSet_zero_one_iff_isCayleyPerfectCode.mp h

/-- On a nonempty group `G`, the empty set is never a Cayley perfect code. -/
theorem not_isCayleyPerfectCode_empty [Nonempty G] : ¬ IsCayleyPerfectCode G ∅ := by
  rintro ⟨S, -, -, hPerf⟩
  exact not_isEmpty_iff.mpr ‹Nonempty G› (SimpleGraph.isPerfectCode_empty_iff.mp hPerf)

end CayleyBasic

end CayleyRegularSet

end Group

namespace Subgroup

/-! ### 2. Left/Right Cayley Equivalence and Right Transversals on Subsets -/

section SubgroupCayleyIso

variable {G : Type*} [Group G]

private theorem rightCayleyInvIso_image_coe (H : Subgroup G) (S : Set G) :
    SimpleGraph.rightCayleyInvIso S '' (H : Set G) = (H : Set G) := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x⁻¹, H.inv_mem hx, inv_inv x⟩⟩
  rintro ⟨h, hh, rfl⟩
  exact H.inv_mem hh

/-- A subgroup `H ≤ G` is `(a, b)`-regular in the right-action Cayley graph
`SimpleGraph.rightCayley S` if and only if it is `(a, b)`-regular in Mathlib's left-invariant
`SimpleGraph.mulCayley S`. -/
theorem isRegularSet_rightCayley_iff_mulCayley (H : Subgroup G) {S : Set G} {a b : ℕ} :
    (SimpleGraph.rightCayley S).IsRegularSet a b (H : Set G) ↔
      (SimpleGraph.mulCayley S).IsRegularSet a b (H : Set G) := by
  rw [← (SimpleGraph.rightCayleyInvIso S).isRegularSet_image_iff,
    rightCayleyInvIso_image_coe]

/-- A subgroup `H ≤ G` is a perfect code in `SimpleGraph.rightCayley S` if and only if it is a
perfect code in `SimpleGraph.mulCayley S`. -/
theorem isPerfectCode_rightCayley_iff_mulCayley (H : Subgroup G) {S : Set G} :
    (SimpleGraph.rightCayley S).IsPerfectCode (H : Set G) ↔
      (SimpleGraph.mulCayley S).IsPerfectCode (H : Set G) := by
  rw [← (SimpleGraph.rightCayleyInvIso S).isPerfectCode_image_iff,
    rightCayleyInvIso_image_coe]

end SubgroupCayleyIso

private lemma mem_iff_inv_mem_of_inv_eq {G : Type*} [Group G] {T : Set G} (hinv : T⁻¹ = T)
    {x : G} : x⁻¹ ∈ T ↔ x ∈ T :=
  ⟨fun h ↦ hinv ▸ Set.mem_inv.mpr h, fun h ↦ Set.mem_inv.mp (hinv.symm ▸ h)⟩

section RightTransversalOn

variable {G : Type*} [Group G]

/-- A subset `T ⊆ G` is a **right transversal of `H` in `X`** if `T ⊆ X` and every `x ∈ X` has
a unique representative `t ∈ T` lying in the right coset `H x = MulOpposite.op x • (H : Set G)`. -/
def IsRightTransversalOn (H : Subgroup G) (X T : Set G) : Prop :=
  T ⊆ X ∧ ∀ x ∈ X, ∃! t ∈ T, t ∈ MulOpposite.op x • (H : Set G)

/-- Definitional unfolding of `Subgroup.IsRightTransversalOn`. -/
theorem isRightTransversalOn_def (H : Subgroup G) (X T : Set G) :
    H.IsRightTransversalOn X T =
      (T ⊆ X ∧ ∀ x ∈ X, ∃! t ∈ T, t ∈ MulOpposite.op x • (H : Set G)) :=
  rfl

/-- Logical characterization of `Subgroup.IsRightTransversalOn`. -/
@[simp, grind =]
theorem isRightTransversalOn_iff {H : Subgroup G} {X T : Set G} :
    H.IsRightTransversalOn X T ↔
      T ⊆ X ∧ ∀ x ∈ X, ∃! t ∈ T, t ∈ MulOpposite.op x • (H : Set G) :=
  Iff.rfl

/-- A right transversal of `H` in `X` is a subset of `X`. -/
theorem IsRightTransversalOn.subset {H : Subgroup G} {X T : Set G}
    (h : H.IsRightTransversalOn X T) : T ⊆ X :=
  h.1

/-- Every `x ∈ X` has a unique representative `t ∈ T` in the right coset `H x`. -/
theorem IsRightTransversalOn.existsUnique_mem_rightCoset {H : Subgroup G} {X T : Set G}
    (h : H.IsRightTransversalOn X T) {x : G} (hx : x ∈ X) :
    ∃! t ∈ T, t ∈ MulOpposite.op x • (H : Set G) :=
  h.2 x hx

/-- A subset `T ⊆ G` is a right transversal of `H` in `Set.univ` if and only if `H` and `T` are
complements (`Subgroup.IsComplement (H : Set G) T`). -/
theorem isRightTransversalOn_univ_iff_isComplement {H : Subgroup G} {T : Set G} :
    H.IsRightTransversalOn Set.univ T ↔ IsComplement (H : Set G) T := by
  rw [isRightTransversalOn_iff, isComplement_iff_existsUnique_mul_inv_mem]
  refine ⟨fun ⟨_, h⟩ g ↦ ?_, fun h ↦ ⟨Set.subset_univ T, fun x _ ↦ ?_⟩⟩
  · obtain ⟨t, ⟨htT, htcos⟩, htuniq⟩ := h g (Set.mem_univ g)
    have hgt : g * t⁻¹ ∈ (H : Set G) := by
      have ht' : t * g⁻¹ ∈ H := (mem_rightCoset_iff g).mp htcos
      simpa using H.inv_mem ht'
    refine ⟨⟨t, htT⟩, hgt, fun t' ht' ↦ Subtype.ext (htuniq t'.1 ⟨t'.2, ?_⟩)⟩
    rw [mem_rightCoset_iff]
    simpa using H.inv_mem ht'
  · obtain ⟨⟨t, htT⟩, hxt, htuniq⟩ := h x
    refine ⟨t, ⟨htT, (mem_rightCoset_iff x).mpr (by simpa using H.inv_mem hxt)⟩, ?_⟩
    rintro t' ⟨ht'T, ht'cos⟩
    have hx' : x * t'⁻¹ ∈ (H : Set G) := by
      simpa using H.inv_mem ((mem_rightCoset_iff x).mp ht'cos)
    exact congrArg Subtype.val (htuniq ⟨t', ht'T⟩ hx')

/-- The empty set `∅` is a right transversal of `H` in `∅`. -/
theorem IsRightTransversalOn.empty (H : Subgroup G) : H.IsRightTransversalOn ∅ ∅ :=
  ⟨Set.Subset.rfl, fun _ hx ↦ False.elim hx⟩

/-- If `T` is an inverse-closed right transversal of `H` on a set `X` containing `1`, then the
representative `t ∈ T` of the principal coset `H` is self-inverse (`t⁻¹ = t`). -/
theorem IsRightTransversalOn.inv_eq_self_of_mem_rightCoset {H : Subgroup G} {X T : Set G}
    (hT : H.IsRightTransversalOn X T) (hinv : T⁻¹ = T) (h1 : (1 : G) ∈ X) {t : G}
    (ht : t ∈ T) (htH : t ∈ MulOpposite.op (1 : G) • (H : Set G)) : t⁻¹ = t := by
  obtain ⟨_, -, huniq⟩ := hT.existsUnique_mem_rightCoset h1
  have htinvT : t⁻¹ ∈ T := hinv ▸ Set.inv_mem_inv.mpr ht
  have htinvH : t⁻¹ ∈ MulOpposite.op (1 : G) • (H : Set G) := by
    rw [mem_rightCoset_iff, inv_one, mul_one] at htH ⊢
    exact H.inv_mem htH
  exact (huniq t⁻¹ ⟨htinvT, htinvH⟩).trans (huniq t ⟨ht, htH⟩).symm

/-- Replacing the representative `t ∈ T ∩ H` of an inverse-closed right transversal `T` on
`X ∋ 1` by `1` yields an inverse-closed set `insert 1 (T \ {t})`. -/
theorem IsRightTransversalOn.inv_closed_of_mem_rightCoset {H : Subgroup G} {X T : Set G}
    (hT : H.IsRightTransversalOn X T) (hinv : T⁻¹ = T) (h1 : (1 : G) ∈ X) {t : G}
    (ht : t ∈ T) (htH : t ∈ MulOpposite.op (1 : G) • (H : Set G)) :
    (insert (1 : G) (T \ {t}))⁻¹ = insert (1 : G) (T \ {t}) := by
  have hteq : t⁻¹ = t := hT.inv_eq_self_of_mem_rightCoset hinv h1 ht htH
  ext x
  simp only [Set.mem_inv, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, inv_eq_one]
  refine or_congr_right (and_congr (mem_iff_inv_mem_of_inv_eq hinv) ?_)
  exact not_congr ⟨fun h ↦ by simpa [hteq] using congrArg Inv.inv h, fun h ↦ by simp [h, hteq]⟩

/-- If `(U i)_{i ∈ s}` is a pairwise disjoint family of right-coset-saturated sets covering `X` and
`T i` is a right transversal of `H` in `U i` for each `i ∈ s`, then `⋃ i ∈ s, T i` is a right
transversal of `H` in `X`. -/
theorem IsRightTransversalOn.biUnion_of_pairwiseDisjoint {ι : Type*} {H : Subgroup G}
    {s : Set ι} {X : Set G} {U T : ι → Set G} (hdisj : s.PairwiseDisjoint U)
    (hsat : ∀ i ∈ s, ∀ x ∈ U i, MulOpposite.op x • (H : Set G) ⊆ U i)
    (hT : ∀ i ∈ s, H.IsRightTransversalOn (U i) (T i)) (hcov : (⋃ i ∈ s, U i) = X) :
    H.IsRightTransversalOn X (⋃ i ∈ s, T i) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [← hcov]
    exact Set.iUnion₂_subset fun i hi ↦ (hT i hi).subset.trans (Set.subset_biUnion_of_mem hi)
  · have hxU : x ∈ ⋃ i ∈ s, U i := hcov.symm ▸ hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hxU
    obtain ⟨t, ⟨htTi, htcos⟩, htuniq⟩ := (hT i hi).existsUnique_mem_rightCoset hxi
    refine ⟨t, ⟨Set.mem_biUnion hi htTi, htcos⟩, ?_⟩
    rintro t' ⟨ht'T, ht'cos⟩
    obtain ⟨j, hj, ht'Tj⟩ := Set.mem_iUnion₂.mp ht'T
    have ht'Ui : t' ∈ U i := hsat i hi x hxi ht'cos
    have ht'Uj : t' ∈ U j := (hT j hj).subset ht'Tj
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hi hj hne) ht'Ui ht'Uj
    exact htuniq t' ⟨hij ▸ ht'Tj, ht'cos⟩

/-- Indexed `Set.iUnion` form of `Subgroup.IsRightTransversalOn.biUnion_of_pairwiseDisjoint`. -/
theorem IsRightTransversalOn.iUnion_of_pairwiseDisjoint {ι : Type*} {H : Subgroup G}
    {X : Set G} {U T : ι → Set G} (hdisj : Pairwise (Function.onFun Disjoint U))
    (hsat : ∀ i, ∀ x ∈ U i, MulOpposite.op x • (H : Set G) ⊆ U i)
    (hT : ∀ i, H.IsRightTransversalOn (U i) (T i)) (hcov : (⋃ i, U i) = X) :
    H.IsRightTransversalOn X (⋃ i, T i) := by
  have hres := IsRightTransversalOn.biUnion_of_pairwiseDisjoint (s := Set.univ)
    (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hsat i) (fun i _ ↦ hT i) (by simpa using hcov)
  simpa using hres

end RightTransversalOn

/-! ### 3. Inverse-Closed Subsets of Finite Subgroups -/

section InvClosedSubsets

private lemma exists_inv_eq_self_of_odd_card {G : Type*} [Group G] (A : Finset G) :
    (∀ x ∈ A, x⁻¹ ∈ A) → Odd A.card → ∃ x ∈ A, x⁻¹ = x := by
  classical
  refine Nat.strongRecOn (motive := fun n ↦ ∀ A : Finset G, A.card = n →
      (∀ x ∈ A, x⁻¹ ∈ A) → Odd A.card → ∃ x ∈ A, x⁻¹ = x) A.card ?_ A rfl
  intro n ih A hcard hinv hodd
  have hne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd)
  obtain ⟨z, hz⟩ := hne
  by_cases hzinv : z⁻¹ = z
  · exact ⟨z, hz, hzinv⟩
  · let A' : Finset G := (A.erase z).erase z⁻¹
    have hzinvA' : z⁻¹ ∈ A.erase z := Finset.mem_erase.mpr ⟨hzinv, hinv z hz⟩
    have hcard' : A'.card = A.card - 2 := by
      rw [Finset.card_erase_of_mem hzinvA', Finset.card_erase_of_mem hz, Nat.sub_sub]
    have hlt : A'.card < n := by
      have hpos : 0 < (A.erase z).card := Finset.card_pos.mpr ⟨z⁻¹, hzinvA'⟩
      have hpos2 : 2 ≤ A.card := by
        rw [Finset.card_erase_of_mem hz] at hpos
        omega
      omega
    have hinv' : ∀ y ∈ A', y⁻¹ ∈ A' := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_erase.mp hy2 with ⟨hyz, hyA⟩
      refine Finset.mem_erase.mpr ⟨fun h ↦ hyz (by simpa using congrArg Inv.inv h),
        Finset.mem_erase.mpr ⟨fun h ↦ hy1 (by simpa using congrArg Inv.inv h), hinv y hyA⟩⟩
    have hodd' : Odd A'.card := by
      rcases hodd with ⟨k, hk⟩
      rw [hcard', hk]
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hkzero : k = 0 := by omega
        have h1 : A.card = 1 := by omega
        have hsub : z⁻¹ = z := Finset.card_le_one.mp h1.le z⁻¹ (hinv z hz) z hz
        exact hzinv hsub
      exact ⟨k - 1, by omega⟩
    obtain ⟨y, hyA', hyinv⟩ := ih A'.card hlt A' rfl hinv' hodd'
    exact ⟨y, Finset.erase_subset _ _ (Finset.erase_subset _ _ hyA'), hyinv⟩

private lemma exists_inv_closed_finset_of_even_card {G : Type*} [Group G] (m : ℕ) :
    ∀ R : Finset G, (∀ x ∈ R, x⁻¹ ∈ R) → Even R.card → 2 * m ≤ R.card →
      ∃ T : Finset G, T ⊆ R ∧ (∀ x ∈ T, x⁻¹ ∈ T) ∧ T.card = 2 * m := by
  classical
  induction m with
  | zero =>
    intro R _ _ _
    exact ⟨∅, Finset.empty_subset R, fun _ hx ↦ (Finset.notMem_empty _ hx).elim, rfl⟩
  | succ m ih =>
    intro R hinv heven hm
    have hpos : 0 < R.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hex_pair : ∃ y ∈ R.erase x, (x⁻¹ = y ∧ y⁻¹ = x) ∨ (x⁻¹ = x ∧ y⁻¹ = y) := by
      by_cases hxinv : x⁻¹ = x
      · let R₁ : Finset G := R.erase x
        have hinv₁ : ∀ z ∈ R₁, z⁻¹ ∈ R₁ := by
          intro z hz
          rcases Finset.mem_erase.mp hz with ⟨hzx, hzR⟩
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ hzx (by simpa [hxinv] using congrArg Inv.inv h), hinv z hzR⟩
        have hcard₁ : R₁.card = R.card - 1 := Finset.card_erase_of_mem hx
        have hodd₁ : Odd R₁.card := by
          rcases heven with ⟨k, hk⟩
          have hk1 : 1 ≤ k := by omega
          exact ⟨k - 1, by omega⟩
        obtain ⟨y, hyR₁, hyinv⟩ := exists_inv_eq_self_of_odd_card R₁ hinv₁ hodd₁
        exact ⟨y, hyR₁, Or.inr ⟨hxinv, hyinv⟩⟩
      · exact ⟨x⁻¹, Finset.mem_erase.mpr ⟨hxinv, hinv x hx⟩, Or.inl ⟨rfl, inv_inv x⟩⟩
    obtain ⟨y, hyR₁, hyinv⟩ := hex_pair
    have hyx : y ≠ x := (Finset.mem_erase.mp hyR₁).1
    have hyR : y ∈ R := (Finset.mem_erase.mp hyR₁).2
    let R' : Finset G := (R.erase x).erase y
    have hinv' : ∀ z ∈ R', z⁻¹ ∈ R' := by
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzy, hz₁⟩
      rcases Finset.mem_erase.mp hz₁ with ⟨hzx, hzR⟩
      have hz'y : z⁻¹ ≠ y := fun heq ↦ by
        rcases hyinv with ⟨hxy, hyx'⟩ | ⟨hxx, hyy⟩
        · exact hzx (by simpa [hyx'] using congrArg Inv.inv heq)
        · exact hzy (by simpa [hyy] using congrArg Inv.inv heq)
      have hz'x : z⁻¹ ≠ x := fun heq ↦ by
        rcases hyinv with ⟨hxy, hyx'⟩ | ⟨hxx, hyy⟩
        · exact hzy (by simpa [hxy] using congrArg Inv.inv heq)
        · exact hzx (by simpa [hxx] using congrArg Inv.inv heq)
      exact Finset.mem_erase.mpr ⟨hz'y, Finset.mem_erase.mpr ⟨hz'x, hinv z hzR⟩⟩
    have hcard' : R'.card = R.card - 2 := by
      rw [Finset.card_erase_of_mem hyR₁, Finset.card_erase_of_mem hx, Nat.sub_sub]
    have heven' : Even R'.card := by
      rcases heven with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      exact ⟨k - 1, by omega⟩
    have hm' : 2 * m ≤ R'.card := by omega
    obtain ⟨T', hT'sub, hT'inv, hT'card⟩ := ih R' hinv' heven' hm'
    refine ⟨insert x (insert y T'), ?_, ?_, ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr
        ⟨hyR, hT'sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz₁
      · rcases hyinv with ⟨hxy, _⟩ | ⟨hxx, _⟩
        · exact Finset.mem_insert_of_mem (hxy ▸ Finset.mem_insert_self y T')
        · exact Finset.mem_insert.mpr (Or.inl hxx)
      · rcases Finset.mem_insert.mp hz₁ with rfl | hzT'
        · rcases hyinv with ⟨_, hyx'⟩ | ⟨_, hyy⟩
          · exact Finset.mem_insert.mpr (Or.inl hyx')
          · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hyy))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hT'inv z hzT'))
    · have hyT' : y ∉ T' := fun hy ↦ Finset.notMem_erase y _ (hT'sub hy)
      have hxT' : x ∉ T' := fun hx' ↦
        Finset.notMem_erase x R (Finset.erase_subset _ _ (hT'sub hx'))
      have hxins : x ∉ insert y T' := fun h ↦ by
        rcases Finset.mem_insert.mp h with hxy | hxT
        · exact hyx hxy.symm
        · exact hxT' hxT
      rw [Finset.card_insert_of_notMem hxins, Finset.card_insert_of_notMem hyT', hT'card]
      omega

private lemma set_of_inv_closed_finset {G : Type*} [Group G] {T_target : Set G}
    {S₀ T : Finset G} (hS₀ : (S₀ : Set G) ⊆ T_target) (hTsub : T ⊆ S₀)
    (hTinv : ∀ x ∈ T, x⁻¹ ∈ T) {a : ℕ} (hTcard : T.card = a) :
    ∃ U : Set G, U ⊆ T_target ∧ U⁻¹ = U ∧ U.ncard = a := by
  refine ⟨(T : Set G), (Finset.coe_subset.mpr hTsub).trans hS₀, Set.ext fun x ↦ ?_, ?_⟩
  · simp only [Set.mem_inv, Finset.mem_coe]
    exact ⟨fun hx ↦ by simpa using hTinv x⁻¹ hx, fun hx ↦ hTinv x hx⟩
  · rw [Set.ncard_coe_finset, hTcard]

/-- Every finite subgroup `H ≤ G` admits an inverse-closed subset `T ⊆ H \ {1}` of cardinality
`a` whenever `a ≤ |H| - 1` and `gcd 2 (|H| - 1) ∣ a`. -/
theorem exists_inv_closed_subset_sdiff_one {G : Type*} [Group G] (H : Subgroup G) [Finite H]
    {a : ℕ} (ha : a ≤ Nat.card H - 1) (hgcd : Nat.gcd 2 (Nat.card H - 1) ∣ a) :
    ∃ T : Set G, T ⊆ (H : Set G) \ {1} ∧ T⁻¹ = T ∧ T.ncard = a := by
  classical
  have hHfin : (H : Set G).Finite := Set.toFinite (H : Set G)
  let Hfin : Finset G := hHfin.toFinset
  have h1H : (1 : G) ∈ Hfin := hHfin.mem_toFinset.mpr H.one_mem
  have hHcard : Hfin.card = Nat.card H := by
    rw [← Set.ncard_coe_finset, hHfin.coe_toFinset, ← Nat.card_coe_set_eq (H : Set G)]
    rfl
  let S₀ : Finset G := Hfin.erase 1
  have hS₀card : S₀.card = Nat.card H - 1 := by
    rw [Finset.card_erase_of_mem h1H, hHcard]
  have hS₀sub : (S₀ : Set G) ⊆ (H : Set G) \ {1} := by
    intro x hx
    rcases Finset.mem_coe.mp hx |> Finset.mem_erase.mp with ⟨hx1, hxH⟩
    exact ⟨hHfin.mem_toFinset.mp hxH, hx1⟩
  have hS₀inv : ∀ x ∈ S₀, x⁻¹ ∈ S₀ := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hx1, hxH⟩
    exact Finset.mem_erase.mpr
      ⟨inv_ne_one.mpr hx1, hHfin.mem_toFinset.mpr (H.inv_mem (hHfin.mem_toFinset.mp hxH))⟩
  have hHpos : 0 < Nat.card H := Nat.card_pos
  rcases Nat.even_or_odd (Nat.card H) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hS₀odd : Odd S₀.card := ⟨k - 1, by omega⟩
    obtain ⟨u, huS₀, huinv⟩ := exists_inv_eq_self_of_odd_card S₀ hS₀inv hS₀odd
    let S₁ : Finset G := S₀.erase u
    have hS₁inv : ∀ x ∈ S₁, x⁻¹ ∈ S₁ := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxu, hxS₀⟩
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hxu (by simpa [huinv] using congrArg Inv.inv h), hS₀inv x hxS₀⟩
    have hS₁card : S₁.card = S₀.card - 1 := Finset.card_erase_of_mem huS₀
    have hS₁even : Even S₁.card := ⟨k - 1, by omega⟩
    rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm_le : 2 * m ≤ S₁.card := by omega
      obtain ⟨T, hTsub, hTinv, hTcard⟩ :=
        exists_inv_closed_finset_of_even_card m S₁ hS₁inv hS₁even hm_le
      exact set_of_inv_closed_finset hS₀sub (hTsub.trans (Finset.erase_subset _ _)) hTinv
        (by omega)
    · have hm_le : 2 * m ≤ S₁.card := by omega
      obtain ⟨T', hT'sub, hT'inv, hT'card⟩ :=
        exists_inv_closed_finset_of_even_card m S₁ hS₁inv hS₁even hm_le
      have huT' : u ∉ T' := fun hu ↦ Finset.notMem_erase u S₀ (hT'sub hu)
      refine set_of_inv_closed_finset hS₀sub
        (Finset.insert_subset_iff.mpr ⟨huS₀, hT'sub.trans (Finset.erase_subset _ _)⟩) ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT'
        · exact Finset.mem_insert.mpr (Or.inl huinv)
        · exact Finset.mem_insert_of_mem (hT'inv x hxT')
      · rw [Finset.card_insert_of_notMem huT', hT'card]
  · have hS₀even : Even S₀.card := ⟨k, by omega⟩
    have hdvd : 2 ∣ Nat.card H - 1 := even_iff_two_dvd.mp (hS₀card ▸ hS₀even)
    have hgcd2 : Nat.gcd 2 (Nat.card H - 1) = 2 := Nat.gcd_eq_left hdvd
    rw [hgcd2] at hgcd
    obtain ⟨m, rfl⟩ := hgcd
    obtain ⟨T, hTsub, hTinv, hTcard⟩ :=
      exists_inv_closed_finset_of_even_card m S₀ hS₀inv hS₀even (hS₀card ▸ ha)
    exact set_of_inv_closed_finset hS₀sub hTsub hTinv hTcard

/-- Extended-cardinality (`Set.encard`) form of `Subgroup.exists_inv_closed_subset_sdiff_one`. -/
theorem exists_inv_closed_subset_sdiff_one_encard {G : Type*} [Group G] (H : Subgroup G)
    [Finite H] {a : ℕ} (ha : a ≤ Nat.card H - 1) (hgcd : Nat.gcd 2 (Nat.card H - 1) ∣ a) :
    ∃ T : Set G, T ⊆ (H : Set G) \ {1} ∧ T⁻¹ = T ∧ T.encard = a := by
  obtain ⟨T, hTsub, hTinv, hTcard⟩ := exists_inv_closed_subset_sdiff_one H ha hgcd
  have hTfin : T.Finite := (Set.toFinite (H : Set G)).subset (hTsub.trans Set.sdiff_subset)
  exact ⟨T, hTsub, hTinv, by rw [← hTfin.cast_ncard_eq, hTcard]⟩

end InvClosedSubsets

/-! ### 4. Cayley Regular-Set and Perfect-Code Transversal Criteria -/

section TransversalCriterion

variable {G : Type*} [Group G]

/-- Transversal criterion for `(a, b)`-regularity of a subgroup `H ≤ G`: if `Ta ⊆ H \ {1}` is
inverse-closed of extended cardinality `a`, and `Tb ⊆ Hᶜ` is an inverse-closed union of `b`
pairwise disjoint right transversals of `H` in `Hᶜ`, then `H` is `(a, b)`-regular in
`SimpleGraph.rightCayley (Ta ∪ Tb)`. -/
theorem isRegularSet_rightCayley_of_isRightTransversalOn {H : Subgroup G} {a b : ℕ}
    {Ta Tb : Set G} (hTa_sub : Ta ⊆ (H : Set G) \ {1}) (hTa_inv : Ta⁻¹ = Ta)
    (hTa_card : Ta.encard = a) (hTb_sub : Tb ⊆ (H : Set G)ᶜ) (hTb_inv : Tb⁻¹ = Tb)
    {T : Fin b → Set G} (hT_disj : Pairwise (Function.onFun Disjoint T))
    (hT_trans : ∀ i : Fin b, H.IsRightTransversalOn (H : Set G)ᶜ (T i))
    (hTb_eq : Tb = ⋃ i : Fin b, T i) :
    (SimpleGraph.rightCayley (Ta ∪ Tb)).IsRegularSet a b (H : Set G) := by
  let S : Set G := Ta ∪ Tb
  have hSinv : S⁻¹ = S := by
    ext x
    simp only [S, Set.mem_inv, Set.mem_union]
    exact or_congr (mem_iff_inv_mem_of_inv_eq hTa_inv) (mem_iff_inv_mem_of_inv_eq hTb_inv)
  rw [SimpleGraph.isRegularSet_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have himg : (SimpleGraph.rightCayley S).neighborSet x ∩ (H : Set G) = (· * x) '' Ta := by
      ext y
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
        SimpleGraph.rightCayley_adj_of_symm hSinv, SetLike.mem_coe, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨_, hyx⟩, hy⟩
        refine ⟨y * x⁻¹, ?_, inv_mul_cancel_right y x⟩
        rcases hyx with hyxTa | hyxTb
        · exact hyxTa
        · exact False.elim (hTb_sub hyxTb (H.mul_mem hy (H.inv_mem hx)))
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨hsH, hs1⟩ := hTa_sub hs
        refine ⟨⟨fun h ↦ hs1 (mul_eq_right.mp h.symm), Or.inl ?_⟩, H.mul_mem hsH hx⟩
        simpa using hs
    rw [himg, (mul_left_injective x).encard_image, hTa_card]
  · have himg : (· * x⁻¹) '' ((SimpleGraph.rightCayley S).neighborSet x ∩ (H : Set G)) =
        Tb ∩ MulOpposite.op x⁻¹ • (H : Set G) := by
      ext t
      simp only [Set.mem_image, Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
        SimpleGraph.rightCayley_adj_of_symm hSinv, SetLike.mem_coe, mem_rightCoset_iff, inv_inv]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, ⟨⟨_, hyxS⟩, hyH⟩, rfl⟩
        refine ⟨?_, by simpa [mul_assoc] using hyH⟩
        rcases hyxS with hyxTa | hyxTb
        · have hxH : x ∈ H := by
            have h1 : (y * x⁻¹)⁻¹ * y ∈ H := H.mul_mem (H.inv_mem (hTa_sub hyxTa).1) hyH
            simpa [mul_assoc] using h1
          exact False.elim (hx hxH)
        · exact hyxTb
      · rintro ⟨htTb, htxH⟩
        refine ⟨t * x, ⟨⟨fun h ↦ hx (h ▸ htxH), Or.inr ?_⟩, htxH⟩, mul_inv_cancel_right t x⟩
        simpa using htTb
    have hcard_eq : ((SimpleGraph.rightCayley S).neighborSet x ∩ (H : Set G)).encard =
        (Tb ∩ MulOpposite.op x⁻¹ • (H : Set G)).encard := by
      rw [← himg, (mul_left_injective x⁻¹).encard_image]
    rw [hcard_eq, hTb_eq, Set.iUnion_inter]
    have hxinv : x⁻¹ ∈ (H : Set G)ᶜ := fun h ↦ hx (by simpa using H.inv_mem h)
    have hpiece : ∀ i : Fin b, (T i ∩ MulOpposite.op x⁻¹ • (H : Set G)).encard = 1 := fun i ↦ by
      obtain ⟨t, ⟨htTi, htcos⟩, htuniq⟩ := (hT_trans i).existsUnique_mem_rightCoset hxinv
      rw [Set.encard_eq_one]
      refine ⟨t, Set.ext fun z ↦ ⟨fun ⟨hzTi, hzcos⟩ ↦ htuniq z ⟨hzTi, hzcos⟩, ?_⟩⟩
      rintro rfl
      exact ⟨htTi, htcos⟩
    have hdisj' : Pairwise (Function.onFun Disjoint
        fun i : Fin b ↦ T i ∩ MulOpposite.op x⁻¹ • (H : Set G)) := by
      intro i j hij
      exact (hT_disj hij).mono Set.inter_subset_left Set.inter_subset_left
    rw [Set.encard_iUnion_of_finite hdisj']
    simp only [hpiece, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]

/-- Cayley regular-set form of `Subgroup.isRegularSet_rightCayley_of_isRightTransversalOn`. -/
theorem isCayleyRegularSet_of_isRightTransversalOn {H : Subgroup G} {a b : ℕ} {Ta Tb : Set G}
    (hTa_sub : Ta ⊆ (H : Set G) \ {1}) (hTa_inv : Ta⁻¹ = Ta) (hTa_card : Ta.encard = a)
    (hTb_sub : Tb ⊆ (H : Set G)ᶜ) (hTb_inv : Tb⁻¹ = Tb) {T : Fin b → Set G}
    (hT_disj : Pairwise (Function.onFun Disjoint T))
    (hT_trans : ∀ i : Fin b, H.IsRightTransversalOn (H : Set G)ᶜ (T i))
    (hTb_eq : Tb = ⋃ i : Fin b, T i) :
    Group.IsCayleyRegularSet G a b (H : Set G) := by
  have hSinv : (Ta ∪ Tb)⁻¹ = Ta ∪ Tb := by
    ext x
    simp only [Set.mem_inv, Set.mem_union]
    exact or_congr (mem_iff_inv_mem_of_inv_eq hTa_inv) (mem_iff_inv_mem_of_inv_eq hTb_inv)
  refine ⟨Ta ∪ Tb, hSinv, ?_,
    isRegularSet_rightCayley_of_isRightTransversalOn hTa_sub hTa_inv hTa_card hTb_sub hTb_inv
      hT_disj hT_trans hTb_eq⟩
  rintro (h1 | h1)
  · exact (hTa_sub h1).2 rfl
  · exact hTb_sub h1 H.one_mem

/-- A subgroup `H ≤ G` is a Cayley perfect code of `G` if and only if `H` admits an
inverse-closed right transversal `T` in `G` (`T⁻¹ = T` and
`Subgroup.IsComplement (H : Set G) T`). -/
theorem isCayleyPerfectCode_iff_exists_inv_closed_isComplement (H : Subgroup G) :
    Group.IsCayleyPerfectCode G (H : Set G) ↔
      ∃ T : Set G, T⁻¹ = T ∧ IsComplement (H : Set G) T := by
  constructor
  · rintro ⟨S, hSinv, h1notMem, hPerf⟩
    have hSneH : ∀ s ∈ S, s ∉ H := fun s hs hsH ↦ by
      have hs1 : s ≠ 1 := fun h ↦ h1notMem (h ▸ hs)
      have hadj : (SimpleGraph.rightCayley S).Adj 1 s :=
        (SimpleGraph.rightCayley_adj_of_symm hSinv).mpr ⟨hs1.symm, by simpa using hs⟩
      exact hPerf.isIndepSet H.one_mem hsH hs1.symm hadj
    refine ⟨insert (1 : G) S, ?_,
      isRightTransversalOn_univ_iff_isComplement.mp ⟨Set.subset_univ _, ?_⟩⟩
    · ext x
      simp only [Set.mem_inv, Set.mem_insert_iff, inv_eq_one]
      exact or_congr_right (mem_iff_inv_mem_of_inv_eq hSinv)
    · intro x _
      by_cases hxH : x ∈ H
      · refine ⟨1, ⟨Set.mem_insert 1 S, (mem_rightCoset_iff x).mpr (by simpa using H.inv_mem hxH)⟩,
          ?_⟩
        rintro t ⟨htins, htcos⟩
        rcases Set.mem_insert_iff.mp htins with rfl | htS
        · rfl
        · have htx : t * x⁻¹ ∈ H := (mem_rightCoset_iff x).mp htcos
          have htH : t ∈ H := by simpa [mul_assoc] using H.mul_mem htx hxH
          exact False.elim (hSneH t htS htH)
      · have hxinvH : x⁻¹ ∉ (H : Set G) := fun h ↦ hxH (by simpa using H.inv_mem h)
        obtain ⟨h, ⟨hhH, hadj⟩, hhuniq⟩ := hPerf.existsUnique_adj hxinvH
        have hhxS : h * x ∈ S := by
          simpa using ((SimpleGraph.rightCayley_adj_of_symm hSinv).mp hadj).2
        refine ⟨h * x, ⟨Set.mem_insert_of_mem 1 hhxS,
          (mem_rightCoset_iff x).mpr (by simpa using hhH)⟩, ?_⟩
        rintro t ⟨htins, htcos⟩
        rcases Set.mem_insert_iff.mp htins with rfl | htS
        · rw [mem_rightCoset_iff, one_mul] at htcos
          exact False.elim (hxinvH htcos)
        · have htxH : t * x⁻¹ ∈ H := (mem_rightCoset_iff x).mp htcos
          have hne : x⁻¹ ≠ t * x⁻¹ := fun h ↦ hxinvH (h ▸ htxH)
          have hadj' : (SimpleGraph.rightCayley S).Adj x⁻¹ (t * x⁻¹) :=
            (SimpleGraph.rightCayley_adj_of_symm hSinv).mpr
              ⟨hne, by simpa [mul_assoc] using htS⟩
          have heq := hhuniq (t * x⁻¹) ⟨htxH, hadj'⟩
          calc
            t = (t * x⁻¹) * x := (inv_mul_cancel_right t x).symm
            _ = h * x := by rw [heq]
  · rintro ⟨T, hTinv, hTcomp⟩
    have hRT : H.IsRightTransversalOn Set.univ T :=
      isRightTransversalOn_univ_iff_isComplement.mpr hTcomp
    obtain ⟨t₀, ⟨ht₀T, ht₀cos⟩, ht₀uniq⟩ := hRT.existsUnique_mem_rightCoset (Set.mem_univ (1 : G))
    have ht₀inv : t₀⁻¹ = t₀ :=
      hRT.inv_eq_self_of_mem_rightCoset hTinv (Set.mem_univ (1 : G)) ht₀T ht₀cos
    have ht₀H : t₀ ∈ (H : Set G) := by simpa [mem_rightCoset_iff] using ht₀cos
    let S : Set G := T \ {t₀}
    have hSinv : S⁻¹ = S := by
      ext x
      simp only [S, Set.mem_inv, Set.mem_sdiff, Set.mem_singleton_iff]
      refine and_congr (mem_iff_inv_mem_of_inv_eq hTinv) ?_
      exact not_congr ⟨fun h ↦ by simpa [ht₀inv] using congrArg Inv.inv h,
        fun h ↦ by simp [h, ht₀inv]⟩
    have h1notMem : (1 : G) ∉ S := fun ⟨h1T, h1ne⟩ ↦
      h1ne (ht₀uniq 1 ⟨h1T, (mem_rightCoset_iff 1).mpr (by simp)⟩)
    have hSsub : S ⊆ (H : Set G)ᶜ := fun s ⟨hsT, hsne⟩ hsH ↦
      hsne (ht₀uniq s ⟨hsT, (mem_rightCoset_iff 1).mpr (by simpa using hsH)⟩)
    have hSRT : H.IsRightTransversalOn (H : Set G)ᶜ S := by
      refine ⟨hSsub, fun x hx ↦ ?_⟩
      obtain ⟨t, ⟨htT, htcos⟩, htuniq⟩ := hRT.existsUnique_mem_rightCoset (Set.mem_univ x)
      have htne : t ≠ t₀ := fun h ↦ hx <| by
        have htx : t * x⁻¹ ∈ H := (mem_rightCoset_iff x).mp htcos
        have hx1 : (t * x⁻¹)⁻¹ * t ∈ H := H.mul_mem (H.inv_mem htx) (h ▸ ht₀H)
        simpa [mul_assoc] using hx1
      exact ⟨t, ⟨⟨htT, htne⟩, htcos⟩, fun t' ⟨ht'S, ht'cos⟩ ↦ htuniq t' ⟨ht'S.1, ht'cos⟩⟩
    have hreg := isRegularSet_rightCayley_of_isRightTransversalOn (a := 0) (b := 1)
      (Ta := ∅) (Tb := S) (Set.empty_subset _) Set.inv_empty Set.encard_empty hSsub hSinv
      (T := fun _ : Fin 1 ↦ S) (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)))
      (fun _ ↦ hSRT) (Set.iUnion_const S).symm
    rw [Set.empty_union] at hreg
    exact ⟨S, hSinv, h1notMem, hreg.isPerfectCode⟩

end TransversalCriterion

/-! ### 5. Non-Abelian Non-Normal and Sharpness Witnesses -/

section CayleyWitnesses

private lemma mem_zpowers_swap_zero_one_iff (g : Equiv.Perm (Fin 3)) :
    g ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ↔ g = 1 ∨ g = Equiv.swap 0 1 := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by
      rw [zpow_two, Equiv.swap_mul_self]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine Or.inl ?_
      rw [← two_mul, zpow_mul, hsq, one_zpow]
    · refine Or.inr ?_
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

private lemma isComplement_zpowers_swap_alternatingGroup :
    IsComplement ((Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) : Subgroup (Equiv.Perm (Fin 3))) :
      Set (Equiv.Perm (Fin 3))) (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) := by
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hcardA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hcardH : Nat.card H = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self]) (by decide)
  exact isComplement'_of_coprime (by rw [hcardH, hcardA, hcardG])
    (by rw [hcardH, hcardA]; decide)

/-- The order-`2` subgroup `⟨(0 1)⟩` of `Equiv.Perm (Fin 3)` is nontrivial (`≠ ⊥`). -/
theorem zpowers_swap_zero_one_ne_bot :
    Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ≠ ⊥ := by
  intro hbot
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
    hbot ▸ Subgroup.mem_zpowers _
  exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) (Subgroup.mem_bot.mp hmem)

/-- The order-`2` subgroup `⟨(0 1)⟩` of `Equiv.Perm (Fin 3)` is not normal. -/
theorem zpowers_swap_zero_one_not_normal :
    ¬ (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).Normal := by
  intro hnorm
  have hconj := hnorm.conj_mem (Equiv.swap (0 : Fin 3) 1) (Subgroup.mem_zpowers _)
    (Equiv.swap (1 : Fin 3) 2)
  rcases (mem_zpowers_swap_zero_one_iff _).mp hconj with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The non-normal subgroup `⟨(0 1)⟩` is a Cayley perfect code of `Equiv.Perm (Fin 3)`. -/
theorem isCayleyPerfectCode_zpowers_swap_zero_one :
    Group.IsCayleyPerfectCode (Equiv.Perm (Fin 3))
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) : Set (Equiv.Perm (Fin 3))) := by
  refine (isCayleyPerfectCode_iff_exists_inv_closed_isComplement _).mpr
    ⟨(alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))), ?_,
      isComplement_zpowers_swap_alternatingGroup⟩
  ext x
  simp

/-- The non-normal subgroup `⟨(0 1)⟩` is a Cayley `(1, 2)`-regular set of
`Equiv.Perm (Fin 3)`. -/
theorem isCayleyRegularSet_zpowers_swap_zero_one :
    Group.IsCayleyRegularSet (Equiv.Perm (Fin 3)) 1 2
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) : Set (Equiv.Perm (Fin 3))) := by
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let s : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let A : Set (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hsH : s ∈ H := Subgroup.mem_zpowers s
  have hs1 : s ≠ 1 := by decide
  have hcomp : IsComplement (H : Set (Equiv.Perm (Fin 3))) A :=
    isComplement_zpowers_swap_alternatingGroup
  have hAsdiff_sub : A \ {1} ⊆ (H : Set (Equiv.Perm (Fin 3)))ᶜ := by
    intro a ⟨haA, ha1⟩ haH
    have heq := hcomp.1 (a₁ := (⟨1, H.one_mem⟩, ⟨a, haA⟩)) (a₂ := (⟨a, haH⟩, ⟨1,
      (alternatingGroup (Fin 3)).one_mem⟩)) (by simp)
    exact ha1 (congrArg Subtype.val (Prod.ext_iff.mp heq).2)
  let T : Fin 2 → Set (Equiv.Perm (Fin 3)) := ![A \ {1}, (s * ·) '' (A \ {1})]
  have hT0_trans : H.IsRightTransversalOn (H : Set (Equiv.Perm (Fin 3)))ᶜ (T 0) := by
    refine ⟨hAsdiff_sub, fun x hx ↦ ?_⟩
    obtain ⟨⟨t, htA⟩, hxt, htuniq⟩ :=
      (isComplement_iff_existsUnique_mul_inv_mem.mp hcomp) x
    have htne : t ≠ 1 := fun ht1 ↦ hx <| by
      have hx' : x * 1⁻¹ ∈ H := ht1 ▸ hxt
      simpa using hx'
    refine ⟨t, ⟨⟨htA, htne⟩, (mem_rightCoset_iff x).mpr (by simpa using H.inv_mem hxt)⟩, ?_⟩
    rintro t' ⟨⟨ht'A, _⟩, ht'cos⟩
    have hxt' : x * t'⁻¹ ∈ H := by simpa using H.inv_mem ((mem_rightCoset_iff x).mp ht'cos)
    exact congrArg Subtype.val (htuniq ⟨t', ht'A⟩ hxt')
  have hT1_sub : T 1 ⊆ (H : Set (Equiv.Perm (Fin 3)))ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ hmem
    exact hAsdiff_sub ha (by simpa using H.mul_mem (H.inv_mem hsH) hmem)
  have hT1_trans : H.IsRightTransversalOn (H : Set (Equiv.Perm (Fin 3)))ᶜ (T 1) := by
    refine ⟨hT1_sub, fun x hx ↦ ?_⟩
    obtain ⟨t, ⟨htT0, htcos⟩, htuniq⟩ := hT0_trans.existsUnique_mem_rightCoset hx
    have hstcos : s * t ∈ MulOpposite.op x • (H : Set (Equiv.Perm (Fin 3))) := by
      rw [mem_rightCoset_iff] at htcos ⊢
      simpa [mul_assoc] using H.mul_mem hsH htcos
    refine ⟨s * t, ⟨⟨t, htT0, rfl⟩, hstcos⟩, ?_⟩
    rintro _ ⟨⟨a, haT0, rfl⟩, hacos⟩
    have hacos' : a ∈ MulOpposite.op x • (H : Set (Equiv.Perm (Fin 3))) := by
      rw [mem_rightCoset_iff] at hacos ⊢
      have h' : s⁻¹ * (s * a * x⁻¹) ∈ H := H.mul_mem (H.inv_mem hsH) hacos
      simpa [mul_assoc] using h'
    rw [htuniq a ⟨haT0, hacos'⟩]
  have hT_disj : Pairwise (Function.onFun Disjoint T) := by
    have hdisj01 : Disjoint (T 0) (T 1) := by
      rw [Set.disjoint_left]
      rintro a ⟨haA, _⟩ ⟨b, ⟨hbA, _⟩, hab⟩
      have heq := hcomp.1 (a₁ := (⟨1, H.one_mem⟩, ⟨a, haA⟩)) (a₂ := (⟨s, hsH⟩, ⟨b, hbA⟩))
        (by simp [hab])
      exact hs1 (congrArg Subtype.val (Prod.ext_iff.mp heq).1).symm
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj01
    · exact hdisj01.symm
    · exact absurd rfl hij
  have hT_cov : (H : Set (Equiv.Perm (Fin 3)))ᶜ = ⋃ i : Fin 2, T i := by
    refine Set.Subset.antisymm (fun g hg ↦ ?_) (Set.iUnion_subset fun i ↦ ?_)
    · obtain ⟨⟨⟨h, hhH⟩, ⟨a, haA⟩⟩, rfl⟩ := (hcomp.existsUnique g).exists
      have ha1 : a ≠ 1 := fun ha1 ↦ hg (ha1 ▸ by simpa using hhH)
      rcases (mem_zpowers_swap_zero_one_iff h).mp hhH with rfl | rfl
      · exact Set.mem_iUnion.mpr ⟨0, by simpa [T] using ⟨haA, ha1⟩⟩
      · exact Set.mem_iUnion.mpr ⟨1, by exact ⟨a, ⟨haA, ha1⟩, rfl⟩⟩
    · fin_cases i
      · exact hAsdiff_sub
      · exact hT1_sub
  refine isCayleyRegularSet_of_isRightTransversalOn (H := H) (a := 1) (b := 2)
    (Ta := {s}) (Tb := (H : Set (Equiv.Perm (Fin 3)))ᶜ) ?_ ?_ (Set.encard_singleton s)
    Set.Subset.rfl ?_ hT_disj ?_ hT_cov
  · exact Set.singleton_subset_iff.mpr ⟨hsH, hs1⟩
  · ext x
    simp [s, Equiv.swap_inv]
  · ext x
    simp
  · intro i
    fin_cases i
    · exact hT0_trans
    · exact hT1_trans

/-- Combined non-abelian non-normal Cayley regular-set witness on `Equiv.Perm (Fin 3)`:
`H = ⟨(0 1)⟩` is nontrivial, non-normal, a Cayley perfect code, and a Cayley `(1, 2)`-regular
set of `Equiv.Perm (Fin 3)`. -/
theorem perm_fin_three_cayley_regularSet_witness :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    H ≠ ⊥ ∧ ¬ H.Normal ∧ Group.IsCayleyPerfectCode (Equiv.Perm (Fin 3)) (H : Set _) ∧
      Group.IsCayleyRegularSet (Equiv.Perm (Fin 3)) 1 2 (H : Set _) :=
  ⟨zpowers_swap_zero_one_ne_bot, zpowers_swap_zero_one_not_normal,
    isCayleyPerfectCode_zpowers_swap_zero_one, isCayleyRegularSet_zpowers_swap_zero_one⟩

private lemma mem_zpowers_two_zmod_four_iff (x : Multiplicative (ZMod 4)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ↔
      x = 1 ∨ x = Multiplicative.ofAdd 2 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hsq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by
      apply Multiplicative.toAdd.injective
      decide
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine Or.inl ?_
      rw [← two_mul, zpow_mul, hsq, one_zpow]
    · refine Or.inr ?_
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- Negative sharpness witness: in `Multiplicative (ZMod 4)`, the index-`2` normal subgroup
`⟨2⟩ = {0, 2}` admits no inverse-closed right transversal and is therefore not a Cayley perfect
code. -/
theorem not_isCayleyPerfectCode_zpowers_two_zmod_four :
    let H : Subgroup (Multiplicative (ZMod 4)) :=
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    ¬ Group.IsCayleyPerfectCode (Multiplicative (ZMod 4)) (H : Set _) := by
  intro H hPerf
  obtain ⟨T, hTinv, hTcomp⟩ :=
    (isCayleyPerfectCode_iff_exists_inv_closed_isComplement H).mp hPerf
  have hRT : H.IsRightTransversalOn Set.univ T :=
    isRightTransversalOn_univ_iff_isComplement.mpr hTcomp
  let g₁ : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
  obtain ⟨t, ⟨htT, htcos⟩, htuniq⟩ := hRT.existsUnique_mem_rightCoset (Set.mem_univ g₁)
  have htinvT : t⁻¹ ∈ T := hTinv ▸ Set.mem_inv.mpr (by simpa using htT)
  have ht_mul : t * g₁⁻¹ ∈ H := (mem_rightCoset_iff g₁).mp htcos
  rcases (mem_zpowers_two_zmod_four_iff _).mp ht_mul with h0 | h2
  · have ht1 : t = g₁ := mul_inv_eq_one.mp h0
    have hmem : t⁻¹ * g₁⁻¹ ∈ H := (mem_zpowers_two_zmod_four_iff _).mpr <| Or.inr <| by
      rw [ht1]
      apply Multiplicative.toAdd.injective
      decide
    have hteq : t⁻¹ = t := htuniq t⁻¹ ⟨htinvT, (mem_rightCoset_iff g₁).mpr hmem⟩
    rw [ht1] at hteq
    exact absurd (congrArg Multiplicative.toAdd hteq) (by decide)
  · have ht3 : t = Multiplicative.ofAdd (3 : ZMod 4) := by
      have h' : t = Multiplicative.ofAdd (2 : ZMod 4) * g₁ := eq_mul_of_mul_inv_eq h2
      rw [h']
      apply Multiplicative.toAdd.injective
      decide
    have hmem : t⁻¹ * g₁⁻¹ ∈ H := (mem_zpowers_two_zmod_four_iff _).mpr <| Or.inl <| by
      rw [ht3]
      apply Multiplicative.toAdd.injective
      decide
    have hteq : t⁻¹ = t := htuniq t⁻¹ ⟨htinvT, (mem_rightCoset_iff g₁).mpr hmem⟩
    rw [ht3] at hteq
    exact absurd (congrArg Multiplicative.toAdd hteq) (by decide)

end CayleyWitnesses

end Subgroup
