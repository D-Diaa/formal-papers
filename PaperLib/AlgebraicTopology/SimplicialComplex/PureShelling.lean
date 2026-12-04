module

public import PaperLib.AlgebraicTopology.SimplicialComplex.VertexDecomposable
public import Mathlib.Combinatorics.Colex

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Pure Shifted Complexes, Reverse-Lexicographic Decomposing Orders, and Shelling Completability

Combinatorial infrastructure for pure shelling extension and completion on
`PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`: ground-set fullness (`IsFullOn`),
shifted complexes (`IsShifted`) and vertex decomposability of pure shifted complexes, reverse
lexicographic (`Finset.Colex`) minimization (`IsRevlexMinMissing`, `revlexMinMissing`) with
max-element invariance, decomposing orders (`IsDecomposingOrder`), the vertex-decomposable
extension theorem (`IsVertexDecomposable.isFullOn_or_exists_isDecomposingOrder`) and its recursive
criteria, extendable shellability (`IsExtendablyShellable`), shelling completability
(`IsShellingCompletable`), Simon's Conjecture (`SimonConjectureAt`, `SimonConjecture`), standard
Lean axioms
base cases, and sharpness witnesses.

## Main declarations

- `PreAbstractSimplicialComplex.IsFullOn`, `isFullOn_iff_forall_mem_of_isPure`,
  `IsFullOn.isPure`, `IsFullOn.le_simplex`, `IsFullOn.card_le_of_ne_bot`,
  `IsFullOn.eq_simplex_of_card_eq`, `isFullOn_of_deletion_of_link`, `isFullOn_zero_of_deletion`.
- `PreAbstractSimplicialComplex.IsShifted`, `IsShifted.le_simplex`, `IsShifted.deletion_of_max`,
  `IsShifted.link_of_max`, `IsShifted.isFullOn_skeleton`, `IsShifted.isVertexDecomposable`.
- `PreAbstractSimplicialComplex.IsRevlexMinMissing`, `IsRevlexMinMissing.unique`,
  `existsUnique_isRevlexMinMissing`, `revlexMinMissing`, `revlexMinMissing_spec`,
  `revlexMinMissing_eq`, `isRevlexMinMissing_of_erase_max`, `isRevlexMinMissing_of_deletion_max`,
  `isRevlexMinMissing_insert_of_link_max`, `IsShifted.sup_simplex_of_isRevlexMinMissing`.
- `PreAbstractSimplicialComplex.IsDecomposingOrder`, `isDecomposingOrder_congr_on`, `orderWithTop`,
  `orderPartitionTop`, `IsVertexDecomposable.isFullOn_or_exists_isDecomposingOrder`,
  `IsVertexDecomposable.isFullOn_or_exists_isRevlexMinMissing_sup_simplex`,
  `AbstractSimplicialComplex.IsVertexDecomposable.isFullOn_or_exists_isDecomposingOrder`,
  `isDecomposingOrder_of_loop_max`, `isDecomposingOrder_of_deletion_not_isFullOn`,
  `isDecomposingOrder_of_deletion_isFullOn`, `isDecomposingOrder_of_isFullOn_activeVertices`,
  `isDecomposingOrder_of_isFullOn`, `isDecomposingOrder_of_recursive_criteria`.
- `PreAbstractSimplicialComplex.IsExtendablyShellable`,
  `PreAbstractSimplicialComplex.IsShellingCompletable`,
  `AbstractSimplicialComplex.IsExtendablyShellable`,
  `AbstractSimplicialComplex.IsShellingCompletable`,
  `PreAbstractSimplicialComplex.SimonConjectureAt`, `PreAbstractSimplicialComplex.SimonConjecture`,
  `simonConjectureAt_zero`, `simonConjectureAt_sub_one`, `not_simonConjectureAt_two_two`,
  `not_isExtendablyShellable_disjointTwoEdges`, `exists_isDecomposingOrder_fin_three`,
  `exists_not_isDecomposingOrder_fin_four`.
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### Private helpers -/

private lemma isPure_sup_simplex_of_card {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {F : Finset ι} {d : ℕ} (hK : K.IsPure d) (hF : F.card = d + 1) :
    (K ⊔ simplex F).IsPure d := isPure_iff.mpr fun σ hσ ↦ by
  rcases mem_sup.mp hσ with hσK | hσF
  · obtain ⟨τ, hτK, hστ, hτc⟩ := isPure_iff.mp hK σ hσK
    exact ⟨τ, mem_sup.mpr (Or.inl hτK), hστ, hτc⟩
  · exact ⟨F, mem_sup.mpr (Or.inr (self_mem_simplex.mpr (Finset.card_pos.mp (by omega)))),
      (mem_simplex.mp hσF).2, hF⟩

private lemma isVertexDecomposable_congr_decidable {ι : Type*} (d₁ d₂ : DecidableEq ι)
    {K : PreAbstractSimplicialComplex ι} :
    @IsVertexDecomposable ι d₁ K ↔ @IsVertexDecomposable ι d₂ K := by rw [Subsingleton.elim d₁ d₂]

private lemma isDecomposingVertex_congr_decidable {ι : Type*} (d₁ d₂ : DecidableEq ι)
    {K : PreAbstractSimplicialComplex ι} {v : ι} :
    @IsDecomposingVertex ι d₁ K v ↔ @IsDecomposingVertex ι d₂ K v := by rw [Subsingleton.elim d₁ d₂]

private lemma finset_erase_congr_decidable {ι : Type*} (d₁ d₂ : DecidableEq ι)
    (V : Finset ι) (v : ι) : @Finset.erase ι d₁ V v = @Finset.erase ι d₂ V v := by
  rw [Subsingleton.elim d₁ d₂]

private lemma link_congr_decidable {ι : Type*} (d₁ d₂ : DecidableEq ι)
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    @link ι d₁ K σ = @link ι d₂ K σ := by rw [Subsingleton.elim d₁ d₂]

private lemma isPure_le_card_of_le_simplex_of_ne_bot {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ simplex V) (hKp : K.IsPure d) (hKne : K ≠ ⊥) : d + 1 ≤ V.card := by
  obtain ⟨_, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hKne)
  obtain ⟨τ, hτK, -, hτc⟩ := isPure_iff.mp hKp _ hσ
  simpa [hτc] using Finset.card_le_card (mem_simplex.mp (hKV hτK)).2

private lemma le_simplex_erase_of_singleton_notMem {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {v : ι}
    (hKV : K ≤ simplex V) (hv : ({v} : Finset ι) ∉ K) : K ≤ simplex (V.erase v) := fun _ hσ ↦
  let ⟨hne, hσV⟩ := mem_simplex.mp (hKV hσ)
  mem_simplex.mpr ⟨hne, Finset.subset_erase.mpr ⟨hσV, fun hvσ ↦ hv
    ((K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hvσ)
      (Finset.singleton_nonempty v))⟩⟩

private lemma deletion_le_simplex_erase {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} (hKV : K ≤ simplex V) (v : ι) :
    deletion K {v} ≤ simplex (V.erase v) := fun _ hσ ↦ by
  obtain ⟨hσK, hvσ⟩ := mem_deletion.mp hσ; obtain ⟨hne, hσV⟩ := mem_simplex.mp (hKV hσK)
  exact mem_simplex.mpr ⟨hne, Finset.subset_erase.mpr
    ⟨hσV, fun hv ↦ hvσ (Finset.singleton_subset_iff.mpr hv)⟩⟩

private lemma link_le_simplex_erase {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} (hKV : K ≤ simplex V) (v : ι) :
    link K {v} ≤ simplex (V.erase v) := fun _ hσ ↦ by
  obtain ⟨hne, hdis, hσv⟩ := mem_link_nonempty.mp hσ
  exact mem_simplex.mpr ⟨hne, Finset.subset_erase.mpr
    ⟨(mem_simplex.mp (hKV ((K.isRelLowerSet_faces hσv).2 Finset.subset_union_left hne))).2,
      Finset.disjoint_singleton_right.mp hdis⟩⟩

private lemma isSheddingVertex_of_maximal_deletion_card {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {v : ι} {d : ℕ} (hvK : v ∈ K.vertices)
    (hdel_ne : deletion K {v} ≠ ⊥) (hKp : K.IsPure d)
    (hmax : ∀ H : Finset ι, Maximal (· ∈ deletion K {v}) H → H.card = d + 1) :
    K.IsSheddingVertex v :=
  isSheddingVertex_iff.mpr ⟨hvK, hdel_ne, fun H hH ↦
    ⟨deletion_le hH.prop, fun _ hτK hHτ ↦
      (Finset.eq_of_subset_of_card_le hHτ (by rw [hmax H hH]; exact hKp.card_le hτK)).symm.le⟩⟩

/-! ### 1. Ground-set fullness (`IsFullOn`) -/

section FullOn

variable {ι : Type*}

/-- A precomplex `K` is **full on** `V` in dimension `d` if `K = (simplex V).skeleton d`. -/
def IsFullOn (K : PreAbstractSimplicialComplex ι) (V : Finset ι) (d : ℕ) : Prop :=
  K = (simplex V).skeleton d

theorem isFullOn_def (K : PreAbstractSimplicialComplex ι) (V : Finset ι) (d : ℕ) :
    K.IsFullOn V d ↔ K = (simplex V).skeleton d := by rfl

@[simp, grind =]
theorem isFullOn_iff {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ} :
    K.IsFullOn V d ↔ K = (simplex V).skeleton d := by rfl

/-- Every precomplex full on `V` in dimension `d` is contained in `simplex V`. -/
theorem IsFullOn.le_simplex {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (h : K.IsFullOn V d) : K ≤ simplex V := (isFullOn_def K V d).mp h ▸ skeleton_le (simplex V) d

/-- If `K.IsFullOn V d` and `d + 1 ≤ V.card`, then `K` is pure of dimension `d`. -/
theorem IsFullOn.isPure {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (h : K.IsFullOn V d) (hV : d + 1 ≤ V.card) : K.IsPure d := by
  classical
  rw [isFullOn_def] at h; subst h
  refine isPure_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨hσsim, hσc⟩ := mem_skeleton.mp hσ
  obtain ⟨τ, hστ, hτV, hτc⟩ := Finset.exists_subsuperset_card_eq (mem_simplex.mp hσsim).2 hσc hV
  exact ⟨τ, mem_skeleton.mpr ⟨mem_simplex.mpr ⟨Finset.card_pos.mp (by omega), hτV⟩, hτc.le⟩,
    hστ, hτc⟩

/-- If `K` is nonvoid, pure of dimension `d`, and full on `V`, then `d + 1 ≤ V.card`. -/
theorem IsFullOn.card_le_of_ne_bot {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (h : K.IsFullOn V d) (hKp : K.IsPure d) (hKne : K ≠ ⊥) : d + 1 ≤ V.card :=
  isPure_le_card_of_le_simplex_of_ne_bot h.le_simplex hKp hKne

/-- If `K.IsFullOn V d` and `V.card = d + 1`, then `K = simplex V`. -/
theorem IsFullOn.eq_simplex_of_card_eq {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (h : K.IsFullOn V d) (hV : V.card = d + 1) : K = simplex V := by
  rw [isFullOn_def] at h; rw [h, skeleton_eq_self_iff]
  exact fun _ hσ ↦ (Finset.card_le_card (mem_simplex.mp hσ).2).trans_eq hV

/-- A nonvoid pure `d`-subcomplex of `simplex V` is full on `V` iff it contains every
`(d + 1)`-subset of `V`. -/
theorem isFullOn_iff_forall_mem_of_isPure {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} (hKV : K ≤ simplex V) (hKp : K.IsPure d) (hKne : K ≠ ⊥) :
    K.IsFullOn V d ↔ ∀ F : Finset ι, F ⊆ V → F.card = d + 1 → F ∈ K := by
  classical
  have hVcard := isPure_le_card_of_le_simplex_of_ne_bot hKV hKp hKne; rw [isFullOn_iff]
  refine ⟨fun h F hFV hFc ↦ h ▸ mem_skeleton.mpr ⟨mem_simplex.mpr
      ⟨Finset.card_pos.mp (by omega), hFV⟩, hFc.le⟩,
    fun hall ↦ le_antisymm (fun σ hσ ↦ mem_skeleton.mpr ⟨hKV hσ, hKp.card_le hσ⟩) fun σ hσ ↦ ?_⟩
  obtain ⟨hσsim, hσc⟩ := mem_skeleton.mp hσ; obtain ⟨hσne, hσV⟩ := mem_simplex.mp hσsim
  obtain ⟨F, hσF, hFV, hFc⟩ := Finset.exists_subsuperset_card_eq hσV hσc hVcard
  exact (K.isRelLowerSet_faces (hall F hFV hFc)).2 hσF hσne

/-- Deletion-link fullness criterion in dimension `d + 1` under `d + 2 ≤ V.card`. -/
theorem isFullOn_of_deletion_of_link [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} (hKV : K ≤ simplex V) (hKp : K.IsPure (d + 1)) {v : ι} (hv : v ∈ V)
    (hdel : (deletion K {v}).IsFullOn (V.erase v) (d + 1))
    (hlk : (link K {v}).IsFullOn (V.erase v) d) (hV : d + 2 ≤ V.card) :
    K.IsFullOn V (d + 1) := by
  have hKne : K ≠ ⊥ := fun hbot ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega :
      0 < (V.erase v).card)
    rw [isFullOn_def] at hdel
    exact (hbot ▸ deletion_le (hdel ▸ mem_skeleton.mpr ⟨mem_simplex.mpr
      ⟨Finset.singleton_nonempty w, Finset.singleton_subset_iff.mpr hw⟩, by simp⟩)).elim
  refine (isFullOn_iff_forall_mem_of_isPure hKV hKp hKne).mpr fun F hFV hFcard ↦ ?_
  by_cases hvF : v ∈ F
  · rw [isFullOn_def] at hlk
    have hGer : F.erase v ∈ link K {v} := hlk ▸ mem_skeleton.mpr ⟨mem_simplex.mpr
      ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvF, hFcard]; omega),
        Finset.subset_erase.mpr ⟨(Finset.erase_subset v F).trans hFV, Finset.notMem_erase v F⟩⟩,
      by rw [Finset.card_erase_of_mem hvF, hFcard]; omega⟩
    simpa [Finset.union_singleton, Finset.insert_erase hvF] using (mem_link_nonempty.mp hGer).2.2
  · rw [isFullOn_def] at hdel
    exact deletion_le (hdel ▸ mem_skeleton.mpr ⟨mem_simplex.mpr ⟨Finset.card_pos.mp (by omega),
      Finset.subset_erase.mpr ⟨hFV, hvF⟩⟩, hFcard.le⟩)

/-- Deletion-link fullness criterion in dimension `d + 1` for nonvoid `K`. -/
theorem isFullOn_of_deletion_of_link_of_ne_bot [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ simplex V) (hKp : K.IsPure (d + 1)) (hKne : K ≠ ⊥) {v : ι} (hv : v ∈ V)
    (hdel : (deletion K {v}).IsFullOn (V.erase v) (d + 1))
    (hlk : (link K {v}).IsFullOn (V.erase v) d) : K.IsFullOn V (d + 1) :=
  isFullOn_of_deletion_of_link hKV hKp hv hdel hlk
    (isPure_le_card_of_le_simplex_of_ne_bot hKV hKp hKne)

/-- Zero-dimensional deletion fullness criterion. -/
theorem isFullOn_zero_of_deletion [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} (hKV : K ≤ simplex V) (hKp : K.IsPure 0) {v : ι} (hv : v ∈ K.vertices)
    (hdel : (deletion K {v}).IsFullOn (V.erase v) 0) : K.IsFullOn V 0 := by
  rw [isFullOn_iff]
  refine le_antisymm (fun σ hσ ↦ mem_skeleton.mpr ⟨hKV hσ, hKp.card_le hσ⟩) fun σ hσ ↦ ?_
  obtain ⟨hσsim, hσc⟩ := mem_skeleton.mp hσ; obtain ⟨hσne, hσV⟩ := mem_simplex.mp hσsim
  have hc : σ.card = 1 := by have := Finset.card_pos.mpr hσne; omega
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
  by_cases hwv : w = v
  · exact hwv ▸ mem_vertices.mp hv
  · rw [isFullOn_def] at hdel
    exact deletion_le (hdel ▸ mem_skeleton.mpr ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty w,
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hwv, hσV (by simp)⟩)⟩, by simp⟩)

end FullOn

/-! ### 2. Shifted complexes (`IsShifted`) -/

section Shifted

variable {ι : Type*} [LinearOrder ι]

/-- `K` is **shifted** on `V` if `K ≤ simplex V` and replacing any `x ∈ σ ∈ K` with any
smaller `y ∈ V` (`y < x`) preserves membership in `K`. -/
def IsShifted (K : PreAbstractSimplicialComplex ι) (V : Finset ι) : Prop :=
  K ≤ simplex V ∧
    ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∀ ⦃x y : ι⦄, x ∈ σ → y ∈ V → y < x → insert y (σ.erase x) ∈ K

theorem isShifted_def (K : PreAbstractSimplicialComplex ι) (V : Finset ι) :
    K.IsShifted V ↔ K ≤ simplex V ∧
      ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∀ ⦃x y : ι⦄, x ∈ σ → y ∈ V → y < x →
        insert y (σ.erase x) ∈ K := by rfl

@[simp, grind =]
theorem isShifted_iff {K : PreAbstractSimplicialComplex ι} {V : Finset ι} :
    K.IsShifted V ↔ K ≤ simplex V ∧
      ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ V, y < x → insert y (σ.erase x) ∈ K := by
  rw [isShifted_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hσ _ hx _ hy hyx ↦ h2 hσ hx hy hyx⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun σ hσ x y hx hy hyx ↦ h2 σ hσ x hx y hy hyx⟩⟩

/-- Every complex shifted on `V` is contained in `simplex V`. -/
theorem IsShifted.le_simplex {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    (h : K.IsShifted V) : K ≤ simplex V := h.1

/-- Every full `d`-skeleton on `V` is shifted on `V`. -/
theorem IsFullOn.isShifted {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (h : K.IsFullOn V d) : K.IsShifted V := by
  rw [isFullOn_def] at h; subst h
  refine isShifted_iff.mpr ⟨skeleton_le _ _, fun σ hσ x hx y hy _ ↦ ?_⟩
  obtain ⟨hσsim, hσc⟩ := mem_skeleton.mp hσ
  have hle := (Finset.card_insert_le y (σ.erase x)).trans_eq (by rw [Finset.card_erase_of_mem hx])
  have hpos := Finset.card_pos.mpr ⟨x, hx⟩
  exact mem_skeleton.mpr ⟨mem_simplex.mpr ⟨Finset.insert_nonempty y _,
    Finset.insert_subset hy ((Finset.erase_subset x σ).trans (mem_simplex.mp hσsim).2)⟩, by omega⟩

/-- Deleting any vertex `v` from a complex shifted on `V` gives a complex shifted on `V.erase v`. -/
theorem IsShifted.deletion {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    (h : K.IsShifted V) (v : ι) :
    (PreAbstractSimplicialComplex.deletion K {v}).IsShifted (V.erase v) := by
  refine isShifted_iff.mpr ⟨deletion_le_simplex_erase h.le_simplex v, fun σ hσ x hx y hy hyx ↦ ?_⟩
  obtain ⟨hσK, hvσ⟩ := mem_deletion.mp hσ; obtain ⟨hyv, hyV⟩ := Finset.mem_erase.mp hy
  refine mem_deletion.mpr ⟨(isShifted_iff.mp h).2 σ hσK x hx y hyV hyx, fun hsub ↦ ?_⟩
  rcases Finset.mem_insert.mp (Finset.singleton_subset_iff.mp hsub) with hvy | hv_er
  · exact hyv hvy.symm
  · exact hvσ (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hv_er))

/-- Deleting the largest vertex `v ∈ V` from a shifted complex preserves shiftedness. -/
theorem IsShifted.deletion_of_max {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    (h : K.IsShifted V) {v : ι} (_hv : v ∈ V) (_hvmax : ∀ x ∈ V, x ≤ v) :
    (PreAbstractSimplicialComplex.deletion K {v}).IsShifted (V.erase v) := h.deletion v

/-- Taking the link of any vertex `v` in a complex shifted on `V` preserves shiftedness. -/
theorem IsShifted.link {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    (h : K.IsShifted V) (v : ι) :
    (PreAbstractSimplicialComplex.link K {v}).IsShifted (V.erase v) := by
  refine isShifted_iff.mpr ⟨link_le_simplex_erase h.le_simplex v, fun σ hσ x hx y hy hyx ↦ ?_⟩
  obtain ⟨_, hdis, hσv⟩ := mem_link_nonempty.mp hσ; obtain ⟨hyv, hyV⟩ := Finset.mem_erase.mp hy
  have hvσ : v ∉ σ := Finset.disjoint_singleton_right.mp hdis
  have hxv : x ≠ v := fun hxeq ↦ hvσ (hxeq ▸ hx)
  have heq : insert y ((σ ∪ {v}).erase x) = insert y (σ.erase x) ∪ {v} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun h1 ↦ h1.elim (fun r ↦ Or.inl (Or.inl r)) fun ⟨h2, h3⟩ ↦
      h3.elim (fun h4 ↦ Or.inl (Or.inr ⟨h2, h4⟩)) Or.inr,
      fun h1 ↦ h1.elim (fun h2 ↦ h2.elim Or.inl fun ⟨h3, h4⟩ ↦ Or.inr ⟨h3, Or.inl h4⟩)
        fun r ↦ Or.inr ⟨r ▸ hxv.symm, Or.inr r⟩⟩
  refine mem_link_nonempty.mpr ⟨Finset.insert_nonempty y _,
    Finset.disjoint_singleton_right.mpr fun hm ↦ (Finset.mem_insert.mp hm).elim
      (fun r ↦ hyv r.symm) fun r ↦ hvσ (Finset.mem_of_mem_erase r),
    heq ▸ (isShifted_iff.mp h).2 (σ ∪ {v}) hσv x (Finset.mem_union_left {v} hx) y hyV hyx⟩

/-- Taking the link of the largest vertex `v ∈ V` in a shifted complex preserves shiftedness. -/
theorem IsShifted.link_of_max {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    (h : K.IsShifted V) {v : ι} (_hv : v ∈ V) (_hvmax : ∀ x ∈ V, x ≤ v) :
    (PreAbstractSimplicialComplex.link K {v}).IsShifted (V.erase v) := h.link v

private lemma mem_of_isShifted_of_forall_lt {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    (hK : K.IsShifted V) :
    ∀ (k : ℕ) (F G : Finset ι), (F \ G).card = k → F ∈ K → G ⊆ V → G.card = F.card →
      (∀ x ∈ F \ G, ∀ y ∈ G \ F, y < x) → G ∈ K := by
  intro k; induction k with
  | zero =>
    intro F G hk hFK _ hc _
    exact (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hk)) hc.le) ▸ hFK
  | succ k ih =>
    intro F G hk hFK hGV hc hlt
    have hGne : (G \ F).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter F G; have := Finset.card_sdiff_add_card_inter G F
      rw [Finset.inter_comm G F] at *; omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (F \ G).card); obtain ⟨y, hy⟩ := hGne
    have hxF := (Finset.mem_sdiff.mp hx).1; have hyG := (Finset.mem_sdiff.mp hy).1
    have hyF := (Finset.mem_sdiff.mp hy).2; let F' := insert y (F.erase x)
    have hF'c : F'.card = F.card := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hyF (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hxF]; have := Finset.card_pos.mpr ⟨x, hxF⟩; omega
    have hF'd : F' \ G = (F \ G).erase x := by
      ext z; simp only [F', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ absurd (h ▸ hyG) h2) fun ⟨a, b⟩ ↦ ⟨a, b, h2⟩,
        fun ⟨a, b, c⟩ ↦ ⟨Or.inr ⟨a, b⟩, c⟩⟩
    have hGd : G \ F' ⊆ G \ F := fun z hz ↦ by
      simp only [F', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hz ⊢
      exact ⟨hz.1, fun hzF ↦ hz.2 (Or.inr ⟨fun hzx ↦ (Finset.mem_sdiff.mp hx).2 (hzx ▸ hz.1),
        hzF⟩)⟩
    refine ih F' G (by rw [hF'd, Finset.card_erase_of_mem hx, hk]; simp)
      ((isShifted_iff.mp hK).2 F hFK x hxF y (hGV hyG) (hlt x hx y hy)) hGV (hc.trans hF'c.symm)
      fun x' hx' y' hy' ↦ hlt x' (Finset.mem_of_mem_erase (hF'd ▸ hx')) y' (hGd hy')

/-- If `K` is shifted on `V` and contains the `d + 1` largest elements `F` of `V`, then
`K.skeleton d` is full on `V` in dimension `d`. -/
theorem IsShifted.isFullOn_skeleton {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hK : K.IsShifted V) {F : Finset ι} (hFK : F ∈ K) (hFcard : F.card = d + 1)
    (hFtop : ∀ x ∈ F, ∀ y ∈ V, y ∉ F → y < x) : (K.skeleton d).IsFullOn V d := by
  classical
  have hVc : d + 1 ≤ V.card := hFcard ▸ Finset.card_le_card (mem_simplex.mp (hK.le_simplex hFK)).2
  rw [isFullOn_iff]
  refine le_antisymm (skeleton_mono hK.le_simplex le_rfl) fun σ hσ ↦ ?_
  obtain ⟨hσsim, hσc⟩ := mem_skeleton.mp hσ; obtain ⟨hσne, hσV⟩ := mem_simplex.mp hσsim
  obtain ⟨G, hσG, hGV, hGc⟩ := Finset.exists_subsuperset_card_eq hσV hσc hVc
  have hGK := mem_of_isShifted_of_forall_lt hK (F \ G).card F G rfl hFK hGV
    (hGc.trans hFcard.symm) fun x hx y hy ↦
    hFtop x (Finset.mem_sdiff.mp hx).1 y (hGV (Finset.mem_sdiff.mp hy).1)
      (Finset.mem_sdiff.mp hy).2
  exact mem_skeleton.mpr ⟨(K.isRelLowerSet_faces hGK).2 hσG hσne, hσc⟩

private lemma exists_shift_mem_deletion_of_shifted {K : PreAbstractSimplicialComplex ι}
    {V W : Finset ι} (hKs : K.IsShifted V) (hKW : K ≤ simplex W) (hWnotK : W ∉ K)
    (hWV : W ⊆ V) {v : ι} (hvmax : ∀ x ∈ W, x ≤ v) {τ : Finset ι} (hτK : τ ∈ K)
    (hvτ : v ∈ τ) : ∃ y ∈ W, y ∉ τ ∧ y < v ∧
      insert y (τ.erase v) ∈ PreAbstractSimplicialComplex.deletion K {v} := by
  obtain ⟨y, hyW, hyτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨(mem_simplex.mp (hKW hτK)).2, fun heq ↦ hWnotK (heq ▸ hτK)⟩)
  have hylt : y < v := lt_of_le_of_ne (hvmax y hyW) fun h ↦ hyτ (h ▸ hvτ)
  refine ⟨y, hyW, hyτ, hylt, mem_deletion.mpr ⟨(isShifted_iff.mp hKs).2 τ hτK v hvτ y
    (hWV hyW) hylt, Finset.singleton_subset_iff.not.mpr fun hm ↦ ?_⟩⟩
  rcases Finset.mem_insert.mp hm with rfl | h_er
  · exact hylt.ne rfl
  · exact Finset.notMem_erase v τ h_er

/-- Every finite pure shifted precomplex is vertex decomposable. -/
theorem IsShifted.isVertexDecomposable {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} (hKp : K.IsPure d) (hKs : K.IsShifted V) : K.IsVertexDecomposable := by
  classical
  suffices ∀ (n : ℕ) (V : Finset ι) (K : PreAbstractSimplicialComplex ι) (d : ℕ),
      V.card ≤ n → K.IsPure d → K.IsShifted V → K.IsVertexDecomposable from
    this V.card V K d le_rfl hKp hKs
  intro n; induction n with
  | zero =>
    intro V K d hV _ hKs
    obtain rfl : V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hV)
    obtain rfl : K = ⊥ := eq_bot_iff.mpr fun σ hσ ↦ by simpa using hKs.le_simplex hσ
    exact isVertexDecomposable_bot
  | succ n ih =>
    intro V K d hV hKp hKs
    by_cases hKne : K = ⊥
    · subst hKne; exact isVertexDecomposable_bot
    · let W : Finset ι := V.filter (· ∈ K.vertices)
      have hWne : W.Nonempty := by
        obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hKne)
        obtain ⟨v, hvσ⟩ := (K.isRelLowerSet_faces hσ).1
        exact ⟨v, Finset.mem_filter.mpr
          ⟨(mem_simplex.mp (hKs.le_simplex hσ)).2 hvσ, mem_vertices_of_mem hσ hvσ⟩⟩
      by_cases hsim : K = simplex W
      · rw [hsim]; exact IsVertexDecomposable.simplex W
      · let v : ι := W.max' hWne; have hvW := Finset.max'_mem W hWne
        have hvV := (Finset.mem_filter.mp hvW).1; have hvK := (Finset.mem_filter.mp hvW).2
        have hKW : K ≤ simplex W := fun σ hσ ↦ mem_simplex.mpr ⟨(K.isRelLowerSet_faces hσ).1,
          fun x hx ↦ Finset.mem_filter.mpr ⟨(mem_simplex.mp (hKs.le_simplex hσ)).2 hx,
            mem_vertices_of_mem hσ hx⟩⟩
        have hWnotK : W ∉ K := fun h ↦ hsim (le_antisymm hKW (simplex_le_iff.mpr fun _ ↦ h))
        have hvmax : ∀ x ∈ W, x ≤ v := fun x hx ↦ Finset.le_max' W x hx
        have hdel_ne : PreAbstractSimplicialComplex.deletion K {v} ≠ ⊥ := fun hbot ↦ by
          obtain ⟨τ, hτK, -, _⟩ := isPure_iff.mp hKp {v} (mem_vertices.mp hvK)
          by_cases hvτ : v ∈ τ
          · obtain ⟨_, _, _, _, hmem⟩ := exists_shift_mem_deletion_of_shifted hKs hKW hWnotK
              (Finset.filter_subset _ V) hvmax hτK hvτ
            exact (hbot ▸ hmem).elim
          · exact (hbot ▸ mem_deletion.mpr ⟨hτK, mt Finset.singleton_subset_iff.mp hvτ⟩).elim
        have hshed : K.IsSheddingVertex v := isSheddingVertex_iff.mpr ⟨hvK, hdel_ne, fun F hF ↦ by
          obtain ⟨hFK, hvF⟩ := mem_deletion.mp hF.prop; by_contra hnotmax
          obtain ⟨τ, hτK, hFτ, hτc⟩ := isPure_iff.mp hKp F hFK
          by_cases hvτ : v ∈ τ
          · obtain ⟨y, _, hyτ, _, hGdel⟩ := exists_shift_mem_deletion_of_shifted hKs hKW hWnotK
              (Finset.filter_subset _ V) hvmax hτK hvτ
            exact hyτ (hFτ (hF.2 hGdel ((Finset.subset_erase.mpr
              ⟨hFτ, mt Finset.singleton_subset_iff.mpr hvF⟩).trans (Finset.subset_insert y _))
              (Finset.mem_insert_self y _)))
          · have hFeq : F = τ := Finset.Subset.antisymm hFτ
              (hF.2 (mem_deletion.mpr ⟨hτK, mt Finset.singleton_subset_iff.mp hvτ⟩) hFτ)
            exact hnotmax ⟨hFK, fun ω hω hFω ↦ (Finset.eq_of_subset_of_card_le hFω
              (by rw [hFeq, hτc]; exact hKp.card_le hω)).symm.le⟩⟩
        have her_le : (V.erase v).card ≤ n := by rw [Finset.card_erase_of_mem hvV]; omega
        exact IsVertexDecomposable.step K v hshed
          (ih (V.erase v) (PreAbstractSimplicialComplex.deletion K {v}) d her_le
            (hKp.deletion_of_isSheddingVertex hshed) (hKs.deletion v))
          (ih (V.erase v) (PreAbstractSimplicialComplex.link K {v}) (d - 1) her_le
            hKp.link (hKs.link v))

end Shifted

/-! ### 3. Reverse-lexicographic minimization (`Finset.Colex`) -/

section RevlexMinMissing

variable {ι : Type*} [LinearOrder ι]

/-- `F` is the revlex-smallest `(d + 1)`-subset of `V` missing from `K`. -/
def IsRevlexMinMissing (K : PreAbstractSimplicialComplex ι) (V : Finset ι) (d : ℕ)
    (F : Finset ι) : Prop :=
  F ⊆ V ∧ F.card = d + 1 ∧ F ∉ K ∧
    ∀ G : Finset ι, G ⊆ V → G.card = d + 1 → G ∉ K → toColex F ≤ toColex G

theorem isRevlexMinMissing_def (K : PreAbstractSimplicialComplex ι) (V : Finset ι) (d : ℕ)
    (F : Finset ι) :
    K.IsRevlexMinMissing V d F ↔ F ⊆ V ∧ F.card = d + 1 ∧ F ∉ K ∧
      ∀ G : Finset ι, G ⊆ V → G.card = d + 1 → G ∉ K → toColex F ≤ toColex G := by rfl

@[simp, grind =]
theorem isRevlexMinMissing_iff {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    {F : Finset ι} :
    K.IsRevlexMinMissing V d F ↔ F ⊆ V ∧ F.card = d + 1 ∧ F ∉ K ∧
      ∀ G : Finset ι, G ⊆ V → G.card = d + 1 → G ∉ K → toColex F ≤ toColex G := by rfl

/-- Uniqueness of the revlex-smallest missing `(d + 1)`-subset of `V`. -/
theorem IsRevlexMinMissing.unique {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    {F₁ F₂ : Finset ι} (h₁ : K.IsRevlexMinMissing V d F₁)
    (h₂ : K.IsRevlexMinMissing V d F₂) : F₁ = F₂ :=
  toColex.injective (le_antisymm (h₁.2.2.2 F₂ h₂.1 h₂.2.1 h₂.2.2.1)
    (h₂.2.2.2 F₁ h₁.1 h₁.2.1 h₁.2.2.1))

/-- Existence and uniqueness of the revlex-smallest missing `(d + 1)`-subset of `V`. -/
theorem existsUnique_isRevlexMinMissing {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} (hex : ∃ G : Finset ι, G ⊆ V ∧ G.card = d + 1 ∧ G ∉ K) :
    ∃! F : Finset ι, K.IsRevlexMinMissing V d F := by
  classical
  let S : Finset (Finset ι) := (V.powersetCard (d + 1)).filter (· ∉ K)
  have hSne : S.Nonempty := let ⟨G, hGV, hGc, hGK⟩ := hex
    ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hGV, hGc⟩, hGK⟩⟩
  obtain ⟨F, hFS, hFmin⟩ := S.exists_min_image toColex hSne
  obtain ⟨hFVc, hFK⟩ := Finset.mem_filter.mp hFS
  obtain ⟨hFV, hFc⟩ := Finset.mem_powersetCard.mp hFVc
  have hF : K.IsRevlexMinMissing V d F := isRevlexMinMissing_iff.mpr ⟨hFV, hFc, hFK, fun G hGV
    hGc hGK ↦ hFmin G (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hGV, hGc⟩, hGK⟩)⟩
  exact ⟨F, hF, fun _ hF' ↦ hF'.unique hF⟩

/-- Existence and uniqueness of the revlex-smallest missing `(d + 1)`-subset for non-full pure
subcomplexes of `simplex V`. -/
theorem existsUnique_isRevlexMinMissing_of_not_isFullOn {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} (hKV : K ≤ simplex V) (hKp : K.IsPure d) (hKne : K ≠ ⊥)
    (hnotfull : ¬ K.IsFullOn V d) : ∃! F : Finset ι, K.IsRevlexMinMissing V d F :=
  existsUnique_isRevlexMinMissing <| by
    by_contra hno; push Not at hno
    exact hnotfull ((isFullOn_iff_forall_mem_of_isPure hKV hKp hKne).mpr hno)

/-- The revlex-smallest `(d + 1)`-subset of `V` missing from `K` (or `∅` if none exists). -/
noncomputable def revlexMinMissing (K : PreAbstractSimplicialComplex ι) (V : Finset ι)
    (d : ℕ) : Finset ι := by
  classical exact if h : ∃ F : Finset ι, K.IsRevlexMinMissing V d F then h.choose else ∅

/-- Specification of `revlexMinMissing`. -/
theorem revlexMinMissing_spec {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hex : ∃ G : Finset ι, G ⊆ V ∧ G.card = d + 1 ∧ G ∉ K) :
    K.IsRevlexMinMissing V d (K.revlexMinMissing V d) := by
  classical
  obtain ⟨F, hF, -⟩ := existsUnique_isRevlexMinMissing hex
  have hexF : ∃ F : Finset ι, K.IsRevlexMinMissing V d F := ⟨F, hF⟩
  simp only [revlexMinMissing, hexF, ↓reduceDIte]; exact hexF.choose_spec

/-- Specification of `revlexMinMissing` for non-full pure subcomplexes of `simplex V`. -/
theorem revlexMinMissing_spec_of_not_isFullOn {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} (hKV : K ≤ simplex V) (hKp : K.IsPure d) (hKne : K ≠ ⊥)
    (hnotfull : ¬ K.IsFullOn V d) : K.IsRevlexMinMissing V d (K.revlexMinMissing V d) := by
  obtain ⟨F, hF, -⟩ := existsUnique_isRevlexMinMissing_of_not_isFullOn hKV hKp hKne hnotfull
  exact revlexMinMissing_spec ⟨F, hF.1, hF.2.1, hF.2.2.1⟩

/-- Uniqueness characterization for `revlexMinMissing`. -/
theorem revlexMinMissing_eq {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    {F : Finset ι} (hF : K.IsRevlexMinMissing V d F) : K.revlexMinMissing V d = F :=
  (revlexMinMissing_spec ⟨F, hF.1, hF.2.1, hF.2.2.1⟩).unique hF

/-- **Max-element revlex invariance**: removing a maximum element `v` of `V` preserves
revlex-minimality of missing subsets avoiding `v`. -/
theorem isRevlexMinMissing_of_erase_max {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} {v : ι} (hvmax : ∀ x ∈ V, x ≤ v) {F : Finset ι}
    (hF : K.IsRevlexMinMissing (V.erase v) d F) : K.IsRevlexMinMissing V d F := by
  refine isRevlexMinMissing_iff.mpr
    ⟨hF.1.trans (Finset.erase_subset v V), hF.2.1, hF.2.2.1, fun G hGV hGc hGK ↦ ?_⟩
  by_cases hvG : v ∈ G
  · exact Finset.Colex.toColex_le_toColex.mpr fun a haF _ ↦ ⟨v, hvG,
      fun h ↦ Finset.notMem_erase v V (hF.1 h), hvmax a (Finset.mem_of_mem_erase (hF.1 haF))⟩
  · exact hF.2.2.2 G (Finset.subset_erase.mpr ⟨hGV, hvG⟩) hGc hGK

/-- Deletion max-element revlex invariance. -/
theorem isRevlexMinMissing_of_deletion_max {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} {v : ι} (hvmax : ∀ x ∈ V, x ≤ v) {F : Finset ι}
    (hF : (deletion K {v}).IsRevlexMinMissing (V.erase v) d F) : K.IsRevlexMinMissing V d F :=
  isRevlexMinMissing_of_erase_max hvmax <| isRevlexMinMissing_iff.mpr
    ⟨hF.1, hF.2.1, fun hFK ↦ hF.2.2.1 (mem_deletion.mpr ⟨hFK, mt Finset.singleton_subset_iff.mp
      fun hmem ↦ Finset.notMem_erase v V (hF.1 hmem)⟩),
    fun G hGV hGc hGK ↦ hF.2.2.2 G hGV hGc fun hGdel ↦ hGK (deletion_le hGdel)⟩

/-- Link revlex invariance when deletion at `v ∈ V` is full in dimension `d + 1`. -/
theorem isRevlexMinMissing_insert_of_link_max {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} {v : ι} (hv : v ∈ V) (hdel : (deletion K {v}).IsFullOn (V.erase v) (d + 1))
    {G : Finset ι} (hG : (link K {v}).IsRevlexMinMissing (V.erase v) d G) :
    K.IsRevlexMinMissing V (d + 1) (insert v G) := by
  have hvG : v ∉ G := fun h ↦ Finset.notMem_erase v V (hG.1 h)
  have hGne : G.Nonempty := Finset.card_pos.mp (by rw [hG.2.1]; omega)
  refine isRevlexMinMissing_iff.mpr
    ⟨Finset.insert_subset hv (hG.1.trans (Finset.erase_subset v V)),
      by rw [Finset.card_insert_of_notMem hvG, hG.2.1],
      fun hins ↦ hG.2.2.1 (mem_link_nonempty.mpr ⟨hGne, Finset.disjoint_singleton_right.mpr hvG,
        by simpa [Finset.union_singleton] using hins⟩), fun H hHV hHc hHK ↦ ?_⟩
  have hvH : v ∈ H := by
    by_contra hvnot; rw [isFullOn_def] at hdel
    exact hHK (deletion_le (hdel ▸ mem_skeleton.mpr ⟨mem_simplex.mpr
      ⟨Finset.card_pos.mp (by omega), Finset.subset_erase.mpr ⟨hHV, hvnot⟩⟩, hHc.le⟩))
  have hHer_lk : H.erase v ∉ link K {v} := fun hmem ↦ hHK <| by
    have hmem' := (mem_link_nonempty.mp hmem).2.2
    rwa [Finset.union_singleton, Finset.insert_erase hvH] at hmem'
  have hGeq : insert v G \ {v} = G := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hx ↦ ⟨Or.inr hx, fun h ↦ hvG (h ▸ hx)⟩⟩
  rw [← Finset.Colex.toColex_sdiff_le_toColex_sdiff (u := {v})
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v G))
    (Finset.singleton_subset_iff.mpr hvH), hGeq, Finset.sdiff_singleton_eq_erase]
  exact hG.2.2.2 (H.erase v) (Finset.erase_subset_erase v hHV)
    (by rw [Finset.card_erase_of_mem hvH, hHc]; omega) hHer_lk

/-- Adding the revlex-smallest missing `(d + 1)`-subset `F` to a pure `d`-dimensional shifted
complex `K` on `V` preserves shiftedness on `V` and purity in dimension `d`. -/
theorem IsShifted.sup_simplex_of_isRevlexMinMissing {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} (hKp : K.IsPure d) (hKs : K.IsShifted V) {F : Finset ι}
    (hF : K.IsRevlexMinMissing V d F) :
    (K ⊔ simplex F).IsShifted V ∧ (K ⊔ simplex F).IsPure d := by
  refine ⟨isShifted_iff.mpr ⟨sup_le hKs.le_simplex (simplex_le_iff.mpr fun _ ↦ mem_simplex.mpr
      ⟨Finset.card_pos.mp (by rw [hF.2.1]; omega), hF.1⟩),
    fun σ hσ x hx y hy hyx ↦ ?_⟩, isPure_sup_simplex_of_card hKp hF.2.1⟩
  rcases mem_sup.mp hσ with hσK | hσF
  · exact mem_sup.mpr (Or.inl ((isShifted_iff.mp hKs).2 σ hσK x hx y hy hyx))
  · have hσsub := (mem_simplex.mp hσF).2; have hxF := hσsub hx
    by_cases hyF : y ∈ F
    · exact mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨Finset.insert_nonempty y _,
        Finset.insert_subset hyF ((Finset.erase_subset x σ).trans hσsub)⟩))
    · let F' := insert y (F.erase x)
      have hF'c : F'.card = d + 1 := by
        rw [Finset.card_insert_of_notMem (fun h ↦ hyF (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hxF, hF.2.1]; have := Finset.card_pos.mpr ⟨x, hxF⟩; omega
      have hlt : toColex F' < toColex F := by
        calc toColex F' = toColex (insert y (F.erase x)) := rfl
          _ < toColex (insert x (F.erase x)) := (Finset.Colex.insert_lt_insert
              (fun h ↦ hyF (Finset.mem_of_mem_erase h)) (Finset.notMem_erase x F)).mpr hyx
          _ = toColex F := by rw [Finset.insert_erase hxF]
      have hF'K : F' ∈ K := by
        by_contra hnot
        exact hlt.not_ge (hF.2.2.2 F' (Finset.insert_subset hy
          ((Finset.erase_subset x F).trans hF.1)) hF'c hnot)
      exact mem_sup.mpr (Or.inl ((K.isRelLowerSet_faces hF'K).2
        (Finset.insert_subset_insert y (Finset.erase_subset_erase x hσsub))
        (Finset.insert_nonempty y _)))

end RevlexMinMissing

/-! ### 4. Decomposing orders, vertex-decomposable extension, and recursive criteria -/

section DecomposingOrder

variable {ι : Type*}

/-- A linear order on `ι` is a **decomposing order** for `K` on `V` in dimension `d` if adjoining
the revlex-smallest missing `(d + 1)`-subset `F` of `V` preserves vertex decomposability. -/
def IsDecomposingOrder [LinearOrder ι] (K : PreAbstractSimplicialComplex ι) (V : Finset ι)
    (d : ℕ) : Prop :=
  ∀ F : Finset ι, K.IsRevlexMinMissing V d F → (K ⊔ simplex F).IsVertexDecomposable

theorem isDecomposingOrder_def [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
    (V : Finset ι) (d : ℕ) :
    K.IsDecomposingOrder V d ↔
      ∀ F : Finset ι, K.IsRevlexMinMissing V d F → (K ⊔ simplex F).IsVertexDecomposable := by rfl

@[simp, grind =]
theorem isDecomposingOrder_iff [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} :
    K.IsDecomposingOrder V d ↔
      ∀ F : Finset ι, K.IsRevlexMinMissing V d F → (K ⊔ simplex F).IsVertexDecomposable := by rfl

/-- `IsRevlexMinMissing` depends only on the restriction of the linear order to `V`. -/
theorem isRevlexMinMissing_congr_on {ord₁ ord₂ : LinearOrder ι} {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} {F : Finset ι}
    (hord : ∀ x ∈ V, ∀ y ∈ V, @LE.le ι ord₁.toLE x y ↔ @LE.le ι ord₂.toLE x y) :
    @IsRevlexMinMissing ι ord₁ K V d F ↔ @IsRevlexMinMissing ι ord₂ K V d F := by
  have hcolex : ∀ ⦃A B : Finset ι⦄, A ⊆ V → B ⊆ V →
      (@LE.le (Colex (Finset ι)) (@Finset.Colex.instLE ι ord₁.toPartialOrder)
        (toColex A) (toColex B) ↔
      @LE.le (Colex (Finset ι)) (@Finset.Colex.instLE ι ord₂.toPartialOrder)
        (toColex A) (toColex B)) := fun A B hAV hBV ↦ by
    rw [@Finset.Colex.toColex_le_toColex ι ord₁.toPartialOrder,
      @Finset.Colex.toColex_le_toColex ι ord₂.toPartialOrder]
    exact forall₂_congr fun a haA ↦ forall_congr' fun _ ↦ exists_congr fun b ↦
      and_congr_right fun hbB ↦ and_congr_right fun _ ↦ hord a (hAV haA) b (hBV hbB)
  exact ⟨fun h ↦ (@isRevlexMinMissing_iff ι ord₂ K V d F).mpr ⟨h.1, h.2.1, h.2.2.1,
      fun G hGV hGc hGK ↦ (hcolex h.1 hGV).mp (h.2.2.2 G hGV hGc hGK)⟩,
    fun h ↦ (@isRevlexMinMissing_iff ι ord₁ K V d F).mpr ⟨h.1, h.2.1, h.2.2.1,
      fun G hGV hGc hGK ↦ (hcolex h.1 hGV).mpr (h.2.2.2 G hGV hGc hGK)⟩⟩

/-- `IsDecomposingOrder` depends only on the restriction of the linear order to `V`. -/
theorem isDecomposingOrder_congr_on {ord₁ ord₂ : LinearOrder ι}
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hord : ∀ x ∈ V, ∀ y ∈ V, @LE.le ι ord₁.toLE x y ↔ @LE.le ι ord₂.toLE x y) :
    @IsDecomposingOrder ι ord₁ K V d ↔ @IsDecomposingOrder ι ord₂ K V d := by
  simp only [@isDecomposingOrder_iff ι ord₁, @isDecomposingOrder_iff ι ord₂]
  exact forall_congr' fun F ↦ imp_congr (isRevlexMinMissing_congr_on hord)
    (isVertexDecomposable_congr_decidable ord₁.toDecidableEq ord₂.toDecidableEq)

/-- Move `v` strictly above all other elements while preserving `ord` on `ι \ {v}`. -/
@[instance_reducible]
def orderWithTop (v : ι) (ord : LinearOrder ι) : LinearOrder ι :=
  let _ : LinearOrder ι := ord
  LinearOrder.lift' (fun x : ι ↦ toLex (decide (x = v), x))
    fun _ _ h ↦ congrArg Prod.snd (toLex.injective h)

@[simp]
theorem orderWithTop_le_iff (v : ι) (ord : LinearOrder ι) (x y : ι) :
    @LE.le ι (orderWithTop v ord).toLE x y ↔ y = v ∨ (x ≠ v ∧ @LE.le ι ord.toLE x y) := by
  let _ : LinearOrder ι := ord
  change toLex (decide (x = v), x) ≤ toLex (decide (y = v), y) ↔ _
  rw [Prod.Lex.toLex_le_toLex]; by_cases hxv : x = v <;> by_cases hyv : y = v <;> simp [hxv, hyv]

@[simp]
theorem orderWithTop_lt_iff (v : ι) (ord : LinearOrder ι) (x y : ι) :
    @LT.lt ι (orderWithTop v ord).toLT x y ↔ x ≠ v ∧ (y = v ∨ @LT.lt ι ord.toLT x y) := by
  let _ : LinearOrder ι := ord
  change toLex (decide (x = v), x) < toLex (decide (y = v), y) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]; by_cases hxv : x = v <;> by_cases hyv : y = v <;> simp [hxv, hyv]

/-- Every element `x` is `≤ v` in `orderWithTop v ord`. -/
theorem orderWithTop_le_top (v : ι) (ord : LinearOrder ι) (x : ι) :
    @LE.le ι (orderWithTop v ord).toLE x v := (orderWithTop_le_iff v ord x v).mpr (Or.inl rfl)

/-- Place every element of `W` strictly above every element outside `W`. -/
@[instance_reducible]
def orderPartitionTop (W : Finset ι) (ord : LinearOrder ι) : LinearOrder ι :=
  let _ : LinearOrder ι := ord
  LinearOrder.lift' (fun x : ι ↦ toLex (decide (x ∈ W), x))
    fun _ _ h ↦ congrArg Prod.snd (toLex.injective h)

@[simp]
theorem orderPartitionTop_le_iff (W : Finset ι) (ord : LinearOrder ι) (x y : ι) :
    @LE.le ι (orderPartitionTop W ord).toLE x y ↔
      (x ∉ W ∧ y ∈ W) ∨ ((x ∈ W ↔ y ∈ W) ∧ @LE.le ι ord.toLE x y) := by
  let _ : LinearOrder ι := ord
  change toLex (decide (x ∈ W), x) ≤ toLex (decide (y ∈ W), y) ↔ _
  rw [Prod.Lex.toLex_le_toLex]; by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> simp [hx, hy]

@[simp]
theorem orderPartitionTop_lt_iff (W : Finset ι) (ord : LinearOrder ι) (x y : ι) :
    @LT.lt ι (orderPartitionTop W ord).toLT x y ↔
      (x ∉ W ∧ y ∈ W) ∨ ((x ∈ W ↔ y ∈ W) ∧ @LT.lt ι ord.toLT x y) := by
  let _ : LinearOrder ι := ord
  change toLex (decide (x ∈ W), x) < toLex (decide (y ∈ W), y) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]; by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> simp [hx, hy]

private lemma isDecomposingOrder_orderWithTop_erase [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ} {v : ι}
    (ord₁ : LinearOrder ι) (h : @IsDecomposingOrder ι ord₁ K (V.erase v) d) :
    @IsDecomposingOrder ι (orderWithTop v ord₁) K (V.erase v) d :=
  (isDecomposingOrder_congr_on fun x hx y hy ↦ by
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx; have hyv : y ≠ v := Finset.ne_of_mem_erase hy
    rw [orderWithTop_le_iff]; simp [hxv, hyv]).mp h

section RecursiveCriteria

variable [LinearOrder ι]

/-- Every linear order is a decomposing order when `K` is already full on `V`. -/
theorem isDecomposingOrder_of_isFullOn {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hfull : K.IsFullOn V d) : K.IsDecomposingOrder V d := fun _ hF ↦ by
  exfalso; apply hF.2.2.1; rw [isFullOn_def] at hfull
  exact hfull ▸ mem_skeleton.mpr ⟨mem_simplex.mpr
    ⟨Finset.card_pos.mp (by rw [hF.2.1]; omega), hF.1⟩, hF.2.1.le⟩

/-- **Recursive criterion (4)**: `K` is full on its active vertices in `V` and every loop in `V`
lies strictly above every active vertex in `V`. -/
theorem isDecomposingOrder_of_isFullOn_activeVertices {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} (hKne : K ≠ ⊥) (hKp : K.IsPure d)
    (hfull : K.IsFullOn (@Finset.filter ι (· ∈ K.vertices) (Classical.decPred _) V) d)
    (horder : ∀ a ∈ V, a ∈ K.vertices → ∀ ℓ ∈ V, ℓ ∉ K.vertices → a < ℓ) :
    K.IsDecomposingOrder V d := by
  classical
  let W : Finset ι := @Finset.filter ι (· ∈ K.vertices) (Classical.decPred _) V
  have hKW : K ≤ simplex W := hfull.le_simplex
  have hWcard := isPure_le_card_of_le_simplex_of_ne_bot hKW hKp hKne
  intro F hF
  have hFL_ne : (F \ W).Nonempty := Finset.sdiff_nonempty.mpr fun hFW ↦ hF.2.2.1 (by
    rw [isFullOn_def] at hfull
    exact hfull ▸ mem_skeleton.mpr ⟨mem_simplex.mpr
      ⟨Finset.card_pos.mp (by rw [hF.2.1]; omega), hFW⟩, hF.2.1.le⟩)
  have hFL_card : (F \ W).card = 1 := by
    by_contra hne
    have hge2 : 2 ≤ (F \ W).card := by have := Finset.card_pos.mpr hFL_ne; omega
    have hFW_lt : (F ∩ W).card < W.card := by
      have := Finset.card_sdiff_add_card_inter F W; rw [hF.2.1] at this; omega
    obtain ⟨a, haW, haF⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_right, fun heq ↦ by rw [heq] at hFW_lt; exact lt_irrefl _ hFW_lt⟩)
    have haF' : a ∉ F := fun h ↦ haF (Finset.mem_inter.mpr ⟨h, haW⟩)
    obtain ⟨ℓ, hℓ⟩ := hFL_ne
    have hℓF := (Finset.mem_sdiff.mp hℓ).1; have hℓW := (Finset.mem_sdiff.mp hℓ).2
    let F' := insert a (F.erase ℓ)
    have hF'notK : F' ∉ K := fun hmem ↦ by
      obtain ⟨ℓ', hℓ'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hℓ]; omega :
        0 < ((F \ W).erase ℓ).card)
      have hℓ'FW := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hℓ')
      exact hℓ'FW.2 ((mem_simplex.mp (hKW hmem)).2 (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hℓ').1, hℓ'FW.1⟩)))
    have hlt : toColex F' < toColex F := by
      calc toColex F' = toColex (insert a (F.erase ℓ)) := rfl
        _ < toColex (insert ℓ (F.erase ℓ)) := (Finset.Colex.insert_lt_insert
            (fun h ↦ haF' (Finset.mem_of_mem_erase h)) (Finset.notMem_erase ℓ F)).mpr
            (horder a (Finset.mem_filter.mp haW).1 (Finset.mem_filter.mp haW).2 ℓ (hF.1 hℓF)
              fun h ↦ hℓW (Finset.mem_filter.mpr ⟨hF.1 hℓF, h⟩))
        _ = toColex F := by rw [Finset.insert_erase hℓF]
    exact hlt.not_ge (hF.2.2.2 F' (Finset.insert_subset (Finset.mem_filter.mp haW).1
      ((Finset.erase_subset ℓ F).trans hF.1)) (by rw [Finset.card_insert_of_notMem
        (fun h ↦ haF' (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hℓF, hF.2.1]; omega)
      hF'notK)
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hFL_card
  have hvFW : v ∈ F \ W := hv_eq ▸ Finset.mem_singleton_self v
  have hvF := (Finset.mem_sdiff.mp hvFW).1; have hvW := (Finset.mem_sdiff.mp hvFW).2
  have hFerW : F.erase v ⊆ W := fun x hx ↦ by
    by_contra hxW
    have hxFW : x ∈ F \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hxW⟩
    rw [hv_eq, Finset.mem_singleton] at hxFW; exact Finset.ne_of_mem_erase hx hxFW
  let K' := K ⊔ simplex F
  have hdel_eq : deletion K' {v} = K := SetLike.ext fun σ ↦ by
    rw [mem_deletion, mem_sup, mem_simplex, Finset.singleton_subset_iff]
    refine ⟨fun ⟨h, hvσ⟩ ↦ h.elim id fun ⟨hne, hσF⟩ ↦ ?_,
      fun hσK ↦ ⟨Or.inl hσK, fun hvσ ↦ hvW ((mem_simplex.mp (hKW hσK)).2 hvσ)⟩⟩
    rw [isFullOn_def] at hfull
    exact hfull ▸ mem_skeleton.mpr ⟨mem_simplex.mpr
      ⟨hne, (Finset.subset_erase.mpr ⟨hσF, hvσ⟩).trans hFerW⟩,
      (Finset.card_le_card hσF).trans hF.2.1.le⟩
  have hlk_eq : link K' {v} = simplex (F.erase v) := SetLike.ext fun σ ↦ by
    rw [mem_link_nonempty, mem_sup, mem_simplex, mem_simplex]
    refine ⟨fun ⟨hne, hdis, h⟩ ↦ h.elim
      (fun hK ↦ absurd ((mem_simplex.mp (hKW hK)).2 (Finset.mem_union_right _
        (Finset.mem_singleton_self v))) hvW)
      fun ⟨_, hF'⟩ ↦ ⟨hne, Finset.subset_erase.mpr
        ⟨Finset.subset_union_left.trans hF', Finset.disjoint_singleton_right.mp hdis⟩⟩,
      fun ⟨hne, hσFer⟩ ↦ ⟨hne, Finset.disjoint_singleton_right.mpr
        (fun h ↦ Finset.notMem_erase v F (hσFer h)), Or.inr ⟨Finset.union_nonempty.mpr (Or.inl hne),
          Finset.union_subset (hσFer.trans (Finset.erase_subset v F))
            (Finset.singleton_subset_iff.mpr hvF)⟩⟩⟩
  have hshed : K'.IsSheddingVertex v := isSheddingVertex_of_maximal_deletion_card
    (mem_vertices.mpr (mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨Finset.singleton_nonempty v,
      Finset.singleton_subset_iff.mpr hvF⟩)))) (hdel_eq ▸ hKne)
    (isPure_sup_simplex_of_card hKp hF.2.1) fun H hH ↦ hKp.card_eq_of_maximal (hdel_eq ▸ hH)
  exact IsVertexDecomposable.step K' v hshed (hdel_eq ▸ hfull.isShifted.isVertexDecomposable hKp)
    (hlk_eq ▸ IsVertexDecomposable.simplex (F.erase v))

/-- **Recursive criterion (1)**: `v ∈ V` is maximal in `V` and is a loop (`{v} ∉ K`), and
`ord` restricts to a decomposing order on `V.erase v`. -/
theorem isDecomposingOrder_of_loop_max {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ simplex V) (hKne : K ≠ ⊥) (hKp : K.IsPure d) {v : ι} (_hv : v ∈ V)
    (hvmax : ∀ x ∈ V, x ≤ v) (hvloop : ({v} : Finset ι) ∉ K)
    (hdo : K.IsDecomposingOrder (V.erase v) d) : K.IsDecomposingOrder V d := by
  by_cases hfull_er : K.IsFullOn (V.erase v) d
  · have hW : @Finset.filter ι (· ∈ K.vertices) (Classical.decPred _) V = V.erase v := by
      ext x
      simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_erase, mem_vertices]
      refine ⟨fun ⟨hxV, hxK⟩ ↦ ⟨fun hxv ↦ hvloop (hxv ▸ hxK), hxV⟩, fun ⟨hne, hxV⟩ ↦ ⟨hxV, ?_⟩⟩
      rw [isFullOn_def] at hfull_er
      exact hfull_er ▸ mem_skeleton.mpr ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty x,
        Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, hxV⟩)⟩, by simp⟩
    refine isDecomposingOrder_of_isFullOn_activeVertices hKne hKp (hW ▸ hfull_er)
      fun a haV haK ℓ hℓV hℓK ↦ ?_
    have hℓeq : ℓ = v := by
      by_contra hne
      have hℓer : ℓ ∈ V.erase v := Finset.mem_erase.mpr ⟨hne, hℓV⟩
      rw [← hW, @Finset.mem_filter _ _ (Classical.decPred _)] at hℓer; exact hℓK hℓer.2
    exact hℓeq ▸ lt_of_le_of_ne (hvmax a haV) fun heq ↦ hvloop (heq ▸ mem_vertices.mp haK)
  · obtain ⟨F₀, hF₀, -⟩ := existsUnique_isRevlexMinMissing_of_not_isFullOn
      (le_simplex_erase_of_singleton_notMem hKV hvloop) hKp hKne hfull_er
    have hF₀V := isRevlexMinMissing_of_erase_max hvmax hF₀
    exact fun F hF ↦ (hF.unique hF₀V) ▸ hdo F₀ hF₀

/-- **Recursive criterion (2)**: `v ∈ V` is maximal in `V` and is a decomposing vertex of `K`,
`deletion K {v}` is not full on `V.erase v`, and `ord` restricts to a decomposing order for
`deletion K {v}` on `V.erase v`. -/
theorem isDecomposingOrder_of_deletion_not_isFullOn {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} (hKV : K ≤ simplex V) (hKp : K.IsPure d) {v : ι}
    (hvmax : ∀ x ∈ V, x ≤ v) (hvdec : K.IsDecomposingVertex v)
    (hnotfull : ¬ (deletion K {v}).IsFullOn (V.erase v) d)
    (hdel_do : (deletion K {v}).IsDecomposingOrder (V.erase v) d) :
    K.IsDecomposingOrder V d := by
  obtain ⟨hshed, _, hlk_vd⟩ := isDecomposingVertex_iff.mp hvdec
  have hdel_p := hKp.deletion_of_isSheddingVertex hshed
  obtain ⟨F₀, hF₀, -⟩ := existsUnique_isRevlexMinMissing_of_not_isFullOn
    (deletion_le_simplex_erase hKV v) hdel_p hshed.deletion_ne_bot hnotfull
  have hF₀V := isRevlexMinMissing_of_deletion_max hvmax hF₀
  intro F hF; rw [hF.unique hF₀V]; let K' := K ⊔ simplex F₀
  have hvF₀ : v ∉ F₀ := fun h ↦ Finset.notMem_erase v V (hF₀.1 h)
  have hdel_eq : deletion K' {v} = deletion K {v} ⊔ simplex F₀ := SetLike.ext fun σ ↦ by
    rw [mem_deletion, mem_sup, mem_sup, mem_deletion, mem_simplex, Finset.singleton_subset_iff]
    exact ⟨fun ⟨h, hvσ⟩ ↦ h.elim (fun hK ↦ Or.inl ⟨hK, hvσ⟩) Or.inr, fun h ↦ h.elim
      (fun ⟨hK, hvσ⟩ ↦ ⟨Or.inl hK, hvσ⟩)
      fun ⟨hne, hF⟩ ↦ ⟨Or.inr ⟨hne, hF⟩, fun hvσ ↦ hvF₀ (hF hvσ)⟩⟩
  have hlk_eq : link K' {v} = link K {v} := SetLike.ext fun σ ↦ by
    rw [mem_link_nonempty, mem_link_nonempty, mem_sup, mem_simplex]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id fun ⟨_, hs⟩ ↦
      absurd (hs (Finset.mem_union_right σ (Finset.mem_singleton_self v))) hvF₀, Or.inl⟩
  have hshed' : K'.IsSheddingVertex v := isSheddingVertex_of_maximal_deletion_card
    (mem_vertices.mpr (mem_sup.mpr (Or.inl (mem_vertices.mp hshed.mem_vertices))))
    (by rw [hdel_eq]; intro hbot
        exact (hbot ▸ mem_sup.mpr (Or.inr (self_mem_simplex.mpr
          (Finset.card_pos.mp (by rw [hF₀.2.1]; omega))))).elim)
    (isPure_sup_simplex_of_card hKp hF₀.2.1)
    fun H hH ↦ (isPure_sup_simplex_of_card hdel_p hF₀.2.1).card_eq_of_maximal (hdel_eq ▸ hH)
  exact IsVertexDecomposable.step K' v hshed' (hdel_eq ▸ hdel_do F₀ hF₀) (hlk_eq ▸ hlk_vd)

/-- **Recursive criterion (3)** (successor dimension): `deletion K {v}` is full on `V.erase v` in
dimension `d + 1` and `ord` restricts to a decomposing order for `link K {v}` on `V.erase v`. -/
theorem isDecomposingOrder_of_deletion_isFullOn_succ {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} (hKV : K ≤ simplex V) (hKne : K ≠ ⊥) (hKp : K.IsPure (d + 1))
    {v : ι} (hv : v ∈ V) (hvdec : K.IsDecomposingVertex v)
    (hdel_full : (deletion K {v}).IsFullOn (V.erase v) (d + 1))
    (hlk_do : (link K {v}).IsDecomposingOrder (V.erase v) d) :
    K.IsDecomposingOrder V (d + 1) := by
  obtain ⟨hshed, hdel_vd, _⟩ := isDecomposingVertex_iff.mp hvdec
  by_cases hlk_full : (link K {v}).IsFullOn (V.erase v) d
  · exact isDecomposingOrder_of_isFullOn
      (isFullOn_of_deletion_of_link_of_ne_bot hKV hKp hKne hv hdel_full hlk_full)
  · have hlk_p : (link K {v}).IsPure d := by simpa using hKp.link (σ := {v})
    have hlk_ne : link K {v} ≠ ⊥ :=
      (hKp.link_eq_bot_iff (mem_vertices.mp hshed.mem_vertices)).not.mpr (by simp)
    obtain ⟨G₀, hG₀, -⟩ := existsUnique_isRevlexMinMissing_of_not_isFullOn
      (link_le_simplex_erase hKV v) hlk_p hlk_ne hlk_full
    have hins := isRevlexMinMissing_insert_of_link_max hv hdel_full hG₀
    intro F hF; rw [hF.unique hins]; let K' := K ⊔ simplex (insert v G₀)
    have hvG₀ : v ∉ G₀ := fun h ↦ Finset.notMem_erase v V (hG₀.1 h)
    have hdel_eq : deletion K' {v} = deletion K {v} := SetLike.ext fun σ ↦ by
      rw [mem_deletion, mem_sup, mem_deletion, mem_simplex, Finset.singleton_subset_iff]
      refine ⟨fun ⟨h, hvσ⟩ ↦ h.elim (fun hK ↦ ⟨hK, hvσ⟩) fun ⟨hne, hσins⟩ ↦ ?_,
        fun ⟨hK, hvσ⟩ ↦ ⟨Or.inl hK, hvσ⟩⟩
      have hσG : σ ⊆ G₀ := fun x hx ↦
        (Finset.mem_insert.mp (hσins hx)).resolve_left fun hxv ↦ hvσ (hxv ▸ hx)
      rw [isFullOn_def] at hdel_full
      have hdel_mem : σ ∈ deletion K {v} := hdel_full ▸ mem_skeleton.mpr ⟨mem_simplex.mpr
        ⟨hne, hσG.trans hG₀.1⟩, (Finset.card_le_card hσG).trans (by rw [hG₀.2.1]; omega)⟩
      exact ⟨deletion_le hdel_mem, fun hv ↦ (mem_deletion.mp hdel_mem).2
        (Finset.singleton_subset_iff.mpr hv)⟩
    have hlk_eq : link K' {v} = link K {v} ⊔ simplex G₀ := SetLike.ext fun σ ↦ by
      rw [mem_sup, mem_link_nonempty, mem_link_nonempty, mem_sup, mem_simplex, mem_simplex]
      refine ⟨fun ⟨hne, hdis, h⟩ ↦ h.elim (fun hK ↦ Or.inl ⟨hne, hdis, hK⟩) fun ⟨_, hσins⟩ ↦
        Or.inr ⟨hne, fun x hx ↦
          (Finset.mem_insert.mp (hσins (Finset.mem_union_left {v} hx))).resolve_left
            fun hxv ↦ Finset.disjoint_singleton_right.mp hdis (hxv ▸ hx)⟩,
        fun h ↦ h.elim (fun ⟨hne, hdis, hK⟩ ↦ ⟨hne, hdis, Or.inl hK⟩) fun ⟨hne, hG⟩ ↦
          ⟨hne, Finset.disjoint_singleton_right.mpr (fun h ↦ hvG₀ (hG h)),
            Or.inr ⟨Finset.union_nonempty.mpr (Or.inl hne), Finset.union_subset
              (hG.trans (Finset.subset_insert v G₀))
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v G₀))⟩⟩⟩
    have hshed' : K'.IsSheddingVertex v := isSheddingVertex_of_maximal_deletion_card
      (mem_vertices.mpr (mem_sup.mpr (Or.inl (mem_vertices.mp hshed.mem_vertices))))
      (hdel_eq ▸ hshed.deletion_ne_bot)
      (isPure_sup_simplex_of_card hKp (by rw [Finset.card_insert_of_notMem hvG₀, hG₀.2.1]))
      fun H hH ↦ hKp.card_eq_of_maximal (hshed.maximal_of_maximal_deletion (hdel_eq ▸ hH))
    exact IsVertexDecomposable.step K' v hshed' (hdel_eq ▸ hdel_vd) (hlk_eq ▸ hlk_do G₀ hG₀)

/-- **Recursive criterion (3)** (general dimension `d`). -/
theorem isDecomposingOrder_of_deletion_isFullOn {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} (hKV : K ≤ simplex V) (hKne : K ≠ ⊥) (hKp : K.IsPure d) {v : ι} (hv : v ∈ V)
    (hvdec : K.IsDecomposingVertex v) (hdel_full : (deletion K {v}).IsFullOn (V.erase v) d)
    (hlk_do : ∀ d' : ℕ, d = d' + 1 → (link K {v}).IsDecomposingOrder (V.erase v) d') :
    K.IsDecomposingOrder V d := by
  cases d with
  | zero =>
    exact isDecomposingOrder_of_isFullOn (isFullOn_zero_of_deletion hKV hKp
      (isDecomposingVertex_iff.mp hvdec).1.mem_vertices hdel_full)
  | succ d' =>
    exact isDecomposingOrder_of_deletion_isFullOn_succ hKV hKne hKp hv hvdec hdel_full
      (hlk_do d' rfl)

/-- Bundled recursive decomposing-order criteria combining loop-removal, deletion-splitting,
link-splitting, and active-vertex fullness criteria. -/
theorem isDecomposingOrder_of_recursive_criteria {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} (hKV : K ≤ simplex V) (hKne : K ≠ ⊥) (hKp : K.IsPure d)
    (hcrit :
      (∃ v ∈ V, (∀ x ∈ V, x ≤ v) ∧ ({v} : Finset ι) ∉ K ∧
        K.IsDecomposingOrder (V.erase v) d) ∨
      (∃ v ∈ V, (∀ x ∈ V, x ≤ v) ∧ K.IsDecomposingVertex v ∧
        ¬ (deletion K {v}).IsFullOn (V.erase v) d ∧
        (deletion K {v}).IsDecomposingOrder (V.erase v) d) ∨
      (∃ v ∈ V, (∀ x ∈ V, x ≤ v) ∧ K.IsDecomposingVertex v ∧
        (deletion K {v}).IsFullOn (V.erase v) d ∧
        (∀ d' : ℕ, d = d' + 1 → (link K {v}).IsDecomposingOrder (V.erase v) d')) ∨
      (K.IsFullOn (@Finset.filter ι (· ∈ K.vertices) (Classical.decPred _) V) d ∧
        ∀ a ∈ V, a ∈ K.vertices → ∀ ℓ ∈ V, ℓ ∉ K.vertices → a < ℓ)) :
    K.IsDecomposingOrder V d := by
  rcases hcrit with ⟨v, hv, hvmax, hvloop, hdo⟩ |
      ⟨v, hv, hvmax, hvdec, hnotfull, hdel⟩ |
      ⟨v, hv, _, hvdec, hdel, hlk⟩ | ⟨hfull, hord⟩
  · exact isDecomposingOrder_of_loop_max hKV hKne hKp hv hvmax hvloop hdo
  · exact isDecomposingOrder_of_deletion_not_isFullOn hKV hKp hvmax hvdec hnotfull hdel
  · exact isDecomposingOrder_of_deletion_isFullOn hKV hKne hKp hv hvdec hdel hlk
  · exact isDecomposingOrder_of_isFullOn_activeVertices hKne hKp hfull hord

end RecursiveCriteria

private lemma exists_ord_partitionTop_of_isFullOn_active {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ} (hKne : K ≠ ⊥) (hKp : K.IsPure d)
    (hKW : K.IsFullOn (@Finset.filter ι (· ∈ K.vertices) (Classical.decPred _) V) d) :
    ∃ (ord : LinearOrder ι), @IsDecomposingOrder ι ord K V d := by
  classical
  let ord₀ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let W : Finset ι := @Finset.filter ι (· ∈ K.vertices) (Classical.decPred _) V
  let S : Finset ι := @Finset.filter ι (· ∉ W) (Classical.decPred _) V
  let ord := orderPartitionTop S ord₀
  refine ⟨ord, @isDecomposingOrder_of_isFullOn_activeVertices ι ord K V d hKne hKp hKW
    fun a haV haK ℓ hℓV hℓK ↦ ?_⟩
  have h1 : a ∉ S := fun h ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨haV, haK⟩)
  have h2 : ℓ ∈ S := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨hℓV, fun h ↦ hℓK ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2⟩
  exact (orderPartitionTop_lt_iff S ord₀ a ℓ).mpr (Or.inl ⟨h1, h2⟩)

/-- **Vertex-decomposable extension theorem**: if `K ≤ simplex V`, `K ≠ ⊥`, `K.IsPure d`, and
`K.IsVertexDecomposable`, then either `K` is full on `V` in dimension `d`, or there exists a linear
order on `ι` that is a decomposing order for `K` on `V` in dimension `d`. -/
theorem IsVertexDecomposable.isFullOn_or_exists_isDecomposingOrder [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ _root_.PreAbstractSimplicialComplex.simplex V) (hKne : K ≠ ⊥) (hKp : K.IsPure d)
    (hvd : K.IsVertexDecomposable) :
    K.IsFullOn V d ∨ ∃ (ord : LinearOrder ι), @IsDecomposingOrder ι ord K V d := by
  let dec₀ : DecidableEq ι := inferInstance; classical
  suffices ∀ (d n : ℕ) (V : Finset ι) (K : PreAbstractSimplicialComplex ι),
      V.card ≤ n → K ≤ _root_.PreAbstractSimplicialComplex.simplex V → K ≠ ⊥ → K.IsPure d →
      K.IsVertexDecomposable →
      K.IsFullOn V d ∨ ∃ (ord : LinearOrder ι), @IsDecomposingOrder ι ord K V d from
    this d V.card V K le_rfl hKV hKne hKp hvd
  intro d'; induction d' with
  | zero =>
    intro n V K _ hKV hKne hKp _
    by_cases hfull : K.IsFullOn V 0
    · exact Or.inl hfull
    · refine Or.inr (exists_ord_partitionTop_of_isFullOn_active hKne hKp ?_); rw [isFullOn_iff]
      refine le_antisymm (fun σ hσ ↦ mem_skeleton.mpr ⟨mem_simplex.mpr
        ⟨(K.isRelLowerSet_faces hσ).1, fun x hx ↦ (@Finset.mem_filter _ _ (Classical.decPred _)
          _ _).mpr ⟨(mem_simplex.mp (hKV hσ)).2 hx, mem_vertices_of_mem hσ hx⟩⟩,
        hKp.card_le hσ⟩) fun σ hσ ↦ ?_
      obtain ⟨hσsim, hσc⟩ := mem_skeleton.mp hσ; obtain ⟨hσne, hσW⟩ := mem_simplex.mp hσsim
      have hc : σ.card = 1 := by have := Finset.card_pos.mpr hσne; omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      exact mem_vertices.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
        (hσW (Finset.mem_singleton_self x))).2
  | succ d' ih_d =>
    intro n; induction n with
    | zero =>
      intro V K hV hKV hKne _ _
      obtain rfl : V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hV)
      exact absurd (eq_bot_iff.mpr fun σ hσ ↦ by simpa using hKV hσ) hKne
    | succ n ih_n =>
      intro V K hV hKV hKne hKp hvd
      by_cases hfull : K.IsFullOn V (d' + 1)
      · exact Or.inl hfull
      · right; let ord₀ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
        by_cases hKW : K.IsFullOn (@Finset.filter ι (· ∈ K.vertices) (Classical.decPred _) V)
            (d' + 1)
        · exact exists_ord_partitionTop_of_isFullOn_active hKne hKp hKW
        · by_cases hloop : ∃ v ∈ V, v ∉ K.vertices
          · obtain ⟨v, hvV, hvnot⟩ := hloop
            have hvloop : ({v} : Finset ι) ∉ K := fun h ↦ hvnot (mem_vertices.mpr h)
            have her_le : (V.erase v).card ≤ n := by rw [Finset.card_erase_of_mem hvV]; omega
            obtain ⟨ord₁, hdo₁⟩ : ∃ ord₁, @IsDecomposingOrder ι ord₁ K (V.erase v) (d' + 1) := by
              rcases ih_n (V.erase v) K her_le (le_simplex_erase_of_singleton_notMem hKV hvloop)
                  hKne hKp hvd with hfull_er | ⟨ord₁, hdo₁⟩
              · exact ⟨ord₀, @isDecomposingOrder_of_isFullOn ι ord₀ K (V.erase v) (d' + 1) hfull_er⟩
              · exact ⟨ord₁, hdo₁⟩
            let ord := orderWithTop v ord₁
            have her_eq := finset_erase_congr_decidable dec₀ ord.toDecidableEq V v
            exact ⟨ord, @isDecomposingOrder_of_loop_max ι ord K V (d' + 1) hKV hKne hKp v hvV
              (fun x _ ↦ orderWithTop_le_top v ord₁ x) hvloop
              (her_eq ▸ isDecomposingOrder_orderWithTop_erase ord₁ hdo₁)⟩
          · push Not at hloop
            have hnot_sim : ¬ ∃ U : Finset ι,
                K = _root_.PreAbstractSimplicialComplex.simplex U := by
              rintro ⟨U, rfl⟩; apply hfull
              have hUeq : U = V := Finset.Subset.antisymm (simplex_le_simplex_iff.mp hKV)
                fun x hxV ↦ (mem_simplex.mp (mem_vertices.mp (hloop x hxV))).2
                  (Finset.mem_singleton_self x)
              rw [hUeq] at hKne hKp ⊢
              have hVne : V.Nonempty := by
                by_contra hVemp
                rw [Finset.not_nonempty_iff_eq_empty.mp hVemp, simplex_empty] at hKne
                exact hKne rfl
              have hVc := hKp.card_eq_of_maximal ⟨self_mem_simplex.mpr hVne,
                fun τ hτ _ ↦ (mem_simplex.mp hτ).2⟩
              rw [isFullOn_iff, eq_comm, skeleton_eq_self_iff]
              exact fun σ hσ ↦ (Finset.card_le_card (mem_simplex.mp hσ).2).trans_eq hVc
            obtain ⟨v, hvdec⟩ := (isVertexDecomposable_iff.mp hvd).resolve_left hnot_sim
            obtain ⟨hshed, hdel_vd, hlk_vd⟩ := isDecomposingVertex_iff.mp hvdec
            have hvV : v ∈ V := (mem_simplex.mp (hKV (mem_vertices.mp hshed.mem_vertices))).2
              (Finset.mem_singleton_self v)
            have her_le : (V.erase v).card ≤ n := by rw [Finset.card_erase_of_mem hvV]; omega
            have hdel_p := hKp.deletion_of_isSheddingVertex hshed
            by_cases hdel_full : (deletion K {v}).IsFullOn (V.erase v) (d' + 1)
            · have hlk_p : (link K {v}).IsPure d' := by simpa using hKp.link (σ := {v})
              have hlk_ne : link K {v} ≠ ⊥ :=
                (hKp.link_eq_bot_iff (mem_vertices.mp hshed.mem_vertices)).not.mpr (by simp)
              rcases ih_d (V.erase v).card (V.erase v) (link K {v}) le_rfl
                  (link_le_simplex_erase hKV v) hlk_ne hlk_p hlk_vd with hlk_full | ⟨ord₁, hlk_do⟩
              · exact absurd (isFullOn_of_deletion_of_link_of_ne_bot hKV hKp hKne hvV hdel_full
                  hlk_full) hfull
              · let ord := orderWithTop v ord₁
                have her_eq := finset_erase_congr_decidable dec₀ ord.toDecidableEq V v
                have hlk_eq := link_congr_decidable dec₀ ord.toDecidableEq K {v}
                exact ⟨ord, @isDecomposingOrder_of_deletion_isFullOn_succ ι ord K V d' hKV hKne hKp
                  v hvV ((isDecomposingVertex_congr_decidable dec₀ ord.toDecidableEq).mp hvdec)
                  (her_eq ▸ hdel_full)
                  (hlk_eq ▸ her_eq ▸ isDecomposingOrder_orderWithTop_erase ord₁ hlk_do)⟩
            · obtain ⟨ord₁, hdel_do⟩ := (ih_n (V.erase v) (deletion K {v}) her_le
                (deletion_le_simplex_erase hKV v) hshed.deletion_ne_bot hdel_p
                hdel_vd).resolve_left hdel_full
              let ord := orderWithTop v ord₁
              have her_eq := finset_erase_congr_decidable dec₀ ord.toDecidableEq V v
              exact ⟨ord, @isDecomposingOrder_of_deletion_not_isFullOn ι ord K V (d' + 1) hKV hKp
                v (fun x _ ↦ orderWithTop_le_top v ord₁ x)
                ((isDecomposingVertex_congr_decidable dec₀ ord.toDecidableEq).mp hvdec)
                (her_eq ▸ hdel_full)
                (her_eq ▸ isDecomposingOrder_orderWithTop_erase ord₁ hdel_do)⟩

/-- Direct corollary of the extension theorem giving a revlex-smallest missing `(d + 1)`-subset
`F` whose adjunction stays vertex decomposable. -/
theorem IsVertexDecomposable.isFullOn_or_exists_isRevlexMinMissing_sup_simplex [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ _root_.PreAbstractSimplicialComplex.simplex V) (hKne : K ≠ ⊥) (hKp : K.IsPure d)
    (hvd : K.IsVertexDecomposable) :
    K.IsFullOn V d ∨
      ∃ (ord : LinearOrder ι) (F : Finset ι),
        @IsRevlexMinMissing ι ord K V d F ∧
          (K ⊔ _root_.PreAbstractSimplicialComplex.simplex F).IsVertexDecomposable := by
  rcases hvd.isFullOn_or_exists_isDecomposingOrder hKV hKne hKp with hfull | ⟨ord, hdo⟩
  · exact Or.inl hfull
  · by_cases hfull' : K.IsFullOn V d
    · exact Or.inl hfull'
    · obtain ⟨F, hF, -⟩ :=
        @existsUnique_isRevlexMinMissing_of_not_isFullOn ι ord K V d hKV hKp hKne hfull'
      exact Or.inr ⟨ord, F, hF,
        (isVertexDecomposable_congr_decidable ord.toDecidableEq _).mp (hdo F hF)⟩

end DecomposingOrder

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Abstract-complex specialization of the vertex-decomposable extension theorem on `[Fintype ι]`.
-/
theorem IsVertexDecomposable.isFullOn_or_exists_isDecomposingOrder
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hKp : K.toPreAbstractSimplicialComplex.IsPure d) (hvd : K.IsVertexDecomposable) :
    K.toPreAbstractSimplicialComplex.IsFullOn Finset.univ d ∨
      ∃ (ord : LinearOrder ι),
        @PreAbstractSimplicialComplex.IsDecomposingOrder ι ord
          K.toPreAbstractSimplicialComplex Finset.univ d := by
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨v₀⟩⟩
  · left
    rw [PreAbstractSimplicialComplex.isFullOn_iff, Finset.univ_eq_empty,
      PreAbstractSimplicialComplex.simplex_empty,
      eq_bot_iff.mpr (PreAbstractSimplicialComplex.skeleton_le _ _)]
    refine eq_bot_iff.mpr fun σ hσ ↦ ?_
    obtain ⟨v, -⟩ := (K.isRelLowerSet_faces hσ).1; exact hEmpty.elim v
  · have hKne : K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦
      (hbot ▸ (K.singleton_mem v₀)).elim
    have hKV : K.toPreAbstractSimplicialComplex ≤
        PreAbstractSimplicialComplex.simplex (Finset.univ : Finset ι) := by
      rw [PreAbstractSimplicialComplex.simplex_univ]; exact le_top
    exact (toPreAbstractSimplicialComplex_isVertexDecomposable K).mpr hvd
      |>.isFullOn_or_exists_isDecomposingOrder hKV hKne hKp

end AbstractSimplicialComplex

/-! ### 5. Extendable shellability, shelling completability, and Simon's Conjecture -/

namespace PreAbstractSimplicialComplex

section ExtendableShellability

variable {ι : Type*}

private def concatFacetsPS {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) (i : Fin (m₁ + m₂)) : Finset ι :=
  if h : i.1 < m₁ then F₁ ⟨i.1, h⟩ else F₂ ⟨i.1 - m₁, by omega⟩

private lemma concatFacetsPS_castAdd {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) (i : Fin m₁) :
    concatFacetsPS F₁ F₂ (Fin.castAdd m₂ i) = F₁ i := by simp [concatFacetsPS]

private lemma concatFacetsPS_natAdd {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) (j : Fin m₂) :
    concatFacetsPS F₁ F₂ (Fin.natAdd m₁ j) = F₂ j := by simp [concatFacetsPS]

private lemma isShellingOrder_take {d m₁ m₂ : ℕ} {F : Fin (m₁ + m₂) → Finset ι}
    (hF : IsShellingOrder d F) : IsShellingOrder d (fun i : Fin m₁ ↦ F (Fin.castAdd m₂ i)) := by
  classical
  refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ (isShellingOrder_iff_finset.mp hF).1 _,
    fun i j hij ↦ ?_⟩
  obtain ⟨k, x, hkj, hxj, hsub, hker⟩ :=
    (isShellingOrder_iff_finset.mp hF).2 (Fin.castAdd m₂ i) (Fin.castAdd m₂ j) hij
  refine ⟨⟨k.1, Nat.lt_trans hkj j.2⟩, x, hkj, hxj, ?_, ?_⟩
  · simpa [Fin.castAdd] using hsub
  · simpa [Fin.castAdd] using hker

/-- A precomplex `K` is **extendably shellable** in dimension `d` if `K.IsShellable d` and every
`d`-shelling order of a subcomplex `ofFacets F ≤ K` extends to a `d`-shelling order of `K`. -/
def IsExtendablyShellable (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsShellable d ∧
    ∀ ⦃m₁ : ℕ⦄ (F : Fin m₁ → Finset ι), IsShellingOrder d F → ofFacets F ≤ K →
      ∃ (m₂ : ℕ) (G : Fin (m₁ + m₂) → Finset ι),
        IsShellingOrder d G ∧ K = ofFacets G ∧ ∀ i : Fin m₁, G (Fin.castAdd m₂ i) = F i

theorem isExtendablyShellable_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.IsExtendablyShellable d ↔ K.IsShellable d ∧
      ∀ ⦃m₁ : ℕ⦄ (F : Fin m₁ → Finset ι), IsShellingOrder d F → ofFacets F ≤ K →
        ∃ (m₂ : ℕ) (G : Fin (m₁ + m₂) → Finset ι),
          IsShellingOrder d G ∧ K = ofFacets G ∧ ∀ i : Fin m₁, G (Fin.castAdd m₂ i) = F i := by
  rfl

@[grind =]
theorem isExtendablyShellable_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    K.IsExtendablyShellable d ↔ K.IsShellable d ∧
      ∀ m₁ : ℕ, ∀ F : Fin m₁ → Finset ι, IsShellingOrder d F → ofFacets F ≤ K →
        ∃ (m₂ : ℕ) (G : Fin (m₁ + m₂) → Finset ι),
          IsShellingOrder d G ∧ K = ofFacets G ∧ ∀ i : Fin m₁, G (Fin.castAdd m₂ i) = F i :=
  ⟨fun h ↦ ⟨h.1, fun _ F hF hsub ↦ h.2 F hF hsub⟩,
   fun h ↦ ⟨h.1, fun _ F hF hsub ↦ h.2 _ F hF hsub⟩⟩

/-- Every extendably shellable precomplex of dimension `d` is shellable of dimension `d`. -/
theorem IsExtendablyShellable.isShellable {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : K.IsExtendablyShellable d) : K.IsShellable d := h.1

/-- Every extendably shellable precomplex of dimension `d` is pure of dimension `d`. -/
theorem IsExtendablyShellable.isPure {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : K.IsExtendablyShellable d) : K.IsPure d := h.isShellable.isPure

/-- Every extendably shellable precomplex has finitely many faces. -/
theorem IsExtendablyShellable.finite_faces {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : K.IsExtendablyShellable d) : K.faces.Finite := h.isShellable.finite_faces

/-- Every single simplex `simplex V` with `V.card = d + 1` is extendably shellable of
dimension `d`. -/
theorem isExtendablyShellable_simplex {V : Finset ι} {d : ℕ} (hV : V.card = d + 1) :
    (simplex V).IsExtendablyShellable d := by
  refine isExtendablyShellable_iff.mpr ⟨isShellable_simplex hV, fun m₁ F hF hsub ↦ ?_⟩
  have hFc := (isShellingOrder_iff.mp hF).1
  have hFeq : ∀ i : Fin m₁, F i = V := fun i ↦ Finset.eq_of_subset_of_card_le
    (mem_simplex.mp (hsub (mem_ofFacets_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hFc i]; omega), i, Finset.Subset.rfl⟩))).2 (by rw [hFc i, hV])
  have hm₁ : m₁ ≤ 1 := by
    by_contra hm
    exact (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin m₁) ≠ ⟨1, by omega⟩)
      (hF.injective ((hFeq _).trans (hFeq _).symm))
  cases m₁ with
  | zero => exact ⟨1, fun _ ↦ V, isShellingOrder_iff.mpr ⟨fun _ ↦ hV, fun i j hij ↦ by omega⟩,
      (ofFacets_singleton V).symm, fun i ↦ Fin.elim0 i⟩
  | succ m₁' =>
    obtain rfl : m₁' = 0 := by omega
    refine ⟨0, fun i ↦ F ⟨i.1, i.2⟩, isShellingOrder_iff.mpr
      ⟨fun i ↦ hFc _, fun i j hij ↦ by omega⟩, ?_, fun _ ↦ rfl⟩
    have hFconst : F = fun _ : Fin 1 ↦ V := funext hFeq
    simpa [hFconst] using (ofFacets_singleton V).symm

/-- `K` is **shelling completable** on `V` in dimension `d` if there exists a `d`-shelling order of
`(simplex V).skeleton d` whose initial prefix shells `K`. -/
def IsShellingCompletable (K : PreAbstractSimplicialComplex ι) (V : Finset ι) (d : ℕ) : Prop :=
  ∃ (m₁ m₂ : ℕ) (F : Fin (m₁ + m₂) → Finset ι),
    IsShellingOrder d F ∧ (simplex V).skeleton d = ofFacets F ∧
      K = ofFacets (fun i : Fin m₁ ↦ F (Fin.castAdd m₂ i))

theorem isShellingCompletable_def (K : PreAbstractSimplicialComplex ι) (V : Finset ι) (d : ℕ) :
    K.IsShellingCompletable V d ↔
      ∃ (m₁ m₂ : ℕ) (F : Fin (m₁ + m₂) → Finset ι),
        IsShellingOrder d F ∧ (simplex V).skeleton d = ofFacets F ∧
          K = ofFacets (fun i : Fin m₁ ↦ F (Fin.castAdd m₂ i)) := by rfl

@[grind =]
theorem isShellingCompletable_iff {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ} :
    K.IsShellingCompletable V d ↔
      ∃ (m₁ m₂ : ℕ) (F : Fin (m₁ + m₂) → Finset ι),
        IsShellingOrder d F ∧ (simplex V).skeleton d = ofFacets F ∧
          K = ofFacets (fun i : Fin m₁ ↦ F (Fin.castAdd m₂ i)) := by rfl

/-- Every shelling completable precomplex is shellable of dimension `d`. -/
theorem IsShellingCompletable.isShellable {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} (h : K.IsShellingCompletable V d) : K.IsShellable d := by
  obtain ⟨m₁, m₂, F, hF, -, rfl⟩ := isShellingCompletable_iff.mp h
  exact isShellable_iff.mpr ⟨m₁, _, isShellingOrder_take hF, rfl⟩

/-- Every shelling completable precomplex is pure of dimension `d`. -/
theorem IsShellingCompletable.isPure {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (h : K.IsShellingCompletable V d) : K.IsPure d := h.isShellable.isPure

/-- Every shelling completable precomplex on `V` lies in `(simplex V).skeleton d`. -/
theorem IsShellingCompletable.le_skeleton {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} (h : K.IsShellingCompletable V d) : K ≤ (simplex V).skeleton d := by
  obtain ⟨m₁, m₂, F, -, hsk, rfl⟩ := isShellingCompletable_iff.mp h; rw [hsk]
  exact fun _ hσ ↦ let ⟨hne, i, hσi⟩ := mem_ofFacets_iff.mp hσ
    mem_ofFacets_iff.mpr ⟨hne, Fin.castAdd m₂ i, hσi⟩

/-- Every shelling completable precomplex on `V` lies in `simplex V`. -/
theorem IsShellingCompletable.le_simplex {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} (h : K.IsShellingCompletable V d) : K ≤ simplex V :=
  h.le_skeleton.trans (skeleton_le (simplex V) d)

/-- Any full `d`-skeleton `(simplex V).skeleton d` with `d + 1 ≤ V.card` is shellable of
dimension `d` and shelling completable on `V`. -/
theorem isShellingCompletable_of_isFullOn {K : PreAbstractSimplicialComplex ι} {V : Finset ι}
    {d : ℕ} (hfull : K.IsFullOn V d) (hV : d + 1 ≤ V.card) :
    K.IsShellingCompletable V d := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hshell : K.IsShellable d :=
    (hfull.isShifted.isVertexDecomposable (hfull.isPure hV)).isShellable (hfull.isPure hV)
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hshell
  rw [isFullOn_def] at hfull
  exact isShellingCompletable_iff.mpr ⟨m, 0, F, hF, hfull.symm, rfl⟩

/-- If `(simplex V).skeleton d` is extendably shellable, then every shellable `d`-subcomplex is
shelling completable. -/
theorem IsExtendablyShellable.isShellingCompletable_of_le {K : PreAbstractSimplicialComplex ι}
    {V : Finset ι} {d : ℕ} (hext : ((simplex V).skeleton d).IsExtendablyShellable d)
    (hsub : K ≤ (simplex V).skeleton d) (hshell : K.IsShellable d) :
    K.IsShellingCompletable V d := by
  obtain ⟨m₁, F, hF, rfl⟩ := isShellable_iff.mp hshell
  obtain ⟨m₂, G, hG, hsk, hGext⟩ := (isExtendablyShellable_iff.mp hext).2 m₁ F hF hsub
  refine isShellingCompletable_iff.mpr ⟨m₁, m₂, G, hG, hsk, ?_⟩
  have hfun : (fun i : Fin m₁ ↦ G (Fin.castAdd m₂ i)) = F := funext hGext
  rw [hfun]

/-- **Simon's Conjecture** at `(n, d)`: `((simplex Finset.univ).skeleton d).IsExtendablyShellable d`
on `Fin n`. -/
def SimonConjectureAt (n d : ℕ) : Prop :=
  ((simplex (Finset.univ : Finset (Fin n))).skeleton d).IsExtendablyShellable d

theorem simonConjectureAt_def (n d : ℕ) :
    SimonConjectureAt n d ↔
      ((simplex (Finset.univ : Finset (Fin n))).skeleton d).IsExtendablyShellable d := by rfl

@[simp, grind =]
theorem simonConjectureAt_iff {n d : ℕ} :
    SimonConjectureAt n d ↔
      ((simplex (Finset.univ : Finset (Fin n))).skeleton d).IsExtendablyShellable d := by rfl

/-- **Simon's Conjecture**: `SimonConjectureAt n d` for all `n, d : ℕ` with `d + 1 ≤ n`. -/
def SimonConjecture : Prop := ∀ n d : ℕ, d + 1 ≤ n → SimonConjectureAt n d

theorem simonConjecture_def :
    SimonConjecture ↔ ∀ n d : ℕ, d + 1 ≤ n → SimonConjectureAt n d := by rfl

private lemma isShellingOrder_zero_of_injective {m : ℕ} {F : Fin m → Finset ι}
    (hcard : ∀ j : Fin m, (F j).card = 1) (hinj : Function.Injective F) :
    IsShellingOrder 0 F := by
  classical
  refine isShellingOrder_iff_finset.mpr ⟨hcard, fun i j hij ↦ ?_⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard j)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hcard i)
  have hyx : y ≠ x := fun heq ↦ hij.ne (hinj (hy.trans ((congrArg singleton heq).trans hx.symm)))
  refine ⟨i, x, hij, hx ▸ Finset.mem_singleton_self x, Finset.Subset.rfl, ?_⟩
  rw [hx, hy]; ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_erase]
  exact ⟨fun ⟨hzy, hzx⟩ ↦ absurd (hzy.symm.trans hzx) hyx, fun ⟨hzxne, hzx⟩ ↦ absurd hzx hzxne⟩

/-- Unconditional standard Lean axioms base case of Simon's Conjecture at `d = 0` (`1 ≤ n`). -/
theorem simonConjectureAt_zero {n : ℕ} (_hn : 1 ≤ n) : SimonConjectureAt n 0 := by
  classical
  let K := (simplex (Finset.univ : Finset (Fin n))).skeleton 0
  have hshell0 : K.IsShellable 0 := isShellable_iff.mpr ⟨n, fun i ↦ {i},
    isShellingOrder_zero_of_injective (fun _ ↦ Finset.card_singleton _) Finset.singleton_injective,
    SetLike.ext fun σ ↦ by
      rw [mem_skeleton, mem_simplex, mem_ofFacets_iff]
      refine ⟨fun ⟨⟨hne, _⟩, hc⟩ ↦ ?_, fun ⟨hne, v, hσv⟩ ↦
        ⟨⟨hne, Finset.subset_univ _⟩, (Finset.card_le_card hσv).trans (by simp)⟩⟩
      have hc1 : σ.card = 1 := by have := Finset.card_pos.mpr hne; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      exact ⟨hne, v, Finset.Subset.rfl⟩⟩
  refine simonConjectureAt_iff.mpr (isExtendablyShellable_iff.mpr ⟨hshell0, fun m₁ F hF _ ↦ ?_⟩)
  have hFc := (isShellingOrder_iff.mp hF).1
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ ∀ i : Fin m₁, F i ≠ {v}
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let G : Fin (m₁ + S.card) → Finset (Fin n) := concatFacetsPS F fun j ↦ {(e j).1}
  have hGinj : Function.Injective G := fun a b hab ↦ by
    by_cases ha : a.1 < m₁ <;> by_cases hb : b.1 < m₁
    · have heq : (⟨a.1, ha⟩ : Fin m₁) = ⟨b.1, hb⟩ :=
        hF.injective (by simpa [G, concatFacetsPS, ha, hb] using hab)
      have hval : a.1 = b.1 := congrArg (Fin.val : Fin m₁ → ℕ) heq
      exact Fin.ext hval
    · exact False.elim ((Finset.mem_filter.mp (e ⟨b.1 - m₁, by omega⟩).2).2 ⟨a.1, ha⟩
        (by simpa [G, concatFacetsPS, ha, hb] using hab))
    · exact False.elim ((Finset.mem_filter.mp (e ⟨a.1 - m₁, by omega⟩).2).2 ⟨b.1, hb⟩
        (by simpa [G, concatFacetsPS, ha, hb] using hab.symm))
    · have heq : a.1 - m₁ = b.1 - m₁ := by simpa [G, concatFacetsPS, ha, hb] using hab
      exact Fin.ext (by omega)
  have hGcard : ∀ j : Fin (m₁ + S.card), (G j).card = 1 := fun j ↦ by
    by_cases hj : j.1 < m₁
    · simp only [G, concatFacetsPS, hj, ↓reduceDIte]; exact hFc ⟨j.1, hj⟩
    · simp [G, concatFacetsPS, hj]
  refine ⟨S.card, G, isShellingOrder_zero_of_injective hGcard hGinj, SetLike.ext fun σ ↦ ?_,
    fun i ↦ concatFacetsPS_castAdd F _ i⟩
  rw [mem_skeleton, mem_simplex, mem_ofFacets_iff]
  refine ⟨fun ⟨⟨hne, _⟩, hc⟩ ↦ ?_, fun ⟨hne, j, hσj⟩ ↦
    ⟨⟨hne, Finset.subset_univ _⟩, (Finset.card_le_card hσj).trans (hGcard j).le⟩⟩
  have hc1 : σ.card = 1 := by have := Finset.card_pos.mpr hne; omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
  refine ⟨hne, ?_⟩
  by_cases hv : ∃ i : Fin m₁, F i = {v}
  · obtain ⟨i, hi⟩ := hv
    exact ⟨Fin.castAdd S.card i, by dsimp only [G]; rw [concatFacetsPS_castAdd, hi]⟩
  · push Not at hv
    exact ⟨Fin.natAdd m₁ (e.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩), by
      dsimp only [G]; rw [concatFacetsPS_natAdd]; simp⟩

/-- Unconditional standard Lean axioms codimension-one case of Simon's Conjecture (`n = d + 1`). -/
theorem simonConjectureAt_sub_one (d : ℕ) : SimonConjectureAt (d + 1) d := by
  rw [simonConjectureAt_iff]
  have hsk : (simplex (Finset.univ : Finset (Fin (d + 1)))).skeleton d = simplex Finset.univ := by
    rw [skeleton_eq_self_iff]
    exact fun σ _ ↦ (Finset.card_le_univ σ).trans_eq (Finset.card_fin (d + 1))
  rw [hsk]; exact isExtendablyShellable_simplex (Finset.card_fin (d + 1))

/-- Sharpness witness: `SimonConjectureAt 2 2` is false (`d + 1 ≤ n` is sharp). -/
theorem not_simonConjectureAt_two_two : ¬ SimonConjectureAt 2 2 := fun h ↦ by
  rw [simonConjectureAt_iff] at h
  have huniv : (Finset.univ : Finset (Fin 2)) ∈
      (simplex (Finset.univ : Finset (Fin 2))).skeleton 2 :=
    mem_skeleton.mpr ⟨mem_simplex.mpr ⟨⟨0, Finset.mem_univ 0⟩, Finset.Subset.rfl⟩, by decide⟩
  obtain ⟨τ, -, -, hτc⟩ := isPure_iff.mp h.isPure Finset.univ huniv
  have hle : τ.card ≤ 2 := (Finset.card_le_univ τ).trans_eq (Finset.card_fin 2)
  omega

/-- Negative extendable-shellability witness: `disjointTwoEdges` is not extendably shellable. -/
theorem not_isExtendablyShellable_disjointTwoEdges :
    ¬ disjointTwoEdges.IsExtendablyShellable 1 := fun h ↦
  not_isShellable_disjointTwoEdges h.isShellable

/-- Positive decomposing-order witness on `Fin 3`. -/
theorem exists_isDecomposingOrder_fin_three :
    ∃ K : PreAbstractSimplicialComplex (Fin 3),
      K.IsPure 1 ∧ K ≠ ⊥ ∧ ¬ K.IsFullOn Finset.univ 1 ∧ K.IsDecomposingOrder Finset.univ 1 := by
  refine ⟨simplex ({0, 1} : Finset (Fin 3)), isPure_simplex (by decide), ?_, ?_, ?_⟩
  · exact fun hbot ↦ (hbot ▸ (self_mem_simplex.mpr (by decide :
      ({0, 1} : Finset (Fin 3)).Nonempty))).elim
  · intro hfull; rw [isFullOn_iff] at hfull
    have hmem : ({0, 2} : Finset (Fin 3)) ∈ (simplex (Finset.univ : Finset (Fin 3))).skeleton 1 :=
      mem_skeleton.mpr ⟨mem_simplex.mpr ⟨by decide, Finset.subset_univ _⟩, by decide⟩
    rw [← hfull, mem_simplex] at hmem
    exact (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (hmem.2 (by decide))
  · refine isDecomposingOrder_of_isFullOn_activeVertices (fun hbot ↦ (hbot ▸ (self_mem_simplex.mpr
      (by decide : ({0, 1} : Finset (Fin 3)).Nonempty))).elim) (isPure_simplex (by decide)) ?_ ?_
    · have hW : @Finset.filter (Fin 3) (· ∈ (simplex ({0, 1} : Finset (Fin 3))).vertices)
          (Classical.decPred _) Finset.univ = {0, 1} := by
        ext x; simp [mem_vertices, mem_simplex]
      rw [hW, isFullOn_iff, eq_comm, skeleton_eq_self_iff]
      exact fun σ hσ ↦ (Finset.card_le_card (mem_simplex.mp hσ).2).trans (by decide)
    · intro a _ haK ℓ _ hℓK
      have ha' := (mem_simplex.mp (mem_vertices.mp haK)).2 (Finset.mem_singleton_self a)
      have hℓ' : ℓ ∉ ({0, 1} : Finset (Fin 3)) := fun h ↦ hℓK (mem_vertices.mpr
        (mem_simplex.mpr ⟨Finset.singleton_nonempty ℓ, Finset.singleton_subset_iff.mpr h⟩))
      fin_cases a <;> fin_cases ℓ <;> simp_all

/-- Negative decomposing-order witness on `Fin 4`. -/
theorem exists_not_isDecomposingOrder_fin_four :
    ∃ K : PreAbstractSimplicialComplex (Fin 4),
      K.IsPure 1 ∧ K ≠ ⊥ ∧ K.IsVertexDecomposable ∧ ¬ K.IsDecomposingOrder Finset.univ 1 := by
  refine ⟨simplex ({2, 3} : Finset (Fin 4)), isPure_simplex (by decide), ?_,
    IsVertexDecomposable.simplex {2, 3}, fun hdo ↦ ?_⟩
  · exact fun hbot ↦ (hbot ▸ (self_mem_simplex.mpr (by decide :
      ({2, 3} : Finset (Fin 4)).Nonempty))).elim
  · have hmin : (simplex ({2, 3} : Finset (Fin 4))).IsRevlexMinMissing Finset.univ 1 {0, 1} := by
      refine isRevlexMinMissing_iff.mpr ⟨Finset.subset_univ _, by decide, ?_, fun G _ hGc _ ↦ ?_⟩
      · rw [mem_simplex]; exact fun h ↦ (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)))
          (h.2 (by decide))
      · refine Finset.Colex.toColex_le_toColex.mpr fun a ha haG ↦ ?_
        have hnot : ¬ G ⊆ ({0, 1} : Finset (Fin 4)) := fun hsub ↦ by
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hGc]; decide)
          exact haG (heq.symm ▸ ha)
        obtain ⟨b, hbG, hb01⟩ := Finset.not_subset.mp hnot
        refine ⟨b, hbG, hb01, ?_⟩; fin_cases a <;> fin_cases b <;> simp_all
    have hdisj : simplex ({2, 3} : Finset (Fin 4)) ⊔ simplex {0, 1} = disjointTwoEdges := by
      rw [disjointTwoEdges_def, sup_comm]
    exact not_isVertexDecomposable_disjointTwoEdges (hdisj ▸ hdo {0, 1} hmin)

end ExtendableShellability

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- An abstract simplicial complex `K` is **extendably shellable** in dimension `d` if its
underlying precomplex is. -/
def IsExtendablyShellable (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.toPreAbstractSimplicialComplex.IsExtendablyShellable d

theorem isExtendablyShellable_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsExtendablyShellable d ↔ K.toPreAbstractSimplicialComplex.IsExtendablyShellable d := by rfl

@[simp, grind =]
theorem toPreAbstractSimplicialComplex_isExtendablyShellable (K : AbstractSimplicialComplex ι)
    (d : ℕ) :
    K.toPreAbstractSimplicialComplex.IsExtendablyShellable d ↔ K.IsExtendablyShellable d := by rfl

/-- An abstract simplicial complex `K` on `[Fintype ι]` is **shelling completable** in dimension
`d` if its underlying precomplex is shelling completable on `Finset.univ` in dimension `d`. -/
def IsShellingCompletable [Fintype ι] (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.toPreAbstractSimplicialComplex.IsShellingCompletable Finset.univ d

theorem isShellingCompletable_def [Fintype ι] (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsShellingCompletable d ↔
      K.toPreAbstractSimplicialComplex.IsShellingCompletable Finset.univ d := by rfl

@[simp, grind =]
theorem toPreAbstractSimplicialComplex_isShellingCompletable [Fintype ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.toPreAbstractSimplicialComplex.IsShellingCompletable Finset.univ d ↔
      K.IsShellingCompletable d := by rfl

end AbstractSimplicialComplex
