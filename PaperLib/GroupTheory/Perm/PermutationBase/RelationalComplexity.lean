module

public import PaperLib.GroupTheory.Perm.PermutationBase.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Perm.Fin

/-!
# Independent Sets, Height, Almost Independent Sets, and Relational Complexity

Theory of independent sets, height `H(G)`, almost independent sets, tuple `k`-equivalence, and
relational complexity `rc(G)` for permutation actions of groups, together with the fundamental
inequalities `b(G) ≤ H(G)` and `rc(G) ≤ H(G) + 1`, the almost-independent-set characterization of
minimal obstructions to `k`-equivalence, and concrete sharpness witnesses on symmetric and
alternating groups.

## Main declarations

- `PaperLib.MulAction.IsIndependentSet`, `PaperLib.MulAction.isIndependentSet_def`,
  `PaperLib.MulAction.isIndependentSet_iff_exists_smul_ne`,
  `PaperLib.MulAction.IsIndependentSet.subset`, `PaperLib.MulAction.IsIndependentSet.smul`,
  `PaperLib.MulAction.IsIndependentSet.mono`,
  `PaperLib.MulAction.IsIndependentSet.mono_subgroup`,
  `PaperLib.MulAction.isIndependentSet_iff_of_equivariant`.
- `PaperLib.MulAction.IsAlmostIndependentSet`, `PaperLib.MulAction.isAlmostIndependentSet_def`,
  `PaperLib.MulAction.isAlmostIndependentSet_iff_forall_ssubset`,
  `PaperLib.MulAction.IsIndependentSet.isAlmostIndependentSet`,
  `PaperLib.MulAction.IsAlmostIndependentSet.smul`,
  `PaperLib.MulAction.IsAlmostIndependentSet.mono`,
  `PaperLib.MulAction.IsAlmostIndependentSet.mono_subgroup`,
  `PaperLib.MulAction.isAlmostIndependentSet_iff_of_equivariant`.
- `PaperLib.MulAction.height`, `PaperLib.MulAction.height_def`,
  `PaperLib.MulAction.le_height_of_isIndependentSet`,
  `PaperLib.MulAction.exists_isIndependentSet_card_eq_height`,
  `PaperLib.MulAction.height_le_iff`, `PaperLib.MulAction.height_le_natCard`,
  `PaperLib.MulAction.height_eq_zero_iff`, `PaperLib.MulAction.one_le_height_of_nontrivial`,
  `PaperLib.MulAction.height_subgroup_le`, `PaperLib.MulAction.height_subgroup_mono`,
  `PaperLib.MulAction.height_congr`, `PaperLib.MulAction.baseSize_le_height`.
- `PaperLib.MulAction.TupleEquiv`, `PaperLib.MulAction.tupleEquiv_def`,
  `PaperLib.MulAction.tupleEquiv_iff_forall_card_eq`,
  `PaperLib.MulAction.tupleEquiv_iff_forall_embedding`,
  `PaperLib.MulAction.tupleEquiv_self_iff`, `PaperLib.MulAction.TupleEquiv.mono_left`,
  `PaperLib.MulAction.TupleEquiv.refl`, `PaperLib.MulAction.TupleEquiv.symm`,
  `PaperLib.MulAction.TupleEquiv.trans`, `PaperLib.MulAction.TupleEquiv.comp`,
  `PaperLib.MulAction.tupleEquiv_iff_of_equivariant`.
- `PaperLib.MulAction.IsRelationalComplexityBound`,
  `PaperLib.MulAction.isRelationalComplexityBound_def`,
  `PaperLib.MulAction.isRelationalComplexityBound_iff_ge`,
  `PaperLib.MulAction.IsRelationalComplexityBound.mono`.
- `PaperLib.MulAction.relationalComplexity`, `PaperLib.MulAction.relationalComplexity_def`,
  `PaperLib.MulAction.injective_of_tupleEquiv_not_orbit`,
  `PaperLib.MulAction.isAlmostIndependentSet_range_of_tupleEquiv_not_orbit_of_injective`,
  `PaperLib.MulAction.isAlmostIndependentSet_range_of_tupleEquiv_not_orbit`,
  `PaperLib.MulAction.card_image_eq_of_tupleEquiv_not_orbit`,
  `PaperLib.MulAction.exists_minimal_tupleEquiv_not_orbit_of_lt_relationalComplexity`,
  `PaperLib.MulAction.two_le_relationalComplexity`,
  `PaperLib.MulAction.relationalComplexity_le_iff`,
  `PaperLib.MulAction.lt_relationalComplexity_of_tupleEquiv_not_orbit`,
  `PaperLib.MulAction.relationalComplexity_le_max_two_height_succ`,
  `PaperLib.MulAction.relationalComplexity_le_height_succ`,
  `PaperLib.MulAction.relationalComplexity_subgroup_le_height_succ`,
  `PaperLib.MulAction.exists_isAlmostIndependentSet_of_two_lt_relationalComplexity`,
  `PaperLib.MulAction.exists_isAlmostIndependentSet_card_eq_of_eq_height_succ`,
  `PaperLib.MulAction.relationalComplexity_congr`.
- `PaperLib.MulAction.relationalComplexity_perm_eq_two`,
  `PaperLib.MulAction.height_perm_fin_two`, `PaperLib.MulAction.height_perm_fin_three`,
  `PaperLib.MulAction.height_alternatingGroup_fin_four`,
  `PaperLib.MulAction.relationalComplexity_alternatingGroup_fin_four`: concrete `[Nontrivial]`
  witnesses.
-/

public section

open scoped Pointwise

namespace PaperLib

namespace MulAction

/-! ### Independent Sets and Almost Independent Sets -/

section IndependentDefs
variable (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]

/-- A subset `S ⊆ Ω` is `G`-independent if removing any single element strictly enlarges its
pointwise stabilizer: `fixingSubgroup G (S \ {x}) ≠ fixingSubgroup G S` for all `x ∈ S`. -/
def IsIndependentSet (S : Set Ω) : Prop :=
  ∀ x ∈ S, fixingSubgroup G (S \ {x}) ≠ fixingSubgroup G S

theorem isIndependentSet_def (S : Set Ω) :
    IsIndependentSet G S ↔ ∀ x ∈ S, fixingSubgroup G (S \ {x}) ≠ fixingSubgroup G S := by rfl

/-- A subset `S ⊆ Ω` is `G`-independent iff for every `x ∈ S`, some `g ∈ G` fixes `S \ {x}`
pointwise while moving `x`. -/
@[simp, grind =]
theorem isIndependentSet_iff_exists_smul_ne (S : Set Ω) :
    IsIndependentSet G S ↔ ∀ x ∈ S, ∃ g : G, (∀ y ∈ S, y ≠ x → g • y = y) ∧ g • x ≠ x := by
  rw [isIndependentSet_def]
  refine forall₂_congr fun x hx ↦ ⟨fun hne ↦ ?_, fun ⟨g, hgfix, hgmove⟩ heq ↦ ?_⟩
  · by_contra hall; push Not at hall
    apply hne
    refine le_antisymm (fun g hg ↦ (_root_.mem_fixingSubgroup_iff G).mpr fun y hy ↦ ?_)
      (fixingSubgroup_antitone G Ω Set.sdiff_subset)
    by_cases hyx : y = x
    · subst hyx; exact hall g fun z hz hzx ↦ (_root_.mem_fixingSubgroup_iff G).mp hg z ⟨hz, hzx⟩
    · exact (_root_.mem_fixingSubgroup_iff G).mp hg y ⟨hy, hyx⟩
  · have hg : g ∈ fixingSubgroup G (S \ {x}) :=
      (_root_.mem_fixingSubgroup_iff G).mpr fun y hy ↦ hgfix y hy.1 hy.2
    rw [heq] at hg
    exact hgmove ((_root_.mem_fixingSubgroup_iff G).mp hg x hx)

/-- A subset `S ⊆ Ω` is `G`-almost independent if `S \ {x}` is `G`-independent for all `x ∈ S`. -/
def IsAlmostIndependentSet (S : Set Ω) : Prop := ∀ x ∈ S, IsIndependentSet G (S \ {x})

theorem isAlmostIndependentSet_def (S : Set Ω) :
    IsAlmostIndependentSet G S ↔ ∀ x ∈ S, IsIndependentSet G (S \ {x}) := by rfl
end IndependentDefs

section IndependentLemmas
variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

/-- The empty set is vacuously `G`-independent. -/
theorem isIndependentSet_empty : IsIndependentSet G (∅ : Set Ω) := by
  rw [isIndependentSet_iff_exists_smul_ne]; simp

theorem isIndependentSet_singleton_iff (x : Ω) :
    IsIndependentSet G ({x} : Set Ω) ↔ ∃ g : G, g • x ≠ x := by
  rw [isIndependentSet_iff_exists_smul_ne]; simp

/-- Every subset of a `G`-independent set is `G`-independent. -/
theorem IsIndependentSet.subset {S T : Set Ω} (hS : IsIndependentSet G S) (hTS : T ⊆ S) :
    IsIndependentSet G T := by
  rw [isIndependentSet_iff_exists_smul_ne] at hS ⊢
  intro x hx; obtain ⟨g, hfix, hmove⟩ := hS x (hTS hx)
  exact ⟨g, fun y hy hyx ↦ hfix y (hTS hy) hyx, hmove⟩

/-- Translating a `G`-independent set by `g ∈ G` yields a `G`-independent set. -/
theorem IsIndependentSet.smul {S : Set Ω} (hS : IsIndependentSet G S) (g : G) :
    IsIndependentSet G (g • S) := by
  rw [isIndependentSet_iff_exists_smul_ne] at hS ⊢
  rintro _ ⟨x, hxS, rfl⟩; obtain ⟨h, hfix, hmove⟩ := hS x hxS
  refine ⟨g * h * g⁻¹, ?_, fun heq ↦
    hmove <| (MulAction.toPerm g).injective (by simpa [mul_smul, inv_smul_smul] using heq)⟩
  rintro _ ⟨y, hyS, rfl⟩ hne
  rw [mul_smul, mul_smul, inv_smul_smul, hfix y hyS (fun hxy ↦ hne (congrArg (g • ·) hxy))]

/-- Independence is monotone under passing from a subgroup `H` to `G`. -/
theorem IsIndependentSet.mono {H : Subgroup G} {S : Set Ω} (hS : IsIndependentSet H S) :
    IsIndependentSet G S := by
  rw [isIndependentSet_iff_exists_smul_ne] at hS ⊢
  intro x hx; obtain ⟨h, hfix, hmove⟩ := hS x hx; exact ⟨h.1, hfix, hmove⟩

/-- Independence is monotone with respect to subgroup inclusion `H ≤ K`. -/
theorem IsIndependentSet.mono_subgroup {H K : Subgroup G} (hHK : H ≤ K) {S : Set Ω}
    (hS : IsIndependentSet H S) : IsIndependentSet K S := by
  rw [isIndependentSet_iff_exists_smul_ne] at hS ⊢
  intro x hx; obtain ⟨h, hfix, hmove⟩ := hS x hx; exact ⟨⟨h.1, hHK h.2⟩, hfix, hmove⟩

/-- An equivariant bijection preserves `IsIndependentSet`. -/
theorem isIndependentSet_iff_of_equivariant {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) (S : Set Ω₁) :
    IsIndependentSet G₂ (eΩ '' S) ↔ IsIndependentSet G₁ S := by
  rw [isIndependentSet_iff_exists_smul_ne, isIndependentSet_iff_exists_smul_ne]
  constructor
  · intro h x hx
    obtain ⟨g₂, hfix, hmove⟩ := h (eΩ x) ⟨x, hx, rfl⟩
    obtain ⟨g₁, rfl⟩ := eG.surjective g₂
    refine ⟨g₁, fun y hy hyx ↦ eΩ.injective ?_, fun hEq ↦ hmove (by rw [← heq, hEq])⟩
    rw [heq]; exact hfix (eΩ y) ⟨y, hy, rfl⟩ (fun hEq ↦ hyx (eΩ.injective hEq))
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨g₁, hfix, hmove⟩ := h x hx
    refine ⟨eG g₁, ?_, fun hEq ↦ hmove (eΩ.injective (by rwa [heq]))⟩
    rintro _ ⟨z, hz, rfl⟩ hne
    rw [← heq, hfix z hz (fun hzx ↦ hne (congrArg eΩ hzx))]

/-- A set `S` is `G`-almost independent iff every proper subset of `S` is `G`-independent. -/
theorem isAlmostIndependentSet_iff_forall_ssubset (S : Set Ω) :
    IsAlmostIndependentSet G S ↔ ∀ T ⊂ S, IsIndependentSet G T := by
  rw [isAlmostIndependentSet_def]
  refine ⟨fun h T hT ↦ ?_, fun h x hx ↦ h (S \ {x})
    ⟨Set.sdiff_subset, fun hsub ↦ (hsub hx).2 rfl⟩⟩
  obtain ⟨x, hxS, hxT⟩ := Set.exists_of_ssubset hT
  exact (h x hxS).subset fun y hyT ↦ ⟨hT.1 hyT, fun hyx ↦ hxT (hyx ▸ hyT)⟩

/-- Every `G`-independent set is `G`-almost independent. -/
theorem IsIndependentSet.isAlmostIndependentSet {S : Set Ω} (hS : IsIndependentSet G S) :
    IsAlmostIndependentSet G S :=
  (isAlmostIndependentSet_def G S).mpr fun _ _ ↦ hS.subset Set.sdiff_subset

@[simp]
theorem isAlmostIndependentSet_empty : IsAlmostIndependentSet G (∅ : Set Ω) :=
  isIndependentSet_empty.isAlmostIndependentSet

@[simp]
theorem isAlmostIndependentSet_singleton (x : Ω) : IsAlmostIndependentSet G ({x} : Set Ω) := by
  rw [isAlmostIndependentSet_def]; rintro y hy
  rw [Set.mem_singleton_iff.mp hy, Set.sdiff_self]; exact isIndependentSet_empty

/-- Translating a `G`-almost independent set by `g ∈ G` yields a `G`-almost independent set. -/
theorem IsAlmostIndependentSet.smul {S : Set Ω} (hS : IsAlmostIndependentSet G S) (g : G) :
    IsAlmostIndependentSet G (g • S) := by
  rw [isAlmostIndependentSet_def] at hS ⊢
  rintro _ ⟨x, hxS, rfl⟩
  have hdiff : (g • S) \ {g • x} = g • (S \ {x}) := by
    ext z
    exact ⟨fun ⟨⟨y, hyS, hyz⟩, hne⟩ ↦ ⟨y, ⟨hyS, fun hyx ↦ hne (hyz ▸ congrArg (g • ·) hyx)⟩, hyz⟩,
      fun ⟨y, ⟨hyS, hyx⟩, hyz⟩ ↦ ⟨⟨y, hyS, hyz⟩,
        fun heq ↦ hyx ((MulAction.toPerm g).injective (hyz.trans heq))⟩⟩
  rw [hdiff]; exact (hS x hxS).smul g

/-- Almost independence is monotone under passing from a subgroup `H` to `G`. -/
theorem IsAlmostIndependentSet.mono {H : Subgroup G} {S : Set Ω}
    (hS : IsAlmostIndependentSet H S) : IsAlmostIndependentSet G S :=
  fun x hx ↦ (hS x hx).mono

/-- Almost independence is monotone with respect to subgroup inclusion `H ≤ K`. -/
theorem IsAlmostIndependentSet.mono_subgroup {H K : Subgroup G} (hHK : H ≤ K) {S : Set Ω}
    (hS : IsAlmostIndependentSet H S) : IsAlmostIndependentSet K S :=
  fun x hx ↦ (hS x hx).mono_subgroup hHK

/-- An equivariant bijection preserves `IsAlmostIndependentSet`. -/
theorem isAlmostIndependentSet_iff_of_equivariant {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) (S : Set Ω₁) :
    IsAlmostIndependentSet G₂ (eΩ '' S) ↔ IsAlmostIndependentSet G₁ S := by
  rw [isAlmostIndependentSet_def, isAlmostIndependentSet_def]
  have hdiff : ∀ x : Ω₁, (eΩ '' S) \ {eΩ x} = eΩ '' (S \ {x}) := fun x ↦ by
    ext y
    exact ⟨fun ⟨⟨z, hzS, hzy⟩, hne⟩ ↦ ⟨z, ⟨hzS, fun hzx ↦ hne (hzy ▸ congrArg eΩ hzx)⟩, hzy⟩,
      fun ⟨z, ⟨hzS, hzx⟩, hzy⟩ ↦ ⟨⟨z, hzS, hzy⟩, fun hEq ↦ hzx (eΩ.injective (hzy.trans hEq))⟩⟩
  constructor
  · intro h x hx
    have hx' := h (eΩ x) ⟨x, hx, rfl⟩
    rwa [hdiff x, isIndependentSet_iff_of_equivariant eG eΩ heq] at hx'
  · rintro h _ ⟨x, hx, rfl⟩
    rw [hdiff x, isIndependentSet_iff_of_equivariant eG eΩ heq]; exact h x hx
end IndependentLemmas

/-! ### Height -/

section Height

section
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- The height `H(G)` of the action of `G` on `Ω`: the supremum of cardinalities of finite
`G`-independent subsets of `Ω`. -/
noncomputable def height : ℕ :=
  sSup {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ IsIndependentSet G (S : Set Ω)}

theorem height_def :
    height G Ω = sSup {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ IsIndependentSet G (S : Set Ω)} := by
  rfl
end

variable {G Ω : Type*} [Group G] [MulAction G Ω]

private lemma bddAbove_height_set [Finite Ω] :
    BddAbove {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ IsIndependentSet G (S : Set Ω)} :=
  ⟨Nat.card Ω, fun _ ⟨S, hcard, _⟩ ↦ hcard ▸ S.card_le_natCard⟩

private lemma nonempty_height_set :
    {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ IsIndependentSet G (S : Set Ω)}.Nonempty :=
  ⟨0, ∅, rfl, by simp⟩

/-- On finite `Ω`, every finite `G`-independent subset has cardinality at most `height G Ω`. -/
theorem le_height_of_isIndependentSet [Finite Ω] {S : Finset Ω}
    (hS : IsIndependentSet G (S : Set Ω)) : S.card ≤ height G Ω :=
  le_csSup bddAbove_height_set ⟨S, rfl, hS⟩

/-- On a finite set `Ω`, there exists a `G`-independent finset of cardinality `height G Ω`. -/
theorem exists_isIndependentSet_card_eq_height [Finite Ω] :
    ∃ S : Finset Ω, S.card = height G Ω ∧ IsIndependentSet G (S : Set Ω) :=
  Nat.sSup_mem nonempty_height_set bddAbove_height_set

/-- On finite `Ω`, `height G Ω ≤ k` iff every `G`-independent finset has cardinality `≤ k`. -/
theorem height_le_iff [Finite Ω] {k : ℕ} :
    height G Ω ≤ k ↔ ∀ S : Finset Ω, IsIndependentSet G (S : Set Ω) → S.card ≤ k :=
  ⟨fun hk _ hS ↦ (le_height_of_isIndependentSet hS).trans hk,
    fun h ↦ csSup_le nonempty_height_set fun _ ⟨S, hcard, hS⟩ ↦ hcard ▸ h S hS⟩

/-- On a finite set `Ω`, `height G Ω ≤ Nat.card Ω`. -/
theorem height_le_natCard [Finite Ω] : height G Ω ≤ Nat.card Ω :=
  height_le_iff.mpr fun S _ ↦ S.card_le_natCard

/-- For a faithful action on a finite set `Ω`, `height G Ω = 0 ↔ Subsingleton G`. -/
theorem height_eq_zero_iff [Finite Ω] [FaithfulSMul G Ω] : height G Ω = 0 ↔ Subsingleton G := by
  refine ⟨fun h0 ↦ ⟨fun g h ↦ eq_of_smul_eq_smul (α := Ω) fun x ↦ ?_⟩, fun _ ↦ ?_⟩
  · have hfix : ∀ k : G, k • x = x := fun k ↦ by
      by_contra hne
      have h1 : 1 ≤ height G Ω := le_height_of_isIndependentSet
        (S := {x}) (by simpa [isIndependentSet_singleton_iff] using ⟨k, hne⟩)
      omega
    rw [hfix g, hfix h]
  · refine Nat.eq_zero_of_le_zero (height_le_iff.mpr fun S hS ↦ ?_)
    by_contra hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun hc ↦ hpos (Nat.le_of_eq hc))
    obtain ⟨g, _, hmove⟩ := (isIndependentSet_iff_exists_smul_ne G (S : Set Ω)).mp hS x hx
    exact hmove (by rw [Subsingleton.elim g 1, one_smul])

/-- For a faithful action of a nontrivial group on a finite set `Ω`, `1 ≤ height G Ω`. -/
theorem one_le_height_of_nontrivial [Finite Ω] [FaithfulSMul G Ω] [Nontrivial G] :
    1 ≤ height G Ω := by
  by_contra hlt; have h0 : height G Ω = 0 := by omega
  exact not_subsingleton G (height_eq_zero_iff.mp h0)

/-- Passing to a subgroup does not increase height on a finite set `Ω`. -/
theorem height_subgroup_le [Finite Ω] (H : Subgroup G) : height H Ω ≤ height G Ω :=
  height_le_iff.mpr fun _ hS ↦ le_height_of_isIndependentSet hS.mono

/-- Height is monotone with respect to subgroup inclusion on a finite set `Ω`. -/
theorem height_subgroup_mono [Finite Ω] {H K : Subgroup G} (hHK : H ≤ K) :
    height H Ω ≤ height K Ω :=
  height_le_iff.mpr fun _ hS ↦ le_height_of_isIndependentSet (hS.mono_subgroup hHK)

/-- Equivariant bijections preserve `height`. -/
theorem height_congr {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂] [MulAction G₁ Ω₁]
    [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) :
    height G₁ Ω₁ = height G₂ Ω₂ := by
  classical
  have hset : {k : ℕ | ∃ S : Finset Ω₁, S.card = k ∧ IsIndependentSet G₁ (S : Set Ω₁)} =
      {k : ℕ | ∃ S : Finset Ω₂, S.card = k ∧ IsIndependentSet G₂ (S : Set Ω₂)} := by
    ext k; constructor
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.map eΩ.toEmbedding, Finset.card_map _, ?_⟩
      rw [Finset.coe_map]
      exact (isIndependentSet_iff_of_equivariant eG eΩ heq (S : Set Ω₁)).mpr hS
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.map eΩ.symm.toEmbedding, Finset.card_map _, ?_⟩
      rw [← isIndependentSet_iff_of_equivariant eG eΩ heq]
      have himg : eΩ '' ((S.map eΩ.symm.toEmbedding : Finset Ω₁) : Set Ω₁) = (S : Set Ω₂) := by
        ext y; simp
      rwa [himg]
  rw [height_def, height_def, hset]

/-- Every faithful action on a finite set `Ω` satisfies `baseSize G Ω ≤ height G Ω`. -/
theorem baseSize_le_height [Finite Ω] [FaithfulSMul G Ω] : baseSize G Ω ≤ height G Ω := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  let P : Finset Ω → Prop := fun S ↦ fixingSubgroup G (S : Set Ω) = ⊥
  have hP_univ : P Finset.univ := by
    change fixingSubgroup G ((Finset.univ : Finset Ω) : Set Ω) = ⊥
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    exact eq_of_smul_eq_smul (α := Ω) fun x ↦ by
      rw [one_smul]; exact (_root_.mem_fixingSubgroup_iff G).mp hg x (by simp)
  let m := sInf {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ P S}
  obtain ⟨S, hScard, hSbot⟩ :=
    Nat.sInf_mem (⟨(Finset.univ : Finset Ω).card, Finset.univ, rfl, hP_univ⟩ :
      {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ P S}.Nonempty)
  have hbase : baseSize G Ω ≤ S.card := by
    let e : Fin S.card ≃ S :=
      (Equiv.cast (by rw [Fintype.card_coe])).trans (Fintype.equivFin S).symm
    let f : Fin S.card → Ω := fun i ↦ (e i).1
    refine baseSize_le_of_isRegularTuple ((isRegularTuple_iff_forall_smul_eq G f).mpr fun g hg ↦ ?_)
    have hgS : g ∈ fixingSubgroup G (S : Set Ω) :=
      (_root_.mem_fixingSubgroup_iff G).mpr fun y hy ↦ by simpa [f] using hg (e.symm ⟨y, hy⟩)
    rw [hSbot] at hgS; exact Subgroup.mem_bot.mp hgS
  have hind : IsIndependentSet G (S : Set Ω) := by
    rw [isIndependentSet_def]
    intro x hx heq
    have hbot' : P (S.erase x) := by
      change fixingSubgroup G ((S.erase x : Finset Ω) : Set Ω) = ⊥
      rw [Finset.coe_erase, heq, hSbot]
    have hle : m ≤ (S.erase x).card := Nat.sInf_le ⟨S.erase x, rfl, hbot'⟩
    have hlt : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hx
    omega
  exact hbase.trans (le_height_of_isIndependentSet hind)

end Height

/-! ### Tuple Equivalence and Relational Complexity -/

section TupleEquiv

section
variable (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]

/-- Two `n`-tuples `I, J : Fin n → Ω` are `k`-equivalent under `G` (`TupleEquiv G k I J`) if for
every subset `S ⊆ Fin n` of size at most `k`, some `g ∈ G` maps `I` to `J` on `S`. -/
def TupleEquiv {n : ℕ} (k : ℕ) (I J : Fin n → Ω) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k → ∃ g : G, ∀ i ∈ S, g • I i = J i

theorem tupleEquiv_def {n : ℕ} (k : ℕ) (I J : Fin n → Ω) :
    TupleEquiv G k I J ↔ ∀ S : Finset (Fin n), S.card ≤ k → ∃ g : G, ∀ i ∈ S, g • I i = J i := by
  rfl
end

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- For `k ≤ n`, `TupleEquiv G k I J` is equivalent to agreement on all subsets of size `k`. -/
theorem tupleEquiv_iff_forall_card_eq {n k : ℕ} (hkn : k ≤ n) (I J : Fin n → Ω) :
    TupleEquiv G k I J ↔ ∀ S : Finset (Fin n), S.card = k → ∃ g : G, ∀ i ∈ S, g • I i = J i := by
  refine ⟨fun h S hS ↦ h S hS.le, fun h S hS ↦ ?_⟩
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS (by simpa using hkn)
  obtain ⟨g, hg⟩ := h T hTcard
  exact ⟨g, fun i hi ↦ hg i (hST hi)⟩

/-- For `k ≤ n`, `TupleEquiv G k I J` is equivalent to agreement on all `Fin k ↪ Fin n`. -/
theorem tupleEquiv_iff_forall_embedding {n k : ℕ} (hkn : k ≤ n) (I J : Fin n → Ω) :
    TupleEquiv G k I J ↔ ∀ ι : Fin k ↪ Fin n, ∃ g : G, ∀ i : Fin k, g • I (ι i) = J (ι i) := by
  rw [tupleEquiv_iff_forall_card_eq hkn]
  constructor
  · intro h ι
    obtain ⟨g, hg⟩ := h (Finset.univ.map ι) (by simp)
    exact ⟨g, fun i ↦ hg (ι i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
  · intro h S hS
    let e : Fin k ≃ S := (Equiv.cast (by rw [Fintype.card_coe, hS])).trans
      (Fintype.equivFin S).symm
    let ι : Fin k ↪ Fin n := ⟨fun i ↦ (e i).1, fun _ _ hab ↦ e.injective (Subtype.ext hab)⟩
    obtain ⟨g, hg⟩ := h ι
    refine ⟨g, fun i hi ↦ ?_⟩
    have hι : ι (e.symm ⟨i, hi⟩) = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    simpa [hι] using hg (e.symm ⟨i, hi⟩)

/-- Two `n`-tuples are `n`-equivalent iff they lie in the same `G`-orbit. -/
theorem tupleEquiv_self_iff {n : ℕ} (I J : Fin n → Ω) :
    TupleEquiv G n I J ↔ ∃ g : G, g • I = J := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ _ _ ↦ ⟨g, fun i _ ↦ congrFun hg i⟩⟩
  obtain ⟨g, hg⟩ := h Finset.univ (by simp)
  exact ⟨g, funext fun i ↦ hg i (Finset.mem_univ i)⟩

/-- Monotonicity of `TupleEquiv` in the parameter `k`. -/
theorem TupleEquiv.mono_left {n k₁ k₂ : ℕ} {I J : Fin n → Ω} (hk : k₁ ≤ k₂)
    (h : TupleEquiv G k₂ I J) : TupleEquiv G k₁ I J := fun S hS ↦ h S (hS.trans hk)

/-- Reflexivity of `TupleEquiv`. -/
theorem TupleEquiv.refl {n : ℕ} (k : ℕ) (I : Fin n → Ω) : TupleEquiv G k I I :=
  fun _ _ ↦ ⟨1, fun _ _ ↦ one_smul G _⟩

/-- Symmetry of `TupleEquiv`. -/
theorem TupleEquiv.symm {n k : ℕ} {I J : Fin n → Ω} (h : TupleEquiv G k I J) :
    TupleEquiv G k J I := fun S hS ↦ by
  obtain ⟨g, hg⟩ := h S hS; exact ⟨g⁻¹, fun i hi ↦ by rw [← hg i hi, inv_smul_smul]⟩

/-- Transitivity of `TupleEquiv`. -/
theorem TupleEquiv.trans {n k : ℕ} {I J K : Fin n → Ω} (hIJ : TupleEquiv G k I J)
    (hJK : TupleEquiv G k J K) : TupleEquiv G k I K := fun S hS ↦ by
  obtain ⟨g₁, hg₁⟩ := hIJ S hS; obtain ⟨g₂, hg₂⟩ := hJK S hS
  exact ⟨g₂ * g₁, fun i hi ↦ by rw [mul_smul, hg₁ i hi, hg₂ i hi]⟩

/-- Precomposition by any map `σ : Fin m → Fin n` preserves `TupleEquiv`. -/
theorem TupleEquiv.comp {m n k : ℕ} {I J : Fin n → Ω} (h : TupleEquiv G k I J)
    (σ : Fin m → Fin n) : TupleEquiv G k (I ∘ σ) (J ∘ σ) := fun S hS ↦ by
  classical
  obtain ⟨g, hg⟩ := h (S.image σ) (Finset.card_image_le.trans hS)
  exact ⟨g, fun i hi ↦ hg (σ i) (Finset.mem_image_of_mem σ hi)⟩

/-- An equivariant bijection preserves `TupleEquiv`. -/
theorem tupleEquiv_iff_of_equivariant {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) {n : ℕ} (k : ℕ) (I J : Fin n → Ω₁) :
    TupleEquiv G₂ k (eΩ ∘ I) (eΩ ∘ J) ↔ TupleEquiv G₁ k I J := by
  constructor
  · intro h S hS; obtain ⟨g₂, hg₂⟩ := h S hS; obtain ⟨g₁, rfl⟩ := eG.surjective g₂
    exact ⟨g₁, fun i hi ↦ eΩ.injective (by simpa [heq] using hg₂ i hi)⟩
  · intro h S hS; obtain ⟨g₁, hg₁⟩ := h S hS
    exact ⟨eG g₁, fun i hi ↦ by simp only [Function.comp_apply, ← heq, hg₁ i hi]⟩

end TupleEquiv

section RelationalComplexityDefs

section
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- `r : ℕ` is a relational complexity bound for `G` acting on `Ω` if `2 ≤ r` and for every `n`,
any two `r`-equivalent `n`-tuples lie in the same `G`-orbit. -/
def IsRelationalComplexityBound (r : ℕ) : Prop :=
  2 ≤ r ∧ ∀ (n : ℕ) (I J : Fin n → Ω), TupleEquiv G r I J → ∃ g : G, g • I = J

theorem isRelationalComplexityBound_def (r : ℕ) :
    IsRelationalComplexityBound G Ω r ↔
      2 ≤ r ∧ ∀ (n : ℕ) (I J : Fin n → Ω), TupleEquiv G r I J → ∃ g : G, g • I = J := by rfl

/-- The relational complexity `rc(G)` of the action of `G` on `Ω`: the least `r ≥ 2` such that
`r`-equivalence of finite tuples implies `G`-orbit equivalence (defaulting to `0` if unbounded). -/
noncomputable def relationalComplexity : ℕ := sInf {r : ℕ | IsRelationalComplexityBound G Ω r}

theorem relationalComplexity_def :
    relationalComplexity G Ω = sInf {r : ℕ | IsRelationalComplexityBound G Ω r} := by rfl
end

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- `IsRelationalComplexityBound G Ω r` only needs to be checked on tuples of length `n ≥ r`. -/
theorem isRelationalComplexityBound_iff_ge (r : ℕ) :
    IsRelationalComplexityBound G Ω r ↔
      2 ≤ r ∧ ∀ (n : ℕ), r ≤ n → ∀ (I J : Fin n → Ω), TupleEquiv G r I J → ∃ g : G, g • I = J := by
  rw [isRelationalComplexityBound_def]
  refine and_congr_right fun _ ↦ ⟨fun h n _ ↦ h n, fun h n I J hIJ ↦ ?_⟩
  by_cases hrn : r ≤ n
  · exact h n hrn I J hIJ
  · exact (tupleEquiv_self_iff I J).mp (hIJ.mono_left (le_of_not_ge hrn))

/-- Monotonicity of `IsRelationalComplexityBound`. -/
theorem IsRelationalComplexityBound.mono {r₁ r₂ : ℕ} (h : IsRelationalComplexityBound G Ω r₁)
    (hle : r₁ ≤ r₂) : IsRelationalComplexityBound G Ω r₂ :=
  ⟨h.1.trans hle, fun n I J hIJ ↦ h.2 n I J (hIJ.mono_left hle)⟩

end RelationalComplexityDefs

/-! ### Almost Independent Obstructions and Fundamental Inequalities -/

section RelationalComplexityTheory
variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- If `2 ≤ m` and `I, J : Fin (m + 1) → Ω` are `m`-equivalent but not in the same `G`-orbit, then
both `I` and `J` are injective. -/
theorem injective_of_tupleEquiv_not_orbit {m : ℕ} (hm : 2 ≤ m) {I J : Fin (m + 1) → Ω}
    (heq : TupleEquiv G m I J) (hnot : ¬ ∃ g : G, g • I = J) :
    Function.Injective I ∧ Function.Injective J := by
  have hinj : ∀ (I' J' : Fin (m + 1) → Ω),
      TupleEquiv G m I' J' → (¬ ∃ g : G, g • I' = J') → Function.Injective I' := by
    intro I' J' heq' hnot' a b hab; by_contra hne
    obtain ⟨g, hg⟩ := heq' (Finset.univ.erase b) (by simp [Finset.card_erase_of_mem])
    obtain ⟨h, hh⟩ := heq' {a, b} (Finset.card_le_two.trans hm)
    have hJab : J' a = J' b := by rw [← hh a (by simp), ← hh b (by simp), hab]
    apply hnot'; refine ⟨g, funext fun i ↦ ?_⟩; change g • I' i = J' i
    by_cases hib : i = b
    · subst hib; rw [← hab, ← hJab]; exact hg a (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)
    · exact hg i (Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩)
  exact ⟨hinj I J heq hnot,
    hinj J I heq.symm fun ⟨g, hg⟩ ↦ hnot ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

/-- If `I, J : Fin (m + 1) → Ω` are `m`-equivalent but not in the same `G`-orbit, then
`Set.range I` is `G`-almost independent. -/
theorem isAlmostIndependentSet_range_of_tupleEquiv_not_orbit_of_injective {m : ℕ}
    {I J : Fin (m + 1) → Ω} (heq : TupleEquiv G m I J) (hnot : ¬ ∃ g : G, g • I = J) :
    IsAlmostIndependentSet G (Set.range I) := by
  rw [isAlmostIndependentSet_def]; rintro _ ⟨a, rfl⟩
  rw [isIndependentSet_iff_exists_smul_ne]; rintro _ ⟨⟨b, rfl⟩, hba⟩
  have hba_idx : b ≠ a := fun h ↦ hba (congrArg I h)
  obtain ⟨ga, hga⟩ := heq (Finset.univ.erase a) (by simp [Finset.card_erase_of_mem])
  obtain ⟨gb, hgb⟩ := heq (Finset.univ.erase b) (by simp [Finset.card_erase_of_mem])
  refine ⟨ga⁻¹ * gb, ?_, fun hfix ↦ ?_⟩
  · rintro _ ⟨⟨c, rfl⟩, hca⟩ hcb
    rw [mul_smul, hgb c (Finset.mem_erase.mpr ⟨fun h ↦ hcb (congrArg I h), Finset.mem_univ c⟩),
      ← hga c (Finset.mem_erase.mpr ⟨fun h ↦ hca (congrArg I h), Finset.mem_univ c⟩),
      inv_smul_smul]
  · have hgb_b : gb • I b = J b := by
      have h1 : ga • (ga⁻¹ * gb) • I b = ga • I b := congrArg (ga • ·) hfix
      rw [mul_smul, smul_inv_smul] at h1
      rw [h1, hga b (Finset.mem_erase.mpr ⟨hba_idx, Finset.mem_univ b⟩)]
    apply hnot; refine ⟨gb, funext fun i ↦ ?_⟩; change gb • I i = J i
    by_cases hib : i = b
    · subst hib; exact hgb_b
    · exact hgb i (Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩)

/-- Key obstruction lemma: if `2 ≤ m` and `I, J : Fin (m + 1) → Ω` are `m`-equivalent but not in
the same `G`-orbit, then `I` and `J` are injective and both `Set.range I` and `Set.range J` are
`G`-almost independent sets. -/
theorem isAlmostIndependentSet_range_of_tupleEquiv_not_orbit {m : ℕ} (hm : 2 ≤ m)
    {I J : Fin (m + 1) → Ω} (heq : TupleEquiv G m I J) (hnot : ¬ ∃ g : G, g • I = J) :
    Function.Injective I ∧ Function.Injective J ∧
      IsAlmostIndependentSet G (Set.range I) ∧ IsAlmostIndependentSet G (Set.range J) := by
  obtain ⟨hI, hJ⟩ := injective_of_tupleEquiv_not_orbit hm heq hnot
  have hnot' : ¬ ∃ g : G, g • J = I := fun ⟨g, hg⟩ ↦ hnot ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  exact ⟨hI, hJ,
    isAlmostIndependentSet_range_of_tupleEquiv_not_orbit_of_injective heq hnot,
    isAlmostIndependentSet_range_of_tupleEquiv_not_orbit_of_injective heq.symm hnot'⟩

/-- Under the hypotheses of `isAlmostIndependentSet_range_of_tupleEquiv_not_orbit`, the image
finset `Finset.univ.image I` has cardinality `m + 1` and is `G`-almost independent. -/
theorem card_image_eq_of_tupleEquiv_not_orbit [DecidableEq Ω] {m : ℕ} (hm : 2 ≤ m)
    {I J : Fin (m + 1) → Ω} (heq : TupleEquiv G m I J) (hnot : ¬ ∃ g : G, g • I = J) :
    (Finset.univ.image I).card = m + 1 ∧
      IsAlmostIndependentSet G ((Finset.univ.image I : Finset Ω) : Set Ω) := by
  obtain ⟨hI, _, hAI, _⟩ := isAlmostIndependentSet_range_of_tupleEquiv_not_orbit hm heq hnot
  exact ⟨by rw [Finset.card_image_of_injective _ hI]; simp, by simpa [Finset.coe_image] using hAI⟩

private lemma tupleEquiv_of_forall_succAbove {m : ℕ} {I J : Fin (m + 1) → Ω}
    (h : ∀ k : Fin (m + 1), ∃ g : G, g • (I ∘ k.succAbove) = J ∘ k.succAbove) :
    TupleEquiv G m I J := by
  intro S hS
  have hSlt : S.card < m + 1 := Nat.lt_succ_of_le hS
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), k ∉ S := by
    by_contra hall; push Not at hall
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hSlt; omega
  obtain ⟨g, hg⟩ := h k
  refine ⟨g, fun i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ k from fun he ↦ hk (he ▸ hi))
  exact congrFun hg j

/-- For any finite `Ω`, `max 2 (height G Ω + 1)` is a relational complexity bound. -/
theorem isRelationalComplexityBound_max_two_height_succ [Finite Ω] :
    IsRelationalComplexityBound G Ω (max 2 (height G Ω + 1)) := by
  classical
  refine ⟨le_max_left _ _, fun n ↦ ?_⟩
  induction n with
  | zero => intro _ _ _; exact ⟨1, funext fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro I J hIJ
    by_cases hle : m + 1 ≤ max 2 (height G Ω + 1)
    · exact (tupleEquiv_self_iff I J).mp (hIJ.mono_left hle)
    · push Not at hle; by_contra hnot
      have hIJ_m : TupleEquiv G m I J :=
        tupleEquiv_of_forall_succAbove fun k ↦ ih (I ∘ k.succAbove) (J ∘ k.succAbove) (hIJ.comp _)
      obtain ⟨hcard, hAI⟩ := card_image_eq_of_tupleEquiv_not_orbit (by omega) hIJ_m hnot
      let S := Finset.univ.image I
      have h0mem : I 0 ∈ S := Finset.mem_image_of_mem I (Finset.mem_univ 0)
      have hind : IsIndependentSet G ((S.erase (I 0) : Finset Ω) : Set Ω) := by
        rw [Finset.coe_erase]; exact hAI (I 0) (Finset.mem_coe.mpr h0mem)
      have hle_H : (S.erase (I 0)).card ≤ height G Ω := le_height_of_isIndependentSet hind
      have hcard_erase : (S.erase (I 0)).card = m := by
        rw [Finset.card_erase_of_mem h0mem, hcard]; omega
      omega

private lemma nonempty_rc_set [Finite Ω] :
    {r : ℕ | IsRelationalComplexityBound G Ω r}.Nonempty :=
  ⟨max 2 (height G Ω + 1), isRelationalComplexityBound_max_two_height_succ⟩

/-- On a finite set `Ω`, `2 ≤ relationalComplexity G Ω`. -/
theorem two_le_relationalComplexity [Finite Ω] : 2 ≤ relationalComplexity G Ω :=
  (Nat.sInf_mem (nonempty_rc_set (G := G) (Ω := Ω))).1

/-- On a finite set `Ω`, `relationalComplexity G Ω ≤ r ↔ IsRelationalComplexityBound G Ω r`. -/
theorem relationalComplexity_le_iff [Finite Ω] {r : ℕ} :
    relationalComplexity G Ω ≤ r ↔ IsRelationalComplexityBound G Ω r :=
  ⟨fun hr ↦ (Nat.sInf_mem (nonempty_rc_set (G := G) (Ω := Ω))).mono hr, fun h ↦ Nat.sInf_le h⟩

/-- On a finite set `Ω`, if `I, J : Fin n → Ω` are `r`-equivalent but not in the same `G`-orbit,
then `r < relationalComplexity G Ω`. -/
theorem lt_relationalComplexity_of_tupleEquiv_not_orbit [Finite Ω] {r n : ℕ}
    {I J : Fin n → Ω} (hIJ : TupleEquiv G r I J) (hnot : ¬ ∃ g : G, g • I = J) :
    r < relationalComplexity G Ω := by
  by_contra hle; push Not at hle
  exact hnot ((relationalComplexity_le_iff.mp hle).2 n I J hIJ)

/-- Minimal witness lemma: on a finite set `Ω`, if `2 ≤ r` and `r < relationalComplexity G Ω`, then
there exist `m ≥ r` and `I, J : Fin (m + 1) → Ω` which are `m`-equivalent but not in the same
`G`-orbit. -/
theorem exists_minimal_tupleEquiv_not_orbit_of_lt_relationalComplexity [Finite Ω] {r : ℕ}
    (hr : 2 ≤ r) (hlt : r < relationalComplexity G Ω) :
    ∃ m, r ≤ m ∧ ∃ I J : Fin (m + 1) → Ω, TupleEquiv G m I J ∧ ¬ ∃ g : G, g • I = J := by
  have hnot_bound : ¬ IsRelationalComplexityBound G Ω r :=
    fun hb ↦ not_le_of_gt hlt (relationalComplexity_le_iff.mpr hb)
  rw [isRelationalComplexityBound_def] at hnot_bound; push Not at hnot_bound
  obtain ⟨n₀, I₀, J₀, hIJ₀, hnot₀⟩ := hnot_bound hr
  let P : ℕ → Prop := fun n ↦ ∃ I J : Fin n → Ω, TupleEquiv G r I J ∧ ¬ ∃ g : G, g • I = J
  have hP_nonempty : {n : ℕ | P n}.Nonempty := ⟨n₀, I₀, J₀, hIJ₀, fun ⟨g, hg⟩ ↦ hnot₀ g hg⟩
  set n := sInf {k : ℕ | P k}
  obtain ⟨I, J, hIJ, hnot⟩ := Nat.sInf_mem hP_nonempty
  have hgt : r < n := by
    by_contra hle; push Not at hle
    exact hnot ((tupleEquiv_self_iff I J).mp (hIJ.mono_left hle))
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let e : Fin (m + 1) ≃ Fin n := Equiv.cast (by rw [hm])
  let I' : Fin (m + 1) → Ω := I ∘ e
  let J' : Fin (m + 1) → Ω := J ∘ e
  have hIJ' : TupleEquiv G r I' J' := hIJ.comp e
  have hnot' : ¬ ∃ g : G, g • I' = J' := fun ⟨g, hg⟩ ↦
    hnot ⟨g, funext fun i ↦ by simpa [I', J', e] using congrFun hg (e.symm i)⟩
  refine ⟨m, by omega, I', J', tupleEquiv_of_forall_succAbove fun k ↦ ?_, hnot'⟩
  by_contra hnot_comp
  have hle : n ≤ m := Nat.sInf_le ⟨I' ∘ k.succAbove, J' ∘ k.succAbove, hIJ'.comp _, hnot_comp⟩
  omega

/-- On a finite set `Ω`, `relationalComplexity G Ω ≤ max 2 (height G Ω + 1)`. -/
theorem relationalComplexity_le_max_two_height_succ [Finite Ω] :
    relationalComplexity G Ω ≤ max 2 (height G Ω + 1) :=
  relationalComplexity_le_iff.mpr isRelationalComplexityBound_max_two_height_succ

/-- For a faithful action of a nontrivial group `G` on a finite set `Ω`,
`relationalComplexity G Ω ≤ height G Ω + 1`. -/
theorem relationalComplexity_le_height_succ [Finite Ω] [FaithfulSMul G Ω] [Nontrivial G] :
    relationalComplexity G Ω ≤ height G Ω + 1 := by
  have h1 : 1 ≤ height G Ω := one_le_height_of_nontrivial
  have hmax : max 2 (height G Ω + 1) = height G Ω + 1 := max_eq_right (by omega)
  simpa [hmax] using relationalComplexity_le_max_two_height_succ (G := G) (Ω := Ω)

/-- If `H ≤ G` and `1 ≤ height G Ω` on a finite set `Ω`, then
`relationalComplexity H Ω ≤ height G Ω + 1`. -/
theorem relationalComplexity_subgroup_le_height_succ [Finite Ω] (H : Subgroup G)
    (hH : 1 ≤ height G Ω) : relationalComplexity H Ω ≤ height G Ω + 1 :=
  calc relationalComplexity H Ω
      ≤ max 2 (height H Ω + 1) := relationalComplexity_le_max_two_height_succ
    _ ≤ max 2 (height G Ω + 1) := max_le_max_left 2 (Nat.succ_le_succ (height_subgroup_le H))
    _ = height G Ω + 1 := max_eq_right (by omega)

/-- On a finite set `Ω`, if `2 < relationalComplexity G Ω`, then there exists a `G`-almost
independent finset of cardinality at least `relationalComplexity G Ω`. -/
theorem exists_isAlmostIndependentSet_of_two_lt_relationalComplexity [Finite Ω]
    (hgt : 2 < relationalComplexity G Ω) :
    ∃ S : Finset Ω, relationalComplexity G Ω ≤ S.card ∧ IsAlmostIndependentSet G (S : Set Ω) := by
  classical
  have hr2 : 2 ≤ relationalComplexity G Ω - 1 := by omega
  have hrlt : relationalComplexity G Ω - 1 < relationalComplexity G Ω := by omega
  obtain ⟨m, hm, I, J, hIJ, hnot⟩ :=
    exists_minimal_tupleEquiv_not_orbit_of_lt_relationalComplexity hr2 hrlt
  obtain ⟨hcard, hAI⟩ := card_image_eq_of_tupleEquiv_not_orbit (hr2.trans hm) hIJ hnot
  exact ⟨Finset.univ.image I, by omega, hAI⟩

/-- On a finite set `Ω` with `1 ≤ height G Ω`, if `relationalComplexity G Ω = height G Ω + 1`,
then there exists a `G`-almost independent finset of cardinality `height G Ω + 1`. -/
theorem exists_isAlmostIndependentSet_card_eq_of_eq_height_succ [Finite Ω]
    (hH : 1 ≤ height G Ω) (heq : relationalComplexity G Ω = height G Ω + 1) :
    ∃ S : Finset Ω, S.card = height G Ω + 1 ∧ IsAlmostIndependentSet G (S : Set Ω) := by
  classical
  by_cases hH1 : height G Ω = 1
  · obtain ⟨S, hScard, hSind⟩ := exists_isIndependentSet_card_eq_height (G := G) (Ω := Ω)
    rw [hH1] at hScard; obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hScard
    obtain ⟨g, hg⟩ : ∃ g : G, g • x ≠ x := by
      rwa [hx, Finset.coe_singleton, isIndependentSet_singleton_iff] at hSind
    refine ⟨{x, g • x}, by rw [Finset.card_pair hg.symm, hH1], ?_⟩
    rw [isAlmostIndependentSet_def]; intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · have hdiff : ({y, g • y} : Set Ω) \ {y} = {g • y} := by ext z; simp [hg.symm]
      rw [Finset.coe_insert, Finset.coe_singleton, hdiff, isIndependentSet_singleton_iff]
      exact ⟨g⁻¹, fun h ↦ hg (by simpa [inv_smul_smul] using h.symm)⟩
    · have hdiff : ({x, g • x} : Set Ω) \ {g • x} = {x} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hg.symm⟩⟩
      rw [Finset.coe_insert, Finset.coe_singleton, hdiff, isIndependentSet_singleton_iff]
      exact ⟨g, hg⟩
  · have hgt : 2 < relationalComplexity G Ω := by omega
    obtain ⟨S, hSle, hSAI⟩ := exists_isAlmostIndependentSet_of_two_lt_relationalComplexity hgt
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hind : IsIndependentSet G ((S.erase x : Finset Ω) : Set Ω) := by
      rw [Finset.coe_erase]; exact hSAI x (Finset.mem_coe.mpr hxS)
    have hleH : (S.erase x).card ≤ height G Ω := le_height_of_isIndependentSet hind
    have hcard_erase : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hxS
    exact ⟨S, by omega, hSAI⟩

/-- Equivariant bijections preserve `relationalComplexity`. -/
theorem relationalComplexity_congr {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) :
    relationalComplexity G₁ Ω₁ = relationalComplexity G₂ Ω₂ := by
  have heq' : ∀ (g : G₂) (y : Ω₂), eΩ.symm (g • y) = eG.symm g • eΩ.symm y := fun g y ↦
    eΩ.injective (by simp [heq])
  have hset : {r : ℕ | IsRelationalComplexityBound G₁ Ω₁ r} =
      {r : ℕ | IsRelationalComplexityBound G₂ Ω₂ r} := by
    ext r; simp only [Set.mem_ofPred_eq, isRelationalComplexityBound_def]
    refine and_congr_right fun _ ↦ ⟨fun h n I J hIJ ↦ ?_, fun h n I J hIJ ↦ ?_⟩
    · obtain ⟨g₁, hg₁⟩ := h n (eΩ.symm ∘ I) (eΩ.symm ∘ J)
        ((tupleEquiv_iff_of_equivariant eG.symm eΩ.symm heq' r I J).mpr hIJ)
      exact ⟨eG g₁, funext fun i ↦ eΩ.symm.injective (by simpa [heq'] using congrFun hg₁ i)⟩
    · obtain ⟨g₂, hg₂⟩ := h n (eΩ ∘ I) (eΩ ∘ J)
        ((tupleEquiv_iff_of_equivariant eG eΩ heq r I J).mpr hIJ)
      obtain ⟨g₁, rfl⟩ := eG.surjective g₂
      exact ⟨g₁, funext fun i ↦ eΩ.injective (by simpa [heq] using congrFun hg₂ i)⟩
  rw [relationalComplexity_def, relationalComplexity_def, hset]

end RelationalComplexityTheory

/-! ### Concrete Witnesses and Sharpness -/

section Witnesses

/-- For any finite set `Ω`, the symmetric group `Equiv.Perm Ω` has relational complexity `2`. -/
theorem relationalComplexity_perm_eq_two {Ω : Type*} [Finite Ω] :
    relationalComplexity (Equiv.Perm Ω) Ω = 2 := by
  classical
  have hbound : IsRelationalComplexityBound (Equiv.Perm Ω) Ω 2 := by
    refine ⟨le_rfl, fun n I J hIJ ↦ ?_⟩
    have hiff : ∀ i j : Fin n, I i = I j ↔ J i = J j := fun i j ↦ by
      obtain ⟨σ, hσ⟩ := hIJ {i, j} Finset.card_le_two
      rw [← hσ i (by simp), ← hσ j (by simp)]; exact σ.injective.eq_iff.symm
    let S := Finset.univ.image I; let T := Finset.univ.image J
    let f : S → T := fun x ↦
      ⟨J (Finset.mem_image.mp x.2).choose, Finset.mem_image_of_mem J (Finset.mem_univ _)⟩
    have hf_eq : ∀ i : Fin n,
        (f ⟨I i, Finset.mem_image_of_mem I (Finset.mem_univ i)⟩).1 = J i := fun i ↦
      (hiff _ i).mp
        (Finset.mem_image.mp (Finset.mem_image_of_mem I (Finset.mem_univ i))).choose_spec.2
    let eST : S ≃ T := Equiv.ofBijective f
      ⟨fun x y hxy ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp y.2
          have hx : x = ⟨I i, Finset.mem_image_of_mem I (Finset.mem_univ i)⟩ := Subtype.ext hi.symm
          have hy : y = ⟨I j, Finset.mem_image_of_mem I (Finset.mem_univ j)⟩ := Subtype.ext hj.symm
          rw [hx, hy] at hxy ⊢
          exact Subtype.ext ((hiff i j).mpr (by
            have hval := congrArg Subtype.val hxy; rwa [hf_eq i, hf_eq j] at hval)),
        fun y ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.2
          exact ⟨⟨I i, Finset.mem_image_of_mem I (Finset.mem_univ i)⟩,
            Subtype.ext ((hf_eq i).trans hi)⟩⟩
    have : Fintype Ω := Fintype.ofFinite Ω
    have hcard_eq : Fintype.card {x : Ω // x ∉ S} = Fintype.card {x : Ω // x ∉ T} := by
      have h1 := Fintype.card_congr eST
      have h2 := Fintype.card_subtype_compl (fun x : Ω ↦ x ∈ S)
      have h3 := Fintype.card_subtype_compl (fun x : Ω ↦ x ∈ T)
      omega
    let σ : Equiv.Perm Ω := (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr eST (Fintype.equivOfCardEq hcard_eq)).trans (Equiv.sumCompl (· ∈ T)))
    refine ⟨σ, funext fun i ↦ ?_⟩; change σ (I i) = J i
    have hmem : I i ∈ S := Finset.mem_image_of_mem I (Finset.mem_univ i)
    simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact hf_eq i
  exact le_antisymm (relationalComplexity_le_iff.mpr hbound) two_le_relationalComplexity

/-- On a finite nonempty type, no permutation can fix all points except one. -/
private lemma height_le_card_sub_one {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    [Nonempty Ω] : height G Ω ≤ Nat.card Ω - 1 := by
  rw [height_le_iff]; intro S hS; by_contra hgt
  have hpos : 0 < Nat.card Ω := Nat.card_pos
  have hcard : S.card = Nat.card Ω := by have := S.card_le_natCard; omega
  have : Fintype Ω := Fintype.ofFinite Ω
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by rwa [← Nat.card_eq_fintype_card])
  rw [huniv, Finset.coe_univ, isIndependentSet_iff_exists_smul_ne] at hS
  obtain ⟨x⟩ := ‹Nonempty Ω›
  obtain ⟨g, hfix, hmove⟩ := hS x (Set.mem_univ x)
  exact hmove ((MulAction.toPerm g).injective (hfix (g • x) (Set.mem_univ _) hmove))

/-- Helper for `IsIndependentSet` on a pair `{a, b}`. -/
private lemma isIndependentSet_pair_of_witness {G Ω : Type*} [Group G] [MulAction G Ω]
    [DecidableEq Ω] {a b : Ω} {ga gb : G} (ha_fix : ga • b = b) (ha_move : ga • a ≠ a)
    (hb_fix : gb • a = a) (hb_move : gb • b ≠ b) :
    IsIndependentSet G (({a, b} : Finset Ω) : Set Ω) := by
  rw [isIndependentSet_iff_exists_smul_ne]; intro x hx
  rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl
  · refine ⟨ga, fun y hy hya ↦ ?_, ha_move⟩
    rcases (by simpa using hy : y = x ∨ y = b) with rfl | rfl
    · exact absurd rfl hya
    · exact ha_fix
  · refine ⟨gb, fun y hy hyb ↦ ?_, hb_move⟩
    rcases (by simpa using hy : y = a ∨ y = x) with rfl | rfl
    · exact hb_fix
    · exact absurd rfl hyb

/-- The symmetric group `Equiv.Perm (Fin 2)` acting on `Fin 2` has height `1`. -/
theorem height_perm_fin_two : height (Equiv.Perm (Fin 2)) (Fin 2) = 1 := by
  have h1 : 1 ≤ height (Equiv.Perm (Fin 2)) (Fin 2) := one_le_height_of_nontrivial
  have hle : height (Equiv.Perm (Fin 2)) (Fin 2) ≤ 1 := by
    simpa [Nat.card_eq_fintype_card] using
      height_le_card_sub_one (G := Equiv.Perm (Fin 2)) (Ω := Fin 2)
  omega

/-- The symmetric group `Equiv.Perm (Fin 3)` acting on `Fin 3` has height `2`. -/
theorem height_perm_fin_three : height (Equiv.Perm (Fin 3)) (Fin 3) = 2 := by
  have hge : 2 ≤ height (Equiv.Perm (Fin 3)) (Fin 3) := by
    simpa using le_height_of_isIndependentSet <| isIndependentSet_pair_of_witness
      (G := Equiv.Perm (Fin 3)) (a := (0 : Fin 3)) (b := 1)
      (ga := Equiv.swap 0 2) (gb := Equiv.swap 1 2) (by decide) (by decide) (by decide) (by decide)
  have hle : height (Equiv.Perm (Fin 3)) (Fin 3) ≤ 2 := by
    simpa [Nat.card_eq_fintype_card] using
      height_le_card_sub_one (G := Equiv.Perm (Fin 3)) (Ω := Fin 3)
  omega

/-- An even permutation of `Fin 4` fixing two distinct points must be the identity. -/
private lemma even_perm_fin_four_eq_one_of_fix_two {σ : Equiv.Perm (Fin 4)}
    (hsign : Equiv.Perm.sign σ = 1) {a b : Fin 4} (hab : a ≠ b) (ha : σ a = a) (hb : σ b = b) :
    σ = 1 := by
  by_contra hne
  obtain ⟨c, hc⟩ : ∃ c : Fin 4, σ c ≠ c := by
    by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
  have hca : c ≠ a := fun h ↦ hc (h ▸ ha); have hcb : c ≠ b := fun h ↦ hc (h ▸ hb)
  have hσca : σ c ≠ a := fun h ↦ hca (σ.injective (h.trans ha.symm))
  have hσcb : σ c ≠ b := fun h ↦ hcb (σ.injective (h.trans hb.symm))
  have huniv : ({a, b, c, σ c} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hc.symm]
      · rfl
      · simp [hcb.symm, hσcb.symm]
      · simp [hab, hca.symm, hσca.symm])
  have hmem : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = σ c := fun x ↦ by
    have hx : x ∈ ({a, b, c, σ c} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hσeq : σ = Equiv.swap c (σ c) := by
    ext x; rcases hmem x with rfl | rfl | rfl | rfl
    · rw [ha, Equiv.swap_apply_of_ne_of_ne hca.symm hσca.symm]
    · rw [hb, Equiv.swap_apply_of_ne_of_ne hcb.symm hσcb.symm]
    · rw [Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_right]
      rcases hmem (σ (σ c)) with h | h | h | h
      · exact absurd (σ.injective (h.trans ha.symm)) hσca
      · exact absurd (σ.injective (h.trans hb.symm)) hσcb
      · exact congrArg Fin.val h
      · exact absurd (σ.injective h) hc
  rw [hσeq, Equiv.Perm.sign_swap hc.symm] at hsign
  exact absurd hsign (by decide)

/-- The alternating group `alternatingGroup (Fin 4)` acting on `Fin 4` has height `2`. -/
theorem height_alternatingGroup_fin_four : height (alternatingGroup (Fin 4)) (Fin 4) = 2 := by
  have hge : 2 ≤ height (alternatingGroup (Fin 4)) (Fin 4) := by
    let ga : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let gb : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    simpa using le_height_of_isIndependentSet <| isIndependentSet_pair_of_witness
      (a := (0 : Fin 4)) (b := 1) (ga := ga) (gb := gb)
      (by change ga.1 1 = 1; decide) (by change ga.1 0 ≠ 0; decide)
      (by change gb.1 0 = 0; decide) (by change gb.1 1 ≠ 1; decide)
  have hle : height (alternatingGroup (Fin 4)) (Fin 4) ≤ 2 := by
    rw [height_le_iff]; intro S hS; by_contra hgt
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨⟨σ, hσ⟩, hfix, hmove⟩ :=
      (isIndependentSet_iff_exists_smul_ne _ (S : Set (Fin 4))).mp hS x (Finset.mem_coe.mpr hx)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [Finset.card_erase_of_mem hx]; omega)
    have hσ1 : σ = 1 := even_perm_fin_four_eq_one_of_fix_two
      (Equiv.Perm.mem_alternatingGroup.mp hσ) hab
      (hfix a (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha))
      (hfix b (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb))
    exact hmove (by change σ x = x; rw [hσ1]; rfl)
  omega

/-- The alternating group `alternatingGroup (Fin 4)` acting on `Fin 4` has relational complexity
`3`, showing sharpness of `relationalComplexity G Ω ≤ height G Ω + 1`. -/
theorem relationalComplexity_alternatingGroup_fin_four :
    relationalComplexity (alternatingGroup (Fin 4)) (Fin 4) = 3 := by
  have hle : relationalComplexity (alternatingGroup (Fin 4)) (Fin 4) ≤ 3 := by
    have : Nontrivial (alternatingGroup (Fin 4)) := ⟨⟨1, ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, fun h ↦
        (by decide : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2)
          (congrArg Subtype.val h)⟩⟩
    simpa [height_alternatingGroup_fin_four] using
      relationalComplexity_le_height_succ (G := alternatingGroup (Fin 4)) (Ω := Fin 4)
  have hgt : 2 < relationalComplexity (alternatingGroup (Fin 4)) (Fin 4) := by
    let I : Fin 3 → Fin 4 := ![0, 1, 2]; let J : Fin 3 → Fin 4 := ![1, 0, 2]
    have hIJ : TupleEquiv (alternatingGroup (Fin 4)) 2 I J := by
      rw [tupleEquiv_iff_forall_card_eq (by omega)]; intro S hS
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (show (Finset.univ \ S).card = 1 by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hS])
      have hS_eq : S = Finset.univ.erase k := by
        ext i; have hi : i ∈ Finset.univ \ S ↔ i = k := by rw [hk]; simp
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [hS_eq]
      let witness : Fin 3 → Equiv.Perm (Fin 4) :=
        ![Equiv.swap 0 1 * Equiv.swap 0 3, Equiv.swap 0 1 * Equiv.swap 1 3,
          Equiv.swap 0 1 * Equiv.swap 2 3]
      refine ⟨⟨witness k, Equiv.Perm.mem_alternatingGroup.mpr (by fin_cases k <;> decide)⟩,
        fun i hi ↦ ?_⟩
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      change witness k (I i) = J i
      fin_cases k <;> fin_cases i <;> first | exact absurd rfl hik | decide
    have hnot : ¬ ∃ g : alternatingGroup (Fin 4), g • I = J := by
      rintro ⟨⟨σ, hσ⟩, hσIJ⟩
      have h0 : σ 0 = 1 := congrFun hσIJ 0; have h1 : σ 1 = 0 := congrFun hσIJ 1
      have h2 : σ 2 = 2 := congrFun hσIJ 2
      have h3 : σ 3 = 3 := by
        generalize hval : σ 3 = v; fin_cases v
        · exact absurd (σ.injective (hval.trans h1.symm)) (by decide)
        · exact absurd (σ.injective (hval.trans h0.symm)) (by decide)
        · exact absurd (σ.injective (hval.trans h2.symm)) (by decide)
        · rfl
      have hσ1 := even_perm_fin_four_eq_one_of_fix_two (Equiv.Perm.mem_alternatingGroup.mp hσ)
        (by decide : (2 : Fin 4) ≠ 3) h2 h3
      rw [hσ1] at h0; exact (by decide : (0 : Fin 4) ≠ 1) h0
    exact lt_relationalComplexity_of_tupleEquiv_not_orbit hIJ hnot
  omega

end Witnesses

end MulAction

end PaperLib
