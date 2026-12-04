module

public import PaperLib.GroupTheory.Geometric.MixedIdentity.HullOsin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import TauCeti.Topology.Algebra.Group.Perm

import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.WithBot

/-!
# Highly Homogeneous Permutation Groups and Canonical Order-Type Relations

This module develops the core relations, automorphism subgroups, topological density criteria,
basepoint-cut linearizations, and rational witnesses underlying Cameron's classification of
highly homogeneous infinite permutation groups:

It defines `MulAction.IsHighlyTransitive` and `MulAction.IsHighlyHomogeneous`, linearly induced
betweenness, cyclic, and separation relations with their automorphism subgroups and index-two
inclusions, pointwise-convergence density criteria on `Equiv.Perm S`, basepoint-cut linearizations
`Order.cutLinearOrder`, and rational sharpness witnesses.

## Main declarations

- `MulAction.IsHighlyTransitive`, `MulAction.isHighlyTransitive_def`,
  `MulAction.isHighlyTransitive_iff`, `MulAction.IsHighlyHomogeneous`,
  `MulAction.isHighlyHomogeneous_def`, `MulAction.isHighlyHomogeneous_iff`,
  `MulAction.isHighlyHomogeneous_iff_forall_isPretransitive_powersetCard`,
  `MulAction.IsHighlyTransitive.isHighlyHomogeneous`,
  `MulAction.IsHighlyHomogeneous.isPretransitive`.
- `Order.linearBetweenness`, `Order.linearBetweenness_def`, `Order.linearBetweenness_iff`,
  `Order.linearCyclicOrder`, `Order.linearCyclicOrder_def`, `Order.linearCyclicOrder_iff`,
  `Order.linearSeparation`, `Order.linearSeparation_def`, `Order.linearSeparation_iff`,
  `Order.IsDenseLinearBetweenness`, `Order.IsDenseCyclicOrder`, `Order.IsDenseSeparation`.
- `Order.orderAutSubgroup`, `Order.betweennessAutSubgroup`, `Order.cyclicAutSubgroup`,
  `Order.separationAutSubgroup`, `Order.orderAutSubgroupEquivOrderIso`,
  `Order.mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti`,
  `Order.orderAutSubgroup_le_betweennessAutSubgroup`,
  `Order.index_orderAutSubgroup_betweennessAutSubgroup_le`,
  `Order.mem_separationAutSubgroup_iff_preserves_or_reverses_cyclic`,
  `Order.cyclicAutSubgroup_le_separationAutSubgroup`,
  `Order.index_cyclicAutSubgroup_separationAutSubgroup_le`.
- `Equiv.Perm.IsDenseInSubgroup`, `Equiv.Perm.isDenseInSubgroup_def`,
  `Equiv.Perm.isDenseInSubgroup_iff_forall_finset`, `Equiv.Perm.dense_iff_forall_finset`,
  `Equiv.Perm.dense_iff_isHighlyTransitive`.
- `Order.cutLinearOrder`, `Order.cutLinearOrder_lt_iff`, `Order.denselyOrdered_cutLinearOrder`,
  `Order.noMinOrder_cutLinearOrder`, `Order.noMaxOrder_cutLinearOrder`,
  `Order.extendFixingPoint`, `Order.map_extendFixingPoint_orderAutSubgroup`,
  `Order.map_extendFixingPoint_betweennessAutSubgroup`, `Order.ratNegPerm`,
  `Order.index_orderAutSubgroup_betweennessAutSubgroup_rat`,
  `Order.index_cyclicAutSubgroup_separationAutSubgroup_rat`, `Order.ratNegInvOrderIso`,
  `Order.nonempty_ratNeZero_orderIso_rat`.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

section HighTransitivityAndHomogeneity

namespace MulAction

open PaperLib.MulAction (IsHighlyTransitive isHighlyTransitive_iff isHighlyTransitive_def)
open PaperLib.MulAction.IsHighlyTransitive

/-- A group action of `G` on `S` is *highly homogeneous* if for every pair of finite subsets
`A, B : Finset S` of equal cardinality, some `g : G` maps `A` onto `B`. Defined directly via
`Finset.map` to avoid `[DecidableEq S]` in the signature. -/
def IsHighlyHomogeneous (G S : Type*) [Group G] [MulAction G S] : Prop :=
  ∀ (A B : Finset S), A.card = B.card → ∃ g : G, A.map (toPerm g).toEmbedding = B

/-- Definitional unfolding of `MulAction.IsHighlyHomogeneous`. -/
theorem isHighlyHomogeneous_def (G S : Type*) [Group G] [MulAction G S] :
    IsHighlyHomogeneous G S =
      ∀ (A B : Finset S), A.card = B.card → ∃ g : G, A.map (toPerm g).toEmbedding = B := rfl

/-- Characterization of `MulAction.IsHighlyHomogeneous`. -/
@[simp, grind =]
theorem isHighlyHomogeneous_iff {G S : Type*} [Group G] [MulAction G S] :
    IsHighlyHomogeneous G S ↔
      ∀ (A B : Finset S), A.card = B.card → ∃ g : G, A.map (toPerm g).toEmbedding = B := Iff.rfl

variable {G S : Type*} [Group G] [MulAction G S]

/-- A highly transitive action is pretransitive (`1`-transitive). -/
theorem IsHighlyTransitive.isPretransitive (h : IsHighlyTransitive G S) :
    IsPretransitive G S := is_one_pretransitive_iff.mp (h.isMultiplyPretransitive 1)

private lemma finset_map_toPerm_eq_smul [DecidableEq S] (g : G) (A : Finset S) :
    A.map (toPerm g).toEmbedding = g • A := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply, Finset.mem_smul_finset]

/-- When `[DecidableEq S]`, `IsHighlyHomogeneous G S` is equivalent to pretransitivity on
`Set.powersetCard S n` for every `n : ℕ`. -/
theorem isHighlyHomogeneous_iff_forall_isPretransitive_powersetCard [DecidableEq S] :
    IsHighlyHomogeneous G S ↔ ∀ n : ℕ, IsPretransitive G (Set.powersetCard S n) := by
  constructor
  · intro h n
    refine ⟨fun A B ↦ ?_⟩
    obtain ⟨g, hg⟩ := h A.1 B.1 (A.2.trans B.2.symm)
    refine ⟨g, Subtype.ext ?_⟩
    rw [Set.powersetCard.coe_smul, ← finset_map_toPerm_eq_smul]
    exact hg
  · intro h A B hAB
    obtain ⟨g, hg⟩ := (h A.card).exists_smul_eq
      ⟨A, Set.powersetCard.mem_iff.mpr rfl⟩ ⟨B, Set.powersetCard.mem_iff.mpr hAB.symm⟩
    refine ⟨g, ?_⟩
    have hval : g • A = B := by simpa [Set.powersetCard.coe_smul] using congrArg Subtype.val hg
    rwa [finset_map_toPerm_eq_smul]

/-- Every highly transitive action is highly homogeneous. -/
theorem IsHighlyTransitive.isHighlyHomogeneous (h : IsHighlyTransitive G S) :
    IsHighlyHomogeneous G S := by
  classical
  rw [isHighlyHomogeneous_iff_forall_isPretransitive_powersetCard]
  exact fun n ↦ Set.powersetCard.isPretransitive_of_isMultiplyPretransitive G
    (h.isMultiplyPretransitive n)

/-- Every highly homogeneous action is pretransitive on `S`. -/
theorem IsHighlyHomogeneous.isPretransitive (h : IsHighlyHomogeneous G S) :
    IsPretransitive G S := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨g, hg⟩ := h {a} {b} (by simp)
  have hb : b ∈ ({a} : Finset S).map (toPerm g).toEmbedding := hg ▸ Finset.mem_singleton_self b
  rw [Finset.mem_map] at hb
  obtain ⟨x, hx, hgx⟩ := hb
  rw [Finset.mem_singleton] at hx
  exact ⟨g, by simpa [hx] using hgx⟩

/-- An overgroup of a highly homogeneous subgroup acts highly homogeneously. -/
theorem IsHighlyHomogeneous.of_le {G H : Subgroup (Equiv.Perm S)} (hGH : G ≤ H)
    (hG : IsHighlyHomogeneous G S) : IsHighlyHomogeneous H S := by
  intro A B hAB
  obtain ⟨g, hg⟩ := hG A B hAB
  exact ⟨⟨g.1, hGH g.2⟩, hg⟩

/-- Transporting `IsHighlyHomogeneous` across an equivariant bijection with a surjective group
homomorphism. -/
theorem isHighlyHomogeneous_congr {H T : Type*} [Group H] [MulAction H T]
    {σ : G →* H} (hσ : Function.Surjective σ) (f : S ≃ T)
    (hf : ∀ (g : G) (x : S), f (g • x) = σ g • f x) :
    IsHighlyHomogeneous G S ↔ IsHighlyHomogeneous H T := by
  have hf_inv : ∀ (g : G) (y : T), f.symm (σ g • y) = g • f.symm y := fun g y ↦
    f.injective (by simp [hf g (f.symm y)])
  constructor
  · intro h A B hAB
    obtain ⟨g, hg⟩ := h (A.map f.symm.toEmbedding) (B.map f.symm.toEmbedding) (by simpa using hAB)
    refine ⟨σ g, ?_⟩
    ext t; simp only [Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hfa : f.symm (σ g • a) ∈ (A.map f.symm.toEmbedding).map (toPerm g).toEmbedding := by
        rw [hf_inv]
        exact Finset.mem_map.mpr ⟨f.symm a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
      rw [hg, Finset.mem_map] at hfa
      obtain ⟨b, hb, hfb⟩ := hfa
      exact f.symm.injective hfb.symm ▸ hb
    · intro ht
      have hft : f.symm t ∈ B.map f.symm.toEmbedding := Finset.mem_map.mpr ⟨t, ht, rfl⟩
      rw [← hg, Finset.mem_map] at hft
      obtain ⟨x, hx, hgx⟩ := hft
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨a, ha, f.symm.injective (by simpa [hf_inv] using hgx)⟩
  · intro h A B hAB
    obtain ⟨h0, hh0⟩ := h (A.map f.toEmbedding) (B.map f.toEmbedding) (by simpa using hAB)
    obtain ⟨g, rfl⟩ := hσ h0
    refine ⟨g, ?_⟩
    ext s; simp only [Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hfa : f (g • a) ∈ (A.map f.toEmbedding).map (toPerm (σ g)).toEmbedding :=
        Finset.mem_map.mpr ⟨f a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, by simp [hf]⟩
      rw [hh0, Finset.mem_map] at hfa
      obtain ⟨b, hb, hfb⟩ := hfa
      exact f.injective hfb ▸ hb
    · intro hs
      have hfs : f s ∈ B.map f.toEmbedding := Finset.mem_map.mpr ⟨s, hs, rfl⟩
      rw [← hh0, Finset.mem_map] at hfs
      obtain ⟨y, hy, hgy⟩ := hfs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨a, ha, f.injective (by simpa [hf] using hgy)⟩

end MulAction

end HighTransitivityAndHomogeneity

section CanonicalRelations

namespace Order

section BasicRelations

/-- Strict linear betweenness induced by a linear order: `y` lies strictly between `x` and `z`. -/
def linearBetweenness {S : Type*} [LinearOrder S] (x y z : S) : Prop :=
  (x < y ∧ y < z) ∨ (z < y ∧ y < x)

/-- Definitional unfolding of `Order.linearBetweenness`. -/
theorem linearBetweenness_def {S : Type*} [LinearOrder S] (x y z : S) :
    linearBetweenness x y z = ((x < y ∧ y < z) ∨ (z < y ∧ y < x)) := rfl

/-- Characterization of `Order.linearBetweenness`. -/
@[simp, grind =]
theorem linearBetweenness_iff {S : Type*} [LinearOrder S] (x y z : S) :
    linearBetweenness x y z ↔ (x < y ∧ y < z) ∨ (z < y ∧ y < x) := Iff.rfl

/-- Strict cyclic order induced by a linear order: `(x, y, z)` are positively cyclically
ordered. -/
def linearCyclicOrder {S : Type*} [LinearOrder S] (x y z : S) : Prop :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

/-- Definitional unfolding of `Order.linearCyclicOrder`. -/
theorem linearCyclicOrder_def {S : Type*} [LinearOrder S] (x y z : S) :
    linearCyclicOrder x y z = ((x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)) := rfl

/-- Characterization of `Order.linearCyclicOrder`. -/
@[simp, grind =]
theorem linearCyclicOrder_iff {S : Type*} [LinearOrder S] (x y z : S) :
    linearCyclicOrder x y z ↔ (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) := Iff.rfl

/-- Separation relation induced by a linear order: pairs `{a, b}` and `{c, d}` separate each
other in the cyclic order. -/
def linearSeparation {S : Type*} [LinearOrder S] (a b c d : S) : Prop :=
  (linearCyclicOrder a c b ∧ linearCyclicOrder a b d) ∨
    (linearCyclicOrder a d b ∧ linearCyclicOrder a b c)

/-- Definitional unfolding of `Order.linearSeparation`. -/
theorem linearSeparation_def {S : Type*} [LinearOrder S] (a b c d : S) :
    linearSeparation a b c d =
      ((linearCyclicOrder a c b ∧ linearCyclicOrder a b d) ∨
        (linearCyclicOrder a d b ∧ linearCyclicOrder a b c)) := rfl

/-- Characterization of `Order.linearSeparation`. -/
@[simp, grind =]
theorem linearSeparation_iff {S : Type*} [LinearOrder S] (a b c d : S) :
    linearSeparation a b c d ↔
      (linearCyclicOrder a c b ∧ linearCyclicOrder a b d) ∨
        (linearCyclicOrder a d b ∧ linearCyclicOrder a b c) := Iff.rfl

variable {S : Type*} [LinearOrder S]

theorem linearBetweenness_comm (x y z : S) :
    linearBetweenness x y z ↔ linearBetweenness z y x := by
  simp [linearBetweenness_iff, or_comm]

theorem linearBetweenness_ne {x y z : S} (h : linearBetweenness x y z) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  rcases h with ⟨hxy, hyz⟩ | ⟨hzy, hyx⟩
  · exact ⟨hxy.ne, hyz.ne, (hxy.trans hyz).ne⟩
  · exact ⟨hyx.ne', hzy.ne', (hzy.trans hyx).ne'⟩

theorem linearBetweenness_triple_trichotomy {x y z : S}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    linearBetweenness x y z ∨ linearBetweenness y x z ∨ linearBetweenness x z y := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
  all_goals first
    | exact absurd (lt_trans h1 h2) (lt_asymm h3)
    | exact absurd (lt_trans h2 h1) (lt_asymm h3)
    | simp [linearBetweenness_iff, *]

theorem linearBetweenness_asymm_left {x y z : S} (h : linearBetweenness x y z) :
    ¬ linearBetweenness y x z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
  · exact lt_asymm h1 h3
  · exact lt_asymm (h1.trans h2) h3
  · exact lt_asymm (h1.trans h2) h4
  · exact lt_asymm h2 h4

theorem linearBetweenness_asymm_right {x y z : S} (h : linearBetweenness x y z) :
    ¬ linearBetweenness x z y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
  · exact lt_asymm h2 h4
  · exact lt_asymm (h1.trans h2) h4
  · exact lt_asymm (h1.trans h2) h3
  · exact lt_asymm h1 h3

theorem linearCyclicOrder_rotate (x y z : S) :
    linearCyclicOrder x y z ↔ linearCyclicOrder y z x := by
  simp only [linearCyclicOrder_iff]; tauto

theorem linearCyclicOrder_ne {x y z : S} (h : linearCyclicOrder x y z) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1.ne, h2.ne, (h1.trans h2).ne⟩
  · exact ⟨(h1.trans h2).ne', h1.ne, h2.ne'⟩
  · exact ⟨h2.ne, (h1.trans h2).ne', h1.ne'⟩

theorem linearCyclicOrder_asymm {x y z : S} (h : linearCyclicOrder x y z) :
    ¬ linearCyclicOrder x z y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rintro (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
  · exact lt_asymm h2 h4
  · exact lt_asymm h1 h4
  · exact lt_asymm h1 h3
  · exact lt_asymm h1 h4
  · exact lt_asymm h1 h3
  · exact lt_asymm h2 h4
  · exact lt_asymm h1 h3
  · exact lt_asymm h2 h4
  · exact lt_asymm h2 h3

theorem linearCyclicOrder_total {x y z : S} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    linearCyclicOrder x y z ∨ linearCyclicOrder x z y := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
  all_goals first
    | exact absurd (lt_trans h1 h2) (lt_asymm h3)
    | exact absurd (lt_trans h2 h1) (lt_asymm h3)
    | simp [linearCyclicOrder_iff, *]

theorem linearSeparation_swap_right (a b c d : S) :
    linearSeparation a b c d ↔ linearSeparation a b d c := by
  simp only [linearSeparation_iff, or_comm]

theorem linearSeparation_swap_left (a b c d : S) :
    linearSeparation a b c d ↔ linearSeparation b a c d := by
  simp only [linearSeparation_iff]
  have h1 := (linearCyclicOrder_rotate a c b).trans (linearCyclicOrder_rotate c b a)
  have h2 := linearCyclicOrder_rotate a b d
  have h3 := (linearCyclicOrder_rotate a d b).trans (linearCyclicOrder_rotate d b a)
  have h4 := linearCyclicOrder_rotate a b c
  rw [h1, h2, h3, h4, and_comm (a := linearCyclicOrder b a c),
    and_comm (a := linearCyclicOrder b a d), or_comm]

theorem linearSeparation_ne {a b c d : S} (h : linearSeparation a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    have hn1 := linearCyclicOrder_ne h1 <;> have hn2 := linearCyclicOrder_ne h2
  · refine ⟨hn1.2.2, hn1.1, hn2.2.2, hn1.2.1.symm, hn2.2.1, fun heq ↦ ?_⟩
    subst heq; exact linearCyclicOrder_asymm ((linearCyclicOrder_rotate a c b).mp h1)
      (((linearCyclicOrder_rotate a b c).trans (linearCyclicOrder_rotate b c a)).mp h2)
  · refine ⟨hn1.2.2, hn2.2.2, hn1.1, hn2.2.1, hn1.2.1.symm, fun heq ↦ ?_⟩
    subst heq; exact linearCyclicOrder_asymm ((linearCyclicOrder_rotate a c b).mp h1)
      (((linearCyclicOrder_rotate a b c).trans (linearCyclicOrder_rotate b c a)).mp h2)

private lemma linearCyclicOrder_four_left {x y z w : S}
    (h1 : linearCyclicOrder x z y) (h2 : linearCyclicOrder x y w) :
    linearCyclicOrder z y w ∧ linearCyclicOrder z w x := by
  rw [linearCyclicOrder_iff] at h1 h2 ⊢
  rcases h1 with ⟨hxz, hzy⟩ | ⟨hzy, hyx⟩ | ⟨hyx, hxz⟩ <;>
    rcases h2 with ⟨hxy, hyw⟩ | ⟨hyw, hwx⟩ | ⟨hwx, hxy'⟩
  · exact ⟨Or.inl ⟨hzy, hyw⟩, Or.inr (Or.inr ⟨hxz, hzy.trans hyw⟩)⟩
  · exact absurd (hxz.trans hzy) (lt_asymm (hyw.trans hwx))
  · exact ⟨Or.inr (Or.inr ⟨hwx.trans hxz, hzy⟩), Or.inr (Or.inl ⟨hwx, hxz⟩)⟩
  · exact absurd hxy (lt_asymm hyx)
  · exact ⟨Or.inl ⟨hzy, hyw⟩, Or.inl ⟨hzy.trans hyw, hwx⟩⟩
  · exact absurd hxy' (lt_asymm hyx)
  · exact absurd hxy (lt_asymm hyx)
  · exact ⟨Or.inr (Or.inl ⟨hyw, hwx.trans hxz⟩), Or.inr (Or.inl ⟨hwx, hxz⟩)⟩
  · exact absurd hxy' (lt_asymm hyx)

theorem linearSeparation_comm (a b c d : S) :
    linearSeparation a b c d ↔ linearSeparation c d a b := by
  suffices ∀ x y z w : S, linearSeparation x y z w → linearSeparation z w x y from
    ⟨this a b c d, this c d a b⟩
  intro x y z w h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (linearCyclicOrder_four_left h1 h2)
  · exact Or.inl (linearCyclicOrder_four_left ((linearCyclicOrder_rotate x y z).mp h2)
      (((linearCyclicOrder_rotate x w y).trans (linearCyclicOrder_rotate w y x)).mp h1))

end BasicRelations

section DensePredicates

/-- A ternary relation `B` on `S` is a *dense linear betweenness* if it arises as
`Order.linearBetweenness` from a dense unbounded linear order on `S`. -/
def IsDenseLinearBetweenness {S : Type*} (B : S → S → S → Prop) : Prop :=
  ∃ (lo : LinearOrder S), @DenselyOrdered S lo.toLT ∧
    @NoMinOrder S lo.toLT ∧ @NoMaxOrder S lo.toLT ∧ B = @linearBetweenness S lo

theorem isDenseLinearBetweenness_def {S : Type*} (B : S → S → S → Prop) :
    IsDenseLinearBetweenness B = (∃ (lo : LinearOrder S), @DenselyOrdered S lo.toLT ∧
      @NoMinOrder S lo.toLT ∧ @NoMaxOrder S lo.toLT ∧ B = @linearBetweenness S lo) := rfl

@[simp, grind =]
theorem isDenseLinearBetweenness_iff {S : Type*} (B : S → S → S → Prop) :
    IsDenseLinearBetweenness B ↔ ∃ (lo : LinearOrder S), @DenselyOrdered S lo.toLT ∧
      @NoMinOrder S lo.toLT ∧ @NoMaxOrder S lo.toLT ∧ B = @linearBetweenness S lo := Iff.rfl

/-- A ternary relation `K` on `S` is a *dense cyclic order* if it arises as
`Order.linearCyclicOrder` from a dense linear order on `S` lacking at least one endpoint. -/
def IsDenseCyclicOrder {S : Type*} (K : S → S → S → Prop) : Prop :=
  ∃ (lo : LinearOrder S), @DenselyOrdered S lo.toLT ∧
    (@NoMinOrder S lo.toLT ∨ @NoMaxOrder S lo.toLT) ∧ K = @linearCyclicOrder S lo

theorem isDenseCyclicOrder_def {S : Type*} (K : S → S → S → Prop) :
    IsDenseCyclicOrder K = (∃ (lo : LinearOrder S), @DenselyOrdered S lo.toLT ∧
      (@NoMinOrder S lo.toLT ∨ @NoMaxOrder S lo.toLT) ∧ K = @linearCyclicOrder S lo) := rfl

@[simp, grind =]
theorem isDenseCyclicOrder_iff {S : Type*} (K : S → S → S → Prop) :
    IsDenseCyclicOrder K ↔ ∃ (lo : LinearOrder S), @DenselyOrdered S lo.toLT ∧
      (@NoMinOrder S lo.toLT ∨ @NoMaxOrder S lo.toLT) ∧ K = @linearCyclicOrder S lo := Iff.rfl

/-- A quaternary relation `R` on `S` is a *dense separation relation* if it arises as
`Order.linearSeparation` from a dense linear order on `S` lacking at least one endpoint. -/
def IsDenseSeparation {S : Type*} (R : S → S → S → S → Prop) : Prop :=
  ∃ (lo : LinearOrder S), @DenselyOrdered S lo.toLT ∧
    (@NoMinOrder S lo.toLT ∨ @NoMaxOrder S lo.toLT) ∧ R = @linearSeparation S lo

theorem isDenseSeparation_def {S : Type*} (R : S → S → S → S → Prop) :
    IsDenseSeparation R = (∃ (lo : LinearOrder S), @DenselyOrdered S lo.toLT ∧
      (@NoMinOrder S lo.toLT ∨ @NoMaxOrder S lo.toLT) ∧ R = @linearSeparation S lo) := rfl

@[simp, grind =]
theorem isDenseSeparation_iff {S : Type*} (R : S → S → S → S → Prop) :
    IsDenseSeparation R ↔ ∃ (lo : LinearOrder S), @DenselyOrdered S lo.toLT ∧
      (@NoMinOrder S lo.toLT ∨ @NoMaxOrder S lo.toLT) ∧ R = @linearSeparation S lo := Iff.rfl

theorem isDenseLinearBetweenness_of_denselyOrdered {S : Type*} [LinearOrder S]
    [DenselyOrdered S] [NoMinOrder S] [NoMaxOrder S] :
    IsDenseLinearBetweenness (@linearBetweenness S _) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, rfl⟩

theorem isDenseCyclicOrder_of_denselyOrdered {S : Type*} [LinearOrder S]
    [DenselyOrdered S] (h : NoMinOrder S ∨ NoMaxOrder S) :
    IsDenseCyclicOrder (@linearCyclicOrder S _) := ⟨inferInstance, inferInstance, h, rfl⟩

theorem isDenseSeparation_of_denselyOrdered {S : Type*} [LinearOrder S]
    [DenselyOrdered S] (h : NoMinOrder S ∨ NoMaxOrder S) :
    IsDenseSeparation (@linearSeparation S _) := ⟨inferInstance, inferInstance, h, rfl⟩

theorem isDenseLinearBetweenness_rat : IsDenseLinearBetweenness (@linearBetweenness ℚ _) :=
  isDenseLinearBetweenness_of_denselyOrdered

theorem isDenseCyclicOrder_rat : IsDenseCyclicOrder (@linearCyclicOrder ℚ _) :=
  isDenseCyclicOrder_of_denselyOrdered (Or.inl inferInstance)

theorem isDenseSeparation_rat : IsDenseSeparation (@linearSeparation ℚ _) :=
  isDenseSeparation_of_denselyOrdered (Or.inl inferInstance)

theorem isDenseCyclicOrder_withBot {α : Type*} [LinearOrder α] [DenselyOrdered α]
    [NoMinOrder α] [NoMaxOrder α] [Nonempty α] :
    IsDenseCyclicOrder (@linearCyclicOrder (WithBot α) _) :=
  isDenseCyclicOrder_of_denselyOrdered (Or.inr inferInstance)

theorem isDenseSeparation_withBot {α : Type*} [LinearOrder α] [DenselyOrdered α]
    [NoMinOrder α] [NoMaxOrder α] [Nonempty α] :
    IsDenseSeparation (@linearSeparation (WithBot α) _) :=
  isDenseSeparation_of_denselyOrdered (Or.inr inferInstance)

end DensePredicates

end Order

end CanonicalRelations

section AutomorphismSubgroups

namespace Order

/-- The subgroup of order-preserving permutations of a linear order `(S, ≤)`. -/
def orderAutSubgroup (S : Type*) [LinearOrder S] : Subgroup (Equiv.Perm S) where
  carrier := {σ : Equiv.Perm S | ∀ x y : S, σ x ≤ σ y ↔ x ≤ y}
  one_mem' _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ x y := (hσ (τ x) (τ y)).trans (hτ x y)
  inv_mem' {σ} hσ x y := by simpa using (hσ (σ⁻¹ x) (σ⁻¹ y)).symm

@[simp, grind =]
theorem mem_orderAutSubgroup_iff {S : Type*} [LinearOrder S] {σ : Equiv.Perm S} :
    σ ∈ orderAutSubgroup S ↔ ∀ x y : S, σ x ≤ σ y ↔ x ≤ y := Iff.rfl

theorem mem_orderAutSubgroup_iff_lt {S : Type*} [LinearOrder S] {σ : Equiv.Perm S} :
    σ ∈ orderAutSubgroup S ↔ ∀ x y : S, σ x < σ y ↔ x < y := by
  simp only [mem_orderAutSubgroup_iff]
  refine ⟨fun h x y ↦ by simp only [lt_iff_le_not_ge, h], fun h x y ↦ ?_⟩
  rcases le_or_gt x y with hxy | hxy
  · rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · exact iff_of_true ((h x y).mpr hlt).le hxy
  · exact iff_of_false (not_le_of_gt ((h y x).mpr hxy)) (not_le_of_gt hxy)

theorem mem_orderAutSubgroup_iff_strictMono {S : Type*} [LinearOrder S] {σ : Equiv.Perm S} :
    σ ∈ orderAutSubgroup S ↔ StrictMono σ := by
  rw [mem_orderAutSubgroup_iff_lt]
  exact ⟨fun h _ _ hxy ↦ (h _ _).mpr hxy, fun h _ _ ↦ h.lt_iff_lt⟩

/-- Canonical equivalence between `Order.orderAutSubgroup S` and `S ≃o S`. -/
def orderAutSubgroupEquivOrderIso (S : Type*) [LinearOrder S] :
    orderAutSubgroup S ≃ (S ≃o S) where
  toFun σ := ⟨(σ.1 : S ≃ S), mem_orderAutSubgroup_iff.mp σ.2 _ _⟩
  invFun e := ⟨e.toEquiv, fun _ _ ↦ e.map_rel_iff⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv _ := RelIso.ext fun _ ↦ rfl

@[simp]
theorem orderAutSubgroupEquivOrderIso_apply {S : Type*} [LinearOrder S]
    (σ : orderAutSubgroup S) (x : S) : orderAutSubgroupEquivOrderIso S σ x = σ.1 x := rfl

@[simp]
theorem orderAutSubgroupEquivOrderIso_symm_apply {S : Type*} [LinearOrder S]
    (e : S ≃o S) (x : S) : ((orderAutSubgroupEquivOrderIso S).symm e).1 x = e x := rfl

/-- The automorphism subgroup of a ternary relation `B : S → S → S → Prop`. -/
def betweennessAutSubgroup {S : Type*} (B : S → S → S → Prop) : Subgroup (Equiv.Perm S) where
  carrier := {σ : Equiv.Perm S | ∀ x y z : S, B (σ x) (σ y) (σ z) ↔ B x y z}
  one_mem' _ _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ x y z := (hσ (τ x) (τ y) (τ z)).trans (hτ x y z)
  inv_mem' {σ} hσ x y z := by simpa using (hσ (σ⁻¹ x) (σ⁻¹ y) (σ⁻¹ z)).symm

@[simp, grind =]
theorem mem_betweennessAutSubgroup_iff {S : Type*} {B : S → S → S → Prop} {σ : Equiv.Perm S} :
    σ ∈ betweennessAutSubgroup B ↔ ∀ x y z : S, B (σ x) (σ y) (σ z) ↔ B x y z := Iff.rfl

/-- The automorphism subgroup of a ternary cyclic relation `K : S → S → S → Prop`. -/
def cyclicAutSubgroup {S : Type*} (K : S → S → S → Prop) : Subgroup (Equiv.Perm S) where
  carrier := {σ : Equiv.Perm S | ∀ x y z : S, K (σ x) (σ y) (σ z) ↔ K x y z}
  one_mem' _ _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ x y z := (hσ (τ x) (τ y) (τ z)).trans (hτ x y z)
  inv_mem' {σ} hσ x y z := by simpa using (hσ (σ⁻¹ x) (σ⁻¹ y) (σ⁻¹ z)).symm

@[simp, grind =]
theorem mem_cyclicAutSubgroup_iff {S : Type*} {K : S → S → S → Prop} {σ : Equiv.Perm S} :
    σ ∈ cyclicAutSubgroup K ↔ ∀ x y z : S, K (σ x) (σ y) (σ z) ↔ K x y z := Iff.rfl

/-- The automorphism subgroup of a quaternary separation relation `R : S → S → S → S → Prop`. -/
def separationAutSubgroup {S : Type*} (R : S → S → S → S → Prop) : Subgroup (Equiv.Perm S) where
  carrier := {σ : Equiv.Perm S | ∀ a b c d : S, R (σ a) (σ b) (σ c) (σ d) ↔ R a b c d}
  one_mem' _ _ _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ a b c d := (hσ (τ a) (τ b) (τ c) (τ d)).trans (hτ a b c d)
  inv_mem' {σ} hσ a b c d := by simpa using (hσ (σ⁻¹ a) (σ⁻¹ b) (σ⁻¹ c) (σ⁻¹ d)).symm

@[simp, grind =]
theorem mem_separationAutSubgroup_iff {S : Type*} {R : S → S → S → S → Prop}
    {σ : Equiv.Perm S} :
    σ ∈ separationAutSubgroup R ↔ ∀ a b c d : S, R (σ a) (σ b) (σ c) (σ d) ↔ R a b c d :=
  Iff.rfl

private lemma finite_and_index_subgroupOf_le_two_of_dichotomy {G : Type*} [Group G]
    (H K : Subgroup G) (h_dich : ∀ g₁ ∈ H, ∀ g₂ ∈ H, g₁ ∈ K ∨ g₂ ∈ K ∨ g₁⁻¹ * g₂ ∈ K) :
    Finite (H ⧸ K.subgroupOf H) ∧ (K.subgroupOf H).index ≤ 2 := by
  classical
  let K' := K.subgroupOf H
  have hinj : Function.Injective (fun q : H ⧸ K' ↦ decide (q.out ∈ K')) := fun q₁ q₂ heq ↦ by
    by_cases h1 : q₁.out ∈ K'
    · have h2 : q₂.out ∈ K' := by simpa [h1] using heq
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      exact K'.mul_mem (K'.inv_mem h1) h2
    · have h2 : q₂.out ∉ K' := by simpa [h1] using heq
      have hprodK : (q₁.out⁻¹ * q₂.out).1 ∈ K :=
        ((h_dich q₁.out.1 q₁.out.2 q₂.out.1 q₂.out.2).resolve_left h1).resolve_left h2
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      exact hprodK
  have hfin : Finite (H ⧸ K') := Finite.of_injective _ hinj
  have hle : Nat.card (H ⧸ K') ≤ Nat.card Bool := Nat.card_le_card_of_injective _ hinj
  have hbool : Nat.card Bool = 2 := by simp
  exact ⟨hfin, by simpa [Subgroup.index] using hle.trans_eq hbool⟩

private lemma index_subgroupOf_eq_two_of_witness {G : Type*} [Group G]
    {H K : Subgroup G} (hfin : Finite (H ⧸ K.subgroupOf H)) (hle : (K.subgroupOf H).index ≤ 2)
    {g : G} (hgH : g ∈ H) (hgK : g ∉ K) : (K.subgroupOf H).index = 2 := by
  have hne_one : (K.subgroupOf H).index ≠ 1 := fun h1 ↦ by
    have htop : K.subgroupOf H = ⊤ := Subgroup.index_eq_one.mp h1
    have hmem : (⟨g, hgH⟩ : H) ∈ K.subgroupOf H := htop ▸ Subgroup.mem_top _
    exact hgK hmem
  have : (K.subgroupOf H).FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ _ hfin
  have hne_zero : (K.subgroupOf H).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  omega

private lemma strictMono_of_betweenness_pair {S : Type*} [LinearOrder S] {σ : Equiv.Perm S}
    (hσ : σ ∈ betweennessAutSubgroup (@linearBetweenness S _))
    {a b : S} (hab : a < b) (hσab : σ a < σ b) : StrictMono σ := by
  rw [mem_betweennessAutSubgroup_iff] at hσ
  have ha_lt : ∀ z : S, a < z → σ a < σ z := fun z haz ↦ by
    rcases lt_trichotomy z b with hzb | rfl | hbz
    · rcases (hσ a z b).mpr (Or.inl ⟨haz, hzb⟩) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exact absurd (h1.trans h2) (lt_asymm hσab)
    · exact hσab
    · rcases (hσ a b z).mpr (Or.inl ⟨hab, hbz⟩) with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact h1.trans h2
      · exact absurd h2 (lt_asymm hσab)
  have hlt_a : ∀ z : S, z < a → σ z < σ a := fun z hza ↦ by
    rcases (hσ z a b).mpr (Or.inl ⟨hza, hab⟩) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 (lt_asymm hσab)
  intro x y hxy
  rcases lt_trichotomy x a with hxa | rfl | hax
  · rcases lt_trichotomy y a with hya | rfl | hay
    · rcases (hσ x y a).mpr (Or.inl ⟨hxy, hya⟩) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exact absurd (h1.trans h2) (lt_asymm (hlt_a x hxa))
    · exact hlt_a x hxa
    · exact (hlt_a x hxa).trans (ha_lt y hay)
  · exact ha_lt y hxy
  · rcases (hσ a x y).mpr (Or.inl ⟨hax, hxy⟩) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exact absurd h2 (lt_asymm (ha_lt x hax))

/-- An automorphism of `Order.linearBetweenness` on a linear order is either strictly monotone
or strictly antitone. -/
theorem mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti {S : Type*} [LinearOrder S]
    {σ : Equiv.Perm S} :
    σ ∈ betweennessAutSubgroup (@linearBetweenness S _) ↔ StrictMono σ ∨ StrictAnti σ := by
  constructor
  · intro hσ
    by_cases hex : ∃ a b : S, a < b ∧ σ a < σ b
    · obtain ⟨a, b, hab, hσab⟩ := hex
      exact Or.inl (strictMono_of_betweenness_pair hσ hab hσab)
    · push Not at hex
      exact Or.inr fun x y hxy ↦ lt_of_le_of_ne (hex x y hxy) (σ.injective.ne hxy.ne')
  · rintro (h | h) x y z
    · simp [linearBetweenness_iff, h.lt_iff_lt]
    · simp only [linearBetweenness_iff, h.lt_iff_gt]; tauto

theorem orderAutSubgroup_le_betweennessAutSubgroup (S : Type*) [LinearOrder S] :
    orderAutSubgroup S ≤ betweennessAutSubgroup (@linearBetweenness S _) := fun _ hσ ↦
  mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti.mpr
    (Or.inl (mem_orderAutSubgroup_iff_strictMono.mp hσ))

private lemma betweennessAut_index_helper (S : Type*) [LinearOrder S] :
    Finite (_ ⧸ (orderAutSubgroup S).subgroupOf
      (betweennessAutSubgroup (@linearBetweenness S _))) ∧
    ((orderAutSubgroup S).subgroupOf
      (betweennessAutSubgroup (@linearBetweenness S _))).index ≤ 2 := by
  refine finite_and_index_subgroupOf_le_two_of_dichotomy _ _ fun g₁ hg₁ g₂ hg₂ ↦ ?_
  rcases mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti.mp hg₁ with h1 | h1
  · exact Or.inl (mem_orderAutSubgroup_iff_strictMono.mpr h1)
  · rcases mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti.mp hg₂ with h2 | h2
    · exact Or.inr (Or.inl (mem_orderAutSubgroup_iff_strictMono.mpr h2))
    · right; right
      rw [mem_orderAutSubgroup_iff_strictMono]
      intro x y hxy
      have h1inv : StrictAnti g₁.symm := fun u v huv ↦ by
        by_contra! hle
        rcases hle.eq_or_lt with hvu | hvu
        · have hvu' : g₁ (g₁.symm v) = g₁ (g₁.symm u) := congrArg g₁ hvu.symm
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hvu'
          exact huv.ne hvu'.symm
        · exact lt_asymm huv (by simpa using h1 hvu)
      exact h1inv (h2 hxy)

theorem index_orderAutSubgroup_betweennessAutSubgroup_le (S : Type*) [LinearOrder S] :
    ((orderAutSubgroup S).subgroupOf (betweennessAutSubgroup (@linearBetweenness S _))).index ≤ 2 :=
  (betweennessAut_index_helper S).2

private lemma preserves_cyclic_subset_three {S T : Type*} [LinearOrder S] [LinearOrder T]
    {f : S ≃ T} {p q r : S} (hpqr : linearCyclicOrder p q r)
    (hfpqr : linearCyclicOrder (f p) (f q) (f r)) {x y z : S}
    (hsub : ∀ t, t = x ∨ t = y ∨ t = z → t = p ∨ t = q ∨ t = r)
    (hxyz : linearCyclicOrder x y z) : linearCyclicOrder (f x) (f y) (f z) := by
  have hne := linearCyclicOrder_ne hxyz
  have h1 := (linearCyclicOrder_rotate p q r).mp hpqr
  have h2 := (linearCyclicOrder_rotate q r p).mp h1
  have hf1 := (linearCyclicOrder_rotate (f p) (f q) (f r)).mp hfpqr
  have hf2 := (linearCyclicOrder_rotate (f q) (f r) (f p)).mp hf1
  rcases hsub x (Or.inl rfl) with rfl | rfl | rfl <;>
    rcases hsub y (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;>
    rcases hsub z (Or.inr (Or.inr rfl)) with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne.1 | exact absurd rfl hne.2.1 | exact absurd rfl hne.2.2
    | exact hfpqr | exact hf1 | exact hf2
    | exact absurd hxyz (linearCyclicOrder_asymm hpqr)
    | exact absurd hxyz (linearCyclicOrder_asymm h1)
    | exact absurd hxyz (linearCyclicOrder_asymm h2)

private lemma preserves_cyclic_step {S T : Type*} [LinearOrder S] [LinearOrder T]
    {f : S ≃ T}
    (hf : ∀ x y z w : S, linearSeparation x y z w ↔ linearSeparation (f x) (f y) (f z) (f w))
    {a b c : S} (habc : linearCyclicOrder a b c)
    (hfabc : linearCyclicOrder (f a) (f b) (f c)) {d : S} (hadb : linearCyclicOrder a d b) :
    linearCyclicOrder (f a) (f d) (f b) := by
  rcases (hf a b c d).mp (Or.inr ⟨hadb, habc⟩) with ⟨hfprq, _⟩ | ⟨hfpdq, _⟩
  · exfalso
    have h1 := (linearCyclicOrder_rotate (f a) (f b) (f c)).mp hfabc
    have h2 := ((linearCyclicOrder_rotate (f a) (f c) (f b)).trans
      (linearCyclicOrder_rotate (f c) (f b) (f a))).mp hfprq
    exact linearCyclicOrder_asymm h1 h2
  · exact hfpdq

private lemma drop_sub_three {α : Type*} {x₁ x₂ x₃ x₄ u v w : α}
    (hsub : ∀ t, t = u ∨ t = v ∨ t = w → t = x₁ ∨ t = x₂ ∨ t = x₃ ∨ t = x₄)
    (hne : x₄ ≠ u ∧ x₄ ≠ v ∧ x₄ ≠ w) :
    ∀ t, t = u ∨ t = v ∨ t = w → t = x₁ ∨ t = x₂ ∨ t = x₃ := fun t ht ↦ by
  rcases hsub t ht with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exfalso; rcases ht with rfl | rfl | rfl <;>
      first | exact hne.1 rfl | exact hne.2.1 rfl | exact hne.2.2 rfl

private lemma preserves_cyclic_four {S T : Type*} [LinearOrder S] [LinearOrder T]
    {f : S ≃ T}
    (hf : ∀ x y z w : S, linearSeparation x y z w ↔ linearSeparation (f x) (f y) (f z) (f w))
    {a b c : S} (habc : linearCyclicOrder a b c)
    (hfabc : linearCyclicOrder (f a) (f b) (f c)) (d : S)
    {u v w : S} (hsub : ∀ t, t = u ∨ t = v ∨ t = w → t = a ∨ t = b ∨ t = c ∨ t = d)
    (huvw : linearCyclicOrder u v w) : linearCyclicOrder (f u) (f v) (f w) := by
  classical
  by_cases hd_mem : d = a ∨ d = b ∨ d = c
  · refine preserves_cyclic_subset_three habc hfabc (fun t ht ↦ ?_) huvw
    rcases hsub t ht with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact hd_mem
  have hda : d ≠ a := fun h ↦ hd_mem (Or.inl h)
  have hdb : d ≠ b := fun h ↦ hd_mem (Or.inr (Or.inl h))
  have hdc : d ≠ c := fun h ↦ hd_mem (Or.inr (Or.inr h))
  have check_arc : ∀ p q r : S, d ≠ p → d ≠ q → d ≠ r →
      linearCyclicOrder p q r → linearCyclicOrder (f p) (f q) (f r) →
      linearCyclicOrder p d q → (∀ t, t = u ∨ t = v ∨ t = w → t = p ∨ t = q ∨ t = r ∨ t = d) →
      linearCyclicOrder (f u) (f v) (f w) := by
    intro p q r hdp hdq hdr hpqr hfpqr hpdq hsub'
    have hfpdq := preserves_cyclic_step hf hpqr hfpqr hpdq
    have h1 := linearCyclicOrder_four_left hpdq hpqr
    have h2 := linearCyclicOrder_four_left hfpdq hfpqr
    have hpdr := ((linearCyclicOrder_rotate d r p).trans (linearCyclicOrder_rotate r p d)).mp h1.2
    have hfpdr := ((linearCyclicOrder_rotate (f d) (f r) (f p)).trans
      (linearCyclicOrder_rotate (f r) (f p) (f d))).mp h2.2
    have hpqr_ne := linearCyclicOrder_ne hpqr
    have hnot : (d ≠ u ∧ d ≠ v ∧ d ≠ w) ∨ (r ≠ u ∧ r ≠ v ∧ r ≠ w) ∨
        (q ≠ u ∧ q ≠ v ∧ q ≠ w) ∨ (p ≠ u ∧ p ≠ v ∧ p ≠ w) := by
      by_contra hall
      simp only [not_or, not_and, not_not] at hall
      have hs : ({p, q, r, d} : Finset S) ⊆ {u, v, w} := fun x hx ↦ by
        let h3 : ∀ y : S, (y ≠ u → y ≠ v → y = w) → y = u ∨ y = v ∨ y = w := fun y hy ↦
          if h1' : y = u then Or.inl h1' else if h2' : y = v then Or.inr (Or.inl h2')
          else Or.inr (Or.inr (hy h1' h2'))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hx' | hx' | hx' | hx'
        · rw [hx']; exact h3 p hall.2.2.2
        · rw [hx']; exact h3 q hall.2.2.1
        · rw [hx']; exact h3 r hall.2.1
        · rw [hx']; exact h3 d hall.1
      have hcard4 : ({p, q, r, d} : Finset S).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hdr.symm]
        · simp [hpqr_ne.2.1, hdq.symm]
        · simp [hpqr_ne.1, hpqr_ne.2.2, hdp.symm]
      have hcard3 : ({u, v, w} : Finset S).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
      have := (Finset.card_le_card hs).trans hcard3
      omega
    rcases hnot with hnd | hnr | hnq | hnp
    · exact preserves_cyclic_subset_three hpqr hfpqr (drop_sub_three hsub' hnd) huvw
    · exact preserves_cyclic_subset_three hpdq hfpdq
        (drop_sub_three (fun t ht ↦ by rcases hsub' t ht with rfl | rfl | rfl | rfl <;> tauto) hnr)
        huvw
    · exact preserves_cyclic_subset_three hpdr hfpdr
        (drop_sub_three (fun t ht ↦ by rcases hsub' t ht with rfl | rfl | rfl | rfl <;> tauto) hnq)
        huvw
    · exact preserves_cyclic_subset_three h1.1 h2.1
        (drop_sub_three (fun t ht ↦ by rcases hsub' t ht with rfl | rfl | rfl | rfl <;> tauto) hnp)
        huvw
  have hpart : linearCyclicOrder a d b ∨ linearCyclicOrder b d c ∨ linearCyclicOrder c d a := by
    suffices ∀ x y z : S, x < y → y < z → d ≠ x → d ≠ y → d ≠ z →
        linearCyclicOrder x d y ∨ linearCyclicOrder y d z ∨ linearCyclicOrder z d x by
      rcases habc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact this a b c h1 h2 hda hdb hdc
      · have h := this b c a h1 h2 hdb hdc hda; tauto
      · have h := this c a b h1 h2 hdc hda hdb; tauto
    intro x y z hxy hyz hdx hdy hdz
    rcases lt_or_gt_of_ne hdx with hx1 | hx1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx1, hxy.trans hyz⟩)))
    · rcases lt_or_gt_of_ne hdy with hy1 | hy1
      · exact Or.inl (Or.inl ⟨hx1, hy1⟩)
      · rcases lt_or_gt_of_ne hdz with hz1 | hz1
        · exact Or.inr (Or.inl (Or.inl ⟨hy1, hz1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxy.trans hyz, hz1⟩)))
  rcases hpart with hadb | hbdc | hcda
  · exact check_arc a b c hda hdb hdc habc hfabc hadb hsub
  · exact check_arc b c a hdb hdc hda ((linearCyclicOrder_rotate a b c).mp habc)
      ((linearCyclicOrder_rotate (f a) (f b) (f c)).mp hfabc) hbdc
      (fun t ht ↦ by rcases hsub t ht with rfl | rfl | rfl | rfl <;> tauto)
  · exact check_arc c a b hdc hda hdb
      (((linearCyclicOrder_rotate a b c).trans (linearCyclicOrder_rotate b c a)).mp habc)
      (((linearCyclicOrder_rotate (f a) (f b) (f c)).trans
        (linearCyclicOrder_rotate (f b) (f c) (f a))).mp hfabc) hcda
      (fun t ht ↦ by rcases hsub t ht with rfl | rfl | rfl | rfl <;> tauto)

private lemma preserves_cyclic_of_separation_equiv {S T : Type*} [LinearOrder S] [LinearOrder T]
    (f : S ≃ T)
    (hf : ∀ x y z w : S, linearSeparation x y z w ↔ linearSeparation (f x) (f y) (f z) (f w))
    {a b c : S} (habc : linearCyclicOrder a b c)
    (hfabc : linearCyclicOrder (f a) (f b) (f c)) :
    ∀ x y z : S, linearCyclicOrder x y z → linearCyclicOrder (f x) (f y) (f z) := by
  intro x y z hxyz
  have hne := linearCyclicOrder_ne hxyz; have habc_ne := linearCyclicOrder_ne habc
  have hstep1 : ∃ u v : S, linearCyclicOrder x u v ∧ linearCyclicOrder (f x) (f u) (f v) := by
    have hpick : ∃ u v : S, u ≠ v ∧ x ≠ u ∧ x ≠ v ∧
        (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) := by
      by_cases hxa : x = a
      · exact ⟨b, c, habc_ne.2.1, hxa ▸ habc_ne.1, hxa ▸ habc_ne.2.2, by tauto, by tauto⟩
      · by_cases hxb : x = b
        · exact ⟨a, c, habc_ne.2.2, hxb ▸ habc_ne.1.symm, hxb ▸ habc_ne.2.1, by tauto, by tauto⟩
        · exact ⟨a, b, habc_ne.1, hxa, hxb, by tauto, by tauto⟩
    obtain ⟨u, v, huv, hxu, hxv, hu, hv⟩ := hpick
    rcases linearCyclicOrder_total hxu huv hxv with hxuv | hxvu
    · exact ⟨u, v, hxuv, preserves_cyclic_four hf habc hfabc x
        (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> tauto) hxuv⟩
    · exact ⟨v, u, hxvu, preserves_cyclic_four hf habc hfabc x
        (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> tauto) hxvu⟩
  obtain ⟨u₁, v₁, hxu, hfxu⟩ := hstep1; have hu1_ne := linearCyclicOrder_ne hxu
  by_cases hyu : y = u₁
  · subst hyu; exact preserves_cyclic_four hf hxu hfxu z
      (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> tauto) hxyz
  · by_cases hyv : y = v₁
    · subst hyv; exact preserves_cyclic_four hf hxu hfxu z
        (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> tauto) hxyz
    · rcases linearCyclicOrder_total hne.1 hyu hu1_ne.1 with hxyu | hxuy
      · have hxyu_f := preserves_cyclic_four hf hxu hfxu y
          (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> tauto) hxyu
        exact preserves_cyclic_four hf hxyu hxyu_f z
          (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> tauto) hxyz
      · have hxuy_f := preserves_cyclic_four hf hxu hfxu y
          (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> tauto) hxuy
        exact preserves_cyclic_four hf hxuy hxuy_f z
          (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> tauto) hxyz

private lemma linearSeparation_toDual_iff {S : Type*} [LinearOrder S] (a b c d : S) :
    @linearSeparation Sᵒᵈ _ (OrderDual.toDual a) (OrderDual.toDual b)
      (OrderDual.toDual c) (OrderDual.toDual d) ↔ linearSeparation a b c d := by
  have hk : ∀ p q r : S,
      @linearCyclicOrder Sᵒᵈ _ (OrderDual.toDual p) (OrderDual.toDual q)
        (OrderDual.toDual r) ↔ linearCyclicOrder p r q := fun p q r ↦ by
    simp only [linearCyclicOrder_iff, OrderDual.toDual_lt_toDual]; tauto
  simp only [linearSeparation_iff, hk]; tauto

/-- An automorphism of `Order.linearSeparation` on a linear order either preserves or reverses
`Order.linearCyclicOrder`. -/
theorem mem_separationAutSubgroup_iff_preserves_or_reverses_cyclic {S : Type*} [LinearOrder S]
    {σ : Equiv.Perm S} :
    σ ∈ separationAutSubgroup (@linearSeparation S _) ↔
      (∀ x y z : S, linearCyclicOrder (σ x) (σ y) (σ z) ↔ linearCyclicOrder x y z) ∨
        (∀ x y z : S, linearCyclicOrder (σ x) (σ y) (σ z) ↔ linearCyclicOrder x z y) := by
  constructor
  · intro hσ
    rw [mem_separationAutSubgroup_iff] at hσ
    by_cases hex : ∃ a b c : S, linearCyclicOrder a b c
    · obtain ⟨a, b, c, habc⟩ := hex
      have hne := linearCyclicOrder_ne habc
      rcases linearCyclicOrder_total (σ.injective.ne hne.1) (σ.injective.ne hne.2.1)
        (σ.injective.ne hne.2.2) with hpos | hneg
      · left
        have hfwd := preserves_cyclic_of_separation_equiv (σ : S ≃ S)
          (fun x y z w ↦ (hσ x y z w).symm) habc hpos
        refine fun x y z ↦ ⟨fun h ↦ ?_, hfwd x y z⟩
        have h' := linearCyclicOrder_ne h
        rcases linearCyclicOrder_total (σ.injective.ne_iff.mp h'.1)
          (σ.injective.ne_iff.mp h'.2.1) (σ.injective.ne_iff.mp h'.2.2) with hxyz | hxzy
        · exact hxyz
        · exact False.elim (linearCyclicOrder_asymm h (hfwd x z y hxzy))
      · right
        let f : S ≃ Sᵒᵈ := (σ : S ≃ S).trans OrderDual.toDual
        have hf : ∀ x y z w : S, linearSeparation x y z w ↔
            @linearSeparation Sᵒᵈ _ (f x) (f y) (f z) (f w) := fun x y z w ↦
          (hσ x y z w).symm.trans (linearSeparation_toDual_iff (σ x) (σ y) (σ z) (σ w)).symm
        have hneg' : @linearCyclicOrder Sᵒᵈ _ (f a) (f b) (f c) := by
          dsimp [f]; rw [linearCyclicOrder_iff]
          simp only [OrderDual.toDual_lt_toDual]
          rw [linearCyclicOrder_iff] at hneg; tauto
        have hfwd := preserves_cyclic_of_separation_equiv f hf habc hneg'
        have hfwd' :
            ∀ x y z : S, linearCyclicOrder x y z → linearCyclicOrder (σ x) (σ z) (σ y) := by
          intro x y z h; have hx := hfwd x y z h
          dsimp [f] at hx; rw [linearCyclicOrder_iff] at hx ⊢
          simp only [OrderDual.toDual_lt_toDual] at hx; tauto
        refine fun x y z ↦ ⟨fun h ↦ ?_, fun h ↦ hfwd' x z y h⟩
        have h' := linearCyclicOrder_ne h
        rcases linearCyclicOrder_total (σ.injective.ne_iff.mp h'.1)
          (σ.injective.ne_iff.mp h'.2.1) (σ.injective.ne_iff.mp h'.2.2) with hxyz | hxzy
        · exact False.elim (linearCyclicOrder_asymm h (hfwd' x y z hxyz))
        · exact hxzy
    · push Not at hex
      exact Or.inl fun x y z ↦ iff_of_false (fun h ↦ hex _ _ _ h) (fun h ↦ hex _ _ _ h)
  · rintro (h | h) a b c d
    · simp only [linearSeparation_iff, h]
    · simp only [linearSeparation_iff, h]; tauto

theorem cyclicAutSubgroup_le_separationAutSubgroup (S : Type*) [LinearOrder S] :
    cyclicAutSubgroup (@linearCyclicOrder S _) ≤
      separationAutSubgroup (@linearSeparation S _) := fun _ hσ ↦
  mem_separationAutSubgroup_iff_preserves_or_reverses_cyclic.mpr (Or.inl hσ)

private lemma separationAut_index_helper (S : Type*) [LinearOrder S] :
    Finite (_ ⧸ (cyclicAutSubgroup (@linearCyclicOrder S _)).subgroupOf
      (separationAutSubgroup (@linearSeparation S _))) ∧
    ((cyclicAutSubgroup (@linearCyclicOrder S _)).subgroupOf
      (separationAutSubgroup (@linearSeparation S _))).index ≤ 2 := by
  refine finite_and_index_subgroupOf_le_two_of_dichotomy _ _ fun g₁ hg₁ g₂ hg₂ ↦ ?_
  rcases mem_separationAutSubgroup_iff_preserves_or_reverses_cyclic.mp hg₁ with h1 | h1
  · exact Or.inl h1
  · rcases mem_separationAutSubgroup_iff_preserves_or_reverses_cyclic.mp hg₂ with h2 | h2
    · exact Or.inr (Or.inl h2)
    · right; right
      intro x y z
      have h1inv : ∀ u v w : S, linearCyclicOrder (g₁⁻¹ u) (g₁⁻¹ v) (g₁⁻¹ w) ↔
          linearCyclicOrder u w v := fun u v w ↦ by
        simpa using (h1 (g₁⁻¹ u) (g₁⁻¹ w) (g₁⁻¹ v)).symm
      exact (h1inv (g₂ x) (g₂ y) (g₂ z)).trans (h2 x z y)

theorem index_cyclicAutSubgroup_separationAutSubgroup_le (S : Type*) [LinearOrder S] :
    ((cyclicAutSubgroup (@linearCyclicOrder S _)).subgroupOf
      (separationAutSubgroup (@linearSeparation S _))).index ≤ 2 :=
  (separationAut_index_helper S).2

end Order

end AutomorphismSubgroups

section TopologicalDensity

namespace Equiv.Perm

variable {S : Type*} [TopologicalSpace S]

/-- `G` is *dense in `H`* if `Subtype.val ⁻¹' G` is dense in `H` equipped with the subspace
topology induced from `Equiv.Perm S`. -/
def IsDenseInSubgroup (G H : Subgroup (Equiv.Perm S)) : Prop :=
  Dense ((Subtype.val ⁻¹' (G : Set (Equiv.Perm S))) : Set H)

/-- Definitional unfolding of `Equiv.Perm.IsDenseInSubgroup`. -/
theorem isDenseInSubgroup_def (G H : Subgroup (Equiv.Perm S)) :
    IsDenseInSubgroup G H = Dense ((Subtype.val ⁻¹' (G : Set (Equiv.Perm S))) : Set H) := rfl

variable [DiscreteTopology S]

private lemma hasBasis_nhds_perm (h : Equiv.Perm S) :
    (𝓝 h).HasBasis (fun _ : Finset S ↦ True)
      (fun T ↦ {g : Equiv.Perm S | ∀ t ∈ T, g t = h t}) := by
  classical
  have h1 := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup (α := S)
  have hmul : (𝓝 h).HasBasis (fun s : Set S ↦ s.Finite)
      (fun s ↦ (fun σ : Equiv.Perm S ↦ h * σ) '' (fixingSubgroup (Equiv.Perm S) s : Set _)) := by
    simpa [← (Homeomorph.mulLeft h).map_nhds_eq 1] using
      h1.map (fun σ : Equiv.Perm S ↦ h * σ)
  refine ⟨fun U ↦ ?_⟩
  rw [hmul.mem_iff]
  constructor
  · rintro ⟨s, hs, hsub⟩
    refine ⟨hs.toFinset, trivial, fun g hg ↦ hsub ⟨h⁻¹ * g, ?_, by simp⟩⟩
    rw [SetLike.mem_coe, _root_.mem_fixingSubgroup_iff]
    intro x hx
    simp [Equiv.Perm.smul_def, hg x (hs.mem_toFinset.mpr hx)]
  · rintro ⟨T, -, hsub⟩
    refine ⟨(T : Set S), T.finite_toSet, fun g hg ↦ hsub ?_⟩
    rcases hg with ⟨σ, hσ, rfl⟩
    intro t ht
    have ht' := (_root_.mem_fixingSubgroup_iff (Equiv.Perm S)).mp hσ t ht
    simpa [Equiv.Perm.smul_def] using congrArg h ht'

/-- For subgroups `G ≤ H ≤ Equiv.Perm S` on a discrete space `S`, `G` is dense in `H` if and only
if every `h ∈ H` agrees on every finite subset `T : Finset S` with some `g ∈ G`. -/
theorem isDenseInSubgroup_iff_forall_finset {G H : Subgroup (Equiv.Perm S)} (hGH : G ≤ H) :
    IsDenseInSubgroup G H ↔ ∀ h ∈ H, ∀ T : Finset S, ∃ g ∈ G, ∀ t ∈ T, g t = h t := by
  rw [isDenseInSubgroup_def, dense_iff_inter_open]
  constructor
  · intro h_dense h hh T
    let U : Set (Equiv.Perm S) := {g : Equiv.Perm S | ∀ t ∈ T, g t = h t}
    have hU_nhds : U ∈ 𝓝 h := (hasBasis_nhds_perm h).mem_iff.mpr ⟨T, trivial, Subset.rfl⟩
    obtain ⟨V, hUV, hVopen, hhV⟩ := mem_nhds_iff.mp hU_nhds
    obtain ⟨⟨g, hgH⟩, ⟨hgV, hgG⟩⟩ :=
      h_dense (Subtype.val ⁻¹' V) (hVopen.preimage continuous_subtype_val) ⟨⟨h, hh⟩, hhV⟩
    exact ⟨g, hgG, hUV hgV⟩
  · intro h_approx U hU_open ⟨⟨h, hhH⟩, hhU⟩
    obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hU_open
    obtain ⟨T, -, hTV⟩ := (hasBasis_nhds_perm h).mem_iff.mp (hVopen.mem_nhds hhU)
    obtain ⟨g, hgG, hgT⟩ := h_approx h hhH T
    exact ⟨⟨g, hGH hgG⟩, hTV hgT, hgG⟩

/-- A subgroup `G ≤ Equiv.Perm S` on a discrete space `S` is dense in `Equiv.Perm S` if and only
if every permutation agrees on every finite subset with some element of `G`. -/
theorem dense_iff_forall_finset {G : Subgroup (Equiv.Perm S)} :
    Dense (G : Set (Equiv.Perm S)) ↔
      ∀ h : Equiv.Perm S, ∀ T : Finset S, ∃ g ∈ G, ∀ t ∈ T, g t = h t := by
  rw [dense_iff_inter_open]
  constructor
  · intro h_dense h T
    let U : Set (Equiv.Perm S) := {g : Equiv.Perm S | ∀ t ∈ T, g t = h t}
    have hU_nhds : U ∈ 𝓝 h := (hasBasis_nhds_perm h).mem_iff.mpr ⟨T, trivial, Subset.rfl⟩
    obtain ⟨V, hUV, hVopen, hhV⟩ := mem_nhds_iff.mp hU_nhds
    obtain ⟨g, hgV, hgG⟩ := h_dense V hVopen ⟨h, hhV⟩
    exact ⟨g, hgG, hUV hgV⟩
  · intro h_approx U hU_open ⟨h, hhU⟩
    obtain ⟨T, -, hTU⟩ := (hasBasis_nhds_perm h).mem_iff.mp (hU_open.mem_nhds hhU)
    obtain ⟨g, hgG, hgT⟩ := h_approx h T
    exact ⟨g, hTU hgT, hgG⟩

theorem isDenseInSubgroup_top_iff {G : Subgroup (Equiv.Perm S)} :
    IsDenseInSubgroup G ⊤ ↔ Dense (G : Set (Equiv.Perm S)) := by
  rw [isDenseInSubgroup_iff_forall_finset le_top, dense_iff_forall_finset]
  simp

/-- A subgroup `G ≤ Equiv.Perm S` on a discrete space `S` is dense in `Equiv.Perm S` if and only
if `G` acts highly transitively on `S`. -/
theorem dense_iff_isHighlyTransitive {G : Subgroup (Equiv.Perm S)} :
    Dense (G : Set (Equiv.Perm S)) ↔ PaperLib.MulAction.IsHighlyTransitive G S := by
  rw [dense_iff_forall_finset, PaperLib.MulAction.isHighlyTransitive_iff]
  constructor
  · intro h n; rw [MulAction.isMultiplyPretransitive_iff]; intro x y
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_smul_eq_embedding x y
    obtain ⟨g, hgG, hgT⟩ := h σ (Finset.univ.map x)
    refine ⟨⟨g, hgG⟩, Function.Embedding.ext fun i ↦ ?_⟩
    simpa [smul_apply, ← hσ] using
      hgT (x i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · intro h ht T
    let e : Fin T.card ≃ T := (T.equivFinOfCardEq rfl).symm
    let x : Fin T.card ↪ S := e.toEmbedding.trans (Function.Embedding.subtype _)
    obtain ⟨⟨g, hgG⟩, hg⟩ := (MulAction.isMultiplyPretransitive_iff.mp (h T.card)) x (ht • x)
    refine ⟨g, hgG, fun t htT ↦ ?_⟩
    simpa [x, smul_apply] using DFunLike.congr_fun hg (e.symm ⟨t, htT⟩)

end Equiv.Perm

end TopologicalDensity

section BasepointCuts

namespace Order

section CutLinearOrder

/-- The linear order on `{x : S // x ≠ x₀}` obtained by cutting `Order.linearCyclicOrder`
at `x₀`. -/
@[instance_reducible]
noncomputable def cutLinearOrder {S : Type*} [LinearOrder S] (x₀ : S) :
    LinearOrder {x : S // x ≠ x₀} where
  le a b := a = b ∨ linearCyclicOrder x₀ a.1 b.1
  lt a b := linearCyclicOrder x₀ a.1 b.1
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · right
        by_cases hac : a = c
        · subst hac; exact False.elim (linearCyclicOrder_asymm hab hbc)
        · rcases linearCyclicOrder_total a.2.symm (Subtype.coe_ne_coe.mpr hac) c.2.symm with hc | hc
          · exact hc
          · exfalso
            have h1 := linearCyclicOrder_four_left hc hab
            have hc' := ((linearCyclicOrder_rotate c.1 b.1 x₀).trans
              (linearCyclicOrder_rotate b.1 x₀ c.1)).mp h1.2
            exact linearCyclicOrder_asymm hbc hc'
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact False.elim (linearCyclicOrder_asymm hab hba)
  le_total a b := by
    by_cases hab : a = b
    · exact Or.inl (Or.inl hab)
    · rcases linearCyclicOrder_total a.2.symm (Subtype.coe_ne_coe.mpr hab) b.2.symm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  lt_iff_le_not_ge _ _ :=
    ⟨fun hab ↦ ⟨Or.inr hab, by
        rintro (rfl | hba)
        · exact (linearCyclicOrder_ne hab).2.1 rfl
        · exact linearCyclicOrder_asymm hab hba⟩,
      fun ⟨h1, h2⟩ ↦ by
        rcases h1 with rfl | hab
        · exact False.elim (h2 (Or.inl rfl))
        · exact hab⟩
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _
  min := fun a b ↦ @ite _ (a = b ∨ linearCyclicOrder x₀ a.1 b.1) (Classical.propDecidable _) a b
  min_def := fun _ _ ↦ rfl
  max := fun a b ↦ @ite _ (a = b ∨ linearCyclicOrder x₀ a.1 b.1) (Classical.propDecidable _) b a
  max_def := fun _ _ ↦ rfl
  compare := fun a b ↦ @ite Ordering (linearCyclicOrder x₀ a.1 b.1) (Classical.propDecidable _)
    Ordering.lt (@ite Ordering (a = b) (Classical.propDecidable _) Ordering.eq Ordering.gt)
  compare_eq_compareOfLessAndEq := fun a b ↦ by
    change @ite Ordering (linearCyclicOrder x₀ a.1 b.1) (Classical.propDecidable _) Ordering.lt
      (@ite Ordering (a = b) (Classical.propDecidable _) Ordering.eq Ordering.gt) =
      @ite Ordering (linearCyclicOrder x₀ a.1 b.1) (Classical.propDecidable _) Ordering.lt
      (@ite Ordering (a = b) (Classical.propDecidable _) Ordering.eq Ordering.gt)
    rfl

variable {S : Type*} [LinearOrder S] (x₀ : S)

@[simp, grind =]
theorem cutLinearOrder_lt_iff {a b : {x : S // x ≠ x₀}} :
    @LT.lt _ (cutLinearOrder x₀).toLT a b ↔ linearCyclicOrder x₀ a.1 b.1 := by rfl

theorem cutLinearOrder_le_iff {a b : {x : S // x ≠ x₀}} :
    @LE.le _ (cutLinearOrder x₀).toLE a b ↔ a = b ∨ linearCyclicOrder x₀ a.1 b.1 := by rfl

theorem denselyOrdered_cutLinearOrder [DenselyOrdered S]
    (hunb : NoMinOrder S ∨ NoMaxOrder S) :
    @DenselyOrdered {x : S // x ≠ x₀} (cutLinearOrder x₀).toLT :=
  @DenselyOrdered.mk _ (cutLinearOrder x₀).toLT fun a b hab ↦ by
    rw [cutLinearOrder_lt_iff] at hab
    rcases lt_or_gt_of_ne a.2 with ha | ha <;> rcases lt_or_gt_of_ne b.2 with hb | hb
    · have hlt : a.1 < b.1 := by
        rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (lt_asymm ha h1)
        · exact h1
        · exact False.elim (lt_asymm ha h2)
      obtain ⟨z, haz, hzb⟩ := exists_between hlt
      exact ⟨⟨z, (hzb.trans hb).ne⟩,
        (cutLinearOrder_lt_iff x₀).mpr (Or.inr (Or.inl ⟨haz, hzb.trans hb⟩)),
        (cutLinearOrder_lt_iff x₀).mpr (Or.inr (Or.inl ⟨hzb, hb⟩))⟩
    · exfalso; rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact lt_asymm ha h1
      · exact lt_asymm hb h2
      · exact lt_asymm hb h1
    · rcases hunb with _ | _
      · obtain ⟨z, hzb⟩ := exists_lt b.1
        exact ⟨⟨z, (hzb.trans hb).ne⟩,
          (cutLinearOrder_lt_iff x₀).mpr (Or.inr (Or.inr ⟨hzb.trans hb, ha⟩)),
          (cutLinearOrder_lt_iff x₀).mpr (Or.inr (Or.inl ⟨hzb, hb⟩))⟩
      · obtain ⟨z, haz⟩ := exists_gt a.1
        exact ⟨⟨z, (ha.trans haz).ne'⟩, (cutLinearOrder_lt_iff x₀).mpr (Or.inl ⟨ha, haz⟩),
          (cutLinearOrder_lt_iff x₀).mpr (Or.inr (Or.inr ⟨hb, ha.trans haz⟩))⟩
    · have hlt : a.1 < b.1 := by
        rcases hab with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact False.elim (lt_asymm hb h2)
        · exact False.elim (lt_asymm hb h1)
      obtain ⟨z, haz, hzb⟩ := exists_between hlt
      exact ⟨⟨z, (ha.trans haz).ne'⟩, (cutLinearOrder_lt_iff x₀).mpr (Or.inl ⟨ha, haz⟩),
        (cutLinearOrder_lt_iff x₀).mpr (Or.inl ⟨ha.trans haz, hzb⟩)⟩

theorem noMinOrder_cutLinearOrder [DenselyOrdered S]
    (hunb : NoMinOrder S ∨ NoMaxOrder S) :
    @NoMinOrder {x : S // x ≠ x₀} (cutLinearOrder x₀).toLT :=
  @NoMinOrder.mk _ (cutLinearOrder x₀).toLT fun a ↦ by
    rcases lt_or_gt_of_ne a.2 with ha | ha
    · rcases hunb with _ | _
      · obtain ⟨z, hza⟩ := exists_lt a.1
        exact ⟨⟨z, (hza.trans ha).ne⟩, (cutLinearOrder_lt_iff x₀).mpr (Or.inr (Or.inl ⟨hza, ha⟩))⟩
      · obtain ⟨z, hxz⟩ := exists_gt x₀
        exact ⟨⟨z, hxz.ne'⟩, (cutLinearOrder_lt_iff x₀).mpr (Or.inr (Or.inr ⟨ha, hxz⟩))⟩
    · obtain ⟨z, hxz, hza⟩ := exists_between ha
      exact ⟨⟨z, hxz.ne'⟩, (cutLinearOrder_lt_iff x₀).mpr (Or.inl ⟨hxz, hza⟩)⟩

theorem noMaxOrder_cutLinearOrder [DenselyOrdered S]
    (hunb : NoMinOrder S ∨ NoMaxOrder S) :
    @NoMaxOrder {x : S // x ≠ x₀} (cutLinearOrder x₀).toLT :=
  @NoMaxOrder.mk _ (cutLinearOrder x₀).toLT fun a ↦ by
    rcases lt_or_gt_of_ne a.2 with ha | ha
    · obtain ⟨z, haz, hzx⟩ := exists_between ha
      exact ⟨⟨z, hzx.ne⟩, (cutLinearOrder_lt_iff x₀).mpr (Or.inr (Or.inl ⟨haz, hzx⟩))⟩
    · rcases hunb with _ | _
      · obtain ⟨z, hzx⟩ := exists_lt x₀
        exact ⟨⟨z, hzx.ne⟩, (cutLinearOrder_lt_iff x₀).mpr (Or.inr (Or.inr ⟨hzx, ha⟩))⟩
      · obtain ⟨z, haz⟩ := exists_gt a.1
        exact ⟨⟨z, (ha.trans haz).ne'⟩, (cutLinearOrder_lt_iff x₀).mpr (Or.inl ⟨ha, haz⟩)⟩

theorem linearCyclicOrder_cutLinearOrder_iff (a b c : {x : S // x ≠ x₀}) :
    @linearCyclicOrder _ (cutLinearOrder x₀) a b c ↔ linearCyclicOrder a.1 b.1 c.1 := by
  have hfwd : ∀ u v w : {x : S // x ≠ x₀},
      @linearCyclicOrder _ (cutLinearOrder x₀) u v w → linearCyclicOrder u.1 v.1 w.1 := by
    intro u v w h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (linearCyclicOrder_four_left
        ((cutLinearOrder_lt_iff x₀).mp h1) ((cutLinearOrder_lt_iff x₀).mp h2)).1
    · exact ((linearCyclicOrder_rotate v.1 w.1 u.1).trans
        (linearCyclicOrder_rotate w.1 u.1 v.1)).mp (linearCyclicOrder_four_left
        ((cutLinearOrder_lt_iff x₀).mp h1) ((cutLinearOrder_lt_iff x₀).mp h2)).1
    · exact (linearCyclicOrder_rotate w.1 u.1 v.1).mp (linearCyclicOrder_four_left
        ((cutLinearOrder_lt_iff x₀).mp h1) ((cutLinearOrder_lt_iff x₀).mp h2)).1
  refine ⟨hfwd a b c, fun h ↦ ?_⟩
  have hne := linearCyclicOrder_ne h
  rcases @linearCyclicOrder_total _ (cutLinearOrder x₀) a b c (Subtype.coe_ne_coe.mp hne.1)
      (Subtype.coe_ne_coe.mp hne.2.1) (Subtype.coe_ne_coe.mp hne.2.2) with hc | hc
  · exact hc
  · exact False.elim (linearCyclicOrder_asymm h (hfwd a c b hc))

theorem linearSeparation_basepoint_iff_linearBetweenness_cutLinearOrder
    (a b c : {x : S // x ≠ x₀}) :
    linearSeparation x₀ b.1 a.1 c.1 ↔ @linearBetweenness _ (cutLinearOrder x₀) a b c := by
  rw [linearSeparation_iff, @linearBetweenness_iff _ (cutLinearOrder x₀),
    cutLinearOrder_lt_iff, cutLinearOrder_lt_iff, cutLinearOrder_lt_iff, cutLinearOrder_lt_iff]

/-- Extend a permutation of `{x : S // x ≠ x₀}` to a permutation of `S` fixing `x₀`. -/
noncomputable def extendFixingPoint {S : Type*} (x₀ : S) :
    Equiv.Perm {x : S // x ≠ x₀} →* Equiv.Perm S where
  toFun τ := by
    classical
    exact
      { toFun := fun x ↦ if hx : x = x₀ then x₀ else (τ ⟨x, hx⟩).1
        invFun := fun x ↦ if hx : x = x₀ then x₀ else (τ⁻¹ ⟨x, hx⟩).1
        left_inv := fun x ↦ by
          by_cases hx : x = x₀
          · simp [hx]
          · simp [hx, (τ ⟨x, hx⟩).2]
        right_inv := fun x ↦ by
          dsimp; by_cases hx : x = x₀
          · simp [hx]
          · simp only [hx, ↓reduceDIte]; split_ifs with h2
            · exact False.elim ((τ⁻¹ ⟨x, hx⟩).2 h2)
            · exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩) }
  map_one' := by ext x; by_cases hx : x = x₀ <;> simp [hx]
  map_mul' τ₁ τ₂ := by
    ext x; by_cases hx : x = x₀
    · simp [hx]
    · simp [hx, (τ₂ ⟨x, hx⟩).2]

@[simp]
theorem extendFixingPoint_apply_self {S : Type*} (x₀ : S)
    (τ : Equiv.Perm {x : S // x ≠ x₀}) : extendFixingPoint x₀ τ x₀ = x₀ := by
  classical
  simp [extendFixingPoint]

@[simp]
theorem extendFixingPoint_apply_ne {S : Type*} (x₀ : S)
    (τ : Equiv.Perm {x : S // x ≠ x₀}) {x : S} (hx : x ≠ x₀) :
    extendFixingPoint x₀ τ x = (τ ⟨x, hx⟩).1 := by
  classical
  simp [extendFixingPoint, hx]

theorem extendFixingPoint_injective {S : Type*} (x₀ : S) :
    Function.Injective (extendFixingPoint x₀) := fun τ₁ τ₂ h ↦ by
  ext ⟨x, hx⟩; simpa [extendFixingPoint_apply_ne x₀ _ hx] using DFunLike.congr_fun h x

private lemma extendFixingPoint_cyclic_of_cut (rev : Bool)
    (τ : Equiv.Perm {x : S // x ≠ x₀})
    (h_cut : ∀ u v : {x : S // x ≠ x₀},
      linearCyclicOrder x₀ (τ u).1 (τ v).1 ↔
        if rev then linearCyclicOrder x₀ v.1 u.1 else linearCyclicOrder x₀ u.1 v.1)
    (h_triple : ∀ a b c : {x : S // x ≠ x₀},
      @linearCyclicOrder _ (cutLinearOrder x₀) (τ a) (τ b) (τ c) ↔
        if rev then @linearCyclicOrder _ (cutLinearOrder x₀) a c b
        else @linearCyclicOrder _ (cutLinearOrder x₀) a b c)
    (x y z : S) :
    linearCyclicOrder (extendFixingPoint x₀ τ x) (extendFixingPoint x₀ τ y)
      (extendFixingPoint x₀ τ z) ↔
        if rev then linearCyclicOrder x z y else linearCyclicOrder x y z := by
  have hs := extendFixingPoint_apply_self x₀ τ
  have hne_false : ∀ {p q r p' q' r' : S}, (p = q ∨ q = r ∨ p = r) → (p' = q' ∨ q' = r' ∨ p' = r') →
      (linearCyclicOrder p q r ↔ linearCyclicOrder p' q' r') := fun h1 h2 ↦
    iff_of_false (fun h ↦ by have hn := linearCyclicOrder_ne h; rcases h1 with he | he | he <;>
        first | exact hn.1 he | exact hn.2.1 he | exact hn.2.2 he)
      (fun h ↦ by have hn := linearCyclicOrder_ne h; rcases h2 with he | he | he <;>
        first | exact hn.1 he | exact hn.2.1 he | exact hn.2.2 he)
  by_cases hx : x = x₀ <;> by_cases hy : y = x₀ <;> by_cases hz : z = x₀
  · rw [hx, hy, hz, hs]; cases rev <;> exact hne_false (Or.inl rfl) (Or.inl rfl)
  · rw [hx, hy, hs]; cases rev
    · exact hne_false (Or.inl rfl) (Or.inl rfl)
    · exact hne_false (Or.inl rfl) (Or.inr (Or.inr rfl))
  · rw [hx, hz, hs]; cases rev
    · exact hne_false (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    · exact hne_false (Or.inr (Or.inr rfl)) (Or.inl rfl)
  · rw [hx, hs, extendFixingPoint_apply_ne x₀ τ hy, extendFixingPoint_apply_ne x₀ τ hz]
    exact h_cut ⟨y, hy⟩ ⟨z, hz⟩
  · rw [hy, hz, hs]; cases rev <;> exact hne_false (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  · rw [hy, hs, extendFixingPoint_apply_ne x₀ τ hx, extendFixingPoint_apply_ne x₀ τ hz]
    cases rev <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [linearCyclicOrder_rotate _ x₀ _, linearCyclicOrder_rotate x x₀ _]
      simpa using h_cut ⟨z, hz⟩ ⟨x, hx⟩
    · rw [linearCyclicOrder_rotate _ x₀ _, linearCyclicOrder_rotate x z x₀,
        linearCyclicOrder_rotate z x₀ x]
      simpa using h_cut ⟨z, hz⟩ ⟨x, hx⟩
  · rw [hz, hs, extendFixingPoint_apply_ne x₀ τ hx, extendFixingPoint_apply_ne x₀ τ hy]
    cases rev <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [← linearCyclicOrder_rotate x₀ _ _, ← linearCyclicOrder_rotate x₀ x y]
      simpa using h_cut ⟨x, hx⟩ ⟨y, hy⟩
    · rw [linearCyclicOrder_rotate _ _ x₀, linearCyclicOrder_rotate _ x₀ _,
        linearCyclicOrder_rotate x x₀ y]
      simpa using h_cut ⟨x, hx⟩ ⟨y, hy⟩
  · rw [extendFixingPoint_apply_ne x₀ τ hx, extendFixingPoint_apply_ne x₀ τ hy,
      extendFixingPoint_apply_ne x₀ τ hz,
      ← linearCyclicOrder_cutLinearOrder_iff x₀ (τ ⟨x, hx⟩) (τ ⟨y, hy⟩) (τ ⟨z, hz⟩)]
    cases rev <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [← linearCyclicOrder_cutLinearOrder_iff x₀ ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩]
      simpa using h_triple ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    · rw [← linearCyclicOrder_cutLinearOrder_iff x₀ ⟨x, hx⟩ ⟨z, hz⟩ ⟨y, hy⟩]
      simpa using h_triple ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩

private lemma extendFixingPoint_orderAut_cyclic {τ : Equiv.Perm {x : S // x ≠ x₀}}
    (hτ : τ ∈ @orderAutSubgroup _ (cutLinearOrder x₀)) (x y z : S) :
    linearCyclicOrder (extendFixingPoint x₀ τ x) (extendFixingPoint x₀ τ y)
      (extendFixingPoint x₀ τ z) ↔ linearCyclicOrder x y z := by
  have h_lt := (@mem_orderAutSubgroup_iff_lt _ (cutLinearOrder x₀) τ).mp hτ
  simpa using extendFixingPoint_cyclic_of_cut x₀ false τ
    (fun u v ↦ by simpa [cutLinearOrder_lt_iff] using h_lt u v)
    (fun a b c ↦ by simp only [linearCyclicOrder_iff, h_lt, Bool.false_eq_true, ↓reduceIte]) x y z

private def restrictFixingPoint {S : Type*} (x₀ : S) (σ : Equiv.Perm S) (hσ : σ x₀ = x₀) :
    Equiv.Perm {x : S // x ≠ x₀} where
  toFun x := ⟨σ x.1, fun h ↦ x.2 (σ.injective (h.trans hσ.symm))⟩
  invFun x := ⟨σ⁻¹ x.1, fun h ↦ x.2 (by simpa [hσ] using congrArg σ h)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)

private lemma extendFixingPoint_restrictFixingPoint {S : Type*} (x₀ : S) (σ : Equiv.Perm S)
    (hσ : σ x₀ = x₀) : extendFixingPoint x₀ (restrictFixingPoint x₀ σ hσ) = σ := by
  ext x; by_cases hx : x = x₀ <;> simp [restrictFixingPoint, hx, hσ]

theorem map_extendFixingPoint_orderAutSubgroup :
    Subgroup.map (extendFixingPoint x₀) (@orderAutSubgroup _ (cutLinearOrder x₀)) =
      cyclicAutSubgroup (@linearCyclicOrder S _) ⊓ MulAction.stabilizer (Equiv.Perm S) x₀ := by
  ext σ
  simp only [Subgroup.mem_map, Subgroup.mem_inf, mem_cyclicAutSubgroup_iff,
    MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨extendFixingPoint_orderAut_cyclic x₀ hτ, extendFixingPoint_apply_self x₀ τ⟩
  · rintro ⟨hσK, hσx₀⟩
    refine ⟨restrictFixingPoint x₀ σ hσx₀,
      (@mem_orderAutSubgroup_iff_lt _ (cutLinearOrder x₀) _).mpr fun a b ↦ ?_,
      extendFixingPoint_restrictFixingPoint x₀ σ hσx₀⟩
    rw [cutLinearOrder_lt_iff, cutLinearOrder_lt_iff]
    simpa [restrictFixingPoint, hσx₀] using hσK x₀ a.1 b.1

theorem map_extendFixingPoint_betweennessAutSubgroup :
    Subgroup.map (extendFixingPoint x₀)
        (betweennessAutSubgroup (@linearBetweenness _ (cutLinearOrder x₀))) =
      separationAutSubgroup (@linearSeparation S _) ⊓ MulAction.stabilizer (Equiv.Perm S) x₀ := by
  ext σ
  simp only [Subgroup.mem_map, Subgroup.mem_inf, mem_betweennessAutSubgroup_iff,
    mem_separationAutSubgroup_iff, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨?_, extendFixingPoint_apply_self x₀ τ⟩
    have hτ' : τ ∈ betweennessAutSubgroup (@linearBetweenness _ (cutLinearOrder x₀)) := hτ
    rcases (@mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti _ (cutLinearOrder x₀) τ).mp
        hτ' with hm | ha
    · exact mem_separationAutSubgroup_iff_preserves_or_reverses_cyclic.mpr
        (Or.inl (extendFixingPoint_orderAut_cyclic x₀
          ((@mem_orderAutSubgroup_iff_strictMono _ (cutLinearOrder x₀) τ).mpr hm)))
    · have h_lt : ∀ u v : {x : S // x ≠ x₀},
          @LT.lt _ (cutLinearOrder x₀).toLT (τ u) (τ v) ↔
            @LT.lt _ (cutLinearOrder x₀).toLT v u := fun u v ↦ by
        refine ⟨fun huv ↦ ?_, fun hvu ↦ ha hvu⟩
        by_contra hnot
        rcases @lt_or_eq_of_le _ (cutLinearOrder x₀).toPartialOrder u v
            (@le_of_not_gt _ (cutLinearOrder x₀) _ _ hnot) with hlt | rfl
        · exact @lt_asymm _ (cutLinearOrder x₀).toPreorder _ _ huv (ha hlt)
        · exact @lt_irrefl _ (cutLinearOrder x₀).toPreorder _ huv
      have hrev := extendFixingPoint_cyclic_of_cut x₀ true τ
        (fun u v ↦ by simpa [cutLinearOrder_lt_iff] using h_lt u v)
        (fun a b c ↦ by simp only [linearCyclicOrder_iff, h_lt, ↓reduceIte]; tauto)
      exact mem_separationAutSubgroup_iff_preserves_or_reverses_cyclic.mpr
        (Or.inr fun x y z ↦ by simpa using hrev x y z)
  · rintro ⟨hσR, hσx₀⟩
    refine ⟨restrictFixingPoint x₀ σ hσx₀, fun a b c ↦ ?_,
      extendFixingPoint_restrictFixingPoint x₀ σ hσx₀⟩
    rw [← linearSeparation_basepoint_iff_linearBetweenness_cutLinearOrder x₀,
      ← linearSeparation_basepoint_iff_linearBetweenness_cutLinearOrder x₀]
    simpa [restrictFixingPoint, hσx₀] using hσR x₀ b.1 a.1 c.1

end CutLinearOrder

section RationalWitnesses

/-- Negation `x ↦ -x` as a permutation of `ℚ`. -/
def ratNegPerm : Equiv.Perm ℚ := Equiv.neg ℚ

@[simp]
theorem ratNegPerm_apply (x : ℚ) : ratNegPerm x = -x := rfl

theorem ratNegPerm_mem_betweennessAutSubgroup :
    ratNegPerm ∈ betweennessAutSubgroup (@linearBetweenness ℚ _) :=
  mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti.mpr
    (Or.inr fun _ _ hxy ↦ neg_lt_neg hxy)

theorem ratNegPerm_notMem_orderAutSubgroup : ratNegPerm ∉ orderAutSubgroup ℚ := fun h ↦ by
  have hlt := (mem_orderAutSubgroup_iff_lt.mp h 0 1).mpr zero_lt_one
  simp only [ratNegPerm_apply] at hlt; linarith

theorem orderAutSubgroup_rat_lt_betweennessAutSubgroup :
    orderAutSubgroup ℚ < betweennessAutSubgroup (@linearBetweenness ℚ _) :=
  lt_of_le_of_ne (orderAutSubgroup_le_betweennessAutSubgroup ℚ)
    fun heq ↦ ratNegPerm_notMem_orderAutSubgroup (heq ▸ ratNegPerm_mem_betweennessAutSubgroup)

theorem index_orderAutSubgroup_betweennessAutSubgroup_rat :
    ((orderAutSubgroup ℚ).subgroupOf
      (betweennessAutSubgroup (@linearBetweenness ℚ _))).index = 2 :=
  index_subgroupOf_eq_two_of_witness (betweennessAut_index_helper ℚ).1
    (betweennessAut_index_helper ℚ).2
    ratNegPerm_mem_betweennessAutSubgroup ratNegPerm_notMem_orderAutSubgroup

theorem ratNegPerm_mem_separationAutSubgroup :
    ratNegPerm ∈ separationAutSubgroup (@linearSeparation ℚ _) := by
  rw [mem_separationAutSubgroup_iff_preserves_or_reverses_cyclic]; right; intro x y z
  simp only [linearCyclicOrder_iff, ratNegPerm_apply, neg_lt_neg_iff]; tauto

theorem ratNegPerm_notMem_cyclicAutSubgroup :
    ratNegPerm ∉ cyclicAutSubgroup (@linearCyclicOrder ℚ _) := fun h ↦ by
  have hc := (mem_cyclicAutSubgroup_iff.mp h 0 1 2).mpr (Or.inl ⟨zero_lt_one, one_lt_two⟩)
  simp only [ratNegPerm_apply, linearCyclicOrder_iff] at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

theorem cyclicAutSubgroup_rat_lt_separationAutSubgroup :
    cyclicAutSubgroup (@linearCyclicOrder ℚ _) < separationAutSubgroup (@linearSeparation ℚ _) :=
  lt_of_le_of_ne (cyclicAutSubgroup_le_separationAutSubgroup ℚ)
    fun heq ↦ ratNegPerm_notMem_cyclicAutSubgroup (heq ▸ ratNegPerm_mem_separationAutSubgroup)

theorem index_cyclicAutSubgroup_separationAutSubgroup_rat :
    ((cyclicAutSubgroup (@linearCyclicOrder ℚ _)).subgroupOf
      (separationAutSubgroup (@linearSeparation ℚ _))).index = 2 :=
  index_subgroupOf_eq_two_of_witness (separationAut_index_helper ℚ).1
    (separationAut_index_helper ℚ).2 ratNegPerm_mem_separationAutSubgroup
    ratNegPerm_notMem_cyclicAutSubgroup

/-- On `ℚ \ {0}`, the map `x ↦ -1 / x` is an order isomorphism from the basepoint-cut order
`cutLinearOrder 0` onto the standard subtype linear order on `{x : ℚ // x ≠ 0}`. -/
noncomputable def ratNegInvOrderIso :
    @OrderIso {x : ℚ // x ≠ 0} {x : ℚ // x ≠ 0} (cutLinearOrder (0 : ℚ)).toLE inferInstance where
  toFun x := ⟨-1 / x.1, div_ne_zero (by norm_num) x.2⟩
  invFun x := ⟨-1 / x.1, div_ne_zero (by norm_num) x.2⟩
  left_inv x := Subtype.ext (by field_simp [x.2])
  right_inv x := Subtype.ext (by field_simp [x.2])
  map_rel_iff' {a b} := by
    have h_lt : (-1 / a.1 < -1 / b.1) ↔ linearCyclicOrder (0 : ℚ) a.1 b.1 := by
      rw [linearCyclicOrder_iff]
      rcases lt_or_gt_of_ne a.2 with ha | ha <;> rcases lt_or_gt_of_ne b.2 with hb | hb
      · rw [neg_div, neg_div, neg_lt_neg_iff, one_div_lt_one_div_of_neg hb ha]
        exact ⟨fun h ↦ Or.inr (Or.inl ⟨h, hb⟩),
          by rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith⟩
      · have hpos := div_pos_of_neg_of_neg neg_one_lt_zero ha
        have hneg := div_neg_of_neg_of_pos neg_one_lt_zero hb
        exact ⟨fun h ↦ False.elim (lt_asymm h (hneg.trans hpos)),
          by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> linarith⟩
      · exact iff_of_true ((div_neg_of_neg_of_pos neg_one_lt_zero ha).trans
          (div_pos_of_neg_of_neg neg_one_lt_zero hb)) (Or.inr (Or.inr ⟨hb, ha⟩))
      · rw [neg_div, neg_div, neg_lt_neg_iff, one_div_lt_one_div hb ha]
        exact ⟨fun h ↦ Or.inl ⟨ha, h⟩,
          by rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith⟩
    have heq_iff : (-1 / a.1 = -1 / b.1) ↔ a = b := ⟨fun h ↦ Subtype.ext (by
      have hinv := congrArg (fun t ↦ -1 / t) h; simpa [a.2, b.2] using hinv), by rintro rfl; rfl⟩
    change (-1 / a.1 ≤ -1 / b.1) ↔ @LE.le _ (cutLinearOrder (0 : ℚ)).toLE a b
    rw [cutLinearOrder_le_iff, le_iff_eq_or_lt, h_lt, heq_iff]

@[simp]
theorem ratNegInvOrderIso_apply (x : {x : ℚ // x ≠ 0}) :
    (ratNegInvOrderIso x).1 = -1 / x.1 := rfl

/-- `{x : ℚ // x ≠ 0}` with its standard linear order is order-isomorphic to `ℚ`. -/
theorem nonempty_ratNeZero_orderIso_rat : Nonempty ({x : ℚ // x ≠ 0} ≃o ℚ) := by
  have hc : Countable {x : ℚ // x ≠ 0} := Subtype.countable
  have hcQ : Countable ℚ := inferInstance
  have hd : DenselyOrdered {x : ℚ // x ≠ 0} := ⟨fun a b hab ↦ by
    obtain ⟨q, haq, hqb⟩ := exists_between (show a.1 < b.1 from hab)
    by_cases hq0 : q = 0
    · have ha0 : a.1 < 0 := hq0 ▸ haq
      have h0b : 0 < b.1 := hq0 ▸ hqb
      obtain ⟨q', hq'0, hq'b⟩ := exists_between h0b
      exact ⟨⟨q', hq'0.ne'⟩, Subtype.mk_lt_mk.mpr (ha0.trans hq'0), Subtype.mk_lt_mk.mpr hq'b⟩
    · exact ⟨⟨q, hq0⟩, Subtype.mk_lt_mk.mpr haq, Subtype.mk_lt_mk.mpr hqb⟩⟩
  have hm : NoMinOrder {x : ℚ // x ≠ 0} := ⟨fun a ↦ by
    rcases lt_or_gt_of_ne a.2 with ha | _
    · exact ⟨⟨a.1 - 1, by linarith⟩, Subtype.mk_lt_mk.mpr (by linarith)⟩
    · exact ⟨⟨-1, by norm_num⟩, Subtype.mk_lt_mk.mpr (by linarith)⟩⟩
  have hM : NoMaxOrder {x : ℚ // x ≠ 0} := ⟨fun a ↦ by
    rcases lt_or_gt_of_ne a.2 with _ | ha
    · exact ⟨⟨1, one_ne_zero⟩, Subtype.mk_lt_mk.mpr (by linarith)⟩
    · exact ⟨⟨a.1 + 1, by linarith⟩, Subtype.mk_lt_mk.mpr (by linarith)⟩⟩
  have hne : Nonempty {x : ℚ // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  exact @Order.iso_of_countable_dense {x : ℚ // x ≠ 0} ℚ _ _
    hc hd hm hM hne hcQ inferInstance inferInstance inferInstance inferInstance

end RationalWitnesses

end Order

end BasepointCuts
