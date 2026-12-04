module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
public import PaperLib.GroupTheory.FiniteSimpleGroup.ExpectedOrder
public import PaperLib.GroupTheory.FiniteSimpleGroup.SporadicMaximal.L3_4Ext2Bounds
public import PaperLib.GroupTheory.FiniteSimpleGroup.SporadicMaximal.PSU3_5
public import PaperLib.GroupTheory.FiniteSimpleGroup.SporadicMaximal.CentralizerBounds
public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.Multiset.Sort
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.HigmanSims.Order

import PaperLib.GroupTheory.FiniteSimpleGroup.OuterAutomorphismStructure

/-!
# Maximal Subgroup Classifications of $\mathrm{HS}$ and $\mathrm{Co}_3$

This pillar leaf module formalizes the outer automorphism group orders of the twenty-six sporadic
simple groups (ATLAS 1985, Table 1; Wilson 2009, Table 5.1) together with the maximal subgroup
classifications of the Higman–Sims sporadic simple group $\mathrm{HS}$ (Magliveras 1971; ATLAS
1985, p. 80) and the third Conway sporadic simple group $\mathrm{Co}_3$ (Finkelstein 1973; ATLAS
1985, p. 134). All subgroup order lists, degree-$176$ and degree-$276$ coset orbit-size multisets,
non-containment structural invariants, outer-automorphism constraints, and isomorphism-transport
theorems are derived as `@[megatheorem_corollary]` consequences from two `megatheorem`s here,
`OuterAutomorphismStructure`, and unconditional algebraic bounds in `PSU3_5`, `CentralizerBounds`,
and `L3_4Ext2Bounds`.

## Main definitions

- `PaperLib.Subgroup.maximalSubgroupOrdersHS`, `PaperLib.Subgroup.maximalSubgroupOrdersCo3`: exact
  finite sets of maximal subgroup orders of $\mathrm{HS}$ and $\mathrm{Co}_3$.
- `PaperLib.Subgroup.maximalOrderCosetOrbitSizesHS`,
  `PaperLib.Subgroup.maximalOrderCosetOrbitSizesCo3`: exact finite sets of pairs
  `(Nat.card M, sorted coset-orbit sizes)` of maximal subgroups $M$ on cosets of the index-$176$
  (resp. index-$276$) subgroup.
- `PaperLib.Subgroup.actionOrbitSizeMultiset`, `PaperLib.Subgroup.cosetOrbitSizeMultiset`:
  orbit-size multiset carriers, congruence, total sum, explicit-partition formula, and
  subgroup-inclusion refinement.
- `PaperLib.SporadicMaximal.expectedOutAutOrder`: exact order of $\mathrm{Out}(S)$ across all
  twenty-six sporadic simple groups $S$.
- `PaperLib.SporadicMaximal.MaximalClassHS`, `PaperLib.SporadicMaximal.MaximalClassCo3`:
  inductive enumerations of the $12$ maximal subgroup conjugacy classes of $\mathrm{HS}$ and $14$
  maximal subgroup conjugacy classes of $\mathrm{Co}_3$, with orders, coset orbit sizes, and
  algebraic structure predicates.

## Main results

- `PaperLib.SporadicMaximal.atlas_natCard_outAut_sporadic`: `@[megatheorem_corollary]` for
  $|\mathrm{Out}(S)|$ across sporadic groups $S$ (deduced from `OuterAutomorphismStructure`).
- `PaperLib.SporadicMaximal.magliveras_maximalSubgroups_HS`: canonical `megatheorem` classifying
  the $12$ conjugacy classes of maximal subgroups of $\mathrm{HS}$ and the outer-automorphism
  swap of the two $\mathrm{U}_3(5){:}2$ classes (Magliveras 1971; ATLAS 1985, p. 80).
- `PaperLib.SporadicMaximal.finkelstein_maximalSubgroups_Co3`: canonical `megatheorem`
  classifying the $14$ conjugacy classes of maximal subgroups of $\mathrm{Co}_3$ (Finkelstein
  1973; ATLAS 1985, p. 134).
- `PaperLib.Subgroup.magliveras_maximal_order_HS`,
  `PaperLib.Subgroup.magliveras_maximal_cosetOrbitSizes_HS`,
  `PaperLib.Subgroup.magliveras_maximal_invariants_HS`,
  `PaperLib.Subgroup.magliveras_outAut_252000_HS`,
  `PaperLib.Subgroup.finkelstein_maximal_order_Co3`,
  `PaperLib.Subgroup.finkelstein_maximal_cosetOrbitSizes_Co3`,
  `PaperLib.Subgroup.finkelstein_2S6_2_fiveCentralizer_Co3`,
  `PaperLib.Subgroup.atlas_outAut_Co3`: proved `@[megatheorem_corollary]` consequences of the
  published `megatheorem`s and the unconditional algebraic bounds.
- Unconditional base-case and sharpness witnesses under standard Lean axioms.

## References

- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson,
  *Atlas of Finite Groups*, Oxford Univ. Press, Oxford, 1985, Table 1 (pp. vii–viii),
  pp. 46, 80, 134, ISBN 0-19-853199-0.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics **251**, Springer,
  London, 2009, Table 5.1 (p. 184) and §§5.4.3, 5.5.2, DOI `10.1007/978-1-84800-988-2`.
- S. S. Magliveras, *The subgroup structure of the Higman–Sims simple group*, Bull. Amer. Math.
  Soc. **77** (1971), 535–539, Theorem 1 and Table I, DOI `10.1090/s0002-9904-1971-12743-x`.
- L. Finkelstein, *The maximal subgroups of Conway's group $C_3$ and McLaughlin's group*,
  J. Algebra **25** (1973), 58–89, Theorem A and Table I, DOI `10.1016/0021-8693(73)90075-6`.
-/

public section

namespace PaperLib.Subgroup

open TauCeti

section MaximalOrderSets

/-- The finite set of orders of maximal subgroups of the Higman–Sims sporadic simple group
$\mathrm{HS}$ across all twelve conjugacy classes ($M_{22}$, two classes of $\mathrm{U}_3(5){:}2$,
$\mathrm{L}_3(4){:}2_1$, $S_8$, $2^4.S_6$, $4^3{:}\mathrm{L}_3(2)$, two classes of $M_{11}$,
$4.2^4.S_5$, $2 \times A_6.2^2$, and $5{:}4 \times A_5$). -/
def maximalSubgroupOrdersHS : Finset ℕ :=
  {443520, 252000, 40320, 11520, 10752, 7920, 7680, 2880, 1200}

/-- Definitional unfolding of `PaperLib.Subgroup.maximalSubgroupOrdersHS`. -/
theorem maximalSubgroupOrdersHS_def :
    maximalSubgroupOrdersHS =
      ({443520, 252000, 40320, 11520, 10752, 7920, 7680, 2880, 1200} : Finset ℕ) := by
  unfold maximalSubgroupOrdersHS; rfl

/-- Explicit membership disjunction for `PaperLib.Subgroup.maximalSubgroupOrdersHS`. -/
@[simp, grind =]
theorem mem_maximalSubgroupOrdersHS_iff {m : ℕ} :
    m ∈ maximalSubgroupOrdersHS ↔
      m = 443520 ∨ m = 252000 ∨ m = 40320 ∨ m = 11520 ∨ m = 10752 ∨
        m = 7920 ∨ m = 7680 ∨ m = 2880 ∨ m = 1200 := by
  simp [maximalSubgroupOrdersHS_def]

/-- The finite set of orders of maximal subgroups of the third Conway sporadic simple group
$\mathrm{Co}_3$ across all fourteen conjugacy classes ($\mathrm{McL}{:}2$, $\mathrm{HS}$,
$\mathrm{U}_4(3){:}2^2$, $M_{23}$, $3^5{:}(2 \times M_{11})$, $2.\mathrm{S}_6(2)$,
$\mathrm{U}_3(5){:}S_3$, $3^{1+4}{:}4S_6$, $2^4.A_8$, $\mathrm{L}_3(4){:}D_{12}$, $2 \times M_{12}$,
$2^2.[2^7 \cdot 3^2].S_3$, $S_3 \times \mathrm{L}_2(8){:}3$, and $A_4 \times S_5$). -/
def maximalSubgroupOrdersCo3 : Finset ℕ :=
  {1796256000, 44352000, 13063680, 10200960, 3849120, 2903040, 756000,
   699840, 322560, 241920, 190080, 27648, 9072, 1440}

/-- Definitional unfolding of `PaperLib.Subgroup.maximalSubgroupOrdersCo3`. -/
theorem maximalSubgroupOrdersCo3_def :
    maximalSubgroupOrdersCo3 =
      ({1796256000, 44352000, 13063680, 10200960, 3849120, 2903040, 756000,
        699840, 322560, 241920, 190080, 27648, 9072, 1440} : Finset ℕ) := by
  unfold maximalSubgroupOrdersCo3; rfl

/-- Explicit membership disjunction for `PaperLib.Subgroup.maximalSubgroupOrdersCo3`. -/
@[simp, grind =]
theorem mem_maximalSubgroupOrdersCo3_iff {m : ℕ} :
    m ∈ maximalSubgroupOrdersCo3 ↔
      m = 1796256000 ∨ m = 44352000 ∨ m = 13063680 ∨ m = 10200960 ∨ m = 3849120 ∨
        m = 2903040 ∨ m = 756000 ∨ m = 699840 ∨ m = 322560 ∨ m = 241920 ∨
        m = 190080 ∨ m = 27648 ∨ m = 9072 ∨ m = 1440 := by
  simp [maximalSubgroupOrdersCo3_def]

/-- The twelve pairs `(Nat.card M, sorted orbit sizes of M on HS / H₀)` across all twelve
conjugacy classes of maximal subgroups $M$ of $\mathrm{HS}$, relative to any index-$176$ subgroup
$H_0$ (`U₃(5):2`). -/
def maximalOrderCosetOrbitSizesHS : Finset (ℕ × List ℕ) :=
  {(443520, [176]), (252000, [1, 175]), (252000, [50, 126]),
   (40320, [8, 168]), (40320, [56, 120]), (11520, [80, 96]),
   (10752, [64, 112]), (7920, [11, 165]), (7920, [66, 110]),
   (7680, [16, 160]), (2880, [2, 12, 72, 90]), (1200, [6, 50, 120])}

/-- Definitional unfolding of `PaperLib.Subgroup.maximalOrderCosetOrbitSizesHS`. -/
theorem maximalOrderCosetOrbitSizesHS_def :
    maximalOrderCosetOrbitSizesHS =
      ({(443520, [176]), (252000, [1, 175]), (252000, [50, 126]),
        (40320, [8, 168]), (40320, [56, 120]), (11520, [80, 96]),
        (10752, [64, 112]), (7920, [11, 165]), (7920, [66, 110]),
        (7680, [16, 160]), (2880, [2, 12, 72, 90]),
        (1200, [6, 50, 120])} : Finset (ℕ × List ℕ)) := by
  unfold maximalOrderCosetOrbitSizesHS; rfl

/-- Explicit membership disjunction for `PaperLib.Subgroup.maximalOrderCosetOrbitSizesHS`. -/
@[simp]
theorem mem_maximalOrderCosetOrbitSizesHS_iff {p : ℕ × List ℕ} :
    p ∈ maximalOrderCosetOrbitSizesHS ↔
      p = (443520, [176]) ∨ p = (252000, [1, 175]) ∨ p = (252000, [50, 126]) ∨
        p = (40320, [8, 168]) ∨ p = (40320, [56, 120]) ∨ p = (11520, [80, 96]) ∨
        p = (10752, [64, 112]) ∨ p = (7920, [11, 165]) ∨ p = (7920, [66, 110]) ∨
        p = (7680, [16, 160]) ∨ p = (2880, [2, 12, 72, 90]) ∨
        p = (1200, [6, 50, 120]) := by
  simp [maximalOrderCosetOrbitSizesHS_def]

/-- The fourteen pairs `(Nat.card M, sorted orbit sizes of M on Co₃ / H₀)` across all fourteen
conjugacy classes of maximal subgroups $M$ of $\mathrm{Co}_3$, relative to any index-$276$ subgroup
$H_0$ (`McL:2`). -/
def maximalOrderCosetOrbitSizesCo3 : Finset (ℕ × List ℕ) :=
  {(1796256000, [1, 275]), (44352000, [100, 176]), (13063680, [2, 112, 162]),
   (10200960, [23, 253]), (3849120, [33, 243]), (2903040, [36, 240]),
   (756000, [126, 150]), (699840, [6, 270]), (322560, [8, 128, 140]),
   (241920, [3, 105, 168]), (190080, [12, 132, 132]), (27648, [12, 72, 192]),
   (9072, [108, 168]), (1440, [36, 60, 180])}

/-- Definitional unfolding of `PaperLib.Subgroup.maximalOrderCosetOrbitSizesCo3`. -/
theorem maximalOrderCosetOrbitSizesCo3_def :
    maximalOrderCosetOrbitSizesCo3 =
      ({(1796256000, [1, 275]), (44352000, [100, 176]), (13063680, [2, 112, 162]),
        (10200960, [23, 253]), (3849120, [33, 243]), (2903040, [36, 240]),
        (756000, [126, 150]), (699840, [6, 270]), (322560, [8, 128, 140]),
        (241920, [3, 105, 168]), (190080, [12, 132, 132]), (27648, [12, 72, 192]),
        (9072, [108, 168]), (1440, [36, 60, 180])} : Finset (ℕ × List ℕ)) := by
  unfold maximalOrderCosetOrbitSizesCo3; rfl

/-- Explicit membership disjunction for `PaperLib.Subgroup.maximalOrderCosetOrbitSizesCo3`. -/
@[simp]
theorem mem_maximalOrderCosetOrbitSizesCo3_iff {p : ℕ × List ℕ} :
    p ∈ maximalOrderCosetOrbitSizesCo3 ↔
      p = (1796256000, [1, 275]) ∨ p = (44352000, [100, 176]) ∨
        p = (13063680, [2, 112, 162]) ∨ p = (10200960, [23, 253]) ∨
        p = (3849120, [33, 243]) ∨ p = (2903040, [36, 240]) ∨
        p = (756000, [126, 150]) ∨ p = (699840, [6, 270]) ∨
        p = (322560, [8, 128, 140]) ∨ p = (241920, [3, 105, 168]) ∨
        p = (190080, [12, 132, 132]) ∨ p = (27648, [12, 72, 192]) ∨
        p = (9072, [108, 168]) ∨ p = (1440, [36, 60, 180]) := by
  simp [maximalOrderCosetOrbitSizesCo3_def]

end MaximalOrderSets

section OrbitSizeMultisetAPI

universe u v

/-- The multiset of orbit cardinalities of a subgroup `M : Subgroup G` acting on a finite type
`Ω`. -/
noncomputable def actionOrbitSizeMultiset {G : Type u} [Group G] (M : Subgroup G)
    (Ω : Type v) [MulAction G Ω] [Finite Ω] : Multiset ℕ :=
  have : Fintype (MulAction.orbitRel.Quotient M Ω) := Fintype.ofFinite _
  (Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).val.map fun q ↦ Nat.card q.orbit

/-- Definitional unfolding of `PaperLib.Subgroup.actionOrbitSizeMultiset`. -/
theorem actionOrbitSizeMultiset_def {G : Type u} [Group G] (M : Subgroup G)
    (Ω : Type v) [MulAction G Ω] [Finite Ω] :
    actionOrbitSizeMultiset M Ω =
      have : Fintype (MulAction.orbitRel.Quotient M Ω) := Fintype.ofFinite _
      (Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).val.map
        fun q ↦ Nat.card q.orbit := by
  unfold actionOrbitSizeMultiset; rfl

private lemma actionOrbitSizeMultiset_eq_univ {G : Type u} [Group G] (M : Subgroup G)
    (Ω : Type v) [MulAction G Ω] [Finite Ω]
    [inst : Fintype (MulAction.orbitRel.Quotient M Ω)] :
    actionOrbitSizeMultiset M Ω =
      (Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).val.map
        fun q ↦ Nat.card q.orbit := by
  rw [actionOrbitSizeMultiset_def]
  have hsub : Fintype.ofFinite (MulAction.orbitRel.Quotient M Ω) = inst := Subsingleton.elim _ _
  cases hsub
  rfl

/-- The multiset of orbit cardinalities of a subgroup `M : Subgroup G` acting on the left cosets
`G ⧸ H` of a subgroup `H : Subgroup G` (returning `0` if `G ⧸ H` is infinite). -/
noncomputable def cosetOrbitSizeMultiset {G : Type u} [Group G]
    (M H : Subgroup G) : Multiset ℕ :=
  @dite (Multiset ℕ) (Finite (G ⧸ H)) (Classical.propDecidable _)
    (fun h ↦ @actionOrbitSizeMultiset G _ M (G ⧸ H) _ h) (fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.Subgroup.cosetOrbitSizeMultiset` on a finite group `G`. -/
theorem cosetOrbitSizeMultiset_def {G : Type u} [Group G] [Finite G] (M H : Subgroup G) :
    cosetOrbitSizeMultiset M H = actionOrbitSizeMultiset M (G ⧸ H) := by
  unfold cosetOrbitSizeMultiset
  split_ifs with h
  · rfl
  · exact False.elim (h (inferInstance : Finite (G ⧸ H)))

private theorem actionOrbitSizeMultiset_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {M₁ : Subgroup G₁} {M₂ : Subgroup G₂} {Ω₁ Ω₂ : Type*}
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] [Finite Ω₁] [Finite Ω₂]
    (φ : M₁ ≃* M₂) (e : Ω₁ ≃ Ω₂)
    (he : ∀ (m : M₁) (x : Ω₁), e (m • x) = φ m • e x) :
    actionOrbitSizeMultiset M₁ Ω₁ = actionOrbitSizeMultiset M₂ Ω₂ := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient M₁ Ω₁) := Fintype.ofFinite _
  have : Fintype (MulAction.orbitRel.Quotient M₂ Ω₂) := Fintype.ofFinite _
  have hrel : ∀ x y : Ω₁,
      MulAction.orbitRel M₁ Ω₁ x y ↔ MulAction.orbitRel M₂ Ω₂ (e x) (e y) := by
    intro x y
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨φ m, (he m y).symm⟩
    · rintro ⟨n, hn⟩
      refine ⟨φ.symm n, e.injective ?_⟩
      simpa [he] using hn
  let qEquiv : MulAction.orbitRel.Quotient M₁ Ω₁ ≃ MulAction.orbitRel.Quotient M₂ Ω₂ :=
    Quotient.congr e fun x y ↦ hrel x y
  have hcard : ∀ q : MulAction.orbitRel.Quotient M₁ Ω₁,
      Nat.card (qEquiv q).orbit = Nat.card q.orbit := by
    intro q
    induction q using Quotient.ind with
    | _ x =>
      refine Nat.card_congr ?_
      refine
        { toFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, ?_⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨e z, ?_⟩
          left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.symm_apply_apply z) }
      · change MulAction.orbitRel M₁ Ω₁ (e.symm y) x
        rw [hrel, e.apply_symm_apply]
        exact hy
      · change MulAction.orbitRel M₂ Ω₂ (e z) (e x)
        exact (hrel z x).mp hz
  rw [actionOrbitSizeMultiset_eq_univ, actionOrbitSizeMultiset_eq_univ]
  have hq :
      (Finset.univ : Finset (MulAction.orbitRel.Quotient M₂ Ω₂)).val =
        (Finset.univ : Finset (MulAction.orbitRel.Quotient M₁ Ω₁)).val.map qEquiv :=
    congrArg Finset.val (Finset.map_univ_equiv qEquiv).symm
  rw [hq, Multiset.map_map]
  exact Multiset.map_congr rfl fun q _ ↦ (hcard q).symm

/-- Every element of `actionOrbitSizeMultiset M Ω` is strictly positive. -/
theorem pos_of_mem_actionOrbitSizeMultiset {G : Type u} [Group G] {M : Subgroup G}
    {Ω : Type v} [MulAction G Ω] [Finite Ω] {k : ℕ}
    (hk : k ∈ actionOrbitSizeMultiset M Ω) : 0 < k := by
  have : Fintype (MulAction.orbitRel.Quotient M Ω) := Fintype.ofFinite _
  rw [actionOrbitSizeMultiset_eq_univ, Multiset.mem_map] at hk
  obtain ⟨q, -, rfl⟩ := hk
  induction q using Quotient.ind with
  | _ x =>
    exact Nat.card_pos_iff.mpr
      ⟨⟨x, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩, Subtype.finite⟩

/-- The sum of `actionOrbitSizeMultiset M Ω` equals `Nat.card Ω`. -/
theorem actionOrbitSizeMultiset_sum {G : Type u} [Group G] (M : Subgroup G)
    (Ω : Type v) [MulAction G Ω] [Finite Ω] :
    (actionOrbitSizeMultiset M Ω).sum = Nat.card Ω := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient M Ω) := Fintype.ofFinite _
  have : Fintype Ω := Fintype.ofFinite _
  rw [actionOrbitSizeMultiset_eq_univ]
  have hsum :
      ((Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).val.map
          fun q ↦ Nat.card q.orbit).sum =
        ∑ q : MulAction.orbitRel.Quotient M Ω, Fintype.card q.orbit := by
    rw [Finset.sum_eq_multiset_sum]
    congr 1
    exact Multiset.map_congr rfl fun q _ ↦ Nat.card_eq_fintype_card
  rw [hsum, ← Fintype.card_sigma, Nat.card_eq_fintype_card]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨_, y, _⟩ ↦ y
      invFun := fun y ↦ ⟨Quotient.mk'' y, y, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
      left_inv := fun ⟨q, y, hy⟩ ↦ ?_
      right_inv := fun _ ↦ rfl }
  have hq : (Quotient.mk'' y : MulAction.orbitRel.Quotient M Ω) = q :=
    MulAction.orbitRel.Quotient.mem_orbit.mp hy
  subst hq
  rfl

/-- **Orbit-partition refinement under subgroup inclusion**: if `M ≤ K`, then the orbit sizes of
`M` on `Ω` partition into nonempty submultisets whose sums give the orbit sizes of `K` on `Ω`. -/
theorem actionOrbitSizeMultiset_refines_of_le {G : Type u} [Group G] {M K : Subgroup G}
    (hMK : M ≤ K) (Ω : Type v) [MulAction G Ω] [Finite Ω] :
    ∃ P : Multiset (Multiset ℕ),
      (∀ p ∈ P, p ≠ 0) ∧
        P.join = actionOrbitSizeMultiset M Ω ∧
        P.map Multiset.sum = actionOrbitSizeMultiset K Ω := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient M Ω) := Fintype.ofFinite _
  have : Fintype (MulAction.orbitRel.Quotient K Ω) := Fintype.ofFinite _
  have : Fintype Ω := Fintype.ofFinite _
  let proj : MulAction.orbitRel.Quotient M Ω → MulAction.orbitRel.Quotient K Ω :=
    Quotient.lift (Quotient.mk (MulAction.orbitRel K Ω)) fun _ _ ⟨m, hm⟩ ↦
      Quotient.sound ⟨⟨m.1, hMK m.2⟩, hm⟩
  let fiber (qK : MulAction.orbitRel.Quotient K Ω) : Multiset ℕ :=
    ((Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).filter
      fun qM ↦ proj qM = qK).val.map fun qM ↦ Nat.card qM.orbit
  refine ⟨(Finset.univ : Finset (MulAction.orbitRel.Quotient K Ω)).val.map fiber, ?_, ?_, ?_⟩
  · intro p hp
    rw [Multiset.mem_map] at hp
    obtain ⟨qK, -, rfl⟩ := hp
    induction qK using Quotient.ind with
    | _ x =>
      intro hzero
      let qMx : MulAction.orbitRel.Quotient M Ω := Quotient.mk (MulAction.orbitRel M Ω) x
      let qKx : MulAction.orbitRel.Quotient K Ω := Quotient.mk (MulAction.orbitRel K Ω) x
      have hmem : qMx ∈
          (Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).filter
            fun qM ↦ proj qM = qKx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hcard : Nat.card qMx.orbit ∈ fiber qKx :=
        Multiset.mem_map.mpr ⟨_, Finset.mem_val.mpr hmem, rfl⟩
      rw [hzero] at hcard
      exact Multiset.notMem_zero _ hcard
  · rw [actionOrbitSizeMultiset_eq_univ]
    have hjoin :
        ((Finset.univ : Finset (MulAction.orbitRel.Quotient K Ω)).val.map fiber).join =
          (Finset.univ : Finset (MulAction.orbitRel.Quotient K Ω)).val.bind fiber := by
      simp [Multiset.bind]
    rw [hjoin]
    simp only [fiber]
    have hnodup :
        ((Finset.univ : Finset (MulAction.orbitRel.Quotient K Ω)).val.bind fun qK ↦
            ((Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).filter
              fun qM ↦ proj qM = qK).val).Nodup := by
      refine Multiset.nodup_bind.mpr ⟨fun qK _ ↦ (Finset.filter _ _).nodup, ?_⟩
      exact Multiset.Nodup.pairwise (fun q₁ _ q₂ _ hne ↦ by
        dsimp only [Function.onFun]
        rw [Multiset.disjoint_left]
        intro qM h1 h2
        simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)) Finset.univ.nodup
    have hbind :
        ((Finset.univ : Finset (MulAction.orbitRel.Quotient K Ω)).val.bind fun qK ↦
            ((Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).filter
              fun qM ↦ proj qM = qK).val) =
          (Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).val :=
      (Multiset.Nodup.ext hnodup Finset.univ.nodup).mpr fun qM ↦ by simp
    rw [← Multiset.map_bind]
    exact congrArg (Multiset.map fun qM : MulAction.orbitRel.Quotient M Ω ↦ Nat.card qM.orbit)
      hbind
  · rw [Multiset.map_map, actionOrbitSizeMultiset_eq_univ]
    refine Multiset.map_congr rfl fun qK _ ↦ ?_
    change (fiber qK).sum = Nat.card qK.orbit
    let S := {qM : MulAction.orbitRel.Quotient M Ω // proj qM = qK}
    have hsum :
        (fiber qK).sum = ∑ s : S, Fintype.card s.1.orbit := by
      have hsub :
          (Finset.univ : Finset S).val.map (fun s : S ↦ Nat.card s.1.orbit) = fiber qK := by
        simp only [fiber]
        change Multiset.map ((fun qM : MulAction.orbitRel.Quotient M Ω ↦ Nat.card qM.orbit) ∘
            Subtype.val) (Finset.univ : Finset S).val =
          Multiset.map (fun qM : MulAction.orbitRel.Quotient M Ω ↦ Nat.card qM.orbit)
            ((Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).filter
              fun qM ↦ proj qM = qK).val
        rw [← Multiset.map_map]
        congr 1
        refine (Multiset.Nodup.ext (Finset.univ.nodup.map Subtype.val_injective)
          (Finset.filter _ _).nodup).mpr fun qM ↦ ?_
        simp
      rw [← hsub, ← Finset.sum_eq_multiset_sum]
      exact Finset.sum_congr rfl fun s _ ↦ Nat.card_eq_fintype_card
    rw [hsum, ← Fintype.card_sigma, Nat.card_eq_fintype_card]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨⟨qM, hqM⟩, y, hy⟩ ↦ ⟨y, ?_⟩
        invFun := fun ⟨y, hy⟩ ↦
          ⟨⟨Quotient.mk'' y, ?_⟩, y, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
        left_inv := fun ⟨⟨qM, hqM⟩, y, hy⟩ ↦ ?_
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    · have hmy : proj (Quotient.mk'' y : MulAction.orbitRel.Quotient M Ω) = proj qM := by
        congr 1
        exact MulAction.orbitRel.Quotient.mem_orbit.mp hy
      exact MulAction.orbitRel.Quotient.mem_orbit.mpr (hmy.trans hqM)
    · exact MulAction.orbitRel.Quotient.mem_orbit.mp hy
    · have hmy : (Quotient.mk'' y : MulAction.orbitRel.Quotient M Ω) = qM :=
        MulAction.orbitRel.Quotient.mem_orbit.mp hy
      subst hmy
      rfl

/-- Isomorphisms of groups preserve `PaperLib.Subgroup.cosetOrbitSizeMultiset`. -/
theorem cosetOrbitSizeMultiset_congr_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (e : G₁ ≃* G₂) (M H : Subgroup G₁) :
    cosetOrbitSizeMultiset (M.map e.toMonoidHom) (H.map e.toMonoidHom) =
      cosetOrbitSizeMultiset M H := by
  rw [cosetOrbitSizeMultiset_def, cosetOrbitSizeMultiset_def]
  let qEquiv : G₁ ⧸ H ≃ G₂ ⧸ H.map e.toMonoidHom :=
    Quotient.congr e.toEquiv fun x y ↦ by
      change QuotientGroup.leftRel H x y ↔
        QuotientGroup.leftRel (H.map e.toMonoidHom) (e x) (e y)
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_map]
      constructor
      · intro hxy
        exact ⟨x⁻¹ * y, hxy, by simp [map_mul, map_inv]⟩
      · rintro ⟨z, hz, hze⟩
        have hz' : e z = e (x⁻¹ * y) := hze.trans (by simp [map_mul, map_inv])
        exact e.injective hz' ▸ hz
  have he : ∀ (m : M) (x : G₁ ⧸ H),
      qEquiv (m • x) = (e.subgroupMap M) m • qEquiv x := by
    intro m x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change (QuotientGroup.mk (e (m.1 * g)) : G₂ ⧸ H.map e.toMonoidHom) =
        (e.subgroupMap M) m • (QuotientGroup.mk (e g) : G₂ ⧸ H.map e.toMonoidHom)
      rw [map_mul]
      rfl
  exact (actionOrbitSizeMultiset_congr (e.subgroupMap M) qEquiv he).symm

/-- For any finite transitive $G$-set $\Omega$ and base point $\omega_0 \in \Omega$, the
orbit-size multiset of $M \le G$ on $\Omega$ equals
`cosetOrbitSizeMultiset M (MulAction.stabilizer G ω₀)`. -/
theorem cosetOrbitSizeMultiset_stabilizer_eq {G : Type u} [Group G] [Finite G]
    (M : Subgroup G) {Ω : Type v} [MulAction G Ω] [MulAction.IsPretransitive G Ω]
    [Finite Ω] (ω₀ : Ω) :
    cosetOrbitSizeMultiset M (MulAction.stabilizer G ω₀) = actionOrbitSizeMultiset M Ω := by
  rw [cosetOrbitSizeMultiset_def]
  let orbUniv : MulAction.orbit G ω₀ ≃ Ω :=
    { toFun := fun x ↦ x.1
      invFun := fun y ↦ ⟨y, (MulAction.orbit_eq_univ G ω₀).symm ▸ Set.mem_univ y⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : G ⧸ MulAction.stabilizer G ω₀ ≃ Ω :=
    (MulAction.orbitEquivQuotientStabilizer G ω₀).symm.trans orbUniv
  refine actionOrbitSizeMultiset_congr (MulEquiv.refl M) e fun m x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | _ g =>
    change orbUniv ((MulAction.orbitEquivQuotientStabilizer G ω₀).symm
        (QuotientGroup.mk (m.1 * g))) =
      m.1 • orbUniv ((MulAction.orbitEquivQuotientStabilizer G ω₀).symm (QuotientGroup.mk g))
    simpa [orbUniv, MulAction.orbitEquivQuotientStabilizer_symm_apply] using mul_smul m.1 g ω₀

/-- Explicit partition formula for `actionOrbitSizeMultiset M Ω`: if `orbs : List (Finset Ω)`
consists of pairwise disjoint `M`-orbits covering `Ω`, then `actionOrbitSizeMultiset M Ω`
equals `↑(orbs.map Finset.card)`. -/
theorem actionOrbitSizeMultiset_eq_of_orbitList {G : Type u} [Group G] (M : Subgroup G)
    {Ω : Type v} [MulAction G Ω] [Finite Ω] (orbs : List (Finset Ω))
    (hdisj : orbs.Pairwise Disjoint)
    (horb : ∀ S ∈ orbs, ∃ x : Ω, (S : Set Ω) = MulAction.orbit M x)
    (hcov : ∀ y : Ω, ∃ S ∈ orbs, y ∈ S) :
    actionOrbitSizeMultiset M Ω = ↑(orbs.map Finset.card) := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient M Ω) := Fintype.ofFinite _
  let rep (i : Fin orbs.length) : Ω :=
    Classical.choose (horb orbs[i] (List.getElem_mem i.isLt))
  have hrep : ∀ i : Fin orbs.length, (orbs[i] : Set Ω) = MulAction.orbit M (rep i) :=
    fun i ↦ Classical.choose_spec (horb orbs[i] (List.getElem_mem i.isLt))
  let qOf (i : Fin orbs.length) : MulAction.orbitRel.Quotient M Ω := Quotient.mk'' (rep i)
  have hqOrb : ∀ i : Fin orbs.length, (qOf i).orbit = (orbs[i] : Set Ω) := fun i ↦ by
    rw [MulAction.orbitRel.Quotient.orbit_mk, hrep i]
  have hbij : Function.Bijective qOf := by
    constructor
    · intro i j hij
      by_contra hne
      have hdj : Disjoint orbs[i] orbs[j] := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact List.pairwise_iff_getElem.mp hdisj i.1 j.1 i.isLt j.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hdisj j.1 i.1 j.isLt i.isLt hlt).symm
      have heq : (orbs[i] : Set Ω) = (orbs[j] : Set Ω) := by
        rw [← hqOrb i, ← hqOrb j, hij]
      have hmem : rep i ∈ orbs[i] := by
        rw [← Finset.mem_coe, hrep i]
        exact MulAction.mem_orbit_self (rep i)
      have hmemj : rep i ∈ orbs[j] := by
        rw [← Finset.mem_coe, ← heq, Finset.mem_coe]
        exact hmem
      exact Finset.disjoint_left.mp hdj hmem hmemj
    · intro q
      induction q using Quotient.ind with
      | _ y =>
        obtain ⟨S, hS, hyS⟩ := hcov y
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [← MulAction.orbitRel.Quotient.orbit_inj, hqOrb ⟨i, hi⟩,
          MulAction.orbitRel.Quotient.orbit_mk]
        have hyorb : y ∈ MulAction.orbit M (rep ⟨i, hi⟩) := by
          rw [← hrep ⟨i, hi⟩, Finset.mem_coe]
          exact hyS
        exact (hrep ⟨i, hi⟩).trans (MulAction.orbit_eq_iff.mpr hyorb).symm
  have hcard : ∀ i : Fin orbs.length, Nat.card (qOf i).orbit = orbs[i].card := fun i ↦ by
    rw [hqOrb i, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [actionOrbitSizeMultiset_eq_univ]
  have hq :
      (Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).val =
        (Finset.univ : Finset (Fin orbs.length)).val.map qOf :=
    congrArg Finset.val (Finset.map_univ_equiv (Equiv.ofBijective qOf hbij)).symm
  have hmap :
      (Finset.univ : Finset (MulAction.orbitRel.Quotient M Ω)).val.map
          (fun q ↦ Nat.card q.orbit) =
        (Finset.univ : Finset (Fin orbs.length)).val.map fun i ↦ orbs[i].card := by
    rw [hq, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ hcard i
  rw [hmap]
  have huniv : (Finset.univ : Finset (Fin orbs.length)).val = ↑(List.finRange orbs.length) := rfl
  rw [huniv, Multiset.map_coe]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

private theorem cosetOrbitSizeMultiset_conj_left {G : Type u} [Group G] [Finite G]
    (M H : Subgroup G) (g : G) :
    cosetOrbitSizeMultiset (M.map (MulAut.conj g).toMonoidHom) H = cosetOrbitSizeMultiset M H := by
  rw [cosetOrbitSizeMultiset_def, cosetOrbitSizeMultiset_def]
  let e : G ⧸ H ≃ G ⧸ H := MulAction.toPerm g
  refine (actionOrbitSizeMultiset_congr ((MulAut.conj g).subgroupMap M) e fun m x ↦ ?_).symm
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change (QuotientGroup.mk (g * (m.1 * y)) : G ⧸ H) =
      (QuotientGroup.mk ((g * m.1 * g⁻¹) * (g * y)) : G ⧸ H)
    congr 1
    group

private lemma subgroup_map_mulAut_comp {G : Type*} [Group G] (K : Subgroup G)
    (α β : MulAut G) :
    (K.map α.toMonoidHom).map β.toMonoidHom = K.map (β * α).toMonoidHom := by
  rw [Subgroup.map_map]; rfl

private lemma subgroup_map_conj_cancel {G : Type*} [Group G] (K : Subgroup G) (g : G) :
    (K.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = K := by
  rw [subgroup_map_mulAut_comp, ← map_mul, mul_inv_cancel, map_one]
  exact Subgroup.map_id K

private theorem cosetOrbitSizeMultiset_conj_right {G : Type u} [Group G] [Finite G]
    (M H : Subgroup G) (g : G) :
    cosetOrbitSizeMultiset M (H.map (MulAut.conj g).toMonoidHom) = cosetOrbitSizeMultiset M H := by
  calc
    cosetOrbitSizeMultiset M (H.map (MulAut.conj g).toMonoidHom) =
        cosetOrbitSizeMultiset
          ((M.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom)
          (H.map (MulAut.conj g).toMonoidHom) := by rw [subgroup_map_conj_cancel]
    _ = cosetOrbitSizeMultiset (M.map (MulAut.conj g⁻¹).toMonoidHom) H :=
        cosetOrbitSizeMultiset_congr_mulEquiv (MulAut.conj g) _ H
    _ = cosetOrbitSizeMultiset M H := cosetOrbitSizeMultiset_conj_left M H g⁻¹

end OrbitSizeMultisetAPI

end PaperLib.Subgroup

namespace PaperLib.SporadicMaximal

open TauCeti

section ConsolidatedMegatheorems

/-- Exact order of the outer automorphism group $\mathrm{Out}(S)$ for each of the twenty-six
sporadic finite simple groups $S$: equal to $2$ for the twelve groups $M_{12}$, $M_{22}$, $J_2$,
$J_3$, $\mathrm{HS}$, $\mathrm{McL}$, $\mathrm{He}$, $\mathrm{Suz}$, $\mathrm{O'N}$,
$\mathrm{Fi}_{22}$, $\mathrm{Fi}_{24}'$, $\mathrm{HN}$, and equal to $1$ for the remaining
fourteen sporadic simple groups. -/
def expectedOutAutOrder : SporadicName → ℕ
  | .M12 | .M22 | .J2 | .J3 | .HS | .McL | .He | .Suz | .ONan | .Fi22 | .Fi24Prime | .HN => 2
  | .M11 | .M23 | .M24 | .J1 | .J4 | .Ru | .Co1 | .Co2 | .Co3 | .Fi23 | .Ly | .Th | .B | .M => 1

/-- **ATLAS Classification of Outer Automorphism Group Orders of Sporadic Simple Groups**:
for every sporadic simple group $S$ (`s : TauCeti.SporadicName`), $|\mathrm{Out}(S)|$ equals
`PaperLib.SporadicMaximal.expectedOutAutOrder s`, deduced from `OuterAutomorphismStructure`.
References: Conway et al., *Atlas of Finite Groups* (1985), Table 1, pp. vii–viii,
ISBN 0-19-853199-0; Wilson, *The Finite Simple Groups*, GTM **251**, Springer (2009), Table 5.1,
p. 184, DOI `10.1007/978-1-84800-988-2`. -/
@[megatheorem_corollary]
theorem atlas_natCard_outAut_sporadic (s : SporadicName) :
    Nat.card (MulAut.OutAut s.Group) = expectedOutAutOrder s :=
  (PaperLib.GroupTheory.FiniteSimpleGroup.natCard_outAut_eq_expectedOutAutOrder
    (.sporadic s)).trans (by cases s <;> rfl)

/-- The twelve conjugacy classes of maximal subgroups of $\mathrm{HS}$: $M_{22}$, two classes of
$\mathrm{U}_3(5){:}2$, $\mathrm{L}_3(4){:}2_1$, $S_8$, $2^4.S_6$, $4^3{:}\mathrm{L}_3(2)$, two
classes of $M_{11}$, $4.2^4.S_5$, $2 \times A_6.2^2$, and $5{:}4 \times A_5$
(Magliveras 1971, Table I; ATLAS 1985, p. 80). -/
inductive MaximalClassHS where
  | M22 | U3_5_2_A | U3_5_2_B | L3_4_2_1 | S8 | Two4_S6
  | Four3_L3_2 | M11_A | M11_B | Four_2_4_S5 | Two_A6_2_2 | Five_4_A5
  deriving DecidableEq

/-- Exact order of each maximal subgroup conjugacy class of $\mathrm{HS}$. -/
def MaximalClassHS.order : MaximalClassHS → ℕ
  | .M22 => 443520
  | .U3_5_2_A | .U3_5_2_B => 252000
  | .L3_4_2_1 | .S8 => 40320
  | .Two4_S6 => 11520
  | .Four3_L3_2 => 10752
  | .M11_A | .M11_B => 7920
  | .Four_2_4_S5 => 7680
  | .Two_A6_2_2 => 2880
  | .Five_4_A5 => 1200

/-- Exact sorted orbit lengths of each maximal subgroup conjugacy class of $\mathrm{HS}$ acting
on the $176$ left cosets of a representative of class `U3_5_2_A`. -/
def MaximalClassHS.orbitSizes176 : MaximalClassHS → List ℕ
  | .M22 => [176]
  | .U3_5_2_A => [1, 175]
  | .U3_5_2_B => [50, 126]
  | .L3_4_2_1 => [56, 120]
  | .S8 => [8, 168]
  | .Two4_S6 => [80, 96]
  | .Four3_L3_2 => [64, 112]
  | .M11_A => [11, 165]
  | .M11_B => [66, 110]
  | .Four_2_4_S5 => [16, 160]
  | .Two_A6_2_2 => [2, 12, 72, 90]
  | .Five_4_A5 => [6, 50, 120]

/-- Algebraic structure predicate identifying the isomorphism/extension type of maximal subgroup
classes of $\mathrm{HS}$: index-$2$ extension of $\mathrm{PSU}_3(5)$ for `U3_5_2_A` and
`U3_5_2_B`, $\mathrm{PSL}_3(\mathbb{F}_4) \rtimes C_2$ (`L3FourExt2`) for `L3_4_2_1`, $S_8$ for
`S8`, and $2^4.S_6$ (`IsExtTwoFourS6`) for `Two4_S6`. -/
def MaximalClassHS.HasStructure (c : MaximalClassHS) (K : Type*) [Group K] : Prop :=
  match c with
  | .U3_5_2_A | .U3_5_2_B => ∃ N : Subgroup K, N.index = 2 ∧ Nonempty (N ≃* PSU3Five)
  | .L3_4_2_1 => Nonempty (K ≃* L3FourExt2)
  | .S8 => Nonempty (K ≃* Equiv.Perm (Fin 8))
  | .Two4_S6 => IsExtTwoFourS6 K
  | _ => True

/-- **Magliveras Maximal Subgroup Classification of $\mathrm{HS}$**: the maximal subgroups of
`SporadicName.HS.Group` fall into the twelve conjugacy classes indexed by
`PaperLib.SporadicMaximal.MaximalClassHS` with the exact orders, degree-$176$ coset orbit lengths
relative to `rep .U3_5_2_A`, and algebraic structures recorded in `MaximalClassHS`, and there
exists an automorphism $\alpha$ of $\mathrm{HS}$ carrying `rep .U3_5_2_A` into the conjugacy
class of `rep .U3_5_2_B`.

References: S. S. Magliveras, *The subgroup structure of the Higman–Sims simple group*, Bull.
Amer. Math. Soc. **77** (1971), 535–539, Theorem 1 and Table I,
DOI `10.1090/s0002-9904-1971-12743-x`; J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker,
and R. A. Wilson, *Atlas of Finite Groups*, Oxford Univ. Press (1985), p. 80, ISBN 0-19-853199-0;
R. A. Wilson, *The Finite Simple Groups*, GTM **251**, Springer (2009), §5.5.2,
DOI `10.1007/978-1-84800-988-2`. -/
megatheorem magliveras_maximalSubgroups_HS :
    ∃ (rep : MaximalClassHS → Subgroup SporadicName.HS.Group)
      (α : MulAut SporadicName.HS.Group),
      (∀ c, IsCoatom (rep c) ∧
        Nat.card (rep c) = c.order ∧
        (PaperLib.Subgroup.cosetOrbitSizeMultiset (rep c) (rep .U3_5_2_A)).sort (· ≤ ·) =
          c.orbitSizes176 ∧
        c.HasStructure (rep c)) ∧
      (∀ M : Subgroup SporadicName.HS.Group, IsCoatom M →
        ∃ c g, M = (rep c).map (MulAut.conj g).toMonoidHom) ∧
      (∃ g, (rep .U3_5_2_A).map α.toMonoidHom =
        (rep .U3_5_2_B).map (MulAut.conj g).toMonoidHom)

/-- The fourteen conjugacy classes of maximal subgroups of $\mathrm{Co}_3$: $\mathrm{McL}{:}2$,
$\mathrm{HS}$, $\mathrm{U}_4(3){:}2^2$, $M_{23}$, $3^5{:}(2 \times M_{11})$,
$2.\mathrm{S}_6(2)$, $\mathrm{U}_3(5){:}S_3$, $3^{1+4}{:}4S_6$, $2^4.A_8$,
$\mathrm{L}_3(4){:}D_{12}$, $2 \times M_{12}$, $2^2.[2^7 \cdot 3^2].S_3$,
$S_3 \times \mathrm{L}_2(8){:}3$, and $A_4 \times S_5$
(Finkelstein 1973, Table I; ATLAS 1985, p. 134). -/
inductive MaximalClassCo3 where
  | McL_2 | HS | U4_3_2_2 | M23 | Three5_2M11 | Two_S6_2 | U3_5_S3
  | Three1_4_4S6 | Two4_A8 | L3_4_D12 | Two_M12 | Two2_2_7_3_2_S3 | S3_L2_8_3 | A4_S5
  deriving DecidableEq

/-- Exact order of each maximal subgroup conjugacy class of $\mathrm{Co}_3$. -/
def MaximalClassCo3.order : MaximalClassCo3 → ℕ
  | .McL_2 => 1796256000
  | .HS => 44352000
  | .U4_3_2_2 => 13063680
  | .M23 => 10200960
  | .Three5_2M11 => 3849120
  | .Two_S6_2 => 2903040
  | .U3_5_S3 => 756000
  | .Three1_4_4S6 => 699840
  | .Two4_A8 => 322560
  | .L3_4_D12 => 241920
  | .Two_M12 => 190080
  | .Two2_2_7_3_2_S3 => 27648
  | .S3_L2_8_3 => 9072
  | .A4_S5 => 1440

/-- Exact sorted orbit lengths of each maximal subgroup conjugacy class of $\mathrm{Co}_3$ acting
on the $276$ left cosets of a representative of class `McL_2`. -/
def MaximalClassCo3.orbitSizes276 : MaximalClassCo3 → List ℕ
  | .McL_2 => [1, 275]
  | .HS => [100, 176]
  | .U4_3_2_2 => [2, 112, 162]
  | .M23 => [23, 253]
  | .Three5_2M11 => [33, 243]
  | .Two_S6_2 => [36, 240]
  | .U3_5_S3 => [126, 150]
  | .Three1_4_4S6 => [6, 270]
  | .Two4_A8 => [8, 128, 140]
  | .L3_4_D12 => [3, 105, 168]
  | .Two_M12 => [12, 132, 132]
  | .Two2_2_7_3_2_S3 => [12, 72, 192]
  | .S3_L2_8_3 => [108, 168]
  | .A4_S5 => [36, 60, 180]

/-- Algebraic structure predicate identifying the central extension $2.\mathrm{S}_6(2)$
(`IsCentralExtTwoSp6_2`) for the maximal subgroup class `Two_S6_2` of $\mathrm{Co}_3$. -/
def MaximalClassCo3.HasStructure (c : MaximalClassCo3) (K : Type*) [Group K] : Prop :=
  match c with
  | .Two_S6_2 => IsCentralExtTwoSp6_2 K
  | _ => True

/-- **Finkelstein Maximal Subgroup Classification of $\mathrm{Co}_3$**: the maximal subgroups of
`SporadicName.Co3.Group` fall into the fourteen conjugacy classes indexed by
`PaperLib.SporadicMaximal.MaximalClassCo3` with the exact orders, degree-$276$ coset orbit
lengths relative to `rep .McL_2`, and algebraic structures recorded in `MaximalClassCo3`.

References: L. Finkelstein, *The maximal subgroups of Conway's group $C_3$ and McLaughlin's
group*, J. Algebra **25** (1973), 58–89, Theorem A and Table I,
DOI `10.1016/0021-8693(73)90075-6`; J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker,
and R. A. Wilson, *Atlas of Finite Groups*, Oxford Univ. Press (1985), pp. 46, 134,
ISBN 0-19-853199-0; R. A. Wilson, *The Finite Simple Groups*, GTM **251**, Springer (2009),
§5.4.3, DOI `10.1007/978-1-84800-988-2`. -/
megatheorem finkelstein_maximalSubgroups_Co3 :
    ∃ rep : MaximalClassCo3 → Subgroup SporadicName.Co3.Group,
      (∀ c, IsCoatom (rep c) ∧
        Nat.card (rep c) = c.order ∧
        (PaperLib.Subgroup.cosetOrbitSizeMultiset (rep c) (rep .McL_2)).sort (· ≤ ·) =
          c.orbitSizes276 ∧
        c.HasStructure (rep c)) ∧
      (∀ M : Subgroup SporadicName.Co3.Group, IsCoatom M →
        ∃ c g, M = (rep c).map (MulAut.conj g).toMonoidHom)

/-- Under standard Lean axioms: exactly $12$ sporadic simple groups have
`expectedOutAutOrder s = 2` and $14$ have `expectedOutAutOrder s = 1`. -/
theorem card_sporadic_expectedOutAutOrder :
    (Finset.univ.filter fun s : SporadicName ↦ expectedOutAutOrder s = 2).card = 12 ∧
    (Finset.univ.filter fun s : SporadicName ↦ expectedOutAutOrder s = 1).card = 14 :=
  ⟨by decide, by decide⟩

/-- Under standard Lean axioms: every class in `MaximalClassHS` has order in
`PaperLib.Subgroup.maximalSubgroupOrdersHS` and degree-$176$ orbit lengths summing to $176$. -/
theorem maximalClassHS_order_and_orbitSizes_consistent (c : MaximalClassHS) :
    (c.order, c.orbitSizes176) ∈ PaperLib.Subgroup.maximalOrderCosetOrbitSizesHS ∧
      c.orbitSizes176.sum = 176 := by
  cases c <;> exact ⟨by decide, by decide⟩

/-- Under standard Lean axioms: every class in `MaximalClassCo3` has order in
`PaperLib.Subgroup.maximalSubgroupOrdersCo3` and degree-$276$ orbit lengths summing to $276$. -/
theorem maximalClassCo3_order_and_orbitSizes_consistent (c : MaximalClassCo3) :
    (c.order, c.orbitSizes276) ∈ PaperLib.Subgroup.maximalOrderCosetOrbitSizesCo3 ∧
      c.orbitSizes276.sum = 276 := by
  cases c <;> exact ⟨by decide, by decide⟩

/-- Sharpness of the sporadic-group hypothesis for `atlas_natCard_outAut_sporadic` under
standard Lean axioms: the cyclic group of order $5$ has $|\mathrm{Out}(C_5)| = 4 > 2$, exceeding
the sporadic outer-automorphism bound of $2$. -/
theorem natCard_outAut_cyclic_five_eq_four :
    Nat.card (MulAut.OutAut (Multiplicative (ZMod 5))) = 4 := by
  rw [Nat.card_congr (MulAut.outAutMulEquivOfCommGroup (Multiplicative (ZMod 5))).toEquiv]
  let φ : (ZMod 5)ˣ → MulAut (Multiplicative (ZMod 5)) := fun u ↦
    { toFun := fun x ↦ Multiplicative.ofAdd (u.1 * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (u⁻¹.1 * Multiplicative.toAdd x)
      left_inv := fun x ↦ by
        change Multiplicative.ofAdd (u⁻¹.1 * (u.1 * Multiplicative.toAdd x)) = x
        rw [← mul_assoc, Units.inv_mul, one_mul]; rfl
      right_inv := fun x ↦ by
        change Multiplicative.ofAdd (u.1 * (u⁻¹.1 * Multiplicative.toAdd x)) = x
        rw [← mul_assoc, Units.mul_inv, one_mul]; rfl
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd (mul_add u.1 _ _) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun u v huv ↦ Units.ext (by
      have h := congrArg (fun f : MulAut (Multiplicative (ZMod 5)) ↦
        Multiplicative.toAdd (f (Multiplicative.ofAdd (1 : ZMod 5)))) huv
      simpa [φ] using h), fun f ↦ ?_⟩
    let a : ZMod 5 := Multiplicative.toAdd (f (Multiplicative.ofAdd (1 : ZMod 5)))
    have ha_ne : a ≠ 0 := fun h0 ↦ (by decide : (1 : ZMod 5) ≠ 0)
      (Multiplicative.ofAdd.injective (f.injective
        ((Multiplicative.toAdd.injective (h0.trans rfl)).trans f.map_one.symm)))
    have hunit : IsUnit a :=
      (by decide : ∀ x : ZMod 5, x ≠ 0 → IsUnit x) a ha_ne
    refine ⟨hunit.unit, MulEquiv.ext fun x ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hpow : ∀ n : ℕ, f (Multiplicative.ofAdd (n : ZMod 5)) =
        Multiplicative.ofAdd (a * (n : ZMod 5)) := fun n ↦ by
      induction n with
      | zero => exact f.map_one
      | succ k ih =>
        have hadd : Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod 5) =
            Multiplicative.ofAdd (k : ZMod 5) * Multiplicative.ofAdd (1 : ZMod 5) := by
          simp [Nat.cast_add, Nat.cast_one]
        rw [hadd, map_mul, ih]
        change Multiplicative.ofAdd (a * (k : ZMod 5) + a) = _
        exact congrArg Multiplicative.ofAdd (by push_cast; ring)
    rw [← ZMod.natCast_zmod_val r, hpow r.val]
    change Multiplicative.ofAdd (hunit.unit.1 * (r.val : ZMod 5)) =
      Multiplicative.ofAdd (a * (r.val : ZMod 5))
    rw [hunit.unit_spec]
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]
  decide

end ConsolidatedMegatheorems

end PaperLib.SporadicMaximal

namespace PaperLib.Subgroup

open TauCeti

section MegatheoremsAndCorollaries

universe u

private lemma isCoatom_map_mulEquiv {G : Type u} {H : Type*} [Group G] [Group H] (e : G ≃* H)
    {M : Subgroup G} (hM : IsCoatom M) : IsCoatom (M.map e.toMonoidHom) := by
  let orderIso : Subgroup G ≃o Subgroup H :=
    { toFun := Subgroup.map e.toMonoidHom
      invFun := Subgroup.map e.symm.toMonoidHom
      left_inv := fun _ ↦ Subgroup.ext fun _ ↦ by simp [Subgroup.mem_map]
      right_inv := fun _ ↦ Subgroup.ext fun _ ↦ by simp [Subgroup.mem_map]
      map_rel_iff' := ⟨fun h x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩; exact e.injective hyx ▸ hy,
        Subgroup.map_mono⟩ }
  exact (orderIso.isCoatom_iff M).mpr hM

private lemma natCard_map_mulEquiv {G : Type u} {H : Type*} [Group G] [Group H] (e : G ≃* H)
    (M : Subgroup G) : Nat.card (M.map e.toMonoidHom) = Nat.card M :=
  Nat.card_congr (e.subgroupMap M).toEquiv.symm

@[megatheorem_corollary]
private lemma natCard_HS_group : Nat.card SporadicName.HS.Group = 44352000 := by
  change Nat.card (CFSGIndex.sporadic .HS).Group = 44352000
  rw [CFSGIndex.natCard_group_eq_expectedOrder (.sporadic .HS),
    CFSGIndex.expectedOrder_sporadic, SporadicName.expectedOrder_HS]; norm_num

@[megatheorem_corollary]
private lemma finite_HS_group : Finite SporadicName.HS.Group :=
  (Nat.card_pos_iff.mp (by rw [natCard_HS_group]; decide)).2

@[megatheorem_corollary]
private lemma natCard_Co3_group : Nat.card SporadicName.Co3.Group = 495766656000 := by
  change Nat.card (CFSGIndex.sporadic .Co3).Group = 495766656000
  rw [CFSGIndex.natCard_group_eq_expectedOrder (.sporadic .Co3),
    CFSGIndex.expectedOrder_sporadic, SporadicName.expectedOrder_Co3]; norm_num

@[megatheorem_corollary]
private lemma finite_Co3_group : Finite SporadicName.Co3.Group :=
  (Nat.card_pos_iff.mp (by rw [natCard_Co3_group]; decide)).2

private lemma isCoatom_of_unique_maximal_mul {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hHne : H ≠ ⊤)
    (huniq : ∀ K : Subgroup G, IsCoatom K →
      Nat.card H ∣ Nat.card K → Nat.card K = Nat.card H) : IsCoatom H := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G ↦ (K : Set G)) SetLike.coe_injective
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  let S : Finset (Subgroup G) := Finset.univ.filter fun K ↦ H ≤ K ∧ K ≠ ⊤
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image S (fun L ↦ Nat.card L)
    ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, le_rfl, hHne⟩⟩
  obtain ⟨-, hHK, hKne⟩ := Finset.mem_filter.mp hKmem
  have hK : IsCoatom K := ⟨hKne, fun L hKL ↦ by
    by_contra hLne
    have hle := hKmax L (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hHK.trans hKL.le, hLne⟩)
    have hlt : Nat.card K < Nat.card L := by
      change Nat.card (K : Set G) < Nat.card (L : Set G)
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hKL) (Set.toFinite _)
    omega⟩
  have hdvd : Nat.card H ∣ Nat.card K := by
    have heq : Nat.card (H.subgroupOf K) = Nat.card H := Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, hHK x.2⟩, x.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← heq]; exact Subgroup.card_subgroup_dvd_card (H.subgroupOf K)
  have hcard := huniq K hK hdvd
  have hnc : (K : Set G).ncard ≤ (H : Set G).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact le_of_eq hcard
  have hEq : H = K := SetLike.ext' (Set.eq_of_subset_of_ncard_le
    (SetLike.coe_subset_coe.mpr hHK) hnc (Set.toFinite _))
  exact hEq ▸ hK

private lemma natCard_centralizer_congr_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (x : G₁) :
    Nat.card (Subgroup.centralizer ({e x} : Set G₂)) =
      Nat.card (Subgroup.centralizer ({x} : Set G₁)) :=
  Nat.card_congr
    { toFun := fun y ↦ ⟨e.symm y.1, by
        simpa [Subgroup.mem_centralizer_singleton_iff] using
          (Subgroup.mem_centralizer_singleton_iff.mp y.2).map e.symm.toMonoidHom⟩
      invFun := fun y ↦ ⟨e y.1, by
        simpa [Subgroup.mem_centralizer_singleton_iff] using
          (Subgroup.mem_centralizer_singleton_iff.mp y.2).map e.toMonoidHom⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1) }

private lemma natCard_comm_orderThree_congr_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (x : G₁) :
    Nat.card {y : G₂ // y * e x = e x * y ∧ orderOf y = 3} =
      Nat.card {y : G₁ // y * x = x * y ∧ orderOf y = 3} :=
  Nat.card_congr
    { toFun := fun y ↦ ⟨e.symm y.1, ⟨e.injective (by simpa [map_mul] using y.2.1),
        by rw [MulEquiv.orderOf_eq]; exact y.2.2⟩⟩
      invFun := fun y ↦ ⟨e y.1, ⟨by simpa [map_mul] using congrArg e y.2.1,
        by rw [MulEquiv.orderOf_eq]; exact y.2.2⟩⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1) }

private lemma finite_outAut {G : Type*} [Group G] [Finite G] : Finite (MulAut.OutAut G) := by
  have : Finite (MulAut G) :=
    Finite.of_injective (fun f : MulAut G ↦ (f : G → G)) fun _ _ h ↦ MulEquiv.ext (congrFun h)
  exact Quotient.finite _

/-- **Magliveras Maximal Subgroup Order Classification for $\mathrm{HS}$**: every maximal subgroup
$M < \mathrm{SporadicName.HS.Group}$ (`IsCoatom M`) has cardinality $|M|$ in
`PaperLib.Subgroup.maximalSubgroupOrdersHS`.

References: S. S. Magliveras, *The subgroup structure of the Higman–Sims simple group*, Bull.
Amer. Math. Soc. **77** (1971), 535–539; J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker,
and R. A. Wilson, *Atlas of Finite Groups*, Oxford Univ. Press (1985), p. 80. -/
@[megatheorem_corollary]
theorem magliveras_maximal_order_HS (M : Subgroup SporadicName.HS.Group) (hM : IsCoatom M) :
    Nat.card M ∈ maximalSubgroupOrdersHS := by
  obtain ⟨rep, _, hrep, hall, _⟩ := PaperLib.SporadicMaximal.magliveras_maximalSubgroups_HS
  obtain ⟨c, g, rfl⟩ := hall M hM
  rw [natCard_map_mulEquiv, (hrep c).2.1]
  cases c <;> decide

@[megatheorem_corollary]
private lemma isCoatom_of_natCard_252000_HS (H0 : Subgroup SporadicName.HS.Group)
    (hH0 : Nat.card H0 = 252000) : IsCoatom H0 := by
  have : Finite SporadicName.HS.Group := finite_HS_group
  refine isCoatom_of_unique_maximal_mul (fun htop ↦ absurd
    (by rw [htop, Subgroup.card_top, natCard_HS_group] : Nat.card H0 = 44352000) (by omega))
    fun K hK hdvd ↦ ?_
  have hKmem := mem_maximalSubgroupOrdersHS_iff.mp (magliveras_maximal_order_HS K hK)
  rw [hH0] at hdvd ⊢
  rcases hKmem with h | h | h | h | h | h | h | h | h <;> rw [h] at hdvd ⊢
  all_goals exact absurd hdvd (by decide)

/-- **Magliveras Degree-$176$ Orbit-Size Classification for $\mathrm{HS}$**: relative to any
subgroup $H_0 < \mathrm{SporadicName.HS.Group}$ of order $252{,}000$ (index $176$), every maximal
subgroup $M < \mathrm{SporadicName.HS.Group}$ (`IsCoatom M`) has `(Nat.card M, sorted coset-orbit
sizes)` in `PaperLib.Subgroup.maximalOrderCosetOrbitSizesHS`.

References: S. S. Magliveras, *The subgroup structure of the Higman–Sims simple group*, Bull.
Amer. Math. Soc. **77** (1971), 535–539; J. H. Conway et al., *Atlas of Finite Groups*, Oxford
Univ. Press (1985), p. 80. -/
@[megatheorem_corollary]
theorem magliveras_maximal_cosetOrbitSizes_HS
    (H0 M : Subgroup SporadicName.HS.Group) (hH0 : Nat.card H0 = 252000) (hM : IsCoatom M) :
    (Nat.card M, (cosetOrbitSizeMultiset M H0).sort (· ≤ ·)) ∈
      maximalOrderCosetOrbitSizesHS := by
  have : Finite SporadicName.HS.Group := finite_HS_group
  obtain ⟨rep, α, hrep, hall, hα⟩ := PaperLib.SporadicMaximal.magliveras_maximalSubgroups_HS
  obtain ⟨c0, g0, rfl⟩ := hall H0 (isCoatom_of_natCard_252000_HS H0 hH0)
  have hc0 : c0.order = 252000 := by
    rw [← (hrep c0).2.1, ← natCard_map_mulEquiv (MulAut.conj g0) (rep c0)]; exact hH0
  have hc0_cases : c0 = .U3_5_2_A ∨ c0 = .U3_5_2_B := by
    cases c0 <;> simp [PaperLib.SporadicMaximal.MaximalClassHS.order] at hc0 ⊢
  rcases hc0_cases with rfl | rfl
  · obtain ⟨c, g, rfl⟩ := hall M hM
    rw [natCard_map_mulEquiv, (hrep c).2.1, cosetOrbitSizeMultiset_conj_right,
      cosetOrbitSizeMultiset_conj_left, (hrep c).2.2.1]
    exact (PaperLib.SporadicMaximal.maximalClassHS_order_and_orbitSizes_consistent c).1
  · obtain ⟨gα, hgα⟩ := hα
    obtain ⟨c, g, hMeq⟩ := hall (M.map α.symm.toMonoidHom) (isCoatom_map_mulEquiv α.symm hM)
    have hMα : (M.map α.symm.toMonoidHom).map α.toMonoidHom = M := by
      rw [subgroup_map_mulAut_comp, show α * α.symm = 1 from mul_inv_cancel α]
      exact Subgroup.map_id M
    have horb : cosetOrbitSizeMultiset M ((rep .U3_5_2_B).map (MulAut.conj g0).toMonoidHom) =
        cosetOrbitSizeMultiset (rep c) (rep .U3_5_2_A) := by
      rw [cosetOrbitSizeMultiset_conj_right, ← cosetOrbitSizeMultiset_conj_right M _ gα,
        ← hgα, ← hMα, cosetOrbitSizeMultiset_congr_mulEquiv α, hMeq,
        cosetOrbitSizeMultiset_conj_left]
    have hcardM : Nat.card M = c.order := by
      rw [← natCard_map_mulEquiv α.symm M, hMeq, natCard_map_mulEquiv, (hrep c).2.1]
    rw [hcardM, horb, (hrep c).2.2.1]
    exact (PaperLib.SporadicMaximal.maximalClassHS_order_and_orbitSizes_consistent c).1

@[megatheorem_corollary]
private lemma isCoatom_of_natCard_443520_HS (H0 : Subgroup SporadicName.HS.Group)
    (hH0 : Nat.card H0 = 443520) : IsCoatom H0 := by
  have : Finite SporadicName.HS.Group := finite_HS_group
  refine isCoatom_of_unique_maximal_mul (fun htop ↦ absurd
    (by rw [htop, Subgroup.card_top, natCard_HS_group] : Nat.card H0 = 44352000) (by omega))
    fun K hK hdvd ↦ ?_
  have hKmem := mem_maximalSubgroupOrdersHS_iff.mp (magliveras_maximal_order_HS K hK)
  have hle : 443520 ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos (hH0 ▸ hdvd); omega

/-- **Magliveras Maximal Subgroup Structural Invariants for $\mathrm{HS}$**:
(1) every index-$100$ subgroup of `TauCeti.Sporadic.HS` fixes a point in `Fin 100`;
(2) every maximal subgroup of $\mathrm{HS}$ of order $252{,}000$ ($\mathrm{U}_3(5){:}2$) contains no
element of order $15$; and
(3) every maximal subgroup of $\mathrm{HS}$ of order $40{,}320$ ($S_8$ or $\mathrm{L}_3(4){:}2_1$)
or $11{,}520$ ($2^4.S_6$) has involution centralizers of order strictly less than $2{,}880$.

References: S. S. Magliveras, *The subgroup structure of the Higman–Sims simple group*, Bull.
Amer. Math. Soc. **77** (1971), 535–539; J. H. Conway et al., *Atlas of Finite Groups*, Oxford
Univ. Press (1985), p. 80. -/
@[megatheorem_corollary]
theorem magliveras_maximal_invariants_HS :
    (∀ K : Subgroup Sporadic.HS, Nat.card K = 443520 →
        ∃ x : Fin 100, K ≤ MulAction.stabilizer Sporadic.HS x) ∧
    (∀ (K : Subgroup SporadicName.HS.Group), IsCoatom K → Nat.card K = 252000 →
        ∀ x : K, orderOf x ≠ 15) ∧
    (∀ (K : Subgroup SporadicName.HS.Group), IsCoatom K →
        (Nat.card K = 40320 ∨ Nat.card K = 11520) →
        ∀ x : K, orderOf x = 2 → Nat.card (Subgroup.centralizer ({x} : Set K)) < 2880) := by
  have : Finite SporadicName.HS.Group := finite_HS_group
  obtain ⟨rep, _, hrep, hall, _⟩ := PaperLib.SporadicMaximal.magliveras_maximalSubgroups_HS
  refine ⟨?_, ?_, ?_⟩
  · intro K hKcard
    classical
    obtain ⟨f, hfsurj⟩ := Sporadic.exists_surjective_HS
    have : Fintype SporadicName.HS.Group := Fintype.ofFinite _
    have : Fintype Sporadic.HS := Fintype.ofFinite _
    have hcard_eq : Fintype.card SporadicName.HS.Group = Fintype.card Sporadic.HS := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        natCard_HS_group, Sporadic.card_HS]
    let e : SporadicName.HS.Group ≃* Sporadic.HS := MulEquiv.ofBijective f
      ⟨(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mpr hfsurj,
        hfsurj⟩
    let M₀ : Subgroup Sporadic.HS := MulAction.stabilizer Sporadic.HS (0 : Fin 100)
    have hM₀card : Nat.card M₀ = 443520 := by
      have : Fintype (MulAction.orbit Sporadic.HS (0 : Fin 100)) := Fintype.ofFinite _
      have hmul : Nat.card ↥(MulAction.orbit Sporadic.HS (0 : Fin 100)) * Nat.card M₀ =
          Nat.card Sporadic.HS := by
        simpa only [Nat.card_eq_fintype_card] using
          MulAction.card_orbit_mul_card_stabilizer_eq_card_group Sporadic.HS (0 : Fin 100)
      rw [Nat.card_coe_set_eq, MulAction.orbit_eq_univ, Set.ncard_univ, Nat.card_fin,
        Sporadic.card_HS] at hmul; omega
    have hK'card : Nat.card (K.map e.symm.toMonoidHom) = 443520 := by
      rw [natCard_map_mulEquiv, hKcard]
    have hM₀'card : Nat.card (M₀.map e.symm.toMonoidHom) = 443520 := by
      rw [natCard_map_mulEquiv, hM₀card]
    obtain ⟨cK, gK, hgK⟩ := hall _ (isCoatom_of_natCard_443520_HS _ hK'card)
    obtain ⟨cM, gM, hgM⟩ := hall _ (isCoatom_of_natCard_443520_HS _ hM₀'card)
    have hcK : cK = .M22 := by
      have h := (hrep cK).2.1
      rw [← natCard_map_mulEquiv (MulAut.conj gK) (rep cK), ← hgK, hK'card] at h
      cases cK <;> simp [PaperLib.SporadicMaximal.MaximalClassHS.order] at h ⊢
    have hcM : cM = .M22 := by
      have h := (hrep cM).2.1
      rw [← natCard_map_mulEquiv (MulAut.conj gM) (rep cM), ← hgM, hM₀'card] at h
      cases cM <;> simp [PaperLib.SporadicMaximal.MaximalClassHS.order] at h ⊢
    subst hcK; subst hcM
    let g : Sporadic.HS := e (gK * gM⁻¹)
    refine ⟨g • (0 : Fin 100), fun k hk ↦ ?_⟩
    obtain ⟨r, hr, hrgK⟩ : e.symm k ∈ (rep .M22).map (MulAut.conj gK).toMonoidHom :=
      hgK ▸ ⟨k, hk, rfl⟩
    obtain ⟨m, hm, hm_eq⟩ : gM * r * gM⁻¹ ∈ M₀.map e.symm.toMonoidHom :=
      hgM ▸ ⟨r, hr, rfl⟩
    have hk_eq : k = g * m * g⁻¹ := e.symm.injective (by
      have h1 : e.symm k = gK * r * gK⁻¹ := by simpa [MulAut.conj_apply] using hrgK.symm
      have h2 : e.symm m = gM * r * gM⁻¹ := hm_eq
      rw [map_mul, map_mul, map_inv, h1, h2, e.symm_apply_apply]; group)
    change k • (g • (0 : Fin 100)) = g • (0 : Fin 100)
    rw [hk_eq, mul_smul, mul_smul, inv_smul_smul, hm]
  · intro K hK hKcard x
    obtain ⟨c, g, rfl⟩ := hall K hK
    have hc : c.order = 252000 := by
      rw [← (hrep c).2.1, ← natCard_map_mulEquiv (MulAut.conj g) (rep c)]; exact hKcard
    have hc_cases : c = .U3_5_2_A ∨ c = .U3_5_2_B := by
      cases c <;> simp [PaperLib.SporadicMaximal.MaximalClassHS.order] at hc ⊢
    let φ : ((rep c).map (MulAut.conj g).toMonoidHom) ≃* rep c :=
      ((MulAut.conj g).subgroupMap (rep c)).symm
    rw [← MulEquiv.orderOf_eq φ x]
    rcases hc_cases with rfl | rfl
    · obtain ⟨N, hidx, ⟨e⟩⟩ := (hrep .U3_5_2_A).2.2.2
      exact PaperLib.SporadicMaximal.orderOf_ne_fifteen_of_index_two_psu3_5 N hidx e (φ x)
    · obtain ⟨N, hidx, ⟨e⟩⟩ := (hrep .U3_5_2_B).2.2.2
      exact PaperLib.SporadicMaximal.orderOf_ne_fifteen_of_index_two_psu3_5 N hidx e (φ x)
  · intro K hK hKcard x hx
    obtain ⟨c, g, rfl⟩ := hall K hK
    have hc : c.order = 40320 ∨ c.order = 11520 := by
      rw [← (hrep c).2.1, ← natCard_map_mulEquiv (MulAut.conj g) (rep c)]; exact hKcard
    have hc_cases : c = .L3_4_2_1 ∨ c = .S8 ∨ c = .Two4_S6 := by
      cases c <;> simp [PaperLib.SporadicMaximal.MaximalClassHS.order] at hc ⊢
    let φ : ((rep c).map (MulAut.conj g).toMonoidHom) ≃* rep c :=
      ((MulAut.conj g).subgroupMap (rep c)).symm
    have hx' : orderOf (φ x) = 2 := by rw [MulEquiv.orderOf_eq]; exact hx
    rw [← natCard_centralizer_congr_mulEquiv φ x]
    rcases hc_cases with rfl | rfl | rfl
    · obtain ⟨e⟩ := (hrep .L3_4_2_1).2.2.2
      rw [← natCard_centralizer_congr_mulEquiv e (φ x)]
      exact Nat.lt_of_le_of_lt (PaperLib.SporadicMaximal.natCard_centralizer_le_144_L3FourExt2
        (e (φ x)) (by rw [MulEquiv.orderOf_eq]; exact hx')) (by decide)
    · obtain ⟨e⟩ := (hrep .S8).2.2.2
      rw [← natCard_centralizer_congr_mulEquiv e (φ x)]
      exact PaperLib.SporadicMaximal.natCard_centralizer_lt_2880_perm_fin_eight (e (φ x))
        (by rw [MulEquiv.orderOf_eq]; exact hx')
    · exact PaperLib.SporadicMaximal.natCard_centralizer_lt_2880_of_isExtTwoFourS6
        (hrep .Two4_S6).2.2.2 (φ x) hx'

/-- **Outer Automorphism Conjugacy Action on Index-$176$ Subgroups of $\mathrm{HS}$**: the outer
automorphism group $\mathrm{Out}(\mathrm{HS}) \cong C_2$ interchanges the two conjugacy classes
of subgroups of order $252{,}000$ ($\mathrm{U}_3(5){:}2$), so every automorphism of $\mathrm{HS}$
mapping a subgroup of order $252{,}000$ into its own conjugacy class is inner.

References: S. S. Magliveras, *The subgroup structure of the Higman–Sims simple group*, Bull.
Amer. Math. Soc. **77** (1971), 535–539; J. H. Conway et al., *Atlas of Finite Groups*, Oxford
Univ. Press (1985), p. 80. -/
@[megatheorem_corollary]
theorem magliveras_outAut_252000_HS (H0 : Subgroup SporadicName.HS.Group)
    (hH0 : Nat.card H0 = 252000) (phi : MulAut SporadicName.HS.Group)
    (hconj : ∃ g : SporadicName.HS.Group,
      H0.map phi.toMonoidHom = H0.map (MulAut.conj g).toMonoidHom) :
    MulAut.outAutMk SporadicName.HS.Group phi = 1 := by
  classical
  have : Finite SporadicName.HS.Group := finite_HS_group
  have : Finite (MulAut.OutAut SporadicName.HS.Group) := finite_outAut
  have : Fintype (MulAut.OutAut SporadicName.HS.Group) := Fintype.ofFinite _
  obtain ⟨rep, α, hrep, hall, gα, hgα⟩ :=
    PaperLib.SporadicMaximal.magliveras_maximalSubgroups_HS
  have hAB_not_conj : ∀ g : SporadicName.HS.Group,
      (rep .U3_5_2_A).map (MulAut.conj g).toMonoidHom ≠ rep .U3_5_2_B := fun g heq ↦ by
    have h2 := (hrep .U3_5_2_B).2.2.1
    rw [← heq, cosetOrbitSizeMultiset_conj_left, (hrep .U3_5_2_A).2.2.1] at h2
    exact absurd h2 (by decide)
  have hconj_eq : ∀ {A B : Subgroup SporadicName.HS.Group} {g₁ g₂ : SporadicName.HS.Group},
      A.map (MulAut.conj g₁).toMonoidHom = B.map (MulAut.conj g₂).toMonoidHom →
      A.map (MulAut.conj (g₂⁻¹ * g₁)).toMonoidHom = B := fun {A B g₁ g₂} h ↦ by
    have h' := congrArg (Subgroup.map (MulAut.conj g₂⁻¹).toMonoidHom) h
    rw [subgroup_map_mulAut_comp, subgroup_map_mulAut_comp, ← map_mul, ← map_mul,
      inv_mul_cancel, map_one] at h'
    exact h'.trans (Subgroup.map_id B)
  have hinner_of_out : ∀ β : MulAut SporadicName.HS.Group,
      MulAut.outAutMk SporadicName.HS.Group β = 1 → ∃ k, MulAut.conj k = β := fun β h1 ↦ by
    have hmem : β ∈ MulAut.innerAut SporadicName.HS.Group := by
      rw [← MulAut.ker_outAutMk]; exact h1
    exact MulAut.mem_innerAut_iff.mp hmem
  have hα_ne : MulAut.outAutMk SporadicName.HS.Group α ≠ 1 := fun h1 ↦ by
    obtain ⟨k, hk⟩ := hinner_of_out α h1
    rw [← hk] at hgα; exact hAB_not_conj _ (hconj_eq hgα)
  have houtCard : Fintype.card (MulAut.OutAut SporadicName.HS.Group) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact PaperLib.SporadicMaximal.atlas_natCard_outAut_sporadic .HS
  have hout_cases : ∀ y : MulAut.OutAut SporadicName.HS.Group,
      y = 1 ∨ y = MulAut.outAutMk SporadicName.HS.Group α := fun y ↦ by
    let S : Finset (MulAut.OutAut SporadicName.HS.Group) :=
      {1, MulAut.outAutMk SporadicName.HS.Group α}
    have hScard : S.card = Fintype.card (MulAut.OutAut SporadicName.HS.Group) := by
      rw [houtCard, Finset.card_pair hα_ne.symm]
    have hy : y ∈ S := by rw [Finset.eq_univ_of_card S hScard]; exact Finset.mem_univ y
    simpa [S] using hy
  rcases hout_cases (MulAut.outAutMk SporadicName.HS.Group phi) with h1 | hphi_eq
  · exact h1
  · exfalso
    obtain ⟨h, hphi_apply⟩ := MulAut.outAutMk_eq_iff.mp hphi_eq.symm
    have hphi_eq_aut : phi = MulAut.conj h * α := MulEquiv.ext hphi_apply
    obtain ⟨gconj, hgconj⟩ := hconj
    obtain ⟨c0, g0, rfl⟩ := hall H0 (isCoatom_of_natCard_252000_HS H0 hH0)
    have hc0 : c0.order = 252000 := by
      rw [← (hrep c0).2.1, ← natCard_map_mulEquiv (MulAut.conj g0) (rep c0)]; exact hH0
    have hc0_cases : c0 = .U3_5_2_A ∨ c0 = .U3_5_2_B := by
      cases c0 <;> simp [PaperLib.SporadicMaximal.MaximalClassHS.order] at hc0 ⊢
    have hcomm_conj : ∀ (β : MulAut SporadicName.HS.Group) (g : SporadicName.HS.Group),
        β * MulAut.conj g = MulAut.conj (β g) * β := fun β g ↦
      MulEquiv.ext fun x ↦ by simp [MulAut.conj_apply]
    rcases hc0_cases with rfl | rfl
    · rw [hphi_eq_aut, subgroup_map_mulAut_comp, subgroup_map_mulAut_comp, mul_assoc,
        hcomm_conj α g0, ← mul_assoc, ← subgroup_map_mulAut_comp, hgα,
        subgroup_map_mulAut_comp, ← map_mul, ← map_mul, ← map_mul] at hgconj
      exact hAB_not_conj _ (hconj_eq hgconj.symm)
    · have hα2 : MulAut.outAutMk SporadicName.HS.Group (α * α) = 1 := by
        rw [map_mul, ← pow_two, ← houtCard]; exact pow_card_eq_one
      obtain ⟨k, hk⟩ := hinner_of_out (α * α) hα2
      have hB_map : (rep .U3_5_2_B).map α.toMonoidHom =
          (rep .U3_5_2_A).map (MulAut.conj ((α gα)⁻¹ * k)).toMonoidHom := by
        have hstep := congrArg (Subgroup.map α.toMonoidHom) hgα.symm
        rw [subgroup_map_mulAut_comp, subgroup_map_mulAut_comp, hcomm_conj α gα,
          ← subgroup_map_mulAut_comp, ← hk] at hstep
        exact (hconj_eq hstep.symm).symm
      rw [hphi_eq_aut, subgroup_map_mulAut_comp, subgroup_map_mulAut_comp, mul_assoc,
        hcomm_conj α g0, ← mul_assoc, ← subgroup_map_mulAut_comp, hB_map,
        subgroup_map_mulAut_comp, ← map_mul, ← map_mul, ← map_mul] at hgconj
      exact hAB_not_conj _ (hconj_eq hgconj)

/-- **Finkelstein Maximal Subgroup Order Classification for $\mathrm{Co}_3$**: every maximal
subgroup $M < \mathrm{SporadicName.Co3.Group}$ (`IsCoatom M`) has cardinality $|M|$ in
`PaperLib.Subgroup.maximalSubgroupOrdersCo3`.

References: L. Finkelstein, *The maximal subgroups of Conway's group $C_3$ and McLaughlin's group*,
J. Algebra **25** (1973), 58–89; J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and
R. A. Wilson, *Atlas of Finite Groups*, Oxford Univ. Press (1985), p. 134. -/
@[megatheorem_corollary]
theorem finkelstein_maximal_order_Co3 (M : Subgroup SporadicName.Co3.Group) (hM : IsCoatom M) :
    Nat.card M ∈ maximalSubgroupOrdersCo3 := by
  obtain ⟨rep, hrep, hall⟩ := PaperLib.SporadicMaximal.finkelstein_maximalSubgroups_Co3
  obtain ⟨c, g, rfl⟩ := hall M hM
  rw [natCard_map_mulEquiv, (hrep c).2.1]
  cases c <;> decide

@[megatheorem_corollary]
private lemma isCoatom_of_natCard_1796256000_Co3 (H0 : Subgroup SporadicName.Co3.Group)
    (hH0 : Nat.card H0 = 1796256000) : IsCoatom H0 := by
  have : Finite SporadicName.Co3.Group := finite_Co3_group
  refine isCoatom_of_unique_maximal_mul (fun htop ↦ absurd
    (by rw [htop, Subgroup.card_top, natCard_Co3_group] : Nat.card H0 = 495766656000) (by omega))
    fun K hK hdvd ↦ ?_
  have hKmem := mem_maximalSubgroupOrdersCo3_iff.mp (finkelstein_maximal_order_Co3 K hK)
  have hle : 1796256000 ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos (hH0 ▸ hdvd); omega

/-- **Finkelstein Degree-$276$ Orbit-Size Classification for $\mathrm{Co}_3$**: relative to any
subgroup $H_0 < \mathrm{SporadicName.Co3.Group}$ of order $1{,}796{,}256{,}000$ (index $276$),
every maximal subgroup $M < \mathrm{SporadicName.Co3.Group}$ (`IsCoatom M`) has `(Nat.card M,
sorted coset-orbit sizes)` in `PaperLib.Subgroup.maximalOrderCosetOrbitSizesCo3`.

References: L. Finkelstein, *The maximal subgroups of Conway's group $C_3$ and McLaughlin's group*,
J. Algebra **25** (1973), 58–89; J. H. Conway et al., *Atlas of Finite Groups*, Oxford Univ. Press
(1985), p. 134. -/
@[megatheorem_corollary]
theorem finkelstein_maximal_cosetOrbitSizes_Co3
    (H0 M : Subgroup SporadicName.Co3.Group) (hH0 : Nat.card H0 = 1796256000)
    (hM : IsCoatom M) :
    (Nat.card M, (cosetOrbitSizeMultiset M H0).sort (· ≤ ·)) ∈
      maximalOrderCosetOrbitSizesCo3 := by
  have : Finite SporadicName.Co3.Group := finite_Co3_group
  obtain ⟨rep, hrep, hall⟩ := PaperLib.SporadicMaximal.finkelstein_maximalSubgroups_Co3
  obtain ⟨c0, g0, rfl⟩ := hall H0 (isCoatom_of_natCard_1796256000_Co3 H0 hH0)
  have hc0 : c0 = .McL_2 := by
    have h := (hrep c0).2.1
    rw [← natCard_map_mulEquiv (MulAut.conj g0) (rep c0), hH0] at h
    cases c0 <;> simp [PaperLib.SporadicMaximal.MaximalClassCo3.order] at h ⊢
  subst hc0
  obtain ⟨c, g, rfl⟩ := hall M hM
  rw [natCard_map_mulEquiv, (hrep c).2.1, cosetOrbitSizeMultiset_conj_right,
    cosetOrbitSizeMultiset_conj_left, (hrep c).2.2.1]
  exact (PaperLib.SporadicMaximal.maximalClassCo3_order_and_orbitSizes_consistent c).1

/-- **Finkelstein $5$-Centralizer Structure in $2.\mathrm{S}_6(2) < \mathrm{Co}_3$**: in any
maximal subgroup $K < \mathrm{SporadicName.Co3.Group}$ of order $2{,}903{,}040$
($2.\mathrm{S}_6(2)$), every element $x \in K$ of order $5$ commutes with at most $2$ elements of
$K$ of order $3$ (in contrast to $8$ in $A_4 \times S_5$, excluding
$A_4 \times S_5 \le 2.\mathrm{S}_6(2)$).

References: L. Finkelstein, *The maximal subgroups of Conway's group $C_3$ and McLaughlin's group*,
J. Algebra **25** (1973), 58–89; J. H. Conway et al., *Atlas of Finite Groups*, Oxford Univ. Press
(1985), pp. 46, 134. -/
@[megatheorem_corollary]
theorem finkelstein_2S6_2_fiveCentralizer_Co3 (K : Subgroup SporadicName.Co3.Group)
    (hK : IsCoatom K) (hcard : Nat.card K = 2903040) (x : K) (hx : orderOf x = 5) :
    Nat.card {y : K // y * x = x * y ∧ orderOf y = 3} ≤ 2 := by
  have : Finite SporadicName.Co3.Group := finite_Co3_group
  obtain ⟨rep, hrep, hall⟩ := PaperLib.SporadicMaximal.finkelstein_maximalSubgroups_Co3
  obtain ⟨c, g, rfl⟩ := hall K hK
  have hc : c = .Two_S6_2 := by
    have h := (hrep c).2.1
    rw [← natCard_map_mulEquiv (MulAut.conj g) (rep c), hcard] at h
    cases c <;> simp [PaperLib.SporadicMaximal.MaximalClassCo3.order] at h ⊢
  subst hc
  let φ : ((rep .Two_S6_2).map (MulAut.conj g).toMonoidHom) ≃* rep .Two_S6_2 :=
    ((MulAut.conj g).subgroupMap (rep .Two_S6_2)).symm
  rw [← natCard_comm_orderThree_congr_mulEquiv φ x]
  exact PaperLib.SporadicMaximal.natCard_comm_orderThree_le_two_of_isCentralExtTwoSp6_2
    (hrep .Two_S6_2).2.2.2 (φ x) (by rw [MulEquiv.orderOf_eq]; exact hx)

/-- **Trivial Outer Automorphism Group of $\mathrm{Co}_3$**: $\mathrm{Out}(\mathrm{Co}_3) = 1$,
every automorphism of `SporadicName.Co3.Group` is inner.

References: L. Finkelstein, *The maximal subgroups of Conway's group $C_3$ and McLaughlin's group*,
J. Algebra **25** (1973), 58–89; J. H. Conway et al., *Atlas of Finite Groups*, Oxford Univ. Press
(1985), p. 134. -/
@[megatheorem_corollary]
theorem atlas_outAut_Co3 : Subsingleton (MulAut.OutAut SporadicName.Co3.Group) := by
  have : Finite SporadicName.Co3.Group := finite_Co3_group
  have : Finite (MulAut.OutAut SporadicName.Co3.Group) := finite_outAut
  have h1 : Nat.card (MulAut.OutAut SporadicName.Co3.Group) = 1 :=
    PaperLib.SporadicMaximal.atlas_natCard_outAut_sporadic .Co3
  exact Finite.card_le_one_iff_subsingleton.mp (by omega)

/-- Isomorphism-invariant transport of Magliveras's theorem: for any group $G$ isomorphic to
`SporadicName.HS.Group`, every maximal subgroup $M < G$ satisfies
`Nat.card M ∈ PaperLib.Subgroup.maximalSubgroupOrdersHS`. -/
@[megatheorem_corollary]
theorem maximal_order_of_mulEquiv_HS {G : Type u} [Group G] (e : G ≃* SporadicName.HS.Group)
    {M : Subgroup G} (hM : IsCoatom M) :
    Nat.card M ∈ maximalSubgroupOrdersHS := by
  rw [← natCard_map_mulEquiv e M]
  exact magliveras_maximal_order_HS _ (isCoatom_map_mulEquiv e hM)

/-- Isomorphism-invariant transport of Finkelstein's theorem: for any group $G$ isomorphic to
`SporadicName.Co3.Group`, every maximal subgroup $M < G$ satisfies
`Nat.card M ∈ PaperLib.Subgroup.maximalSubgroupOrdersCo3`. -/
@[megatheorem_corollary]
theorem maximal_order_of_mulEquiv_Co3 {G : Type u} [Group G] (e : G ≃* SporadicName.Co3.Group)
    {M : Subgroup G} (hM : IsCoatom M) :
    Nat.card M ∈ maximalSubgroupOrdersCo3 := by
  rw [← natCard_map_mulEquiv e M]
  exact finkelstein_maximal_order_Co3 _ (isCoatom_map_mulEquiv e hM)

/-- Every maximal subgroup of any group $G \simeq^* \mathrm{SporadicName.HS.Group}$ has order at
least $1{,}200$. -/
@[megatheorem_corollary]
theorem thousand_two_hundred_le_natCard_maximal_HS {G : Type u} [Group G]
    (e : G ≃* SporadicName.HS.Group) {M : Subgroup G} (hM : IsCoatom M) :
    1200 ≤ Nat.card M := by
  have hmem := maximal_order_of_mulEquiv_HS e hM
  rw [mem_maximalSubgroupOrdersHS_iff] at hmem; omega

/-- Every maximal subgroup of any group $G \simeq^* \mathrm{SporadicName.Co3.Group}$ has order at
least $1{,}440$. -/
@[megatheorem_corollary]
theorem thousand_four_hundred_forty_le_natCard_maximal_Co3 {G : Type u} [Group G]
    (e : G ≃* SporadicName.Co3.Group) {M : Subgroup G} (hM : IsCoatom M) :
    1440 ≤ Nat.card M := by
  have hmem := maximal_order_of_mulEquiv_Co3 e hM
  rw [mem_maximalSubgroupOrdersCo3_iff] at hmem; omega

private lemma orbitSizes_via_stabilizer {G H : Type*} [Group G] [Finite G] [Group H]
    (e : G ≃* H) {Ω : Type*} [MulAction G Ω] [MulAction.IsPretransitive G Ω] [Finite Ω]
    (hΩpos : 0 < Nat.card Ω) (M : Subgroup G) :
    ∃ H0 : Subgroup H,
      Nat.card Ω * Nat.card H0 = Nat.card H ∧
      actionOrbitSizeMultiset M Ω = cosetOrbitSizeMultiset (M.map e.toMonoidHom) H0 := by
  classical
  obtain ⟨ω₀⟩ := (Nat.card_pos_iff.mp hΩpos).1
  have : Fintype G := Fintype.ofFinite _
  have : Fintype (MulAction.orbit G ω₀) := Fintype.ofFinite _
  have : Finite H := Finite.of_equiv G e.toEquiv
  refine ⟨(MulAction.stabilizer G ω₀).map e.toMonoidHom, ?_, ?_⟩
  · rw [natCard_map_mulEquiv, ← Nat.card_congr e.toEquiv]
    have hmul : Nat.card (MulAction.orbit G ω₀) * Nat.card (MulAction.stabilizer G ω₀) =
        Nat.card G := by
      simpa only [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group G ω₀
    rwa [MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ] at hmul
  · rw [← cosetOrbitSizeMultiset_stabilizer_eq M ω₀,
      cosetOrbitSizeMultiset_congr_mulEquiv e M (MulAction.stabilizer G ω₀)]

/-- For any group $G$ isomorphic to `SporadicName.HS.Group` acting transitively on a $176$-point
set $\Omega$, every maximal subgroup $M < G$ has `(Nat.card M, sorted orbit sizes on Ω)` in
`PaperLib.Subgroup.maximalOrderCosetOrbitSizesHS`. -/
@[megatheorem_corollary]
theorem magliveras_maximal_orbitSizes_HS {G : Type u} [Group G] [Finite G]
    (e : G ≃* SporadicName.HS.Group) {Ω : Type*} [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] [Finite Ω] (hΩ : Nat.card Ω = 176)
    {M : Subgroup G} (hM : IsCoatom M) :
    (Nat.card M, (actionOrbitSizeMultiset M Ω).sort (· ≤ ·)) ∈
      maximalOrderCosetOrbitSizesHS := by
  obtain ⟨H0, hmul, heq⟩ := orbitSizes_via_stabilizer e (by rw [hΩ]; decide) M
  rw [hΩ, natCard_HS_group] at hmul
  rw [heq, ← natCard_map_mulEquiv e M]
  exact magliveras_maximal_cosetOrbitSizes_HS H0 _ (by omega) (isCoatom_map_mulEquiv e hM)

/-- For any group $G$ isomorphic to `SporadicName.Co3.Group` acting transitively on a $276$-point
set $\Omega$, every maximal subgroup $M < G$ has `(Nat.card M, sorted orbit sizes on Ω)` in
`PaperLib.Subgroup.maximalOrderCosetOrbitSizesCo3`. -/
@[megatheorem_corollary]
theorem finkelstein_maximal_orbitSizes_Co3 {G : Type u} [Group G] [Finite G]
    (e : G ≃* SporadicName.Co3.Group) {Ω : Type*} [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] [Finite Ω] (hΩ : Nat.card Ω = 276)
    {M : Subgroup G} (hM : IsCoatom M) :
    (Nat.card M, (actionOrbitSizeMultiset M Ω).sort (· ≤ ·)) ∈
      maximalOrderCosetOrbitSizesCo3 := by
  obtain ⟨H0, hmul, heq⟩ := orbitSizes_via_stabilizer e (by rw [hΩ]; decide) M
  rw [hΩ, natCard_Co3_group] at hmul
  rw [heq, ← natCard_map_mulEquiv e M]
  exact finkelstein_maximal_cosetOrbitSizes_Co3 H0 _ (by omega) (isCoatom_map_mulEquiv e hM)

end MegatheoremsAndCorollaries

section StandardLeanAxiomsWitnesses

/-- Under standard Lean axioms: every order in `PaperLib.Subgroup.maximalSubgroupOrdersHS` divides
`SporadicName.HS.expectedOrder = 44352000`. -/
theorem dvd_expectedOrder_HS_of_mem_maximalSubgroupOrdersHS {m : ℕ}
    (hm : m ∈ maximalSubgroupOrdersHS) :
    m ∣ SporadicName.HS.expectedOrder := by
  rw [mem_maximalSubgroupOrdersHS_iff] at hm
  rw [SporadicName.expectedOrder_HS]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Under standard Lean axioms: every order in `PaperLib.Subgroup.maximalSubgroupOrdersCo3`
divides `SporadicName.Co3.expectedOrder = 495766656000`. -/
theorem dvd_expectedOrder_Co3_of_mem_maximalSubgroupOrdersCo3 {m : ℕ}
    (hm : m ∈ maximalSubgroupOrdersCo3) :
    m ∣ SporadicName.Co3.expectedOrder := by
  rw [mem_maximalSubgroupOrdersCo3_iff] at hm
  rw [SporadicName.expectedOrder_Co3]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Under standard Lean axioms: every sorted orbit-size list in
`PaperLib.Subgroup.maximalOrderCosetOrbitSizesHS` sums to $176$ and its order lies in
`PaperLib.Subgroup.maximalSubgroupOrdersHS`. -/
theorem sum_mem_maximalOrderCosetOrbitSizesHS {p : ℕ × List ℕ}
    (hp : p ∈ maximalOrderCosetOrbitSizesHS) :
    p.1 ∈ maximalSubgroupOrdersHS ∧ p.2.sum = 176 := by
  rw [mem_maximalOrderCosetOrbitSizesHS_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

/-- Under standard Lean axioms: every sorted orbit-size list in
`PaperLib.Subgroup.maximalOrderCosetOrbitSizesCo3` sums to $276$ and its order lies in
`PaperLib.Subgroup.maximalSubgroupOrdersCo3`. -/
theorem sum_mem_maximalOrderCosetOrbitSizesCo3 {p : ℕ × List ℕ}
    (hp : p ∈ maximalOrderCosetOrbitSizesCo3) :
    p.1 ∈ maximalSubgroupOrdersCo3 ∧ p.2.sum = 276 := by
  rw [mem_maximalOrderCosetOrbitSizesCo3_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- Base-case witness under standard Lean axioms: in the transitive degree-$100$ ATLAS permutation
model `TauCeti.Sporadic.HS` (of proved order $44{,}352{,}000$), the point stabilizer of $0$ is a
proper subgroup of exact order $443{,}520 \in \mathrm{maximalSubgroupOrdersHS}$. -/
theorem natCard_stabilizer_HS_mem_maximalSubgroupOrdersHS :
    let M := MulAction.stabilizer Sporadic.HS (0 : Fin 100)
    M ≠ ⊤ ∧ Nat.card M = 443520 ∧ Nat.card M ∈ maximalSubgroupOrdersHS := by
  classical
  intro M
  have : Fintype Sporadic.HS := Fintype.ofFinite _
  have : Fintype (MulAction.orbit Sporadic.HS (0 : Fin 100)) := Fintype.ofFinite _
  have hmul : 100 * Nat.card M = 44352000 := by
    have h2 : Nat.card ↥(MulAction.orbit Sporadic.HS (0 : Fin 100)) * Nat.card M =
        Nat.card Sporadic.HS := by
      simpa only [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group Sporadic.HS (0 : Fin 100)
    rwa [Nat.card_coe_set_eq, MulAction.orbit_eq_univ, Set.ncard_univ, Nat.card_fin,
      Sporadic.card_HS] at h2
  have hcard : Nat.card M = 443520 := by omega
  have hne : M ≠ ⊤ := fun htop ↦ absurd
    (by rw [htop, Subgroup.card_top, Sporadic.card_HS] : Nat.card M = 44352000) (by omega)
  exact ⟨hne, hcard, by rw [hcard]; decide⟩

/-- Sharpness of maximality (`IsCoatom`) for $\mathrm{HS}$ under standard Lean axioms: the trivial
subgroup $\bot$ of any group $G$ has order $1 \notin \mathrm{maximalSubgroupOrdersHS}$. -/
theorem not_mem_maximalSubgroupOrdersHS_bot (G : Type*) [Group G] :
    Nat.card (⊥ : Subgroup G) ∉ maximalSubgroupOrdersHS := by rw [Subgroup.card_bot]; decide

/-- Sharpness of maximality (`IsCoatom`) for $\mathrm{Co}_3$ under standard Lean axioms: the trivial
subgroup $\bot$ of any group $G$ has order $1 \notin \mathrm{maximalSubgroupOrdersCo3}$. -/
theorem not_mem_maximalSubgroupOrdersCo3_bot (G : Type*) [Group G] :
    Nat.card (⊥ : Subgroup G) ∉ maximalSubgroupOrdersCo3 := by rw [Subgroup.card_bot]; decide

/-- Sharpness of the group-isomorphism hypothesis under standard Lean axioms: the simple group
$A_5$ possesses a maximal subgroup (`IsCoatom`) of order $12$, which lies in neither
`PaperLib.Subgroup.maximalSubgroupOrdersHS` nor `PaperLib.Subgroup.maximalSubgroupOrdersCo3`. -/
theorem exists_isCoatom_alternating_five_not_mem_maximalOrders :
    ∃ M : Subgroup (alternatingGroup (Fin 5)),
      IsCoatom M ∧ Nat.card M = 12 ∧
        Nat.card M ∉ maximalSubgroupOrdersHS ∧ Nat.card M ∉ maximalSubgroupOrdersCo3 := by
  classical
  let M := MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)
  have : Fintype (MulAction.orbit (alternatingGroup (Fin 5)) (0 : Fin 5)) := Fintype.ofFinite _
  have h3 : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 3 := by
    simpa only [Nat.card_fin] using alternatingGroup.isMultiplyPretransitive (Fin 5)
  have h2 : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := 3) (by decide) (by simp)
  have hprim : MulAction.IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) :=
    MulAction.isPreprimitive_of_is_two_pretransitive h2
  have hmax : IsCoatom M :=
    MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := alternatingGroup (Fin 5)) 0
  have hmul : 5 * Nat.card M = 60 := by
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (alternatingGroup (Fin 5)) (0 : Fin 5)
    have horb : Fintype.card (MulAction.orbit (alternatingGroup (Fin 5)) (0 : Fin 5)) = 5 := by
      rw [← Nat.card_eq_fintype_card, MulAction.orbit_eq_univ, Nat.card_coe_set_eq,
        Set.ncard_univ, Nat.card_fin]
    rw [horb, (by decide : Fintype.card (alternatingGroup (Fin 5)) = 60)] at h
    simpa only [Nat.card_eq_fintype_card] using h
  have hcard : Nat.card M = 12 := by omega
  exact ⟨M, hmax, hcard, by rw [hcard]; decide, by rw [hcard]; decide⟩

end StandardLeanAxiomsWitnesses

end PaperLib.Subgroup
