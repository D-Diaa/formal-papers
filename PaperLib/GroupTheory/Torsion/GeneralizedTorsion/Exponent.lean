module

public import PaperLib.GroupTheory.Torsion.GeneralizedTorsion.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic

import Mathlib.Algebra.Group.Shrink

/-!
# Generalized Exponent of a Group and the Simple Group Conjecture

This module develops the generalized exponent $\exp_{\bullet}(G)$ of a group $G$ and states the
canonical open conjecture bounding the generalized exponent of finite nonabelian simple groups by
$3$.

For a group $G$, a positive natural number $k \ge 1$ is the *generalized exponent* of $G$
(`PaperLib.Group.HasGenExponent G k`) if $G$ is a generalized torsion group
(`PaperLib.Group.generalizedTorsion G = Set.univ`) and $k$ is the least positive natural number
bounding the generalized order `PaperLib.Group.generalizedOrder x` of every element $x \in G$. The
associated natural-number invariant `PaperLib.Group.genExponent G` is defined via `sInf`, taking
the value `0` when no such uniform bound exists (in particular, whenever $G$ is not a generalized
torsion group) and coinciding with the unique $k$ satisfying `PaperLib.Group.HasGenExponent G k`
whenever $G$ is finite (or more generally whenever a uniform bound exists).

## Main declarations

* `PaperLib.Group.HasGenExponent`, `PaperLib.Group.hasGenExponent_def`,
  `PaperLib.Group.hasGenExponent_iff`: predicate asserting that $k \ge 1$ is the generalized
  exponent of $G$, together with projections `PaperLib.Group.HasGenExponent.pos`,
  `PaperLib.Group.HasGenExponent.generalizedTorsion_eq_univ`,
  `PaperLib.Group.HasGenExponent.isGeneralizedTorsionGroup`,
  `PaperLib.Group.HasGenExponent.generalizedOrder_le`, and uniqueness
  `PaperLib.Group.HasGenExponent.unique`.
* `PaperLib.Group.genExponent`, `PaperLib.Group.genExponent_def`: the generalized exponent
  $\exp_{\bullet}(G) \in \mathbb{N}$, characterized via
  `PaperLib.Group.hasGenExponent_iff_genExponent_eq`, realized on all finite groups
  (`PaperLib.Group.hasGenExponent_genExponent_of_finite`,
  `PaperLib.Group.genExponent_pos_of_finite`,
  `PaperLib.Group.generalizedOrder_le_genExponent_of_finite`,
  `PaperLib.Group.genExponent_le_iff_of_finite`), characterized at $1$ by triviality
  (`PaperLib.Group.hasGenExponent_one_iff`, `PaperLib.Group.genExponent_eq_one_iff`), and shown
  invariant under group isomorphisms (`PaperLib.Group.hasGenExponent_iff_of_mulEquiv`,
  `PaperLib.Group.genExponent_eq_of_mulEquiv`).
* `PaperLib.Group.SimpleGroupGenExponentConjectureFor`,
  `PaperLib.Group.SimpleGroupGenExponentConjecture`: the canonical open conjecture of Bastos,
  Schneider, and Silveira (*Arch. Math.* 122, 121–131, 2024) that every finite nonabelian simple
  group has generalized exponent at most $3$, together with reformulations via
  `PaperLib.Group.genExponent`, `IsSimpleGroup`, isomorphism invariance, and universe transfer
  (`PaperLib.Group.simpleGroupGenExponentConjecture_iff_univ`).

## References

* A. Clay and D. Rolfsen, *Ordered Groups and Topology*, Graduate Studies in Mathematics 176,
  American Mathematical Society, 2016, doi:10.1090/gsm/176.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in
  Mathematics 80, Springer-Verlag, New York, 1996, doi:10.1007/978-1-4419-8594-1.
* D. Gorenstein, *Finite Groups*, American Mathematical Society, 2007, ISBN 978-0-8218-4342-0.
* R. Bastos, C. Schneider, and D. Silveira, *Generalized torsion elements in groups*, Archiv der
  Mathematik 122 (2024), no. 2, 121–131, doi:10.1007/s00013-023-01931-5.
* J. L. Brenner, R. Cranwell, and J. Riddell, *Covering theorems for finite nonabelian simple
  groups. V*, Pacific Journal of Mathematics 58 (1975), no. 1, 55–60,
  doi:10.2140/pjm.1975.58.55.
* A. Abdollahi, B. Daoud, M. Farrokhi D. G., and Y. Guerboussa, *Groups of prime generalized
  exponent*, International Journal of Algebra and Computation 27 (2017), no. 7, 849–862,
  doi:10.1142/s0218196717500400.
* T. Ito, K. Motegi, and M. Teragaito, *Generalized torsion and decomposition of 3-manifolds*,
  Proceedings of the American Mathematical Society 147 (2019), no. 11, 4999–5008,
  doi:10.1090/proc/14581.
* G. Naylor and D. Rolfsen, *Generalized torsion in knot groups*, Canadian Mathematical
  Bulletin 59 (2016), no. 1, 182–189, doi:10.4153/cmb-2015-004-4.
-/

public section

universe u

namespace PaperLib

namespace Group

section GenExponent

/-- A positive natural number `k` is the *generalized exponent* of a group `G` if every element
of `G` is a generalized torsion element (`generalizedTorsion G = Set.univ`) and `k` is the least
positive natural number bounding `generalizedOrder x` for all `x : G`. -/
@[expose]
def HasGenExponent (G : Type*) [Group G] (k : ℕ) : Prop :=
  generalizedTorsion G = Set.univ ∧
    IsLeast {m : ℕ | 0 < m ∧ ∀ x : G, generalizedOrder x ≤ m} k

/-- Definitional unfolding of `PaperLib.Group.HasGenExponent`. -/
theorem hasGenExponent_def (G : Type*) [Group G] (k : ℕ) :
    HasGenExponent G k =
      (generalizedTorsion G = Set.univ ∧
        IsLeast {m : ℕ | 0 < m ∧ ∀ x : G, generalizedOrder x ≤ m} k) :=
  rfl

/-- Characterization of `PaperLib.Group.HasGenExponent`. -/
@[grind =]
theorem hasGenExponent_iff {G : Type*} [Group G] {k : ℕ} :
    HasGenExponent G k ↔
      generalizedTorsion G = Set.univ ∧
        IsLeast {m : ℕ | 0 < m ∧ ∀ x : G, generalizedOrder x ≤ m} k :=
  Iff.rfl

/-- Any generalized exponent `k` of a group is strictly positive (`0 < k`). -/
theorem HasGenExponent.pos {G : Type*} [Group G] {k : ℕ} (h : HasGenExponent G k) : 0 < k :=
  h.2.1.1

/-- A group admitting a generalized exponent has `generalizedTorsion G = Set.univ`. -/
theorem HasGenExponent.generalizedTorsion_eq_univ {G : Type*} [Group G] {k : ℕ}
    (h : HasGenExponent G k) : generalizedTorsion G = Set.univ :=
  h.1

/-- Every group admitting a generalized exponent is a generalized torsion group. -/
theorem HasGenExponent.isGeneralizedTorsionGroup {G : Type*} [Group G] {k : ℕ}
    (h : HasGenExponent G k) : IsGeneralizedTorsionGroup G :=
  (isGeneralizedTorsionGroup_iff_generalizedTorsion_eq_univ G).mpr h.generalizedTorsion_eq_univ

/-- If `k` is the generalized exponent of `G`, then `generalizedOrder x ≤ k` for every `x : G`. -/
theorem HasGenExponent.generalizedOrder_le {G : Type*} [Group G] {k : ℕ}
    (h : HasGenExponent G k) (x : G) : generalizedOrder x ≤ k :=
  h.2.1.2 x

/-- The generalized exponent of a group is unique when it exists. -/
theorem HasGenExponent.unique {G : Type*} [Group G] {k₁ k₂ : ℕ} (h₁ : HasGenExponent G k₁)
    (h₂ : HasGenExponent G k₂) : k₁ = k₂ :=
  h₁.2.unique h₂.2

/-- The *generalized exponent* $\exp_{\bullet}(G)$ of a group `G`, defined as the infimum of all
positive natural numbers bounding the generalized orders of all elements of `G` when `G` is a
generalized torsion group, and `0` otherwise. -/
@[expose]
noncomputable def genExponent (G : Type*) [Group G] : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ x : G, IsGeneralizedTorsion x ∧ generalizedOrder x ≤ m}

/-- Definitional unfolding of `PaperLib.Group.genExponent`. -/
theorem genExponent_def (G : Type*) [Group G] :
    genExponent G =
      sInf {m : ℕ | 0 < m ∧ ∀ x : G, IsGeneralizedTorsion x ∧ generalizedOrder x ≤ m} :=
  rfl

private lemma hasGenExponent_iff_isLeast (G : Type*) [Group G] (k : ℕ) :
    HasGenExponent G k ↔
      IsLeast {m : ℕ | 0 < m ∧ ∀ x : G, IsGeneralizedTorsion x ∧ generalizedOrder x ≤ m} k := by
  constructor
  · intro h
    have hgt : ∀ x : G, IsGeneralizedTorsion x :=
      (isGeneralizedTorsionGroup_def G).mp h.isGeneralizedTorsionGroup
    refine ⟨⟨h.pos, fun x ↦ ⟨hgt x, h.generalizedOrder_le x⟩⟩, fun m hm ↦ ?_⟩
    exact h.2.2 ⟨hm.1, fun x ↦ (hm.2 x).2⟩
  · intro h
    have hgt : IsGeneralizedTorsionGroup G :=
      (isGeneralizedTorsionGroup_def G).mpr fun x ↦ (h.1.2 x).1
    refine ⟨(isGeneralizedTorsionGroup_iff_generalizedTorsion_eq_univ G).mp hgt, ?_⟩
    refine ⟨⟨h.1.1, fun x ↦ (h.1.2 x).2⟩, fun m hm ↦ ?_⟩
    exact h.2 ⟨hm.1, fun x ↦ ⟨(h.1.2 x).1, hm.2 x⟩⟩

/-- `HasGenExponent G k` holds if and only if `0 < k` and `genExponent G = k`. -/
theorem hasGenExponent_iff_genExponent_eq {G : Type*} [Group G] {k : ℕ} :
    HasGenExponent G k ↔ 0 < k ∧ genExponent G = k := by
  rw [hasGenExponent_iff_isLeast]
  let S : Set ℕ := {m : ℕ | 0 < m ∧ ∀ x : G, IsGeneralizedTorsion x ∧ generalizedOrder x ≤ m}
  constructor
  · intro h
    exact ⟨h.1.1, h.csInf_eq⟩
  · rintro ⟨hk, heq⟩
    have hpos : 0 < sInf S := by
      change 0 < genExponent G
      omega
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Nat.sInf_empty] at hpos
      exact Nat.lt_irrefl 0 hpos
    rw [← heq]
    exact ⟨Nat.sInf_mem hne, fun m hm ↦ Nat.sInf_le hm⟩

/-- If `k` is the generalized exponent of `G`, then `genExponent G = k`. -/
theorem HasGenExponent.genExponent_eq {G : Type*} [Group G] {k : ℕ} (h : HasGenExponent G k) :
    genExponent G = k :=
  (hasGenExponent_iff_genExponent_eq.mp h).2

/-- Every finite group has generalized exponent equal to `genExponent G`. -/
theorem hasGenExponent_genExponent_of_finite {G : Type*} [Group G] [Finite G] :
    HasGenExponent G (genExponent G) := by
  have : Fintype G := Fintype.ofFinite G
  let S : Set ℕ := {m : ℕ | 0 < m ∧ ∀ x : G, IsGeneralizedTorsion x ∧ generalizedOrder x ≤ m}
  have hmem : Nat.card G ∈ S := by
    refine ⟨Nat.card_pos, fun x ↦ ?_⟩
    have hc : evalConjWord (fun _ : Fin (Nat.card G) ↦ (1 : G)) x = 1 := by
      rw [evalConjWord_const_one, Nat.card_eq_fintype_card, pow_card_eq_one]
    exact ⟨(isGeneralizedTorsion_def x).mpr ⟨Nat.card G, Nat.card_pos, fun _ ↦ 1, hc⟩,
      generalizedOrder_le_of_evalConjWord_eq_one Nat.card_pos hc⟩
  have hne : S.Nonempty := ⟨Nat.card G, hmem⟩
  exact (hasGenExponent_iff_isLeast G (genExponent G)).mpr
    ⟨Nat.sInf_mem hne, fun m hm ↦ Nat.sInf_le hm⟩

/-- Every finite group has strictly positive generalized exponent (`0 < genExponent G`). -/
theorem genExponent_pos_of_finite {G : Type*} [Group G] [Finite G] : 0 < genExponent G :=
  hasGenExponent_genExponent_of_finite.pos

/-- In a finite group `G`, every element `x : G` has `generalizedOrder x ≤ genExponent G`. -/
theorem generalizedOrder_le_genExponent_of_finite {G : Type*} [Group G] [Finite G] (x : G) :
    generalizedOrder x ≤ genExponent G :=
  hasGenExponent_genExponent_of_finite.generalizedOrder_le x

/-- For a finite group `G` and `0 < k`, `genExponent G ≤ k` if and only if every element `x : G`
has `generalizedOrder x ≤ k`. -/
theorem genExponent_le_iff_of_finite {G : Type*} [Group G] [Finite G] {k : ℕ} (hk : 0 < k) :
    genExponent G ≤ k ↔ ∀ x : G, generalizedOrder x ≤ k := by
  refine ⟨fun h x ↦ (generalizedOrder_le_genExponent_of_finite x).trans h, fun h ↦ ?_⟩
  have hgt : ∀ x : G, IsGeneralizedTorsion x :=
    (isGeneralizedTorsionGroup_def G).mp
      hasGenExponent_genExponent_of_finite.isGeneralizedTorsionGroup
  exact Nat.sInf_le ⟨hk, fun x ↦ ⟨hgt x, h x⟩⟩

/-- A group has generalized exponent `1` if and only if it is a `Subsingleton`. -/
theorem hasGenExponent_one_iff {G : Type*} [Group G] : HasGenExponent G 1 ↔ Subsingleton G := by
  constructor
  · intro h
    have hgt : ∀ x : G, IsGeneralizedTorsion x :=
      (isGeneralizedTorsionGroup_def G).mp h.isGeneralizedTorsionGroup
    refine subsingleton_iff.mpr fun x y ↦ ?_
    have hx1 : x = 1 := by
      have hle := h.generalizedOrder_le x
      have hpos := generalizedOrder_pos_iff.mpr (hgt x)
      exact generalizedOrder_eq_one_iff.mp (by omega)
    have hy1 : y = 1 := by
      have hle := h.generalizedOrder_le y
      have hpos := generalizedOrder_pos_iff.mpr (hgt y)
      exact generalizedOrder_eq_one_iff.mp (by omega)
    rw [hx1, hy1]
  · intro _
    refine ⟨?_, ⟨Nat.one_pos, fun x ↦ ?_⟩, fun m hm ↦ hm.1⟩
    · ext x
      simp only [Set.mem_univ, iff_true, mem_generalizedTorsion_iff]
      rw [Subsingleton.elim x 1]
      exact IsGeneralizedTorsion.one
    · rw [Subsingleton.elim x 1, generalizedOrder_one]

/-- `genExponent G = 1` if and only if `G` is a `Subsingleton`. -/
theorem genExponent_eq_one_iff {G : Type*} [Group G] : genExponent G = 1 ↔ Subsingleton G := by
  rw [← hasGenExponent_one_iff, hasGenExponent_iff_genExponent_eq]
  exact ⟨fun h ↦ ⟨Nat.one_pos, h⟩, fun h ↦ h.2⟩

private lemma genExponentSet_eq_of_mulEquiv {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    {m : ℕ | 0 < m ∧ ∀ x : G, IsGeneralizedTorsion x ∧ generalizedOrder x ≤ m} =
      {m : ℕ | 0 < m ∧ ∀ y : K, IsGeneralizedTorsion y ∧ generalizedOrder y ≤ m} := by
  ext m
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right' ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [isGeneralizedTorsion_mulEquiv_iff e, generalizedOrder_mulEquiv e]
    exact h x
  · have hy := h (e x)
    rwa [isGeneralizedTorsion_mulEquiv_iff e, generalizedOrder_mulEquiv e] at hy

/-- Group isomorphisms preserve the `HasGenExponent` predicate. -/
theorem hasGenExponent_iff_of_mulEquiv {G K : Type*} [Group G] [Group K] (e : G ≃* K) {k : ℕ} :
    HasGenExponent G k ↔ HasGenExponent K k := by
  rw [hasGenExponent_iff_isLeast, hasGenExponent_iff_isLeast, genExponentSet_eq_of_mulEquiv e]

/-- Group isomorphisms preserve `genExponent`. -/
theorem genExponent_eq_of_mulEquiv {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    genExponent G = genExponent K :=
  congrArg sInf (genExponentSet_eq_of_mulEquiv e)

end GenExponent

section SimpleGroupConjecture

open _root_.Group (IsNonabelianSimple isNonabelianSimple_iff)

/-- Predicate stating that if `G` is a finite nonabelian simple group, then `G` admits a
generalized exponent at most `3`. -/
@[expose]
def SimpleGroupGenExponentConjectureFor (G : Type*) [Group G] : Prop :=
  IsNonabelianSimple G → Finite G → ∃ k : ℕ, HasGenExponent G k ∧ k ≤ 3

/-- Definitional unfolding of `PaperLib.Group.SimpleGroupGenExponentConjectureFor`. -/
theorem simpleGroupGenExponentConjectureFor_def (G : Type*) [Group G] :
    SimpleGroupGenExponentConjectureFor G =
      (IsNonabelianSimple G → Finite G → ∃ k : ℕ, HasGenExponent G k ∧ k ≤ 3) :=
  rfl

/-- Characterization of `PaperLib.Group.SimpleGroupGenExponentConjectureFor` via
`PaperLib.Group.genExponent`. -/
theorem simpleGroupGenExponentConjectureFor_iff {G : Type*} [Group G] :
    SimpleGroupGenExponentConjectureFor G ↔ IsNonabelianSimple G → Finite G →
      genExponent G ≤ 3 := by
  constructor
  · intro h hNS hFin
    obtain ⟨k, hk, hk3⟩ := h hNS hFin
    rwa [hk.genExponent_eq]
  · intro h hNS hFin
    exact ⟨genExponent G, hasGenExponent_genExponent_of_finite, h hNS hFin⟩

/-- Characterization of `PaperLib.Group.SimpleGroupGenExponentConjectureFor` in terms of
`IsSimpleGroup` and `¬ IsMulCommutative`. -/
theorem simpleGroupGenExponentConjectureFor_iff_isSimpleGroup {G : Type*} [Group G] :
    SimpleGroupGenExponentConjectureFor G ↔
      IsSimpleGroup G → ¬ IsMulCommutative G → Finite G → genExponent G ≤ 3 := by
  rw [simpleGroupGenExponentConjectureFor_iff]
  exact ⟨fun h hS hnc hFin ↦ h (isNonabelianSimple_iff.mpr ⟨hS, hnc⟩) hFin,
    fun h hNS hFin ↦ h hNS.toIsSimpleGroup hNS.not_isMulCommutative hFin⟩

/-- Group isomorphisms preserve `PaperLib.Group.SimpleGroupGenExponentConjectureFor`. -/
theorem simpleGroupGenExponentConjectureFor_iff_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    SimpleGroupGenExponentConjectureFor G ↔ SimpleGroupGenExponentConjectureFor H := by
  rw [simpleGroupGenExponentConjectureFor_iff, simpleGroupGenExponentConjectureFor_iff,
    MulEquiv.isNonabelianSimple_iff e, genExponent_eq_of_mulEquiv e]
  exact ⟨fun h hNS hFin ↦ h hNS (Finite.of_equiv H e.symm.toEquiv),
    fun h hNS hFin ↦ h hNS (Finite.of_equiv G e.toEquiv)⟩

/-- **Generalized Exponent Conjecture for Finite Nonabelian Simple Groups** (Bastos, Schneider,
and Silveira, *Arch. Math.* 122, 121–131, 2024): every finite nonabelian simple group has
generalized exponent at most `3`. -/
@[expose]
def SimpleGroupGenExponentConjecture : Prop :=
  ∀ (G : Type) [Group G], SimpleGroupGenExponentConjectureFor G

/-- Definitional unfolding of `PaperLib.Group.SimpleGroupGenExponentConjecture`. -/
theorem simpleGroupGenExponentConjecture_def :
    SimpleGroupGenExponentConjecture =
      (∀ (G : Type) [Group G], SimpleGroupGenExponentConjectureFor G) :=
  rfl

/-- Characterization of `PaperLib.Group.SimpleGroupGenExponentConjecture` via
`PaperLib.Group.genExponent`. -/
theorem simpleGroupGenExponentConjecture_iff :
    SimpleGroupGenExponentConjecture ↔
      ∀ (G : Type) [Group G], IsNonabelianSimple G → Finite G → genExponent G ≤ 3 := by
  simp only [SimpleGroupGenExponentConjecture, simpleGroupGenExponentConjectureFor_iff]

private noncomputable def shrinkMulEquiv (G : Type u) [Group G] [Small.{0} G] :
    G ≃* Shrink.{0} G where
  toEquiv := equivShrink.{0} G
  map_mul' := equivShrink_mul

/-- Universe-polymorphic equivalence for `PaperLib.Group.SimpleGroupGenExponentConjecture`: the
statement over `Type` is equivalent to the statement over `Type u` for any universe `u`. -/
theorem simpleGroupGenExponentConjecture_iff_univ :
    SimpleGroupGenExponentConjecture ↔
      ∀ (G : Type u) [Group G], SimpleGroupGenExponentConjectureFor G := by
  constructor
  · intro h G _ hNS hFin
    have : Small.{0} G := inferInstance
    let e : G ≃* Shrink.{0} G := shrinkMulEquiv G
    exact (simpleGroupGenExponentConjectureFor_iff_of_mulEquiv e).mpr
      (h (Shrink.{0} G)) hNS hFin
  · intro h G _
    exact (simpleGroupGenExponentConjectureFor_iff_of_mulEquiv MulEquiv.ulift.symm).mpr
      (h (ULift.{u} G))

end SimpleGroupConjecture

end Group

end PaperLib
