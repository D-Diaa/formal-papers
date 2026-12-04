/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.RecessionSemigroup
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Bounded Minimal Pairs, Support-Function Duality, and Reflexive Existence

Minimality, reducedness, and the bounded translation property for equivalence classes of pairs of
nonempty closed bounded convex sets in a real normed space, the support-function bridge on
`Convex.BoundedConvexSet`, and existence of minimal pairs in reflexive (and finite-dimensional)
spaces via weak compactness and Zorn's lemma, following Pallaschke–Scholtes–Urbański (1991) and
Grzybowski–Urbański (1997). All declarations remain strictly under standard Lean axioms.

## Main definitions

- `PaperLib.Convex.BoundedConvexSet.singleton`, `PaperLib.Convex.BoundedConvexSet.instVAdd`,
  `PaperLib.Convex.BoundedConvexSet.instAddAction`: singleton and translation action APIs on
  `BoundedConvexSet E`.
- `PaperLib.Convex.BoundedPairEquiv`: equivalence relation on pairs `(A, B)` representing formal
  differences in `Convex.MRHSpace E`.
- `PaperLib.Convex.IsMinimalBoundedPair`, `PaperLib.Convex.IsReducedBoundedPair`,
  `PaperLib.Convex.HasBoundedTranslationProperty`: minimal pairs, reduced pairs, and the bounded
  translation property.
- `PaperLib.Convex.BoundedConvexSet.supportFun`: continuous dual support functions on
  `BoundedConvexSet E`.
- `PaperLib.Convex.BoundedConvexSet.iInfDirected`: intersection of a nonempty downward-directed
  family in `BoundedConvexSet E` over a reflexive normed space.

## Main results

- `PaperLib.Convex.boundedPairEquiv_iff_mrhEmbed_sub_eq`,
  `PaperLib.Convex.boundedPairEquiv_iff_supportFun`: characterizations of pair equivalence via
  `Convex.MRHSpace` and support functions.
- `PaperLib.Convex.IsMinimalBoundedPair.vadd`, `PaperLib.Convex.IsMinimalBoundedPair.smul_pos`,
  `PaperLib.Convex.IsReducedBoundedPair.isMinimalBoundedPair`,
  `PaperLib.Convex.IsReducedBoundedPair.hasBoundedTranslationProperty`: invariance properties,
  reduced implies minimal, and uniqueness up to common translation for reduced equivalence classes.
- `PaperLib.Convex.BoundedConvexSet.supportFun_add`,
  `PaperLib.Convex.BoundedConvexSet.supportFun_smul`,
  `PaperLib.Convex.BoundedConvexSet.supportFun_closure_add`,
  `PaperLib.Convex.BoundedConvexSet.le_iff_forall_supportFun_le`,
  `PaperLib.Convex.BoundedConvexSet.eq_iff_supportFun_eq`: support-function additivity, positive
  homogeneity, and Hahn–Banach order/equality duality.
- `PaperLib.Convex.isClosed_toWeakSpace_image_of_isClosed_of_convex`,
  `PaperLib.Convex.isCompact_toWeakSpace_image_of_reflexive`,
  `PaperLib.Convex.BoundedConvexSet.supportFun_iInfDirected`,
  `PaperLib.Convex.exists_minimalBoundedPair_of_reflexive`,
  `PaperLib.Convex.exists_minimalBoundedPair_finiteDimensional`: weak closedness and compactness of
  bounded closed convex sets in reflexive spaces, continuity of support functions along
  downward-directed intersections, and existence of minimal pairs dominated by any given pair.

## References

- H. Rådström, "An embedding theorem for spaces of convex sets", *Proc. Amer. Math. Soc.* **3**
  (1952), 165–169, `doi:10.1090/s0002-9939-1952-0045938-2`.
- D. Pallaschke, S. Scholtes, and R. Urbański, "On minimal pairs of convex compact sets", *Bull.
  Polish Acad. Sci. Math.* **39** (1991), 105–109.
- S. Scholtes, "Minimal pairs of convex bodies in two dimensions", *Mathematika* **39** (1992),
  267–273, `doi:10.1112/s002557930001500x`.
- J. Grzybowski, "Minimal pairs of convex compact sets", *Arch. Math.* **63** (1994), 173–181,
  `doi:10.1007/bf01189892`.
- J. Grzybowski and R. Urbański, "Minimal pairs of bounded closed convex sets", *Studia Math.*
  **126** (1997), 95–99.
- D. Pallaschke and R. Urbański, *Pairs of Compact Convex Sets*, Springer Netherlands, 2002,
  `doi:10.1007/978-94-015-9920-7`.
- G. Beer, *Topologies on Closed and Closed Convex Sets*, Springer, 1993,
  `doi:10.1007/978-94-015-8149-3`.
-/

public section

open Bornology Filter Metric Set Topology
open scoped NNReal Pointwise

namespace PaperLib.Convex

open _root_.Convex
open _root_.PaperLib.Convex

/-! ### Private helpers -/

private lemma sSup_image_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hne : s.Nonempty) (hbdd : Bornology.IsBounded s) (f : StrongDual ℝ E) :
    sSup (f '' closure s) = sSup (f '' s) := by
  have hb_s : BddAbove (f '' s) := (f.lipschitzWith.isBounded_image hbdd).bddAbove
  have hb_cl : BddAbove (f '' closure s) :=
    (f.lipschitzWith.isBounded_image hbdd.closure).bddAbove
  refine le_antisymm (csSup_le ((hne.closure).image f) ?_)
    (csSup_le_csSup hb_cl (hne.image f) (Set.image_mono subset_closure))
  rintro _ ⟨x, hx, rfl⟩
  have hsub : s ⊆ {y : E | f y ≤ sSup (f '' s)} := fun y hy ↦ le_csSup hb_s ⟨y, hy, rfl⟩
  exact closure_minimal hsub (isClosed_le f.continuous continuous_const) hx

private lemma const_add_ciInf {ι : Type*} [Nonempty ι] (c : ℝ) {a : ι → ℝ}
    (hbdd : BddBelow (Set.range a)) :
    c + ⨅ i, a i = ⨅ i, (c + a i) := by
  have hbdd' : BddBelow (Set.range fun i ↦ c + a i) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨c + m, Set.forall_mem_range.mpr fun i ↦ ?_⟩
    exact add_le_add le_rfl (hm ⟨i, rfl⟩)
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun i ↦ add_le_add le_rfl (ciInf_le hbdd i)
  · have hle : (⨅ i, (c + a i)) - c ≤ ⨅ i, a i :=
      le_ciInf fun i ↦ sub_le_iff_le_add'.mpr (ciInf_le hbdd' i)
    linarith

/-! ### Singletons and translation action on `BoundedConvexSet E` -/

namespace BoundedConvexSet

open _root_.Convex.BoundedConvexSet

section SingletonAndVAdd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A singleton `{v}` bundled as an element of `BoundedConvexSet E`. -/
@[expose]
def singleton (v : E) : BoundedConvexSet E where
  carrier := {v}
  nonempty' := Set.singleton_nonempty v
  isClosed' := isClosed_singleton
  isBounded' := Bornology.isBounded_singleton
  convex' := convex_singleton v

@[simp, norm_cast]
theorem coe_singleton (v : E) : ((singleton v : BoundedConvexSet E) : Set E) = {v} :=
  rfl

@[simp]
theorem mem_singleton {v x : E} : x ∈ singleton v ↔ x = v :=
  Iff.rfl

@[simp]
theorem singleton_zero : singleton (0 : E) = 0 :=
  BoundedConvexSet.ext rfl

/-- In `BoundedConvexSet E`, `A ≤ singleton v` if and only if `A = singleton v`. -/
theorem le_singleton_iff {A : BoundedConvexSet E} {v : E} :
    A ≤ singleton v ↔ A = singleton v := by
  refine ⟨fun h ↦ BoundedConvexSet.ext (Set.Subset.antisymm h ?_), fun h ↦ h ▸ le_rfl⟩
  obtain ⟨x, hx⟩ := A.nonempty
  have hxv : x = v := by simpa [SetLike.mem_coe, coe_singleton] using h hx
  rintro y hy
  have hyv : y = v := by simpa using hy
  rw [hyv, ← hxv]
  exact hx

/-- In `BoundedConvexSet E`, `A ≤ 0` if and only if `A = 0`. -/
theorem le_zero_iff {A : BoundedConvexSet E} : A ≤ 0 ↔ A = 0 := by
  simpa [singleton_zero] using (le_singleton_iff (A := A) (v := 0))

@[simp]
theorem singleton_add_singleton (v w : E) : singleton v + singleton w = singleton (v + w) := by
  ext x
  simp [coe_add, coe_singleton]

instance instVAdd : VAdd E (BoundedConvexSet E) where
  vadd v A :=
    ⟨v +ᵥ (A : Set E), A.nonempty.vadd_set, A.isClosed.vadd v, A.isBounded.vadd v,
      A.convex.vadd v⟩

@[simp, norm_cast]
theorem coe_vadd (v : E) (A : BoundedConvexSet E) :
    ((v +ᵥ A : BoundedConvexSet E) : Set E) = v +ᵥ (A : Set E) :=
  rfl

theorem mem_vadd {v : E} {A : BoundedConvexSet E} {x : E} :
    x ∈ v +ᵥ A ↔ ∃ y ∈ A, v + y = x :=
  Iff.rfl

@[simp]
theorem mem_vadd_iff_neg_add_mem {v : E} {A : BoundedConvexSet E} {x : E} :
    x ∈ v +ᵥ A ↔ -v + x ∈ A := by
  change x ∈ v +ᵥ (A : Set E) ↔ -v + x ∈ (A : Set E)
  exact Set.mem_vadd_set_iff_neg_vadd_mem

instance instAddAction : AddAction E (BoundedConvexSet E) where
  zero_vadd A := BoundedConvexSet.ext (zero_vadd E (A : Set E))
  add_vadd v w A := BoundedConvexSet.ext (add_vadd v w (A : Set E))

/-- Translation `v +ᵥ A` coincides with Minkowski addition by `singleton v`. -/
theorem vadd_eq_singleton_add (v : E) (A : BoundedConvexSet E) : v +ᵥ A = singleton v + A := by
  refine BoundedConvexSet.ext ?_
  have heq : ((singleton v : BoundedConvexSet E) : Set E) + (A : Set E) = v +ᵥ (A : Set E) := by
    ext x
    simp only [coe_singleton, Set.mem_add, Set.mem_singleton_iff, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, rfl, b, hb, hab⟩ ↦ ⟨b, hb, hab⟩, fun ⟨b, hb, h⟩ ↦ ⟨v, rfl, b, hb, h⟩⟩
  have hcl : IsClosed (v +ᵥ (A : Set E)) := (v +ᵥ A).isClosed
  rw [coe_add, heq, coe_vadd]
  exact hcl.closure_eq.symm

/-- Adding `singleton v` on the left translates by `v`. -/
theorem singleton_add (v : E) (A : BoundedConvexSet E) : singleton v + A = v +ᵥ A :=
  (vadd_eq_singleton_add v A).symm

/-- Adding `singleton v` on the right translates by `v`. -/
theorem add_singleton (A : BoundedConvexSet E) (v : E) : A + singleton v = v +ᵥ A := by
  rw [add_comm, singleton_add]

/-- Translation distributes into Minkowski addition on the left. -/
theorem vadd_add (v : E) (A B : BoundedConvexSet E) : v +ᵥ (A + B) = (v +ᵥ A) + B := by
  rw [vadd_eq_singleton_add, vadd_eq_singleton_add, add_assoc]

/-- Translation distributes into Minkowski addition on the right. -/
theorem add_vadd (v : E) (A B : BoundedConvexSet E) : v +ᵥ (A + B) = A + (v +ᵥ B) := by
  rw [add_comm A B, vadd_add, add_comm]

/-- Adding translated bounded convex sets translates their sum by the sum of vectors. -/
theorem vadd_add_vadd (v w : E) (A B : BoundedConvexSet E) :
    (v +ᵥ A) + (w +ᵥ B) = (v + w) +ᵥ (A + B) := by
  rw [vadd_eq_singleton_add, vadd_eq_singleton_add, vadd_eq_singleton_add,
    ← singleton_add_singleton]
  abel_nf

/-- Nonnegative scalar multiplication intertwines translation on `BoundedConvexSet E`. -/
theorem smul_vadd (c : ℝ≥0) (v : E) (A : BoundedConvexSet E) :
    c • (v +ᵥ A) = (c : ℝ) • v +ᵥ (c • A) := by
  ext x
  simp only [coe_smul, coe_vadd, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨(c : ℝ) • y, ⟨y, hy, rfl⟩, (smul_add (c : ℝ) v y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨v + y, ⟨y, hy, rfl⟩, smul_add (c : ℝ) v y⟩

/-- Translation preserves and reflects the inclusion order on `BoundedConvexSet E`. -/
theorem vadd_le_vadd_iff (v : E) {A B : BoundedConvexSet E} : v +ᵥ A ≤ v +ᵥ B ↔ A ≤ B := by
  rw [vadd_eq_singleton_add, vadd_eq_singleton_add, add_comm (singleton v) A,
    add_comm (singleton v) B, _root_.add_le_add_iff_right]

end SingletonAndVAdd

end BoundedConvexSet

/-! ### Bounded pair equivalence, minimality, reducedness, and translation property -/

section BoundedMinimalPairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalence of pairs of bounded closed convex sets representing the same formal difference in
`MRHSpace E`: `(A, B) ~ (C, D)` iff `A + D = B + C`. -/
@[expose]
def BoundedPairEquiv (p q : BoundedConvexSet E × BoundedConvexSet E) : Prop :=
  p.1 + q.2 = p.2 + q.1

/-- Characterization of `PaperLib.Convex.BoundedPairEquiv`. -/
@[simp, grind =]
theorem boundedPairEquiv_iff {p q : BoundedConvexSet E × BoundedConvexSet E} :
    BoundedPairEquiv p q ↔ p.1 + q.2 = p.2 + q.1 :=
  Iff.rfl

/-- Reflexivity of `PaperLib.Convex.BoundedPairEquiv`. -/
theorem boundedPairEquiv_refl (p : BoundedConvexSet E × BoundedConvexSet E) :
    BoundedPairEquiv p p :=
  (mrhSetoid E).refl p

/-- Symmetry of `PaperLib.Convex.BoundedPairEquiv`. -/
@[symm]
theorem BoundedPairEquiv.symm {p q : BoundedConvexSet E × BoundedConvexSet E}
    (h : BoundedPairEquiv p q) : BoundedPairEquiv q p :=
  (mrhSetoid E).symm h

/-- Transitivity of `PaperLib.Convex.BoundedPairEquiv`. -/
@[trans]
theorem BoundedPairEquiv.trans {p q r : BoundedConvexSet E × BoundedConvexSet E}
    (hpq : BoundedPairEquiv p q) (hqr : BoundedPairEquiv q r) : BoundedPairEquiv p r :=
  (mrhSetoid E).trans hpq hqr

/-- Symmetry equivalence for `PaperLib.Convex.BoundedPairEquiv`. -/
theorem boundedPairEquiv_comm {p q : BoundedConvexSet E × BoundedConvexSet E} :
    BoundedPairEquiv p q ↔ BoundedPairEquiv q p :=
  ⟨BoundedPairEquiv.symm, BoundedPairEquiv.symm⟩

/-- Swapping components preserves `PaperLib.Convex.BoundedPairEquiv`. -/
theorem BoundedPairEquiv.swap {p q : BoundedConvexSet E × BoundedConvexSet E}
    (h : BoundedPairEquiv p q) : BoundedPairEquiv (p.2, p.1) (q.2, q.1) := by
  simp only [boundedPairEquiv_iff] at h ⊢
  exact h.symm

/-- Translating both components of both pairs by independent vectors preserves
`PaperLib.Convex.BoundedPairEquiv`. -/
theorem BoundedPairEquiv.vadd_pair {p q : BoundedConvexSet E × BoundedConvexSet E}
    (h : BoundedPairEquiv p q) (v w : E) :
    BoundedPairEquiv (v +ᵥ p.1, w +ᵥ p.2) (v +ᵥ q.1, w +ᵥ q.2) := by
  simp only [boundedPairEquiv_iff] at h ⊢
  rw [BoundedConvexSet.vadd_add_vadd, BoundedConvexSet.vadd_add_vadd, h, add_comm w v]

/-- Translating both components of one pair by a common vector preserves
`PaperLib.Convex.BoundedPairEquiv`. -/
theorem boundedPairEquiv_vadd_right (p : BoundedConvexSet E × BoundedConvexSet E) (v : E) :
    BoundedPairEquiv p (v +ᵥ p.1, v +ᵥ p.2) := by
  simp only [boundedPairEquiv_iff]
  rw [← BoundedConvexSet.add_vadd, ← BoundedConvexSet.add_vadd, add_comm p.1 p.2]

/-- Translating both components of both pairs by a common vector preserves
`PaperLib.Convex.BoundedPairEquiv`. -/
theorem BoundedPairEquiv.vadd {p q : BoundedConvexSet E × BoundedConvexSet E}
    (h : BoundedPairEquiv p q) (v : E) :
    BoundedPairEquiv (v +ᵥ p.1, v +ᵥ p.2) (v +ᵥ q.1, v +ᵥ q.2) :=
  h.vadd_pair v v

/-- Nonnegative scaling preserves `PaperLib.Convex.BoundedPairEquiv`. -/
theorem BoundedPairEquiv.smul {p q : BoundedConvexSet E × BoundedConvexSet E}
    (h : BoundedPairEquiv p q) (c : ℝ≥0) :
    BoundedPairEquiv (c • p.1, c • p.2) (c • q.1, c • q.2) := by
  simp only [boundedPairEquiv_iff] at h ⊢
  rw [← smul_add, ← smul_add, h]

/-- Two pairs are equivalent if and only if they determine the same difference in `MRHSpace E`. -/
theorem boundedPairEquiv_iff_mrhEmbed_sub_eq {p q : BoundedConvexSet E × BoundedConvexSet E} :
    BoundedPairEquiv p q ↔ mrhEmbed p.1 - mrhEmbed p.2 = mrhEmbed q.1 - mrhEmbed q.2 := by
  rw [boundedPairEquiv_iff, sub_eq_sub_iff_add_eq_add, ← mrhEmbed_add, ← mrhEmbed_add,
    mrhEmbed_eq_iff, add_comm q.1 p.2]

/-- A pair `(A, B)` of bounded closed convex sets is **minimal** if any equivalent pair `(C, D)`
satisfying `C ≤ A` and `D ≤ B` coincides with `(A, B)`. -/
@[expose]
def IsMinimalBoundedPair (p : BoundedConvexSet E × BoundedConvexSet E) : Prop :=
  ∀ q, BoundedPairEquiv p q → q.1 ≤ p.1 → q.2 ≤ p.2 → q = p

/-- Characterization of `PaperLib.Convex.IsMinimalBoundedPair`. -/
theorem isMinimalBoundedPair_iff {p : BoundedConvexSet E × BoundedConvexSet E} :
    IsMinimalBoundedPair p ↔ ∀ q, BoundedPairEquiv p q → q.1 ≤ p.1 → q.2 ≤ p.2 → q = p :=
  Iff.rfl

/-- Swapping components preserves `PaperLib.Convex.IsMinimalBoundedPair`. -/
theorem IsMinimalBoundedPair.swap {p : BoundedConvexSet E × BoundedConvexSet E}
    (hp : IsMinimalBoundedPair p) : IsMinimalBoundedPair (p.2, p.1) := by
  intro q hq hq1 hq2
  have hswap := hp (q.2, q.1) hq.swap hq2 hq1
  exact Prod.ext (congrArg Prod.snd hswap) (congrArg Prod.fst hswap)

/-- Minimality is preserved under independent componentwise translations. -/
theorem IsMinimalBoundedPair.vadd_pair {p : BoundedConvexSet E × BoundedConvexSet E}
    (hp : IsMinimalBoundedPair p) (v w : E) : IsMinimalBoundedPair (v +ᵥ p.1, w +ᵥ p.2) := by
  intro q hq hq1 hq2
  let q' : BoundedConvexSet E × BoundedConvexSet E := ((-v) +ᵥ q.1, (-w) +ᵥ q.2)
  have hq'_equiv : BoundedPairEquiv p q' := by
    have htr := hq.vadd_pair (-v) (-w)
    simpa [q', vadd_vadd] using htr
  have hq'1 : q'.1 ≤ p.1 := by
    simpa [q', vadd_vadd] using (BoundedConvexSet.vadd_le_vadd_iff (-v)).mpr hq1
  have hq'2 : q'.2 ≤ p.2 := by
    simpa [q', vadd_vadd] using (BoundedConvexSet.vadd_le_vadd_iff (-w)).mpr hq2
  have h_eq := hp q' hq'_equiv hq'1 hq'2
  have h1 : q.1 = v +ᵥ p.1 := by
    have := congrArg (fun x ↦ v +ᵥ x) (congrArg Prod.fst h_eq)
    simpa [q', vadd_vadd] using this
  have h2 : q.2 = w +ᵥ p.2 := by
    have := congrArg (fun x ↦ w +ᵥ x) (congrArg Prod.snd h_eq)
    simpa [q', vadd_vadd] using this
  exact Prod.ext h1 h2

/-- Minimality is invariant under simultaneous translation by `v : E`. -/
theorem IsMinimalBoundedPair.vadd {p : BoundedConvexSet E × BoundedConvexSet E}
    (hp : IsMinimalBoundedPair p) (v : E) : IsMinimalBoundedPair (v +ᵥ p.1, v +ᵥ p.2) :=
  hp.vadd_pair v v

/-- Translation invariance equivalence for `PaperLib.Convex.IsMinimalBoundedPair`. -/
theorem isMinimalBoundedPair_vadd_iff (p : BoundedConvexSet E × BoundedConvexSet E) (v : E) :
    IsMinimalBoundedPair (v +ᵥ p.1, v +ᵥ p.2) ↔ IsMinimalBoundedPair p :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

/-- Minimality is invariant under strictly positive scalar dilation `c > 0`. -/
theorem IsMinimalBoundedPair.smul_pos {p : BoundedConvexSet E × BoundedConvexSet E}
    (hp : IsMinimalBoundedPair p) {c : ℝ≥0} (hc : 0 < c) :
    IsMinimalBoundedPair (c • p.1, c • p.2) := by
  intro q hq hq1 hq2
  let q' : BoundedConvexSet E × BoundedConvexSet E := (c⁻¹ • q.1, c⁻¹ • q.2)
  have hq'_equiv : BoundedPairEquiv p q' := by
    have hs := hq.smul c⁻¹
    simpa [q', smul_smul, inv_mul_cancel₀ hc.ne'] using hs
  have hq'1 : q'.1 ≤ p.1 := by
    have : c⁻¹ • q.1 ≤ c⁻¹ • (c • p.1) := Set.smul_set_mono hq1
    simpa [q', smul_smul, inv_mul_cancel₀ hc.ne'] using this
  have hq'2 : q'.2 ≤ p.2 := by
    have : c⁻¹ • q.2 ≤ c⁻¹ • (c • p.2) := Set.smul_set_mono hq2
    simpa [q', smul_smul, inv_mul_cancel₀ hc.ne'] using this
  have h_eq := hp q' hq'_equiv hq'1 hq'2
  have h1 : q.1 = c • p.1 := by
    have := congrArg (fun x ↦ c • x) (congrArg Prod.fst h_eq)
    simpa [q', smul_smul, mul_inv_cancel₀ hc.ne'] using this
  have h2 : q.2 = c • p.2 := by
    have := congrArg (fun x ↦ c • x) (congrArg Prod.snd h_eq)
    simpa [q', smul_smul, mul_inv_cancel₀ hc.ne'] using this
  exact Prod.ext h1 h2

/-- Positive-scaling invariance equivalence for `PaperLib.Convex.IsMinimalBoundedPair`. -/
theorem isMinimalBoundedPair_smul_iff_of_pos (p : BoundedConvexSet E × BoundedConvexSet E)
    {c : ℝ≥0} (hc : 0 < c) :
    IsMinimalBoundedPair (c • p.1, c • p.2) ↔ IsMinimalBoundedPair p :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using h.smul_pos (inv_pos.mpr hc),
    fun h ↦ h.smul_pos hc⟩

/-- If `A` is not a singleton, then the diagonal pair `(A, A)` is never minimal. -/
theorem not_isMinimalBoundedPair_diag_of_ne_singleton {A : BoundedConvexSet E}
    (hA : ∀ v : E, A ≠ BoundedConvexSet.singleton v) : ¬ IsMinimalBoundedPair (A, A) := by
  intro hmin
  obtain ⟨a, ha⟩ := A.nonempty
  let S : BoundedConvexSet E := BoundedConvexSet.singleton a
  have hS_le : S ≤ A := by
    intro x hx
    rw [BoundedConvexSet.mem_singleton] at hx
    rwa [hx]
  have heq : (S, S) = (A, A) := hmin (S, S) (by simp) hS_le hS_le
  exact hA a (congrArg Prod.fst heq).symm

/-- A pair `(A, B)` of bounded closed convex sets is **reduced** if every equivalent pair `(C, D)`
decomposes simultaneously as `(A + M, B + M)` for some `M : BoundedConvexSet E`. -/
@[expose]
def IsReducedBoundedPair (p : BoundedConvexSet E × BoundedConvexSet E) : Prop :=
  ∀ q, BoundedPairEquiv p q → ∃ M : BoundedConvexSet E, q.1 = p.1 + M ∧ q.2 = p.2 + M

/-- Characterization of `PaperLib.Convex.IsReducedBoundedPair`. -/
theorem isReducedBoundedPair_iff {p : BoundedConvexSet E × BoundedConvexSet E} :
    IsReducedBoundedPair p ↔
      ∀ q, BoundedPairEquiv p q → ∃ M : BoundedConvexSet E, q.1 = p.1 + M ∧ q.2 = p.2 + M :=
  Iff.rfl

/-- Every reduced pair of bounded closed convex sets is minimal. -/
theorem IsReducedBoundedPair.isMinimalBoundedPair
    {p : BoundedConvexSet E × BoundedConvexSet E} (hp : IsReducedBoundedPair p) :
    IsMinimalBoundedPair p := by
  intro q hq hq1 _
  obtain ⟨M, hM1, hM2⟩ := hp q hq
  have hMle : M ≤ 0 := by
    rw [← _root_.Convex.BoundedConvexSet.add_le_add_iff_right M 0 p.1, zero_add, add_comm M p.1,
      ← hM1]
    exact hq1
  have hM0 : M = 0 := BoundedConvexSet.le_zero_iff.mp hMle
  subst hM0
  rw [add_zero] at hM1 hM2
  exact Prod.ext hM1 hM2

/-- Swapping components preserves `PaperLib.Convex.IsReducedBoundedPair`. -/
theorem IsReducedBoundedPair.swap {p : BoundedConvexSet E × BoundedConvexSet E}
    (hp : IsReducedBoundedPair p) : IsReducedBoundedPair (p.2, p.1) := by
  intro q hq
  obtain ⟨M, hM1, hM2⟩ := hp (q.2, q.1) hq.swap
  exact ⟨M, hM2, hM1⟩

/-- Reducedness is invariant under independent componentwise translations. -/
theorem IsReducedBoundedPair.vadd_pair {p : BoundedConvexSet E × BoundedConvexSet E}
    (hp : IsReducedBoundedPair p) (v w : E) : IsReducedBoundedPair (v +ᵥ p.1, w +ᵥ p.2) := by
  intro q hq
  obtain ⟨M, hM1, hM2⟩ := hp ((-v) +ᵥ q.1, (-w) +ᵥ q.2) (by
    simpa [vadd_vadd] using hq.vadd_pair (-v) (-w))
  refine ⟨M, ?_, ?_⟩
  · have := congrArg (fun x ↦ v +ᵥ x) hM1
    simpa [vadd_vadd, BoundedConvexSet.vadd_add] using this
  · have := congrArg (fun x ↦ w +ᵥ x) hM2
    simpa [vadd_vadd, BoundedConvexSet.vadd_add] using this

/-- Reducedness is invariant under simultaneous translation. -/
theorem IsReducedBoundedPair.vadd {p : BoundedConvexSet E × BoundedConvexSet E}
    (hp : IsReducedBoundedPair p) (v : E) : IsReducedBoundedPair (v +ᵥ p.1, v +ᵥ p.2) :=
  hp.vadd_pair v v

/-- Reducedness is invariant under strictly positive scalar dilation `c > 0`. -/
theorem IsReducedBoundedPair.smul_pos {p : BoundedConvexSet E × BoundedConvexSet E}
    (hp : IsReducedBoundedPair p) {c : ℝ≥0} (hc : 0 < c) :
    IsReducedBoundedPair (c • p.1, c • p.2) := by
  intro q hq
  obtain ⟨M, hM1, hM2⟩ := hp (c⁻¹ • q.1, c⁻¹ • q.2) (by
    simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hq.smul c⁻¹)
  refine ⟨c • M, ?_, ?_⟩
  · have := congrArg (fun x ↦ c • x) hM1
    simpa [smul_smul, mul_inv_cancel₀ hc.ne', smul_add] using this
  · have := congrArg (fun x ↦ c • x) hM2
    simpa [smul_smul, mul_inv_cancel₀ hc.ne', smul_add] using this

/-- The zero pair `(0, 0)` is reduced in every normed space. -/
theorem isReducedBoundedPair_zero :
    IsReducedBoundedPair (0 : BoundedConvexSet E × BoundedConvexSet E) := by
  intro q hq
  simp only [boundedPairEquiv_iff, Prod.fst_zero, Prod.snd_zero, zero_add] at hq
  exact ⟨q.1, by simp, by simp [hq]⟩

/-- The zero pair `(0, 0)` is minimal in every normed space. -/
theorem isMinimalBoundedPair_zero :
    IsMinimalBoundedPair (0 : BoundedConvexSet E × BoundedConvexSet E) :=
  isReducedBoundedPair_zero.isMinimalBoundedPair

/-- Every pair `(K, singleton v)` is reduced. -/
theorem isReducedBoundedPair_singleton_right (K : BoundedConvexSet E) (v : E) :
    IsReducedBoundedPair (K, BoundedConvexSet.singleton v) := by
  intro q hq
  simp only [boundedPairEquiv_iff] at hq
  refine ⟨(-v) +ᵥ q.2, ?_, ?_⟩
  · rw [← BoundedConvexSet.add_vadd, hq, BoundedConvexSet.singleton_add, vadd_vadd,
      neg_add_cancel, zero_vadd]
  · rw [BoundedConvexSet.singleton_add, vadd_vadd, add_neg_cancel, zero_vadd]

/-- Every pair `(singleton v, K)` is reduced. -/
theorem isReducedBoundedPair_singleton_left (v : E) (K : BoundedConvexSet E) :
    IsReducedBoundedPair (BoundedConvexSet.singleton v, K) :=
  (isReducedBoundedPair_singleton_right K v).swap

/-- Every pair `(K, 0)` is reduced. -/
theorem isReducedBoundedPair_zero_right (K : BoundedConvexSet E) :
    IsReducedBoundedPair (K, 0) := by
  simpa using isReducedBoundedPair_singleton_right K 0

/-- Every pair `(0, K)` is reduced. -/
theorem isReducedBoundedPair_zero_left (K : BoundedConvexSet E) :
    IsReducedBoundedPair (0, K) :=
  (isReducedBoundedPair_zero_right K).swap

/-- Every pair `(K, singleton v)` is minimal. -/
theorem isMinimalBoundedPair_singleton_right (K : BoundedConvexSet E) (v : E) :
    IsMinimalBoundedPair (K, BoundedConvexSet.singleton v) :=
  (isReducedBoundedPair_singleton_right K v).isMinimalBoundedPair

/-- Every pair `(singleton v, K)` is minimal. -/
theorem isMinimalBoundedPair_singleton_left (v : E) (K : BoundedConvexSet E) :
    IsMinimalBoundedPair (BoundedConvexSet.singleton v, K) :=
  (isReducedBoundedPair_singleton_left v K).isMinimalBoundedPair

/-- Every pair `(K, 0)` is minimal. -/
theorem isMinimalBoundedPair_zero_right (K : BoundedConvexSet E) :
    IsMinimalBoundedPair (K, 0) :=
  (isReducedBoundedPair_zero_right K).isMinimalBoundedPair

/-- Every pair `(0, K)` is minimal. -/
theorem isMinimalBoundedPair_zero_left (K : BoundedConvexSet E) :
    IsMinimalBoundedPair (0, K) :=
  (isReducedBoundedPair_zero_left K).isMinimalBoundedPair

/-- The **bounded translation property** holds for a pair `p` if every two minimal pairs
equivalent to `p` differ by a simultaneous translation vector `v : E`. -/
@[expose]
def HasBoundedTranslationProperty (p : BoundedConvexSet E × BoundedConvexSet E) : Prop :=
  ∀ q₁ q₂, BoundedPairEquiv p q₁ → IsMinimalBoundedPair q₁ →
    BoundedPairEquiv p q₂ → IsMinimalBoundedPair q₂ →
    ∃ v : E, (q₂.1 : Set E) = v +ᵥ (q₁.1 : Set E) ∧ (q₂.2 : Set E) = v +ᵥ (q₁.2 : Set E)

/-- Characterization of `PaperLib.Convex.HasBoundedTranslationProperty`. -/
theorem hasBoundedTranslationProperty_iff {p : BoundedConvexSet E × BoundedConvexSet E} :
    HasBoundedTranslationProperty p ↔
      ∀ q₁ q₂, BoundedPairEquiv p q₁ → IsMinimalBoundedPair q₁ →
        BoundedPairEquiv p q₂ → IsMinimalBoundedPair q₂ →
        ∃ v : E, (q₂.1 : Set E) = v +ᵥ (q₁.1 : Set E) ∧ (q₂.2 : Set E) = v +ᵥ (q₁.2 : Set E) :=
  Iff.rfl

/-- Componentwise `IsTranslateSet` consequences of
`PaperLib.Convex.HasBoundedTranslationProperty`. -/
theorem HasBoundedTranslationProperty.isTranslateSet
    {p : BoundedConvexSet E × BoundedConvexSet E} (hp : HasBoundedTranslationProperty p)
    {q₁ q₂ : BoundedConvexSet E × BoundedConvexSet E}
    (hq₁ : BoundedPairEquiv p q₁) (hmin₁ : IsMinimalBoundedPair q₁)
    (hq₂ : BoundedPairEquiv p q₂) (hmin₂ : IsMinimalBoundedPair q₂) :
    IsTranslateSet (q₁.1 : Set E) (q₂.1 : Set E) ∧
      IsTranslateSet (q₁.2 : Set E) (q₂.2 : Set E) := by
  obtain ⟨v, hv1, hv2⟩ := hp q₁ q₂ hq₁ hmin₁ hq₂ hmin₂
  exact ⟨⟨v, hv1⟩, ⟨v, hv2⟩⟩

/-- Any minimal pair equivalent to a reduced pair `p` is a simultaneous translate of `p`. -/
theorem IsReducedBoundedPair.eq_vadd_of_isMinimalBoundedPair
    {p : BoundedConvexSet E × BoundedConvexSet E} (hred : IsReducedBoundedPair p)
    {q : BoundedConvexSet E × BoundedConvexSet E} (heq : BoundedPairEquiv p q)
    (hmin : IsMinimalBoundedPair q) :
    ∃ v : E, q = (v +ᵥ p.1, v +ᵥ p.2) := by
  obtain ⟨M, hM1, hM2⟩ := hred q heq
  obtain ⟨v, hv⟩ := M.nonempty
  let S : BoundedConvexSet E := BoundedConvexSet.singleton v
  have hS_le : S ≤ M := by
    intro x hx
    rw [BoundedConvexSet.mem_singleton] at hx
    rwa [hx]
  have hr_eq : (p.1 + S, p.2 + S) = q := by
    refine hmin (p.1 + S, p.2 + S) ?_ ?_ ?_
    · rw [boundedPairEquiv_iff, hM1, hM2]
      dsimp
      ac_rfl
    · rw [hM1]
      exact add_le_add_right hS_le p.1
    · rw [hM2]
      exact add_le_add_right hS_le p.2
  have h1 : q.1 = v +ᵥ p.1 :=
    (congrArg Prod.fst hr_eq).symm.trans (BoundedConvexSet.add_singleton p.1 v)
  have h2 : q.2 = v +ᵥ p.2 :=
    (congrArg Prod.snd hr_eq).symm.trans (BoundedConvexSet.add_singleton p.2 v)
  exact ⟨v, Prod.ext h1 h2⟩

/-- Every reduced pair has the bounded translation property. -/
theorem IsReducedBoundedPair.hasBoundedTranslationProperty
    {p : BoundedConvexSet E × BoundedConvexSet E} (hred : IsReducedBoundedPair p) :
    HasBoundedTranslationProperty p := by
  intro q₁ q₂ hq₁ hmin₁ hq₂ hmin₂
  obtain ⟨v₁, rfl⟩ := hred.eq_vadd_of_isMinimalBoundedPair hq₁ hmin₁
  obtain ⟨v₂, rfl⟩ := hred.eq_vadd_of_isMinimalBoundedPair hq₂ hmin₂
  refine ⟨v₂ - v₁, ?_, ?_⟩
  · simp only [BoundedConvexSet.coe_vadd, vadd_vadd, sub_add_cancel]
  · simp only [BoundedConvexSet.coe_vadd, vadd_vadd, sub_add_cancel]

end BoundedMinimalPairs

/-! ### Support-function bridge on `BoundedConvexSet E` -/

namespace BoundedConvexSet

open _root_.Convex.BoundedConvexSet

section SupportFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The support function `h_K(f) = sup {f x | x ∈ K}` of a bounded closed convex set `K`
evaluated at a continuous linear functional `f : StrongDual ℝ E`. -/
@[expose]
noncomputable def supportFun (K : BoundedConvexSet E) (f : StrongDual ℝ E) : ℝ :=
  sSup (f '' (K : Set E))

/-- Definitional unfolding of `PaperLib.Convex.BoundedConvexSet.supportFun`. -/
theorem supportFun_def (K : BoundedConvexSet E) (f : StrongDual ℝ E) :
    supportFun K f = sSup (f '' (K : Set E)) :=
  rfl

/-- For every `f : StrongDual ℝ E`, `f '' (K : Set E)` is nonempty. -/
theorem image_nonempty (K : BoundedConvexSet E) (f : StrongDual ℝ E) :
    (f '' (K : Set E)).Nonempty :=
  K.nonempty.image f

/-- For every `f : StrongDual ℝ E`, `f '' (K : Set E)` is bounded above. -/
theorem bddAbove_image (K : BoundedConvexSet E) (f : StrongDual ℝ E) :
    BddAbove (f '' (K : Set E)) :=
  (f.lipschitzWith.isBounded_image K.isBounded).bddAbove

/-- For every `f : StrongDual ℝ E`, `f '' (K : Set E)` is bounded below. -/
theorem bddBelow_image (K : BoundedConvexSet E) (f : StrongDual ℝ E) :
    BddBelow (f '' (K : Set E)) :=
  (f.lipschitzWith.isBounded_image K.isBounded).bddBelow

/-- Every point `x ∈ K` satisfies `f x ≤ supportFun K f`. -/
theorem apply_le_supportFun {K : BoundedConvexSet E} (f : StrongDual ℝ E) {x : E} (hx : x ∈ K) :
    f x ≤ supportFun K f :=
  le_csSup (bddAbove_image K f) ⟨x, hx, rfl⟩

/-- `supportFun K f ≤ c` if and only if `f x ≤ c` for all `x ∈ K`. -/
theorem supportFun_le_iff {K : BoundedConvexSet E} {f : StrongDual ℝ E} {c : ℝ} :
    supportFun K f ≤ c ↔ ∀ x ∈ K, f x ≤ c := by
  rw [supportFun_def, csSup_le_iff (bddAbove_image K f) (image_nonempty K f)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    SetLike.mem_coe]

/-- The support function of `0 : BoundedConvexSet E` vanishes identically. -/
@[simp, grind =]
theorem supportFun_zero (f : StrongDual ℝ E) : supportFun (0 : BoundedConvexSet E) f = 0 := by
  rw [supportFun_def, coe_zero, Set.image_singleton, map_zero, csSup_singleton]

/-- Evaluating the support function at the zero functional yields `0`. -/
@[simp, grind =]
theorem supportFun_zero_right (K : BoundedConvexSet E) : supportFun K 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  exact le_antisymm (supportFun_le_iff.mpr fun _ _ ↦ le_rfl)
    (by simpa using apply_le_supportFun 0 hx₀)

/-- The support function of `singleton v` is evaluation at `v`. -/
@[simp, grind =]
theorem supportFun_singleton (v : E) (f : StrongDual ℝ E) :
    supportFun (singleton v) f = f v := by
  rw [supportFun_def, coe_singleton, Set.image_singleton, csSup_singleton]

/-- Taking the closure of `A + B` does not change the supremum of any `f : StrongDual ℝ E`. -/
theorem supportFun_closure_add (A B : BoundedConvexSet E) (f : StrongDual ℝ E) :
    sSup (f '' closure ((A : Set E) + (B : Set E))) = sSup (f '' ((A : Set E) + (B : Set E))) :=
  sSup_image_closure (A.nonempty.add B.nonempty) (A.isBounded.add B.isBounded) f

/-- Support functions are additive under Minkowski addition in `BoundedConvexSet E`. -/
@[simp, grind =]
theorem supportFun_add (A B : BoundedConvexSet E) (f : StrongDual ℝ E) :
    supportFun (A + B) f = supportFun A f + supportFun B f := by
  refine le_antisymm ?_ ?_
  · rw [supportFun_def, coe_add, supportFun_closure_add]
    refine csSup_le ((A.nonempty.add B.nonempty).image f) ?_
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    rw [map_add]
    exact add_le_add (apply_le_supportFun f ha) (apply_le_supportFun f hb)
  · have hB : ∀ b ∈ B, f b ≤ supportFun (A + B) f - supportFun A f := by
      intro b hb
      have hA : supportFun A f ≤ supportFun (A + B) f - f b := by
        refine supportFun_le_iff.mpr fun a ha ↦ ?_
        have hab : a + b ∈ A + B := by
          change a + b ∈ ((A + B : BoundedConvexSet E) : Set E)
          rw [coe_add]
          exact subset_closure (Set.add_mem_add ha hb)
        have hle := apply_le_supportFun f hab
        rw [map_add] at hle
        linarith
      linarith
    have hB_sup : supportFun B f ≤ supportFun (A + B) f - supportFun A f :=
      supportFun_le_iff.mpr hB
    linarith

/-- Support functions shift linearly under translation. -/
@[simp, grind =]
theorem supportFun_vadd (v : E) (K : BoundedConvexSet E) (f : StrongDual ℝ E) :
    supportFun (v +ᵥ K) f = f v + supportFun K f := by
  rw [vadd_eq_singleton_add, supportFun_add, supportFun_singleton]

/-- Support functions are positively homogeneous under `ℝ≥0`-scaling. -/
@[simp, grind =]
theorem supportFun_smul (c : ℝ≥0) (K : BoundedConvexSet E) (f : StrongDual ℝ E) :
    supportFun (c • K) f = (c : ℝ) * supportFun K f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hcpos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    refine le_antisymm (supportFun_le_iff.mpr ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (apply_le_supportFun f hx) hcpos.le
    · have hle : supportFun K f ≤ (c : ℝ)⁻¹ * supportFun (c • K) f := by
        refine supportFun_le_iff.mpr fun x hx ↦ ?_
        have hcx : (c : ℝ) • x ∈ c • K := Set.smul_mem_smul_set hx
        have hfcx := apply_le_supportFun f hcx
        rw [map_smul, smul_eq_mul] at hfcx
        exact (le_inv_mul_iff₀ hcpos).mpr hfcx
      calc (c : ℝ) * supportFun K f
          ≤ (c : ℝ) * ((c : ℝ)⁻¹ * supportFun (c • K) f) :=
            mul_le_mul_of_nonneg_left hle hcpos.le
        _ = supportFun (c • K) f := by
            rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

/-- The support function on `BoundedConvexSet E` agrees with `ConvexBody.supportFun` on embedded
convex bodies. -/
@[simp]
theorem supportFun_ofConvexBody (K : ConvexBody E) (f : StrongDual ℝ E) :
    supportFun (ofConvexBody K) f = K.supportFun f := by
  rw [supportFun_def, ConvexBody.supportFun_def, coe_ofConvexBody]

/-- Support functions are monotone with respect to inclusion on `BoundedConvexSet E`. -/
@[gcongr]
theorem supportFun_mono {K L : BoundedConvexSet E} (h : K ≤ L) (f : StrongDual ℝ E) :
    supportFun K f ≤ supportFun L f :=
  supportFun_le_iff.mpr fun _ hx ↦ apply_le_supportFun f (h hx)

/-- Inclusion `K ≤ L` in `BoundedConvexSet E` holds if and only if
`supportFun K ≤ supportFun L` pointwise on `StrongDual ℝ E`. -/
theorem le_iff_forall_supportFun_le {K L : BoundedConvexSet E} :
    K ≤ L ↔ ∀ f : StrongDual ℝ E, supportFun K f ≤ supportFun L f := by
  refine ⟨fun hKL f ↦ supportFun_mono hKL f, fun hle x₀ hx₀ ↦ ?_⟩
  by_contra hx₀L
  obtain ⟨f, u, hfL, hfx₀⟩ := geometric_hahn_banach_closed_point L.convex L.isClosed hx₀L
  have hLu : supportFun L f ≤ u := supportFun_le_iff.mpr fun y hy ↦ (hfL y hy).le
  linarith [hfx₀.trans_le (apply_le_supportFun f hx₀), hle f]

/-- Two elements of `BoundedConvexSet E` are equal if and only if they have the same support
function. -/
theorem eq_iff_supportFun_eq {K L : BoundedConvexSet E} :
    K = L ↔ supportFun K = supportFun L := by
  rw [le_antisymm_iff, le_iff_forall_supportFun_le, le_iff_forall_supportFun_le, funext_iff]
  exact ⟨fun ⟨h1, h2⟩ f ↦ le_antisymm (h1 f) (h2 f), fun h ↦ ⟨fun f ↦ (h f).le, fun f ↦ (h f).ge⟩⟩

end SupportFunction

end BoundedConvexSet

/-- Support-function characterization of `PaperLib.Convex.BoundedPairEquiv`. -/
theorem boundedPairEquiv_iff_supportFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : BoundedConvexSet E × BoundedConvexSet E} :
    BoundedPairEquiv p q ↔
      ∀ f : StrongDual ℝ E, BoundedConvexSet.supportFun p.1 f + BoundedConvexSet.supportFun q.2 f =
        BoundedConvexSet.supportFun p.2 f + BoundedConvexSet.supportFun q.1 f := by
  rw [boundedPairEquiv_iff, BoundedConvexSet.eq_iff_supportFun_eq, funext_iff]
  simp only [BoundedConvexSet.supportFun_add]

/-! ### Weak closedness, weak compactness, and existence in reflexive spaces -/

section WeakCompactnessAndExistence

/-- Every norm-closed convex subset of a real normed space is weakly closed. -/
theorem isClosed_toWeakSpace_image_of_isClosed_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs_closed : IsClosed s) (hs_conv : Convex ℝ s) :
    IsClosed (toWeakSpace ℝ E '' s) := by
  rw [← closure_eq_iff_isClosed, ← hs_conv.toWeakSpace_closure ℝ, hs_closed.closure_eq]

/-- Every norm-closed norm-bounded convex subset of a reflexive real normed space is weakly
compact. -/
theorem isCompact_toWeakSpace_image_of_reflexive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {s : Set E} (hs_closed : IsClosed s) (hs_bdd : Bornology.IsBounded s)
    (hs_conv : Convex ℝ s) :
    IsCompact (toWeakSpace ℝ E '' s) := by
  rw [← hs_closed.closure_eq, hs_conv.toWeakSpace_closure ℝ]
  exact TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hs_bdd

namespace BoundedConvexSet

open _root_.Convex.BoundedConvexSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weak-topology image of any `K : BoundedConvexSet E` is weakly closed. -/
theorem isClosed_toWeakSpace_image (K : BoundedConvexSet E) :
    IsClosed (toWeakSpace ℝ E '' (K : Set E)) :=
  isClosed_toWeakSpace_image_of_isClosed_of_convex K.isClosed K.convex

/-- In a reflexive normed space, the weak-topology image of any `K : BoundedConvexSet E` is
weakly compact. -/
theorem isCompact_toWeakSpace_image
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (K : BoundedConvexSet E) :
    IsCompact (toWeakSpace ℝ E '' (K : Set E)) :=
  isCompact_toWeakSpace_image_of_reflexive hrefl K.isClosed K.isBounded K.convex

/-- In a reflexive normed space, the intersection of a nonempty downward-directed family of
bounded closed convex sets is nonempty. -/
theorem nonempty_iInter_of_directed_of_reflexive
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ι : Type*} [Nonempty ι] (K : ι → BoundedConvexSet E) (hK_dir : Directed (· ≥ ·) K) :
    (⋂ i : ι, (K i : Set E)).Nonempty := by
  let W : ι → Set (WeakSpace ℝ E) := fun i ↦ toWeakSpace ℝ E '' (K i : Set E)
  have hW_dir : Directed (· ⊇ ·) W := by
    intro i j
    obtain ⟨k, hki, hkj⟩ := hK_dir i j
    exact ⟨k, Set.image_mono hki, Set.image_mono hkj⟩
  have hW_ne : (⋂ i : ι, W i).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed W hW_dir
      (fun i ↦ (K i).nonempty.image _)
      (fun i ↦ isCompact_toWeakSpace_image hrefl (K i))
      (fun i ↦ isClosed_toWeakSpace_image (K i))
  obtain ⟨w, hw⟩ := hW_ne
  obtain ⟨x, rfl⟩ := (toWeakSpace ℝ E).surjective w
  refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hmem := Set.mem_iInter.mp hw i
  rwa [(toWeakSpace ℝ E).injective.mem_set_image] at hmem

/-- The intersection of a nonempty downward-directed family in `BoundedConvexSet E` over a
reflexive space, bundled as a `BoundedConvexSet E`. -/
@[expose]
noncomputable def iInfDirected
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ι : Type*} [Nonempty ι] (K : ι → BoundedConvexSet E) (hK_dir : Directed (· ≥ ·) K) :
    BoundedConvexSet E where
  carrier := ⋂ i : ι, (K i : Set E)
  nonempty' := nonempty_iInter_of_directed_of_reflexive hrefl K hK_dir
  isClosed' := isClosed_iInter fun i ↦ (K i).isClosed
  isBounded' := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (K i₀).isBounded.subset (Set.iInter_subset _ i₀)
  convex' := convex_iInter fun i ↦ (K i).convex

@[simp, norm_cast]
theorem coe_iInfDirected
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ι : Type*} [Nonempty ι] (K : ι → BoundedConvexSet E) (hK_dir : Directed (· ≥ ·) K) :
    (iInfDirected hrefl K hK_dir : Set E) = ⋂ i : ι, (K i : Set E) :=
  rfl

/-- `iInfDirected` is a lower bound of the directed family. -/
theorem iInfDirected_le
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ι : Type*} [Nonempty ι] (K : ι → BoundedConvexSet E) (hK_dir : Directed (· ≥ ·) K) (i : ι) :
    iInfDirected hrefl K hK_dir ≤ K i :=
  Set.iInter_subset _ i

/-- In a reflexive normed space, the support function of a nonempty downward-directed
intersection in `BoundedConvexSet E` equals the pointwise infimum of the support functions. -/
theorem supportFun_iInfDirected
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ι : Type*} [Nonempty ι] (K : ι → BoundedConvexSet E) (hK_dir : Directed (· ≥ ·) K)
    (f : StrongDual ℝ E) :
    supportFun (iInfDirected hrefl K hK_dir) f = ⨅ i : ι, supportFun (K i) f := by
  set K_inf := iInfDirected hrefl K hK_dir
  have hbdd : BddBelow (Set.range fun i : ι ↦ supportFun (K i) f) := by
    obtain ⟨x₀, hx₀⟩ := K_inf.nonempty
    refine ⟨f x₀, Set.forall_mem_range.mpr fun i ↦ ?_⟩
    exact apply_le_supportFun f (iInfDirected_le hrefl K hK_dir i hx₀)
  refine le_antisymm ?_ ?_
  · -- Step 1: monotonicity gives `h_{K_inf}(f) ≤ ⨅ i, h_{K_i}(f)`.
    refine le_ciInf fun i ↦ ?_
    exact supportFun_le_iff.mpr fun x hx ↦
      apply_le_supportFun f (iInfDirected_le hrefl K hK_dir i hx)
  · -- Step 2: if strictly smaller, separate by `s` and apply weak Cantor intersection.
    by_contra! hlt
    set s : ℝ := (supportFun K_inf f + ⨅ i : ι, supportFun (K i) f) / 2
    have hs_gt : supportFun K_inf f < s := by dsimp [s]; linarith
    have hs_lt : s < ⨅ i : ι, supportFun (K i) f := by dsimp [s]; linarith
    let T : ι → Set E := fun i ↦ (K i : Set E) ∩ {x : E | s ≤ f x}
    let W : ι → Set (WeakSpace ℝ E) := fun i ↦ toWeakSpace ℝ E '' T i
    have hT_ne : ∀ i : ι, (T i).Nonempty := by
      intro i
      have hsi : s < supportFun (K i) f := hs_lt.trans_le (ciInf_le hbdd i)
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hle : supportFun (K i) f ≤ s := by
        refine supportFun_le_iff.mpr fun x hx ↦ ?_
        by_contra hfx
        have hmem : x ∈ T i := ⟨hx, le_of_not_ge hfx⟩
        rw [h_empty] at hmem
        exact hmem
      linarith
    have hT_closed : ∀ i : ι, IsClosed (T i) := fun i ↦
      (K i).isClosed.inter (isClosed_le continuous_const f.continuous)
    have hT_bdd : ∀ i : ι, Bornology.IsBounded (T i) := fun i ↦
      (K i).isBounded.subset Set.inter_subset_left
    have hT_conv : ∀ i : ι, Convex ℝ (T i) := by
      intro i
      refine (K i).convex.inter ?_
      exact (convex_Ici s).linear_preimage f.toLinearMap
    have hW_dir : Directed (· ⊇ ·) W := by
      intro i j
      obtain ⟨k, hki, hkj⟩ := hK_dir i j
      exact ⟨k, Set.image_mono (Set.inter_subset_inter_left _ hki),
        Set.image_mono (Set.inter_subset_inter_left _ hkj)⟩
    have hW_ne : (⋂ i : ι, W i).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed W hW_dir
        (fun i ↦ (hT_ne i).image _)
        (fun i ↦ isCompact_toWeakSpace_image_of_reflexive hrefl (hT_closed i) (hT_bdd i)
          (hT_conv i))
        (fun i ↦ isClosed_toWeakSpace_image_of_isClosed_of_convex (hT_closed i) (hT_conv i))
    obtain ⟨w, hw⟩ := hW_ne
    obtain ⟨x, rfl⟩ := (toWeakSpace ℝ E).surjective w
    have hx_all : ∀ i : ι, x ∈ T i := fun i ↦ by
      have hmem := Set.mem_iInter.mp hw i
      rwa [(toWeakSpace ℝ E).injective.mem_set_image] at hmem
    have hx_inf : x ∈ K_inf := by
      change x ∈ (K_inf : Set E)
      rw [coe_iInfDirected, Set.mem_iInter]
      exact fun i ↦ (hx_all i).1
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hfx_ge : s ≤ f x := (hx_all i₀).2
    have hfx_le : f x ≤ supportFun K_inf f := apply_le_supportFun f hx_inf
    linarith

end BoundedConvexSet

/-- **Existence of minimal bounded convex pairs in reflexive spaces**
(Pallaschke–Scholtes–Urbański 1991): in any reflexive real normed space, every pair `(A, B)` of
bounded closed convex sets dominates a minimal equivalent pair `(A₀, B₀)` with `A₀ ≤ A` and
`B₀ ≤ B`. -/
theorem exists_minimalBoundedPair_of_reflexive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (p : BoundedConvexSet E × BoundedConvexSet E) :
    ∃ q : BoundedConvexSet E × BoundedConvexSet E,
      BoundedPairEquiv p q ∧ q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ IsMinimalBoundedPair q := by
  let S : Set (BoundedConvexSet E × BoundedConvexSet E) :=
    {q | BoundedPairEquiv p q ∧ q ≤ p}
  have hpS : p ∈ S := ⟨boundedPairEquiv_refl p, le_rfl⟩
  -- Step 1: apply Zorn's lemma to find a minimal element in `{q | p ~ q ∧ q ≤ p}`.
  have hzorn : ∃ m, m ≤ p ∧ Minimal (· ∈ S) m := by
    refine zorn_ge_nonempty₀ S ?_ p hpS
    intro c hcS hc y hy
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    let K : c → BoundedConvexSet E := fun q ↦ q.1.1
    let L : c → BoundedConvexSet E := fun q ↦ q.1.2
    have hdir : Directed (· ≥ ·) (fun q : c ↦ q.1) := by
      intro i j
      by_cases hij : i.1 = j.1
      · exact ⟨i, le_rfl, le_of_eq hij⟩
      · rcases hc i.2 j.2 (fun h ↦ hij h) with hle | hle
        · exact ⟨j, hle, le_rfl⟩
        · exact ⟨i, le_rfl, hle⟩
    have hK_dir : Directed (· ≥ ·) K := fun i j ↦ by
      obtain ⟨k, hki, hkj⟩ := hdir i j
      exact ⟨k, hki.1, hkj.1⟩
    have hL_dir : Directed (· ≥ ·) L := fun i j ↦ by
      obtain ⟨k, hki, hkj⟩ := hdir i j
      exact ⟨k, hki.2, hkj.2⟩
    let K_inf : BoundedConvexSet E := BoundedConvexSet.iInfDirected hrefl K hK_dir
    let L_inf : BoundedConvexSet E := BoundedConvexSet.iInfDirected hrefl L hL_dir
    let q_inf : BoundedConvexSet E × BoundedConvexSet E := (K_inf, L_inf)
    have hq_lb : ∀ z ∈ c, q_inf ≤ z := fun z hz ↦
      ⟨BoundedConvexSet.iInfDirected_le hrefl K hK_dir ⟨z, hz⟩,
        BoundedConvexSet.iInfDirected_le hrefl L hL_dir ⟨z, hz⟩⟩
    have hq_le_p : q_inf ≤ p := (hq_lb y hy).trans (hcS hy).2
    -- Step 2: show `p ~ q_inf` via support-function continuity along directed intersections.
    have hq_equiv : BoundedPairEquiv p q_inf := by
      rw [boundedPairEquiv_iff_supportFun]
      intro f
      have hbdd_K : BddBelow (Set.range fun i : c ↦ BoundedConvexSet.supportFun (K i) f) := by
        obtain ⟨x₀, hx₀⟩ := K_inf.nonempty
        exact ⟨f x₀, Set.forall_mem_range.mpr fun i ↦
          BoundedConvexSet.apply_le_supportFun f
            (BoundedConvexSet.iInfDirected_le hrefl K hK_dir i hx₀)⟩
      have hbdd_L : BddBelow (Set.range fun i : c ↦ BoundedConvexSet.supportFun (L i) f) := by
        obtain ⟨y₀, hy₀⟩ := L_inf.nonempty
        exact ⟨f y₀, Set.forall_mem_range.mpr fun i ↦
          BoundedConvexSet.apply_le_supportFun f
            (BoundedConvexSet.iInfDirected_le hrefl L hL_dir i hy₀)⟩
      have hpt : ∀ i : c, BoundedConvexSet.supportFun p.1 f + BoundedConvexSet.supportFun (L i) f =
          BoundedConvexSet.supportFun p.2 f + BoundedConvexSet.supportFun (K i) f := fun i ↦
        boundedPairEquiv_iff_supportFun.mp (hcS i.2).1 f
      calc BoundedConvexSet.supportFun p.1 f + BoundedConvexSet.supportFun L_inf f
          = BoundedConvexSet.supportFun p.1 f +
              ⨅ i : c, BoundedConvexSet.supportFun (L i) f := by
            rw [BoundedConvexSet.supportFun_iInfDirected]
        _ = ⨅ i : c, (BoundedConvexSet.supportFun p.1 f + BoundedConvexSet.supportFun (L i) f) :=
            const_add_ciInf (BoundedConvexSet.supportFun p.1 f) hbdd_L
        _ = ⨅ i : c, (BoundedConvexSet.supportFun p.2 f + BoundedConvexSet.supportFun (K i) f) := by
            refine congrArg iInf (funext hpt)
        _ = BoundedConvexSet.supportFun p.2 f +
              ⨅ i : c, BoundedConvexSet.supportFun (K i) f :=
            (const_add_ciInf (BoundedConvexSet.supportFun p.2 f) hbdd_K).symm
        _ = BoundedConvexSet.supportFun p.2 f + BoundedConvexSet.supportFun K_inf f := by
            rw [← BoundedConvexSet.supportFun_iInfDirected]
    exact ⟨q_inf, ⟨hq_equiv, hq_le_p⟩, hq_lb⟩
  -- Step 3: deduce minimality of `m` in the full equivalence class.
  obtain ⟨m, hm_le, hm_min⟩ := hzorn
  refine ⟨m, hm_min.1.1, hm_le.1, hm_le.2, ?_⟩
  intro q hmq hq1 hq2
  have hqm : q ≤ m := ⟨hq1, hq2⟩
  have hqS : q ∈ S := ⟨hm_min.1.1.trans hmq, hqm.trans hm_le⟩
  exact le_antisymm hqm (hm_min.2 hqS hqm)

/-- **Existence of minimal bounded convex pairs in finite-dimensional normed spaces**: every
pair `(A, B)` of bounded closed convex sets dominates a minimal equivalent pair `(A₀, B₀)`. -/
theorem exists_minimalBoundedPair_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : BoundedConvexSet E × BoundedConvexSet E) :
    ∃ q : BoundedConvexSet E × BoundedConvexSet E,
      BoundedPairEquiv p q ∧ q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ IsMinimalBoundedPair q :=
  exists_minimalBoundedPair_of_reflexive
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional p

end WeakCompactnessAndExistence

/-! ### Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def closedUnitBallFin2 : BoundedConvexSet (EuclideanSpace ℝ (Fin 2)) :=
  BoundedConvexSet.ofConvexBody (ConvexBody.closedBall 0 1 zero_le_one)

private lemma mem_closedUnitBallFin2 {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedUnitBallFin2 ↔ ‖x‖ ≤ 1 := by
  change x ∈ (BoundedConvexSet.ofConvexBody (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1 zero_le_one) : Set (EuclideanSpace ℝ (Fin 2))) ↔ ‖x‖ ≤ 1
  rw [BoundedConvexSet.coe_ofConvexBody, ConvexBody.coe_closedBall, Metric.mem_closedBall,
    dist_zero_right]

private theorem isReduced_and_isMinimal_zero_fin2 :
    IsReducedBoundedPair (0 : BoundedConvexSet (EuclideanSpace ℝ (Fin 2)) ×
        BoundedConvexSet (EuclideanSpace ℝ (Fin 2))) ∧
      IsMinimalBoundedPair (0 : BoundedConvexSet (EuclideanSpace ℝ (Fin 2)) ×
        BoundedConvexSet (EuclideanSpace ℝ (Fin 2))) :=
  ⟨isReducedBoundedPair_zero, isMinimalBoundedPair_zero⟩

private theorem isMinimalBoundedPair_singleton_and_unitBall_zero_fin2
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsMinimalBoundedPair (BoundedConvexSet.singleton v, 0) ∧
      IsMinimalBoundedPair (closedUnitBallFin2, 0) :=
  ⟨isMinimalBoundedPair_singleton_left v 0, isMinimalBoundedPair_zero_right closedUnitBallFin2⟩

private theorem not_isMinimalBoundedPair_closedUnitBall_diag_fin2 :
    BoundedPairEquiv (closedUnitBallFin2, closedUnitBallFin2) 0 ∧
      ¬ IsMinimalBoundedPair (closedUnitBallFin2, closedUnitBallFin2) := by
  refine ⟨by simp, not_isMinimalBoundedPair_diag_of_ne_singleton fun v h ↦ ?_⟩
  have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ closedUnitBallFin2 := by
    rw [mem_closedUnitBallFin2, PiLp.norm_single, norm_one]
  have hneg1 : -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ closedUnitBallFin2 := by
    rw [mem_closedUnitBallFin2, norm_neg, PiLp.norm_single, norm_one]
  rw [h, BoundedConvexSet.mem_singleton] at h1 hneg1
  have hcoord := congrArg (fun x ↦ x 0) (h1.trans hneg1.symm)
  simp only [PiLp.neg_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte] at hcoord
  linarith

end Witnesses

end PaperLib.Convex
