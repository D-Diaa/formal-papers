module

public import PaperLib.KnotTheory.Virtual.GaussParity.ArrowAlgebra

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Virtual Linking Numbers, Component Crossing-Point Parity, and Endpoint-Rank Parity

Intra-component and inter-component Gauss arrows, directed virtual linking numbers
`directedLinkingNumber`, `lk12`, `lk21`, `interComponentWrithe`, and `linkingNumber` with full
invariance under `GaussReidemeisterEquiv`, component crossing-point parity for `2`-component links,
separation of the `2`-component unlink, virtual Hopf link, and classical Hopf link, and the exact
endpoint-rank difference formula for Manturov's inner endpoint count on arbitrary well-formed
`1`-component Gauss diagrams.

## Main definitions

* `PaperLib.KnotTheory.Virtual.GaussArrow.IsIntraComponent`,
  `PaperLib.KnotTheory.Virtual.GaussArrow.IsInterComponent`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.intraComponentArrows`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.interComponentArrows`:
  intra-component and inter-component arrow predicates and subdiagrams.
* `PaperLib.KnotTheory.Virtual.GaussDiagram.directedLinkingNumber`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.lk12`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.lk21`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.interComponentWrithe`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.linkingNumber`:
  directed and total virtual linking numbers on Gauss diagrams.
* `PaperLib.KnotTheory.Virtual.GaussDiagram.componentCrossingPoints`:
  component crossing-point count on component `k`.
* `PaperLib.KnotTheory.Virtual.twoComponentUnlink`,
  `PaperLib.KnotTheory.Virtual.virtualHopfDiagram`,
  `PaperLib.KnotTheory.Virtual.classicalHopfDiagram`:
  canonical `2`-component link witnesses.

## Main results

* `PaperLib.KnotTheory.Virtual.GaussDiagram.disjoint_intraComponentArrows_interComponentArrows`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.intraComponentArrows_union_interComponentArrows`:
  partition of arrows into intra-component and inter-component crossings.
* `PaperLib.KnotTheory.Virtual.GaussDiagram.interComponentWrithe_eq_lk12_add_lk21`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.directedLinkingNumber_eq_of_gaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.lk12_eq_of_gaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.lk21_eq_of_gaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.interComponentWrithe_eq_of_gaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.linkingNumber_eq_of_gaussReidemeisterEquiv`:
  writhe decomposition and Reidemeister invariance of directed and total virtual linking numbers.
* `PaperLib.KnotTheory.Virtual.GaussDiagram.two_mul_linkingNumber_eq_interComponentWrithe`,
  `GaussDiagram.forall_even_componentCrossingPoints_iff_even_interComponentArrows`,
  `GaussDiagram.even_interComponentWrithe_iff_forall_even_componentCrossingPoints` (in
  `PaperLib.KnotTheory.Virtual`): component crossing-point parity characterization for
  `2`-component links.
* `PaperLib.KnotTheory.Virtual.not_gaussReidemeisterEquiv_twoComponentUnlink_virtualHopfDiagram`,
  `PaperLib.KnotTheory.Virtual.not_gaussReidemeisterEquiv_twoComponentUnlink_classicalHopfDiagram`,
  `PaperLib.KnotTheory.Virtual.not_gaussReidemeisterEquiv_virtualHopfDiagram_classicalHopfDiagram`,
  `PaperLib.KnotTheory.Virtual.forall_even_componentCrossingPoints_classicalHopfDiagram`,
  `PaperLib.KnotTheory.Virtual.not_forall_even_componentCrossingPoints_virtualHopfDiagram`:
  pairwise Reidemeister separation and component parity witnesses for `2`-component links.
* `PaperLib.KnotTheory.Virtual.card_componentPositions_one_eq_two_mul_card`,
  `PaperLib.KnotTheory.Virtual.innerEndpointCount_add_one_eq_sub_endpointRank`,
  `PaperLib.KnotTheory.Virtual.odd_innerEndpointCount_iff_endpointRank_mod_two`:
  exact endpoint-rank difference and modulo-`2` parity criterion on arbitrary well-formed
  `1`-component Gauss diagrams.

## References

* M. Goussarov, M. Polyak, and O. Viro, *Finite-type invariants of classical and virtual knots*,
  Topology **39** (2000), no. 5, 1045–1068, DOI `10.1016/s0040-9383(99)00054-3`.
* L. H. Kauffman, *Virtual knot theory*, European J. Combin. **20** (1999), 663–690,
  DOI `10.1006/eujc.1999.0314`.
* L. H. Kauffman, *A self-linking invariant of virtual knots*, Fund. Math. **184** (2004),
  135–158, DOI `10.4064/fm184-0-10`.
* V. O. Manturov, *Parity in knot theory*, Mat. Sb. **201** (2010), no. 5, 65–110; English
  transl. in Sb. Math. **201** (2010), no. 5, 693–733, DOI `10.1070/sm2010v201n05abeh004089`.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York (1997), DOI `10.1007/978-1-4612-0691-0`, ISBN `0-387-98254-X`.

## Tags

virtual knot, Gauss diagram, virtual linking number, component parity, endpoint rank, Hopf link
-/

public section

namespace PaperLib.KnotTheory.Virtual

/-! ### Part 1: Intra-Component and Inter-Component Arrows -/

namespace GaussArrow

variable {c : ℕ}

/-- An arrow is intra-component if its tail and head lie on the same component. -/
@[expose] def IsIntraComponent (a : GaussArrow c) : Prop := a.tailComp = a.headComp

@[simp, grind =]
lemma isIntraComponent_iff (a : GaussArrow c) :
    a.IsIntraComponent ↔ a.tailComp = a.headComp := Iff.rfl

/-- Computable decidability of `GaussArrow.IsIntraComponent`. -/
@[instance_reducible]
instance instDecidableIsIntraComponent (a : GaussArrow c) : Decidable a.IsIntraComponent :=
  inferInstanceAs (Decidable (a.tailComp = a.headComp))

/-- An arrow is inter-component if its tail and head lie on distinct components. -/
@[expose] def IsInterComponent (a : GaussArrow c) : Prop := a.tailComp ≠ a.headComp

@[simp, grind =]
lemma isInterComponent_iff (a : GaussArrow c) :
    a.IsInterComponent ↔ a.tailComp ≠ a.headComp := Iff.rfl

/-- Computable decidability of `GaussArrow.IsInterComponent`. -/
@[instance_reducible]
instance instDecidableIsInterComponent (a : GaussArrow c) : Decidable a.IsInterComponent :=
  inferInstanceAs (Decidable (a.tailComp ≠ a.headComp))

@[grind =]
lemma isIntraComponent_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).IsIntraComponent ↔ a.IsIntraComponent := Iff.rfl

@[grind =]
lemma isInterComponent_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).IsInterComponent ↔ a.IsInterComponent := Iff.rfl

end GaussArrow

namespace GaussDiagram

variable {c : ℕ}

/-- Subdiagram of intra-component arrows of `D`. -/
@[expose] def intraComponentArrows (D : GaussDiagram c) : GaussDiagram c :=
  D.filter GaussArrow.IsIntraComponent

lemma intraComponentArrows_def (D : GaussDiagram c) :
    D.intraComponentArrows = D.filter GaussArrow.IsIntraComponent := rfl

@[simp, grind =]
lemma mem_intraComponentArrows {D : GaussDiagram c} {a : GaussArrow c} :
    a ∈ D.intraComponentArrows ↔ a ∈ D ∧ a.IsIntraComponent := Finset.mem_filter

@[simp, grind =]
lemma intraComponentArrows_empty :
    (∅ : GaussDiagram c).intraComponentArrows = ∅ := Finset.filter_empty _

/-- Subdiagram of inter-component arrows of `D`. -/
@[expose] def interComponentArrows (D : GaussDiagram c) : GaussDiagram c :=
  D.filter GaussArrow.IsInterComponent

lemma interComponentArrows_def (D : GaussDiagram c) :
    D.interComponentArrows = D.filter GaussArrow.IsInterComponent := rfl

@[simp, grind =]
lemma mem_interComponentArrows {D : GaussDiagram c} {a : GaussArrow c} :
    a ∈ D.interComponentArrows ↔ a ∈ D ∧ a.IsInterComponent := Finset.mem_filter

@[simp, grind =]
lemma interComponentArrows_empty :
    (∅ : GaussDiagram c).interComponentArrows = ∅ := Finset.filter_empty _

/-- Intra-component and inter-component arrows of `D` are disjoint. -/
theorem disjoint_intraComponentArrows_interComponentArrows (D : GaussDiagram c) :
    Disjoint D.intraComponentArrows D.interComponentArrows :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_interComponentArrows.mp h₂).2 (mem_intraComponentArrows.mp h₁).2

/-- Every Gauss diagram is the union of its intra-component and inter-component arrows. -/
@[simp]
theorem intraComponentArrows_union_interComponentArrows (D : GaussDiagram c) :
    D.intraComponentArrows ∪ D.interComponentArrows = D := by
  ext a; simp only [Finset.mem_union, mem_intraComponentArrows, mem_interComponentArrows,
    GaussArrow.isIntraComponent_iff, GaussArrow.isInterComponent_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun ha ↦ (em _).imp (And.intro ha) (And.intro ha)⟩

/-! ### Part 2: Directed and Total Virtual Linking Numbers -/

/-- Directed virtual linking number `lk_{i/j}(D)`: signed count of arrows with over-strand on
component `i` and under-strand on component `j`. -/
@[expose] def directedLinkingNumber (D : GaussDiagram c) (i j : Fin c) : ℤ :=
  ∑ a ∈ D.filter (fun a ↦ a.tailComp = i ∧ a.headComp = j), a.signInt

lemma directedLinkingNumber_def (D : GaussDiagram c) (i j : Fin c) :
    D.directedLinkingNumber i j =
      ∑ a ∈ D.filter (fun a ↦ a.tailComp = i ∧ a.headComp = j), a.signInt := rfl

lemma directedLinkingNumber_eq_sum_ite (D : GaussDiagram c) (i j : Fin c) :
    D.directedLinkingNumber i j =
      ∑ a ∈ D, if a.tailComp = i ∧ a.headComp = j then a.signInt else 0 := by
  rw [directedLinkingNumber_def, Finset.sum_filter]

@[simp, grind =]
lemma directedLinkingNumber_empty (i j : Fin c) :
    (∅ : GaussDiagram c).directedLinkingNumber i j = 0 := by simp [directedLinkingNumber]

/-- Virtual linking number `lk_{1/2}(D)` of component `0` over component `1`. -/
@[expose] def lk12 (D : GaussDiagram 2) : ℤ := D.directedLinkingNumber 0 1

lemma lk12_def (D : GaussDiagram 2) : D.lk12 = D.directedLinkingNumber 0 1 := rfl

@[simp, grind =]
lemma lk12_empty : (∅ : GaussDiagram 2).lk12 = 0 := directedLinkingNumber_empty 0 1

/-- Virtual linking number `lk_{2/1}(D)` of component `1` over component `0`. -/
@[expose] def lk21 (D : GaussDiagram 2) : ℤ := D.directedLinkingNumber 1 0

lemma lk21_def (D : GaussDiagram 2) : D.lk21 = D.directedLinkingNumber 1 0 := rfl

@[simp, grind =]
lemma lk21_empty : (∅ : GaussDiagram 2).lk21 = 0 := directedLinkingNumber_empty 1 0

/-- Inter-component writhe `∑_{a ∈ D_inter} σ(ε(a))` of a `2`-component Gauss diagram. -/
@[expose] def interComponentWrithe (D : GaussDiagram 2) : ℤ :=
  ∑ a ∈ D.interComponentArrows, a.signInt

lemma interComponentWrithe_def (D : GaussDiagram 2) :
    D.interComponentWrithe = ∑ a ∈ D.interComponentArrows, a.signInt := rfl

@[simp, grind =]
lemma interComponentWrithe_empty : (∅ : GaussDiagram 2).interComponentWrithe = 0 := by
  simp [interComponentWrithe]

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- On a `2`-component link diagram, the inter-component writhe equals `lk_{1/2} + lk_{2/1}`. -/
theorem interComponentWrithe_eq_lk12_add_lk21 (D : GaussDiagram 2) :
    D.interComponentWrithe = D.lk12 + D.lk21 := by
  have hpart : D.interComponentArrows =
      D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1) ∪
        D.filter (fun a ↦ a.tailComp = 1 ∧ a.headComp = 0) := by
    ext a; simp only [mem_interComponentArrows, GaussArrow.isInterComponent_iff, Finset.mem_union,
      Finset.mem_filter]
    refine ⟨?_, fun h ↦ h.elim (fun ⟨ha, ht, hh⟩ ↦ ⟨ha, by simp [ht, hh]⟩)
      (fun ⟨ha, ht, hh⟩ ↦ ⟨ha, by simp [ht, hh]⟩)⟩
    rintro ⟨ha, hne⟩
    rcases fin2_eq_zero_or_one a.tailComp with ht | ht <;>
      rcases fin2_eq_zero_or_one a.headComp with hh | hh
    · exact False.elim (hne (ht.trans hh.symm))
    · exact Or.inl ⟨ha, ht, hh⟩
    · exact Or.inr ⟨ha, ht, hh⟩
    · exact False.elim (hne (ht.trans hh.symm))
  have hdisj : Disjoint (D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1))
      (D.filter (fun a ↦ a.tailComp = 1 ∧ a.headComp = 0)) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      have h0 := (Finset.mem_filter.mp h₁).2.1; have h1 := (Finset.mem_filter.mp h₂).2.1
      rw [h0] at h1; cases h1
  rw [interComponentWrithe_def, hpart, Finset.sum_union hdisj, lk12_def, lk21_def,
    directedLinkingNumber_def, directedLinkingNumber_def]

/-- Total virtual linking number `lk(D) = interComponentWrithe(D) / 2` of a `2`-component link. -/
@[expose] def linkingNumber (D : GaussDiagram 2) : ℤ := D.interComponentWrithe / 2

lemma linkingNumber_def (D : GaussDiagram 2) :
    D.linkingNumber = D.interComponentWrithe / 2 := rfl

@[simp, grind =]
lemma linkingNumber_empty : (∅ : GaussDiagram 2).linkingNumber = 0 := by simp [linkingNumber]

private lemma directedLinkingNumber_reparamDiagram {f : Fin c → ℕ → ℕ}
    (hf : ∀ m, StrictMono (f m)) (D : GaussDiagram c) (i j : Fin c) :
    (reparamDiagram f D).directedLinkingNumber i j = D.directedLinkingNumber i j := by
  have hinj := GaussArrow.reparam_injective (fun m ↦ (hf m).injective)
  rw [directedLinkingNumber_eq_sum_ite, reparamDiagram_def,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h), directedLinkingNumber_eq_sum_ite]
  rfl

private lemma directedLinkingNumber_omega1 {a : GaussArrow c} {D : GaussDiagram c}
    {i j : Fin c} (hij : i ≠ j) (h : IsIsolatedArrow a D) :
    (insert a D).directedLinkingNumber i j = D.directedLinkingNumber i j := by
  rcases (isIsolatedArrow_iff a D).mp h with ⟨haD, hcomp, _, _⟩
  rw [directedLinkingNumber_eq_sum_ite, Finset.sum_insert haD, directedLinkingNumber_eq_sum_ite]
  have hne : ¬(a.tailComp = i ∧ a.headComp = j) :=
    fun ⟨ht, hh⟩ ↦ hij (ht.symm.trans (hcomp.trans hh))
  simp [hne]

private lemma directedLinkingNumber_omega2 {aPos aNeg : GaussArrow c} {D : GaussDiagram c}
    (h : IsOmega2Pair aPos aNeg D) (i j : Fin c) :
    (insert aPos (insert aNeg D)).directedLinkingNumber i j = D.directedLinkingNumber i j := by
  rcases (isOmega2Pair_iff aPos aNeg D).mp h with ⟨hpD, hnD, hsPos, hsNeg, htc, hhc, _, _, _, _⟩
  have hpne : aPos ≠ aNeg := fun heq ↦ by
    have hs := congrArg GaussArrow.isPositive heq; rw [hsPos, hsNeg] at hs; cases hs
  have hp_not_ins : aPos ∉ insert aNeg D := by simp [hpne, hpD]
  rw [directedLinkingNumber_eq_sum_ite, Finset.sum_insert hp_not_ins, Finset.sum_insert hnD,
    ← add_assoc, directedLinkingNumber_eq_sum_ite]
  have hcancel : (if aPos.tailComp = i ∧ aPos.headComp = j then aPos.signInt else 0) +
      (if aNeg.tailComp = i ∧ aNeg.headComp = j then aNeg.signInt else 0) = 0 := by
    rw [← htc, ← hhc]
    by_cases hcond : aPos.tailComp = i ∧ aPos.headComp = j <;>
      simp [hcond, GaussArrow.signInt_def, hsPos, hsNeg]
  rw [hcancel, zero_add]

private lemma directedLinkingNumber_omega3 {D D' : GaussDiagram c} (h : IsOmega3Move D D')
    (i j : Fin c) : D.directedLinkingNumber i j = D'.directedLinkingNumber i j := by
  rcases h with ⟨D₀, c₁, c₂, c₃, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃, hrest⟩
  dsimp only at hrest
  set a₁₂ : GaussArrow c := ⟨c₁, p₁, c₂, p₂, s₁₂⟩; set a₂₃ : GaussArrow c := ⟨c₂, q₂, c₃, q₃, s₂₃⟩
  set a₁₃ : GaussArrow c := ⟨c₁, q₁, c₃, p₃, s₁₃⟩; set a'₁₂ : GaussArrow c := ⟨c₁, q₁, c₂, q₂, s₁₂⟩
  set a'₂₃ : GaussArrow c := ⟨c₂, p₂, c₃, p₃, s₂₃⟩; set a'₁₃ : GaussArrow c := ⟨c₁, p₁, c₃, q₃, s₁₃⟩
  rcases hrest with ⟨hD, hD', ha₁₂D, ha₂₃D, ha₁₃D, ha'₁₂D, ha'₂₃D, ha'₁₃D,
    hp1, _, hp3, hds₁₂, _, _, _, _⟩
  have hne₁₂_₂₃ : a₁₂ ≠ a₂₃ := fun heq ↦ by
    rcases hds₁₂ (congrArg GaussArrow.tailComp heq) with ⟨_, _, _⟩
    have : p₁ = q₂ := congrArg GaussArrow.tailPos heq; omega
  have hne'₁₂_₂₃ : a'₁₂ ≠ a'₂₃ := fun heq ↦ by
    rcases hds₁₂ (congrArg GaussArrow.tailComp heq) with ⟨_, _, _⟩
    have : q₁ = p₂ := congrArg GaussArrow.tailPos heq; omega
  have hm₂₃ : a₂₃ ∉ insert a₁₃ D₀ := fun hm ↦
    (Finset.mem_insert.mp hm).elim (fun heq ↦ hp3.symm (congrArg GaussArrow.headPos heq)) ha₂₃D
  have hm₁₂ : a₁₂ ∉ insert a₂₃ (insert a₁₃ D₀) := fun hm ↦
    (Finset.mem_insert.mp hm).elim hne₁₂_₂₃ fun hm' ↦
      (Finset.mem_insert.mp hm').elim (fun heq ↦ hp1 (congrArg GaussArrow.tailPos heq)) ha₁₂D
  have hm'₂₃ : a'₂₃ ∉ insert a'₁₃ D₀ := fun hm ↦
    (Finset.mem_insert.mp hm).elim (fun heq ↦ hp3 (congrArg GaussArrow.headPos heq)) ha'₂₃D
  have hm'₁₂ : a'₁₂ ∉ insert a'₂₃ (insert a'₁₃ D₀) := fun hm ↦
    (Finset.mem_insert.mp hm).elim hne'₁₂_₂₃ fun hm' ↦
      (Finset.mem_insert.mp hm').elim (fun heq ↦ hp1.symm (congrArg GaussArrow.tailPos heq)) ha'₁₂D
  rw [directedLinkingNumber_eq_sum_ite, hD, Finset.sum_insert hm₁₂, Finset.sum_insert hm₂₃,
    Finset.sum_insert ha₁₃D, directedLinkingNumber_eq_sum_ite, hD', Finset.sum_insert hm'₁₂,
    Finset.sum_insert hm'₂₃, Finset.sum_insert ha'₁₃D]
  rfl

/-- Directed virtual linking numbers `lk_{i/j}` (`i ≠ j`) are invariant under
`GaussReidemeisterEquiv`. -/
theorem directedLinkingNumber_eq_of_gaussReidemeisterEquiv {D D' : GaussDiagram c}
    {i j : Fin c} (hij : i ≠ j) (h : GaussReidemeisterEquiv D D') :
    D.directedLinkingNumber i j = D'.directedLinkingNumber i j := by
  induction h with
  | refl => rfl | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | omega1 h₁ => exact (directedLinkingNumber_omega1 hij h₁).symm
  | omega2 h₂ => exact (directedLinkingNumber_omega2 h₂ i j).symm
  | omega3 h₃ => exact directedLinkingNumber_omega3 h₃ i j
  | reparam hf => exact (directedLinkingNumber_reparamDiagram hf _ i j).symm

/-- `lk12` is invariant under `GaussReidemeisterEquiv`. -/
theorem lk12_eq_of_gaussReidemeisterEquiv {D D' : GaussDiagram 2}
    (h : GaussReidemeisterEquiv D D') : D.lk12 = D'.lk12 :=
  directedLinkingNumber_eq_of_gaussReidemeisterEquiv (by decide) h

/-- `lk21` is invariant under `GaussReidemeisterEquiv`. -/
theorem lk21_eq_of_gaussReidemeisterEquiv {D D' : GaussDiagram 2}
    (h : GaussReidemeisterEquiv D D') : D.lk21 = D'.lk21 :=
  directedLinkingNumber_eq_of_gaussReidemeisterEquiv (by decide) h

/-- `interComponentWrithe` is invariant under `GaussReidemeisterEquiv`. -/
theorem interComponentWrithe_eq_of_gaussReidemeisterEquiv {D D' : GaussDiagram 2}
    (h : GaussReidemeisterEquiv D D') : D.interComponentWrithe = D'.interComponentWrithe := by
  rw [interComponentWrithe_eq_lk12_add_lk21, interComponentWrithe_eq_lk12_add_lk21,
    lk12_eq_of_gaussReidemeisterEquiv h, lk21_eq_of_gaussReidemeisterEquiv h]

/-- `linkingNumber` is invariant under `GaussReidemeisterEquiv`. -/
theorem linkingNumber_eq_of_gaussReidemeisterEquiv {D D' : GaussDiagram 2}
    (h : GaussReidemeisterEquiv D D') : D.linkingNumber = D'.linkingNumber := by
  rw [linkingNumber_def, linkingNumber_def, interComponentWrithe_eq_of_gaussReidemeisterEquiv h]

/-! ### Part 3: Component Crossing-Point Parity -/

/-- Total number `∑_{a ∈ D} e_k(a)` of crossing endpoints lying on component `k`. -/
@[expose] def componentCrossingPoints (D : GaussDiagram c) (k : Fin c) : ℕ :=
  ∑ a ∈ D, endpointIncidence k a

lemma componentCrossingPoints_def (D : GaussDiagram c) (k : Fin c) :
    D.componentCrossingPoints k = ∑ a ∈ D, endpointIncidence k a := rfl

@[simp, grind =]
lemma componentCrossingPoints_empty (k : Fin c) :
    (∅ : GaussDiagram c).componentCrossingPoints k = 0 := by simp [componentCrossingPoints]

private lemma even_componentCrossingPoints_iff_even_interComponentArrows (D : GaussDiagram 2)
    (k : Fin 2) : Even (D.componentCrossingPoints k) ↔ Even D.interComponentArrows.card := by
  conv_lhs =>
    rw [componentCrossingPoints_def, ← intraComponentArrows_union_interComponentArrows D,
      Finset.sum_union (disjoint_intraComponentArrows_interComponentArrows D)]
  have hintra : Even (∑ a ∈ D.intraComponentArrows, endpointIncidence k a) := by
    refine Finset.sum_induction _ Even (fun _ _ h₁ h₂ ↦ h₁.add h₂) ⟨0, rfl⟩ fun a ha ↦ ?_
    rw [endpointIncidence_def, (GaussArrow.isIntraComponent_iff a).mp
      (mem_intraComponentArrows.mp ha).2]
    exact ⟨if a.headComp = k then 1 else 0, rfl⟩
  have hinter : ∑ a ∈ D.interComponentArrows, endpointIncidence k a =
      D.interComponentArrows.card := by
    rw [Finset.sum_congr rfl fun a ha ↦ ?_, Finset.sum_const, smul_eq_mul, mul_one]
    have _hne : a.tailComp ≠ a.headComp :=
      (GaussArrow.isInterComponent_iff a).mp (mem_interComponentArrows.mp ha).2
    rw [endpointIncidence_def]
    rcases fin2_eq_zero_or_one k with rfl | rfl <;>
      rcases fin2_eq_zero_or_one a.tailComp with ht | ht <;>
      rcases fin2_eq_zero_or_one a.headComp with hh | hh <;> simp_all
  rw [hinter, Nat.even_add]
  exact ⟨fun h ↦ h.mp hintra, fun h ↦ ⟨fun _ ↦ h, fun _ ↦ hintra⟩⟩

/-- A `2`-component link diagram has an even number of crossing points on each component if and only
if it has an even number of inter-component arrows. -/
theorem forall_even_componentCrossingPoints_iff_even_interComponentArrows (D : GaussDiagram 2) :
    (∀ k : Fin 2, Even (D.componentCrossingPoints k)) ↔ Even D.interComponentArrows.card :=
  ⟨fun h ↦ (even_componentCrossingPoints_iff_even_interComponentArrows D 0).mp (h 0),
    fun h k ↦ (even_componentCrossingPoints_iff_even_interComponentArrows D k).mpr h⟩

private lemma even_sum_signInt_iff_even_card (S : GaussDiagram 2) :
    Even (∑ a ∈ S, a.signInt) ↔ Even S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Int.even_add, Nat.even_add_one]
    have hnotEven : ¬Even a.signInt := by
      rw [GaussArrow.signInt_def]; cases a.isPositive <;> decide
    tauto

/-- On a `2`-component link diagram, the inter-component writhe is even if and only if each
component carries an even number of crossing points. -/
theorem even_interComponentWrithe_iff_forall_even_componentCrossingPoints (D : GaussDiagram 2) :
    Even D.interComponentWrithe ↔ ∀ k : Fin 2, Even (D.componentCrossingPoints k) := by
  rw [interComponentWrithe_def, even_sum_signInt_iff_even_card,
    forall_even_componentCrossingPoints_iff_even_interComponentArrows]

/-- When every component of a `2`-component link carries an even number of crossing points,
`2 * lk(D) = interComponentWrithe(D)`. -/
theorem two_mul_linkingNumber_eq_interComponentWrithe {D : GaussDiagram 2}
    (h : ∀ k : Fin 2, Even (D.componentCrossingPoints k)) :
    2 * D.linkingNumber = D.interComponentWrithe := by
  obtain ⟨m, hm⟩ := (even_interComponentWrithe_iff_forall_even_componentCrossingPoints D).mpr h
  rw [linkingNumber_def, hm]; omega

end GaussDiagram

/-! ### Part 4: Canonical 2-Component Link Diagrams and Separation -/

/-- The `2`-component unlink Gauss diagram `∅`. -/
@[expose] def twoComponentUnlink : GaussDiagram 2 := ∅

/-- The virtual Hopf link Gauss diagram `{(0, 0, 1, 0, +)}` with a single inter-component arrow. -/
@[expose] def virtualHopfDiagram : GaussDiagram 2 := {⟨0, 0, 1, 0, true⟩}

/-- The classical Hopf link Gauss diagram `{(0, 0, 1, 0, +), (1, 1, 0, 1, +)}`. -/
@[expose] def classicalHopfDiagram : GaussDiagram 2 := {⟨0, 0, 1, 0, true⟩, ⟨1, 1, 0, 1, true⟩}

theorem isWellFormed_twoComponentUnlink : twoComponentUnlink.IsWellFormed :=
  GaussDiagram.isWellFormed_empty

theorem isWellFormed_virtualHopfDiagram : virtualHopfDiagram.IsWellFormed := by
  refine ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · simp only [virtualHopfDiagram, Finset.mem_singleton] at ha
    subst ha; simp [GaussArrow.isNonDegenerate_iff]
  · simp only [virtualHopfDiagram, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab

theorem isWellFormed_classicalHopfDiagram : classicalHopfDiagram.IsWellFormed := by
  refine ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · simp only [classicalHopfDiagram, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [GaussArrow.isNonDegenerate_iff]
  · simp only [classicalHopfDiagram, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | simp [GaussArrow.disjointEndpoints_iff]

@[simp, grind =] lemma lk12_twoComponentUnlink : twoComponentUnlink.lk12 = 0 := rfl

@[simp, grind =] lemma lk21_twoComponentUnlink : twoComponentUnlink.lk21 = 0 := rfl

@[simp, grind =]
lemma interComponentWrithe_twoComponentUnlink : twoComponentUnlink.interComponentWrithe = 0 := rfl

@[simp, grind =]
lemma linkingNumber_twoComponentUnlink : twoComponentUnlink.linkingNumber = 0 := rfl

@[simp, grind =] lemma lk12_virtualHopfDiagram : virtualHopfDiagram.lk12 = 1 := by decide

@[simp, grind =] lemma lk21_virtualHopfDiagram : virtualHopfDiagram.lk21 = 0 := by decide

@[simp, grind =]
lemma interComponentWrithe_virtualHopfDiagram :
    virtualHopfDiagram.interComponentWrithe = 1 := by decide

@[simp, grind =]
lemma linkingNumber_virtualHopfDiagram : virtualHopfDiagram.linkingNumber = 0 := by decide

@[simp, grind =] lemma lk12_classicalHopfDiagram : classicalHopfDiagram.lk12 = 1 := by
  have hne : (⟨0, 0, 1, 0, true⟩ : GaussArrow 2) ≠ ⟨1, 1, 0, 1, true⟩ := fun h ↦ by cases h
  rw [GaussDiagram.lk12_def, GaussDiagram.directedLinkingNumber_eq_sum_ite,
    classicalHopfDiagram, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton]
  simp [GaussArrow.signInt_def]

@[simp, grind =] lemma lk21_classicalHopfDiagram : classicalHopfDiagram.lk21 = 1 := by
  have hne : (⟨0, 0, 1, 0, true⟩ : GaussArrow 2) ≠ ⟨1, 1, 0, 1, true⟩ := fun h ↦ by cases h
  rw [GaussDiagram.lk21_def, GaussDiagram.directedLinkingNumber_eq_sum_ite,
    classicalHopfDiagram, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton]
  simp [GaussArrow.signInt_def]

@[simp, grind =]
lemma interComponentWrithe_classicalHopfDiagram :
    classicalHopfDiagram.interComponentWrithe = 2 := by
  rw [GaussDiagram.interComponentWrithe_eq_lk12_add_lk21,
    lk12_classicalHopfDiagram, lk21_classicalHopfDiagram]
  rfl

@[simp, grind =]
lemma linkingNumber_classicalHopfDiagram : classicalHopfDiagram.linkingNumber = 1 := by
  rw [GaussDiagram.linkingNumber_def, interComponentWrithe_classicalHopfDiagram]; rfl

/-- The `2`-component unlink and the virtual Hopf link are not Gauss Reidemeister equivalent. -/
theorem not_gaussReidemeisterEquiv_twoComponentUnlink_virtualHopfDiagram :
    ¬GaussReidemeisterEquiv twoComponentUnlink virtualHopfDiagram := fun h ↦ by
  have hlk := GaussDiagram.lk12_eq_of_gaussReidemeisterEquiv h; simp at hlk

/-- The `2`-component unlink and the classical Hopf link are not Gauss Reidemeister equivalent. -/
theorem not_gaussReidemeisterEquiv_twoComponentUnlink_classicalHopfDiagram :
    ¬GaussReidemeisterEquiv twoComponentUnlink classicalHopfDiagram := fun h ↦ by
  have hlk := GaussDiagram.linkingNumber_eq_of_gaussReidemeisterEquiv h; simp at hlk

/-- The virtual Hopf link and the classical Hopf link are not Gauss Reidemeister equivalent. -/
theorem not_gaussReidemeisterEquiv_virtualHopfDiagram_classicalHopfDiagram :
    ¬GaussReidemeisterEquiv virtualHopfDiagram classicalHopfDiagram := fun h ↦ by
  have hlk := GaussDiagram.lk21_eq_of_gaussReidemeisterEquiv h; simp at hlk

/-- Active witness: `classicalHopfDiagram` has even crossing-point count on both components. -/
theorem forall_even_componentCrossingPoints_classicalHopfDiagram :
    ∀ k : Fin 2, Even (classicalHopfDiagram.componentCrossingPoints k) := by
  have hne : (⟨0, 0, 1, 0, true⟩ : GaussArrow 2) ≠ ⟨1, 1, 0, 1, true⟩ := fun h ↦ by cases h
  intro k
  rw [GaussDiagram.componentCrossingPoints_def, classicalHopfDiagram,
    Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
    endpointIncidence_def, endpointIncidence_def]
  fin_cases k <;> decide

/-- Negative witness: `virtualHopfDiagram` has odd crossing-point count on component `0`. -/
theorem not_forall_even_componentCrossingPoints_virtualHopfDiagram :
    ¬∀ k : Fin 2, Even (virtualHopfDiagram.componentCrossingPoints k) := by decide

/-! ### Part 5: Endpoint-Rank Formula for `innerEndpointCount` on `1`-Component Diagrams -/

private lemma injOn_tailPos_one {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    Set.InjOn GaussArrow.tailPos (D : Set (GaussArrow 1)) := fun a ha b hb hpos ↦ by
  by_contra hne
  exact ((GaussDiagram.isWellFormed_iff D).mp hD).2 a ha b hb hne |>.1 <|
    Prod.ext (Subsingleton.elim _ _) hpos

private lemma injOn_headPos_one {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    Set.InjOn GaussArrow.headPos (D : Set (GaussArrow 1)) := fun a ha b hb hpos ↦ by
  by_contra hne
  exact ((GaussDiagram.isWellFormed_iff D).mp hD).2 a ha b hb hne |>.2.2.2 <|
    Prod.ext (Subsingleton.elim _ _) hpos

private lemma disjoint_image_tailPos_headPos_one {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    Disjoint (D.image GaussArrow.tailPos) (D.image GaussArrow.headPos) :=
  Finset.disjoint_left.mpr fun _ ht hh ↦ by
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hh with ⟨b, hb, hpos⟩
    by_cases hab : a = b
    · subst hab
      exact (GaussArrow.isNonDegenerate_iff a).mp (hD.isNonDegenerate ha) <|
        Prod.ext (Subsingleton.elim _ _) hpos.symm
    · exact ((GaussDiagram.isWellFormed_iff D).mp hD).2 a ha b hb hab |>.2.1 <|
        Prod.ext (Subsingleton.elim _ _) hpos.symm

private lemma componentPositions_one_eq_union (D : GaussDiagram 1) :
    componentPositions D 0 = D.image GaussArrow.tailPos ∪ D.image GaussArrow.headPos := by
  ext p
  simp only [mem_componentPositions, Finset.mem_union, Finset.mem_image,
    Subsingleton.elim _ (0 : Fin 1), true_and]

/-- Every well-formed `1`-component Gauss diagram `D` has `2 * |D|` distinct endpoint positions. -/
theorem card_componentPositions_one_eq_two_mul_card {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    (componentPositions D 0).card = 2 * D.card := by
  rw [componentPositions_one_eq_union,
    Finset.card_union_of_disjoint (disjoint_image_tailPos_headPos_one hD),
    Finset.card_image_of_injOn (injOn_tailPos_one hD),
    Finset.card_image_of_injOn (injOn_headPos_one hD), two_mul]

private lemma endpointRank_mono {c : ℕ} (D : GaussDiagram c) (i : Fin c) :
    Monotone (endpointRank D i) := fun _ _ hpq ↦
  Finset.card_le_card fun _ hr ↦ by
    simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, lt_of_lt_of_le hr.2 hpq⟩

private lemma card_filter_image_pos {D : GaussDiagram 1} {a : GaussArrow 1}
    {f : GaussArrow 1 → ℕ} (hf : Set.InjOn f (D : Set (GaussArrow 1)))
    (g : GaussArrow 1 → Fin 1) :
    (((D.erase a).image f).filter
      (fun p ↦ min a.tailPos a.headPos < p ∧ p < max a.tailPos a.headPos)).card =
      ∑ b ∈ D.erase a, innerPointIndicator a (g b) (f b) := by
  set lo := min a.tailPos a.headPos; set hi := max a.tailPos a.headPos
  have hflt : ((D.erase a).image f).filter (fun p ↦ lo < p ∧ p < hi) =
      ((D.erase a).filter (fun b ↦ lo < f b ∧ f b < hi)).image f := by
    ext p; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨b, hb, hp⟩, hc⟩ ↦ ⟨b, ⟨hb, hp ▸ hc⟩, hp⟩,
      fun ⟨b, ⟨hb, hc⟩, hp⟩ ↦ ⟨⟨b, hb, hp⟩, hp ▸ hc⟩⟩
  have hfinj : Set.InjOn f (((D.erase a).filter (fun b ↦ lo < f b ∧ f b < hi)) :
      Set (GaussArrow 1)) :=
    hf.mono fun b hb ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1
  rw [hflt, Finset.card_image_of_injOn hfinj, Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [innerPointIndicator_def]
  have h1 : a.tailComp = a.headComp := Subsingleton.elim _ _
  have h2 : a.headComp = g b := Subsingleton.elim _ _
  simp only [h1, h2, true_and, lo, hi]

/-- Exact rank-difference formula for `innerEndpointCount` on any well-formed `1`-component Gauss
diagram: `ν(a; D) + 1 = max(rk(p_t), rk(p_h)) - min(rk(p_t), rk(p_h))`. -/
theorem innerEndpointCount_add_one_eq_sub_endpointRank {D : GaussDiagram 1} (hD : D.IsWellFormed)
    {a : GaussArrow 1} (ha : a ∈ D) :
    innerEndpointCount a D + 1 =
      max (endpointRank D 0 a.tailPos) (endpointRank D 0 a.headPos) -
        min (endpointRank D 0 a.tailPos) (endpointRank D 0 a.headPos) := by
  set lo := min a.tailPos a.headPos; set hi := max a.tailPos a.headPos
  set s := componentPositions D 0
  have hne : a.tailPos ≠ a.headPos := fun hp ↦
    (GaussArrow.isNonDegenerate_iff a).mp (hD.isNonDegenerate ha) <|
      Prod.ext (Subsingleton.elim _ _) hp
  have hlo_lt_hi : lo < hi := by omega
  have hlo_mem : lo ∈ s := by
    have ht : a.tailPos ∈ s := by
      simpa [s, Subsingleton.elim a.tailComp 0] using tailPos_mem_componentPositions ha
    have hh : a.headPos ∈ s := by
      simpa [s, Subsingleton.elim a.headComp 0] using headPos_mem_componentPositions ha
    rcases min_choice a.tailPos a.headPos with h | h
    · simpa [lo, h] using ht
    · simpa [lo, h] using hh
  set sLo := s.filter (· < lo); set sInner := s.filter (fun p ↦ lo < p ∧ p < hi)
  have hpart : s.filter (· < hi) = sLo ∪ ({lo} ∪ sInner) := by
    ext p; simp only [sLo, sInner, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    refine ⟨fun ⟨hp, hphi⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_trichotomy p lo with hlt | rfl | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hp, hgt, hphi⟩)
    · rcases h with ⟨hp, hlt⟩ | rfl | ⟨hp, _, hphi⟩
      · exact ⟨hp, hlt.trans hlo_lt_hi⟩
      · exact ⟨hlo_mem, hlo_lt_hi⟩
      · exact ⟨hp, hphi⟩
  have hdisj₁ : Disjoint sLo ({lo} ∪ sInner) := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    have := (Finset.mem_filter.mp hp₁).2
    simp only [sInner, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hp₂; omega
  have hdisj₂ : Disjoint ({lo} : Finset ℕ) sInner := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    rw [Finset.mem_singleton.mp hp₁] at hp₂; have := (Finset.mem_filter.mp hp₂).2; omega
  have hrank_eq : endpointRank D 0 hi = endpointRank D 0 lo + (1 + sInner.card) := by
    rw [endpointRank_def, endpointRank_def, hpart, Finset.card_union_of_disjoint hdisj₁,
      Finset.card_union_of_disjoint hdisj₂, Finset.card_singleton]
  have hinner_eq : sInner =
      ((D.erase a).image GaussArrow.tailPos).filter (fun p ↦ lo < p ∧ p < hi) ∪
      ((D.erase a).image GaussArrow.headPos).filter (fun p ↦ lo < p ∧ p < hi) := by
    ext p; simp only [sInner, s, componentPositions_one_eq_union, Finset.mem_filter,
      Finset.mem_union, Finset.mem_image, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩, hlo_p, hp_hi⟩
      · exact Or.inl ⟨⟨b, ⟨fun hEq ↦ by subst hEq; omega, hb⟩, rfl⟩, hlo_p, hp_hi⟩
      · exact Or.inr ⟨⟨b, ⟨fun hEq ↦ by subst hEq; omega, hb⟩, rfl⟩, hlo_p, hp_hi⟩
    · rintro (⟨⟨b, ⟨_, hb⟩, rfl⟩, hlo_p, hp_hi⟩ | ⟨⟨b, ⟨_, hb⟩, rfl⟩, hlo_p, hp_hi⟩)
      · exact ⟨Or.inl ⟨b, hb, rfl⟩, hlo_p, hp_hi⟩
      · exact ⟨Or.inr ⟨b, hb, rfl⟩, hlo_p, hp_hi⟩
  have hdisj_th : Disjoint
      (((D.erase a).image GaussArrow.tailPos).filter (fun p ↦ lo < p ∧ p < hi))
      (((D.erase a).image GaussArrow.headPos).filter (fun p ↦ lo < p ∧ p < hi)) :=
    (disjoint_image_tailPos_headPos_one hD).mono
      ((Finset.filter_subset _ _).trans (Finset.image_subset_image (Finset.erase_subset _ _)))
      ((Finset.filter_subset _ _).trans (Finset.image_subset_image (Finset.erase_subset _ _)))
  have hinner_card : sInner.card = innerEndpointCount a D := by
    rw [hinner_eq, Finset.card_union_of_disjoint hdisj_th,
      card_filter_image_pos (injOn_tailPos_one hD) GaussArrow.tailComp,
      card_filter_image_pos (injOn_headPos_one hD) GaussArrow.headComp,
      ← Finset.sum_add_distrib, innerEndpointCount_def]
    exact Finset.sum_congr rfl fun b _ ↦ (innerContrib_def a b).symm
  rw [← (endpointRank_mono D 0).map_max, ← (endpointRank_mono D 0).map_min,
    show endpointRank D 0 (max a.tailPos a.headPos) = endpointRank D 0 hi from rfl,
    show endpointRank D 0 (min a.tailPos a.headPos) = endpointRank D 0 lo from rfl,
    hrank_eq, hinner_card]
  omega

/-- An arrow `a ∈ D` in a well-formed `1`-component Gauss diagram has odd Manturov parity if and
only if its tail and head endpoint ranks have the same parity modulo `2`. -/
theorem odd_innerEndpointCount_iff_endpointRank_mod_two {D : GaussDiagram 1} (hD : D.IsWellFormed)
    {a : GaussArrow 1} (ha : a ∈ D) :
    Odd (innerEndpointCount a D) ↔
      endpointRank D 0 a.tailPos % 2 = endpointRank D 0 a.headPos % 2 := by
  have hdiff := innerEndpointCount_add_one_eq_sub_endpointRank hD ha
  rw [Nat.odd_iff]; omega

end PaperLib.KnotTheory.Virtual
