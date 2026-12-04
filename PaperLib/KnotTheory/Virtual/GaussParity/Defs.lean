module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Based Gauss Diagrams, Manturov Crossing Parity, and Odd-Parity Writhe

Core definitions and basic invariance properties for based `c`-component Gauss diagrams,
componentwise reparametrizations, Manturov's crossing parity counts, and the odd-parity writhe
`w_odd(D) ∈ ℤ`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.KnotTheory.Virtual.GaussArrow`,
  `PaperLib.KnotTheory.Virtual.GaussArrow.tailEndpoint`,
  `PaperLib.KnotTheory.Virtual.GaussArrow.headEndpoint`,
  `PaperLib.KnotTheory.Virtual.GaussArrow.signInt`,
  `PaperLib.KnotTheory.Virtual.GaussArrow.IsNonDegenerate`,
  `PaperLib.KnotTheory.Virtual.GaussArrow.DisjointEndpoints`,
  `PaperLib.KnotTheory.Virtual.GaussArrow.reparam`: oriented Gauss arrows on `c` parameter rays
  and their componentwise reparametrizations.
* `PaperLib.KnotTheory.Virtual.GaussDiagram`,
  `PaperLib.KnotTheory.Virtual.GaussDiagram.IsWellFormed`,
  `PaperLib.KnotTheory.Virtual.reparamDiagram`: based `c`-component Gauss diagrams,
  well-formedness, and diagram reparametrizations.
* `PaperLib.KnotTheory.Virtual.endpointIncidence`,
  `PaperLib.KnotTheory.Virtual.innerPointIndicator`,
  `PaperLib.KnotTheory.Virtual.outerPointIndicator`,
  `PaperLib.KnotTheory.Virtual.innerContrib`,
  `PaperLib.KnotTheory.Virtual.outerContrib`,
  `PaperLib.KnotTheory.Virtual.innerEndpointCount`,
  `PaperLib.KnotTheory.Virtual.outerEndpointCount`: component endpoint incidence and inner/outer
  chord-endpoint counts.
* `PaperLib.KnotTheory.Virtual.IsAllEven`, `PaperLib.KnotTheory.Virtual.oddParityWrithe`:
  Manturov's all-even parity predicate and odd-parity writhe.

## Main results

* `PaperLib.KnotTheory.Virtual.GaussArrow.reparam_injective`,
  `PaperLib.KnotTheory.Virtual.GaussArrow.isNonDegenerate_reparam_iff`,
  `PaperLib.KnotTheory.Virtual.GaussArrow.disjointEndpoints_reparam_iff`,
  `PaperLib.KnotTheory.Virtual.card_reparamDiagram_of_injective`,
  `PaperLib.KnotTheory.Virtual.isWellFormed_reparamDiagram_iff`: preservation of non-degeneracy,
  disjoint endpoints, cardinality, and well-formedness under componentwise injective
  reparametrizations.
* `PaperLib.KnotTheory.Virtual.innerContrib_add_outerContrib`,
  `PaperLib.KnotTheory.Virtual.innerEndpointCount_add_outerEndpointCount`: pointwise and
  diagram-level inner/outer endpoint incidence partitions.
* `PaperLib.KnotTheory.Virtual.innerContrib_reparam`,
  `PaperLib.KnotTheory.Virtual.innerEndpointCount_reparamDiagram`,
  `PaperLib.KnotTheory.Virtual.oddParityWrithe_eq_zero_of_isAllEven`,
  `PaperLib.KnotTheory.Virtual.oddParityWrithe_reparamDiagram`: vanishing of odd-parity writhe on
  all-even diagrams and invariance under strictly increasing reparametrizations.

## References

* L. H. Kauffman, *Virtual knot theory*, European J. Combin. **20** (1999), 663–690,
  DOI `10.1006/eujc.1999.0314`.
* M. Goussarov, M. Polyak, and O. Viro, *Finite-type invariants of classical and virtual knots*,
  Topology **39** (2000), no. 5, 1045–1068, DOI `10.1016/s0040-9383(99)00054-3`.
* L. H. Kauffman, *A self-linking invariant of virtual knots*, Fund. Math. **184** (2004),
  135–158, DOI `10.4064/fm184-0-10`.
* V. O. Manturov, *Parity in knot theory*, Mat. Sb. **201** (2010), no. 5, 65–110; English
  transl. in Sb. Math. **201** (2010), no. 5, 693–733, DOI `10.1070/sm2010v201n05abeh004089`.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants* (2012),
  Cambridge University Press, DOI `10.1017/cbo9781139107846`.

## Tags

virtual knot, Gauss diagram, Manturov parity, crossing parity, odd-parity writhe
-/

public section

namespace PaperLib.KnotTheory.Virtual

/-! ### Part 1: Based Gauss Arrows, Gauss Diagrams, and Reparametrizations -/

/-- A Gauss arrow `a = (c_t, p_t, c_h, p_h, ε)` on `c` oriented parameter rays. -/
@[ext] structure GaussArrow (c : ℕ) where
  /-- Component index `c_t ∈ {0, …, c - 1}` of the arrow tail (over-strand). -/
  tailComp : Fin c
  /-- Parameter position `p_t ∈ ℕ` of the arrow tail along `tailComp`. -/
  tailPos : ℕ
  /-- Component index `c_h ∈ {0, …, c - 1}` of the arrow head (under-strand). -/
  headComp : Fin c
  /-- Parameter position `p_h ∈ ℕ` of the arrow head along `headComp`. -/
  headPos : ℕ
  /-- Crossing sign `ε ∈ {+, -}` (`true` for `+`, `false` for `-`). -/
  isPositive : Bool
  deriving Repr

@[expose] section
deriving instance DecidableEq for GaussArrow
end

namespace GaussArrow

variable {c : ℕ}

/-- On at least one component, `GaussArrow (c + 1)` is nontrivial. -/
instance instNontrivialSucc : Nontrivial (GaussArrow (c + 1)) where
  exists_pair_ne := ⟨⟨0, 0, 0, 1, true⟩, ⟨0, 0, 0, 1, false⟩, fun h ↦ by cases h⟩

/-- Tail endpoint `(c_t(a), p_t(a))` of a Gauss arrow `a`. -/
@[expose] def tailEndpoint (a : GaussArrow c) : Fin c × ℕ := (a.tailComp, a.tailPos)

lemma tailEndpoint_def (a : GaussArrow c) : a.tailEndpoint = (a.tailComp, a.tailPos) := rfl

@[simp, grind =]
lemma tailEndpoint_mk (tc : Fin c) (tp : ℕ) (hc : Fin c) (hp : ℕ) (s : Bool) :
    (⟨tc, tp, hc, hp, s⟩ : GaussArrow c).tailEndpoint = (tc, tp) := rfl

/-- Head endpoint `(c_h(a), p_h(a))` of a Gauss arrow `a`. -/
@[expose] def headEndpoint (a : GaussArrow c) : Fin c × ℕ := (a.headComp, a.headPos)

lemma headEndpoint_def (a : GaussArrow c) : a.headEndpoint = (a.headComp, a.headPos) := rfl

@[simp, grind =]
lemma headEndpoint_mk (tc : Fin c) (tp : ℕ) (hc : Fin c) (hp : ℕ) (s : Bool) :
    (⟨tc, tp, hc, hp, s⟩ : GaussArrow c).headEndpoint = (hc, hp) := rfl

/-- Numerical crossing sign `σ(ε(a)) ∈ {+1, -1} ⊂ ℤ` of a Gauss arrow `a`. -/
@[expose] def signInt (a : GaussArrow c) : ℤ := if a.isPositive then 1 else -1

lemma signInt_def (a : GaussArrow c) : a.signInt = if a.isPositive then 1 else -1 := rfl

@[simp, grind =]
lemma signInt_mk (tc : Fin c) (tp : ℕ) (hc : Fin c) (hp : ℕ) (s : Bool) :
    (⟨tc, tp, hc, hp, s⟩ : GaussArrow c).signInt = if s then 1 else -1 := rfl

/-- A Gauss arrow `a` is non-degenerate if `(c_t(a), p_t(a)) ≠ (c_h(a), p_h(a))`. -/
@[expose] def IsNonDegenerate (a : GaussArrow c) : Prop := a.tailEndpoint ≠ a.headEndpoint

@[simp, grind =]
lemma isNonDegenerate_iff (a : GaussArrow c) :
    a.IsNonDegenerate ↔ a.tailEndpoint ≠ a.headEndpoint := Iff.rfl

/-- Computable decidability of `GaussArrow.IsNonDegenerate`. -/
@[instance_reducible]
instance instDecidableIsNonDegenerate (a : GaussArrow c) : Decidable a.IsNonDegenerate :=
  inferInstanceAs (Decidable (a.tailEndpoint ≠ a.headEndpoint))

/-- Two Gauss arrows `a` and `b` have disjoint endpoints if all four endpoint pairs are distinct. -/
@[expose] def DisjointEndpoints (a b : GaussArrow c) : Prop :=
  a.tailEndpoint ≠ b.tailEndpoint ∧ a.tailEndpoint ≠ b.headEndpoint ∧
    a.headEndpoint ≠ b.tailEndpoint ∧ a.headEndpoint ≠ b.headEndpoint

@[grind =]
lemma disjointEndpoints_iff (a b : GaussArrow c) :
    a.DisjointEndpoints b ↔ a.tailEndpoint ≠ b.tailEndpoint ∧ a.tailEndpoint ≠ b.headEndpoint ∧
      a.headEndpoint ≠ b.tailEndpoint ∧ a.headEndpoint ≠ b.headEndpoint := Iff.rfl

/-- Computable decidability of `GaussArrow.DisjointEndpoints`. -/
@[instance_reducible]
instance instDecidableDisjointEndpoints (a b : GaussArrow c) : Decidable (a.DisjointEndpoints b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- `GaussArrow.DisjointEndpoints` is symmetric. -/
lemma DisjointEndpoints.symm {a b : GaussArrow c} (h : a.DisjointEndpoints b) :
    b.DisjointEndpoints a := ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- Componentwise reparametrization `f_*(a)` of a Gauss arrow `a` along `f : Fin c → ℕ → ℕ`. -/
@[expose] def reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) : GaussArrow c :=
  ⟨a.tailComp, f a.tailComp a.tailPos, a.headComp, f a.headComp a.headPos, a.isPositive⟩

lemma reparam_def (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    a.reparam f =
      ⟨a.tailComp, f a.tailComp a.tailPos, a.headComp, f a.headComp a.headPos, a.isPositive⟩ := rfl

@[simp, grind =]
lemma tailComp_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).tailComp = a.tailComp := rfl

@[simp, grind =]
lemma tailPos_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).tailPos = f a.tailComp a.tailPos := rfl

@[simp, grind =]
lemma headComp_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).headComp = a.headComp := rfl

@[simp, grind =]
lemma headPos_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).headPos = f a.headComp a.headPos := rfl

@[simp, grind =]
lemma isPositive_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).isPositive = a.isPositive := rfl

@[simp, grind =]
lemma signInt_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).signInt = a.signInt := rfl

@[simp, grind =]
lemma tailEndpoint_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).tailEndpoint = (a.tailComp, f a.tailComp a.tailPos) := rfl

@[simp, grind =]
lemma headEndpoint_reparam (f : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).headEndpoint = (a.headComp, f a.headComp a.headPos) := rfl

@[simp, grind =]
lemma reparam_id (a : GaussArrow c) : a.reparam (fun _ p ↦ p) = a := by ext <;> rfl

/-- Composition of arrow reparametrizations. -/
lemma reparam_reparam (f g : Fin c → ℕ → ℕ) (a : GaussArrow c) :
    (a.reparam f).reparam g = a.reparam (fun i p ↦ g i (f i p)) := by ext <;> rfl

/-- Componentwise injective maps induce an injective arrow reparametrization. -/
lemma reparam_injective {f : Fin c → ℕ → ℕ} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (reparam f) := by
  rintro ⟨tc₁, tp₁, hc₁, hp₁, s₁⟩ ⟨tc₂, tp₂, hc₂, hp₂, s₂⟩ h
  simp only [reparam, GaussArrow.mk.injEq] at h ⊢
  rcases h with ⟨rfl, htp, rfl, hhp, rfl⟩
  exact ⟨rfl, hf _ htp, rfl, hf _ hhp, rfl⟩

/-- Componentwise injective reparametrizations preserve non-degeneracy. -/
lemma isNonDegenerate_reparam_iff {f : Fin c → ℕ → ℕ} (hf : ∀ i, Function.Injective (f i))
    (a : GaussArrow c) : (a.reparam f).IsNonDegenerate ↔ a.IsNonDegenerate := by
  simp only [isNonDegenerate_iff, tailEndpoint, headEndpoint, tailComp_reparam,
    tailPos_reparam, headComp_reparam, headPos_reparam, ne_eq, Prod.mk.injEq]
  exact not_congr ⟨fun ⟨hc, hp⟩ ↦ ⟨hc, hf _ (hc ▸ hp)⟩,
    fun ⟨hc, hp⟩ ↦ ⟨hc, by rw [hc, hp]⟩⟩

/-- Componentwise injective reparametrizations preserve endpoint disjointness. -/
lemma disjointEndpoints_reparam_iff {f : Fin c → ℕ → ℕ} (hf : ∀ i, Function.Injective (f i))
    (a b : GaussArrow c) :
    (a.reparam f).DisjointEndpoints (b.reparam f) ↔ a.DisjointEndpoints b := by
  have heq (i j : Fin c) (p q : ℕ) : (i, f i p) = (j, f j q) ↔ (i, p) = (j, q) := by
    simp only [Prod.mk.injEq]
    exact ⟨fun ⟨hc, hp⟩ ↦ by subst hc; exact ⟨rfl, hf _ hp⟩, fun ⟨hc, hp⟩ ↦ ⟨hc, by rw [hc, hp]⟩⟩
  simp only [disjointEndpoints_iff, tailEndpoint, headEndpoint, tailComp_reparam,
    tailPos_reparam, headComp_reparam, headPos_reparam, ne_eq, heq]

end GaussArrow

/-- A based `c`-component Gauss diagram `D ∈ D_c` is a finite set of Gauss arrows. -/
abbrev GaussDiagram (c : ℕ) : Type := Finset (GaussArrow c)

namespace GaussDiagram

variable {c : ℕ}

/-- A based `c`-component Gauss diagram `D` is well-formed if every arrow in `D` is non-degenerate
and distinct arrows in `D` have pairwise disjoint endpoint pairs. -/
@[expose] def IsWellFormed (D : GaussDiagram c) : Prop :=
  (∀ a ∈ D, a.IsNonDegenerate) ∧ ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a.DisjointEndpoints b

@[grind =]
lemma isWellFormed_iff (D : GaussDiagram c) :
    IsWellFormed D ↔
      (∀ a ∈ D, a.IsNonDegenerate) ∧ ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a.DisjointEndpoints b := Iff.rfl

/-- Computable decidability of `GaussDiagram.IsWellFormed`. -/
@[instance_reducible]
instance instDecidableIsWellFormed (D : GaussDiagram c) : Decidable (IsWellFormed D) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The empty Gauss diagram is well-formed. -/
@[simp]
lemma isWellFormed_empty : IsWellFormed (∅ : GaussDiagram c) :=
  ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- Subdiagrams of a well-formed Gauss diagram are well-formed. -/
lemma IsWellFormed.subset {D S : GaussDiagram c} (hD : IsWellFormed D) (hSD : S ⊆ D) :
    IsWellFormed S :=
  ⟨fun a ha ↦ hD.1 a (hSD ha), fun a ha b hb hab ↦ hD.2 a (hSD ha) b (hSD hb) hab⟩

/-- Every arrow in a well-formed Gauss diagram is non-degenerate. -/
lemma IsWellFormed.isNonDegenerate {D : GaussDiagram c} (hD : IsWellFormed D) {a : GaussArrow c}
    (ha : a ∈ D) : a.IsNonDegenerate := hD.1 a ha

/-- In a well-formed Gauss diagram, `a ∈ D` is endpoint-disjoint from every `b ∈ D.erase a`. -/
lemma IsWellFormed.disjointEndpoints_of_mem_erase {D : GaussDiagram c} (hD : IsWellFormed D)
    {a b : GaussArrow c} (ha : a ∈ D) (hb : b ∈ D.erase a) : a.DisjointEndpoints b :=
  hD.2 a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm

end GaussDiagram

/-- Componentwise reparametrization `f_*(D)` of a Gauss diagram `D` along `f : Fin c → ℕ → ℕ`. -/
@[expose] def reparamDiagram {c : ℕ} (f : Fin c → ℕ → ℕ) (D : GaussDiagram c) : GaussDiagram c :=
  D.image (GaussArrow.reparam f)

lemma reparamDiagram_def {c : ℕ} (f : Fin c → ℕ → ℕ) (D : GaussDiagram c) :
    reparamDiagram f D = D.image (GaussArrow.reparam f) := rfl

@[simp, grind =]
lemma reparamDiagram_empty {c : ℕ} (f : Fin c → ℕ → ℕ) :
    reparamDiagram f (∅ : GaussDiagram c) = ∅ := Finset.image_empty _

@[simp, grind =]
lemma mem_reparamDiagram {c : ℕ} {f : Fin c → ℕ → ℕ} {D : GaussDiagram c}
    {b : GaussArrow c} : b ∈ reparamDiagram f D ↔ ∃ a ∈ D, a.reparam f = b := Finset.mem_image

@[simp, grind =]
lemma reparamDiagram_id {c : ℕ} (D : GaussDiagram c) :
    reparamDiagram (fun _ p ↦ p) D = D := by ext a; simp

/-- Composition of diagram reparametrizations. -/
lemma reparamDiagram_reparamDiagram {c : ℕ} (f g : Fin c → ℕ → ℕ) (D : GaussDiagram c) :
    reparamDiagram g (reparamDiagram f D) = reparamDiagram (fun i p ↦ g i (f i p)) D := by
  rw [reparamDiagram_def, reparamDiagram_def, Finset.image_image]
  ext b; simp [Function.comp_def, GaussArrow.reparam_reparam]

/-- Componentwise injective reparametrizations preserve diagram cardinality. -/
lemma card_reparamDiagram_of_injective {c : ℕ} {f : Fin c → ℕ → ℕ}
    (hf : ∀ i, Function.Injective (f i)) (D : GaussDiagram c) :
    (reparamDiagram f D).card = D.card :=
  Finset.card_image_of_injective D (GaussArrow.reparam_injective hf)

/-- Componentwise injective reparametrizations preserve diagram well-formedness. -/
lemma isWellFormed_reparamDiagram_iff {c : ℕ} {f : Fin c → ℕ → ℕ}
    (hf : ∀ i, Function.Injective (f i)) (D : GaussDiagram c) :
    GaussDiagram.IsWellFormed (reparamDiagram f D) ↔ GaussDiagram.IsWellFormed D := by
  have hinj := GaussArrow.reparam_injective hf
  simp only [GaussDiagram.isWellFormed_iff, mem_reparamDiagram, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, GaussArrow.isNonDegenerate_reparam_iff hf, hinj.ne_iff,
    GaussArrow.disjointEndpoints_reparam_iff hf]

/-! ### Part 2: Manturov Crossing Parity and Odd-Parity Writhe -/

/-- Number `e_k(b) ∈ {0, 1, 2}` of endpoints of the Gauss arrow `b` lying on component `k`. -/
@[expose] def endpointIncidence {c : ℕ} (k : Fin c) (b : GaussArrow c) : ℕ :=
  (if b.tailComp = k then 1 else 0) + (if b.headComp = k then 1 else 0)

lemma endpointIncidence_def {c : ℕ} (k : Fin c) (b : GaussArrow c) :
    endpointIncidence k b = (if b.tailComp = k then 1 else 0) + (if b.headComp = k then 1 else 0) :=
  rfl

@[simp, grind =]
lemma endpointIncidence_reparam {c : ℕ} (f : Fin c → ℕ → ℕ) (k : Fin c)
    (b : GaussArrow c) : endpointIncidence k (b.reparam f) = endpointIncidence k b := rfl

@[simp, grind =]
lemma endpointIncidence_zero_one (b : GaussArrow 1) :
    endpointIncidence 0 b = 2 := by
  simp [endpointIncidence, Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0]

/-- Indicator in `{0, 1}` testing whether `(k, p)` lies strictly inside the open chord of `a`. -/
@[expose] def innerPointIndicator {c : ℕ} (a : GaussArrow c) (k : Fin c) (p : ℕ) : ℕ :=
  if a.tailComp = a.headComp ∧ a.tailComp = k ∧
      min a.tailPos a.headPos < p ∧ p < max a.tailPos a.headPos then 1 else 0

lemma innerPointIndicator_def {c : ℕ} (a : GaussArrow c) (k : Fin c) (p : ℕ) :
    innerPointIndicator a k p =
      if a.tailComp = a.headComp ∧ a.tailComp = k ∧
          min a.tailPos a.headPos < p ∧ p < max a.tailPos a.headPos then 1 else 0 := rfl

/-- Indicator in `{0, 1}` testing whether `(k, p)` lies strictly outside the closed chord of `a`. -/
@[expose] def outerPointIndicator {c : ℕ} (a : GaussArrow c) (k : Fin c) (p : ℕ) : ℕ :=
  if a.tailComp = a.headComp ∧ a.tailComp = k ∧
      (p < min a.tailPos a.headPos ∨ max a.tailPos a.headPos < p) then 1 else 0

lemma outerPointIndicator_def {c : ℕ} (a : GaussArrow c) (k : Fin c) (p : ℕ) :
    outerPointIndicator a k p =
      if a.tailComp = a.headComp ∧ a.tailComp = k ∧
          (p < min a.tailPos a.headPos ∨ max a.tailPos a.headPos < p) then 1 else 0 := rfl

/-- Inner endpoint contribution `ι(a, b) ∈ {0, 1, 2}` of `b` strictly inside `a`'s chord. -/
@[expose] def innerContrib {c : ℕ} (a b : GaussArrow c) : ℕ :=
  innerPointIndicator a b.tailComp b.tailPos + innerPointIndicator a b.headComp b.headPos

lemma innerContrib_def {c : ℕ} (a b : GaussArrow c) :
    innerContrib a b =
      innerPointIndicator a b.tailComp b.tailPos + innerPointIndicator a b.headComp b.headPos := rfl

/-- Same-component outer endpoint contribution `ω(a, b) ∈ {0, 1, 2}` of `b` outside `a`'s chord. -/
@[expose] def outerContrib {c : ℕ} (a b : GaussArrow c) : ℕ :=
  outerPointIndicator a b.tailComp b.tailPos + outerPointIndicator a b.headComp b.headPos

lemma outerContrib_def {c : ℕ} (a b : GaussArrow c) :
    outerContrib a b =
      outerPointIndicator a b.tailComp b.tailPos + outerPointIndicator a b.headComp b.headPos := rfl

@[simp]
lemma innerContrib_eq_zero_of_tailComp_ne_headComp {c : ℕ} {a : GaussArrow c}
    (h : a.tailComp ≠ a.headComp) (b : GaussArrow c) : innerContrib a b = 0 := by
  have h0 (m : Fin c) (p : ℕ) : innerPointIndicator a m p = 0 :=
    ite_eq_right_iff.mpr fun h1 ↦ absurd h1.1 h
  rw [innerContrib, h0, h0]

@[simp]
lemma outerContrib_eq_zero_of_tailComp_ne_headComp {c : ℕ} {a : GaussArrow c}
    (h : a.tailComp ≠ a.headComp) (b : GaussArrow c) : outerContrib a b = 0 := by
  have h0 (m : Fin c) (p : ℕ) : outerPointIndicator a m p = 0 :=
    ite_eq_right_iff.mpr fun h1 ↦ absurd h1.1 h
  rw [outerContrib, h0, h0]

private lemma innerPointIndicator_add_outerPointIndicator_of_ne {c : ℕ} {a : GaussArrow c}
    {k m : Fin c} {p : ℕ} (ht : a.tailComp = k) (hh : a.headComp = k)
    (hpt : (m, p) ≠ a.tailEndpoint) (hph : (m, p) ≠ a.headEndpoint) :
    innerPointIndicator a m p + outerPointIndicator a m p = if m = k then 1 else 0 := by
  by_cases hmk : m = k
  · subst hmk
    have hpt' : p ≠ a.tailPos := fun hp ↦ hpt (Prod.ext ht.symm hp)
    have hph' : p ≠ a.headPos := fun hp ↦ hph (Prod.ext hh.symm hp)
    simp only [innerPointIndicator, outerPointIndicator, ht, hh, true_and, ↓reduceIte]
    split_ifs <;> omega
  · simp [innerPointIndicator, outerPointIndicator, ht, hmk, Ne.symm hmk]

/-- Pointwise inner/outer partition `ι(a, b) + ω(a, b) = e_k(b)` for endpoint-disjoint arrows. -/
theorem innerContrib_add_outerContrib {c : ℕ} {a b : GaussArrow c} {k : Fin c}
    (ht : a.tailComp = k) (hh : a.headComp = k) (hdisj : a.DisjointEndpoints b) :
    innerContrib a b + outerContrib a b = endpointIncidence k b := by
  have h1 := innerPointIndicator_add_outerPointIndicator_of_ne ht hh hdisj.1.symm hdisj.2.2.1.symm
  have h2 := innerPointIndicator_add_outerPointIndicator_of_ne ht hh hdisj.2.1.symm hdisj.2.2.2.symm
  rw [innerContrib, outerContrib, endpointIncidence]; omega

/-- Strictly increasing reparametrizations preserve inner endpoint contributions. -/
lemma innerContrib_reparam {c : ℕ} {f : Fin c → ℕ → ℕ} (hf : ∀ i, StrictMono (f i))
    (a b : GaussArrow c) : innerContrib (a.reparam f) (b.reparam f) = innerContrib a b := by
  have hpt (m : Fin c) (p : ℕ) :
      innerPointIndicator (a.reparam f) m (f m p) = innerPointIndicator a m p := by
    simp only [innerPointIndicator, GaussArrow.tailComp_reparam, GaussArrow.headComp_reparam,
      GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam]
    refine if_ctx_congr ⟨fun ⟨hth, htm, hlo, hhi⟩ ↦ ⟨hth, htm, ?_, ?_⟩,
      fun ⟨hth, htm, hlo, hhi⟩ ↦ ⟨hth, htm, ?_, ?_⟩⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rw [htm, hth.symm.trans htm, ← (hf m).monotone.map_min] at hlo; exact (hf m).lt_iff_lt.mp hlo
    · rw [htm, hth.symm.trans htm, ← (hf m).monotone.map_max] at hhi; exact (hf m).lt_iff_lt.mp hhi
    · rw [htm, hth.symm.trans htm, ← (hf m).monotone.map_min]; exact hf m hlo
    · rw [htm, hth.symm.trans htm, ← (hf m).monotone.map_max]; exact hf m hhi
  simp only [innerContrib, GaussArrow.tailComp_reparam, GaussArrow.tailPos_reparam,
    GaussArrow.headComp_reparam, GaussArrow.headPos_reparam, hpt]

/-- Inner endpoint count `ν(a; D) = ∑_{b ∈ D \ {a}} ι(a, b)` of a Gauss arrow `a` in `D`. -/
@[expose] def innerEndpointCount {c : ℕ} (a : GaussArrow c) (D : GaussDiagram c) : ℕ :=
  ∑ b ∈ D.erase a, innerContrib a b

lemma innerEndpointCount_def {c : ℕ} (a : GaussArrow c) (D : GaussDiagram c) :
    innerEndpointCount a D = ∑ b ∈ D.erase a, innerContrib a b := rfl

@[simp, grind =]
lemma innerEndpointCount_empty {c : ℕ} (a : GaussArrow c) :
    innerEndpointCount a (∅ : GaussDiagram c) = 0 := by simp [innerEndpointCount]

/-- Outer endpoint count `ν^out(a; D) = ∑_{b ∈ D \ {a}} ω(a, b)` of a Gauss arrow `a` in `D`. -/
@[expose] def outerEndpointCount {c : ℕ} (a : GaussArrow c) (D : GaussDiagram c) : ℕ :=
  ∑ b ∈ D.erase a, outerContrib a b

lemma outerEndpointCount_def {c : ℕ} (a : GaussArrow c) (D : GaussDiagram c) :
    outerEndpointCount a D = ∑ b ∈ D.erase a, outerContrib a b := rfl

@[simp, grind =]
lemma outerEndpointCount_empty {c : ℕ} (a : GaussArrow c) :
    outerEndpointCount a (∅ : GaussDiagram c) = 0 := by simp [outerEndpointCount]

/-- Partition of component-`k` endpoint incidence into inner and outer endpoint counts. -/
theorem innerEndpointCount_add_outerEndpointCount {c : ℕ} {a : GaussArrow c}
    {D : GaussDiagram c} {k : Fin c} (ht : a.tailComp = k) (hh : a.headComp = k)
    (hdisj : ∀ b ∈ D.erase a, a.DisjointEndpoints b) :
    innerEndpointCount a D + outerEndpointCount a D = ∑ b ∈ D.erase a, endpointIncidence k b := by
  rw [innerEndpointCount, outerEndpointCount, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b hb ↦ innerContrib_add_outerContrib ht hh (hdisj b hb)

/-- Strictly increasing reparametrizations preserve inner endpoint counts. -/
lemma innerEndpointCount_reparamDiagram {c : ℕ} {f : Fin c → ℕ → ℕ}
    (hf : ∀ i, StrictMono (f i)) (a : GaussArrow c) (D : GaussDiagram c) :
    innerEndpointCount (a.reparam f) (reparamDiagram f D) = innerEndpointCount a D := by
  have hinj := GaussArrow.reparam_injective (fun i ↦ (hf i).injective)
  rw [innerEndpointCount, reparamDiagram_def, ← Finset.image_erase hinj,
    Finset.sum_image (fun x _ y _ h ↦ hinj h), innerEndpointCount]
  exact Finset.sum_congr rfl fun b _ ↦ innerContrib_reparam hf a b

/-- Predicate asserting that every arrow in `D` has even Manturov crossing parity. -/
@[expose] def IsAllEven {c : ℕ} (D : GaussDiagram c) : Prop :=
  ∀ a ∈ D, Even (innerEndpointCount a D)

@[grind =]
lemma isAllEven_iff {c : ℕ} (D : GaussDiagram c) :
    IsAllEven D ↔ ∀ a ∈ D, Even (innerEndpointCount a D) := Iff.rfl

/-- Computable decidability of `IsAllEven`. -/
@[instance_reducible]
instance instDecidableIsAllEven {c : ℕ} (D : GaussDiagram c) : Decidable (IsAllEven D) :=
  inferInstanceAs (Decidable (∀ a ∈ D, Even (innerEndpointCount a D)))

@[simp]
lemma isAllEven_empty {c : ℕ} : IsAllEven (∅ : GaussDiagram c) :=
  fun _ h ↦ False.elim (Finset.notMem_empty _ h)

/-- Manturov's odd-parity writhe `w_odd(D) = ∑_{a ∈ D, ν(a; D) odd} σ(ε(a)) ∈ ℤ`. -/
@[expose] def oddParityWrithe {c : ℕ} (D : GaussDiagram c) : ℤ :=
  ∑ a ∈ D, if Odd (innerEndpointCount a D) then a.signInt else 0

lemma oddParityWrithe_def {c : ℕ} (D : GaussDiagram c) :
    oddParityWrithe D = ∑ a ∈ D, if Odd (innerEndpointCount a D) then a.signInt else 0 := rfl

@[simp, grind =]
lemma oddParityWrithe_empty {c : ℕ} : oddParityWrithe (∅ : GaussDiagram c) = 0 := by
  simp [oddParityWrithe]

/-- Every all-even Gauss diagram has vanishing odd-parity writhe. -/
theorem oddParityWrithe_eq_zero_of_isAllEven {c : ℕ} {D : GaussDiagram c} (hD : IsAllEven D) :
    oddParityWrithe D = 0 :=
  Finset.sum_eq_zero fun a ha ↦
    ite_eq_right_iff.mpr fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr (hD a ha))

/-- Strictly increasing componentwise reparametrizations preserve Manturov's odd-parity writhe. -/
theorem oddParityWrithe_reparamDiagram {c : ℕ} {f : Fin c → ℕ → ℕ}
    (hf : ∀ i, StrictMono (f i)) (D : GaussDiagram c) :
    oddParityWrithe (reparamDiagram f D) = oddParityWrithe D := by
  have hinj := GaussArrow.reparam_injective (fun i ↦ (hf i).injective)
  rw [oddParityWrithe, reparamDiagram_def, Finset.sum_image (fun x _ y _ h ↦ hinj h),
    oddParityWrithe]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← reparamDiagram_def, innerEndpointCount_reparamDiagram hf a D, GaussArrow.signInt_reparam]

end PaperLib.KnotTheory.Virtual
