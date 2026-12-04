module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.RelativeChainComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts

import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Relative Conley Homology and Conley–Morse Decomposition on Simplicial Complexes

For a pair `(X, XMinus)` of `PreAbstractSimplicialComplex ι` and an associative unital ring
`R`, this module develops combinatorial Conley homology and the Conley–Morse decomposition:

1. `closureSubcomplex X S` is the downward closure of `S ∩ X.faces` in `X`,
   `morseDifference X XMinus := X.faces \ XMinus.faces`, and
   `morseLink X XMinus S := closureSubcomplex X S ⊓ XMinus`.
2. `morseRel X XMinus` (symmetric-transitive closure of face inclusion in `X \ XMinus`)
   partitions `morseDifference X XMinus` into `MorseComponent X XMinus` classes satisfying
   `(closureSubcomplex X S_c).faces = S_c ∪ (morseLink X XMinus S_c).faces`,
   `Disjoint S_c (morseLink X XMinus S_c).faces`, and pairwise separation.
3. `conleyChainComplex R X XMinus S` and `conleyIndex R X XMinus S k`, together with
   `IsRegularMorseSet`, `IsCriticalMorseSet`, and `IsMorseSaddle`.
4. Excision (`conleyExcisionChainComplexIso`, `conleyExcisionHomologyIso`), direct-sum
   decomposition (`conleyChainComplexDirectSumIso`, `conleyIndexDirectSumIso`,
   `finrank_relHomology_eq_sum_conleyIndex`), and `weightSublevel` compatibility. Concrete
   isolated-simplex saddle and two-component direct-sum witnesses live in
   `PaperLib.AlgebraicTopology.SimplicialComplex.RelativeConleySaddles`.

## Main declarations

- `PreAbstractSimplicialComplex.closureSubcomplex`, `PreAbstractSimplicialComplex.morseDifference`,
  `PreAbstractSimplicialComplex.morseLink`, `PreAbstractSimplicialComplex.morseFaceStep`,
  `PreAbstractSimplicialComplex.morseRel`, `PreAbstractSimplicialComplex.MorseComponent`,
  `PreAbstractSimplicialComplex.morseComponent`
- `PreAbstractSimplicialComplex.faces_closureSubcomplex_morseComponent`,
  `PreAbstractSimplicialComplex.disjoint_morseComponent_morseLink`,
  `PreAbstractSimplicialComplex.closureSubcomplex_inf_le_of_ne`
- `PreAbstractSimplicialComplex.conleyChainComplex`, `PreAbstractSimplicialComplex.conleyIndex`,
  `PreAbstractSimplicialComplex.IsRegularMorseSet`,
  `PreAbstractSimplicialComplex.IsCriticalMorseSet`, `PreAbstractSimplicialComplex.IsMorseSaddle`
- `PreAbstractSimplicialComplex.conleyExcisionChainComplexIso`,
  `PreAbstractSimplicialComplex.conleyExcisionHomologyIso`,
  `PreAbstractSimplicialComplex.conleyChainComplexDirectSumIso`,
  `PreAbstractSimplicialComplex.conleyIndexDirectSumIso`,
  `PreAbstractSimplicialComplex.finrank_relHomology_eq_sum_conleyIndex`

## Source correspondence

- Literature: C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS Reg. Conf. Ser. Math.
  38, AMS (1978); R. Forman, *Morse Theory for Cell Complexes*, Adv. Math. 134 (1998), 90–145;
  T. Kaczynski, K. Mischaikow, and M. Mrozek, *Computational Homology*, Springer (2004).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Finsupp

universe u v

namespace PreAbstractSimplicialComplex

section ClosureDifferenceLink

variable {ι : Type u}

/-- The smallest subcomplex of `X` containing `S ∩ X.faces`. -/
def closureSubcomplex (X : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    PreAbstractSimplicialComplex ι where
  faces := {τ : Finset ι | τ.Nonempty ∧ ∃ σ ∈ S, σ ∈ X ∧ τ ⊆ σ}
  isRelLowerSet_faces := fun {_} ⟨hτ, σ, hσS, hσX, hτσ⟩ ↦
    ⟨hτ, fun _ hρτ hρ ↦ ⟨hρ, σ, hσS, hσX, hρτ.trans hτσ⟩⟩

/-- Explicit unfolding of `closureSubcomplex`. -/
theorem closureSubcomplex_def (X : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    closureSubcomplex X S =
      { faces := {τ : Finset ι | τ.Nonempty ∧ ∃ σ ∈ S, σ ∈ X ∧ τ ⊆ σ}
        isRelLowerSet_faces := fun {_} ⟨hτ, σ, hσS, hσX, hτσ⟩ ↦
          ⟨hτ, fun _ hρτ hρ ↦ ⟨hρ, σ, hσS, hσX, hρτ.trans hτσ⟩⟩ } := by rfl

/-- Membership characterization for `closureSubcomplex X S`. -/
@[simp, grind =]
theorem mem_closureSubcomplex_iff {X : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)}
    {τ : Finset ι} : τ ∈ closureSubcomplex X S ↔ τ.Nonempty ∧ ∃ σ ∈ S, σ ∈ X ∧ τ ⊆ σ := Iff.rfl

/-- `closureSubcomplex X S` is a subcomplex of `X`. -/
theorem closureSubcomplex_le_self (X : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    closureSubcomplex X S ≤ X := fun _ ⟨hτ, _, _, hσX, hτσ⟩ ↦ (X.isRelLowerSet_faces hσX).2 hτσ hτ

/-- `closureSubcomplex X` is monotone in `S`. -/
theorem closureSubcomplex_mono (X : PreAbstractSimplicialComplex ι) {S T : Set (Finset ι)}
    (hST : S ⊆ T) : closureSubcomplex X S ≤ closureSubcomplex X T :=
  fun _ ⟨hτ, σ, hσS, hσX, hτσ⟩ ↦ ⟨hτ, σ, hST hσS, hσX, hτσ⟩

/-- Any face in `S ∩ X.faces` belongs to `closureSubcomplex X S`. -/
theorem mem_closureSubcomplex_of_mem {X : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)}
    {σ : Finset ι} (hσS : σ ∈ S) (hσX : σ ∈ X) : σ ∈ closureSubcomplex X S :=
  ⟨(X.isRelLowerSet_faces hσX).1, σ, hσS, hσX, Finset.Subset.rfl⟩

/-- Intersecting `S` with `X.faces` does not change `closureSubcomplex X S`. -/
@[simp]
theorem closureSubcomplex_inter_faces (X : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    closureSubcomplex X (S ∩ X.faces) = closureSubcomplex X S := by
  refine SetLike.ext fun _ ↦ ?_
  simp only [mem_closureSubcomplex_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨hτ, σ, hσ, _, hτσ⟩ ↦ ⟨hτ, σ, hσ.1, hσ.2, hτσ⟩,
    fun ⟨hτ, σ, hσS, hσX, hτσ⟩ ↦ ⟨hτ, σ, ⟨hσS, hσX⟩, hσX, hτσ⟩⟩

/-- The closure subcomplex of `∅` is `⊥`. -/
@[simp, grind =]
theorem closureSubcomplex_empty (X : PreAbstractSimplicialComplex ι) :
    closureSubcomplex X ∅ = ⊥ :=
  le_antisymm (fun _ ⟨_, _, h, _⟩ ↦ h.elim) bot_le

/-- The closure subcomplex of a subcomplex `L ≤ X` is `L`. -/
theorem closureSubcomplex_eq_self_of_le {X L : PreAbstractSimplicialComplex ι} (hLX : L ≤ X) :
    closureSubcomplex X L.faces = L :=
  le_antisymm (fun _ ⟨hτ, _, hσL, _, hτσ⟩ ↦ (L.isRelLowerSet_faces hσL).2 hτσ hτ)
    fun _ hσL ↦ mem_closureSubcomplex_of_mem hσL (hLX hσL)

/-- Finiteness of `X.faces` implies finiteness of `(closureSubcomplex X S).faces`. -/
theorem finite_faces_closureSubcomplex {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (S : Set (Finset ι)) : (closureSubcomplex X S).faces.Finite :=
  hX.subset (closureSubcomplex_le_self X S)

/-- The locally closed difference set `X.faces \ XMinus.faces`. -/
def morseDifference (X XMinus : PreAbstractSimplicialComplex ι) : Set (Finset ι) :=
  X.faces \ XMinus.faces

/-- Explicit unfolding of `morseDifference`. -/
theorem morseDifference_def (X XMinus : PreAbstractSimplicialComplex ι) :
    morseDifference X XMinus = X.faces \ XMinus.faces := by rfl

/-- Membership characterization for `morseDifference X XMinus`. -/
@[simp, grind =]
theorem mem_morseDifference_iff {X XMinus : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ morseDifference X XMinus ↔ σ ∈ X ∧ σ ∉ XMinus := Iff.rfl

/-- `morseDifference X XMinus` is empty if and only if `X ≤ XMinus`. -/
@[simp, grind =]
theorem morseDifference_eq_empty_iff {X XMinus : PreAbstractSimplicialComplex ι} :
    morseDifference X XMinus = ∅ ↔ X ≤ XMinus := Set.sdiff_eq_empty

/-- Finiteness of `X.faces` implies finiteness of `morseDifference X XMinus`. -/
theorem finite_morseDifference {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (XMinus : PreAbstractSimplicialComplex ι) : (morseDifference X XMinus).Finite :=
  hX.subset Set.sdiff_subset

/-- When `XMinus ≤ X`, `closureSubcomplex X (morseDifference X XMinus) ⊔ XMinus = X`. -/
theorem closureSubcomplex_morseDifference_sup_eq_of_le
    {X XMinus : PreAbstractSimplicialComplex ι} (h : XMinus ≤ X) :
    closureSubcomplex X (morseDifference X XMinus) ⊔ XMinus = X :=
  le_antisymm (sup_le (closureSubcomplex_le_self X _) h) fun _ hσX ↦
    by_cases (fun hM ↦ Or.inr hM) fun hM ↦ Or.inl (mem_closureSubcomplex_of_mem ⟨hσX, hM⟩ hσX)

/-- The Morse link (exit boundary) of `S` relative to `XMinus`: `closureSubcomplex X S ⊓ XMinus`. -/
def morseLink (X XMinus : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    PreAbstractSimplicialComplex ι := closureSubcomplex X S ⊓ XMinus

/-- Explicit unfolding of `morseLink`. -/
theorem morseLink_def (X XMinus : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    morseLink X XMinus S = closureSubcomplex X S ⊓ XMinus := by rfl

/-- Membership characterization for `morseLink X XMinus S`. -/
@[simp, grind =]
theorem mem_morseLink_iff {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)}
    {τ : Finset ι} : τ ∈ morseLink X XMinus S ↔ τ ∈ closureSubcomplex X S ∧ τ ∈ XMinus := Iff.rfl

/-- `morseLink X XMinus S` is a subcomplex of `closureSubcomplex X S`. -/
theorem morseLink_le_closureSubcomplex (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) : morseLink X XMinus S ≤ closureSubcomplex X S := inf_le_left

/-- `morseLink X XMinus S` is a subcomplex of `XMinus`. -/
theorem morseLink_le_right (X XMinus : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    morseLink X XMinus S ≤ XMinus := inf_le_right

/-- `morseLink X XMinus` is monotone in `S`. -/
theorem morseLink_mono (X XMinus : PreAbstractSimplicialComplex ι) {S T : Set (Finset ι)}
    (hST : S ⊆ T) : morseLink X XMinus S ≤ morseLink X XMinus T :=
  inf_le_inf_right XMinus (closureSubcomplex_mono X hST)

/-- The Morse link of `∅` is `⊥`. -/
@[simp, grind =]
theorem morseLink_empty (X XMinus : PreAbstractSimplicialComplex ι) : morseLink X XMinus ∅ = ⊥ := by
  rw [morseLink_def, closureSubcomplex_empty, bot_inf_eq]

/-- Finiteness of `X.faces` implies finiteness of `(morseLink X XMinus S).faces`. -/
theorem finite_faces_morseLink {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (XMinus : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    (morseLink X XMinus S).faces.Finite :=
  hX.subset ((morseLink_le_closureSubcomplex X XMinus S).trans (closureSubcomplex_le_self X S))

end ClosureDifferenceLink

section MorseComponents

variable {ι : Type u}

/-- Single face-incidence step inside `morseDifference X XMinus`: `τ ⊆ σ`. -/
def morseFaceStep {X XMinus : PreAbstractSimplicialComplex ι}
    (τ σ : morseDifference X XMinus) : Prop := τ.1 ⊆ σ.1

/-- Explicit unfolding of `morseFaceStep`. -/
theorem morseFaceStep_def {X XMinus : PreAbstractSimplicialComplex ι}
    (τ σ : morseDifference X XMinus) : morseFaceStep τ σ ↔ τ.1 ⊆ σ.1 := Iff.rfl

/-- Characterization of `morseFaceStep`. -/
@[simp, grind =]
theorem morseFaceStep_iff {X XMinus : PreAbstractSimplicialComplex ι}
    {τ σ : morseDifference X XMinus} : morseFaceStep τ σ ↔ τ.1 ⊆ σ.1 := Iff.rfl

/-- Morse equivalence relation: symmetric-transitive closure of face inclusion in `X \ XMinus`. -/
def morseRel (X XMinus : PreAbstractSimplicialComplex ι) :
    morseDifference X XMinus → morseDifference X XMinus → Prop :=
  Relation.EqvGen (morseFaceStep (X := X) (XMinus := XMinus))

/-- Explicit unfolding of `morseRel`. -/
theorem morseRel_def (X XMinus : PreAbstractSimplicialComplex ι) :
    morseRel X XMinus = Relation.EqvGen (morseFaceStep (X := X) (XMinus := XMinus)) := by rfl

/-- Characterization of `morseRel`. -/
theorem morseRel_iff {X XMinus : PreAbstractSimplicialComplex ι}
    {τ σ : morseDifference X XMinus} :
    morseRel X XMinus τ σ ↔ Relation.EqvGen (morseFaceStep (X := X) (XMinus := XMinus)) τ σ :=
  Iff.rfl

/-- Reflexivity of `morseRel`. -/
@[simp]
theorem morseRel_refl {X XMinus : PreAbstractSimplicialComplex ι} (σ : morseDifference X XMinus) :
    morseRel X XMinus σ σ := Relation.EqvGen.refl σ

/-- Symmetry of `morseRel`. -/
theorem morseRel_symm {X XMinus : PreAbstractSimplicialComplex ι} {τ σ : morseDifference X XMinus}
    (h : morseRel X XMinus τ σ) : morseRel X XMinus σ τ := Relation.EqvGen.symm τ σ h

/-- Face inclusion `τ.1 ⊆ σ.1` inside `morseDifference X XMinus` witnesses `morseRel`. -/
theorem morseRel_of_subset {X XMinus : PreAbstractSimplicialComplex ι}
    {τ σ : morseDifference X XMinus} (h : τ.1 ⊆ σ.1) : morseRel X XMinus τ σ :=
  Relation.EqvGen.rel τ σ h

/-- Setoid of faces in `morseDifference X XMinus` under `morseRel`. -/
def morseSetoid (X XMinus : PreAbstractSimplicialComplex ι) :
    Setoid (morseDifference X XMinus) where
  r := morseRel X XMinus
  iseqv := Relation.EqvGen.is_equivalence (morseFaceStep (X := X) (XMinus := XMinus))
/-- Relation unfolding for `morseSetoid`. -/
@[simp]
theorem morseSetoid_r (X XMinus : PreAbstractSimplicialComplex ι)
    (τ σ : morseDifference X XMinus) :
    (morseSetoid X XMinus).r τ σ ↔ morseRel X XMinus τ σ := by
  exact Iff.rfl
/-- Relation characterization for `morseSetoid`. -/
theorem morseSetoid_eq (X XMinus : PreAbstractSimplicialComplex ι)
    (τ σ : morseDifference X XMinus) :
    (morseSetoid X XMinus).r τ σ ↔ morseRel X XMinus τ σ :=
  Iff.rfl

/-- Index type of Morse connected components of `X \ XMinus`. -/
def MorseComponent (X XMinus : PreAbstractSimplicialComplex ι) : Type u :=
  Quotient (morseSetoid X XMinus)
/-- Definitional unfolding of `MorseComponent`. -/
theorem morseComponentType_def (X XMinus : PreAbstractSimplicialComplex ι) :
    MorseComponent X XMinus = Quotient (morseSetoid X XMinus) := by
  rfl
/-- Definitional unfolding of `MorseComponent`. -/
theorem MorseComponent_def (X XMinus : PreAbstractSimplicialComplex ι) :
    MorseComponent X XMinus = Quotient (morseSetoid X XMinus) := by
  rfl
/-- The canonical Morse connected component containing `σ ∈ morseDifference X XMinus`. -/
def morseComponentOf (X XMinus : PreAbstractSimplicialComplex ι) {σ : Finset ι}
    (hσ : σ ∈ morseDifference X XMinus) : MorseComponent X XMinus :=
  Quotient.mk (morseSetoid X XMinus) ⟨σ, hσ⟩
/-- Induction principle on `MorseComponent X XMinus` via `morseComponentOf`. -/
theorem MorseComponent.ind {X XMinus : PreAbstractSimplicialComplex ι}
    {P : MorseComponent X XMinus → Prop}
    (h : ∀ {σ : Finset ι} (hσ : σ ∈ morseDifference X XMinus), P (morseComponentOf X XMinus hσ))
    (c : MorseComponent X XMinus) : P c :=
  Quotient.inductionOn c fun ⟨_, hσ⟩ ↦ h hσ
/-- Descent of a `morseRel`-invariant function to `MorseComponent X XMinus`. -/
def MorseComponent.lift {X XMinus : PreAbstractSimplicialComplex ι} {α : Sort*}
    (f : morseDifference X XMinus → α)
    (hf : ∀ τ σ, morseRel X XMinus τ σ → f τ = f σ) : MorseComponent X XMinus → α :=
  Quotient.lift f hf
/-- Computation rule for `MorseComponent.lift` on `morseComponentOf`. -/
@[simp]
theorem MorseComponent.lift_morseComponentOf {X XMinus : PreAbstractSimplicialComplex ι}
    {α : Sort*} (f : morseDifference X XMinus → α)
    (hf : ∀ τ σ, morseRel X XMinus τ σ → f τ = f σ)
    {σ : Finset ι} (hσ : σ ∈ morseDifference X XMinus) :
    MorseComponent.lift f hf (morseComponentOf X XMinus hσ) = f ⟨σ, hσ⟩ := by
  rfl
/-- Equality of canonical Morse component representatives reduces to `morseRel`. -/
@[simp]
theorem morseComponentOf_eq_iff {X XMinus : PreAbstractSimplicialComplex ι} {τ σ : Finset ι}
    (hτ : τ ∈ morseDifference X XMinus) (hσ : σ ∈ morseDifference X XMinus) :
    morseComponentOf X XMinus hτ = morseComponentOf X XMinus hσ ↔
      morseRel X XMinus ⟨τ, hτ⟩ ⟨σ, hσ⟩ := Quotient.eq (r := morseSetoid X XMinus)
/-- Equality characterization for `morseComponentOf`. -/
theorem morseComponentOf_eq {X XMinus : PreAbstractSimplicialComplex ι} {τ σ : Finset ι}
    (hτ : τ ∈ morseDifference X XMinus) (hσ : σ ∈ morseDifference X XMinus) :
    morseComponentOf X XMinus hτ = morseComponentOf X XMinus hσ ↔
      morseRel X XMinus ⟨τ, hτ⟩ ⟨σ, hσ⟩ :=
  morseComponentOf_eq_iff hτ hσ

/-- The underlying set of faces of a Morse component `c : MorseComponent X XMinus`. -/
def morseComponent (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) :
    Set (Finset ι) :=
  {σ : Finset ι | ∃ hσ : σ ∈ morseDifference X XMinus, morseComponentOf X XMinus hσ = c}
/-- Explicit unfolding of `morseComponent`. -/
theorem morseComponent_def (X XMinus : PreAbstractSimplicialComplex ι)
    (c : MorseComponent X XMinus) : morseComponent X XMinus c =
      {σ : Finset ι | ∃ hσ : σ ∈ morseDifference X XMinus, morseComponentOf X XMinus hσ = c} := by
  rfl
/-- Membership characterization for `morseComponent X XMinus c`. -/
@[simp, grind =]
theorem mem_morseComponent_iff {X XMinus : PreAbstractSimplicialComplex ι}
    {c : MorseComponent X XMinus} {σ : Finset ι} : σ ∈ morseComponent X XMinus c ↔
      ∃ hσ : σ ∈ morseDifference X XMinus, morseComponentOf X XMinus hσ = c := Iff.rfl
/-- A face `σ ∈ morseDifference X XMinus` belongs to its own Morse component. -/
theorem mem_morseComponent_self {X XMinus : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ morseDifference X XMinus) :
    σ ∈ morseComponent X XMinus (morseComponentOf X XMinus hσ) := ⟨hσ, rfl⟩
/-- Every Morse component is a subset of `morseDifference X XMinus`. -/
theorem morseComponent_subset_morseDifference (X XMinus : PreAbstractSimplicialComplex ι)
    (c : MorseComponent X XMinus) : morseComponent X XMinus c ⊆ morseDifference X XMinus :=
  fun _ ⟨hσ, _⟩ ↦ hσ
/-- Every Morse component is a subset of `X.faces`. -/
theorem morseComponent_subset_faces (X XMinus : PreAbstractSimplicialComplex ι)
    (c : MorseComponent X XMinus) : morseComponent X XMinus c ⊆ X.faces :=
  (morseComponent_subset_morseDifference X XMinus c).trans Set.sdiff_subset
/-- Every Morse component is disjoint from `XMinus.faces`. -/
theorem morseComponent_disjoint_faces (X XMinus : PreAbstractSimplicialComplex ι)
    (c : MorseComponent X XMinus) : Disjoint (morseComponent X XMinus c) XMinus.faces :=
  Set.disjoint_sdiff_left.mono_left (morseComponent_subset_morseDifference X XMinus c)
/-- Every Morse component is nonempty. -/
theorem morseComponent_nonempty {X XMinus : PreAbstractSimplicialComplex ι}
    (c : MorseComponent X XMinus) : (morseComponent X XMinus c).Nonempty :=
  let ⟨⟨σ, hσ⟩, hc⟩ := Quotient.exists_rep c; ⟨σ, hσ, hc⟩
/-- Distinct Morse components have distinct underlying face sets. -/
theorem morseComponent_injective (X XMinus : PreAbstractSimplicialComplex ι) :
    Function.Injective (morseComponent X XMinus) := fun c₁ _ h ↦
  let ⟨_, hσ₁⟩ := morseComponent_nonempty c₁; hσ₁.choose_spec.symm.trans (h ▸ hσ₁).choose_spec
/-- Equality of Morse components as sets is equivalent to equality in `MorseComponent`. -/
@[simp, grind =]
theorem morseComponent_eq_iff {X XMinus : PreAbstractSimplicialComplex ι}
    {c₁ c₂ : MorseComponent X XMinus} :
    morseComponent X XMinus c₁ = morseComponent X XMinus c₂ ↔ c₁ = c₂ :=
  (morseComponent_injective X XMinus).eq_iff
/-- Distinct Morse components are pairwise disjoint. -/
theorem morseComponent_disjoint_of_ne {X XMinus : PreAbstractSimplicialComplex ι}
    {c₁ c₂ : MorseComponent X XMinus} (h : c₁ ≠ c₂) :
    Disjoint (morseComponent X XMinus c₁) (morseComponent X XMinus c₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, e₁⟩ ⟨_, e₂⟩ ↦ h (e₁.symm.trans e₂)
/-- The union of all Morse components is `morseDifference X XMinus`. -/
theorem iUnion_morseComponent (X XMinus : PreAbstractSimplicialComplex ι) :
    (⋃ c : MorseComponent X XMinus, morseComponent X XMinus c) = morseDifference X XMinus :=
  Set.ext fun _ ↦ by simp only [Set.mem_iUnion, mem_morseComponent_iff]; exact
    ⟨fun ⟨_, hσ, _⟩ ↦ hσ, fun hσ ↦ ⟨morseComponentOf X XMinus hσ, hσ, rfl⟩⟩
/-- Morse components are downward-closed inside `morseDifference X XMinus`. -/
theorem mem_morseComponent_of_subset {X XMinus : PreAbstractSimplicialComplex ι}
    {c : MorseComponent X XMinus} {σ τ : Finset ι}
    (hσ : σ ∈ morseComponent X XMinus c) (hτ : τ ∈ morseDifference X XMinus) (hτσ : τ ⊆ σ) :
    τ ∈ morseComponent X XMinus c := ⟨hτ, hσ.choose_spec ▸ Quotient.sound (morseRel_of_subset hτσ)⟩
/-- Morse components are upward-closed inside `morseDifference X XMinus`. -/
theorem mem_morseComponent_of_superset {X XMinus : PreAbstractSimplicialComplex ι}
    {c : MorseComponent X XMinus} {σ τ : Finset ι}
    (hσ : σ ∈ morseComponent X XMinus c) (hτ : τ ∈ morseDifference X XMinus) (hστ : σ ⊆ τ) :
    τ ∈ morseComponent X XMinus c :=
  ⟨hτ, hσ.choose_spec ▸ Quotient.sound (morseRel_symm (morseRel_of_subset hστ))⟩
/-- If `X` has finitely many faces, `MorseComponent X XMinus` is finite. -/
theorem finite_morseComponent {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (XMinus : PreAbstractSimplicialComplex ι) : Finite (MorseComponent X XMinus) :=
  let _ : Finite (morseDifference X XMinus) := (finite_morseDifference hX XMinus).to_subtype
  Finite.of_surjective (Quotient.mk (morseSetoid X XMinus)) Quotient.mk_surjective
/-- When `ι` is finite, `MorseComponent X XMinus` is finite. -/
instance [Finite ι] (X XMinus : PreAbstractSimplicialComplex ι) :
    Finite (MorseComponent X XMinus) := by
  classical
  exact finite_morseComponent (Set.toFinite X.faces) XMinus
/-- `MorseComponent X XMinus` is empty if and only if `X ≤ XMinus`. -/
theorem isEmpty_morseComponent_iff {X XMinus : PreAbstractSimplicialComplex ι} :
    IsEmpty (MorseComponent X XMinus) ↔ X ≤ XMinus := by
  rw [← morseDifference_eq_empty_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h σ hσ ↦ h.false (morseComponentOf X XMinus hσ), fun h ↦ ⟨fun c ↦
    let ⟨σ, hσ⟩ := morseComponent_nonempty c
    h σ (morseComponent_subset_morseDifference X XMinus c hσ)⟩⟩
end MorseComponents
section PartitionAndSeparation
variable {ι : Type u}

/-- **Partition lemma (general form)**: any `S ⊆ X \ XMinus` downward-closed inside `X \ XMinus`
satisfies `(closureSubcomplex X S).faces = S ∪ (morseLink X XMinus S).faces`. -/
theorem faces_closureSubcomplex_eq_union_morseLink {X XMinus : PreAbstractSimplicialComplex ι}
    {S : Set (Finset ι)} (hS : S ⊆ morseDifference X XMinus)
    (hdown : ∀ ⦃σ τ : Finset ι⦄, σ ∈ S → τ ∈ morseDifference X XMinus → τ ⊆ σ → τ ∈ S) :
    (closureSubcomplex X S).faces = S ∪ (morseLink X XMinus S).faces := by
  ext τ; simp only [Set.mem_union]
  exact ⟨fun ⟨hτ, σ, hσS, hσX, hτσ⟩ ↦
      by_cases (fun hM ↦ Or.inr ⟨⟨hτ, σ, hσS, hσX, hτσ⟩, hM⟩)
        fun hM ↦ Or.inl (hdown hσS ⟨(X.isRelLowerSet_faces hσX).2 hτσ hτ, hM⟩ hτσ),
    fun h ↦ h.elim (fun hτS ↦ mem_closureSubcomplex_of_mem hτS (hS hτS).1) fun hτ ↦ hτ.1⟩

/-- Any subset `S ⊆ X \ XMinus` is disjoint from `(morseLink X XMinus S).faces`. -/
theorem disjoint_morseLink_of_subset_morseDifference {X XMinus : PreAbstractSimplicialComplex ι}
    {S : Set (Finset ι)} (hS : S ⊆ morseDifference X XMinus) :
    Disjoint S (morseLink X XMinus S).faces :=
  Set.disjoint_left.mpr fun _ hσS hσL ↦ (hS hσS).2 hσL.2

/-- Relative face characterization for `(closureSubcomplex X S, morseLink X XMinus S)`. -/
theorem mem_closureSubcomplex_and_notMem_morseLink_iff
    {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)}
    (hS : S ⊆ morseDifference X XMinus)
    (hdown : ∀ ⦃σ τ : Finset ι⦄, σ ∈ S → τ ∈ morseDifference X XMinus → τ ⊆ σ → τ ∈ S)
    {σ : Finset ι} : (σ ∈ closureSubcomplex X S ∧ σ ∉ morseLink X XMinus S) ↔ σ ∈ S := by
  have hp := faces_closureSubcomplex_eq_union_morseLink hS hdown
  have hd := disjoint_morseLink_of_subset_morseDifference hS
  exact ⟨fun ⟨h₁, h₂⟩ ↦ (show σ ∈ S ∪ (morseLink X XMinus S).faces from hp ▸ h₁).elim id
      fun h ↦ (h₂ h).elim,
    fun h ↦ ⟨mem_closureSubcomplex_of_mem h (hS h).1, Set.disjoint_left.mp hd h⟩⟩

/-- **Partition lemma for Morse components**:
`(closureSubcomplex X S_c).faces = S_c ∪ (morseLink X XMinus S_c).faces`. -/
theorem faces_closureSubcomplex_morseComponent (X XMinus : PreAbstractSimplicialComplex ι)
    (c : MorseComponent X XMinus) :
    (closureSubcomplex X (morseComponent X XMinus c)).faces =
      morseComponent X XMinus c ∪ (morseLink X XMinus (morseComponent X XMinus c)).faces :=
  faces_closureSubcomplex_eq_union_morseLink (morseComponent_subset_morseDifference X XMinus c)
    fun _ _ hσ hτ hτσ ↦ mem_morseComponent_of_subset hσ hτ hτσ

/-- A Morse component `S_c` is disjoint from `(morseLink X XMinus S_c).faces`. -/
theorem disjoint_morseComponent_morseLink (X XMinus : PreAbstractSimplicialComplex ι)
    (c : MorseComponent X XMinus) :
    Disjoint (morseComponent X XMinus c)
      (morseLink X XMinus (morseComponent X XMinus c)).faces :=
  disjoint_morseLink_of_subset_morseDifference (morseComponent_subset_morseDifference X XMinus c)

/-- The link faces of a Morse component `S_c` equal `(closureSubcomplex X S_c).faces \ S_c`. -/
theorem faces_morseLink_morseComponent (X XMinus : PreAbstractSimplicialComplex ι)
    (c : MorseComponent X XMinus) :
    (morseLink X XMinus (morseComponent X XMinus c)).faces =
      (closureSubcomplex X (morseComponent X XMinus c)).faces \ morseComponent X XMinus c := by
  have hp := faces_closureSubcomplex_morseComponent X XMinus c
  have hd := disjoint_morseComponent_morseLink X XMinus c
  ext τ; simp only [Set.mem_sdiff]
  exact ⟨fun hτ ↦ ⟨morseLink_le_closureSubcomplex X XMinus _ hτ, Set.disjoint_right.mp hd hτ⟩,
    fun ⟨h₁, h₂⟩ ↦ (show τ ∈ morseComponent X XMinus c ∪ (morseLink X XMinus
      (morseComponent X XMinus c)).faces from hp ▸ h₁).elim (fun h ↦ (h₂ h).elim) id⟩

/-- Relative face characterization for a Morse component `S_c`. -/
theorem mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff
    {X XMinus : PreAbstractSimplicialComplex ι} {c : MorseComponent X XMinus} {σ : Finset ι} :
    (σ ∈ closureSubcomplex X (morseComponent X XMinus c) ∧
        σ ∉ morseLink X XMinus (morseComponent X XMinus c)) ↔ σ ∈ morseComponent X XMinus c :=
  mem_closureSubcomplex_and_notMem_morseLink_iff (morseComponent_subset_morseDifference X XMinus c)
    fun _ _ hσ hτ hτσ ↦ mem_morseComponent_of_subset hσ hτ hτσ

/-- **Pairwise separation**: for distinct Morse components `c₁ ≠ c₂`,
`closureSubcomplex X S_{c₁} ⊓ closureSubcomplex X S_{c₂} ≤ XMinus`. -/
theorem closureSubcomplex_inf_le_of_ne {X XMinus : PreAbstractSimplicialComplex ι}
    {c₁ c₂ : MorseComponent X XMinus} (h : c₁ ≠ c₂) :
    closureSubcomplex X (morseComponent X XMinus c₁) ⊓
      closureSubcomplex X (morseComponent X XMinus c₂) ≤ XMinus := by
  intro τ ⟨hτ₁, hτ₂⟩; by_contra hτM
  exact Set.disjoint_left.mp (morseComponent_disjoint_of_ne h)
    (mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff.mp ⟨hτ₁, fun hL ↦ hτM hL.2⟩)
    (mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff.mp ⟨hτ₂, fun hL ↦ hτM hL.2⟩)

/-- For distinct `c₁ ≠ c₂`, `closureSubcomplex X S_{c₁} ⊓ closureSubcomplex X S_{c₂}` equals
`morseLink X XMinus S_{c₁} ⊓ morseLink X XMinus S_{c₂}`. -/
theorem closureSubcomplex_inf_eq_morseLink_inf_of_ne {X XMinus : PreAbstractSimplicialComplex ι}
    {c₁ c₂ : MorseComponent X XMinus} (h : c₁ ≠ c₂) :
    closureSubcomplex X (morseComponent X XMinus c₁) ⊓
        closureSubcomplex X (morseComponent X XMinus c₂) =
      morseLink X XMinus (morseComponent X XMinus c₁) ⊓
        morseLink X XMinus (morseComponent X XMinus c₂) :=
  le_antisymm (fun _ hτ ↦ let hM := closureSubcomplex_inf_le_of_ne h hτ; ⟨⟨hτ.1, hM⟩, ⟨hτ.2, hM⟩⟩)
    (inf_le_inf (morseLink_le_closureSubcomplex X XMinus _) (morseLink_le_closureSubcomplex _ _ _))

/-- Relative face characterization for `morseDifference X XMinus`. -/
theorem mem_closureSubcomplex_and_notMem_morseLink_morseDifference_iff
    {X XMinus : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    (σ ∈ closureSubcomplex X (morseDifference X XMinus) ∧
        σ ∉ morseLink X XMinus (morseDifference X XMinus)) ↔ σ ∈ X ∧ σ ∉ XMinus :=
  mem_closureSubcomplex_and_notMem_morseLink_iff Set.Subset.rfl fun _ _ _ hτ _ ↦ hτ

end PartitionAndSeparation

section ConleyIndex

variable {ι : Type u} [LinearOrder ι]

/-- The Conley chain complex of `S` relative to `(X, XMinus)`. -/
def conleyChainComplex (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  relOrderedChainComplex R (closureSubcomplex X S) (morseLink X XMinus S)

/-- Explicit unfolding of `conleyChainComplex`. -/
theorem conleyChainComplex_def (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) :
    conleyChainComplex R X XMinus S =
      relOrderedChainComplex R (closureSubcomplex X S) (morseLink X XMinus S) := by rfl

/-- Degree-`k` object of `conleyChainComplex R X XMinus S`. -/
@[simp, grind =]
theorem conleyChainComplex_X (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) (k : ℕ) :
    (conleyChainComplex R X XMinus S).X k =
      ModuleCat.of R (RelOrderedChain (closureSubcomplex X S) (morseLink X XMinus S) R k) :=
  relOrderedChainComplex_X R (closureSubcomplex X S) (morseLink X XMinus S) k

/-- Differential `(k + 1) → k` of `conleyChainComplex R X XMinus S`. -/
@[simp]
theorem conleyChainComplex_d (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) (k : ℕ) :
    (conleyChainComplex R X XMinus S).d (k + 1) k =
      eqToHom (conleyChainComplex_X R X XMinus S (k + 1)) ≫
        ModuleCat.ofHom (relBoundary R (closureSubcomplex X S) (morseLink X XMinus S) k) ≫
          eqToHom (conleyChainComplex_X R X XMinus S k).symm :=
  relOrderedChainComplex_d R (closureSubcomplex X S) (morseLink X XMinus S) k

/-- The degree-`k` homological Conley index `Con_k(S)` of `S` relative to `(X, XMinus)`. -/
abbrev conleyIndex (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) (k : ℕ) : ModuleCat.{max u v} R :=
  (conleyChainComplex R X XMinus S).homology k

/-- Explicit unfolding of `conleyIndex`. -/
theorem conleyIndex_def (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) (k : ℕ) :
    conleyIndex R X XMinus S k = (conleyChainComplex R X XMinus S).homology k := by rfl

/-- If `RelSimplex L J k` is empty, `(relOrderedChainComplex R L J).homology k` vanishes. -/
theorem subsingleton_relHomology_of_isEmpty (R : Type v) [Ring R]
    {L J : PreAbstractSimplicialComplex ι} {k : ℕ} (h : IsEmpty (RelSimplex L J k)) :
    Subsingleton ((relOrderedChainComplex R L J).homology k) := by
  let S := (relOrderedChainComplex R L J).sc k
  have : Subsingleton S.X₂ := by
    change Subsingleton ((relOrderedChainComplex R L J).X k)
    rw [relOrderedChainComplex_X]; exact inferInstanceAs (Subsingleton (RelOrderedChain L J R k))
  have : Subsingleton S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles))
  exact S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton

/-- If `L.faces.Finite`, `(relOrderedChainComplex 𝔽 L J).homology k` is finite-dimensional. -/
theorem finiteDimensional_relHomology_of_finite (𝔽 : Type v) [DivisionRing 𝔽]
    {L J : PreAbstractSimplicialComplex ι} (hL : L.faces.Finite) (k : ℕ) :
    FiniteDimensional 𝔽 ((relOrderedChainComplex 𝔽 L J).homology k) := by
  have : FiniteDimensional 𝔽 ((relOrderedChainComplex 𝔽 L J).X k) := by
    rw [relOrderedChainComplex_X]; exact finiteDimensional_relOrderedChain 𝔽 hL k
  let S := (relOrderedChainComplex 𝔽 L J).sc k
  have : FiniteDimensional 𝔽 S.X₂ := ‹FiniteDimensional 𝔽 ((relOrderedChainComplex 𝔽 L J).X k)›
  have : FiniteDimensional 𝔽 S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (FiniteDimensional 𝔽
      (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles))
  exact FiniteDimensional.of_injective S.moduleCatHomologyIso.toLinearEquiv.toLinearMap
    S.moduleCatHomologyIso.toLinearEquiv.injective

/-- Whenever `X.faces.Finite`, `conleyIndex 𝔽 X XMinus S k` is finite-dimensional. -/
theorem finiteDimensional_conleyIndex (𝔽 : Type v) [DivisionRing 𝔽]
    {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (XMinus : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) (k : ℕ) :
    FiniteDimensional 𝔽 (conleyIndex 𝔽 X XMinus S k) :=
  finiteDimensional_relHomology_of_finite 𝔽 (finite_faces_closureSubcomplex hX S) k

/-- If `(closureSubcomplex X S).dimension ≤ n`, `conleyIndex R X XMinus S k` is zero for `n < k`. -/
theorem subsingleton_conleyIndex_of_dimension_lt (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) {n k : ℕ}
    (hdim : (closureSubcomplex X S).dimension ≤ (n : WithBot ℕ∞)) (hk : n < k) :
    Subsingleton (conleyIndex R X XMinus S k) := subsingleton_relHomology_of_dimension_lt R hdim hk

/-- If every face in `S ∩ X.faces` lies in `XMinus`, `conleyIndex R X XMinus S k` vanishes. -/
theorem subsingleton_conleyIndex_of_subset_right (R : Type v) [Ring R]
    {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)}
    (hS : S ∩ X.faces ⊆ XMinus.faces) (k : ℕ) :
    Subsingleton (conleyIndex R X XMinus S k) := by
  refine subsingleton_relHomology_of_le R (fun _ hτ ↦ ?_) k
  rcases hτ with ⟨hτne, σ, hσS, hσX, hτσ⟩
  exact ⟨⟨hτne, σ, hσS, hσX, hτσ⟩, (XMinus.isRelLowerSet_faces (hS ⟨hσS, hσX⟩)).2 hτσ hτne⟩

/-- The Conley index of `∅` vanishes in every degree. -/
theorem subsingleton_conleyIndex_empty (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    Subsingleton (conleyIndex R X XMinus ∅ k) :=
  subsingleton_conleyIndex_of_subset_right R (by simp) k

/-- A subset `S` is homologically *regular* if `Con_k(S) = 0` for all `k : ℕ`. -/
@[expose] def IsRegularMorseSet (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) : Prop := ∀ k : ℕ, Subsingleton (conleyIndex R X XMinus S k)

/-- Explicit unfolding of `IsRegularMorseSet`. -/
theorem isRegularMorseSet_def (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) :
    IsRegularMorseSet R X XMinus S ↔ ∀ k : ℕ, Subsingleton (conleyIndex R X XMinus S k) := Iff.rfl

/-- Characterization of `IsRegularMorseSet`. -/
@[simp, grind =]
theorem isRegularMorseSet_iff {R : Type v} [Ring R] {X XMinus : PreAbstractSimplicialComplex ι}
    {S : Set (Finset ι)} :
    IsRegularMorseSet R X XMinus S ↔ ∀ k : ℕ, Subsingleton (conleyIndex R X XMinus S k) := Iff.rfl

/-- Categorical zero-object characterization of `IsRegularMorseSet`. -/
theorem isRegularMorseSet_iff_isZero {R : Type v} [Ring R]
    {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)} :
    IsRegularMorseSet R X XMinus S ↔ ∀ k : ℕ, IsZero (conleyIndex R X XMinus S k) := by
  simp only [isRegularMorseSet_iff, ModuleCat.isZero_iff_subsingleton]

/-- A subset `S` is homologically *critical* if it is not regular. -/
@[expose] def IsCriticalMorseSet (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) : Prop := ¬ IsRegularMorseSet R X XMinus S

/-- Explicit unfolding of `IsCriticalMorseSet`. -/
theorem isCriticalMorseSet_def (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (S : Set (Finset ι)) :
    IsCriticalMorseSet R X XMinus S ↔ ¬ IsRegularMorseSet R X XMinus S := Iff.rfl

/-- Characterization of `IsCriticalMorseSet`. -/
@[simp, grind =]
theorem isCriticalMorseSet_iff {R : Type v} [Ring R] {X XMinus : PreAbstractSimplicialComplex ι}
    {S : Set (Finset ι)} :
    IsCriticalMorseSet R X XMinus S ↔ ¬ IsRegularMorseSet R X XMinus S := Iff.rfl

/-- Existential nontriviality characterization of `IsCriticalMorseSet`. -/
theorem isCriticalMorseSet_iff_exists_nontrivial {R : Type v} [Ring R]
    {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)} :
    IsCriticalMorseSet R X XMinus S ↔ ∃ k : ℕ, Nontrivial (conleyIndex R X XMinus S k) := by
  simp only [isCriticalMorseSet_iff, isRegularMorseSet_iff, not_forall,
    not_subsingleton_iff_nontrivial]

/-- A subset `S` is a homological Morse `n`-saddle over `𝔽` if `Con_n(S) ≅ 𝔽` and
`Con_k(S) = 0` for `k ≠ n`. -/
@[expose] def IsMorseSaddle (𝔽 : Type v) [DivisionRing 𝔽]
    (X XMinus : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) (n : ℕ) : Prop :=
  Nonempty (conleyIndex 𝔽 X XMinus S n ≅ ModuleCat.of 𝔽 (ULift.{u} 𝔽)) ∧
    ∀ k : ℕ, k ≠ n → Subsingleton (conleyIndex 𝔽 X XMinus S k)

/-- Explicit unfolding of `IsMorseSaddle`. -/
theorem isMorseSaddle_def (𝔽 : Type v) [DivisionRing 𝔽]
    (X XMinus : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) (n : ℕ) :
    IsMorseSaddle 𝔽 X XMinus S n ↔
      Nonempty (conleyIndex 𝔽 X XMinus S n ≅ ModuleCat.of 𝔽 (ULift.{u} 𝔽)) ∧
        ∀ k : ℕ, k ≠ n → Subsingleton (conleyIndex 𝔽 X XMinus S k) := Iff.rfl

/-- Characterization of `IsMorseSaddle`. -/
@[simp, grind =]
theorem isMorseSaddle_iff {𝔽 : Type v} [DivisionRing 𝔽]
    {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)} {n : ℕ} :
    IsMorseSaddle 𝔽 X XMinus S n ↔
      Nonempty (conleyIndex 𝔽 X XMinus S n ≅ ModuleCat.of 𝔽 (ULift.{u} 𝔽)) ∧
        ∀ k : ℕ, k ≠ n → Subsingleton (conleyIndex 𝔽 X XMinus S k) := Iff.rfl

/-- `LinearEquiv` characterization of `IsMorseSaddle` across arbitrary universes. -/
theorem isMorseSaddle_iff_linearEquiv {𝔽 : Type v} [DivisionRing 𝔽]
    {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)} {n : ℕ} :
    IsMorseSaddle 𝔽 X XMinus S n ↔
      Nonempty ((conleyIndex 𝔽 X XMinus S n : Type (max u v)) ≃ₗ[𝔽] 𝔽) ∧
        ∀ k : ℕ, k ≠ n → Subsingleton (conleyIndex 𝔽 X XMinus S k) :=
  and_congr ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv.trans ULift.moduleEquiv⟩,
    fun ⟨e⟩ ↦ ⟨(e.trans ULift.moduleEquiv.symm).toModuleIso⟩⟩ Iff.rfl

/-- Over `κ : Type`, `IsMorseSaddle` is characterized by `conleyIndex 𝔽 X XMinus S n ≅ 𝔽`. -/
theorem isMorseSaddle_iff_iso {κ : Type} [LinearOrder κ] {𝔽 : Type v} [DivisionRing 𝔽]
    {X XMinus : PreAbstractSimplicialComplex κ} {S : Set (Finset κ)} {n : ℕ} :
    IsMorseSaddle 𝔽 X XMinus S n ↔
      Nonempty (conleyIndex 𝔽 X XMinus S n ≅ ModuleCat.of 𝔽 𝔽) ∧
        ∀ k : ℕ, k ≠ n → Subsingleton (conleyIndex 𝔽 X XMinus S k) := by
  rw [isMorseSaddle_iff_linearEquiv]
  exact and_congr ⟨fun ⟨e⟩ ↦ ⟨e.toModuleIso⟩, fun ⟨e⟩ ↦ ⟨e.toLinearEquiv⟩⟩ Iff.rfl

/-- Every Morse `n`-saddle is a critical Morse set. -/
theorem IsMorseSaddle.isCriticalMorseSet {𝔽 : Type v} [DivisionRing 𝔽]
    {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)} {n : ℕ}
    (h : IsMorseSaddle 𝔽 X XMinus S n) : IsCriticalMorseSet 𝔽 X XMinus S :=
  let ⟨e⟩ := (isMorseSaddle_iff_linearEquiv.mp h).1
  isCriticalMorseSet_iff_exists_nontrivial.mpr ⟨n, e.symm.injective.nontrivial⟩

/-- The index `n` of a Morse `n`-saddle is uniquely determined. -/
theorem IsMorseSaddle.unique_degree {𝔽 : Type v} [DivisionRing 𝔽]
    {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)} {m n : ℕ}
    (hm : IsMorseSaddle 𝔽 X XMinus S m) (hn : IsMorseSaddle 𝔽 X XMinus S n) : m = n := by
  by_contra hne; obtain ⟨e⟩ := (isMorseSaddle_iff_linearEquiv.mp hm).1
  have : Subsingleton (conleyIndex 𝔽 X XMinus S m) := hn.2 m hne
  exact not_subsingleton 𝔽 e.symm.injective.subsingleton

/-- `Module.finrank` profile of a Morse `n`-saddle. -/
theorem IsMorseSaddle.finrank_eq {𝔽 : Type v} [DivisionRing 𝔽]
    {X XMinus : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)} {n : ℕ}
    (h : IsMorseSaddle 𝔽 X XMinus S n) (k : ℕ) :
    Module.finrank 𝔽 (conleyIndex 𝔽 X XMinus S k) = if k = n then 1 else 0 := by
  split_ifs with hk
  · subst hk; obtain ⟨e⟩ := (isMorseSaddle_iff_linearEquiv.mp h).1
    rw [e.finrank_eq, Module.finrank_self]
  · have : Subsingleton (conleyIndex 𝔽 X XMinus S k) := h.2 k hk
    exact Module.finrank_zero_of_subsingleton

end ConleyIndex

section Excision

variable {ι : Type u} [LinearOrder ι]

/-- Inclusion chain map from `conleyChainComplex R X XMinus (morseDifference X XMinus)` to
`relOrderedChainComplex R X XMinus`. -/
def morseExcisionChainMap (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) :
    conleyChainComplex R X XMinus (morseDifference X XMinus) ⟶ relOrderedChainComplex R X XMinus :=
  relOrderedChainComplexMap
    (L := closureSubcomplex X (morseDifference X XMinus))
    (J := morseLink X XMinus (morseDifference X XMinus)) (L' := X) (J' := XMinus) R _root_.id
    (fun _ h ↦ by rw [Finset.image_id]; exact closureSubcomplex_le_self X _ h)
    (fun _ h ↦ by rw [Finset.image_id]; exact morseLink_le_right X XMinus _ h)
/-- Degree-`k` component of `morseExcisionChainMap`. -/
@[simp]
theorem morseExcisionChainMap_f (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    (morseExcisionChainMap R X XMinus).f k =
      eqToHom (conleyChainComplex_X R X XMinus (morseDifference X XMinus) k) ≫
        ModuleCat.ofHom (relChainMap R (closureSubcomplex X (morseDifference X XMinus))
          (morseLink X XMinus (morseDifference X XMinus)) X XMinus _root_.id k) ≫
          eqToHom (relOrderedChainComplex_X R X XMinus k).symm :=
  relOrderedChainComplexMap_f R _root_.id _ _ k
/-- Characterization of `morseExcisionChainMap` via its degree-`k` components. -/
theorem morseExcisionChainMap_eq (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    (morseExcisionChainMap R X XMinus).f k =
      eqToHom (conleyChainComplex_X R X XMinus (morseDifference X XMinus) k) ≫
        ModuleCat.ofHom (relChainMap R (closureSubcomplex X (morseDifference X XMinus))
          (morseLink X XMinus (morseDifference X XMinus)) X XMinus _root_.id k) ≫
          eqToHom (relOrderedChainComplex_X R X XMinus k).symm :=
  morseExcisionChainMap_f R X XMinus k
/-- Canonical bijection of relative `k`-simplices between
`(closureSubcomplex X (morseDifference X XMinus), morseLink X XMinus (morseDifference X XMinus))`
and `(X, XMinus)`. -/
@[expose] def excisionRelSimplexEquiv (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    RelSimplex (closureSubcomplex X (morseDifference X XMinus))
        (morseLink X XMinus (morseDifference X XMinus)) k ≃ RelSimplex X XMinus k where
  toFun σ :=
    ⟨σ.1, (mem_closureSubcomplex_and_notMem_morseLink_morseDifference_iff
      (X := X) (XMinus := XMinus)).mp σ.2.1, (σ.2.2 : σ.1.card = k + 1)⟩
  invFun σ :=
    ⟨σ.1, (mem_closureSubcomplex_and_notMem_morseLink_morseDifference_iff
      (X := X) (XMinus := XMinus)).mpr σ.2.1, (σ.2.2 : σ.1.card = k + 1)⟩
  left_inv _ := rfl
  right_inv _ := rfl
omit [LinearOrder ι] in
/-- Underlying finset of `excisionRelSimplexEquiv X XMinus k σ`. -/
@[simp]
theorem excisionRelSimplexEquiv_apply (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ)
    (σ : RelSimplex (closureSubcomplex X (morseDifference X XMinus))
      (morseLink X XMinus (morseDifference X XMinus)) k) :
    (excisionRelSimplexEquiv X XMinus k σ).1 = σ.1 := by
  rfl
omit [LinearOrder ι] in
/-- Underlying finset of `(excisionRelSimplexEquiv X XMinus k).symm σ`. -/
@[simp]
theorem excisionRelSimplexEquiv_symm_apply (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ)
    (σ : RelSimplex X XMinus k) :
    ((excisionRelSimplexEquiv X XMinus k).symm σ).1 = σ.1 := by
  rfl
private def excisionChainLinearEquiv (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    RelOrderedChain (closureSubcomplex X (morseDifference X XMinus))
        (morseLink X XMinus (morseDifference X XMinus)) R k ≃ₗ[R]
      RelOrderedChain X XMinus R k := Finsupp.domLCongr (excisionRelSimplexEquiv X XMinus k)
private lemma relChainMap_excision_eq_domLCongr (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    relChainMap R (closureSubcomplex X (morseDifference X XMinus))
        (morseLink X XMinus (morseDifference X XMinus)) X XMinus _root_.id k =
      (excisionChainLinearEquiv R X XMinus k).toLinearMap := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, relChainMap_single, one_smul, Function.id_comp,
    LinearEquiv.coe_coe, excisionChainLinearEquiv, Finsupp.domLCongr_single]
  have hve : σ.vertexEmbedding = (excisionRelSimplexEquiv X XMinus k σ).vertexEmbedding := by
    rw [RelSimplex.vertexEmbedding_def, RelSimplex.vertexEmbedding_def]; rfl
  rw [hve, tupleRelChain_vertexEmbedding]
/-- `morseExcisionChainMap R X XMinus` is an isomorphism in `ChainComplex (ModuleCat R) ℕ`. -/
instance isIso_morseExcisionChainMap (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) : IsIso (morseExcisionChainMap R X XMinus) := by
  let _ : ∀ k : ℕ, IsIso ((morseExcisionChainMap R X XMinus).f k) := fun k ↦ by
    rw [morseExcisionChainMap_f, relChainMap_excision_eq_domLCongr]
    let e := excisionChainLinearEquiv R X XMinus k
    let _ : IsIso (ModuleCat.ofHom e.toLinearMap) := ⟨⟨ModuleCat.ofHom e.symm.toLinearMap,
      ModuleCat.hom_ext e.symm_comp, ModuleCat.hom_ext e.comp_symm⟩⟩
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components (morseExcisionChainMap R X XMinus)
/-- **Excision chain-complex isomorphism**:
`conleyChainComplex R X XMinus (morseDifference X XMinus) ≅ relOrderedChainComplex R X XMinus`. -/
def conleyExcisionChainComplexIso (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) :
    conleyChainComplex R X XMinus (morseDifference X XMinus) ≅ relOrderedChainComplex R X XMinus :=
  asIso (morseExcisionChainMap R X XMinus)
/-- The `.hom` morphism of `conleyExcisionChainComplexIso` is `morseExcisionChainMap`. -/
@[simp]
theorem conleyExcisionChainComplexIso_hom (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) :
    (conleyExcisionChainComplexIso R X XMinus).hom = morseExcisionChainMap R X XMinus := by rfl
/-- Characterization of `conleyExcisionChainComplexIso` via its `.hom` morphism. -/
theorem conleyExcisionChainComplexIso_eq (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) :
    (conleyExcisionChainComplexIso R X XMinus).hom = morseExcisionChainMap R X XMinus := by
  rfl
/-- **Excision homology isomorphism**: `conleyIndex R X XMinus (morseDifference X XMinus) k` is
isomorphic to `(relOrderedChainComplex R X XMinus).homology k`. -/
def conleyExcisionHomologyIso (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    conleyIndex R X XMinus (morseDifference X XMinus) k ≅
      (relOrderedChainComplex R X XMinus).homology k :=
  HomologicalComplex.homologyMapIso (conleyExcisionChainComplexIso R X XMinus) k
/-- Definitional unfolding of `conleyExcisionHomologyIso`. -/
theorem conleyExcisionHomologyIso_def (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    conleyExcisionHomologyIso R X XMinus k =
      HomologicalComplex.homologyMapIso (conleyExcisionChainComplexIso R X XMinus) k := by
  rfl
/-- The `.hom` morphism of `conleyExcisionHomologyIso` is the inclusion-induced homology map of
`morseExcisionChainMap`. -/
@[simp]
theorem conleyExcisionHomologyIso_hom (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    (conleyExcisionHomologyIso R X XMinus k).hom =
      HomologicalComplex.homologyMap (morseExcisionChainMap R X XMinus) k := by
  rfl
/-- The inclusion-induced excision map on homology is an isomorphism in every degree `k`. -/
instance isIso_homologyMap_morseExcisionChainMap (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (morseExcisionChainMap R X XMinus) k) := by
  rw [← conleyExcisionHomologyIso_hom]
  infer_instance
end Excision
section DirectSumDecomposition
variable {ι : Type u} [LinearOrder ι]
/-- Inclusion chain map from the Conley complex of component `c` to `(X, XMinus)`. -/
def conleyInclusionChainMap (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) :
    conleyChainComplex R X XMinus (morseComponent X XMinus c) ⟶ relOrderedChainComplex R X XMinus :=
  relOrderedChainComplexMap
    (L := closureSubcomplex X (morseComponent X XMinus c))
    (J := morseLink X XMinus (morseComponent X XMinus c)) (L' := X) (J' := XMinus) R _root_.id
    (fun _ h ↦ by rw [Finset.image_id]; exact closureSubcomplex_le_self X _ h)
    (fun _ h ↦ by rw [Finset.image_id]; exact morseLink_le_right X XMinus _ h)
/-- Degree-`k` component of `conleyInclusionChainMap`. -/
@[simp]
theorem conleyInclusionChainMap_f (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) (k : ℕ) :
    (conleyInclusionChainMap R X XMinus c).f k =
      eqToHom (conleyChainComplex_X R X XMinus (morseComponent X XMinus c) k) ≫
        ModuleCat.ofHom (relChainMap R (closureSubcomplex X (morseComponent X XMinus c))
          (morseLink X XMinus (morseComponent X XMinus c)) X XMinus _root_.id k) ≫
          eqToHom (relOrderedChainComplex_X R X XMinus k).symm :=
  relOrderedChainComplexMap_f R _root_.id _ _ k
/-- Characterization of `conleyInclusionChainMap` via its degree-`k` components. -/
theorem conleyInclusionChainMap_eq (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) (k : ℕ) :
    (conleyInclusionChainMap R X XMinus c).f k =
      eqToHom (conleyChainComplex_X R X XMinus (morseComponent X XMinus c) k) ≫
        ModuleCat.ofHom (relChainMap R (closureSubcomplex X (morseComponent X XMinus c))
          (morseLink X XMinus (morseComponent X XMinus c)) X XMinus _root_.id k) ≫
          eqToHom (relOrderedChainComplex_X R X XMinus k).symm :=
  conleyInclusionChainMap_f R X XMinus c k
private lemma conleyInclusionChainMap_single (R : Type v) [Ring R]
    {X XMinus : PreAbstractSimplicialComplex ι} (c : MorseComponent X XMinus) {k : ℕ}
    (σ : RelSimplex (closureSubcomplex X (morseComponent X XMinus c))
      (morseLink X XMinus (morseComponent X XMinus c)) k) :
    relChainMap R (closureSubcomplex X (morseComponent X XMinus c))
        (morseLink X XMinus (morseComponent X XMinus c)) X XMinus _root_.id k (single σ 1) =
      single ⟨σ.1, ⟨closureSubcomplex_le_self X _ σ.2.1.1,
        fun hM ↦ σ.2.1.2 ⟨σ.2.1.1, hM⟩⟩, σ.2.2⟩ 1 := by
  rw [relChainMap_single, one_smul]
  let σ' : RelSimplex X XMinus k :=
    ⟨σ.1, ⟨closureSubcomplex_le_self X _ σ.2.1.1, fun hM ↦ σ.2.1.2 ⟨σ.2.1.1, hM⟩⟩, σ.2.2⟩
  have heq : _root_.id ∘ ⇑σ.vertexEmbedding = ⇑σ'.vertexEmbedding := by
    rw [Function.id_comp, RelSimplex.vertexEmbedding_def, RelSimplex.vertexEmbedding_def]
  rw [heq, tupleRelChain_vertexEmbedding]
private def conleyProjChain (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι)
    (c : MorseComponent X XMinus) (k : ℕ) :
    RelOrderedChain X XMinus R k →ₗ[R]
      RelOrderedChain (closureSubcomplex X (morseComponent X XMinus c))
        (morseLink X XMinus (morseComponent X XMinus c)) R k := by
  classical
  exact linearCombination R fun σ ↦
    if h : σ.1 ∈ morseComponent X XMinus c then
      single ⟨σ.1, mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff.mpr h, σ.2.2⟩
        (1 : R)
    else 0
omit [LinearOrder ι] in
private lemma conleyProjChain_single_of_mem {R : Type v} [Ring R]
    {X XMinus : PreAbstractSimplicialComplex ι} {c : MorseComponent X XMinus} {k : ℕ}
    (σ : RelSimplex X XMinus k) (h : σ.1 ∈ morseComponent X XMinus c) :
    conleyProjChain R X XMinus c k (single σ 1) = single ⟨σ.1,
      mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff.mpr h, σ.2.2⟩ 1 := by
  classical
  rw [conleyProjChain, linearCombination_single, one_smul]; simp [h]
omit [LinearOrder ι] in
private lemma conleyProjChain_single_of_notMem {R : Type v} [Ring R]
    {X XMinus : PreAbstractSimplicialComplex ι} {c : MorseComponent X XMinus} {k : ℕ}
    (σ : RelSimplex X XMinus k) (h : σ.1 ∉ morseComponent X XMinus c) :
    conleyProjChain R X XMinus c k (single σ 1) = 0 := by
  classical
  rw [conleyProjChain, linearCombination_single, one_smul]; simp [h]
private lemma image_vertexEmbedding_comp_succAbove_eq
    {L J : PreAbstractSimplicialComplex ι} {k : ℕ} (σ : RelSimplex L J (k + 1))
    (j : Fin (k + 2)) : Finset.univ.image (σ.vertexEmbedding ∘ j.succAbove) = σ.faceSet j := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and,
    RelSimplex.faceSet_def, Finset.mem_erase]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ ⟨fun h ↦ j.succAbove_ne i (σ.vertexEmbedding.injective h),
    σ.vertexEmbedding_mem _⟩, fun ⟨hne, hx⟩ ↦ ?_⟩
  rw [← σ.image_vertexEmbedding] at hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq (fun h ↦ hne (congrArg σ.vertexEmbedding h))
  exact ⟨p, congrArg σ.vertexEmbedding hp⟩

private lemma conleyProjChain_tupleRelChain_of_mem {R : Type v} [Ring R]
    {X XMinus : PreAbstractSimplicialComplex ι} {c : MorseComponent X XMinus} {k : ℕ}
    {σ : RelSimplex X XMinus (k + 1)} (hσ : σ.1 ∈ morseComponent X XMinus c)
    (j : Fin (k + 2)) :
    conleyProjChain R X XMinus c k (tupleRelChain R X XMinus (σ.vertexEmbedding ∘ j.succAbove)) =
      tupleRelChain R (closureSubcomplex X (morseComponent X XMinus c))
        (morseLink X XMinus (morseComponent X XMinus c)) (σ.vertexEmbedding ∘ j.succAbove) := by
  let v := σ.vertexEmbedding ∘ j.succAbove
  have hinj : Function.Injective v := σ.vertexEmbedding.injective.comp j.succAbove_right_injective
  have hvX : Finset.univ.image v ∈ X :=
    (image_vertexEmbedding_comp_succAbove_eq σ j).symm ▸ σ.faceSet_mem_left j
  have hsub : Finset.univ.image v ⊆ σ.1 := fun _ hx ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ σ.vertexEmbedding_mem (j.succAbove i)
  have hvcl : Finset.univ.image v ∈ closureSubcomplex X (morseComponent X XMinus c) :=
    ⟨⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩, σ.1, hσ, σ.2.1.1, hsub⟩
  by_cases hvM : Finset.univ.image v ∈ XMinus
  · rw [tupleRelChain_eq_zero_of_image_mem X XMinus hvM, map_zero,
      tupleRelChain_eq_zero_of_image_mem _ _ (⟨hvcl, hvM⟩ :
        Finset.univ.image v ∈ morseLink X XMinus (morseComponent X XMinus c))]
  · obtain ⟨τ, π, hτeq⟩ := RelSimplex.exists_eq_vertexEmbedding_comp (L := X) (J := XMinus)
      hinj hvX hvM
    have hτv : τ.1 = Finset.univ.image v := by
      rw [← τ.image_vertexEmbedding, hτeq]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨π.symm i, by rw [Equiv.apply_symm_apply]; exact hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩⟩
    have hτc := mem_morseComponent_of_subset hσ ⟨τ.2.1.1, τ.2.1.2⟩ (hτv ▸ hsub)
    let τc : RelSimplex (closureSubcomplex X (morseComponent X XMinus c))
        (morseLink X XMinus (morseComponent X XMinus c)) k :=
      ⟨τ.1, mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff.mpr hτc, τ.2.2⟩
    have hve : ⇑τc.vertexEmbedding = ⇑τ.vertexEmbedding := by
      rw [RelSimplex.vertexEmbedding_def, RelSimplex.vertexEmbedding_def]
    rw [show σ.vertexEmbedding ∘ j.succAbove = v from rfl, hτeq, tupleRelChain_comp_perm,
      tupleRelChain_vertexEmbedding, Units.smul_def, map_zsmul, conleyProjChain_single_of_mem τ hτc,
      ← hve, tupleRelChain_comp_perm, tupleRelChain_vertexEmbedding, Units.smul_def]

private lemma conleyProjChain_comm_relBoundary (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) (k : ℕ) :
    relBoundary R (closureSubcomplex X (morseComponent X XMinus c))
        (morseLink X XMinus (morseComponent X XMinus c)) k ∘ₗ
        conleyProjChain R X XMinus c (k + 1) =
      conleyProjChain R X XMinus c k ∘ₗ relBoundary R X XMinus k := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply]
  by_cases hσ : σ.1 ∈ morseComponent X XMinus c
  · let σc : RelSimplex (closureSubcomplex X (morseComponent X XMinus c))
        (morseLink X XMinus (morseComponent X XMinus c)) (k + 1) :=
      ⟨σ.1, mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff.mpr hσ, σ.2.2⟩
    have hve : ⇑σc.vertexEmbedding = ⇑σ.vertexEmbedding := by
      rw [RelSimplex.vertexEmbedding_def, RelSimplex.vertexEmbedding_def]
    rw [conleyProjChain_single_of_mem σ hσ]
    change relBoundary R _ _ k (single σc 1) =
      conleyProjChain R X XMinus c k (relBoundary R _ _ k _)
    rw [relBoundary_single, one_smul, relBoundaryCell_def, relBoundary_single, one_smul,
      relBoundaryCell_def, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, conleyProjChain_tupleRelChain_of_mem hσ j, hve]
  · rw [conleyProjChain_single_of_notMem σ hσ, map_zero, relBoundary_single, one_smul,
      relBoundaryCell_def, map_sum]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [map_smul]; let v := σ.vertexEmbedding ∘ j.succAbove
    suffices h0 : conleyProjChain R X XMinus c k (tupleRelChain R X XMinus v) = 0 by
      rw [h0, smul_zero]
    have hinj : Function.Injective v := σ.vertexEmbedding.injective.comp j.succAbove_right_injective
    have hvX : Finset.univ.image v ∈ X :=
      (image_vertexEmbedding_comp_succAbove_eq σ j).symm ▸ σ.faceSet_mem_left j
    by_cases hvM : Finset.univ.image v ∈ XMinus
    · rw [tupleRelChain_eq_zero_of_image_mem X XMinus hvM, map_zero]
    · obtain ⟨τ, π, hτeq⟩ := RelSimplex.exists_eq_vertexEmbedding_comp (L := X) (J := XMinus)
        hinj hvX hvM
      have hτnot : τ.1 ∉ morseComponent X XMinus c := fun hτc ↦ hσ <|
        mem_morseComponent_of_superset hτc σ.2.1 fun _ hx ↦ by
          rw [← τ.image_vertexEmbedding] at hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          have he : τ.vertexEmbedding i = v (π.symm i) := by
            simpa using (congrArg (fun f ↦ f (π.symm i)) hτeq).symm
          exact he ▸ σ.vertexEmbedding_mem _
      rw [hτeq, tupleRelChain_comp_perm, tupleRelChain_vertexEmbedding, Units.smul_def,
        map_zsmul, conleyProjChain_single_of_notMem τ hτnot, smul_zero]

/-- Projection chain map from `relOrderedChainComplex R X XMinus` onto the Conley complex of
component `c`. -/
def conleyProjChainMap (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) :
    relOrderedChainComplex R X XMinus ⟶
      conleyChainComplex R X XMinus (morseComponent X XMinus c) where
  f k := eqToHom (relOrderedChainComplex_X R X XMinus k) ≫
    ModuleCat.ofHom (conleyProjChain R X XMinus c k) ≫
      eqToHom (conleyChainComplex_X R X XMinus (morseComponent X XMinus c) k).symm
  comm' i j h := by
    subst i; rw [relOrderedChainComplex_d, conleyChainComplex_d]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1; simp only [← Category.assoc]; congr 1
    exact ModuleCat.hom_ext (conleyProjChain_comm_relBoundary R X XMinus c j)

private lemma conleyProjChainMap_f_eq (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) (k : ℕ) :
    (conleyProjChainMap R X XMinus c).f k =
      eqToHom (relOrderedChainComplex_X R X XMinus k) ≫
        ModuleCat.ofHom (conleyProjChain R X XMinus c k) ≫
          eqToHom (conleyChainComplex_X R X XMinus (morseComponent X XMinus c) k).symm := by rfl
/-- Bicone exhibiting `relOrderedChainComplex R X XMinus` as the direct sum of the Conley
chain complexes across all Morse components. -/
def conleyChainComplexBicone (R : Type v) [Ring R] (X XMinus : PreAbstractSimplicialComplex ι) :
    Bicone (fun c : MorseComponent X XMinus ↦
      conleyChainComplex R X XMinus (morseComponent X XMinus c)) where
  pt := relOrderedChainComplex R X XMinus
  π c := conleyProjChainMap R X XMinus c
  ι c := conleyInclusionChainMap R X XMinus c
  ι_π c₁ c₂ := by
    classical
    ext k : 1
    rw [HomologicalComplex.comp_f, conleyInclusionChainMap_f, conleyProjChainMap_f_eq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp]
    split_ifs with hcc
    · subst hcc
      have hid : conleyProjChain R X XMinus c₁ k ∘ₗ relChainMap R
          (closureSubcomplex X (morseComponent X XMinus c₁))
          (morseLink X XMinus (morseComponent X XMinus c₁)) X XMinus _root_.id k =
          LinearMap.id := lhom_ext' fun σ ↦ LinearMap.ext_ring <| by
        simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply]
        rw [conleyInclusionChainMap_single, conleyProjChain_single_of_mem _
          (mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff.mp σ.2.1)]
      rw [hid, ModuleCat.ofHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl,
        HomologicalComplex.eqToHom_f, eqToHom_refl]
    · have hzero : conleyProjChain R X XMinus c₂ k ∘ₗ relChainMap R
          (closureSubcomplex X (morseComponent X XMinus c₁))
          (morseLink X XMinus (morseComponent X XMinus c₁)) X XMinus _root_.id k = 0 :=
        lhom_ext' fun σ ↦ LinearMap.ext_ring <| by
          simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply]
          rw [conleyInclusionChainMap_single]
          exact conleyProjChain_single_of_notMem _ (Set.disjoint_left.mp
            (morseComponent_disjoint_of_ne hcc)
            (mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff.mp σ.2.1))
      rw [hzero, ModuleCat.ofHom_zero, Limits.zero_comp, Limits.comp_zero,
        HomologicalComplex.zero_f]
/-- Composition `conleyInclusionChainMap c ≫ conleyProjChainMap c` is the identity. -/
@[simp]
theorem conleyInclusionChainMap_comp_conleyProjChainMap_self (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) :
    conleyInclusionChainMap R X XMinus c ≫ conleyProjChainMap R X XMinus c =
      𝟙 (conleyChainComplex R X XMinus (morseComponent X XMinus c)) := by
  simpa [conleyChainComplexBicone] using (conleyChainComplexBicone R X XMinus).ι_π c c
/-- Left-inverse splitting characterization of `conleyProjChainMap`. -/
theorem conleyProjChainMap_eq (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) :
    conleyInclusionChainMap R X XMinus c ≫ conleyProjChainMap R X XMinus c =
      𝟙 (conleyChainComplex R X XMinus (morseComponent X XMinus c)) :=
  conleyInclusionChainMap_comp_conleyProjChainMap_self R X XMinus c
/-- Off-diagonal orthogonality: `conleyInclusionChainMap c₁ ≫ conleyProjChainMap c₂ = 0` for
`c₁ ≠ c₂`. -/
theorem conleyInclusionChainMap_comp_conleyProjChainMap_of_ne (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) {c₁ c₂ : MorseComponent X XMinus}
    (hne : c₁ ≠ c₂) :
    conleyInclusionChainMap R X XMinus c₁ ≫ conleyProjChainMap R X XMinus c₂ = 0 := by
  simpa [conleyChainComplexBicone, hne] using (conleyChainComplexBicone R X XMinus).ι_π c₁ c₂
/-- Degree-`k` action of `conleyProjChainMap` on a basis relative simplex belonging to component
`c`. -/
theorem conleyProjChainMap_f_single_of_mem (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) (k : ℕ)
    (σ : RelSimplex X XMinus k) (hσ : σ.1 ∈ morseComponent X XMinus c) (r : R) :
    (eqToHom (conleyChainComplex_X R X XMinus (morseComponent X XMinus c) k)).hom
        (((conleyProjChainMap R X XMinus c).f k).hom
          ((eqToHom (relOrderedChainComplex_X R X XMinus k).symm).hom
            (Finsupp.single σ r))) =
      Finsupp.single
        ⟨σ.1, mem_closureSubcomplex_and_notMem_morseLink_morseComponent_iff.mpr hσ, σ.2.2⟩ r := by
  have hf : (eqToHom (relOrderedChainComplex_X R X XMinus k).symm ≫
      (conleyProjChainMap R X XMinus c).f k ≫
        eqToHom (conleyChainComplex_X R X XMinus (morseComponent X XMinus c) k)) =
      ModuleCat.ofHom (conleyProjChain R X XMinus c k) := by
    rw [conleyProjChainMap_f_eq]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
      Category.id_comp]
  have happ := congrArg (fun m ↦ m.hom (Finsupp.single σ r)) hf
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at happ
  rw [happ, show Finsupp.single σ r = r • Finsupp.single σ (1 : R) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, conleyProjChain_single_of_mem σ hσ, Finsupp.smul_single, smul_eq_mul, mul_one]
/-- Degree-`k` action of `conleyProjChainMap` on a basis relative simplex outside component `c`. -/
theorem conleyProjChainMap_f_single_of_notMem (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) (k : ℕ)
    (σ : RelSimplex X XMinus k) (hσ : σ.1 ∉ morseComponent X XMinus c) (r : R) :
    (eqToHom (conleyChainComplex_X R X XMinus (morseComponent X XMinus c) k)).hom
        (((conleyProjChainMap R X XMinus c).f k).hom
          ((eqToHom (relOrderedChainComplex_X R X XMinus k).symm).hom
            (Finsupp.single σ r))) = 0 := by
  have hf : (eqToHom (relOrderedChainComplex_X R X XMinus k).symm ≫
      (conleyProjChainMap R X XMinus c).f k ≫
        eqToHom (conleyChainComplex_X R X XMinus (morseComponent X XMinus c) k)) =
      ModuleCat.ofHom (conleyProjChain R X XMinus c k) := by
    rw [conleyProjChainMap_f_eq]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
      Category.id_comp]
  have happ := congrArg (fun m ↦ m.hom (Finsupp.single σ r)) hf
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at happ
  rw [happ, show Finsupp.single σ r = r • Finsupp.single σ (1 : R) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, conleyProjChain_single_of_notMem σ hσ, smul_zero]
/-- Cone point of `conleyChainComplexBicone R X XMinus`. -/
theorem conleyChainComplexBicone_pt (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) :
    (conleyChainComplexBicone R X XMinus).pt = relOrderedChainComplex R X XMinus := by rfl
/-- Projection morphism of `conleyChainComplexBicone R X XMinus`. -/
theorem conleyChainComplexBicone_π (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) :
    (conleyChainComplexBicone R X XMinus).π c =
      eqToHom (conleyChainComplexBicone_pt R X XMinus) ≫ conleyProjChainMap R X XMinus c :=
  (Category.id_comp _).symm.trans (congrArg (· ≫ _) (eqToHom_refl _ rfl).symm)
/-- Inclusion morphism of `conleyChainComplexBicone R X XMinus`. -/
theorem conleyChainComplexBicone_ι (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) (c : MorseComponent X XMinus) :
    (conleyChainComplexBicone R X XMinus).ι c =
      conleyInclusionChainMap R X XMinus c ≫
        eqToHom (conleyChainComplexBicone_pt R X XMinus).symm :=
  (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eqToHom_refl _ rfl).symm)
/-- Definitional unfolding of `conleyChainComplexBicone`. -/
theorem conleyChainComplexBicone_def (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) :
    conleyChainComplexBicone R X XMinus =
      { pt := relOrderedChainComplex R X XMinus
        π := conleyProjChainMap R X XMinus
        ι := conleyInclusionChainMap R X XMinus
        ι_π := fun c₁ c₂ ↦ by
          split_ifs with h
          · subst h; simp
          · exact conleyInclusionChainMap_comp_conleyProjChainMap_of_ne R X XMinus h } := by
  rfl
/-- Total projection-inclusion identity for `conleyChainComplexBicone`. -/
theorem conleyChainComplexBicone_total (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Fintype (MorseComponent X XMinus)] :
    ∑ c : MorseComponent X XMinus, (conleyChainComplexBicone R X XMinus).π c ≫
        (conleyChainComplexBicone R X XMinus).ι c = 𝟙 (conleyChainComplexBicone R X XMinus).pt := by
  change ∑ c : MorseComponent X XMinus, conleyProjChainMap R X XMinus c ≫
      conleyInclusionChainMap R X XMinus c = 𝟙 (relOrderedChainComplex R X XMinus)
  ext k : 1; rw [HomologicalComplex.id_f]
  change (HomologicalComplex.Hom.fAddMonoidHom k) (∑ c : MorseComponent X XMinus,
      conleyProjChainMap R X XMinus c ≫ conleyInclusionChainMap R X XMinus c) =
    𝟙 ((relOrderedChainComplex R X XMinus).X k)
  rw [map_sum]
  have hcomp : ∀ c : MorseComponent X XMinus, (HomologicalComplex.Hom.fAddMonoidHom k)
      (conleyProjChainMap R X XMinus c ≫ conleyInclusionChainMap R X XMinus c) =
        eqToHom (relOrderedChainComplex_X R X XMinus k) ≫ ModuleCat.ofHom (relChainMap R
          (closureSubcomplex X (morseComponent X XMinus c))
          (morseLink X XMinus (morseComponent X XMinus c)) X XMinus _root_.id k ∘ₗ
          conleyProjChain R X XMinus c k) ≫
          eqToHom (relOrderedChainComplex_X R X XMinus k).symm := fun c ↦ by
    change (conleyProjChainMap R X XMinus c ≫ conleyInclusionChainMap R X XMinus c).f k = _
    rw [HomologicalComplex.comp_f, conleyProjChainMap_f_eq, conleyInclusionChainMap_f]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp]
  rw [Finset.sum_congr rfl fun c _ ↦ hcomp c]
  simp_rw [← Preadditive.comp_sum, ← Preadditive.sum_comp]
  have hsum : (∑ c : MorseComponent X XMinus, ModuleCat.ofHom (relChainMap R
      (closureSubcomplex X (morseComponent X XMinus c))
      (morseLink X XMinus (morseComponent X XMinus c)) X XMinus _root_.id k ∘ₗ
      conleyProjChain R X XMinus c k)) =
      𝟙 (ModuleCat.of R (RelOrderedChain X XMinus R k)) := by
    ext1; simp only [ModuleCat.hom_sum, ModuleCat.hom_ofHom, ModuleCat.hom_id]
    refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply]
    let c₀ := morseComponentOf X XMinus σ.2.1
    rw [Finset.sum_eq_single c₀ (fun c _ hne ↦ by
        rw [conleyProjChain_single_of_notMem σ (Set.disjoint_left.mp
          (morseComponent_disjoint_of_ne hne.symm) (mem_morseComponent_self σ.2.1)), map_zero])
      (fun h ↦ (h (Finset.mem_univ c₀)).elim),
      conleyProjChain_single_of_mem σ (mem_morseComponent_self σ.2.1),
      conleyInclusionChainMap_single]
  rw [hsum, Category.id_comp, eqToHom_trans, eqToHom_refl]
/-- `conleyChainComplexBicone R X XMinus` is a bilimit when `MorseComponent X XMinus` is
finite. -/
@[expose] def conleyChainComplexBiconeIsBilimit (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] :
    (conleyChainComplexBicone R X XMinus).IsBilimit :=
  let _ : Fintype (MorseComponent X XMinus) := Fintype.ofFinite _
  isBilimitOfTotal _ (conleyChainComplexBicone_total R X XMinus)
/-- Definitional unfolding of `conleyChainComplexBiconeIsBilimit`. -/
theorem conleyChainComplexBiconeIsBilimit_def (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] :
    conleyChainComplexBiconeIsBilimit R X XMinus =
      let _ : Fintype (MorseComponent X XMinus) := Fintype.ofFinite _
      isBilimitOfTotal _ (conleyChainComplexBicone_total R X XMinus) := by rfl
/-- Finite biproduct existence for the family of Conley chain complexes over `MorseComponent`. -/
instance hasBiproduct_conleyChainComplex (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] :
    HasBiproduct (fun c : MorseComponent X XMinus ↦
      conleyChainComplex R X XMinus (morseComponent X XMinus c)) :=
  HasBiproduct.mk
    ⟨conleyChainComplexBicone R X XMinus, conleyChainComplexBiconeIsBilimit R X XMinus⟩

/-- **Conley–Morse chain-complex direct-sum decomposition**: when `MorseComponent X XMinus` is
finite, the biproduct of the Conley chain complexes is isomorphic to `relOrderedChainComplex R X
XMinus`. -/
def conleyChainComplexDirectSumIso (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] :
    (⨁ (fun c : MorseComponent X XMinus ↦
        conleyChainComplex R X XMinus (morseComponent X XMinus c))) ≅
      relOrderedChainComplex R X XMinus :=
  (biproduct.uniqueUpToIso _ (conleyChainComplexBiconeIsBilimit R X XMinus)).symm

/-- The `.hom` morphism of `conleyChainComplexDirectSumIso` is the biproduct copairing of the
inclusion chain maps `conleyInclusionChainMap`. -/
theorem conleyChainComplexDirectSumIso_hom (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] :
    (conleyChainComplexDirectSumIso R X XMinus).hom = biproduct.desc
      (fun c : MorseComponent X XMinus ↦ conleyInclusionChainMap R X XMinus c) := by rfl
/-- The `.inv` morphism of `conleyChainComplexDirectSumIso` is the biproduct pairing of the
projection chain maps `conleyProjChainMap`. -/
theorem conleyChainComplexDirectSumIso_inv (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] :
    (conleyChainComplexDirectSumIso R X XMinus).inv = biproduct.lift
      (fun c : MorseComponent X XMinus ↦ conleyProjChainMap R X XMinus c) := by rfl
/-- Characterization of `conleyChainComplexDirectSumIso` via its `.hom` and `.inv` morphisms. -/
theorem conleyChainComplexDirectSumIso_eq (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] :
    (conleyChainComplexDirectSumIso R X XMinus).hom = biproduct.desc
        (fun c : MorseComponent X XMinus ↦ conleyInclusionChainMap R X XMinus c) ∧
      (conleyChainComplexDirectSumIso R X XMinus).inv = biproduct.lift
        (fun c : MorseComponent X XMinus ↦ conleyProjChainMap R X XMinus c) := by
  exact ⟨rfl, rfl⟩
/-- On each summand `c`, `conleyChainComplexDirectSumIso.hom` coincides with the inclusion chain
map `conleyInclusionChainMap`. -/
@[simp]
theorem biproduct_ι_conleyChainComplexDirectSumIso_hom (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)]
    (c : MorseComponent X XMinus) :
    biproduct.ι (fun d : MorseComponent X XMinus ↦
        conleyChainComplex R X XMinus (morseComponent X XMinus d)) c ≫
        (conleyChainComplexDirectSumIso R X XMinus).hom = conleyInclusionChainMap R X XMinus c := by
  rw [conleyChainComplexDirectSumIso_hom, biproduct.ι_desc]
/-- Composing `conleyChainComplexDirectSumIso.inv` with the `c`-th biproduct projection recovers
`conleyProjChainMap`. -/
@[simp]
theorem conleyChainComplexDirectSumIso_inv_comp_π (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)]
    (c : MorseComponent X XMinus) :
    (conleyChainComplexDirectSumIso R X XMinus).inv ≫
        biproduct.π (fun d : MorseComponent X XMinus ↦
          conleyChainComplex R X XMinus (morseComponent X XMinus d)) c =
      conleyProjChainMap R X XMinus c := by
  rw [conleyChainComplexDirectSumIso_inv, biproduct.lift_π]
/-- Total projection-inclusion identity for the homology bicone of `conleyChainComplexBicone`. -/
theorem conleyIndexBicone_total (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Fintype (MorseComponent X XMinus)] (k : ℕ) :
    ∑ c : MorseComponent X XMinus,
        ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ)
          k).mapBicone (conleyChainComplexBicone R X XMinus)).π c ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ)
          k).mapBicone (conleyChainComplexBicone R X XMinus)).ι c =
      𝟙 ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ)
          k).mapBicone (conleyChainComplexBicone R X XMinus)).pt := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) k
  change ∑ c : MorseComponent X XMinus, F.map ((conleyChainComplexBicone R X XMinus).π c) ≫
      F.map ((conleyChainComplexBicone R X XMinus).ι c) =
    𝟙 (F.obj (conleyChainComplexBicone R X XMinus).pt)
  simp_rw [← F.map_comp, ← F.map_sum]; rw [conleyChainComplexBicone_total R X XMinus, F.map_id]
/-- Bilimit structure on the degree-`k` homology bicone induced by `conleyChainComplexBicone`. -/
@[expose] def conleyIndexBiconeIsBilimit (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] (k : ℕ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) k).mapBicone
      (conleyChainComplexBicone R X XMinus)).IsBilimit :=
  let _ : Fintype (MorseComponent X XMinus) := Fintype.ofFinite _
  isBilimitOfTotal _ (conleyIndexBicone_total R X XMinus k)
/-- Definitional unfolding of `conleyIndexBiconeIsBilimit`. -/
theorem conleyIndexBiconeIsBilimit_def (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] (k : ℕ) :
    conleyIndexBiconeIsBilimit R X XMinus k =
      let _ : Fintype (MorseComponent X XMinus) := Fintype.ofFinite _
      isBilimitOfTotal _ (conleyIndexBicone_total R X XMinus k) := by rfl

/-- **Conley–Morse homology direct-sum decomposition**: when `MorseComponent X XMinus` is finite,
`(⨁ c, conleyIndex R X XMinus (morseComponent X XMinus c) k) ≅
(relOrderedChainComplex R X XMinus).homology k`. -/
def conleyIndexDirectSumIso (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] (k : ℕ) :
    (⨁ (fun c : MorseComponent X XMinus ↦
        conleyIndex R X XMinus (morseComponent X XMinus c) k)) ≅
      (relOrderedChainComplex R X XMinus).homology k :=
  (biproduct.uniqueUpToIso _ (conleyIndexBiconeIsBilimit R X XMinus k)).symm

/-- The `.hom` morphism of `conleyIndexDirectSumIso` is the biproduct copairing of the
inclusion-induced homology maps of `conleyInclusionChainMap`. -/
theorem conleyIndexDirectSumIso_hom (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] (k : ℕ) :
    (conleyIndexDirectSumIso R X XMinus k).hom = biproduct.desc (fun c : MorseComponent X XMinus ↦
      HomologicalComplex.homologyMap (conleyInclusionChainMap R X XMinus c) k) := by rfl
/-- The `.inv` morphism of `conleyIndexDirectSumIso` is the biproduct pairing of the
projection-induced homology maps of `conleyProjChainMap`. -/
theorem conleyIndexDirectSumIso_inv (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] (k : ℕ) :
    (conleyIndexDirectSumIso R X XMinus k).inv = biproduct.lift (fun c : MorseComponent X XMinus ↦
      HomologicalComplex.homologyMap (conleyProjChainMap R X XMinus c) k) := by rfl
/-- Characterization of `conleyIndexDirectSumIso` via its `.hom` and `.inv` morphisms. -/
theorem conleyIndexDirectSumIso_eq (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] (k : ℕ) :
    (conleyIndexDirectSumIso R X XMinus k).hom = biproduct.desc (fun c : MorseComponent X XMinus ↦
        HomologicalComplex.homologyMap (conleyInclusionChainMap R X XMinus c) k) ∧
      (conleyIndexDirectSumIso R X XMinus k).inv = biproduct.lift (fun c : MorseComponent X XMinus ↦
        HomologicalComplex.homologyMap (conleyProjChainMap R X XMinus c) k) := by
  exact ⟨rfl, rfl⟩
/-- On each summand `c`, `conleyIndexDirectSumIso.hom` coincides with the inclusion-induced
homology map of `conleyInclusionChainMap`. -/
@[simp]
theorem biproduct_ι_conleyIndexDirectSumIso_hom (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] (k : ℕ)
    (c : MorseComponent X XMinus) :
    biproduct.ι (fun d : MorseComponent X XMinus ↦
        conleyIndex R X XMinus (morseComponent X XMinus d) k) c ≫
        (conleyIndexDirectSumIso R X XMinus k).hom =
      HomologicalComplex.homologyMap (conleyInclusionChainMap R X XMinus c) k := by
  rw [conleyIndexDirectSumIso_hom, biproduct.ι_desc]
/-- The biproduct copairing of the inclusion-induced homology maps is an isomorphism. -/
instance isIso_biproduct_desc_homologyMap_conleyInclusion (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] (k : ℕ) :
    IsIso (biproduct.desc (fun c : MorseComponent X XMinus ↦
      HomologicalComplex.homologyMap (conleyInclusionChainMap R X XMinus c) k)) := by
  rw [← conleyIndexDirectSumIso_hom]; infer_instance
/-- Composing `conleyIndexDirectSumIso.inv` with the `c`-th biproduct projection recovers the
homology map of `conleyProjChainMap`. -/
@[simp]
theorem conleyIndexDirectSumIso_inv_comp_π (R : Type v) [Ring R]
    (X XMinus : PreAbstractSimplicialComplex ι) [Finite (MorseComponent X XMinus)] (k : ℕ)
    (c : MorseComponent X XMinus) :
    (conleyIndexDirectSumIso R X XMinus k).inv ≫
        biproduct.π (fun d : MorseComponent X XMinus ↦
          conleyIndex R X XMinus (morseComponent X XMinus d) k) c =
      HomologicalComplex.homologyMap (conleyProjChainMap R X XMinus c) k := by
  rw [conleyIndexDirectSumIso_inv, biproduct.lift_π]
/-- Explicit `R`-linear equivalence identifying the Cartesian product of Conley indices across
all Morse components with `(relOrderedChainComplex R X XMinus).homology k`. -/
def conleyIndexPiLinearEquivOfFinite (R : Type v) [Ring R]
    {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (XMinus : PreAbstractSimplicialComplex ι) (k : ℕ) :
    (∀ c : MorseComponent X XMinus, conleyIndex R X XMinus (morseComponent X XMinus c) k) ≃ₗ[R]
      (relOrderedChainComplex R X XMinus).homology k :=
  let _ : Finite (MorseComponent X XMinus) := finite_morseComponent hX XMinus
  (IsLimit.conePointUniqueUpToIso (conleyIndexBiconeIsBilimit R X XMinus k).isLimit
    (ModuleCat.HasLimit.productLimitCone.{u, max u v} (fun c : MorseComponent X XMinus ↦
      conleyIndex R X XMinus (morseComponent X XMinus c) k)).isLimit).symm.toLinearEquiv
/-- Inverse evaluation of `conleyIndexPiLinearEquivOfFinite`: the `c`-th coordinate is the
projection homology map `HomologicalComplex.homologyMap (conleyProjChainMap R X XMinus c) k`. -/
@[simp]
theorem conleyIndexPiLinearEquivOfFinite_symm_apply (R : Type v) [Ring R]
    {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (XMinus : PreAbstractSimplicialComplex ι) (k : ℕ)
    (x : (relOrderedChainComplex R X XMinus).homology k) (c : MorseComponent X XMinus) :
    (conleyIndexPiLinearEquivOfFinite R hX XMinus k).symm x c =
      (HomologicalComplex.homologyMap (conleyProjChainMap R X XMinus c) k).hom x := by
  let _ : Finite (MorseComponent X XMinus) := finite_morseComponent hX XMinus
  have hfac := IsLimit.conePointUniqueUpToIso_hom_comp
    (conleyIndexBiconeIsBilimit R X XMinus k).isLimit
    (ModuleCat.HasLimit.productLimitCone.{u, max u v} (fun d : MorseComponent X XMinus ↦
      conleyIndex R X XMinus (morseComponent X XMinus d) k)).isLimit (Discrete.mk c)
  have happ := congrArg (fun m ↦ m.hom x) hfac
  simp only [ModuleCat.HasLimit.productLimitCone, ModuleCat.hom_comp] at happ; exact happ
/-- Coordinate characterization of `conleyIndexPiLinearEquivOfFinite.symm`. -/
theorem conleyIndexPiLinearEquivOfFinite_eq (R : Type v) [Ring R]
    {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (XMinus : PreAbstractSimplicialComplex ι) (k : ℕ)
    (x : (relOrderedChainComplex R X XMinus).homology k) (c : MorseComponent X XMinus) :
    (conleyIndexPiLinearEquivOfFinite R hX XMinus k).symm x c =
      (HomologicalComplex.homologyMap (conleyProjChainMap R X XMinus c) k).hom x :=
  conleyIndexPiLinearEquivOfFinite_symm_apply R hX XMinus k x c

/-- Forward evaluation of `conleyIndexPiLinearEquivOfFinite` characterized by projections: its
image under each component projection `conleyProjChainMap c` is the `c`-th coordinate `v c`. -/
@[simp]
theorem homologyMap_conleyProjChainMap_conleyIndexPiLinearEquivOfFinite_apply (R : Type v) [Ring R]
    {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (XMinus : PreAbstractSimplicialComplex ι) (k : ℕ)
    (v : ∀ c : MorseComponent X XMinus, conleyIndex R X XMinus (morseComponent X XMinus c) k)
    (c : MorseComponent X XMinus) :
    (HomologicalComplex.homologyMap (conleyProjChainMap R X XMinus c) k).hom
        (conleyIndexPiLinearEquivOfFinite R hX XMinus k v) = v c := by
  rw [← conleyIndexPiLinearEquivOfFinite_symm_apply R hX XMinus k _ c, LinearEquiv.symm_apply_apply]
/-- Over any division ring `𝔽`, when `X.faces.Finite`, the `𝔽`-dimension of relative homology
equals the sum of the `𝔽`-dimensions of the Conley indices of all Morse components. -/
theorem finrank_relHomology_eq_sum_conleyIndex (𝔽 : Type v) [DivisionRing 𝔽]
    {X : PreAbstractSimplicialComplex ι} (hX : X.faces.Finite)
    (XMinus : PreAbstractSimplicialComplex ι) [Fintype (MorseComponent X XMinus)] (k : ℕ) :
    Module.finrank 𝔽 ((relOrderedChainComplex 𝔽 X XMinus).homology k) =
      ∑ c : MorseComponent X XMinus,
        Module.finrank 𝔽 (conleyIndex 𝔽 X XMinus (morseComponent X XMinus c) k) := by
  let _ : ∀ c : MorseComponent X XMinus,
      FiniteDimensional 𝔽 (conleyIndex 𝔽 X XMinus (morseComponent X XMinus c) k) :=
    fun c ↦ finiteDimensional_conleyIndex 𝔽 hX XMinus (morseComponent X XMinus c) k
  rw [← (conleyIndexPiLinearEquivOfFinite 𝔽 hX XMinus k).finrank_eq]
  exact Module.finrank_pi_fintype 𝔽
end DirectSumDecomposition
section WeightFiltrations
variable {ι : Type u}
/-- Membership in `morseDifference` of `(K.weightSublevel hw b, K.weightSublevel hw a)`. -/
theorem mem_morseDifference_weightSublevel_iff {K : PreAbstractSimplicialComplex ι}
    {P : Type*} [Preorder P] {w : Finset ι → P} (hw : K.IsFaceMonotone w) {a b : P}
    {σ : Finset ι} :
    σ ∈ morseDifference (K.weightSublevel hw b) (K.weightSublevel hw a) ↔
      σ ∈ K ∧ w σ ≤ b ∧ ¬ w σ ≤ a := by
  simp only [mem_morseDifference_iff, mem_weightSublevel_iff, not_and]
  exact ⟨fun ⟨⟨hK, hb⟩, hna⟩ ↦ ⟨hK, hb, fun ha ↦ hna hK ha⟩,
    fun ⟨hK, hb, hna⟩ ↦ ⟨⟨hK, hb⟩, fun _ ↦ hna⟩⟩
/-- Over a linearly ordered codomain `P`, `morseDifference` of a weight-sublevel pair equals
`{σ ∈ K | a < w σ ∧ w σ ≤ b}`. -/
theorem mem_morseDifference_weightSublevel_linearOrder_iff
    {K : PreAbstractSimplicialComplex ι} {P : Type*} [LinearOrder P] {w : Finset ι → P}
    (hw : K.IsFaceMonotone w) {a b : P} {σ : Finset ι} :
    σ ∈ morseDifference (K.weightSublevel hw b) (K.weightSublevel hw a) ↔
      σ ∈ K ∧ a < w σ ∧ w σ ≤ b := by
  rw [mem_morseDifference_weightSublevel_iff, not_le]; tauto
/-- For `a ≤ b`, adjoining `K.weightSublevel hw a` to the closure of the Morse difference recovers
`K.weightSublevel hw b`. -/
theorem closureSubcomplex_morseDifference_weightSublevel_sup_eq
    {K : PreAbstractSimplicialComplex ι} {P : Type*} [Preorder P] {w : Finset ι → P}
    (hw : K.IsFaceMonotone w) {a b : P} (hab : a ≤ b) :
    closureSubcomplex (K.weightSublevel hw b)
        (morseDifference (K.weightSublevel hw b) (K.weightSublevel hw a)) ⊔
        K.weightSublevel hw a = K.weightSublevel hw b :=
  closureSubcomplex_morseDifference_sup_eq_of_le (K.weightSublevel_mono hw hab)
/-- Direct-sum decomposition of relative Conley homology for a weight-sublevel pair
`(K.weightSublevel hw b, K.weightSublevel hw a)` when the Morse component type is finite. -/
abbrev conleyIndexDirectSumIsoWeightSublevel [LinearOrder ι] (R : Type v) [Ring R]
    {K : PreAbstractSimplicialComplex ι} {P : Type*} [Preorder P] {w : Finset ι → P}
    (hw : K.IsFaceMonotone w) (a b : P)
    [Finite (MorseComponent (K.weightSublevel hw b) (K.weightSublevel hw a))] (k : ℕ) :
    (⨁ (fun c : MorseComponent (K.weightSublevel hw b) (K.weightSublevel hw a) ↦
        conleyIndex R (K.weightSublevel hw b) (K.weightSublevel hw a)
          (morseComponent (K.weightSublevel hw b) (K.weightSublevel hw a) c) k)) ≅
      (relOrderedChainComplex R (K.weightSublevel hw b) (K.weightSublevel hw a)).homology k :=
  conleyIndexDirectSumIso R (K.weightSublevel hw b) (K.weightSublevel hw a) k
/-- Definitional unfolding of `conleyIndexDirectSumIsoWeightSublevel`. -/
theorem conleyIndexDirectSumIsoWeightSublevel_def [LinearOrder ι] (R : Type v) [Ring R]
    {K : PreAbstractSimplicialComplex ι} {P : Type*} [Preorder P] {w : Finset ι → P}
    (hw : K.IsFaceMonotone w) (a b : P)
    [Finite (MorseComponent (K.weightSublevel hw b) (K.weightSublevel hw a))] (k : ℕ) :
    conleyIndexDirectSumIsoWeightSublevel R hw a b k =
      conleyIndexDirectSumIso R (K.weightSublevel hw b) (K.weightSublevel hw a) k := by rfl
end WeightFiltrations

end PreAbstractSimplicialComplex
