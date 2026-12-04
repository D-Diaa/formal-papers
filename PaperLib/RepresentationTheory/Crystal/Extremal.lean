module

public import PaperLib.RepresentationTheory.Crystal.LeviBranching
public import PaperLib.RepresentationTheory.Crystal.Schubert

import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.RepresentationTheory.Crystal.Highest
import TauCeti.RepresentationTheory.LSPath.Integrality

/-!
# Crystal Atomic Operators, Extremal Subsets, and Atom-Positivity

For a normal crystal `c : NormalCrystal P b B` over a root datum `P : RootDatum ι X Y` with base
`b : P.Base`, and for Lakshmibai--Seshadri path crystals `crystal hlam` of dominant shape `lam`,
this module develops:

1. **Atomic operators (`NormalCrystal.atomicOp`, `NormalCrystal.atomicWordOp`)**: difference
   operators $\widehat{\mathfrak{F}}_i(S) = \mathfrak{F}_i(S) \setminus S$ and word compositions.
2. **Extremal subsets and lowest-weight elements (`NormalCrystal.IsExtremal`,
   `NormalCrystal.IsLowestWeightIn`, `NormalCrystal.lowestWeightSet`)**: Boolean, component, Levi,
   and strict-isomorphism closure, tensor-descent left-factor extremality
   (`IsExtremal.prod_left_of_stringSaturate`), and finite raising generation from lowest-weight
   elements (`IsExtremal.eq_raiseClosure_lowestWeightSet`).
3. **Atomic generation and atom-positivity of LS Demazure atoms**: `i`-string saturation of
   `crystalDemazureAtom lam w`, character recursion along reduced words
   (`crystalSetCharacter_crystalDemazureAtom_of_isReduced`), Armon's recursive atomic generation
   (`atomicWordOp_singleton_straight`), intermediate raising-vanishing lowering paths
   (`exists_fWord_of_mem_crystalDemazureAtom`), and `IsStronglyAtomPositive` /
   `IsWeaklyAtomPositive`.
4. **LS path extremal characterization and single-generator character rigidity**: connectedness via
   `straight lam` (`IsExtremal.connected_induced_graph`), extremal path characterization of
   single-generator extremal subsets
   (`IsExtremal.exists_extremalPath_of_eq_raiseClosure_singleton`), and character uniqueness
   (`IsExtremal.eq_of_eq_raiseClosure_singleton_of_crystalSetCharacter_eq`).
5. **Type `A₁` non-vacuity and sharpness witnesses**: concrete positive and negative witnesses on
   `typeA1SymSqCrystal` and simply connected type `A₁` LS paths.

## Main declarations

* `TauCeti.NormalCrystal.atomicOp`, `TauCeti.NormalCrystal.atomicWordOp`
* `TauCeti.NormalCrystal.IsExtremal`,
  `TauCeti.NormalCrystal.IsExtremal.prod_left_of_stringSaturate`,
  `TauCeti.NormalCrystal.IsLowestWeightIn`, `TauCeti.NormalCrystal.lowestWeightSet`,
  `TauCeti.NormalCrystal.IsExtremal.eq_raiseClosure_lowestWeightSet`
* `TauCeti.LSPath.stringSaturate_crystalDemazureAtom`,
  `TauCeti.LSPath.crystalSetCharacter_crystalDemazureAtom_of_isReduced`,
  `TauCeti.LSPath.atomicOp_crystalDemazureAtom`, `TauCeti.LSPath.atomicWordOp_singleton_straight`,
  `TauCeti.LSPath.exists_fWord_of_mem_crystalDemazureAtom`
* `TauCeti.LSPath.IsStronglyAtomPositive`, `TauCeti.LSPath.IsWeaklyAtomPositive`
* `TauCeti.LSPath.IsExtremal.connected_induced_graph`,
  `TauCeti.LSPath.IsExtremal.exists_extremalPath_of_eq_raiseClosure_singleton`,
  `TauCeti.LSPath.IsExtremal.eq_of_eq_raiseClosure_singleton_of_crystalSetCharacter_eq`

## Source correspondence

* Textbook and literature references: M.~Kashiwara, *The crystal base and Littelmann's refined
  Demazure character formula*, Duke Math. J. 71 (1993), 839--858; A.~Lascoux and
  M.-P.~Schützenberger, *Keys & standard bases*, IMA Vol. Math. Appl. 19 (1990), 125--144;
  S.~Assaf and N.~González, *Demazure crystals for Kohnert polynomials*, Trans. Amer. Math. Soc.
  375 (2022), 5421--5455.
-/

public section

namespace TauCeti.NormalCrystal

/-! ### Atomic string-difference operators on subsets of normal crystals -/

section AtomicOp

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)

/-- The **atomic string-difference operator** $\widehat{\mathfrak{F}}_i(S) =
\mathfrak{F}_i(S) \setminus S$ on subsets `S : Set B` of a normal crystal. -/
def atomicOp (i : b.support) (S : Set B) : Set B := c.stringSaturate i S \ S

theorem atomicOp_def (i : b.support) (S : Set B) :
    c.atomicOp i S = c.stringSaturate i S \ S := (rfl)

@[simp, grind =] theorem mem_atomicOp_iff {i : b.support} {S : Set B} {y : B} :
    y ∈ c.atomicOp i S ↔ y ∈ c.stringSaturate i S ∧ y ∉ S := Iff.rfl

/-- `c.atomicOp i S` is contained in `c.stringSaturate i S`. -/
theorem atomicOp_subset_stringSaturate (i : b.support) (S : Set B) :
    c.atomicOp i S ⊆ c.stringSaturate i S := Set.sdiff_subset

/-- `c.atomicOp i S` is disjoint from `S`. -/
theorem disjoint_atomicOp_self (i : b.support) (S : Set B) : Disjoint (c.atomicOp i S) S :=
  disjoint_sdiff_self_left

/-- Taking the union of `S` and `c.atomicOp i S` recovers `c.stringSaturate i S`. -/
theorem union_atomicOp_eq_stringSaturate (i : b.support) (S : Set B) :
    S ∪ c.atomicOp i S = c.stringSaturate i S :=
  Set.union_sdiff_cancel (c.subset_stringSaturate i S)

@[simp, grind =] theorem atomicOp_empty (i : b.support) : c.atomicOp i ∅ = ∅ := by
  simp [atomicOp]

@[simp, grind =] theorem atomicOp_univ (i : b.support) : c.atomicOp i Set.univ = ∅ := by
  simp [atomicOp]

/-- `c.atomicOp i S = ∅` if and only if `S` is invariant under `c.stringSaturate i`. -/
theorem atomicOp_eq_empty_iff {i : b.support} {S : Set B} :
    c.atomicOp i S = ∅ ↔ c.stringSaturate i S = S := by
  rw [atomicOp_def, Set.sdiff_eq_empty]
  exact ⟨fun h ↦ h.antisymm (c.subset_stringSaturate i S), fun h ↦ h.subset⟩

/-- For an `e i`-closed subset `S`, `y ∈ c.atomicOp i S` iff `c.stringHead i y ∈ S` and
`y ∉ S`. -/
theorem mem_atomicOp_iff_stringHead {i : b.support} {S : Set B}
    (he : ∀ ⦃x y : B⦄, x ∈ S → c.e i x = some y → y ∈ S) {y : B} :
    y ∈ c.atomicOp i S ↔ c.stringHead i y ∈ S ∧ y ∉ S := by
  rw [mem_atomicOp_iff]
  refine and_congr_left fun _ ↦ ⟨fun hy ↦ ?_, fun hu ↦ (c.mem_stringSaturate_iff).mpr
      ⟨c.stringHead i y, hu, c.ε i y, c.fIter_ε_stringHead i y⟩⟩
  obtain ⟨x, hx, _, hxy⟩ := (c.mem_stringSaturate_iff).mp hy
  rw [c.stringHead_of_fIter_eq_some i hxy]
  exact c.stringHead_mem_of_e_closed he hx

/-- The **iterated atomic operator** $\widehat{\mathfrak{F}}_\omega(S)$ along a word
`ω : List b.support`, folded from right to left. -/
def atomicWordOp (ω : List b.support) (S : Set B) : Set B :=
  ω.foldr (fun i T ↦ c.atomicOp i T) S

theorem atomicWordOp_def (ω : List b.support) (S : Set B) :
    c.atomicWordOp ω S = ω.foldr (fun i T ↦ c.atomicOp i T) S := (rfl)

@[simp, grind =] theorem atomicWordOp_nil (S : Set B) : c.atomicWordOp [] S = S := (rfl)

@[simp, grind =] theorem atomicWordOp_cons (i : b.support) (ω : List b.support) (S : Set B) :
    c.atomicWordOp (i :: ω) S = c.atomicOp i (c.atomicWordOp ω S) := (rfl)

/-- Atomic word evaluation along a single-letter word `[i]` equals `c.atomicOp i S`. -/
theorem atomicWordOp_singleton (i : b.support) (S : Set B) :
    c.atomicWordOp [i] S = c.atomicOp i S := (rfl)

/-- Iterated atomic operator composition along `ω₁ ++ ω₂`. -/
theorem atomicWordOp_append (ω₁ ω₂ : List b.support) (S : Set B) :
    c.atomicWordOp (ω₁ ++ ω₂) S = c.atomicWordOp ω₁ (c.atomicWordOp ω₂ S) := by
  induction ω₁ with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp, grind =] theorem atomicWordOp_empty (ω : List b.support) : c.atomicWordOp ω ∅ = ∅ := by
  induction ω with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Iterated atomic operators remain contained in the corresponding word saturation. -/
theorem atomicWordOp_subset_wordSaturate (ω : List b.support) (S : Set B) :
    c.atomicWordOp ω S ⊆ c.wordSaturate ω S := by
  induction ω with
  | nil => rw [atomicWordOp_nil, wordSaturate_nil]
  | cons i _ ih =>
    rw [atomicWordOp_cons, wordSaturate_cons]
    exact (c.atomicOp_subset_stringSaturate i _).trans (c.stringSaturate_mono i ih)

private lemma fWord_flatten_replicate_seq :
    ∀ (ω : List b.support) (d : Fin ω.length → ℕ) (seq : Fin (ω.length + 1) → B),
      (∀ k : Fin ω.length, c.fIter ω[k] (d k) (seq k.succ) = some (seq k.castSucc)) →
      c.fWord (((List.finRange ω.length).reverse.map fun k ↦ List.replicate (d k) ω[k]).flatten)
        (seq (Fin.last ω.length)) = some (seq 0)
  | [], _, _, _ => by simp
  | i :: ω, d, seq, hstep => by
    have hih := fWord_flatten_replicate_seq ω (fun k ↦ d k.succ) (fun k ↦ seq k.succ)
      fun k ↦ hstep k.succ
    have hfr : List.finRange (i :: ω).length = 0 :: (List.finRange ω.length).map Fin.succ :=
      List.finRange_succ
    have hlist :
        ((List.finRange (i :: ω).length).reverse.map fun k ↦ List.replicate (d k) (i :: ω)[k]) =
          ((List.finRange ω.length).reverse.map fun k ↦ List.replicate (d k.succ) ω[k]) ++
            [List.replicate (d 0) i] := by
      rw [hfr, List.reverse_cons, ← List.map_reverse, List.map_append, List.map_singleton,
        List.map_map]
      rfl
    have hlast : seq (Fin.last (i :: ω).length) = seq (Fin.last ω.length).succ := rfl
    rw [hlist, List.flatten_append, List.flatten_singleton, NormalCrystal.fWord_append, hlast, hih,
      Option.bind_some, c.fWord_replicate_eq_fIter]
    exact hstep 0

end AtomicOp

/-! ### Extremal subsets, Levi branching, tensor descent, and lowest-weight elements -/

section ExtremalAndLowestWeight

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base}

/-- A subset `X : Set B` of a normal crystal `c` is **extremal** if it satisfies Kashiwara's
Demazure `i`-string property for every simple root `i : b.support`. -/
def IsExtremal (c : NormalCrystal P b B) (X : Set B) : Prop :=
  ∀ i : b.support, c.HasDemazureStringProp i X

theorem isExtremal_def (c : NormalCrystal P b B) (X : Set B) :
    c.IsExtremal X = ∀ i : b.support, c.HasDemazureStringProp i X := (rfl)

@[simp, grind =] theorem isExtremal_iff (c : NormalCrystal P b B) {X : Set B} :
    c.IsExtremal X ↔ ∀ i : b.support, c.HasDemazureStringProp i X := Iff.rfl

/-- The empty subset is extremal in any normal crystal. -/
theorem IsExtremal.empty (c : NormalCrystal P b B) : c.IsExtremal ∅ :=
  fun i ↦ c.hasDemazureStringProp_empty i

/-- The full carrier `Set.univ` is extremal in any normal crystal. -/
theorem IsExtremal.univ (c : NormalCrystal P b B) : c.IsExtremal Set.univ :=
  fun i ↦ c.hasDemazureStringProp_univ i

section IsExtremalAPI

variable {c : NormalCrystal P b B}

/-- Construct `c.IsExtremal X` directly from `c.e i`-closure and conditional `c.f i`-closure. -/
theorem IsExtremal.of_e_closed_and_f {X : Set B}
    (he : ∀ i : b.support, ∀ ⦃x y : B⦄, x ∈ X → c.e i x = some y → y ∈ X)
    (hf : ∀ i : b.support, ∀ ⦃x z : B⦄, x ∈ X → c.e i x ≠ none → c.f i x = some z → z ∈ X) :
    c.IsExtremal X := fun i ↦ (c.hasDemazureStringProp_iff).mpr ⟨he i, hf i⟩

/-- Binary unions preserve extremality. -/
theorem IsExtremal.union {X Y : Set B} (hX : c.IsExtremal X) (hY : c.IsExtremal Y) :
    c.IsExtremal (X ∪ Y) := fun i ↦ HasDemazureStringProp.union c (hX i) (hY i)

/-- Binary intersections preserve extremality. -/
theorem IsExtremal.inter {X Y : Set B} (hX : c.IsExtremal X) (hY : c.IsExtremal Y) :
    c.IsExtremal (X ∩ Y) := fun i ↦ HasDemazureStringProp.inter c (hX i) (hY i)

/-- Indexed unions preserve extremality. -/
theorem IsExtremal.iUnion {κ : Sort*} {S : κ → Set B} (hS : ∀ k, c.IsExtremal (S k)) :
    c.IsExtremal (⋃ k, S k) := fun i ↦ (c.hasDemazureStringProp_iff).mpr
  ⟨fun _ _ hx he ↦ let ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      Set.mem_iUnion.mpr ⟨k, ((c.hasDemazureStringProp_iff).mp (hS k i)).1 hxk he⟩,
    fun _ _ hx hne hf ↦ let ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      Set.mem_iUnion.mpr ⟨k, ((c.hasDemazureStringProp_iff).mp (hS k i)).2 hxk hne hf⟩⟩

/-- Bounded indexed unions preserve extremality. -/
theorem IsExtremal.biUnion {κ : Type*} {I : Set κ} {S : κ → Set B}
    (hS : ∀ k ∈ I, c.IsExtremal (S k)) : c.IsExtremal (⋃ k ∈ I, S k) :=
  IsExtremal.iUnion fun k ↦ IsExtremal.iUnion fun hk ↦ hS k hk

/-- Arbitrary set-theoretic unions preserve extremality. -/
theorem IsExtremal.sUnion {𝒜 : Set (Set B)} (h𝒜 : ∀ X ∈ 𝒜, c.IsExtremal X) :
    c.IsExtremal (⋃₀ 𝒜) := by rw [Set.sUnion_eq_biUnion]; exact IsExtremal.biUnion h𝒜

/-- Intersecting an extremal subset with a connected component support remains extremal. -/
theorem IsExtremal.inter_component_supp {X : Set B} (hX : c.IsExtremal X)
    (C : c.graph.ConnectedComponent) : c.IsExtremal (X ∩ C.supp) := fun i ↦
  HasDemazureStringProp.inter c (hX i) ((c.hasDemazureStringProp_iff).mpr
    ⟨fun _ _ hx he ↦ C.mem_supp_of_adj_mem_supp hx (c.graph_adj_of_e_eq_some he),
      fun _ _ hx _ hf ↦ C.mem_supp_of_adj_mem_supp hx (c.graph_adj_of_f_eq_some hf)⟩)

/-- Intersecting an extremal subset with a `J`-Levi component preserves `HasDemazureStringProp i`
for every `i ∈ J`. -/
theorem IsExtremal.inter_leviComponent_supp {J : Set b.support} {X : Set B}
    (hX : c.IsExtremal X) (C : (c.leviGraph J).ConnectedComponent) :
    ∀ i ∈ J, c.HasDemazureStringProp i (X ∩ C.supp) :=
  fun _ hi ↦ (hX _).inter_leviComponent_supp hi C

/-- An extremal subset is closed under every raising operator `c.e i`. -/
theorem IsExtremal.e_closed {X : Set B} (hX : c.IsExtremal X) {i : b.support} ⦃x y : B⦄
    (hx : x ∈ X) (he : c.e i x = some y) : y ∈ X :=
  ((c.hasDemazureStringProp_iff).mp (hX i)).1 hx he

/-- If `x ∈ X` has `c.e i x ≠ none` and `X` is extremal, `c.f i x = some z` stays in `X`. -/
theorem IsExtremal.f_mem_of_e_ne_none {X : Set B} (hX : c.IsExtremal X) {i : b.support}
    ⦃x z : B⦄ (hx : x ∈ X) (hne : c.e i x ≠ none) (hf : c.f i x = some z) : z ∈ X :=
  ((c.hasDemazureStringProp_iff).mp (hX i)).2 hx hne hf

/-- An extremal subset contains `c.stringHead i x` for every `x ∈ X`. -/
theorem IsExtremal.stringHead_mem {X : Set B} (hX : c.IsExtremal X) (i : b.support) {x : B}
    (hx : x ∈ X) : c.stringHead i x ∈ X :=
  c.stringHead_mem_of_e_closed (fun _ _ hx' he ↦ hX.e_closed hx' he) hx

/-- An extremal subset equals its full raising word closure `c.raiseClosure X`. -/
theorem IsExtremal.raiseClosure_eq_self {X : Set B} (hX : c.IsExtremal X) :
    c.raiseClosure X = X :=
  (c.raiseClosure_eq_self_iff X).mpr fun _ _ _ hx he ↦ hX.e_closed hx he

/-- If `X` is extremal and contains both `x` and `y` with `c.f i x = some y`, then `X` contains
the full `i`-string tail `c.stringTail i x`. -/
theorem IsExtremal.stringTail_mem_of_f_eq_some {X : Set B} (hX : c.IsExtremal X) {i : b.support}
    {x y : B} (hx : x ∈ X) (hf : c.f i x = some y) (hy : y ∈ X) :
    c.stringTail i x ∈ X := by
  set u := c.stringHead i x
  rcases (c.hasDemazureStringProp_iff_fiber_dichotomy i X).mp (hX i) u (c.e_stringHead i x) with
    h0 | h1 | hall
  · have hmem : x ∈ {z | c.stringHead i z = u ∧ z ∈ X} := ⟨rfl, hx⟩
    rw [h0] at hmem; exact False.elim hmem
  · have hymem : y ∈ {z | c.stringHead i z = u ∧ z ∈ X} := ⟨c.stringHead_of_f_eq_some i hf, hy⟩
    rw [h1, Set.mem_singleton_iff] at hymem
    have he := c.f_eq_some_iff.mp hf
    rw [hymem, c.e_stringHead i x] at he; cases he
  · have htail : c.stringTail i x ∈ {z | c.stringHead i z = u} := c.stringHead_stringTail i x
    rw [← hall] at htail; exact htail.2

end IsExtremalAPI

section StrictIsoInvariance

variable {B' : Type*} {c : NormalCrystal P b B} {d : NormalCrystal P b B'}

/-- Strict crystal isomorphisms preserve and reflect `HasDemazureStringProp` under images. -/
theorem StrictIso.hasDemazureStringProp_image_iff (ψ : StrictIso c d) (i : b.support)
    (S : Set B) : d.HasDemazureStringProp i (ψ '' S) ↔ c.HasDemazureStringProp i S := by
  rw [c.hasDemazureStringProp_iff, d.hasDemazureStringProp_iff]
  refine ⟨fun ⟨he, hf⟩ ↦ ⟨fun x y hx hxy ↦ ?_, fun x z hx hne hxz ↦ ?_⟩,
      fun ⟨he, hf⟩ ↦ ⟨?_, ?_⟩⟩
  · have hy : ψ y ∈ ψ '' S := he (Set.mem_image_of_mem ψ hx) (by simp [hxy])
    rwa [(EquivLike.injective ψ).mem_set_image] at hy
  · have hz : ψ z ∈ ψ '' S := hf (Set.mem_image_of_mem ψ hx) (by simp [hne]) (by simp [hxz])
    rwa [(EquivLike.injective ψ).mem_set_image] at hz
  · rintro _ y ⟨x, hx, rfl⟩ hxy; rw [ψ.e_apply] at hxy
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hxy
    exact Set.mem_image_of_mem ψ (he hx hw)
  · rintro _ z ⟨x, hx, rfl⟩ hne hxz
    rw [ψ.e_apply, ne_eq, Option.map_eq_none_iff] at hne; rw [ψ.f_apply] at hxz
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hxz
    exact Set.mem_image_of_mem ψ (hf hx hne hw)

/-- Strict crystal isomorphisms preserve extremality under forward images. -/
theorem IsExtremal.image_strictIso (ψ : StrictIso c d) {X : Set B} (hX : c.IsExtremal X) :
    d.IsExtremal (ψ '' X) := fun i ↦ (ψ.hasDemazureStringProp_image_iff i X).mpr (hX i)

/-- Strict crystal isomorphisms preserve extremality under preimages. -/
theorem IsExtremal.preimage_strictIso (ψ : StrictIso c d) {Y : Set B'} (hY : d.IsExtremal Y) :
    c.IsExtremal (ψ ⁻¹' Y) := by
  have hpre : ψ ⁻¹' Y = ψ.symm '' Y := by
    ext x; exact ⟨fun hx ↦ ⟨ψ x, hx, ψ.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa⟩
  rw [hpre]; exact hY.image_strictIso ψ.symm

/-- A strict crystal isomorphism preserves and reflects `IsExtremal` under images. -/
theorem StrictIso.isExtremal_image_iff (ψ : StrictIso c d) (X : Set B) :
    d.IsExtremal (ψ '' X) ↔ c.IsExtremal X :=
  ⟨fun h ↦ by simpa [Set.preimage_image_eq _ (EquivLike.injective ψ)] using h.preimage_strictIso ψ,
    fun h ↦ h.image_strictIso ψ⟩

/-- A strict crystal isomorphism preserves and reflects `IsExtremal` under preimages. -/
theorem StrictIso.isExtremal_preimage_iff (ψ : StrictIso c d) (Y : Set B') :
    c.IsExtremal (ψ ⁻¹' Y) ↔ d.IsExtremal Y :=
  ⟨fun h ↦ by simpa [Set.image_preimage_eq _ (EquivLike.surjective ψ)] using h.image_strictIso ψ,
    fun h ↦ h.preimage_strictIso ψ⟩

end StrictIsoInvariance

section TensorDescent

variable {B₁ B₂ : Type*} {c : NormalCrystal P b B₁} {d : NormalCrystal P b B₂}

/-- **Tensor-descent left-factor extremality**: if `S₀ ⊆ S₁`, `S₀` is extremal in `c`, and
`S₁ ×ˢ T` is extremal in `c.tensor d`, then `S₀ ×ˢ T` is extremal in `c.tensor d`. -/
theorem IsExtremal.prod_left_of_subset {S₀ S₁ : Set B₁} {T : Set B₂}
    (hS₀ : c.IsExtremal S₀) (hsub : S₀ ⊆ S₁) (hprod : (c.tensor d).IsExtremal (S₁ ×ˢ T)) :
    (c.tensor d).IsExtremal (S₀ ×ˢ T) := by
  refine IsExtremal.of_e_closed_and_f (fun j ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨hx₁, hx₂⟩ he ↦ ?_)
    (fun j ⟨x₁, x₂⟩ ⟨z₁, z₂⟩ ⟨hx₁, hx₂⟩ hne hf ↦ ?_)
  · refine ⟨?_, (hprod.e_closed ⟨hsub hx₁, hx₂⟩ he).2⟩
    by_cases hle : d.ε j x₂ ≤ c.φ j x₁
    · rw [tensor_e_of_le hle] at he
      obtain ⟨w, hw, hpair⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨rfl, -⟩ := Prod.mk.inj hpair; exact hS₀.e_closed hx₁ hw
    · rw [tensor_e_of_lt (Nat.lt_of_not_ge hle)] at he
      obtain ⟨w, -, hpair⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨rfl, -⟩ := Prod.mk.inj hpair; exact hx₁
  · refine ⟨?_, (hprod.f_mem_of_e_ne_none ⟨hsub hx₁, hx₂⟩ hne hf).2⟩
    by_cases hlt : d.ε j x₂ < c.φ j x₁
    · rw [tensor_f_of_lt hlt] at hf
      obtain ⟨w, hw, hpair⟩ := Option.map_eq_some_iff.mp hf
      obtain ⟨rfl, -⟩ := Prod.mk.inj hpair
      have hεpos : 0 < (c.tensor d).ε j (x₁, x₂) :=
        Nat.pos_of_ne_zero (((c.tensor d).e_ne_none_iff).mp hne)
      rw [tensor_ε, Nat.sub_eq_zero_of_le hlt.le, add_zero] at hεpos
      exact hS₀.f_mem_of_e_ne_none hx₁ ((c.e_ne_none_iff).mpr hεpos.ne') hw
    · rw [tensor_f_of_le (Nat.le_of_not_lt hlt)] at hf
      obtain ⟨w, -, hpair⟩ := Option.map_eq_some_iff.mp hf
      obtain ⟨rfl, -⟩ := Prod.mk.inj hpair; exact hx₁

/-- **Tensor-descent left-factor extremality from `i`-string saturation**: if `S₀` is extremal in
`c` and `(c.stringSaturate i S₀) ×ˢ T` is extremal in `c.tensor d`, then `S₀ ×ˢ T` is extremal in
`c.tensor d`. -/
theorem IsExtremal.prod_left_of_stringSaturate {i : b.support} {S₀ : Set B₁} {T : Set B₂}
    (hS₀ : c.IsExtremal S₀) (hprod : (c.tensor d).IsExtremal (c.stringSaturate i S₀ ×ˢ T)) :
    (c.tensor d).IsExtremal (S₀ ×ˢ T) :=
  hS₀.prod_left_of_subset (c.subset_stringSaturate i S₀) hprod

/-- If `S₀` is `c.e i`-closed with `x₀ ∈ c.stringSaturate i S₀ \ S₀`, `T` has the Demazure
`i`-string property in `d`, and `(c.stringSaturate i S₀) ×ˢ T` has the Demazure `i`-string
property in `c.tensor d`, then `T` is closed under `d.f i` and
`(c.tensor d).stringSaturate i (S₀ ×ˢ T) = c.stringSaturate i S₀ ×ˢ T`. -/
theorem stringSaturate_prod_of_mem_sdiff_of_hasDemazureStringProp_prod {i : b.support}
    {S₀ : Set B₁} {T : Set B₂} (he₀ : ∀ ⦃x y : B₁⦄, x ∈ S₀ → c.e i x = some y → y ∈ S₀)
    {x₀ : B₁} (hx₀ : x₀ ∈ c.stringSaturate i S₀ \ S₀) (hT : d.HasDemazureStringProp i T)
    (hprod : (c.tensor d).HasDemazureStringProp i (c.stringSaturate i S₀ ×ˢ T)) :
    (∀ ⦃y y' : B₂⦄, y ∈ T → d.f i y = some y' → y' ∈ T) ∧
      (c.tensor d).stringSaturate i (S₀ ×ˢ T) = c.stringSaturate i S₀ ×ˢ T := by
  have hne : c.e i x₀ ≠ none := fun hnone ↦ by
    obtain ⟨u, hu, _, hux₀⟩ := (c.mem_stringSaturate_iff).mp hx₀.1
    have hhead : c.stringHead i u = x₀ :=
      (c.stringHead_of_fIter_eq_some i hux₀).symm.trans (c.stringHead_eq_of_e_eq_none i hnone)
    exact hx₀.2 (hhead ▸ c.stringHead_mem_of_e_closed he₀ hu)
  have hfT := f_closed_of_hasDemazureStringProp_prod
    (c.hasDemazureStringProp_stringSaturate_of_e_closed i he₀) hT hprod ⟨x₀, hx₀.1, hne⟩
  exact ⟨hfT, stringSaturate_prod_of_e_closed_of_ef_closed he₀
    ((d.hasDemazureStringProp_iff).mp hT).1 hfT⟩

end TensorDescent

section LowestWeight

variable (c : NormalCrystal P b B)

/-- An element `x ∈ X` is a **lowest-weight element of `X`** if for every simple root `i`,
lowering `c.f i x` either vanishes or lands outside `X`. -/
def IsLowestWeightIn (X : Set B) (x : B) : Prop :=
  x ∈ X ∧ ∀ i : b.support, ∀ y : B, c.f i x = some y → y ∉ X

theorem isLowestWeightIn_def (X : Set B) (x : B) :
    c.IsLowestWeightIn X x = (x ∈ X ∧ ∀ i : b.support, ∀ y : B, c.f i x = some y → y ∉ X) := (rfl)

@[simp, grind =] theorem isLowestWeightIn_iff {X : Set B} {x : B} :
    c.IsLowestWeightIn X x ↔ x ∈ X ∧ ∀ i : b.support, ∀ y : B, c.f i x = some y → y ∉ X :=
  Iff.rfl

/-- The set of lowest-weight elements of `X : Set B` in `c`. -/
def lowestWeightSet (X : Set B) : Set B := {x | c.IsLowestWeightIn X x}

theorem lowestWeightSet_def (X : Set B) :
    c.lowestWeightSet X = {x | c.IsLowestWeightIn X x} := (rfl)

@[simp, grind =] theorem mem_lowestWeightSet_iff {X : Set B} {x : B} :
    x ∈ c.lowestWeightSet X ↔ c.IsLowestWeightIn X x := Iff.rfl

theorem lowestWeightSet_subset (X : Set B) : c.lowestWeightSet X ⊆ X := fun _ hx ↦ hx.1

variable {c}

theorem IsLowestWeightIn.mem {X : Set B} {x : B} (hx : c.IsLowestWeightIn X x) : x ∈ X := hx.1

theorem IsLowestWeightIn.f_notMem {X : Set B} {x : B} (hx : c.IsLowestWeightIn X x)
    {i : b.support} {y : B} (hf : c.f i x = some y) : y ∉ X := hx.2 i y hf

/-- Every lowest-weight element `z` of an extremal subset `X` lies at an endpoint (`e i z = none`
or `f i z = none`) of every `i`-string. -/
theorem IsLowestWeightIn.e_eq_none_or_f_eq_none_of_extremal {X : Set B} (hX : c.IsExtremal X)
    {z : B} (hz : c.IsLowestWeightIn X z) (i : b.support) :
    c.e i z = none ∨ c.f i z = none := by
  by_cases hf : c.f i z = none
  · exact .inr hf
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hf
    exact .inl (by_contra fun hne ↦ hz.f_notMem hy (hX.f_mem_of_e_ne_none hz.mem hne hy))

/-- In a finite normal crystal over a finite reduced root datum, every subset `X` is contained in
the raising word closure of `c.lowestWeightSet X`. -/
theorem subset_raiseClosure_lowestWeightSet [Finite ι] [P.IsReduced] [Finite B] (X : Set B) :
    X ⊆ c.raiseClosure (c.lowestWeightSet X) := by
  classical
  intro x hx
  induction x using c.dual.wellFounded_e.induction with
  | h x ih =>
    by_cases hlow : ∀ i : b.support, ∀ y : B, c.f i x = some y → y ∉ X
    · exact c.subset_raiseClosure (c.lowestWeightSet X) ⟨hx, hlow⟩
    · push Not at hlow; obtain ⟨i, y, hfy, hyX⟩ := hlow
      have hde : c.dual.e i x = some y := by rw [c.dual_e]; exact hfy
      exact c.mem_raiseClosure_of_e_eq_some (ih y ⟨i, hde⟩ hyX) (c.f_eq_some_iff.mp hfy)

/-- Every extremal subset `X` of a finite normal crystal over a finite reduced root datum equals the
raising closure of its lowest-weight elements. -/
theorem IsExtremal.eq_raiseClosure_lowestWeightSet [Finite ι] [P.IsReduced] [Finite B]
    {X : Set B} (hX : c.IsExtremal X) : X = c.raiseClosure (c.lowestWeightSet X) :=
  Set.Subset.antisymm (c.subset_raiseClosure_lowestWeightSet X)
    ((c.raiseClosure_mono (c.lowestWeightSet_subset X)).trans hX.raiseClosure_eq_self.subset)

/-- Every nonempty extremal subset of a finite normal crystal over a finite reduced root datum has
a lowest-weight element. -/
theorem IsExtremal.lowestWeightSet_nonempty [Finite ι] [P.IsReduced] [Finite B]
    {X : Set B} (hX : c.IsExtremal X) (hne : X.Nonempty) : (c.lowestWeightSet X).Nonempty := by
  obtain ⟨x, hx⟩ := hne; rw [hX.eq_raiseClosure_lowestWeightSet] at hx
  obtain ⟨z, hz, -⟩ := (c.mem_raiseClosure_iff).mp hx; exact ⟨z, hz⟩

end LowestWeight

end ExtremalAndLowestWeight

section Witnesses

private lemma eq_typeA1SimpleRoot
    (i : (TauCeti.DynkinType.typeASimplyConnectedBase 1).support) : i = typeA1SimpleRoot := by
  apply Subtype.ext; apply Fin.ext
  have hi := TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mp i.2
  have ha : (typeA1SimpleRoot.1 : ℕ) = 0 := by
    rw [typeA1SimpleRoot_def]; simp [TauCeti.DynkinType.typeASimpleIndex_val]
  omega

private lemma typeA1SymSqCrystal_f_of_val {x y : Fin 3} (hy : y.1 = x.1 + 1) :
    typeA1SymSqCrystal.f typeA1SimpleRoot x = some y := by
  rw [typeA1SymSqCrystal.f_eq_some_iff]
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp
    ((typeA1SymSqCrystal.e_ne_none_iff (i := typeA1SimpleRoot) (x := y)).mpr (by simp [hy]))
  have hε := typeA1SymSqCrystal.ε_of_e_eq_some hz
  simp only [typeA1SymSqCrystal_ε] at hε
  exact (Fin.ext (by omega) : z = x) ▸ hz

/-- Positive and negative witnesses for `atomicOp` and `atomicWordOp` on `typeA1SymSqCrystal`:
`atomicOp α₀ {0} = {1, 2}` and `atomicWordOp [α₀, α₀] {0} = ∅`. -/
theorem atomicOp_witness_typeA1SymSqCrystal :
    typeA1SymSqCrystal.atomicOp typeA1SimpleRoot ({0} : Set (Fin 3)) = ({1, 2} : Set (Fin 3)) ∧
      typeA1SymSqCrystal.atomicWordOp [typeA1SimpleRoot, typeA1SimpleRoot]
        ({0} : Set (Fin 3)) = ∅ := by
  have hsat0 :
      typeA1SymSqCrystal.stringSaturate typeA1SimpleRoot ({0} : Set (Fin 3)) = Set.univ := by
    ext x
    simp only [mem_stringSaturate_iff, Set.mem_singleton_iff, exists_eq_left, Set.mem_univ,
      iff_true]
    fin_cases x
    · exact ⟨0, typeA1SymSqCrystal.fIter_zero 0⟩
    · exact ⟨1, by rw [fIter_one]; exact typeA1SymSqCrystal_f_of_val rfl⟩
    · exact ⟨2, by rw [typeA1SymSqCrystal.fIter_succ, typeA1SymSqCrystal_f_of_val (y := 1) rfl,
        Option.bind_some, fIter_one]; exact typeA1SymSqCrystal_f_of_val rfl⟩
  have hat : typeA1SymSqCrystal.atomicOp typeA1SimpleRoot ({0} : Set (Fin 3)) =
      ({1, 2} : Set (Fin 3)) := by rw [atomicOp_def, hsat0]; ext x; fin_cases x <;> decide
  refine ⟨hat, ?_⟩
  rw [atomicWordOp_cons, atomicWordOp_singleton, hat, atomicOp_eq_empty_iff]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (typeA1SymSqCrystal.subset_stringSaturate _ _)
  obtain ⟨u, hu, n, hux⟩ := (typeA1SymSqCrystal.mem_stringSaturate_iff).mp hx
  have hε := typeA1SymSqCrystal.ε_of_fIter_eq_some hux
  simp only [typeA1SymSqCrystal_ε] at hε
  rcases hu with rfl | rfl <;> fin_cases x <;> simp at hε ⊢ <;> omega

/-- Positive and negative witnesses for `IsExtremal` on `typeA1SymSqCrystal` and its tensor
square: `{0}` and `{0} ×ˢ {0}` are extremal, while `{0, 1}` and `Set.univ ×ˢ {0}` are not. -/
theorem isExtremal_witness_typeA1SymSqCrystal :
    typeA1SymSqCrystal.IsExtremal ({0} : Set (Fin 3)) ∧
      ¬ typeA1SymSqCrystal.IsExtremal ({0, 1} : Set (Fin 3)) ∧
      (typeA1SymSqCrystal.tensor typeA1SymSqCrystal).IsExtremal
        (({0} : Set (Fin 3)) ×ˢ ({0} : Set (Fin 3))) ∧
      ¬ (typeA1SymSqCrystal.tensor typeA1SymSqCrystal).IsExtremal
        (Set.univ ×ˢ ({0} : Set (Fin 3))) :=
  ⟨fun i ↦ eq_typeA1SimpleRoot i ▸ hasDemazureStringProp_typeA1SymSqCrystal_singleton,
    fun h ↦ not_hasDemazureStringProp_typeA1SymSqCrystal_pair (h typeA1SimpleRoot),
    fun i ↦ eq_typeA1SimpleRoot i ▸
      hasDemazureStringProp_typeA1SymSqCrystal_singleton_prod_singleton,
    fun h ↦ not_hasDemazureStringProp_typeA1SymSqCrystal_univ_prod_singleton (h typeA1SimpleRoot)⟩

/-- Positive and negative witnesses for `IsLowestWeightIn` and `lowestWeightSet` on
`typeA1SymSqCrystal`. -/
theorem isLowestWeightIn_witness_typeA1SymSqCrystal :
    typeA1SymSqCrystal.IsLowestWeightIn ({0} : Set (Fin 3)) 0 ∧
      ¬ typeA1SymSqCrystal.IsLowestWeightIn Set.univ (0 : Fin 3) ∧
      typeA1SymSqCrystal.lowestWeightSet Set.univ = ({2} : Set (Fin 3)) := by
  have hf01 : typeA1SymSqCrystal.f typeA1SimpleRoot 0 = some 1 := typeA1SymSqCrystal_f_of_val rfl
  have hf12 : typeA1SymSqCrystal.f typeA1SimpleRoot 1 = some 2 := typeA1SymSqCrystal_f_of_val rfl
  refine ⟨⟨rfl, fun i y hf ↦ by
      rw [eq_typeA1SimpleRoot i, hf01, Option.some.injEq] at hf; rw [← hf]; decide⟩,
    fun h ↦ h.2 typeA1SimpleRoot 1 hf01 (Set.mem_univ 1), ?_⟩
  ext x; rw [mem_lowestWeightSet_iff, isLowestWeightIn_iff]
  fin_cases x
  · exact ⟨fun ⟨_, h⟩ ↦ absurd (Set.mem_univ 1) (h _ 1 hf01), fun h ↦ by simp at h⟩
  · exact ⟨fun ⟨_, h⟩ ↦ absurd (Set.mem_univ 2) (h _ 2 hf12), fun h ↦ by simp at h⟩
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨Set.mem_univ _, fun i y hf ↦ ?_⟩⟩
    change typeA1SymSqCrystal.f i 2 = some y at hf
    have hf0 : typeA1SymSqCrystal.f i 2 = none := typeA1SymSqCrystal.φ_eq_zero_iff.mp (by simp)
    rw [hf0] at hf; cases hf

end Witnesses

end TauCeti.NormalCrystal

/-! ### LS path Demazure atoms, atomic generation, and extremal characterization -/

namespace TauCeti.LSPath

open RootPairing
open PaperLib.LSPath

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

section AtomicAtoms

variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- If `(crystal hlam).e i u = none`, then `sᵢ` is not a left descent of `rightKey u`. -/
theorem not_isLeftDescent_rightKey_of_crystal_e_eq_none (hlam : lam ∈ P.dominantChamber b)
    {i : b.support} {u : LSPath P b lam} (hu : (crystal hlam).e i u = none) :
    ¬ (weylCoxeterSystem P b).IsLeftDescent (rightKey u) i := by
  have := P.flip_isReduced
  intro hdesc; rw [rightKey_def] at hdesc
  have hc := crystal_ε_cast hlam i u
  rw [(crystal hlam).ε_eq_zero_iff.mpr hu, Nat.cast_zero] at hc
  have hle := (show (0 : ℚ) ≤ (u.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P i) by
    linarith).trans (u.minHeight_le_duration_mul_dir_zero (ratWeightMap P) (ratCorootForm P i))
  rw [ratCorootForm_apply_ratWeightMap] at hle
  have h0 : P.coroot' i ((u.dir 0).1 • lam) = 0 := le_antisymm
    (coroot'_smul_nonpos_of_isLeftDescent hlam hdesc)
    (by exact_mod_cast nonneg_of_mul_nonneg_right hle (Rat.cast_pos.mpr (u.duration_pos 0)))
  have heq : (weylCoxeterSystem P b).simple i * (u.dir 0).1 = (u.dir 0).1 :=
    eq_of_isMinimalCosetRep_of_smul_eq hlam
      ((u.dir 0).2.simple_mul_of_isLeftDescent (weylCoxeterSystem P b) hdesc) (u.dir 0).2
      (by rw [simple_mul_smul_eq_reflection, P.reflection_apply, h0, zero_smul, sub_zero])
  have hlen := (weylCoxeterSystem P b).isLeftDescent_iff.mp hdesc
  rw [heq] at hlen; omega

private lemma rightKey_eq_of_stringHead_of_not_isLeftDescent (hlam : lam ∈ P.dominantChamber b)
    {i : b.support} {x y : LSPath P b lam}
    (hnd : ¬ (weylCoxeterSystem P b).IsLeftDescent (rightKey x) i)
    (hε : 1 ≤ (crystal hlam).ε i x)
    (hhead : (crystal hlam).stringHead i y = (crystal hlam).stringHead i x) :
    rightKey y = rightKey x := by
  set cs := weylCoxeterSystem P b; set c := crystal hlam; set u := c.stringHead i x
  have hux : c.fIter i (c.ε i x) u = some x := c.fIter_ε_stringHead i x
  have huy : c.fIter i (c.ε i y) u = some y := by rw [← hhead]; exact c.fIter_ε_stringHead i y
  rcases dir_zero_fIter_dichotomy hlam (c.e_stringHead i x) with hconst | ⟨-, -, _, hjump⟩
  · have hφy : c.ε i y ≤ c.φ i u := by rw [← hhead]; exact c.ε_le_φ_stringHead i y
    rw [rightKey_def, rightKey_def, hconst _ (c.ε_le_φ_stringHead i x) x hux, hconst _ hφy y huy]
  · have hndu : ¬ cs.IsLeftDescent (u.dir 0).1 i := by
      rw [← rightKey_def]; exact not_isLeftDescent_rightKey_of_crystal_e_eq_none hlam
        (c.e_stringHead i x)
    have hdesc_su : cs.IsLeftDescent (cs.simple i * (u.dir 0).1) i :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa using hndu)
    have hxu := hjump _ hε (c.ε_le_φ_stringHead i x) x hux
    exact False.elim (hnd (by rw [rightKey_def, hxu]; exact hdesc_su))

/-- For any `w` with `¬ IsLeftDescent w i`, `crystalDemazureAtom lam w` satisfies Kashiwara's
Demazure `i`-string property. -/
theorem hasDemazureStringProp_crystalDemazureAtom_of_not_isLeftDescent
    (hlam : lam ∈ P.dominantChamber b) {w : P.weylGroup} {i : b.support}
    (hnd : ¬ (weylCoxeterSystem P b).IsLeftDescent w i) :
    (crystal hlam).HasDemazureStringProp i (crystalDemazureAtom (P := P) (b := b) lam w) := by
  refine ((crystal hlam).hasDemazureStringProp_iff).mpr ⟨fun x y hx he ↦ ?_, fun x z hx hne hf ↦ ?_⟩
  · rw [mem_crystalDemazureAtom_iff_rightKey] at hx ⊢
    have hε := Nat.pos_of_ne_zero (((crystal hlam).e_ne_none_iff).mp (he ▸ Option.some_ne_none y))
    exact (rightKey_eq_of_stringHead_of_not_isLeftDescent hlam (hx.symm ▸ hnd) hε
      ((crystal hlam).stringHead_of_e_eq_some i he)).trans hx
  · rw [mem_crystalDemazureAtom_iff_rightKey] at hx ⊢
    have hε := Nat.pos_of_ne_zero (((crystal hlam).e_ne_none_iff).mp hne)
    exact (rightKey_eq_of_stringHead_of_not_isLeftDescent hlam (hx.symm ▸ hnd) hε
      ((crystal hlam).stringHead_of_f_eq_some i hf)).trans hx

/-- Lowering `i`-string saturation fixes `crystalDemazureAtom lam w` whenever `sᵢ` is a left
descent of `w` or `sᵢ * w` is not a minimal coset representative. -/
theorem stringSaturate_crystalDemazureAtom_eq_self (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} (i : b.support)
    (h : (weylCoxeterSystem P b).IsLeftDescent w i ∨
      ¬ (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam)
        ((weylCoxeterSystem P b).simple i * w)) :
    (crystal hlam).stringSaturate i (crystalDemazureAtom (P := P) (b := b) lam w) =
      crystalDemazureAtom (P := P) (b := b) lam w := by
  set c := crystal hlam
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (c.subset_stringSaturate i _)
  obtain ⟨x, hx, n, hxy⟩ := (c.mem_stringSaturate_iff).mp hy
  simp only [mem_crystalDemazureAtom_iff_rightKey, rightKey_def] at hx ⊢
  set u := c.stringHead i x
  have hux : c.fIter i (c.ε i x) u = some x := c.fIter_ε_stringHead i x
  have huy : c.fIter i (c.ε i x + n) u = some y := by
    rw [c.fIter_add_demazure i, hux, Option.bind_some]; exact hxy
  have hle : c.ε i x + n ≤ c.φ i u := (c.isSome_fIter_iff).mp (huy ▸ Option.isSome_some)
  rcases dir_zero_fIter_dichotomy hlam (c.e_stringHead i x) with hconst | ⟨-, hpos, hcov, hjump⟩
  · rw [hconst _ hle y huy, ← hconst _ (c.ε_le_φ_stringHead i x) x hux]; exact hx
  · by_cases hεx : c.ε i x = 0
    · rw [hεx, NormalCrystal.fIter_zero, Option.some.injEq] at hux
      have hwu : (u.dir 0).1 = w := hux ▸ hx
      exact False.elim (h.elim (fun hd ↦
          (coroot'_smul_nonpos_of_isLeftDescent hlam hd).not_gt (hwu ▸ hpos))
        fun hnot ↦ hnot (hwu ▸ hcov.isMinimalCosetRep_right))
    · have hxu := hjump _ (Nat.pos_of_ne_zero hεx) (c.ε_le_φ_stringHead i x) x hux
      have hyu := hjump _ (by omega) hle y huy
      rw [hyu, ← hxu]; exact hx

/-- Lowering `i`-string saturation of `crystalDemazureAtom lam w` when `sᵢ` is not a left descent
of `w` yields `crystalDemazureAtom lam w ∪ crystalDemazureAtom lam (sᵢ * w)`. -/
theorem stringSaturate_crystalDemazureAtom_eq_union (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) {i : b.support} (hnd : ¬ (weylCoxeterSystem P b).IsLeftDescent w i) :
    (crystal hlam).stringSaturate i (crystalDemazureAtom (P := P) (b := b) lam w) =
      crystalDemazureAtom (P := P) (b := b) lam w ∪
        crystalDemazureAtom (P := P) (b := b) lam ((weylCoxeterSystem P b).simple i * w) := by
  set cs := weylCoxeterSystem P b; set c := crystal hlam
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.union_subset (c.subset_stringSaturate i _) ?_)
  · obtain ⟨x, hx, n, hxy⟩ := (c.mem_stringSaturate_iff).mp hy
    simp only [mem_crystalDemazureAtom_iff_rightKey, rightKey_def] at hx
    set u := c.stringHead i x
    have hux : c.fIter i (c.ε i x) u = some x := c.fIter_ε_stringHead i x
    have huy : c.fIter i (c.ε i x + n) u = some y := by
      rw [c.fIter_add_demazure i, hux, Option.bind_some]; exact hxy
    have hle : c.ε i x + n ≤ c.φ i u := (c.isSome_fIter_iff).mp (huy ▸ Option.isSome_some)
    rcases dir_zero_fIter_dichotomy hlam (c.e_stringHead i x) with hconst | ⟨-, -, _, hjump⟩
    · exact .inl (mem_crystalDemazureAtom_iff_rightKey.mpr (by
        rw [rightKey_def, hconst _ hle y huy, ← hconst _ (c.ε_le_φ_stringHead i x) x hux, hx]))
    · by_cases hεx : c.ε i x = 0
      · rw [hεx, NormalCrystal.fIter_zero, Option.some.injEq] at hux
        have hwu : ((c.stringHead i x).dir 0).1 = w := by
          change (u.dir 0).1 = w; rw [hux]; exact hx
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [add_zero, hεx, NormalCrystal.fIter_zero, Option.some.injEq] at huy
          exact .inl (mem_crystalDemazureAtom_iff_rightKey.mpr (by
            rw [← huy, rightKey_def, hwu]))
        · exact .inr (mem_crystalDemazureAtom_iff_rightKey.mpr
            (by rw [rightKey_def, hjump _ (by omega) hle y huy, hwu]))
      · exact .inl (mem_crystalDemazureAtom_iff_rightKey.mpr (by
          rw [rightKey_def, hjump _ (by omega) hle y huy,
            ← hjump _ (Nat.pos_of_ne_zero hεx) (c.ε_le_φ_stringHead i x) x hux, hx]))
  · intro y hy; simp only [mem_crystalDemazureAtom_iff_rightKey, rightKey_def] at hy
    set u := c.stringHead i y; have huy : c.fIter i (c.ε i y) u = some y := c.fIter_ε_stringHead i y
    have hdesc_sw : cs.IsLeftDescent (cs.simple i * w) i :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa using hnd)
    have hnd_u : ¬ cs.IsLeftDescent (u.dir 0).1 i := by
      rw [← rightKey_def]
      exact not_isLeftDescent_rightKey_of_crystal_e_eq_none hlam (c.e_stringHead i y)
    rcases dir_zero_fIter_dichotomy hlam (c.e_stringHead i y) with hconst | ⟨-, -, -, hjump⟩
    · rw [← hconst _ (c.ε_le_φ_stringHead i y) y huy, hy] at hnd_u
      exact False.elim (hnd_u hdesc_sw)
    · have hεpos : 1 ≤ c.ε i y := by
        by_contra h0
        have hnd_y := not_isLeftDescent_rightKey_of_crystal_e_eq_none hlam
          ((c.ε_eq_zero_iff (i := i) (x := y)).mp (by omega))
        rw [rightKey_def, hy] at hnd_y; exact hnd_y hdesc_sw
      have hyu := hjump _ hεpos (c.ε_le_φ_stringHead i y) y huy
      exact (c.mem_stringSaturate_iff).mpr ⟨u, by
        simp only [mem_crystalDemazureAtom_iff_rightKey, rightKey_def]
        exact mul_left_cancel (hyu.symm.trans hy), c.ε i y, huy⟩

/-- Adjacent crystal Demazure atoms `w` and `sᵢ * w` are disjoint. -/
theorem disjoint_crystalDemazureAtom_simple_mul (lam : X) (i : b.support) (w : P.weylGroup) :
    Disjoint (crystalDemazureAtom (P := P) (b := b) lam w)
      (crystalDemazureAtom (P := P) (b := b) lam ((weylCoxeterSystem P b).simple i * w)) :=
  disjoint_crystalDemazureAtom fun h ↦
    (weylCoxeterSystem P b).simple_ne_one i (by simpa using congrArg (· * w⁻¹) h.symm)

/-- Dichotomy for lowering `i`-string saturation of `crystalDemazureAtom lam w`. -/
theorem stringSaturate_crystalDemazureAtom (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) (i : b.support) :
    ((weylCoxeterSystem P b).IsLeftDescent w i ∨
        ¬ (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam)
          ((weylCoxeterSystem P b).simple i * w) →
      (crystal hlam).stringSaturate i (crystalDemazureAtom (P := P) (b := b) lam w) =
        crystalDemazureAtom (P := P) (b := b) lam w) ∧
    (¬ (weylCoxeterSystem P b).IsLeftDescent w i ∧
        (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam)
          ((weylCoxeterSystem P b).simple i * w) →
      (crystal hlam).stringSaturate i (crystalDemazureAtom (P := P) (b := b) lam w) =
        crystalDemazureAtom (P := P) (b := b) lam w ∪
          crystalDemazureAtom (P := P) (b := b) lam ((weylCoxeterSystem P b).simple i * w)) :=
  ⟨stringSaturate_crystalDemazureAtom_eq_self hlam i,
    fun ⟨hnd, _⟩ ↦ stringSaturate_crystalDemazureAtom_eq_union hlam w hnd⟩

/-- One-step Demazure atom character identity: when `¬ IsLeftDescent w i`,
`ch(A_{sᵢ w}(λ)) = (Dᵢ - id)(ch(A_w(λ)))`. -/
theorem crystalSetCharacter_crystalDemazureAtom_simple_mul (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) {i : b.support}
    (hnd : ¬ (weylCoxeterSystem P b).IsLeftDescent w i) :
    crystalSetCharacter hlam
        (crystalDemazureAtom (P := P) (b := b) lam ((weylCoxeterSystem P b).simple i * w)) =
      (P.demazureOperator i - LinearMap.id (R := ℤ) (M := AddMonoidAlgebra ℤ X))
        (crystalSetCharacter hlam (crystalDemazureAtom (P := P) (b := b) lam w)) := by
  have hchar := crystalSetCharacter_stringSaturate hlam i
    (hasDemazureStringProp_crystalDemazureAtom_of_not_isLeftDescent hlam hnd)
  rw [stringSaturate_crystalDemazureAtom_eq_union hlam w hnd,
    crystalSetCharacter_union_disjoint hlam (disjoint_crystalDemazureAtom_simple_mul lam i w)]
      at hchar
  rw [LinearMap.sub_apply, LinearMap.id_apply, ← hchar, add_sub_cancel_left]

/-- **Lascoux--Schützenberger / Armon character formula for crystal Demazure atoms**: for any
reduced word `ω` spelling `w`, `crystalSetCharacter hlam (crystalDemazureAtom lam w)` equals the
product of `D_m - id` along `ω` applied to `single lam 1`. -/
theorem crystalSetCharacter_crystalDemazureAtom_of_isReduced (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {ω : List b.support} (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hprod : (weylCoxeterSystem P b).wordProd ω = w) :
    crystalSetCharacter hlam (crystalDemazureAtom (P := P) (b := b) lam w) =
      (ω.map fun m : b.support ↦
          P.demazureOperator m - LinearMap.id (R := ℤ) (M := AddMonoidAlgebra ℤ X)).prod
        (AddMonoidAlgebra.single lam 1) := by
  induction ω generalizing w with
  | nil =>
    rw [(weylCoxeterSystem P b).wordProd_nil] at hprod; subst hprod
    rw [crystalDemazureAtom_one, crystalSetCharacter_singleton, crystal_wt_straight,
      List.map_nil, List.prod_nil]; rfl
  | cons i ω ih =>
    set cs := weylCoxeterSystem P b
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have hnd : ¬ cs.IsLeftDescent (cs.wordProd ω) i := fun h ↦
      (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp h)
        (by rw [← cs.wordProd_cons]; exact hω.isLeftDescent_wordProd_cons)
    rw [← hprod, cs.wordProd_cons, crystalSetCharacter_crystalDemazureAtom_simple_mul hlam _ hnd,
      ih hω' rfl, List.map_cons, List.prod_cons, mul_apply_eq_comp]

/-- Single-step atomic recursion: when `sᵢ` is a left descent of `w`, `atomicOp i` sends
`crystalDemazureAtom lam (sᵢ * w)` to `crystalDemazureAtom lam w`. -/
theorem atomicOp_crystalDemazureAtom (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {i : b.support} (hd : (weylCoxeterSystem P b).IsLeftDescent w i) :
    (crystal hlam).atomicOp i
        (crystalDemazureAtom (P := P) (b := b) lam ((weylCoxeterSystem P b).simple i * w)) =
      crystalDemazureAtom (P := P) (b := b) lam w := by
  let cs := weylCoxeterSystem P b
  have hsat := stringSaturate_crystalDemazureAtom_eq_union hlam (cs.simple i * w)
    (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hd)
  rw [cs.simple_mul_simple_cancel_left] at hsat
  rw [(crystal hlam).atomicOp_def, hsat]
  exact Set.union_sdiff_cancel_left
    (disjoint_crystalDemazureAtom_simple_mul lam i w).symm.inter_eq.subset

/-- **Armon's atomic generation theorem for crystal Demazure atoms**: for any minimal coset
representative `w` and any reduced word `ω` spelling `w`, `(crystal hlam).atomicWordOp ω
{straight lam} = crystalDemazureAtom lam w`. -/
theorem atomicWordOp_singleton_straight (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup}
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w)
    {ω : List b.support} (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hprod : (weylCoxeterSystem P b).wordProd ω = w) :
    (crystal hlam).atomicWordOp ω {straight lam} =
      crystalDemazureAtom (P := P) (b := b) lam w := by
  induction ω generalizing w with
  | nil =>
    rw [(weylCoxeterSystem P b).wordProd_nil] at hprod; subst hprod
    rw [NormalCrystal.atomicWordOp_nil, crystalDemazureAtom_one]
  | cons i ω ih =>
    have hω' : (weylCoxeterSystem P b).IsReduced ω := by simpa using hω.drop 1
    have hd : (weylCoxeterSystem P b).IsLeftDescent w i :=
      hprod ▸ hω.isLeftDescent_wordProd_cons
    have hprod' : (weylCoxeterSystem P b).wordProd ω = (weylCoxeterSystem P b).simple i * w := by
      rw [← hprod, (weylCoxeterSystem P b).wordProd_cons,
        (weylCoxeterSystem P b).simple_mul_simple_cancel_left]
    rw [NormalCrystal.atomicWordOp_cons, ih (hw.simple_mul_of_isLeftDescent _ hd) hω' hprod']
    exact atomicOp_crystalDemazureAtom hlam hd

/-- For a reduced word `ω` whose product is not a minimal coset representative modulo
`wallIndices`, `(crystal hlam).atomicWordOp ω {straight lam} = ∅`. -/
theorem atomicWordOp_singleton_straight_eq_empty_of_not_isMinimalCosetRep
    (hlam : lam ∈ P.dominantChamber b) {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hnot : ¬ (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam)
      ((weylCoxeterSystem P b).wordProd ω)) :
    (crystal hlam).atomicWordOp ω {straight lam} = ∅ := by
  induction ω with
  | nil =>
    rw [(weylCoxeterSystem P b).wordProd_nil] at hnot
    exact False.elim (hnot ((weylCoxeterSystem P b).isMinimalCosetRep_one _))
  | cons i ω ih =>
    have hω' : (weylCoxeterSystem P b).IsReduced ω := by simpa using hω.drop 1
    rw [NormalCrystal.atomicWordOp_cons]
    by_cases hmin : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam)
        ((weylCoxeterSystem P b).wordProd ω)
    · rw [atomicWordOp_singleton_straight hlam hmin hω' rfl, (crystal hlam).atomicOp_eq_empty_iff]
      rw [(weylCoxeterSystem P b).wordProd_cons] at hnot
      exact stringSaturate_crystalDemazureAtom_eq_self hlam i (.inr hnot)
    · rw [ih hω' hmin, (crystal hlam).atomicOp_empty]

/-- **Intermediate raising-vanishing lowering decomposition**: every `x ∈ crystalDemazureAtom lam w`
with reduced word `ω` spelling `w` is obtained from `straight lam` by strictly positive iterated
lowering steps `fIter ω[k] (d k)` passing through intermediate points killed by `e ω[k]`. -/
theorem exists_fWord_of_mem_crystalDemazureAtom (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {ω : List b.support} (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hprod : (weylCoxeterSystem P b).wordProd ω = w)
    {x : LSPath P b lam} (hx : x ∈ crystalDemazureAtom (P := P) (b := b) lam w) :
    ∃ (d : Fin ω.length → ℕ) (seq : Fin (ω.length + 1) → LSPath P b lam),
      (∀ k, 0 < d k) ∧ seq (Fin.last ω.length) = straight lam ∧ seq 0 = x ∧
      (∀ k : Fin ω.length,
        (crystal hlam).e ω[k] (seq k.succ) = none ∧
        (crystal hlam).fIter ω[k] (d k) (seq k.succ) = some (seq k.castSucc)) ∧
      (crystal hlam).fWord
        (((List.finRange ω.length).reverse.map fun k ↦ List.replicate (d k) ω[k]).flatten)
        (straight lam) = some x := by
  induction ω generalizing w x with
  | nil =>
    rw [(weylCoxeterSystem P b).wordProd_nil] at hprod; subst hprod
    rw [crystalDemazureAtom_one, Set.mem_singleton_iff] at hx
    exact ⟨Fin.elim0, fun _ ↦ straight lam, fun k ↦ k.elim0, rfl, hx.symm, fun k ↦ k.elim0,
      by simp [hx]⟩
  | cons i ω ih =>
    have hω' : (weylCoxeterSystem P b).IsReduced ω := by simpa using hω.drop 1
    have hd : (weylCoxeterSystem P b).IsLeftDescent w i :=
      hprod ▸ hω.isLeftDescent_wordProd_cons
    have hprod' : (weylCoxeterSystem P b).wordProd ω = (weylCoxeterSystem P b).simple i * w := by
      rw [← hprod, (weylCoxeterSystem P b).wordProd_cons,
        (weylCoxeterSystem P b).simple_mul_simple_cancel_left]
    have hnd' : ¬ (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).simple i * w) i :=
      (weylCoxeterSystem P b).isLeftDescent_iff_not_isLeftDescent_mul.mp hd
    rw [← atomicOp_crystalDemazureAtom hlam hd] at hx
    have hclosed := ((crystal hlam).hasDemazureStringProp_iff.mp
      (hasDemazureStringProp_crystalDemazureAtom_of_not_isLeftDescent hlam hnd')).1
    obtain ⟨hx'_mem, hx_not⟩ := ((crystal hlam).mem_atomicOp_iff_stringHead hclosed).mp hx
    have hε_pos : 0 < (crystal hlam).ε i x := by
      by_contra h0
      exact hx_not ((crystal hlam).stringHead_eq_of_e_eq_none i
        (((crystal hlam).ε_eq_zero_iff (i := i) (x := x)).mp (by omega)) ▸ hx'_mem)
    obtain ⟨d', seq', hd'_pos, hseq'_last, hseq'_zero, hseq'_step, -⟩ := ih hω' hprod' hx'_mem
    have he0 : (crystal hlam).e i (seq' 0) = none := by
      rw [hseq'_zero]; exact (crystal hlam).e_stringHead i x
    have hf0 : (crystal hlam).fIter i ((crystal hlam).ε i x) (seq' 0) = some x := by
      rw [hseq'_zero]; exact (crystal hlam).fIter_ε_stringHead i x
    refine ⟨Fin.cons ((crystal hlam).ε i x) d', Fin.cons x seq', Fin.cases hε_pos hd'_pos,
      hseq'_last, rfl, Fin.cases ⟨by rw [Fin.cons_succ]; exact he0,
        by rw [Fin.cons_succ, Fin.cons_zero]; exact hf0⟩ hseq'_step, ?_⟩
    have hfword := (crystal hlam).fWord_flatten_replicate_seq (i :: ω)
      (Fin.cons ((crystal hlam).ε i x) d') (Fin.cons x seq')
      (Fin.cases (by rw [Fin.cons_succ, Fin.cons_zero]; exact hf0) (fun j ↦ (hseq'_step j).2))
    simpa [hseq'_last] using hfword

end AtomicAtoms

/-! ### Strong and weak atom-positivity in Lakshmibai--Seshadri path crystals -/

section AtomPositivity

variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- A subset `S : Set (LSPath P b lam)` is **strongly atom-positive** if it is a disjoint union
of crystal Demazure atoms `crystalDemazureAtom lam w` over a subset `L` of minimal coset
representatives. -/
def IsStronglyAtomPositive (lam : X) (S : Set (LSPath P b lam)) : Prop :=
  ∃ L : Set P.weylGroup,
    (∀ w ∈ L, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) ∧
      S = ⋃ w ∈ L, crystalDemazureAtom (P := P) (b := b) lam w

theorem isStronglyAtomPositive_def (lam : X) (S : Set (LSPath P b lam)) :
    IsStronglyAtomPositive (P := P) (b := b) lam S =
      (∃ L : Set P.weylGroup,
        (∀ w ∈ L, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) ∧
          S = ⋃ w ∈ L, crystalDemazureAtom (P := P) (b := b) lam w) := (rfl)

@[simp, grind =] theorem isStronglyAtomPositive_iff {S : Set (LSPath P b lam)} :
    IsStronglyAtomPositive (P := P) (b := b) lam S ↔
      ∃ L : Set P.weylGroup,
        (∀ w ∈ L, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) ∧
          S = ⋃ w ∈ L, crystalDemazureAtom (P := P) (b := b) lam w := Iff.rfl

/-- Right-key characterization: `S` is strongly atom-positive iff membership in `S` depends only on
`rightKey`. -/
theorem isStronglyAtomPositive_iff_rightKey {S : Set (LSPath P b lam)} :
    IsStronglyAtomPositive (P := P) (b := b) lam S ↔
      ∀ ⦃π η : LSPath P b lam⦄, π ∈ S → rightKey η = rightKey π → η ∈ S := by
  refine ⟨?_, fun hclosed ↦ ⟨rightKey '' S, fun _ ⟨π, _, hπ⟩ ↦ hπ ▸ isMinimalCosetRep_rightKey π,
      Set.ext fun η ↦ ?_⟩⟩
  · rintro ⟨L, -, rfl⟩ π η hπ hkey
    simp only [Set.mem_iUnion, mem_crystalDemazureAtom_iff_rightKey, exists_prop] at hπ ⊢
    obtain ⟨w, hwL, hπw⟩ := hπ; exact ⟨w, hwL, hkey.trans hπw⟩
  · simp only [Set.mem_iUnion, Set.mem_image, mem_crystalDemazureAtom_iff_rightKey, exists_prop]
    exact ⟨fun hη ↦ ⟨rightKey η, ⟨η, hη, rfl⟩, rfl⟩,
      fun ⟨_, ⟨π, hπ, hπw⟩, hηw⟩ ↦ hclosed hπ (hηw.trans hπw.symm)⟩

/-- The empty subset is strongly atom-positive. -/
theorem isStronglyAtomPositive_empty (lam : X) :
    IsStronglyAtomPositive (P := P) (b := b) lam ∅ := ⟨∅, fun _ h ↦ False.elim h, by simp⟩

/-- Every crystal Demazure atom `crystalDemazureAtom lam w` is strongly atom-positive. -/
theorem isStronglyAtomPositive_crystalDemazureAtom (lam : X) (w : P.weylGroup) :
    IsStronglyAtomPositive (P := P) (b := b) lam (crystalDemazureAtom (P := P) (b := b) lam w) := by
  by_cases hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w
  · exact ⟨{w}, fun _ hu ↦ (Set.mem_singleton_iff.mp hu) ▸ hw, by simp⟩
  · rw [crystalDemazureAtom_eq_empty_of_not_isMinimalCosetRep hw]
    exact isStronglyAtomPositive_empty lam

/-- Every Demazure subset `crystalDemazureSet lam w` is strongly atom-positive. -/
theorem isStronglyAtomPositive_demazureSet (lam : X) (w : P.weylGroup) :
    IsStronglyAtomPositive (P := P) (b := b) lam (crystalDemazureSet (P := P) (b := b) lam w) :=
  ⟨{u : P.weylGroup |
      (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) u ∧
        (weylCoxeterSystem P b).BruhatLE u w},
    fun _ hu ↦ (Set.mem_ofPred_eq.mp hu).1,
    crystalDemazureSet_eq_biUnion_crystalDemazureAtom lam w⟩

/-- Every Schubert crystal subset `schubertCrystalSet lam gens` is strongly atom-positive. -/
theorem isStronglyAtomPositive_schubertCrystalSet (lam : X) (gens : Set P.weylGroup) :
    IsStronglyAtomPositive (P := P) (b := b) lam
      (schubertCrystalSet (P := P) (b := b) lam gens) :=
  ⟨{u : P.weylGroup |
      (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) u ∧
        ∃ w ∈ gens, (weylCoxeterSystem P b).BruhatLE u w},
    fun _ hu ↦ (Set.mem_ofPred_eq.mp hu).1,
    schubertCrystalSet_eq_biUnion_crystalDemazureAtom lam gens⟩

/-- Unions preserve strong atom-positivity. -/
theorem IsStronglyAtomPositive.union {S T : Set (LSPath P b lam)}
    (hS : IsStronglyAtomPositive (P := P) (b := b) lam S)
    (hT : IsStronglyAtomPositive (P := P) (b := b) lam T) :
    IsStronglyAtomPositive (P := P) (b := b) lam (S ∪ T) := by
  rw [isStronglyAtomPositive_iff_rightKey] at hS hT ⊢
  exact fun _ _ hST hkey ↦ hST.elim (fun h ↦ .inl (hS h hkey)) (fun h ↦ .inr (hT h hkey))

/-- Intersections preserve strong atom-positivity. -/
theorem IsStronglyAtomPositive.inter {S T : Set (LSPath P b lam)}
    (hS : IsStronglyAtomPositive (P := P) (b := b) lam S)
    (hT : IsStronglyAtomPositive (P := P) (b := b) lam T) :
    IsStronglyAtomPositive (P := P) (b := b) lam (S ∩ T) := by
  rw [isStronglyAtomPositive_iff_rightKey] at hS hT ⊢
  exact fun _ _ ⟨h1, h2⟩ hkey ↦ ⟨hS h1 hkey, hT h2 hkey⟩

/-- A subset `S : Set (LSPath P b lam)` is **weakly atom-positive** if its formal character
expands as a finite sum of formal characters of minimal-coset crystal Demazure atoms across
dominant weights `ν j`. -/
def IsWeaklyAtomPositive (hlam : lam ∈ P.dominantChamber b) (S : Set (LSPath P b lam)) : Prop :=
  ∃ (k : ℕ) (ν : Fin k → X) (hν : ∀ j, ν j ∈ P.dominantChamber b) (w : Fin k → P.weylGroup),
    (∀ j, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (ν j)) (w j)) ∧
      crystalSetCharacter hlam S =
        ∑ j : Fin k, crystalSetCharacter (hν j)
          (crystalDemazureAtom (P := P) (b := b) (ν j) (w j))

theorem isWeaklyAtomPositive_def (hlam : lam ∈ P.dominantChamber b) (S : Set (LSPath P b lam)) :
    IsWeaklyAtomPositive hlam S =
      (∃ (k : ℕ) (ν : Fin k → X) (hν : ∀ j, ν j ∈ P.dominantChamber b) (w : Fin k → P.weylGroup),
        (∀ j, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (ν j)) (w j)) ∧
          crystalSetCharacter hlam S =
            ∑ j : Fin k, crystalSetCharacter (hν j)
              (crystalDemazureAtom (P := P) (b := b) (ν j) (w j))) := (rfl)

@[simp, grind =] theorem isWeaklyAtomPositive_iff (hlam : lam ∈ P.dominantChamber b)
    {S : Set (LSPath P b lam)} :
    IsWeaklyAtomPositive hlam S ↔
      ∃ (k : ℕ) (ν : Fin k → X) (hν : ∀ j, ν j ∈ P.dominantChamber b) (w : Fin k → P.weylGroup),
        (∀ j, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (ν j)) (w j)) ∧
          crystalSetCharacter hlam S =
            ∑ j : Fin k, crystalSetCharacter (hν j)
              (crystalDemazureAtom (P := P) (b := b) (ν j) (w j)) := Iff.rfl

/-- Every strongly atom-positive subset is weakly atom-positive. -/
theorem IsStronglyAtomPositive.isWeaklyAtomPositive (hlam : lam ∈ P.dominantChamber b)
    {S : Set (LSPath P b lam)} (hS : IsStronglyAtomPositive (P := P) (b := b) lam S) :
    IsWeaklyAtomPositive hlam S := by
  have := P.flip_isReduced; have := P.finite_weylGroup_of_base b
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  classical
  obtain ⟨L, hL, rfl⟩ := hS
  set F : Finset P.weylGroup := Finset.univ.filter (· ∈ L)
  have hbi : (⋃ w ∈ L, crystalDemazureAtom (P := P) (b := b) lam w) =
      ⋃ w ∈ F, crystalDemazureAtom (P := P) (b := b) lam w := by ext π; simp [F]
  have hdisj : (F : Set P.weylGroup).PairwiseDisjoint (crystalDemazureAtom (P := P) (b := b) lam) :=
    fun _ _ _ _ hne ↦ disjoint_crystalDemazureAtom hne
  let e : Fin F.card ≃ ↥F := F.equivFin.symm
  refine ⟨F.card, fun _ ↦ lam, fun _ ↦ hlam, fun j ↦ (e j).1,
    fun j ↦ hL (e j).1 (Finset.mem_filter.mp (e j).2).2, ?_⟩
  rw [hbi, crystalSetCharacter_biUnion_disjoint hlam F _ hdisj, ← Finset.sum_coe_sort F]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- The empty subset is weakly atom-positive. -/
theorem isWeaklyAtomPositive_empty (hlam : lam ∈ P.dominantChamber b) :
    IsWeaklyAtomPositive hlam ∅ :=
  (isStronglyAtomPositive_empty lam).isWeaklyAtomPositive hlam

/-- Every crystal Demazure atom is weakly atom-positive. -/
theorem isWeaklyAtomPositive_crystalDemazureAtom (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) :
    IsWeaklyAtomPositive hlam (crystalDemazureAtom (P := P) (b := b) lam w) :=
  (isStronglyAtomPositive_crystalDemazureAtom lam w).isWeaklyAtomPositive hlam

/-- Every Demazure subset `crystalDemazureSet lam w` is weakly atom-positive. -/
theorem isWeaklyAtomPositive_demazureSet (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup) :
    IsWeaklyAtomPositive hlam (crystalDemazureSet (P := P) (b := b) lam w) :=
  (isStronglyAtomPositive_demazureSet lam w).isWeaklyAtomPositive hlam

/-- Every Schubert crystal subset `schubertCrystalSet lam gens` is weakly atom-positive. -/
theorem isWeaklyAtomPositive_schubertCrystalSet (hlam : lam ∈ P.dominantChamber b)
    (gens : Set P.weylGroup) :
    IsWeaklyAtomPositive hlam (schubertCrystalSet (P := P) (b := b) lam gens) :=
  (isStronglyAtomPositive_schubertCrystalSet lam gens).isWeaklyAtomPositive hlam

end AtomPositivity

/-! ### Extremal subsets of LS path crystals and single-generator character rigidity -/

section LSExtremal

variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- Every Demazure subset `crystalDemazureSet lam w` is extremal in `crystal hlam`. -/
theorem isExtremal_demazureSet (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup) :
    (crystal hlam).IsExtremal (crystalDemazureSet (P := P) (b := b) lam w) :=
  fun i ↦ hasDemazureStringProp_demazureSet hlam i w

/-- Every Schubert crystal subset `schubertCrystalSet lam gens` is extremal in `crystal hlam`. -/
theorem isExtremal_schubertCrystalSet (hlam : lam ∈ P.dominantChamber b)
    (gens : Set P.weylGroup) :
    (crystal hlam).IsExtremal (schubertCrystalSet (P := P) (b := b) lam gens) :=
  fun i ↦ hasDemazureStringProp_schubertCrystalSet hlam i gens

/-- Every nonempty extremal subset of `crystal hlam` contains `straight lam`. -/
theorem IsExtremal.straight_mem {hlam : lam ∈ P.dominantChamber b}
    {X : Set (LSPath P b lam)} (hX : (crystal hlam).IsExtremal X) (hne : X.Nonempty) :
    straight lam ∈ X := by
  have := P.flip_isReduced; have := LSPath.finite hlam
  obtain ⟨π, hπ⟩ := hne
  obtain ⟨w, y, hwy, hy⟩ := (crystal hlam).exists_eWord_eq_some_highest π
  rw [← hX.raiseClosure_eq_self]
  exact ((crystal hlam).mem_raiseClosure_iff).mpr
    ⟨π, hπ, w, ((forall_crystal_e_eq_none_iff hlam y).mp hy) ▸ hwy⟩

/-- Every nonempty extremal subset `X` of `crystal hlam` induces a connected subgraph of
`(crystal hlam).graph`. -/
theorem IsExtremal.connected_induced_graph {hlam : lam ∈ P.dominantChamber b}
    {X : Set (LSPath P b lam)} (hX : (crystal hlam).IsExtremal X) (hne : X.Nonempty) :
    ((crystal hlam).graph.induce X).Connected := by
  have := P.flip_isReduced; have := LSPath.finite hlam
  let s : X := ⟨straight lam, IsExtremal.straight_mem hX hne⟩
  have hreach : ∀ u : X, ((crystal hlam).graph.induce X).Reachable u s := fun u ↦ by
    obtain ⟨w, y, hwy, hy⟩ := (crystal hlam).exists_eWord_eq_some_highest u.1
    rw [(forall_crystal_e_eq_none_iff hlam y).mp hy] at hwy
    induction w generalizing u with
    | nil =>
      rw [NormalCrystal.eWord_nil, Option.some.injEq] at hwy
      exact (Subtype.ext hwy : u = s) ▸ SimpleGraph.Reachable.refl _
    | cons i w ih =>
      rw [NormalCrystal.eWord_cons, Option.bind_eq_some_iff] at hwy
      obtain ⟨z, hz, hzw⟩ := hwy
      let z' : X := ⟨z, hX.e_closed u.2 hz⟩
      have hadj : ((crystal hlam).graph.induce X).Adj u z' :=
        (crystal hlam).graph_adj_of_e_eq_some hz
      exact hadj.reachable.trans (ih z' hzw)
  exact { preconnected := fun a b ↦ (hreach a).trans (hreach b).symm, nonempty := ⟨s⟩ }

/-- Every extremal subset of `crystal hlam` equals the raising closure of its lowest-weight
elements. -/
theorem IsExtremal.eq_raiseClosure_lowestWeightSet {hlam : lam ∈ P.dominantChamber b}
    {X : Set (LSPath P b lam)} (hX : (crystal hlam).IsExtremal X) :
    X = (crystal hlam).raiseClosure ((crystal hlam).lowestWeightSet X) := by
  have := P.flip_isReduced; have := LSPath.finite hlam
  exact NormalCrystal.IsExtremal.eq_raiseClosure_lowestWeightSet hX

private theorem toLinearMap_root_twoWeylVector (i : b.support) :
    P.toLinearMap (P.root i) (twoWeylVector P.flip b.flip) = 2 := by
  have := P.flip_isReduced
  simpa only [RootPairing.coroot', RootPairing.flip_toLinearMap, RootPairing.flip_coroot,
    LinearMap.flip_apply] using coroot'_twoWeylVector P.flip b.flip i.prop

private theorem toLinearMap_sum_map_root_twoWeylVector :
    ∀ ω : List b.support,
      P.toLinearMap ((ω.map fun i : b.support ↦ P.root i).sum) (twoWeylVector P.flip b.flip) =
        2 * (ω.length : ℤ)
  | [] => by simp
  | i :: ω => by
    rw [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply,
      toLinearMap_root_twoWeylVector i, toLinearMap_sum_map_root_twoWeylVector ω, List.length_cons]
    push_cast; ring

/-- **Armon's single-generator extremal path theorem**: if an extremal subset `X` of `crystal hlam`
is generated under raising by a single element `x`, i.e. `X = (crystal hlam).raiseClosure {x}`,
then `x = extremalPath lam w` for a minimal coset representative `w` (namely `w = rightKey x`). -/
theorem IsExtremal.exists_extremalPath_of_eq_raiseClosure_singleton
    {hlam : lam ∈ P.dominantChamber b} {X : Set (LSPath P b lam)} {x : LSPath P b lam}
    (hX : (crystal hlam).IsExtremal X) (hXeq : X = (crystal hlam).raiseClosure {x}) :
    ∃ w : P.weylGroup,
      (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w ∧
        x = extremalPath (P := P) (b := b) lam w := by
  have hxX : x ∈ X := hXeq ▸ (crystal hlam).subset_raiseClosure {x} rfl
  have hstr_mem : straight lam ∈ X := IsExtremal.straight_mem hX ⟨x, hxX⟩
  have H_fWord : ∀ {w : List b.support} {a c : LSPath P b lam},
      (crystal hlam).fWord w a = some c →
      P.toLinearMap ((crystal hlam).wt a - (crystal hlam).wt c) (twoWeylVector P.flip b.flip) =
        2 * (w.length : ℤ) := fun h ↦ by
    rw [(crystal hlam).wt_of_fWord_eq_some h, sub_sub_cancel]
    exact toLinearMap_sum_map_root_twoWeylVector _
  have H_tail : ∀ {i : b.support} {a : LSPath P b lam},
      P.toLinearMap ((crystal hlam).wt a -
          (crystal hlam).wt ((crystal hlam).stringTail i a)) (twoWeylVector P.flip b.flip) =
        2 * ((crystal hlam).φ i a : ℤ) := fun {i a} ↦ by
    rw [(crystal hlam).wt_stringTail i a, sub_sub_cancel, ← Nat.cast_smul_eq_nsmul ℤ, map_zsmul,
      LinearMap.smul_apply, toLinearMap_root_twoWeylVector i, smul_eq_mul, mul_comm]
  have step_aux : ∀ n : ℕ, ∀ (u : P.weylGroup) (w : List b.support), w.length = n →
      extremalPath (P := P) (b := b) lam u ∈ X →
      (crystal hlam).fWord w (extremalPath (P := P) (b := b) lam u) = some x →
      ∃ v : P.weylGroup, x = extremalPath (P := P) (b := b) lam v := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro u w rfl huX hwu
      cases w with
      | nil => rw [NormalCrystal.fWord_nil, Option.some.injEq] at hwu; exact ⟨u, hwu.symm⟩
      | cons i w' =>
        rw [NormalCrystal.fWord_cons, Option.bind_eq_some_iff] at hwu
        obtain ⟨z, hfz, hzw'⟩ := hwu
        have hzX : z ∈ X := hXeq ▸ ((crystal hlam).mem_raiseClosure_iff_exists_fWord).mpr
          ⟨x, rfl, w', hzw'⟩
        have hφ_pos : 1 ≤ (crystal hlam).φ i (extremalPath (P := P) (b := b) lam u) := by
          by_contra h0
          exact Option.some_ne_none _ (hfz.symm.trans ((crystal hlam).φ_eq_zero_iff.mp (by omega)))
        have htail_eq : (crystal hlam).stringTail i (extremalPath (P := P) (b := b) lam u) =
            extremalPath (P := P) (b := b) lam ((weylCoxeterSystem P b).simple i * u) :=
          Option.some.inj (((crystal hlam).fIter_φ_eq_some_stringTail i _).symm.trans
            (crystal_e_and_fIter_φ_extremalPath_of_one_le_φ hlam hφ_pos).2)
        have hnext_mem :
            extremalPath (P := P) (b := b) lam ((weylCoxeterSystem P b).simple i * u) ∈ X :=
          htail_eq ▸ hX.stringTail_mem_of_f_eq_some huX hfz hzX
        have hnext_raise := hnext_mem
        rw [hXeq, (crystal hlam).mem_raiseClosure_iff_exists_fWord] at hnext_raise
        obtain ⟨x₀, hx₀, w'', hw''⟩ := hnext_raise
        rw [Set.mem_singleton_iff] at hx₀; rw [hx₀] at hw''
        have hw_full : (crystal hlam).fWord (i :: w')
            (extremalPath (P := P) (b := b) lam u) = some x := by
          rw [NormalCrystal.fWord_cons, hfz, Option.bind_some, hzw']
        have hsum : (2 : ℤ) * ((i :: w').length : ℤ) =
            2 * ((crystal hlam).φ i (extremalPath (P := P) (b := b) lam u) : ℤ) +
              2 * (w''.length : ℤ) := by
          rw [← H_fWord hw_full, ← H_tail, htail_eq, ← H_fWord hw'',
            ← LinearMap.add_apply, ← map_add, sub_add_sub_cancel]
        have hlt : w''.length < (i :: w').length := by
          rw [List.length_cons] at hsum ⊢; push_cast at hsum; omega
        exact ih w''.length hlt ((weylCoxeterSystem P b).simple i * u) w'' rfl hnext_mem hw''
  have hstr_raise := hstr_mem
  rw [hXeq, (crystal hlam).mem_raiseClosure_iff_exists_fWord] at hstr_raise
  obtain ⟨x₀, hx₀, w₀, hw₀⟩ := hstr_raise
  rw [Set.mem_singleton_iff] at hx₀; rw [hx₀] at hw₀
  rw [← extremalPath_one (P := P) (b := b) lam] at hw₀
  obtain ⟨v, hv⟩ := step_aux w₀.length 1 w₀ rfl
    ((extremalPath_one (P := P) (b := b) lam).symm ▸ hstr_mem) hw₀
  refine ⟨rightKey x, isMinimalCosetRep_rightKey x, ?_⟩
  rw [hv, rightKey_extremalPath]
  exact extremalPath_eq_of_smul_eq hlam (by
    have := P.flip_isReduced
    exact ((inv_mul_mem_parabolic_wallIndices_iff hlam).mp
      ((weylCoxeterSystem P b).inv_mul_minimalCosetRep_mem (P.wallIndices b lam) v)).symm)

/-- **Single-generator extremal character rigidity**: if `X` is extremal with
`X = (crystal hlam).raiseClosure {x}` and `Y` is extremal with equal character
`crystalSetCharacter hlam X = crystalSetCharacter hlam Y`, then `X = Y`. -/
theorem IsExtremal.eq_of_eq_raiseClosure_singleton_of_crystalSetCharacter_eq
    {hlam : lam ∈ P.dominantChamber b} {X Y : Set (LSPath P b lam)} {x : LSPath P b lam}
    (hX : (crystal hlam).IsExtremal X) (hXeq : X = (crystal hlam).raiseClosure {x})
    (hY : (crystal hlam).IsExtremal Y)
    (hch : crystalSetCharacter hlam X = crystalSetCharacter hlam Y) : X = Y := by
  obtain ⟨w, -, hxw⟩ := IsExtremal.exists_extremalPath_of_eq_raiseClosure_singleton hX hXeq
  have hxX : x ∈ X := hXeq ▸ (crystal hlam).subset_raiseClosure {x} rfl
  have hcardX : 0 < Nat.card {π : LSPath P b lam // π ∈ X ∧ (crystal hlam).wt π = w • lam} := by
    have := P.flip_isReduced; have := LSPath.finite hlam
    exact @Nat.card_pos _ ⟨⟨x, hxX, hxw ▸ crystal_wt_extremalPath hlam w⟩⟩ _
  have hcoeff : (crystalSetCharacter hlam Y).coeff (w • lam) =
      (crystalSetCharacter hlam X).coeff (w • lam) := by rw [hch]
  rw [coeff_crystalSetCharacter, coeff_crystalSetCharacter] at hcoeff
  have hneY : Nonempty {π : LSPath P b lam // π ∈ Y ∧ (crystal hlam).wt π = w • lam} := by
    have := P.flip_isReduced; have := LSPath.finite hlam
    by_contra hne
    have h0 : Nat.card {π : LSPath P b lam // π ∈ Y ∧ (crystal hlam).wt π = w • lam} = 0 :=
      Finite.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    omega
  obtain ⟨⟨π, hπY, hπwt⟩⟩ := hneY
  have hxY : x ∈ Y := by rw [crystal_wt_eq_smul_iff hlam] at hπwt; rwa [hxw, ← hπwt]
  have hsub : X ⊆ Y := by
    rw [hXeq, ← hY.raiseClosure_eq_self]
    exact (crystal hlam).raiseClosure_mono (Set.singleton_subset_iff.mpr hxY)
  exact eq_of_subset_of_crystalSetCharacter_eq hlam hsub hch

end LSExtremal

section Witnesses

private lemma typeA1SimpleRoot_root_ls :
    (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).root NormalCrystal.typeA1SimpleRoot =
      fun _ ↦ 2 := by
  ext k; fin_cases k
  rw [NormalCrystal.typeA1SimpleRoot_def, TauCeti.DynkinType.root_typeASimpleIndex]; decide

private lemma typeA1SimpleRoot_coroot_ls (w : Fin 1 → ℤ) :
    (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).toLinearMap w
      ((TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot
        NormalCrystal.typeA1SimpleRoot) = w 0 := by
  rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
    NormalCrystal.typeA1SimpleRoot_def, TauCeti.DynkinType.coroot_typeASimpleIndex,
    dotProduct_single, mul_one]

private lemma typeA1_weylGroup_eq_one_or_simple
    (w : (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).weylGroup) :
    w = 1 ∨ w = (weylCoxeterSystem (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
      (TauCeti.DynkinType.typeASimplyConnectedBase 1)).simple NormalCrystal.typeA1SimpleRoot := by
  let cs := weylCoxeterSystem (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
    (TauCeti.DynkinType.typeASimplyConnectedBase 1)
  obtain ⟨ω, hωred, hωprod⟩ := cs.exists_isReduced w
  rcases ω with _ | ⟨j, _ | ⟨k, l⟩⟩
  · exact .inl (by rwa [cs.wordProd_nil] at hωprod)
  · exact .inr (by rwa [NormalCrystal.eq_typeA1SimpleRoot j, cs.wordProd_singleton] at hωprod)
  · have hlen := hωred.eq
    rw [NormalCrystal.eq_typeA1SimpleRoot j, NormalCrystal.eq_typeA1SimpleRoot k,
      cs.wordProd_cons, cs.wordProd_cons, cs.simple_mul_simple_cancel_left] at hlen
    have hle := cs.length_wordProd_le l; simp only [List.length_cons] at hlen; omega

/-- Non-vacuity and sharpness witnesses for `atomicWordOp` on simply connected type `A₁` LS paths:
at `2 ω₁`, `atomicWordOp [α₀] {straight} = crystalDemazureAtom (2 ω₁) s₀`, whereas at singular
weight `0` it vanishes. -/
theorem atomicWordOp_witness_typeA1 :
    let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
    let b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
    let s₀ := (weylCoxeterSystem P₁ b₁).simple NormalCrystal.typeA1SimpleRoot
    (crystal typeA1_two_mem_dominantChamber).atomicWordOp [NormalCrystal.typeA1SimpleRoot]
        {straight (Pi.single 0 2)} =
      crystalDemazureAtom (P := P₁) (b := b₁) (Pi.single 0 2) s₀ ∧
    (crystal (P₁.zero_mem_dominantChamber b₁)).atomicWordOp [NormalCrystal.typeA1SimpleRoot]
        {straight (0 : Fin 1 → ℤ)} = ∅ := by
  dsimp only
  let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
  let b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
  let cs := weylCoxeterSystem P₁ b₁
  let s₀ := cs.simple NormalCrystal.typeA1SimpleRoot
  have hnil : cs.IsReduced [] := by
    obtain ⟨ω, hω, h1⟩ := cs.exists_isReduced (1 : P₁.weylGroup)
    have hlen : ω.length = 0 := by rw [← hω.eq, ← h1, cs.length_one]
    rwa [List.length_eq_zero_iff.mp hlen] at hω
  have hred : cs.IsReduced [NormalCrystal.typeA1SimpleRoot] :=
    cs.isReduced_cons_of_not_isLeftDescent (cs.not_isLeftDescent_one _) hnil cs.wordProd_nil
  have hc2 : P₁.coroot' NormalCrystal.typeA1SimpleRoot (Pi.single 0 2 : Fin 1 → ℤ) ≠ 0 := by
    change P₁.toLinearMap (Pi.single 0 2) (P₁.coroot NormalCrystal.typeA1SimpleRoot) ≠ 0
    rw [typeA1SimpleRoot_coroot_ls]; simp
  have hmin2 : cs.IsMinimalCosetRep (P₁.wallIndices b₁ (Pi.single 0 2)) s₀ :=
    (minimalCosetRepCovBy_one_simple_of_coroot'_ne_zero hc2).isMinimalCosetRep_right
  refine ⟨atomicWordOp_singleton_straight typeA1_two_mem_dominantChamber hmin2 hred
      (cs.wordProd_singleton _), ?_⟩
  refine atomicWordOp_singleton_straight_eq_empty_of_not_isMinimalCosetRep
    (P₁.zero_mem_dominantChamber b₁) hred fun hmin0 ↦ ?_
  rw [cs.wordProd_singleton] at hmin0
  have := P₁.flip_isReduced
  exact cs.simple_ne_one NormalCrystal.typeA1SimpleRoot <| eq_of_isMinimalCosetRep_of_smul_eq
    (P₁.zero_mem_dominantChamber b₁) hmin0 (cs.isMinimalCosetRep_one _) (by simp)

/-- Positive and negative witnesses for `IsExtremal` on simply connected type `A₁` LS paths:
`crystalDemazureSet (2 ω₁) s₀` is extremal, whereas `{typeA1HalfPath}` is not. -/
theorem isExtremal_witness_typeA1 :
    let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
    let b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
    let s₀ := (weylCoxeterSystem P₁ b₁).simple NormalCrystal.typeA1SimpleRoot
    (crystal typeA1_two_mem_dominantChamber).IsExtremal
        (crystalDemazureSet (P := P₁) (b := b₁) (Pi.single 0 2) s₀) ∧
      ¬ (crystal typeA1_two_mem_dominantChamber).IsExtremal {typeA1HalfPath} := by
  refine ⟨isExtremal_demazureSet typeA1_two_mem_dominantChamber _, fun h ↦ ?_⟩
  have hstr := IsExtremal.straight_mem h (Set.singleton_nonempty _)
  rw [Set.mem_singleton_iff] at hstr
  have hlen := congrArg LSPath.length hstr
  simp at hlen

/-- Positive and negative atom-positivity witnesses in simply connected type `A₁` at `2 ω₁`:
1. `crystalDemazureAtom (2 ω₁) s₀` is strongly (hence weakly) atom-positive;
2. `{π₀}` (for the lowered path `π₀ = f₀(straight (2 ω₁))` of weight `0`) is weakly atom-positive
   yet not strongly atom-positive;
3. `{extremalPath (2 ω₁) s₀}` is not even weakly atom-positive. -/
theorem atomPositive_witness_typeA1 :
    let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
    let b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
    let s₀ := (weylCoxeterSystem P₁ b₁).simple NormalCrystal.typeA1SimpleRoot
    IsStronglyAtomPositive (P := P₁) (b := b₁) (Pi.single 0 2)
        (crystalDemazureAtom (P := P₁) (b := b₁) (Pi.single 0 2) s₀) ∧
      (∃ S : Set (LSPath P₁ b₁ (Pi.single 0 2)),
        IsWeaklyAtomPositive typeA1_two_mem_dominantChamber S ∧
          ¬ IsStronglyAtomPositive (P := P₁) (b := b₁) (Pi.single 0 2) S) ∧
      ¬ IsWeaklyAtomPositive typeA1_two_mem_dominantChamber
        {extremalPath (P := P₁) (b := b₁) (Pi.single 0 2) s₀} := by
  dsimp only
  let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
  let b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
  let cs := weylCoxeterSystem P₁ b₁
  let s₀ := cs.simple NormalCrystal.typeA1SimpleRoot
  have h2 := typeA1_two_mem_dominantChamber
  have h0 := P₁.zero_mem_dominantChamber b₁
  have hε0 : (crystal h2).ε NormalCrystal.typeA1SimpleRoot (straight (Pi.single 0 2)) = 0 :=
    (crystal h2).ε_eq_zero_iff.mpr ((forall_crystal_e_eq_none_iff h2 _).mpr rfl _)
  have hφ2 : (crystal h2).φ NormalCrystal.typeA1SimpleRoot (straight (Pi.single 0 2)) = 2 := by
    have hsub := (crystal h2).φ_sub_ε NormalCrystal.typeA1SimpleRoot (straight (Pi.single 0 2))
    rw [hε0, Nat.cast_zero, sub_zero, crystal_wt_straight, typeA1SimpleRoot_coroot_ls] at hsub
    simp only [Pi.single_eq_same] at hsub; omega
  obtain ⟨π₀, hπ₀⟩ := Option.isSome_iff_exists.mp
    (((crystal h2).isSome_fIter_iff (i := NormalCrystal.typeA1SimpleRoot) (n := 1)
      (x := straight (Pi.single 0 2))).mpr (by rw [hφ2]; decide))
  rw [NormalCrystal.fIter_one] at hπ₀
  have hwt_pi0 : (crystal h2).wt π₀ = 0 := by
    rw [(crystal h2).wt_of_f_eq_some hπ₀, crystal_wt_straight, typeA1SimpleRoot_root_ls]
    ext k; fin_cases k; simp
  have hπ₀_atom : π₀ ∈ crystalDemazureAtom (P := P₁) (b := b₁) (Pi.single 0 2) s₀ := by
    have hsat := stringSaturate_crystalDemazureAtom_eq_union h2 1
      (cs.not_isLeftDescent_one NormalCrystal.typeA1SimpleRoot)
    rw [mul_one, crystalDemazureAtom_one] at hsat
    have hmem : π₀ ∈ (crystal h2).stringSaturate NormalCrystal.typeA1SimpleRoot
        {straight (Pi.single 0 2)} := ((crystal h2).mem_stringSaturate_iff).mpr
      ⟨straight (Pi.single 0 2), rfl, 1, by rw [NormalCrystal.fIter_one]; exact hπ₀⟩
    rw [hsat] at hmem
    rcases hmem with heq | hatom
    · exact False.elim ((crystal h2).f_ne_some_self ((Set.mem_singleton_iff.mp heq) ▸ hπ₀))
    · exact hatom
  have hs0_smul : s₀ • (Pi.single 0 2 : Fin 1 → ℤ) = -(Pi.single 0 2 : Fin 1 → ℤ) := by
    have hs0' := simple_mul_smul_eq_reflection (P := P₁) (b := b₁) (lam := Pi.single 0 2)
      NormalCrystal.typeA1SimpleRoot 1
    rw [mul_one, one_smul] at hs0'
    rw [hs0', P₁.reflection_apply,
      show P₁.coroot' NormalCrystal.typeA1SimpleRoot (Pi.single 0 2 : Fin 1 → ℤ) =
        (Pi.single 0 2 : Fin 1 → ℤ) 0 from typeA1SimpleRoot_coroot_ls _,
      typeA1SimpleRoot_root_ls]
    ext m; fin_cases m; simp
  refine ⟨isStronglyAtomPositive_crystalDemazureAtom _ s₀, ⟨{π₀}, ⟨1, fun _ ↦ 0, fun _ ↦ h0,
      fun _ ↦ 1, fun _ ↦ cs.isMinimalCosetRep_one _, ?_⟩, ?_⟩, ?_⟩
  · simp [crystalSetCharacter_singleton, hwt_pi0, crystalDemazureAtom_one, crystal_wt_straight]
  · intro hs; rw [isStronglyAtomPositive_iff_rightKey] at hs
    have hkey : rightKey (extremalPath (P := P₁) (b := b₁) (Pi.single 0 2) s₀) = rightKey π₀ := by
      rw [mem_crystalDemazureAtom_iff_rightKey] at hπ₀_atom
      rw [hπ₀_atom, ← mem_crystalDemazureAtom_iff_rightKey]
      exact crystalDemazureAtom_witness_typeA1.1
    have hwt := congrArg (crystal h2).wt (Set.mem_singleton_iff.mp (hs (Set.mem_singleton π₀) hkey))
    rw [crystal_wt_extremalPath, hs0_smul, hwt_pi0] at hwt
    have h0' := congrFun hwt 0; simp at h0'
  · rintro ⟨k, ν, hν, w, hw, hch⟩
    have hk_pos : 0 < k := by
      by_contra h0k; obtain rfl : k = 0 := by omega
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hch
      have hc := congrArg (fun f : AddMonoidAlgebra ℤ (Fin 1 → ℤ) ↦ f.coeff (s₀ • Pi.single 0 2))
        hch
      rw [crystalSetCharacter_singleton, crystal_wt_extremalPath, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.single_eq_same] at hc
      omega
    let j₀ : Fin k := ⟨0, hk_pos⟩
    have hcoeff_ge : ∀ (j : Fin k) (μ : Fin 1 → ℤ),
        1 ≤ (crystalSetCharacter (hν j)
          (crystalDemazureAtom (P := P₁) (b := b₁) (ν j) (w j))).coeff μ →
        1 ≤ (crystalSetCharacter h2
          {extremalPath (P := P₁) (b := b₁) (Pi.single 0 2) s₀}).coeff μ := by
      intro j μ hle
      rw [hch, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine hle.trans (Finset.single_le_sum (f := fun r ↦
        (crystalSetCharacter (hν r)
          (crystalDemazureAtom (P := P₁) (b := b₁) (ν r) (w r))).coeff μ)
        (fun r _ ↦ ?_) (Finset.mem_univ j))
      change 0 ≤ (crystalSetCharacter (hν r) _).coeff _
      rw [coeff_crystalSetCharacter]; exact Nat.cast_nonneg _
    have hcoeff_card : ∀ {μ : Fin 1 → ℤ} (hμ : μ ∈ P₁.dominantChamber b₁)
        {S : Set (LSPath P₁ b₁ μ)} {π : LSPath P₁ b₁ μ}, π ∈ S →
        1 ≤ (crystalSetCharacter hμ S).coeff ((crystal hμ).wt π) := by
      intro μ hμ S π hπ
      rw [coeff_crystalSetCharacter]
      have := P₁.flip_isReduced; have := LSPath.finite hμ
      exact_mod_cast @Nat.card_pos {η : LSPath P₁ b₁ μ // η ∈ S ∧
        (crystal hμ).wt η = (crystal hμ).wt π} ⟨⟨π, hπ, rfl⟩⟩ _
    have hcoeff_j₀ := crystal_wt_extremalPath (hν j₀) (w j₀) ▸
      hcoeff_card (hν j₀) (extremalPath_mem_crystalDemazureAtom (hw j₀))
    have hcoeff_sum := hcoeff_ge j₀ ((w j₀) • (ν j₀)) hcoeff_j₀
    rw [crystalSetCharacter_singleton, crystal_wt_extremalPath, AddMonoidAlgebra.coeff_single]
      at hcoeff_sum
    have hwt_eq : (w j₀) • (ν j₀) = s₀ • (Pi.single 0 2 : Fin 1 → ℤ) := by
      by_contra hne; simp [hne] at hcoeff_sum
    rcases typeA1_weylGroup_eq_one_or_simple (w j₀) with hw1 | hws
    · have hν0_nonneg : 0 ≤ ν j₀ 0 := by
        have hm := (mem_dominantChamber P₁ b₁ (ν j₀)).mp (hν j₀)
          NormalCrystal.typeA1SimpleRoot.1 NormalCrystal.typeA1SimpleRoot.2
        change 0 ≤ P₁.toLinearMap (ν j₀) (P₁.coroot NormalCrystal.typeA1SimpleRoot) at hm
        rwa [typeA1SimpleRoot_coroot_ls] at hm
      rw [hw1, one_smul, hs0_smul] at hwt_eq
      have h0neg := congrFun hwt_eq 0; simp only [Pi.neg_apply, Pi.single_eq_same] at h0neg; omega
    · have hνj₀_eq : ν j₀ = Pi.single 0 2 := by
        rw [hws] at hwt_eq
        have hinv := congrArg (s₀ • ·) hwt_eq
        rw [← mul_smul, cs.simple_mul_simple_self NormalCrystal.typeA1SimpleRoot, one_smul,
          hs0_smul, smul_neg, hs0_smul, neg_neg] at hinv
        exact hinv
      have h0_j₀ : ∀ {μ : Fin 1 → ℤ} (hμ : μ ∈ P₁.dominantChamber b₁) {u : P₁.weylGroup},
          μ = Pi.single 0 2 → u = s₀ →
          1 ≤ (crystalSetCharacter hμ (crystalDemazureAtom (P := P₁) (b := b₁) μ u)).coeff 0 := by
        rintro μ hμ u rfl rfl; exact hwt_pi0 ▸ hcoeff_card hμ hπ₀_atom
      have h0_rhs := hcoeff_ge j₀ 0 (h0_j₀ (hν j₀) hνj₀_eq hws)
      have hne0 : s₀ • (Pi.single 0 2 : Fin 1 → ℤ) ≠ 0 := by
        rw [hs0_smul]; intro h; have h0' := congrFun h 0; simp at h0'
      rw [crystalSetCharacter_singleton, crystal_wt_extremalPath, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne hne0.symm] at h0_rhs
      omega

end Witnesses

end TauCeti.LSPath
