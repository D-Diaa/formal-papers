module

public import PaperLib.Order.Ladder.Defs
public import Mathlib.Order.Ideal
public import Mathlib.Order.PFilter

import Mathlib.Order.Bounds.OrderIso

/-!
# Ladder Completions, Ideals, Filters, and Finite Bridges

This module constructs complete lattices from ladder joins and ladder-filtered suprema
(`Order.completeLatticeOfHasLadderSupOfHasLadderFilteredSup`), develops ladder ideals and filters
(`Order.IsLadderIdeal`, `Order.IsLadderFilter`, `Order.LadderIdeal`, `Order.LadderFilter`),
proves the universal property of the `α`-ideal completion (`Order.LadderIdeal.liftEquiv`),
establishes closure of `Order.LadderIdeal` under joins and meets and of `Order.LadderFilter` under
filtered suprema and dual filtered infima, and bridges `Order.Ladder.finite` to `Order.Ideal` and
`Order.PFilter`.

## Main declarations

- `Order.completeLatticeOfHasLadderSupOfHasLadderFilteredSup`: complete lattice instance on a poset
  having `β`-joins and `β`-filtered suprema.
- `Order.IsLadderIdeal`, `Order.IsLadderFilter`, `Order.LadderIdeal`, `Order.LadderFilter`:
  `α`-ideals and `α`-filters on a preorder `P`, with principal embeddings
  `Order.LadderIdeal.principal`, `Order.LadderIdeal.principalHom`, and
  `Order.LadderFilter.principal`.
- `Order.hasLadderFilteredSup_ladderIdeal`, `Order.LadderIdeal.lift`,
  `Order.LadderIdeal.liftEquiv`, `Order.hasLadderSup_ladderIdeal_of_le`,
  `Order.hasLadderInf_ladderIdeal`: `α`-filtered completeness, universal property, and joins/meets
  of ladder ideals.
- `Order.LadderFilter.orderIsoIdealDual`, `Order.hasLadderFilteredSup_ladderFilter`,
  `Order.hasLadderFilteredInf_ladderFilter_dual`: duality with ideals and filtered completeness of
  ladder filters.
- `Order.isLadderFilteredOn_finite_iff`, `Order.isLadderIdeal_finite_iff_isIdeal`,
  `Order.isLadderFilter_finite_iff_isPFilter`, `Order.ladderIdealFiniteOrderIso`,
  `Order.ladderFilterFiniteOrderIso`: identification of `Order.Ladder.finite` filtered subsets,
  ideals, and filters with directedness, `Order.Ideal`, and `Order.PFilter`.
-/

@[expose] public section

namespace Order

universe u

/-! ### Complete Lattices from Ladder Joins and Filtered Suprema -/

/-- A poset `P` having both `β`-joins and `β`-filtered suprema is a complete lattice, with `sSup S`
constructed as the `β`-filtered supremum of all `β`-joins of `β`-small subsets of `S`. -/
@[instance_reducible]
noncomputable def completeLatticeOfHasLadderSupOfHasLadderFilteredSup (β : Ladder.{u})
    (P : Type u) [PartialOrder P] (hSup : HasLadderSup β P) (hFilt : HasLadderFilteredSup β P) :
    CompleteLattice P := by
  classical
  have hD_all : ∀ S : Set P,
      IsLadderFilteredOn β {u : P | ∃ T : Set P, β.Mem ↥T ∧ T ⊆ S ∧ IsLUB T u} := by
    intro S A hA g hg
    choose T hTβ hTS hTlub using hg
    let Ttot : Set P := ⋃ a : A, T a
    have hTtotβ : β.Mem ↥Ttot := by
      refine β.mem_of_surjective
        (f := fun p : Σ a : A, ↥(T a) ↦ ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩)
        (fun x ↦ ?_) (β.mem_sigma hA hTβ)
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp x.2
      exact ⟨⟨a, ⟨x.1, ha⟩⟩, rfl⟩
    have hTtotS : Ttot ⊆ S := Set.iUnion_subset hTS
    let w := ladderSup β hSup hTtotβ (Subtype.val : ↥Ttot → P)
    have hw : IsLUB Ttot w := by
      simpa [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
        isLUB_ladderSup hSup hTtotβ (Subtype.val : ↥Ttot → P)
    refine ⟨w, ⟨Ttot, hTtotβ, hTtotS, hw⟩, fun a ↦ ?_⟩
    exact (hTlub a).2 fun x hx ↦ hw.1 (Set.mem_iUnion.mpr ⟨a, hx⟩)
  let sSupFn : Set P → P := fun S ↦
    ((hasLadderFilteredSup_iff_set.mp hFilt)
      {u : P | ∃ T : Set P, β.Mem ↥T ∧ T ⊆ S ∧ IsLUB T u} (hD_all S)).choose
  let _ : SupSet P := ⟨sSupFn⟩
  refine completeLatticeOfSup P fun S ↦ ?_
  let D : Set P := {u : P | ∃ T : Set P, β.Mem ↥T ∧ T ⊆ S ∧ IsLUB T u}
  have hDlub : IsLUB D (sSup S) :=
    ((hasLadderFilteredSup_iff_set.mp hFilt) D (hD_all S)).choose_spec
  refine ⟨fun s hs ↦ hDlub.1 ?_, fun b hb ↦ hDlub.2 ?_⟩
  · refine ⟨{s}, ?_, Set.singleton_subset_iff.mpr hs, isLUB_singleton⟩
    exact β.mem_unique
  · rintro u ⟨T, _, hTS, hTlub⟩
    exact hTlub.2 fun t ht ↦ hb (hTS ht)

/-! ### Ladder Ideals and Filters -/

section IdealsAndFilters

/-- A subset `I` of a preorder `P` is an *`α`-ideal* if it is a lower set and `α`-filtered. -/
def IsLadderIdeal (α : Ladder.{u}) {P : Type u} [Preorder P] (I : Set P) : Prop :=
  IsLowerSet I ∧ IsLadderFilteredOn α I

/-- Unfolding equation for `Order.IsLadderIdeal`. -/
theorem isLadderIdeal_def (α : Ladder.{u}) {P : Type u} [Preorder P] (I : Set P) :
    IsLadderIdeal α I = (IsLowerSet I ∧ IsLadderFilteredOn α I) := rfl

/-- Characterization of `Order.IsLadderIdeal`. -/
@[simp, grind =]
theorem isLadderIdeal_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {I : Set P} :
    IsLadderIdeal α I ↔ IsLowerSet I ∧ IsLadderFilteredOn α I := Iff.rfl

/-- A subset `F` of a preorder `P` is an *`α`-filter* if it is an upper set and `α`-filtered in
`Pᵒᵈ`. -/
def IsLadderFilter (α : Ladder.{u}) {P : Type u} [Preorder P] (F : Set P) : Prop :=
  IsUpperSet F ∧ IsLadderFilteredOn α (OrderDual.ofDual ⁻¹' F)

/-- Unfolding equation for `Order.IsLadderFilter`. -/
theorem isLadderFilter_def (α : Ladder.{u}) {P : Type u} [Preorder P] (F : Set P) :
    IsLadderFilter α F = (IsUpperSet F ∧ IsLadderFilteredOn α (OrderDual.ofDual ⁻¹' F)) := rfl

/-- Characterization of `Order.IsLadderFilter`. -/
@[simp, grind =]
theorem isLadderFilter_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {F : Set P} :
    IsLadderFilter α F ↔ IsUpperSet F ∧ IsLadderFilteredOn α (OrderDual.ofDual ⁻¹' F) := Iff.rfl

/-- Bundled `α`-ideals of a preorder `P`, ordered by subset inclusion. -/
structure LadderIdeal (α : Ladder.{u}) (P : Type u) [Preorder P] : Type u where
  /-- The underlying set of the `α`-ideal. -/
  carrier : Set P
  /-- Proof that `carrier` is downward closed. -/
  isLowerSet' : IsLowerSet carrier
  /-- Proof that `carrier` is `α`-filtered. -/
  isLadderFilteredOn' : IsLadderFilteredOn α carrier

namespace LadderIdeal

section Preorder

variable {α : Ladder.{u}} {P : Type u} [Preorder P]

instance : SetLike (LadderIdeal α P) P where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

instance : PartialOrder (LadderIdeal α P) := .ofSetLike (LadderIdeal α P)

@[ext]
theorem ext {I J : LadderIdeal α P} (h : (I : Set P) = J) : I = J := SetLike.ext' h

@[simp]
theorem carrier_eq_coe (I : LadderIdeal α P) : I.carrier = I := rfl

@[simp]
theorem coe_mk (s : Set P) (hs₁ : IsLowerSet s) (hs₂ : IsLadderFilteredOn α s) :
    ((⟨s, hs₁, hs₂⟩ : LadderIdeal α P) : Set P) = s := rfl

@[simp]
theorem mem_mk {s : Set P} {hs₁ : IsLowerSet s} {hs₂ : IsLadderFilteredOn α s} {x : P} :
    x ∈ (⟨s, hs₁, hs₂⟩ : LadderIdeal α P) ↔ x ∈ s := Iff.rfl

theorem le_iff {I J : LadderIdeal α P} : I ≤ J ↔ (I : Set P) ⊆ J := Iff.rfl

protected theorem isLowerSet (I : LadderIdeal α P) : IsLowerSet (I : Set P) := I.isLowerSet'

protected theorem isLadderFilteredOn (I : LadderIdeal α P) : IsLadderFilteredOn α (I : Set P) :=
  I.isLadderFilteredOn'

protected theorem isLadderFiltered (I : LadderIdeal α P) : IsLadderFiltered α ↥(I : Set P) :=
  IsLadderFilteredOn.isLadderFiltered I.isLadderFilteredOn

protected theorem isLadderIdeal (I : LadderIdeal α P) : IsLadderIdeal α (I : Set P) :=
  ⟨I.isLowerSet, I.isLadderFilteredOn⟩

/-- Construct a `LadderIdeal α P` from a set satisfying `IsLadderIdeal α s`. -/
def ofSet (s : Set P) (hs : IsLadderIdeal α s) : LadderIdeal α P := ⟨s, hs.1, hs.2⟩

@[simp]
theorem coe_ofSet (s : Set P) (hs : IsLadderIdeal α s) : (ofSet s hs : Set P) = s := rfl

@[simp]
theorem mem_ofSet {s : Set P} {hs : IsLadderIdeal α s} {x : P} : x ∈ ofSet s hs ↔ x ∈ s :=
  Iff.rfl

/-- The principal `α`-ideal `↓p = Set.Iic p`. -/
def principal (p : P) : LadderIdeal α P where
  carrier := Set.Iic p
  isLowerSet' := IsLowerSet.Iic p
  isLadderFilteredOn' _ _ hg := ⟨p, Set.mem_Iic.mpr le_rfl, fun j ↦ hg j⟩

@[simp]
theorem coe_principal (p : P) : (principal (α := α) p : Set P) = Set.Iic p := rfl

@[simp]
theorem mem_principal {p x : P} : x ∈ (principal (α := α) p : LadderIdeal α P) ↔ x ≤ p := Iff.rfl

@[simp]
theorem principal_le_iff {p : P} {I : LadderIdeal α P} : principal p ≤ I ↔ p ∈ I :=
  ⟨fun h ↦ h le_rfl, fun hp _ hx ↦ I.isLowerSet hx hp⟩

theorem principal_le_principal_iff {p q : P} :
    (principal (α := α) p : LadderIdeal α P) ≤ principal q ↔ p ≤ q :=
  principal_le_iff

/-- `α`-filtered union of an `α`-filtered diagram of `α`-ideals. -/
def filteredSup {I : Type u} [Preorder I] (hI : IsLadderFiltered α I)
    (f : I →o LadderIdeal α P) : LadderIdeal α P where
  carrier := ⋃ i : I, (f i : Set P)
  isLowerSet' := isLowerSet_iUnion fun i ↦ (f i).isLowerSet
  isLadderFilteredOn' := fun {J} hJ g hg ↦ by
    by_cases hJne : Nonempty J
    · have hex : ∀ j : J, ∃ i : I, g j ∈ f i := fun j ↦ Set.mem_iUnion.mp (hg j)
      choose idx hidx using hex
      obtain ⟨k, hk⟩ := hI.bddAbove hJ idx
      have hgfk : ∀ j : J, g j ∈ f k := fun j ↦ f.monotone (hk j) (hidx j)
      obtain ⟨u, huk, hu⟩ := (f k).isLadderFilteredOn hJ g hgfk
      exact ⟨u, Set.mem_iUnion.mpr ⟨k, huk⟩, hu⟩
    · rw [not_nonempty_iff] at hJne
      have hJemp : α.Mem PEmpty.{u + 1} := α.mem_of_equiv (Equiv.equivPEmpty J) hJ
      obtain ⟨i₀, _⟩ := hI.bddAbove hJemp PEmpty.elim
      obtain ⟨u, hui₀, hu⟩ := (f i₀).isLadderFilteredOn hJ g (fun j ↦ (hJne.false j).elim)
      exact ⟨u, Set.mem_iUnion.mpr ⟨i₀, hui₀⟩, hu⟩

@[simp]
theorem coe_filteredSup {I : Type u} [Preorder I] (hI : IsLadderFiltered α I)
    (f : I →o LadderIdeal α P) : (filteredSup hI f : Set P) = ⋃ i : I, (f i : Set P) := rfl

@[simp]
theorem mem_filteredSup {I : Type u} [Preorder I] (hI : IsLadderFiltered α I)
    (f : I →o LadderIdeal α P) {x : P} : x ∈ filteredSup hI f ↔ ∃ i : I, x ∈ f i :=
  Set.mem_iUnion

/-- `LadderIdeal.filteredSup` is the least upper bound of `Set.range f` in `LadderIdeal α P`. -/
theorem isLUB_filteredSup {I : Type u} [Preorder I] (hI : IsLadderFiltered α I)
    (f : I →o LadderIdeal α P) : IsLUB (Set.range f) (filteredSup hI f) := by
  refine ⟨?_, fun B hB x hx ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩ x hx
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact hB ⟨i, rfl⟩ hxi

end Preorder

/-- The principal `α`-ideal embedding `P →o LadderIdeal α P`. -/
def principalHom (α : Ladder.{u}) (P : Type u) [Preorder P] : P →o LadderIdeal α P where
  toFun := principal
  monotone' _ _ h := principal_le_principal_iff.mpr h

@[simp]
theorem coe_principalHom {α : Ladder.{u}} {P : Type u} [Preorder P] (p : P) :
    principalHom α P p = principal p := rfl

end LadderIdeal

/-- For any preorder `P`, `LadderIdeal α P` has `α`-filtered suprema (given by unions). -/
theorem hasLadderFilteredSup_ladderIdeal (α : Ladder.{u}) (P : Type u) [Preorder P] :
    HasLadderFilteredSup α (LadderIdeal α P) :=
  fun _ _ hI f ↦ ⟨LadderIdeal.filteredSup hI f, LadderIdeal.isLUB_filteredSup hI f⟩

namespace LadderIdeal

section UniversalProperty

variable {α : Ladder.{u}} {P Q : Type u} [Preorder P] [PartialOrder Q]

/-- Monotone extension `LadderIdeal α P →o Q` induced by `f : P →o Q` into a poset with
`α`-filtered suprema. -/
noncomputable def liftHom (hQ : HasLadderFilteredSup α Q) (f : P →o Q) :
    LadderIdeal α P →o Q where
  toFun I :=
    ladderFilteredSup α hQ I.isLadderFiltered
      (f.comp (OrderEmbedding.subtype (· ∈ (I : Set P))).toOrderHom)
  monotone' I J hIJ := by
    rw [ladderFilteredSup_le_iff]
    intro x
    exact le_ladderFilteredSup hQ J.isLadderFiltered
      (f.comp (OrderEmbedding.subtype (· ∈ (J : Set P))).toOrderHom) ⟨x.1, hIJ x.2⟩

theorem liftHom_apply (hQ : HasLadderFilteredSup α Q) (f : P →o Q) (I : LadderIdeal α P) :
    liftHom hQ f I =
      ladderFilteredSup α hQ I.isLadderFiltered
        (f.comp (OrderEmbedding.subtype (· ∈ (I : Set P))).toOrderHom) := rfl

/-- Every monotone map `f : P →o Q` into a poset with `α`-filtered suprema extends uniquely to an
`α`-filtered-suprema-preserving map `LadderIdeal α P →o Q`. -/
noncomputable def lift (hQ : HasLadderFilteredSup α Q) (f : P →o Q) :
    {g : LadderIdeal α P →o Q // PreservesLadderFilteredSup α g} := by
  refine ⟨liftHom hQ f, fun K _ hK h U hU ↦ ?_⟩
  have hUeq : U = filteredSup hK h := hU.unique (isLUB_filteredSup hK h)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (liftHom hQ f).monotone (hU.1 ⟨k, rfl⟩)
  · rw [liftHom_apply, ladderFilteredSup_le_iff]
    intro ⟨p, hpU⟩
    change p ∈ (U : Set P) at hpU
    rw [hUeq, coe_filteredSup, Set.mem_iUnion] at hpU
    obtain ⟨k, hpk⟩ := hpU
    have hp_le : f p ≤ liftHom hQ f (h k) :=
      le_ladderFilteredSup hQ (h k).isLadderFiltered
        (f.comp (OrderEmbedding.subtype (· ∈ (h k : Set P))).toOrderHom) ⟨p, hpk⟩
    exact hp_le.trans (hb ⟨h k, ⟨k, rfl⟩, rfl⟩)

@[simp]
theorem lift_coe (hQ : HasLadderFilteredSup α Q) (f : P →o Q) :
    (lift hQ f).1 = liftHom hQ f := rfl

@[simp]
theorem liftHom_principal (hQ : HasLadderFilteredSup α Q) (f : P →o Q) (p : P) :
    liftHom hQ f (principal p) = f p := by
  refine ladderFilteredSup_eq_of_isLUB hQ (principal p).isLadderFiltered ?_
  refine ⟨?_, fun b hb ↦ hb ⟨⟨p, mem_principal.mpr le_rfl⟩, rfl⟩⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  exact f.monotone hx

theorem lift_apply_principal (hQ : HasLadderFilteredSup α Q) (f : P →o Q) (p : P) :
    (lift hQ f).1 (principal p) = f p :=
  liftHom_principal hQ f p

/-- Universal property of `LadderIdeal α P`: monotone maps `P →o Q` are in bijection with
`α`-filtered-suprema-preserving monotone maps `LadderIdeal α P →o Q`. -/
noncomputable def liftEquiv (hQ : HasLadderFilteredSup α Q) :
    (P →o Q) ≃ {g : LadderIdeal α P →o Q // PreservesLadderFilteredSup α g} where
  toFun := lift hQ
  invFun g := g.1.comp (principalHom α P)
  left_inv f := by
    ext p
    exact lift_apply_principal hQ f p
  right_inv g := by
    ext I
    have hI : IsLadderFiltered α ↥(I : Set P) := I.isLadderFiltered
    let h : ↥(I : Set P) →o LadderIdeal α P :=
      (principalHom α P).comp (OrderEmbedding.subtype (· ∈ (I : Set P))).toOrderHom
    have hIlub : IsLUB (Set.range h) I := by
      refine ⟨?_, fun B hB p hp ↦ ?_⟩
      · rintro _ ⟨⟨p, hp⟩, rfl⟩
        exact principal_le_iff.mpr hp
      · exact principal_le_iff.mp (hB ⟨⟨p, hp⟩, rfl⟩)
    have hglub : IsLUB (g.1 '' Set.range h) (g.1 I) := g.2 hI h I hIlub
    have himg : g.1 '' Set.range h =
        Set.range ((g.1.comp (principalHom α P)).comp
          (OrderEmbedding.subtype (· ∈ (I : Set P))).toOrderHom) := by
      ext q
      simp [h]
    rw [himg] at hglub
    rw [lift_coe, liftHom_apply]
    exact ladderFilteredSup_eq_of_isLUB hQ hI hglub

end UniversalProperty

end LadderIdeal

/-- If `α ≤ β` and `P` has `α`-joins, then `LadderIdeal β P` has `α`-joins. -/
theorem hasLadderSup_ladderIdeal_of_le {α β : Ladder.{u}} {P : Type u} [Preorder P]
    (hαβ : α ≤ β) (hP : HasLadderSup α P) : HasLadderSup α (LadderIdeal β P) := by
  classical
  intro K hK I
  by_cases hKne : Nonempty K
  · by_cases hU : ∃ k : K, (I k : Set P).Nonempty
    · obtain ⟨k₀, x₀, hx₀⟩ := hU
      let U : Set P := ⋃ k : K, (I k : Set P)
      let C₁ : Set P :=
        {x : P | ∃ (J : Type u) (_ : α.Mem J) (u : J → P),
          (∀ j, u j ∈ U) ∧ IsLUB (Set.range u) x}
      let C : Set P := {y : P | ∃ x ∈ C₁, y ≤ x}
      have hC_lower : IsLowerSet C := fun _ _ hba ⟨x, hx, hax⟩ ↦ ⟨x, hx, hba.trans hax⟩
      have hC_filt : IsLadderFilteredOn β C := by
        intro A hA g hg
        by_cases hAne : Nonempty A
        · have hCmem : ∀ a : A, ∃ x ∈ C₁, g a ≤ x := hg
          choose x hxC₁ hgx using hCmem
          have hxSpec : ∀ a : A, ∃ (J : Type u),
              α.Mem J ∧ ∃ (u : J → P), (∀ j, u j ∈ U) ∧ IsLUB (Set.range u) (x a) := by
            intro a
            obtain ⟨J, hJ, u, huU, hulub⟩ := hxC₁ a
            exact ⟨J, hJ, u, huU, hulub⟩
          choose J hJ u huU hulub using hxSpec
          have hexK : ∀ p : Σ a : A, J a, ∃ k : K, u p.1 p.2 ∈ I k :=
            fun p ↦ Set.mem_iUnion.mp (huU p.1 p.2)
          choose κ hκ using hexK
          let K' : Type u := {k : K // ∃ p : Σ a : A, J a, κ p = k}
          by_cases hK'ne : Nonempty K'
          · have hK'α : α.Mem K' := α.mem_of_nonempty_subtype hK'ne hK
            have hPk : ∀ k : K', ∃ z ∈ I k.1,
                ∀ p : {p : Σ a : A, J a // κ p = k.1}, u p.1.1 p.1.2 ≤ z := by
              intro k
              have hPβ : β.Mem {p : Σ a : A, J a // κ p = k.1} := by
                refine β.mem_of_nonempty_subtype ⟨k.2.choose, k.2.choose_spec⟩ ?_
                exact β.mem_sigma hA fun a ↦ hαβ _ (hJ a)
              refine (I k.1).isLadderFilteredOn hPβ (fun p ↦ u p.1.1 p.1.2) fun p ↦ ?_
              have hp' : κ p.1 = k.1 := p.2
              have hmem := hκ p.1
              rw [hp'] at hmem
              exact hmem
            choose z hzI hzub using hPk
            obtain ⟨w, hw⟩ := hP hK'α z
            have hwC₁ : w ∈ C₁ := ⟨K', hK'α, z, fun k ↦ Set.mem_iUnion.mpr ⟨k.1, hzI k⟩, hw⟩
            refine ⟨w, ⟨w, hwC₁, le_rfl⟩, fun a ↦ (hgx a).trans ?_⟩
            refine (hulub a).2 ?_
            rintro _ ⟨j, rfl⟩
            let k' : K' := ⟨κ ⟨a, j⟩, ⟨⟨a, j⟩, rfl⟩⟩
            exact (hzub k' ⟨⟨a, j⟩, rfl⟩).trans (hw.1 ⟨k', rfl⟩)
          · rw [not_nonempty_iff] at hK'ne
            have hx₀C₁ : x₀ ∈ C₁ :=
              ⟨PUnit.{u + 1}, α.mem_punit, fun _ ↦ x₀,
                fun _ ↦ Set.mem_iUnion.mpr ⟨k₀, hx₀⟩,
                by rw [Set.range_const]; exact isLUB_singleton⟩
            refine ⟨x₀, ⟨x₀, hx₀C₁, le_rfl⟩, fun a ↦ (hgx a).trans ?_⟩
            refine (hulub a).2 ?_
            rintro _ ⟨j, rfl⟩
            exact (hK'ne.false ⟨κ ⟨a, j⟩, ⟨⟨a, j⟩, rfl⟩⟩).elim
        · rw [not_nonempty_iff] at hAne
          have hx₀C₁ : x₀ ∈ C₁ :=
            ⟨PUnit.{u + 1}, α.mem_punit, fun _ ↦ x₀,
              fun _ ↦ Set.mem_iUnion.mpr ⟨k₀, hx₀⟩,
              by rw [Set.range_const]; exact isLUB_singleton⟩
          exact ⟨x₀, ⟨x₀, hx₀C₁, le_rfl⟩, fun a ↦ (hAne.false a).elim⟩
      refine ⟨⟨C, hC_lower, hC_filt⟩, ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩ y hy
        have hyU : y ∈ U := Set.mem_iUnion.mpr ⟨k, hy⟩
        exact ⟨y, ⟨PUnit.{u + 1}, α.mem_punit, fun _ ↦ y, fun _ ↦ hyU,
          by rw [Set.range_const]; exact isLUB_singleton⟩, le_rfl⟩
      · rintro B hB y ⟨x, ⟨J, hJ, v, hvU, hvlub⟩, hyx⟩
        have hvB : ∀ j : J, v j ∈ B := fun j ↦ by
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hvU j)
          exact hB ⟨k, rfl⟩ hk
        obtain ⟨b, hbB, hbub⟩ := B.isLadderFilteredOn (hαβ _ hJ) v hvB
        have hxb : x ≤ b := hvlub.2 (by rintro _ ⟨j, rfl⟩; exact hbub j)
        exact B.isLowerSet (hyx.trans hxb) hbB
    · push Not at hU
      have hIemp : ∀ k : K, (I k : Set P) = ∅ := hU
      obtain ⟨k₀⟩ := hKne
      have hemp_filt : IsLadderFilteredOn β (∅ : Set P) := by
        intro J hJ g hg
        have h' := (I k₀).isLadderFilteredOn hJ g fun j ↦ (hIemp k₀ ▸ hg j)
        simp only [hIemp k₀] at h'
        exact h'
      refine ⟨⟨∅, isLowerSet_empty, hemp_filt⟩, ?_, fun B _ x hx ↦ hx.elim⟩
      rintro _ ⟨k, rfl⟩ x hx
      change x ∈ (I k : Set P) at hx
      rw [hIemp k] at hx
      exact hx
  · rw [not_nonempty_iff] at hKne
    have hKempα : α.Mem PEmpty.{u + 1} := α.mem_of_equiv (Equiv.equivPEmpty K) hK
    have hKempβ : β.Mem PEmpty.{u + 1} := hαβ _ hKempα
    obtain ⟨b, hb⟩ := hP hKempα PEmpty.elim
    have hbot : IsBot b := fun y ↦ hb.2 (by rintro _ ⟨e, _⟩; exact e.elim)
    refine ⟨LadderIdeal.principal b, ?_, fun B _ x hx ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact (hKne.false k).elim
    · obtain ⟨y, hyB, _⟩ := B.isLadderFilteredOn hKempβ PEmpty.elim (fun e ↦ e.elim)
      exact B.isLowerSet ((LadderIdeal.mem_principal.mp hx).trans (hbot y)) hyB

/-- If `P` has `α`-meets, then `LadderIdeal β P` has `α`-meets (given by intersection when the
index set is nonempty, and `Set.univ` when empty). -/
theorem hasLadderInf_ladderIdeal {α β : Ladder.{u}} {P : Type u} [Preorder P]
    (hP : HasLadderInf α P) : HasLadderInf α (LadderIdeal β P) := by
  classical
  intro K hK I
  by_cases hKne : Nonempty K
  · let C : Set P := ⋂ k : K, (I k : Set P)
    have hC_lower : IsLowerSet C := isLowerSet_iInter fun k ↦ (I k).isLowerSet
    have hC_filt : IsLadderFilteredOn β C := by
      intro J hJ g hg
      have hIk : ∀ k : K, ∃ y ∈ I k, ∀ j : J, g j ≤ y :=
        fun k ↦ (I k).isLadderFilteredOn hJ g fun j ↦ Set.mem_iInter.mp (hg j) k
      choose y hyI hyub using hIk
      obtain ⟨l, hl⟩ := hP hK y
      refine ⟨l, Set.mem_iInter.mpr fun k ↦ (I k).isLowerSet (hl.1 ⟨k, rfl⟩) (hyI k),
        fun j ↦ hl.2 (by rintro _ ⟨k, rfl⟩; exact hyub k j)⟩
    refine ⟨⟨C, hC_lower, hC_filt⟩, ?_, fun B hB x hxB ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩ x hx
      exact Set.mem_iInter.mp hx k
    · exact Set.mem_iInter.mpr fun k ↦ hB ⟨k, rfl⟩ hxB
  · rw [not_nonempty_iff] at hKne
    have hKempα : α.Mem PEmpty.{u + 1} := α.mem_of_equiv (Equiv.equivPEmpty K) hK
    obtain ⟨t, ht⟩ := hP hKempα PEmpty.elim
    have htop : IsTop t := fun x ↦ ht.2 (by rintro _ ⟨e, _⟩; exact e.elim)
    have huniv_filt : IsLadderFilteredOn β (Set.univ : Set P) :=
      fun _ _ _ ↦ ⟨t, trivial, fun _ ↦ htop _⟩
    refine ⟨⟨Set.univ, isLowerSet_univ, huniv_filt⟩, ?_, fun B _ _ _ ↦ trivial⟩
    rintro _ ⟨k, rfl⟩
    exact (hKne.false k).elim

/-- Bundled `α`-filters of a preorder `P`, ordered by subset inclusion (`F ≤ G ↔ (F : Set P) ⊆ G`).
Order-isomorphic to `LadderIdeal α Pᵒᵈ`. -/
structure LadderFilter (α : Ladder.{u}) (P : Type u) [Preorder P] : Type u where
  /-- The underlying set of the `α`-filter. -/
  carrier : Set P
  /-- Proof that `carrier` is upward closed. -/
  isUpperSet' : IsUpperSet carrier
  /-- Proof that `carrier` is `α`-cofiltered. -/
  isLadderFilteredOn_dual' : IsLadderFilteredOn α (OrderDual.ofDual ⁻¹' carrier)

namespace LadderFilter

section Preorder

variable {α : Ladder.{u}} {P : Type u} [Preorder P]

instance : SetLike (LadderFilter α P) P where
  coe F := F.carrier
  coe_injective F G h := by cases F; cases G; congr

instance : PartialOrder (LadderFilter α P) := .ofSetLike (LadderFilter α P)

@[ext]
theorem ext {F G : LadderFilter α P} (h : (F : Set P) = G) : F = G := SetLike.ext' h

@[simp]
theorem carrier_eq_coe (F : LadderFilter α P) : F.carrier = F := rfl

theorem le_iff {F G : LadderFilter α P} : F ≤ G ↔ (F : Set P) ⊆ G := Iff.rfl

protected theorem isUpperSet (F : LadderFilter α P) : IsUpperSet (F : Set P) := F.isUpperSet'

protected theorem isLadderFilteredOn_dual (F : LadderFilter α P) :
    IsLadderFilteredOn α (OrderDual.ofDual ⁻¹' (F : Set P)) := F.isLadderFilteredOn_dual'

protected theorem isLadderFilter (F : LadderFilter α P) : IsLadderFilter α (F : Set P) :=
  ⟨F.isUpperSet, F.isLadderFilteredOn_dual⟩

/-- The principal `α`-filter `↑p = Set.Ici p`. -/
def principal (p : P) : LadderFilter α P where
  carrier := Set.Ici p
  isUpperSet' := IsUpperSet.Ici p
  isLadderFilteredOn_dual' _ _ hg := ⟨OrderDual.toDual p, Set.mem_Iic.mpr le_rfl, fun j ↦ hg j⟩

@[simp]
theorem coe_principal (p : P) : (principal (α := α) p : Set P) = Set.Ici p := rfl

@[simp]
theorem mem_principal {p x : P} : x ∈ (principal (α := α) p : LadderFilter α P) ↔ p ≤ x := Iff.rfl

@[simp]
theorem principal_le_iff {p : P} {F : LadderFilter α P} : principal p ≤ F ↔ p ∈ F :=
  ⟨fun h ↦ h le_rfl, fun hp _ hx ↦ F.isUpperSet hx hp⟩

end Preorder

/-- Order isomorphism between `LadderFilter α P` (ordered by inclusion `⊆`) and
`LadderIdeal α Pᵒᵈ`. -/
def orderIsoIdealDual (α : Ladder.{u}) (P : Type u) [Preorder P] :
    LadderFilter α P ≃o LadderIdeal α Pᵒᵈ where
  toFun F :=
    ⟨OrderDual.ofDual ⁻¹' (F : Set P), fun _ _ h ↦ F.isUpperSet h, F.isLadderFilteredOn_dual⟩
  invFun I :=
    ⟨OrderDual.toDual ⁻¹' (I : Set Pᵒᵈ), fun _ _ h ↦ I.isLowerSet h, I.isLadderFilteredOn⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end LadderFilter

/-- For any preorder `P`, `LadderFilter α P` (ordered by inclusion) has `α`-filtered suprema. -/
theorem hasLadderFilteredSup_ladderFilter (α : Ladder.{u}) (P : Type u) [Preorder P] :
    HasLadderFilteredSup α (LadderFilter α P) := by
  intro I _ hI f
  let e := LadderFilter.orderIsoIdealDual α P
  obtain ⟨u, hu⟩ := hasLadderFilteredSup_ladderIdeal α Pᵒᵈ hI ((e : _ →o _).comp f)
  refine ⟨e.symm u, ?_⟩
  have h1 : IsLUB (e.symm '' Set.range ((e : _ →o _).comp f)) (e.symm u) :=
    e.symm.isLUB_image'.mpr hu
  have himg : e.symm '' Set.range ((e : _ →o _).comp f) = Set.range f := by
    ext F
    simp [e]
  rwa [himg] at h1

/-- Under reverse inclusion `(LadderFilter α P)ᵒᵈ`, `α`-filters have `α`-filtered infima. -/
theorem hasLadderFilteredInf_ladderFilter_dual (α : Ladder.{u}) (P : Type u) [Preorder P] :
    HasLadderFilteredInf α (LadderFilter α P)ᵒᵈ := by
  rw [hasLadderFilteredInf_def]
  exact hasLadderFilteredSup_ladderFilter α P

end IdealsAndFilters

/-! ### Finite Bridges (`Ladder.finite`) -/

section FiniteBridges

section SetBridges

variable {P : Type u} [Preorder P]

/-- A subset `S` of a preorder `P` is `Ladder.finite`-filtered if and only if `S` is nonempty and
upward-directed. -/
theorem isLadderFilteredOn_finite_iff {S : Set P} :
    IsLadderFilteredOn Ladder.finite S ↔ S.Nonempty ∧ DirectedOn (· ≤ ·) S := by
  constructor
  · intro h
    refine ⟨?_, fun x hx y hy ↦ ?_⟩
    · obtain ⟨u, huS, _⟩ :=
        h (J := PEmpty.{u + 1}) (Ladder.mem_finite_iff.mpr inferInstance) PEmpty.elim
          (fun e ↦ e.elim)
      exact ⟨u, huS⟩
    · let g : ULift.{u} Bool → P := fun b ↦ if b.down then x else y
      have hg : ∀ b, g b ∈ S := fun ⟨b⟩ ↦ by cases b <;> simp [g, hx, hy]
      obtain ⟨u, huS, hu⟩ := h (J := ULift.{u} Bool) (Ladder.mem_finite_iff.mpr inferInstance) g hg
      exact ⟨u, huS, hu ⟨true⟩, hu ⟨false⟩⟩
  · rintro ⟨hne, hdir⟩ J hJ g hg
    classical
    have _ : Finite J := hJ
    cases isEmpty_or_nonempty J with
    | inl _ =>
      obtain ⟨u, huS⟩ := hne
      exact ⟨u, huS, fun j ↦ (IsEmpty.false j).elim⟩
    | inr _ =>
      let _ : Fintype J := Fintype.ofFinite J
      have hind : ∀ s : Finset J, ∃ u ∈ S, ∀ j ∈ s, g j ≤ u := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          obtain ⟨u, huS⟩ := hne
          exact ⟨u, huS, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩
        | insert a s _ ih =>
          obtain ⟨u₀, hu₀S, hu₀⟩ := ih
          obtain ⟨u, huS, hau, hu₀u⟩ := hdir (g a) (hg a) u₀ hu₀S
          refine ⟨u, huS, fun j hj ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact hau
          · exact (hu₀ j hjs).trans hu₀u
      obtain ⟨u, huS, hu⟩ := hind Finset.univ
      exact ⟨u, huS, fun j ↦ hu j (Finset.mem_univ j)⟩

/-- `Ladder.finite`-ideals coincide with `Order.IsIdeal`. -/
theorem isLadderIdeal_finite_iff_isIdeal {I : Set P} :
    IsLadderIdeal Ladder.finite I ↔ IsIdeal I := by
  rw [isLadderIdeal_iff, isLadderFilteredOn_finite_iff, isIdeal_iff]

/-- `Ladder.finite`-filters coincide with `Order.IsPFilter`. -/
theorem isLadderFilter_finite_iff_isPFilter {F : Set P} :
    IsLadderFilter Ladder.finite F ↔ IsPFilter F := by
  rw [isLadderFilter_iff, isLadderFilteredOn_finite_iff]
  constructor
  · rintro ⟨hup, hne, hdir⟩
    exact IsPFilter.of_def hne (fun a ha b hb ↦ hdir a ha b hb) (fun h hab ↦ hup h hab)
  · intro h
    exact ⟨fun _ _ hab ha ↦ h.IsLowerSet hab ha, h.Nonempty, h.Directed⟩

end SetBridges

/-- Order isomorphism between `LadderIdeal Ladder.finite P` and `Order.Ideal P`. -/
def ladderIdealFiniteOrderIso (P : Type u) [Preorder P] :
    LadderIdeal Ladder.finite P ≃o Order.Ideal P where
  toFun I := (isLadderIdeal_finite_iff_isIdeal.mp I.isLadderIdeal).toIdeal
  invFun I := LadderIdeal.ofSet (I : Set P) (isLadderIdeal_finite_iff_isIdeal.mpr I.isIdeal)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- Order isomorphism between `LadderFilter Ladder.finite P` and `Order.PFilter P`. -/
def ladderFilterFiniteOrderIso (P : Type u) [Preorder P] :
    LadderFilter Ladder.finite P ≃o Order.PFilter P where
  toFun F := (isLadderFilter_finite_iff_isPFilter.mp F.isLadderFilter).toPFilter
  invFun F :=
    let hF := isLadderFilter_finite_iff_isPFilter.mpr F.isPFilter
    ⟨(F : Set P), hF.1, hF.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

end FiniteBridges

end Order
