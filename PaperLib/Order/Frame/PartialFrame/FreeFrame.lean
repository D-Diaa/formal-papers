module

public import PaperLib.Order.Frame.PartialFrame.Selection

import Mathlib.Data.Set.Finite.Lattice

/-!
# $\mathcal{S}$-Ideals, Free Frames, and $\mathcal{S}$-Lindelöf Elements

Constructs the free full frame `PaperLib.Order.SIdeal S L` (`\mathcal{H}_{\mathcal{S}} L`) over an
arbitrary partial frame `L` (`PaperLib.Order.PartialFrame S L`) for a selection function `S`,
together with the one-step ideal closure, principal `\mathcal{S}`-ideal embedding, annihilator
pseudocomplements, universal property of the free frame, functoriality
(`PaperLib.Order.SIdeal.map` and `PaperLib.Order.SIdeal.comap`), and the characterization of
`\mathcal{S}`-Lindelöf elements of `PaperLib.Order.SIdeal S L`.

## Main definitions

- `PaperLib.Order.SIdeal`: bundled `\mathcal{S}`-ideals of a partial frame `L` (nonempty
  downward-closed subsets closed under `S`-designated joins), with `SetLike`, `PartialOrder`,
  `CompleteLattice`, and `Order.Frame` (`PaperLib.Order.SIdeal.instFrame`) instances.
- `PaperLib.Order.SIdeal.closure`, `PaperLib.Order.SIdeal.gi`,
  `PaperLib.Order.SIdeal.oneStepClosure`: generated `\mathcal{S}`-ideals, Galois insertion, and
  one-step join closure.
- `PaperLib.Order.SIdeal.principal`, `PaperLib.Order.SIdeal.principalHom`,
  `PaperLib.Order.SIdeal.annihilator`: principal `\mathcal{S}`-ideals, canonical
  `PaperLib.Order.PartialFrameHom` embedding `L → PaperLib.Order.SIdeal S L`, and annihilator
  ideals `P_x = {t | t ⊓ x = ⊥}`.
- `PaperLib.Order.SIdeal.lift`, `PaperLib.Order.SIdeal.liftEquiv`, `PaperLib.Order.SIdeal.map`,
  `PaperLib.Order.SIdeal.comap`: universal lifting homomorphism, universal equivalence, covariant
  functorial action, and its right adjoint `comap`.
- `PaperLib.Order.IsSLindelof`: `\mathcal{S}`-Lindelöf elements of a full frame.
- `PaperLib.Order.SIdeal.finiteNat`: `SelectionFunction.finite`-ideal of finite subsets of `ℕ` in
  `Set ℕ`.

## Main results

- `PaperLib.Order.SIdeal.oneStepClosure_eq_closure_of_isLowerSet`,
  `PaperLib.Order.SIdeal.mem_sSup_iff`, `PaperLib.Order.SIdeal.mem_sup_iff`,
  `PaperLib.Order.SIdeal.mem_sup_principal`: one-step join stabilization on lower sets and explicit
  join characterizations.
- `PaperLib.Order.SIdeal.principal_sJoin`, `PaperLib.Order.SIdeal.sSup_principal_eq`,
  `PaperLib.Order.SIdeal.annihilator_eq_compl`: join preservation of `principal`, density of
  principal ideals, and identification of annihilators with pseudocomplements `(principal S x)ᶜ`.
- `PaperLib.Order.SIdeal.lift_principal`, `PaperLib.Order.SIdeal.lift_unique`,
  `PaperLib.Order.SIdeal.gc_map_comap`, `PaperLib.Order.SIdeal.comap_eq_sSup`: universal property
  of the free frame and Galois connection between `map` and `comap`.
- `PaperLib.Order.isSLindelof_iff_le`, `PaperLib.Order.SIdeal.isSLindelof_iff_exists_principal`,
  `PaperLib.Order.SIdeal.not_isSLindelof_finiteNat`: inequality characterization of
  `\mathcal{S}`-Lindelöf elements, identification with principal ideals in
  `PaperLib.Order.SIdeal S L`, and `[Nontrivial]` non-principal witness.

## References

- A. Schauerte and J. Frith, *Partial frames, their free frames and their congruence frames*,
  Electronic Notes in Theoretical Informatics and Computer Science (2023),
  DOI `10.46298/entics.10459`.
- J. J. Madden, *$\kappa$-frames*, Journal of Pure and Applied Algebra **70** (1991), 107–127,
  DOI `10.1016/0022-4049(91)90009-L`.
- J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Frontiers in Mathematics,
  Birkhäuser Basel (2011), ISBN `978-3-0348-0153-9`.
-/

public section

universe u

namespace PaperLib

namespace Order

/-! ### $\mathcal{S}$-Ideals of a partial frame -/

/-- An `\mathcal{S}`-ideal of a partial frame `L` (with selection function `S`) is a nonempty
downward-closed subset of `L` closed under `S`-designated joins
`PaperLib.Order.PartialFrame.sJoin`. -/
structure SIdeal (S : SelectionFunction.{u}) (L : Type u) [DistribLattice L] [BoundedOrder L]
    [PartialFrame S L] where
  /-- The underlying subset of `L`. -/
  carrier : Set L
  /-- An `\mathcal{S}`-ideal is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- An `\mathcal{S}`-ideal is downward closed. -/
  lower' : IsLowerSet carrier
  /-- An `\mathcal{S}`-ideal is closed under joins of designated subsets contained in it. -/
  sJoin_mem' : ∀ {X : Set L}, X ⊆ carrier → X ∈ S.selected L → PartialFrame.sJoin X ∈ carrier

namespace SIdeal

section Basic

variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- `SetLike` instance identifying `PaperLib.Order.SIdeal S L` with its carrier subset. -/
instance instSetLike : SetLike (SIdeal S L) L where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

/-- Partial order on `PaperLib.Order.SIdeal S L` given by set inclusion. -/
instance instPartialOrder : PartialOrder (SIdeal S L) := .ofSetLike (SIdeal S L)

@[ext] lemma ext {I J : SIdeal S L} (h : ∀ a, a ∈ I ↔ a ∈ J) : I = J := SetLike.ext h

@[simp] lemma mem_mk {s : Set L} {hne hl hsj} {a : L} :
    a ∈ SIdeal.mk (S := S) s hne hl hsj ↔ a ∈ s := Iff.rfl

@[simp, norm_cast] lemma coe_mk {s : Set L} {hne hl hsj} :
    (SIdeal.mk (S := S) s hne hl hsj : Set L) = s := rfl

@[norm_cast] lemma coe_le_coe {I J : SIdeal S L} :
    (I : Set L) ⊆ (J : Set L) ↔ I ≤ J := Iff.rfl

/-- Every `PaperLib.Order.SIdeal S L` is nonempty. -/
lemma nonempty (I : SIdeal S L) : (I : Set L).Nonempty := I.nonempty'

/-- Every `PaperLib.Order.SIdeal S L` is a lower set. -/
lemma lower (I : SIdeal S L) : IsLowerSet (I : Set L) := I.lower'

/-- Membership in a `PaperLib.Order.SIdeal S L` is downward closed. -/
lemma mem_of_le (I : SIdeal S L) {a b : L} (hab : a ≤ b) (hb : b ∈ I) : a ∈ I :=
  I.lower hab hb

/-- Every `PaperLib.Order.SIdeal S L` is closed under designated joins
`PaperLib.Order.PartialFrame.sJoin`. -/
lemma sJoin_mem (I : SIdeal S L) {X : Set L} (hX : X ⊆ I) (hXsel : X ∈ S.selected L) :
    PartialFrame.sJoin X ∈ I := I.sJoin_mem' hX hXsel

@[simp] lemma bot_mem (I : SIdeal S L) : (⊥ : L) ∈ I :=
  let ⟨_, hx⟩ := I.nonempty
  I.lower bot_le hx

/-- Every `PaperLib.Order.SIdeal S L` is closed under binary joins `⊔`. -/
theorem sup_mem {I : SIdeal S L} {a b : L} (ha : a ∈ I) (hb : b ∈ I) : a ⊔ b ∈ I := by
  simpa [PartialFrame.sJoin_pair] using I.sJoin_mem (Set.pair_subset ha hb) (S.pair_mem a b)

@[simp] theorem sup_mem_iff {I : SIdeal S L} {a b : L} : a ⊔ b ∈ I ↔ a ∈ I ∧ b ∈ I :=
  ⟨fun h ↦ ⟨I.lower le_sup_left h, I.lower le_sup_right h⟩, fun h ↦ sup_mem h.1 h.2⟩

/-- Every `PaperLib.Order.SIdeal S L` is closed under binary meets `⊓` whenever either factor lies
in it. -/
theorem inf_mem {I : SIdeal S L} {a b : L} (h : a ∈ I ∨ b ∈ I) : a ⊓ b ∈ I :=
  h.elim (fun ha ↦ I.lower inf_le_left ha) (fun hb ↦ I.lower inf_le_right hb)

/-- Left-closedness under binary meets `⊓`. -/
theorem inf_mem_left {I : SIdeal S L} {a : L} (b : L) (ha : a ∈ I) : a ⊓ b ∈ I :=
  I.lower inf_le_left ha

/-- Right-closedness under binary meets `⊓`. -/
theorem inf_mem_right {I : SIdeal S L} (a : L) {b : L} (hb : b ∈ I) : a ⊓ b ∈ I :=
  I.lower inf_le_right hb

end Basic

/-! ### Complete lattice structure and one-step closure -/

section Lattice

variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- The least `\mathcal{S}`-ideal `{⊥}` of `L`. -/
instance instBot : Bot (SIdeal S L) where
  bot :=
    { carrier := {⊥}
      nonempty' := ⟨⊥, rfl⟩
      lower' := fun _ _ hab hb ↦ le_bot_iff.mp (hab.trans (Set.mem_singleton_iff.mp hb).le)
      sJoin_mem' := fun hX hXsel ↦ Set.mem_singleton_iff.mpr <| le_bot_iff.mp <|
        PartialFrame.sJoin_le hXsel fun _ hx ↦ (Set.mem_singleton_iff.mp (hX hx)).le }

/-- The greatest `\mathcal{S}`-ideal `Set.univ` of `L`. -/
instance instTop : Top (SIdeal S L) where
  top :=
    { carrier := Set.univ
      nonempty' := ⟨⊥, trivial⟩
      lower' := isLowerSet_univ
      sJoin_mem' := fun _ _ ↦ trivial }

/-- Canonical inhabitant `⊥` of `PaperLib.Order.SIdeal S L`. -/
instance instInhabited : Inhabited (SIdeal S L) := ⟨⊥⟩

/-- Binary intersection of `\mathcal{S}`-ideals. -/
instance instInf : Min (SIdeal S L) where
  min I J :=
    { carrier := (I : Set L) ∩ J
      nonempty' := ⟨⊥, I.bot_mem, J.bot_mem⟩
      lower' := I.lower.inter J.lower
      sJoin_mem' := fun hX hXsel ↦
        ⟨I.sJoin_mem (hX.trans Set.inter_subset_left) hXsel,
          J.sJoin_mem (hX.trans Set.inter_subset_right) hXsel⟩ }

/-- Arbitrary intersection of a family of `\mathcal{S}`-ideals. -/
instance instInfSet : InfSet (SIdeal S L) where
  sInf T :=
    { carrier := ⋂ I ∈ T, (I : Set L)
      nonempty' := ⟨⊥, Set.mem_iInter₂.mpr fun I _ ↦ I.bot_mem⟩
      lower' := isLowerSet_iInter₂ fun I _ ↦ I.lower
      sJoin_mem' := fun hX hXsel ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.sJoin_mem (fun _ hx ↦ Set.mem_iInter₂.mp (hX hx) I hI) hXsel }

@[simp, norm_cast] lemma coe_bot : ((⊥ : SIdeal S L) : Set L) = {⊥} := rfl

@[simp] lemma mem_bot {a : L} : a ∈ (⊥ : SIdeal S L) ↔ a = ⊥ := Iff.rfl

@[simp, norm_cast] lemma coe_top : ((⊤ : SIdeal S L) : Set L) = Set.univ := rfl

@[simp] lemma mem_top (a : L) : a ∈ (⊤ : SIdeal S L) := trivial

@[simp, norm_cast] lemma coe_inf (I J : SIdeal S L) :
    ((I ⊓ J : SIdeal S L) : Set L) = (I : Set L) ∩ J := rfl

@[simp, grind =] lemma mem_inf {I J : SIdeal S L} {a : L} : a ∈ I ⊓ J ↔ a ∈ I ∧ a ∈ J := Iff.rfl

@[simp, norm_cast] lemma coe_sInf (T : Set (SIdeal S L)) :
    ((sInf T : SIdeal S L) : Set L) = ⋂ I ∈ T, (I : Set L) := rfl

@[simp, grind =] lemma mem_sInf {T : Set (SIdeal S L)} {a : L} :
    a ∈ sInf T ↔ ∀ I ∈ T, a ∈ I := Set.mem_iInter₂

/-- An `\mathcal{S}`-ideal equals `⊤` if and only if it contains `⊤`. -/
theorem eq_top_iff_top_mem {I : SIdeal S L} : I = ⊤ ↔ (⊤ : L) ∈ I :=
  ⟨fun h ↦ h ▸ mem_top ⊤,
    fun htop ↦ ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ I.lower le_top htop⟩⟩

variable (S) in
/-- The `\mathcal{S}`-ideal generated by a subset `X ⊆ L`, defined as the intersection of all
`\mathcal{S}`-ideals containing `X`. -/
@[expose] def closure (X : Set L) : SIdeal S L := sInf {I : SIdeal S L | X ⊆ I}

/-- Unfolding equation for `PaperLib.Order.SIdeal.closure`. -/
theorem closure_def (X : Set L) : closure S X = sInf {I : SIdeal S L | X ⊆ I} := rfl

/-- Any subset `X ⊆ L` is contained in `PaperLib.Order.SIdeal.closure S X`. -/
lemma subset_closure (X : Set L) : X ⊆ (closure S X : Set L) :=
  fun _ hx ↦ mem_sInf.mpr fun _ hI ↦ hI hx

/-- Every `x ∈ X` belongs to `PaperLib.Order.SIdeal.closure S X`. -/
lemma mem_closure_of_mem {X : Set L} {x : L} (hx : x ∈ X) : x ∈ closure S X :=
  subset_closure X hx

@[simp, grind =] lemma closure_le_iff {X : Set L} {I : SIdeal S L} :
    closure S X ≤ I ↔ X ⊆ I :=
  ⟨(subset_closure X).trans, fun h _ hx ↦ mem_sInf.mp hx I h⟩

/-- Monotonicity of `\mathcal{S}`-ideal closure `PaperLib.Order.SIdeal.closure`. -/
theorem closure_mono {X Y : Set L} (hXY : X ⊆ Y) : closure S X ≤ closure S Y :=
  closure_le_iff.mpr (hXY.trans (subset_closure Y))

@[simp] theorem closure_coe (I : SIdeal S L) : closure S (I : Set L) = I :=
  le_antisymm (closure_le_iff.mpr Set.Subset.rfl) (subset_closure (I : Set L))

/-- Galois insertion between `PaperLib.Order.SIdeal.closure S` and
`SetLike.coe : SIdeal S L → Set L`. -/
@[expose] def gi : GaloisInsertion (closure S (L := L)) SetLike.coe where
  choice X hX :=
    { carrier := X
      nonempty' :=
        let ⟨a, ha⟩ := (closure S X).nonempty
        ⟨a, hX ha⟩
      lower' := fun _ _ hab hb ↦ hX ((closure S X).lower hab (subset_closure X hb))
      sJoin_mem' := fun hY hYsel ↦
        hX ((closure S X).sJoin_mem (hY.trans (subset_closure X)) hYsel) }
  gc _ _ := closure_le_iff
  le_l_u I := subset_closure (I : Set L)
  choice_eq X hX := SetLike.coe_injective (Set.Subset.antisymm hX (subset_closure X)).symm

end Lattice

section OneStepClosure

variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]

variable (S) in
/-- One-step closure of a subset `A ⊆ L` under `S`-designated joins:
`{t : L | ∃ X ⊆ A, X ∈ S.selected L ∧ t = PartialFrame.sJoin X}`. -/
@[expose] def oneStepClosure (A : Set L) : Set L :=
  {t : L | ∃ X : Set L, X ⊆ A ∧ X ∈ S.selected L ∧ t = PartialFrame.sJoin X}

/-- Unfolding equation for `PaperLib.Order.SIdeal.oneStepClosure`. -/
theorem oneStepClosure_def (A : Set L) :
    oneStepClosure S A =
      {t : L | ∃ X : Set L, X ⊆ A ∧ X ∈ S.selected L ∧ t = PartialFrame.sJoin X} := rfl

@[simp, grind =] lemma mem_oneStepClosure {A : Set L} {t : L} :
    t ∈ oneStepClosure S A ↔
      ∃ X : Set L, X ⊆ A ∧ X ∈ S.selected L ∧ t = PartialFrame.sJoin X := Iff.rfl

/-- Every element of `A` lies in `PaperLib.Order.SIdeal.oneStepClosure S A`. -/
lemma subset_oneStepClosure (A : Set L) : A ⊆ oneStepClosure S A :=
  fun a ha ↦ ⟨{a}, Set.singleton_subset_iff.mpr ha, S.singleton_mem a,
    (PartialFrame.sJoin_singleton a).symm⟩

end OneStepClosure

section LatticeJoin

variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- For any lower set `A`, `PaperLib.Order.SIdeal.oneStepClosure S A` is downward closed. -/
theorem isLowerSet_oneStepClosure_of_isLowerSet {A : Set L} (hA : IsLowerSet A) :
    IsLowerSet (oneStepClosure S A) := by
  rintro _ b hba ⟨X, hXA, hXsel, rfl⟩
  refine ⟨(fun x ↦ b ⊓ x) '' X, ?_, S.inf_image_mem b hXsel, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hA inf_le_right (hXA hx)
  · rw [← PartialFrame.inf_sJoin b hXsel, inf_eq_left.mpr hba]

private lemma sJoin_mem_oneStepClosure {A : Set L}
    {G : Set L} (hG : G ⊆ oneStepClosure S A) (hGsel : G ∈ S.selected L) :
    PartialFrame.sJoin G ∈ oneStepClosure S A := by
  classical
  have hmem : ∀ x ∈ G, ∃ X : Set L, X ⊆ A ∧ X ∈ S.selected L ∧ x = PartialFrame.sJoin X :=
    fun x hx ↦ hG hx
  let H : L → Set L := fun x ↦ if hx : x ∈ G then (hmem x hx).choose else {x}
  have hH : ∀ x ∈ G, H x ∈ S.selected L ∧ IsLUB (H x) x := fun x hx ↦ by
    have hsp := (hmem x hx).choose_spec
    have hHx : H x = (hmem x hx).choose := dite_eq_left_of_eq_true (eq_true hx)
    rw [hHx]
    refine ⟨hsp.2.1, ?_⟩
    conv_rhs => rw [hsp.2.2]
    exact PartialFrame.isLUB_sJoin hsp.2.1
  refine ⟨⋃ x ∈ G, H x, Set.iUnion₂_subset fun x hx ↦ ?_, S.sUnion_mem H hGsel hH,
    (PartialFrame.sJoin_biUnion hGsel hH).symm⟩
  have hHx : H x = (hmem x hx).choose := dite_eq_left_of_eq_true (eq_true hx)
  rw [hHx]; exact (hmem x hx).choose_spec.1

/-- For any lower set `A ⊆ L`, `PaperLib.Order.SIdeal.oneStepClosure S A` is already an
`\mathcal{S}`-ideal and coincides with `(PaperLib.Order.SIdeal.closure S A : Set L)`. -/
theorem oneStepClosure_eq_closure_of_isLowerSet {A : Set L} (hA : IsLowerSet A) :
    oneStepClosure S A = (closure S A : Set L) := by
  let J : SIdeal S L :=
    { carrier := oneStepClosure S A
      nonempty' := ⟨⊥, ∅, Set.empty_subset A, S.empty_mem, PartialFrame.sJoin_empty.symm⟩
      lower' := isLowerSet_oneStepClosure_of_isLowerSet hA
      sJoin_mem' := sJoin_mem_oneStepClosure }
  refine Set.Subset.antisymm ?_
    (coe_le_coe.mpr (closure_le_iff (I := J).mpr (subset_oneStepClosure A)))
  rintro _ ⟨X, hXA, hXsel, rfl⟩
  exact (closure S A).sJoin_mem (hXA.trans (subset_closure A)) hXsel

/-- Explicit membership characterization of `PaperLib.Order.SIdeal.closure S X` for any subset
`X ⊆ L`. -/
theorem mem_closure_iff {X : Set L} {t : L} :
    t ∈ closure S X ↔
      ∃ Y : Set L, (∀ y ∈ Y, ∃ x ∈ X, y ≤ x) ∧ Y ∈ S.selected L ∧ t = PartialFrame.sJoin Y := by
  let A : Set L := {y : L | ∃ x ∈ X, y ≤ x}
  have hA : IsLowerSet A := fun _ _ hab ⟨x, hxX, hbx⟩ ↦ ⟨x, hxX, hab.trans hbx⟩
  have hcl : closure S X = closure S A := by
    refine le_antisymm (closure_mono fun x hx ↦ ⟨x, hx, le_rfl⟩) (closure_le_iff.mpr ?_)
    rintro _ ⟨x, hxX, hyx⟩
    exact (closure S X).lower hyx (mem_closure_of_mem hxX)
  rw [hcl, ← SetLike.mem_coe, ← oneStepClosure_eq_closure_of_isLowerSet hA, mem_oneStepClosure]
  rfl

/-- Binary join `I ⊔ J` of `\mathcal{S}`-ideals, defined as
`PaperLib.Order.SIdeal.closure S (I ∪ J)`. -/
instance instSup : Max (SIdeal S L) where
  max I J := closure S ((I : Set L) ∪ J)

/-- Arbitrary join `sSup T` of `\mathcal{S}`-ideals, defined as
`PaperLib.Order.SIdeal.closure S (⋃ I ∈ T, I)`. -/
instance instSupSet : SupSet (SIdeal S L) where
  sSup T := closure S (⋃ I ∈ T, (I : Set L))

/-- Complete lattice structure on `PaperLib.Order.SIdeal S L`: infima are set-theoretic
intersections and suprema are `\mathcal{S}`-ideal closures of unions. -/
instance instCompleteLattice : CompleteLattice (SIdeal S L) where
  bot := ⊥
  bot_le I _ hx := by rw [mem_bot.mp hx]; exact I.bot_mem
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sup := (· ⊔ ·)
  le_sup_left I J := Set.subset_union_left.trans (subset_closure ((I : Set L) ∪ J))
  le_sup_right I J := Set.subset_union_right.trans (subset_closure ((I : Set L) ∪ J))
  sup_le _ _ _ h₁ h₂ := closure_le_iff.mpr (Set.union_subset h₁ h₂)
  sInf := sInf
  isGLB_sInf _ :=
    ⟨fun _ hI _ hx ↦ mem_sInf.mp hx _ hI, fun _ hI _ hx ↦ mem_sInf.mpr fun J hJ ↦ hI hJ hx⟩
  sSup := sSup
  isLUB_sSup T :=
    ⟨fun _ hI ↦ (Set.subset_biUnion_of_mem hI).trans (subset_closure (⋃ J ∈ T, (J : Set L))),
      fun _ hI ↦ closure_le_iff.mpr (Set.iUnion₂_subset fun J hJ ↦ hI hJ)⟩

/-- Carrier description of binary joins `I ⊔ J` in `PaperLib.Order.SIdeal S L`. -/
theorem coe_sup_eq_oneStepClosure (I J : SIdeal S L) :
    ((I ⊔ J : SIdeal S L) : Set L) = oneStepClosure S ((I : Set L) ∪ J) :=
  (oneStepClosure_eq_closure_of_isLowerSet (I.lower.union J.lower)).symm

/-- Explicit membership characterization of binary joins `I ⊔ J` in `PaperLib.Order.SIdeal S L`. -/
theorem mem_sup_iff {I J : SIdeal S L} {t : L} :
    t ∈ I ⊔ J ↔ ∃ X : Set L, X ⊆ (I : Set L) ∪ J ∧ X ∈ S.selected L ∧ t = PartialFrame.sJoin X :=
  by rw [← SetLike.mem_coe, coe_sup_eq_oneStepClosure, mem_oneStepClosure]

/-- Carrier description of arbitrary joins `sSup T` in `PaperLib.Order.SIdeal S L`. -/
theorem coe_sSup_eq_oneStepClosure (T : Set (SIdeal S L)) :
    ((sSup T : SIdeal S L) : Set L) = oneStepClosure S (⋃ I ∈ T, (I : Set L)) :=
  (oneStepClosure_eq_closure_of_isLowerSet (isLowerSet_iUnion₂ fun I _ ↦ I.lower)).symm

/-- Explicit membership characterization of arbitrary joins `sSup T` in
`PaperLib.Order.SIdeal S L`. -/
theorem mem_sSup_iff {T : Set (SIdeal S L)} {t : L} :
    t ∈ sSup T ↔
      ∃ X : Set L, X ⊆ ⋃ I ∈ T, (I : Set L) ∧ X ∈ S.selected L ∧ t = PartialFrame.sJoin X := by
  rw [← SetLike.mem_coe, coe_sSup_eq_oneStepClosure, mem_oneStepClosure]

/-- Full frame (`Order.Frame`) structure on `PaperLib.Order.SIdeal S L`. -/
instance instFrame : _root_.Order.Frame (SIdeal S L) :=
  _root_.Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun J T t ⟨htJ, htT⟩ ↦ by
        obtain ⟨X, hXT, hXsel, rfl⟩ := mem_sSup_iff.mp htT
        refine (⨆ I ∈ T, J ⊓ I).sJoin_mem (fun x hxX ↦ ?_) hXsel
        have hxJ : x ∈ J := J.lower (PartialFrame.le_sJoin hXsel hxX) htJ
        obtain ⟨I, hIT, hxI⟩ := Set.mem_iUnion₂.mp (hXT hxX)
        exact le_biSup (fun K ↦ J ⊓ K) hIT ⟨hxJ, hxI⟩ }

end LatticeJoin

/-! ### Principal $\mathcal{S}$-ideals, annihilators, and the free-frame embedding -/

section Principal

variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

variable (S) in
/-- The principal `\mathcal{S}`-ideal `↓x := {t : L | t ≤ x}` generated by `x : L`. -/
@[expose] def principal (x : L) : SIdeal S L where
  carrier := Set.Iic x
  nonempty' := ⟨x, le_rfl⟩
  lower' := fun _ _ hab hbx ↦ hab.trans hbx
  sJoin_mem' := fun hX hXsel ↦ PartialFrame.sJoin_le hXsel hX

/-- Unfolding equation for `PaperLib.Order.SIdeal.principal`. -/
theorem principal_def (x : L) :
    principal S x =
      SIdeal.mk (S := S) (Set.Iic x) ⟨x, le_rfl⟩ (fun _ _ hab hbx ↦ hab.trans hbx)
        (fun hX hXsel ↦ PartialFrame.sJoin_le hXsel hX) := rfl

@[simp, norm_cast] lemma coe_principal (x : L) : (principal S x : Set L) = Set.Iic x := rfl

@[simp, grind =] lemma mem_principal {x t : L} : t ∈ principal S x ↔ t ≤ x := Iff.rfl

lemma mem_principal_self (x : L) : x ∈ principal S x := le_rfl

@[simp, grind =] lemma principal_le_iff {x : L} {I : SIdeal S L} :
    principal S x ≤ I ↔ x ∈ I :=
  ⟨fun h ↦ h le_rfl, fun hx _ htx ↦ I.lower htx hx⟩

/-- Order-reflection characterization `principal S x ≤ principal S y ↔ x ≤ y`. -/
lemma principal_le_principal_iff {x y : L} : principal S x ≤ principal S y ↔ x ≤ y := by
  simp only [principal_le_iff, mem_principal]

/-- `PaperLib.Order.SIdeal.principal` is monotone. -/
theorem principal_mono : Monotone (principal S (L := L)) :=
  fun _ _ h ↦ principal_le_principal_iff.mpr h

/-- `PaperLib.Order.SIdeal.principal` is strictly monotone. -/
theorem principal_strictMono : StrictMono (principal S (L := L)) :=
  fun _ _ h ↦ lt_of_le_not_ge (principal_mono h.le)
    fun h' ↦ h.not_ge (principal_le_principal_iff.mp h')

/-- `PaperLib.Order.SIdeal.principal` is injective. -/
theorem principal_injective : Function.Injective (principal S (L := L)) :=
  fun _ _ h ↦ le_antisymm (principal_le_principal_iff.mp h.le) (principal_le_principal_iff.mp h.ge)

@[simp] theorem principal_inj {x y : L} : principal S x = principal S y ↔ x = y :=
  principal_injective.eq_iff

/-- Explicit membership characterization of Heyting implication `I ⇨ J` in
`PaperLib.Order.SIdeal S L`. -/
theorem mem_himp_iff {I J : SIdeal S L} {x : L} :
    x ∈ I ⇨ J ↔ ∀ y ∈ I, x ⊓ y ∈ J := by
  refine ⟨fun hx y hy ↦ ?_, fun h ↦ ?_⟩
  · have hxy : x ⊓ y ∈ (I ⇨ J) ⊓ I :=
      ⟨(I ⇨ J).lower inf_le_left hx, I.lower inf_le_right hy⟩
    exact (himp_inf_le : (I ⇨ J) ⊓ I ≤ J) hxy
  · rw [← principal_le_iff, le_himp_iff]
    intro z ⟨hzx, hzI⟩
    rw [← inf_of_le_right (mem_principal.mp hzx)]
    exact h z hzI

/-- Explicit membership characterization of pseudocomplements `Iᶜ` in
`PaperLib.Order.SIdeal S L`. -/
theorem mem_compl_iff {I : SIdeal S L} {x : L} : x ∈ Iᶜ ↔ ∀ y ∈ I, x ⊓ y = ⊥ := by
  rw [← himp_bot, mem_himp_iff]
  simp only [mem_bot]

/-- Whenever `L` is nontrivial, `PaperLib.Order.SIdeal S L` is nontrivial. -/
instance instNontrivial [Nontrivial L] : Nontrivial (SIdeal S L) :=
  principal_injective.nontrivial

@[simp] theorem principal_bot : principal S (⊥ : L) = ⊥ :=
  ext fun _ ↦ le_bot_iff

@[simp] theorem principal_top : principal S (⊤ : L) = ⊤ :=
  eq_top_iff_top_mem.mpr (mem_principal_self ⊤)

@[simp] theorem principal_inf (x y : L) : principal S (x ⊓ y) = principal S x ⊓ principal S y := by
  ext t; simp [le_inf_iff]

@[simp] theorem principal_sup (x y : L) : principal S (x ⊔ y) = principal S x ⊔ principal S y :=
  le_antisymm
    (principal_le_iff.mpr <| sup_mem (le_sup_left (a := principal S x) (b := principal S y)
      (mem_principal_self x)) (le_sup_right (a := principal S x) (b := principal S y)
      (mem_principal_self y)))
    (sup_le (principal_mono le_sup_left) (principal_mono le_sup_right))

/-- Explicit membership formula for the join `(principal S x) ⊔ I`:
`t ∈ principal S x ⊔ I ↔ ∃ s ∈ I, t ≤ x ⊔ s`. -/
theorem mem_sup_principal {x : L} {I : SIdeal S L} {t : L} :
    t ∈ principal S x ⊔ I ↔ ∃ s ∈ I, t ≤ x ⊔ s := by
  refine ⟨fun ht ↦ ?_, fun ⟨s, hsI, htxs⟩ ↦ ?_⟩
  · obtain ⟨X, hX, hXsel, rfl⟩ := mem_sup_iff.mp ht
    let X₂ : Set L := X ∩ (I : Set L)
    have hX₂sel : X₂ ∈ S.selected L := PartialFrame.subset_mem_selected Set.inter_subset_left hXsel
    refine ⟨PartialFrame.sJoin X₂, I.sJoin_mem Set.inter_subset_right hX₂sel, ?_⟩
    refine PartialFrame.sJoin_le hXsel fun u huX ↦ ?_
    rcases hX huX with hux | huI
    · exact le_trans hux le_sup_left
    · exact le_trans (PartialFrame.le_sJoin hX₂sel ⟨huX, huI⟩) le_sup_right
  · exact (principal S x ⊔ I).lower htxs <| sup_mem
      (le_sup_left (a := principal S x) (b := I) (mem_principal_self x))
      (le_sup_right (a := principal S x) (b := I) hsI)

/-- Symmetric membership formula `t ∈ I ⊔ principal S x ↔ ∃ s ∈ I, t ≤ s ⊔ x`. -/
theorem mem_principal_sup {I : SIdeal S L} {x t : L} :
    t ∈ I ⊔ principal S x ↔ ∃ s ∈ I, t ≤ s ⊔ x := by
  rw [sup_comm, mem_sup_principal]
  simp only [sup_comm]

/-- `PaperLib.Order.SIdeal.principal` preserves designated joins. -/
theorem principal_sJoin {X : Set L} (hX : X ∈ S.selected L) :
    principal S (PartialFrame.sJoin X) = ⨆ x ∈ X, principal S x := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ principal_mono (PartialFrame.le_sJoin hX hx))
  rw [principal_le_iff]
  exact (⨆ x ∈ X, principal S x).sJoin_mem
    (fun x hx ↦ le_biSup (fun y ↦ principal S y) hx (mem_principal_self x)) hX

/-- Every `\mathcal{S}`-ideal `I` is the join of its principal sub-ideals. -/
theorem sSup_principal_eq (I : SIdeal S L) : (⨆ x ∈ I, principal S x) = I :=
  le_antisymm (iSup₂_le fun _ hx ↦ principal_le_iff.mpr hx)
    fun x hx ↦ le_biSup (fun y ↦ principal S y) hx (mem_principal_self x)

variable (S L) in
/-- The canonical `\mathcal{S}`-frame embedding `↓ : L → PaperLib.Order.SIdeal S L`. -/
@[expose] def principalHom : PartialFrameHom S L (SIdeal S L) where
  toFun := principal S
  map_sup' := principal_sup
  map_inf' := principal_inf
  map_top' := principal_top
  map_bot' := principal_bot
  map_isLUB' {B} s hB hs := by
    rw [← PartialFrame.sJoin_eq_of_isLUB hs, principal_sJoin hB, ← sSup_image]
    exact isLUB_sSup (principal S '' B)

/-- Unfolding equation for `PaperLib.Order.SIdeal.principalHom`. -/
theorem principalHom_def : ⇑(principalHom S L) = principal S := rfl

@[simp, grind =] lemma principalHom_apply (x : L) : principalHom S L x = principal S x := rfl

/-- The canonical embedding `PaperLib.Order.SIdeal.principalHom S L` is injective. -/
theorem principalHom_injective : Function.Injective (principalHom S L) := principal_injective

/-- The canonical embedding `PaperLib.Order.SIdeal.principalHom S L` is dense. -/
theorem isDense_principalHom : (principalHom S L).IsDense :=
  .of_injective principalHom_injective

/-- The canonical embedding `PaperLib.Order.SIdeal.principalHom S L` is codense. -/
theorem isCodense_principalHom : (principalHom S L).IsCodense :=
  .of_injective principalHom_injective

variable (S) in
/-- The annihilator `\mathcal{S}`-ideal `P_x := {t : L | t ⊓ x = ⊥}` of an element `x : L`. -/
@[expose] def annihilator (x : L) : SIdeal S L where
  carrier := {t : L | t ⊓ x = ⊥}
  nonempty' := ⟨⊥, bot_inf_eq x⟩
  lower' := fun _ _ hab hb ↦
    le_bot_iff.mp ((inf_le_inf_right x hab).trans (Set.mem_ofPred_eq.mp hb).le)
  sJoin_mem' := fun {X} hX hXsel ↦ by
    rw [Set.mem_ofPred_eq, inf_comm, PartialFrame.inf_sJoin x hXsel]
    refine le_bot_iff.mp (PartialFrame.sJoin_le (S.inf_image_mem x hXsel) ?_)
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [inf_comm]
    exact (hX ht).le

/-- Unfolding equation for `PaperLib.Order.SIdeal.annihilator`. -/
theorem annihilator_def (x : L) :
    (annihilator S x : Set L) = {t : L | t ⊓ x = ⊥} := rfl

@[simp, norm_cast] lemma coe_annihilator (x : L) :
    (annihilator S x : Set L) = {t : L | t ⊓ x = ⊥} := rfl

@[simp, grind =] lemma mem_annihilator {x t : L} : t ∈ annihilator S x ↔ t ⊓ x = ⊥ := Iff.rfl

/-- In the frame `PaperLib.Order.SIdeal S L`, the annihilator ideal `P_x` equals the
pseudocomplement `(principal S x)ᶜ`. -/
theorem annihilator_eq_compl (x : L) : annihilator S x = (principal S x)ᶜ := by
  refine le_antisymm ?_ fun t ht ↦ ?_
  · refine le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (ext fun u ↦ ?_))
    exact ⟨fun h ↦ mem_bot.mpr ((inf_eq_left.mpr (mem_principal.mp h.1)).symm.trans
        (mem_annihilator.mp h.2)),
      fun h ↦ by rw [mem_bot.mp h]; exact ⟨bot_mem _, bot_mem _⟩⟩
  · rw [mem_annihilator]
    have hle : principal S (t ⊓ x) ≤ ⊥ := by
      rw [principal_inf, inf_comm]
      exact (inf_le_inf_left (principal S x) (principal_le_iff.mpr ht)).trans inf_compl_eq_bot.le
    exact mem_bot.mp (hle (mem_principal_self (t ⊓ x)))

@[simp] theorem annihilator_bot : annihilator S (⊥ : L) = ⊤ := by
  rw [annihilator_eq_compl, principal_bot, compl_bot]

@[simp] theorem annihilator_top : annihilator S (⊤ : L) = ⊥ := by
  rw [annihilator_eq_compl, principal_top, compl_top]

/-- `PaperLib.Order.SIdeal.annihilator` is antitone. -/
theorem annihilator_antitone : Antitone (annihilator S (L := L)) := by
  intro x y hxy
  rw [annihilator_eq_compl, annihilator_eq_compl]
  exact compl_anti (principal_mono hxy)

/-- A principal `\mathcal{S}`-ideal `principal S x` is complemented in `PaperLib.Order.SIdeal S L`
if and only if `x` is complemented in `L`. -/
theorem principal_sup_compl_eq_top_iff (x : L) :
    principal S x ⊔ (principal S x)ᶜ = ⊤ ↔ ∃ y : L, x ⊔ y = ⊤ ∧ x ⊓ y = ⊥ := by
  rw [← annihilator_eq_compl, eq_top_iff_top_mem, mem_sup_principal]
  refine ⟨fun ⟨y, hy, htop⟩ ↦ ⟨y, top_unique htop, ?_⟩, fun ⟨y, hsup, hinf⟩ ↦ ?_⟩
  · rw [inf_comm]; exact mem_annihilator.mp hy
  · refine ⟨y, mem_annihilator.mpr (inf_comm x y ▸ hinf), hsup.ge⟩

end Principal

/-! ### Universal property and functoriality of the free frame -/

section Universal

variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L] {M : Type u} [_root_.Order.Frame M]

/-- Universal property of the free frame: any `\mathcal{S}`-frame homomorphism `f : L → M` into a
full frame `M` extends to a frame homomorphism
`PaperLib.Order.SIdeal.lift f : FrameHom (SIdeal S L) M` sending `I ↦ ⨆ x ∈ I, f x`. -/
@[expose] def lift (f : PartialFrameHom S L M) : FrameHom (SIdeal S L) M where
  toFun I := ⨆ x ∈ I, f x
  map_inf' I J := by
    refine le_antisymm (le_inf (iSup₂_le fun x hx ↦ le_biSup f hx.1)
      (iSup₂_le fun x hx ↦ le_biSup f hx.2)) ?_
    rw [iSup₂_inf_eq]
    refine iSup₂_le fun x hxI ↦ ?_
    rw [inf_iSup₂_eq]
    refine iSup₂_le fun y hyJ ↦ ?_
    rw [← map_inf f x y]
    exact le_biSup f ⟨I.lower inf_le_left hxI, J.lower inf_le_right hyJ⟩
  map_top' := eq_top_iff.mpr ((map_top f).symm ▸ le_biSup f (mem_top ⊤))
  map_sSup' T := by
    let m : M := ⨆ I ∈ T, ⨆ x ∈ I, f x
    have hm : sSup ((fun I : SIdeal S L ↦ ⨆ x ∈ I, f x) '' T) = m := by
      rw [sSup_image]
    rw [hm]
    refine le_antisymm ?_ (iSup₂_le fun I hIT ↦ iSup₂_le fun x hxI ↦ le_biSup f (le_sSup hIT hxI))
    let K : SIdeal S L :=
      { carrier := {x : L | f x ≤ m}
        nonempty' := ⟨⊥, by simp [map_bot f]⟩
        lower' := fun a b hab hb ↦ (OrderHomClass.mono f hab).trans hb
        sJoin_mem' := fun {X} hX hXsel ↦ by
          change f (PartialFrame.sJoin X) ≤ m
          rw [f.map_sJoin hXsel, PartialFrame.sJoin_eq_sSup, sSup_image]
          exact iSup₂_le fun x hx ↦ hX hx }
    have hTK : sSup T ≤ K := sSup_le fun I hIT x hxI ↦
      le_trans (le_biSup f hxI) (le_biSup (fun J : SIdeal S L ↦ ⨆ y ∈ J, f y) hIT)
    exact iSup₂_le fun x hx ↦ hTK hx

/-- Unfolding equation for `PaperLib.Order.SIdeal.lift`. -/
theorem lift_def (f : PartialFrameHom S L M) :
    ⇑(lift f) = fun I : SIdeal S L ↦ ⨆ x ∈ I, f x := rfl

/-- Evaluation formula for `PaperLib.Order.SIdeal.lift`. -/
theorem lift_apply (f : PartialFrameHom S L M) (I : SIdeal S L) :
    lift f I = ⨆ x ∈ I, f x := rfl

/-- `PaperLib.Order.SIdeal.lift f` extends `f` along `PaperLib.Order.SIdeal.principal S`. -/
@[simp] theorem lift_principal (f : PartialFrameHom S L M) (x : L) :
    lift f (principal S x) = f x :=
  le_antisymm (iSup₂_le fun _ hy ↦ OrderHomClass.mono f hy) (le_biSup f (mem_principal_self x))

/-- Compatibility of `PaperLib.Order.SIdeal.lift` with `PaperLib.Order.SIdeal.principalHom` at the
morphism level. -/
theorem lift_comp_principalHom (f : PartialFrameHom S L M) :
    PartialFrameHom.comp (FrameHom.toPartialFrameHom (lift f) S) (principalHom S L) = f := by
  ext x; simp

/-- Uniqueness in the universal property of `PaperLib.Order.SIdeal S L`: any
`FrameHom (SIdeal S L) M` agreeing with `f` on principal ideals equals
`PaperLib.Order.SIdeal.lift f`. -/
theorem lift_unique (f : PartialFrameHom S L M) (g : FrameHom (SIdeal S L) M)
    (hg : ∀ x : L, g (principal S x) = f x) : g = lift f := by
  ext I
  conv_lhs => rw [← sSup_principal_eq I]
  rw [map_iSup₂ (f := g), lift_apply]
  simp only [hg]

/-- Equivalence between `\mathcal{S}`-frame homomorphisms `L → M` and frame homomorphisms
`PaperLib.Order.SIdeal S L → M`. -/
@[expose] def liftEquiv : PartialFrameHom S L M ≃ FrameHom (SIdeal S L) M where
  toFun := lift
  invFun g := PartialFrameHom.comp (FrameHom.toPartialFrameHom g S) (principalHom S L)
  left_inv f := lift_comp_principalHom f
  right_inv g := (lift_unique _ g fun _ ↦ rfl).symm

@[simp] theorem liftEquiv_apply (f : PartialFrameHom S L M) :
    liftEquiv f = lift f := rfl

@[simp] theorem liftEquiv_symm_apply (g : FrameHom (SIdeal S L) M) (x : L) :
    liftEquiv.symm g x = g (principal S x) := rfl

end Universal

section Functoriality

variable {S : SelectionFunction.{u}} {L M N : Type u}
  [DistribLattice L] [BoundedOrder L] [PartialFrame S L]
  [DistribLattice M] [BoundedOrder M] [PartialFrame S M]
  [DistribLattice N] [BoundedOrder N] [PartialFrame S N]

/-- Covariant functorial action `PaperLib.Order.SIdeal.map h : FrameHom (SIdeal S L) (SIdeal S M)`
induced by a partial frame homomorphism `h : PartialFrameHom S L M`. -/
@[expose] def map (h : PartialFrameHom S L M) : FrameHom (SIdeal S L) (SIdeal S M) :=
  lift (PartialFrameHom.comp (principalHom S M) h)

/-- Unfolding equation for `PaperLib.Order.SIdeal.map`. -/
theorem map_def (h : PartialFrameHom S L M) :
    ⇑(map h) = fun I : SIdeal S L ↦ ⨆ x ∈ I, principal S (h x) := rfl

/-- Evaluation formula for `PaperLib.Order.SIdeal.map`. -/
theorem map_apply (h : PartialFrameHom S L M) (I : SIdeal S L) :
    map h I = ⨆ x ∈ I, principal S (h x) := rfl

@[simp] theorem map_principal (h : PartialFrameHom S L M) (x : L) :
    map h (principal S x) = principal S (h x) :=
  lift_principal (PartialFrameHom.comp (principalHom S M) h) x

/-- `PaperLib.Order.SIdeal.map` sends the identity morphism to the identity frame homomorphism. -/
@[simp] theorem map_id : map (PartialFrameHom.id S L) = FrameHom.id (SIdeal S L) :=
  (lift_unique _ (FrameHom.id (SIdeal S L)) fun _ ↦ rfl).symm

/-- `PaperLib.Order.SIdeal.map` preserves composition of partial frame homomorphisms. -/
@[simp] theorem map_comp (k : PartialFrameHom S M N) (h : PartialFrameHom S L M) :
    map (PartialFrameHom.comp k h) = (map k).comp (map h) :=
  (lift_unique _ ((map k).comp (map h)) fun x ↦ by simp).symm

/-- Contravariant preimage map `PaperLib.Order.SIdeal.comap h : sInfHom (SIdeal S M) (SIdeal S L)`
sending `J ↦ h ⁻¹' J`, forming the right adjoint of `PaperLib.Order.SIdeal.map h`. -/
@[expose] def comap (h : PartialFrameHom S L M) : sInfHom (SIdeal S M) (SIdeal S L) where
  toFun J :=
    { carrier := h ⁻¹' (J : Set M)
      nonempty' := ⟨⊥, by rw [Set.mem_preimage, map_bot]; exact J.bot_mem⟩
      lower' := fun _ _ hab hb ↦ J.lower (OrderHomClass.mono h hab) hb
      sJoin_mem' := fun {X} hX hXsel ↦ by
        rw [Set.mem_preimage, h.map_sJoin hXsel]
        exact J.sJoin_mem (Set.image_subset_iff.mpr hX) (S.image_mem (h : InfTopHom L M) hXsel) }
  map_sInf' T := ext fun a ↦ by
    simp only [mem_sInf, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    change h a ∈ sInf T ↔ ∀ J ∈ T, h a ∈ J
    exact mem_sInf

/-- Unfolding equation for `PaperLib.Order.SIdeal.comap`. -/
theorem comap_def (h : PartialFrameHom S L M) (J : SIdeal S M) :
    (comap h J : Set L) = h ⁻¹' (J : Set M) := rfl

@[simp, norm_cast] lemma coe_comap (h : PartialFrameHom S L M) (J : SIdeal S M) :
    (comap h J : Set L) = h ⁻¹' (J : Set M) := rfl

@[simp, grind =] lemma mem_comap {h : PartialFrameHom S L M} {J : SIdeal S M} {x : L} :
    x ∈ comap h J ↔ h x ∈ J := Iff.rfl

@[simp] theorem comap_id : comap (PartialFrameHom.id S L) = sInfHom.id (SIdeal S L) := by
  ext J x; rfl

@[simp] theorem comap_comp (k : PartialFrameHom S M N) (h : PartialFrameHom S L M) :
    comap (PartialFrameHom.comp k h) = (comap h).comp (comap k) := by
  ext J x; rfl

/-- Adjunction equivalence
`PaperLib.Order.SIdeal.map h I ≤ J ↔ I ≤ PaperLib.Order.SIdeal.comap h J`. -/
theorem map_le_iff_le_comap (h : PartialFrameHom S L M) {I : SIdeal S L} {J : SIdeal S M} :
    map h I ≤ J ↔ I ≤ comap h J := by
  simp only [map_apply, iSup₂_le_iff, principal_le_iff]
  rfl

/-- `PaperLib.Order.SIdeal.map h` is left adjoint to `PaperLib.Order.SIdeal.comap h`. -/
theorem gc_map_comap (h : PartialFrameHom S L M) : GaloisConnection (map h) (comap h) :=
  fun _ _ ↦ map_le_iff_le_comap h

/-- Formula `PaperLib.Order.SIdeal.comap h J = sSup {I | PaperLib.Order.SIdeal.map h I ≤ J}`
identifying `comap h` with the canonical frame-homomorphism right adjoint of
`PaperLib.Order.SIdeal.map h`. -/
theorem comap_eq_sSup (h : PartialFrameHom S L M) (J : SIdeal S M) :
    comap h J = sSup {I : SIdeal S L | map h I ≤ J} :=
  le_antisymm (le_sSup ((map_le_iff_le_comap h).mpr le_rfl))
    (sSup_le fun _ hI ↦ (map_le_iff_le_comap h).mp hI)

/-- `PaperLib.Order.SIdeal.principalHom S L` is surjective if and only if every
`\mathcal{S}`-ideal of `L` is principal. -/
theorem principalHom_surjective_iff :
    Function.Surjective (principalHom S L) ↔ ∀ I : SIdeal S L, ∃ x : L, I = principal S x :=
  ⟨fun h I ↦ let ⟨x, hx⟩ := h I; ⟨x, hx.symm⟩, fun h I ↦ let ⟨x, hx⟩ := h I; ⟨x, hx.symm⟩⟩

/-- `PaperLib.Order.SIdeal.principalHom S L` is bijective if and only if every
`\mathcal{S}`-ideal of `L` is principal. -/
theorem principalHom_bijective_iff :
    Function.Bijective (principalHom S L) ↔ ∀ I : SIdeal S L, ∃ x : L, I = principal S x :=
  ⟨fun h ↦ principalHom_surjective_iff.mp h.2,
    fun h ↦ ⟨principalHom_injective, principalHom_surjective_iff.mpr h⟩⟩

end Functoriality

end SIdeal

/-! ### $\mathcal{S}$-Lindelöf elements -/

section SLindelof

/-- An element `a` of a full frame `M` is `\mathcal{S}`-Lindelöf (for a selection function `S`) if
whenever `a = sSup B` for a subset `B ⊆ M`, there exists a designated subset `D ⊆ B`
(`D ∈ S.selected M`) with `a = sSup D`. -/
@[expose] def IsSLindelof (S : SelectionFunction.{u}) {M : Type u} [_root_.Order.Frame M] (a : M) :
    Prop :=
  ∀ B : Set M, a = sSup B → ∃ D : Set M, D ⊆ B ∧ D ∈ S.selected M ∧ a = sSup D

/-- Unfolding equation for `PaperLib.Order.IsSLindelof`. -/
theorem isSLindelof_def (S : SelectionFunction.{u}) {M : Type u} [_root_.Order.Frame M] (a : M) :
    IsSLindelof S a =
      (∀ B : Set M, a = sSup B → ∃ D : Set M, D ⊆ B ∧ D ∈ S.selected M ∧ a = sSup D) := rfl

/-- Unfolding characterization of `PaperLib.Order.IsSLindelof`. -/
theorem isSLindelof_iff {S : SelectionFunction.{u}} {M : Type u} [_root_.Order.Frame M] {a : M} :
    IsSLindelof S a ↔
      ∀ B : Set M, a = sSup B → ∃ D : Set M, D ⊆ B ∧ D ∈ S.selected M ∧ a = sSup D := Iff.rfl

/-- In any full frame `M`, `PaperLib.Order.IsSLindelof S a` is equivalent to the inequality
formulation: whenever `a ≤ sSup B`, there exists `D ⊆ B` with `D ∈ S.selected M` and
`a ≤ sSup D`. -/
theorem isSLindelof_iff_le {S : SelectionFunction.{u}} {M : Type u} [_root_.Order.Frame M] {a : M} :
    IsSLindelof S a ↔
      ∀ B : Set M, a ≤ sSup B → ∃ D : Set M, D ⊆ B ∧ D ∈ S.selected M ∧ a ≤ sSup D := by
  refine ⟨fun ha B hB ↦ ?_, fun ha B hB ↦ ?_⟩
  · have h_eq : a = sSup ((fun b ↦ a ⊓ b) '' B) := by
      rw [sSup_image, ← inf_sSup_eq, inf_eq_left.mpr hB]
    obtain ⟨D', hD'sub, hD'sel, haD'⟩ := ha _ h_eq
    have hD'B : ∀ d ∈ D', ∃ b ∈ B, d ≤ b := fun d hd ↦ by
      obtain ⟨b, hbB, rfl⟩ := hD'sub hd
      exact ⟨b, hbB, inf_le_right⟩
    obtain ⟨D, hDsel, hDB, hDref⟩ := S.refinement hD'B hD'sel
    refine ⟨D, hDB, hDsel, haD'.le.trans (sSup_le fun d hd ↦ ?_)⟩
    obtain ⟨c, hcD, hdc⟩ := hDref d hd
    exact hdc.trans (le_sSup hcD)
  · obtain ⟨D, hDB, hDsel, haD⟩ := ha B hB.le
    exact ⟨D, hDB, hDsel, le_antisymm haD (hB ▸ sSup_le_sSup hDB)⟩

@[simp] theorem isSLindelof_bot (S : SelectionFunction.{u}) {M : Type u} [_root_.Order.Frame M] :
    IsSLindelof S (⊥ : M) :=
  fun _ _ ↦ ⟨∅, Set.empty_subset _, S.empty_mem, sSup_empty.symm⟩

/-- Binary joins of `\mathcal{S}`-Lindelöf elements are `\mathcal{S}`-Lindelöf. -/
theorem IsSLindelof.sup {S : SelectionFunction.{u}} {M : Type u} [_root_.Order.Frame M] {a b : M}
    (ha : IsSLindelof S a) (hb : IsSLindelof S b) : IsSLindelof S (a ⊔ b) := by
  rw [isSLindelof_iff_le] at ha hb ⊢
  intro B hB
  obtain ⟨D₁, hD₁B, hD₁sel, haD₁⟩ := ha B (le_sup_left.trans hB)
  obtain ⟨D₂, hD₂B, hD₂sel, hbD₂⟩ := hb B (le_sup_right.trans hB)
  exact ⟨D₁ ∪ D₂, Set.union_subset hD₁B hD₂B, PartialFrame.union_mem_selected hD₁sel hD₂sel,
    sup_le (haD₁.trans (sSup_le_sSup Set.subset_union_left))
      (hbD₂.trans (sSup_le_sSup Set.subset_union_right))⟩

/-- Designated joins of `\mathcal{S}`-Lindelöf elements are `\mathcal{S}`-Lindelöf. -/
theorem isSLindelof_sSup {S : SelectionFunction.{u}} {M : Type u} [_root_.Order.Frame M] {X : Set M}
    (hXsel : X ∈ S.selected M) (hX : ∀ x ∈ X, IsSLindelof S x) : IsSLindelof S (sSup X) := by
  rw [isSLindelof_iff_le]
  intro B hB
  have hmem : ∀ x ∈ X, ∃ D : Set M, D ⊆ B ∧ D ∈ S.selected M ∧ x ≤ sSup D := fun x hx ↦
    isSLindelof_iff_le.mp (hX x hx) B ((le_sSup hx).trans hB)
  classical
  let H : M → Set M := fun x ↦
    if hx : x ∈ X then (fun d ↦ x ⊓ d) '' (hmem x hx).choose else {x}
  have hH : ∀ x ∈ X, H x ∈ S.selected M ∧ IsLUB (H x) x := fun x hx ↦ by
    have hsp := (hmem x hx).choose_spec
    have hHx : H x = (fun d ↦ x ⊓ d) '' (hmem x hx).choose :=
      dite_eq_left_of_eq_true (eq_true hx)
    rw [hHx]
    refine ⟨S.inf_image_mem x hsp.2.1, ?_⟩
    have heq : sSup ((fun d ↦ x ⊓ d) '' (hmem x hx).choose) = x := by
      rw [sSup_image, ← inf_sSup_eq, inf_eq_left.mpr hsp.2.2]
    exact ⟨fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ inf_le_left, fun _ hu ↦ heq ▸ sSup_le fun _ hy ↦ hu hy⟩
  let E : Set M := ⋃ x ∈ X, H x
  have hEsel : E ∈ S.selected M := S.sUnion_mem H hXsel hH
  have hEB : ∀ e ∈ E, ∃ b ∈ B, e ≤ b := fun e he ↦ by
    rcases Set.mem_iUnion₂.mp he with ⟨x, hx, heH⟩
    have hHx : H x = (fun d ↦ x ⊓ d) '' (hmem x hx).choose :=
      dite_eq_left_of_eq_true (eq_true hx)
    rw [hHx] at heH
    obtain ⟨d, hd, rfl⟩ := heH
    exact ⟨d, (hmem x hx).choose_spec.1 hd, inf_le_right⟩
  obtain ⟨D, hDsel, hDB, hED⟩ := S.refinement hEB hEsel
  refine ⟨D, hDB, hDsel, sSup_le fun x hx ↦ ?_⟩
  have hxE : x ≤ sSup E :=
    (hH x hx).2.sSup_eq ▸ sSup_le_sSup (Set.subset_biUnion_of_mem hx)
  refine hxE.trans (sSup_le fun e he ↦ ?_)
  obtain ⟨c, hcD, hec⟩ := hED e he
  exact hec.trans (le_sSup hcD)

/-- Order isomorphisms preserve `\mathcal{S}`-Lindelöf elements. -/
theorem IsSLindelof.of_orderIso {S : SelectionFunction.{u}} {M N : Type u}
    [_root_.Order.Frame M] [_root_.Order.Frame N] (e : M ≃o N) {a : M} (ha : IsSLindelof S a) :
    IsSLindelof S (e a) := by
  intro B hB
  let B' : Set M := e.symm '' B
  have hB' : a = sSup B' := by
    calc a = e.symm (e a) := (e.symm_apply_apply a).symm
      _ = e.symm (sSup B) := by rw [hB]
      _ = sSup B' := map_sSup e.symm B
  obtain ⟨D', hD'sub, hD'sel, haD'⟩ := ha B' hB'
  refine ⟨e '' D', ?_, S.image_mem_of_orderIso e hD'sel, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hyB, hyx⟩ := hD'sub hx
    rw [← hyx, e.apply_symm_apply]
    exact hyB
  · calc e a = e (sSup D') := by rw [haD']
      _ = sSup (e '' D') := map_sSup e D'

/-- Order isomorphisms preserve and reflect `\mathcal{S}`-Lindelöf elements. -/
theorem isSLindelof_orderIso_iff {S : SelectionFunction.{u}} {M N : Type u}
    [_root_.Order.Frame M] [_root_.Order.Frame N] (e : M ≃o N) {a : M} :
    IsSLindelof S (e a) ↔ IsSLindelof S a :=
  ⟨fun h ↦ by simpa [e.symm_apply_apply] using h.of_orderIso e.symm, fun h ↦ h.of_orderIso e⟩

end SLindelof

namespace SIdeal

section SLindelofCharacterization

variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- Every principal `\mathcal{S}`-ideal `PaperLib.Order.SIdeal.principal S x` is an
`\mathcal{S}`-Lindelöf element of `PaperLib.Order.SIdeal S L`. -/
theorem isSLindelof_principal (x : L) : Order.IsSLindelof S (principal S x) := by
  intro B hB
  have hxB : x ∈ sSup B := hB ▸ mem_principal_self x
  obtain ⟨X, hXB, hXsel, hx⟩ := mem_sSup_iff.mp hxB
  let X' : Set (SIdeal S L) := (principalHom S L : InfTopHom L (SIdeal S L)) '' X
  have hX'sel : X' ∈ S.selected (SIdeal S L) :=
    S.image_mem (principalHom S L : InfTopHom L (SIdeal S L)) hXsel
  have hX'B : ∀ I' ∈ X', ∃ J ∈ B, I' ≤ J := by
    rintro _ ⟨t, htX, rfl⟩
    obtain ⟨J, hJB, htJ⟩ := Set.mem_iUnion₂.mp (hXB htX)
    exact ⟨J, hJB, principal_le_iff.mpr htJ⟩
  obtain ⟨D, hDsel, hDB, hX'D⟩ := S.refinement hX'B hX'sel
  refine ⟨D, hDB, hDsel, le_antisymm ?_ (hB ▸ sSup_le_sSup hDB)⟩
  rw [hx, principal_sJoin hXsel]
  refine iSup₂_le fun t htX ↦ ?_
  obtain ⟨J, hJD, htJ⟩ := hX'D (principal S t) ⟨t, htX, rfl⟩
  exact htJ.trans (le_sSup hJD)

/-- Characterization of `\mathcal{S}`-Lindelöf elements of `PaperLib.Order.SIdeal S L`: an
`\mathcal{S}`-ideal `I` is `\mathcal{S}`-Lindelöf if and only if `I` is principal. -/
theorem isSLindelof_iff_exists_principal {I : SIdeal S L} :
    Order.IsSLindelof S I ↔ ∃ x : L, I = principal S x := by
  refine ⟨fun hI ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ isSLindelof_principal x⟩
  let B : Set (SIdeal S L) := principal S '' (I : Set L)
  have hIB : I = sSup B := by
    rw [sSup_image]
    simpa only [SetLike.mem_coe] using (sSup_principal_eq I).symm
  obtain ⟨D, hDB, hDsel, hID⟩ := hI B hIB
  have hDrange : D ⊆ Set.range (principalHom S L : InfTopHom L (SIdeal S L)) :=
    hDB.trans (Set.image_subset_range _ _)
  obtain ⟨X, hXsel, hXD⟩ :=
    S.exists_preimage_mem (principalHom S L : InfTopHom L (SIdeal S L)) hDrange hDsel
  refine ⟨PartialFrame.sJoin X, ?_⟩
  rw [hID, ← hXD, sSup_image]
  change (⨆ x ∈ X, principal S x) = principal S (PartialFrame.sJoin X)
  exact (principal_sJoin hXsel).symm

end SLindelofCharacterization

/-! ### `[Nontrivial]` non-principal ideal witness -/

/-- The `SelectionFunction.finite`-ideal of finite subsets of `ℕ` in the partial frame
`Set ℕ`. -/
@[expose] def finiteNat : SIdeal SelectionFunction.finite.{0} (Set ℕ) where
  carrier := {s : Set ℕ | s.Finite}
  nonempty' := ⟨∅, Set.finite_empty⟩
  lower' := fun _ _ h hab ↦ hab.subset h
  sJoin_mem' := fun hX hXsel ↦ by
    rw [PartialFrame.sJoin_eq_sSup, Set.sSup_eq_sUnion]
    exact (SelectionFunction.mem_finite_selected.mp hXsel).sUnion fun _ hs ↦ hX hs

/-- Non-tautology `[Nontrivial]` witness: `PaperLib.Order.SIdeal.finiteNat` is neither principal
nor `SelectionFunction.finite`-Lindelöf in
`PaperLib.Order.SIdeal SelectionFunction.finite (Set ℕ)`. -/
theorem not_isSLindelof_finiteNat : ¬ Order.IsSLindelof SelectionFunction.finite.{0} finiteNat := by
  rw [isSLindelof_iff_exists_principal]
  rintro ⟨A, hA⟩
  have hAfin : A ∈ finiteNat := hA ▸ mem_principal_self A
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset hAfin.toFinset
  have hmem : ({n} : Set ℕ) ∈ finiteNat := Set.finite_singleton n
  rw [hA, mem_principal, Set.singleton_subset_iff] at hmem
  exact hn (hAfin.mem_toFinset.mpr hmem)

end SIdeal

end Order

end PaperLib
