module

public import Mathlib.Order.Irreducible
public import Mathlib.Order.Sigma
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Young.Addable

/-!
# Finite Lower Sets and Stanley's Fundamental Theorem for Finitary Distributive Lattices

This module develops the order and lattice theory of **finite lower sets** (`FinLowerSet P`) of an
arbitrary preordered or partially ordered set `P`, culminating in Stanley's **Fundamental Theorem
for Finitary Distributive Lattices (FTFDL)** and bridges to coproducts, `LowerSet`, and Young's
lattice (`YoungDiagram`):

1. **Core carrier and finitary lattice structure (`FinLowerSet`)**: `FinLowerSet P` bundles a
   `Finset P` with `IsLowerSet (carrier : Set P)`. Without assuming `[DecidableEq P]`,
   `FinLowerSet P` carries a canonical `SetLike`, `PartialOrder`, `DistribLattice`, `OrderBot`,
   nonempty family intersections `FinLowerSet.biInter`, modular grading cardinality
   `FinLowerSet.card` (`card_sup_add_card_inf`, `WellFoundedLT`), `LocallyFiniteOrderBot`
   (`card_Iic_le_two_pow`), and `LocallyFiniteOrder`.
2. **Deletion points, insertion points, and covering relations**: on any partial order `P`,
   `FinLowerSet.deletionPoints` filters the maximal elements of `I`, `FinLowerSet.eraseMax` deletes
   a maximal element, `FinLowerSet.IsInsertionPoint` cuts out elements outside `I` whose strict
   lower shadow lies in `I`, and `FinLowerSet.insertPoint` adjoins an insertion point. Lower,
   upper, and unit-cardinality covers in `FinLowerSet P` are characterized unconditionally via
   `FinLowerSet.covBy_iff_exists_eraseMax`, `FinLowerSet.lowerCoverEquivDeletionPoints`,
   `FinLowerSet.covBy_iff_exists_insertPoint`, `FinLowerSet.upperCoverEquivInsertionPoints`, and
   `FinLowerSet.covBy_iff_le_and_card_eq`.
3. **Principal ideals and Stanley's FTFDL**: when `[PartialOrder P] [LocallyFiniteOrderBot P]`,
   principal ideals `FinLowerSet.Iic` (`FinLowerSet.IicOrderEmbedding`) establish
   `OrderIso.supIrredFinLowerSet : P ≃o {I : FinLowerSet P // SupIrred I}`. Conversely, for any
   finitary distributive lattice `L` (`[DistribLattice L] [OrderBot L] [LocallyFiniteOrderBot L]`),
   `L` is well-founded downward (`wellFoundedLT_of_locallyFiniteOrderBot`), join-irreducibles have
   a unique lower cover (`Order.supIrred_iff_natCard_covBy_eq_one`) and satisfy
   `LocallyFiniteOrderBot`, and `OrderIso.finLowerSetSupIrred :
   L ≃o FinLowerSet {p : L // SupIrred p}` reconstructs `L` via `I ↦ I.carrier.sup Subtype.val`.
4. **Coproducts, `LowerSet` bridge, Young's lattice, and sharpness benchmarks**: disjoint sum and
   indexed sigma decompositions (`FinLowerSet.sumOrderIso`, `FinLowerSet.sigmaOrderIso`), finite
   poset equivalence `FinLowerSet.orderIsoLowerSet`, Young's lattice isomorphism
   `YoungDiagram.orderIsoFinLowerSet` identifying deletion points with `YoungDiagram.corners` and
   insertion points with `YoungDiagram.IsAddable`, infinite intended-domain witness
   `FinLowerSet (ℕ × ℕ)`, and collapse of `FinLowerSet ℤ` demonstrating sharpness of
   `[LocallyFiniteOrderBot P]`.

## Main declarations

- `FinLowerSet`, `FinLowerSet.biInter`, `FinLowerSet.card`, `FinLowerSet.card_sup_add_card_inf`,
  `FinLowerSet.instDistribLattice`, `FinLowerSet.instOrderBot`, `FinLowerSet.instWellFoundedLT`,
  `FinLowerSet.instLocallyFiniteOrderBot`, `FinLowerSet.instLocallyFiniteOrder`
- `FinLowerSet.deletionPoints`, `FinLowerSet.isAntichain_deletionPoints`,
  `FinLowerSet.exists_mem_deletionPoints_ge`, `FinLowerSet.eraseMax`,
  `FinLowerSet.covBy_iff_exists_eraseMax`, `FinLowerSet.lowerCoverEquivDeletionPoints`
- `FinLowerSet.IsInsertionPoint`, `FinLowerSet.isInsertionPoint_iff_minimal_notMem`,
  `FinLowerSet.isAntichain_isInsertionPoint`, `FinLowerSet.insertPoint`,
  `FinLowerSet.covBy_iff_exists_insertPoint`, `FinLowerSet.upperCoverEquivInsertionPoints`,
  `FinLowerSet.covBy_iff_le_and_card_eq`
- `FinLowerSet.Iic`, `FinLowerSet.Iio`, `FinLowerSet.eraseMax_Iic_eq_Iio`,
  `FinLowerSet.card_Iic_eq_card_Iio_add_one`, `FinLowerSet.IicOrderEmbedding`,
  `FinLowerSet.spanFinset`, `FinLowerSet.supIrred_Iic`, `FinLowerSet.supIrred_iff_exists_Iic`,
  `OrderIso.supIrredFinLowerSet`
- `Order.wellFoundedLT_of_locallyFiniteOrderBot`, `Order.supIrred_iff_existsUnique_covBy`,
  `Order.supIrred_iff_natCard_covBy_eq_one`,
  `FinLowerSet.instLocallyFiniteOrderBotSubtypeSupIrred`,
  `FinLowerSet.ofSupIrredLe`, `OrderIso.finLowerSetSupIrred`
- `FinLowerSet.sumOrderIso`, `FinLowerSet.card_sumOrderIso`, `FinLowerSet.sigmaFiber`,
  `FinLowerSet.sigmaOrderIso`, `FinLowerSet.card_sigmaOrderIso`,
  `FinLowerSet.toLowerSetOrderEmbedding`, `FinLowerSet.orderIsoLowerSet`,
  `YoungDiagram.orderIsoFinLowerSet`, `YoungDiagram.deletionPoints_orderIsoFinLowerSet`,
  `YoungDiagram.isInsertionPoint_orderIsoFinLowerSet`, `YoungDiagram.lowerCoverEquivCorners`,
  `YoungDiagram.upperCoverEquivAddables`
- `FinLowerSet.card_Iic_natProd`, `FinLowerSet.instInfiniteNatProd`,
  `FinLowerSet.eq_bot_of_noMinOrder`, `FinLowerSet.instUniqueOfNoMinOrder`,
  `FinLowerSet.int_eq_bot`, `FinLowerSet.subsingleton_int`, `FinLowerSet.isEmpty_supIrred_int`,
  `FinLowerSet.not_nonempty_orderIso_supIrred_int`
-/

public section

namespace PaperLib

/-! ### 1. Core Carrier and Finitary Distributive Lattice Structure -/

/-- A **finite lower set** (or finite order ideal) of a preordered type `P` is a finite subset of
`P` that is downward closed with respect to `(· ≤ ·)`. -/
structure FinLowerSet (P : Type*) [Preorder P] where
  /-- The underlying finite set of elements of the lower set. -/
  carrier : Finset P
  /-- Downward closure of `carrier` as a subset of `P`. -/
  lower' : IsLowerSet (carrier : Set P)

namespace FinLowerSet
section Preorder
variable {P : Type*} [Preorder P]

/-- Coercion from a finite lower set `I : FinLowerSet P` to `(I.carrier : Set P)`. -/
instance instSetLike : SetLike (FinLowerSet P) P where
  coe I := (I.carrier : Set P)
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases Finset.coe_inj.mp h; rfl

@[ext] theorem ext {I J : FinLowerSet P} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

/-- Inclusion partial order on `FinLowerSet P`, given by `I ≤ J ↔ (I : Set P) ⊆ J`. -/
instance instPartialOrder : PartialOrder (FinLowerSet P) := .ofSetLike (FinLowerSet P)

/-- Every `I : FinLowerSet P` is downward closed as a subset of `P`. -/
protected lemma lower (I : FinLowerSet P) : IsLowerSet (I : Set P) := I.lower'

@[simp, grind =] lemma coe_carrier (I : FinLowerSet P) : (I.carrier : Set P) = I := by rfl

@[simp, grind =] lemma mem_carrier {I : FinLowerSet P} {x : P} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp, grind =] lemma coe_mk (s : Finset P) (hs : IsLowerSet (s : Set P)) :
    ((⟨s, hs⟩ : FinLowerSet P) : Set P) = s := by rfl

@[simp, grind =] lemma mem_mk {s : Finset P} {hs : IsLowerSet (s : Set P)} {x : P} :
    x ∈ (⟨s, hs⟩ : FinLowerSet P) ↔ x ∈ s := Iff.rfl

/-- Inclusion of underlying sets characterizes the order on `FinLowerSet P`. -/
@[grind =] lemma coe_subset_coe {I J : FinLowerSet P} : (I : Set P) ⊆ J ↔ I ≤ J :=
  SetLike.coe_subset_coe

@[simp, grind =] lemma carrier_subset_carrier {I J : FinLowerSet P} :
    I.carrier ⊆ J.carrier ↔ I ≤ J := Iff.rfl

@[simp, grind =] lemma carrier_ssubset_carrier {I J : FinLowerSet P} :
    I.carrier ⊂ J.carrier ↔ I < J := SetLike.coe_ssubset_coe

/-- Equality of underlying sets characterizes equality in `FinLowerSet P`. -/
@[grind =] lemma coe_inj {I J : FinLowerSet P} : (I : Set P) = J ↔ I = J := SetLike.coe_set_eq

@[simp, grind =] lemma carrier_inj {I J : FinLowerSet P} : I.carrier = J.carrier ↔ I = J :=
  ⟨fun h ↦ ext fun x ↦ by rw [← mem_carrier, h, mem_carrier], congrArg carrier⟩

/-- Pointwise union of finite lower sets, constructed classically without `[DecidableEq P]`. -/
noncomputable instance instMax : Max (FinLowerSet P) where
  max I J :=
    let _ := Classical.decEq P
    ⟨I.carrier ∪ J.carrier, by rw [Finset.coe_union]; exact I.lower.union J.lower⟩

/-- Pointwise intersection of finite lower sets, constructed classically without
`[DecidableEq P]`. -/
noncomputable instance instMin : Min (FinLowerSet P) where
  min I J :=
    let _ := Classical.decEq P
    ⟨I.carrier ∩ J.carrier, by rw [Finset.coe_inter]; exact I.lower.inter J.lower⟩

/-- Finite lower sets of a preordered type `P` form a distributive lattice under inclusion, union,
and intersection. -/
noncomputable instance instDistribLattice : DistribLattice (FinLowerSet P) where
  __ := instPartialOrder
  sup := max
  inf := min
  le_sup_left I J _ hx := by
    let _ := Classical.decEq P; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hx)
  le_sup_right I J _ hx := by
    let _ := Classical.decEq P; exact Finset.mem_coe.mpr (Finset.mem_union_right _ hx)
  sup_le I J K hIK hJK _ hx := by
    let _ := Classical.decEq P
    exact (Finset.mem_union.mp (Finset.mem_coe.mp hx)).elim (hIK ·) (hJK ·)
  inf_le_left I J _ hx := by
    let _ := Classical.decEq P; exact Finset.mem_coe.mpr (Finset.mem_inter.mp hx).1
  inf_le_right I J _ hx := by
    let _ := Classical.decEq P; exact Finset.mem_coe.mpr (Finset.mem_inter.mp hx).2
  le_inf I J K hIJ hIK _ hx := by
    let _ := Classical.decEq P; exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hIJ hx, hIK hx⟩)
  le_sup_inf I J K _ hx := by
    let _ := Classical.decEq P
    rcases Finset.mem_inter.mp (Finset.mem_coe.mp hx) with ⟨hxIJ, hxIK⟩
    rcases Finset.mem_union.mp hxIJ with hxI | hxJ
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hxI)
    · rcases Finset.mem_union.mp hxIK with hxI | hxK
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hxI)
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxJ, hxK⟩))

/-- The empty finite lower set is the bottom element `⊥ : FinLowerSet P`. -/
instance instOrderBot : OrderBot (FinLowerSet P) where
  bot := ⟨∅, by rw [Finset.coe_empty]; exact isLowerSet_empty⟩
  bot_le _ _ hx := False.elim (Finset.notMem_empty _ hx)

/-- `FinLowerSet P` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (FinLowerSet P) := ⟨⊥⟩

@[simp, norm_cast, grind =]
lemma coe_sup (I J : FinLowerSet P) : ((I ⊔ J : FinLowerSet P) : Set P) = (I : Set P) ∪ J := by
  let _ := Classical.decEq P; exact Finset.coe_union I.carrier J.carrier

@[simp, norm_cast, grind =]
lemma coe_inf (I J : FinLowerSet P) : ((I ⊓ J : FinLowerSet P) : Set P) = (I : Set P) ∩ J := by
  let _ := Classical.decEq P; exact Finset.coe_inter I.carrier J.carrier

@[simp, norm_cast, grind =] lemma coe_bot : ((⊥ : FinLowerSet P) : Set P) = ∅ := Finset.coe_empty

@[simp] lemma notMem_bot (x : P) : x ∉ (⊥ : FinLowerSet P) := Finset.notMem_empty x

@[simp, grind =] lemma mem_sup {I J : FinLowerSet P} {x : P} : x ∈ I ⊔ J ↔ x ∈ I ∨ x ∈ J := by
  rw [← SetLike.mem_coe, coe_sup, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe]

@[simp, grind =] lemma mem_inf {I J : FinLowerSet P} {x : P} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := by
  rw [← SetLike.mem_coe, coe_inf, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe]

@[simp, grind =] lemma carrier_bot : (⊥ : FinLowerSet P).carrier = ∅ := by rfl

@[simp, grind =] lemma carrier_sup [DecidableEq P] (I J : FinLowerSet P) :
    (I ⊔ J).carrier = I.carrier ∪ J.carrier := by
  ext x; rw [mem_carrier, mem_sup, Finset.mem_union, mem_carrier, mem_carrier]

@[simp, grind =] lemma carrier_inf [DecidableEq P] (I J : FinLowerSet P) :
    (I ⊓ J).carrier = I.carrier ∩ J.carrier := by
  ext x; rw [mem_carrier, mem_inf, Finset.mem_inter, mem_carrier, mem_carrier]

@[simp, grind =] lemma coe_nonempty {I : FinLowerSet P} : (I : Set P).Nonempty ↔ I ≠ ⊥ := by
  rw [Set.nonempty_iff_ne_empty, ← coe_bot, SetLike.coe_ne_coe]

@[simp, grind =] lemma carrier_nonempty {I : FinLowerSet P} : I.carrier.Nonempty ↔ I ≠ ⊥ := by
  rw [← Finset.coe_nonempty, coe_carrier, coe_nonempty]

/-- Nonempty intersection of an arbitrary nonempty family `S : Set (FinLowerSet P)` of finite lower
sets, closed in `FinLowerSet P` since it lies inside any member of `S`. -/
noncomputable def biInter {S : Set (FinLowerSet P)} (hS : S.Nonempty) : FinLowerSet P :=
  let _ := Classical.decPred (fun x : P ↦ ∀ I ∈ S, x ∈ I)
  ⟨hS.some.carrier.filter fun x ↦ ∀ I ∈ S, x ∈ I, by
    intro a b hab ha
    simp only [Finset.mem_coe, Finset.mem_filter, mem_carrier] at ha ⊢
    exact ⟨hS.some.lower hab ha.1, fun I hI ↦ I.lower hab (ha.2 I hI)⟩⟩

/-- Definitional unfolding of `FinLowerSet.biInter`. -/
lemma biInter_def {S : Set (FinLowerSet P)} (hS : S.Nonempty) :
    biInter hS = (let _ := Classical.decPred (fun x : P ↦ ∀ I ∈ S, x ∈ I)
      ⟨hS.some.carrier.filter fun x ↦ ∀ I ∈ S, x ∈ I, by
        intro a b hab ha
        simp only [Finset.mem_coe, Finset.mem_filter, mem_carrier] at ha ⊢
        exact ⟨hS.some.lower hab ha.1, fun I hI ↦ I.lower hab (ha.2 I hI)⟩⟩) := by rfl

@[simp, norm_cast, grind =]
lemma coe_biInter {S : Set (FinLowerSet P)} (hS : S.Nonempty) :
    ((biInter hS : FinLowerSet P) : Set P) = ⋂ I ∈ S, (I : Set P) := by
  let _ := Classical.decPred (fun x : P ↦ ∀ I ∈ S, x ∈ I)
  ext x
  simp only [biInter_def, coe_mk, Finset.mem_filter, mem_carrier, Set.mem_iInter, SetLike.mem_coe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h hS.some hS.some_mem, h⟩⟩

@[simp, grind =]
lemma mem_biInter {S : Set (FinLowerSet P)} (hS : S.Nonempty) {x : P} :
    x ∈ biInter hS ↔ ∀ I ∈ S, x ∈ I := by
  rw [← SetLike.mem_coe, coe_biInter, Set.mem_iInter₂]
  simp only [SetLike.mem_coe]

/-- The cardinality (rank) of a finite lower set `I`, defined as `I.carrier.card`. -/
def card (I : FinLowerSet P) : ℕ := I.carrier.card

/-- Definitional unfolding of `FinLowerSet.card`. -/
lemma card_def (I : FinLowerSet P) : I.card = I.carrier.card := by rfl

@[simp, grind =] lemma card_bot : (⊥ : FinLowerSet P).card = 0 := by rfl

/-- `FinLowerSet.card` is monotone with respect to inclusion. -/
lemma card_mono : Monotone (card (P := P)) := fun _ _ h ↦ Finset.card_le_card h

/-- Strict inclusion of finite lower sets strictly increases cardinality. -/
lemma card_lt_card {I J : FinLowerSet P} (h : I < J) : I.card < J.card :=
  Finset.card_lt_card (carrier_ssubset_carrier.mpr h)

@[simp, grind =] lemma card_eq_zero {I : FinLowerSet P} : I.card = 0 ↔ I = ⊥ := by
  rw [card_def, Finset.card_eq_zero, ← carrier_bot, carrier_inj]

/-- A finite lower set is `⊥` if and only if its cardinality is `0`. -/
lemma eq_bot_iff_card_eq_zero {I : FinLowerSet P} : I = ⊥ ↔ I.card = 0 := card_eq_zero.symm

/-- Modular rank law on `FinLowerSet P`: `|I ⊔ K| + |I ⊓ K| = |I| + |K|`. -/
theorem card_sup_add_card_inf (I K : FinLowerSet P) :
    (I ⊔ K).card + (I ⊓ K).card = I.card + K.card := by
  let _ := Classical.decEq P
  rw [card_def, card_def, card_def, card_def, carrier_sup, carrier_inf,
    Finset.card_union_add_card_inter]

/-- Inclusion on `FinLowerSet P` is well-founded below via `FinLowerSet.card`. -/
instance instWellFoundedLT : WellFoundedLT (FinLowerSet P) :=
  StrictMono.wellFoundedLT (f := card) fun _ _ h ↦ card_lt_card h

/-- Finite set of all `J : FinLowerSet P` with `J ≤ I`, embedded via `I.carrier.powerset`. -/
noncomputable def powersetLower (I : FinLowerSet P) : Finset (FinLowerSet P) :=
  let _ := Classical.decPred (fun s : Finset P ↦ IsLowerSet (s : Set P))
  (I.carrier.powerset.subtype fun s : Finset P ↦ IsLowerSet (s : Set P)).map
    ⟨fun s ↦ ⟨s.1, s.2⟩, fun _ _ h ↦ Subtype.ext (congrArg FinLowerSet.carrier h)⟩

@[simp] lemma mem_powersetLower {I J : FinLowerSet P} : J ∈ I.powersetLower ↔ J ≤ I := by
  let _ := Classical.decPred (fun s : Finset P ↦ IsLowerSet (s : Set P))
  simp only [powersetLower, Finset.mem_map, Finset.mem_subtype, Finset.mem_powerset]
  exact ⟨fun ⟨s, hs, hJ⟩ ↦ hJ ▸ hs, fun hJI ↦ ⟨⟨J.carrier, J.lower'⟩, hJI, rfl⟩⟩

/-- Every principal lower interval `{J : FinLowerSet P | J ≤ I}` embeds into `I.carrier.powerset`,
giving `LocallyFiniteOrderBot (FinLowerSet P)` without `[DecidableEq P]`. -/
noncomputable instance instLocallyFiniteOrderBot : LocallyFiniteOrderBot (FinLowerSet P) :=
  let _ := Classical.decEq (FinLowerSet P)
  LocallyFiniteOrderBot.ofIic (FinLowerSet P) powersetLower fun _ _ ↦ mem_powersetLower

/-- The principal downset `[⊥, I]` in `FinLowerSet P` has size at most `2 ^ I.card`. -/
theorem card_Iic_le_two_pow (I : FinLowerSet P) : (Finset.Iic I).card ≤ 2 ^ I.card := by
  let _ := Classical.decPred (fun s : Finset P ↦ IsLowerSet (s : Set P))
  have hIic : Finset.Iic I = I.powersetLower := by ext J; simp
  rw [hIic, powersetLower, Finset.card_map, Finset.card_subtype, card_def, ← Finset.card_powerset]
  exact Finset.card_filter_le _ _

/-- Every closed interval `[I, J]` in `FinLowerSet P` is finite, giving
`LocallyFiniteOrder (FinLowerSet P)` without `[DecidableEq P]`. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder (FinLowerSet P) :=
  let _ := Classical.decEq (FinLowerSet P)
  LocallyFiniteOrder.ofIcc (FinLowerSet P)
    (fun I J ↦
      let _ := Classical.decPred (fun K : FinLowerSet P ↦ I ≤ K)
      J.powersetLower.filter fun K ↦ I ≤ K)
    fun I J K ↦ by
      let _ := Classical.decPred (fun K : FinLowerSet P ↦ I ≤ K)
      rw [Finset.mem_filter, mem_powersetLower, and_comm]

end Preorder

/-! ### 2. Deletion Points, Insertion Points, and Covering Relations -/

section Covering
variable {P : Type*} [PartialOrder P]

/-- The finite set of **deletion points** (maximal elements) of `I : FinLowerSet P`: elements
`x ∈ I` whose removal alone leaves a finite lower set. -/
noncomputable def deletionPoints (I : FinLowerSet P) : Finset P :=
  let _ := Classical.decPred (fun x : P ↦ Maximal (· ∈ I) x)
  I.carrier.filter fun x ↦ Maximal (· ∈ I) x

/-- Definitional unfolding of `FinLowerSet.deletionPoints`. -/
lemma deletionPoints_def (I : FinLowerSet P) :
    I.deletionPoints =
      @Finset.filter P (fun x ↦ Maximal (· ∈ I) x) (Classical.decPred _) I.carrier := by rfl

@[simp, grind =] lemma mem_deletionPoints {I : FinLowerSet P} {x : P} :
    x ∈ I.deletionPoints ↔ Maximal (· ∈ I) x := by
  let _ := Classical.decPred (fun y : P ↦ Maximal (· ∈ I) y)
  rw [deletionPoints_def, Finset.mem_filter, mem_carrier, and_iff_right_iff_imp]; exact Maximal.prop

/-- Every deletion point of `I` belongs to `I.carrier`. -/
lemma deletionPoints_subset (I : FinLowerSet P) : I.deletionPoints ⊆ I.carrier := by
  let _ := Classical.decPred (fun y : P ↦ Maximal (· ∈ I) y); exact Finset.filter_subset _ _

@[simp, grind =] lemma deletionPoints_bot : (⊥ : FinLowerSet P).deletionPoints = ∅ := by
  ext x; simp [Maximal]

/-- A finite lower set `I` has at least one deletion point if and only if `I ≠ ⊥`. -/
theorem deletionPoints_nonempty_iff {I : FinLowerSet P} :
    I.deletionPoints.Nonempty ↔ I ≠ ⊥ :=
  ⟨fun ⟨x, hx⟩ hI ↦ notMem_bot x (hI ▸ (mem_deletionPoints.mp hx).prop), fun hI ↦
    let ⟨x, hx⟩ := I.carrier.finite_toSet.exists_maximal (coe_nonempty.mpr hI)
    ⟨x, mem_deletionPoints.mpr hx⟩⟩

/-- The deletion points of `I : FinLowerSet P` form an antichain in `P`. -/
theorem isAntichain_deletionPoints (I : FinLowerSet P) :
    IsAntichain (· ≤ ·) (I.deletionPoints : Set P) := fun _ hx _ hy hne hle ↦
  hne (le_antisymm hle ((mem_deletionPoints.mp (Finset.mem_coe.mp hx)).le_of_ge
    (mem_deletionPoints.mp (Finset.mem_coe.mp hy)).prop hle))

/-- Every element `y ∈ I` lies below at least one deletion point `x ∈ I.deletionPoints`. -/
theorem exists_mem_deletionPoints_ge {I : FinLowerSet P} {y : P} (hy : y ∈ I) :
    ∃ x ∈ I.deletionPoints, y ≤ x := by
  have hfin : {z : P | z ∈ I ∧ y ≤ z}.Finite := I.carrier.finite_toSet.subset fun _ hz ↦ hz.1
  obtain ⟨x, hx⟩ := hfin.exists_maximal ⟨y, hy, le_rfl⟩
  exact ⟨x, mem_deletionPoints.mpr ⟨hx.prop.1, fun z hzI hxz ↦
    hx.le_of_ge ⟨hzI, hx.prop.2.trans hxz⟩ hxz⟩, hx.prop.2⟩

/-- Removing a maximal element `x` from `I : FinLowerSet P` produces a finite lower set with
underlying set `(I : Set P) \ {x}`. -/
noncomputable def eraseMax (I : FinLowerSet P) {x : P} (hx : Maximal (· ∈ I) x) : FinLowerSet P :=
  let _ := Classical.decEq P
  ⟨I.carrier.erase x, by
    rw [Finset.coe_erase]; exact I.lower.erase fun _ hb hxb ↦ le_antisymm (hx.le_of_ge hb hxb) hxb⟩

/-- Definitional unfolding of `FinLowerSet.eraseMax`. -/
lemma eraseMax_def (I : FinLowerSet P) {x : P} (hx : Maximal (· ∈ I) x) :
    I.eraseMax hx = (let _ := Classical.decEq P
      ⟨I.carrier.erase x, by
        rw [Finset.coe_erase]
        exact I.lower.erase fun _ hb hxb ↦ le_antisymm (hx.le_of_ge hb hxb) hxb⟩) := by rfl

@[simp, norm_cast, grind =]
lemma coe_eraseMax (I : FinLowerSet P) {x : P} (hx : Maximal (· ∈ I) x) :
    ((I.eraseMax hx : FinLowerSet P) : Set P) = (I : Set P) \ {x} := by
  let _ := Classical.decEq P; exact I.carrier.coe_erase x

@[simp, grind =] lemma mem_eraseMax_iff {I : FinLowerSet P} {x : P} (hx : Maximal (· ∈ I) x)
    {y : P} : y ∈ I.eraseMax hx ↔ y ∈ I ∧ y ≠ x := by
  rw [← SetLike.mem_coe, coe_eraseMax, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe]

@[simp, grind =] lemma carrier_eraseMax [DecidableEq P] (I : FinLowerSet P) {x : P}
    (hx : Maximal (· ∈ I) x) : (I.eraseMax hx).carrier = I.carrier.erase x := by
  ext y; rw [mem_carrier, mem_eraseMax_iff, Finset.mem_erase, mem_carrier, and_comm]

@[simp, grind =] lemma card_eraseMax (I : FinLowerSet P) {x : P} (hx : Maximal (· ∈ I) x) :
    (I.eraseMax hx).card + 1 = I.card := by
  let _ := Classical.decEq P; exact Finset.card_erase_add_one hx.prop

/-- Erasing a maximal element produces a subset of `I`. -/
lemma eraseMax_le (I : FinLowerSet P) {x : P} (hx : Maximal (· ∈ I) x) : I.eraseMax hx ≤ I :=
  fun _ hy ↦ (mem_eraseMax_iff hx).mp hy |>.1

/-- Erasing a maximal element strictly decreases `I`. -/
lemma eraseMax_lt (I : FinLowerSet P) {x : P} (hx : Maximal (· ∈ I) x) : I.eraseMax hx < I :=
  lt_of_le_of_ne (I.eraseMax_le hx) fun h ↦ ((mem_eraseMax_iff hx).mp (h.symm ▸ hx.prop)).2 rfl

/-- Erasing distinct maximal elements yields distinct finite lower sets. -/
lemma eraseMax_inj {I : FinLowerSet P} {x y : P}
    (hx : Maximal (· ∈ I) x) (hy : Maximal (· ∈ I) y) :
    I.eraseMax hx = I.eraseMax hy ↔ x = y := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact ((mem_eraseMax_iff hx).mp (h ▸ (mem_eraseMax_iff hy).mpr ⟨hx.prop, hne⟩)).2 rfl

/-- For every maximal element `x` of `I : FinLowerSet P`, `I` covers `I.eraseMax hx`. -/
theorem eraseMax_covBy (I : FinLowerSet P) {x : P} (hx : Maximal (· ∈ I) x) :
    I.eraseMax hx ⋖ I := by
  refine ⟨I.eraseMax_lt hx, fun K hJK hKI ↦ hKI.not_ge ?_⟩
  obtain ⟨y, hyK, hyJ⟩ := IsConcreteLE.exists_of_lt hJK
  have hyx : y = x := by_contra fun hne ↦ hyJ ((mem_eraseMax_iff hx).mpr ⟨hKI.le hyK, hne⟩)
  subst hyx; intro z hzI
  by_cases hzx : z = y
  · exact hzx ▸ hyK
  · exact hJK.le ((mem_eraseMax_iff hx).mpr ⟨hzI, hzx⟩)

/-- **Lower-covering characterization in `FinLowerSet P`**: `J ⋖ I` holds if and only if `J` is
obtained from `I` by deleting a maximal element of `I`. -/
theorem covBy_iff_exists_eraseMax {J I : FinLowerSet P} :
    J ⋖ I ↔ ∃ (x : P) (hx : Maximal (· ∈ I) x), J = I.eraseMax hx := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx, hJ⟩ ↦ hJ ▸ I.eraseMax_covBy hx⟩
  obtain ⟨w, hwI, hwJ⟩ := IsConcreteLE.exists_of_lt h.lt
  obtain ⟨x, hx⟩ := I.carrier.finite_toSet.sdiff.exists_maximal ⟨w, hwI, hwJ⟩
  have hxMax : Maximal (· ∈ I) x := ⟨hx.prop.1, fun y hyI hxy ↦
    hx.le_of_ge ⟨hyI, fun hyJ ↦ hx.prop.2 (J.lower hxy hyJ)⟩ hxy⟩
  have hJle : J ≤ I.eraseMax hxMax := fun z hzJ ↦
    (mem_eraseMax_iff hxMax).mpr ⟨h.le hzJ, fun hzx ↦ hx.prop.2 (hzx ▸ hzJ)⟩
  exact ⟨x, hxMax, ((h.eq_or_eq hJle (I.eraseMax_lt hxMax).le).resolve_right
    (I.eraseMax_lt hxMax).ne).symm⟩

/-- Canonical bijection between the lower covers `{J : FinLowerSet P // J ⋖ I}` of `I` and the
deletion points `I.deletionPoints`. -/
noncomputable def lowerCoverEquivDeletionPoints (I : FinLowerSet P) :
    {J : FinLowerSet P // J ⋖ I} ≃ I.deletionPoints where
  toFun J := ⟨(covBy_iff_exists_eraseMax.mp J.2).choose,
    mem_deletionPoints.mpr (covBy_iff_exists_eraseMax.mp J.2).choose_spec.choose⟩
  invFun x := ⟨I.eraseMax (mem_deletionPoints.mp x.2), I.eraseMax_covBy (mem_deletionPoints.mp x.2)⟩
  left_inv J := Subtype.ext (covBy_iff_exists_eraseMax.mp J.2).choose_spec.choose_spec.symm
  right_inv x := by
    have hspec :=
      (covBy_iff_exists_eraseMax.mp (I.eraseMax_covBy (mem_deletionPoints.mp x.2))).choose_spec
    exact Subtype.ext
      ((I.eraseMax_inj hspec.choose (mem_deletionPoints.mp x.2)).mp hspec.choose_spec.symm)

@[simp] lemma lowerCoverEquivDeletionPoints_symm_apply (I : FinLowerSet P) (x : I.deletionPoints) :
    I.lowerCoverEquivDeletionPoints.symm x =
      ⟨I.eraseMax (mem_deletionPoints.mp x.2), I.eraseMax_covBy (mem_deletionPoints.mp x.2)⟩ := by
  rfl

@[simp] lemma lowerCoverEquivDeletionPoints_apply (I : FinLowerSet P) {x : P}
    (hx : Maximal (· ∈ I) x) (h : I.eraseMax hx ⋖ I := I.eraseMax_covBy hx) :
    I.lowerCoverEquivDeletionPoints ⟨I.eraseMax hx, h⟩ = ⟨x, mem_deletionPoints.mpr hx⟩ := by
  apply I.lowerCoverEquivDeletionPoints.symm.injective
  rw [Equiv.symm_apply_apply, lowerCoverEquivDeletionPoints_symm_apply]

/-- An element `x : P` is an **insertion point** of `I : FinLowerSet P` if `x ∉ I` while every
element strictly below `x` already lies in `I`. -/
def IsInsertionPoint (I : FinLowerSet P) (x : P) : Prop := x ∉ I ∧ ∀ ⦃y : P⦄, y < x → y ∈ I

/-- Definitional unfolding of `FinLowerSet.IsInsertionPoint`. -/
lemma isInsertionPoint_def (I : FinLowerSet P) (x : P) :
    I.IsInsertionPoint x ↔ x ∉ I ∧ ∀ ⦃y : P⦄, y < x → y ∈ I := Iff.rfl

/-- An insertion point of `I` does not belong to `I`. -/
lemma IsInsertionPoint.notMem {I : FinLowerSet P} {x : P} (h : I.IsInsertionPoint x) : x ∉ I := h.1

/-- Every element strictly below an insertion point of `I` belongs to `I`. -/
lemma IsInsertionPoint.mem_of_lt {I : FinLowerSet P} {x y : P} (h : I.IsInsertionPoint x)
    (hy : y < x) : y ∈ I := h.2 hy

/-- Insertion points of `I` coincide with minimal elements of the complement `P \ I`. -/
theorem isInsertionPoint_iff_minimal_notMem {I : FinLowerSet P} {x : P} :
    I.IsInsertionPoint x ↔ Minimal (· ∉ I) x :=
  ⟨fun h ↦ ⟨h.notMem, fun _ hy hyx ↦
      (eq_or_lt_of_le hyx).elim Eq.ge fun hlt ↦ False.elim (hy (h.mem_of_lt hlt))⟩,
    fun h ↦ ⟨h.prop, fun _ hyx ↦ by_contra fun hy ↦ hyx.not_ge (h.le_of_le hy hyx.le)⟩⟩

/-- The insertion points `{x : P | I.IsInsertionPoint x}` of `I : FinLowerSet P` form an antichain
in `P`. -/
theorem isAntichain_isInsertionPoint (I : FinLowerSet P) :
    IsAntichain (· ≤ ·) {x : P | I.IsInsertionPoint x} :=
  fun _ hx _ hy hne hle ↦ hx.notMem (hy.mem_of_lt (lt_of_le_of_ne hle hne))

/-- `x` is an insertion point of `I` if and only if `x ∉ I` and `insert x (I : Set P)` is a lower
set in `P`. -/
theorem isInsertionPoint_iff_isLowerSet_insert {I : FinLowerSet P} {x : P} :
    I.IsInsertionPoint x ↔ x ∉ I ∧ IsLowerSet (insert x (I : Set P)) := by
  refine ⟨fun h ↦ ⟨h.notMem, fun a b hab hb ↦ ?_⟩, fun ⟨hx, hlow⟩ ↦ ⟨hx, fun y hyx ↦ ?_⟩⟩
  · rcases Set.mem_insert_iff.mp hb with rfl | hbI
    · exact (eq_or_lt_of_le hab).elim (fun h' ↦ h' ▸ Set.mem_insert _ _)
        fun hlt ↦ Set.mem_insert_of_mem _ (h.mem_of_lt hlt)
    · exact Set.mem_insert_of_mem _ (I.lower hab hbI)
  · exact (Set.mem_insert_iff.mp (hlow hyx.le (Set.mem_insert x _))).resolve_left hyx.ne

@[simp, grind =] lemma isInsertionPoint_bot_iff {x : P} :
    (⊥ : FinLowerSet P).IsInsertionPoint x ↔ Minimal (fun _ : P ↦ True) x := by
  simp only [isInsertionPoint_def, notMem_bot, not_false_eq_true, true_and, Minimal, true_imp_iff]
  exact ⟨fun h y hyx ↦ (eq_or_lt_of_le hyx).elim Eq.ge fun hlt ↦ False.elim (h hlt),
    fun h y hyx ↦ False.elim (hyx.not_ge (h hyx.le))⟩

/-- Adjoining an insertion point `x` to `I : FinLowerSet P` produces a finite lower set with
carrier `I.carrier.cons x hx.notMem` (requiring no `[DecidableEq P]`). -/
def insertPoint (I : FinLowerSet P) {x : P} (hx : I.IsInsertionPoint x) : FinLowerSet P :=
  ⟨I.carrier.cons x hx.notMem, by
    rw [Finset.coe_cons]; exact (isInsertionPoint_iff_isLowerSet_insert.mp hx).2⟩

/-- Definitional unfolding of `FinLowerSet.insertPoint`. -/
lemma insertPoint_def (I : FinLowerSet P) {x : P} (hx : I.IsInsertionPoint x) :
    I.insertPoint hx = ⟨I.carrier.cons x hx.notMem, by
      rw [Finset.coe_cons]; exact (isInsertionPoint_iff_isLowerSet_insert.mp hx).2⟩ := by rfl

@[simp, norm_cast, grind =]
lemma coe_insertPoint (I : FinLowerSet P) {x : P} (hx : I.IsInsertionPoint x) :
    ((I.insertPoint hx : FinLowerSet P) : Set P) = insert x (I : Set P) := by
  rw [insertPoint_def, coe_mk, Finset.coe_cons, coe_carrier]

@[simp, grind =] lemma carrier_insertPoint [DecidableEq P] (I : FinLowerSet P) {x : P}
    (hx : I.IsInsertionPoint x) : (I.insertPoint hx).carrier = insert x I.carrier :=
  Finset.cons_eq_insert x I.carrier hx.notMem

@[simp, grind =] lemma mem_insertPoint_iff {I : FinLowerSet P} {x : P} (hx : I.IsInsertionPoint x)
    {y : P} : y ∈ I.insertPoint hx ↔ y = x ∨ y ∈ I := by
  rw [insertPoint_def, mem_mk, Finset.mem_cons, mem_carrier]

@[simp, grind =] lemma card_insertPoint (I : FinLowerSet P) {x : P} (hx : I.IsInsertionPoint x) :
    (I.insertPoint hx).card = I.card + 1 := Finset.card_cons hx.notMem

/-- `I` is contained in `I.insertPoint hx`. -/
lemma le_insertPoint (I : FinLowerSet P) {x : P} (hx : I.IsInsertionPoint x) :
    I ≤ I.insertPoint hx := fun _ hy ↦ (mem_insertPoint_iff hx).mpr (.inr hy)

/-- Adjoining an insertion point strictly enlarges `I`. -/
lemma lt_insertPoint (I : FinLowerSet P) {x : P} (hx : I.IsInsertionPoint x) :
    I < I.insertPoint hx :=
  lt_of_le_of_ne (I.le_insertPoint hx) fun h ↦
    hx.notMem (h.symm ▸ (mem_insertPoint_iff hx).mpr (.inl rfl))

/-- An adjoined insertion point `x` is maximal in `I.insertPoint hx`. -/
theorem maximal_insertPoint (I : FinLowerSet P) {x : P} (hx : I.IsInsertionPoint x) :
    Maximal (· ∈ I.insertPoint hx) x :=
  ⟨(mem_insertPoint_iff hx).mpr (.inl rfl), fun _ hy hxy ↦
    ((mem_insertPoint_iff hx).mp hy).elim Eq.le fun hyI ↦ False.elim (hx.notMem (I.lower hxy hyI))⟩

/-- Deleting an insertion point immediately after adjoining it recovers `I`. -/
@[simp, grind =] lemma eraseMax_insertPoint (I : FinLowerSet P) {x : P} (hx : I.IsInsertionPoint x)
    (hmax : Maximal (· ∈ I.insertPoint hx) x := I.maximal_insertPoint hx) :
    (I.insertPoint hx).eraseMax hmax = I := by
  ext y; rw [mem_eraseMax_iff, mem_insertPoint_iff]
  exact ⟨fun ⟨hy, hne⟩ ↦ hy.resolve_left hne, fun hy ↦ ⟨.inr hy, fun h ↦ hx.notMem (h ▸ hy)⟩⟩

/-- Every maximal element `x` of `I` becomes an insertion point of `I.eraseMax hx`. -/
theorem isInsertionPoint_eraseMax (I : FinLowerSet P) {x : P} (hx : Maximal (· ∈ I) x) :
    (I.eraseMax hx).IsInsertionPoint x :=
  ⟨fun h ↦ ((mem_eraseMax_iff hx).mp h).2 rfl,
    fun _ hyx ↦ (mem_eraseMax_iff hx).mpr ⟨I.lower hyx.le hx.prop, hyx.ne⟩⟩

/-- Adjoining a deleted maximal element back to `I.eraseMax hx` recovers `I`. -/
@[simp, grind =] lemma insertPoint_eraseMax (I : FinLowerSet P) {x : P} (hx : Maximal (· ∈ I) x)
    (hins : (I.eraseMax hx).IsInsertionPoint x := I.isInsertionPoint_eraseMax hx) :
    (I.eraseMax hx).insertPoint hins = I := by
  ext y; rw [mem_insertPoint_iff, mem_eraseMax_iff]
  by_cases hyx : y = x <;> simp [hyx, hx.prop]

/-- Adjoining distinct insertion points yields distinct finite lower sets. -/
lemma insertPoint_inj {I : FinLowerSet P} {x y : P}
    (hx : I.IsInsertionPoint x) (hy : I.IsInsertionPoint y) :
    I.insertPoint hx = I.insertPoint hy ↔ x = y :=
  ⟨fun h ↦ ((mem_insertPoint_iff hy).mp (h ▸ (mem_insertPoint_iff hx).mpr (.inl rfl))).resolve_right
      hx.notMem, fun h ↦ h ▸ rfl⟩

/-- For every insertion point `x` of `I : FinLowerSet P`, `I.insertPoint hx` covers `I`. -/
theorem covBy_insertPoint (I : FinLowerSet P) {x : P} (hx : I.IsInsertionPoint x) :
    I ⋖ I.insertPoint hx := by
  simpa using (I.insertPoint hx).eraseMax_covBy (I.maximal_insertPoint hx)

/-- **Upper-covering characterization in `FinLowerSet P`**: for any partial order `P`, `I ⋖ K`
holds if and only if `K` is obtained from `I` by adjoining an insertion point of `I`. -/
theorem covBy_iff_exists_insertPoint {I K : FinLowerSet P} :
    I ⋖ K ↔ ∃ (x : P) (hx : I.IsInsertionPoint x), K = I.insertPoint hx := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx, hK⟩ ↦ hK ▸ I.covBy_insertPoint hx⟩
  obtain ⟨x, hx, rfl⟩ := covBy_iff_exists_eraseMax.mp h
  exact ⟨x, K.isInsertionPoint_eraseMax hx, (K.insertPoint_eraseMax hx).symm⟩

/-- **Unit-cardinality covering characterization in `FinLowerSet P`**: `J ⋖ K` holds if and only if
`J ≤ K` and `K.card = J.card + 1`. -/
theorem covBy_iff_le_and_card_eq {J K : FinLowerSet P} :
    J ⋖ K ↔ J ≤ K ∧ K.card = J.card + 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hle, hcard⟩ ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := covBy_iff_exists_insertPoint.mp h
    exact ⟨J.le_insertPoint hx, J.card_insertPoint hx⟩
  · refine ⟨lt_of_le_of_ne hle fun h ↦ by subst h; omega, fun H hJH hHK ↦ ?_⟩
    have := card_lt_card hJH; have := card_lt_card hHK; omega

/-- Canonical bijection between the upper covers `{K : FinLowerSet P // I ⋖ K}` of `I` and the
type `{x : P // I.IsInsertionPoint x}` of insertion points of `I`. -/
noncomputable def upperCoverEquivInsertionPoints (I : FinLowerSet P) :
    {K : FinLowerSet P // I ⋖ K} ≃ {x : P // I.IsInsertionPoint x} where
  toFun K := ⟨(covBy_iff_exists_insertPoint.mp K.2).choose,
    (covBy_iff_exists_insertPoint.mp K.2).choose_spec.choose⟩
  invFun x := ⟨I.insertPoint x.2, I.covBy_insertPoint x.2⟩
  left_inv K := Subtype.ext (covBy_iff_exists_insertPoint.mp K.2).choose_spec.choose_spec.symm
  right_inv x := Subtype.ext <| (I.insertPoint_inj _ x.2).mp
    (covBy_iff_exists_insertPoint.mp (I.covBy_insertPoint x.2)).choose_spec.choose_spec.symm

@[simp] lemma upperCoverEquivInsertionPoints_symm_apply (I : FinLowerSet P)
    (x : {x : P // I.IsInsertionPoint x}) :
    I.upperCoverEquivInsertionPoints.symm x = ⟨I.insertPoint x.2, I.covBy_insertPoint x.2⟩ := by
  rfl

@[simp] lemma upperCoverEquivInsertionPoints_apply (I : FinLowerSet P) {x : P}
    (hx : I.IsInsertionPoint x) (h : I ⋖ I.insertPoint hx := I.covBy_insertPoint hx) :
    I.upperCoverEquivInsertionPoints ⟨I.insertPoint hx, h⟩ = ⟨x, hx⟩ := by
  apply I.upperCoverEquivInsertionPoints.symm.injective
  rw [Equiv.symm_apply_apply, upperCoverEquivInsertionPoints_symm_apply]

end Covering

/-! ### 3. Principal Ideals and Stanley's FTFDL -/

section PrincipalPreorder
variable {P : Type*} [Preorder P] [LocallyFiniteOrderBot P]

/-- The principal finite lower set `Finset.Iic p` generated by `p : P`. -/
def Iic (p : P) : FinLowerSet P := ⟨Finset.Iic p, by rw [Finset.coe_Iic]; exact IsLowerSet.Iic p⟩

/-- Definitional unfolding of `FinLowerSet.Iic`. -/
lemma Iic_def (p : P) : Iic p = ⟨Finset.Iic p, by rw [Finset.coe_Iic]; exact IsLowerSet.Iic p⟩ := by
  rfl

@[simp, grind =] lemma carrier_Iic (p : P) : (Iic p).carrier = Finset.Iic p := by rfl

@[simp, norm_cast, grind =]
lemma coe_Iic (p : P) : ((Iic p : FinLowerSet P) : Set P) = Set.Iic p := Finset.coe_Iic p

@[simp, grind =] lemma mem_Iic {p x : P} : x ∈ Iic p ↔ x ≤ p := Finset.mem_Iic

@[simp, grind =] lemma Iic_le_iff {p : P} {I : FinLowerSet P} : Iic p ≤ I ↔ p ∈ I :=
  ⟨fun h ↦ h (mem_Iic.mpr le_rfl), fun hp _ hx ↦ I.lower (mem_Iic.mp hx) hp⟩

/-- Every principal finite lower set `Iic p` is nonempty (`≠ ⊥`). -/
lemma Iic_ne_bot (p : P) : Iic p ≠ ⊥ := fun h ↦ notMem_bot p (h ▸ mem_Iic.mpr le_rfl)

/-- The strict principal finite lower set `Finset.Iio p` of elements strictly below `p : P`. -/
def Iio (p : P) : FinLowerSet P := ⟨Finset.Iio p, by rw [Finset.coe_Iio]; exact IsLowerSet.Iio p⟩

/-- Definitional unfolding of `FinLowerSet.Iio`. -/
lemma Iio_def (p : P) : Iio p = ⟨Finset.Iio p, by rw [Finset.coe_Iio]; exact IsLowerSet.Iio p⟩ := by
  rfl

@[simp, grind =] lemma carrier_Iio (p : P) : (Iio p).carrier = Finset.Iio p := by rfl

@[simp, norm_cast, grind =]
lemma coe_Iio (p : P) : ((Iio p : FinLowerSet P) : Set P) = Set.Iio p := Finset.coe_Iio p

@[simp, grind =] lemma mem_Iio {p x : P} : x ∈ Iio p ↔ x < p := Finset.mem_Iio

/-- `Iio p` is contained in `Iic p`. -/
lemma Iio_le_Iic (p : P) : Iio p ≤ Iic p := fun _ hx ↦ mem_Iic.mpr (mem_Iio.mp hx).le

/-- The finite lower set generated by `s : Finset P`, defined as `s.biUnion Finset.Iic`. -/
noncomputable def spanFinset (s : Finset P) : FinLowerSet P :=
  let _ := Classical.decEq P
  ⟨s.biUnion Finset.Iic, by
    rw [Finset.coe_biUnion]
    exact isLowerSet_iUnion₂ fun p _ ↦ by rw [Finset.coe_Iic]; exact IsLowerSet.Iic p⟩

/-- Definitional unfolding of `FinLowerSet.spanFinset`. -/
lemma spanFinset_def (s : Finset P) :
    spanFinset s = (let _ := Classical.decEq P
      ⟨s.biUnion Finset.Iic, by
        rw [Finset.coe_biUnion]
        exact isLowerSet_iUnion₂ fun p _ ↦ by rw [Finset.coe_Iic]; exact IsLowerSet.Iic p⟩) := by
  rfl

@[simp, grind =] lemma mem_spanFinset {s : Finset P} {x : P} :
    x ∈ spanFinset s ↔ ∃ p ∈ s, x ≤ p := by
  let _ := Classical.decEq P; simp [spanFinset_def]

@[simp, grind =] lemma spanFinset_empty : spanFinset (∅ : Finset P) = ⊥ := by ext x; simp

@[simp, grind =] lemma spanFinset_singleton (p : P) : spanFinset {p} = Iic p := by ext x; simp

@[simp, grind =] lemma spanFinset_le_iff {s : Finset P} {I : FinLowerSet P} :
    spanFinset s ≤ I ↔ (s : Set P) ⊆ I := by
  refine ⟨fun h p hp ↦ h (mem_spanFinset.mpr ⟨p, hp, le_rfl⟩), fun h x hx ↦ ?_⟩
  obtain ⟨p, hp, hxp⟩ := mem_spanFinset.mp hx; exact I.lower hxp (h hp)

/-- `spanFinset s` coincides with the lattice supremum `s.sup Iic`. -/
theorem spanFinset_eq_sup_Iic (s : Finset P) : spanFinset s = s.sup Iic := by
  refine le_antisymm ?_
    (Finset.sup_le fun p hp ↦ Iic_le_iff.mpr (mem_spanFinset.mpr ⟨p, hp, le_rfl⟩))
  rw [spanFinset_le_iff]; exact fun p hp ↦ Finset.le_sup (f := Iic) hp (mem_Iic.mpr le_rfl)

end PrincipalPreorder

section PrincipalPartialOrder
variable {P : Type*} [PartialOrder P] [LocallyFiniteOrderBot P]

@[simp, grind =] lemma Iic_inj {p q : P} : Iic p = Iic q ↔ p = q :=
  ⟨fun h ↦ le_antisymm (mem_Iic.mp (h ▸ mem_Iic.mpr le_rfl))
      (mem_Iic.mp (h.symm ▸ mem_Iic.mpr le_rfl)), fun h ↦ h ▸ rfl⟩

/-- `p` is the unique deletion point of the principal finite lower set `Iic p`. -/
@[simp, grind =] theorem deletionPoints_Iic (p : P) : (Iic p).deletionPoints = {p} := by
  ext x; rw [mem_deletionPoints, Finset.mem_singleton]
  exact ⟨fun hx ↦ le_antisymm (mem_Iic.mp hx.prop)
      (hx.le_of_ge (mem_Iic.mpr le_rfl) (mem_Iic.mp hx.prop)),
    fun h ↦ h ▸ ⟨mem_Iic.mpr le_rfl, fun _ hy _ ↦ mem_Iic.mp hy⟩⟩

/-- Every `p : P` is maximal in its principal finite lower set `Iic p`. -/
theorem maximal_self_mem_Iic (p : P) : Maximal (· ∈ Iic p) p :=
  ⟨mem_Iic.mpr le_rfl, fun _ hy _ ↦ mem_Iic.mp hy⟩

/-- Deleting `p` from `Iic p` yields the strict principal finite lower set `Iio p`. -/
theorem eraseMax_Iic_eq_Iio (p : P)
    (hp : Maximal (· ∈ Iic p) p := maximal_self_mem_Iic p) :
    (Iic p).eraseMax hp = Iio p := by
  ext x; rw [mem_eraseMax_iff, mem_Iic, mem_Iio, lt_iff_le_and_ne]

/-- The cardinality of `Iic p` exceeds the cardinality of `Iio p` by `1`. -/
theorem card_Iic_eq_card_Iio_add_one (p : P) : (Iic p).card = (Iio p).card + 1 := by
  rw [← (Iic p).card_eraseMax (maximal_self_mem_Iic p), eraseMax_Iic_eq_Iio]

/-- Canonical order embedding `p ↦ Iic p` of a poset with finite principal downsets into
`FinLowerSet P`. -/
def IicOrderEmbedding : P ↪o FinLowerSet P where
  toFun := Iic
  inj' _ _ h := Iic_inj.mp h
  map_rel_iff' := by intro p q; change Iic p ≤ Iic q ↔ p ≤ q; rw [Iic_le_iff, mem_Iic]

@[simp] lemma IicOrderEmbedding_apply (p : P) : IicOrderEmbedding p = Iic p := by rfl

/-- `x` is an insertion point of `I : FinLowerSet P` if and only if `x ∉ I` and `Iio x ≤ I`. -/
theorem isInsertionPoint_iff_Iio_le {I : FinLowerSet P} {x : P} :
    I.IsInsertionPoint x ↔ x ∉ I ∧ Iio x ≤ I :=
  and_congr_right' ⟨fun h _ hy ↦ h (mem_Iio.mp hy), fun h _ hy ↦ h (mem_Iio.mpr hy)⟩

/-- Every principal finite lower set `Iic p` is join-irreducible in `FinLowerSet P`. -/
@[simp] theorem supIrred_Iic (p : P) : SupIrred (Iic p) := by
  refine ⟨fun hmin ↦ Iic_ne_bot p hmin.eq_bot, fun I J hIJ ↦ ?_⟩
  rcases mem_sup.mp (hIJ ▸ mem_Iic.mpr le_rfl : p ∈ I ⊔ J) with hpI | hpJ
  · exact .inl (le_antisymm (le_sup_left.trans_eq hIJ) (Iic_le_iff.mpr hpI))
  · exact .inr (le_antisymm (le_sup_right.trans_eq hIJ) (Iic_le_iff.mpr hpJ))

/-- Join-irreducible elements of `FinLowerSet P` are precisely the principal lower sets `Iic p`. -/
theorem supIrred_iff_exists_Iic {I : FinLowerSet P} : SupIrred I ↔ ∃ p : P, Iic p = I := by
  refine ⟨fun hI ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ supIrred_Iic p⟩
  obtain ⟨p, hp⟩ := deletionPoints_nonempty_iff.mpr hI.ne_bot
  have hpMax : Maximal (· ∈ I) p := mem_deletionPoints.mp hp
  have hsup : I.eraseMax hpMax ⊔ Iic p = I := by
    ext x; rw [mem_sup, mem_eraseMax_iff, mem_Iic]
    refine ⟨fun h ↦ h.elim And.left fun hxp ↦ I.lower hxp hpMax.prop, fun hx ↦ ?_⟩
    by_cases hxp : x = p
    · exact .inr hxp.le
    · exact .inl ⟨hx, hxp⟩
  exact ⟨p, (hI.2 hsup).resolve_left (I.eraseMax_lt hpMax).ne⟩

end PrincipalPartialOrder
end FinLowerSet

section StanleyFTFDL

/-- **Stanley's Fundamental Theorem for Finitary Distributive Lattices (Poset Side)**: any
partially ordered set `P` whose principal lower sets are finite (`[LocallyFiniteOrderBot P]`) is
order-isomorphic to the poset of join-irreducible elements of `FinLowerSet P` via
`p ↦ FinLowerSet.Iic p`. -/
noncomputable def OrderIso.supIrredFinLowerSet {P : Type*} [PartialOrder P]
    [LocallyFiniteOrderBot P] : P ≃o {I : FinLowerSet P // SupIrred I} :=
  RelIso.ofSurjective
    { toFun := fun p ↦ ⟨FinLowerSet.Iic p, FinLowerSet.supIrred_Iic p⟩
      inj' := fun _ _ h ↦ FinLowerSet.Iic_inj.mp (congrArg Subtype.val h)
      map_rel_iff' := fun {p q} ↦ by
        change FinLowerSet.Iic p ≤ FinLowerSet.Iic q ↔ p ≤ q
        rw [FinLowerSet.Iic_le_iff, FinLowerSet.mem_Iic] }
    fun ⟨I, hI⟩ ↦ (FinLowerSet.supIrred_iff_exists_Iic.mp hI).imp fun _ ↦ Subtype.ext

@[simp] lemma OrderIso.supIrredFinLowerSet_apply {P : Type*} [PartialOrder P]
    [LocallyFiniteOrderBot P] (p : P) :
    OrderIso.supIrredFinLowerSet p = ⟨FinLowerSet.Iic p, FinLowerSet.supIrred_Iic p⟩ := by rfl

@[simp] lemma OrderIso.supIrredFinLowerSet_symm_apply {P : Type*} [PartialOrder P]
    [LocallyFiniteOrderBot P] (p : P)
    (h : SupIrred (FinLowerSet.Iic p) := FinLowerSet.supIrred_Iic p) :
    OrderIso.supIrredFinLowerSet.symm ⟨FinLowerSet.Iic p, h⟩ = p := by
  apply OrderIso.supIrredFinLowerSet.injective; simp

/-- Every partial order with finite principal lower sets (`[LocallyFiniteOrderBot L]`) is
well-founded downward, since `x ↦ (Finset.Iic x).card` is strictly monotone. -/
theorem Order.wellFoundedLT_of_locallyFiniteOrderBot (L : Type*) [PartialOrder L]
    [LocallyFiniteOrderBot L] : WellFoundedLT L :=
  StrictMono.wellFoundedLT (f := fun x : L ↦ (Finset.Iic x).card) fun _ _ h ↦
    Finset.card_lt_card (Finset.Iic_ssubset_Iic.mpr h)

private lemma exists_le_covBy_of_lt_of_locallyFiniteOrderBot {L : Type*} [PartialOrder L]
    [LocallyFiniteOrderBot L] {u v : L} (huv : u < v) : ∃ w : L, u ≤ w ∧ w ⋖ v := by
  have hfin : {z : L | u ≤ z ∧ z < v}.Finite :=
    (Finset.Iic v).finite_toSet.subset fun _ hz ↦ Finset.mem_coe.mpr (Finset.mem_Iic.mpr hz.2.le)
  obtain ⟨w, hw⟩ := hfin.exists_maximal ⟨u, le_rfl, huv⟩
  exact ⟨w, hw.prop.1, hw.prop.2, fun z hwz hzv ↦
    hwz.not_ge (hw.le_of_ge ⟨hw.prop.1.trans hwz.le, hzv⟩ hwz.le)⟩

/-- In any join-semilattice with finite principal lower sets (`[LocallyFiniteOrderBot L]`), an
element `p : L` is join-irreducible if and only if `p` covers a unique element of `L`. -/
theorem Order.supIrred_iff_existsUnique_covBy {L : Type*} [SemilatticeSup L]
    [LocallyFiniteOrderBot L] {p : L} : SupIrred p ↔ ∃! w : L, w ⋖ p := by
  refine ⟨fun hp ↦ ?_, fun ⟨w₀, hw₀, huniq⟩ ↦ ?_⟩
  · obtain ⟨u, hup⟩ := not_isMin_iff.mp hp.not_isMin
    obtain ⟨w₀, -, hw₀⟩ := exists_le_covBy_of_lt_of_locallyFiniteOrderBot hup
    refine ⟨w₀, hw₀, fun w hw ↦ by_contra fun hne ↦ ?_⟩
    have hlt : w < w ⊔ w₀ := lt_of_le_of_ne le_sup_left fun heq ↦
      hne ((hw₀.eq_or_eq (le_sup_right.trans_eq heq.symm) hw.le).resolve_right hw.ne)
    have hsup : w ⊔ w₀ = p := (hw.eq_or_eq hlt.le (sup_le hw.le hw₀.le)).resolve_left hlt.ne'
    exact (hp.2 hsup).elim hw.ne hw₀.ne
  · refine ⟨not_isMin_iff.mpr ⟨w₀, hw₀.lt⟩, fun a b hab ↦ by_contra fun hnot ↦ ?_⟩
    push Not at hnot
    have ha : a < p := lt_of_le_of_ne (hab ▸ le_sup_left) hnot.1
    have hb : b < p := lt_of_le_of_ne (hab ▸ le_sup_right) hnot.2
    obtain ⟨w₁, haw₁, hw₁⟩ := exists_le_covBy_of_lt_of_locallyFiniteOrderBot ha
    obtain ⟨w₂, hbw₂, hw₂⟩ := exists_le_covBy_of_lt_of_locallyFiniteOrderBot hb
    exact hw₀.lt.not_ge
      (hab ▸ sup_le (haw₁.trans_eq (huniq w₁ hw₁)) (hbw₂.trans_eq (huniq w₂ hw₂)))

/-- In any join-semilattice with finite principal lower sets (`[LocallyFiniteOrderBot L]`), an
element `p : L` is join-irreducible if and only if `Nat.card {w : L | w ⋖ p} = 1`. -/
theorem Order.supIrred_iff_natCard_covBy_eq_one {L : Type*} [SemilatticeSup L]
    [LocallyFiniteOrderBot L] {p : L} : SupIrred p ↔ Nat.card {w : L | w ⋖ p} = 1 := by
  rw [Order.supIrred_iff_existsUnique_covBy, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨w, hw, huniq⟩ ↦ ⟨⟨w, hw⟩, fun ⟨w', hw'⟩ ↦ Subtype.ext (huniq w' hw')⟩,
    fun ⟨⟨w, hw⟩, huniq⟩ ↦ ⟨w, hw, fun w' hw' ↦ congrArg Subtype.val (huniq ⟨w', hw'⟩)⟩⟩

namespace FinLowerSet
/-- In any join-semilattice `L` with finite principal lower sets (`[LocallyFiniteOrderBot L]`), the
poset `{p : L // SupIrred p}` of join-irreducible elements has finite principal lower sets obtained
by filtering `Finset.Iic (p : L)`. -/
noncomputable scoped instance (priority := low)
    instLocallyFiniteOrderBotSubtypeSupIrred
    {L : Type*} [SemilatticeSup L] [LocallyFiniteOrderBot L] :
    LocallyFiniteOrderBot {p : L // SupIrred p} :=
  let _ := Classical.decPred (@SupIrred L _)
  Subtype.instLocallyFiniteOrderBot SupIrred
end FinLowerSet

/-- Finite lower set of join-irreducible elements below `x : L`. -/
noncomputable def FinLowerSet.ofSupIrredLe {L : Type*} [SemilatticeSup L]
    [LocallyFiniteOrderBot L] (x : L) : FinLowerSet {p : L // SupIrred p} :=
  let _ := Classical.decPred (@SupIrred L _)
  { carrier := (Finset.Iic x).subtype SupIrred
    lower' := by
      intro _ _ hqp hp; simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_Iic] at hp ⊢
      exact le_trans hqp hp }

@[simp] lemma FinLowerSet.mem_ofSupIrredLe {L : Type*} [SemilatticeSup L]
    [LocallyFiniteOrderBot L] {x : L} {p : {p : L // SupIrred p}} :
    p ∈ FinLowerSet.ofSupIrredLe x ↔ (p : L) ≤ x := by
  let _ := Classical.decPred (@SupIrred L _)
  change p ∈ (Finset.Iic x).subtype SupIrred ↔ (p : L) ≤ x; rw [Finset.mem_subtype, Finset.mem_Iic]

section LatticeSide
variable {L : Type*} [DistribLattice L] [OrderBot L] [LocallyFiniteOrderBot L]

/-- **Stanley's Fundamental Theorem for Finitary Distributive Lattices (Lattice Side)**: any
distributive lattice `L` with `⊥` and finite principal lower sets (`[LocallyFiniteOrderBot L]`) is
order-isomorphic to `FinLowerSet {p : L // SupIrred p}` via `x ↦ {p | (p : L) ≤ x}` and inverse
`I ↦ I.carrier.sup Subtype.val`. -/
noncomputable def OrderIso.finLowerSetSupIrred :
    L ≃o FinLowerSet {p : L // SupIrred p} where
  toFun := FinLowerSet.ofSupIrredLe
  invFun I := I.carrier.sup Subtype.val
  left_inv x := by
    refine le_antisymm (Finset.sup_le fun p hp ↦ FinLowerSet.mem_ofSupIrredLe.mp hp) ?_
    obtain ⟨s, hs_eq, hs_irred⟩ := exists_supIrred_decomposition x
    conv_lhs => rw [← hs_eq]
    exact Finset.sup_le fun b hb ↦ Finset.le_sup (f := Subtype.val) (b := ⟨b, hs_irred hb⟩)
      (FinLowerSet.mem_ofSupIrredLe.mpr (hs_eq ▸ Finset.le_sup (f := id) hb))
  right_inv I := by
    ext p; rw [FinLowerSet.mem_ofSupIrredLe]
    exact ⟨fun hp ↦ let ⟨_, hq, hpq⟩ := p.2.supPrime.le_finset_sup.mp hp; I.lower hpq hq,
      fun hp ↦ Finset.le_sup (f := Subtype.val) hp⟩
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun hxy p hp ↦
      FinLowerSet.mem_ofSupIrredLe.mpr ((FinLowerSet.mem_ofSupIrredLe.mp hp).trans hxy)⟩
    obtain ⟨s, hs_eq, hs_irred⟩ := exists_supIrred_decomposition x; rw [← hs_eq]
    exact Finset.sup_le fun b hb ↦ FinLowerSet.mem_ofSupIrredLe.mp
      (h (FinLowerSet.mem_ofSupIrredLe.mpr (hs_eq ▸ Finset.le_sup (f := id) hb) :
        (⟨b, hs_irred hb⟩ : {p : L // SupIrred p}) ∈ FinLowerSet.ofSupIrredLe x))

@[simp, grind =] lemma OrderIso.mem_finLowerSetSupIrred_iff {x : L} {p : {p : L // SupIrred p}} :
    p ∈ OrderIso.finLowerSetSupIrred x ↔ (p : L) ≤ x := FinLowerSet.mem_ofSupIrredLe

/-- `OrderIso.finLowerSetSupIrred` sends `⊥` to `⊥`. -/
@[grind =] lemma OrderIso.finLowerSetSupIrred_bot :
    OrderIso.finLowerSetSupIrred (⊥ : L) = ⊥ := OrderIso.map_bot OrderIso.finLowerSetSupIrred

/-- `OrderIso.finLowerSetSupIrred` preserves binary joins. -/
@[grind =] lemma OrderIso.finLowerSetSupIrred_sup (x y : L) :
    OrderIso.finLowerSetSupIrred (x ⊔ y) =
      OrderIso.finLowerSetSupIrred x ⊔ OrderIso.finLowerSetSupIrred y :=
  OrderIso.map_sup OrderIso.finLowerSetSupIrred x y

/-- `OrderIso.finLowerSetSupIrred` preserves binary meets. -/
@[grind =] lemma OrderIso.finLowerSetSupIrred_inf (x y : L) :
    OrderIso.finLowerSetSupIrred (x ⊓ y) =
      OrderIso.finLowerSetSupIrred x ⊓ OrderIso.finLowerSetSupIrred y :=
  OrderIso.map_inf OrderIso.finLowerSetSupIrred x y

@[simp, grind =]
lemma OrderIso.finLowerSetSupIrred_symm_apply (I : FinLowerSet {p : L // SupIrred p}) :
    OrderIso.finLowerSetSupIrred.symm I = I.carrier.sup Subtype.val := by
  apply OrderIso.finLowerSetSupIrred.injective; rw [OrderIso.apply_symm_apply]
  ext p; rw [OrderIso.mem_finLowerSetSupIrred_iff]
  exact ⟨fun hp ↦ Finset.le_sup (f := Subtype.val) hp,
    fun hp ↦ let ⟨_, hq, hpq⟩ := p.2.supPrime.le_finset_sup.mp hp; I.lower hpq hq⟩

end LatticeSide
end StanleyFTFDL

/-! ### 4. Coproducts, Finite Poset Bridge, Young's Lattice, and Benchmarks -/

namespace FinLowerSet
section Sum
variable {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂]

/-- Finite lower sets of a disjoint sum `P₁ ⊕ P₂` decompose canonically as products
`FinLowerSet P₁ × FinLowerSet P₂` without `[DecidableEq]`. -/
def sumOrderIso : FinLowerSet (P₁ ⊕ P₂) ≃o FinLowerSet P₁ × FinLowerSet P₂ where
  toFun S :=
    (⟨S.carrier.toLeft, by
        intro _ _ h hb; exact Finset.mem_coe.mpr <| Finset.mem_toLeft.mpr <|
          S.lower (Sum.inl_le_inl_iff.mpr h) (Finset.mem_toLeft.mp (Finset.mem_coe.mp hb))⟩,
      ⟨S.carrier.toRight, by
        intro _ _ h hb; exact Finset.mem_coe.mpr <| Finset.mem_toRight.mpr <|
          S.lower (Sum.inr_le_inr_iff.mpr h) (Finset.mem_toRight.mp (Finset.mem_coe.mp hb))⟩)
  invFun p := ⟨p.1.carrier.disjSum p.2.carrier, by
    rintro (a' | b') (a | b) hxy hx
    · exact Finset.mem_coe.mpr <| Finset.inl_mem_disjSum.mpr <|
        p.1.lower (Sum.inl_le_inl_iff.mp hxy) (Finset.inl_mem_disjSum.mp (Finset.mem_coe.mp hx))
    · exact False.elim (Sum.not_inr_le_inl hxy)
    · exact False.elim (Sum.not_inl_le_inr hxy)
    · exact Finset.mem_coe.mpr <| Finset.inr_mem_disjSum.mpr <| p.2.lower
        (Sum.inr_le_inr_iff.mp hxy) (Finset.inr_mem_disjSum.mp (Finset.mem_coe.mp hx))⟩
  left_inv S := by
    ext (a | b)
    · change Sum.inl a ∈ S.carrier.toLeft.disjSum S.carrier.toRight ↔ Sum.inl a ∈ S; simp
    · change Sum.inr b ∈ S.carrier.toLeft.disjSum S.carrier.toRight ↔ Sum.inr b ∈ S; simp
  right_inv p := Prod.ext
    (by ext a; change a ∈ (p.1.carrier.disjSum p.2.carrier).toLeft ↔ a ∈ p.1; simp)
    (by ext b; change b ∈ (p.1.carrier.disjSum p.2.carrier).toRight ↔ b ∈ p.2; simp)
  map_rel_iff' {S T} :=
    ⟨fun h x hx ↦ match x with
      | .inl _ => Finset.mem_toLeft.mp (h.1 (Finset.mem_toLeft.mpr hx))
      | .inr _ => Finset.mem_toRight.mp (h.2 (Finset.mem_toRight.mpr hx)),
      fun h ↦ ⟨fun _ ha ↦ Finset.mem_toLeft.mpr (h (Finset.mem_toLeft.mp ha)),
        fun _ hb ↦ Finset.mem_toRight.mpr (h (Finset.mem_toRight.mp hb))⟩⟩

@[simp, grind =] lemma mem_sumOrderIso_fst {S : FinLowerSet (P₁ ⊕ P₂)} {a : P₁} :
    a ∈ (sumOrderIso S).1 ↔ Sum.inl a ∈ S := Finset.mem_toLeft

@[simp, grind =] lemma mem_sumOrderIso_snd {S : FinLowerSet (P₁ ⊕ P₂)} {b : P₂} :
    b ∈ (sumOrderIso S).2 ↔ Sum.inr b ∈ S := Finset.mem_toRight

@[simp, grind =] lemma inl_mem_sumOrderIso_symm {p : FinLowerSet P₁ × FinLowerSet P₂} {a : P₁} :
    Sum.inl a ∈ sumOrderIso.symm p ↔ a ∈ p.1 := by
  rw [← mem_sumOrderIso_fst, OrderIso.apply_symm_apply]

@[simp, grind =] lemma inr_mem_sumOrderIso_symm {p : FinLowerSet P₁ × FinLowerSet P₂} {b : P₂} :
    Sum.inr b ∈ sumOrderIso.symm p ↔ b ∈ p.2 := by
  rw [← mem_sumOrderIso_snd, OrderIso.apply_symm_apply]

@[simp, grind =] lemma carrier_sumOrderIso_symm (p : FinLowerSet P₁ × FinLowerSet P₂) :
    (sumOrderIso.symm p).carrier = p.1.carrier.disjSum p.2.carrier := by ext (a | b) <;> simp

/-- Cardinality additivity across `FinLowerSet.sumOrderIso`. -/
theorem card_sumOrderIso (S : FinLowerSet (P₁ ⊕ P₂)) :
    S.card = (sumOrderIso S).1.card + (sumOrderIso S).2.card := by
  conv_lhs => rw [← sumOrderIso.symm_apply_apply S]
  rw [card_def, carrier_sumOrderIso_symm, Finset.card_disjSum, ← card_def, ← card_def]
end Sum

section Sigma
variable {ι : Type*} {P : ι → Type*} [∀ i, Preorder (P i)]

/-- Fiber of `S : FinLowerSet (Σ i : ι, P i)` over `i : ι`. -/
noncomputable def sigmaFiber (S : FinLowerSet (Σ i : ι, P i)) (i : ι) : FinLowerSet (P i) :=
  ⟨S.carrier.preimage (Sigma.mk i) sigma_mk_injective.injOn, by
    intro _ _ h hb; rw [Finset.coe_preimage] at hb ⊢
    exact S.lower (Sigma.mk_le_mk_iff.mpr h) hb⟩

@[simp] lemma mem_sigmaFiber {S : FinLowerSet (Σ i : ι, P i)} {i : ι} {x : P i} :
    x ∈ S.sigmaFiber i ↔ (⟨i, x⟩ : Σ j, P j) ∈ S := by
  change x ∈ S.carrier.preimage (Sigma.mk i) sigma_mk_injective.injOn ↔ _; exact Finset.mem_preimage

variable [Fintype ι]

/-- Over a finite index type `ι`, finite lower sets of the disjoint sigma poset `Σ i : ι, P i`
decompose as `∀ i : ι, FinLowerSet (P i)`. -/
noncomputable def sigmaOrderIso : FinLowerSet (Σ i : ι, P i) ≃o ∀ i : ι, FinLowerSet (P i) where
  toFun := sigmaFiber
  invFun f :=
    { carrier := Finset.univ.sigma fun i ↦ (f i).carrier
      lower' := by
        rintro ⟨i, y⟩ ⟨j, x⟩ hxy hx
        obtain ⟨hji, hle⟩ := Sigma.le_def.mp hxy; dsimp only at hji hle; subst hji
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and] at hx ⊢
        exact (f j).lower hle hx }
  left_inv S := by
    ext ⟨i, x⟩
    change ⟨i, x⟩ ∈ Finset.univ.sigma (fun j ↦ (S.sigmaFiber j).carrier) ↔ ⟨i, x⟩ ∈ S; simp
  right_inv f := funext fun i ↦ by
    ext x; rw [mem_sigmaFiber]
    change (⟨i, x⟩ : Σ j, P j) ∈ Finset.univ.sigma (fun j ↦ (f j).carrier) ↔ x ∈ f i; simp
  map_rel_iff' {S T} :=
    ⟨fun h ⟨i, x⟩ hx ↦ mem_sigmaFiber.mp (h i (mem_sigmaFiber.mpr hx)),
      fun h i x hx ↦ mem_sigmaFiber.mpr (h (mem_sigmaFiber.mp hx))⟩

@[simp, grind =] lemma mem_sigmaOrderIso_apply {S : FinLowerSet (Σ i : ι, P i)} {i : ι} {x : P i} :
    x ∈ sigmaOrderIso S i ↔ (⟨i, x⟩ : Σ j, P j) ∈ S := mem_sigmaFiber

@[simp, grind =] lemma mem_sigmaOrderIso_symm {f : ∀ i : ι, FinLowerSet (P i)} {p : Σ i : ι, P i} :
    p ∈ sigmaOrderIso.symm f ↔ p.2 ∈ f p.1 := by
  obtain ⟨i, x⟩ := p; rw [← mem_sigmaOrderIso_apply, OrderIso.apply_symm_apply]

@[simp, grind =] lemma carrier_sigmaOrderIso_symm (f : ∀ i : ι, FinLowerSet (P i)) :
    (sigmaOrderIso.symm f).carrier = Finset.univ.sigma fun i ↦ (f i).carrier := by
  ext ⟨i, x⟩; simp

/-- Cardinality sum formula across `FinLowerSet.sigmaOrderIso`. -/
theorem card_sigmaOrderIso (S : FinLowerSet (Σ i : ι, P i)) :
    S.card = ∑ i : ι, (sigmaOrderIso S i).card := by
  conv_lhs => rw [← sigmaOrderIso.symm_apply_apply S]
  rw [card_def, carrier_sigmaOrderIso_symm, Finset.card_sigma]; rfl

end Sigma

section LowerSetBridge
variable {P : Type*} [Preorder P]

/-- Every finite lower set `I : FinLowerSet P` coerces to a `LowerSet P`. -/
def toLowerSet (I : FinLowerSet P) : LowerSet P := ⟨(I : Set P), I.lower⟩

@[simp, grind =]
lemma coe_toLowerSet (I : FinLowerSet P) : ((I.toLowerSet : LowerSet P) : Set P) = I := by rfl

@[simp, grind =]
lemma mem_toLowerSet {I : FinLowerSet P} {x : P} : x ∈ I.toLowerSet ↔ x ∈ I := Iff.rfl

/-- Canonical order embedding `FinLowerSet P ↪o LowerSet P`. -/
def toLowerSetOrderEmbedding : FinLowerSet P ↪o LowerSet P :=
  ⟨⟨toLowerSet, fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : LowerSet P → Set P) h)⟩,
    Iff.rfl⟩

@[simp] lemma toLowerSetOrderEmbedding_apply (I : FinLowerSet P) :
    toLowerSetOrderEmbedding I = I.toLowerSet := by rfl

/-- On a finite preordered type `P`, `FinLowerSet P` is canonically order-isomorphic to
`LowerSet P`. -/
noncomputable def orderIsoLowerSet [Finite P] : FinLowerSet P ≃o LowerSet P :=
  ⟨⟨toLowerSet, fun J ↦ ⟨(J : Set P).toFinite.toFinset, by
      rw [Set.Finite.coe_toFinset]; exact J.lower⟩,
    fun I ↦ by ext x; simp, fun J ↦ by ext x; simp⟩, Iff.rfl⟩

@[simp, grind =] lemma orderIsoLowerSet_apply [Finite P] (I : FinLowerSet P) :
    orderIsoLowerSet I = I.toLowerSet := by rfl

@[simp, grind =] lemma mem_orderIsoLowerSet_symm [Finite P] {J : LowerSet P} {x : P} :
    x ∈ orderIsoLowerSet.symm J ↔ x ∈ J := by
  rw [← mem_toLowerSet, ← orderIsoLowerSet_apply, OrderIso.apply_symm_apply]
end LowerSetBridge
end FinLowerSet

namespace YoungDiagram

/-- **Young's lattice as `FinLowerSet (ℕ × ℕ)`**: canonical order isomorphism identifying a Young
diagram `μ` with its finite lower set of cells in `ℕ × ℕ`. -/
def orderIsoFinLowerSet : YoungDiagram ≃o FinLowerSet (ℕ × ℕ) :=
  ⟨⟨fun μ ↦ ⟨μ.cells, μ.isLowerSet⟩, fun I ↦ ⟨I.carrier, I.lower'⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Iff.rfl⟩

@[simp, grind =] lemma carrier_orderIsoFinLowerSet (μ : YoungDiagram) :
    (orderIsoFinLowerSet μ).carrier = μ.cells := by rfl

@[simp, grind =] lemma mem_orderIsoFinLowerSet {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ orderIsoFinLowerSet μ ↔ c ∈ μ := Iff.rfl

@[simp, grind =] lemma mem_orderIsoFinLowerSet_symm {I : FinLowerSet (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ orderIsoFinLowerSet.symm I ↔ c ∈ I := by
  rw [← mem_orderIsoFinLowerSet, OrderIso.apply_symm_apply]

@[simp, grind =] lemma cells_orderIsoFinLowerSet_symm (I : FinLowerSet (ℕ × ℕ)) :
    (orderIsoFinLowerSet.symm I).cells = I.carrier := by ext c; simp

@[simp, grind =] lemma card_orderIsoFinLowerSet (μ : YoungDiagram) :
    (orderIsoFinLowerSet μ).card = μ.card := by rfl

/-- Maximal cells of a Young diagram `μ` in the product order on `ℕ × ℕ` are precisely the corners
`μ.IsCorner c`. -/
theorem maximal_mem_iff_isCorner {μ : YoungDiagram} {c : ℕ × ℕ} :
    Maximal (· ∈ μ) c ↔ μ.IsCorner c := by
  refine ⟨fun h ↦ (μ.isCorner_def c).mpr ⟨h.prop, fun hr ↦ ?_, fun hb ↦ ?_⟩,
    fun h ↦ ⟨h.mem, fun d hd hcd ↦ (h.eq_of_le hd hcd).le⟩⟩
  · have hle := (Prod.mk_le_mk.mp (h.le_of_ge hr (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ _⟩))).2
    omega
  · have hle := (Prod.mk_le_mk.mp (h.le_of_ge hb (Prod.mk_le_mk.mpr ⟨Nat.le_succ _, le_rfl⟩))).1
    omega

/-- Under `YoungDiagram.orderIsoFinLowerSet`, the deletion points of `μ` are precisely its corners
`μ.corners`. -/
@[simp, grind =] theorem deletionPoints_orderIsoFinLowerSet (μ : YoungDiagram) :
    (orderIsoFinLowerSet μ).deletionPoints = μ.corners := by
  ext c
  rw [FinLowerSet.mem_deletionPoints, _root_.YoungDiagram.mem_corners, ← maximal_mem_iff_isCorner]
  rfl

/-- Under `YoungDiagram.orderIsoFinLowerSet`, the insertion points of `μ` are precisely its addable
cells `μ.IsAddable c`. -/
@[simp, grind =] theorem isInsertionPoint_orderIsoFinLowerSet {μ : YoungDiagram} {c : ℕ × ℕ} :
    (orderIsoFinLowerSet μ).IsInsertionPoint c ↔ μ.IsAddable c := by
  rw [FinLowerSet.isInsertionPoint_def, _root_.YoungDiagram.isAddable_def]; rfl

private lemma orderIsoFinLowerSet_covBy_iff {ν μ : YoungDiagram} :
    orderIsoFinLowerSet ν ⋖ orderIsoFinLowerSet μ ↔ ν ⋖ μ := by
  refine ⟨fun h ↦ ⟨orderIsoFinLowerSet.lt_iff_lt.mp h.lt, fun κ hνκ hκμ ↦
      h.2 (orderIsoFinLowerSet.lt_iff_lt.mpr hνκ) (orderIsoFinLowerSet.lt_iff_lt.mpr hκμ)⟩,
    fun h ↦ ⟨orderIsoFinLowerSet.lt_iff_lt.mpr h.lt, fun K hνK hKμ ↦ ?_⟩⟩
  have h1 : ν < orderIsoFinLowerSet.symm K := by
    rw [← orderIsoFinLowerSet.lt_iff_lt, _root_.OrderIso.apply_symm_apply]; exact hνK
  have h2 : orderIsoFinLowerSet.symm K < μ := by
    rw [← orderIsoFinLowerSet.lt_iff_lt, _root_.OrderIso.apply_symm_apply]; exact hKμ
  exact h.2 h1 h2

/-- Lower covers of a Young diagram `μ` correspond bijectively to its corners `μ.corners`. -/
noncomputable def lowerCoverEquivCorners (μ : YoungDiagram) :
    {ν : YoungDiagram // ν ⋖ μ} ≃ μ.corners :=
  ((Equiv.subtypeEquiv orderIsoFinLowerSet.toEquiv fun ν : YoungDiagram ↦
      (@orderIsoFinLowerSet_covBy_iff ν μ).symm).trans
    (orderIsoFinLowerSet μ).lowerCoverEquivDeletionPoints).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [deletionPoints_orderIsoFinLowerSet])

/-- Upper covers of a Young diagram `μ` correspond bijectively to its addable cells `μ.addables`. -/
noncomputable def upperCoverEquivAddables (μ : YoungDiagram) :
    {ν : YoungDiagram // μ ⋖ ν} ≃ μ.addables :=
  ((Equiv.subtypeEquiv orderIsoFinLowerSet.toEquiv fun ν : YoungDiagram ↦
      (@orderIsoFinLowerSet_covBy_iff μ ν).symm).trans
    (orderIsoFinLowerSet μ).upperCoverEquivInsertionPoints).trans
    (Equiv.subtypeEquivRight fun _ ↦ by
      rw [isInsertionPoint_orderIsoFinLowerSet, _root_.YoungDiagram.mem_addables])

end YoungDiagram

namespace FinLowerSet
section Benchmarks

/-- Every principal finite lower set `Iic (m, n)` in `ℕ × ℕ` is a `(m + 1) × (n + 1)` rectangle. -/
@[simp] theorem card_Iic_natProd (m n : ℕ) :
    (Iic (m, n) : FinLowerSet (ℕ × ℕ)).card = (m + 1) * (n + 1) := by
  rw [card_def, carrier_Iic, Finset.card_Iic_prod, Nat.card_Iic, Nat.card_Iic]

/-- **Intended-domain infinite finitary witness**: `ℕ × ℕ` satisfies `LocallyFiniteOrderBot (ℕ × ℕ)`
while `FinLowerSet (ℕ × ℕ)` (isomorphic to Young's lattice) is infinite. -/
instance instInfiniteNatProd : Infinite (FinLowerSet (ℕ × ℕ)) :=
  Infinite.of_injective (fun n : ℕ ↦ Iic ((n, 0) : ℕ × ℕ)) fun _ _ h ↦
    congrArg Prod.fst (Iic_inj.mp h)

/-- In any partial order with no minimal elements (`[NoMinOrder P]`), every finite lower set is
empty (`= ⊥`). -/
theorem eq_bot_of_noMinOrder {P : Type*} [PartialOrder P] [NoMinOrder P]
    (I : FinLowerSet P) : I = ⊥ := by
  by_contra hI
  obtain ⟨x, hx⟩ := I.carrier.finite_toSet.exists_minimal (coe_nonempty.mpr hI)
  obtain ⟨y, hyx⟩ := exists_lt x
  exact hyx.not_ge (hx.le_of_le (I.lower hyx.le hx.prop) hyx.le)

/-- On any partial order `P` with `[NoMinOrder P]`, `FinLowerSet P` collapses to `⊥`. -/
scoped instance instUniqueOfNoMinOrder {P : Type*} [PartialOrder P] [NoMinOrder P] :
    Unique (FinLowerSet P) := ⟨⟨⊥⟩, eq_bot_of_noMinOrder⟩

/-- **Sharpness benchmark on `ℤ`**: every finite lower set of `ℤ` equals `⊥`. -/
theorem int_eq_bot (I : FinLowerSet ℤ) : I = ⊥ := eq_bot_of_noMinOrder I

/-- `FinLowerSet ℤ` is a subsingleton (`{⊥}`), contrasting with `Infinite ℤ`. -/
theorem subsingleton_int : Subsingleton (FinLowerSet ℤ) :=
  ⟨fun I J ↦ by rw [int_eq_bot I, int_eq_bot J]⟩

/-- `FinLowerSet ℤ` has no join-irreducible elements. -/
theorem isEmpty_supIrred_int : IsEmpty {I : FinLowerSet ℤ // SupIrred I} :=
  ⟨fun ⟨I, hI⟩ ↦ hI.ne_bot (int_eq_bot I)⟩

/-- **Sharpness of `[LocallyFiniteOrderBot P]` in `OrderIso.supIrredFinLowerSet`**: `ℤ` admits no
order isomorphism to `{I : FinLowerSet ℤ // SupIrred I}`. -/
theorem not_nonempty_orderIso_supIrred_int :
    ¬ Nonempty (ℤ ≃o {I : FinLowerSet ℤ // SupIrred I}) := by
  let _ := isEmpty_supIrred_int
  exact fun ⟨e⟩ ↦ IsEmpty.false (e 0)

end Benchmarks
end FinLowerSet

end PaperLib
