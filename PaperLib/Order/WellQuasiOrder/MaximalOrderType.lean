module

public import PaperLib.Order.WellQuasiOrder.Kruskal
public import PaperLib.SetTheory.Ordinal.Hessenberg
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.SetTheory.Cardinal.Regular

import PaperLib.Order.UpperLower.NoetherianPoset
import PaperLib.SetTheory.Ordinal.PartitionCalculus
import Mathlib.Data.Finset.Max
import Mathlib.Order.Extension.Linear
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Maximal Order Types of Well-Quasi-Orders and the De Jongh–Parikh Attainment Theorem

This module develops the ordinal invariant theory of well-quasi-ordered partially ordered sets on
canonical `Ordinal.{u}` and `PartialOrder` carriers under standard Lean axioms (see
`PaperLib.Order.WellQuasiOrder.MaximalOrderAlgebra` and
`PaperLib.Order.WellQuasiOrder.KruskalTerm` for the disjoint sum, Cartesian product, Schmidt
Higman upper bound, and ranked Kruskal term results):

1. **Linear extensions and Higman's linearization characterization**: `Order.IsLinearExtension`,
   `Order.IsLinearExtension.typeLT`, Szpilrajn existence (`Order.exists_isLinearExtension`),
   extension of injective order-reflecting maps (`Order.exists_isLinearExtension_strictMono`), and
   the equivalence between `WellQuasiOrderedLE` and well-foundedness of all linear extensions
   (`Order.wellQuasiOrderedLE_iff_forall_wellFoundedLT_linearExtension`,
   `Order.wellQuasiOrderedLE_iff_forall_wellFoundedLT_antisymmetrization`).
2. **Maximal order types and functorial bounds**: `Order.maximalOrderType` ($o(X)$), invariance
   under order isomorphisms, exact evaluation on well-orders, monotonicity under injective
   `≤`-reflecting maps, order embeddings, and subsets, order-type bounds along monotone maps,
   the Carruth–Hessenberg union bound (`Ordinal.typeLT_union_le_nadd`,
   `Order.maximalOrderType_union_le_nadd`), finite indexed union bounds, and lower-set
   lexicographic gluing (`Order.exists_isLinearExtension_typeLT_eq_add_of_isLowerSet`).
3. **Hessenberg arithmetic helpers**: `Ordinal.nadd_omega0_opow_eq_add`,
   `Ordinal.nmul_lt_omega0_opow_omega0_opow`, and `Ordinal.lt_nadd_iff_exists`.
4. **The de Jongh–Parikh attainment theorem**: Radó–Milner chain extraction in well-quasi-orders of
   regular infinite cardinality (`Order.exists_isChain_card_eq_of_isRegular`), existence of a
   linear extension attaining $o(X)$ (`Order.exists_isLinearExtension_typeLT_eq_maximalOrderType`),
   cardinality equality `Order.card_maximalOrderType`, lower-set residual bounds, the residual
   recursion formula `Order.maximalOrderType_eq_iSup_compl_Ici`, and the leading-term lower-set
   decomposition `Order.exists_isLowerSet_maximalOrderType_split`.

## Main declarations

- `Order.IsLinearExtension`, `Order.isLinearExtension_def`, `Order.isLinearExtension_iff`,
  `Order.IsLinearExtension.le_of_le`, `Order.IsLinearExtension.lt_of_lt`,
  `Order.exists_isLinearExtension`, `Order.instNonemptyIsLinearExtension`,
  `Order.IsLinearExtension.eq_self`.
- `Order.IsLinearExtension.wellFoundedLT`, `Order.IsLinearExtension.isWellOrder`,
  `Order.exists_isLinearExtension_strictMono`,
  `Order.wellQuasiOrderedLE_iff_forall_wellFoundedLT_linearExtension`,
  `Order.wellQuasiOrderedLE_iff_forall_wellFoundedLT_antisymmetrization`.
- `Order.IsLinearExtension.typeLT`, `Order.maximalOrderType`, `Order.maximalOrderType_def`,
  `Order.IsLinearExtension.typeLT_le_maximalOrderType`, `Order.maximalOrderType_le_iff`,
  `Order.lt_maximalOrderType_iff`, `Order.maximalOrderType_of_isEmpty`,
  `Order.maximalOrderType_eq_zero_iff`, `Order.maximalOrderType_pos_iff`,
  `Order.maximalOrderType_of_linearOrder`, `Order.maximalOrderType_congr`,
  `Order.wellQuasiOrderedLE_of_le_imp`, `Order.maximalOrderType_le_of_injective_le_imp`,
  `Order.maximalOrderType_le_of_orderEmbedding`, `Order.maximalOrderType_subset_le`,
  `Order.wellFoundedLT_of_monotone_surjective`,
  `Order.typeLT_le_maximalOrderType_of_monotone_surjective`,
  `Order.wellFoundedLT_subset_of_monotone`,
  `Order.typeLT_subset_le_maximalOrderType_of_monotone`, `Ordinal.typeLT_union_le_nadd`,
  `Order.maximalOrderType_union_le_nadd`, `Order.maximalOrderType_biUnion_finset_le_naddList`,
  `Order.exists_isLinearExtension_typeLT_eq_add_of_isLowerSet`.
- `Ordinal.nadd_omega0_opow_eq_add`, `Ordinal.nmul_lt_omega0_opow_omega0_opow`,
  `Ordinal.lt_nadd_iff_exists`.
- `Order.exists_isChain_card_eq_of_isRegular`,
  `Order.exists_isLinearExtension_typeLT_eq_maximalOrderType`, `Order.card_maximalOrderType`,
  `Order.add_maximalOrderType_compl_le_of_isLowerSet`, `Order.maximalOrderType_compl_Ici_lt`,
  `Order.maximalOrderType_eq_iSup_compl_Ici`, `Order.exists_isLowerSet_maximalOrderType_split`.
-/

@[expose] public section

open Function Set
open scoped Cardinal Ordinal

universe u v

namespace Order

section LinearExtensions

/-- A `LinearOrder` structure `L` on `X` is a *linear extension* (or *linearization*) of `(X, ≤)`
if `x ≤ y` implies `@LE.le X L.toLE x y` for all `x, y : X`. -/
def IsLinearExtension (X : Type u) [LE X] (L : LinearOrder X) : Prop :=
  ∀ ⦃x y : X⦄, x ≤ y → @LE.le X L.toLE x y

/-- Unfolding identity for `Order.IsLinearExtension`. -/
lemma isLinearExtension_def (X : Type u) [LE X] (L : LinearOrder X) :
    IsLinearExtension X L = (∀ ⦃x y : X⦄, x ≤ y → @LE.le X L.toLE x y) := rfl

/-- Logical characterization of `Order.IsLinearExtension`. -/
lemma isLinearExtension_iff {X : Type u} [LE X] {L : LinearOrder X} :
    IsLinearExtension X L ↔ ∀ ⦃x y : X⦄, x ≤ y → @LE.le X L.toLE x y := Iff.rfl

/-- A linear extension preserves weak inequalities `x ≤ y`. -/
lemma IsLinearExtension.le_of_le {X : Type u} [LE X] {L : LinearOrder X}
    (hL : IsLinearExtension X L) {x y : X} (hxy : x ≤ y) :
    @LE.le X L.toLE x y := hL hxy

/-- On a partially ordered set, every linear extension preserves strict inequalities `x < y`. -/
lemma IsLinearExtension.lt_of_lt {X : Type u} [PartialOrder X] {L : LinearOrder X}
    (hL : IsLinearExtension X L) {x y : X} (hxy : x < y) :
    @LT.lt X L.toLT x y :=
  @lt_of_le_of_ne X L.toPartialOrder x y (hL hxy.le) hxy.ne

/-- Type synonym equipping `X` with a chosen `LinearOrder` structure `L` without instance diamonds.
-/
private def WithLinear (X : Type u) (_L : LinearOrder X) : Type u := X

@[instance_reducible]
private instance instLinearOrderWithLinear {X : Type u} (L : LinearOrder X) :
    LinearOrder (WithLinear X L) := L

/-- Construct a `LinearOrder X` from a binary relation `s` satisfying `IsLinearOrder X s`. -/
@[instance_reducible]
private noncomputable def linearOrderOfIsLinearOrder {X : Type u} (s : X → X → Prop)
    (hs : IsLinearOrder X s) : LinearOrder X :=
  let _ : IsPartialOrder X s := hs.toIsPartialOrder
  let _ : Std.Total s := hs.toTotal
  { le := s
    le_refl := refl_of s
    le_trans := fun _ _ _ ↦ trans_of s
    le_antisymm := fun _ _ ↦ antisymm_of s
    le_total := total_of s
    toDecidableLE := Classical.decRel s }

/-- Pull back a `LinearOrder Y` along an equivalence `e : X ≃ Y`. -/
@[instance_reducible]
private noncomputable def comapLinearOrder {X Y : Type u} (e : X ≃ Y) (L : LinearOrder Y) :
    LinearOrder X :=
  @LinearOrder.lift' X Y L e e.injective

/-- Restrict a `LinearOrder X` to a subset `S : Set X`. -/
@[instance_reducible]
private noncomputable def restrictLinearExtension {X : Type u} (L : LinearOrder X) (S : Set X) :
    LinearOrder S :=
  @Subtype.instLinearOrder X L (· ∈ S)

private lemma isLinearExtension_restrict {X : Type u} [PartialOrder X] {L : LinearOrder X}
    (hL : IsLinearExtension X L) (S : Set X) :
    IsLinearExtension S (restrictLinearExtension L S) :=
  fun _ _ hxy ↦ hL hxy

/-- **Szpilrajn's Extension Theorem** in bundled `LinearOrder` form: every partially ordered set
`X` admits a linear extension `L : LinearOrder X`. -/
theorem exists_isLinearExtension (X : Type u) [PartialOrder X] :
    ∃ L : LinearOrder X, IsLinearExtension X L := by
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder ((· ≤ ·) : X → X → Prop)
  exact ⟨linearOrderOfIsLinearOrder s hs, fun _ _ hxy ↦ hrs _ _ hxy⟩

/-- The subtype of linear extensions of any partially ordered set `X` is nonempty. -/
instance instNonemptyIsLinearExtension (X : Type u) [PartialOrder X] :
    Nonempty {L : LinearOrder X // IsLinearExtension X L} :=
  let ⟨L, hL⟩ := exists_isLinearExtension X; ⟨⟨L, hL⟩⟩

/-- On a linearly ordered type `X`, the ambient `LinearOrder X` is the unique linear extension of
`X`. -/
lemma IsLinearExtension.eq_self {X : Type u} [inst : LinearOrder X] {L : LinearOrder X}
    (hL : @IsLinearExtension X inst.toLE L) : L = inst := by
  refine LinearOrder.ext_lt fun x y ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnot
    exact (@not_le_of_gt X L.toPreorder x y hlt) (hL (@le_of_not_gt X inst y x hnot))
  · exact @IsLinearExtension.lt_of_lt X inst.toPartialOrder L hL x y hlt

/-- Every linear extension of a well-quasi-ordered relation `≤` is well-founded (`WellFoundedLT`).
-/
theorem IsLinearExtension.wellFoundedLT {X : Type u} [LE X] [WellQuasiOrderedLE X]
    {L : LinearOrder X} (hL : IsLinearExtension X L) :
    @WellFoundedLT X L.toLT := by
  rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (α := X) f
  exact (@not_le_of_gt X L.toPreorder (f n) (f m) (f.map_rel_iff.mpr hmn)) (hL hle)

/-- Every linear extension `L` of a well-quasi-order `X` induces an `IsWellOrder` on `L.lt`. -/
lemma IsLinearExtension.isWellOrder {X : Type u} [LE X] [WellQuasiOrderedLE X]
    {L : LinearOrder X} (hL : IsLinearExtension X L) : IsWellOrder X L.lt := by
  have : WellFoundedLT (WithLinear X L) := hL.wellFoundedLT
  exact (inferInstance : IsWellOrder (WithLinear X L) (· < ·))

/-- **Order-Reflecting Injection Extension Lemma**: if `X` is a partial order, `I` is a linear
order, and `f : I → X` is injective and reflects `≤` (`∀ i j, f i ≤ f j → i ≤ j`), then there
exists a linear extension `L` of `X` making `f : I → (X, L)` strictly monotone. -/
theorem exists_isLinearExtension_strictMono {X : Type u} {I : Type v}
    [PartialOrder X] [LinearOrder I] {f : I → X} (hf_inj : Injective f)
    (hf_refl : ∀ ⦃i j : I⦄, f i ≤ f j → i ≤ j) :
    ∃ L : LinearOrder X, IsLinearExtension X L ∧
      ∀ ⦃i j : I⦄, i < j → @LT.lt X L.toLT (f i) (f j) := by
  let R : X → X → Prop := fun x y ↦ x ≤ y ∨ ∃ i j : I, i ≤ j ∧ x ≤ f i ∧ f j ≤ y
  have hpo : IsPartialOrder X R :=
    { refl := fun x ↦ Or.inl (le_refl x)
      trans := by
        rintro x y z (hxy | ⟨i, j, hij, hxfi, hfjy⟩) (hyz | ⟨k, l, hkl, hyfk, hflz⟩)
        · exact Or.inl (hxy.trans hyz)
        · exact Or.inr ⟨k, l, hkl, hxy.trans hyfk, hflz⟩
        · exact Or.inr ⟨i, j, hij, hxfi, hfjy.trans hyz⟩
        · exact Or.inr ⟨i, l, (hij.trans (hf_refl (hfjy.trans hyfk))).trans hkl, hxfi, hflz⟩
      antisymm := by
        rintro x y (hxy | ⟨i, j, hij, hxfi, hfjy⟩) (hyx | ⟨k, l, hkl, hyfk, hflx⟩)
        · exact le_antisymm hxy hyx
        · obtain rfl : k = l := le_antisymm hkl (hf_refl (hflx.trans (hxy.trans hyfk)))
          exact le_antisymm hxy (hyfk.trans hflx)
        · obtain rfl : i = j := le_antisymm hij (hf_refl (hfjy.trans (hyx.trans hxfi)))
          exact le_antisymm (hxfi.trans hfjy) hyx
        · have hjk : j ≤ k := hf_refl (hfjy.trans hyfk)
          have hli : l ≤ i := hf_refl (hflx.trans hxfi)
          obtain rfl : i = j := le_antisymm hij (hjk.trans (hkl.trans hli))
          obtain rfl : i = k := le_antisymm hjk (hkl.trans hli)
          obtain rfl : i = l := le_antisymm hkl hli
          exact le_antisymm (hxfi.trans hfjy) (hyfk.trans hflx) }
  obtain ⟨s, hs, hRs⟩ := @extend_partialOrder X R hpo
  let L := linearOrderOfIsLinearOrder s hs
  refine ⟨L, fun x y hxy ↦ hRs x y (Or.inl hxy), fun i j hij ↦ ?_⟩
  exact @lt_of_le_of_ne X L.toPartialOrder (f i) (f j)
    (hRs (f i) (f j) (Or.inr ⟨i, j, hij.le, le_rfl, le_rfl⟩)) (hf_inj.ne hij.ne)

/-- **Higman's Linearization Theorem**: a partially ordered set `X` is well-quasi-ordered
(`WellQuasiOrderedLE X`) if and only if every linear extension of `X` is a well-order
(`WellFoundedLT`). -/
theorem wellQuasiOrderedLE_iff_forall_wellFoundedLT_linearExtension (X : Type u) [PartialOrder X] :
    WellQuasiOrderedLE X ↔
      ∀ L : LinearOrder X, IsLinearExtension X L → @WellFoundedLT X L.toLT := by
  refine ⟨fun _ _ hL ↦ hL.wellFoundedLT, fun h ↦ ?_⟩
  rw [wellQuasiOrderedLE_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · obtain ⟨L₀, hL₀⟩ := exists_isLinearExtension X
    exact Subrelation.wf (fun {_ _} hxy ↦ hL₀.lt_of_lt hxy) (h L₀ hL₀)
  · by_contra! hinf
    let e : ℕ ↪ s := hinf.natEmbedding s
    let f : ℕᵒᵈ → X := fun n ↦ (e (OrderDual.ofDual n)).1
    have hf_inj : Injective f := fun _ _ hmn ↦
      OrderDual.ofDual.injective (e.injective (Subtype.ext hmn))
    have hf_refl : ∀ ⦃m n : ℕᵒᵈ⦄, f m ≤ f n → m ≤ n := fun m n hle ↦ by
      by_cases hmn : m = n
      · exact hmn.le
      · exact False.elim (hs (e (OrderDual.ofDual m)).2 (e (OrderDual.ofDual n)).2
          (fun heq ↦ hmn (hf_inj heq)) hle)
    obtain ⟨L, hL_ext, hL_strict⟩ := exists_isLinearExtension_strictMono hf_inj hf_refl
    let emb : (· > · : ℕ → ℕ → Prop) ↪r L.lt :=
      RelEmbedding.ofMonotone (fun n : ℕ ↦ f (OrderDual.toDual n)) fun m n (hmn : n < m) ↦
        hL_strict (show OrderDual.toDual m < OrderDual.toDual n from hmn)
    exact RelEmbedding.not_wellFounded emb (h L hL_ext)

/-- Preorder formulation of Higman's linearization theorem: a preorder `X` is well-quasi-ordered
if and only if every linear extension of `Antisymmetrization X (· ≤ ·)` is well-founded. -/
theorem wellQuasiOrderedLE_iff_forall_wellFoundedLT_antisymmetrization (X : Type u) [Preorder X] :
    WellQuasiOrderedLE X ↔
      ∀ L : LinearOrder (Antisymmetrization X (· ≤ ·)),
        IsLinearExtension (Antisymmetrization X (· ≤ ·)) L →
          @WellFoundedLT (Antisymmetrization X (· ≤ ·)) L.toLT := by
  rw [← wellQuasiOrderedLE_iff_forall_wellFoundedLT_linearExtension]
  refine ⟨fun _ ↦ Monotone.wellQuasiOrderedLE_of_wellQuasiOrderedLE_of_surjective
    (fun _ _ h ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mpr h) Quotient.mk_surjective,
    fun h ↦ ⟨fun f ↦ ?_⟩⟩
  obtain ⟨m, n, hmn, hle⟩ := @wellQuasiOrdered_le _ _ h (toAntisymmetrization (· ≤ ·) ∘ f)
  exact ⟨m, n, hmn, toAntisymmetrization_le_toAntisymmetrization_iff.mp hle⟩

end LinearExtensions

end Order

namespace Ordinal

/-- **Carruth–Hessenberg Union Bound**: in any well-ordered type `W`, the order type of the union
`S ∪ T` of two subsets is bounded above by the Hessenberg natural sum `nadd (typeLT S) (typeLT T)`.
-/
theorem typeLT_union_le_nadd {W : Type u} [LinearOrder W] [WellFoundedLT W] (S T : Set W) :
    typeLT (S ∪ T : Set W) ≤ nadd (typeLT S) (typeLT T) := by
  suffices ∀ (γ : Ordinal.{u}) (A B : Set W), nadd (typeLT A) (typeLT B) = γ →
      typeLT (A ∪ B : Set W) ≤ γ from this _ S T rfl
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro A B hγ
    by_contra! hgt
    let z : (A ∪ B : Set W) := enum (α := (A ∪ B : Set W)) (· < ·) ⟨γ, hgt⟩
    have htpz : typein (α := (A ∪ B : Set W)) (· < ·) z = γ := typein_enum (· < ·) hgt
    let A' : Set W := {w ∈ A | w < z.1}
    let B' : Set W := {w ∈ B | w < z.1}
    have hA' : typeLT A' ≤ typeLT A := typeLT_subset_le fun _ hw ↦ hw.1
    have hB' : typeLT B' ≤ typeLT B := typeLT_subset_le fun _ hw ↦ hw.1
    let iso : (A' ∪ B' : Set W) ≃o Iio z :=
      { toFun := fun w ↦ ⟨⟨w.1, w.2.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)⟩,
          w.2.elim And.right And.right⟩
        invFun := fun w ↦ ⟨w.1.1, w.1.2.elim (fun h ↦ Or.inl ⟨h, w.2⟩) (fun h ↦ Or.inr ⟨h, w.2⟩)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    have htp_union : typeLT (A' ∪ B' : Set W) = γ := by
      rw [type_eq.mpr ⟨iso.toRelIsoLT⟩, type_Iio_lt, htpz]
    have hcut_lt : ∀ {C : Set W} (hz : z.1 ∈ C), typeLT {w ∈ C | w < z.1} < typeLT C := by
      intro C hz
      let isoC : ({w ∈ C | w < z.1} : Set W) ≃o Iio (⟨z.1, hz⟩ : C) :=
        { toFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
          invFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      rw [type_eq.mpr ⟨isoC.toRelIsoLT⟩, type_Iio_lt]
      exact typein_lt_type (· < ·) (⟨z.1, hz⟩ : C)
    have hlt_nadd : nadd (typeLT A') (typeLT B') < γ := by
      rw [← hγ]
      exact z.2.elim (fun hz ↦ nadd_lt_nadd_of_lt_of_le (hcut_lt hz) hB')
        (fun hz ↦ nadd_lt_nadd_of_le_of_lt hA' (hcut_lt hz))
    exact hlt_nadd.not_ge (htp_union ▸ ih _ hlt_nadd A' B' rfl)

end Ordinal

namespace Order

section MaximalOrderTypeBasic

/-- The ordinal order type of a well-quasi-order `X` equipped with a linear extension `L`. -/
noncomputable def IsLinearExtension.typeLT {X : Type u} [LE X] [WellQuasiOrderedLE X]
    {L : LinearOrder X} (hL : IsLinearExtension X L) : Ordinal.{u} :=
  @Ordinal.type X L.lt hL.isWellOrder

/-- Pulling back a linear extension along `e : X ≃ Y` preserves its order type. -/
private lemma comapLinearOrder_typeLT {X Y : Type u} [LE X] [LE Y]
    [WellQuasiOrderedLE X] [WellQuasiOrderedLE Y] (e : X ≃ Y) {LY : LinearOrder Y}
    (hLY : IsLinearExtension Y LY) (hLX : IsLinearExtension X (comapLinearOrder e LY)) :
    hLX.typeLT = hLY.typeLT := by
  have := hLX.isWellOrder
  have := hLY.isWellOrder
  let iso : (comapLinearOrder e LY).lt ≃r LY.lt := ⟨e, Iff.rfl⟩
  exact Ordinal.type_eq.mpr ⟨iso⟩

/-- The **maximal order type** $o(X)$ of a well-quasi-ordered partially ordered set `X`, defined as
the supremum of `hL.typeLT` over all linear extensions `L` of `X`. -/
noncomputable def maximalOrderType (X : Type u) [PartialOrder X] [WellQuasiOrderedLE X] :
    Ordinal.{u} :=
  ⨆ L : {L : LinearOrder X // IsLinearExtension X L}, L.2.typeLT

/-- Unfolding identity for `Order.maximalOrderType`. -/
lemma maximalOrderType_def (X : Type u) [PartialOrder X] [WellQuasiOrderedLE X] :
    maximalOrderType X =
      ⨆ L : {L : LinearOrder X // IsLinearExtension X L}, L.2.typeLT := rfl

/-- Every linear extension `L` of `X` has order type bounded above by `maximalOrderType X`. -/
theorem IsLinearExtension.typeLT_le_maximalOrderType {X : Type u} [PartialOrder X]
    [WellQuasiOrderedLE X] {L : LinearOrder X} (hL : IsLinearExtension X L) :
    hL.typeLT ≤ maximalOrderType X :=
  Ordinal.le_iSup (fun M : {L : LinearOrder X // IsLinearExtension X L} ↦ M.2.typeLT) ⟨L, hL⟩

/-- Upper-bound characterization of `Order.maximalOrderType`. -/
theorem maximalOrderType_le_iff {X : Type u} [PartialOrder X] [WellQuasiOrderedLE X]
    {α : Ordinal.{u}} :
    maximalOrderType X ≤ α ↔
      ∀ (L : LinearOrder X) (hL : IsLinearExtension X L), hL.typeLT ≤ α := by
  rw [maximalOrderType, Ordinal.iSup_le_iff, Subtype.forall]

/-- Strict lower-bound characterization of `Order.maximalOrderType`. -/
theorem lt_maximalOrderType_iff {X : Type u} [PartialOrder X] [WellQuasiOrderedLE X]
    {α : Ordinal.{u}} :
    α < maximalOrderType X ↔
      ∃ (L : LinearOrder X) (hL : IsLinearExtension X L), α < hL.typeLT := by
  rw [maximalOrderType, Ordinal.lt_iSup_iff, Subtype.exists]

/-- The maximal order type of an empty well-quasi-order is `0`. -/
@[simp]
theorem maximalOrderType_of_isEmpty (X : Type u) [PartialOrder X] [WellQuasiOrderedLE X]
    [IsEmpty X] : maximalOrderType X = 0 := by
  refine le_antisymm (maximalOrderType_le_iff.mpr fun L hL ↦ ?_) zero_le
  have := hL.isWellOrder
  exact ((@Ordinal.type_eq_zero_iff_isEmpty X L.lt this).mpr ‹_›).le

/-- `maximalOrderType X = 0` holds if and only if `X` is empty. -/
@[simp, grind =]
theorem maximalOrderType_eq_zero_iff {X : Type u} [PartialOrder X] [WellQuasiOrderedLE X] :
    maximalOrderType X = 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ maximalOrderType_of_isEmpty X⟩
  obtain ⟨L, hL⟩ := exists_isLinearExtension X
  have hle := hL.typeLT_le_maximalOrderType
  rw [h, le_zero_iff] at hle
  have := hL.isWellOrder
  exact (@Ordinal.type_eq_zero_iff_isEmpty X L.lt this).mp hle

/-- `0 < maximalOrderType X` holds if and only if `X` is nonempty. -/
@[simp, grind =]
theorem maximalOrderType_pos_iff {X : Type u} [PartialOrder X] [WellQuasiOrderedLE X] :
    0 < maximalOrderType X ↔ Nonempty X := by
  rw [pos_iff_ne_zero, ne_eq, maximalOrderType_eq_zero_iff, not_isEmpty_iff]

/-- On a well-ordered type `X` (`[LinearOrder X] [WellFoundedLT X]`), `maximalOrderType X` equals
its order type `typeLT X`. -/
theorem maximalOrderType_of_linearOrder (X : Type u) [inst : LinearOrder X] [WellFoundedLT X] :
    maximalOrderType X = typeLT X := by
  have hself : IsLinearExtension X inst := fun _ _ h ↦ h
  refine le_antisymm (maximalOrderType_le_iff.mpr fun L hL ↦ ?_) ?_
  · obtain rfl := IsLinearExtension.eq_self (inst := inst) hL
    rfl
  · exact hself.typeLT_le_maximalOrderType

/-- Order-isomorphic well-quasi-orders have equal maximal order types. -/
theorem maximalOrderType_congr {X Y : Type u} [PartialOrder X] [PartialOrder Y]
    [WellQuasiOrderedLE X] [WellQuasiOrderedLE Y] (e : X ≃o Y) :
    maximalOrderType X = maximalOrderType Y := by
  have hle : ∀ {A B : Type u} [PartialOrder A] [PartialOrder B]
      [WellQuasiOrderedLE A] [WellQuasiOrderedLE B] (f : A ≃o B),
      maximalOrderType B ≤ maximalOrderType A := fun f ↦
    maximalOrderType_le_iff.mpr fun LB hLB ↦ by
      have hLA : IsLinearExtension _ (comapLinearOrder f.toEquiv LB) :=
        fun _ _ hab ↦ hLB (f.monotone hab)
      rw [← comapLinearOrder_typeLT f.toEquiv hLB hLA]
      exact hLA.typeLT_le_maximalOrderType
  exact le_antisymm (hle e.symm) (hle e)

/-- Pulling back `WellQuasiOrderedLE` along any map `f : Y → X` that reflects `≤`. -/
theorem wellQuasiOrderedLE_of_le_imp {X : Type u} {Y : Type v} [LE X] [LE Y]
    [WellQuasiOrderedLE X] {f : Y → X} (hf : ∀ ⦃a b : Y⦄, f a ≤ f b → a ≤ b) :
    WellQuasiOrderedLE Y :=
  ⟨fun seq ↦ let ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (f ∘ seq); ⟨m, n, hmn, hf hle⟩⟩

/-- **Injective Reflection Monotonicity**: if `f : Y → X` is injective and reflects `≤`
(`f a ≤ f b → a ≤ b`), then `maximalOrderType Y ≤ maximalOrderType X`. -/
theorem maximalOrderType_le_of_injective_le_imp {X Y : Type u} [PartialOrder X] [PartialOrder Y]
    [WellQuasiOrderedLE X] {f : Y → X} (hf_inj : Injective f)
    (hf_refl : ∀ ⦃a b : Y⦄, f a ≤ f b → a ≤ b) :
    have : WellQuasiOrderedLE Y := wellQuasiOrderedLE_of_le_imp hf_refl
    maximalOrderType Y ≤ maximalOrderType X := by
  dsimp only
  let _ : WellQuasiOrderedLE Y := wellQuasiOrderedLE_of_le_imp hf_refl
  refine maximalOrderType_le_iff.mpr fun LY hLY ↦ ?_
  obtain ⟨LX, hLX, hstrict⟩ := @exists_isLinearExtension_strictMono X Y _ LY f hf_inj
    fun _ _ hab ↦ hLY (hf_refl hab)
  have := hLY.isWellOrder
  have := hLX.isWellOrder
  let emb : LY.lt ↪r LX.lt := ⟨⟨f, hf_inj⟩, fun {a b} ↦ ⟨fun hlt ↦ by
    by_contra hnot
    rcases @lt_trichotomy Y LY a b with hab | rfl | hba
    · exact hnot hab
    · exact (@lt_irrefl X LX.toPreorder (f a)) hlt
    · exact (@lt_asymm X LX.toPreorder _ _ hlt) (hstrict hba), fun hab ↦ hstrict hab⟩⟩
  exact (Ordinal.type_le_iff'.mpr ⟨emb⟩).trans hLX.typeLT_le_maximalOrderType

/-- **Order-Embedding Monotonicity**: if `e : Y ↪o X` is an order embedding into a well-quasi-order
`X`, then `maximalOrderType Y ≤ maximalOrderType X`. -/
theorem maximalOrderType_le_of_orderEmbedding {X Y : Type u} [PartialOrder X] [PartialOrder Y]
    [WellQuasiOrderedLE X] [WellQuasiOrderedLE Y] (e : Y ↪o X) :
    maximalOrderType Y ≤ maximalOrderType X :=
  maximalOrderType_le_of_injective_le_imp e.injective fun {_ _} h ↦ e.map_rel_iff.mp h

/-- Subset monotonicity of `Order.maximalOrderType`: if `S ⊆ T` in `X`, then
`maximalOrderType S ≤ maximalOrderType T`. -/
theorem maximalOrderType_subset_le {X : Type u} [PartialOrder X] [WellQuasiOrderedLE X]
    {S T : Set X} (hST : S ⊆ T) :
    maximalOrderType S ≤ maximalOrderType T :=
  maximalOrderType_le_of_orderEmbedding
    ⟨⟨fun x ↦ ⟨x.1, hST x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩

/-- Equality of sets induces equality of maximal order types on subtypes. -/
private lemma maximalOrderType_set_eq {X : Type u} [PartialOrder X] [WellQuasiOrderedLE X]
    {S T : Set X} (hST : S = T) : maximalOrderType S = maximalOrderType T :=
  le_antisymm (maximalOrderType_subset_le hST.subset) (maximalOrderType_subset_le hST.symm.subset)

/-- A surjective monotone map from a well-quasi-ordered preorder onto a linear order forces the
target linear order to be well-founded (`WellFoundedLT`). -/
theorem wellFoundedLT_of_monotone_surjective {X : Type u} {Y : Type v}
    [Preorder X] [WellQuasiOrderedLE X] [LinearOrder Y]
    {g : X → Y} (hg : Monotone g) (hsurj : Surjective g) :
    WellFoundedLT Y :=
  have : WellQuasiOrderedLE Y := hg.wellQuasiOrderedLE_of_wellQuasiOrderedLE_of_surjective hsurj
  wellQuasiOrderedLE_iff_wellFoundedLT.mp this

/-- **Monotone Surjection Bound**: if `X` is a well-quasi-ordered partial order, `Y` is a linear
order, and `g : X → Y` is monotone and surjective, then `Y` is well-ordered and
`typeLT Y ≤ maximalOrderType X`. -/
theorem typeLT_le_maximalOrderType_of_monotone_surjective {X Y : Type u}
    [PartialOrder X] [WellQuasiOrderedLE X] [LinearOrder Y]
    {g : X → Y} (hg : Monotone g) (hsurj : Surjective g) :
    have : WellFoundedLT Y := wellFoundedLT_of_monotone_surjective hg hsurj
    typeLT Y ≤ maximalOrderType X := by
  dsimp only
  have : WellFoundedLT Y := wellFoundedLT_of_monotone_surjective hg hsurj
  rw [← maximalOrderType_of_linearOrder Y]
  exact maximalOrderType_le_of_injective_le_imp (injective_surjInv hsurj) fun a b hle ↦ by
    simpa [surjInv_eq hsurj] using hg hle

/-- Every subset `S` contained in the range of a monotone map `g : X → Y` from a well-quasi-ordered
preorder `X` into a linear order `Y` is well-ordered (`WellFoundedLT S`). -/
theorem wellFoundedLT_subset_of_monotone {X : Type u} {Y : Type v}
    [Preorder X] [WellQuasiOrderedLE X] [LinearOrder Y]
    {g : X → Y} (hg : Monotone g) {S : Set Y} (hS : S ⊆ range g) :
    WellFoundedLT S := by
  refine wellFoundedLT_of_monotone_surjective (g := fun x : (g ⁻¹' S : Set X) ↦ (⟨g x.1, x.2⟩ : S))
    (fun _ _ h ↦ hg h) fun y ↦ ?_
  obtain ⟨x, hx⟩ := hS y.2
  exact ⟨⟨x, show g x ∈ S from hx ▸ y.2⟩, Subtype.ext hx⟩

/-- Subset-of-range bound: if `g : X → Y` is monotone from a well-quasi-ordered partial order `X`
into a linear order `Y`, and `S : Set Y` satisfies `S ⊆ Set.range g`, then
`typeLT S ≤ maximalOrderType X`. -/
theorem typeLT_subset_le_maximalOrderType_of_monotone {X Y : Type u}
    [PartialOrder X] [WellQuasiOrderedLE X] [LinearOrder Y]
    {g : X → Y} (hg : Monotone g) {S : Set Y} (hS : S ⊆ range g) :
    have : WellFoundedLT S := wellFoundedLT_subset_of_monotone hg hS
    typeLT S ≤ maximalOrderType X := by
  dsimp only
  let g' : (g ⁻¹' S : Set X) → S := fun x ↦ ⟨g x.1, x.2⟩
  have hg'_mono : Monotone g' := fun _ _ h ↦ hg h
  have hg'_surj : Surjective g' := fun y ↦
    let ⟨x, hx⟩ := hS y.2; ⟨⟨x, show g x ∈ S from hx ▸ y.2⟩, Subtype.ext hx⟩
  exact (typeLT_le_maximalOrderType_of_monotone_surjective hg'_mono hg'_surj).trans
    (maximalOrderType_le_of_orderEmbedding (OrderEmbedding.subtype _))

/-- **Union Bound for Maximal Order Types**: for any subsets `S, T : Set X` of a well-quasi-order
`X`, `maximalOrderType (S ∪ T : Set X) ≤ nadd (maximalOrderType S) (maximalOrderType T)`. -/
theorem maximalOrderType_union_le_nadd {X : Type u} [PartialOrder X] [WellQuasiOrderedLE X]
    (S T : Set X) :
    maximalOrderType (S ∪ T : Set X) ≤
      Ordinal.nadd (maximalOrderType S) (maximalOrderType T) := by
  refine maximalOrderType_le_iff.mpr fun L hL ↦ ?_
  let W := WithLinear (S ∪ T : Set X) L
  have : WellFoundedLT W := hL.wellFoundedLT
  let S' : Set W := {z : (S ∪ T : Set X) | z.1 ∈ S}
  let T' : Set W := {z : (S ∪ T : Set X) | z.1 ∈ T}
  let eS : S ≃ S' :=
    { toFun := fun x ↦ ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let eT : T ≃ T' :=
    { toFun := fun x ↦ ⟨⟨x.1, Or.inr x.2⟩, x.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hLS : IsLinearExtension S (comapLinearOrder eS inferInstance) :=
    fun _ _ hxy ↦ hL (show (_ : (S ∪ T : Set X)) ≤ _ from hxy)
  have hLT : IsLinearExtension T (comapLinearOrder eT inferInstance) :=
    fun _ _ hxy ↦ hL (show (_ : (S ∪ T : Set X)) ≤ _ from hxy)
  have htpS : typeLT S' = hLS.typeLT := by
    have := hLS.isWellOrder
    exact (Ordinal.type_eq.mpr ⟨⟨eS, Iff.rfl⟩⟩).symm
  have htpT : typeLT T' = hLT.typeLT := by
    have := hLT.isWellOrder
    exact (Ordinal.type_eq.mpr ⟨⟨eT, Iff.rfl⟩⟩).symm
  have huniv : (S' ∪ T' : Set W) = univ :=
    Set.ext fun (z : (S ∪ T : Set X)) ↦ iff_of_true z.2 trivial
  calc hL.typeLT = typeLT W := rfl
    _ = typeLT (univ : Set W) := (Ordinal.typeLT_univ W).symm
    _ = typeLT (S' ∪ T' : Set W) := by rw [huniv]
    _ ≤ Ordinal.nadd (typeLT S') (typeLT T') := Ordinal.typeLT_union_le_nadd S' T'
    _ = Ordinal.nadd hLS.typeLT hLT.typeLT := by rw [htpS, htpT]
    _ ≤ Ordinal.nadd (maximalOrderType S) (maximalOrderType T) :=
      Ordinal.nadd_le_nadd hLS.typeLT_le_maximalOrderType hLT.typeLT_le_maximalOrderType

/-- Finite indexed union bound for `Order.maximalOrderType` in terms of `Ordinal.naddList`. -/
theorem maximalOrderType_biUnion_finset_le_naddList {X : Type u} {ι : Type*}
    [PartialOrder X] [WellQuasiOrderedLE X] (F : Finset ι) (S : ι → Set X) :
    maximalOrderType (⋃ i ∈ F, S i : Set X) ≤
      Ordinal.naddList (F.toList.map fun i ↦ maximalOrderType (S i)) := by
  suffices ∀ l : List ι, maximalOrderType (⋃ i ∈ l, S i : Set X) ≤
      Ordinal.naddList (l.map fun i ↦ maximalOrderType (S i)) by
    rw [maximalOrderType_set_eq (show (⋃ i ∈ F, S i : Set X) = ⋃ i ∈ F.toList, S i by ext; simp)]
    exact this F.toList
  intro l
  induction l with
  | nil =>
    have : IsEmpty (⋃ i ∈ ([] : List ι), S i : Set X) := ⟨fun ⟨_, hx⟩ ↦ by simp at hx⟩
    simp
  | cons a l ih =>
    rw [maximalOrderType_set_eq (show (⋃ i ∈ a :: l, S i : Set X) =
      S a ∪ ⋃ i ∈ l, S i by ext; simp), List.map_cons, Ordinal.naddList_cons]
    exact (maximalOrderType_union_le_nadd _ _).trans (Ordinal.nadd_le_nadd le_rfl ih)

/-- **Lower-Set Lexicographic Gluing**: if `S : Set X` is a lower set of `X`, `L₁` is a linear
extension of `S`, and `L₂` is a linear extension of `Sᶜ = {x : X // x ∉ S}`, then gluing `L₁`
before `L₂` produces a linear extension `L` of `X` with `hL.typeLT = hL₁.typeLT + hL₂.typeLT`. -/
theorem exists_isLinearExtension_typeLT_eq_add_of_isLowerSet {X : Type u} [PartialOrder X]
    [WellQuasiOrderedLE X] {S : Set X} (hS : IsLowerSet S)
    (L₁ : LinearOrder S) (hL₁ : IsLinearExtension S L₁)
    (L₂ : LinearOrder {x : X // x ∉ S}) (hL₂ : IsLinearExtension {x : X // x ∉ S} L₂) :
    ∃ (L : LinearOrder X) (hL : IsLinearExtension X L),
      hL.typeLT = hL₁.typeLT + hL₂.typeLT := by
  classical
  let W₁ := WithLinear S L₁
  let W₂ := WithLinear {x : X // x ∉ S} L₂
  have : WellFoundedLT W₁ := hL₁.wellFoundedLT
  have : WellFoundedLT W₂ := hL₂.wellFoundedLT
  let f (x : X) : W₁ ⊕ₗ W₂ :=
    if hx : x ∈ S then toLex (Sum.inl (⟨x, hx⟩ : S)) else toLex (Sum.inr (⟨x, hx⟩ : {x // x ∉ S}))
  let g (z : W₁ ⊕ₗ W₂) : X := (ofLex z).elim Subtype.val Subtype.val
  let e : X ≃ W₁ ⊕ₗ W₂ :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by dsimp only [f, g]; split_ifs <;> rfl
      right_inv := fun z ↦ by
        rcases h : ofLex z with x | y
        · have hz : z = toLex (Sum.inl x) := by rw [← h]; rfl
          subst hz
          dsimp only [f, g, Sum.elim_inl]
          split_ifs with hx
          · rfl
          · exact False.elim (hx (x : S).2)
        · have hz : z = toLex (Sum.inr y) := by rw [← h]; rfl
          subst hz
          dsimp only [f, g, Sum.elim_inr]
          split_ifs with hy
          · exact False.elim ((y : {x : X // x ∉ S}).2 hy)
          · rfl }
  let L : LinearOrder X := comapLinearOrder e inferInstance
  have hL : IsLinearExtension X L := by
    intro x y hxy
    change f x ≤ f y
    dsimp only [f]
    split_ifs with hx hy hy
    · exact Sum.Lex.inl (hL₁ hxy)
    · exact Sum.Lex.sep _ _
    · exact False.elim (hx (hS hxy hy))
    · exact Sum.Lex.inr (hL₂ hxy)
  refine ⟨L, hL, ?_⟩
  have := hL.isWellOrder
  have heq : hL.typeLT = typeLT (W₁ ⊕ₗ W₂) := Ordinal.type_eq.mpr ⟨⟨e, Iff.rfl⟩⟩
  exact heq.trans Ordinal.type_lt_sum_lex

end MaximalOrderTypeBasic

section HessenbergHelpers

/-- When `η < ω ^ (d + 1)`, the Hessenberg natural sum `nadd (ω ^ d) η` coincides with the ordinary
ordinal sum `ω ^ d + η`. -/
lemma _root_.Ordinal.nadd_omega0_opow_eq_add {d η : Ordinal.{u}} (hη : η < ω ^ (d + 1)) :
    Ordinal.nadd (ω ^ d) η = ω ^ d + η := by
  classical
  let f : Ordinal.{u} →₀ ℕ := Ordinal.cnfCoeff η
  have hf_le : ∀ x ∈ f.support, x ≤ d := fun x hx ↦
    Order.lt_add_one_iff.mp (Ordinal.mem_support_cnfCoeff_lt_of_lt_opow hη hx)
  let f_lo : Ordinal.{u} →₀ ℕ := f.update d 0
  have hf_lo_lt : ∀ x ∈ f_lo.support, x < d := fun x hx ↦ by
    have hxd : x ≠ d := fun h ↦ Finsupp.mem_support_iff.mp hx (by simp [f_lo, h])
    have hxf : x ∈ f.support := Finsupp.mem_support_iff.mpr fun h0 ↦
      Finsupp.mem_support_iff.mp hx (by simp [f_lo, hxd, h0])
    exact lt_of_le_of_ne (hf_le x hxf) hxd
  have hf_split : Finsupp.single d (f d) + f_lo = f := by
    ext x; by_cases hxd : x = d <;> [subst hxd; skip] <;> simp [f_lo, *]
  have hη_eq : η = ω ^ d * (f d : Ordinal.{u}) + Ordinal.cnfEval f_lo := by
    have h := Ordinal.cnfEval_single_add' (a := d) (b := f d) (f := f_lo) hf_lo_lt
    rwa [hf_split, Ordinal.cnfEval_cnfCoeff] at h
  have hcoeff_opow : Ordinal.cnfCoeff (ω ^ d) = Finsupp.single d 1 := by
    have h1 : Ordinal.cnfEval (Finsupp.single d 1) = ω ^ d := by simp
    rw [← h1, Ordinal.cnfCoeff_cnfEval]
  have hadd_f : Finsupp.single d 1 + f = Finsupp.single d (1 + f d) + f_lo := by
    rw [← hf_split, ← add_assoc, Finsupp.single_add, hf_split]
  have hnadd : Ordinal.nadd (ω ^ d) η =
      ω ^ d * ((1 + f d : ℕ) : Ordinal.{u}) + Ordinal.cnfEval f_lo := by
    rw [Ordinal.nadd_def, hcoeff_opow]
    change Ordinal.cnfEval (Finsupp.single d 1 + f) = _
    rw [hadd_f, Ordinal.cnfEval_single_add' hf_lo_lt]
  rw [hnadd, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc, ← hη_eq]

/-- Multiplicative closure of $\omega^{\omega^c}$ under the Hessenberg natural product. -/
theorem _root_.Ordinal.nmul_lt_omega0_opow_omega0_opow {c α β : Ordinal.{u}}
    (hα : α < ω ^ (ω ^ c)) (hβ : β < ω ^ (ω ^ c)) :
    Ordinal.nmul α β < ω ^ (ω ^ c) := by
  rw [Ordinal.lt_omega0_opow_iff_forall_mem_support_cnfCoeff_lt] at hα hβ ⊢
  intro e he
  rw [Ordinal.cnfCoeff_nmul] at he
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Ordinal.mem_support_cnfMul he
  exact Ordinal.nadd_lt_omega0_opow (hα e₁ he₁) (hβ e₂ he₂)

/-- Every ordinal strictly below `nadd α β` is bounded by `nadd α' β` for some `α' < α` or by
`nadd α β'` for some `β' < β`. -/
lemma _root_.Ordinal.lt_nadd_iff_exists {ξ α β : Ordinal.{u}} (h : ξ < Ordinal.nadd α β) :
    (∃ α' < α, ξ ≤ Ordinal.nadd α' β) ∨ (∃ β' < β, ξ ≤ Ordinal.nadd α β') := by
  classical
  obtain ⟨e₀, hlt, heq⟩ := Ordinal.lt_iff_exists_cnfCoeff_lt.mp h
  rw [Ordinal.cnfCoeff_nadd, Finsupp.add_apply] at hlt
  have haux : ∀ {a b : Ordinal.{u}}, 0 < Ordinal.cnfCoeff a e₀ →
      Ordinal.cnfCoeff ξ e₀ < Ordinal.cnfCoeff a e₀ + Ordinal.cnfCoeff b e₀ →
      (∀ e > e₀, Ordinal.cnfCoeff ξ e = Ordinal.cnfCoeff a e + Ordinal.cnfCoeff b e) →
      ∃ a' < a, ξ ≤ Ordinal.nadd a' b := by
    intro a b hpos hl he
    let S : Finset Ordinal.{u} := (Ordinal.cnfCoeff a).support ∪ (Ordinal.cnfCoeff ξ).support
    let fn (x : Ordinal.{u}) : ℕ :=
      if e₀ < x then Ordinal.cnfCoeff a x
      else if x = e₀ then Ordinal.cnfCoeff a e₀ - 1
      else Ordinal.cnfCoeff ξ x
    let g : Ordinal.{u} →₀ ℕ := ∑ x ∈ S, Finsupp.single x (fn x)
    have hg_apply (x : Ordinal.{u}) : g x = fn x := by
      change (∑ y ∈ S, Finsupp.single y (fn y)) x = fn x
      rw [Finset.sum_apply']
      have hite : (∑ y ∈ S, (Finsupp.single y (fn y) : Ordinal.{u} →₀ ℕ) x) =
          ∑ y ∈ S, (if y = x then fn y else 0) :=
        Finset.sum_congr rfl fun y _ ↦ by
          by_cases hyx : y = x
          · subst hyx; simp
          · simp [hyx]
      rw [hite, Finset.sum_ite_eq']
      split_ifs with hxS
      · rfl
      · simp only [S, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hxS
        dsimp only [fn]
        split_ifs with h1 h2
        · exact hxS.1.symm
        · subst h2; omega
        · exact hxS.2.symm
    let a' : Ordinal.{u} := Ordinal.cnfEval g
    have ha'_lt : a' < a := by
      rw [Ordinal.lt_iff_exists_cnfCoeff_lt]
      refine ⟨e₀, ?_, fun e he_gt ↦ ?_⟩
      · rw [Ordinal.cnfCoeff_cnfEval, hg_apply]; dsimp only [fn]
        rw [ite_eq_right (lt_irrefl e₀), ite_eq_left rfl]; omega
      · rw [Ordinal.cnfCoeff_cnfEval, hg_apply]; dsimp only [fn]
        exact ite_eq_left he_gt
    refine ⟨a', ha'_lt, not_lt.mp fun hgt ↦ ?_⟩
    obtain ⟨e₁, hl₁, _⟩ := Ordinal.lt_iff_exists_cnfCoeff_lt.mp hgt
    rw [Ordinal.cnfCoeff_nadd, Ordinal.cnfCoeff_cnfEval, Finsupp.add_apply, hg_apply] at hl₁
    dsimp only [fn] at hl₁
    rcases lt_trichotomy e₀ e₁ with hgt₁ | rfl | hlt₁
    · rw [ite_eq_left hgt₁, ← he e₁ hgt₁] at hl₁; exact lt_irrefl _ hl₁
    · rw [ite_eq_right (lt_irrefl e₀), ite_eq_left rfl] at hl₁; omega
    · rw [ite_eq_right hlt₁.not_gt, ite_eq_right hlt₁.ne] at hl₁; omega
  by_cases ha : 0 < Ordinal.cnfCoeff α e₀
  · exact Or.inl (haux ha hlt fun e he ↦ by
      simpa [Ordinal.cnfCoeff_nadd] using heq e he)
  · have hb : 0 < Ordinal.cnfCoeff β e₀ := by omega
    obtain ⟨β', hβ', hle⟩ := haux (a := β) (b := α) hb (by omega) fun e he ↦ by
      have := heq e he; simp only [Ordinal.cnfCoeff_nadd, Finsupp.add_apply] at this; omega
    exact Or.inr ⟨β', hβ', Ordinal.nadd_comm β' α ▸ hle⟩

end HessenbergHelpers

section DeJonghParikhAttainment

private lemma exists_isLinearExtension_ge_of_lowerSet_family {X I : Type u}
    [PartialOrder X] [WellQuasiOrderedLE X] [LinearOrder I] [WellFoundedLT I]
    (E : I → LowerSet X)
    (L : ∀ i : I, LinearOrder {x : X // x ∈ E i ∧ ∀ j < i, x ∉ E j})
    (hL : ∀ i : I, IsLinearExtension {x : X // x ∈ E i ∧ ∀ j < i, x ∉ E j} (L i)) :
    ∃ (LX : LinearOrder X) (hLX : IsLinearExtension X LX),
      ∀ i : I, (hL i).typeLT ≤ hLX.typeLT := by
  let slice (i : I) : Type u := {x : X // x ∈ E i ∧ ∀ j < i, x ∉ E j}
  let Wslice (i : I) : Type u := WithLinear (slice i) (L i)
  let U : Set X := ⋃ i : I, (E i : Set X)
  have hU_lower : IsLowerSet U := isLowerSet_iUnion fun i ↦ (E i).lower
  let idx (u : U) : I :=
    WellFounded.min (wellFounded_lt (α := I)) {i : I | u.1 ∈ E i} (mem_iUnion.mp u.2)
  have hidx_mem (u : U) : u.1 ∈ E (idx u) :=
    WellFounded.min_mem (wellFounded_lt (α := I)) {i : I | u.1 ∈ E i} (mem_iUnion.mp u.2)
  have hidx_min (u : U) : ∀ j < idx u, u.1 ∉ E j := fun j hj hmem ↦
    (wellFounded_lt (α := I)).not_lt_min {i : I | u.1 ∈ E i} hmem hj
  have hidx_eq {i : I} (x : slice i) : idx ⟨x.1, mem_iUnion.mpr ⟨i, x.2.1⟩⟩ = i := by
    let u : U := ⟨x.1, mem_iUnion.mpr ⟨i, x.2.1⟩⟩
    rcases lt_trichotomy (idx u) i with hlt | heq | hgt
    · exact False.elim (x.2.2 (idx u) hlt (hidx_mem u))
    · exact heq
    · exact False.elim (hidx_min u i hgt x.2.1)
  let toSig (u : U) : Lex (Σ i : I, Wslice i) :=
    toLex ⟨idx u, (⟨u.1, hidx_mem u, hidx_min u⟩ : slice (idx u))⟩
  let fromSig (w : Lex (Σ i : I, Wslice i)) : U :=
    ⟨((ofLex w).2 : slice (ofLex w).1).1,
      mem_iUnion.mpr ⟨(ofLex w).1, ((ofLex w).2 : slice (ofLex w).1).2.1⟩⟩
  have hmk_eq : ∀ {i : I} (x : slice i) {j : I} {hm : x.1 ∈ E j} {hmin : ∀ k < j, x.1 ∉ E k},
      j = i → (toLex ⟨j, (⟨x.1, hm, hmin⟩ : slice j)⟩ : Lex (Σ k : I, Wslice k)) =
        toLex ⟨i, (x : Wslice i)⟩ := by
    rintro i ⟨_, _, _⟩ _ _ _ rfl; rfl
  let e : U ≃ Lex (Σ i : I, Wslice i) :=
    { toFun := toSig
      invFun := fromSig
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun w ↦ by
        rcases h : ofLex w with ⟨i, x⟩
        have hw : w = toLex ⟨i, x⟩ := by rw [← h]; rfl
        subst hw
        let u₀ : U := fromSig (toLex ⟨i, x⟩)
        exact @hmk_eq i (x : slice i) (idx u₀) (hidx_mem u₀) (hidx_min u₀)
          (hidx_eq (x : slice i)) }
  let LU : LinearOrder U := comapLinearOrder e inferInstance
  have hLU_aux : ∀ {i₁ i₂ : I} (x₁ : slice i₁) (x₂ : slice i₂),
      i₁ ≤ i₂ → x₁.1 ≤ x₂.1 →
        (toLex ⟨i₁, (x₁ : Wslice i₁)⟩ : Lex (Σ k : I, Wslice k)) ≤
          toLex ⟨i₂, (x₂ : Wslice i₂)⟩ := by
    intro i₁ i₂ x₁ x₂ hle_i hle_x
    rcases hle_i.lt_or_eq with hlt | rfl
    · exact Sigma.Lex.le_def.mpr (Or.inl hlt)
    · exact Sigma.Lex.le_def.mpr (Or.inr ⟨rfl, hL i₁ hle_x⟩)
  have hLU : IsLinearExtension U LU := fun u₁ u₂ hle ↦ by
    have hu₁_mem : u₁.1 ∈ E (idx u₂) := (E (idx u₂)).lower hle (hidx_mem u₂)
    have hle_idx : idx u₁ ≤ idx u₂ := not_lt.mp fun hlt ↦ hidx_min u₁ (idx u₂) hlt hu₁_mem
    exact hLU_aux _ _ hle_idx hle
  obtain ⟨L₂, hL₂⟩ := exists_isLinearExtension {x : X // x ∉ U}
  obtain ⟨LX, hLX, htp⟩ :=
    exists_isLinearExtension_typeLT_eq_add_of_isLowerSet hU_lower LU hLU L₂ hL₂
  refine ⟨LX, hLX, fun i ↦ ?_⟩
  have hle_U : (hL i).typeLT ≤ hLU.typeLT := by
    have := (hL i).isWellOrder; have := hLU.isWellOrder
    let emb : (L i).lt ↪r LU.lt :=
      { toFun := fun x ↦ e.symm (toLex ⟨i, (x : Wslice i)⟩)
        inj' := fun x y hxy ↦ eq_of_heq (Sigma.ext_iff.mp (congrArg ofLex (e.symm.injective hxy))).2
        map_rel_iff' := fun {x y} ↦ by
          change e (e.symm (toLex ⟨i, (x : Wslice i)⟩)) <
            e (e.symm (toLex ⟨i, (y : Wslice i)⟩)) ↔ @LT.lt (slice i) (L i).toLT x y
          rw [e.apply_symm_apply, e.apply_symm_apply, Sigma.Lex.lt_def]
          exact ⟨fun h ↦ h.elim (fun hlt ↦ False.elim (lt_irrefl i hlt))
            fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ Or.inr ⟨rfl, hlt⟩⟩ }
    exact Ordinal.type_le_iff'.mpr ⟨emb⟩
  exact hle_U.trans (htp ▸ le_self_add)

/-- **Radó–Milner Chain Extraction Theorem**: every well-quasi-ordered partially ordered set `T` of
regular infinite cardinality `κ = #T` contains a chain `C : Set T` of cardinality `#C = κ`. -/
theorem exists_isChain_card_eq_of_isRegular {T : Type u} [PartialOrder T] [WellQuasiOrderedLE T]
    {κ : Cardinal.{u}} (hreg : κ.IsRegular) (hcard : #T = κ) :
    ∃ C : Set T, IsChain (· ≤ ·) C ∧ #C = κ := by
  by_contra! hno
  have hchain_lt : ∀ C : Set T, IsChain (· ≤ ·) C → #C < κ := fun C hC ↦
    lt_of_le_of_ne ((Cardinal.mk_set_le C).trans_eq hcard) (hno C hC)
  have hstep : ∀ S : Set T, #S = κ → ∃ a ∈ S, #{b ∈ S | ¬ a ≤ b ∧ ¬ b ≤ a} = κ := by
    intro S hS
    by_contra! hsmall
    have hincomp_lt : ∀ a ∈ S, #{b ∈ S | ¬ a ≤ b ∧ ¬ b ≤ a} < κ := fun a ha ↦ by
      have hsub : ({b ∈ S | ¬ a ≤ b ∧ ¬ b ≤ a} : Set T) ⊆ S := fun _ hb ↦ hb.1
      exact lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset hsub).trans_eq hS) (hsmall a ha)
    have hS_ne : S.Nonempty := by
      by_contra hEmp
      have h0 : #S = 0 := Cardinal.mk_eq_zero_iff.mpr ⟨fun x ↦ hEmp ⟨x.1, x.2⟩⟩
      exact (Cardinal.aleph0_pos.trans_le hreg.aleph0_le).ne' (hS.symm.trans h0)
    obtain ⟨x₀, hx₀⟩ := hS_ne
    let P : Set (Set T) := {C : Set T | C ⊆ S ∧ IsChain (· ≤ ·) C}
    have hchainP : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ z ∈ c, z ⊆ ub := by
      intro c hcP hc _
      refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hcP hs).1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
      intro x ⟨s₁, hs₁, hx₁⟩ y ⟨s₂, hs₂, hy₂⟩ hne
      exact (hc.total hs₁ hs₂).elim (fun h ↦ (hcP hs₂).2 (h hx₁) hy₂ hne)
        (fun h ↦ (hcP hs₁).2 hx₁ (h hy₂) hne)
    obtain ⟨C, -, hmax⟩ := zorn_subset_nonempty P hchainP {x₀}
      ⟨singleton_subset_iff.mpr hx₀, subsingleton_singleton.isChain⟩
    let piece (a : C) : Set T := insert a.1 {b ∈ S | ¬ a.1 ≤ b ∧ ¬ b ≤ a.1}
    have hcov : S ⊆ ⋃ a : C, piece a := fun b hbS ↦ by
      by_cases hbC : b ∈ C
      · exact mem_iUnion.mpr ⟨⟨b, hbC⟩, mem_insert b _⟩
      · have hnot : ¬ ∀ a ∈ C, a ≤ b ∨ b ≤ a := fun hall ↦ by
          have hch : IsChain (· ≤ ·) (insert b C) := by
            rintro u (rfl | hu) v (rfl | hv) huv
            · exact False.elim (huv rfl)
            · exact (hall v hv).symm
            · exact hall u hu
            · exact hmax.prop.2 hu hv huv
          exact hbC ((hmax.eq_of_subset ⟨insert_subset hbS hmax.prop.1, hch⟩
            (subset_insert b C)) ▸ mem_insert b C)
        push Not at hnot
        obtain ⟨a, haC, hab, hba⟩ := hnot
        exact mem_iUnion.mpr ⟨⟨a, haC⟩, mem_insert_of_mem _ ⟨hbS, hab, hba⟩⟩
    have hunion_lt : #(⋃ a : C, piece a) < κ :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg (hchain_lt C hmax.prop.2)).mpr
        fun a ↦ Cardinal.mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hreg.aleph0_le
          (hincomp_lt a.1 (hmax.prop.1 a.2)) (Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le))
    exact ((Cardinal.mk_le_mk_of_subset hcov).trans_lt hunion_lt).ne hS
  let stepRec : ℕ → {S : Set T // #S = κ} :=
    Nat.rec ⟨univ, by simpa using hcard⟩ fun _ S ↦
      ⟨{b ∈ S.1 | ¬ (hstep S.1 S.2).choose ≤ b ∧ ¬ b ≤ (hstep S.1 S.2).choose},
        (hstep S.1 S.2).choose_spec.2⟩
  let seq (n : ℕ) : T := (hstep (stepRec n).1 (stepRec n).2).choose
  have hsub : ∀ m n, m ≤ n → (stepRec n).1 ⊆ (stepRec m).1 := fun m n hmn ↦ by
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (show (stepRec (k + 1)).1 ⊆ (stepRec k).1 from fun _ hb ↦ hb.1).trans ih
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le seq
  exact (hsub (m + 1) n hmn (hstep (stepRec n).1 (stepRec n).2).choose_spec.1).2.1 hle

private lemma eq_omega0_opow_of_isPrincipal_add {α : Ordinal.{u}} (hα0 : 0 < α)
    (hp : Ordinal.IsPrincipal (· + ·) α) : α = ω ^ Ordinal.log ω α := by
  have hne : α ≠ 0 := hα0.ne'
  have hle : ω ^ Ordinal.log ω α ≤ α := Ordinal.opow_log_le_self ω hne
  rcases hle.eq_or_lt with heq | hlt
  · exact heq.symm
  · have h1 : ω ^ Ordinal.log ω α + (α - ω ^ Ordinal.log ω α) < α :=
      hp hlt (Ordinal.sub_omega0_opow_log_lt hne)
    rw [Ordinal.add_sub_cancel_of_le hle] at h1
    exact False.elim h1.false

private lemma maximalOrderType_le_iSup_compl_Ici (X : Type u) [PartialOrder X]
    [WellQuasiOrderedLE X] :
    maximalOrderType X ≤ ⨆ x : X, (maximalOrderType {y : X // ¬ x ≤ y} + 1) := by
  refine maximalOrderType_le_iff.mpr fun L hL ↦ ?_
  let W := WithLinear X L
  have : WellFoundedLT W := hL.wellFoundedLT
  by_contra! hgt
  let x₀ : W := Ordinal.enum (α := W) (· < ·) ⟨_, hgt⟩
  have hx₀_tp : Ordinal.typein (α := W) (· < ·) x₀ =
      ⨆ x : X, (maximalOrderType {y : X // ¬ x ≤ y} + 1) :=
    Ordinal.typein_enum (α := W) (· < ·) hgt
  let x₀X : X := x₀
  let Sx : Set X := {y : X | ¬ x₀X ≤ y}
  have hLSx : IsLinearExtension Sx (restrictLinearExtension L Sx) :=
    isLinearExtension_restrict hL Sx
  have := hLSx.isWellOrder
  let emb : @RelEmbedding (Iio x₀) Sx (· < ·) (restrictLinearExtension L Sx).lt :=
    { toFun := fun y ↦ ⟨y.1, fun (hle : x₀X ≤ y.1) ↦ (@not_le_of_gt W _ y.1 x₀ y.2) (hL hle)⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      map_rel_iff' := Iff.rfl }
  have hle_tp : Ordinal.typein (α := W) (· < ·) x₀ ≤ maximalOrderType {y : X // ¬ x₀X ≤ y} := by
    rw [← Ordinal.type_Iio_lt x₀]
    exact (Ordinal.type_le_iff'.mpr ⟨emb⟩).trans hLSx.typeLT_le_maximalOrderType
  have hlt_sup : maximalOrderType {y : X // ¬ x₀X ≤ y} <
      ⨆ x : X, (maximalOrderType {y : X // ¬ x ≤ y} + 1) :=
    (lt_add_one _).trans_le
      (Ordinal.le_iSup (fun x : X ↦ maximalOrderType {y : X // ¬ x ≤ y} + 1) x₀X)
  exact (hle_tp.trans_lt hlt_sup).ne hx₀_tp

private lemma exists_minimal_lowerSet_opow {Z : Type u} [PartialOrder Z] [WellQuasiOrderedLE Z]
    {d : Ordinal.{u}} (hd : ω ^ d ≤ maximalOrderType Z) :
    ∃ B : LowerSet Z, maximalOrderType B = ω ^ d := by
  have hwf : WellFoundedLT (LowerSet Z) :=
    wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet.mp ‹_›
  let M : Set (LowerSet Z) := {B : LowerSet Z | ω ^ d ≤ maximalOrderType B}
  have htop : (⊤ : LowerSet Z) ∈ M := by
    let topIso : (⊤ : LowerSet Z) ≃o Z :=
      ⟨⟨Subtype.val, fun z ↦ ⟨z, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact hd.trans_eq (maximalOrderType_congr topIso).symm
  let B : LowerSet Z := hwf.min M ⟨⊤, htop⟩
  have hB_ge : ω ^ d ≤ maximalOrderType B := hwf.min_mem M ⟨⊤, htop⟩
  refine ⟨B, le_antisymm ?_ hB_ge⟩
  refine (maximalOrderType_le_iSup_compl_Ici B).trans (Ordinal.iSup_le fun b ↦ ?_)
  let Bb : LowerSet Z :=
    ⟨{z ∈ B | ¬ b.1 ≤ z},
      fun _ y hxy ⟨hyB, hnot⟩ ↦ ⟨B.lower hxy hyB, fun hle ↦ hnot (hle.trans hxy)⟩⟩
  have hBb_lt : Bb < B := lt_of_le_of_ne (fun _ hz ↦ hz.1) fun hEq ↦ by
    have hbB : b.1 ∈ Bb := SetLike.ext_iff.mp hEq b.1 |>.mpr b.2
    exact hbB.2 le_rfl
  have hnotM : Bb ∉ M := fun hmem ↦ hwf.not_lt_min M hmem hBb_lt
  let isoBb : {y : B // ¬ b ≤ y} ≃o Bb :=
    { toFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact Order.add_one_le_of_lt ((maximalOrderType_congr isoBb).trans_lt (not_le.mp hnotM))

/-- **De Jongh–Parikh Attainment Theorem** (1977): for every well-quasi-ordered partially ordered
set `X`, there exists a linear extension `L : LinearOrder X` whose order type equals
`maximalOrderType X`. -/
theorem exists_isLinearExtension_typeLT_eq_maximalOrderType (X : Type u) [PartialOrder X]
    [WellQuasiOrderedLE X] :
    ∃ (L : LinearOrder X) (hL : IsLinearExtension X L), hL.typeLT = maximalOrderType X := by
  suffices ∀ (α : Ordinal.{u}) (Y : Type u) [PartialOrder Y] [WellQuasiOrderedLE Y],
      maximalOrderType Y = α →
        ∃ (L : LinearOrder Y) (hL : IsLinearExtension Y L), hL.typeLT = α from
    this (maximalOrderType X) X rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih_ord =>
    intro Y _ _ hYα
    have : WellFoundedLT (LowerSet Y) :=
      wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet.mp ‹_›
    suffices ∀ A : LowerSet Y,
        ∃ (L : LinearOrder A) (hL : IsLinearExtension A L), hL.typeLT = maximalOrderType A by
      let topIso : (⊤ : LowerSet Y) ≃o Y :=
        ⟨⟨Subtype.val, fun y ↦ ⟨y, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      obtain ⟨LA, hLA, htpA⟩ := this ⊤
      have hLY : IsLinearExtension Y (comapLinearOrder topIso.symm.toEquiv LA) :=
        fun _ _ hxy ↦ hLA hxy
      exact ⟨_, hLY, (comapLinearOrder_typeLT topIso.symm.toEquiv hLA hLY).trans
        (htpA.trans ((maximalOrderType_congr topIso).trans hYα))⟩
    intro A₀
    induction A₀ using WellFoundedLT.induction with
    | ind A ih_low =>
      have hA_le_α : maximalOrderType A ≤ α :=
        hYα ▸ maximalOrderType_le_of_orderEmbedding (OrderEmbedding.subtype _)
      rcases hA_le_α.lt_or_eq with hlt_α | hEq_α
      · exact ih_ord _ hlt_α A rfl
      · have hproper_lt : ∀ (S : Set A), IsLowerSet S → (∃ a : A, a ∉ S) →
            maximalOrderType S < α ∧
              ∃ (LS : LinearOrder S) (hLS : IsLinearExtension S LS),
                hLS.typeLT = maximalOrderType S := by
          intro S hS ⟨a₀, ha₀⟩
          let B : LowerSet Y :=
            ⟨{y ∈ A | ∃ hy : y ∈ A, (⟨y, hy⟩ : A) ∈ S}, fun x y hxy ⟨hxA, _, hxS⟩ ↦
              have hyA : y ∈ A := A.lower hxy hxA; ⟨hyA, hyA, hS hxy hxS⟩⟩
          have hBA : B < A := lt_of_le_of_ne (fun _ hy ↦ hy.1) fun hEq ↦ by
            have haB : a₀.1 ∈ B := by rw [hEq]; exact a₀.2
            obtain ⟨_, _, haS⟩ := haB; exact ha₀ haS
          let isoBS : B ≃o S :=
            { toFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, let ⟨_, _, h⟩ := y.2; h⟩
              invFun := fun x ↦ ⟨x.1.1, x.1.2, x.1.2, x.2⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
              map_rel_iff' := Iff.rfl }
          obtain ⟨LB, hLB, htpB⟩ := ih_low B hBA
          have hLS : IsLinearExtension S (comapLinearOrder isoBS.symm.toEquiv LB) :=
            fun _ _ hxy ↦ hLB hxy
          have htpS : hLS.typeLT = maximalOrderType S :=
            (comapLinearOrder_typeLT isoBS.symm.toEquiv hLB hLS).trans
              (htpB.trans (maximalOrderType_congr isoBS))
          obtain ⟨L₂, hL₂⟩ := exists_isLinearExtension {x : A // x ∉ S}
          obtain ⟨LA, hLA, htp_sum⟩ :=
            exists_isLinearExtension_typeLT_eq_add_of_isLowerSet hS _ hLS L₂ hL₂
          have hpos_L₂ : 1 ≤ hL₂.typeLT := by
            have hwo₂ := hL₂.isWellOrder
            rw [Order.one_le_iff_pos, pos_iff_ne_zero]
            exact (@Ordinal.type_ne_zero_iff_nonempty _ L₂.lt hwo₂).mpr ⟨⟨a₀, ha₀⟩⟩
          have hadd1 : maximalOrderType S + 1 ≤ α := by
            calc maximalOrderType S + 1 = hLS.typeLT + 1 := by rw [htpS]
              _ ≤ hLS.typeLT + hL₂.typeLT := by gcongr
              _ = hLA.typeLT := htp_sum.symm
              _ ≤ maximalOrderType A := hLA.typeLT_le_maximalOrderType
              _ = α := hEq_α
          exact ⟨(lt_add_one _).trans_le hadd1, _, hLS, htpS⟩
        have hatt : ∃ (L : LinearOrder A) (hL : IsLinearExtension A L), hL.typeLT = α := by
          refine Ordinal.limitRecOn (motive := fun γ ↦ maximalOrderType A = γ →
            (∀ y < γ, ∀ (Z : Type u) [PartialOrder Z] [WellQuasiOrderedLE Z],
              maximalOrderType Z = y →
                ∃ (L : LinearOrder Z) (hL : IsLinearExtension Z L), hL.typeLT = y) →
            (∀ (S : Set A), IsLowerSet S → (∃ a : A, a ∉ S) →
              maximalOrderType S < γ ∧
                ∃ (LS : LinearOrder S) (hLS : IsLinearExtension S LS),
                  hLS.typeLT = maximalOrderType S) →
            ∃ (L : LinearOrder A) (hL : IsLinearExtension A L), hL.typeLT = γ)
            α ?_ ?_ ?_ hEq_α ih_ord hproper_lt
          · intro hA0 _ _
            obtain ⟨L, hL⟩ := exists_isLinearExtension A
            exact ⟨L, hL, le_antisymm (hA0 ▸ hL.typeLT_le_maximalOrderType) zero_le⟩
          · intro β _ hAsucc _ _
            obtain ⟨LA, hLA, hlt_LA⟩ := lt_maximalOrderType_iff.mp (hAsucc.symm ▸ lt_add_one β)
            exact ⟨LA, hLA, le_antisymm (hAsucc ▸ hLA.typeLT_le_maximalOrderType)
              (Order.add_one_le_of_lt hlt_LA)⟩
          · clear hEq_α ih_ord hproper_lt hA_le_α
            intro α hlim _ hEq_α ih_ord hproper_lt
            have hα0 : α ≠ 0 := hlim.ne_bot
            by_cases hprin : Ordinal.IsPrincipal (· + ·) α
            · -- Indecomposable limit ordinal `α = ω ^ e`
              let e := Ordinal.log ω α
              have hα_opow : α = ω ^ e :=
                eq_omega0_opow_of_isPrincipal_add (pos_iff_ne_zero.mpr hα0) hprin
              have hres_lt : ∀ a : A, maximalOrderType {b : A // ¬ a ≤ b} < α := fun a ↦
                (hproper_lt {b : A | ¬ a ≤ b} (fun _ _ hxy hy hle ↦ hy (hle.trans hxy))
                  ⟨a, not_not.mpr le_rfl⟩).1
              have hres_eq : α = ⨆ a : A, (maximalOrderType {b : A // ¬ a ≤ b} + 1) :=
                le_antisymm (hEq_α ▸ maximalOrderType_le_iSup_compl_Ici A)
                  (Ordinal.iSup_le fun a ↦ Order.add_one_le_of_lt (hres_lt a))
              let κ : Cardinal.{u} := α.cof
              have hreg : κ.IsRegular := Cardinal.isRegular_cof hlim
              let θ : Ordinal.{u} := κ.ord
              obtain ⟨s_cof, hs_cof, htp_cof⟩ := Ordinal.exists_ord_cof_eq α.ToType
              have htp_cof' : typeLT s_cof = θ := by rwa [Ordinal.cof_toType] at htp_cof
              let f_cof (i : θ.ToType) : s_cof :=
                Ordinal.enum (α := s_cof) (· < ·)
                  ⟨(Ordinal.ToType.toOrd i).1, htp_cof'.symm ▸ (Ordinal.ToType.toOrd i).2⟩
              let δ (i : θ.ToType) : Ordinal.{u} := (Ordinal.ToType.toOrd (f_cof i).1).1
              have hδ_lt (i : θ.ToType) : δ i < α := (Ordinal.ToType.toOrd (f_cof i).1).2
              have hδ_sup : ⨆ i : θ.ToType, δ i = α := by
                refine le_antisymm (Ordinal.iSup_le fun i ↦ (hδ_lt i).le) ?_
                by_contra! hlt
                have hlt1 : (⨆ i : θ.ToType, δ i) + 1 < α := hlim.add_one_lt hlt
                obtain ⟨y, hy_s, hxy⟩ := hs_cof (Ordinal.ToType.mk ⟨_, hlt1⟩)
                let ord_y : Ordinal.{u} := Ordinal.typein (α := s_cof) (· < ·) ⟨y, hy_s⟩
                have hord_y : ord_y < θ :=
                  htp_cof' ▸ Ordinal.typein_lt_type (· < ·) (⟨y, hy_s⟩ : s_cof)
                let i₀ : θ.ToType := Ordinal.ToType.mk ⟨ord_y, hord_y⟩
                have hy_eq : (f_cof i₀).1 = y := by
                  have hmk : (Ordinal.ToType.toOrd i₀).1 = ord_y :=
                    congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨ord_y, hord_y⟩)
                  have harg : (⟨(Ordinal.ToType.toOrd i₀).1,
                      htp_cof'.symm ▸ (Ordinal.ToType.toOrd i₀).2⟩ : Iio (typeLT s_cof)) =
                      ⟨ord_y, Ordinal.typein_lt_type (· < ·) (⟨y, hy_s⟩ : s_cof)⟩ :=
                    Subtype.ext hmk
                  have henum : f_cof i₀ = ⟨y, hy_s⟩ := by
                    dsimp only [f_cof]; rw [harg, Ordinal.enum_typein]
                  exact congrArg Subtype.val henum
                have hle_δ : (⨆ i : θ.ToType, δ i) + 1 ≤ δ i₀ := by
                  let z1 : Iio α := ⟨(⨆ i : θ.ToType, δ i) + 1, hlt1⟩
                  have h : (Ordinal.ToType.toOrd (Ordinal.ToType.mk z1)).1 ≤
                      (Ordinal.ToType.toOrd y).1 := Ordinal.ToType.mk.symm.monotone hxy
                  have hlhs : (Ordinal.ToType.toOrd (Ordinal.ToType.mk z1)).1 = z1.1 :=
                    congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply z1)
                  rw [hlhs] at h; simpa [z1, δ, hy_eq] using h
                exact (hle_δ.trans (Ordinal.le_iSup δ i₀)).not_gt (lt_add_one _)
              have hcard_lt_κ (i : θ.ToType) : #{j : θ.ToType // j < i} < κ := by
                have htp_i : Ordinal.typein (· < · : θ.ToType → θ.ToType → Prop) i < θ :=
                  Ordinal.typein_lt_self i
                have hcard_iio : #{j : θ.ToType // j < i} =
                    (Ordinal.typein (· < · : θ.ToType → θ.ToType → Prop) i).card := by
                  rw [← Ordinal.type_Iio_lt i, Ordinal.card_type]; rfl
                rwa [hcard_iio, ← Cardinal.lt_ord]
              have hex_x : ∀ target < α, ∃ a : A, target ≤ maximalOrderType {b : A // ¬ a ≤ b} :=
                fun target htarget ↦ by
                  rw [hres_eq, Ordinal.lt_iSup_iff] at htarget
                  obtain ⟨a, ha⟩ := htarget; exact ⟨a, Order.le_of_lt_add_one ha⟩
              have hsup_lt (i : θ.ToType) (rec : ∀ j < i, A) :
                  (⨆ j : {j : θ.ToType // j < i},
                    (maximalOrderType {b : A // ¬ rec j.1 j.2 ≤ b} + 1)) < α :=
                Ordinal.iSup_lt_of_lt_cof (hcard_lt_κ i) fun j ↦
                  hlim.add_one_lt (hres_lt (rec j.1 j.2))
              let x_step : ∀ (i : θ.ToType), (∀ j < i, A) → A := fun i rec ↦
                (hex_x _ (max_lt (hδ_lt i) (hsup_lt i rec))).choose
              let x_seq : θ.ToType → A := WellFounded.fix (wellFounded_lt (α := θ.ToType)) x_step
              have hx_fix (i : θ.ToType) : x_seq i = x_step i (fun j _ ↦ x_seq j) :=
                WellFounded.fix_eq (wellFounded_lt (α := θ.ToType)) x_step i
              have hx_spec (i : θ.ToType) :
                  max (δ i)
                    (⨆ j : {j : θ.ToType // j < i},
                      (maximalOrderType {b : A // ¬ x_seq j.1 ≤ b} + 1)) ≤
                    maximalOrderType {b : A // ¬ x_seq i ≤ b} := by
                have h := hx_fix i
                have hlt_i := max_lt (hδ_lt i) (hsup_lt i fun j _ ↦ x_seq j)
                exact h.symm ▸ (hex_x _ hlt_i).choose_spec
              have hx_δ (i : θ.ToType) : δ i ≤ maximalOrderType {b : A // ¬ x_seq i ≤ b} :=
                (le_max_left _ _).trans (hx_spec i)
              have hx_strict : StrictMono (fun i : θ.ToType ↦
                  maximalOrderType {b : A // ¬ x_seq i ≤ b}) := fun i₁ i₂ hlt ↦
                (lt_add_one _).trans_le <|
                  (Ordinal.le_iSup (fun j : {j : θ.ToType // j < i₂} ↦
                    maximalOrderType {b : A // ¬ x_seq j.1 ≤ b} + 1) ⟨i₁, hlt⟩).trans
                    ((le_max_right _ _).trans (hx_spec i₂))
              have hx_inj : Injective x_seq := fun _ _ heq ↦ hx_strict.injective (by rw [heq])
              let T : Set A := range x_seq
              have hcardT : #T = κ := by
                change #(range x_seq) = κ
                rw [Cardinal.mk_range_eq x_seq hx_inj, Cardinal.mk_toType, Cardinal.card_ord]
              obtain ⟨C, hC_chain, hcardC⟩ := exists_isChain_card_eq_of_isRegular hreg hcardT
              obtain ⟨LC, hLC⟩ := exists_isLinearExtension C
              have hLC_iff : ∀ u v : C, @LE.le C LC.toLE u v ↔ u ≤ v := fun u v ↦
                ⟨fun hle ↦ by
                  by_cases huv : u = v
                  · exact huv.le
                  · exact (hC_chain u.2 v.2 (Subtype.coe_ne_coe.mpr huv)).elim id fun hvu ↦
                      (@le_antisymm C LC.toPartialOrder u v hle (hLC hvu)).le,
                  fun hle ↦ hLC hle⟩
              have hwoC : IsWellOrder C LC.lt := hLC.isWellOrder
              have hθ_le_C : θ ≤ hLC.typeLT :=
                Cardinal.ord_le.mpr (((@Ordinal.card_type C LC.lt hwoC).trans hcardC).symm.le)
              let y (η : θ.ToType) : C :=
                @Ordinal.enum C LC.lt hwoC
                  ⟨(Ordinal.ToType.toOrd η).1, (Ordinal.ToType.toOrd η).2.trans_le hθ_le_C⟩
              have hy_mono : ∀ ⦃η₁ η₂ : θ.ToType⦄, η₁ ≤ η₂ → (y η₁).1.1 ≤ (y η₂).1.1 := by
                intro η₁ η₂ hle
                change y η₁ ≤ y η₂; rw [← hLC_iff]
                rcases hle.eq_or_lt with rfl | hlt
                · exact @le_refl C LC.toPreorder _
                · have hlt_ord : (Ordinal.ToType.toOrd η₁).1 < (Ordinal.ToType.toOrd η₂).1 :=
                    Ordinal.ToType.mk.symm.strictMono hlt
                  exact @le_of_lt C LC.toPreorder _ _
                    ((@Ordinal.enum_lt_enum C LC.lt hwoC _ _).mpr hlt_ord)
              have hy_inj : Injective (fun η : θ.ToType ↦ (y η).1.1) := fun η₁ η₂ heq ↦ by
                have hy_eq : y η₁ = y η₂ := Subtype.ext (Subtype.ext heq)
                have hord := congrArg Subtype.val ((@Ordinal.enum C LC.lt hwoC).injective hy_eq)
                exact Ordinal.ToType.mk.symm.injective (Subtype.ext hord)
              let g (η : θ.ToType) : θ.ToType := (y η).1.2.choose
              have hg_eq (η : θ.ToType) : x_seq (g η) = (y η).1.1 := (y η).1.2.choose_spec
              have hg_inj : Injective g := fun η₁ η₂ h ↦
                hy_inj (by dsimp only; rw [← hg_eq η₁, ← hg_eq η₂, h])
              have hy_sup : ⨆ η : θ.ToType,
                  (maximalOrderType {b : A // ¬ (y η).1.1 ≤ b} + 1) = α := by
                refine le_antisymm (Ordinal.iSup_le fun η ↦
                  Order.add_one_le_of_lt (hres_lt (y η).1.1)) ?_
                rw [← hδ_sup, Ordinal.iSup_le_iff]
                intro i₀
                have hex_η : ∃ η : θ.ToType, i₀ ≤ g η := by
                  by_contra! hall
                  have hsub_g : range g ⊆ {j : θ.ToType | j < i₀} := by
                    rintro _ ⟨η, rfl⟩; exact hall η
                  have hle_card : #(range g) ≤ #{j : θ.ToType // j < i₀} :=
                    Cardinal.mk_le_mk_of_subset hsub_g
                  rw [Cardinal.mk_range_eq g hg_inj, Cardinal.mk_toType,
                    Cardinal.card_ord] at hle_card
                  exact (hle_card.trans_lt (hcard_lt_κ i₀)).false
                obtain ⟨η, hi₀η⟩ := hex_η
                calc δ i₀ ≤ maximalOrderType {b : A // ¬ x_seq i₀ ≤ b} := hx_δ i₀
                  _ ≤ maximalOrderType {b : A // ¬ x_seq (g η) ≤ b} := hx_strict.monotone hi₀η
                  _ = maximalOrderType {b : A // ¬ (y η).1.1 ≤ b} := by rw [hg_eq η]
                  _ ≤ maximalOrderType {b : A // ¬ (y η).1.1 ≤ b} + 1 := le_self_add
                  _ ≤ ⨆ η' : θ.ToType, (maximalOrderType {b : A // ¬ (y η').1.1 ≤ b} + 1) :=
                    Ordinal.le_iSup _ η
              have hθ_lim : Order.IsSuccLimit θ := by
                rw [← Ordinal.one_lt_cof_iff, hreg.cof_ord]
                exact Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
              have hex_η₁ : ∀ ξ < α, ∃ η : θ.ToType,
                  ξ < maximalOrderType {b : A // ¬ (y η).1.1 ≤ b} := fun ξ hξ ↦ by
                obtain ⟨η, hη⟩ := Ordinal.lt_iSup_iff.mp (hy_sup ▸ hlim.add_one_lt hξ)
                exact ⟨η, not_le.mp fun hle ↦ hη.not_ge (by gcongr)⟩
              have hb_lt_fn (γ : θ.ToType) (rec : ∀ β < γ, θ.ToType) :
                  (⨆ β : {β : θ.ToType // β < γ},
                    ((Ordinal.ToType.toOrd (rec β.1 β.2)).1 + 1)) < θ := by
                refine Ordinal.iSup_lt_of_lt_cof ?_ fun β ↦
                  hθ_lim.add_one_lt (Ordinal.ToType.toOrd (rec β.1 β.2)).2
                rw [hreg.cof_ord]; exact hcard_lt_κ γ
              let η₀_fn (γ : θ.ToType) (rec : ∀ β < γ, θ.ToType) : θ.ToType :=
                Ordinal.ToType.mk ⟨_, hb_lt_fn γ rec⟩
              have hrec_le_η₀ (γ : θ.ToType) (rec : ∀ β < γ, θ.ToType)
                  (β : {β : θ.ToType // β < γ}) : rec β.1 β.2 ≤ η₀_fn γ rec := by
                rw [← Ordinal.ToType.mk.symm.le_iff_le]
                change (Ordinal.ToType.toOrd (rec β.1 β.2)).1 ≤
                  (Ordinal.ToType.toOrd (η₀_fn γ rec)).1
                have h_eq : (Ordinal.ToType.toOrd (η₀_fn γ rec)).1 =
                    ⨆ β' : {β' : θ.ToType // β' < γ},
                      ((Ordinal.ToType.toOrd (rec β'.1 β'.2)).1 + 1) :=
                  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨_, hb_lt_fn γ rec⟩)
                rw [h_eq]
                exact le_self_add.trans (Ordinal.le_iSup
                  (fun β' : {β : θ.ToType // β < γ} ↦
                    (Ordinal.ToType.toOrd (rec β'.1 β'.2)).1 + 1) β)
              have hξ_lt_aux (γ : θ.ToType) (rec : ∀ β < γ, θ.ToType) :
                  Ordinal.nadd
                    (maximalOrderType (⋃ β : {β : θ.ToType // β < γ},
                      {w : A | ¬ (y (rec β.1 β.2)).1.1 ≤ w})) (δ γ) < α := by
                have hsub : (⋃ β : {β : θ.ToType // β < γ},
                    {w : A | ¬ (y (rec β.1 β.2)).1.1 ≤ w}) ⊆
                      {w : A | ¬ (y (η₀_fn γ rec)).1.1 ≤ w} := by
                  rintro w ⟨_, ⟨β, rfl⟩, hw⟩ hle
                  exact hw ((hy_mono (hrec_le_η₀ γ rec β)).trans hle)
                have hlt_opow : maximalOrderType (⋃ β : {β : θ.ToType // β < γ},
                    {w : A | ¬ (y (rec β.1 β.2)).1.1 ≤ w}) < ω ^ e :=
                  hα_opow ▸ (maximalOrderType_subset_le hsub).trans_lt
                    (hres_lt (y (η₀_fn γ rec)).1.1)
                exact hα_opow.symm ▸ Ordinal.nadd_lt_omega0_opow hlt_opow (hα_opow ▸ hδ_lt γ)
              let z_step : ∀ (γ : θ.ToType), (∀ β < γ, θ.ToType) → θ.ToType := fun γ rec ↦
                max (η₀_fn γ rec) (hex_η₁ _ (hξ_lt_aux γ rec)).choose
              let z_idx : θ.ToType → θ.ToType :=
                WellFounded.fix (wellFounded_lt (α := θ.ToType)) z_step
              have hz_fix (γ : θ.ToType) : z_idx γ = z_step γ (fun β _ ↦ z_idx β) :=
                WellFounded.fix_eq (wellFounded_lt (α := θ.ToType)) z_step γ
              have hz_mono : Monotone z_idx := fun γ₁ γ₂ hle ↦ by
                rcases hle.eq_or_lt with rfl | hlt
                · exact le_rfl
                · exact ((hrec_le_η₀ γ₂ (fun β _ ↦ z_idx β) ⟨γ₁, hlt⟩).trans
                    (le_max_left _ _)).trans_eq (hz_fix γ₂).symm
              let E (γ : θ.ToType) : LowerSet A :=
                ⟨{w : A | ¬ (y (z_idx γ)).1.1 ≤ w}, fun _ _ hxy hy hle ↦ hy (hle.trans hxy)⟩
              have hE_mono : Monotone E := fun _ _ hle _ hw hle' ↦
                hw ((hy_mono (hz_mono hle)).trans hle')
              have hslice_bound (γ : θ.ToType) :
                  δ γ < maximalOrderType {w : A // w ∈ E γ ∧ ∀ β < γ, w ∉ E β} ∧
                    maximalOrderType {w : A // w ∈ E γ ∧ ∀ β < γ, w ∉ E β} < α := by
                let S_γ : Set A := {w : A | w ∈ E γ ∧ ∀ β < γ, w ∉ E β}
                have hS_sub : S_γ ⊆ (E γ : Set A) := fun _ hw ↦ hw.1
                refine ⟨?_, (maximalOrderType_subset_le hS_sub).trans_lt (hres_lt _)⟩
                let E_prev : Set A := ⋃ β : {β : θ.ToType // β < γ}, (E β.1 : Set A)
                have hunion_eq : (E γ : Set A) = (E_prev ∪ S_γ : Set A) := by
                  ext w
                  simp only [E_prev, S_γ, mem_union, mem_iUnion, SetLike.mem_coe, mem_ofPred_eq]
                  refine ⟨fun hw ↦ ?_, ?_⟩
                  · by_cases hall : ∀ β < γ, w ∉ E β
                    · exact Or.inr ⟨hw, hall⟩
                    · push Not at hall; obtain ⟨β, hβ, hwβ⟩ := hall; exact Or.inl ⟨⟨β, hβ⟩, hwβ⟩
                  · rintro (⟨⟨β, hβ⟩, hwβ⟩ | ⟨hwγ, _⟩)
                    · exact hE_mono hβ.le hwβ
                    · exact hwγ
                have hξ_lt_E : Ordinal.nadd (maximalOrderType E_prev) (δ γ) <
                    maximalOrderType (E γ : Set A) := by
                  let η₁ := (hex_η₁ _ (hξ_lt_aux γ fun β _ ↦ z_idx β)).choose
                  have hη₁_spec : Ordinal.nadd (maximalOrderType E_prev) (δ γ) <
                      maximalOrderType {b : A // ¬ (y η₁).1.1 ≤ b} :=
                    (hex_η₁ _ (hξ_lt_aux γ fun β _ ↦ z_idx β)).choose_spec
                  have hη₁_le : η₁ ≤ z_idx γ := (le_max_right _ _).trans_eq (hz_fix γ).symm
                  have hsub_y : ({b : A | ¬ (y η₁).1.1 ≤ b} : Set A) ⊆ (E γ : Set A) :=
                    fun _ hw hle ↦ hw ((hy_mono hη₁_le).trans hle)
                  exact hη₁_spec.trans_le (maximalOrderType_subset_le hsub_y)
                have hle_nadd : maximalOrderType (E γ : Set A) ≤
                    Ordinal.nadd (maximalOrderType E_prev) (maximalOrderType S_γ) := by
                  rw [maximalOrderType_set_eq hunion_eq]
                  exact maximalOrderType_union_le_nadd E_prev S_γ
                exact (Ordinal.nadd_lt_nadd_iff_left _).mp (hξ_lt_E.trans_le hle_nadd)
              have hslice_att (γ : θ.ToType) :
                  ∃ (Lγ : LinearOrder {w : A // w ∈ E γ ∧ ∀ β < γ, w ∉ E β})
                    (hLγ : IsLinearExtension _ Lγ),
                    hLγ.typeLT = maximalOrderType {w : A // w ∈ E γ ∧ ∀ β < γ, w ∉ E β} :=
                ih_ord _ (hslice_bound γ).2 _ rfl
              choose Lγ hLγ htp_γ using hslice_att
              obtain ⟨LA, hLA, hge_γ⟩ :=
                exists_isLinearExtension_ge_of_lowerSet_family E Lγ hLγ
              refine ⟨LA, hLA, le_antisymm (hEq_α ▸ hLA.typeLT_le_maximalOrderType) ?_⟩
              rw [← hδ_sup, Ordinal.iSup_le_iff]
              exact fun γ ↦ (hslice_bound γ).1.le.trans (htp_γ γ ▸ hge_γ γ)
            · -- Decomposable limit ordinal `α = ω ^ d + δ`
              let d : Ordinal.{u} := Ordinal.log ω α
              let δ : Ordinal.{u} := α - ω ^ d
              have hd_le : ω ^ d ≤ α := Ordinal.opow_log_le_self ω hα0
              have hα_eq : ω ^ d + δ = α := Ordinal.add_sub_cancel_of_le hd_le
              have hd_lt : ω ^ d < α := lt_of_le_of_ne hd_le fun hEq ↦
                hprin (hEq ▸ Ordinal.isPrincipal_add_omega0_opow d)
              have hδ_lt : δ < α := Ordinal.sub_omega0_opow_log_lt hα0
              obtain ⟨B, hB_eq⟩ := exists_minimal_lowerSet_opow (Z := A) (hEq_α.symm ▸ hd_le)
              have hB_proper : ∃ a : A, a ∉ (B : Set A) := by
                by_contra! hall
                let isoBA : B ≃o A :=
                  { toFun := Subtype.val
                    invFun := fun a ↦ ⟨a, hall a⟩
                    left_inv := fun _ ↦ Subtype.ext rfl
                    right_inv := fun _ ↦ rfl
                    map_rel_iff' := Iff.rfl }
                exact hd_lt.ne (hB_eq.symm.trans ((maximalOrderType_congr isoBA).trans hEq_α))
              obtain ⟨_, LB, hLB, htpB⟩ := hproper_lt (B : Set A) B.lower hB_proper
              have hcompl_le : maximalOrderType {x : A // x ∉ B} ≤ δ := by
                refine maximalOrderType_le_iff.mpr fun L₂ hL₂ ↦ ?_
                obtain ⟨LA, hLA, htp_sum⟩ :=
                  exists_isLinearExtension_typeLT_eq_add_of_isLowerSet B.lower LB hLB L₂ hL₂
                have hsum_le : ω ^ d + hL₂.typeLT ≤ ω ^ d + δ := by
                  calc ω ^ d + hL₂.typeLT = maximalOrderType (B : Set A) + hL₂.typeLT := by
                        rw [← hB_eq]; rfl
                    _ = hLB.typeLT + hL₂.typeLT := by rw [htpB]
                    _ = hLA.typeLT := htp_sum.symm
                    _ ≤ maximalOrderType A := hLA.typeLT_le_maximalOrderType
                    _ = ω ^ d + δ := hEq_α.trans hα_eq.symm
                exact (add_le_add_iff_left (ω ^ d)).mp hsum_le
              have hcompl_lt_succ : maximalOrderType {x : A // x ∉ B} < ω ^ (d + 1) := by
                refine (hcompl_le.trans hδ_lt.le).trans_lt ?_
                rw [← Order.succ_eq_add_one]
                exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
              have hcompl_eq : maximalOrderType {x : A // x ∉ B} = δ := by
                refine le_antisymm hcompl_le ?_
                let isoAB : A ≃o ((B : Set A) ∪ {x : A | x ∉ B} : Set A) :=
                  { toFun := fun x ↦ ⟨x, em (x ∈ B)⟩
                    invFun := Subtype.val
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ Subtype.ext rfl
                    map_rel_iff' := Iff.rfl }
                have hle_nadd : ω ^ d + δ ≤
                    Ordinal.nadd (ω ^ d) (maximalOrderType {x : A // x ∉ B}) := by
                  rw [hα_eq, ← hEq_α, maximalOrderType_congr isoAB, ← hB_eq]
                  exact maximalOrderType_union_le_nadd (B : Set A) {x : A | x ∉ B}
                rw [Ordinal.nadd_omega0_opow_eq_add hcompl_lt_succ] at hle_nadd
                exact (add_le_add_iff_left (ω ^ d)).mp hle_nadd
              obtain ⟨L₂, hL₂, htp₂⟩ := ih_ord δ hδ_lt {x : A // x ∉ B} hcompl_eq
              obtain ⟨LA, hLA, htp_sum⟩ :=
                exists_isLinearExtension_typeLT_eq_add_of_isLowerSet B.lower LB hLB L₂ hL₂
              refine ⟨LA, hLA, ?_⟩
              calc hLA.typeLT = hLB.typeLT + hL₂.typeLT := htp_sum
                _ = maximalOrderType (B : Set A) + δ := by rw [htpB, htp₂]
                _ = ω ^ d + δ := by rw [← hB_eq]; rfl
                _ = α := hα_eq
        exact hEq_α.symm ▸ hatt

/-- For every well-quasi-ordered partially ordered set `X`, the cardinality of `maximalOrderType X`
equals `#X`. -/
@[simp]
theorem card_maximalOrderType (X : Type u) [PartialOrder X] [WellQuasiOrderedLE X] :
    (maximalOrderType X).card = #X := by
  obtain ⟨L, hL, htp⟩ := exists_isLinearExtension_typeLT_eq_maximalOrderType X
  have := hL.isWellOrder
  exact htp ▸ @Ordinal.card_type X L.lt this

/-- For any lower set `S : Set X` of a well-quasi-order `X`,
`maximalOrderType S + maximalOrderType {x : X // x ∉ S} ≤ maximalOrderType X`. -/
theorem add_maximalOrderType_compl_le_of_isLowerSet {X : Type u} [PartialOrder X]
    [WellQuasiOrderedLE X] {S : Set X} (hS : IsLowerSet S) :
    maximalOrderType S + maximalOrderType {x : X // x ∉ S} ≤ maximalOrderType X := by
  obtain ⟨L₁, hL₁, htp₁⟩ := exists_isLinearExtension_typeLT_eq_maximalOrderType S
  obtain ⟨L₂, hL₂, htp₂⟩ :=
    exists_isLinearExtension_typeLT_eq_maximalOrderType {x : X // x ∉ S}
  obtain ⟨L, hL, htp⟩ :=
    exists_isLinearExtension_typeLT_eq_add_of_isLowerSet hS L₁ hL₁ L₂ hL₂
  exact (htp₁ ▸ htp₂ ▸ htp.symm).trans_le hL.typeLT_le_maximalOrderType

/-- Removing the principal upper cone `Ici x` strictly decreases `maximalOrderType`. -/
theorem maximalOrderType_compl_Ici_lt {X : Type u} [PartialOrder X] [WellQuasiOrderedLE X]
    (x : X) :
    maximalOrderType {y : X // ¬ x ≤ y} < maximalOrderType X := by
  let S : Set X := {y : X | ¬ x ≤ y}
  have hlow : IsLowerSet S := fun _ _ hxy hy hle ↦ hy (hle.trans hxy)
  have hsum := add_maximalOrderType_compl_le_of_isLowerSet hlow
  have hpos : (1 : Ordinal.{u}) ≤ maximalOrderType {y : X // y ∉ S} := by
    rw [Order.one_le_iff_pos, maximalOrderType_pos_iff]
    exact ⟨⟨x, not_not.mpr le_rfl⟩⟩
  have hle : maximalOrderType S + 1 ≤ maximalOrderType X :=
    (add_le_add_right hpos (maximalOrderType S)).trans hsum
  exact (lt_add_one (maximalOrderType S)).trans_le hle

/-- **De Jongh–Parikh Residual Recursion Formula**: for every well-quasi-ordered partially ordered
set `X`, $o(X) = \sup_{x \in X} \bigl(o(\{y \in X \mid \neg (x \le y)\}) + 1\bigr)$. -/
theorem maximalOrderType_eq_iSup_compl_Ici (X : Type u) [PartialOrder X] [WellQuasiOrderedLE X] :
    maximalOrderType X = ⨆ x : X, (maximalOrderType {y : X // ¬ x ≤ y} + 1) :=
  le_antisymm (maximalOrderType_le_iSup_compl_Ici X)
    (Ordinal.iSup_le fun x ↦ Order.add_one_le_of_lt (maximalOrderType_compl_Ici_lt x))

/-- **De Jongh–Parikh Leading-Term Decomposition**: if `0 < maximalOrderType X`, then with
`d = log ω (maximalOrderType X)` and `δ = maximalOrderType X - ω ^ d`, there exists a lower set
`B : LowerSet X` with `maximalOrderType B = ω ^ d`, `maximalOrderType {x : X // x ∉ B} = δ`, and
`maximalOrderType X = Ordinal.nadd (ω ^ d) δ`. -/
theorem exists_isLowerSet_maximalOrderType_split (X : Type u) [PartialOrder X]
    [WellQuasiOrderedLE X] (hpos : 0 < maximalOrderType X) :
    ∃ B : Set X,
      IsLowerSet B ∧
      maximalOrderType B = ω ^ Ordinal.log ω (maximalOrderType X) ∧
      maximalOrderType {x : X // x ∉ B} =
        maximalOrderType X - ω ^ Ordinal.log ω (maximalOrderType X) ∧
      maximalOrderType X =
        Ordinal.nadd (ω ^ Ordinal.log ω (maximalOrderType X))
          (maximalOrderType X - ω ^ Ordinal.log ω (maximalOrderType X)) := by
  let α := maximalOrderType X
  let d := Ordinal.log ω α
  let δ := α - ω ^ d
  have hd_le : ω ^ d ≤ α := Ordinal.opow_log_le_self ω hpos.ne'
  have hα_add : ω ^ d + δ = α := Ordinal.add_sub_cancel_of_le hd_le
  have hδ_lt_succ : δ < ω ^ (d + 1) := by
    refine (show δ ≤ α by rw [← hα_add]; exact le_add_self).trans_lt ?_
    rw [← Order.succ_eq_add_one]
    exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
  obtain ⟨B, hB_eq⟩ := exists_minimal_lowerSet_opow (Z := X) hd_le
  have hB_set : maximalOrderType (B : Set X) = ω ^ d := hB_eq
  have hcompl_le : maximalOrderType {x : X // x ∉ (B : Set X)} ≤ δ := by
    have hsum := add_maximalOrderType_compl_le_of_isLowerSet B.lower
    have hsum' : ω ^ d + maximalOrderType {x : X // x ∉ (B : Set X)} ≤ ω ^ d + δ := by
      calc ω ^ d + maximalOrderType {x : X // x ∉ (B : Set X)}
          = maximalOrderType (B : Set X) + maximalOrderType {x : X // x ∉ (B : Set X)} := by
            rw [hB_set]
        _ ≤ maximalOrderType X := hsum
        _ = ω ^ d + δ := hα_add.symm
    exact (add_le_add_iff_left (ω ^ d)).mp hsum'
  have hcompl_eq : maximalOrderType {x : X // x ∉ (B : Set X)} = δ := by
    refine le_antisymm hcompl_le ?_
    let isoXB : X ≃o ((B : Set X) ∪ {x : X | x ∉ (B : Set X)} : Set X) :=
      { toFun := fun x ↦ ⟨x, em (x ∈ B)⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    have hle_nadd : ω ^ d + δ ≤
        Ordinal.nadd (ω ^ d) (maximalOrderType {x : X // x ∉ (B : Set X)}) := by
      rw [hα_add, show α = maximalOrderType X from rfl, maximalOrderType_congr isoXB, ← hB_set]
      exact maximalOrderType_union_le_nadd (B : Set X) {x : X | x ∉ (B : Set X)}
    rw [Ordinal.nadd_omega0_opow_eq_add (hcompl_le.trans_lt hδ_lt_succ)] at hle_nadd
    exact (add_le_add_iff_left (ω ^ d)).mp hle_nadd
  exact ⟨B, B.lower, hB_set, hcompl_eq,
    (Ordinal.nadd_omega0_opow_eq_add hδ_lt_succ).trans hα_add |>.symm⟩

end DeJonghParikhAttainment

end Order
