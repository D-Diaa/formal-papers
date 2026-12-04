module

public import Mathlib.Data.Finset.Sort
public import TauCeti.Combinatorics.NoncrossingPartition.Mobius
public import TauCeti.Combinatorics.NoncrossingPartition.Narayana
import Mathlib.Data.Pi.Interval

/-!
# Order Transport, Kreweras Duality, and Speicher's Interval Decomposition

This module develops order-isomorphic transport and ordered disjoint juxtaposition on finite set
partitions and noncrossing partition lattices, lifts full Kreweras anti-automorphism duality and
Narayana level-set symmetry from standard finite chains `Fin n` to arbitrary finite subsets of
linear orders, and establishes Speicher's multiplicative decomposition of upper and closed
intervals in `TauCeti.NoncrossingPartition s` together with closed-interval self-duality, exact
Catalan product cardinalities, and the complete two-variable Möbius function formula.

## Main declarations

- `PaperLib.Finpartition.mapOrderIso`, `PaperLib.Finpartition.isNoncrossing_mapOrderIso_iff`,
  `PaperLib.NoncrossingPartition.mapOrderIso`, `PaperLib.NoncrossingPartition.finOrderIso`,
  `PaperLib.NoncrossingPartition.kreweras_mapOrderIso`: order-isomorphic transport and Kreweras
  commutation.
- `PaperLib.Finpartition.juxtapose`, `PaperLib.Finpartition.disjoint_of_forall_lt`,
  `PaperLib.NoncrossingPartition.juxtapose`, `PaperLib.NoncrossingPartition.juxtaposeIicOrderIso`,
  `PaperLib.NoncrossingPartition.exists_juxtapose_top_ne_top_fin_two`: ordered disjoint
  juxtaposition, preservation of `⊥`, `⊓`, `⊔`, lower-interval isomorphism, and `Fin 2` witness.
- `PaperLib.NoncrossingPartition.krewerasOrderIsoOfFinset`,
  `PaperLib.NoncrossingPartition.kreweras_bijective_of_finset`,
  `PaperLib.NoncrossingPartition.kreweras_le_kreweras_iff_of_finset`,
  `PaperLib.NoncrossingPartition.sup_kreweras_eq_top_of_finset`,
  `PaperLib.NoncrossingPartition.mu_top_eq_prod_kreweras_of_finset`,
  `PaperLib.NoncrossingPartition.card_filter_card_parts_eq_symm`: general Kreweras duality, upper
  interval Möbius formulas, and Narayana symmetry over arbitrary finite subsets `s`.
- `PaperLib.NoncrossingPartition.iciOrderIsoDual`, `PaperLib.NoncrossingPartition.iciOrderIso`,
  `PaperLib.NoncrossingPartition.iccOrderIsoIci`,
  `PaperLib.NoncrossingPartition.iccOrderIsoProdDual`,
  `PaperLib.NoncrossingPartition.iccOrderIsoProd`,
  `PaperLib.NoncrossingPartition.iccSelfDualOrderIso`,
  `PaperLib.NoncrossingPartition.card_Icc_eq_prod`,
  `PaperLib.NoncrossingPartition.mu_eq_prod_of_le`: Speicher's interval decompositions,
  closed-interval self-duality, Catalan product cardinality, and two-variable Möbius formula.
-/

public section

open Finset IncidenceAlgebra

namespace PaperLib.Finpartition

open _root_.Finpartition

/-! ### Order-isomorphic transport of finite set partitions -/

section MapOrderIso
variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α} {t : Finset β}

private def mapBlock (e : ↥s ≃ ↥t) (B : Finset α) : Finset β :=
  (s.attach.filter fun x ↦ x.1 ∈ B).image fun x ↦ (e x).1

private theorem mem_mapBlock_iff (e : ↥s ≃ ↥t) {B : Finset α} {y : β} :
    y ∈ mapBlock e B ↔ ∃ hy : y ∈ t, (e.symm ⟨y, hy⟩).1 ∈ B := by
  simp only [mapBlock, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨x, hx, hxB, hy⟩ ↦ ⟨hy ▸ (e ⟨x, hx⟩).2, by subst hy; simpa using hxB⟩,
    fun ⟨hy, hB⟩ ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, hB, by simp⟩⟩

private theorem apply_mem_mapBlock_iff (e : ↥s ≃ ↥t) {B : Finset α} (x : ↥s) :
    (e x).1 ∈ mapBlock e B ↔ x.1 ∈ B := by
  rw [mem_mapBlock_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using h, fun h ↦ ⟨(e x).2, by simpa using h⟩⟩

private theorem mapBlock_mono (e : ↥s ≃ ↥t) {B C : Finset α} (hBC : B ⊆ C) :
    mapBlock e B ⊆ mapBlock e C := fun _ hy ↦
  let ⟨hy', hB⟩ := (mem_mapBlock_iff e).1 hy
  (mem_mapBlock_iff e).2 ⟨hy', hBC hB⟩

private theorem mapBlock_symm_mapBlock (e : ↥s ≃ ↥t) {B : Finset α} (hBs : B ⊆ s) :
    mapBlock e.symm (mapBlock e B) = B := by
  ext x
  rw [mem_mapBlock_iff]
  exact ⟨fun ⟨hx, h⟩ ↦ (apply_mem_mapBlock_iff e ⟨x, hx⟩).1 (by simpa using h),
    fun hxB ↦ ⟨hBs hxB, by simpa using (apply_mem_mapBlock_iff e ⟨x, hBs hxB⟩).2 hxB⟩⟩

private theorem mapBlock_injOn (e : ↥s ≃ ↥t) {B C : Finset α} (hBs : B ⊆ s) (hCs : C ⊆ s)
    (h : mapBlock e B = mapBlock e C) : B = C := by
  rw [← mapBlock_symm_mapBlock e hBs, h, mapBlock_symm_mapBlock e hCs]

private theorem card_mapBlock (e : ↥s ≃ ↥t) {B : Finset α} (hBs : B ⊆ s) :
    #(mapBlock e B) = #B := by
  rw [mapBlock, card_image_of_injective _ fun _ _ h ↦ e.injective (Subtype.ext h)]
  exact card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (mem_filter.1 hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun x hx ↦ ⟨⟨x, hBs hx⟩, mem_filter.2 ⟨mem_attach _ _, hx⟩, rfl⟩

private def mapEquivAux (e : ↥s ≃ ↥t) (P : Finpartition s) : Finpartition t where
  parts := P.parts.image (mapBlock e)
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    rintro X hX Y hY hXY
    obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hX)
    obtain ⟨C, hC, rfl⟩ := mem_image.1 (mem_coe.1 hY)
    refine disjoint_left.2 fun y hyB hyC ↦ hXY ?_
    obtain ⟨_, hBy⟩ := (mem_mapBlock_iff e).1 hyB
    obtain ⟨hy', hCy⟩ := (mem_mapBlock_iff e).1 hyC
    have hBy' : (e.symm ⟨y, hy'⟩).1 ∈ B := hBy
    rw [P.eq_of_mem_parts hB hC hBy' hCy]
  sup_parts := by
    ext y
    simp only [sup_image, Function.id_comp, sup_eq_biUnion, mem_biUnion]
    refine ⟨fun ⟨B, _, hyB⟩ ↦ ((mem_mapBlock_iff e).1 hyB).1, fun hy ↦ ?_⟩
    obtain ⟨B, hB, hxB⟩ := P.exists_mem (e.symm ⟨y, hy⟩).2
    exact ⟨B, hB, (mem_mapBlock_iff e).2 ⟨hy, hxB⟩⟩
  bot_notMem h := by
    obtain ⟨B, hB, hBe⟩ := mem_image.1 h
    obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hB
    exact notMem_empty _ (hBe ▸ (apply_mem_mapBlock_iff e ⟨x, P.le hB hxB⟩).2 hxB)

/-- Transport of finite set partitions along an order isomorphism `e : ↥s ≃o ↥t`: each block
`B ∈ P.parts` is sent to `{ (e x).1 | x ∈ B }`. -/
def mapOrderIso (e : ↥s ≃o ↥t) : Finpartition s ≃o Finpartition t where
  toFun := mapEquivAux e.toEquiv
  invFun := mapEquivAux e.symm.toEquiv
  left_inv P := Finpartition.ext <| Finset.ext fun B ↦ by
    simp only [mapEquivAux, mem_image]
    refine ⟨?_, fun hB ↦ ⟨_, ⟨B, hB, rfl⟩, mapBlock_symm_mapBlock e.toEquiv (P.le hB)⟩⟩
    rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    exact (mapBlock_symm_mapBlock e.toEquiv (P.le hD)).symm ▸ hD
  right_inv Q := Finpartition.ext <| Finset.ext fun C ↦ by
    simp only [mapEquivAux, mem_image]
    refine ⟨?_, fun hC ↦ ⟨_, ⟨C, hC, rfl⟩, mapBlock_symm_mapBlock e.symm.toEquiv (Q.le hC)⟩⟩
    rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    exact (mapBlock_symm_mapBlock e.symm.toEquiv (Q.le hD)).symm ▸ hD
  map_rel_iff' {P P'} := by
    refine ⟨fun h B hB ↦ ?_, fun h X hX ↦ ?_⟩
    · obtain ⟨C', hC', hsub⟩ := h (mem_image_of_mem _ hB)
      obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
      refine ⟨C, hC, ?_⟩
      rw [← mapBlock_symm_mapBlock e.toEquiv (P.le hB),
        ← mapBlock_symm_mapBlock e.toEquiv (P'.le hC)]
      exact mapBlock_mono e.toEquiv.symm hsub
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 hX
      obtain ⟨C, hC, hBC⟩ := h hB
      exact ⟨mapBlock e.toEquiv C, mem_image_of_mem _ hC, mapBlock_mono e.toEquiv hBC⟩

/-- Definitional block-set formula for `PaperLib.Finpartition.mapOrderIso`. -/
theorem mapOrderIso_def (e : ↥s ≃o ↥t) (P : Finpartition s) :
    (mapOrderIso e P).parts =
      P.parts.image fun B ↦ (s.attach.filter fun x ↦ x.1 ∈ B).image fun x ↦ (e x).1 := (rfl)

/-- The parts of `PaperLib.Finpartition.mapOrderIso e P` are the images of the parts of `P`
along `e`. -/
@[simp, grind =]
theorem parts_mapOrderIso (e : ↥s ≃o ↥t) (P : Finpartition s) :
    (mapOrderIso e P).parts =
      P.parts.image fun B ↦ (s.attach.filter fun x ↦ x.1 ∈ B).image fun x ↦ (e x).1 := (rfl)

/-- The inverse of `PaperLib.Finpartition.mapOrderIso e` is
`PaperLib.Finpartition.mapOrderIso e.symm`. -/
@[simp]
theorem symm_mapOrderIso (e : ↥s ≃o ↥t) : (mapOrderIso e).symm = mapOrderIso e.symm := (rfl)

/-- Transporting finite set partitions along `OrderIso.refl` is the identity isomorphism. -/
@[simp]
theorem mapOrderIso_refl : mapOrderIso (OrderIso.refl ↥s) = OrderIso.refl (Finpartition s) := by
  have hId {C : Finset α} (hCs : C ⊆ s) :
      ((s.attach.filter fun x ↦ x.1 ∈ C).image fun x ↦ x.1) = C := by
    ext x
    simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, hxC, rfl⟩ ↦ hxC, fun hxC ↦ ⟨x, hCs hxC, hxC, rfl⟩⟩
  ext P B
  simp only [OrderIso.refl_apply, parts_mapOrderIso, mem_image]
  exact ⟨fun ⟨C, hC, hCB⟩ ↦ by rw [← hCB, hId (P.le hC)]; exact hC,
    fun hB ↦ ⟨B, hB, hId (P.le hB)⟩⟩

/-- Composing `PaperLib.Finpartition.mapOrderIso` along two order isomorphisms agrees with
transporting along their composite. -/
theorem mapOrderIso_trans {γ : Type*} [LinearOrder γ] {u : Finset γ}
    (e₁ : ↥s ≃o ↥t) (e₂ : ↥t ≃o ↥u) :
    (mapOrderIso e₁).trans (mapOrderIso e₂) = mapOrderIso (e₁.trans e₂) := by
  ext P D
  change D ∈ (mapEquivAux e₂.toEquiv (mapEquivAux e₁.toEquiv P)).parts ↔
    D ∈ (mapEquivAux (e₁.trans e₂).toEquiv P).parts
  simp only [mapEquivAux, image_image, mem_image, Function.comp_apply]
  refine exists_congr fun B ↦ and_congr_right fun _ ↦ ?_
  suffices mapBlock e₂.toEquiv (mapBlock e₁.toEquiv B) =
      mapBlock (e₁.trans e₂).toEquiv B by rw [this]
  ext z
  rw [mem_mapBlock_iff, mem_mapBlock_iff]
  refine exists_congr fun hz ↦ ?_
  rw [mem_mapBlock_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(e₂.symm ⟨z, hz⟩).2, h⟩⟩

/-- Order-isomorphic transport maps the discrete partition `⊥` to `⊥`. -/
theorem mapOrderIso_bot (e : ↥s ≃o ↥t) : mapOrderIso e ⊥ = ⊥ := (mapOrderIso e).map_bot

/-- Order-isomorphic transport maps the indiscrete partition `⊤` to `⊤`. -/
theorem mapOrderIso_top (e : ↥s ≃o ↥t) : mapOrderIso e ⊤ = ⊤ := (mapOrderIso e).map_top

/-- Order-isomorphic transport preserves binary meets of finite set partitions. -/
theorem mapOrderIso_inf (e : ↥s ≃o ↥t) (P Q : Finpartition s) :
    mapOrderIso e (P ⊓ Q) = mapOrderIso e P ⊓ mapOrderIso e Q := (mapOrderIso e).map_inf P Q

/-- Two elements `e x` and `e y` lie in the same part of `mapOrderIso e P` if and only if `x` and
`y` lie in the same part of `P`. -/
@[simp, grind =]
theorem apply_mem_part_mapOrderIso_iff (e : ↥s ≃o ↥t) (P : Finpartition s) (x y : ↥s) :
    (e y).1 ∈ (mapOrderIso e P).part (e x).1 ↔ y.1 ∈ P.part x.1 := by
  obtain ⟨B, hB, hxB⟩ := P.exists_mem x.2
  have hB' : mapBlock e.toEquiv B ∈ (mapOrderIso e P).parts := mem_image_of_mem _ hB
  have hexB : (e x).1 ∈ mapBlock e.toEquiv B := (apply_mem_mapBlock_iff e.toEquiv x).2 hxB
  rw [P.part_eq_of_mem hB hxB, (mapOrderIso e P).part_eq_of_mem hB' hexB]
  exact apply_mem_mapBlock_iff e.toEquiv y

/-- Membership in `(mapOrderIso e P).part x` pulled back along `e.symm`. -/
theorem mem_part_mapOrderIso_iff (e : ↥s ≃o ↥t) (P : Finpartition s) {x y : β} (hx : x ∈ t)
    (hy : y ∈ t) :
    y ∈ (mapOrderIso e P).part x ↔ (e.symm ⟨y, hy⟩).1 ∈ P.part (e.symm ⟨x, hx⟩).1 := by
  have hx' : (e (e.symm ⟨x, hx⟩)).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hy' : (e (e.symm ⟨y, hy⟩)).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  conv_lhs => rw [← hx', ← hy']
  exact apply_mem_part_mapOrderIso_iff e P (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩)

/-- Order-isomorphic transport preserves the number of blocks of a partition. -/
@[grind =]
theorem card_parts_mapOrderIso (e : ↥s ≃o ↥t) (P : Finpartition s) :
    #(mapOrderIso e P).parts = #P.parts :=
  card_image_of_injOn fun _ hB _ hC h ↦ mapBlock_injOn e.toEquiv (P.le hB) (P.le hC) h

/-- A product of a block-size weight over `(mapOrderIso e P).parts` equals the product over
`P.parts`. -/
theorem prod_parts_mapOrderIso_card {M : Type*} [CommMonoid M] (e : ↥s ≃o ↥t)
    (P : Finpartition s) (f : ℕ → M) :
    ∏ C ∈ (mapOrderIso e P).parts, f #C = ∏ B ∈ P.parts, f #B := by
  change ∏ C ∈ P.parts.image (mapBlock e.toEquiv), f #C = ∏ B ∈ P.parts, f #B
  rw [prod_image fun B hB C hC h ↦ mapBlock_injOn e.toEquiv (P.le hB) (P.le hC) h]
  exact prod_congr rfl fun B hB ↦ by rw [card_mapBlock e.toEquiv (P.le hB)]

/-- Every block of `mapOrderIso e P` is the image along `e` of a block of `P` of equal
cardinality. -/
theorem card_of_mem_parts_mapOrderIso {e : ↥s ≃o ↥t} {P : Finpartition s} {C : Finset β}
    (hC : C ∈ (mapOrderIso e P).parts) :
    ∃ B ∈ P.parts, C = ((s.attach.filter fun x ↦ x.1 ∈ B).image fun x ↦ (e x).1) ∧ #C = #B := by
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hC
  exact ⟨B, hB, rfl, card_mapBlock e.toEquiv (P.le hB)⟩

private theorem isNoncrossing_mapOrderIso_of_isNoncrossing (e : ↥s ≃o ↥t) {P : Finpartition s}
    (hP : P.IsNoncrossing) : (mapOrderIso e P).IsNoncrossing := by
  rw [isNoncrossing_iff_part]
  intro a ha b hb c hc d hd hab hbc hcd
  have hcs : c ∈ t := (mapOrderIso e P).part_subset a hc
  have hds : d ∈ t := (mapOrderIso e P).part_subset b hd
  have heq := isNoncrossing_iff_part.1 hP (e.symm ⟨a, ha⟩).1 (e.symm ⟨a, ha⟩).2
    (e.symm ⟨b, hb⟩).1 (e.symm ⟨b, hb⟩).2 (e.symm ⟨c, hcs⟩).1
    ((mem_part_mapOrderIso_iff e P ha hcs).1 hc) (e.symm ⟨d, hds⟩).1
    ((mem_part_mapOrderIso_iff e P hb hds).1 hd)
    (e.symm.strictMono (Subtype.mk_lt_mk.2 hab)) (e.symm.strictMono (Subtype.mk_lt_mk.2 hbc))
    (e.symm.strictMono (Subtype.mk_lt_mk.2 hcd))
  have hba : b ∈ (mapOrderIso e P).part a :=
    (mem_part_mapOrderIso_iff e P ha hb).2 (heq ▸ P.mem_part_self.2 (e.symm ⟨b, hb⟩).2)
  exact (((mapOrderIso e P).mem_part_iff_part_eq_part hb ha).1 hba).symm

/-- Order-isomorphic transport preserves and reflects noncrossingness of finite set partitions. -/
@[simp, grind =]
theorem isNoncrossing_mapOrderIso_iff (e : ↥s ≃o ↥t) {P : Finpartition s} :
    (mapOrderIso e P).IsNoncrossing ↔ P.IsNoncrossing := by
  refine ⟨fun h ↦ ?_, isNoncrossing_mapOrderIso_of_isNoncrossing e⟩
  have h' := isNoncrossing_mapOrderIso_of_isNoncrossing e.symm h
  rwa [← symm_mapOrderIso, OrderIso.symm_apply_apply] at h'

end MapOrderIso

/-! ### Disjoint juxtaposition of finite set partitions -/

section Juxtapose
variable {α : Type*} [DecidableEq α] {s t : Finset α}

/-- Juxtapose finite partitions `P` of `s` and `Q` of `t` on disjoint finsets `s` and `t` by
taking the union `P.parts ∪ Q.parts` of their block sets. -/
def juxtapose (hd : Disjoint s t) (P : Finpartition s) (Q : Finpartition t) :
    Finpartition (s ∪ t) where
  parts := P.parts ∪ Q.parts
  supIndep := supIndep_iff_pairwiseDisjoint.2 fun _ hB _ hC hBC ↦ by
    rcases mem_union.1 (mem_coe.1 hB) with hB' | hB' <;>
      rcases mem_union.1 (mem_coe.1 hC) with hC' | hC'
    exacts [P.disjoint hB' hC' hBC, hd.mono (P.le hB') (Q.le hC'),
      hd.symm.mono (Q.le hB') (P.le hC'), Q.disjoint hB' hC' hBC]
  sup_parts := by rw [sup_union, P.sup_parts, Q.sup_parts]
  bot_notMem h := (mem_union.1 h).elim P.bot_notMem Q.bot_notMem

/-- Definitional block-set formula for `PaperLib.Finpartition.juxtapose`. -/
theorem juxtapose_def (hd : Disjoint s t) (P : Finpartition s) (Q : Finpartition t) :
    (juxtapose hd P Q).parts = P.parts ∪ Q.parts := (rfl)

/-- The block set of `PaperLib.Finpartition.juxtapose hd P Q` is `P.parts ∪ Q.parts`. -/
@[simp, grind =]
theorem parts_juxtapose (hd : Disjoint s t) (P : Finpartition s) (Q : Finpartition t) :
    (juxtapose hd P Q).parts = P.parts ∪ Q.parts := (rfl)

/-- For `x ∈ s`, the part of `x` in `PaperLib.Finpartition.juxtapose hd P Q` is `P.part x`. -/
@[simp, grind =]
theorem part_juxtapose_of_mem_left (hd : Disjoint s t) (P : Finpartition s) (Q : Finpartition t)
    {x : α} (hx : x ∈ s) : (juxtapose hd P Q).part x = P.part x :=
  part_eq_of_mem _ (mem_union_left _ (P.part_mem.2 hx)) (P.mem_part_self.2 hx)

/-- For `y ∈ t`, the part of `y` in `PaperLib.Finpartition.juxtapose hd P Q` is `Q.part y`. -/
@[simp, grind =]
theorem part_juxtapose_of_mem_right (hd : Disjoint s t) (P : Finpartition s) (Q : Finpartition t)
    {y : α} (hy : y ∈ t) : (juxtapose hd P Q).part y = Q.part y :=
  part_eq_of_mem _ (mem_union_right _ (Q.part_mem.2 hy)) (Q.mem_part_self.2 hy)

/-- Disjoint juxtaposition adds block counts of finite set partitions. -/
@[grind =]
theorem card_parts_juxtapose (hd : Disjoint s t) (P : Finpartition s) (Q : Finpartition t) :
    #(juxtapose hd P Q).parts = #P.parts + #Q.parts := by
  rw [parts_juxtapose, card_union_of_disjoint]
  refine disjoint_left.2 fun B hBP hBQ ↦ ?_
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hBP
  exact disjoint_left.1 hd (P.le hBP hx) (Q.le hBQ hx)

/-- Restricting `PaperLib.Finpartition.juxtapose hd P Q` to the left set `s` recovers `P`. -/
@[simp]
theorem restrict_juxtapose_left (hd : Disjoint s t) (P : Finpartition s) (Q : Finpartition t) :
    (juxtapose hd P Q).restrict subset_union_left = P :=
  ext_of_part fun x hx ↦ by
    rw [part_restrict _ _ hx, part_juxtapose_of_mem_left hd P Q hx,
      inter_eq_left.2 (P.part_subset x)]

/-- Restricting `PaperLib.Finpartition.juxtapose hd P Q` to the right set `t` recovers `Q`. -/
@[simp]
theorem restrict_juxtapose_right (hd : Disjoint s t) (P : Finpartition s) (Q : Finpartition t) :
    (juxtapose hd P Q).restrict subset_union_right = Q :=
  ext_of_part fun y hy ↦ by
    rw [part_restrict _ _ hy, part_juxtapose_of_mem_right hd P Q hy,
      inter_eq_left.2 (Q.part_subset y)]

/-- Refinement of juxtaposed partitions holds if and only if it holds on each component. -/
@[simp, grind =]
theorem juxtapose_le_juxtapose_iff (hd : Disjoint s t) {P P' : Finpartition s}
    {Q Q' : Finpartition t} : juxtapose hd P Q ≤ juxtapose hd P' Q' ↔ P ≤ P' ∧ Q ≤ Q' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hP, hQ⟩ B hB ↦ ?_⟩
  · simpa using restrict_mono (b := s) subset_union_left h
  · simpa using restrict_mono (b := t) subset_union_right h
  · rcases mem_union.1 hB with hB | hB
    · obtain ⟨C, hC, hBC⟩ := hP hB
      exact ⟨C, mem_union_left _ hC, hBC⟩
    · obtain ⟨C, hC, hBC⟩ := hQ hB
      exact ⟨C, mem_union_right _ hC, hBC⟩

/-- Juxtaposing the discrete partitions `⊥` on disjoint sets `s` and `t` yields `⊥`. -/
@[simp]
theorem juxtapose_bot (hd : Disjoint s t) :
    juxtapose hd (⊥ : Finpartition s) (⊥ : Finpartition t) = ⊥ :=
  eq_bot_iff_forall_card_eq_one.2 fun B hB ↦ (mem_union.1 hB).elim
    (eq_bot_iff_forall_card_eq_one.1 rfl B) (eq_bot_iff_forall_card_eq_one.1 rfl B)

/-- Disjoint juxtaposition preserves binary meets of finite set partitions. -/
@[simp]
theorem juxtapose_inf (hd : Disjoint s t) (P P' : Finpartition s) (Q Q' : Finpartition t) :
    juxtapose hd (P ⊓ P') (Q ⊓ Q') = juxtapose hd P Q ⊓ juxtapose hd P' Q' :=
  ext_of_part fun z hz ↦ (mem_union.1 hz).elim
    (fun hz ↦ by simp [part_juxtapose_of_mem_left hd _ _ hz])
    (fun hz ↦ by simp [part_juxtapose_of_mem_right hd _ _ hz])

/-- Every partition `R ≤ juxtapose hd ⊤ ⊤` of `s ∪ t` decomposes as the juxtaposition of its
restrictions to `s` and `t`. -/
theorem juxtapose_restrict_of_le_top (hd : Disjoint s t) {R : Finpartition (s ∪ t)}
    (hR : R ≤ juxtapose hd ⊤ ⊤) :
    juxtapose hd (R.restrict subset_union_left) (R.restrict subset_union_right) = R := by
  refine ext_of_part fun z hz ↦ ?_
  rcases mem_union.1 hz with hzs | hzt
  · rw [part_juxtapose_of_mem_left hd _ _ hzs, part_restrict _ _ hzs, inter_eq_left]
    exact (part_mono hR z).trans (by rw [part_juxtapose_of_mem_left hd _ _ hzs, part_top hzs])
  · rw [part_juxtapose_of_mem_right hd _ _ hzt, part_restrict _ _ hzt, inter_eq_left]
    exact (part_mono hR z).trans (by rw [part_juxtapose_of_mem_right hd _ _ hzt, part_top hzt])

end Juxtapose

section OrderedJuxtapose
variable {α : Type*} [LinearOrder α] {s t : Finset α}

/-- When every element of `s` strictly precedes every element of `t`, `s` and `t` are disjoint. -/
theorem disjoint_of_forall_lt (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) : Disjoint s t :=
  disjoint_left.2 fun x hxs hxt ↦ (hst x hxs x hxt).false

/-- Ordered juxtaposition of noncrossing partitions on separated sets `s < t` is noncrossing. -/
theorem IsNoncrossing.juxtapose {P : Finpartition s} {Q : Finpartition t}
    (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) (hP : P.IsNoncrossing) (hQ : Q.IsNoncrossing) :
    (Finpartition.juxtapose (disjoint_of_forall_lt hst) P Q).IsNoncrossing := by
  set hd := disjoint_of_forall_lt hst
  rw [isNoncrossing_iff_part]
  intro a ha b hb c hc d hd_mem hab hbc hcd
  rcases mem_union.1 ha with has | hat
  · rw [part_juxtapose_of_mem_left hd P Q has] at hc ⊢
    have hbs : b ∈ s := (mem_union.1 hb).resolve_right fun hbt ↦
      (hst c (P.part_subset a hc) b hbt).not_gt hbc
    rw [part_juxtapose_of_mem_left hd P Q hbs] at hd_mem ⊢
    exact isNoncrossing_iff_part.1 hP a has b hbs c hc d hd_mem hab hbc hcd
  · rw [part_juxtapose_of_mem_right hd P Q hat] at hc ⊢
    have hbt : b ∈ t := (mem_union.1 hb).resolve_left fun hbs ↦ (hst b hbs a hat).not_gt hab
    rw [part_juxtapose_of_mem_right hd P Q hbt] at hd_mem ⊢
    exact isNoncrossing_iff_part.1 hQ a hat b hbt c hc d hd_mem hab hbc hcd

end OrderedJuxtapose

end PaperLib.Finpartition

namespace PaperLib.NoncrossingPartition

open TauCeti TauCeti.NoncrossingPartition

/-! ### Order-isomorphic transport and Kreweras commutation on `NoncrossingPartition` -/

section Transport
variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α} {t : Finset β}

/-- Lattice order isomorphism `NoncrossingPartition s ≃o NoncrossingPartition t` induced by an
order isomorphism `e : ↥s ≃o ↥t`. -/
def mapOrderIso (e : ↥s ≃o ↥t) : NoncrossingPartition s ≃o NoncrossingPartition t where
  toFun π := ⟨Finpartition.mapOrderIso e π.1, (Finpartition.isNoncrossing_mapOrderIso_iff e).2 π.2⟩
  invFun σ :=
    ⟨Finpartition.mapOrderIso e.symm σ.1, (Finpartition.isNoncrossing_mapOrderIso_iff e.symm).2 σ.2⟩
  left_inv π := Subtype.ext ((Finpartition.mapOrderIso e).left_inv π.1)
  right_inv σ := Subtype.ext ((Finpartition.mapOrderIso e).right_inv σ.1)
  map_rel_iff' := (Finpartition.mapOrderIso e).map_rel_iff

/-- Definitional underlying-partition formula for `PaperLib.NoncrossingPartition.mapOrderIso`. -/
theorem mapOrderIso_def (e : ↥s ≃o ↥t) (π : NoncrossingPartition s) :
    (mapOrderIso e π : Finpartition t) = Finpartition.mapOrderIso e π.1 := (rfl)

/-- The underlying `Finpartition` of `mapOrderIso e π` is
`PaperLib.Finpartition.mapOrderIso e π.1`. -/
@[simp, norm_cast]
theorem coe_mapOrderIso_apply (e : ↥s ≃o ↥t) (π : NoncrossingPartition s) :
    ((mapOrderIso e π : NoncrossingPartition t) : Finpartition t) =
      Finpartition.mapOrderIso e π.1 := (rfl)

/-- The inverse of `PaperLib.NoncrossingPartition.mapOrderIso e` is `mapOrderIso e.symm`. -/
@[simp]
theorem symm_mapOrderIso (e : ↥s ≃o ↥t) : (mapOrderIso e).symm = mapOrderIso e.symm := (rfl)

/-- Transporting noncrossing partitions along `OrderIso.refl` is the identity isomorphism. -/
@[simp]
theorem mapOrderIso_refl :
    mapOrderIso (OrderIso.refl ↥s) = OrderIso.refl (NoncrossingPartition s) :=
  OrderIso.ext <| funext fun π ↦ Subtype.ext (DFunLike.congr_fun Finpartition.mapOrderIso_refl π.1)

/-- Composing `PaperLib.NoncrossingPartition.mapOrderIso` along two order isomorphisms agrees with
transporting along their composite. -/
theorem mapOrderIso_trans {γ : Type*} [LinearOrder γ] {u : Finset γ}
    (e₁ : ↥s ≃o ↥t) (e₂ : ↥t ≃o ↥u) :
    (mapOrderIso e₁).trans (mapOrderIso e₂) = mapOrderIso (e₁.trans e₂) :=
  OrderIso.ext <| funext fun π ↦
    Subtype.ext (DFunLike.congr_fun (Finpartition.mapOrderIso_trans e₁ e₂) π.1)

/-- Order-isomorphic transport preserves the number of blocks of a noncrossing partition. -/
@[grind =]
theorem card_parts_mapOrderIso (e : ↥s ≃o ↥t) (π : NoncrossingPartition s) :
    #(mapOrderIso e π).1.parts = #π.1.parts := Finpartition.card_parts_mapOrderIso e π.1

/-- Products of block-size weights over `(mapOrderIso e π).1.parts` equal those over `π.1.parts`. -/
theorem prod_parts_mapOrderIso_card {M : Type*} [CommMonoid M] (e : ↥s ≃o ↥t)
    (π : NoncrossingPartition s) (f : ℕ → M) :
    ∏ C ∈ (mapOrderIso e π).1.parts, f #C = ∏ B ∈ π.1.parts, f #B :=
  Finpartition.prod_parts_mapOrderIso_card e π.1 f

private def univFinOrderIso (n : ℕ) : ↥(univ : Finset (Fin n)) ≃o Fin n :=
  { toFun := Subtype.val, invFun := fun i ↦ ⟨i, mem_univ i⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Canonical lattice order isomorphism `NoncrossingPartition (univ : Finset (Fin #s)) ≃o
NoncrossingPartition s` induced by the strictly increasing enumeration `Fin #s ≃o ↥s`. -/
def finOrderIso (s : Finset α) :
    NoncrossingPartition (univ : Finset (Fin #s)) ≃o NoncrossingPartition s :=
  mapOrderIso ((univFinOrderIso #s).trans (s.orderIsoOfFin rfl))

/-- Order-isomorphic transport commutes with the Kreweras complement on `NoncrossingPartition`. -/
theorem kreweras_mapOrderIso (e : ↥s ≃o ↥t) (π : NoncrossingPartition s) :
    kreweras (mapOrderIso e π) = mapOrderIso e (kreweras π) := by
  refine Subtype.ext (Finpartition.ext_of_part fun y' hy' ↦ ?_)
  ext z'
  by_cases hz' : z' ∈ t
  · obtain ⟨x, rfl⟩ : ∃ x : ↥s, (e x).1 = y' :=
      ⟨e.symm ⟨y', hy'⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y', hy'⟩)⟩
    obtain ⟨y, rfl⟩ : ∃ y : ↥s, (e y).1 = z' :=
      ⟨e.symm ⟨z', hz'⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z', hz'⟩)⟩
    rw [coe_kreweras, coe_mapOrderIso_apply, coe_mapOrderIso_apply,
      Finpartition.apply_mem_part_mapOrderIso_iff, coe_kreweras,
      Finpartition.mem_part_kreweras_iff, Finpartition.mem_part_kreweras_iff]
    have huIoc (u : ↥s) : (e u).1 ∈ Set.uIoc (e x).1 (e y).1 ↔ u.1 ∈ Set.uIoc x.1 y.1 := by
      have hlt (v w : ↥s) : (e v).1 < (e w).1 ↔ v.1 < w.1 := e.lt_iff_lt
      have hle (v w : ↥s) : (e v).1 ≤ (e w).1 ↔ v.1 ≤ w.1 := e.le_iff_le
      simp only [Set.mem_uIoc, hlt, hle]
    refine ⟨fun ⟨_, _, h⟩ ↦ ⟨x.2, y.2, fun a b hb ha ↦ ?_⟩,
      fun ⟨_, _, h⟩ ↦ ⟨(e x).2, (e y).2, fun a' b' hb' ha' ↦ ?_⟩⟩
    · have has : a ∈ s := π.1.part_nonempty.1 ⟨b, hb⟩
      have hbs : b ∈ s := π.1.part_subset a hb
      exact (huIoc ⟨b, hbs⟩).1 <| h (e ⟨a, has⟩).1 (e ⟨b, hbs⟩).1
        ((Finpartition.apply_mem_part_mapOrderIso_iff e π.1 ⟨a, has⟩ ⟨b, hbs⟩).2 hb)
        ((huIoc ⟨a, has⟩).2 ha)
    · have ha't : a' ∈ t := (Finpartition.mapOrderIso e π.1).part_nonempty.1 ⟨b', hb'⟩
      have hb't : b' ∈ t := (Finpartition.mapOrderIso e π.1).part_subset a' hb'
      set a := e.symm ⟨a', ha't⟩
      set b := e.symm ⟨b', hb't⟩
      have hab : b.1 ∈ π.1.part a.1 :=
        (Finpartition.mem_part_mapOrderIso_iff e π.1 ha't hb't).1 hb'
      simpa [b] using (huIoc b).2 (h a.1 b.1 hab ((huIoc a).1 (by simpa [a] using ha')))
  · exact iff_of_false
      (fun h ↦ hz' ((kreweras (mapOrderIso e π)).1.part_subset y' h))
      (fun h ↦ hz' ((mapOrderIso e (kreweras π)).1.part_subset y' h))

/-- The canonical isomorphism `finOrderIso s` commutes with the Kreweras complement. -/
@[simp]
theorem kreweras_finOrderIso (s : Finset α) (π : NoncrossingPartition (univ : Finset (Fin #s))) :
    kreweras (finOrderIso s π) = finOrderIso s (kreweras π) := kreweras_mapOrderIso _ π

/-- The inverse canonical isomorphism `(finOrderIso s).symm` commutes with `kreweras`. -/
@[simp]
theorem kreweras_finOrderIso_symm (s : Finset α) (π : NoncrossingPartition s) :
    kreweras ((finOrderIso s).symm π) = (finOrderIso s).symm (kreweras π) :=
  kreweras_mapOrderIso _ π

end Transport

/-! ### Ordered disjoint juxtaposition on `NoncrossingPartition` -/

section Juxtapose
variable {α : Type*} [LinearOrder α] {s t : Finset α}

/-- Ordered disjoint juxtaposition `π ⊕ σ` of noncrossing partitions on finite sets `s < t`,
bundled as an order embedding `NoncrossingPartition s × NoncrossingPartition t ↪o
NoncrossingPartition (s ∪ t)`. -/
def juxtapose (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    NoncrossingPartition s × NoncrossingPartition t ↪o NoncrossingPartition (s ∪ t) where
  toFun p := ⟨Finpartition.juxtapose (Finpartition.disjoint_of_forall_lt hst) p.1.1 p.2.1,
    Finpartition.IsNoncrossing.juxtapose hst p.1.2 p.2.2⟩
  inj' p q h := by
    have hd := Finpartition.disjoint_of_forall_lt hst
    have hle₁ := (Finpartition.juxtapose_le_juxtapose_iff hd).1 (Subtype.mk_eq_mk.1 h).le
    have hle₂ := (Finpartition.juxtapose_le_juxtapose_iff hd).1 (Subtype.mk_eq_mk.1 h).ge
    exact Prod.ext (Subtype.ext (le_antisymm hle₁.1 hle₂.1))
      (Subtype.ext (le_antisymm hle₁.2 hle₂.2))
  map_rel_iff' := Finpartition.juxtapose_le_juxtapose_iff (Finpartition.disjoint_of_forall_lt hst)

/-- Definitional underlying-partition formula for `PaperLib.NoncrossingPartition.juxtapose`. -/
theorem juxtapose_def (hst : ∀ x ∈ s, ∀ y ∈ t, x < y)
    (p : NoncrossingPartition s × NoncrossingPartition t) :
    (juxtapose hst p : Finpartition (s ∪ t)) =
      Finpartition.juxtapose (Finpartition.disjoint_of_forall_lt hst) p.1.1 p.2.1 := (rfl)

/-- The underlying `Finpartition` of `juxtapose hst p` is `PaperLib.Finpartition.juxtapose`. -/
@[simp, norm_cast]
theorem coe_juxtapose_apply (hst : ∀ x ∈ s, ∀ y ∈ t, x < y)
    (p : NoncrossingPartition s × NoncrossingPartition t) :
    ((juxtapose hst p : NoncrossingPartition (s ∪ t)) : Finpartition (s ∪ t)) =
      Finpartition.juxtapose (Finpartition.disjoint_of_forall_lt hst) p.1.1 p.2.1 := (rfl)

/-- The block set of `juxtapose hst p` is the union `p.1.1.parts ∪ p.2.1.parts`. -/
@[grind =]
theorem parts_juxtapose (hst : ∀ x ∈ s, ∀ y ∈ t, x < y)
    (p : NoncrossingPartition s × NoncrossingPartition t) :
    (juxtapose hst p).1.parts = p.1.1.parts ∪ p.2.1.parts := (rfl)

/-- Ordered juxtaposition adds block counts of noncrossing partitions. -/
@[grind =]
theorem card_parts_juxtapose (hst : ∀ x ∈ s, ∀ y ∈ t, x < y)
    (p : NoncrossingPartition s × NoncrossingPartition t) :
    #(juxtapose hst p).1.parts = #p.1.1.parts + #p.2.1.parts := by
  rw [coe_juxtapose_apply]
  exact Finpartition.card_parts_juxtapose (Finpartition.disjoint_of_forall_lt hst) p.1.1 p.2.1

/-- Ordered juxtaposition maps `(⊥, ⊥)` to `⊥`. -/
@[simp]
theorem juxtapose_bot (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) : juxtapose hst (⊥, ⊥) = ⊥ :=
  Subtype.ext <| by
    rw [coe_juxtapose_apply]
    exact Finpartition.juxtapose_bot (Finpartition.disjoint_of_forall_lt hst)

/-- Ordered juxtaposition preserves binary meets in `NoncrossingPartition (s ∪ t)`. -/
@[simp]
theorem juxtapose_inf (hst : ∀ x ∈ s, ∀ y ∈ t, x < y)
    (p q : NoncrossingPartition s × NoncrossingPartition t) :
    juxtapose hst (p ⊓ q) = juxtapose hst p ⊓ juxtapose hst q :=
  Subtype.ext <| by
    simp only [coe_juxtapose_apply, coe_inf, Prod.fst_inf, Prod.snd_inf]
    exact Finpartition.juxtapose_inf (Finpartition.disjoint_of_forall_lt hst)
      p.1.1 q.1.1 p.2.1 q.2.1

/-- Order isomorphism identifying `NoncrossingPartition s × NoncrossingPartition t` with the lower
interval `Set.Iic (juxtapose hst (⊤, ⊤))` in `NoncrossingPartition (s ∪ t)`. -/
def juxtaposeIicOrderIso (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    NoncrossingPartition s × NoncrossingPartition t ≃o Set.Iic (juxtapose hst (⊤, ⊤)) where
  toFun p := ⟨juxtapose hst p, (juxtapose hst).monotone (le_top : p ≤ (⊤, ⊤))⟩
  invFun ρ := (⟨ρ.1.1.restrict subset_union_left, ρ.1.2.restrict subset_union_left⟩,
    ⟨ρ.1.1.restrict subset_union_right, ρ.1.2.restrict subset_union_right⟩)
  left_inv p := Prod.ext
    (Subtype.ext (Finpartition.restrict_juxtapose_left
      (Finpartition.disjoint_of_forall_lt hst) p.1.1 p.2.1))
    (Subtype.ext (Finpartition.restrict_juxtapose_right
      (Finpartition.disjoint_of_forall_lt hst) p.1.1 p.2.1))
  right_inv ρ := Subtype.ext <| Subtype.ext <|
    Finpartition.juxtapose_restrict_of_le_top (Finpartition.disjoint_of_forall_lt hst)
      (Subtype.coe_le_coe.2 (Set.mem_Iic.1 ρ.2 : ρ.1 ≤ juxtapose hst (⊤, ⊤)))
  map_rel_iff' := (juxtapose hst).map_rel_iff

/-- Underlying value of `juxtaposeIicOrderIso hst p` in `NoncrossingPartition (s ∪ t)`. -/
@[simp]
theorem coe_juxtaposeIicOrderIso_apply (hst : ∀ x ∈ s, ∀ y ∈ t, x < y)
    (p : NoncrossingPartition s × NoncrossingPartition t) :
    (juxtaposeIicOrderIso hst p).1 = juxtapose hst p := (rfl)

/-- Inverse formula for `juxtaposeIicOrderIso hst` via block restrictions to `s` and `t`. -/
@[simp]
theorem juxtaposeIicOrderIso_symm_apply (hst : ∀ x ∈ s, ∀ y ∈ t, x < y)
    (ρ : Set.Iic (juxtapose hst (⊤, ⊤))) :
    (juxtaposeIicOrderIso hst).symm ρ =
      (⟨ρ.1.1.restrict subset_union_left, ρ.1.2.restrict subset_union_left⟩,
        ⟨ρ.1.1.restrict subset_union_right, ρ.1.2.restrict subset_union_right⟩) := (rfl)

/-- Ordered juxtaposition preserves binary joins in `NoncrossingPartition (s ∪ t)` because its
image `Set.Iic (juxtapose hst (⊤, ⊤))` is downward closed. -/
@[simp]
theorem juxtapose_sup (hst : ∀ x ∈ s, ∀ y ∈ t, x < y)
    (p q : NoncrossingPartition s × NoncrossingPartition t) :
    juxtapose hst (p ⊔ q) = juxtapose hst p ⊔ juxtapose hst q := by
  refine le_antisymm ?_
    (sup_le ((juxtapose hst).monotone le_sup_left) ((juxtapose hst).monotone le_sup_right))
  let u' : Set.Iic (juxtapose hst (⊤, ⊤)) :=
    ⟨juxtapose hst p ⊔ juxtapose hst q,
      sup_le ((juxtapose hst).monotone (le_top : p ≤ (⊤, ⊤)))
        ((juxtapose hst).monotone (le_top : q ≤ (⊤, ⊤)))⟩
  have hp : p ≤ (juxtaposeIicOrderIso hst).symm u' :=
    (juxtaposeIicOrderIso hst).le_symm_apply.2 (Subtype.mk_le_mk.2 le_sup_left)
  have hq : q ≤ (juxtaposeIicOrderIso hst).symm u' :=
    (juxtaposeIicOrderIso hst).le_symm_apply.2 (Subtype.mk_le_mk.2 le_sup_right)
  exact Subtype.mk_le_mk.1 ((juxtaposeIicOrderIso hst).le_symm_apply.1 (sup_le hp hq))

/-- Whenever both `s` and `t` are nonempty with `s < t`, `juxtapose hst (⊤, ⊤)` has two blocks and
is strictly finer than `⊤ : NoncrossingPartition (s ∪ t)`. -/
theorem juxtapose_top_ne_top (hst : ∀ x ∈ s, ∀ y ∈ t, x < y)
    (hs : s.Nonempty) (ht : t.Nonempty) :
    juxtapose hst (⊤, ⊤) ≠ ⊤ := fun h ↦ by
  have hc := congrArg (fun π : NoncrossingPartition (s ∪ t) ↦ #π.1.parts) h
  simp only [card_parts_juxtapose, coe_top, Finpartition.parts_top hs.ne_empty,
    Finpartition.parts_top ht.ne_empty, Finpartition.parts_top (hs.mono subset_union_left).ne_empty,
    card_singleton] at hc
  omega

/-- Non-vacuity and non-tautology witness on `Fin 2`: on `{0} < {1}`, ordered juxtaposition of
`(⊤, ⊤)` is strictly below `⊤ : NoncrossingPartition ({0} ∪ {1})`. -/
theorem exists_juxtapose_top_ne_top_fin_two :
    ∃ (s t : Finset (Fin 2)) (hst : ∀ x ∈ s, ∀ y ∈ t, x < y),
      juxtapose hst (⊤, ⊤) ≠ (⊤ : NoncrossingPartition (s ∪ t)) :=
  ⟨{0}, {1}, fun _ hx _ hy ↦ by rw [mem_singleton.1 hx, mem_singleton.1 hy]; decide,
    juxtapose_top_ne_top _ (singleton_nonempty 0) (singleton_nonempty 1)⟩

end Juxtapose

/-! ### General Kreweras duality and Narayana symmetry over arbitrary linear orders -/

section KrewerasDuality
variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- On any finite subset `s` of a linear order, the Kreweras complement reverses and reflects the
refinement order in both directions. -/
@[simp, grind =]
theorem kreweras_le_kreweras_iff_of_finset {π σ : NoncrossingPartition s} :
    kreweras π ≤ kreweras σ ↔ σ ≤ π := by
  rw [← (finOrderIso s).symm.le_iff_le, ← kreweras_finOrderIso_symm, ← kreweras_finOrderIso_symm,
    kreweras_le_kreweras_iff, (finOrderIso s).symm.le_iff_le]

/-- On any finite subset `s` of a linear order, the Kreweras complement `NC(s) → NC(s)` is
bijective. -/
theorem kreweras_bijective_of_finset :
    Function.Bijective (kreweras : NoncrossingPartition s → NoncrossingPartition s) := by
  refine ⟨fun _ _ h ↦ le_antisymm (kreweras_le_kreweras_iff_of_finset.1 h.ge)
    (kreweras_le_kreweras_iff_of_finset.1 h.le), fun σ ↦ ?_⟩
  obtain ⟨π₀, hπ₀⟩ := kreweras_bijective.2 ((finOrderIso s).symm σ)
  exact ⟨finOrderIso s π₀, by rw [kreweras_finOrderIso, hπ₀, OrderIso.apply_symm_apply]⟩

/-- On any finite subset `s` of a linear order, the Kreweras complement is injective. -/
@[simp]
theorem kreweras_inj_of_finset {π σ : NoncrossingPartition s} :
    kreweras π = kreweras σ ↔ π = σ := kreweras_bijective_of_finset.1.eq_iff

variable (s) in
/-- The Kreweras complement on an arbitrary finite subset `s` of a linear order, bundled as an
order isomorphism `NoncrossingPartition s ≃o (NoncrossingPartition s)ᵒᵈ`. -/
noncomputable def krewerasOrderIsoOfFinset :
    NoncrossingPartition s ≃o (NoncrossingPartition s)ᵒᵈ where
  toFun π := OrderDual.toDual (kreweras π)
  invFun σ :=
    finOrderIso s ((krewerasOrderIso #s).symm (OrderDual.toDual
      ((finOrderIso s).symm (OrderDual.ofDual σ))))
  left_inv π := by
    change finOrderIso s ((krewerasOrderIso #s).symm
      (OrderDual.toDual ((finOrderIso s).symm (kreweras π)))) = π
    rw [← kreweras_finOrderIso_symm, ← krewerasOrderIso_apply, OrderIso.symm_apply_apply,
      OrderIso.apply_symm_apply]
  right_inv σ := OrderDual.ofDual.injective <| by
    change kreweras (finOrderIso s ((krewerasOrderIso #s).symm
      (OrderDual.toDual ((finOrderIso s).symm (OrderDual.ofDual σ))))) = OrderDual.ofDual σ
    have h : kreweras ((krewerasOrderIso #s).symm
        (OrderDual.toDual ((finOrderIso s).symm (OrderDual.ofDual σ)))) =
        (finOrderIso s).symm (OrderDual.ofDual σ) := by
      simpa only [krewerasOrderIso_apply, OrderDual.ofDual_toDual] using
        congrArg OrderDual.ofDual ((krewerasOrderIso #s).apply_symm_apply
          (OrderDual.toDual ((finOrderIso s).symm (OrderDual.ofDual σ))))
    rw [kreweras_finOrderIso, h, OrderIso.apply_symm_apply]
  map_rel_iff' := kreweras_le_kreweras_iff_of_finset

/-- Application formula for `krewerasOrderIsoOfFinset s`. -/
@[simp]
theorem krewerasOrderIsoOfFinset_apply (π : NoncrossingPartition s) :
    krewerasOrderIsoOfFinset s π = OrderDual.toDual (kreweras π) := (rfl)

/-- Applying `kreweras` after `(krewerasOrderIsoOfFinset s).symm` recovers `ofDual σ`. -/
@[simp]
theorem kreweras_krewerasOrderIsoOfFinset_symm_apply (σ : (NoncrossingPartition s)ᵒᵈ) :
    kreweras ((krewerasOrderIsoOfFinset s).symm σ) = OrderDual.ofDual σ :=
  congrArg OrderDual.ofDual ((krewerasOrderIsoOfFinset s).apply_symm_apply σ)

/-- On any finite subset `s` of a linear order, the Kreweras complement turns joins into meets. -/
@[simp]
theorem kreweras_sup_of_finset (π σ : NoncrossingPartition s) :
    kreweras (π ⊔ σ) = kreweras π ⊓ kreweras σ :=
  congrArg OrderDual.ofDual ((krewerasOrderIsoOfFinset s).map_sup π σ)

/-- On any finite subset `s` of a linear order, the Kreweras complement turns meets into joins. -/
@[simp]
theorem kreweras_inf_of_finset (π σ : NoncrossingPartition s) :
    kreweras (π ⊓ σ) = kreweras π ⊔ kreweras σ :=
  congrArg OrderDual.ofDual ((krewerasOrderIsoOfFinset s).map_inf π σ)

/-- On any finite subset `s` of a linear order, every noncrossing partition joins with its
Kreweras complement to `⊤`. -/
@[simp]
theorem sup_kreweras_eq_top_of_finset (π : NoncrossingPartition s) :
    π ⊔ kreweras π = ⊤ := by
  apply (finOrderIso s).symm.injective
  rw [OrderIso.map_sup, OrderIso.map_top, ← kreweras_finOrderIso_symm, sup_kreweras_eq_top]

/-- Upper-interval Möbius duality on `NoncrossingPartition s` for any finite subset `s` of a linear
order: `μ(π, ⊤) = μ(⊥, K(π))`. -/
theorem mu_top_eq_mu_bot_kreweras_of_finset {𝕜 : Type*} [Ring 𝕜] (π : NoncrossingPartition s) :
    mu 𝕜 π ⊤ = mu 𝕜 ⊥ (kreweras π) := by
  simpa only [krewerasOrderIsoOfFinset_apply, kreweras_top, mu_toDual] using
    (OrderIso.mu_map (𝕜 := 𝕜) (krewerasOrderIsoOfFinset s) π ⊤).symm

/-- Blockwise upper-interval Möbius formula on `NoncrossingPartition s` for any finite subset `s`
of a linear order: `μ(π, ⊤) = ∏_{B ∈ K(π)} (-1)^(|B| - 1) C_{|B| - 1}`. -/
theorem mu_top_eq_prod_kreweras_of_finset {𝕜 : Type*} [CommRing 𝕜] (π : NoncrossingPartition s) :
    mu 𝕜 π ⊤ = ∏ B ∈ (kreweras π).1.parts, (-1) ^ (#B - 1) * (catalan (#B - 1) : 𝕜) := by
  rw [mu_top_eq_mu_bot_kreweras_of_finset, mu_bot_eq_prod]

/-- Narayana level-set symmetry over any nonempty finite subset `s` of a linear order: whenever
`k + l = #s + 1`, the number of noncrossing partitions of `s` with `k` blocks equals the number
with `l` blocks. -/
theorem card_filter_card_parts_eq_symm (hs : s.Nonempty) {k l : ℕ} (hk : k + l = #s + 1) :
    #{π : NoncrossingPartition s | #π.1.parts = k} =
      #{π : NoncrossingPartition s | #π.1.parts = l} := by
  refine card_bij (fun π _ ↦ kreweras π) (fun π hπ ↦ ?_)
    (fun _ _ _ _ h ↦ kreweras_inj_of_finset.1 h) (fun σ hσ ↦ ?_)
  · rw [mem_filter] at hπ ⊢
    have hsum := card_parts_add_card_parts_kreweras π hs
    exact ⟨mem_univ _, by omega⟩
  · obtain ⟨π, rfl⟩ := kreweras_bijective_of_finset.2 σ
    rw [mem_filter] at hσ
    have hsum := card_parts_add_card_parts_kreweras π hs
    exact ⟨π, mem_filter.2 ⟨mem_univ _, by omega⟩, rfl⟩

end KrewerasDuality

/-! ### Speicher's upper-interval and closed-interval decompositions -/

section SpeicherInterval
variable {α : Type*} [LinearOrder α] {s : Finset α}

private noncomputable def iciDualOrderIsoIicKreweras (π : NoncrossingPartition s) :
    (Set.Ici π)ᵒᵈ ≃o Set.Iic (kreweras π) where
  toFun τ := ⟨kreweras (OrderDual.ofDual τ).1, kreweras_antitone (OrderDual.ofDual τ).2⟩
  invFun σ := OrderDual.toDual
    ⟨(krewerasOrderIsoOfFinset s).symm (OrderDual.toDual σ.1), by
      change π ≤ (krewerasOrderIsoOfFinset s).symm (OrderDual.toDual σ.1)
      rw [← kreweras_le_kreweras_iff_of_finset, kreweras_krewerasOrderIsoOfFinset_symm_apply]
      exact σ.2⟩
  left_inv τ := OrderDual.ofDual.injective <| Subtype.ext <| by
    change (krewerasOrderIsoOfFinset s).symm
      (OrderDual.toDual (kreweras (OrderDual.ofDual τ).1)) = (OrderDual.ofDual τ).1
    rw [← krewerasOrderIsoOfFinset_apply, OrderIso.symm_apply_apply]
  right_inv σ := Subtype.ext (kreweras_krewerasOrderIsoOfFinset_symm_apply (OrderDual.toDual σ.1))
  map_rel_iff' {τ₁ τ₂} := by
    change kreweras (OrderDual.ofDual τ₁).1 ≤ kreweras (OrderDual.ofDual τ₂).1 ↔ τ₁ ≤ τ₂
    exact kreweras_le_kreweras_iff_of_finset

/-- Dual upper-interval factorization `[π, 1_s]ᵒᵈ ≃o ∏_{C ∈ K(π)} NC(C)` obtained by composing the
Kreweras anti-automorphism `[π, 1_s]ᵒᵈ ≃o [0_s, K(π)]` with lower-interval blockwise restriction. -/
noncomputable def iciOrderIso (π : NoncrossingPartition s) :
    (Set.Ici π)ᵒᵈ ≃o ((C : (kreweras π).1.parts) → NoncrossingPartition C.1) :=
  (iciDualOrderIsoIicKreweras π).trans (kreweras π).iicOrderIso

/-- Componentwise underlying-partition formula for `iciOrderIso π`. -/
@[simp]
theorem coe_iciOrderIso_apply (π : NoncrossingPartition s) (τ : (Set.Ici π)ᵒᵈ)
    (C : (kreweras π).1.parts) :
    ((iciOrderIso π τ C : NoncrossingPartition C.1) : Finpartition C.1) =
      (kreweras (OrderDual.ofDual τ).1).1.restrict ((kreweras π).1.le C.2) :=
  coe_iicOrderIso_apply (kreweras π) (iciDualOrderIsoIicKreweras π τ) C

private def piOrderIsoCongrRight {ι : Type*} {P Q : ι → Type*}
    [∀ i, Preorder (P i)] [∀ i, Preorder (Q i)] (e : ∀ i, P i ≃o Q i) :
    (∀ i, P i) ≃o (∀ i, Q i) :=
  { toFun := fun f i ↦ e i (f i), invFun := fun g i ↦ (e i).symm (g i),
    left_inv := fun _ ↦ funext fun i ↦ (e i).symm_apply_apply _,
    right_inv := fun _ ↦ funext fun i ↦ (e i).apply_symm_apply _,
    map_rel_iff' := forall_congr' fun i ↦ (e i).map_rel_iff }

private def piDualOrderIso {ι : Type*} {P : ι → Type*} [∀ i, Preorder (P i)] :
    ((i : ι) → P i)ᵒᵈ ≃o ((i : ι) → (P i)ᵒᵈ) :=
  { toFun := fun f i ↦ OrderDual.toDual (OrderDual.ofDual f i),
    invFun := fun g ↦ OrderDual.toDual fun i ↦ OrderDual.ofDual (g i),
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Upper-interval factorization `[π, 1_s] ≃o ∏_{C ∈ K(π)} NC(C)ᵒᵈ`. -/
noncomputable def iciOrderIsoDual (π : NoncrossingPartition s) :
    Set.Ici π ≃o ((C : (kreweras π).1.parts) → (NoncrossingPartition C.1)ᵒᵈ) :=
  (iciOrderIso π).dual.trans piDualOrderIso

/-- Componentwise evaluation formula for `iciOrderIsoDual π`. -/
@[simp]
theorem iciOrderIsoDual_apply (π : NoncrossingPartition s) (τ : Set.Ici π)
    (C : (kreweras π).1.parts) :
    iciOrderIsoDual π τ C = OrderDual.toDual (iciOrderIso π (OrderDual.toDual τ) C) := (rfl)

/-- Closed-interval restriction isomorphism `[σ, π] ≃o ∏_{B ∈ π} [σ|_B, 1_B]` for `σ ≤ π` in
`NoncrossingPartition s`. -/
noncomputable def iccOrderIsoIci {σ π : NoncrossingPartition s} (h : σ ≤ π) :
    Set.Icc σ π ≃o ((B : π.1.parts) → Set.Ici (π.iicOrderIso ⟨σ, h⟩ B)) where
  toFun τ B := ⟨π.iicOrderIso ⟨τ.1, τ.2.2⟩ B,
    (π.iicOrderIso.map_rel_iff (a := ⟨σ, h⟩) (b := ⟨τ.1, τ.2.2⟩)).2 τ.2.1 B⟩
  invFun g := ⟨(π.iicOrderIso.symm fun B ↦ (g B).1).1,
    ⟨Subtype.mk_le_mk.1 (π.iicOrderIso.le_symm_apply.2 fun B ↦ (g B).2),
      (π.iicOrderIso.symm fun B ↦ (g B).1).2⟩⟩
  left_inv τ := by
    apply Subtype.ext
    change (π.iicOrderIso.symm (π.iicOrderIso ⟨τ.1, τ.2.2⟩)).1 = τ.1
    exact congrArg Subtype.val (π.iicOrderIso.symm_apply_apply ⟨τ.1, τ.2.2⟩)
  right_inv g := funext fun B ↦ Subtype.ext
    (congrFun (π.iicOrderIso.apply_symm_apply fun B' ↦ (g B').1) B)
  map_rel_iff' {τ₁ τ₂} := π.iicOrderIso.map_rel_iff (a := ⟨τ₁.1, τ₁.2.2⟩) (b := ⟨τ₂.1, τ₂.2.2⟩)

/-- Componentwise evaluation formula for `iccOrderIsoIci h`. -/
@[simp]
theorem coe_iccOrderIsoIci_apply {σ π : NoncrossingPartition s} (h : σ ≤ π)
    (τ : Set.Icc σ π) (B : π.1.parts) :
    (iccOrderIsoIci h τ B).1 = π.iicOrderIso ⟨τ.1, τ.2.2⟩ B := (rfl)

/-- Speicher's closed-interval factorization into dual full noncrossing partition lattices:
`[σ, π] ≃o ∏_{B ∈ π} ∏_{C ∈ K_B(σ|_B)} NC(C)ᵒᵈ`. -/
noncomputable def iccOrderIsoProdDual {σ π : NoncrossingPartition s} (h : σ ≤ π) :
    Set.Icc σ π ≃o
      ((B : π.1.parts) →
        (C : (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts) → (NoncrossingPartition C.1)ᵒᵈ) :=
  (iccOrderIsoIci h).trans (piOrderIsoCongrRight fun B ↦ iciOrderIsoDual (π.iicOrderIso ⟨σ, h⟩ B))

/-- Componentwise evaluation formula for `iccOrderIsoProdDual h`. -/
@[simp]
theorem iccOrderIsoProdDual_apply {σ π : NoncrossingPartition s} (h : σ ≤ π)
    (τ : Set.Icc σ π) (B : π.1.parts) :
    iccOrderIsoProdDual h τ B =
      iciOrderIsoDual (π.iicOrderIso ⟨σ, h⟩ B) (iccOrderIsoIci h τ B) := (rfl)

/-- Dual closed-interval factorization into full noncrossing partition lattices:
`[σ, π]ᵒᵈ ≃o ∏_{B ∈ π} ∏_{C ∈ K_B(σ|_B)} NC(C)`. -/
noncomputable def iccOrderIsoProd {σ π : NoncrossingPartition s} (h : σ ≤ π) :
    (Set.Icc σ π)ᵒᵈ ≃o
      ((B : π.1.parts) →
        (C : (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts) → NoncrossingPartition C.1) :=
  (iccOrderIsoProdDual h).dual.trans
    (piDualOrderIso.trans (piOrderIsoCongrRight fun _ ↦ piDualOrderIso))

/-- Componentwise evaluation formula for `iccOrderIsoProd h`. -/
@[simp]
theorem iccOrderIsoProd_apply {σ π : NoncrossingPartition s} (h : σ ≤ π)
    (τ : (Set.Icc σ π)ᵒᵈ) (B : π.1.parts)
    (C : (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts) :
    iccOrderIsoProd h τ B C =
      OrderDual.ofDual (iccOrderIsoProdDual h (OrderDual.ofDual τ) B C) := (rfl)

private noncomputable def prodKrewerasOrderIso {σ π : NoncrossingPartition s} (h : σ ≤ π) :
    ((B : π.1.parts) →
      (C : (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts) → (NoncrossingPartition C.1)ᵒᵈ) ≃o
    ((B : π.1.parts) →
      (C : (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts) → NoncrossingPartition C.1) :=
  piOrderIsoCongrRight fun B ↦
    piOrderIsoCongrRight (ι := (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts)
      fun C ↦ (krewerasOrderIsoOfFinset C.1).symm

/-- Explicit self-duality `[σ, π] ≃o [σ, π]ᵒᵈ` of every closed interval `σ ≤ π` in
`NoncrossingPartition s`, constructed by applying `krewerasOrderIsoOfFinset C.1` on each factor
`NC(C)` of Speicher's decomposition. -/
noncomputable def iccSelfDualOrderIso {σ π : NoncrossingPartition s} (h : σ ≤ π) :
    Set.Icc σ π ≃o (Set.Icc σ π)ᵒᵈ :=
  (iccOrderIsoProdDual h).trans ((prodKrewerasOrderIso h).trans (iccOrderIsoProd h).symm)

/-- Componentwise action of `iccSelfDualOrderIso h` in Speicher's product coordinates. -/
theorem iccOrderIsoProd_iccSelfDualOrderIso_apply {σ π : NoncrossingPartition s} (h : σ ≤ π)
    (τ : Set.Icc σ π) (B : π.1.parts) (C : (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts) :
    iccOrderIsoProd h (iccSelfDualOrderIso h τ) B C =
      (krewerasOrderIsoOfFinset C.1).symm (iccOrderIsoProdDual h τ B C) := by
  change (iccOrderIsoProd h ((iccOrderIsoProd h).symm _)) B C = _
  rw [OrderIso.apply_symm_apply]; rfl

end SpeicherInterval

/-! ### Closed-interval Catalan cardinality and two-variable Möbius function -/

section IntervalCardMobius

private theorem mu_icc_val {𝕜 β : Type*} [Ring 𝕜] [PartialOrder β] [LocallyFiniteOrder β]
    [DecidableEq β] {a b : β} [LocallyFiniteOrder (Set.Icc a b)] [DecidableEq (Set.Icc a b)]
    (u v : Set.Icc a b) : mu 𝕜 u v = mu 𝕜 u.1 v.1 := by
  induction hn : #(Icc u v) using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases huv : u = v
    · subst huv; simp
    rw [mu_eq_neg_sum_Ico_of_ne huv, mu_eq_neg_sum_Ico_of_ne (Subtype.coe_injective.ne huv)]
    congr 1
    refine sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ mem_Ico.2 ⟨(mem_Ico.1 hx).1, (mem_Ico.1 hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hx' := mem_Ico.1 hx
      exact ⟨⟨x, ⟨u.2.1.trans hx'.1, hx'.2.le.trans v.2.2⟩⟩, mem_Ico.2 hx', rfl⟩
    · have hx' := mem_Ico.1 hx
      exact ih _ (hn ▸ card_lt_card (Icc_ssubset_Icc_right (hx'.1.trans hx'.2.le) le_rfl hx'.2))
        x rfl

private theorem mu_pi_bot {𝕜 ι : Type*} [CommRing 𝕜] [Fintype ι] [DecidableEq ι] {P : ι → Type*}
    [∀ i, PartialOrder (P i)] [∀ i, OrderBot (P i)] [∀ i, LocallyFiniteOrder (P i)]
    [∀ i, DecidableEq (P i)] [DecidableEq (∀ i, P i)] (y : ∀ i, P i) :
    mu 𝕜 (⊥ : ∀ i, P i) y = ∏ i, mu 𝕜 ⊥ (y i) := by
  let f : (∀ i, P i) → 𝕜 := fun x ↦ ∏ i, mu 𝕜 ⊥ (x i)
  let g : (∀ i, P i) → 𝕜 := fun x ↦ if ⊥ = x then 1 else 0
  have hg (x : ∀ i, P i) : g x = ∑ z ∈ Icc ⊥ x, f z := by
    have hprod : ∏ i : ι, ∑ z_i ∈ Icc ⊥ (x i), mu 𝕜 ⊥ z_i = ∑ z ∈ Icc ⊥ x, f z :=
      prod_univ_sum (fun i ↦ Icc ⊥ (x i)) fun i z_i ↦ mu 𝕜 ⊥ z_i
    rw [← hprod]
    simp_rw [sum_Icc_mu_right]
    by_cases hx : ⊥ = x
    · subst hx; simp [g]
    · obtain ⟨i, hi⟩ : ∃ i, (⊥ : P i) ≠ x i := by by_contra! h; exact hx (funext h)
      simpa [g, hx] using (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  have hinv := moebius_inversion_bot f g (fun x ↦ by rw [← Icc_bot]; exact hg x) y
  rw [← Icc_bot] at hinv
  refine (hinv.trans ?_).symm
  rw [sum_eq_single ⊥]
  · simp [g]
  · intro _ _ hz; simp [g, Ne.symm hz]
  · exact fun h ↦ absurd (mem_Icc.2 ⟨le_rfl, bot_le⟩) h

variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- Exact Catalan product formula for the cardinality of any closed interval `[σ, π]` (`σ ≤ π`) in
`NoncrossingPartition s`. -/
theorem card_Icc_eq_prod {σ π : NoncrossingPartition s} (h : σ ≤ π) :
    #(Icc σ π) = ∏ B ∈ π.1.parts.attach,
      ∏ C ∈ (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts, catalan #C := by
  rw [show #(Icc σ π) = Fintype.card (Set.Icc σ π) from
      (Fintype.card_ofFinset (Icc σ π) fun _ ↦ mem_Icc.trans Set.mem_Icc.symm).symm,
    ← Fintype.card_orderDual, Fintype.card_congr (iccOrderIsoProd h).toEquiv,
    Fintype.card_pi, ← univ_eq_attach]
  refine prod_congr rfl fun B _ ↦ ?_
  rw [Fintype.card_pi, ← prod_coe_sort (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts]
  exact prod_congr rfl fun C _ ↦ card_eq_catalan C.1

/-- Complete two-variable Möbius function formula on `NoncrossingPartition s`: for `σ ≤ π` and any
commutative ring `𝕜`, `μ(σ, π) = ∏_{B ∈ π} ∏_{C ∈ K_B(σ|_B)} (-1)^(|C| - 1) C_{|C| - 1}`. -/
theorem mu_eq_prod_of_le {𝕜 : Type*} [CommRing 𝕜] {σ π : NoncrossingPartition s} (h : σ ≤ π) :
    mu 𝕜 σ π = ∏ B ∈ π.1.parts.attach, ∏ C ∈ (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts,
      (-1) ^ (#C - 1) * (catalan (#C - 1) : 𝕜) := by
  classical
  let bIcc : Set.Icc σ π := ⟨σ, le_rfl, h⟩
  let tIcc : Set.Icc σ π := ⟨π, h, le_rfl⟩
  let e := iccOrderIsoProd h
  have hbot : e (OrderDual.toDual tIcc) = ⊥ := eq_bot_iff.2 <| by
    rw [← e.apply_symm_apply ⊥, e.map_rel_iff]; exact (OrderDual.ofDual (e.symm ⊥)).2.2
  have htop : e (OrderDual.toDual bIcc) = ⊤ := eq_top_iff.2 <| by
    rw [← e.apply_symm_apply ⊤, e.map_rel_iff]; exact (OrderDual.ofDual (e.symm ⊤)).2.1
  calc mu 𝕜 σ π
      = mu 𝕜 bIcc tIcc := (mu_icc_val bIcc tIcc).symm
    _ = mu 𝕜 (OrderDual.toDual tIcc) (OrderDual.toDual bIcc) := (mu_toDual 𝕜 tIcc bIcc).symm
    _ = mu 𝕜 (e (OrderDual.toDual tIcc)) (e (OrderDual.toDual bIcc)) := (e.mu_map _ _).symm
    _ = mu 𝕜 ⊥ ⊤ := by rw [hbot, htop]
    _ = ∏ B : π.1.parts,
          mu 𝕜 (⊥ : (C : (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts) → NoncrossingPartition C.1)
            ⊤ := mu_pi_bot ⊤
    _ = ∏ B : π.1.parts, ∏ C : (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts,
          mu 𝕜 (⊥ : NoncrossingPartition C.1) ⊤ :=
        prod_congr rfl fun _ _ ↦ mu_pi_bot ⊤
    _ = ∏ B ∈ π.1.parts.attach,
          ∏ C ∈ (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts,
            (-1) ^ (#C - 1) * (catalan (#C - 1) : 𝕜) := by
        rw [← univ_eq_attach]
        refine prod_congr rfl fun B _ ↦ ?_
        rw [← prod_coe_sort (kreweras (π.iicOrderIso ⟨σ, h⟩ B)).1.parts]
        exact prod_congr rfl fun C _ ↦ mu_bot_top C.1

end IntervalCardMobius

end PaperLib.NoncrossingPartition
