module

public import PaperLib.Combinatorics.Hypergraph.EdgeCoverNum
public import PaperLib.InformationTheory.IndexCoding.Pliable

import Mathlib.Tactic.FinCases

/-!
# VP Coding Hypergraphs and Edge-Cover Equivalence

This module constructs the **coding hypergraph** `InformationTheory.vpCodingHypergraph U α`
associated to a receiver collection `U` over an alphabet `α`, whose vertices are all message
realizations `Fin m → α` and whose hyperedges are the inclusion-maximal VP-valid fibers
(`Maximal (IsVPValidFiber U)`), and establishes its equivalence with minimum broadcast sizes and
VP coding rates:

1. **Coding hypergraph construction and Sperner property** (`InformationTheory.vpCodingHypergraph`,
   `InformationTheory.isVPValidFiber_singleton`,
   `InformationTheory.exists_mem_vpCodingHypergraph_edgeSet_superset`,
   `InformationTheory.isAntichain_vpCodingHypergraph_edgeSet`,
   `InformationTheory.vpCodingHypergraph_isEdgeCover_edgeSet`,
   `InformationTheory.vpCodingHypergraph_edgeCoverNum_lt_top`):
   absence of isolated vertices, finiteness of the edge-cover number, and the antichain (Sperner)
   property of maximal valid fibers.
2. **Covering-number equivalence for VP codes**
   (`InformationTheory.vpMinSize_le_iff_edgeCoverNum_le`,
   `InformationTheory.coe_vpMinSize_eq_edgeCoverNum`,
   `InformationTheory.vpRate_eq_toNat_edgeCoverNum`):
   conversion of finite edge covers and ordered hyperedge lists (assigning each realization to
   the first covering hyperedge) into VP encodings, extension of VP encoding fibers to hyperedges,
   and the exact identity `(vpMinSize U k : ℕ∞) = (vpCodingHypergraph U (Fin k)).edgeCoverNum`
   and corresponding rate formula.
3. **Non-vacuity and boundary witnesses**
   (`InformationTheory.vpCodingHypergraph_empty_edgeCoverNum`,
   `InformationTheory.vpCodingHypergraph_singletonReceivers_two_edgeCoverNum`):
   exact evaluations for the empty receiver set (`edgeCoverNum = 1`) and `singletonReceivers 2`
   over `Fin 2` (`edgeCoverNum = 2`).

## Main declarations

- `InformationTheory.vpCodingHypergraph`, `InformationTheory.vpCodingHypergraph_def`,
  `InformationTheory.vpCodingHypergraph_vertexSet`, `InformationTheory.vpCodingHypergraph_edgeSet`,
  `InformationTheory.mem_vpCodingHypergraph_edgeSet_iff`,
  `InformationTheory.isVPValidFiber_of_mem_vpCodingHypergraph_edgeSet`,
  `InformationTheory.isAntichain_vpCodingHypergraph_edgeSet`
- `InformationTheory.isVPValidFiber_singleton`,
  `InformationTheory.exists_mem_vpCodingHypergraph_edgeSet_superset`,
  `InformationTheory.sUnion_edgeSet_vpCodingHypergraph`,
  `InformationTheory.vpCodingHypergraph_isEdgeCover_edgeSet`,
  `InformationTheory.vpCodingHypergraph_edgeCoverNum_lt_top`
- `InformationTheory.isVPEncoding_of_vpCodingHypergraph_listCover`,
  `InformationTheory.exists_isVPEncoding_of_vpCodingHypergraph_isEdgeCover`,
  `InformationTheory.IsVPEncoding.exists_vpCodingHypergraph_isEdgeCover`,
  `InformationTheory.vpMinSize_le_iff_edgeCoverNum_le`,
  `InformationTheory.coe_vpMinSize_eq_edgeCoverNum`,
  `InformationTheory.vpRate_eq_toNat_edgeCoverNum`
- `InformationTheory.vpCodingHypergraph_empty_edgeCoverNum`,
  `InformationTheory.vpCodingHypergraph_singletonReceivers_two_edgeCoverNum`
-/

@[expose] public section

open Finset Function Hypergraph

namespace InformationTheory

/-! ### 1. Coding hypergraph and maximal VP-valid fibers -/

section CodingHypergraph

/-- The **VP coding hypergraph** `vpCodingHypergraph U α` on message realizations `Fin m → α`,
whose vertex set is `Set.univ` and whose hyperedges are the inclusion-maximal VP-valid fibers
for `U`. -/
def vpCodingHypergraph {m : ℕ} (U : Finset (Finset (Fin m))) (α : Type*) :
    Hypergraph (Fin m → α) where
  vertexSet := Set.univ
  edgeSet := {S : Set (Fin m → α) | Maximal (IsVPValidFiber U) S}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `InformationTheory.vpCodingHypergraph`. -/
lemma vpCodingHypergraph_def {m : ℕ} (U : Finset (Finset (Fin m))) (α : Type*) :
    vpCodingHypergraph U α =
      { vertexSet := Set.univ
        edgeSet := {S : Set (Fin m → α) | Maximal (IsVPValidFiber U) S}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `vpCodingHypergraph U α` is `Set.univ`. -/
@[simp] theorem vpCodingHypergraph_vertexSet {m : ℕ} (U : Finset (Finset (Fin m))) (α : Type*) :
    V(vpCodingHypergraph U α) = Set.univ := rfl

/-- The hyperedge set of `vpCodingHypergraph U α`. -/
theorem vpCodingHypergraph_edgeSet {m : ℕ} (U : Finset (Finset (Fin m))) (α : Type*) :
    E(vpCodingHypergraph U α) = {S : Set (Fin m → α) | Maximal (IsVPValidFiber U) S} := rfl

/-- Membership characterization for `E(vpCodingHypergraph U α)`. -/
@[simp, grind =] theorem mem_vpCodingHypergraph_edgeSet_iff {m : ℕ}
    {U : Finset (Finset (Fin m))} {α : Type*} {S : Set (Fin m → α)} :
    S ∈ E(vpCodingHypergraph U α) ↔ Maximal (IsVPValidFiber U) S := .rfl

/-- Hyperedges of `vpCodingHypergraph U α` are VP-valid fibers for `U`. -/
theorem isVPValidFiber_of_mem_vpCodingHypergraph_edgeSet {m : ℕ}
    {U : Finset (Finset (Fin m))} {α : Type*} {S : Set (Fin m → α)}
    (hS : S ∈ E(vpCodingHypergraph U α)) : IsVPValidFiber U S :=
  hS.prop

/-- The hyperedges of `vpCodingHypergraph U α` form an inclusion antichain (Sperner family). -/
theorem isAntichain_vpCodingHypergraph_edgeSet {m : ℕ} (U : Finset (Finset (Fin m)))
    (α : Type*) : IsAntichain (· ⊆ ·) E(vpCodingHypergraph U α) :=
  fun _ ha _ hb hne hsub ↦ hne (le_antisymm hsub (ha.le_of_ge hb.prop hsub))

/-- For every proper receiver set `U`, every singleton `{x}` is a VP-valid fiber. -/
theorem isVPValidFiber_singleton {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) {α : Type*} (x : Fin m → α) :
    IsVPValidFiber U ({x} : Set (Fin m → α)) := by
  intro H hH _
  obtain ⟨i, hi⟩ := hU.exists_notMem hH
  refine ⟨i, hi, fun u hu v hv _ _ ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]

/-- Over a finite alphabet `α`, every VP-valid fiber is contained in some hyperedge of
`vpCodingHypergraph U α`. -/
theorem exists_mem_vpCodingHypergraph_edgeSet_superset {m : ℕ}
    {U : Finset (Finset (Fin m))} {α : Type*} [Finite α] {S : Set (Fin m → α)}
    (hS : IsVPValidFiber U S) :
    ∃ E ∈ E(vpCodingHypergraph U α), S ⊆ E := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S₀ : Finset (Fin m → α) := S.toFinset
  let 𝒯 : Finset (Finset (Fin m → α)) :=
    Finset.univ.filter fun T : Finset (Fin m → α) ↦
      S₀ ⊆ T ∧ IsVPValidFiber U (T : Set (Fin m → α))
  have hS₀_mem : S₀ ∈ 𝒯 := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Subset.rfl, ?_⟩
    simpa [S₀] using hS
  obtain ⟨E, hE𝒯, hEmax⟩ := 𝒯.exists_max_image Finset.card ⟨S₀, hS₀_mem⟩
  obtain ⟨-, hS₀E, hEvalid⟩ := Finset.mem_filter.mp hE𝒯
  refine ⟨(E : Set (Fin m → α)),
    mem_vpCodingHypergraph_edgeSet_iff.mpr ⟨hEvalid, fun T hT hET ↦ ?_⟩, ?_⟩
  · let T₀ : Finset (Fin m → α) := T.toFinset
    have hT₀_mem : T₀ ∈ 𝒯 := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hS₀E.trans fun x hx ↦ ?_, ?_⟩
      · exact Set.mem_toFinset.mpr (hET (Finset.mem_coe.mpr hx))
      · simpa [T₀] using hT
    have hET₀ : E ⊆ T₀ := fun x hx ↦ Set.mem_toFinset.mpr (hET (Finset.mem_coe.mpr hx))
    have hEq : E = T₀ := Finset.eq_of_subset_of_card_le hET₀ (hEmax T₀ hT₀_mem)
    intro x hx
    have hxT₀ : x ∈ T₀ := Set.mem_toFinset.mpr hx
    rw [← hEq] at hxT₀
    exact Finset.mem_coe.mpr hxT₀
  · intro x hx
    exact Finset.mem_coe.mpr (hS₀E (Set.mem_toFinset.mpr hx))

/-- Over a finite alphabet `α`, every proper receiver set yields a coding hypergraph with no
isolated vertices (`⋃₀ E(vpCodingHypergraph U α) = V(vpCodingHypergraph U α)`). -/
theorem sUnion_edgeSet_vpCodingHypergraph {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) (α : Type*) [Finite α] :
    ⋃₀ E(vpCodingHypergraph U α) = V(vpCodingHypergraph U α) := by
  refine Set.Subset.antisymm (vpCodingHypergraph U α).sUnion_edgeSet_subset_vertexSet ?_
  intro x _
  obtain ⟨E, hE, hxE⟩ :=
    exists_mem_vpCodingHypergraph_edgeSet_superset (isVPValidFiber_singleton hU x)
  exact Set.mem_sUnion_of_mem (hxE (Set.mem_singleton x)) hE

/-- Over a finite alphabet `α`, `E(vpCodingHypergraph U α)` is itself an edge cover when `U` is
proper. -/
theorem vpCodingHypergraph_isEdgeCover_edgeSet {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) (α : Type*) [Finite α] :
    (vpCodingHypergraph U α).IsEdgeCover E(vpCodingHypergraph U α) :=
  (vpCodingHypergraph U α).isEdgeCover_edgeSet_iff.mpr (sUnion_edgeSet_vpCodingHypergraph hU α)

/-- Over a finite alphabet `α`, the coding hypergraph of a proper receiver set has finite
edge-cover number (`edgeCoverNum < ⊤`). -/
theorem vpCodingHypergraph_edgeCoverNum_lt_top {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) (α : Type*) [Finite α] :
    (vpCodingHypergraph U α).edgeCoverNum < ⊤ :=
  (edgeCoverNum_lt_top_iff_of_finite (vpCodingHypergraph U α)).mpr
    (sUnion_edgeSet_vpCodingHypergraph hU α)

end CodingHypergraph

/-! ### 2. Covering-number equivalence for VP codes -/

section CoveringEquivalence

/-- **Ordered first-hyperedge assignment**: given an ordered list `L` of VP-valid fibers covering
every message realization in `Fin m → α`, assigning each realization `x` to the index of the
first hyperedge in `L` containing `x` defines a valid VP encoding into `Fin L.length`. -/
theorem isVPEncoding_of_vpCodingHypergraph_listCover {m : ℕ}
    {U : Finset (Finset (Fin m))} (hU : IsProperReceiverSet U) {α : Type*} [Nonempty α]
    (L : List (Set (Fin m → α)))
    (hL_valid : ∀ e ∈ L, IsVPValidFiber U e)
    (hL_cov : ∀ x : Fin m → α, ∃ e ∈ L, x ∈ e) :
    ∃ enc : (Fin m → α) → Fin L.length,
      (∀ x : Fin m → α, x ∈ L[(enc x).1]) ∧ IsVPEncoding U enc := by
  classical
  have hex_nat : ∀ x : Fin m → α, ∃ i : ℕ, ∃ _ : i < L.length, x ∈ L[i] := by
    intro x
    obtain ⟨e, heL, hxe⟩ := hL_cov x
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp heL
    exact ⟨i, hi, hie ▸ hxe⟩
  let f : (Fin m → α) → Fin L.length := fun x ↦
    ⟨Nat.find (hex_nat x), (Nat.find_spec (hex_nat x)).1⟩
  refine ⟨f, fun x ↦ (Nat.find_spec (hex_nat x)).2,
    (isVPEncoding_iff_forall_isVPValidFiber hU).mpr fun c ↦ ?_⟩
  have hsub : f ⁻¹' {c} ⊆ L[c.1] := by
    intro x hx
    have hfc : f x = c := hx
    have hxmem : x ∈ L[(f x).1] := (Nat.find_spec (hex_nat x)).2
    rwa [hfc] at hxmem
  exact (hL_valid L[c.1] (List.getElem_mem c.isLt)).anti hsub

/-- Every finite edge cover `K` of `vpCodingHypergraph U α` produces a VP encoding into
`Fin K.card`. -/
theorem exists_isVPEncoding_of_vpCodingHypergraph_isEdgeCover {m : ℕ}
    {U : Finset (Finset (Fin m))} (hU : IsProperReceiverSet U) {α : Type*} [Nonempty α]
    {K : Finset (Set (Fin m → α))}
    (hK : (vpCodingHypergraph U α).IsEdgeCover (K : Set (Set (Fin m → α)))) :
    ∃ enc : (Fin m → α) → Fin K.card, IsVPEncoding U enc := by
  classical
  let L : List (Set (Fin m → α)) := K.toList
  have hL_valid : ∀ e ∈ L, IsVPValidFiber U e := by
    intro e he
    have heK : e ∈ K := Finset.mem_toList.mp he
    exact isVPValidFiber_of_mem_vpCodingHypergraph_edgeSet (hK.subset_edgeSet heK)
  have hL_cov : ∀ x : Fin m → α, ∃ e ∈ L, x ∈ e := by
    intro x
    obtain ⟨e, heK, hxe⟩ := hK.exists_mem (by simp : x ∈ V(vpCodingHypergraph U α))
    exact ⟨e, Finset.mem_toList.mpr heK, hxe⟩
  obtain ⟨enc, -, henc⟩ := isVPEncoding_of_vpCodingHypergraph_listCover hU L hL_valid hL_cov
  exact ⟨(finCongr K.length_toList) ∘ enc,
    (isVPEncoding_comp_equiv (Equiv.refl α) (finCongr K.length_toList)).mpr
      (by simpa using henc)⟩

/-- Over a finite alphabet `α`, every VP encoding `enc : (Fin m → α) → Fin t` induces a finite
edge cover `K` of `vpCodingHypergraph U α` with `K.card ≤ t`. -/
theorem IsVPEncoding.exists_vpCodingHypergraph_isEdgeCover {m t : ℕ}
    {U : Finset (Finset (Fin m))} (hU : IsProperReceiverSet U) {α : Type*} [Finite α]
    {enc : (Fin m → α) → Fin t} (henc : IsVPEncoding U enc) :
    ∃ K : Finset (Set (Fin m → α)),
      K.card ≤ t ∧ (vpCodingHypergraph U α).IsEdgeCover (K : Set (Set (Fin m → α))) := by
  classical
  rcases isEmpty_or_nonempty α with h_empty | h_ne
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨E, hE, h0E⟩ :=
        exists_mem_vpCodingHypergraph_edgeSet_superset (U := U) (α := α)
          (isVPValidFiber_singleton hU Fin.elim0)
      refine ⟨{E}, ?_,
        isEdgeCover_iff.mpr ⟨Finset.coe_singleton E ▸ Set.singleton_subset_iff.mpr hE, ?_⟩⟩
      · exact Nat.succ_le_of_lt (enc Fin.elim0).pos
      · rw [Finset.coe_singleton, Set.sUnion_singleton, vpCodingHypergraph_vertexSet]
        ext x
        simp only [Set.mem_univ, iff_true]
        have hx0 : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
        exact hx0 ▸ h0E (Set.mem_singleton Fin.elim0)
    · have h_empty_vec : IsEmpty (Fin m → α) := ⟨fun x ↦ h_empty.false (x ⟨0, hm⟩)⟩
      refine ⟨∅, Nat.zero_le t, isEdgeCover_iff.mpr ⟨by simp, ?_⟩⟩
      rw [Finset.coe_empty, Set.sUnion_empty, vpCodingHypergraph_vertexSet]
      ext x
      exact (h_empty_vec.false x).elim
  · have hfib := (isVPEncoding_iff_forall_isVPValidFiber hU).mp henc
    have hmax : ∀ c : Fin t, ∃ E ∈ E(vpCodingHypergraph U α), enc ⁻¹' {c} ⊆ E :=
      fun c ↦ exists_mem_vpCodingHypergraph_edgeSet_superset (hfib c)
    let E : Fin t → Set (Fin m → α) := fun c ↦ Classical.choose (hmax c)
    let K : Finset (Set (Fin m → α)) := Finset.univ.image E
    refine ⟨K, ?_, isEdgeCover_iff_subset_sUnion.mpr ⟨?_, ?_⟩⟩
    · calc K.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
        _ = t := Finset.card_fin t
    · intro S hS
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
      exact (Classical.choose_spec (hmax c)).1
    · intro x _
      exact Set.mem_sUnion_of_mem
        ((Classical.choose_spec (hmax (enc x))).2 rfl)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem E (Finset.mem_univ (enc x))))

/-- **Bounded size equivalence**: for `1 ≤ k`, a proper receiver set `U`, and `t : ℕ`,
`vpMinSize U k ≤ t` if and only if `(vpCodingHypergraph U (Fin k)).edgeCoverNum ≤ t`. -/
theorem vpMinSize_le_iff_edgeCoverNum_le {m k t : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) :
    vpMinSize U k ≤ t ↔ (vpCodingHypergraph U (Fin k)).edgeCoverNum ≤ (t : ℕ∞) := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [vpMinSize_le_iff_exists_encoding hk hU (Fintype.card_fin t),
    edgeCoverNum_le_coe_iff_exists_finset]
  constructor
  · rintro ⟨enc, henc⟩
    exact henc.exists_vpCodingHypergraph_isEdgeCover hU
  · rintro ⟨K, hcard, hK⟩
    obtain ⟨enc, henc⟩ := exists_isVPEncoding_of_vpCodingHypergraph_isEdgeCover hU hK
    exact ⟨Fin.castLE hcard ∘ enc,
      isVPEncoding_comp_injective hU (Fin.castLE_injective hcard) henc⟩

/-- **Exact covering-number theorem**: for `1 ≤ k` and a proper receiver set `U`, the minimum VP
broadcast alphabet size `vpMinSize U k` coincides with the edge-cover number of
`vpCodingHypergraph U (Fin k)`. -/
theorem coe_vpMinSize_eq_edgeCoverNum {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) :
    (vpMinSize U k : ℕ∞) = (vpCodingHypergraph U (Fin k)).edgeCoverNum := by
  have hlt : (vpCodingHypergraph U (Fin k)).edgeCoverNum < ⊤ :=
    vpCodingHypergraph_edgeCoverNum_lt_top hU (Fin k)
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  rw [← hr]
  congr 1
  apply le_antisymm
  · exact (vpMinSize_le_iff_edgeCoverNum_le hk hU).mpr hr.symm.le
  · rw [← Nat.cast_le (α := ℕ∞), hr]
    exact (vpMinSize_le_iff_edgeCoverNum_le hk hU).mp le_rfl

/-- **Hypergraph rate formula**: for `2 ≤ k` and a proper receiver set `U`, `vpRate U k` equals
`log ((vpCodingHypergraph U (Fin k)).edgeCoverNum.toNat) / log k`. -/
theorem vpRate_eq_toNat_edgeCoverNum {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hU : IsProperReceiverSet U) :
    vpRate U k =
      Real.log ((vpCodingHypergraph U (Fin k)).edgeCoverNum.toNat : ℝ) / Real.log (k : ℝ) := by
  rw [vpRate_def, ← coe_vpMinSize_eq_edgeCoverNum (by omega) hU, ENat.toNat_natCast]

end CoveringEquivalence

/-! ### 3. Boundary and non-vacuity witnesses -/

section Witnesses

/-- When the receiver set is empty (`U = ∅`), over any nonempty alphabet `α` the VP coding
hypergraph has `edgeCoverNum = 1`. -/
@[simp] theorem vpCodingHypergraph_empty_edgeCoverNum {m : ℕ} (α : Type*) [Nonempty α] :
    (vpCodingHypergraph (∅ : Finset (Finset (Fin m))) α).edgeCoverNum = 1 := by
  have huniv : IsVPValidFiber (∅ : Finset (Finset (Fin m))) (Set.univ : Set (Fin m → α)) := by
    intro H hH
    simp at hH
  have hmax : Set.univ ∈ E(vpCodingHypergraph (∅ : Finset (Finset (Fin m))) α) := by
    rw [mem_vpCodingHypergraph_edgeSet_iff]
    exact ⟨huniv, fun T _ _ ↦ Set.subset_univ T⟩
  have hcov : (vpCodingHypergraph (∅ : Finset (Finset (Fin m))) α).IsEdgeCover {Set.univ} :=
    isEdgeCover_iff.mpr ⟨Set.singleton_subset_iff.mpr hmax, Set.sUnion_singleton Set.univ⟩
  refine le_antisymm ?_ ?_
  · simpa using hcov.edgeCoverNum_le_encard
  · rw [one_le_edgeCoverNum_iff, vpCodingHypergraph_vertexSet]
    exact Set.univ_nonempty

/-- Concrete non-vacuity witness: for `singletonReceivers 2` over `Fin 2`, the VP coding
hypergraph has exact edge-cover number `2`. -/
@[simp] theorem vpCodingHypergraph_singletonReceivers_two_edgeCoverNum :
    (vpCodingHypergraph (singletonReceivers 2) (Fin 2)).edgeCoverNum = 2 := by
  have hU : IsProperReceiverSet (singletonReceivers 2) :=
    isProperReceiverSet_singletonReceivers le_rfl
  rw [← coe_vpMinSize_eq_edgeCoverNum (by omega) hU,
    vpMinSize_and_pliableMinSize_singletonReceivers_two.1]
  rfl

end Witnesses

end InformationTheory
