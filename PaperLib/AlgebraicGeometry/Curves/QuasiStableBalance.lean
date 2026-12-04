module

public import PaperLib.AlgebraicGeometry.Curves.BalancedMultidegree
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Iso

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-Stable, p-Stable, and Quasi-p-Stable Dual Graphs and Unit-Exceptional Balance

This module develops dual-graph blowups (`subdivideEdge`, `blowupCusp`), elliptic-tail
contractions (`contractEllipticTail`), the quasi-stable / p-stable / quasi-p-stable dual-graph
predicates, the unit-exceptional Caporaso balance hierarchy (`IsUnitProperlyBalanced`,
`IsUnitStrictlyBalanced`, `IsUnitStablyBalanced`), and the complete coprimality characterization
`gcd(2 * g - 2, D - g + 1) = 1` for universal stability of unit-properly balanced multidegrees.

## Main declarations

* `TauCeti.DualGraph.subdivideEdge`, `TauCeti.DualGraph.blowupCusp`,
  `TauCeti.DualGraph.contractEllipticTail`,
  `TauCeti.DualGraph.nonempty_iso_contractBridge_subdivideEdge`: genus-preserving blowups,
  elliptic-tail contraction, and bridge-contraction inverse up to `DualGraph.Iso`.
* `TauCeti.DualGraph.IsEllipticTailSubcurve`, `TauCeti.DualGraph.IsEllipticTailVertex`,
  `TauCeti.DualGraph.IsQuasiStableGraph`, `TauCeti.DualGraph.IsPStableGraph`,
  `TauCeti.DualGraph.IsQuasiPStableGraph`: elliptic-tail and quasi-(p-)stable predicates.
* `TauCeti.DualGraph.IsUnitProperlyBalanced`, `TauCeti.DualGraph.IsUnitStrictlyBalanced`,
  `TauCeti.DualGraph.IsUnitStablyBalanced`: unit-exceptional balance hierarchy (`d v = 1` on `E`).
* `TauCeti.DualGraph.even_subcurveDeg_canonicalDivisor_sub_cutValence`,
  `TauCeti.DualGraph.two_mul_arithmeticGenus_sub_one_dvd_mul_canonicalDivisor_of_abs_eq`,
  `TauCeti.DualGraph.isUnitStablyBalanced_of_gcd_eq_one`,
  `TauCeti.DualGraph.coprimeObstructionGraph`,
  `TauCeti.DualGraph.forall_isUnitProperlyBalanced_imp_isUnitStablyBalanced_iff_gcd_eq_one`,
  `TauCeti.DualGraph.forall_isQuasiPStableGraph_isUnitStablyBalanced_iff_gcd_eq_one`: parity
  theorem, two-vertex obstruction family, and complete coprimality equivalences.
-/

@[expose] public section

namespace TauCeti

namespace DualGraph

open Finset

universe u v

private lemma fin2_rev_zero : (0 : Fin 2).rev = 1 := rfl
private lemma fin2_rev_one : (1 : Fin 2).rev = 0 := rfl

private lemma sum_eq_sum_ite {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (f : α → M) : ∑ x ∈ s, f x = ∑ x, if x ∈ s then f x else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

private lemma cutValence_eq_sum_ite {ι : Type v} (G : DualGraph.{u, v} ι) (Z : Finset G.Vertex) :
    G.cutValence Z =
      ∑ x : G.Vertex, ∑ y : G.Vertex, if x ∈ Z ∧ y ∈ Zᶜ then G.halfEdgeLink x y else 0 := by
  rw [cutValence_def, sum_eq_sum_ite]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ Z
  · simp only [hx, true_and, ↓reduceIte]; exact sum_eq_sum_ite _ _
  · simp [hx]

/-! ### Dual-graph blowups and elliptic-tail contractions -/

section BlowupsAndContractions

variable (G : DualGraph.{u} Empty)

/-- Blowup of a node `e` of an unmarked dual graph `G`, inserting an exceptional rational bridge
`none : Option G.Vertex` between `some (G.endpoint e 0)` and `some (G.endpoint e 1)`. -/
abbrev subdivideEdge (e : G.Edge) : DualGraph.{u} Empty where
  Vertex := Option G.Vertex
  Edge := Bool ⊕ {x : G.Edge // x ≠ e}
  endpoint f i := f.elim
    (fun b ↦ if i = 0 then none else some (G.endpoint e (if b then 1 else 0)))
    (fun e' ↦ some (G.endpoint e'.1 i))
  genus v := v.elim 0 G.genus
  marking := Empty.elim
  connected x y := by
    let R : Option G.Vertex → Option G.Vertex → Prop := fun a b ↦
      ∃ f : Bool ⊕ {x : G.Edge // x ≠ e},
        (f.elim (fun _ ↦ none) (fun e' ↦ some (G.endpoint e'.1 0)) = a ∧
          f.elim (fun b ↦ some (G.endpoint e (if b then 1 else 0)))
            (fun e' ↦ some (G.endpoint e'.1 1)) = b) ∨
        (f.elim (fun _ ↦ none) (fun e' ↦ some (G.endpoint e'.1 0)) = b ∧
          f.elim (fun b ↦ some (G.endpoint e (if b then 1 else 0)))
            (fun e' ↦ some (G.endpoint e'.1 1)) = a)
    have h0 : R none (some (G.endpoint e 0)) := ⟨.inl false, .inl ⟨rfl, rfl⟩⟩
    have h1 : R none (some (G.endpoint e 1)) := ⟨.inl true, .inl ⟨rfl, rfl⟩⟩
    have h0' : R (some (G.endpoint e 0)) none := ⟨.inl false, .inr ⟨rfl, rfl⟩⟩
    have h1' : R (some (G.endpoint e 1)) none := ⟨.inl true, .inr ⟨rfl, rfl⟩⟩
    have hsome : ∀ u w : G.Vertex, Relation.ReflTransGen R (some u) (some w) := fun u w ↦
      Relation.ReflTransGen.lift' some (fun _ _ ⟨e', hab⟩ ↦ by
        by_cases he' : e' = e
        · subst he'; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (Relation.ReflTransGen.single h0').tail h1
          · exact (Relation.ReflTransGen.single h1').tail h0
        · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .single ⟨.inr ⟨e', he'⟩, .inl ⟨rfl, rfl⟩⟩
          · exact .single ⟨.inr ⟨e', he'⟩, .inr ⟨rfl, rfl⟩⟩) u w (G.connected u w)
    cases x with
    | none => cases y with
      | none => exact .refl
      | some w => exact (Relation.ReflTransGen.single h0).trans (hsome _ w)
    | some u => cases y with
      | none => exact (hsome u _).tail h0'
      | some w => exact hsome u w

/-- The exceptional vertex `none` of `G.subdivideEdge e` has valence `2`. -/
@[simp] theorem valence_subdivideEdge_none (e : G.Edge) : (G.subdivideEdge e).valence none = 2 := by
  rw [valence_eq_sum, Fintype.sum_sum_type, Fintype.sum_bool]; simp [card_filter, -sum_boole]

/-- The exceptional vertex `none` of `G.subdivideEdge e` is a rational bridge. -/
theorem isRationalBridge_none_subdivideEdge (e : G.Edge) :
    (G.subdivideEdge e).IsRationalBridge none := by
  refine (G.subdivideEdge e).isRationalBridge_iff.mpr ⟨rfl, G.valence_subdivideEdge_none e, ?_⟩
  rintro (b | e') h0
  · simp
  · simp at h0

/-- Original vertices `some v` keep their valence in `G.subdivideEdge e`. -/
@[simp] theorem valence_subdivideEdge_some (e : G.Edge) (v : G.Vertex) :
    (G.subdivideEdge e).valence (some v) = G.valence v := by
  rw [valence_eq_sum, valence_eq_sum, Fintype.sum_sum_type, Fintype.sum_bool,
    Fintype.sum_eq_add_sum_subtype_ne _ e]
  simp only [Sum.elim_inl, Sum.elim_inr, card_filter, Fin.sum_univ_two, ↓reduceIte,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, reduceCtorEq, Option.some.injEq, zero_add]; omega

/-- Subdividing an edge preserves the first Betti number. -/
@[simp] theorem firstBetti_subdivideEdge (e : G.Edge) :
    (G.subdivideEdge e).firstBetti = G.firstBetti := by
  have hV : Fintype.card (G.subdivideEdge e).Vertex = Fintype.card G.Vertex + 1 :=
    Fintype.card_option
  have hsub : Fintype.card {x : G.Edge // x ≠ e} + 1 = Fintype.card G.Edge :=
    Fintype.card_option.symm.trans (Fintype.card_congr (Equiv.optionSubtypeNe e))
  have hE : Fintype.card (G.subdivideEdge e).Edge = Fintype.card G.Edge + 1 := by
    change Fintype.card (Bool ⊕ {x : G.Edge // x ≠ e}) = Fintype.card G.Edge + 1
    rw [Fintype.card_sum, Fintype.card_bool]; omega
  have := (G.subdivideEdge e).firstBetti_add_card_vertex; have := G.firstBetti_add_card_vertex
  omega

/-- Subdividing an edge preserves the arithmetic genus. -/
@[simp] theorem arithmeticGenus_subdivideEdge (e : G.Edge) :
    (G.subdivideEdge e).arithmeticGenus = G.arithmeticGenus := by
  rw [arithmeticGenus_def, arithmeticGenus_def, Fintype.sum_option, firstBetti_subdivideEdge]
  change 0 + ∑ v : G.Vertex, G.genus v + G.firstBetti = _; omega

/-- The canonical divisor of `G.subdivideEdge e` vanishes at `none`. -/
theorem canonicalDivisor_subdivideEdge_none (e : G.Edge) :
    (G.subdivideEdge e).canonicalDivisor none = 0 :=
  (G.isRationalBridge_none_subdivideEdge e).canonicalDivisor_eq

/-- The canonical divisor of `G.subdivideEdge e` at `some v` equals `G.canonicalDivisor v`. -/
theorem canonicalDivisor_subdivideEdge_some (e : G.Edge) (v : G.Vertex) :
    (G.subdivideEdge e).canonicalDivisor (some v) = G.canonicalDivisor v := by
  simp [canonicalDivisor_apply]

/-- Contracting the inserted rational bridge `none` of `G.subdivideEdge e` recovers `G` up to
dual-graph isomorphism. -/
theorem nonempty_iso_contractBridge_subdivideEdge (e : G.Edge) :
    Nonempty (((G.subdivideEdge e).contractBridge (G.valence_subdivideEdge_none e)
      ((G.subdivideEdge e).isRationalBridge_iff.mp (G.isRationalBridge_none_subdivideEdge e)).2.2
      (fun i ↦ i.elim)).Iso G) := by
  let hv := G.valence_subdivideEdge_none e
  let hloop :=
    ((G.subdivideEdge e).isRationalBridge_iff.mp (G.isRationalBridge_none_subdivideEdge e)).2.2
  let H := (G.subdivideEdge e).contractBridge hv hloop (fun i ↦ i.elim)
  let σ : H.Vertex ≃ G.Vertex :=
    ⟨fun w ↦ Option.get w.1 (Option.isSome_iff_ne_none.mpr w.2),
      fun v ↦ ⟨some v, Option.some_ne_none v⟩,
      fun ⟨w, hw⟩ ↦ by cases w with | none => exact (hw rfl).elim | some _ => rfl, fun _ ↦ rfl⟩
  let τ₀ : {f : (G.subdivideEdge e).Edge // ∀ i, (G.subdivideEdge e).endpoint f i ≠ none} ≃
      {x : G.Edge // x ≠ e} :=
    ⟨fun ⟨f, hf⟩ ↦ match f with | .inl _ => absurd rfl (hf 0) | .inr e' => e',
      fun e' ↦ ⟨.inr e', fun _ ↦ Option.some_ne_none _⟩,
      fun ⟨f, hf⟩ ↦ by cases f with | inl _ => exact absurd rfl (hf 0) | inr _ => rfl, fun _ ↦ rfl⟩
  have hσ : (some ∘ σ) = (Subtype.val : H.Vertex → Option G.Vertex) :=
    funext fun ⟨w, hw⟩ ↦ by cases w with | none => exact (hw rfl).elim | some _ => rfl
  refine ⟨⟨σ, (Equiv.optionCongr τ₀).trans (Equiv.optionSubtypeNe e), fun f ↦ ?_,
    fun ⟨w, hw⟩ ↦ ?_, fun i ↦ i.elim⟩⟩
  · cases f with
    | none =>
      have hsym : s((G.subdivideEdge e).bridgeNeighbor hv 0,
          (G.subdivideEdge e).bridgeNeighbor hv 1) =
          s(some (G.endpoint e 0), some (G.endpoint e 1)) :=
        (G.subdivideEdge e).sym2_bridgeNeighbor_eq hv
          (h := (.inl false, 0)) (h' := (.inl true, 0)) rfl rfl (by simp)
      refine Sym2.map.injective (Option.some_injective G.Vertex) ?_
      rw [Sym2.map_map, hσ, map_val_ends_contractBridge_none, hsym, ends_def, Sym2.map_mk]; rfl
    | some f =>
      rcases f with ⟨_ | e', hf⟩
      · exact absurd rfl (hf 0)
      · rw [ends_def, ends_def, Sym2.map_mk]; rfl
  · cases w with | none => exact (hw rfl).elim | some _ => rfl

/-- Blowup of an ordinary cusp on component `v` (`1 ≤ G.genus v`), decreasing `G.genus v` by `1`
and attaching a rational bridge `none` to `some v` along two parallel edges. -/
abbrev blowupCusp (v : G.Vertex) (hv : 1 ≤ G.genus v) : DualGraph.{u} Empty where
  Vertex := Option G.Vertex
  Edge := Bool ⊕ G.Edge
  endpoint f i := f.elim (fun _ ↦ if i = 0 then none else some v) (fun e ↦ some (G.endpoint e i))
  genus x := x.elim 0 fun w ↦ if w = v then
    match h : G.genus v with | 0 => False.elim (Nat.not_lt_zero _ (h ▸ hv)) | g' + 1 => g'
    else G.genus w
  marking := Empty.elim
  connected x y := by
    let R : Option G.Vertex → Option G.Vertex → Prop := fun a b ↦
      ∃ f : Bool ⊕ G.Edge,
        (f.elim (fun _ ↦ none) (fun e ↦ some (G.endpoint e 0)) = a ∧
          f.elim (fun _ ↦ some v) (fun e ↦ some (G.endpoint e 1)) = b) ∨
        (f.elim (fun _ ↦ none) (fun e ↦ some (G.endpoint e 0)) = b ∧
          f.elim (fun _ ↦ some v) (fun e ↦ some (G.endpoint e 1)) = a)
    have hnv : R none (some v) := ⟨.inl false, .inl ⟨rfl, rfl⟩⟩
    have hvn : R (some v) none := ⟨.inl false, .inr ⟨rfl, rfl⟩⟩
    have hsome : ∀ u w : G.Vertex, Relation.ReflTransGen R (some u) (some w) := fun u w ↦
      Relation.ReflTransGen.lift' some (fun _ _ ⟨e, hab⟩ ↦ by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .single ⟨.inr e, .inl ⟨rfl, rfl⟩⟩
        · exact .single ⟨.inr e, .inr ⟨rfl, rfl⟩⟩) u w (G.connected u w)
    cases x with
    | none => cases y with
      | none => exact .refl
      | some w => exact (Relation.ReflTransGen.single hnv).trans (hsome v w)
    | some u => cases y with
      | none => exact (hsome u v).tail hvn
      | some w => exact hsome u w

/-- Genus of original vertices in `G.blowupCusp v hv`: drops by `1` at `v` and is unchanged
elsewhere. -/
lemma genus_blowupCusp_some (v : G.Vertex) (hv : 1 ≤ G.genus v) (w : G.Vertex) :
    (G.blowupCusp v hv).genus (some w) = if w = v then G.genus v - 1 else G.genus w := by
  change (if w = v then _ else _) = _
  split_ifs with hw
  · split
    · omega
    · rename_i g' h; simp [h]
  · rfl

/-- The exceptional vertex `none` of `G.blowupCusp v hv` has valence `2`. -/
@[simp] theorem valence_blowupCusp_none (v : G.Vertex) (hv : 1 ≤ G.genus v) :
    (G.blowupCusp v hv).valence none = 2 := by
  rw [valence_eq_sum, Fintype.sum_sum_type, Fintype.sum_bool]; simp [card_filter, -sum_boole]

/-- The exceptional vertex `none` of `G.blowupCusp v hv` is a rational bridge. -/
theorem isRationalBridge_none_blowupCusp (v : G.Vertex) (hv : 1 ≤ G.genus v) :
    (G.blowupCusp v hv).IsRationalBridge none := by
  refine (G.blowupCusp v hv).isRationalBridge_iff.mpr ⟨rfl, G.valence_blowupCusp_none v hv, ?_⟩
  rintro (b | e) h0
  · simp
  · simp at h0

/-- In `G.blowupCusp v hv`, `halfEdgeLink none (some w)` is `2` if `w = v` and `0` otherwise. -/
theorem halfEdgeLink_none_some_blowupCusp_apply (v : G.Vertex) (hv : 1 ≤ G.genus v)
    (w : G.Vertex) : (G.blowupCusp v hv).halfEdgeLink none (some w) = if w = v then 2 else 0 := by
  rw [halfEdgeLink_def, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [Fin.sum_univ_two, fin2_rev_zero, fin2_rev_one, Sum.elim_inl, Sum.elim_inr,
    ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, reduceCtorEq, Option.some.injEq,
    true_and, false_and, add_zero, sum_const_zero]
  by_cases hw : w = v
  · subst hw; simp
  · simp [hw, Ne.symm hw]

/-- In `G.blowupCusp v hv`, `halfEdgeLink none (some v) = 2`. -/
@[simp] theorem halfEdgeLink_none_some_blowupCusp (v : G.Vertex) (hv : 1 ≤ G.genus v) :
    (G.blowupCusp v hv).halfEdgeLink none (some v) = 2 := by
  rw [G.halfEdgeLink_none_some_blowupCusp_apply v hv v, ite_eq_left rfl]

/-- Original vertices keep their half-edge link multiplicities in `G.blowupCusp v hv`. -/
@[simp] theorem halfEdgeLink_some_some_blowupCusp (v : G.Vertex) (hv : 1 ≤ G.genus v)
    (u w : G.Vertex) : (G.blowupCusp v hv).halfEdgeLink (some u) (some w) = G.halfEdgeLink u w := by
  rw [halfEdgeLink_def, halfEdgeLink_def, card_filter, card_filter, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [Fin.sum_univ_two, fin2_rev_zero, fin2_rev_one, Sum.elim_inl, Sum.elim_inr,
    ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, reduceCtorEq, Option.some.injEq,
    false_and, and_false, add_zero, zero_add]

/-- Blowing up a cusp at `v` increases `valence (some v)` by `2` and preserves other valences. -/
@[simp] theorem valence_blowupCusp_some (v : G.Vertex) (hv : 1 ≤ G.genus v) (w : G.Vertex) :
    (G.blowupCusp v hv).valence (some w) = G.valence w + if w = v then 2 else 0 := by
  rw [← (G.blowupCusp v hv).sum_halfEdgeLink_eq_valence, Fintype.sum_option,
    (G.blowupCusp v hv).halfEdgeLink_comm (some w) none,
    G.halfEdgeLink_none_some_blowupCusp_apply v hv w]
  simp only [halfEdgeLink_some_some_blowupCusp, sum_halfEdgeLink_eq_valence]; omega

/-- Blowing up a cusp increases the first Betti number by `1`. -/
@[simp] theorem firstBetti_blowupCusp (v : G.Vertex) (hv : 1 ≤ G.genus v) :
    (G.blowupCusp v hv).firstBetti = G.firstBetti + 1 := by
  have hV : Fintype.card (G.blowupCusp v hv).Vertex = Fintype.card G.Vertex + 1 :=
    Fintype.card_option
  have hE : Fintype.card (G.blowupCusp v hv).Edge = Fintype.card G.Edge + 2 := by
    change Fintype.card (Bool ⊕ G.Edge) = Fintype.card G.Edge + 2
    rw [Fintype.card_sum, Fintype.card_bool]; omega
  have := (G.blowupCusp v hv).firstBetti_add_card_vertex; have := G.firstBetti_add_card_vertex
  omega

/-- Blowing up a cusp preserves the arithmetic genus. -/
@[simp] theorem arithmeticGenus_blowupCusp (v : G.Vertex) (hv : 1 ≤ G.genus v) :
    (G.blowupCusp v hv).arithmeticGenus = G.arithmeticGenus := by
  rw [arithmeticGenus_def, arithmeticGenus_def, Fintype.sum_option, firstBetti_blowupCusp]
  have hsum : (∑ w : G.Vertex, (G.blowupCusp v hv).genus (some w)) + 1 =
      ∑ w : G.Vertex, G.genus w := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ v, Fintype.sum_eq_add_sum_subtype_ne G.genus v]
    have hrest : ∑ w : {x : G.Vertex // x ≠ v}, (G.blowupCusp v hv).genus (some w.1) =
        ∑ w : {x : G.Vertex // x ≠ v}, G.genus w.1 :=
      sum_congr rfl fun w _ ↦ by rw [genus_blowupCusp_some, ite_eq_right w.2]
    rw [hrest, genus_blowupCusp_some, ite_eq_left rfl]; omega
  change 0 + (∑ w : G.Vertex, (G.blowupCusp v hv).genus (some w)) + (G.firstBetti + 1) = _; omega

/-- The canonical divisor of `G.blowupCusp v hv` vanishes at `none`. -/
theorem canonicalDivisor_blowupCusp_none (v : G.Vertex) (hv : 1 ≤ G.genus v) :
    (G.blowupCusp v hv).canonicalDivisor none = 0 :=
  (G.isRationalBridge_none_blowupCusp v hv).canonicalDivisor_eq

/-- The canonical divisor of `G.blowupCusp v hv` at `some w` equals `G.canonicalDivisor w`. -/
theorem canonicalDivisor_blowupCusp_some (v : G.Vertex) (hv : 1 ≤ G.genus v)
    (w : G.Vertex) : (G.blowupCusp v hv).canonicalDivisor (some w) = G.canonicalDivisor w := by
  rw [canonicalDivisor_apply, canonicalDivisor_apply, genus_blowupCusp_some,
    valence_blowupCusp_some]
  split_ifs with hw
  · subst hw; omega
  · simp

/-- Cut valence in `G.blowupCusp v hv` equals the restricted cut valence plus `2` when `none` and
`some v` lie on opposite sides of `Z`. -/
theorem cutValence_blowupCusp (v : G.Vertex) (hv : 1 ≤ G.genus v) (Z : Finset (Option G.Vertex)) :
    (G.blowupCusp v hv).cutValence Z =
      G.cutValence (univ.filter fun w : G.Vertex ↦ some w ∈ Z) +
        (if none ∈ Z ∧ some v ∉ Z then 2 else 0) + (if some v ∈ Z ∧ none ∉ Z then 2 else 0) := by
  let Z₀ : Finset G.Vertex := univ.filter fun w : G.Vertex ↦ some w ∈ Z
  rw [cutValence_eq_sum_ite, Fintype.sum_option]
  have hnone : (∑ y : Option G.Vertex,
      if none ∈ Z ∧ y ∈ Zᶜ then (G.blowupCusp v hv).halfEdgeLink none y else 0) =
      if none ∈ Z ∧ some v ∉ Z then 2 else 0 := by
    rw [Fintype.sum_option, (G.isRationalBridge_none_blowupCusp v hv).halfEdgeLink_self]
    simp only [ite_self, zero_add, halfEdgeLink_none_some_blowupCusp_apply]
    rw [Fintype.sum_eq_single v (fun w hw ↦ by simp [hw])]; simp
  have hsome : (∑ u : G.Vertex, ∑ y : Option G.Vertex,
      if some u ∈ Z ∧ y ∈ Zᶜ then (G.blowupCusp v hv).halfEdgeLink (some u) y else 0) =
      (if some v ∈ Z ∧ none ∉ Z then 2 else 0) + G.cutValence Z₀ := by
    simp only [Fintype.sum_option, sum_add_distrib]; congr 1
    · rw [Fintype.sum_eq_single v (fun u hu ↦ by
        rw [(G.blowupCusp v hv).halfEdgeLink_comm (some u) none,
          G.halfEdgeLink_none_some_blowupCusp_apply v hv u, ite_eq_right hu, ite_self])]
      rw [(G.blowupCusp v hv).halfEdgeLink_comm (some v) none, G.halfEdgeLink_none_some_blowupCusp]
      simp
    · rw [cutValence_eq_sum_ite]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp [Z₀]
  rw [hnone, hsome]; change _ = G.cutValence Z₀ + _ + _; omega

/-- An elliptic tail subcurve of `G`: a proper nonempty subset `Z` of cut valence `1` and
canonical degree `1`. -/
def IsEllipticTailSubcurve {ι : Type v} (G : DualGraph.{u, v} ι) (Z : Finset G.Vertex) : Prop :=
  Z.Nonempty ∧ Z ≠ univ ∧ G.cutValence Z = 1 ∧ subcurveDeg G.canonicalDivisor Z = 1

@[simp, grind =] lemma isEllipticTailSubcurve_iff {ι : Type v} (G : DualGraph.{u, v} ι)
    (Z : Finset G.Vertex) : G.IsEllipticTailSubcurve Z ↔
      Z.Nonempty ∧ Z ≠ univ ∧ G.cutValence Z = 1 ∧ subcurveDeg G.canonicalDivisor Z = 1 := Iff.rfl

/-- An elliptic tail vertex of `G`: a genus-`1` vertex of valence `1`. -/
def IsEllipticTailVertex {ι : Type v} (G : DualGraph.{u, v} ι) (v : G.Vertex) : Prop :=
  G.genus v = 1 ∧ G.valence v = 1

@[simp, grind =] lemma isEllipticTailVertex_iff {ι : Type v} (G : DualGraph.{u, v} ι)
    (v : G.Vertex) : G.IsEllipticTailVertex v ↔ G.genus v = 1 ∧ G.valence v = 1 := Iff.rfl

/-- Every elliptic tail vertex `v` spans an elliptic tail subcurve `{v}`. -/
theorem IsEllipticTailVertex.isEllipticTailSubcurve_singleton {ι : Type v} {G : DualGraph.{u, v} ι}
    {v : G.Vertex} (hv : G.IsEllipticTailVertex v) : G.IsEllipticTailSubcurve {v} := by
  have hval := hv.2
  have hne : ({v} : Finset G.Vertex) ≠ univ := fun h ↦
    attachment_ne hval (mem_singleton.mp (h.symm ▸ mem_univ _))
  have hloop : G.halfEdgeLink v v = 0 :=
    G.halfEdgeLink_self_eq_zero_iff.mpr (endpoint_one_ne_of_valence_eq_one hval)
  refine ⟨singleton_nonempty v, hne, by rw [G.cutValence_singleton, hval, hloop], ?_⟩
  rw [subcurveDeg_singleton, G.canonicalDivisor_apply, hv.1, hval]; norm_num

/-- Contracting a tail vertex `v` (`G.valence v = 1`) while transferring `G.genus v` onto its
attachment component `G.attachment hv`. -/
noncomputable abbrev contractEllipticTail {v : G.Vertex} (hv : G.valence v = 1) :
    DualGraph.{u} Empty where
  Vertex := (G.contractTail hv).Vertex
  vertexNonempty := (G.contractTail hv).vertexNonempty
  Edge := (G.contractTail hv).Edge
  endpoint := (G.contractTail hv).endpoint
  genus w := G.genus w.1 + if w.1 = G.attachment hv then G.genus v else 0
  marking := Empty.elim
  connected := (G.contractTail hv).connected

@[simp] lemma valence_contractEllipticTail {v : G.Vertex} (hv : G.valence v = 1)
    (w : (G.contractEllipticTail hv).Vertex) :
    (G.contractEllipticTail hv).valence w = (G.contractTail hv).valence w := by
  rw [valence_def, valence_def]

@[simp] lemma firstBetti_contractEllipticTail {v : G.Vertex} (hv : G.valence v = 1) :
    (G.contractEllipticTail hv).firstBetti = G.firstBetti := by
  rw [← firstBetti_contractTail hv, firstBetti_def, firstBetti_def]

/-- Contracting a tail while transferring its genus to the attachment preserves arithmetic genus. -/
@[simp] theorem arithmeticGenus_contractEllipticTail {v : G.Vertex} (hv : G.valence v = 1) :
    (G.contractEllipticTail hv).arithmeticGenus = G.arithmeticGenus := by
  rw [arithmeticGenus_def, arithmeticGenus_def, firstBetti_contractEllipticTail,
    Fintype.sum_eq_add_sum_subtype_ne G.genus v]
  have hsum : ∑ w : (G.contractEllipticTail hv).Vertex, (G.contractEllipticTail hv).genus w =
      (∑ w : {w : G.Vertex // w ≠ v}, G.genus w.1) + G.genus v := by
    change ∑ w : {w : G.Vertex // w ≠ v},
        (G.genus w.1 + if w.1 = G.attachment hv then G.genus v else 0) = _
    rw [sum_add_distrib]; congr 1
    rw [Fintype.sum_eq_single (⟨G.attachment hv, attachment_ne hv⟩ : {w : G.Vertex // w ≠ v})
      (fun w hw ↦ ite_eq_right fun h ↦ hw (Subtype.ext h))]; simp
  rw [hsum]; omega

/-- Contracting a tail while transferring its genus leaves `canonicalDivisor` unchanged away from
the attachment and increases it by `2 * G.genus v - 1` at the attachment. -/
theorem canonicalDivisor_contractEllipticTail {v : G.Vertex} (hv : G.valence v = 1)
    (w : (G.contractEllipticTail hv).Vertex) :
    (G.contractEllipticTail hv).canonicalDivisor w =
      G.canonicalDivisor w.1 +
        if w.1 = G.attachment hv then 2 * (G.genus v : ℤ) - 1 else 0 := by
  rcases w with ⟨u, hu⟩
  have hval := valence_contractTail hv u hu
  rw [canonicalDivisor_apply, canonicalDivisor_apply, valence_contractEllipticTail]
  change 2 * ((G.genus u + if u = G.attachment hv then G.genus v else 0 : ℕ) : ℤ) - 2 +
      ((G.contractTail hv).valence ⟨u, hu⟩ : ℤ) =
    2 * (G.genus u : ℤ) - 2 + (G.valence u : ℤ) +
      if u = G.attachment hv then 2 * (G.genus v : ℤ) - 1 else 0
  by_cases hw : u = G.attachment hv
  · rw [ite_eq_left hw, ite_eq_left hw]; rw [ite_eq_left hw.symm] at hval; omega
  · rw [ite_eq_right hw, ite_eq_right hw]; rw [ite_eq_right (Ne.symm hw)] at hval; omega

/-- Contracting an elliptic tail vertex increases `canonicalDivisor` at its attachment by
`1 = G.canonicalDivisor v`. -/
theorem canonicalDivisor_contractEllipticTail_attachment {v : G.Vertex}
    (hv : G.IsEllipticTailVertex v) :
    (G.contractEllipticTail hv.2).canonicalDivisor ⟨G.attachment hv.2, attachment_ne hv.2⟩ =
      G.canonicalDivisor (G.attachment hv.2) + G.canonicalDivisor v := by
  have h1 : G.genus v = 1 := hv.1; have h2 : G.valence v = 1 := hv.2
  rw [G.canonicalDivisor_contractEllipticTail hv.2, ite_eq_left rfl, G.canonicalDivisor_apply v]
  dsimp only; omega

end BlowupsAndContractions

/-! ### Quasi-stable, p-stable, and quasi-p-stable dual-graph predicates -/

section StabilityPredicates

variable (G : DualGraph.{u} Empty)

/-- Quasi-stability of an unmarked dual graph `G` relative to exceptional rational bridges `E`. -/
def IsQuasiStableGraph (E : Finset G.Vertex) : Prop :=
  2 ≤ G.arithmeticGenus ∧ (∀ v ∈ E, G.IsRationalBridge v) ∧
    (∀ u ∈ E, ∀ v ∈ E, ¬ G.Adj u v) ∧ (∀ v, v ∉ E → 0 < G.canonicalDivisor v)

@[simp, grind =] lemma isQuasiStableGraph_iff (E : Finset G.Vertex) :
    G.IsQuasiStableGraph E ↔ 2 ≤ G.arithmeticGenus ∧ (∀ v ∈ E, G.IsRationalBridge v) ∧
      (∀ u ∈ E, ∀ v ∈ E, ¬ G.Adj u v) ∧ (∀ v, v ∉ E → 0 < G.canonicalDivisor v) := Iff.rfl

/-- Pseudo-stability (p-stability) of an unmarked dual graph `G` with cusp counts `cusps`. -/
def IsPStableGraph (cusps : G.Vertex → ℕ) : Prop :=
  3 ≤ G.arithmeticGenus ∧ (∀ v, cusps v ≤ G.genus v) ∧
    (∀ v, 0 < G.canonicalDivisor v) ∧ (∀ Z, ¬ G.IsEllipticTailSubcurve Z)

@[simp, grind =] lemma isPStableGraph_iff (cusps : G.Vertex → ℕ) :
    G.IsPStableGraph cusps ↔ 3 ≤ G.arithmeticGenus ∧ (∀ v, cusps v ≤ G.genus v) ∧
      (∀ v, 0 < G.canonicalDivisor v) ∧ (∀ Z, ¬ G.IsEllipticTailSubcurve Z) := Iff.rfl

/-- Quasi-p-stability of an unmarked dual graph `G` with cusp counts `cusps`, exceptional bridges
`E`, and tacnodal bridges `T ⊆ E`. -/
def IsQuasiPStableGraph (cusps : G.Vertex → ℕ) (E T : Finset G.Vertex) : Prop :=
  3 ≤ G.arithmeticGenus ∧ T ⊆ E ∧ (∀ v, cusps v ≤ G.genus v) ∧
    (∀ v ∈ E, G.IsRationalBridge v ∧ cusps v = 0) ∧
    (∀ v ∈ T, ∃ w, w ∉ E ∧ G.halfEdgeLink v w = 2) ∧
    (∀ u ∈ E, ∀ v ∈ E, ¬ G.Adj u v) ∧ (∀ v, v ∉ E → 0 < G.canonicalDivisor v) ∧
    (∀ Z, ¬ G.IsEllipticTailSubcurve Z)

@[simp, grind =] lemma isQuasiPStableGraph_iff (cusps : G.Vertex → ℕ) (E T : Finset G.Vertex) :
    G.IsQuasiPStableGraph cusps E T ↔
      3 ≤ G.arithmeticGenus ∧ T ⊆ E ∧ (∀ v, cusps v ≤ G.genus v) ∧
        (∀ v ∈ E, G.IsRationalBridge v ∧ cusps v = 0) ∧
        (∀ v ∈ T, ∃ w, w ∉ E ∧ G.halfEdgeLink v w = 2) ∧
        (∀ u ∈ E, ∀ v ∈ E, ¬ G.Adj u v) ∧ (∀ v, v ∉ E → 0 < G.canonicalDivisor v) ∧
        (∀ Z, ¬ G.IsEllipticTailSubcurve Z) := Iff.rfl

variable {G}

/-- Every unmarked stable dual graph is quasi-stable with empty exceptional set. -/
theorem IsStable.isQuasiStableGraph_empty (hG : G.IsStable) : G.IsQuasiStableGraph ∅ := by
  have hpos := hG.two_mul_arithmeticGenus_sub_two_add_card_pos
  rw [Fintype.card_eq_zero, Nat.cast_zero, add_zero] at hpos
  refine ⟨by omega, by simp, by simp, fun v _ ↦ ?_⟩
  have hv := G.isStable_iff.mp hG v
  rw [logCanonicalDegree_def, numMarkings_of_isEmpty, Nat.cast_zero, add_zero] at hv
  rwa [G.canonicalDivisor_apply]

/-- Blowing up a node joining two non-exceptional vertices preserves `IsQuasiStableGraph`. -/
theorem IsQuasiStableGraph.subdivideEdge {E : Finset G.Vertex} (hG : G.IsQuasiStableGraph E)
    {e : G.Edge} (he0 : G.endpoint e 0 ∉ E) (he1 : G.endpoint e 1 ∉ E) :
    (G.subdivideEdge e).IsQuasiStableGraph
      (insert none (E.map ⟨some, Option.some_injective G.Vertex⟩)) := by
  rcases hG with ⟨hg, hbr, hnadj, hpos⟩
  let E' : Finset (Option G.Vertex) := insert none (E.map ⟨some, Option.some_injective G.Vertex⟩)
  have hmem : ∀ v : G.Vertex, some v ∈ E' ↔ v ∈ E := fun v ↦ by simp [E']
  refine ⟨by simpa using hg, fun x hx ↦ ?_, fun x hx y hy hadj ↦ ?_, fun x hx ↦ ?_⟩
  · rcases mem_insert.mp hx with rfl | hx'
    · exact G.isRationalBridge_none_subdivideEdge e
    · obtain ⟨v, hv, rfl⟩ := mem_map.mp hx'
      rcases G.isRationalBridge_iff.mp (hbr v hv) with ⟨hgv, hvalv, hloopv⟩
      refine (G.subdivideEdge e).isRationalBridge_iff.mpr ⟨hgv, by simpa using hvalv, ?_⟩
      rintro (b | e') h0 h1
      · simp at h0
      · exact hloopv e'.1 (Option.some.inj h0) (Option.some.inj h1)
  · obtain ⟨f, ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩⟩ := (G.subdivideEdge e).adj_iff.mp hadj <;>
      rcases f with b | e' <;> simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hf0 hf1
    · cases b <;> [exact he0 ((hmem _).mp (hf1 ▸ hy)); exact he1 ((hmem _).mp (hf1 ▸ hy))]
    · exact hnadj _ ((hmem _).mp (hf0 ▸ hx)) _ ((hmem _).mp (hf1 ▸ hy))
        (G.adj_iff.mpr ⟨e'.1, .inl ⟨rfl, rfl⟩⟩)
    · cases b <;> [exact he0 ((hmem _).mp (hf1 ▸ hx)); exact he1 ((hmem _).mp (hf1 ▸ hx))]
    · exact hnadj _ ((hmem _).mp (hf1 ▸ hx)) _ ((hmem _).mp (hf0 ▸ hy))
        (G.adj_iff.mpr ⟨e'.1, .inr ⟨rfl, rfl⟩⟩)
  · cases x with
    | none => exact (hx (mem_insert_self _ _)).elim
    | some v => rw [canonicalDivisor_subdivideEdge_some]; exact hpos v fun h ↦ hx ((hmem v).mpr h)

/-- Every p-stable dual graph is quasi-p-stable with `E = ∅` and `T = ∅`. -/
theorem IsPStableGraph.isQuasiPStableGraph_empty {cusps : G.Vertex → ℕ}
    (hG : G.IsPStableGraph cusps) : G.IsQuasiPStableGraph cusps ∅ ∅ := by
  rcases hG with ⟨hg, hcusp, hpos, hno⟩
  exact ⟨hg, Subset.rfl, hcusp, by simp, by simp, by simp, fun v _ ↦ hpos v, hno⟩

/-- Blowing up an ordinary cusp (`1 ≤ cusps v`) on a p-stable dual graph yields a quasi-p-stable
dual graph with `E = {none}` and `T = {none}`. -/
theorem IsPStableGraph.blowupCusp_isQuasiPStableGraph {cusps : G.Vertex → ℕ}
    (hG : G.IsPStableGraph cusps) {v : G.Vertex} (hcusp : 1 ≤ cusps v) :
    (G.blowupCusp v (hcusp.trans (hG.2.1 v))).IsQuasiPStableGraph
      (fun x ↦ x.elim 0 fun w ↦ if w = v then cusps v - 1 else cusps w) {none} {none} := by
  rcases hG with ⟨hg, hcusp_le, hpos, hno⟩
  have hv : 1 ≤ G.genus v := hcusp.trans (hcusp_le v)
  refine ⟨by simpa using hg, Subset.rfl, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx y hy hadj ↦ ?_, fun x hx ↦ ?_, fun Z hZ ↦ ?_⟩
  · cases x with
    | none => simp
    | some w =>
      rw [genus_blowupCusp_some]
      change (if w = v then cusps v - 1 else cusps w) ≤ if w = v then G.genus v - 1 else G.genus w
      split_ifs with hw
      · subst hw; have := hcusp_le w; omega
      · exact hcusp_le w
  · rw [mem_singleton.mp hx]; exact ⟨G.isRationalBridge_none_blowupCusp v hv, rfl⟩
  · rw [mem_singleton.mp hx]; exact ⟨some v, by simp, G.halfEdgeLink_none_some_blowupCusp v hv⟩
  · rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj
    have hlink := (G.blowupCusp v hv).halfEdgeLink_pos_iff_adj.mpr hadj
    rw [(G.isRationalBridge_none_blowupCusp v hv).halfEdgeLink_self] at hlink; omega
  · cases x with
    | none => exact (hx (mem_singleton_self none)).elim
    | some w => rw [canonicalDivisor_blowupCusp_some]; exact hpos w
  · rcases hZ with ⟨_, _, hcut, hK⟩
    let Z₀ : Finset G.Vertex := univ.filter fun w : G.Vertex ↦ some w ∈ Z
    have hcut_eq := G.cutValence_blowupCusp v hv Z; rw [hcut] at hcut_eq
    have hcut0 : G.cutValence Z₀ = 1 := by
      change 1 = G.cutValence Z₀ + _ + _ at hcut_eq; split_ifs at hcut_eq <;> omega
    have hK0 : subcurveDeg G.canonicalDivisor Z₀ = 1 := by
      rw [← hK, subcurveDeg_def, subcurveDeg_def]; nth_rw 2 [sum_eq_sum_ite]
      rw [Fintype.sum_option, canonicalDivisor_blowupCusp_none, ite_self, zero_add, sum_filter]
      refine sum_congr rfl fun w _ ↦ ?_
      by_cases hw : some w ∈ Z
      · rw [ite_eq_left hw, ite_eq_left hw, canonicalDivisor_blowupCusp_some]
      · simp [hw]
    have hZ₀_ne : Z₀.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty.mp h, cutValence_empty] at hcut0; omega
    exact hno Z₀ ⟨hZ₀_ne, fun h ↦ by rw [h, cutValence_univ] at hcut0; omega, hcut0, hK0⟩

/-- A quasi-stable graph of genus `≥ 3` with no elliptic tail subcurves is quasi-p-stable. -/
theorem IsQuasiStableGraph.isQuasiPStableGraph_of_no_ellipticTail {E : Finset G.Vertex}
    (hG : G.IsQuasiStableGraph E) (hg : 3 ≤ G.arithmeticGenus)
    (hno : ∀ Z, ¬ G.IsEllipticTailSubcurve Z) : G.IsQuasiPStableGraph (fun _ ↦ 0) E ∅ := by
  rcases hG with ⟨_, hbr, hnadj, hpos⟩
  exact ⟨hg, empty_subset E, fun _ ↦ Nat.zero_le _, fun v hv ↦ ⟨hbr v hv, rfl⟩,
    by simp, hnadj, hpos, hno⟩

end StabilityPredicates

/-! ### Unit-exceptional Caporaso balance hierarchy -/

section UnitBalanceHierarchy

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Unit-proper balance relative to `E`: `d` is balanced and `d v = 1` for every `v ∈ E`. -/
def IsUnitProperlyBalanced (E : Finset G.Vertex) (d : G.Vertex → ℤ) : Prop :=
  G.IsBalancedMultidegree d ∧ ∀ v ∈ E, d v = 1

@[simp, grind =] lemma isUnitProperlyBalanced_iff (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsUnitProperlyBalanced E d ↔ G.IsBalancedMultidegree d ∧ ∀ v ∈ E, d v = 1 := Iff.rfl

/-- Unit-strict balance relative to `E`: unit-properly balanced and every boundary link of any
proper nonempty equality cut has an endpoint in `E`. -/
def IsUnitStrictlyBalanced (E : Finset G.Vertex) (d : G.Vertex → ℤ) : Prop :=
  G.IsUnitProperlyBalanced E d ∧
    ∀ Z : Finset G.Vertex, Z.Nonempty → Z ≠ univ →
      |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) →
      ∀ v ∈ Z, ∀ w ∈ Zᶜ, 0 < G.halfEdgeLink v w → v ∈ E ∨ w ∈ E

@[simp, grind =] lemma isUnitStrictlyBalanced_iff (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsUnitStrictlyBalanced E d ↔ G.IsUnitProperlyBalanced E d ∧
      ∀ Z : Finset G.Vertex, Z.Nonempty → Z ≠ univ →
        |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) →
        ∀ v ∈ Z, ∀ w ∈ Zᶜ, 0 < G.halfEdgeLink v w → v ∈ E ∨ w ∈ E := Iff.rfl

/-- Unit-stable balance relative to `E`: unit-properly balanced and every proper nonempty equality
cut `Z` satisfies `Z ⊆ E` or `Zᶜ ⊆ E`. -/
def IsUnitStablyBalanced (E : Finset G.Vertex) (d : G.Vertex → ℤ) : Prop :=
  G.IsUnitProperlyBalanced E d ∧
    ∀ Z : Finset G.Vertex, Z.Nonempty → Z ≠ univ →
      |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) →
      Z ⊆ E ∨ Zᶜ ⊆ E

@[simp, grind =] lemma isUnitStablyBalanced_iff (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsUnitStablyBalanced E d ↔ G.IsUnitProperlyBalanced E d ∧
      ∀ Z : Finset G.Vertex, Z.Nonempty → Z ≠ univ →
        |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) →
        Z ⊆ E ∨ Zᶜ ⊆ E := Iff.rfl

variable {G}

/-- Every unit-stably balanced multidegree is unit-strictly balanced. -/
theorem IsUnitStablyBalanced.isUnitStrictlyBalanced {E : Finset G.Vertex} {d : G.Vertex → ℤ}
    (hd : G.IsUnitStablyBalanced E d) : G.IsUnitStrictlyBalanced E d :=
  ⟨hd.1, fun Z hZ hZu heq _ hv _ hw _ ↦
    (hd.2 Z hZ hZu heq).elim (fun h ↦ .inl (h hv)) (fun h ↦ .inr (h hw))⟩

/-- Every unit-strictly balanced multidegree is unit-properly balanced. -/
theorem IsUnitStrictlyBalanced.isUnitProperlyBalanced {E : Finset G.Vertex} {d : G.Vertex → ℤ}
    (hd : G.IsUnitStrictlyBalanced E d) : G.IsUnitProperlyBalanced E d := hd.1

/-- Every unit-properly balanced multidegree is balanced. -/
theorem IsUnitProperlyBalanced.isBalancedMultidegree {E : Finset G.Vertex} {d : G.Vertex → ℤ}
    (hd : G.IsUnitProperlyBalanced E d) : G.IsBalancedMultidegree d := hd.1

/-- Every unit-properly balanced multidegree is properly balanced in `BalancedMultidegree`. -/
theorem IsUnitProperlyBalanced.isProperlyBalancedMultidegree {E : Finset G.Vertex}
    {d : G.Vertex → ℤ} (hd : G.IsUnitProperlyBalanced E d) : G.IsProperlyBalancedMultidegree E d :=
  ⟨hd.1, fun v hv ↦ by rw [hd.2 v hv]; omega⟩

/-- Every unit-strictly balanced multidegree is strictly balanced in `BalancedMultidegree`. -/
theorem IsUnitStrictlyBalanced.isStrictlyBalancedMultidegree {E : Finset G.Vertex}
    {d : G.Vertex → ℤ} (hd : G.IsUnitStrictlyBalanced E d) : G.IsStrictlyBalancedMultidegree E d :=
  ⟨hd.1.isProperlyBalancedMultidegree, hd.2⟩

/-- Every unit-strictly balanced multidegree is stably balanced in `BalancedMultidegree`. -/
theorem IsUnitStrictlyBalanced.isStablyBalancedMultidegree {E : Finset G.Vertex}
    {d : G.Vertex → ℤ} (hd : G.IsUnitStrictlyBalanced E d) : G.IsStablyBalancedMultidegree E d :=
  ⟨hd.isStrictlyBalancedMultidegree, fun v hv ↦ by rw [hd.1.2 v hv]⟩

variable (G)

/-- On a genus-`≥ 2` graph where every `v ∈ E` is a rational bridge, unit-proper balance is
equivalent to balance together with ampleness (`1 ≤ d v`) on `E`. -/
theorem isUnitProperlyBalanced_iff_of_forall_isRationalBridge (hg : 2 ≤ G.arithmeticGenus)
    {E : Finset G.Vertex} (hE : ∀ v ∈ E, G.IsRationalBridge v) (d : G.Vertex → ℤ) :
    G.IsUnitProperlyBalanced E d ↔ G.IsBalancedMultidegree d ∧ ∀ v ∈ E, 1 ≤ d v := by
  refine ⟨fun hd ↦ ⟨hd.1, fun v hv ↦ by rw [hd.2 v hv]⟩, fun ⟨hbal, hge⟩ ↦ ⟨hbal, fun v hv ↦ ?_⟩⟩
  have hle := abs_le.mp (hbal.abs_le_one_of_isRationalBridge hg (hE v hv))
  have := hge v hv; omega

/-- On a genus-`≥ 2` dual graph, every `n • K_G` is unit-stably balanced relative to `∅`. -/
theorem isUnitStablyBalanced_zsmul_canonicalDivisor_empty (hg : 2 ≤ G.arithmeticGenus) (n : ℤ) :
    G.IsUnitStablyBalanced ∅ (n • G.canonicalDivisor) := by
  refine ⟨⟨G.isBalancedMultidegree_zsmul_canonicalDivisor (by omega) n, by simp⟩,
    fun Z hZ hZu heq ↦ ?_⟩
  exfalso
  have hZc : Zᶜ.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    exact hZu (by
      ext v; simp only [mem_univ, iff_true]
      by_contra hv; exact notMem_empty v (h ▸ mem_compl.mpr hv))
  have hcut := G.cutValence_pos_of_nonempty_of_compl_nonempty hZ hZc
  rw [G.caporasoDiscrepancy_zsmul_canonicalDivisor, abs_zero] at heq
  have : (0 : ℤ) < (G.arithmeticGenus : ℤ) - 1 := by omega
  have : (0 : ℤ) < (G.cutValence Z : ℤ) := Int.natCast_pos.mpr hcut
  nlinarith

/-- On a genus-`≥ 2` dual graph, `K_G` is unit-stably balanced relative to `∅`. -/
theorem isUnitStablyBalanced_canonicalDivisor_empty (hg : 2 ≤ G.arithmeticGenus) :
    G.IsUnitStablyBalanced ∅ G.canonicalDivisor := by
  simpa using G.isUnitStablyBalanced_zsmul_canonicalDivisor_empty hg 1

/-- Twisting by `n • K_G` preserves `IsUnitProperlyBalanced` when `K_G = 0` on `E`. -/
theorem isUnitProperlyBalanced_add_zsmul_canonicalDivisor_iff {E : Finset G.Vertex}
    (hE : ∀ v ∈ E, G.canonicalDivisor v = 0) (d : G.Vertex → ℤ) (n : ℤ) :
    G.IsUnitProperlyBalanced E (d + n • G.canonicalDivisor) ↔ G.IsUnitProperlyBalanced E d := by
  simp only [isUnitProperlyBalanced_iff, isBalancedMultidegree_add_zsmul_canonicalDivisor_iff,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact and_congr_right' (forall₂_congr fun v hv ↦ by rw [hE v hv]; simp)

/-- Twisting by `n • K_G` preserves `IsUnitStrictlyBalanced` when `K_G = 0` on `E`. -/
theorem isUnitStrictlyBalanced_add_zsmul_canonicalDivisor_iff {E : Finset G.Vertex}
    (hE : ∀ v ∈ E, G.canonicalDivisor v = 0) (d : G.Vertex → ℤ) (n : ℤ) :
    G.IsUnitStrictlyBalanced E (d + n • G.canonicalDivisor) ↔ G.IsUnitStrictlyBalanced E d := by
  simp only [isUnitStrictlyBalanced_iff, G.isUnitProperlyBalanced_add_zsmul_canonicalDivisor_iff hE,
    caporasoDiscrepancy_add, caporasoDiscrepancy_zsmul_canonicalDivisor, add_zero]

/-- Twisting by `n • K_G` preserves `IsUnitStablyBalanced` when `K_G = 0` on `E`. -/
theorem isUnitStablyBalanced_add_zsmul_canonicalDivisor_iff {E : Finset G.Vertex}
    (hE : ∀ v ∈ E, G.canonicalDivisor v = 0) (d : G.Vertex → ℤ) (n : ℤ) :
    G.IsUnitStablyBalanced E (d + n • G.canonicalDivisor) ↔ G.IsUnitStablyBalanced E d := by
  simp only [isUnitStablyBalanced_iff, G.isUnitProperlyBalanced_add_zsmul_canonicalDivisor_iff hE,
    caporasoDiscrepancy_add, caporasoDiscrepancy_zsmul_canonicalDivisor, add_zero]

end UnitBalanceHierarchy

/-! ### Unconditional parity theorem and complete coprimality characterization -/

section ParityAndCoprimality

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- **Unconditional parity theorem.** For every vertex subset `Z` of any dual graph `G`,
`subcurveDeg G.canonicalDivisor Z - G.cutValence Z` is even. -/
theorem even_subcurveDeg_canonicalDivisor_sub_cutValence (Z : Finset G.Vertex) :
    Even (subcurveDeg G.canonicalDivisor Z - (G.cutValence Z : ℤ)) := by
  have hinner : ∑ v ∈ Z, ∑ w ∈ Z, G.halfEdgeLink v w =
      2 * #{e : G.Edge | G.endpoint e 0 ∈ Z ∧ G.endpoint e 1 ∈ Z} := by
    simp only [halfEdgeLink_def, card_filter]
    calc ∑ v ∈ Z, ∑ w ∈ Z, ∑ h : G.Edge × Fin 2,
            (if G.endpoint h.1 h.2 = v ∧ G.endpoint h.1 h.2.rev = w then (1 : ℕ) else 0)
        = ∑ h : G.Edge × Fin 2, ∑ v ∈ Z, ∑ w ∈ Z,
            (if G.endpoint h.1 h.2 = v ∧ G.endpoint h.1 h.2.rev = w then (1 : ℕ) else 0) := by
          rw [sum_comm]
          trans (∑ w ∈ Z, ∑ h : G.Edge × Fin 2, ∑ v ∈ Z,
            if G.endpoint h.1 h.2 = v ∧ G.endpoint h.1 h.2.rev = w then (1 : ℕ) else 0)
          · exact sum_congr rfl fun _ _ ↦ sum_comm
          · rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ h : G.Edge × Fin 2,
            (if G.endpoint h.1 h.2 ∈ Z ∧ G.endpoint h.1 h.2.rev ∈ Z then (1 : ℕ) else 0) :=
          sum_congr rfl fun h _ ↦ by
            simp only [ite_and]; rw [sum_comm]
            by_cases h1 : G.endpoint h.1 h.2 ∈ Z
            · simp only [sum_ite_eq, h1, ↓reduceIte]
            · simp only [sum_ite_eq, h1, ↓reduceIte, sum_const_zero]
      _ = 2 * ∑ e : G.Edge, if G.endpoint e 0 ∈ Z ∧ G.endpoint e 1 ∈ Z then (1 : ℕ) else 0 := by
          rw [Fintype.sum_prod_type, mul_sum]
          exact sum_congr rfl fun _ _ ↦ by
            simp only [Fin.sum_univ_two, fin2_rev_zero, fin2_rev_one, and_comm]; omega
  have hval : ∑ v ∈ Z, G.valence v = (∑ v ∈ Z, ∑ w ∈ Z, G.halfEdgeLink v w) + G.cutValence Z := by
    rw [cutValence_def, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by rw [← G.sum_halfEdgeLink_eq_valence v, ← sum_add_sum_compl Z]
  have hK : subcurveDeg G.canonicalDivisor Z =
      2 * (∑ v ∈ Z, ((G.genus v : ℤ) - 1)) + ∑ v ∈ Z, (G.valence v : ℤ) := by
    rw [subcurveDeg_def, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by rw [canonicalDivisor_apply]; ring
  refine ⟨(∑ v ∈ Z, ((G.genus v : ℤ) - 1)) +
      (#{e : G.Edge | G.endpoint e 0 ∈ Z ∧ G.endpoint e 1 ∈ Z} : ℤ), ?_⟩
  have hval_int : (∑ v ∈ Z, (G.valence v : ℤ)) =
      2 * (#{e : G.Edge | G.endpoint e 0 ∈ Z ∧ G.endpoint e 1 ∈ Z} : ℤ) +
        (G.cutValence Z : ℤ) := by exact_mod_cast (hinner ▸ hval)
  linarith

/-- Whenever `Z` attains equality in Caporaso's basic inequality for `d`, `2 * (p_a(G) - 1)`
unconditionally divides `(divDeg d - p_a(G) + 1) * subcurveDeg G.canonicalDivisor Z`. -/
theorem two_mul_arithmeticGenus_sub_one_dvd_mul_canonicalDivisor_of_abs_eq
    {d : G.Vertex → ℤ} {Z : Finset G.Vertex}
    (heq : |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ)) :
    2 * ((G.arithmeticGenus : ℤ) - 1) ∣
      (divDeg d - (G.arithmeticGenus : ℤ) + 1) * subcurveDeg G.canonicalDivisor Z := by
  obtain ⟨m, hm⟩ := G.even_subcurveDeg_canonicalDivisor_sub_cutValence Z
  rcases eq_or_eq_neg_of_abs_eq heq with h | h
  · refine ⟨subcurveDeg d Z - m - (G.cutValence Z : ℤ), ?_⟩
    rw [caporasoDiscrepancy_def] at h; nlinarith
  · refine ⟨subcurveDeg d Z - m, ?_⟩
    rw [caporasoDiscrepancy_def] at h; nlinarith

/-- **Coprime stability criterion.** If `2 ≤ p_a(G)`, `gcd(2 * p_a(G) - 2, divDeg d - p_a(G) + 1)
= 1`, `K_G = 0` on `E`, and `K_G > 0` outside `E`, then unit-proper balance implies unit-stable
balance relative to `E`. -/
theorem isUnitStablyBalanced_of_gcd_eq_one (hg : 2 ≤ G.arithmeticGenus)
    {E : Finset G.Vertex} {d : G.Vertex → ℤ}
    (hgcd : Int.gcd (2 * (G.arithmeticGenus : ℤ) - 2) (divDeg d - (G.arithmeticGenus : ℤ) + 1) = 1)
    (hE0 : ∀ v ∈ E, G.canonicalDivisor v = 0) (hEpos : ∀ v, v ∉ E → 0 < G.canonicalDivisor v)
    (hd : G.IsUnitProperlyBalanced E d) : G.IsUnitStablyBalanced E d := by
  refine ⟨hd, fun Z _ _ heq ↦ ?_⟩
  have hcop : IsCoprime (2 * ((G.arithmeticGenus : ℤ) - 1))
      (divDeg d - (G.arithmeticGenus : ℤ) + 1) := by
    convert Int.isCoprime_iff_gcd_eq_one.mpr hgcd using 1; ring
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left
    (G.two_mul_arithmeticGenus_sub_one_dvd_mul_canonicalDivisor_of_abs_eq heq)
  have hKnn : ∀ v : G.Vertex, 0 ≤ G.canonicalDivisor v := fun v ↦
    if hv : v ∈ E then (hE0 v hv).ge else (hEpos v hv).le
  have hKZ_nn : 0 ≤ subcurveDeg G.canonicalDivisor Z := sum_nonneg fun v _ ↦ hKnn v
  have hKZc_nn : 0 ≤ subcurveDeg G.canonicalDivisor Zᶜ := sum_nonneg fun v _ ↦ hKnn v
  have hKsum : subcurveDeg G.canonicalDivisor Z + subcurveDeg G.canonicalDivisor Zᶜ =
      2 * ((G.arithmeticGenus : ℤ) - 1) := by
    have h := subcurveDeg_add_compl G.canonicalDivisor Z; rw [G.divDeg_canonicalDivisor] at h; omega
  have h2gpos : (0 : ℤ) < 2 * ((G.arithmeticGenus : ℤ) - 1) := by omega
  have hk01 : k = 0 ∨ k = 1 := by
    have : 0 ≤ k := by nlinarith
    have : k ≤ 1 := by nlinarith
    omega
  rcases hk01 with rfl | rfl
  · left; intro v hvZ; by_contra hvE
    have hv0 : G.canonicalDivisor v = 0 :=
      (sum_eq_zero_iff_of_nonneg fun w _ ↦ hKnn w).mp (by simpa [subcurveDeg_def] using hk) v hvZ
    linarith [hEpos v hvE]
  · right; intro v hvZc; by_contra hvE
    have hsum0 : ∑ w ∈ Zᶜ, G.canonicalDivisor w = 0 := by rw [← subcurveDeg_def]; linarith
    have hv0 : G.canonicalDivisor v = 0 :=
      (sum_eq_zero_iff_of_nonneg fun w _ ↦ hKnn w).mp hsum0 v hvZc
    linarith [hEpos v hvE]

end ParityAndCoprimality

/-! ### Sharp two-vertex obstruction family and master coprimality equivalences -/

section CoprimeObstruction

private lemma fin_two_subset_cases (Z : Finset (Fin 2)) :
    Z = ∅ ∨ Z = {0} ∨ Z = {1} ∨ Z = univ := by
  by_cases h0 : (0 : Fin 2) ∈ Z <;> by_cases h1 : (1 : Fin 2) ∈ Z
  · right; right; right; ext v; fin_cases v <;> simp [h0, h1]
  · right; left; ext v; fin_cases v <;> simp [h0, h1]
  · right; right; left; ext v; fin_cases v <;> simp [h0, h1]
  · left; ext v; fin_cases v <;> simp [h0, h1]

/-- Two-vertex unmarked dual graph with `k ≥ 1` parallel edges joining `0` and `1` and component
genera `g₀, g₁`. -/
abbrev twoVertexParallelGraph (k g₀ g₁ : ℕ) (hk : 1 ≤ k) : DualGraph.{0, 0} Empty where
  Vertex := Fin 2
  Edge := Fin k
  endpoint _ i := i
  genus v := if v = 0 then g₀ else g₁
  marking := Empty.elim
  connected v w := by
    fin_cases v <;> fin_cases w
    · exact .refl
    · exact .single ⟨⟨0, hk⟩, .inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨⟨0, hk⟩, .inr ⟨rfl, rfl⟩⟩
    · exact .refl

/-- Each vertex of `twoVertexParallelGraph k g₀ g₁ hk` has valence `k`. -/
@[simp] theorem valence_twoVertexParallelGraph (k g₀ g₁ : ℕ) (hk : 1 ≤ k) (v : Fin 2) :
    (twoVertexParallelGraph k g₀ g₁ hk).valence v = k := by
  rw [valence_eq_sum]
  have h1 : #{i : Fin 2 | i = v} = 1 := by fin_cases v <;> decide
  change ∑ _e : Fin k, #{i : Fin 2 | i = v} = k; simp [h1]

/-- Half-edge link in `twoVertexParallelGraph` is `k` off-diagonal and `0` on loops. -/
@[simp] theorem halfEdgeLink_twoVertexParallelGraph (k g₀ g₁ : ℕ) (hk : 1 ≤ k) (u v : Fin 2) :
    (twoVertexParallelGraph k g₀ g₁ hk).halfEdgeLink u v = if u = v then 0 else k := by
  rw [halfEdgeLink_def, card_filter, Fintype.sum_prod_type]
  have h1 : (∑ i : Fin 2, if i = u ∧ i.rev = v then 1 else 0) = if u = v then 0 else 1 := by
    fin_cases u <;> fin_cases v <;> decide
  change ∑ _e : Fin k, (∑ i : Fin 2, if i = u ∧ i.rev = v then 1 else 0) = _; simp [h1]

/-- Each singleton cut of `twoVertexParallelGraph k g₀ g₁ hk` has cut-valence `k`. -/
@[simp] theorem cutValence_singleton_twoVertexParallelGraph (k g₀ g₁ : ℕ) (hk : 1 ≤ k)
    (v : Fin 2) : (twoVertexParallelGraph k g₀ g₁ hk).cutValence {v} = k := by
  rw [cutValence_singleton, valence_twoVertexParallelGraph, halfEdgeLink_twoVertexParallelGraph]
  simp

/-- The arithmetic genus of `twoVertexParallelGraph k g₀ g₁ hk` is `g₀ + g₁ + (k - 1)`. -/
@[simp] theorem arithmeticGenus_twoVertexParallelGraph (k g₀ g₁ : ℕ) (hk : 1 ≤ k) :
    (twoVertexParallelGraph k g₀ g₁ hk).arithmeticGenus = g₀ + g₁ + (k - 1) := by
  rw [arithmeticGenus_def, firstBetti_def, Fin.sum_univ_two]
  change (if (0 : Fin 2) = 0 then g₀ else g₁) + (if (1 : Fin 2) = 0 then g₀ else g₁) +
    (Fintype.card (Fin k) + 1 - Fintype.card (Fin 2)) = g₀ + g₁ + (k - 1)
  simp only [Fintype.card_fin, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]; omega

/-- Canonical divisor degree on each vertex of `twoVertexParallelGraph k g₀ g₁ hk`. -/
theorem canonicalDivisor_twoVertexParallelGraph (k g₀ g₁ : ℕ) (hk : 1 ≤ k) (v : Fin 2) :
    (twoVertexParallelGraph k g₀ g₁ hk).canonicalDivisor v =
      2 * ((if v = 0 then g₀ else g₁ : ℕ) : ℤ) - 2 + (k : ℤ) := by
  rw [canonicalDivisor_apply, valence_twoVertexParallelGraph]

/-- When `2 ≤ k`, `twoVertexParallelGraph k g₀ g₁ hk` has no elliptic tail subcurves. -/
theorem not_isEllipticTailSubcurve_twoVertexParallelGraph (k g₀ g₁ : ℕ) (hk : 2 ≤ k)
    (Z : Finset (Fin 2)) :
    ¬ (twoVertexParallelGraph k g₀ g₁ (by omega)).IsEllipticTailSubcurve Z := by
  rintro ⟨hZ, hZu, hcut, -⟩
  rcases fin_two_subset_cases Z with rfl | rfl | rfl | rfl
  · simp at hZ
  · rw [cutValence_singleton_twoVertexParallelGraph] at hcut; omega
  · rw [cutValence_singleton_twoVertexParallelGraph] at hcut; omega
  · exact hZu rfl

/-- Edge count (`2` or `3`) of `coprimeObstructionGraph g D`. -/
def coprimeObstructionEdgeCount (g : ℕ) (D : ℤ) : ℕ :=
  if ((2 * g - 2) / Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1)) % 2 = 0 then 2 else 3

/-- Vertex-`0` genus of `coprimeObstructionGraph g D`. -/
def coprimeObstructionGenusZero (g : ℕ) (D : ℤ) : ℕ :=
  let q := (2 * g - 2) / Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1)
  if q % 2 = 0 then q / 2 else (q - 1) / 2

/-- Vertex-`1` genus of `coprimeObstructionGraph g D`. -/
def coprimeObstructionGenusOne (g : ℕ) (D : ℤ) : ℕ :=
  let q := (2 * g - 2) / Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1)
  if q % 2 = 0 then (2 * g - 2 - q) / 2 else (2 * g - 2 - q - 1) / 2

private lemma two_le_coprimeObstructionEdgeCount (g : ℕ) (D : ℤ) :
    2 ≤ coprimeObstructionEdgeCount g D := by
  dsimp only [coprimeObstructionEdgeCount]; split_ifs <;> omega

/-- Explicit two-vertex stable dual graph of arithmetic genus `g` witnessing failure of strict
(and stable) balance for degree `D` whenever `gcd(2 * g - 2, D - g + 1) ≠ 1`. -/
abbrev coprimeObstructionGraph (g : ℕ) (D : ℤ) : DualGraph.{0, 0} Empty :=
  twoVertexParallelGraph (coprimeObstructionEdgeCount g D)
    (coprimeObstructionGenusZero g D) (coprimeObstructionGenusOne g D)
    (by have := two_le_coprimeObstructionEdgeCount g D; omega)

/-- Explicit degree-`D` multidegree on `coprimeObstructionGraph g D` attaining equality in
Caporaso's basic inequality on `{0}`. -/
def coprimeObstructionMultidegree (g : ℕ) (D : ℤ) : Fin 2 → ℤ :=
  let h := Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1)
  let q := (2 * g - 2) / h
  let d0 : ℤ := (D - (g : ℤ) + 1) / (h : ℤ) + (((q + coprimeObstructionEdgeCount g D) / 2 : ℕ) : ℤ)
  ![d0, D - d0]

private lemma coprimeObstruction_params {g : ℕ} (hg : 2 ≤ g) (D : ℤ)
    (hngcd : Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1) ≠ 1) :
    let h := Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1)
    let q := (2 * g - 2) / h; let k := coprimeObstructionEdgeCount g D
    2 ≤ h ∧ h * q = 2 * g - 2 ∧ 1 ≤ q ∧ q < 2 * g - 2 ∧
      2 * coprimeObstructionGenusZero g D + k = q + 2 ∧
      2 * coprimeObstructionGenusOne g D + k = 2 * g - q ∧ 2 * ((q + k) / 2) = q + k := by
  intro h q k
  have hh0 : h ≠ 0 := fun hh ↦ by have := (Int.gcd_eq_zero_iff.mp hh).1; omega
  have hh2 : 2 ≤ h := by omega
  have hdvd_nat : h ∣ 2 * g - 2 := by
    have hdvd_int : (h : ℤ) ∣ 2 * (g : ℤ) - 2 := Int.gcd_dvd_left _ _
    have hnat : ((2 * g - 2 : ℕ) : ℤ) = 2 * (g : ℤ) - 2 := by omega
    rw [← hnat] at hdvd_int; exact Int.ofNat_dvd.mp hdvd_int
  have hhq : h * q = 2 * g - 2 := Nat.mul_div_cancel' hdvd_nat
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hhq; omega
  have hqlt : q < 2 * g - 2 := by nlinarith
  refine ⟨hh2, hhq, hq1, hqlt, ?_, ?_, ?_⟩
  · change 2 * (if q % 2 = 0 then q / 2 else (q - 1) / 2) + (if q % 2 = 0 then 2 else 3) = q + 2
    split_ifs <;> omega
  · change 2 * (if q % 2 = 0 then (2 * g - 2 - q) / 2 else (2 * g - 2 - q - 1) / 2) +
      (if q % 2 = 0 then 2 else 3) = 2 * g - q
    split_ifs <;> omega
  · change 2 * ((q + if q % 2 = 0 then 2 else 3) / 2) = q + if q % 2 = 0 then 2 else 3
    split_ifs <;> omega

/-- When `2 ≤ g` and `gcd(2 * g - 2, D - g + 1) ≠ 1`, `coprimeObstructionGraph g D` has genus
`g`. -/
theorem arithmeticGenus_coprimeObstructionGraph {g : ℕ} (hg : 2 ≤ g) (D : ℤ)
    (hngcd : Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1) ≠ 1) :
    (coprimeObstructionGraph g D).arithmeticGenus = g := by
  have ⟨_, _, _, _, hg0, hg1, _⟩ := coprimeObstruction_params hg D hngcd
  have := two_le_coprimeObstructionEdgeCount g D; rw [arithmeticGenus_twoVertexParallelGraph]; omega

/-- When `2 ≤ g` and `gcd(2 * g - 2, D - g + 1) ≠ 1`, `coprimeObstructionGraph g D` is stable. -/
theorem isStable_coprimeObstructionGraph {g : ℕ} (hg : 2 ≤ g) (D : ℤ)
    (hngcd : Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1) ≠ 1) :
    (coprimeObstructionGraph g D).IsStable := by
  have ⟨_, _, hq1, hqlt, hg0, hg1, _⟩ := coprimeObstruction_params hg D hngcd
  refine (coprimeObstructionGraph g D).isStable_iff.mpr fun v ↦ ?_
  rw [logCanonicalDegree_def, numMarkings_of_isEmpty, Nat.cast_zero, add_zero]
  fin_cases v
  · change 0 < 2 * (coprimeObstructionGenusZero g D : ℤ) - 2 +
      ((coprimeObstructionGraph g D).valence 0 : ℤ)
    rw [valence_twoVertexParallelGraph]; omega
  · change 0 < 2 * (coprimeObstructionGenusOne g D : ℤ) - 2 +
      ((coprimeObstructionGraph g D).valence 1 : ℤ)
    rw [valence_twoVertexParallelGraph]; omega

/-- `coprimeObstructionGraph g D` never contains an elliptic tail subcurve. -/
theorem not_isEllipticTailSubcurve_coprimeObstructionGraph (g : ℕ) (D : ℤ) (Z : Finset (Fin 2)) :
    ¬ (coprimeObstructionGraph g D).IsEllipticTailSubcurve Z :=
  not_isEllipticTailSubcurve_twoVertexParallelGraph _ _ _
    (two_le_coprimeObstructionEdgeCount g D) Z

/-- Total degree of `coprimeObstructionMultidegree g D` equals `D`. -/
@[simp, grind =] theorem divDeg_coprimeObstructionMultidegree (g : ℕ) (D : ℤ) :
    divDeg (coprimeObstructionMultidegree g D) = D := by
  rw [divDeg_def, Fin.sum_univ_two]
  dsimp only [coprimeObstructionMultidegree, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]; ring

/-- Equality in Caporaso's basic inequality on `{0}` for `coprimeObstructionMultidegree g D`. -/
theorem abs_caporasoDiscrepancy_coprimeObstructionMultidegree {g : ℕ} (hg : 2 ≤ g) (D : ℤ)
    (hngcd : Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1) ≠ 1) :
    |(coprimeObstructionGraph g D).caporasoDiscrepancy (coprimeObstructionMultidegree g D) {0}| =
      (((coprimeObstructionGraph g D).arithmeticGenus : ℤ) - 1) *
        ((coprimeObstructionGraph g D).cutValence {0} : ℤ) := by
  have ⟨_, hhq, _, _, hg0, _, hqk⟩ := coprimeObstruction_params hg D hngcd
  set h : ℕ := Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1)
  set q : ℕ := (2 * g - 2) / h; set k : ℕ := coprimeObstructionEdgeCount g D
  have hr : (h : ℤ) * ((D - (g : ℤ) + 1) / (h : ℤ)) = D - (g : ℤ) + 1 :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hhq_int : (h : ℤ) * (q : ℤ) = 2 * ((g : ℤ) - 1) := by
    have : ((h * q : ℕ) : ℤ) = ((2 * g - 2 : ℕ) : ℤ) := congrArg Nat.cast hhq
    push_cast at this; omega
  have hK0 : (coprimeObstructionGraph g D).canonicalDivisor 0 = (q : ℤ) := by
    rw [canonicalDivisor_twoVertexParallelGraph]; simp only [↓reduceIte]; omega
  have hqk_int : 2 * (((q + k) / 2 : ℕ) : ℤ) = (q : ℤ) + (k : ℤ) := by exact_mod_cast hqk
  have hDq : D * (q : ℤ) = 2 * ((g : ℤ) - 1) * ((D - (g : ℤ) + 1) / (h : ℤ)) +
      ((g : ℤ) - 1) * (q : ℤ) := by
    calc D * (q : ℤ)
        = ((h : ℤ) * ((D - (g : ℤ) + 1) / (h : ℤ)) + ((g : ℤ) - 1)) * (q : ℤ) := by
          congr 1; linarith
      _ = ((h : ℤ) * (q : ℤ)) * ((D - (g : ℤ) + 1) / (h : ℤ)) + ((g : ℤ) - 1) * (q : ℤ) := by ring
      _ = 2 * ((g : ℤ) - 1) * ((D - (g : ℤ) + 1) / (h : ℤ)) + ((g : ℤ) - 1) * (q : ℤ) := by
          rw [hhq_int]
  have hdisc : (coprimeObstructionGraph g D).caporasoDiscrepancy
      (coprimeObstructionMultidegree g D) {0} = ((g : ℤ) - 1) * (k : ℤ) := by
    rw [caporasoDiscrepancy_singleton, arithmeticGenus_coprimeObstructionGraph hg D hngcd,
      divDeg_coprimeObstructionMultidegree, hK0]
    change 2 * ((g : ℤ) - 1) * ((D - (g : ℤ) + 1) / (h : ℤ) + (((q + k) / 2 : ℕ) : ℤ)) -
      D * (q : ℤ) = ((g : ℤ) - 1) * (k : ℤ)
    rw [hDq]; nlinarith
  rw [hdisc, arithmeticGenus_coprimeObstructionGraph hg D hngcd,
    cutValence_singleton_twoVertexParallelGraph, abs_of_nonneg]
  exact mul_nonneg (by omega) (Int.natCast_nonneg k)

/-- `coprimeObstructionMultidegree g D` is unit-properly balanced relative to `∅`. -/
theorem isUnitProperlyBalanced_coprimeObstructionMultidegree {g : ℕ} (hg : 2 ≤ g) (D : ℤ)
    (hngcd : Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1) ≠ 1) :
    (coprimeObstructionGraph g D).IsUnitProperlyBalanced ∅ (coprimeObstructionMultidegree g D) := by
  refine ⟨fun Z ↦ ?_, by simp⟩
  have h0 : (coprimeObstructionGraph g D).SatisfiesBasicInequality
      (coprimeObstructionMultidegree g D) {0} := by
    rw [satisfiesBasicInequality_iff,
      abs_caporasoDiscrepancy_coprimeObstructionMultidegree hg D hngcd]
  rcases fin_two_subset_cases Z with rfl | rfl | rfl | rfl
  · exact (coprimeObstructionGraph g D).satisfiesBasicInequality_empty _
  · exact h0
  · rw [← (coprimeObstructionGraph g D).satisfiesBasicInequality_compl_iff]
    have hc : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    rwa [hc]
  · exact (coprimeObstructionGraph g D).satisfiesBasicInequality_univ _

/-- `coprimeObstructionMultidegree g D` is not unit-strictly balanced relative to `∅`. -/
theorem not_isUnitStrictlyBalanced_coprimeObstructionMultidegree {g : ℕ} (hg : 2 ≤ g) (D : ℤ)
    (hngcd : Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1) ≠ 1) :
    ¬ (coprimeObstructionGraph g D).IsUnitStrictlyBalanced ∅
      (coprimeObstructionMultidegree g D) := by
  intro h
  have hlink : 0 < (coprimeObstructionGraph g D).halfEdgeLink 0 1 := by
    rw [halfEdgeLink_twoVertexParallelGraph]; have := two_le_coprimeObstructionEdgeCount g D
    simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte]; omega
  have hmem := h.2 {0} (singleton_nonempty 0) (by decide : ({0} : Finset (Fin 2)) ≠ univ)
    (abs_caporasoDiscrepancy_coprimeObstructionMultidegree hg D hngcd)
    0 (mem_singleton_self 0) 1 (by decide : (1 : Fin 2) ∈ ({0} : Finset (Fin 2))ᶜ) hlink
  simp at hmem

/-- **Master coprimality equivalence for quasi-stable dual graphs.** For every `g ≥ 2` and `D : ℤ`,
every unit-properly balanced multidegree of degree `D` on every genus-`g` quasi-stable dual graph
is unit-stably balanced iff `gcd(2 * g - 2, D - g + 1) = 1`. -/
theorem forall_isUnitProperlyBalanced_imp_isUnitStablyBalanced_iff_gcd_eq_one
    {g : ℕ} (hg : 2 ≤ g) (D : ℤ) :
    (∀ (G : DualGraph.{0, 0} Empty) (E : Finset G.Vertex) (d : G.Vertex → ℤ),
      G.arithmeticGenus = g → G.IsQuasiStableGraph E → divDeg d = D →
      G.IsUnitProperlyBalanced E d → G.IsUnitStablyBalanced E d) ↔
    Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1) = 1 := by
  refine ⟨fun hall ↦ ?_, fun hgcd G E d hgen hqs hdeg hupb ↦ ?_⟩
  · by_contra hngcd
    have hst := hall (coprimeObstructionGraph g D) ∅ (coprimeObstructionMultidegree g D)
      (arithmeticGenus_coprimeObstructionGraph hg D hngcd)
      (isStable_coprimeObstructionGraph hg D hngcd).isQuasiStableGraph_empty
      (divDeg_coprimeObstructionMultidegree g D)
      (isUnitProperlyBalanced_coprimeObstructionMultidegree hg D hngcd)
    exact not_isUnitStrictlyBalanced_coprimeObstructionMultidegree hg D hngcd
      hst.isUnitStrictlyBalanced
  · exact G.isUnitStablyBalanced_of_gcd_eq_one (hgen ▸ hg)
      (by simpa only [hgen, hdeg] using hgcd)
      (fun v hv ↦ (hqs.2.1 v hv).canonicalDivisor_eq) hqs.2.2.2 hupb

/-- **Master coprimality equivalence for quasi-p-stable dual graphs.** For every `g ≥ 3` and
`D : ℤ`, every unit-properly balanced multidegree of degree `D` on every genus-`g` quasi-p-stable
dual graph is unit-stably balanced iff `gcd(2 * g - 2, D - g + 1) = 1`. -/
theorem forall_isQuasiPStableGraph_isUnitStablyBalanced_iff_gcd_eq_one
    {g : ℕ} (hg : 3 ≤ g) (D : ℤ) :
    (∀ (G : DualGraph.{0, 0} Empty) (cusps : G.Vertex → ℕ) (E T : Finset G.Vertex)
      (d : G.Vertex → ℤ),
      G.arithmeticGenus = g → G.IsQuasiPStableGraph cusps E T → divDeg d = D →
      G.IsUnitProperlyBalanced E d → G.IsUnitStablyBalanced E d) ↔
    Int.gcd (2 * (g : ℤ) - 2) (D - (g : ℤ) + 1) = 1 := by
  refine ⟨fun hall ↦ ?_, fun hgcd G cusps E T d hgen hqps hdeg hupb ↦ ?_⟩
  · by_contra hngcd
    have hqs := (isStable_coprimeObstructionGraph (by omega) D hngcd).isQuasiStableGraph_empty
    have hqps := hqs.isQuasiPStableGraph_of_no_ellipticTail
      (by rw [arithmeticGenus_coprimeObstructionGraph (by omega) D hngcd]; exact hg)
      (not_isEllipticTailSubcurve_coprimeObstructionGraph g D)
    have hst := hall (coprimeObstructionGraph g D) (fun _ ↦ 0) ∅ ∅
      (coprimeObstructionMultidegree g D)
      (arithmeticGenus_coprimeObstructionGraph (by omega) D hngcd) hqps
      (divDeg_coprimeObstructionMultidegree g D)
      (isUnitProperlyBalanced_coprimeObstructionMultidegree (by omega) D hngcd)
    exact not_isUnitStrictlyBalanced_coprimeObstructionMultidegree (by omega) D hngcd
      hst.isUnitStrictlyBalanced
  · exact G.isUnitStablyBalanced_of_gcd_eq_one (by omega)
      (by simpa only [hgen, hdeg] using hgcd)
      (fun v hv ↦ (hqps.2.2.2.1 v hv).1.canonicalDivisor_eq) hqps.2.2.2.2.2.2.1 hupb

end CoprimeObstruction

/-! ### Concrete witnesses -/

section ConcreteWitnesses

/-- The genus-`2` theta graph `thetaGraph` is stable. -/
theorem isStable_thetaGraph : thetaGraph.IsStable :=
  thetaGraph.isStable_iff.mpr fun v ↦ by
    rw [logCanonicalDegree_def, numMarkings_of_isEmpty, Nat.cast_zero, add_zero, valence_thetaGraph]
    fin_cases v <;> decide

/-- Blowing up edge `0` of `thetaGraph` yields a genus-`2` quasi-stable graph with bridge
`{none}`. -/
theorem isQuasiStableGraph_subdivideEdge_thetaGraph :
    (thetaGraph.subdivideEdge 0).IsQuasiStableGraph {none} := by
  simpa using isStable_thetaGraph.isQuasiStableGraph_empty.subdivideEdge
    (e := (0 : Fin 3)) (by simp) (by simp)

/-- On `thetaGraph`, `![1, 1]` is unit-stably balanced relative to `∅`. -/
theorem isUnitStablyBalanced_canonicalDivisor_thetaGraph :
    thetaGraph.IsUnitStablyBalanced ∅ ![1, 1] := by
  rw [← canonicalDivisor_thetaGraph]
  exact thetaGraph.isUnitStablyBalanced_canonicalDivisor_empty
    (by simp [arithmeticGenus_thetaGraph])

/-- `twoVertexParallelGraph 2 1 1` with one cusp on vertex `0` is p-stable of genus `3`, and
blowing up that cusp yields a genus-`3` quasi-p-stable graph with tacnodal bridge `{none}`. -/
theorem isQuasiPStableGraph_blowupCusp_genusThreeWitness :
    (twoVertexParallelGraph 2 1 1 (by omega)).IsPStableGraph ![1, 0] ∧
      ((twoVertexParallelGraph 2 1 1 (by omega)).blowupCusp 0 (by simp)).IsQuasiPStableGraph
        (fun x : Option (Fin 2) ↦ x.elim 0 fun w ↦ if w = 0 then 0 else (![1, 0] : Fin 2 → ℕ) w)
        {none} {none} := by
  have hp : (twoVertexParallelGraph 2 1 1 (by omega)).IsPStableGraph ![1, 0] :=
    ⟨by simp, fun v ↦ by fin_cases v <;> simp, fun v ↦ by fin_cases v <;> simp,
      not_isEllipticTailSubcurve_twoVertexParallelGraph 2 1 1 le_rfl⟩
  exact ⟨hp, by simpa using hp.blowupCusp_isQuasiPStableGraph (v := 0) (by simp)⟩

/-- At `g = 3, D = 12` (`gcd(4, 10) = 2 ≠ 1`), `coprimeObstructionGraph 3 12` is a genus-`3`
quasi-p-stable graph with a degree-`12` unit-properly balanced multidegree failing unit-stable
balance. -/
theorem coprimeObstructionGraph_three_twelve_witness :
    (coprimeObstructionGraph 3 12).arithmeticGenus = 3 ∧
      (coprimeObstructionGraph 3 12).IsQuasiPStableGraph (fun _ ↦ 0) ∅ ∅ ∧
      divDeg (coprimeObstructionMultidegree 3 12) = 12 ∧
      (coprimeObstructionGraph 3 12).IsUnitProperlyBalanced ∅ (coprimeObstructionMultidegree 3 12) ∧
      ¬ (coprimeObstructionGraph 3 12).IsUnitStablyBalanced ∅
        (coprimeObstructionMultidegree 3 12) := by
  have hg2 : 2 ≤ (3 : ℕ) := by decide
  have hngcd : Int.gcd (2 * (3 : ℤ) - 2) (12 - (3 : ℤ) + 1) ≠ 1 := by decide
  have hqs := (isStable_coprimeObstructionGraph hg2 12 hngcd).isQuasiStableGraph_empty
  have hqps := hqs.isQuasiPStableGraph_of_no_ellipticTail
    (by rw [arithmeticGenus_coprimeObstructionGraph hg2 12 hngcd])
    (not_isEllipticTailSubcurve_coprimeObstructionGraph 3 12)
  exact ⟨arithmeticGenus_coprimeObstructionGraph hg2 12 hngcd, hqps,
    divDeg_coprimeObstructionMultidegree 3 12,
    isUnitProperlyBalanced_coprimeObstructionMultidegree hg2 12 hngcd,
    fun h ↦ not_isUnitStrictlyBalanced_coprimeObstructionMultidegree hg2 12 hngcd
      h.isUnitStrictlyBalanced⟩

/-- Vertex `0` of `twoVertexParallelGraph 1 1 2` is an elliptic tail vertex, refuting
`IsPStableGraph (fun _ ↦ 0)`, while `contractEllipticTail` preserves arithmetic genus `3`. -/
theorem ellipticTail_contractEllipticTail_witness :
    (twoVertexParallelGraph 1 1 2 le_rfl).IsEllipticTailVertex 0 ∧
      ¬ (twoVertexParallelGraph 1 1 2 le_rfl).IsPStableGraph (fun _ ↦ 0) ∧
      ((twoVertexParallelGraph 1 1 2 le_rfl).contractEllipticTail
        (valence_twoVertexParallelGraph 1 1 2 le_rfl 0)).arithmeticGenus = 3 := by
  have het : (twoVertexParallelGraph 1 1 2 le_rfl).IsEllipticTailVertex 0 := ⟨by simp, by simp⟩
  refine ⟨het, fun h ↦ h.2.2.2 {0} het.isEllipticTailSubcurve_singleton, ?_⟩
  rw [arithmeticGenus_contractEllipticTail]; simp

end ConcreteWitnesses

end DualGraph

end TauCeti
