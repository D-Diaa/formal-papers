module

public import PaperLib.Computability.ComputableStructure.Composite

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Copy Decomposition and Isomorphism Degrees of Composite Structures

This module develops the copy decomposition and isomorphism characterization for computably
composite structures over positive-arity relational languages, building on
`PaperLib.Computability.ComputableStructure.Composite`:

1. **Computable-copy decomposition (`copies_are_composite`)**: given any computable copy
   `M : ComputableCopy (compositeLanguage L_S L_C)` isomorphic to `ComputableCopy.composite S A`,
   defines the extracted computable base copy `extractedBaseCopy L_S L_C M` and uniformly
   computable fiber family `extractedFiberCopy L_S L_C M`, proves
   `S ≃[L_S] G` and fiberwise `(A x) ≃[L_C] B (θ x)`, and constructs a computable isomorphism
   (`isoDeg = ⊥`) between `ComputableCopy.composite G B` and `M`.
2. **Isomorphism characterization (`compositeEquiv`)**: establishes the canonical bijection
   between composite isomorphisms `CompositeCarrier S A ≃[compositeLanguage L_S L_C]
   CompositeCarrier G B` and pairs `(θ, ψ)` consisting of a base isomorphism `θ : S ≃[L_S] G` and
   fiber isomorphisms `ψ x : A x ≃[L_C] B (θ x)`.

## Main declarations

- `FirstOrder.Language.extractedBaseCopy`, `FirstOrder.Language.extractedFiberCopy`,
  `FirstOrder.Language.extractedFiberCopy_isUniformlyComputableOn`,
  `FirstOrder.Language.copies_are_composite`.
- `FirstOrder.Language.compositeBaseEquiv`, `FirstOrder.Language.compositeFiberEquiv`,
  `FirstOrder.Language.compositeIsoOfFamily`, `FirstOrder.Language.compositeEquiv`.
-/

@[expose] public section

open scoped Computability
open Encodable

namespace FirstOrder.Language

open FirstOrder

section Helpers

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_comp_pred {α β : Type*} [Primcodable α] [Primcodable β]
    (p : β → Prop) {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

end Helpers

/-! ### 1. Computable-Copy Decomposition -/

section CopyDecomposition

/-- Base subset extracted from `M : ComputableCopy (compositeLanguage L_S L_C)` as the locus
`{ m ∈ M | μ(m, m) }`. -/
def extractedBaseCarrier (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    (M : ComputableCopy (compositeLanguage L_S L_C)) : Set ℕ :=
  { n : ℕ | ∃ hn : n ∈ M.carrier,
    @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str 2
      (muRelSymbol L_S L_C) ![⟨n, hn⟩, ⟨n, hn⟩] }

theorem mem_extractedBaseCarrier_iff {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    (M : ComputableCopy (compositeLanguage L_S L_C)) (n : ℕ) :
    n ∈ extractedBaseCarrier L_S L_C M ↔
      n ∈ M.carrier ∧ relAtomCode 2 0 [n, n] ∈ M.diagram := by
  let _ := M.str
  constructor
  · rintro ⟨hn, hrel⟩
    refine ⟨hn, ?_⟩
    rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff]
    exact ⟨muRelSymbol L_S L_C, ![⟨n, hn⟩, ⟨n, hn⟩], encodeRel_muRelSymbol L_S L_C,
      by simp, hrel⟩
  · rintro ⟨hn, hdiag⟩
    rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff] at hdiag
    obtain ⟨r, xs, hr, hargs, hrel⟩ := hdiag
    rcases r with r | ⟨r | r⟩
    · cases r
      have hx0 : xs 0 = ⟨n, hn⟩ := by
        have h0 := congrArg (·[0]?) hargs
        simp only [List.getElem?_ofFn, Nat.reduceLT, ↓reduceDIte, List.getElem?_cons_zero,
          Option.some.injEq] at h0
        exact Subtype.ext h0
      have hx1 : xs 1 = ⟨n, hn⟩ := by
        have h1 := congrArg (·[1]?) hargs
        simp only [List.getElem?_ofFn, Nat.one_lt_two, ↓reduceDIte, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at h1
        exact Subtype.ext h1
      have hxs : xs = ![⟨n, hn⟩, ⟨n, hn⟩] := funext fun i ↦ by fin_cases i <;> simp [hx0, hx1]
      exact ⟨hn, hxs ▸ hrel⟩
    · change 2 * (2 * ComputableLanguage.encodeRel (L := L_S) r) + 1 = 0 at hr; omega
    · change 2 * (2 * ComputableLanguage.encodeRel (L := L_C) r + 1) + 1 = 0 at hr; omega

theorem computablePred_extractedBaseCarrier (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    (M : ComputableCopy (compositeLanguage L_S L_C)) :
    ComputablePred (· ∈ extractedBaseCarrier L_S L_C M) := by
  have hcode : Computable fun n : ℕ ↦ relAtomCode 2 0 [n, n] :=
    (primrec_relAtomCode.comp
      ((Primrec.const 2).pair ((Primrec.const 0).pair
        (Primrec.list_cons.comp Primrec.id
          (Primrec.list_cons.comp Primrec.id (Primrec.const [])))))).to_comp
  exact (computablePred_and M.carrier_computable
    (computablePred_comp_pred (· ∈ M.diagram) M.computablePred_diagram hcode)).of_eq
    fun n ↦ (mem_extractedBaseCarrier_iff M n).symm

/-- Induced `L_S`-structure on `extractedBaseCarrier L_S L_C M`. -/
@[instance_reducible]
def extractedBaseStr (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C)) :
    L_S.Structure (extractedBaseCarrier L_S L_C M) where
  funMap {_} f := isEmptyElim f
  RelMap {n} R xs :=
    @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n (baseRelSymbol R)
      fun i ↦ ⟨(xs i).1, (xs i).2.1⟩

private lemma extractedBase_rel_computablePred (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    (M : ComputableCopy (compositeLanguage L_S L_C)) :
    ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      (∀ c ∈ p.2.2, c ∈ M.carrier ∧ relAtomCode 2 0 [c, c] ∈ M.diagram) ∧
      relAtomCode p.1 (2 * (2 * p.2.1) + 1) p.2.2 ∈ M.diagram := by
  have hmemCode : Computable fun q : (ℕ × ℕ × List ℕ) × ℕ ↦ relAtomCode 2 0 [q.2, q.2] :=
    (primrec_relAtomCode.comp ((Primrec.const 2).pair ((Primrec.const 0).pair
      (Primrec.list_cons.comp Primrec.snd
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to_comp
  have hmem : ComputablePred fun q : (ℕ × ℕ × List ℕ) × ℕ ↦
      q.2 ∈ M.carrier ∧ relAtomCode 2 0 [q.2, q.2] ∈ M.diagram :=
    computablePred_and
      (computablePred_comp_pred (· ∈ M.carrier) M.carrier_computable Computable.snd)
      (computablePred_comp_pred (· ∈ M.diagram) M.computablePred_diagram hmemCode)
  have hmemList : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      ∀ c ∈ p.2.2, c ∈ M.carrier ∧ relAtomCode 2 0 [c, c] ∈ M.diagram :=
    ComputablePred.forall_mem_list (Computable.snd.comp Computable.snd) hmem
  have hrelCode : Computable fun p : ℕ × ℕ × List ℕ ↦
      relAtomCode p.1 (2 * (2 * p.2.1) + 1) p.2.2 :=
    (primrec_relAtomCode.comp <| Primrec.fst.pair <|
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)))
        (Primrec.const 1)).pair (Primrec.snd.comp Primrec.snd)).to_comp
  exact computablePred_and hmemList
    (computablePred_comp_pred (· ∈ M.diagram) M.computablePred_diagram hrelCode)

theorem extractedBase_isComputableOn (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C)) :
    @IsComputableOn L_S _ (extractedBaseCarrier L_S L_C M)
      ⟨Subtype.val, Subtype.val_injective⟩ (extractedBaseStr L_S L_C M) := by
  let _ := M.str
  have hBaseC := computablePred_extractedBaseCarrier L_S L_C M
  rw [@isComputableOn_of_isRelational_iff L_S _ _ (extractedBaseCarrier L_S L_C M)
    ⟨Subtype.val, Subtype.val_injective⟩ (extractedBaseStr L_S L_C M)]
  refine ⟨hBaseC.of_eq fun k ↦ ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨⟨_, hk⟩, heq⟩ ↦ heq ▸ hk⟩, ?_⟩
  refine (extractedBase_rel_computablePred L_S L_C M).of_eq fun ⟨n, rCode, args⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨hmem, hdiag⟩
    rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff] at hdiag
    obtain ⟨R', zs, hr', hargs', hrel'⟩ := hdiag
    rcases R' with R' | ⟨R | Q⟩
    · rcases n with _ | _ | _ | k <;> try exact Empty.elim R'
      cases R'
      change 0 = 2 * (2 * rCode) + 1 at hr'; omega
    · have hr : ComputableLanguage.encodeRel (L := L_S) R = rCode := by
        change 2 * (2 * ComputableLanguage.encodeRel (L := L_S) R) + 1 =
          2 * (2 * rCode) + 1 at hr'
        omega
      have hzs : ∀ i : Fin n, (zs i).1 ∈ extractedBaseCarrier L_S L_C M := fun i ↦
        (mem_extractedBaseCarrier_iff M (zs i).1).mpr
          (hmem _ (hargs' ▸ List.mem_ofFn.mpr ⟨i, rfl⟩))
      let xs : Fin n → extractedBaseCarrier L_S L_C M := fun i ↦ ⟨(zs i).1, hzs i⟩
      have hxsEq : (fun i ↦ (⟨(xs i).1, (xs i).2.1⟩ : M.carrier)) = zs :=
        funext fun _ ↦ Subtype.ext rfl
      refine ⟨R, xs, hr, hargs', ?_⟩
      change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n (baseRelSymbol R)
        (fun i ↦ ⟨(xs i).1, (xs i).2.1⟩)
      rw [hxsEq]; exact hrel'
    · change 2 * (2 * ComputableLanguage.encodeRel (L := L_C) Q + 1) + 1 =
        2 * (2 * rCode) + 1 at hr'
      omega
  · rintro ⟨R, xs, hr, hargs, hrel⟩
    refine ⟨?_, ?_⟩
    · intro c hc; rw [← hargs, List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc
      exact (mem_extractedBaseCarrier_iff M (xs i).1).mp (xs i).2
    · rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff]
      refine ⟨baseRelSymbol R, fun i ↦ ⟨(xs i).1, (xs i).2.1⟩, ?_, hargs, hrel⟩
      rw [encodeRel_baseRelSymbol, hr]

/-- Computable base copy `G : ComputableCopy L_S` extracted from
`M : ComputableCopy (compositeLanguage L_S L_C)`. -/
def extractedBaseCopy (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C)) :
    ComputableCopy L_S where
  carrier := extractedBaseCarrier L_S L_C M
  carrier_computable := computablePred_extractedBaseCarrier L_S L_C M
  str := extractedBaseStr L_S L_C M
  isComputable := extractedBase_isComputableOn L_S L_C M

@[simp]
theorem extractedBaseCopy_carrier_eq (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C)) :
    (extractedBaseCopy L_S L_C M).carrier = extractedBaseCarrier L_S L_C M := rfl

/-- Fiber subset extracted from `M : ComputableCopy (compositeLanguage L_S L_C)` over a base
element `g : (extractedBaseCopy L_S L_C M).carrier`: `{ b ∈ M | μ(b, g) ∧ b ≠ g }`. -/
def extractedFiberCarrier (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (g : (extractedBaseCopy L_S L_C M).carrier) : Set ℕ :=
  { b : ℕ | ∃ hb : b ∈ M.carrier,
    @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str 2
      (muRelSymbol L_S L_C) ![⟨b, hb⟩, ⟨g.1, g.2.1⟩] ∧ b ≠ g.1 }

theorem mem_extractedFiberCarrier_iff {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (g : (extractedBaseCopy L_S L_C M).carrier) (b : ℕ) :
    b ∈ extractedFiberCarrier L_S L_C M g ↔
      b ∈ M.carrier ∧ b ≠ g.1 ∧ relAtomCode 2 0 [b, g.1] ∈ M.diagram := by
  let _ := M.str
  constructor
  · rintro ⟨hb, hrel, hne⟩
    refine ⟨hb, hne, ?_⟩
    rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff]
    exact ⟨muRelSymbol L_S L_C, ![⟨b, hb⟩, ⟨g.1, g.2.1⟩], encodeRel_muRelSymbol L_S L_C,
      by simp, hrel⟩
  · rintro ⟨hb, hne, hdiag⟩
    rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff] at hdiag
    obtain ⟨r, xs, hr, hargs, hrel⟩ := hdiag
    rcases r with r | ⟨r | r⟩
    · cases r
      have hx0 : xs 0 = ⟨b, hb⟩ := by
        have h0 := congrArg (·[0]?) hargs
        simp only [List.getElem?_ofFn, Nat.reduceLT, ↓reduceDIte, List.getElem?_cons_zero,
          Option.some.injEq] at h0
        exact Subtype.ext h0
      have hx1 : xs 1 = ⟨g.1, g.2.1⟩ := by
        have h1 := congrArg (·[1]?) hargs
        simp only [List.getElem?_ofFn, Nat.one_lt_two, ↓reduceDIte, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at h1
        exact Subtype.ext h1
      have hxs : xs = ![⟨b, hb⟩, ⟨g.1, g.2.1⟩] := funext fun i ↦ by
        fin_cases i <;> simp [hx0, hx1]
      exact ⟨hb, hxs ▸ hrel, hne⟩
    · change 2 * (2 * ComputableLanguage.encodeRel (L := L_S) r) + 1 = 0 at hr; omega
    · change 2 * (2 * ComputableLanguage.encodeRel (L := L_C) r + 1) + 1 = 0 at hr; omega

theorem computablePred_extractedFiberCarrier (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (g : (extractedBaseCopy L_S L_C M).carrier) :
    ComputablePred (· ∈ extractedFiberCarrier L_S L_C M g) := by
  have hcode : Computable fun b : ℕ ↦ relAtomCode 2 0 [b, g.1] :=
    (primrec_relAtomCode.comp
      ((Primrec.const 2).pair ((Primrec.const 0).pair
        (Primrec.list_cons.comp Primrec.id
          (Primrec.list_cons.comp (Primrec.const g.1) (Primrec.const [])))))).to_comp
  exact (computablePred_and M.carrier_computable
    (computablePred_and (Computable.id.computablePred_eq (Computable.const g.1)).not
      (computablePred_comp_pred (· ∈ M.diagram) M.computablePred_diagram hcode))).of_eq
    fun b ↦ (mem_extractedFiberCarrier_iff M g b).symm

/-- Induced `L_C`-structure on `extractedFiberCarrier L_S L_C M g`. -/
@[instance_reducible]
def extractedFiberStr (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational] [L_C.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (g : (extractedBaseCopy L_S L_C M).carrier) :
    L_C.Structure (extractedFiberCarrier L_S L_C M g) where
  funMap {_} f := isEmptyElim f
  RelMap {n} Q as' :=
    @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n (compRelSymbol Q)
      fun i ↦ ⟨(as' i).1, (as' i).2.1⟩

private lemma extractedFiber_rel_computablePred (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (g : (extractedBaseCopy L_S L_C M).carrier) :
    ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      (∀ c ∈ p.2.2, c ∈ M.carrier ∧ c ≠ g.1 ∧ relAtomCode 2 0 [c, g.1] ∈ M.diagram) ∧
      relAtomCode p.1 (2 * (2 * p.2.1 + 1) + 1) p.2.2 ∈ M.diagram := by
  have hmemCode : Computable fun q : (ℕ × ℕ × List ℕ) × ℕ ↦ relAtomCode 2 0 [q.2, g.1] :=
    (primrec_relAtomCode.comp ((Primrec.const 2).pair ((Primrec.const 0).pair
      (Primrec.list_cons.comp Primrec.snd
        (Primrec.list_cons.comp (Primrec.const g.1) (Primrec.const [])))))).to_comp
  have hmem : ComputablePred fun q : (ℕ × ℕ × List ℕ) × ℕ ↦
      q.2 ∈ M.carrier ∧ q.2 ≠ g.1 ∧ relAtomCode 2 0 [q.2, g.1] ∈ M.diagram :=
    computablePred_and
      (computablePred_comp_pred (· ∈ M.carrier) M.carrier_computable Computable.snd)
      (computablePred_and (Computable.snd.computablePred_eq (Computable.const g.1)).not
        (computablePred_comp_pred (· ∈ M.diagram) M.computablePred_diagram hmemCode))
  have hmemList : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      ∀ c ∈ p.2.2, c ∈ M.carrier ∧ c ≠ g.1 ∧ relAtomCode 2 0 [c, g.1] ∈ M.diagram :=
    ComputablePred.forall_mem_list (Computable.snd.comp Computable.snd) hmem
  have hrelCode : Computable fun p : ℕ × ℕ × List ℕ ↦
      relAtomCode p.1 (2 * (2 * p.2.1 + 1) + 1) p.2.2 :=
    (primrec_relAtomCode.comp <| Primrec.fst.pair <|
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
            (Primrec.const 1)))
        (Primrec.const 1)).pair (Primrec.snd.comp Primrec.snd)).to_comp
  exact computablePred_and hmemList
    (computablePred_comp_pred (· ∈ M.diagram) M.computablePred_diagram hrelCode)

theorem extractedFiber_isComputableOn (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational] [L_C.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (g : (extractedBaseCopy L_S L_C M).carrier) :
    @IsComputableOn L_C _ (extractedFiberCarrier L_S L_C M g)
      ⟨Subtype.val, Subtype.val_injective⟩ (extractedFiberStr L_S L_C M g) := by
  let _ := M.str
  have hFibC := computablePred_extractedFiberCarrier L_S L_C M g
  rw [@isComputableOn_of_isRelational_iff L_C _ _ (extractedFiberCarrier L_S L_C M g)
    ⟨Subtype.val, Subtype.val_injective⟩ (extractedFiberStr L_S L_C M g)]
  refine ⟨hFibC.of_eq fun k ↦ ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨⟨_, hk⟩, heq⟩ ↦ heq ▸ hk⟩, ?_⟩
  refine (extractedFiber_rel_computablePred L_S L_C M g).of_eq fun ⟨n, rCode, args⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨hmem, hdiag⟩
    rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff] at hdiag
    obtain ⟨Q', zs, hr', hargs', hrel'⟩ := hdiag
    rcases Q' with Q' | ⟨R | Q⟩
    · rcases n with _ | _ | _ | k <;> try exact Empty.elim Q'
      cases Q'
      change 0 = 2 * (2 * rCode + 1) + 1 at hr'; omega
    · change 2 * (2 * ComputableLanguage.encodeRel (L := L_S) R) + 1 =
        2 * (2 * rCode + 1) + 1 at hr'
      omega
    · have hr : ComputableLanguage.encodeRel (L := L_C) Q = rCode := by
        change 2 * (2 * ComputableLanguage.encodeRel (L := L_C) Q + 1) + 1 =
          2 * (2 * rCode + 1) + 1 at hr'
        omega
      have hzs : ∀ i : Fin n, (zs i).1 ∈ extractedFiberCarrier L_S L_C M g := fun i ↦
        (mem_extractedFiberCarrier_iff M g (zs i).1).mpr
          (hmem _ (hargs' ▸ List.mem_ofFn.mpr ⟨i, rfl⟩))
      let as' : Fin n → extractedFiberCarrier L_S L_C M g := fun i ↦ ⟨(zs i).1, hzs i⟩
      have hasEq : (fun i ↦ (⟨(as' i).1, (as' i).2.1⟩ : M.carrier)) = zs :=
        funext fun _ ↦ Subtype.ext rfl
      refine ⟨Q, as', hr, hargs', ?_⟩
      change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n (compRelSymbol Q)
        (fun i ↦ ⟨(as' i).1, (as' i).2.1⟩)
      rw [hasEq]; exact hrel'
  · rintro ⟨Q, as', hr, hargs, hrel⟩
    refine ⟨?_, ?_⟩
    · intro c hc; rw [← hargs, List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc
      exact (mem_extractedFiberCarrier_iff M g (as' i).1).mp (as' i).2
    · rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff]
      refine ⟨compRelSymbol Q, fun i ↦ ⟨(as' i).1, (as' i).2.1⟩, ?_, hargs, hrel⟩
      rw [encodeRel_compRelSymbol, hr]

/-- Computable fiber copy `B_g : ComputableCopy L_C` extracted from
`M : ComputableCopy (compositeLanguage L_S L_C)` at base vertex `g`. -/
def extractedFiberCopy (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational] [L_C.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (g : (extractedBaseCopy L_S L_C M).carrier) :
    ComputableCopy L_C where
  carrier := extractedFiberCarrier L_S L_C M g
  carrier_computable := computablePred_extractedFiberCarrier L_S L_C M g
  str := extractedFiberStr L_S L_C M g
  isComputable := extractedFiber_isComputableOn L_S L_C M g

@[simp]
theorem extractedFiberCopy_carrier_eq (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational] [L_C.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (g : (extractedBaseCopy L_S L_C M).carrier) :
    (extractedFiberCopy L_S L_C M g).carrier = extractedFiberCarrier L_S L_C M g := rfl

theorem extractedFiberCopy_isUniformlyComputableOn (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] [L_S.IsRelational] [L_C.IsRelational]
    (M : ComputableCopy (compositeLanguage L_S L_C)) :
    ComputableCopy.IsUniformlyComputableOn (extractedBaseCopy L_S L_C M).carrier
      (extractedFiberCopy L_S L_C M) := by
  let G := extractedBaseCopy L_S L_C M
  let B := extractedFiberCopy L_S L_C M
  have hcode : Computable fun p : ℕ × ℕ ↦ relAtomCode 2 0 [p.2, p.1] :=
    (primrec_relAtomCode.comp ((Primrec.const 2).pair ((Primrec.const 0).pair
      (Primrec.list_cons.comp Primrec.snd
        (Primrec.list_cons.comp Primrec.fst (Primrec.const [])))))).to_comp
  have hpred1 := computablePred_and
    (computablePred_comp_pred (· ∈ G.carrier) G.carrier_computable Computable.fst) <|
    computablePred_and
      (computablePred_comp_pred (· ∈ M.carrier) M.carrier_computable Computable.snd) <|
      computablePred_and (Computable.snd.computablePred_eq Computable.fst).not
        (computablePred_comp_pred (· ∈ M.diagram) M.computablePred_diagram hcode)
  have hcode2 : Computable fun p : (ℕ × ℕ × ℕ × List ℕ) × ℕ ↦
      relAtomCode 2 0 [p.2, p.1.1] :=
    (primrec_relAtomCode.comp ((Primrec.const 2).pair ((Primrec.const 0).pair
      (Primrec.list_cons.comp Primrec.snd
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.const [])))))).to_comp
  have hmem : ComputablePred fun p : (ℕ × ℕ × ℕ × List ℕ) × ℕ ↦
      p.2 ∈ M.carrier ∧ p.2 ≠ p.1.1 ∧ relAtomCode 2 0 [p.2, p.1.1] ∈ M.diagram :=
    computablePred_and
      (computablePred_comp_pred (· ∈ M.carrier) M.carrier_computable Computable.snd) <|
      computablePred_and
        (Computable.snd.computablePred_eq (Computable.fst.comp Computable.fst)).not
        (computablePred_comp_pred (· ∈ M.diagram) M.computablePred_diagram hcode2)
  have hmemList : ComputablePred fun q : ℕ × ℕ × ℕ × List ℕ ↦
      ∀ c ∈ q.2.2.2, c ∈ M.carrier ∧ c ≠ q.1 ∧ relAtomCode 2 0 [c, q.1] ∈ M.diagram :=
    ComputablePred.forall_mem_list
      (Computable.snd.comp (Computable.snd.comp Computable.snd)) hmem
  have hrelCode : Computable fun q : ℕ × ℕ × ℕ × List ℕ ↦
      relAtomCode q.2.1 (2 * (2 * q.2.2.1 + 1) + 1) q.2.2.2 :=
    (primrec_relAtomCode.comp <| (Primrec.fst.comp Primrec.snd).pair <|
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.const 2)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.const 1)))
        (Primrec.const 1)).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have hpred2 := computablePred_and
    (computablePred_comp_pred (· ∈ G.carrier) G.carrier_computable Computable.fst) <|
    computablePred_and hmemList
      (computablePred_comp_pred (· ∈ M.diagram) M.computablePred_diagram hrelCode)
  refine ComputableCopy.isUniformlyComputableOn_of_isRelational_rel G.carrier B
    G.carrier_computable ?_ ?_
  · refine hpred1.of_eq fun ⟨g, b⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨hg, hbM, hne, hdiag⟩
      exact ⟨hg, (mem_extractedFiberCarrier_iff M ⟨g, hg⟩ b).mpr ⟨hbM, hne, hdiag⟩⟩
    · rintro ⟨hg, hb⟩
      obtain ⟨hbM, hne, hdiag⟩ := (mem_extractedFiberCarrier_iff M ⟨g, hg⟩ b).mp hb
      exact ⟨hg, hbM, hne, hdiag⟩
  · refine hpred2.of_eq fun ⟨g, n, rCode, args⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨hg, hlist, hdiag⟩
      let _ := M.str
      rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff] at hdiag
      obtain ⟨Q', zs, hr', hargs', hrel'⟩ := hdiag
      rcases Q' with Q' | ⟨R | Q⟩
      · rcases n with _ | _ | _ | k <;> try exact Empty.elim Q'
        cases Q'
        change 0 = 2 * (2 * rCode + 1) + 1 at hr'; omega
      · change 2 * (2 * ComputableLanguage.encodeRel (L := L_S) R) + 1 =
          2 * (2 * rCode + 1) + 1 at hr'
        omega
      · have hr : ComputableLanguage.encodeRel (L := L_C) Q = rCode := by
          change 2 * (2 * ComputableLanguage.encodeRel (L := L_C) Q + 1) + 1 =
            2 * (2 * rCode + 1) + 1 at hr'
          omega
        have hzs : ∀ i : Fin n, (zs i).1 ∈ (B ⟨g, hg⟩).carrier := fun i ↦ by
          obtain ⟨hbM, hne, hdg⟩ := hlist _ (hargs' ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)
          exact (mem_extractedFiberCarrier_iff M ⟨g, hg⟩ (zs i).1).mpr ⟨hbM, hne, hdg⟩
        let as' : Fin n → (B ⟨g, hg⟩).carrier := fun i ↦ ⟨(zs i).1, hzs i⟩
        have hasEq : (fun i ↦ (⟨(as' i).1, (as' i).2.1⟩ : M.carrier)) = zs :=
          funext fun _ ↦ Subtype.ext rfl
        refine ⟨hg, Q, as', hr, hargs', ?_⟩
        change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n (compRelSymbol Q)
          (fun i ↦ ⟨(as' i).1, (as' i).2.1⟩)
        rw [hasEq]; exact hrel'
    · rintro ⟨hg, Q, as', hr, hargs, hrel⟩
      let _ := M.str
      refine ⟨hg, ?_, ?_⟩
      · intro c hc; rw [← hargs, List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc
        exact (mem_extractedFiberCarrier_iff M ⟨g, hg⟩ (as' i).1).mp (as' i).2
      · rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff]
        refine ⟨compRelSymbol Q, fun i ↦ ⟨(as' i).1, (as' i).2.1⟩, ?_, hargs, hrel⟩
        rw [encodeRel_compRelSymbol, hr]

/-- **Proposition (Every computable copy of a composite structure is composite)**:
if `M : ComputableCopy (compositeLanguage L_S L_C)` is isomorphic to `ComputableCopy.composite S A`,
then the extracted base copy `G = extractedBaseCopy L_S L_C M` and uniformly computable fiber
copies `B = extractedFiberCopy L_S L_C M` satisfy `S ≃[L_S] G`, fiberwise `A x ≃[L_C] B (θ x)`,
and `ComputableCopy.composite G B` is computably isomorphic (`isoDeg = ⊥`) to `M`. -/
theorem copies_are_composite {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    [L_S.IsRelational] [L_C.IsRelational] [IsEmpty (L_C.Relations 0)]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C)
    (hA_unif : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (ρ : (ComputableCopy.composite S A hA_unif).carrier ≃[compositeLanguage L_S L_C] M.carrier) :
    let G := extractedBaseCopy L_S L_C M
    let B := extractedFiberCopy L_S L_C M
    let hB := extractedFiberCopy_isUniformlyComputableOn L_S L_C M
    (∃ (θ : S.carrier ≃[L_S] G.carrier),
      ∀ x : S.carrier, Nonempty ((A x).carrier ≃[L_C] (B (θ x)).carrier)) ∧
    ∃ η : (ComputableCopy.composite G B hB).carrier ≃[compositeLanguage L_S L_C] M.carrier,
      (ComputableCopy.composite G B hB).isoDeg η = ⊥ := by
  classical
  let _ := S.str; let _ : ∀ x, L_C.Structure (A x).carrier := fun x ↦ (A x).str
  let _ := M.str
  let G := extractedBaseCopy L_S L_C M
  let B := extractedFiberCopy L_S L_C M
  let hB := extractedFiberCopy_isUniformlyComputableOn L_S L_C M
  let _ := G.str; let _ : ∀ g, L_C.Structure (B g).carrier := fun g ↦ (B g).str
  let _ := (ComputableCopy.composite S A hA_unif).str
  let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
  let _ := (ComputableCopy.composite G B hB).str
  let ρc : CompositeCarrier S.carrier (fun x ↦ (A x).carrier) ≃[compositeLanguage L_S L_C]
      M.carrier := ρ.comp (ComputableCopy.compositeEquiv S A hA_unif)
  have hBaseMem : ∀ m : M.carrier, m.1 ∈ G.carrier ↔
      ∃ x : S.carrier, ρc (Sum.inl x) = m := fun m ↦ by
    constructor
    · intro hm
      have hmu : @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str 2
          (muRelSymbol L_S L_C) ![m, m] := by
        simpa [Subtype.eta] using hm.2
      have hmu' := (ρc.symm.map_rel (n := 2) (muRelSymbol L_S L_C) ![m, m]).mpr hmu
      have hcomp : (⇑ρc.symm ∘ ![m, m]) = ![ρc.symm m, ρc.symm m] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp, ← mem_base_iff_relMap_mu_self] at hmu'
      obtain ⟨x, hx⟩ := hmu'
      exact ⟨x, by rw [← hx, ρc.apply_symm_apply]⟩
    · rintro ⟨x, rfl⟩
      have hmu : @Structure.RelMap (compositeLanguage L_S L_C) _
          (compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)) 2
          (muRelSymbol L_S L_C) ![Sum.inl x, Sum.inl x] :=
        (mem_base_iff_relMap_mu_self (Sum.inl x)).mp ⟨x, rfl⟩
      have hmu' := (ρc.map_rel (n := 2) (muRelSymbol L_S L_C) ![Sum.inl x, Sum.inl x]).mpr hmu
      have hcomp : (⇑ρc ∘ ![Sum.inl x, Sum.inl x]) = ![ρc (Sum.inl x), ρc (Sum.inl x)] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp] at hmu'
      exact ⟨(ρc (Sum.inl x)).2, hmu'⟩
  have hFibMem : ∀ (x : S.carrier) (hx : (ρc (Sum.inl x) : ℕ) ∈ G.carrier) (m : M.carrier),
      m.1 ∈ (B ⟨(ρc (Sum.inl x) : ℕ), hx⟩).carrier ↔
        ∃ a : (A x).carrier, ρc (Sum.inr ⟨x, a⟩) = m := fun x hx m ↦ by
    let g : G.carrier := ⟨(ρc (Sum.inl x) : ℕ), hx⟩
    constructor
    · intro hm
      obtain ⟨hb, hrel, hne⟩ := hm
      have hne' : ρc.symm m ≠ Sum.inl x := fun heq ↦ hne (by
        have := congrArg (fun u ↦ (ρc u : ℕ)) heq; simpa using this)
      have hmu' : @Structure.RelMap (compositeLanguage L_S L_C) _
          (compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)) 2
          (muRelSymbol L_S L_C) ![ρc.symm m, Sum.inl x] := by
        have hm' := (ρc.symm.map_rel (n := 2) (muRelSymbol L_S L_C) ![m, ρc (Sum.inl x)]).mpr
          (by simpa [g] using hrel)
        have hcomp : (⇑ρc.symm ∘ ![m, ρc (Sum.inl x)]) = ![ρc.symm m, Sum.inl x] := by
          ext i; fin_cases i <;> simp
        rwa [hcomp] at hm'
      obtain ⟨a, ha⟩ := (mem_comp_iff_relMap_mu_ne (ρc.symm m) x).mpr ⟨hmu', hne'⟩
      exact ⟨a, by rw [← ha, ρc.apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩
      have hmu := ((mem_comp_iff_relMap_mu_ne (L_S := L_S) (L_C := L_C)
        (Sum.inr ⟨x, a⟩ : CompositeCarrier S.carrier (fun x ↦ (A x).carrier)) x).mp ⟨a, rfl⟩).1
      have hmu' := (ρc.map_rel (n := 2) (muRelSymbol L_S L_C)
        ![(Sum.inr ⟨x, a⟩ : CompositeCarrier S.carrier (fun x ↦ (A x).carrier)), Sum.inl x]).mpr
        hmu
      have hcomp : (⇑ρc ∘ ![(Sum.inr ⟨x, a⟩ : CompositeCarrier S.carrier (fun x ↦ (A x).carrier)),
          Sum.inl x]) = ![ρc (Sum.inr ⟨x, a⟩), ρc (Sum.inl x)] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp] at hmu'
      have hne : (ρc (Sum.inr ⟨x, a⟩) : ℕ) ≠ (ρc (Sum.inl x) : ℕ) := fun heq ↦ by
        have := ρc.injective (Subtype.ext heq); cases this
      exact ⟨(ρc (Sum.inr ⟨x, a⟩)).2, hmu', hne⟩
  let θ : S.carrier ≃[L_S] G.carrier :=
    { toFun := fun x ↦ ⟨(ρc (Sum.inl x) : ℕ), (hBaseMem (ρc (Sum.inl x))).mpr ⟨x, rfl⟩⟩
      invFun := fun g ↦ Classical.choose ((hBaseMem ⟨g.1, g.2.1⟩).mp g.2)
      left_inv := fun x ↦ by
        have hspec := Classical.choose_spec
          ((hBaseMem ⟨(ρc (Sum.inl x) : ℕ), (ρc (Sum.inl x)).2⟩).mp
            ((hBaseMem (ρc (Sum.inl x))).mpr ⟨x, rfl⟩))
        exact Sum.inl.inj
          (ρc.injective (Subtype.ext (congrArg (Subtype.val : M.carrier → ℕ) hspec)))
      right_inv := fun g ↦ by
        have hspec := Classical.choose_spec ((hBaseMem ⟨g.1, g.2.1⟩).mp g.2)
        exact Subtype.ext (congrArg (Subtype.val : M.carrier → ℕ) hspec)
      map_fun' := fun f ↦ isEmptyElim f
      map_rel' := fun {n} R xs ↦ by
        have hcomp : (fun i ↦ (⟨((ρc (Sum.inl (xs i)) : ℕ)),
            ((hBaseMem (ρc (Sum.inl (xs i)))).mpr ⟨xs i, rfl⟩).1⟩ : M.carrier)) =
            (⇑ρc ∘ (Sum.inl ∘ xs)) := funext fun _ ↦ Subtype.ext rfl
        have hrel := ρc.map_rel (n := n) (baseRelSymbol R) (Sum.inl ∘ xs)
        rw [composite_relMap_base] at hrel
        change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n (baseRelSymbol R)
          (fun i ↦ ⟨(ρc (Sum.inl (xs i)) : ℕ), _⟩) ↔ Structure.RelMap R xs
        rw [hcomp]; exact hrel }
  refine ⟨⟨θ, fun x ↦ ⟨?_⟩⟩, ?_⟩
  · exact
      { toFun := fun a ↦ ⟨(ρc (Sum.inr ⟨x, a⟩) : ℕ),
          (hFibMem x (θ x).2 (ρc (Sum.inr ⟨x, a⟩))).mpr ⟨a, rfl⟩⟩
        invFun := fun b ↦
          Classical.choose ((hFibMem x (θ x).2 ⟨b.1, b.2.1⟩).mp b.2)
        left_inv := fun a ↦ by
          have hspec := Classical.choose_spec
            ((hFibMem x (θ x).2 ⟨(ρc (Sum.inr ⟨x, a⟩) : ℕ), (ρc (Sum.inr ⟨x, a⟩)).2⟩).mp
              ((hFibMem x (θ x).2 (ρc (Sum.inr ⟨x, a⟩))).mpr ⟨a, rfl⟩))
          have hinj := ρc.injective (Subtype.ext (congrArg (Subtype.val : M.carrier → ℕ) hspec))
          exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hinj)).2
        right_inv := fun b ↦ by
          have hspec := Classical.choose_spec ((hFibMem x (θ x).2 ⟨b.1, b.2.1⟩).mp b.2)
          exact Subtype.ext (congrArg (Subtype.val : M.carrier → ℕ) hspec)
        map_fun' := fun f ↦ isEmptyElim f
        map_rel' := fun {n} Q as' ↦ by
          have hcomp : (fun i ↦ (⟨(ρc (Sum.inr ⟨x, as' i⟩) : ℕ),
              ((hFibMem x (θ x).2 (ρc (Sum.inr ⟨x, as' i⟩))).mpr ⟨as' i, rfl⟩).1⟩ : M.carrier)) =
              (⇑ρc ∘ fun i ↦ Sum.inr ⟨x, as' i⟩) := funext fun _ ↦ Subtype.ext rfl
          have hrel := ρc.map_rel (n := n) (compRelSymbol Q) (fun i ↦ Sum.inr ⟨x, as' i⟩)
          rw [composite_relMap_comp] at hrel
          change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n (compRelSymbol Q)
            (fun i ↦ ⟨(ρc (Sum.inr ⟨x, as' i⟩) : ℕ), _⟩) ↔ Structure.RelMap Q as'
          rw [hcomp]; exact hrel }
  · have hBCast : ∀ {g₁ g₂ : G.carrier}, g₁.1 = g₂.1 → ∀ {k : ℕ},
        k ∈ (B g₁).carrier → k ∈ (B g₂).carrier := fun {g₁ g₂} hg {k} hk ↦ (Subtype.ext hg) ▸ hk
    have hDisj : ∀ (g₁ g₂ : G.carrier) (b : (B g₂).carrier), g₁.1 ≠ b.1 := fun g₁ g₂ b heq ↦ by
      obtain ⟨x₁, hx₁⟩ := (hBaseMem ⟨g₁.1, g₁.2.1⟩).mp g₁.2
      obtain ⟨x₂, hx₂⟩ := (hBaseMem ⟨g₂.1, g₂.2.1⟩).mp g₂.2
      have hb' : b.1 ∈ (B ⟨(ρc (Sum.inl x₂) : ℕ), (θ x₂).2⟩).carrier :=
        hBCast (congrArg (Subtype.val : M.carrier → ℕ) hx₂).symm b.2
      obtain ⟨a₂, ha₂⟩ := (hFibMem x₂ (θ x₂).2 ⟨b.1, b.2.1⟩).mp hb'
      have hEqM : ρc (Sum.inl x₁) = ρc (Sum.inr ⟨x₂, a₂⟩) := by
        rw [hx₁, ha₂]; exact Subtype.ext heq
      cases ρc.injective hEqM
    have hFibUniq : ∀ {g₁ g₂ : G.carrier} {b₁ : (B g₁).carrier} {b₂ : (B g₂).carrier},
        b₁.1 = b₂.1 → g₁ = g₂ := fun {g₁ g₂ b₁ b₂} heq ↦ by
      obtain ⟨x₁, hx₁⟩ := (hBaseMem ⟨g₁.1, g₁.2.1⟩).mp g₁.2
      obtain ⟨x₂, hx₂⟩ := (hBaseMem ⟨g₂.1, g₂.2.1⟩).mp g₂.2
      have hb₁ : b₁.1 ∈ (B ⟨(ρc (Sum.inl x₁) : ℕ), (θ x₁).2⟩).carrier :=
        hBCast (congrArg (Subtype.val : M.carrier → ℕ) hx₁).symm b₁.2
      have hb₂ : b₂.1 ∈ (B ⟨(ρc (Sum.inl x₂) : ℕ), (θ x₂).2⟩).carrier :=
        hBCast (congrArg (Subtype.val : M.carrier → ℕ) hx₂).symm b₂.2
      obtain ⟨a₁, ha₁⟩ := (hFibMem x₁ (θ x₁).2 ⟨b₁.1, b₁.2.1⟩).mp hb₁
      obtain ⟨a₂, ha₂⟩ := (hFibMem x₂ (θ x₂).2 ⟨b₂.1, b₂.2.1⟩).mp hb₂
      have hEqM : ρc (Sum.inr ⟨x₁, a₁⟩) = ρc (Sum.inr ⟨x₂, a₂⟩) := by
        rw [ha₁, ha₂]; exact Subtype.ext heq
      obtain rfl : x₁ = x₂ := (Sigma.mk.inj_iff.mp (Sum.inr.inj (ρc.injective hEqM))).1
      exact Subtype.ext (congrArg (Subtype.val : M.carrier → ℕ) (hx₁.symm.trans hx₂))
    let toM : CompositeCarrier G.carrier (fun g ↦ (B g).carrier) → M.carrier
      | Sum.inl g => ⟨g.1, g.2.1⟩
      | Sum.inr ⟨_, b⟩ => ⟨b.1, b.2.1⟩
    have htoM_bij : Function.Bijective toM := by
      constructor
      · intro z₁ z₂ h
        rcases z₁ with g₁ | ⟨g₁, b₁⟩ <;> rcases z₂ with g₂ | ⟨g₂, b₂⟩
        · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : M.carrier → ℕ) h))
        · exact absurd (congrArg (Subtype.val : M.carrier → ℕ) h) (hDisj g₁ g₂ b₂)
        · exact absurd (congrArg (Subtype.val : M.carrier → ℕ) h).symm (hDisj g₂ g₁ b₁)
        · obtain rfl : g₁ = g₂ := hFibUniq (congrArg (Subtype.val : M.carrier → ℕ) h)
          exact congrArg (fun b ↦ (Sum.inr ⟨g₁, b⟩ : CompositeCarrier G.carrier _))
            (Subtype.ext (congrArg (Subtype.val : M.carrier → ℕ) h))
      · intro m
        rcases hrz : ρc.symm m with x | ⟨x, a⟩
        · have hm : m.1 ∈ G.carrier := (hBaseMem m).mpr ⟨x, by rw [← hrz, ρc.apply_symm_apply]⟩
          exact ⟨Sum.inl ⟨m.1, hm⟩, Subtype.ext rfl⟩
        · have hm : m.1 ∈ (B (θ x)).carrier := (hFibMem x (θ x).2 m).mpr
            ⟨a, by rw [← hrz, ρc.apply_symm_apply]⟩
          exact ⟨Sum.inr ⟨θ x, ⟨m.1, hm⟩⟩, Subtype.ext rfl⟩
    let eM := Equiv.ofBijective toM htoM_bij
    have heM_val : ∀ z : CompositeCarrier G.carrier (fun g ↦ (B g).carrier),
        (eM z : ℕ) = match z with | Sum.inl g => g.1 | Sum.inr ⟨_, b⟩ => b.1 := fun z ↦ by
      rcases z with g | ⟨g, b⟩ <;> rfl
    let η₀ : CompositeCarrier G.carrier (fun g ↦ (B g).carrier) ≃[compositeLanguage L_S L_C]
        M.carrier :=
      { toEquiv := eM
        map_fun' := fun f ↦ isEmptyElim f
        map_rel' := fun {n} r xs ↦ by
          rcases r with r | ⟨R | Q⟩
          · rcases n with _ | _ | _ | k <;> try exact Empty.elim r
            cases r
            have hxs : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
            have hcex : (⇑eM ∘ xs) = ![eM (xs 0), eM (xs 1)] := funext fun i ↦ by
              fin_cases i <;> rfl
            change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str 2
                (muRelSymbol L_S L_C) (⇑eM ∘ xs) ↔
              @Structure.RelMap (compositeLanguage L_S L_C) _
                (compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)) 2
                (muRelSymbol L_S L_C) xs
            rw [hcex]; conv_rhs => rw [hxs]
            rw [composite_relMap_mu]
            constructor
            · intro hmu
              have hmu' := (ρc.symm.map_rel (n := 2) (muRelSymbol L_S L_C)
                ![eM (xs 0), eM (xs 1)]).mpr hmu
              have hcomp : (⇑ρc.symm ∘ ![eM (xs 0), eM (xs 1)]) =
                  ![ρc.symm (eM (xs 0)), ρc.symm (eM (xs 1))] := funext fun i ↦ by
                fin_cases i <;> rfl
              rw [hcomp, composite_relMap_mu] at hmu'
              rcases hmu' with ⟨x, a, h0, h1⟩ | ⟨x, h0, h1⟩
              · have hg1 : eM (xs 1) = ⟨(θ x).1, (θ x).2.1⟩ := Subtype.ext (by
                  change (eM (xs 1) : ℕ) = (ρc (Sum.inl x) : ℕ)
                  simpa using congrArg (fun u ↦ (ρc u : ℕ)) h1)
                have hm0 : (eM (xs 0) : ℕ) ∈ (B (θ x)).carrier :=
                  (hFibMem x (θ x).2 _).mpr ⟨a, by rw [← h0, ρc.apply_symm_apply]⟩
                have hxs0 : xs 0 = Sum.inr ⟨θ x, ⟨(eM (xs 0) : ℕ), hm0⟩⟩ :=
                  eM.injective (Subtype.ext rfl)
                have hxs1 : xs 1 = Sum.inl (θ x) := eM.injective hg1
                exact Or.inl ⟨θ x, ⟨(eM (xs 0) : ℕ), hm0⟩, hxs0, hxs1⟩
              · have hm0 : (eM (xs 0) : ℕ) ∈ G.carrier :=
                  (hBaseMem _).mpr ⟨x, by rw [← h0, ρc.apply_symm_apply]⟩
                have hEqM : eM (xs 0) = eM (xs 1) := by
                  have h0' := congrArg ρc h0; have h1' := congrArg ρc h1
                  simp only [Equiv.apply_symm_apply] at h0' h1'; exact h0'.trans h1'.symm
                have hxs0 : xs 0 = Sum.inl ⟨(eM (xs 0) : ℕ), hm0⟩ := eM.injective (Subtype.ext rfl)
                have hxs1 : xs 1 = Sum.inl ⟨(eM (xs 0) : ℕ), hm0⟩ :=
                  eM.injective (hEqM.symm.trans (Subtype.ext rfl))
                exact Or.inr ⟨⟨(eM (xs 0) : ℕ), hm0⟩, hxs0, hxs1⟩
            · rintro (⟨g, b, h0, h1⟩ | ⟨g, h0, h1⟩)
              · rw [h0, h1]
                change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str 2
                  (muRelSymbol L_S L_C) ![⟨b.1, b.2.1⟩, ⟨g.1, g.2.1⟩]
                exact b.2.2.1
              · rw [h0, h1]
                change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str 2
                  (muRelSymbol L_S L_C) ![⟨g.1, g.2.1⟩, ⟨g.1, g.2.1⟩]
                exact g.2.2
          · change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n (baseRelSymbol R)
                (⇑eM ∘ xs) ↔
              @Structure.RelMap (compositeLanguage L_S L_C) _
                (compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)) n
                (baseRelSymbol R) xs
            rw [composite_relMap_base_iff_exists]
            constructor
            · intro hrel
              have hrel' := (ρc.symm.map_rel (n := n) (baseRelSymbol R) (⇑eM ∘ xs)).mpr hrel
              rw [composite_relMap_base_iff_exists] at hrel'
              obtain ⟨xs', hxs', _⟩ := hrel'
              have hbase : ∀ i : Fin n, (eM (xs i) : ℕ) ∈ G.carrier := fun i ↦ by
                have hi := congrFun hxs' i
                refine (hBaseMem (eM (xs i))).mpr ⟨xs' i, ?_⟩
                have := congrArg ρc hi; simpa using this.symm
              let gs : Fin n → G.carrier := fun i ↦ ⟨(eM (xs i) : ℕ), hbase i⟩
              have hxsEq : xs = Sum.inl ∘ gs := funext fun i ↦ eM.injective (Subtype.ext rfl)
              refine ⟨gs, hxsEq, ?_⟩
              change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n
                (baseRelSymbol R) fun i ↦ ⟨(gs i).1, (gs i).2.1⟩
              have hfn : (fun i ↦ (⟨(gs i).1, (gs i).2.1⟩ : M.carrier)) = (⇑eM ∘ xs) :=
                funext fun _ ↦ Subtype.ext rfl
              rwa [hfn]
            · rintro ⟨gs, rfl, hrel⟩
              have hfn : (⇑eM ∘ (Sum.inl ∘ gs)) = fun i ↦ (⟨(gs i).1, (gs i).2.1⟩ : M.carrier) :=
                funext fun _ ↦ Subtype.ext rfl
              rw [hfn]; exact hrel
          · change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n (compRelSymbol Q)
                (⇑eM ∘ xs) ↔
              @Structure.RelMap (compositeLanguage L_S L_C) _
                (compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)) n
                (compRelSymbol Q) xs
            rw [composite_relMap_comp_iff_exists]
            constructor
            · intro hrel
              rcases Nat.eq_zero_or_pos n with rfl | hn
              · exact isEmptyElim Q
              · have hrel' := (ρc.symm.map_rel (n := n) (compRelSymbol Q) (⇑eM ∘ xs)).mpr hrel
                rw [composite_relMap_comp_iff_exists] at hrel'
                obtain ⟨x, as', has', _⟩ := hrel'
                have hfib : ∀ i : Fin n, (eM (xs i) : ℕ) ∈ (B (θ x)).carrier := fun i ↦ by
                  have hi := congrFun has' i
                  refine (hFibMem x (θ x).2 (eM (xs i))).mpr ⟨as' i, ?_⟩
                  have := congrArg ρc hi; simpa using this.symm
                let bs : Fin n → (B (θ x)).carrier := fun i ↦ ⟨(eM (xs i) : ℕ), hfib i⟩
                have hxsEq : xs = (fun i ↦ Sum.inr ⟨θ x, bs i⟩) :=
                  funext fun i ↦ eM.injective (Subtype.ext rfl)
                refine ⟨θ x, bs, hxsEq, ?_⟩
                change @Structure.RelMap (compositeLanguage L_S L_C) M.carrier M.str n
                  (compRelSymbol Q) fun i ↦ ⟨(bs i).1, (bs i).2.1⟩
                have hfn : (fun i ↦ (⟨(bs i).1, (bs i).2.1⟩ : M.carrier)) = (⇑eM ∘ xs) :=
                  funext fun _ ↦ Subtype.ext rfl
                rwa [hfn]
            · rintro ⟨g, bs, rfl, hrel⟩
              have hfn : (⇑eM ∘ fun i ↦ Sum.inr ⟨g, bs i⟩) =
                  fun i ↦ (⟨(bs i).1, (bs i).2.1⟩ : M.carrier) :=
                funext fun _ ↦ Subtype.ext rfl
              rw [hfn]; exact hrel }
    let η : (ComputableCopy.composite G B hB).carrier ≃[compositeLanguage L_S L_C] M.carrier :=
      η₀.comp (ComputableCopy.compositeEquiv G B hB).symm
    refine ⟨η, ?_⟩
    rw [ComputableCopy.isoDeg_def, codedMapDeg_def, TuringDegree.ofFun_eq_bot_iff]
    let dec : ℕ → ℕ := fun n ↦
      if n ∈ (ComputableCopy.composite G B hB).carrier then
        (if n.unpair.1 = 0 then n.unpair.2 else n.unpair.2.unpair.2) + 1
      else 0
    have hinner : Computable fun n : ℕ ↦
        (if n.unpair.1 = 0 then n.unpair.2 else n.unpair.2.unpair.2) + 1 :=
      Computable.succ.comp <| ComputablePred.ite
        (Computable.snd.comp Computable.unpair)
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))
        ((Computable.fst.comp Computable.unpair).computablePred_eq (Computable.const 0))
    have hdec : Computable dec := ComputablePred.ite
      hinner (Computable.const 0)
      (ComputableCopy.composite G B hB).carrier_computable
    refine hdec.of_eq fun n ↦ ?_
    by_cases hn : n ∈ (ComputableCopy.composite G B hB).carrier
    · obtain ⟨z, hz⟩ : ∃ z, ComputableCopy.compositeEquiv G B hB z = ⟨n, hn⟩ :=
        (ComputableCopy.compositeEquiv G B hB).toEquiv.surjective ⟨n, hn⟩
      have hzn : ComputableCopy.compositeEmb G B z = n := by
        simpa [ComputableCopy.compositeEquiv_val] using
          congrArg (Subtype.val : (ComputableCopy.composite G B hB).carrier → ℕ) hz
      have hη0 : ∀ w : CompositeCarrier G.carrier (fun g ↦ (B g).carrier),
          (η₀ w : ℕ) = (eM w : ℕ) := fun _ ↦ rfl
      have hηval : (η ⟨n, hn⟩ : ℕ) =
          if n.unpair.1 = 0 then n.unpair.2 else n.unpair.2.unpair.2 := by
        have hcomp : η ⟨n, hn⟩ = η₀ z := by
          simp [η, ← hz]
        rw [hcomp, hη0, heM_val]
        rcases z with g | ⟨g, b⟩
        · rw [ComputableCopy.compositeEmb_inl] at hzn
          have hn0 : n = Nat.pair 0 g.1 := hzn.symm
          rw [hn0]; simp
        · rw [ComputableCopy.compositeEmb_inr] at hzn
          have hn1 : n = Nat.pair 1 (Nat.pair g.1 b.1) := hzn.symm
          rw [hn1]; simp
      have happ := @codedMapFun_apply (ComputableCopy.composite G B hB).carrier M.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ η ⟨n, hn⟩
      dsimp only [Function.Embedding.coeFn_mk] at happ
      rw [happ]
      simp [dec, hn, hηval]
    · have hnm : n ∉ Set.range (⟨Subtype.val, Subtype.val_injective⟩ :
          (ComputableCopy.composite G B hB).carrier ↪ ℕ) := by
        rintro ⟨⟨k, hk⟩, rfl⟩; exact hn hk
      have hnot := @codedMapFun_of_notMem (ComputableCopy.composite G B hB).carrier M.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ η n hnm
      rw [hnot]
      simp [dec, hn]

end CopyDecomposition

/-! ### 2. Isomorphism Characterization (`compositeEquiv`) -/

section CompositeEquivs

variable {L_S L_C : Language.{0, 0}}
  {S G : Type*} {A : S → Type*} {B : G → Type*}
  [L_S.Structure S] [L_S.Structure G] [∀ x, L_C.Structure (A x)] [∀ g, L_C.Structure (B g)]

/-- A composite isomorphism sends every base element into the base summand. -/
theorem compositeBaseEquiv_mem
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B))
    (x : S) : ∃ g : G, ρ (Sum.inl x) = Sum.inl g := by
  let _ := compositeStructure L_S L_C S A
  let _ := compositeStructure L_S L_C G B
  have hmu := (mem_base_iff_relMap_mu_self (L_S := L_S) (L_C := L_C)
    (Sum.inl x : CompositeCarrier S A)).mp ⟨x, rfl⟩
  have hmu' := (ρ.map_rel (n := 2) (muRelSymbol L_S L_C) ![Sum.inl x, Sum.inl x]).mpr hmu
  have hcomp : (⇑ρ ∘ ![Sum.inl x, Sum.inl x]) = ![ρ (Sum.inl x), ρ (Sum.inl x)] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp, ← mem_base_iff_relMap_mu_self (A := B)] at hmu'
  exact hmu'

/-- The inverse of a composite isomorphism sends every base element into the base summand. -/
theorem compositeBaseEquiv_inv_mem
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B))
    (g : G) :
    let _ := compositeStructure L_S L_C S A
    let _ := compositeStructure L_S L_C G B
    ∃ x : S, ρ.symm (Sum.inl g) = Sum.inl x := by
  let _ := compositeStructure L_S L_C S A
  let _ := compositeStructure L_S L_C G B
  have hmu := (mem_base_iff_relMap_mu_self (L_S := L_S) (L_C := L_C)
    (Sum.inl g : CompositeCarrier G B)).mp ⟨g, rfl⟩
  have hmu' := (ρ.symm.map_rel (n := 2) (muRelSymbol L_S L_C) ![Sum.inl g, Sum.inl g]).mpr hmu
  have hcomp : (⇑ρ.symm ∘ ![Sum.inl g, Sum.inl g]) = ![ρ.symm (Sum.inl g), ρ.symm (Sum.inl g)] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp, ← mem_base_iff_relMap_mu_self (A := A)] at hmu'
  exact hmu'

/-- Base isomorphism `S ≃[L_S] G` induced by a composite isomorphism
`ρ : CompositeCarrier S A ≃[compositeLanguage L_S L_C] CompositeCarrier G B`. -/
noncomputable def compositeBaseEquiv [L_S.IsRelational]
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B)) :
    S ≃[L_S] G :=
  let _ := compositeStructure L_S L_C S A
  let _ := compositeStructure L_S L_C G B
  { toFun := fun x ↦ Classical.choose (compositeBaseEquiv_mem ρ x)
    invFun := fun g ↦ Classical.choose (compositeBaseEquiv_inv_mem ρ g)
    left_inv := fun x ↦ by
      have hg := Classical.choose_spec (compositeBaseEquiv_mem ρ x)
      have hx := Classical.choose_spec
        (compositeBaseEquiv_inv_mem ρ (Classical.choose (compositeBaseEquiv_mem ρ x)))
      have h1 : ρ.symm (ρ (Sum.inl x)) =
          ρ.symm (Sum.inl (Classical.choose (compositeBaseEquiv_mem ρ x))) :=
        congrArg ρ.symm hg
      rw [ρ.symm_apply_apply, hx] at h1
      exact (Sum.inl.inj h1).symm
    right_inv := fun g ↦ by
      have hx := Classical.choose_spec (compositeBaseEquiv_inv_mem ρ g)
      have hg := Classical.choose_spec
        (compositeBaseEquiv_mem ρ (Classical.choose (compositeBaseEquiv_inv_mem ρ g)))
      have h1 : ρ (ρ.symm (Sum.inl g)) =
          ρ (Sum.inl (Classical.choose (compositeBaseEquiv_inv_mem ρ g))) :=
        congrArg ρ hx
      rw [ρ.apply_symm_apply, hg] at h1
      exact (Sum.inl.inj h1).symm
    map_fun' := fun f ↦ isEmptyElim f
    map_rel' := fun {n} R xs ↦ by
      have hcomp : (Sum.inl ∘ fun i ↦ Classical.choose (compositeBaseEquiv_mem ρ (xs i))) =
          (⇑ρ ∘ (Sum.inl ∘ xs)) :=
        funext fun i ↦ (Classical.choose_spec (compositeBaseEquiv_mem ρ (xs i))).symm
      have hrel := ρ.map_rel (n := n) (baseRelSymbol R) (Sum.inl ∘ xs)
      rw [composite_relMap_base] at hrel
      change Structure.RelMap (L := L_S) R
          (fun i ↦ Classical.choose (compositeBaseEquiv_mem ρ (xs i))) ↔
        Structure.RelMap R xs
      rw [← composite_relMap_base (L_S := L_S) (L_C := L_C) (A := B) R, hcomp]
      exact hrel }

@[simp]
theorem compositeBaseEquiv_inl [L_S.IsRelational]
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B))
    (x : S) :
    ρ (Sum.inl x) = Sum.inl (compositeBaseEquiv ρ x) :=
  Classical.choose_spec (compositeBaseEquiv_mem ρ x)

theorem compositeBaseEquiv_symm_inl [L_S.IsRelational]
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B))
    (g : G) :
    let _ := compositeStructure L_S L_C S A
    let _ := compositeStructure L_S L_C G B
    ρ.symm (Sum.inl g) = Sum.inl ((compositeBaseEquiv ρ).symm g) := by
  let _ := compositeStructure L_S L_C S A
  let _ := compositeStructure L_S L_C G B
  have h := compositeBaseEquiv_inl ρ ((compositeBaseEquiv ρ).symm g)
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg ρ.symm h.symm).trans (ρ.symm_apply_apply _)

/-- A composite isomorphism sends each element of fiber `A x` into fiber
`B (compositeBaseEquiv ρ x)`. -/
theorem compositeFiberEquiv_mem [L_S.IsRelational]
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B))
    (x : S) (a : A x) :
    ∃ b : B (compositeBaseEquiv ρ x),
      ρ (Sum.inr ⟨x, a⟩) = Sum.inr ⟨compositeBaseEquiv ρ x, b⟩ := by
  let _ := compositeStructure L_S L_C S A
  let _ := compositeStructure L_S L_C G B
  have hmu := (mem_comp_iff_relMap_mu_ne (L_S := L_S) (L_C := L_C) (Sum.inr ⟨x, a⟩) x).mp ⟨a, rfl⟩
  have hmu' := (ρ.map_rel (n := 2) (muRelSymbol L_S L_C) ![Sum.inr ⟨x, a⟩, Sum.inl x]).mpr hmu.1
  have hcomp : (⇑ρ ∘ ![Sum.inr ⟨x, a⟩, Sum.inl x]) =
      ![ρ (Sum.inr ⟨x, a⟩), Sum.inl (compositeBaseEquiv ρ x)] := by
    ext i; fin_cases i
    · rfl
    · simp [compositeBaseEquiv_inl]
  have hne : ρ (Sum.inr ⟨x, a⟩) ≠ Sum.inl (compositeBaseEquiv ρ x) := fun heq ↦ by
    rw [← compositeBaseEquiv_inl ρ x] at heq
    cases ρ.injective heq
  rw [hcomp] at hmu'
  exact (mem_comp_iff_relMap_mu_ne (ρ (Sum.inr ⟨x, a⟩)) (compositeBaseEquiv ρ x)).mpr ⟨hmu', hne⟩

/-- The inverse of a composite isomorphism sends each element of fiber `B (compositeBaseEquiv ρ x)`
back into fiber `A x`. -/
theorem compositeFiberEquiv_inv_mem [L_S.IsRelational]
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B))
    (x : S) (b : B (compositeBaseEquiv ρ x)) :
    let _ := compositeStructure L_S L_C S A
    let _ := compositeStructure L_S L_C G B
    ∃ a : A x, ρ.symm (Sum.inr ⟨compositeBaseEquiv ρ x, b⟩) = Sum.inr ⟨x, a⟩ := by
  let _ := compositeStructure L_S L_C S A
  let _ := compositeStructure L_S L_C G B
  have hmu := (mem_comp_iff_relMap_mu_ne (L_S := L_S) (L_C := L_C)
    (Sum.inr ⟨compositeBaseEquiv ρ x, b⟩) (compositeBaseEquiv ρ x)).mp ⟨b, rfl⟩
  have hmu' := (ρ.symm.map_rel (n := 2) (muRelSymbol L_S L_C)
    ![Sum.inr ⟨compositeBaseEquiv ρ x, b⟩, Sum.inl (compositeBaseEquiv ρ x)]).mpr hmu.1
  have hcomp : (⇑ρ.symm ∘ ![Sum.inr ⟨compositeBaseEquiv ρ x, b⟩,
      Sum.inl (compositeBaseEquiv ρ x)]) =
      ![ρ.symm (Sum.inr ⟨compositeBaseEquiv ρ x, b⟩), Sum.inl x] := by
    ext i; fin_cases i
    · rfl
    · change ρ.symm (Sum.inl (compositeBaseEquiv ρ x)) = Sum.inl x
      rw [← compositeBaseEquiv_inl ρ x, ρ.symm_apply_apply]
  have hne : ρ.symm (Sum.inr ⟨compositeBaseEquiv ρ x, b⟩) ≠ Sum.inl x := fun heq ↦ by
    have h := congrArg ρ heq
    rw [ρ.apply_symm_apply, compositeBaseEquiv_inl ρ x] at h
    cases h
  rw [hcomp] at hmu'
  exact (mem_comp_iff_relMap_mu_ne (ρ.symm (Sum.inr ⟨compositeBaseEquiv ρ x, b⟩)) x).mpr
    ⟨hmu', hne⟩

/-- Fiber isomorphism `A x ≃[L_C] B (compositeBaseEquiv ρ x)` induced by a composite isomorphism
`ρ : CompositeCarrier S A ≃[compositeLanguage L_S L_C] CompositeCarrier G B`. -/
noncomputable def compositeFiberEquiv [L_S.IsRelational] [L_C.IsRelational]
    [IsEmpty (L_C.Relations 0)]
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B))
    (x : S) : A x ≃[L_C] B (compositeBaseEquiv ρ x) :=
  let _ := compositeStructure L_S L_C S A
  let _ := compositeStructure L_S L_C G B
  { toFun := fun a ↦ Classical.choose (compositeFiberEquiv_mem ρ x a)
    invFun := fun b ↦ Classical.choose (compositeFiberEquiv_inv_mem ρ x b)
    left_inv := fun a ↦ by
      have hb := Classical.choose_spec (compositeFiberEquiv_mem ρ x a)
      have ha := Classical.choose_spec
        (compositeFiberEquiv_inv_mem ρ x (Classical.choose (compositeFiberEquiv_mem ρ x a)))
      have h1 : ρ.symm (ρ (Sum.inr ⟨x, a⟩)) =
          ρ.symm (Sum.inr ⟨compositeBaseEquiv ρ x,
            Classical.choose (compositeFiberEquiv_mem ρ x a)⟩) :=
        congrArg ρ.symm hb
      rw [ρ.symm_apply_apply, ha] at h1
      exact (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2).symm
    right_inv := fun b ↦ by
      have ha := Classical.choose_spec (compositeFiberEquiv_inv_mem ρ x b)
      have hb := Classical.choose_spec
        (compositeFiberEquiv_mem ρ x (Classical.choose (compositeFiberEquiv_inv_mem ρ x b)))
      have h1 : ρ (ρ.symm (Sum.inr ⟨compositeBaseEquiv ρ x, b⟩)) =
          ρ (Sum.inr ⟨x, Classical.choose (compositeFiberEquiv_inv_mem ρ x b)⟩) := congrArg ρ ha
      rw [ρ.apply_symm_apply, hb] at h1
      exact (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2).symm
    map_fun' := fun f ↦ isEmptyElim f
    map_rel' := fun {n} Q as' ↦ by
      have hcomp : (fun i ↦ Sum.inr ⟨compositeBaseEquiv ρ x,
          Classical.choose (compositeFiberEquiv_mem ρ x (as' i))⟩) =
          (⇑ρ ∘ fun i ↦ Sum.inr ⟨x, as' i⟩) :=
        funext fun i ↦ (Classical.choose_spec (compositeFiberEquiv_mem ρ x (as' i))).symm
      have hrel := ρ.map_rel (n := n) (compRelSymbol Q) (fun i ↦ Sum.inr ⟨x, as' i⟩)
      rw [composite_relMap_comp] at hrel
      change Structure.RelMap (L := L_C) Q
          (fun i ↦ Classical.choose (compositeFiberEquiv_mem ρ x (as' i))) ↔
        Structure.RelMap Q as'
      rw [← composite_relMap_comp (L_S := L_S) (L_C := L_C) Q (compositeBaseEquiv ρ x), hcomp]
      exact hrel }

@[simp]
theorem compositeFiberEquiv_inr [L_S.IsRelational] [L_C.IsRelational]
    [IsEmpty (L_C.Relations 0)]
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B))
    (x : S) (a : A x) :
    ρ (Sum.inr ⟨x, a⟩) = Sum.inr ⟨compositeBaseEquiv ρ x, compositeFiberEquiv ρ x a⟩ :=
  Classical.choose_spec (compositeFiberEquiv_mem ρ x a)

/-- Constructs a composite isomorphism `CompositeCarrier S A ≃[compositeLanguage L_S L_C]
CompositeCarrier G B` from a base isomorphism `θ : S ≃[L_S] G` and fiber isomorphisms
`ψ : ∀ x : S, A x ≃[L_C] B (θ x)`. -/
def compositeIsoOfFamily [IsEmpty (L_C.Relations 0)]
    (θ : S ≃[L_S] G) (ψ : ∀ x : S, A x ≃[L_C] B (θ x)) :
    @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B) :=
  let _ := compositeStructure L_S L_C S A
  let _ := compositeStructure L_S L_C G B
  { toFun := fun
      | Sum.inl x => Sum.inl (θ x)
      | Sum.inr ⟨x, a⟩ => Sum.inr ⟨θ x, ψ x a⟩
    invFun := fun
      | Sum.inl g => Sum.inl (θ.symm g)
      | Sum.inr ⟨g, b⟩ => Sum.inr ⟨θ.symm g, (ψ (θ.symm g)).symm (cast (by simp) b)⟩
    left_inv := fun z ↦ by
      rcases z with x | ⟨x, a⟩
      · simp
      · have hstep : ∀ (x' : S), x' = x → ∀ (b : B (θ x')),
            HEq b (ψ x a) → HEq ((ψ x').symm b) a := by
          rintro x' rfl b hb
          obtain rfl := eq_of_heq hb
          simp
        dsimp only
        refine congrArg Sum.inr (Sigma.ext (θ.symm_apply_apply x) ?_)
        exact hstep (θ.symm (θ x)) (θ.symm_apply_apply x) _ (cast_heq _ _)
    right_inv := fun z ↦ by
      rcases z with g | ⟨g, b⟩
      · simp
      · dsimp only
        refine congrArg Sum.inr (Sigma.ext (θ.apply_symm_apply g) ?_)
        simp only [Equiv.apply_symm_apply]
        exact cast_heq _ b
    map_fun' := fun f ↦ isEmptyElim f
    map_rel' := fun {n} r xs ↦ by
      let f : CompositeCarrier S A → CompositeCarrier G B
        | Sum.inl x => Sum.inl (θ x)
        | Sum.inr ⟨x, a⟩ => Sum.inr ⟨θ x, ψ x a⟩
      rcases r with r | ⟨R | Q⟩
      · rcases n with _ | _ | _ | k <;> try exact Empty.elim r
        cases r
        have hxs : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
        have hf : f ∘ xs = ![f (xs 0), f (xs 1)] := funext fun i ↦ by fin_cases i <;> rfl
        change @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier G B)
            (compositeStructure L_S L_C G B) 2 (muRelSymbol L_S L_C) (f ∘ xs) ↔
          @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
            (compositeStructure L_S L_C S A) 2 (muRelSymbol L_S L_C) xs
        rw [hf]; conv_rhs => rw [hxs]
        rw [composite_relMap_mu, composite_relMap_mu]
        constructor
        · rintro (⟨g, b, h0, h1⟩ | ⟨g, h0, h1⟩)
          · rcases hx0 : xs 0 with x0 | ⟨x0, a0⟩ <;> rcases hx1 : xs 1 with x1 | ⟨x1, a1⟩
            · simp [f, hx0] at h0
            · simp [f, hx0] at h0
            · simp [f, hx1] at h1
              have hg : θ x0 = g := (by simpa [f, hx0] using h0 : θ x0 = g ∧ HEq (ψ x0 a0) b).1
              have hxeq : x0 = x1 := θ.injective (hg.trans h1.symm)
              subst hxeq
              exact Or.inl ⟨x0, a0, rfl, rfl⟩
            · simp [f, hx1] at h1
          · rcases hx0 : xs 0 with x0 | ⟨x0, a0⟩ <;> rcases hx1 : xs 1 with x1 | ⟨x1, a1⟩
            · have hxeq : x0 = x1 := θ.injective
                ((by simpa [f, hx0] using h0 : θ x0 = g).trans
                  (by simpa [f, hx1] using h1 : θ x1 = g).symm)
              subst hxeq
              exact Or.inr ⟨x0, rfl, rfl⟩
            · simp [f, hx1] at h1
            · simp [f, hx0] at h0
            · simp [f, hx0] at h0
        · rintro (⟨x, a, h0, h1⟩ | ⟨x, h0, h1⟩)
          · rw [h0, h1]; exact Or.inl ⟨θ x, ψ x a, rfl, rfl⟩
          · rw [h0, h1]; exact Or.inr ⟨θ x, rfl, rfl⟩
      · change @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier G B)
            (compositeStructure L_S L_C G B) n (baseRelSymbol R) (f ∘ xs) ↔
          @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
            (compositeStructure L_S L_C S A) n (baseRelSymbol R) xs
        rw [composite_relMap_base_iff_exists, composite_relMap_base_iff_exists]
        constructor
        · rintro ⟨gs, hgs, hrel⟩
          have hxs : ∀ i : Fin n, xs i = Sum.inl (θ.symm (gs i)) := fun i ↦ by
            have hi := congrFun hgs i
            rcases hxi : xs i with x | ⟨x, a⟩
            · simp only [Function.comp_apply, f, hxi, Sum.inl.injEq] at hi
              exact congrArg Sum.inl (by rw [← hi, θ.symm_apply_apply])
            · simp [f, hxi] at hi
          refine ⟨fun i ↦ θ.symm (gs i), funext hxs, ?_⟩
          have hcomp : gs = θ ∘ fun i ↦ θ.symm (gs i) := funext fun i ↦ (θ.apply_symm_apply _).symm
          rw [hcomp] at hrel
          exact (θ.map_rel R (fun i ↦ θ.symm (gs i))).mp hrel
        · rintro ⟨xs', rfl, hrel⟩
          exact ⟨θ ∘ xs', rfl, (θ.map_rel R xs').mpr hrel⟩
      · change @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier G B)
            (compositeStructure L_S L_C G B) n (compRelSymbol Q) (f ∘ xs) ↔
          @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
            (compositeStructure L_S L_C S A) n (compRelSymbol Q) xs
        rw [composite_relMap_comp_iff_exists, composite_relMap_comp_iff_exists]
        constructor
        · rintro ⟨g, bs, hbs, hrel⟩
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · exact isEmptyElim Q
          · have hi0 := congrFun hbs ⟨0, hn⟩
            rcases hx0 : xs ⟨0, hn⟩ with x0 | ⟨x0, a0⟩
            · simp [f, hx0] at hi0
            · simp only [Function.comp_apply, f, hx0, Sum.inr.injEq] at hi0
              obtain rfl : g = θ x0 := (Sigma.mk.inj_iff.mp hi0).1.symm
              have hxs : ∀ i : Fin n, ∃ a : A x0, xs i = Sum.inr ⟨x0, a⟩ := fun i ↦ by
                have hi := congrFun hbs i
                rcases hxi : xs i with xi | ⟨xi, ai⟩
                · simp [f, hxi] at hi
                · simp only [Function.comp_apply, f, hxi, Sum.inr.injEq] at hi
                  obtain rfl : xi = x0 := θ.injective (Sigma.mk.inj_iff.mp hi).1
                  exact ⟨ai, rfl⟩
              let as' : Fin n → A x0 := fun i ↦ (hxs i).choose
              have hxsEq : xs = fun i ↦ Sum.inr ⟨x0, as' i⟩ := funext fun i ↦ (hxs i).choose_spec
              have hbsEq : bs = (ψ x0) ∘ as' := funext fun i ↦ by
                have hi := congrFun hbs i
                rw [hxsEq] at hi
                simp only [Function.comp_apply, f, Sum.inr.injEq] at hi
                exact (eq_of_heq (Sigma.mk.inj_iff.mp hi).2).symm
              rw [hbsEq] at hrel
              exact ⟨x0, as', hxsEq, ((ψ x0).map_rel Q as').mp hrel⟩
        · rintro ⟨x, as', rfl, hrel⟩
          exact ⟨θ x, (ψ x) ∘ as', rfl, ((ψ x).map_rel Q as').mpr hrel⟩ }

@[simp]
theorem compositeIsoOfFamily_inl [IsEmpty (L_C.Relations 0)]
    (θ : S ≃[L_S] G) (ψ : ∀ x : S, A x ≃[L_C] B (θ x)) (x : S) :
    compositeIsoOfFamily θ ψ (Sum.inl x) = Sum.inl (θ x) := rfl

@[simp]
theorem compositeIsoOfFamily_inr [IsEmpty (L_C.Relations 0)]
    (θ : S ≃[L_S] G) (ψ : ∀ x : S, A x ≃[L_C] B (θ x))
    (x : S) (a : A x) :
    compositeIsoOfFamily θ ψ (Sum.inr ⟨x, a⟩) = Sum.inr ⟨θ x, ψ x a⟩ := rfl

/-- **Proposition (Isomorphism characterization for composite structures)**:
isomorphisms `CompositeCarrier S A ≃[compositeLanguage L_S L_C] CompositeCarrier G B` correspond
bijectively to pairs `(θ, ψ)` of a base isomorphism `θ : S ≃[L_S] G` and fiber isomorphisms
`ψ : ∀ x : S, A x ≃[L_C] B (θ x)`. -/
noncomputable def compositeEquiv [L_S.IsRelational] [L_C.IsRelational]
    [IsEmpty (L_C.Relations 0)] :
    (@Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B)) ≃
    Σ θ : S ≃[L_S] G, ∀ x : S, A x ≃[L_C] B (θ x) where
  toFun ρ := ⟨compositeBaseEquiv ρ, compositeFiberEquiv ρ⟩
  invFun p := compositeIsoOfFamily p.1 p.2
  left_inv ρ := by
    let _ := compositeStructure L_S L_C S A
    let _ := compositeStructure L_S L_C G B
    apply FirstOrder.Language.Equiv.ext
    intro z
    rcases z with x | ⟨x, a⟩
    · exact (compositeIsoOfFamily_inl _ _ x).trans (compositeBaseEquiv_inl ρ x).symm
    · exact (compositeIsoOfFamily_inr _ _ x a).trans (compositeFiberEquiv_inr ρ x a).symm
  right_inv p := by
    rcases p with ⟨θ, ψ⟩
    have hθ : compositeBaseEquiv (compositeIsoOfFamily θ ψ) = θ := by
      apply FirstOrder.Language.Equiv.ext
      intro x; exact Sum.inl.inj (compositeBaseEquiv_inl (compositeIsoOfFamily θ ψ) x).symm
    refine Sigma.ext hθ ?_
    have hpt : ∀ (x : S) (a : A x),
        HEq (compositeFiberEquiv (compositeIsoOfFamily θ ψ) x a) (ψ x a) := fun x a ↦ by
      have hfx := compositeFiberEquiv_inr (compositeIsoOfFamily θ ψ) x a
      rw [compositeIsoOfFamily_inr] at hfx
      exact (Sigma.mk.inj_iff.mp (Sum.inr.inj hfx)).2.symm
    have haux : ∀ (θ₁ : S ≃[L_S] G) (h : θ₁ = θ)
        (ψ₁ : ∀ x : S, A x ≃[L_C] B (θ₁ x)),
        (∀ x a, HEq (ψ₁ x a) (ψ x a)) → HEq ψ₁ ψ := by
      intro θ₁ h ψ₁ hpt'
      subst h
      refine heq_of_eq (funext fun x ↦ ?_)
      apply FirstOrder.Language.Equiv.ext
      intro a
      exact eq_of_heq (hpt' x a)
    exact haux _ hθ _ hpt

@[simp]
theorem compositeEquiv_apply [L_S.IsRelational] [L_C.IsRelational]
    [IsEmpty (L_C.Relations 0)]
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B)) :
    compositeEquiv ρ = ⟨compositeBaseEquiv ρ, compositeFiberEquiv ρ⟩ := rfl

@[simp]
theorem compositeEquiv_symm_apply [L_S.IsRelational] [L_C.IsRelational]
    [IsEmpty (L_C.Relations 0)]
    (p : Σ θ : S ≃[L_S] G, ∀ x : S, A x ≃[L_C] B (θ x)) :
    (compositeEquiv (S := S) (G := G) (A := A) (B := B)).symm p =
      compositeIsoOfFamily p.1 p.2 := rfl

end CompositeEquivs

end FirstOrder.Language
