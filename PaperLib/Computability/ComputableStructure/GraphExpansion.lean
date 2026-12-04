module

public import PaperLib.Computability.ComputableStructure.Basic
public import PaperLib.Computability.ComputableStructure.Dimension
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Language

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Computable Graph Expansion and Functional Pullback

This module develops the computability theory of the relational graph expansion `L.graphLanguage`
and `graphExpansion L M` of an arbitrary computable first-order language `L`:

1. **Computable graph language (`instComputableLanguageGraphLanguage`)**: equips `L.graphLanguage`
   with the canonical parity symbol encoding (`graphRelEnc`), placing base relations at even codes
   and function-graph relations at odd codes.
2. **Isomorphism bijection and diagram equivalence**: establishes `graphExpansionEquiv`, proves
   `isComputableOn_graphExpansion_iff` and `computablePred_diagram_graphExpansionCopy`, and lifts
   computable copies via `graphExpansionCopy` preserving `isomorphismSpectrum`.
3. **Functional graph structures and pullback (`IsFunctionalGraphStructure`, `ungraphCopy`)**:
   characterizes `L.graphLanguage`-structures arising from `L`-structures, pulls back functional
   computable copies on the exact same carrier subset of `ℕ`, and proves invariance of
   `IsUniformlyComputablyCategoricalIn` under `graphExpansion`.

All declarations in this module use only the standard Lean axioms.
-/

@[expose] public section

universe u v w w'

open scoped Computability
open Encodable Denumerable

namespace FirstOrder.Language

open FirstOrder
open PaperLib.FirstOrder.Language

section Helpers

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) || decide (q a)) = true)
    (Primrec.or.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_comp_pred {α β : Type*} [Primcodable α] [Primcodable β]
    (p : β → Prop) {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

private lemma computablePred_of_boolQuery {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α → Prop} {Q : β → Prop} {b : α → Bool} {f : α → β} (hb : Computable b)
    (hf : Computable f) (hQ : ComputablePred Q) (hiff : ∀ a, P a ↔ b a = true ∧ Q (f a)) :
    ComputablePred P :=
  (computablePred_and (hb.computablePred_eq (Computable.const true))
    (computablePred_comp_pred Q hQ hf)).of_eq fun a ↦ (hiff a).symm

private lemma cDecEqNat {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (f a = g a) :=
  (Primrec.eq.decide.to_comp.comp hf hg).of_eq fun _ ↦ by simp

private lemma cDecLeNat {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (f a ≤ g a) :=
  (Primrec.nat_le.decide.to_comp.comp hf hg).of_eq fun _ ↦ by simp

private lemma cRelCode {α : Type*} [Primcodable α] {fn fr : α → ℕ} {fa : α → List ℕ}
    (hn : Computable fn) (hr : Computable fr) (ha : Computable fa) :
    Computable fun a ↦ relAtomCode (fn a) (fr a) (fa a) :=
  primrec_relAtomCode.to_comp.comp (hn.pair (hr.pair ha))

private lemma cFunCode {α : Type*} [Primcodable α] {fn ff : α → ℕ} {fa : α → List ℕ}
    {fb : α → ℕ} (hn : Computable fn) (hf : Computable ff) (ha : Computable fa)
    (hb : Computable fb) : Computable fun a ↦ funAtomCode (fn a) (ff a) (fa a) (fb a) :=
  primrec_funAtomCode.to_comp.comp (hn.pair (hf.pair (ha.pair hb)))

private lemma recursiveIn_comp_computable {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} {g : β →. γ} (hg : RecursiveIn O g) {f : α → β}
    (hf : Computable f) : RecursiveIn O (fun a ↦ g (f a)) := by
  have hg' : Nat.RecursiveIn O fun n ↦
      Part.bind (decode (α := β) n) fun b ↦ (g b).map encode := hg
  have hf' : Nat.Partrec fun n ↦
      Part.bind (decode (α := α) n) fun a ↦ Part.some (encode (f a)) := hf.partrec
  exact (Nat.RecursiveIn.comp hg' (Nat.Partrec.recursiveIn hf')).of_eq fun n ↦ by
    cases decode (α := α) n <;> simp [encodek]

private lemma list_ofFn_snoc {α : Type*} {k : ℕ} (g : Fin k → α) (a : α) :
    List.ofFn (Fin.snoc (α := fun _ ↦ α) g a) = List.ofFn g ++ [a] := by
  refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
  simp only [List.getElem_ofFn]; by_cases hi : i < k
  · rw [List.getElem_append_left (by simpa using hi)]; simp [Fin.snoc, hi]
  · obtain rfl : i = k := by simp at h₁; omega
    rw [List.getElem_append_right (by simp)]; simp [Fin.snoc]

private lemma list_ofFn_init {α : Type*} {k : ℕ} (g : Fin (k + 1) → α) :
    List.ofFn (Fin.init g) = (List.ofFn g).take k := by
  conv_rhs => rw [← Fin.snoc_init_self g, list_ofFn_snoc]
  exact (List.take_left' (by simp)).symm

private lemma comp_snoc {α β : Type*} {k : ℕ} (h : α → β) (g : Fin k → α) (a : α) :
    (fun i ↦ h (Fin.snoc (α := fun _ ↦ α) g a i)) =
      Fin.snoc (α := fun _ ↦ β) (fun i ↦ h (g i)) (h a) := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

@[simp]
private lemma unpair_fst_eqAtomCode (a b : ℕ) : (eqAtomCode a b).unpair.1 = 0 := by
  simp [eqAtomCode_def]

private def unpackRel1Aux (decL : ℕ → List ℕ) (c : ℕ) : ℕ × ℕ × List ℕ :=
  (c.unpair.2.unpair.1, c.unpair.2.unpair.2.unpair.1, decL c.unpair.2.unpair.2.unpair.2)

private lemma computable_unpackRel1Aux {decL : ℕ → List ℕ} (hdec : Computable decL) :
    Computable (unpackRel1Aux decL) :=
  let hb := Computable.snd.comp Computable.unpair
  let hb2 := Computable.snd.comp (Computable.unpair.comp hb)
  (Computable.fst.comp (Computable.unpair.comp hb)).pair
    ((Computable.fst.comp (Computable.unpair.comp hb2)).pair
      (hdec.comp (Computable.snd.comp (Computable.unpair.comp hb2))))

private def unpackRel1 : ℕ → ℕ × ℕ × List ℕ := unpackRel1Aux (ofNat (List ℕ))

private lemma computable_unpackRel1 : Computable unpackRel1 :=
  computable_unpackRel1Aux (Computable.ofNat (List ℕ))

@[simp]
private lemma unpackRel1_relAtomCode (n rCode : ℕ) (args : List ℕ) :
    unpackRel1 (relAtomCode n rCode args) = (n, rCode, args) := by
  simp [unpackRel1, unpackRel1Aux, relAtomCode_def, ofNat_encode]

private lemma exists_eqAtomCode_of_tag0 {c : ℕ} (ht : c.unpair.1 = 0) :
    ∃ a b, c = eqAtomCode a b :=
  ⟨c.unpair.2.unpair.1, c.unpair.2.unpair.2,
    by rw [eqAtomCode_def, ← ht, Nat.pair_unpair, Nat.pair_unpair]⟩

private lemma exists_relAtomCode_of_tag1 {c : ℕ} (ht : c.unpair.1 = 1) :
    ∃ n rCode args, c = relAtomCode n rCode args :=
  ⟨(unpackRel1 c).1, (unpackRel1 c).2.1, (unpackRel1 c).2.2, by
    simp only [unpackRel1, unpackRel1Aux, relAtomCode_def, encode_ofNat, Nat.pair_unpair, ← ht]⟩

private def unpackFun2Aux (decL : ℕ → List ℕ) (c : ℕ) : ℕ × ℕ × List ℕ × ℕ :=
  (c.unpair.2.unpair.1, c.unpair.2.unpair.2.unpair.1,
    decL c.unpair.2.unpair.2.unpair.2.unpair.1, c.unpair.2.unpair.2.unpair.2.unpair.2)

private lemma computable_unpackFun2Aux {decL : ℕ → List ℕ} (hdec : Computable decL) :
    Computable (unpackFun2Aux decL) :=
  let hb := Computable.snd.comp Computable.unpair
  let hr := Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp
    (Computable.unpair.comp hb)))
  (Computable.fst.comp (Computable.unpair.comp hb)).pair
    ((Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
      (Computable.unpair.comp hb)))).pair
      ((hdec.comp (Computable.fst.comp (Computable.unpair.comp hr))).pair
        (Computable.snd.comp (Computable.unpair.comp hr))))

private def unpackFun2 : ℕ → ℕ × ℕ × List ℕ × ℕ := unpackFun2Aux (ofNat (List ℕ))

private lemma computable_unpackFun2 : Computable unpackFun2 :=
  computable_unpackFun2Aux (Computable.ofNat (List ℕ))

@[simp]
private lemma unpackFun2_funAtomCode (n fCode : ℕ) (args : List ℕ) (b : ℕ) :
    unpackFun2 (funAtomCode n fCode args b) = (n, fCode, args, b) := by
  simp [unpackFun2, unpackFun2Aux, funAtomCode_def, ofNat_encode]

private lemma exists_funAtomCode_of_tag2 {c : ℕ} (ht : c.unpair.1 = 2) :
    ∃ n fCode args b, c = funAtomCode n fCode args b :=
  ⟨(unpackFun2 c).1, (unpackFun2 c).2.1, (unpackFun2 c).2.2.1, (unpackFun2 c).2.2.2, by
    simp only [unpackFun2, unpackFun2Aux, funAtomCode_def, encode_ofNat, Nat.pair_unpair, ← ht]⟩

private lemma notMem_atomicDiagramOn_of_tags {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] {c : ℕ}
    (ht0 : c.unpair.1 ≠ 0) (ht1 : c.unpair.1 ≠ 1) (ht2 : c.unpair.1 ≠ 2) :
    c ∉ atomicDiagramOn L ι := by
  rw [mem_atomicDiagramOn_iff]; rintro (⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩)
  · exact ht0 (by simp)
  · exact ht1 (by simp [relAtomCode_def])
  · exact ht2 (by simp [funAtomCode_def])

private lemma notMem_atomicDiagramOn_of_isRelational_tags {L : Language.{0, 0}}
    [ComputableLanguage L] [L.IsRelational] {M : Type*} (ι : M ↪ ℕ) [L.Structure M] {c : ℕ}
    (ht0 : c.unpair.1 ≠ 0) (ht1 : c.unpair.1 ≠ 1) : c ∉ atomicDiagramOn L ι := by
  rw [mem_atomicDiagramOn_iff]; rintro (⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, f, _⟩)
  · exact ht0 (by simp)
  · exact ht1 (by simp [relAtomCode_def])
  · exact isEmptyElim f

private def graphDiagFwdQueryAux (u1 : ℕ → ℕ × ℕ × List ℕ) (c : ℕ) : Bool × ℕ :=
  bif decide (c.unpair.1 = 0) then (true, c)
  else bif decide (c.unpair.1 = 1) then
    bif decide ((u1 c).2.1 % 2 = 0) then (true, relAtomCode (u1 c).1 ((u1 c).2.1 / 2) (u1 c).2.2)
    else bif (decide (1 ≤ (u1 c).1) && decide ((u1 c).2.2.length = (u1 c).1)) then
      (true, funAtomCode ((u1 c).1 - 1) ((u1 c).2.1 / 2)
        ((u1 c).2.2.take ((u1 c).1 - 1)) ((u1 c).2.2[(u1 c).1 - 1]?.getD 0))
    else (false, 0)
  else (false, 0)

private lemma computable_graphDiagFwdQueryAux {u1 : ℕ → ℕ × ℕ × List ℕ} (hu1 : Computable u1) :
    Computable (graphDiagFwdQueryAux u1) := by
  have htag := Computable.fst.comp Computable.unpair
  have hn := Computable.fst.comp hu1; have hr := Computable.fst.comp (Computable.snd.comp hu1)
  have ha := Computable.snd.comp (Computable.snd.comp hu1)
  have hrDiv := Primrec.nat_div.to_comp.comp hr (Computable.const 2)
  have hnSub := Primrec.nat_sub.to_comp.comp hn (Computable.const 1)
  have htake := Primrec.list_take.to_comp.comp hnSub ha
  have hlast := Primrec.option_getD.to_comp.comp
    (Primrec.list_getElem?.to_comp.comp ha hnSub) (Computable.const 0)
  have heven := cDecEqNat (Primrec.nat_mod.to_comp.comp hr (Computable.const 2))
    (Computable.const 0)
  have hoddG := Primrec.and.to_comp.comp (cDecLeNat (Computable.const 1) hn)
    (cDecEqNat (Computable.list_length.comp ha) hn)
  exact (Computable.cond (cDecEqNat htag (Computable.const 0))
    ((Computable.const true).pair Computable.id)
    (Computable.cond (cDecEqNat htag (Computable.const 1))
      (Computable.cond heven ((Computable.const true).pair (cRelCode hn hrDiv ha))
        (Computable.cond hoddG ((Computable.const true).pair (cFunCode hnSub hrDiv htake hlast))
          (Computable.const (false, 0))))
      (Computable.const (false, 0)))).of_eq fun _ ↦ rfl

private def graphDiagFwdQuery : ℕ → Bool × ℕ := graphDiagFwdQueryAux unpackRel1

private lemma computable_graphDiagFwdQuery : Computable graphDiagFwdQuery :=
  computable_graphDiagFwdQueryAux computable_unpackRel1

private def graphDiagBwdQueryAux (u1 : ℕ → ℕ × ℕ × List ℕ) (u2 : ℕ → ℕ × ℕ × List ℕ × ℕ)
    (c : ℕ) : Bool × ℕ :=
  bif decide (c.unpair.1 = 0) then (true, c)
  else bif decide (c.unpair.1 = 1) then
    (true, relAtomCode (u1 c).1 (2 * (u1 c).2.1) (u1 c).2.2)
  else bif decide (c.unpair.1 = 2) then
    bif decide ((u2 c).2.2.1.length = (u2 c).1) then
      (true, relAtomCode ((u2 c).1 + 1) (2 * (u2 c).2.1 + 1) ((u2 c).2.2.1 ++ [(u2 c).2.2.2]))
    else (false, 0)
  else (false, 0)

private lemma computable_graphDiagBwdQueryAux {u1 : ℕ → ℕ × ℕ × List ℕ}
    {u2 : ℕ → ℕ × ℕ × List ℕ × ℕ} (hu1 : Computable u1) (hu2 : Computable u2) :
    Computable (graphDiagBwdQueryAux u1 u2) := by
  have htag := Computable.fst.comp Computable.unpair
  have hn1 := Computable.fst.comp hu1; have hr1 := Computable.fst.comp (Computable.snd.comp hu1)
  have ha1 := Computable.snd.comp (Computable.snd.comp hu1); have hk2 := Computable.fst.comp hu2
  have hf2 := Computable.fst.comp (Computable.snd.comp hu2)
  have ha2 := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hu2))
  have hb2 := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hu2))
  have h2r := Primrec.nat_mul.to_comp.comp (Computable.const 2) hr1
  have h2f1 := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) hf2) (Computable.const 1)
  have hk1 := Primrec.nat_add.to_comp.comp hk2 (Computable.const 1)
  have happ := Primrec.list_append.to_comp.comp ha2
    (Primrec.list_cons.to_comp.comp hb2 (Computable.const []))
  exact (Computable.cond (cDecEqNat htag (Computable.const 0))
    ((Computable.const true).pair Computable.id)
    (Computable.cond (cDecEqNat htag (Computable.const 1))
      ((Computable.const true).pair (cRelCode hn1 h2r ha1))
      (Computable.cond (cDecEqNat htag (Computable.const 2))
        (Computable.cond (cDecEqNat (Computable.list_length.comp ha2) hk2)
          ((Computable.const true).pair (cRelCode hk1 h2f1 happ)) (Computable.const (false, 0)))
        (Computable.const (false, 0))))).of_eq fun _ ↦ rfl

private def graphDiagBwdQuery : ℕ → Bool × ℕ := graphDiagBwdQueryAux unpackRel1 unpackFun2

private lemma computable_graphDiagBwdQuery : Computable graphDiagBwdQuery :=
  computable_graphDiagBwdQueryAux computable_unpackRel1 computable_unpackFun2

private lemma exists_code_of_boolQuery (q : ℕ → Bool × ℕ) (hq : Computable q) :
    ∃ tr : ℕ → ℕ, Computable tr ∧
      ∀ (D₁ D₂ : Set ℕ), (∀ c : ℕ, c ∈ D₂ ↔ (q c).1 = true ∧ (q c).2 ∈ D₁) →
        ∀ e : ℕ, (∀ c : ℕ, (ofNat Nat.Partrec.Code e).eval c = Part.some (D₁.indicator 1 c)) →
          ∀ c : ℕ, (ofNat Nat.Partrec.Code (tr e)).eval c = Part.some (D₂.indicator 1 c) := by
  classical
  let ev : ℕ →. ℕ := fun z ↦ (ofNat Nat.Partrec.Code z.unpair.1).eval (q z.unpair.2).2
  have hev : Partrec ev := Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp (hq.comp (Computable.snd.comp Computable.unpair)))
  let step : ℕ →. ℕ := fun z ↦ bif (q z.unpair.2).1 then ev z else Part.some 0
  have hstep : Nat.Partrec step := Partrec.nat_iff.mp <|
    Partrec.cond (Computable.fst.comp (hq.comp (Computable.snd.comp Computable.unpair)))
      hev (Computable.const 0).partrec
  obtain ⟨c₀, hc₀⟩ := Nat.Partrec.Code.exists_code.mp hstep
  refine ⟨fun e ↦ encode (c₀.curry e), Computable.encode.comp
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c₀) Primrec.id).to_comp,
    fun D₁ D₂ hiff e he c ↦ ?_⟩
  rw [ofNat_encode, Nat.Partrec.Code.eval_curry]; refine (congrFun hc₀ (Nat.pair e c)).trans ?_
  dsimp only [step, ev]; simp only [Nat.unpair_pair]
  cases hqc : (q c).1
  · simp only [Bool.cond_false]
    rw [Set.indicator_of_notMem (fun hc₂ ↦ Bool.false_ne_true (hqc ▸ ((hiff c).mp hc₂).1))]
  · simp only [Bool.cond_true, he]; congr 1
    by_cases h₁ : (q c).2 ∈ D₁
    · simp [h₁, (hiff c).mpr ⟨hqc, h₁⟩]
    · simp [h₁, show c ∉ D₂ from fun hc₂ ↦ h₁ ((hiff c).mp hc₂).2]

end Helpers

/-! ### 1. Computable Graph Language -/

/-- Relation symbol encoding for `L.graphLanguage`: base relations receive even codes `2 * rCode`
and function-graph relations receive odd codes `2 * fCode + 1`. -/
def graphRelEnc {L : Language.{0, 0}} [ComputableLanguage L] :
    ∀ {n : ℕ}, L.GraphRelation n → ℕ
  | _, .base R => 2 * ComputableLanguage.encodeRel (L := L) R
  | _, .graph f => 2 * ComputableLanguage.encodeFunc (L := L) f + 1

@[simp, grind =]
theorem graphRelEnc_base {L : Language.{0, 0}} [ComputableLanguage L] {n : ℕ}
    (R : L.Relations n) :
    graphRelEnc (GraphRelation.base R) = 2 * ComputableLanguage.encodeRel (L := L) R := rfl

@[simp, grind =]
theorem graphRelEnc_graph {L : Language.{0, 0}} [ComputableLanguage L] {k : ℕ}
    (f : L.Functions k) :
    graphRelEnc (GraphRelation.graph f) = 2 * ComputableLanguage.encodeFunc (L := L) f + 1 := rfl

lemma graphRelEnc_injective {L : Language.{0, 0}} [ComputableLanguage L] {n : ℕ} :
    Function.Injective (graphRelEnc (L := L) (n := n)) := by
  intro r₁ r₂ h
  cases r₁ <;> cases r₂ <;> simp only [graphRelEnc_base, graphRelEnc_graph] at h
  · exact congrArg GraphRelation.base (ComputableLanguage.encodeRel_injective (by omega))
  · omega
  · omega
  · exact congrArg GraphRelation.graph (ComputableLanguage.encodeFunc_injective (by omega))

instance instComputableLanguageGraphLanguage (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputableLanguage L.graphLanguage where
  encodeFunc {_} f := PEmpty.elim f
  encodeFunc_injective {_} f := PEmpty.elim f
  encodeRel {_} r := graphRelEnc r
  encodeRel_injective {_} := graphRelEnc_injective
  computablePred_funcRange :=
    (PaperLib.ComputablePred.empty (α := ℕ × ℕ)).of_eq fun _ ↦
      ⟨False.elim, fun ⟨f, _⟩ ↦ PEmpty.elim f⟩
  computablePred_relRange := by
    have heven := computablePred_and
      ((Primrec.nat_mod.to_comp.comp Computable.snd (Computable.const 2)).computablePred_eq
        (Computable.const 0))
      (computablePred_comp_pred (relRange L) (computablePred_relRange L)
        (Computable.fst.pair (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2))))
    have hodd := computablePred_and
      ((Primrec.nat_mod.to_comp.comp Computable.snd (Computable.const 2)).computablePred_eq
        (Computable.const 1))
      (computablePred_and
        (computablePred_comp_pred (fun k : ℕ ↦ 1 ≤ k)
          (Primrec.nat_le.comp (Primrec.const 1) Primrec.id).computablePred Computable.fst)
        (computablePred_comp_pred (funcRange L) (computablePred_funcRange L)
          ((Primrec.nat_sub.to_comp.comp Computable.fst (Computable.const 1)).pair
            (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))))
    refine (computablePred_or heven hodd).of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro (⟨_, R, hR⟩ | ⟨_, hn, f, hf⟩)
      · exact ⟨.base R, by dsimp only at hR; simp only [graphRelEnc_base]; omega⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact ⟨.graph f, by dsimp only at hf; simp only [graphRelEnc_graph]; omega⟩
    · rintro ⟨r, hr⟩; cases r with
      | base R =>
        simp only [graphRelEnc_base] at hr; exact Or.inl ⟨by omega, R, by dsimp only; omega⟩
      | graph f =>
        simp only [graphRelEnc_graph] at hr
        exact Or.inr ⟨by omega, by omega, f, by dsimp only; omega⟩

@[simp]
theorem encodeRel_graphRelation_base {L : Language.{0, 0}} [ComputableLanguage L] {n : ℕ}
    (R : L.Relations n) :
    ComputableLanguage.encodeRel (L := L.graphLanguage) (GraphRelation.base R) =
      2 * ComputableLanguage.encodeRel (L := L) R := rfl

@[simp]
theorem encodeRel_graphRelation_graph {L : Language.{0, 0}} [ComputableLanguage L] {k : ℕ}
    (f : L.Functions k) :
    ComputableLanguage.encodeRel (L := L.graphLanguage) (GraphRelation.graph f) =
      2 * ComputableLanguage.encodeFunc (L := L) f + 1 := rfl

/-! ### 2. Diagram Equivalence, Isomorphisms, and Copy Lift -/

private lemma mem_atomicDiagramOn_graphExpansion_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] (c : ℕ) :
    c ∈ @atomicDiagramOn L.graphLanguage _ M ι (graphExpansion L M) ↔
      (graphDiagFwdQuery c).1 = true ∧ (graphDiagFwdQuery c).2 ∈ atomicDiagramOn L ι := by
  let _ := graphExpansion L M
  by_cases ht0 : c.unpair.1 = 0
  · obtain ⟨a, b, rfl⟩ := exists_eqAtomCode_of_tag0 ht0
    simp [graphDiagFwdQuery, graphDiagFwdQueryAux]
  · by_cases ht1 : c.unpair.1 = 1
    · obtain ⟨n, rCode, args, rfl⟩ := exists_relAtomCode_of_tag1 ht1
      have ht1' : (relAtomCode n rCode args).unpair.1 = 1 := ht1
      by_cases hmod : rCode % 2 = 0
      · have hq : graphDiagFwdQuery (relAtomCode n rCode args) =
            (true, relAtomCode n (rCode / 2) args) := by
          simp [graphDiagFwdQuery, graphDiagFwdQueryAux, ht1', hmod]
        rw [hq]; simp only [true_and, relAtomCode_mem_atomicDiagramOn_iff]
        refine ⟨?_, fun ⟨R, xs, hR, hxs, hrel⟩ ↦ ⟨.base R, xs,
          by simp only [encodeRel_graphRelation_base]; omega, hxs,
          (graphExpansion_relMap_base R xs).mpr hrel⟩⟩
        rintro ⟨r, xs, hr, hxs, hrel⟩; cases r with
        | base R =>
          simp only [encodeRel_graphRelation_base] at hr
          exact ⟨R, xs, by omega, hxs, (graphExpansion_relMap_base R xs).mp hrel⟩
        | graph f => simp only [encodeRel_graphRelation_graph] at hr; omega
      · by_cases hg : 1 ≤ n ∧ args.length = n
        · have hq : graphDiagFwdQuery (relAtomCode n rCode args) =
              (true, funAtomCode (n - 1) (rCode / 2)
                (args.take (n - 1)) (args[n - 1]?.getD 0)) := by
            simp [graphDiagFwdQuery, graphDiagFwdQueryAux, ht1', hmod, hg.1, hg.2]
          rw [hq]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg.1
          simp only [true_and, Nat.add_sub_cancel, relAtomCode_mem_atomicDiagramOn_iff,
            funAtomCode_mem_atomicDiagramOn_iff]
          constructor
          · rintro ⟨r, xs, hr, hxs, hrel⟩; cases r with
            | base R => simp only [encodeRel_graphRelation_base] at hr; omega
            | graph f =>
              simp only [encodeRel_graphRelation_graph] at hr
              refine ⟨f, Fin.init xs, by omega,
                by rw [← hxs]; exact list_ofFn_init (fun i ↦ ι (xs i)), ?_⟩
              rw [(graphExpansion_relMap_graph f xs).mp hrel, ← hxs,
                List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]; rfl
          · rintro ⟨f, ys, hf, hys, hb⟩
            let xs : Fin (k + 1) → M := Fin.snoc ys (Structure.funMap f ys)
            refine ⟨.graph f, xs, by simp only [encodeRel_graphRelation_graph]; omega, ?_,
              by rw [graphExpansion_relMap_graph]; simp [xs]⟩
            rw [comp_snoc ι ys (Structure.funMap f ys), list_ofFn_snoc, hys, hb]
            have hlen : k < args.length := by omega
            rw [List.getElem?_eq_getElem hlen, Option.getD_some]
            exact (List.take_append_getElem hlen).trans (List.take_of_length_le (by omega))
        · have hng : (decide (1 ≤ n) && decide (args.length = n)) = false := by simpa using hg
          have hq : graphDiagFwdQuery (relAtomCode n rCode args) = (false, 0) := by
            simp [graphDiagFwdQuery, graphDiagFwdQueryAux, ht1', hmod, hng]
          rw [hq]; simp only [Bool.false_eq_true, false_and, iff_false,
            relAtomCode_mem_atomicDiagramOn_iff]
          rintro ⟨r, xs, hr, hxs, _⟩; cases r with
          | base R => simp only [encodeRel_graphRelation_base] at hr; omega
          | graph f => exact hg ⟨by omega, by rw [← hxs, List.length_ofFn]⟩
    · simp [graphDiagFwdQuery, graphDiagFwdQueryAux, ht0, ht1,
        notMem_atomicDiagramOn_of_isRelational_tags ι ht0 ht1]

private lemma mem_atomicDiagramOn_iff_graphExpansion {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] (c : ℕ) :
    c ∈ atomicDiagramOn L ι ↔ (graphDiagBwdQuery c).1 = true ∧
      (graphDiagBwdQuery c).2 ∈ @atomicDiagramOn L.graphLanguage _ M ι (graphExpansion L M) := by
  let _ := graphExpansion L M
  by_cases ht0 : c.unpair.1 = 0
  · obtain ⟨a, b, rfl⟩ := exists_eqAtomCode_of_tag0 ht0
    simp [graphDiagBwdQuery, graphDiagBwdQueryAux]
  · by_cases ht1 : c.unpair.1 = 1
    · obtain ⟨n, rCode, args, rfl⟩ := exists_relAtomCode_of_tag1 ht1
      have hq : graphDiagBwdQuery (relAtomCode n rCode args) =
          (true, relAtomCode n (2 * rCode) args) := by
        simp [graphDiagBwdQuery, graphDiagBwdQueryAux, ht1]
      rw [hq]; simp only [true_and, relAtomCode_mem_atomicDiagramOn_iff]
      refine ⟨fun ⟨R, xs, hR, hxs, hrel⟩ ↦
        ⟨.base R, xs, by simp [hR], hxs, (graphExpansion_relMap_base R xs).mpr hrel⟩, ?_⟩
      rintro ⟨r, xs, hr, hxs, hrel⟩; cases r with
      | base R =>
        simp only [encodeRel_graphRelation_base] at hr
        exact ⟨R, xs, by omega, hxs, (graphExpansion_relMap_base R xs).mp hrel⟩
      | graph f => simp only [encodeRel_graphRelation_graph] at hr; omega
    · by_cases ht2 : c.unpair.1 = 2
      · obtain ⟨k, fCode, args, b, rfl⟩ := exists_funAtomCode_of_tag2 ht2
        have ht2' : (funAtomCode k fCode args b).unpair.1 = 2 := ht2
        by_cases hlen : args.length = k
        · have hq : graphDiagBwdQuery (funAtomCode k fCode args b) =
              (true, relAtomCode (k + 1) (2 * fCode + 1) (args ++ [b])) := by
            simp [graphDiagBwdQuery, graphDiagBwdQueryAux, ht2', hlen]
          rw [hq]; simp only [true_and, funAtomCode_mem_atomicDiagramOn_iff,
            relAtomCode_mem_atomicDiagramOn_iff]
          constructor
          · rintro ⟨f, xs, hf, hxs, hb⟩
            let ys : Fin (k + 1) → M := Fin.snoc xs (Structure.funMap f xs)
            exact ⟨.graph f, ys, by simp [hf],
              by rw [comp_snoc ι xs (Structure.funMap f xs), list_ofFn_snoc, hxs, hb],
              by rw [graphExpansion_relMap_graph]; simp [ys]⟩
          · rintro ⟨r, ys, hr, hys, hrel⟩; cases r with
            | base R => simp only [encodeRel_graphRelation_base] at hr; omega
            | graph f =>
              simp only [encodeRel_graphRelation_graph] at hr
              have hys_decomp : (List.ofFn fun i ↦ ι (Fin.init ys i)) ++
                  [ι (ys (Fin.last k))] = args ++ [b] := by
                have h2 : (fun i ↦ ι (ys i)) =
                    Fin.snoc (fun i ↦ ι (Fin.init ys i)) (ι (ys (Fin.last k))) := by
                  conv_lhs => rw [(Fin.snoc_init_self ys).symm]
                  exact comp_snoc ι (Fin.init ys) (ys (Fin.last k))
                rw [← list_ofFn_snoc, ← h2, hys]
              obtain ⟨hargs_eq, hb_eq⟩ := List.append_inj hys_decomp (by simp [hlen])
              exact ⟨f, Fin.init ys, by omega, hargs_eq, by
                rw [(graphExpansion_relMap_graph f ys).mp hrel]
                exact List.singleton_inj.mp hb_eq⟩
        · have hq : graphDiagBwdQuery (funAtomCode k fCode args b) = (false, 0) := by
            simp [graphDiagBwdQuery, graphDiagBwdQueryAux, ht2', hlen]
          rw [hq]; simp only [Bool.false_eq_true, false_and, iff_false,
            funAtomCode_mem_atomicDiagramOn_iff]
          rintro ⟨_, xs, _, hxs, _⟩; exact hlen (by rw [← hxs, List.length_ofFn])
      · simp [graphDiagBwdQuery, graphDiagBwdQueryAux, ht0, ht1, ht2,
          notMem_atomicDiagramOn_of_tags ι ht0 ht1 ht2]

/-- Canonical bijection between `L`-isomorphisms and `L.graphLanguage`-isomorphisms of graph
expansions, preserving the underlying bijection of carriers. -/
def graphExpansionEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    (M ≃[L] N) ≃
      (@Language.Equiv L.graphLanguage M N (graphExpansion L M) (graphExpansion L N)) :=
  let _ := graphExpansion L M; let _ := graphExpansion L N
  { toFun := fun e ↦
      { toEquiv := e.toEquiv, map_fun' := fun f ↦ PEmpty.elim f
        map_rel' := fun {_} R xs ↦ by
          cases R with
          | base R =>
            rw [graphExpansion_relMap_base, graphExpansion_relMap_base]; exact e.map_rel R xs
          | graph f =>
            rw [graphExpansion_relMap_graph, graphExpansion_relMap_graph]
            have hinit : Fin.init (e.toFun ∘ xs) = e ∘ Fin.init xs := rfl
            rw [hinit, ← e.map_fun]; exact e.injective.eq_iff }
    invFun := fun e ↦
      { toEquiv := e.toEquiv
        map_fun' := fun {_} f xs ↦ by
          have h := (e.map_rel (GraphRelation.graph f)
            (Fin.snoc xs (Structure.funMap f xs))).mpr (by simp)
          simp only [graphExpansion_relMap_graph, Fin.init_def, Function.comp_apply,
            Fin.snoc_castSucc, Fin.snoc_last] at h
          exact h.symm
        map_rel' := fun {_} R xs ↦ by
          have h := e.map_rel (GraphRelation.base R) xs
          rwa [graphExpansion_relMap_base, graphExpansion_relMap_base] at h }
    left_inv := fun e ↦ by cases e; rfl
    right_inv := fun e ↦ by cases e; rfl }

@[simp]
theorem graphExpansionEquiv_toEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    @Language.Equiv.toEquiv L.graphLanguage M N (graphExpansion L M) (graphExpansion L N)
      (graphExpansionEquiv L e) = e.toEquiv := rfl

@[simp]
theorem graphExpansionEquiv_symm_toEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    (e : @Language.Equiv L.graphLanguage M N (graphExpansion L M) (graphExpansion L N)) :
    ((graphExpansionEquiv L).symm e).toEquiv =
      @Language.Equiv.toEquiv L.graphLanguage M N (graphExpansion L M) (graphExpansion L N) e :=
  rfl

@[simp]
theorem graphExpansionEquiv_symm_apply (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    (e : @Language.Equiv L.graphLanguage M N (graphExpansion L M) (graphExpansion L N)) (x : M) :
    ((graphExpansionEquiv L).symm e) x =
      @Language.Equiv.toEquiv L.graphLanguage M N (graphExpansion L M) (graphExpansion L N) e x :=
  rfl

/-- Computability of an `L`-structure along `ι : M ↪ ℕ` is equivalent to computability of its
graph expansion `graphExpansion L M` along `ι`. -/
theorem isComputableOn_graphExpansion_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] :
    @IsComputableOn L.graphLanguage _ M ι (graphExpansion L M) ↔ IsComputableOn L ι := by
  let _ := graphExpansion L M
  rw [isComputableOn_iff_computablePred_atomicDiagramOn,
    isComputableOn_iff_computablePred_atomicDiagramOn]
  exact ⟨fun hG ↦ computablePred_of_boolQuery (Computable.fst.comp computable_graphDiagBwdQuery)
      (Computable.snd.comp computable_graphDiagBwdQuery) hG
      (mem_atomicDiagramOn_iff_graphExpansion ι),
    fun hL ↦ computablePred_of_boolQuery (Computable.fst.comp computable_graphDiagFwdQuery)
      (Computable.snd.comp computable_graphDiagFwdQuery) hL
      (mem_atomicDiagramOn_graphExpansion_iff ι)⟩

/-- If `M` is computable on `ι : M ↪ ℕ`, then `graphExpansion L M` is computable on `ι`. -/
theorem isComputableOn_graphExpansion {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] (hM : IsComputableOn L ι) :
    @IsComputableOn L.graphLanguage _ M ι (graphExpansion L M) :=
  (isComputableOn_graphExpansion_iff ι).mpr hM

/-- Lifts a `ComputableCopy L` to `ComputableCopy L.graphLanguage` on the exact same carrier. -/
def graphExpansionCopy {L : Language.{0, 0}} [ComputableLanguage L]
    (A : ComputableCopy L) : ComputableCopy L.graphLanguage where
  carrier := A.carrier
  carrier_computable := A.carrier_computable
  str := @graphExpansion L A.carrier A.str
  isComputable := @isComputableOn_graphExpansion L _ A.carrier
    ⟨Subtype.val, Subtype.val_injective⟩ A.str A.isComputable

@[simp, grind =]
theorem graphExpansionCopy_carrier {L : Language.{0, 0}} [ComputableLanguage L]
    (A : ComputableCopy L) : (graphExpansionCopy A).carrier = A.carrier := rfl

theorem graphExpansionCopy_injective {L : Language.{0, 0}} [ComputableLanguage L] :
    Function.Injective (graphExpansionCopy (L := L)) := by
  intro A B h
  have hU : A.carrier = B.carrier := congrArg (ComputableCopy.carrier (L := L.graphLanguage)) h
  rcases A with ⟨U, hUc, sA, hsA⟩; rcases B with ⟨U', hU'c, sB, hsB⟩
  dsimp only at hU; subst hU; refine ComputableCopy.ext_carrier_diagram rfl ?_
  have hG := congrArg ComputableCopy.diagram h; ext c
  exact (@mem_atomicDiagramOn_iff_graphExpansion L _ U ⟨Subtype.val, Subtype.val_injective⟩ sA
    c).trans ((and_congr_right fun _ ↦ (congrArg (fun D ↦ (graphDiagBwdQuery c).2 ∈ D)
    hG).to_iff).trans (@mem_atomicDiagramOn_iff_graphExpansion L _ U
    ⟨Subtype.val, Subtype.val_injective⟩ sB c).symm)

/-- Uniformly translates joint diagram computability of an `ι`-indexed sequence of copies across
`L_fam` to joint diagram computability of their graph expansions `graphExpansionCopy (A i)`. -/
theorem computablePred_diagram_graphExpansionCopy {ι : Type*} [Primcodable ι]
    {L_fam : ι → Language.{0, 0}} [∀ i, ComputableLanguage (L_fam i)]
    (A : ∀ i : ι, ComputableCopy (L_fam i))
    (hDiag : ComputablePred fun p : ι × ℕ ↦ p.2 ∈ (A p.1).diagram) :
    ComputablePred fun p : ι × ℕ ↦ p.2 ∈ (graphExpansionCopy (A p.1)).diagram := by
  have hqG := computable_graphDiagFwdQuery.comp (Computable.snd (α := ι) (β := ℕ))
  exact computablePred_of_boolQuery (Computable.fst.comp hqG)
    (Computable.fst.pair (Computable.snd.comp hqG)) hDiag fun ⟨i, c⟩ ↦
    @mem_atomicDiagramOn_graphExpansion_iff (L_fam i) _ (A i).carrier
      ⟨Subtype.val, Subtype.val_injective⟩ (A i).str c

theorem isomorphismSpectrum_graphExpansionCopy {L : Language.{0, 0}} [ComputableLanguage L]
    (A B : ComputableCopy L) :
    isomorphismSpectrum L.graphLanguage (graphExpansionCopy A) (graphExpansionCopy B) =
      isomorphismSpectrum L A B := by
  let _ := A.str; let _ := B.str
  let _ := (graphExpansionCopy A).str; let _ := (graphExpansionCopy B).str
  ext d; simp only [mem_isomorphismSpectrum_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let e' : A.carrier ≃[L] B.carrier :=
      (@graphExpansionEquiv L A.carrier B.carrier A.str B.str).symm e
    exact ⟨e', (show A.isoDeg e' = (graphExpansionCopy A).isoDeg e by
      rw [ComputableCopy.isoDeg_def, ComputableCopy.isoDeg_def]; rfl).trans_le he⟩
  · let e' : (graphExpansionCopy A).carrier ≃[L.graphLanguage] (graphExpansionCopy B).carrier :=
      @graphExpansionEquiv L A.carrier B.carrier A.str B.str e
    exact ⟨e', (show (graphExpansionCopy A).isoDeg e' = A.isoDeg e by
      rw [ComputableCopy.isoDeg_def, ComputableCopy.isoDeg_def]; rfl).trans_le he⟩

/-! ### 3. Functional Graph Structures and Copy Pullback -/

/-- Predicate characterizing `L.graphLanguage`-structures whose function-graph relations define
total single-valued operations. -/
def IsFunctionalGraphStructure (L : Language.{u, v}) (N : Type w)
    [L.graphLanguage.Structure N] : Prop :=
  ∀ (k : ℕ) (f : L.Functions k) (xs : Fin k → N),
    ∃! y : N, Structure.RelMap (L := L.graphLanguage) (GraphRelation.graph f) (Fin.snoc xs y)

theorem isFunctionalGraphStructure_def (L : Language.{u, v}) (N : Type w)
    [L.graphLanguage.Structure N] :
    IsFunctionalGraphStructure L N = ∀ (k : ℕ) (f : L.Functions k) (xs : Fin k → N),
      ∃! y : N, Structure.RelMap (L := L.graphLanguage) (GraphRelation.graph f) (Fin.snoc xs y) :=
  rfl

@[simp, grind =]
theorem isFunctionalGraphStructure_iff (L : Language.{u, v}) (N : Type w)
    [L.graphLanguage.Structure N] :
    IsFunctionalGraphStructure L N ↔ ∀ (k : ℕ) (f : L.Functions k) (xs : Fin k → N),
      ∃! y : N, Structure.RelMap (L := L.graphLanguage) (GraphRelation.graph f) (Fin.snoc xs y) :=
  Iff.rfl

theorem isFunctionalGraphStructure_graphExpansion (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : @IsFunctionalGraphStructure L M (graphExpansion L M) := fun k f xs ↦
  ⟨Structure.funMap f xs,
    (@graphExpansion_relMap_graph L M _ k f (Fin.snoc xs (Structure.funMap f xs))).mpr (by simp),
    fun y hy ↦ by
      simpa using ((@graphExpansion_relMap_graph L M _ k f (Fin.snoc xs y)).mp hy).symm⟩

theorem IsFunctionalGraphStructure.of_equiv {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.graphLanguage.Structure M] [L.graphLanguage.Structure N]
    (hM : IsFunctionalGraphStructure L M) (e : M ≃[L.graphLanguage] N) :
    IsFunctionalGraphStructure L N := by
  intro k f ys; obtain ⟨x, hx, huniq⟩ := hM k f (e.symm ∘ ys)
  refine ⟨e x, ?_, fun y hy ↦ ?_⟩
  · have hsnoc : (e ∘ Fin.snoc (e.symm ∘ ys) x) = Fin.snoc ys (e x) := by
      ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
    dsimp only; rw [← hsnoc]
    exact (e.map_rel (GraphRelation.graph f) (Fin.snoc (e.symm ∘ ys) x)).mpr hx
  · have hsnoc : (e.symm ∘ Fin.snoc ys y) = Fin.snoc (e.symm ∘ ys) (e.symm y) := by
      ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
    have hy' : Structure.RelMap (L := L.graphLanguage) (GraphRelation.graph f)
        (Fin.snoc (e.symm ∘ ys) (e.symm y)) := by
      rw [← hsnoc]; exact (e.symm.map_rel (GraphRelation.graph f) (Fin.snoc ys y)).mpr hy
    exact ((congrArg e (huniq (e.symm y) hy')).symm.trans (e.apply_symm_apply y)).symm

/-- Reconstructs an `L`-structure on `N` from a functional `L.graphLanguage`-structure on `N`. -/
@[instance_reducible]
noncomputable def ungraphStructure (L : Language.{u, v}) (N : Type w)
    [L.graphLanguage.Structure N] (hFunc : IsFunctionalGraphStructure L N) : L.Structure N where
  funMap {k} f xs := (hFunc k f xs).choose
  RelMap {_} R xs := Structure.RelMap (L := L.graphLanguage) (GraphRelation.base R) xs

theorem graphExpansion_ungraphStructure (L : Language.{u, v}) (N : Type w)
    [s : L.graphLanguage.Structure N] (hFunc : IsFunctionalGraphStructure L N) :
    @graphExpansion L N (ungraphStructure L N hFunc) = s := by
  let _ : L.Structure N := ungraphStructure L N hFunc
  ext n f xs
  · exact PEmpty.elim f
  · cases f with
    | base R => exact graphExpansion_relMap_base R xs
    | graph g =>
      rw [graphExpansion_relMap_graph]
      change (hFunc _ g (Fin.init xs)).choose = xs (Fin.last _) ↔
        s.RelMap (GraphRelation.graph g) xs
      have hspec := (hFunc _ g (Fin.init xs)).choose_spec
      exact ⟨fun hEq ↦ (by rw [hEq, Fin.snoc_init_self] :
          Fin.snoc (Fin.init xs) ((hFunc _ g (Fin.init xs)).choose) = xs) ▸ hspec.1,
        fun hRel ↦ (hspec.2 (xs (Fin.last _)) (by dsimp only; rwa [Fin.snoc_init_self])).symm⟩

/-- Pulls back a functional `ComputableCopy L.graphLanguage` to a `ComputableCopy L` on the exact
same carrier subset of `ℕ`. -/
noncomputable def ungraphCopy (L : Language.{0, 0}) [ComputableLanguage L]
    (B : ComputableCopy L.graphLanguage)
    (hFunc : @IsFunctionalGraphStructure L B.carrier B.str) : ComputableCopy L where
  carrier := B.carrier
  carrier_computable := B.carrier_computable
  str := @ungraphStructure L B.carrier B.str hFunc
  isComputable := by
    let sL := @ungraphStructure L B.carrier B.str hFunc
    have hCompG : @IsComputableOn L.graphLanguage _ B.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ (@graphExpansion L B.carrier sL) := by
      rw [@graphExpansion_ungraphStructure L B.carrier B.str hFunc]; exact B.isComputable
    exact (@isComputableOn_graphExpansion_iff L _ B.carrier
      ⟨Subtype.val, Subtype.val_injective⟩ sL).mp hCompG

@[simp, grind =]
theorem ungraphCopy_carrier (L : Language.{0, 0}) [ComputableLanguage L]
    (B : ComputableCopy L.graphLanguage) (hFunc : @IsFunctionalGraphStructure L B.carrier B.str) :
    (ungraphCopy L B hFunc).carrier = B.carrier := rfl

theorem graphExpansion_ungraphCopy_str (L : Language.{0, 0}) [ComputableLanguage L]
    (B : ComputableCopy L.graphLanguage) (hFunc : @IsFunctionalGraphStructure L B.carrier B.str) :
    @graphExpansion L B.carrier (ungraphCopy L B hFunc).str = B.str :=
  @graphExpansion_ungraphStructure L B.carrier B.str hFunc

@[simp]
theorem graphExpansionCopy_ungraphCopy (L : Language.{0, 0}) [ComputableLanguage L]
    (B : ComputableCopy L.graphLanguage) (hFunc : @IsFunctionalGraphStructure L B.carrier B.str) :
    graphExpansionCopy (ungraphCopy L B hFunc) = B := by
  refine ComputableCopy.ext_carrier_diagram rfl ?_
  simp only [ComputableCopy.diagram_def, ungraphCopy_carrier, graphExpansionCopy_carrier]
  congr 1; exact graphExpansion_ungraphCopy_str L B hFunc

@[simp]
theorem ungraphCopy_graphExpansionCopy {L : Language.{0, 0}} [ComputableLanguage L]
    (A : ComputableCopy L) :
    ungraphCopy L (graphExpansionCopy A)
      (show @IsFunctionalGraphStructure L (graphExpansionCopy A).carrier
        (graphExpansionCopy A).str from
        @isFunctionalGraphStructure_graphExpansion L A.carrier A.str) = A :=
  graphExpansionCopy_injective (graphExpansionCopy_ungraphCopy L (graphExpansionCopy A) _)

/-- Pulls back a uniformly computable sequence of functional `L.graphLanguage`-copies `G : ℕ →
ComputableCopy L.graphLanguage` along `ungraphCopy` while preserving uniform computability. -/
theorem isUniformlyComputableFamilyOn_ungraphCopy (L : Language.{0, 0}) [ComputableLanguage L]
    (G : ℕ → ComputableCopy L.graphLanguage)
    (hFunc : ∀ i : ℕ, @IsFunctionalGraphStructure L (G i).carrier (G i).str)
    (hUnif : @IsUniformlyComputableFamilyOn L.graphLanguage _ Set.univ
      (fun i ↦ (G i).carrier) (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)
      (fun i ↦ (G i).str)) :
    IsUniformlyComputableFamilyOn L Set.univ (fun i ↦ (ungraphCopy L (G i) (hFunc i)).carrier)
      (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩) := by
  have hG_diag : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (G p.1).diagram :=
    hUnif.2.2.of_eq fun p ↦ by simp [Set.mem_univ, ComputableCopy.diagram_def]
  have hq := computable_graphDiagBwdQuery.comp (Computable.snd (α := ℕ) (β := ℕ))
  have hDiag : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (ungraphCopy L (G p.1) (hFunc p.1)).diagram :=
    computablePred_of_boolQuery (Computable.fst.comp hq)
      (Computable.fst.pair (Computable.snd.comp hq)) hG_diag fun ⟨i, c⟩ ↦ by
      let B := ungraphCopy L (G i) (hFunc i)
      have h1 := @mem_atomicDiagramOn_iff_graphExpansion L _ B.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ B.str c
      have hG_str : @graphExpansion L B.carrier B.str = (G i).str :=
        graphExpansion_ungraphCopy_str L (G i) (hFunc i)
      change c ∈ @atomicDiagramOn L _ B.carrier ⟨Subtype.val, Subtype.val_injective⟩ B.str ↔
        (graphDiagBwdQuery c).1 = true ∧
          (graphDiagBwdQuery c).2 ∈ @atomicDiagramOn L.graphLanguage _ (G i).carrier
            ⟨Subtype.val, Subtype.val_injective⟩ (G i).str
      rw [h1, ← hG_str]
      rfl
  refine ⟨PaperLib.ComputablePred.univ, hUnif.2.1, ?_⟩
  · refine hDiag.of_eq fun p ↦ ?_
    simp [Set.mem_univ, ComputableCopy.diagram_def]

theorem isUniformlyComputablyCategoricalIn_graphExpansion_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [L.Structure M] (d : TuringDegree) :
    @IsUniformlyComputablyCategoricalIn L.graphLanguage _ M (graphExpansion L M) d ↔
      IsUniformlyComputablyCategoricalIn L M d := by
  obtain ⟨fwdG, hfwdG_comp, hfwdG⟩ :=
    exists_code_of_boolQuery graphDiagFwdQuery computable_graphDiagFwdQuery
  obtain ⟨bwdG, hbwdG_comp, hbwdG⟩ :=
    exists_code_of_boolQuery graphDiagBwdQuery computable_graphDiagBwdQuery
  constructor
  · rintro ⟨⟨C, ⟨eG⟩⟩, hforG⟩
    have hFunc : @IsFunctionalGraphStructure L C.carrier C.str :=
      @IsFunctionalGraphStructure.of_equiv L M C.carrier (graphExpansion L M) C.str
        (isFunctionalGraphStructure_graphExpansion L M) eG
    let A₀ := ungraphCopy L C hFunc
    have hEqA₀ : @graphExpansion L A₀.carrier A₀.str = C.str :=
      graphExpansion_ungraphCopy_str L C hFunc
    have hIsoA₀ : Nonempty (M ≃[L] A₀.carrier) :=
      ⟨(@graphExpansionEquiv L M A₀.carrier _ A₀.str).symm (hEqA₀.symm ▸ eG)⟩
    refine ⟨⟨⟨A₀, hIsoA₀⟩⟩, fun A ↦ ?_⟩
    let AG : @IsomorphicCopies L.graphLanguage _ M (graphExpansion L M) :=
      ⟨graphExpansionCopy A.1, ⟨@graphExpansionEquiv L M A.1.carrier _ A.1.str A.2.some⟩⟩
    obtain ⟨O, hO, g, hg, hspec⟩ := hforG AG
    refine ⟨O, hO, fun p ↦ g (fwdG p.1, p.2),
      recursiveIn_comp_computable hg ((hfwdG_comp.comp Computable.fst).pair Computable.snd),
      fun e B hIso he ↦ ?_⟩
    have heG := hfwdG B.diagram (graphExpansionCopy B).diagram
      (fun c ↦ @mem_atomicDiagramOn_graphExpansion_iff L _ B.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ B.str c) e he
    obtain ⟨ψ', hψ'⟩ := hspec (fwdG e) (graphExpansionCopy B)
      ⟨@graphExpansionEquiv L M B.carrier _ B.str hIso.some⟩ heG
    exact ⟨(@graphExpansionEquiv L A.1.carrier B.carrier A.1.str B.str).symm ψ', hψ'⟩
  · rintro ⟨⟨A₀, ⟨eL⟩⟩, hforL⟩
    refine ⟨⟨⟨graphExpansionCopy A₀, ⟨@graphExpansionEquiv L M A₀.carrier _ A₀.str eL⟩⟩⟩,
      fun C ↦ ?_⟩
    obtain ⟨eC⟩ := C.2
    have hFuncC : @IsFunctionalGraphStructure L C.1.carrier C.1.str :=
      @IsFunctionalGraphStructure.of_equiv L M C.1.carrier (graphExpansion L M) C.1.str
        (isFunctionalGraphStructure_graphExpansion L M) eC
    let A := ungraphCopy L C.1 hFuncC
    have hEqA : @graphExpansion L A.carrier A.str = C.1.str :=
      graphExpansion_ungraphCopy_str L C.1 hFuncC
    have hIsoA : Nonempty (M ≃[L] A.carrier) :=
      ⟨(@graphExpansionEquiv L M A.carrier _ A.str).symm (hEqA.symm ▸ eC)⟩
    obtain ⟨O, hO, g, hg, hspec⟩ := hforL ⟨A, hIsoA⟩
    refine ⟨O, hO, fun p ↦ g (bwdG p.1, p.2),
      recursiveIn_comp_computable hg ((hbwdG_comp.comp Computable.fst).pair Computable.snd),
      fun e D hIsoG he ↦ ?_⟩
    obtain ⟨B₀, hIsoB, rfl⟩ : ∃ (B₀ : ComputableCopy L) (_ : Nonempty (M ≃[L] B₀.carrier)),
        graphExpansionCopy B₀ = D := by
      obtain ⟨eG⟩ := hIsoG
      have hFunc : @IsFunctionalGraphStructure L D.carrier D.str :=
        @IsFunctionalGraphStructure.of_equiv L M D.carrier (graphExpansion L M) D.str
          (isFunctionalGraphStructure_graphExpansion L M) eG
      let B := ungraphCopy L D hFunc
      have hEq : @graphExpansion L B.carrier B.str = D.str :=
        graphExpansion_ungraphCopy_str L D hFunc
      exact ⟨B, ⟨(@graphExpansionEquiv L M B.carrier _ B.str).symm (hEq.symm ▸ eG)⟩,
        graphExpansionCopy_ungraphCopy L D hFunc⟩
    have heL := hbwdG (graphExpansionCopy B₀).diagram B₀.diagram
      (fun c ↦ @mem_atomicDiagramOn_iff_graphExpansion L _ B₀.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ B₀.str c) e he
    obtain ⟨ψ, hψ⟩ := hspec (bwdG e) B₀ hIsoB heL
    let ψG := @graphExpansionEquiv L A.carrier B₀.carrier A.str B₀.str ψ
    refine ⟨{ toEquiv := ψ.toEquiv
              map_fun' := fun f ↦ PEmpty.elim f
              map_rel' := fun {_} R xs ↦ ?_ }, hψ⟩
    change Structure.RelMap (self := (graphExpansionCopy B₀).str) R (ψ ∘ xs) ↔
      Structure.RelMap (self := C.1.str) R xs
    rw [← hEqA]
    exact @Language.Equiv.map_rel _ _ _ (@graphExpansion L A.carrier A.str)
      (@graphExpansion L B₀.carrier B₀.str) ψG _ R xs

end FirstOrder.Language
