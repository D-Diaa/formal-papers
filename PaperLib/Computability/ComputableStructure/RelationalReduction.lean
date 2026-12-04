module

public import PaperLib.Computability.ComputableStructure.Composite
public import PaperLib.Computability.ComputableStructure.GraphExpansion
public import PaperLib.Computability.ComputableStructure.PosRel

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Relational Reduction and Uniform Positive-Arity Language Lifts

This module combines the computable graph expansion (`GraphExpansion`) with the positive-arity
relational lift (`PosRel`) and extends the reduction uniformly across computable families of
languages:

1. **Combined positive-arity relational lift `posRelGraphLanguage`**: associates to an arbitrary
   computable language `L` the positive-arity relational language `posRelGraphLanguage L`,
   preserving isomorphism spectra (`isomorphismSpectrum_posRelGraphCopy`,
   `isomorphismSpectrum_posRelGraphCopy_of_iso`) and, on nonempty structures, `IsomorphicCopies`,
   `categoricitySpectrum`, degrees and strong degrees of categoricity, spectral dimension, and
   uniform categoricity spectra.
2. **Uniform family lift over `ComputableLanguageFamily`**: lifts `ComputableLanguageFamily`
   across `graphLanguage` and `posRelLanguage` and embeds copy sequences across `L_fam` into the
   single positive-arity relational language `indexedSumPosRelLanguage L_fam` while preserving
   pairwise isomorphism spectra and uniform computability.

All declarations in this module use only the standard Lean axioms.
-/

@[expose] public section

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

private lemma computablePred_of_boolQuery₂ {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α → Prop} {Q : β → Prop} {b : α → Bool} {f₁ f₂ : α → β} (hb : Computable b)
    (hf₁ : Computable f₁) (hf₂ : Computable f₂) (hQ : ComputablePred Q)
    (hiff : ∀ a, P a ↔ b a = true ∧ Q (f₁ a) ∧ Q (f₂ a)) : ComputablePred P :=
  (computablePred_and (hb.computablePred_eq (Computable.const true))
    (computablePred_and (computablePred_comp_pred Q hQ hf₁)
      (computablePred_comp_pred Q hQ hf₂))).of_eq fun a ↦ (hiff a).symm

private lemma cDecEqNat {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (f a = g a) :=
  (Primrec.eq.decide.to_comp.comp hf hg).of_eq fun _ ↦ by simp

private lemma cRelCode {α : Type*} [Primcodable α] {fn fr : α → ℕ} {fa : α → List ℕ}
    (hn : Computable fn) (hr : Computable fr) (ha : Computable fa) :
    Computable fun a ↦ relAtomCode (fn a) (fr a) (fa a) :=
  primrec_relAtomCode.to_comp.comp (hn.pair (hr.pair ha))

private lemma recursiveIn_comp_computable {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} {g : β →. γ} (hg : RecursiveIn O g) {f : α → β}
    (hf : Computable f) : RecursiveIn O (fun a ↦ g (f a)) := by
  have hg' : Nat.RecursiveIn O fun n ↦
      Part.bind (decode (α := β) n) fun b ↦ (g b).map encode := hg
  have hf' : Nat.Partrec fun n ↦
      Part.bind (decode (α := α) n) fun a ↦ Part.some (encode (f a)) := hf.partrec
  exact (Nat.RecursiveIn.comp hg' (Nat.Partrec.recursiveIn hf')).of_eq fun n ↦ by
    cases decode (α := α) n <;> simp [encodek]

private lemma set_biInter_map_equiv {α β γ : Type*} (S : Finset α) (e : α ≃ β)
    (f : β → Set γ) : (⋂ b ∈ S.map e.toEmbedding, f b) = ⋂ a ∈ S, f (e a) := by
  ext x; simp only [Set.mem_iInter, Finset.mem_map]
  exact ⟨fun h a ha ↦ h (e a) ⟨a, ha, rfl⟩, fun h _ ⟨a, ha, hab⟩ ↦ hab ▸ h a ha⟩

private lemma zeroAgree_of_equiv {L : Language.{0, 0}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (r : L.Relations 0) :
    Structure.RelMap r (finZeroElim : Fin 0 → M) ↔ Structure.RelMap r (finZeroElim : Fin 0 → N) :=
  ((funext finZeroElim : (⇑e ∘ (finZeroElim : Fin 0 → M)) = finZeroElim) ▸
    e.map_rel (n := 0) r finZeroElim).symm

@[simp]
private lemma posRelEnc_one_inl {L : Language.{0, 0}} [ComputableLanguage L]
    (r : L.Relations 0) :
    posRelEnc 1 (Sum.inl r) = 2 * ComputableLanguage.encodeRel (L := L) r := rfl

@[simp]
private lemma posRelEnc_one_inr {L : Language.{0, 0}} [ComputableLanguage L]
    (r : L.Relations 1) :
    posRelEnc 1 (Sum.inr r) = 2 * ComputableLanguage.encodeRel (L := L) r + 1 := rfl

@[simp]
private lemma encodeRel_posRel_inl {L : Language.{0, 0}} [ComputableLanguage L]
    (r : L.Relations 0) :
    ComputableLanguage.encodeRel (L := posRelLanguage L) (n := 1) (Sum.inl r) =
      2 * ComputableLanguage.encodeRel (L := L) r := rfl

@[simp]
private lemma encodeRel_posRel_inr {L : Language.{0, 0}} [ComputableLanguage L]
    (r : L.Relations 1) :
    ComputableLanguage.encodeRel (L := posRelLanguage L) (n := 1) (Sum.inr r) =
      2 * ComputableLanguage.encodeRel (L := L) r + 1 := rfl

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

private lemma notMem_atomicDiagramOn_of_isRelational_tags {L : Language.{0, 0}}
    [ComputableLanguage L] [L.IsRelational] {M : Type*} (ι : M ↪ ℕ) [L.Structure M] {c : ℕ}
    (ht0 : c.unpair.1 ≠ 0) (ht1 : c.unpair.1 ≠ 1) : c ∉ atomicDiagramOn L ι := by
  rw [mem_atomicDiagramOn_iff]; rintro (⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, f, _⟩)
  · exact ht0 (by simp [eqAtomCode_def])
  · exact ht1 (by simp [relAtomCode_def])
  · exact isEmptyElim f

private def posRelDiagFwdQueriesAux (u1 : ℕ → ℕ × ℕ × List ℕ) (c : ℕ) : Bool × ℕ × ℕ :=
  bif decide (c.unpair.1 = 0) then (true, c, c)
  else bif decide (c.unpair.1 = 1) then
    bif decide ((u1 c).1 = 0) then (false, 0, 0)
    else bif decide ((u1 c).1 = 1) then
      bif decide ((u1 c).2.1 % 2 = 0) then
        bif decide ((u1 c).2.2.length = 1) then
          (true, eqAtomCode ((u1 c).2.2[0]?.getD 0) ((u1 c).2.2[0]?.getD 0),
            relAtomCode 0 ((u1 c).2.1 / 2) [])
        else (false, 0, 0)
      else (true, relAtomCode 1 ((u1 c).2.1 / 2) (u1 c).2.2,
        relAtomCode 1 ((u1 c).2.1 / 2) (u1 c).2.2)
    else (true, c, c)
  else (false, 0, 0)

private lemma computable_posRelDiagFwdQueriesAux {u1 : ℕ → ℕ × ℕ × List ℕ} (hu1 : Computable u1) :
    Computable (posRelDiagFwdQueriesAux u1) := by
  have htag := Computable.fst.comp Computable.unpair
  have hn := Computable.fst.comp hu1; have hr := Computable.fst.comp (Computable.snd.comp hu1)
  have ha := Computable.snd.comp (Computable.snd.comp hu1)
  have hrDiv := Primrec.nat_div.to_comp.comp hr (Computable.const 2)
  have ha0 := Primrec.option_getD.to_comp.comp
    (Primrec.list_getElem?.to_comp.comp ha (Computable.const 0)) (Computable.const 0)
  have heqA := primrec₂_eqAtomCode.to_comp.comp ha0 ha0
  have hrel0 := cRelCode (Computable.const 0) hrDiv (Computable.const [])
  have hrel1 := cRelCode (Computable.const 1) hrDiv ha
  have hsame : Computable fun c : ℕ ↦ (true, c, c) :=
    (Computable.const true).pair (Computable.id.pair Computable.id)
  have hn1Br := Computable.cond
    (cDecEqNat (Primrec.nat_mod.to_comp.comp hr (Computable.const 2)) (Computable.const 0))
    (Computable.cond (cDecEqNat (Computable.list_length.comp ha) (Computable.const 1))
      ((Computable.const true).pair (heqA.pair hrel0)) (Computable.const (false, 0, 0)))
    ((Computable.const true).pair (hrel1.pair hrel1))
  exact (Computable.cond (cDecEqNat htag (Computable.const 0)) hsame
    (Computable.cond (cDecEqNat htag (Computable.const 1))
      (Computable.cond (cDecEqNat hn (Computable.const 0)) (Computable.const (false, 0, 0))
        (Computable.cond (cDecEqNat hn (Computable.const 1)) hn1Br hsame))
      (Computable.const (false, 0, 0)))).of_eq fun _ ↦ rfl

private def posRelDiagFwdQueries : ℕ → Bool × ℕ × ℕ := posRelDiagFwdQueriesAux unpackRel1

private lemma computable_posRelDiagFwdQueries : Computable posRelDiagFwdQueries :=
  computable_posRelDiagFwdQueriesAux computable_unpackRel1

private def posRelDiagBwdQueryAux (u1 : ℕ → ℕ × ℕ × List ℕ) (p : ℕ × ℕ) : Bool × ℕ :=
  bif decide (p.2.unpair.1 = 0) then (true, p.2)
  else bif decide (p.2.unpair.1 = 1) then
    bif decide ((u1 p.2).1 = 0) then
      bif decide ((u1 p.2).2.2.length = 0) then (true, relAtomCode 1 (2 * (u1 p.2).2.1) [p.1])
      else (false, 0)
    else bif decide ((u1 p.2).1 = 1) then
      (true, relAtomCode 1 (2 * (u1 p.2).2.1 + 1) (u1 p.2).2.2)
    else (true, p.2)
  else (false, 0)

private lemma computable_posRelDiagBwdQueryAux {u1 : ℕ → ℕ × ℕ × List ℕ} (hu1 : Computable u1) :
    Computable (posRelDiagBwdQueryAux u1) := by
  have hfst : Computable (Prod.fst : ℕ × ℕ → ℕ) := Computable.fst
  have hsnd : Computable (Prod.snd : ℕ × ℕ → ℕ) := Computable.snd
  have htag := Computable.fst.comp (Computable.unpair.comp hsnd); have hu := hu1.comp hsnd
  have hn := Computable.fst.comp hu; have hr := Computable.fst.comp (Computable.snd.comp hu)
  have ha := Computable.snd.comp (Computable.snd.comp hu)
  have h2r := Primrec.nat_mul.to_comp.comp (Computable.const 2) hr
  have h2r1 := Primrec.nat_add.to_comp.comp h2r (Computable.const 1)
  have hsing := Primrec.list_cons.to_comp.comp hfst (Computable.const [])
  have hsame := (Computable.const true).pair hsnd
  have hn0Br := Computable.cond (cDecEqNat (Computable.list_length.comp ha) (Computable.const 0))
    ((Computable.const true).pair (cRelCode (Computable.const 1) h2r hsing))
    (Computable.const (false, 0))
  exact (Computable.cond (cDecEqNat htag (Computable.const 0)) hsame
    (Computable.cond (cDecEqNat htag (Computable.const 1))
      (Computable.cond (cDecEqNat hn (Computable.const 0)) hn0Br
        (Computable.cond (cDecEqNat hn (Computable.const 1))
          ((Computable.const true).pair (cRelCode (Computable.const 1) h2r1 ha)) hsame))
      (Computable.const (false, 0)))).of_eq fun _ ↦ rfl

private def posRelDiagBwdQuery : ℕ × ℕ → Bool × ℕ := posRelDiagBwdQueryAux unpackRel1

private lemma computable_posRelDiagBwdQuery : Computable posRelDiagBwdQuery :=
  computable_posRelDiagBwdQueryAux computable_unpackRel1

private lemma exists_code_of_boolQuery₂ (q : ℕ → Bool × ℕ × ℕ) (hq : Computable q) :
    ∃ tr : ℕ → ℕ, Computable tr ∧
      ∀ (D₁ D₂ : Set ℕ),
        (∀ c : ℕ, c ∈ D₂ ↔ (q c).1 = true ∧ (q c).2.1 ∈ D₁ ∧ (q c).2.2 ∈ D₁) →
        ∀ e : ℕ, (∀ c : ℕ, (ofNat Nat.Partrec.Code e).eval c = Part.some (D₁.indicator 1 c)) →
          ∀ c : ℕ, (ofNat Nat.Partrec.Code (tr e)).eval c = Part.some (D₂.indicator 1 c) := by
  classical
  let ev1 : ℕ →. ℕ := fun z ↦ (ofNat Nat.Partrec.Code z.unpair.1).eval (q z.unpair.2).2.1
  let ev2 : ℕ →. ℕ := fun z ↦ (ofNat Nat.Partrec.Code z.unpair.1).eval (q z.unpair.2).2.2
  have hev1 : Partrec ev1 := Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair))
    (Computable.fst.comp (Computable.snd.comp (hq.comp (Computable.snd.comp Computable.unpair))))
  have hev2 : Partrec ev2 := Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp (Computable.snd.comp (hq.comp (Computable.snd.comp Computable.unpair))))
  let step : ℕ →. ℕ := fun z ↦ bif (q z.unpair.2).1 then
    (ev1 z).bind fun v₁ ↦ bif decide (v₁ = 1) then ev2 z else Part.some 0 else Part.some 0
  have hstep : Nat.Partrec step := Partrec.nat_iff.mp <|
    Partrec.cond (Computable.fst.comp (hq.comp (Computable.snd.comp Computable.unpair)))
      (Partrec.bind hev1 (Partrec.cond (cDecEqNat Computable.snd (Computable.const 1))
        (hev2.comp Computable.fst) (Computable.const 0).partrec)) (Computable.const 0).partrec
  obtain ⟨c₀, hc₀⟩ := Nat.Partrec.Code.exists_code.mp hstep
  refine ⟨fun e ↦ encode (c₀.curry e), Computable.encode.comp
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c₀) Primrec.id).to_comp,
    fun D₁ D₂ hiff e he c ↦ ?_⟩
  rw [ofNat_encode, Nat.Partrec.Code.eval_curry]; refine (congrFun hc₀ (Nat.pair e c)).trans ?_
  dsimp only [step, ev1, ev2]; simp only [Nat.unpair_pair]
  cases hqc : (q c).1
  · simp only [Bool.cond_false]
    rw [Set.indicator_of_notMem (fun hc₂ ↦ Bool.false_ne_true (hqc ▸ ((hiff c).mp hc₂).1))]
  · simp only [Bool.cond_true, he, Part.bind_some]
    by_cases h₁ : (q c).2.1 ∈ D₁
    · simp only [Set.indicator_of_mem h₁, Pi.one_apply, decide_true, Bool.cond_true]; congr 1
      by_cases h₂ : (q c).2.2 ∈ D₁
      · simp [h₂, (hiff c).mpr ⟨hqc, h₁, h₂⟩]
      · simp [h₂, show c ∉ D₂ from fun hc₂ ↦ h₂ ((hiff c).mp hc₂).2.2]
    · simp only [Set.indicator_of_notMem h₁, decide_eq_false (by omega : ¬ (0 : ℕ) = 1),
        Bool.cond_false]
      rw [Set.indicator_of_notMem (fun hc₂ ↦ h₁ ((hiff c).mp hc₂).2.1)]

end Helpers

/-! ### 1. Combined Positive-Arity Relational Lift and Spectral Invariance -/

section PosRelGraph

private lemma mem_atomicDiagramOn_posRelStructure_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] (c : ℕ) :
    c ∈ @atomicDiagramOn (posRelLanguage L) _ M ι (posRelStructure L M) ↔
      (posRelDiagFwdQueries c).1 = true ∧ (posRelDiagFwdQueries c).2.1 ∈ atomicDiagramOn L ι ∧
        (posRelDiagFwdQueries c).2.2 ∈ atomicDiagramOn L ι := by
  let _ := posRelStructure L M
  by_cases ht0 : c.unpair.1 = 0
  · obtain ⟨a, b, rfl⟩ := exists_eqAtomCode_of_tag0 ht0
    simp [posRelDiagFwdQueries, posRelDiagFwdQueriesAux, ht0]
  · by_cases ht1 : c.unpair.1 = 1
    · obtain ⟨n, rCode, args, rfl⟩ := exists_relAtomCode_of_tag1 ht1
      have ht1' : (relAtomCode n rCode args).unpair.1 = 1 := ht1
      rcases n with _ | _ | k
      · have hq : posRelDiagFwdQueries (relAtomCode 0 rCode args) = (false, 0, 0) := by
          simp [posRelDiagFwdQueries, posRelDiagFwdQueriesAux, ht1']
        rw [hq]; simp only [Bool.false_eq_true, false_and, iff_false,
          relAtomCode_mem_atomicDiagramOn_iff]; rintro ⟨r, _⟩; exact Empty.elim r
      · by_cases hmod : rCode % 2 = 0
        · by_cases hlen : args.length = 1
          · rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
            · simp at hlen
            · have ht1a : (relAtomCode 1 rCode [a]).unpair.1 = 1 := ht1'
              have hq : posRelDiagFwdQueries (relAtomCode 1 rCode [a]) =
                  (true, eqAtomCode a a, relAtomCode 0 (rCode / 2) []) := by
                simp [posRelDiagFwdQueries, posRelDiagFwdQueriesAux, ht1a, hmod]
              rw [hq]; simp only [true_and, relAtomCode_mem_atomicDiagramOn_iff,
                eqAtomCode_mem_atomicDiagramOn_iff, and_true]
              constructor
              · rintro ⟨r | r, xs, hr, hxs, hrel⟩
                · simp only [encodeRel_posRel_inl] at hr
                  exact ⟨⟨xs 0, by simpa using hxs⟩, r, finZeroElim, by omega, by simp,
                    (posRelStructure_relMap_inl L M r xs).mp hrel⟩
                · simp only [encodeRel_posRel_inr] at hr; omega
              · rintro ⟨⟨m, rfl⟩, r, xs0, hr, _, hrel⟩
                obtain rfl : xs0 = finZeroElim := funext finZeroElim
                exact ⟨Sum.inl r, fun _ ↦ m, by simp; omega, by simp,
                  (posRelStructure_relMap_inl L M r _).mpr hrel⟩
            · simp at hlen
          · have hq : posRelDiagFwdQueries (relAtomCode 1 rCode args) = (false, 0, 0) := by
              simp [posRelDiagFwdQueries, posRelDiagFwdQueriesAux, ht1', hmod, hlen]
            rw [hq]; simp only [Bool.false_eq_true, false_and, iff_false,
              relAtomCode_mem_atomicDiagramOn_iff]
            rintro ⟨_, xs, _, hxs, _⟩; exact hlen (by rw [← hxs, List.length_ofFn])
        · have hq : posRelDiagFwdQueries (relAtomCode 1 rCode args) =
              (true, relAtomCode 1 (rCode / 2) args, relAtomCode 1 (rCode / 2) args) := by
            simp [posRelDiagFwdQueries, posRelDiagFwdQueriesAux, ht1', hmod]
          rw [hq]; simp only [true_and, and_self, relAtomCode_mem_atomicDiagramOn_iff]
          refine ⟨?_, fun ⟨r, xs, hr, hxs, hrel⟩ ↦ ⟨Sum.inr r, xs, by simp; omega, hxs,
            (posRelStructure_relMap_inr L M r xs).mpr hrel⟩⟩
          rintro ⟨r | r, xs, hr, hxs, hrel⟩
          · simp only [encodeRel_posRel_inl] at hr; omega
          · simp only [encodeRel_posRel_inr] at hr
            exact ⟨r, xs, by omega, hxs, (posRelStructure_relMap_inr L M r xs).mp hrel⟩
      · have hq : posRelDiagFwdQueries (relAtomCode (k + 2) rCode args) =
            (true, relAtomCode (k + 2) rCode args, relAtomCode (k + 2) rCode args) := by
          simp [posRelDiagFwdQueries, posRelDiagFwdQueriesAux, ht1']
        rw [hq]; simp only [true_and, and_self, relAtomCode_mem_atomicDiagramOn_iff]; rfl
    · simp [posRelDiagFwdQueries, posRelDiagFwdQueriesAux, ht0, ht1,
        @notMem_atomicDiagramOn_of_isRelational_tags (posRelLanguage L) _ _ M ι
          (posRelStructure L M) c ht0 ht1]

private lemma mem_atomicDiagramOn_iff_posRelStructure {L : Language.{0, 0}} [ComputableLanguage L]
    [L.IsRelational] {M : Type*} (ι : M ↪ ℕ) [L.Structure M] {a₀ : ℕ} (ha₀ : a₀ ∈ Set.range ι)
    (c : ℕ) : c ∈ atomicDiagramOn L ι ↔ (posRelDiagBwdQuery (a₀, c)).1 = true ∧
      (posRelDiagBwdQuery (a₀, c)).2 ∈
        @atomicDiagramOn (posRelLanguage L) _ M ι (posRelStructure L M) := by
  let _ := posRelStructure L M; obtain ⟨m₀, rfl⟩ := ha₀
  by_cases ht0 : c.unpair.1 = 0
  · obtain ⟨a, b, rfl⟩ := exists_eqAtomCode_of_tag0 ht0
    simp [posRelDiagBwdQuery, posRelDiagBwdQueryAux, ht0]
  · by_cases ht1 : c.unpair.1 = 1
    · obtain ⟨n, rCode, args, rfl⟩ := exists_relAtomCode_of_tag1 ht1
      have ht1' : (relAtomCode n rCode args).unpair.1 = 1 := ht1
      rcases n with _ | _ | k
      · by_cases hlen : args.length = 0
        · have hq : posRelDiagBwdQuery (ι m₀, relAtomCode 0 rCode args) =
              (true, relAtomCode 1 (2 * rCode) [ι m₀]) := by
            simp [posRelDiagBwdQuery, posRelDiagBwdQueryAux, ht1', hlen]
          rw [hq, List.length_eq_zero_iff.mp hlen]
          simp only [true_and, relAtomCode_mem_atomicDiagramOn_iff]
          refine ⟨fun ⟨r, xs0, hr, _, hrel⟩ ↦ ?_, ?_⟩
          · obtain rfl : xs0 = finZeroElim := funext finZeroElim
            exact ⟨Sum.inl r, fun _ ↦ m₀, by simp [hr], by simp,
              (posRelStructure_relMap_inl L M r _).mpr hrel⟩
          · rintro ⟨r | r, _, hr, _, hrel⟩
            · simp only [encodeRel_posRel_inl] at hr
              exact ⟨r, finZeroElim, by omega, by simp,
                (posRelStructure_relMap_inl L M r _).mp hrel⟩
            · simp only [encodeRel_posRel_inr] at hr; omega
        · have hq : posRelDiagBwdQuery (ι m₀, relAtomCode 0 rCode args) = (false, 0) := by
            simp [posRelDiagBwdQuery, posRelDiagBwdQueryAux, ht1', hlen]
          rw [hq]; simp only [Bool.false_eq_true, false_and, iff_false,
            relAtomCode_mem_atomicDiagramOn_iff]
          rintro ⟨_, xs0, _, hxs0, _⟩; exact hlen (by rw [← hxs0, List.length_ofFn])
      · have hq : posRelDiagBwdQuery (ι m₀, relAtomCode 1 rCode args) =
            (true, relAtomCode 1 (2 * rCode + 1) args) := by
          simp [posRelDiagBwdQuery, posRelDiagBwdQueryAux, ht1']
        rw [hq]; simp only [true_and, relAtomCode_mem_atomicDiagramOn_iff]
        refine ⟨fun ⟨r, xs, hr, hxs, hrel⟩ ↦ ⟨Sum.inr r, xs, by simp [hr], hxs,
          (posRelStructure_relMap_inr L M r xs).mpr hrel⟩, ?_⟩
        rintro ⟨r | r, xs, hr, hxs, hrel⟩
        · simp only [encodeRel_posRel_inl] at hr; omega
        · simp only [encodeRel_posRel_inr] at hr
          exact ⟨r, xs, by omega, hxs, (posRelStructure_relMap_inr L M r xs).mp hrel⟩
      · have hq : posRelDiagBwdQuery (ι m₀, relAtomCode (k + 2) rCode args) =
            (true, relAtomCode (k + 2) rCode args) := by
          simp [posRelDiagBwdQuery, posRelDiagBwdQueryAux, ht1']
        rw [hq]; simp only [true_and, relAtomCode_mem_atomicDiagramOn_iff]; rfl
    · simp [posRelDiagBwdQuery, posRelDiagBwdQueryAux, ht0, ht1,
        notMem_atomicDiagramOn_of_isRelational_tags ι ht0 ht1]

private lemma exists_bwdPosRelCode :
    ∃ tr : ℕ → ℕ, Computable tr ∧
      ∀ {L : Language.{0, 0}} [ComputableLanguage L] [L.IsRelational] {M : Type*} (ι : M ↪ ℕ)
        [L.Structure M], Nonempty M → ∀ e : ℕ,
        (∀ c : ℕ, (ofNat Nat.Partrec.Code e).eval c =
          Part.some ((@atomicDiagramOn (posRelLanguage L) _ M ι
            (posRelStructure L M)).indicator 1 c)) →
        ∀ c : ℕ, (ofNat Nat.Partrec.Code (tr e)).eval c =
          Part.some ((atomicDiagramOn L ι).indicator 1 c) := by
  classical
  let probe : ℕ × ℕ →. Bool := fun p ↦
    ((ofNat Nat.Partrec.Code p.1).eval (eqAtomCode p.2 p.2)).map (decide <| · = 1)
  have hprobe : Partrec probe := Partrec.map
    (Nat.Partrec.Code.eval_part.comp ((Computable.ofNat Nat.Partrec.Code).comp Computable.fst)
      (primrec₂_eqAtomCode.to_comp.comp Computable.snd Computable.snd))
    (cDecEqNat Computable.snd (Computable.const 1)).to₂
  let findElem : ℕ →. ℕ := fun e ↦ Nat.rfind fun x ↦ probe (e, x)
  have hqA : Computable fun p : ℕ × ℕ ↦ posRelDiagBwdQuery (p.2, p.1.unpair.2) :=
    computable_posRelDiagBwdQuery.comp
      (Computable.snd.pair (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
  let step : ℕ →. ℕ := fun z ↦ (findElem z.unpair.1).bind fun a₀ ↦
    bif (posRelDiagBwdQuery (a₀, z.unpair.2)).1 then
      (ofNat Nat.Partrec.Code z.unpair.1).eval (posRelDiagBwdQuery (a₀, z.unpair.2)).2
    else Part.some 0
  have hCodeFst := (Computable.ofNat Nat.Partrec.Code).comp
    (Computable.fst.comp (Computable.unpair.comp (Computable.fst (α := ℕ) (β := ℕ))))
  have hstep : Nat.Partrec step := Partrec.nat_iff.mp <|
    Partrec.bind ((Partrec.rfind hprobe.to₂).comp (Computable.fst.comp Computable.unpair)) <|
      Partrec.cond (Computable.fst.comp hqA)
        (Nat.Partrec.Code.eval_part.comp hCodeFst (Computable.snd.comp hqA))
        (Computable.const 0).partrec
  obtain ⟨c₀, hc₀⟩ := Nat.Partrec.Code.exists_code.mp hstep
  refine ⟨fun e ↦ encode (c₀.curry e), Computable.encode.comp
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c₀) Primrec.id).to_comp,
    fun {L} _ _ {M} ι _ ⟨m_wit⟩ e he c ↦ ?_⟩
  let _ := posRelStructure L M
  have hRange_ne : ∃ x : ℕ, x ∈ Set.range ι := ⟨ι m_wit, m_wit, rfl⟩
  let a₀ : ℕ := Nat.find hRange_ne; have ha₀_mem : a₀ ∈ Set.range ι := Nat.find_spec hRange_ne
  have hfind_eq : findElem e = Part.some a₀ := by
    rw [Part.eq_some_iff]; refine Nat.mem_rfind.mpr ⟨?_, fun {x} hx ↦ ?_⟩
    · have hmemP : eqAtomCode a₀ a₀ ∈ atomicDiagramOn (posRelLanguage L) ι := by simp [ha₀_mem]
      simp only [probe, he, Part.map_some, Set.indicator_of_mem hmemP, Pi.one_apply, decide_true,
        Part.mem_some_iff]
    · have hnotP : eqAtomCode x x ∉ atomicDiagramOn (posRelLanguage L) ι := by
        simp [Nat.find_min hRange_ne hx]
      simp only [probe, he, Part.map_some, Set.indicator_of_notMem hnotP,
        decide_eq_false (by omega : ¬ (0 : ℕ) = 1), Part.mem_some_iff]
  rw [ofNat_encode, Nat.Partrec.Code.eval_curry]; refine (congrFun hc₀ (Nat.pair e c)).trans ?_
  dsimp only [step]; rw [Nat.unpair_pair]; dsimp only; rw [hfind_eq, Part.bind_some]
  have hiff := @mem_atomicDiagramOn_iff_posRelStructure L _ _ M ι _ a₀ ha₀_mem c
  cases hqc : (posRelDiagBwdQuery (a₀, c)).1
  · simp only [Bool.cond_false]
    rw [Set.indicator_of_notMem (fun hcL ↦ Bool.false_ne_true (hqc ▸ (hiff.mp hcL).1))]
  · simp only [Bool.cond_true, he]; congr 1
    by_cases hmem : (posRelDiagBwdQuery (a₀, c)).2 ∈ atomicDiagramOn (posRelLanguage L) ι
    · simp [hmem, hiff.mpr ⟨hqc, hmem⟩]
    · simp [hmem, show c ∉ atomicDiagramOn L ι from fun hcL ↦ hmem (hiff.mp hcL).2]

private def IsConstantZeroPosRelStructure (L : Language.{0, 0}) (N : Type*)
    [(posRelLanguage L).Structure N] : Prop :=
  ∀ (r : L.Relations 0) (xs ys : Fin 1 → N),
    Structure.RelMap (L := posRelLanguage L) (n := 1) (Sum.inl r) xs ↔
      Structure.RelMap (L := posRelLanguage L) (n := 1) (Sum.inl r) ys

private lemma isConstantZeroPosRelStructure_posRelStructure (L : Language.{0, 0}) (M : Type*)
    [L.Structure M] : @IsConstantZeroPosRelStructure L M (posRelStructure L M) :=
  fun _ _ _ ↦ Iff.rfl

private lemma isConstantZeroPosRelStructure_of_equiv {L : Language.{0, 0}} {M N : Type*}
    [(posRelLanguage L).Structure M] [(posRelLanguage L).Structure N]
    (hM : IsConstantZeroPosRelStructure L M) (e : M ≃[posRelLanguage L] N) :
    IsConstantZeroPosRelStructure L N := fun r xs ys ↦ by
  rw [← e.symm.map_rel (n := 1) (Sum.inl r) xs, ← e.symm.map_rel (n := 1) (Sum.inl r) ys]
  exact hM r (e.symm ∘ xs) (e.symm ∘ ys)

@[instance_reducible]
private noncomputable def unposRelStructure (L : Language.{0, 0}) [L.IsRelational]
    (N : Type*) [Nonempty N] [s : (posRelLanguage L).Structure N] : L.Structure N where
  funMap f := isEmptyElim f
  RelMap {n} r xs := match n, r with
    | 0, r => s.RelMap (n := 1) (Sum.inl r) (fun _ ↦ Classical.choice ‹Nonempty N›)
    | 1, r => s.RelMap (n := 1) (Sum.inr r) xs
    | k + 2, r => s.RelMap (n := k + 2) r xs

private lemma posRelStructure_unposRelStructure (L : Language.{0, 0}) [L.IsRelational]
    (N : Type*) [Nonempty N] [s : (posRelLanguage L).Structure N]
    (hConst : IsConstantZeroPosRelStructure L N) :
    @posRelStructure L N (unposRelStructure L N) = s := by
  ext n r xs
  · exact Empty.elim r
  · rcases n with _ | _ | k
    · exact Empty.elim r
    · rcases r with r | r
      · exact hConst r (fun _ ↦ Classical.choice ‹Nonempty N›) xs
      · exact Iff.rfl
    · exact Iff.rfl

private noncomputable def unposRelCopy (L : Language.{0, 0}) [ComputableLanguage L]
    [L.IsRelational] (C : ComputableCopy (posRelLanguage L)) [Nonempty C.carrier]
    (hConst : @IsConstantZeroPosRelStructure L C.carrier C.str) : ComputableCopy L where
  carrier := C.carrier
  carrier_computable := C.carrier_computable
  str := @unposRelStructure L _ C.carrier _ C.str
  isComputable := by
    let sL := @unposRelStructure L _ C.carrier _ C.str
    rw [@isComputableOn_iff_computablePred_atomicDiagramOn L _ C.carrier
      ⟨Subtype.val, Subtype.val_injective⟩ sL]
    let x₀ : C.carrier := Classical.choice ‹Nonempty C.carrier›
    have hq : Computable fun c : ℕ ↦ posRelDiagBwdQuery (x₀.1, c) :=
      computable_posRelDiagBwdQuery.comp ((Computable.const x₀.1).pair Computable.id)
    have hDP : ComputablePred (· ∈ @atomicDiagramOn (posRelLanguage L) _ C.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ (@posRelStructure L C.carrier sL)) := by
      rw [@posRelStructure_unposRelStructure L _ C.carrier _ C.str hConst]
      exact C.computablePred_diagram
    exact computablePred_of_boolQuery (Computable.fst.comp hq) (Computable.snd.comp hq) hDP
      fun c ↦ @mem_atomicDiagramOn_iff_posRelStructure L _ _ C.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ sL x₀.1 ⟨x₀, rfl⟩ c

private lemma posRelCopy_unposRelCopy (L : Language.{0, 0}) [ComputableLanguage L]
    [L.IsRelational] (C : ComputableCopy (posRelLanguage L)) [Nonempty C.carrier]
    (hConst : @IsConstantZeroPosRelStructure L C.carrier C.str) :
    posRelCopy (unposRelCopy L C hConst) = C := by
  refine ComputableCopy.ext_carrier_diagram rfl ?_
  simp only [ComputableCopy.diagram_def]; congr 1
  exact @posRelStructure_unposRelStructure L _ C.carrier _ C.str hConst

/-- Combined positive-arity relational language associated to an arbitrary language `L`, formed by
applying `posRelLanguage` to `L.graphLanguage`. -/
abbrev posRelGraphLanguage (L : Language.{0, 0}) : Language.{0, 0} :=
  posRelLanguage L.graphLanguage

/-- Positive-arity relational structure on `M` induced by an arbitrary `L`-structure on `M`. -/
@[instance_reducible]
def posRelGraphStructure (L : Language.{0, 0}) (M : Type*) [L.Structure M] :
    (posRelGraphLanguage L).Structure M :=
  @posRelStructure L.graphLanguage M (graphExpansion L M)

/-- Bijection between `L`-isomorphisms and `(posRelGraphLanguage L)`-isomorphisms for structures
agreeing on `0`-ary relations of `L`. -/
def posRelGraphEquivOfAgree (L : Language.{0, 0}) {M N : Type*} [L.Structure M] [L.Structure N]
    (hZero : ∀ r : L.Relations 0, Structure.RelMap r (finZeroElim : Fin 0 → M) ↔
      Structure.RelMap r (finZeroElim : Fin 0 → N)) :
    (M ≃[L] N) ≃
      (@Language.Equiv (posRelGraphLanguage L) M N
        (posRelGraphStructure L M) (posRelGraphStructure L N)) :=
  (graphExpansionEquiv L).trans
    (@posRelEquivOfAgree L.graphLanguage _ M N (graphExpansion L M) (graphExpansion L N)
      fun r ↦ by
        cases r with
        | base R => rw [graphExpansion_relMap_base, graphExpansion_relMap_base]; exact hZero R)

/-- Over nonempty structures, `L`-isomorphisms correspond bijectively (preserving the underlying
map) to `(posRelGraphLanguage L)`-isomorphisms. -/
def posRelGraphEquiv (L : Language.{0, 0}) {M N : Type*} [Nonempty M]
    [L.Structure M] [L.Structure N] :
    (M ≃[L] N) ≃
      (@Language.Equiv (posRelGraphLanguage L) M N
        (posRelGraphStructure L M) (posRelGraphStructure L N)) :=
  (graphExpansionEquiv L).trans
    (@posRelEquiv L.graphLanguage _ M N _ (graphExpansion L M) (graphExpansion L N))

@[simp]
theorem posRelGraphEquiv_toEquiv (L : Language.{0, 0}) {M N : Type*} [Nonempty M]
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    @Language.Equiv.toEquiv (posRelGraphLanguage L) M N
      (posRelGraphStructure L M) (posRelGraphStructure L N) (posRelGraphEquiv L e) =
      e.toEquiv := rfl

@[simp]
theorem posRelGraphEquiv_symm_toEquiv (L : Language.{0, 0}) {M N : Type*} [Nonempty M]
    [L.Structure M] [L.Structure N]
    (e : @Language.Equiv (posRelGraphLanguage L) M N
      (posRelGraphStructure L M) (posRelGraphStructure L N)) :
    ((posRelGraphEquiv L).symm e).toEquiv =
      @Language.Equiv.toEquiv (posRelGraphLanguage L) M N
        (posRelGraphStructure L M) (posRelGraphStructure L N) e := rfl

theorem isComputableOn_posRelGraphStructure {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} (ι : M ↪ ℕ) [L.Structure M] (hM : IsComputableOn L ι) :
    @IsComputableOn (posRelGraphLanguage L) _ M ι (posRelGraphStructure L M) :=
  @isComputableOn_posRelStructure L.graphLanguage _ _ M ι (graphExpansion L M)
    (isComputableOn_graphExpansion ι hM)

theorem isComputableOn_posRelGraphStructure_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [Nonempty M] (ι : M ↪ ℕ) [L.Structure M] :
    @IsComputableOn (posRelGraphLanguage L) _ M ι (posRelGraphStructure L M) ↔
      IsComputableOn L ι := by
  refine ⟨fun hP ↦ ?_, isComputableOn_posRelGraphStructure ι⟩
  rw [← isComputableOn_graphExpansion_iff, isComputableOn_iff_computablePred_atomicDiagramOn]
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have hq : Computable fun c : ℕ ↦ posRelDiagBwdQuery (ι m₀, c) :=
    computable_posRelDiagBwdQuery.comp ((Computable.const (ι m₀)).pair Computable.id)
  exact computablePred_of_boolQuery (Computable.fst.comp hq) (Computable.snd.comp hq) hP.2 fun c ↦
    @mem_atomicDiagramOn_iff_posRelStructure L.graphLanguage _ _ M ι
      (graphExpansion L M) (ι m₀) ⟨m₀, rfl⟩ c

theorem isComputableStructure_posRelGraphStructure {L : Language.{0, 0}} [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] [hM : IsComputableStructure L M] :
    @IsComputableStructure (posRelGraphLanguage L) _ M _ (posRelGraphStructure L M) := by
  let _ := posRelGraphStructure L M
  rw [isComputableStructure_iff_isComputableOn]
  exact isComputableOn_posRelGraphStructure _ hM.isComputableOn

theorem isComputableStructure_posRelGraphStructure_iff {L : Language.{0, 0}}
    [ComputableLanguage L] (M : Type*) [Primcodable M] [Nonempty M] [L.Structure M] :
    @IsComputableStructure (posRelGraphLanguage L) _ M _ (posRelGraphStructure L M) ↔
      IsComputableStructure L M := by
  let _ := posRelGraphStructure L M
  rw [@isComputableStructure_iff_isComputableOn (posRelGraphLanguage L) _ M _
    (posRelGraphStructure L M), isComputableStructure_iff_isComputableOn]
  exact isComputableOn_posRelGraphStructure_iff _

/-- Lifts a `ComputableCopy L` to `ComputableCopy (posRelGraphLanguage L)` on the exact same
carrier subset of `ℕ`. -/
def posRelGraphCopy {L : Language.{0, 0}} [ComputableLanguage L]
    (A : ComputableCopy L) : ComputableCopy (posRelGraphLanguage L) :=
  posRelCopy (graphExpansionCopy A)

@[simp, grind =]
theorem posRelGraphCopy_carrier {L : Language.{0, 0}} [ComputableLanguage L]
    (A : ComputableCopy L) : (posRelGraphCopy A).carrier = A.carrier := rfl

theorem isomorphismSpectrum_posRelGraphCopy {L : Language.{0, 0}} [ComputableLanguage L]
    (A B : ComputableCopy L)
    (hZero : Nonempty A.carrier ∨
      ∀ r : L.Relations 0,
        @Structure.RelMap L A.carrier A.str 0 r (finZeroElim : Fin 0 → A.carrier) ↔
        @Structure.RelMap L B.carrier B.str 0 r (finZeroElim : Fin 0 → B.carrier)) :
    isomorphismSpectrum (posRelGraphLanguage L) (posRelGraphCopy A) (posRelGraphCopy B) =
      isomorphismSpectrum L A B := by
  refine (isomorphismSpectrum_posRelCopy (graphExpansionCopy A) (graphExpansionCopy B) ?_).trans
    (isomorphismSpectrum_graphExpansionCopy A B)
  rcases hZero with hne | hZ
  · exact Or.inl hne
  · refine Or.inr fun r ↦ ?_; cases r with
    | base R =>
      exact ((@graphExpansion_relMap_base L A.carrier A.str 0 R finZeroElim).trans (hZ R)).trans
        (@graphExpansion_relMap_base L B.carrier B.str 0 R finZeroElim).symm

theorem isomorphismSpectrum_posRelGraphCopy_of_iso {L : Language.{0, 0}} [ComputableLanguage L]
    (A B : ComputableCopy L) (hIso : Nonempty (A.carrier ≃[L] B.carrier)) :
    isomorphismSpectrum (posRelGraphLanguage L) (posRelGraphCopy A) (posRelGraphCopy B) =
      isomorphismSpectrum L A B :=
  let ⟨e⟩ := hIso
  isomorphismSpectrum_posRelGraphCopy A B
    (Or.inr (@zeroAgree_of_equiv L A.carrier B.carrier A.str B.str e))

private lemma exists_posRelCopy_eq (L : Language.{0, 0}) [ComputableLanguage L] [L.IsRelational]
    (M : Type*) [Nonempty M] [L.Structure M]
    (C : @IsomorphicCopies (posRelLanguage L) _ M (posRelStructure L M)) :
    ∃ A : IsomorphicCopies L M, posRelCopy A.1 = C.1 := by
  rcases C with ⟨C, ⟨eP⟩⟩
  have hne : Nonempty C.carrier :=
    ⟨@Language.Equiv.toEquiv (posRelLanguage L) M C.carrier
      (posRelStructure L M) C.str eP (Classical.choice ‹Nonempty M›)⟩
  have hConst : @IsConstantZeroPosRelStructure L C.carrier C.str :=
    @isConstantZeroPosRelStructure_of_equiv L M C.carrier (posRelStructure L M) C.str
      (isConstantZeroPosRelStructure_posRelStructure L M) eP
  let C₀ : ComputableCopy L := @unposRelCopy L _ _ C hne hConst
  have hPosEq : @posRelStructure L C₀.carrier C₀.str = C.str :=
    @posRelStructure_unposRelStructure L _ C.carrier hne C.str hConst
  exact ⟨⟨C₀, ⟨(@posRelEquiv L _ M C₀.carrier _ _ C₀.str).symm (hPosEq.symm ▸ eP)⟩⟩,
    @posRelCopy_unposRelCopy L _ _ C hne hConst⟩

private lemma exists_posRelGraphCopy_eq (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Nonempty M] [L.Structure M]
    (C : @IsomorphicCopies (posRelGraphLanguage L) _ M (posRelGraphStructure L M)) :
    ∃ A : IsomorphicCopies L M, posRelGraphCopy A.1 = C.1 := by
  obtain ⟨⟨C₀, ⟨eG⟩⟩, hC₀⟩ := @exists_posRelCopy_eq L.graphLanguage _ _ M _ (graphExpansion L M) C
  have hFunc : @IsFunctionalGraphStructure L C₀.carrier C₀.str :=
    @IsFunctionalGraphStructure.of_equiv L M C₀.carrier (graphExpansion L M) C₀.str
      (isFunctionalGraphStructure_graphExpansion L M) eG
  let A : ComputableCopy L := ungraphCopy L C₀ hFunc
  have hGraphEq : @graphExpansion L A.carrier A.str = C₀.str :=
    graphExpansion_ungraphCopy_str L C₀ hFunc
  refine ⟨⟨A, ⟨(@graphExpansionEquiv L M A.carrier _ A.str).symm (hGraphEq.symm ▸ eG)⟩⟩, ?_⟩
  dsimp only [posRelGraphCopy, A]; rw [graphExpansionCopy_ungraphCopy, hC₀]

private lemma bijective_posRelGraphIsoCopiesMap (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Nonempty M] [L.Structure M] :
    Function.Bijective (fun A : IsomorphicCopies L M ↦
      (⟨posRelGraphCopy A.1, ⟨@posRelGraphEquiv L M A.1.carrier _ _ A.1.str A.2.some⟩⟩ :
        @IsomorphicCopies (posRelGraphLanguage L) _ M (posRelGraphStructure L M))) := by
  refine ⟨fun A B hAB ↦ Subtype.ext (graphExpansionCopy_injective ?_),
    fun C ↦ let ⟨A, hA⟩ := exists_posRelGraphCopy_eq L M C; ⟨A, Subtype.ext hA⟩⟩
  have hP : posRelGraphCopy A.1 = posRelGraphCopy B.1 := congrArg Subtype.val hAB
  rcases A with ⟨⟨U, hUc, sA, hsA⟩, ⟨eA⟩⟩; rcases B with ⟨⟨U', hU'c, sB, hsB⟩, _⟩
  have hU : U = U' := congrArg (fun C : ComputableCopy _ ↦ C.carrier) hP
  subst hU; refine ComputableCopy.ext_carrier_diagram rfl ?_
  let a₀ : U := eA (Classical.choice ‹Nonempty M›)
  have hDP := congrArg ComputableCopy.diagram hP; ext c
  exact (@mem_atomicDiagramOn_iff_posRelStructure L.graphLanguage _ _ U
    ⟨Subtype.val, Subtype.val_injective⟩ (@graphExpansion L U sA) a₀.1 ⟨a₀, rfl⟩ c).trans
    ((and_congr_right fun _ ↦ (congrArg (fun D ↦ (posRelDiagBwdQuery (a₀.1, c)).2 ∈ D)
      hDP).to_iff).trans (@mem_atomicDiagramOn_iff_posRelStructure L.graphLanguage _ _ U
      ⟨Subtype.val, Subtype.val_injective⟩ (@graphExpansion L U sB) a₀.1 ⟨a₀, rfl⟩ c).symm)

/-- Canonical bijection between computable `L`-copies of a nonempty structure `M` and computable
`(posRelGraphLanguage L)`-copies of `posRelGraphStructure L M`, preserving underlying carriers. -/
noncomputable def isomorphicCopiesPosRelGraphEquiv (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Nonempty M] [L.Structure M] :
    IsomorphicCopies L M ≃
      @IsomorphicCopies (posRelGraphLanguage L) _ M (posRelGraphStructure L M) :=
  Equiv.ofBijective
    (fun A ↦ ⟨posRelGraphCopy A.1, ⟨@posRelGraphEquiv L M A.1.carrier _ _ A.1.str A.2.some⟩⟩)
    (by exact bijective_posRelGraphIsoCopiesMap L M)

@[simp]
theorem isomorphicCopiesPosRelGraphEquiv_apply_val (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] (A : IsomorphicCopies L M) :
    (isomorphicCopiesPosRelGraphEquiv L M A).1 = posRelGraphCopy A.1 := rfl

@[simp]
theorem posRelGraphCopy_isomorphicCopiesPosRelGraphEquiv_symm (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M]
    (C : @IsomorphicCopies (posRelGraphLanguage L) _ M (posRelGraphStructure L M)) :
    posRelGraphCopy ((isomorphicCopiesPosRelGraphEquiv L M).symm C).1 = C.1 :=
  congrArg Subtype.val ((isomorphicCopiesPosRelGraphEquiv L M).apply_symm_apply C)

theorem isComputablyPresentable_posRelGraphStructure_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] :
    @IsComputablyPresentable (posRelGraphLanguage L) _ M (posRelGraphStructure L M) ↔
      IsComputablyPresentable L M := by
  rw [@isComputablyPresentable_def (posRelGraphLanguage L) _ M (posRelGraphStructure L M),
    isComputablyPresentable_def]
  exact (isomorphicCopiesPosRelGraphEquiv L M).nonempty_congr.symm

theorem categoricitySpectrum_posRelGraphStructure (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Nonempty M] [L.Structure M] :
    @categoricitySpectrum (posRelGraphLanguage L) _ M (posRelGraphStructure L M) =
      categoricitySpectrum L M := by
  let _ := posRelGraphStructure L M
  rw [categoricitySpectrum_eq_iInter_isomorphismSpectrum,
    categoricitySpectrum_eq_iInter_isomorphismSpectrum,
    ← (Equiv.prodCongr (isomorphicCopiesPosRelGraphEquiv L M)
      (isomorphicCopiesPosRelGraphEquiv L M)).surjective.iInter_comp]
  exact Set.iInter_congr fun p ↦ isomorphismSpectrum_posRelGraphCopy p.1.1 p.2.1
    (Or.inl ⟨p.1.2.some (Classical.choice ‹Nonempty M›)⟩)

theorem isDeltaSuccCategorical_posRelGraphStructure_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] (k : ℕ) :
    @IsDeltaSuccCategorical (posRelGraphLanguage L) _ M (posRelGraphStructure L M) k ↔
      IsDeltaSuccCategorical L M k := by
  let _ := posRelGraphStructure L M
  rw [isDeltaSuccCategorical_iff_mem_categoricitySpectrum,
    isDeltaSuccCategorical_iff_mem_categoricitySpectrum,
    isComputablyPresentable_posRelGraphStructure_iff, categoricitySpectrum_posRelGraphStructure]

theorem isComputablyCategorical_posRelGraphStructure_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] :
    @IsComputablyCategorical (posRelGraphLanguage L) _ M (posRelGraphStructure L M) ↔
      IsComputablyCategorical L M :=
  isDeltaSuccCategorical_posRelGraphStructure_iff L M 0

theorem isDegreeOfCategoricity_posRelGraphStructure_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] (d : TuringDegree) :
    @IsDegreeOfCategoricity (posRelGraphLanguage L) _ M (posRelGraphStructure L M) d ↔
      IsDegreeOfCategoricity L M d := by
  let _ := posRelGraphStructure L M
  rw [isDegreeOfCategoricity_iff_eq_Ici, isDegreeOfCategoricity_iff_eq_Ici,
    isComputablyPresentable_posRelGraphStructure_iff, categoricitySpectrum_posRelGraphStructure]

theorem isStrongDegreeOfCategoricity_posRelGraphStructure_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] (d : TuringDegree) :
    @IsStrongDegreeOfCategoricity (posRelGraphLanguage L) _ M (posRelGraphStructure L M) d ↔
      IsStrongDegreeOfCategoricity L M d := by
  let _ := posRelGraphStructure L M
  rw [isStrongDegreeOfCategoricity_iff_exists_isomorphismSpectrum,
    isStrongDegreeOfCategoricity_iff_exists_isomorphismSpectrum,
    isComputablyPresentable_posRelGraphStructure_iff, categoricitySpectrum_posRelGraphStructure]
  let eqv := isomorphicCopiesPosRelGraphEquiv L M
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun ⟨A, B, hAB⟩ ↦
    ⟨eqv A, eqv B, (isomorphismSpectrum_posRelGraphCopy A.1 B.1
      (Or.inl ⟨A.2.some (Classical.choice ‹Nonempty M›)⟩)).trans hAB⟩⟩
  rintro ⟨C, D, hCD⟩; refine ⟨eqv.symm C, eqv.symm D, ?_⟩
  rw [← isomorphismSpectrum_posRelGraphCopy _ _
      (Or.inl ⟨(eqv.symm C).2.some (Classical.choice ‹Nonempty M›)⟩),
    posRelGraphCopy_isomorphicCopiesPosRelGraphEquiv_symm,
    posRelGraphCopy_isomorphicCopiesPosRelGraphEquiv_symm, hCD]

theorem hasFiniteSpectralDimension_posRelGraphStructure_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] (k : ℕ) :
    @HasFiniteSpectralDimension (posRelGraphLanguage L) _ M (posRelGraphStructure L M) k ↔
      HasFiniteSpectralDimension L M k := by
  let _ := posRelGraphStructure L M
  rw [hasFiniteSpectralDimension_def, hasFiniteSpectralDimension_def,
    categoricitySpectrum_posRelGraphStructure]
  let eqv := Equiv.prodCongr (isomorphicCopiesPosRelGraphEquiv L M)
    (isomorphicCopiesPosRelGraphEquiv L M)
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨S, hneS, hcard, hEq⟩
    refine ⟨S.map eqv.symm.toEmbedding, hneS.map, by simpa using hcard, ?_⟩
    rw [hEq, set_biInter_map_equiv]; refine Set.iInter₂_congr fun p _ ↦ ?_
    have hIso := isomorphismSpectrum_posRelGraphCopy
      ((isomorphicCopiesPosRelGraphEquiv L M).symm p.1).1
      ((isomorphicCopiesPosRelGraphEquiv L M).symm p.2).1
      (Or.inl ⟨((isomorphicCopiesPosRelGraphEquiv L M).symm p.1).2.some
        (Classical.choice ‹Nonempty M›)⟩)
    rwa [posRelGraphCopy_isomorphicCopiesPosRelGraphEquiv_symm,
      posRelGraphCopy_isomorphicCopiesPosRelGraphEquiv_symm] at hIso
  · rintro ⟨S, hneS, hcard, hEq⟩
    refine ⟨S.map eqv.toEmbedding, hneS.map, by simpa using hcard, ?_⟩
    rw [hEq, set_biInter_map_equiv]; exact Set.iInter₂_congr fun p _ ↦
      (isomorphismSpectrum_posRelGraphCopy p.1.1 p.2.1
        (Or.inl ⟨p.1.2.some (Classical.choice ‹Nonempty M›)⟩)).symm

theorem spectralDimension_posRelGraphStructure (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Nonempty M] [L.Structure M] :
    @spectralDimension (posRelGraphLanguage L) _ M (posRelGraphStructure L M) =
      spectralDimension L M := by
  simp only [spectralDimension_def, hasFiniteSpectralDimension_posRelGraphStructure_iff]

theorem isUniformlyComputablyCategoricalWithin_posRelGraphCopy_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Primcodable M] [Nonempty M] [L.Structure M]
    (d : TuringDegree) (C : ℕ → ComputableCopy L) :
    @IsUniformlyComputablyCategoricalWithin (posRelGraphLanguage L) _ M _
        (posRelGraphStructure L M) d (fun i ↦ posRelGraphCopy (C i)) ↔
      IsUniformlyComputablyCategoricalWithin L M d C := by
  let _ := posRelGraphStructure L M
  rw [isUniformlyComputablyCategoricalWithin_def, isUniformlyComputablyCategoricalWithin_def]
  exact and_congr (isComputableStructure_posRelGraphStructure_iff (L := L) M) <|
    exists_congr fun O ↦ and_congr_right fun _ ↦ exists_congr fun h ↦
      and_congr_right fun _ ↦ forall_congr' fun i ↦
        ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(@posRelGraphEquiv L M (C i).carrier _ _ (C i).str).symm ψ, hψ⟩,
         fun ⟨ψ, hψ⟩ ↦ ⟨@posRelGraphEquiv L M (C i).carrier _ _ (C i).str ψ, hψ⟩⟩

/-- Uniform sequence pullback along `posRelGraphCopy`: given any uniformly computable sequence
`D : ℕ → ComputableCopy (posRelGraphLanguage L)` of copies of `posRelGraphStructure L M` over a
nonempty structure `M`, there exists a uniformly computable sequence `C : ℕ → ComputableCopy L` of
copies of `M` such that `posRelGraphCopy (C i) = D i` (and `(C i).carrier = (D i).carrier`) for
every `i : ℕ`. -/
theorem exists_uniform_posRelGraphCopy_pullback (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Nonempty M] [L.Structure M]
    (D : ℕ → ComputableCopy (posRelGraphLanguage L))
    (hIso : ∀ i : ℕ, Nonempty (@Language.Equiv (posRelGraphLanguage L) M (D i).carrier
      (posRelGraphStructure L M) (D i).str))
    (hUnif : @IsUniformlyComputableFamilyOn (posRelGraphLanguage L) _ Set.univ
      (fun i ↦ (D i).carrier) (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)
      (fun i ↦ (D i).str)) :
    ∃ C : ℕ → ComputableCopy L,
      (∀ i : ℕ, Nonempty (M ≃[L] (C i).carrier)) ∧
      (∀ i : ℕ, posRelGraphCopy (C i) = D i) ∧
      IsUniformlyComputableFamilyOn L Set.univ (fun i ↦ (C i).carrier)
        (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  have hExP : ∀ i : ℕ, ∃ G₀ : @IsomorphicCopies L.graphLanguage _ M (graphExpansion L M),
      posRelCopy G₀.1 = D i := fun i ↦
    @exists_posRelCopy_eq L.graphLanguage _ _ M _ (graphExpansion L M) ⟨D i, hIso i⟩
  let G : ℕ → ComputableCopy L.graphLanguage := fun i ↦ (hExP i).choose.1
  have hGD : ∀ i : ℕ, posRelCopy (G i) = D i := fun i ↦ (hExP i).choose_spec
  have hGCarr : ∀ i : ℕ, (G i).carrier = (D i).carrier := fun i ↦
    congrArg ComputableCopy.carrier (hGD i)
  have hCarEx : ∀ i : ℕ, ∃ x : ℕ, x ∈ (D i).carrier := fun i ↦ by
    obtain ⟨m₀⟩ := ‹Nonempty M›
    exact ⟨((hIso i).some m₀).1, ((hIso i).some m₀).2⟩
  have hCarPred : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (D p.1).carrier :=
    hUnif.2.1.of_eq fun p ↦ by simp [Set.mem_univ]
  let a₀ : ℕ → ℕ := fun i ↦ Nat.find (hCarEx i)
  have ha₀_comp : Computable a₀ := Computable.find hCarPred hCarEx
  have ha₀_mem : ∀ i : ℕ, a₀ i ∈ (D i).carrier := fun i ↦ Nat.find_spec (hCarEx i)
  have hG_diag : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (G p.1).diagram := by
    have hqP := computable_posRelDiagBwdQuery.comp
      ((ha₀_comp.comp Computable.fst).pair Computable.snd)
    have hD_diag : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (D p.1).diagram :=
      hUnif.2.2.of_eq fun p ↦ by simp [Set.mem_univ, ComputableCopy.diagram_def]
    refine computablePred_of_boolQuery (Computable.fst.comp hqP)
      (Computable.fst.pair (Computable.snd.comp hqP)) hD_diag fun ⟨i, c⟩ ↦ ?_
    let _ := (G i).str
    have ha₀_G : a₀ i ∈ (G i).carrier := hGCarr i ▸ ha₀_mem i
    have hmem := @mem_atomicDiagramOn_iff_posRelStructure L.graphLanguage _ _ (G i).carrier
      ⟨Subtype.val, Subtype.val_injective⟩ (G i).str (a₀ i) ⟨⟨a₀ i, ha₀_G⟩, rfl⟩ c
    have hDP : @atomicDiagramOn (posRelGraphLanguage L) _ (G i).carrier
        ⟨Subtype.val, Subtype.val_injective⟩ (@posRelStructure L.graphLanguage (G i).carrier
          (G i).str) = (D i).diagram := by
      have hc := congrArg ComputableCopy.diagram (hGD i)
      change (posRelCopy (G i)).diagram = (D i).diagram at hc
      rw [ComputableCopy.diagram_def] at hc
      exact hc
    rw [hDP] at hmem
    exact hmem
  have hUnifG : @IsUniformlyComputableFamilyOn L.graphLanguage _ Set.univ
      (fun i ↦ (G i).carrier) (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)
      (fun i ↦ (G i).str) := by
    refine ⟨PaperLib.ComputablePred.univ, ?_, ?_⟩
    · refine hCarPred.of_eq fun p ↦ ?_
      simp only [Set.mem_univ, Set.mem_range, Function.Embedding.coeFn_mk, Subtype.exists,
        true_and]
      rw [hGCarr p.1]; exact ⟨fun hx ↦ ⟨p.2, hx, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
    · refine hG_diag.of_eq fun p ↦ ?_; simp [Set.mem_univ, ComputableCopy.diagram_def]
  have hFunc : ∀ i : ℕ, @IsFunctionalGraphStructure L (G i).carrier (G i).str := fun i ↦
    @IsFunctionalGraphStructure.of_equiv L M (G i).carrier (graphExpansion L M) (G i).str
      (isFunctionalGraphStructure_graphExpansion L M) (hExP i).choose.2.some
  let C : ℕ → ComputableCopy L := fun i ↦ ungraphCopy L (G i) (hFunc i)
  refine ⟨C, fun i ↦ ?_, fun i ↦ ?_, isUniformlyComputableFamilyOn_ungraphCopy L G hFunc hUnifG⟩
  · have hGraphEq : @graphExpansion L (C i).carrier (C i).str = (G i).str :=
      graphExpansion_ungraphCopy_str L (G i) (hFunc i)
    exact ⟨(@graphExpansionEquiv L M (C i).carrier _ (C i).str).symm
      (hGraphEq.symm ▸ (hExP i).choose.2.some)⟩
  · dsimp only [posRelGraphCopy, C]; rw [graphExpansionCopy_ungraphCopy, hGD i]

/-- Forward uniform sequence pushforward along `posRelGraphCopy`: given any uniformly computable
sequence `C : ℕ → ComputableCopy L`, the lifted copies `fun i ↦ posRelGraphCopy (C i)` form a
uniformly computable sequence over `posRelGraphLanguage L`. -/
theorem isUniformlyComputableFamilyOn_posRelGraphCopy (L : Language.{0, 0}) [ComputableLanguage L]
    (C : ℕ → ComputableCopy L)
    (hUnif : IsUniformlyComputableFamilyOn L Set.univ (fun i ↦ (C i).carrier)
      (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)) :
    @IsUniformlyComputableFamilyOn (posRelGraphLanguage L) _ Set.univ
      (fun i ↦ (posRelGraphCopy (C i)).carrier)
      (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)
      (fun i ↦ (posRelGraphCopy (C i)).str) := by
  have hC_diag : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (C p.1).diagram :=
    hUnif.2.2.of_eq fun p ↦ by simp [Set.mem_univ, ComputableCopy.diagram_def]
  have hG : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (graphExpansionCopy (C p.1)).diagram :=
    @computablePred_diagram_graphExpansionCopy ℕ _ (fun _ ↦ L) _ C hC_diag
  have hqP := computable_posRelDiagFwdQueries.comp (Computable.snd (α := ℕ) (β := ℕ))
  have hP : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (posRelGraphCopy (C p.1)).diagram :=
    computablePred_of_boolQuery₂ (Computable.fst.comp hqP)
      (Computable.fst.pair (Computable.fst.comp (Computable.snd.comp hqP)))
      (Computable.fst.pair (Computable.snd.comp (Computable.snd.comp hqP))) hG fun ⟨i, c⟩ ↦
      @mem_atomicDiagramOn_posRelStructure_iff L.graphLanguage _ (C i).carrier
        ⟨Subtype.val, Subtype.val_injective⟩ (@graphExpansion L (C i).carrier (C i).str) c
  refine ⟨PaperLib.ComputablePred.univ, hUnif.2.1, ?_⟩
  refine hP.of_eq fun p ↦ ?_; simp [Set.mem_univ, ComputableCopy.diagram_def]

theorem isUniformlyComputablyCategoricalIn_posRelStructure_iff (L : Language.{0, 0})
    [ComputableLanguage L] [L.IsRelational] (M : Type*) [Nonempty M] [L.Structure M]
    (d : TuringDegree) :
    @IsUniformlyComputablyCategoricalIn (posRelLanguage L) _ M (posRelStructure L M) d ↔
      IsUniformlyComputablyCategoricalIn L M d := by
  obtain ⟨fwdP, hfwdP_comp, hfwdP⟩ :=
    exists_code_of_boolQuery₂ posRelDiagFwdQueries computable_posRelDiagFwdQueries
  obtain ⟨bwdP, hbwdP_comp, hbwdP⟩ := exists_bwdPosRelCode
  constructor
  · rintro ⟨⟨C₀⟩, hforP⟩
    obtain ⟨A₀, _⟩ := exists_posRelCopy_eq L M C₀
    refine ⟨⟨A₀⟩, fun A ↦ ?_⟩
    let AP : @IsomorphicCopies (posRelLanguage L) _ M (posRelStructure L M) :=
      ⟨posRelCopy A.1, ⟨@posRelEquiv L _ M A.1.carrier _ _ A.1.str A.2.some⟩⟩
    obtain ⟨O, hO, g, hg, hspec⟩ := hforP AP
    refine ⟨O, hO, fun p ↦ g (fwdP p.1, p.2),
      recursiveIn_comp_computable hg ((hfwdP_comp.comp Computable.fst).pair Computable.snd),
      fun e B hIso he ↦ ?_⟩
    have heP := hfwdP B.diagram (posRelCopy B).diagram
      (fun c ↦ @mem_atomicDiagramOn_posRelStructure_iff L _ B.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ B.str c) e he
    obtain ⟨ψ', hψ'⟩ := hspec (fwdP e) (posRelCopy B)
      ⟨@posRelEquiv L _ M B.carrier _ _ B.str hIso.some⟩ heP
    have hneA : Nonempty A.1.carrier := ⟨A.2.some (Classical.choice ‹Nonempty M›)⟩
    exact ⟨(@posRelEquiv L _ A.1.carrier B.carrier hneA A.1.str B.str).symm ψ', hψ'⟩
  · rintro ⟨⟨A₀⟩, hforL⟩
    refine ⟨⟨⟨posRelCopy A₀.1, ⟨@posRelEquiv L _ M A₀.1.carrier _ _ A₀.1.str A₀.2.some⟩⟩⟩,
      fun C ↦ ?_⟩
    rcases C with ⟨C₁, hC₁⟩
    obtain ⟨A, rfl⟩ := exists_posRelCopy_eq L M ⟨C₁, hC₁⟩
    obtain ⟨O, hO, g, hg, hspec⟩ := hforL A
    refine ⟨O, hO, fun p ↦ g (bwdP p.1, p.2),
      recursiveIn_comp_computable hg ((hbwdP_comp.comp Computable.fst).pair Computable.snd),
      fun e D hIsoP he ↦ ?_⟩
    obtain ⟨⟨B₀, hIsoB⟩, rfl⟩ := exists_posRelCopy_eq L M ⟨D, hIsoP⟩
    have hneA : Nonempty A.1.carrier := ⟨A.2.some (Classical.choice ‹Nonempty M›)⟩
    have hneB : Nonempty B₀.carrier := ⟨hIsoB.some (Classical.choice ‹Nonempty M›)⟩
    have heL := @hbwdP L _ _ B₀.carrier ⟨Subtype.val, Subtype.val_injective⟩ B₀.str hneB e he
    obtain ⟨ψ, hψ⟩ := hspec (bwdP e) B₀ hIsoB heL
    exact ⟨@posRelEquiv L _ A.1.carrier B₀.carrier hneA A.1.str B₀.str ψ, hψ⟩

theorem isUniformlyComputablyCategoricalIn_posRelGraphStructure_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] (d : TuringDegree) :
    @IsUniformlyComputablyCategoricalIn (posRelGraphLanguage L) _ M
        (posRelGraphStructure L M) d ↔ IsUniformlyComputablyCategoricalIn L M d :=
  (@isUniformlyComputablyCategoricalIn_posRelStructure_iff L.graphLanguage _ _ M _
    (graphExpansion L M) d).trans (isUniformlyComputablyCategoricalIn_graphExpansion_iff L M d)

theorem uniformCategoricitySpectrum_posRelGraphStructure (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] :
    @uniformCategoricitySpectrum (posRelGraphLanguage L) _ M (posRelGraphStructure L M) =
      uniformCategoricitySpectrum L M := by
  ext d; exact isUniformlyComputablyCategoricalIn_posRelGraphStructure_iff L M d

theorem isDegreeOfUniformCategoricity_posRelGraphStructure_iff (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M] (d : TuringDegree) :
    @IsDegreeOfUniformCategoricity (posRelGraphLanguage L) _ M (posRelGraphStructure L M) d ↔
      IsDegreeOfUniformCategoricity L M d := by
  let _ := posRelGraphStructure L M
  rw [isDegreeOfUniformCategoricity_iff_eq_Ici, isDegreeOfUniformCategoricity_iff_eq_Ici,
    uniformCategoricitySpectrum_posRelGraphStructure]

end PosRelGraph

/-! ### 2. Uniform Family Lift over `ComputableLanguageFamily` -/

section LanguageFamilyLift

instance instIsEmptyIndexedSumRelationsZero {ι : Type} (L_fam : ι → Language.{0, 0})
    [h : ∀ i, IsEmpty ((L_fam i).Relations 0)] :
    IsEmpty ((indexedSumLanguage L_fam).Relations 0) :=
  ⟨fun ⟨i, r⟩ ↦ (h i).false r⟩

/-- Transparent `ComputableLanguage (L_fam i)` induced by `ComputableLanguageFamily L_fam`,
exposing `encodeFunc` and `encodeRel` directly for cross-module uniform family constructions. -/
@[instance_reducible]
def ComputableLanguageFamily.toComputableLanguage {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [hFam : ComputableLanguageFamily L_fam] (i : ι) :
    ComputableLanguage (L_fam i) where
  encodeFunc := hFam.encodeFunc i
  encodeFunc_injective := @hFam.encodeFunc_injective i
  encodeRel := hFam.encodeRel i
  encodeRel_injective := @hFam.encodeRel_injective i
  computablePred_funcRange := by
    exact computablePred_comp_pred _ hFam.computablePred_funcRange
      ((Computable.const i).pair Computable.id)
  computablePred_relRange := by
    exact computablePred_comp_pred _ hFam.computablePred_relRange
      ((Computable.const i).pair Computable.id)

@[simp]
theorem ComputableLanguageFamily.toComputableLanguage_encodeFunc {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] (i : ι) {n : ℕ}
    (f : (L_fam i).Functions n) :
    @ComputableLanguage.encodeFunc (L_fam i)
      (ComputableLanguageFamily.toComputableLanguage L_fam i) n f =
      ComputableLanguageFamily.encodeFunc i f := rfl

@[simp]
theorem ComputableLanguageFamily.toComputableLanguage_encodeRel {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] (i : ι) {n : ℕ}
    (r : (L_fam i).Relations n) :
    @ComputableLanguage.encodeRel (L_fam i)
      (ComputableLanguageFamily.toComputableLanguage L_fam i) n r =
      ComputableLanguageFamily.encodeRel i r := rfl

attribute [local instance] ComputableLanguageFamily.toComputableLanguage

instance instComputableLanguageFamilyGraph {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [hFam : ComputableLanguageFamily L_fam] :
    ComputableLanguageFamily (fun i ↦ (L_fam i).graphLanguage) where
  encodeFunc _ {_} f := PEmpty.elim f
  encodeFunc_injective _ {_} f := PEmpty.elim f
  encodeRel _ {_} r := graphRelEnc r
  encodeRel_injective _ {_} := graphRelEnc_injective
  computablePred_funcRange := by
    exact (PaperLib.ComputablePred.empty (α := ι × ℕ × ℕ)).of_eq fun _ ↦
      ⟨False.elim, fun ⟨f, _⟩ ↦ PEmpty.elim f⟩
  computablePred_relRange := by
    have hn : Computable fun p : ι × ℕ × ℕ ↦ p.2.1 := Computable.fst.comp Computable.snd
    have hc : Computable fun p : ι × ℕ × ℕ ↦ p.2.2 := Computable.snd.comp Computable.snd
    have hcDiv := Primrec.nat_div.to_comp.comp hc (Computable.const 2)
    have hnSub := Primrec.nat_sub.to_comp.comp hn (Computable.const 1)
    have heven := computablePred_and
      ((Primrec.nat_mod.to_comp.comp hc (Computable.const 2)).computablePred_eq
        (Computable.const 0))
      (computablePred_comp_pred _ hFam.computablePred_relRange
        (Computable.fst.pair (hn.pair hcDiv)))
    have hodd := computablePred_and
      ((Primrec.nat_mod.to_comp.comp hc (Computable.const 2)).computablePred_eq
        (Computable.const 1))
      (computablePred_and
        (computablePred_comp_pred (fun k : ℕ ↦ 1 ≤ k)
          (Primrec.nat_le.comp (Primrec.const 1) Primrec.id).computablePred hn)
        (computablePred_comp_pred _ hFam.computablePred_funcRange
          (Computable.fst.pair (hnSub.pair hcDiv))))
    refine (computablePred_or heven hodd).of_eq fun ⟨i, n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro (⟨hmod, R, hR⟩ | ⟨hmod, hn1, f, hf⟩)
      · dsimp only at hmod hR ⊢
        exact ⟨.base R, by
          simp only [graphRelEnc_base,
            ComputableLanguageFamily.toComputableLanguage_encodeRel]; omega⟩
      · dsimp only at hmod hn1 hf ⊢; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
        exact ⟨.graph f, by
          simp only [graphRelEnc_graph,
            ComputableLanguageFamily.toComputableLanguage_encodeFunc]; omega⟩
    · rintro ⟨r, hr⟩; dsimp only at hr ⊢; cases r with
      | base R =>
        simp only [graphRelEnc_base,
          ComputableLanguageFamily.toComputableLanguage_encodeRel] at hr
        exact Or.inl ⟨by omega, R, by omega⟩
      | graph f =>
        simp only [graphRelEnc_graph,
          ComputableLanguageFamily.toComputableLanguage_encodeFunc] at hr
        exact Or.inr ⟨by omega, by omega, f, by omega⟩

instance instComputableLanguageFamilyPosRel {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [hFam : ComputableLanguageFamily L_fam] :
    ComputableLanguageFamily (fun i ↦ posRelLanguage (L_fam i)) where
  encodeFunc _ {_} f := Empty.elim f
  encodeFunc_injective _ {_} f := Empty.elim f
  encodeRel _ {n} r := posRelEnc n r
  encodeRel_injective _ {n} := posRelEnc_injective n
  computablePred_funcRange := by
    exact (PaperLib.ComputablePred.empty (α := ι × ℕ × ℕ)).of_eq fun _ ↦
      ⟨False.elim, fun ⟨f, _⟩ ↦ Empty.elim f⟩
  computablePred_relRange := by
    have hn : Computable fun p : ι × ℕ × ℕ ↦ p.2.1 := Computable.fst.comp Computable.snd
    have hc : Computable fun p : ι × ℕ × ℕ ↦ p.2.2 := Computable.snd.comp Computable.snd
    have hcDiv := Primrec.nat_div.to_comp.comp hc (Computable.const 2)
    have h0 := computablePred_comp_pred _ hFam.computablePred_relRange
      (Computable.fst.pair ((Computable.const 0).pair hcDiv))
    have h1 := computablePred_comp_pred _ hFam.computablePred_relRange
      (Computable.fst.pair ((Computable.const 1).pair hcDiv))
    have hm0 := (Primrec.nat_mod.to_comp.comp hc (Computable.const 2)).computablePred_eq
      (Computable.const 0)
    have hm1 := (Primrec.nat_mod.to_comp.comp hc (Computable.const 2)).computablePred_eq
      (Computable.const 1)
    have hCase1 := computablePred_and (hn.computablePred_eq (Computable.const 1))
      (computablePred_or (computablePred_and hm0 h0) (computablePred_and hm1 h1))
    have hCase2 := computablePred_and
      (computablePred_comp_pred (fun k : ℕ ↦ 2 ≤ k)
        (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).computablePred hn)
      hFam.computablePred_relRange
    refine (computablePred_or hCase1 hCase2).of_eq fun ⟨i, n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro (⟨hn1, ⟨hm, r, hr⟩ | ⟨hm, r, hr⟩⟩ | ⟨hn2, r, hr⟩)
      · dsimp only at hn1 hm hr ⊢; subst hn1; refine ⟨Sum.inl r, ?_⟩
        simp only [posRelEnc_one_inl, ComputableLanguageFamily.toComputableLanguage_encodeRel]
        omega
      · dsimp only at hn1 hm hr ⊢; subst hn1; refine ⟨Sum.inr r, ?_⟩
        simp only [posRelEnc_one_inr, ComputableLanguageFamily.toComputableLanguage_encodeRel]
        omega
      · dsimp only at hn2 hr ⊢; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2; exact ⟨r, hr⟩
    · dsimp only; rintro ⟨r, hr⟩; rcases n with _ | _ | k
      · exact Empty.elim r
      · left; refine ⟨rfl, ?_⟩; rcases r with r | r
        · rw [posRelEnc_one_inl, ComputableLanguageFamily.toComputableLanguage_encodeRel] at hr
          exact Or.inl ⟨by omega, r, by omega⟩
        · rw [posRelEnc_one_inr, ComputableLanguageFamily.toComputableLanguage_encodeRel] at hr
          exact Or.inr ⟨by omega, r, by omega⟩
      · right; exact ⟨by omega, r, hr⟩

/-- `ComputableLanguageFamily` instance for `i ↦ posRelGraphLanguage (L_fam i)`. -/
abbrev instComputableLanguageFamilyPosRelGraph {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] :
    ComputableLanguageFamily (fun i ↦ posRelGraphLanguage (L_fam i)) := inferInstance

/-- Single positive-arity relational language formed as the indexed disjoint sum of
`posRelGraphLanguage (L_fam i)` across `i : ι`. -/
def indexedSumPosRelLanguage {ι : Type} (L_fam : ι → Language.{0, 0}) : Language.{0, 0} where
  Functions _ := Empty
  Relations n := Σ i : ι, (posRelGraphLanguage (L_fam i)).Relations n

instance instIsRelationalIndexedSumPosRelLanguage {ι : Type} (L_fam : ι → Language.{0, 0}) :
    (indexedSumPosRelLanguage L_fam).IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instIsEmptyIndexedSumPosRelRelationsZero {ι : Type} (L_fam : ι → Language.{0, 0}) :
    IsEmpty ((indexedSumPosRelLanguage L_fam).Relations 0) := ⟨fun ⟨_, r⟩ ↦ Empty.elim r⟩

instance instComputableLanguageIndexedSumPosRelLanguage {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] :
    ComputableLanguage (indexedSumPosRelLanguage L_fam) where
  encodeFunc {_} f := Empty.elim f
  encodeFunc_injective {_} f := Empty.elim f
  encodeRel {_} s :=
    Nat.pair (encode s.1) ((instComputableLanguageFamilyPosRelGraph L_fam).encodeRel s.1 s.2)
  encodeRel_injective {_} := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h; simp only [Nat.pair_eq_pair] at h
    obtain rfl : i₁ = i₂ := encode_injective h.1
    exact congrArg (Sigma.mk i₁)
      ((instComputableLanguageFamilyPosRelGraph L_fam).encodeRel_injective i₁ h.2)
  computablePred_funcRange := by
    exact (PaperLib.ComputablePred.empty (α := ℕ × ℕ)).of_eq fun _ ↦
      ⟨False.elim, fun ⟨f, _⟩ ↦ Empty.elim f⟩
  computablePred_relRange := by
    classical
    let hFam' := instComputableLanguageFamilyPosRelGraph L_fam
    have hbody : ComputablePred fun q : (ℕ × ℕ) × ι ↦ encode q.2 = q.1.2.unpair.1 ∧
        ∃ s : (posRelGraphLanguage (L_fam q.2)).Relations q.1.1,
          hFam'.encodeRel q.2 s = q.1.2.unpair.2 :=
      computablePred_and
        ((Computable.encode.comp Computable.snd).computablePred_eq
          (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))))
        (computablePred_comp_pred _ hFam'.computablePred_relRange
          (Computable.snd.pair ((Computable.fst.comp Computable.fst).pair
            (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))))))
    let g : ℕ × ℕ → Bool := fun p ↦ Option.casesOn (decode (α := ι) p.2.unpair.1) false fun i ↦
      decide (encode i = p.2.unpair.1 ∧
        ∃ s : (posRelGraphLanguage (L_fam i)).Relations p.1, hFam'.encodeRel i s = p.2.unpair.2)
    have hg : Computable g := Computable.option_casesOn
      (Computable.decode.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (Computable.const false) (hbody.decide.comp (Computable.fst.pair Computable.snd)).to₂
    refine (hg.computablePred_eq (Computable.const true)).of_eq fun p ↦ ?_
    dsimp only [g]; cases hd : decode (α := ι) p.2.unpair.1 with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists]; rintro ⟨i, s⟩ hs
      have h1 : encode i = p.2.unpair.1 := by simp [← hs]
      rw [← h1, encodek] at hd; cases hd
    | some i =>
      simp only [decide_eq_true_eq]
      refine ⟨fun ⟨hi, s, hs⟩ ↦ ⟨⟨i, s⟩, by dsimp; rw [hi, hs, Nat.pair_unpair]⟩, ?_⟩
      rintro ⟨⟨j, s⟩, hj⟩
      have h1 : encode j = p.2.unpair.1 := by simp [← hj]
      have h2 : hFam'.encodeRel j s = p.2.unpair.2 := by simp [← hj]
      rw [← h1, encodek] at hd; obtain rfl : j = i := Option.some.inj hd; exact ⟨h1, s, h2⟩

@[simp]
theorem encodeRel_indexedSumPosRelLanguage {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] {n : ℕ}
    (i : ι) (r : (posRelGraphLanguage (L_fam i)).Relations n) :
    ComputableLanguage.encodeRel (L := indexedSumPosRelLanguage L_fam)
      (⟨i, r⟩ : (indexedSumPosRelLanguage L_fam).Relations n) =
      Nat.pair (encode i) (ComputableLanguage.encodeRel r) := rfl

/-- Structure in `indexedSumPosRelLanguage L_fam` obtained from an `(L_fam i)`-structure `M` by
interpreting fiber `i` via `posRelGraphStructure (L_fam i) M` and all fibers `j ≠ i` as `False`.
-/
@[instance_reducible]
def indexedSumPosRelStructure {ι : Type} (L_fam : ι → Language.{0, 0}) (i : ι)
    (M : Type*) [(L_fam i).Structure M] : (indexedSumPosRelLanguage L_fam).Structure M where
  funMap f := Empty.elim f
  RelMap {n} s xs := ∃ h : s.1 = i,
    @Structure.RelMap (posRelGraphLanguage (L_fam i)) M
      (posRelGraphStructure (L_fam i) M) n (h ▸ s.2) xs

@[simp]
theorem indexedSumPosRelStructure_relMap_same {ι : Type} (L_fam : ι → Language.{0, 0})
    (i : ι) (M : Type*) [(L_fam i).Structure M] {n : ℕ}
    (r : (posRelGraphLanguage (L_fam i)).Relations n) (xs : Fin n → M) :
    @Structure.RelMap (indexedSumPosRelLanguage L_fam) M
      (indexedSumPosRelStructure L_fam i M) n ⟨i, r⟩ xs ↔
      @Structure.RelMap (posRelGraphLanguage (L_fam i)) M
        (posRelGraphStructure (L_fam i) M) n r xs := ⟨fun ⟨rfl, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

@[simp]
theorem indexedSumPosRelStructure_relMap_ne {ι : Type} (L_fam : ι → Language.{0, 0})
    {i j : ι} (hij : j ≠ i) (M : Type*) [(L_fam i).Structure M] {n : ℕ}
    (r : (posRelGraphLanguage (L_fam j)).Relations n) (xs : Fin n → M) :
    @Structure.RelMap (indexedSumPosRelLanguage L_fam) M
      (indexedSumPosRelStructure L_fam i M) n ⟨j, r⟩ xs ↔ False :=
  ⟨fun ⟨h, _⟩ ↦ hij h, False.elim⟩

/-- Bijection between `(posRelGraphLanguage (L_fam i))`-isomorphisms and
`(indexedSumPosRelLanguage L_fam)`-isomorphisms of fiber-`i` structures. -/
def indexedSumPosRelFiberEquiv {ι : Type} (L_fam : ι → Language.{0, 0}) (i : ι)
    {M N : Type*} [(L_fam i).Structure M] [(L_fam i).Structure N] :
    (@Language.Equiv (posRelGraphLanguage (L_fam i)) M N
      (posRelGraphStructure (L_fam i) M) (posRelGraphStructure (L_fam i) N)) ≃
      (@Language.Equiv (indexedSumPosRelLanguage L_fam) M N
        (indexedSumPosRelStructure L_fam i M) (indexedSumPosRelStructure L_fam i N)) :=
  let _ := posRelGraphStructure (L_fam i) M; let _ := posRelGraphStructure (L_fam i) N
  let _ := indexedSumPosRelStructure L_fam i M; let _ := indexedSumPosRelStructure L_fam i N
  { toFun := fun e ↦
      { toEquiv := e.toEquiv, map_fun' := fun f ↦ Empty.elim f
        map_rel' := fun {_} s xs ↦ by
          rcases s with ⟨j, r⟩; by_cases hj : j = i
          · subst hj; rw [indexedSumPosRelStructure_relMap_same,
              indexedSumPosRelStructure_relMap_same]; exact e.map_rel r xs
          · simp [hj] }
    invFun := fun e ↦
      { toEquiv := e.toEquiv, map_fun' := fun f ↦ Empty.elim f
        map_rel' := fun {_} r xs ↦ by
          have h := e.map_rel (⟨i, r⟩ : (indexedSumPosRelLanguage L_fam).Relations _) xs
          rwa [indexedSumPosRelStructure_relMap_same,
            indexedSumPosRelStructure_relMap_same] at h }
    left_inv := fun e ↦ by cases e; rfl
    right_inv := fun e ↦ by cases e; rfl }

/-- Bijection between `(L_fam i)`-isomorphisms (for structures agreeing on `0`-ary relations) and
`(indexedSumPosRelLanguage L_fam)`-isomorphisms of their fiber-`i` lifts. -/
def indexedSumPosRelEquivOfAgree {ι : Type} (L_fam : ι → Language.{0, 0}) (i : ι)
    {M N : Type*} [(L_fam i).Structure M] [(L_fam i).Structure N]
    (hZero : ∀ r : (L_fam i).Relations 0,
      Structure.RelMap r (finZeroElim : Fin 0 → M) ↔
        Structure.RelMap r (finZeroElim : Fin 0 → N)) :
    (M ≃[L_fam i] N) ≃
      (@Language.Equiv (indexedSumPosRelLanguage L_fam) M N
        (indexedSumPosRelStructure L_fam i M) (indexedSumPosRelStructure L_fam i N)) :=
  (posRelGraphEquivOfAgree (L_fam i) hZero).trans (indexedSumPosRelFiberEquiv L_fam i)

/-- Over nonempty structures, `(L_fam i)`-isomorphisms correspond bijectively to
`(indexedSumPosRelLanguage L_fam)`-isomorphisms of their fiber-`i` lifts. -/
def indexedSumPosRelEquiv {ι : Type} (L_fam : ι → Language.{0, 0}) (i : ι)
    {M N : Type*} [Nonempty M] [(L_fam i).Structure M] [(L_fam i).Structure N] :
    (M ≃[L_fam i] N) ≃
      (@Language.Equiv (indexedSumPosRelLanguage L_fam) M N
        (indexedSumPosRelStructure L_fam i M) (indexedSumPosRelStructure L_fam i N)) :=
  (posRelGraphEquiv (L_fam i)).trans (indexedSumPosRelFiberEquiv L_fam i)

@[simp]
theorem indexedSumPosRelEquiv_toEquiv {ι : Type} (L_fam : ι → Language.{0, 0}) (i : ι)
    {M N : Type*} [Nonempty M] [(L_fam i).Structure M] [(L_fam i).Structure N]
    (e : M ≃[L_fam i] N) :
    @Language.Equiv.toEquiv (indexedSumPosRelLanguage L_fam) M N
      (indexedSumPosRelStructure L_fam i M) (indexedSumPosRelStructure L_fam i N)
      (indexedSumPosRelEquiv L_fam i e) = e.toEquiv := rfl

private def indexedSumDiagQueryAux (u1 : ℕ → ℕ × ℕ × List ℕ) (p : ℕ × ℕ) : Bool × ℕ :=
  bif decide (p.2.unpair.1 = 0) then (true, p.2)
  else bif decide (p.2.unpair.1 = 1) then
    bif decide ((u1 p.2).2.1.unpair.1 = p.1) then
      (true, relAtomCode (u1 p.2).1 (u1 p.2).2.1.unpair.2 (u1 p.2).2.2)
    else (false, 0)
  else (false, 0)

private lemma computable_indexedSumDiagQueryAux {u1 : ℕ → ℕ × ℕ × List ℕ} (hu1 : Computable u1) :
    Computable (indexedSumDiagQueryAux u1) := by
  have hfst : Computable (Prod.fst : ℕ × ℕ → ℕ) := Computable.fst
  have hsnd : Computable (Prod.snd : ℕ × ℕ → ℕ) := Computable.snd
  have htag := Computable.fst.comp (Computable.unpair.comp hsnd); have hu := hu1.comp hsnd
  have hn := Computable.fst.comp hu; have hr := Computable.fst.comp (Computable.snd.comp hu)
  have ha := Computable.snd.comp (Computable.snd.comp hu)
  have hrIdx := Computable.fst.comp (Computable.unpair.comp hr)
  have hrSub := Computable.snd.comp (Computable.unpair.comp hr)
  exact (Computable.cond (cDecEqNat htag (Computable.const 0)) ((Computable.const true).pair hsnd)
    (Computable.cond (cDecEqNat htag (Computable.const 1))
      (Computable.cond (cDecEqNat hrIdx hfst)
        ((Computable.const true).pair (cRelCode hn hrSub ha))
        (Computable.const (false, 0))) (Computable.const (false, 0)))).of_eq fun _ ↦ rfl

private def indexedSumDiagQuery : ℕ × ℕ → Bool × ℕ := indexedSumDiagQueryAux unpackRel1

private lemma computable_indexedSumDiagQuery : Computable indexedSumDiagQuery :=
  computable_indexedSumDiagQueryAux computable_unpackRel1

private lemma mem_atomicDiagramOn_indexedSumPosRelStructure_iff {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] (i : ι)
    {M : Type*} (ι_M : M ↪ ℕ) [(L_fam i).Structure M] (c : ℕ) :
    c ∈ @atomicDiagramOn (indexedSumPosRelLanguage L_fam) _ M ι_M
        (indexedSumPosRelStructure L_fam i M) ↔
      (indexedSumDiagQuery (encode i, c)).1 = true ∧
        (indexedSumDiagQuery (encode i, c)).2 ∈
          @atomicDiagramOn (posRelGraphLanguage (L_fam i)) _ M ι_M
            (posRelGraphStructure (L_fam i) M) := by
  let _ := indexedSumPosRelStructure L_fam i M; let _ := posRelGraphStructure (L_fam i) M
  by_cases ht0 : c.unpair.1 = 0
  · obtain ⟨a, b, rfl⟩ := exists_eqAtomCode_of_tag0 ht0
    simp [indexedSumDiagQuery, indexedSumDiagQueryAux, ht0]
  · by_cases ht1 : c.unpair.1 = 1
    · obtain ⟨n, rCode, args, rfl⟩ := exists_relAtomCode_of_tag1 ht1
      have ht1' : (relAtomCode n rCode args).unpair.1 = 1 := ht1
      by_cases hIdx : rCode.unpair.1 = encode i
      · have hq : indexedSumDiagQuery (encode i, relAtomCode n rCode args) =
            (true, relAtomCode n rCode.unpair.2 args) := by
          simp [indexedSumDiagQuery, indexedSumDiagQueryAux, ht1', hIdx]
        rw [hq]; simp only [true_and, relAtomCode_mem_atomicDiagramOn_iff]
        refine ⟨?_, fun ⟨r, xs, hr, hxs, hrel⟩ ↦ ⟨⟨i, r⟩, xs, by
          rw [encodeRel_indexedSumPosRelLanguage, ← hIdx, hr, Nat.pair_unpair], hxs, ⟨rfl, hrel⟩⟩⟩
        rintro ⟨⟨j, r⟩, xs, hr, hxs, ⟨rfl, hrel⟩⟩
        rw [encodeRel_indexedSumPosRelLanguage] at hr
        exact ⟨r, xs, by rw [← hr, Nat.unpair_pair], hxs, hrel⟩
      · have hq : indexedSumDiagQuery (encode i, relAtomCode n rCode args) = (false, 0) := by
          simp [indexedSumDiagQuery, indexedSumDiagQueryAux, ht1', hIdx]
        rw [hq]; simp only [Bool.false_eq_true, false_and, iff_false,
          relAtomCode_mem_atomicDiagramOn_iff]
        rintro ⟨⟨j, r⟩, _, hr, _, ⟨rfl, _⟩⟩; rw [encodeRel_indexedSumPosRelLanguage] at hr
        exact hIdx (by rw [← hr, Nat.unpair_pair])
    · simp [indexedSumDiagQuery, indexedSumDiagQueryAux, ht0, ht1,
        notMem_atomicDiagramOn_of_isRelational_tags ι_M ht0 ht1]

theorem isComputableOn_indexedSumPosRelStructure {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] (i : ι)
    {M : Type*} (ι_M : M ↪ ℕ) [(L_fam i).Structure M] (hM : IsComputableOn (L_fam i) ι_M) :
    @IsComputableOn (indexedSumPosRelLanguage L_fam) _ M ι_M
      (indexedSumPosRelStructure L_fam i M) := by
  have hP := isComputableOn_posRelGraphStructure ι_M hM
  rw [@isComputableOn_iff_computablePred_atomicDiagramOn (indexedSumPosRelLanguage L_fam) _
    M ι_M (indexedSumPosRelStructure L_fam i M)]
  have hq : Computable fun c : ℕ ↦ indexedSumDiagQuery (encode i, c) :=
    computable_indexedSumDiagQuery.comp ((Computable.const (encode i)).pair Computable.id)
  exact computablePred_of_boolQuery (Computable.fst.comp hq) (Computable.snd.comp hq) hP.2
    (mem_atomicDiagramOn_indexedSumPosRelStructure_iff L_fam i ι_M)

/-- Lifts a computable copy `A` of `L_fam i` to a computable copy of
`indexedSumPosRelLanguage L_fam` on the exact same carrier `A.carrier`. -/
def indexedSumPosRelCopy {ι : Type} [Primcodable ι] (L_fam : ι → Language.{0, 0})
    [ComputableLanguageFamily L_fam] (i : ι) (A : ComputableCopy (L_fam i)) :
    ComputableCopy (indexedSumPosRelLanguage L_fam) where
  carrier := A.carrier
  carrier_computable := A.carrier_computable
  str := @indexedSumPosRelStructure ι L_fam i A.carrier A.str
  isComputable := @isComputableOn_indexedSumPosRelStructure ι _ L_fam _ i A.carrier
    ⟨Subtype.val, Subtype.val_injective⟩ A.str A.isComputable

@[simp, grind =]
theorem indexedSumPosRelCopy_carrier {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] (i : ι)
    (A : ComputableCopy (L_fam i)) : (indexedSumPosRelCopy L_fam i A).carrier = A.carrier := rfl

theorem nonempty_equiv_indexedSumPosRelCopy_of_iso {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] (i : ι)
    (A B : ComputableCopy (L_fam i)) (hIso : Nonempty (A.carrier ≃[L_fam i] B.carrier)) :
    Nonempty ((indexedSumPosRelCopy L_fam i A).carrier ≃[indexedSumPosRelLanguage L_fam]
      (indexedSumPosRelCopy L_fam i B).carrier) :=
  let ⟨e⟩ := hIso
  ⟨@indexedSumPosRelEquivOfAgree ι L_fam i A.carrier B.carrier A.str B.str
    (@zeroAgree_of_equiv (L_fam i) A.carrier B.carrier A.str B.str e) e⟩

theorem isomorphismSpectrum_indexedSumPosRelCopy_of_iso {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam] (i : ι)
    (A B : ComputableCopy (L_fam i)) (hIso : Nonempty (A.carrier ≃[L_fam i] B.carrier)) :
    isomorphismSpectrum (indexedSumPosRelLanguage L_fam)
        (indexedSumPosRelCopy L_fam i A) (indexedSumPosRelCopy L_fam i B) =
      isomorphismSpectrum (L_fam i) A B := by
  let _ := A.str; let _ := B.str
  let _ := (indexedSumPosRelCopy L_fam i A).str; let _ := (indexedSumPosRelCopy L_fam i B).str
  obtain ⟨e₀⟩ := hIso
  let eqv := @indexedSumPosRelEquivOfAgree ι L_fam i A.carrier B.carrier A.str B.str
    (@zeroAgree_of_equiv (L_fam i) A.carrier B.carrier A.str B.str e₀)
  ext d; simp only [mem_isomorphismSpectrum_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let e' : A.carrier ≃[L_fam i] B.carrier := eqv.symm e
    exact ⟨e', (show A.isoDeg e' = (indexedSumPosRelCopy L_fam i A).isoDeg e by
      rw [ComputableCopy.isoDeg_def, ComputableCopy.isoDeg_def]; rfl).trans_le he⟩
  · let e' : (indexedSumPosRelCopy L_fam i A).carrier ≃[indexedSumPosRelLanguage L_fam]
        (indexedSumPosRelCopy L_fam i B).carrier := eqv e
    exact ⟨e', (show (indexedSumPosRelCopy L_fam i A).isoDeg e' = A.isoDeg e by
      rw [ComputableCopy.isoDeg_def, ComputableCopy.isoDeg_def]; rfl).trans_le he⟩

/-- If a family of copies `A i` across `L_fam i` has a uniformly computable atomic diagram in
`(i, c)`, then the lifted copies `indexedSumPosRelCopy L_fam i (A i)` form a uniformly computable
family in the single positive-arity relational language `indexedSumPosRelLanguage L_fam`. -/
theorem isUniformlyComputableFamily_indexedSumPosRelCopy {ι : Type} [Primcodable ι]
    (L_fam : ι → Language.{0, 0}) [ComputableLanguageFamily L_fam]
    (A : ∀ i : ι, ComputableCopy (L_fam i))
    (hDiag : ComputablePred fun p : ι × ℕ ↦ p.2 ∈ (A p.1).diagram) :
    @IsUniformlyComputableFamily (indexedSumPosRelLanguage L_fam) _ ι _
      (fun i ↦ (indexedSumPosRelCopy L_fam i (A i)).carrier)
      (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)
      (fun i ↦ (indexedSumPosRelCopy L_fam i (A i)).str) := by
  have hG := computablePred_diagram_graphExpansionCopy A hDiag
  have hqP := computable_posRelDiagFwdQueries.comp (Computable.snd (α := ι) (β := ℕ))
  have hP : ComputablePred fun p : ι × ℕ ↦ p.2 ∈ (posRelGraphCopy (A p.1)).diagram :=
    computablePred_of_boolQuery₂ (Computable.fst.comp hqP)
      (Computable.fst.pair (Computable.fst.comp (Computable.snd.comp hqP)))
      (Computable.fst.pair (Computable.snd.comp (Computable.snd.comp hqP))) hG fun ⟨i, c⟩ ↦
      @mem_atomicDiagramOn_posRelStructure_iff (L_fam i).graphLanguage _ (A i).carrier
        ⟨Subtype.val, Subtype.val_injective⟩ (@graphExpansion (L_fam i) (A i).carrier (A i).str) c
  have hqS := computable_indexedSumDiagQuery.comp
    ((Computable.encode.comp (Computable.fst (α := ι) (β := ℕ))).pair Computable.snd)
  have hS : ComputablePred fun p : ι × ℕ ↦
      p.2 ∈ (indexedSumPosRelCopy L_fam p.1 (A p.1)).diagram :=
    computablePred_of_boolQuery (Computable.fst.comp hqS)
      (Computable.fst.pair (Computable.snd.comp hqS)) hP fun ⟨i, c⟩ ↦
      @mem_atomicDiagramOn_indexedSumPosRelStructure_iff ι _ L_fam _ i (A i).carrier
        ⟨Subtype.val, Subtype.val_injective⟩ (A i).str c
  have hEqPair := (Computable.fst (α := ι) (β := ℕ)).pair
    (primrec₂_eqAtomCode.to_comp.comp Computable.snd Computable.snd)
  refine ⟨(computablePred_comp_pred _ hS hEqPair).of_eq fun ⟨i, x⟩ ↦ ?_, hS⟩
  let _ := (indexedSumPosRelCopy L_fam i (A i)).str
  rw [ComputableCopy.diagram_def, eqAtomCode_mem_atomicDiagramOn_iff]; simp

/-- `ComputableCopy.IsUniformlyComputableOn Set.univ` specialization of
`isUniformlyComputableFamily_indexedSumPosRelCopy` for `ℕ`-indexed families of languages. -/
theorem isUniformlyComputableOn_indexedSumPosRelCopy
    (L_fam : ℕ → Language.{0, 0}) [ComputableLanguageFamily L_fam]
    (A : ∀ i : ℕ, ComputableCopy (L_fam i))
    (hDiag : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (A p.1).diagram) :
    ComputableCopy.IsUniformlyComputableOn (Set.univ : Set ℕ)
      (fun x ↦ indexedSumPosRelCopy L_fam x.1 (A x.1)) :=
  ComputableCopy.IsUniformlyComputableOn.ofFamilyOn (fun i ↦ indexedSumPosRelCopy L_fam i (A i))
    ((@isUniformlyComputableFamily_iff_on_univ (indexedSumPosRelLanguage L_fam) _
      (fun i ↦ (indexedSumPosRelCopy L_fam i (A i)).carrier)
      (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)
      (fun i ↦ (indexedSumPosRelCopy L_fam i (A i)).str)).mp
      (isUniformlyComputableFamily_indexedSumPosRelCopy L_fam A hDiag))

end LanguageFamilyLift

end FirstOrder.Language
