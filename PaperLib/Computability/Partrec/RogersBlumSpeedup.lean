module

public import PaperLib.Computability.TuringDegree.Enumeration.AcceptableNumbering
public import PaperLib.Computability.Complexity.TimeHierarchy
public import PaperLib.Computability.Simple.Hypersimple
public import PaperLib.Computability.TuringDegree.CEDegree
import PaperLib.Computability.Halting.MyhillIsomorphism
import PaperLib.Computability.Simple.Permitting
import PaperLib.Computability.Complexity.BlumMeasure
import PaperLib.Computability.TuringDegree.Basic
import TauCeti.Computability.RE
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.Primrec.FiniteSet
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Encoding
import Mathlib.Computability.Reduce
import Mathlib.Computability.RE
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Data.List.Find
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Find
import Mathlib.Data.Part
import Mathlib.Data.Set.Finite.Basic

/-!
# Rogers's Isomorphism, Blum's Speedup, and Dekker's Hypersimple Theorem

This module proves four classical pillars of computability theory and abstract complexity
theory under standard Lean axioms:

1. **Padding Lemma and Rogers's Isomorphism Theorem**
   (`PaperLib.Computability.Partrec.rogersTheorem_acceptableNumberings_compIso`):
   every acceptable numbering admits an effective padding function avoiding any finite
   list of indices, whence any two acceptable numberings of the same arity are
   computably isomorphic via Myhill's back-and-forth construction.
2. **Blum Complexity Measures on Arbitrary Numberings**
   (`PaperLib.Computability.Partrec.IsBlumComplexityMeasure`):
   the abstract Blum axioms on a general unary numbering `φ : ℕ → ℕ →. ℕ`, transport
   along computable translations and permutations, equivalence with
   `Computability.IsBlumMeasure` on `Nat.Partrec.Code`, positive witness via
   `stepBlumMeasure`, and independent negative sharpness witnesses for each axiom.
3. **Blum Compression, Borodin Gap, and Blum Speedup**
   (`PaperLib.Computability.Partrec.blumCompression_borodinGap_speedup`):
   self-contained proof of Blum's Speedup Theorem via Kleene's Recursion Theorem and
   finite-patching diagonalization (both on `Code` and transported to arbitrary
   acceptable unary numberings), together with Borodin's Gap Theorem and Blum's
   Compression Theorem via McCreight–Meyer honesty.
4. **Dekker's Hypersimple Theorem**
   (`PaperLib.Computability.Partrec.dekker_hypersimple_inEveryNonzeroCEDegree`):
   every nonzero computably enumerable Turing degree contains a hypersimple set.
-/

public section

namespace PaperLib.Computability.Partrec

open _root_.Computability Denumerable Encodable
open Nat.Partrec (Code)

/-! ## General Computability Helpers -/

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred (fun a ↦ p (f a)) := by
  rcases hp with ⟨dec, hcomp⟩
  let _ : DecidablePred (fun a ↦ p (f a)) := fun a ↦ dec (f a)
  exact ⟨inferInstance, hcomp.comp hf⟩

private lemma partrec_ite_left {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Bool} {f : α →. σ} {g : α → σ}
    (hc : Computable c) (hf : Partrec f) (hg : Computable g) :
    Partrec (fun a ↦ if c a then f a else Part.some (g a)) := by
  have hflag : Computable (fun a : α ↦ cond (c a) (1 : ℕ) 0) :=
    Computable.cond hc (Computable.const 1) (Computable.const 0)
  have hrec := Partrec.nat_casesOn_right hflag hg (hf.comp Computable.fst).to₂
  refine hrec.of_eq fun a ↦ ?_
  cases hca : c a <;> simp

private lemma partrec_ite_right {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Bool} {f : α → σ} {g : α →. σ}
    (hc : Computable c) (hf : Computable f) (hg : Partrec g) :
    Partrec (fun a ↦ if c a then Part.some (f a) else g a) := by
  have hflag : Computable (fun a : α ↦ cond (c a) (0 : ℕ) 1) :=
    Computable.cond hc (Computable.const 0) (Computable.const 1)
  have hrec := Partrec.nat_casesOn_right hflag hf (hg.comp Computable.fst).to₂
  refine hrec.of_eq fun a ↦ ?_
  cases hca : c a <;> simp

private lemma partrec_nat_rec_ite_nat {σ : Type*} [Primcodable σ]
    {g : ℕ → ℕ →. σ} {c : ℕ → ℕ → Bool} {h : ℕ × (ℕ × σ) →. σ} {d : σ}
    (hc : Computable₂ c) (hh : Partrec h)
    (h0 : ∀ a, g a 0 = Part.some d)
    (hsucc : ∀ a m, g a (m + 1) =
      if c a m then (g a m).bind (fun s ↦ h (a, (m, s))) else Part.some d)
    (hfalse : ∀ a m, c a m = false → g a m = Part.some d) :
    Partrec₂ g := by
  have hcond : Computable (fun s : (ℕ × ℕ) × (ℕ × σ) ↦ c s.1.1 s.2.1) :=
    hc.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hh' : Partrec (fun s : (ℕ × ℕ) × (ℕ × σ) ↦ h (s.1.1, s.2)) :=
    hh.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
  have hstep : Partrec₂ (fun (q : ℕ × ℕ) (r : ℕ × σ) ↦
      if c q.1 r.1 then h (q.1, r) else Part.some d) :=
    (partrec_ite_left hcond hh' (Computable.const d)).to₂
  have hrec := Partrec.nat_rec (f := fun q : ℕ × ℕ ↦ q.2)
    Computable.snd (Partrec.const' (Part.some d)) hstep
  refine hrec.of_eq fun q ↦ ?_
  rcases q with ⟨a, m⟩
  induction m with
  | zero => exact (h0 a).symm
  | succ m ih =>
    change (Nat.rec (motive := fun _ ↦ Part σ) (Part.some d) _ m).bind _ = g a (m + 1)
    rw [ih, hsucc]
    cases hcm : c a m
    · rw [hfalse a m hcm]; simp [hcm]
    · simp [hcm]

private lemma primrec_decide_mem_list :
    Primrec (fun p : ℕ × List ℕ ↦ decide (p.1 ∈ p.2)) := by
  have hq : Primrec₂ (fun (p : ℕ × List ℕ) (z : ℕ) ↦ decide (z = p.1)) :=
    PrimrecPred.decide (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  have hfind : Primrec (fun p : ℕ × List ℕ ↦
      (p.2.find? (fun z ↦ decide (z = p.1))).isSome) :=
    Primrec.option_isSome.comp (Primrec.list_find? Primrec.snd hq)
  refine hfind.of_eq fun p ↦ ?_
  by_cases h : p.1 ∈ p.2
  · simp [h]
  · cases hf : p.2.find? (fun z ↦ decide (z = p.1)) with
    | none => simp [h]
    | some v =>
      exfalso
      have hmem := List.mem_of_find?_eq_some hf
      have htrue : decide (v = p.1) = true := List.find?_some (p := fun z ↦ decide (z = p.1)) hf
      exact h (of_decide_eq_true htrue ▸ hmem)

private lemma primrec_decide_lt : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 < p.2)) :=
  PrimrecPred.decide Primrec.nat_lt

private lemma primrec_decide_le : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 ≤ p.2)) :=
  PrimrecPred.decide Primrec.nat_le

private lemma computable_max : Computable₂ (max : ℕ → ℕ → ℕ) := by
  have h : Computable (fun p : ℕ × ℕ ↦ if decide (p.1 ≤ p.2) then p.2 else p.1) :=
    (Computable.cond primrec_decide_le.to_comp Computable.snd Computable.fst).of_eq fun p ↦ by
      cases decide (p.1 ≤ p.2) <;> rfl
  refine Computable₂.mk (h.of_eq fun p ↦ ?_)
  by_cases hle : p.1 ≤ p.2
  · simp [hle]
  · simp [hle, max_eq_left (Nat.le_of_not_le hle)]

private lemma computable_natPair : Computable₂ Nat.pair :=
  Computable₂.mk ((Computable.encode (α := ℕ × ℕ)).of_eq fun _ ↦ rfl)

private lemma computable_unpair_fst : Computable (fun n : ℕ ↦ n.unpair.1) :=
  Computable.fst.comp Computable.unpair

private lemma computable_unpair_snd : Computable (fun n : ℕ ↦ n.unpair.2) :=
  Computable.snd.comp Computable.unpair

private lemma computable_decodeList : Computable (fun n : ℕ ↦ (decode (α := List ℕ) n).getD []) :=
  Computable.option_getD Computable.decode (Computable.const [])

private lemma part_map_encode_nat (p : Part ℕ) : p.map encode = p := by
  ext y; simp

/-! ## Section 1: Padding Lemma and Rogers's Isomorphism Theorem -/

/-- Parametric s-m-n lemma for an acceptable numbering: every partial computable family
indexed by `ℕ` admits a total computable index function. -/
private lemma exists_computable_index_nat {n : ℕ} {ψ : ℕ → (Fin n → ℕ) →. ℕ}
    (hψ : PaperLib.Computability.IsAcceptableNumbering n ψ)
    {η : ℕ → (Fin n → ℕ) →. ℕ} (hη : Partrec₂ η) :
    ∃ r : ℕ → ℕ, Computable r ∧ ∀ a : ℕ, ψ (r a) = η a := by
  obtain ⟨t, ht_comp, ht_eq⟩ := (PaperLib.Computability.isAcceptableNumbering_iff.mp hψ).2
    (PaperLib.Computability.stdNumbering n)
    (PaperLib.Computability.isComputableNumbering_stdNumbering n)
  obtain ⟨c₀, hc₀⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hη)
  refine ⟨fun a ↦ t (encode (c₀.curry a)),
    ht_comp.comp (Computable.encode.comp
      (Code.primrec₂_curry.to_comp.comp (Computable.const c₀) Computable.id)),
    fun a ↦ funext fun x ↦ ?_⟩
  rw [← ht_eq (encode (c₀.curry a)), PaperLib.Computability.stdNumbering_apply,
    Denumerable.ofNat_encode, Code.eval_curry, hc₀]
  dsimp only
  have hpair : Nat.pair a (@encode (Fin n → ℕ) Primcodable.finArrow.toEncodable x) =
      @encode (ℕ × (Fin n → ℕ)) Primcodable.prod.toEncodable (a, x) := rfl
  rw [hpair, @decode₂_encode (ℕ × (Fin n → ℕ)) Primcodable.prod.toEncodable]
  simpa using part_map_encode_nat (η a x)

/-- Auxiliary bounded search returning an index `k < m` with `c e L k ∉ L` whenever one exists. -/
private def findAvoidIdx (c : ℕ → List ℕ → ℕ → ℕ) (e : ℕ) (L : List ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if c e L m ∉ L then m else findAvoidIdx c e L m

private lemma findAvoidIdx_spec {c : ℕ → List ℕ → ℕ → ℕ} {e : ℕ} {L : List ℕ} {m : ℕ}
    (h : ∃ k < m, c e L k ∉ L) : c e L (findAvoidIdx c e L m) ∉ L := by
  induction m with
  | zero => rcases h with ⟨k, hk, _⟩; exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [findAvoidIdx]
    by_cases hm : c e L m ∉ L
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rcases h with ⟨k, hk, hkn⟩
      exact ih ⟨k, by by_contra hge; exact hm ((show k = m by omega) ▸ hkn), hkn⟩

private lemma computable_findAvoidIdx_nat {c : ℕ → List ℕ → ℕ → ℕ}
    (hc : Computable₂ (fun a k : ℕ ↦ c a.unpair.1 ((decode (α := List ℕ) a.unpair.2).getD []) k)) :
    Computable₂ (fun a m : ℕ ↦
      findAvoidIdx c a.unpair.1 ((decode (α := List ℕ) a.unpair.2).getD []) m) := by
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦
      if decide (c p.1.unpair.1 ((decode (α := List ℕ) p.1.unpair.2).getD []) q.1 ∈
          (decode (α := List ℕ) p.1.unpair.2).getD []) then q.2 else q.1) := by
    have hcond : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦
        decide (c r.1.1.unpair.1 ((decode (α := List ℕ) r.1.1.unpair.2).getD []) r.2.1 ∈
          (decode (α := List ℕ) r.1.1.unpair.2).getD [])) :=
      primrec_decide_mem_list.to_comp.comp
        (Computable.pair
          (hc.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
          (computable_decodeList.comp (computable_unpair_snd.comp
            (Computable.fst.comp Computable.fst))))
    refine Computable₂.mk ((Computable.cond hcond
      (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd)).of_eq fun r ↦ ?_)
    cases decide (c r.1.1.unpair.1 ((decode (α := List ℕ) r.1.1.unpair.2).getD []) r.2.1 ∈
      (decode (α := List ℕ) r.1.1.unpair.2).getD []) <;> rfl
  have hrec := Computable.nat_rec (f := fun p : ℕ × ℕ ↦ p.2)
    Computable.snd (Computable.const (0 : ℕ)) hstep
  refine Computable₂.mk (hrec.of_eq fun p ↦ ?_)
  induction p.2 with
  | zero => rfl
  | succ m ih =>
    change (if decide _ then Nat.rec 0 _ m else m) = _
    rw [ih]; simp only [findAvoidIdx]
    by_cases _h : c p.1.unpair.1 ((decode (α := List ℕ) p.1.unpair.2).getD []) m ∈
        (decode (α := List ℕ) p.1.unpair.2).getD [] <;> simp

/-- **Padding Lemma** for any acceptable numbering: there is a total computable function
`avoidList : ℕ → List ℕ → ℕ` producing, for every index `e` and finite list `L`, an
equivalent index `avoidList e L ∉ L`. -/
theorem padding_lemma_avoidList {n : ℕ} {ψ : ℕ → (Fin n → ℕ) →. ℕ}
    (hψ : PaperLib.Computability.IsAcceptableNumbering n ψ) :
    ∃ avoidList : ℕ → List ℕ → ℕ, Computable₂ avoidList ∧
      ∀ (e : ℕ) (L : List ℕ), avoidList e L ∉ L ∧ ψ (avoidList e L) = ψ e := by
  let η : ℕ → (Fin n → ℕ) →. ℕ := fun p x ↦
    ((ofNat Code p.unpair.1).eval p.unpair.2).bind fun y ↦
      if y ∈ (decode (α := List ℕ) p.unpair.2.unpair.2.unpair.1).getD [] then
        Part.some p.unpair.2.unpair.2.unpair.2
      else ψ p.unpair.2.unpair.1 x
  have hη : Partrec₂ η := by
    have heval : Partrec (fun q : ℕ × (Fin n → ℕ) ↦
        (ofNat Code q.1.unpair.1).eval q.1.unpair.2) :=
      Code.eval_part.comp
        ((Computable.ofNat Code).comp (computable_unpair_fst.comp Computable.fst))
        (computable_unpair_snd.comp Computable.fst)
    have hbody : Partrec₂ (fun (q : ℕ × (Fin n → ℕ)) (y : ℕ) ↦
        if y ∈ (decode (α := List ℕ) q.1.unpair.2.unpair.2.unpair.1).getD [] then
          Part.some q.1.unpair.2.unpair.2.unpair.2
        else ψ q.1.unpair.2.unpair.1 q.2) := by
      have hp2 : Computable (fun r : (ℕ × (Fin n → ℕ)) × ℕ ↦ r.1.1.unpair.2) :=
        computable_unpair_snd.comp (Computable.fst.comp Computable.fst)
      have hp22 : Computable (fun r : (ℕ × (Fin n → ℕ)) × ℕ ↦ r.1.1.unpair.2.unpair.2) :=
        computable_unpair_snd.comp hp2
      have hcond : Computable (fun r : (ℕ × (Fin n → ℕ)) × ℕ ↦
          decide (r.2 ∈ (decode (α := List ℕ) r.1.1.unpair.2.unpair.2.unpair.1).getD [])) :=
        primrec_decide_mem_list.to_comp.comp
          (Computable.pair Computable.snd
            (computable_decodeList.comp (computable_unpair_fst.comp hp22)))
      have helse : Partrec (fun r : (ℕ × (Fin n → ℕ)) × ℕ ↦ ψ r.1.1.unpair.2.unpair.1 r.1.2) :=
        hψ.isComputableNumbering.partrec₂.comp
          (computable_unpair_fst.comp hp2) (Computable.snd.comp Computable.fst)
      refine (partrec_ite_right hcond (computable_unpair_snd.comp hp22) helse).of_eq fun r ↦ ?_
      by_cases _h : r.2 ∈ (decode (α := List ℕ) r.1.1.unpair.2.unpair.2.unpair.1).getD [] <;> simp
    exact Partrec.bind heval hbody
  obtain ⟨r, hr_comp, hr_eq⟩ := exists_computable_index_nat hψ hη
  let F : Code → ℕ →. ℕ := fun u z ↦ Part.some (r (Nat.pair (encode u) z))
  have hF : Partrec₂ F :=
    (hr_comp.comp (computable_natPair.comp
      (Computable.encode.comp Computable.fst) Computable.snd)).partrec
  obtain ⟨u₀, hu₀⟩ := Code.fixed_point₂ hF
  let c : ℕ → List ℕ → ℕ → ℕ :=
    fun e L k ↦ r (Nat.pair (encode u₀) (Nat.pair e (Nat.pair (encode L) k)))
  have hc_nat : Computable₂
      (fun a k : ℕ ↦ c a.unpair.1 ((decode (α := List ℕ) a.unpair.2).getD []) k) :=
    Computable₂.mk (hr_comp.comp (computable_natPair.comp
      (Computable.const (encode u₀))
      (computable_natPair.comp
        (computable_unpair_fst.comp Computable.fst)
        (computable_natPair.comp
          (Computable.encode.comp (computable_decodeList.comp
            (computable_unpair_snd.comp Computable.fst)))
          Computable.snd))))
  have hc_spec : ∀ e L k x, ψ (c e L k) x =
      if c e L k ∈ L then Part.some k else ψ e x := by
    intro e L k x
    have h1 := congrFun (hr_eq (Nat.pair (encode u₀) (Nat.pair e (Nat.pair (encode L) k)))) x
    have hu : u₀.eval (Nat.pair e (Nat.pair (encode L) k)) = Part.some (c e L k) := by
      rw [hu₀]
    simpa [η, c, hu, Denumerable.ofNat_encode] using h1
  have hex : ∀ e L, ∃ k < L.length + 1, c e L k ∉ L := by
    intro e L
    by_contra hall
    push Not at hall
    have hcard : Fintype.card L.toFinset < Fintype.card (Fin (L.length + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact Nat.lt_succ_of_le (List.toFinset_card_le L)
    let g : Fin (L.length + 1) → L.toFinset :=
      fun k ↦ ⟨c e L k.1, List.mem_toFinset.mpr (hall k.1 k.2)⟩
    obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
    have hceq : c e L k₁.1 = c e L k₂.1 := congrArg Subtype.val heq
    have h1 := hc_spec e L k₁.1 (fun _ ↦ 0)
    have h2 := hc_spec e L k₂.1 (fun _ ↦ 0)
    simp only [hall k₁.1 k₁.2, ↓reduceIte] at h1
    simp only [hall k₂.1 k₂.2, ↓reduceIte] at h2
    rw [hceq] at h1
    exact hne (Fin.ext (Part.some_inj.mp (h1.symm.trans h2)))
  let avoidList : ℕ → List ℕ → ℕ := fun e L ↦ c e L (findAvoidIdx c e L (L.length + 1))
  refine ⟨avoidList, ?_, ?_⟩
  · have ha : Computable (fun p : ℕ × List ℕ ↦ Nat.pair p.1 (encode p.2)) :=
      computable_natPair.comp Computable.fst (Computable.encode.comp Computable.snd)
    have hidx : Computable (fun p : ℕ × List ℕ ↦ findAvoidIdx c p.1 p.2 (p.2.length + 1)) :=
      ((computable_findAvoidIdx_nat hc_nat).comp ha
        (Computable.succ.comp (Computable.list_length.comp Computable.snd))).of_eq fun p ↦ by simp
    exact Computable₂.mk ((hc_nat.comp ha hidx).of_eq fun p ↦ by simp [avoidList])
  · intro e L
    have hnotmem : avoidList e L ∉ L := findAvoidIdx_spec (hex e L)
    refine ⟨hnotmem, funext fun x ↦ ?_⟩
    simpa [avoidList, hnotmem] using hc_spec e L (findAvoidIdx c e L (L.length + 1)) x

/-- Prefix list construction turning any computable translation into an injective one. -/
private def padPrefix (avoidList : ℕ → List ℕ → ℕ) (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => avoidList (f m) (padPrefix avoidList f m) :: padPrefix avoidList f m

private lemma mem_padPrefix_of_lt {avoidList : ℕ → List ℕ → ℕ} {f : ℕ → ℕ}
    {k m : ℕ} (hkm : k < m) :
    avoidList (f k) (padPrefix avoidList f k) ∈ padPrefix avoidList f m := by
  induction m with
  | zero => exact absurd hkm (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [padPrefix, List.mem_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · exact Or.inr (ih hlt)
    · exact Or.inl rfl

private lemma computable_padPrefix {avoidList : ℕ → List ℕ → ℕ} {f : ℕ → ℕ}
    (havoid : Computable₂ avoidList) (hf : Computable f) :
    Computable (padPrefix avoidList f) := by
  have hstep : Computable₂ (fun (_ : ℕ) (q : ℕ × List ℕ) ↦ avoidList (f q.1) q.2 :: q.2) :=
    Computable₂.mk (Computable.list_cons.comp
      (havoid.comp (hf.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd))
  have hrec := Computable.nat_rec (f := id) Computable.id (Computable.const ([] : List ℕ)) hstep
  refine hrec.of_eq fun m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [id] at ih ⊢
    change avoidList (f m) (Nat.rec [] _ m) :: Nat.rec [] _ m = _
    rw [ih]; rfl

/-- Every computable translation into an acceptable numbering can be effectively upgraded
to an injective computable translation. -/
theorem exists_injective_computable_translation {n : ℕ}
    {φ ψ : ℕ → (Fin n → ℕ) →. ℕ}
    (hψ : PaperLib.Computability.IsAcceptableNumbering n ψ)
    {f : ℕ → ℕ} (hf_comp : Computable f) (hf_eq : ∀ i, φ i = ψ (f i)) :
    ∃ f' : ℕ → ℕ, Computable f' ∧ Function.Injective f' ∧ ∀ i, φ i = ψ (f' i) := by
  obtain ⟨avoidList, havoid_comp, havoid_spec⟩ := padding_lemma_avoidList hψ
  let f' : ℕ → ℕ := fun m ↦ avoidList (f m) (padPrefix avoidList f m)
  refine ⟨f', havoid_comp.comp hf_comp (computable_padPrefix havoid_comp hf_comp), ?_, ?_⟩
  · intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : f' a ∈ padPrefix avoidList f b := mem_padPrefix_of_lt hlt
      rw [hab] at hmem
      exact (havoid_spec (f b) (padPrefix avoidList f b)).1 hmem
    · have hmem : f' b ∈ padPrefix avoidList f a := mem_padPrefix_of_lt hgt
      rw [← hab] at hmem
      exact (havoid_spec (f a) (padPrefix avoidList f a)).1 hmem
  · intro i
    rw [hf_eq i]
    exact (havoid_spec (f i) (padPrefix avoidList f i)).2.symm

/-- **Rogers's Isomorphism Theorem**: any two acceptable numberings of the same arity `n`
are computably isomorphic via a computable bijection `e : ℕ ≃ ℕ`. -/
theorem rogersTheorem_acceptableNumberings_compIso {n : ℕ}
    {φ ψ : ℕ → (Fin n → ℕ) →. ℕ}
    (hφ : PaperLib.Computability.IsAcceptableNumbering n φ)
    (hψ : PaperLib.Computability.IsAcceptableNumbering n ψ) :
    ∃ e : ℕ ≃ ℕ, e.Computable ∧ ∀ i : ℕ, φ i = ψ (e i) := by
  obtain ⟨f, hf_comp, hf_eq⟩ :=
    (PaperLib.Computability.isAcceptableNumbering_iff.mp hψ).2 φ hφ.isComputableNumbering
  obtain ⟨g, hg_comp, hg_eq⟩ :=
    (PaperLib.Computability.isAcceptableNumbering_iff.mp hφ).2 ψ hψ.isComputableNumbering
  obtain ⟨f', hf'_comp, hf'_inj, hf'_eq⟩ :=
    exists_injective_computable_translation hψ hf_comp hf_eq
  obtain ⟨g', hg'_comp, hg'_inj, hg'_eq⟩ :=
    exists_injective_computable_translation hφ hg_comp hg_eq
  refine ⟨Equiv.myhillNat hf'_inj hg'_inj,
    Equiv.computable_myhillNat hf'_inj hg'_inj hf'_comp hg'_comp, fun i ↦ ?_⟩
  have hiff := Equiv.myhillNat_iff hf'_inj hg'_inj
    (p := fun a ↦ φ a = φ i) (q := fun b ↦ ψ b = φ i)
    (fun a ↦ by rw [hf'_eq a]) (fun b ↦ by rw [hg'_eq b]) i
  exact (hiff.mp rfl).symm

/-- Unary corollary of Rogers's Isomorphism Theorem for `ℕ → ℕ →. ℕ` numberings. -/
theorem rogersTheorem_unary_acceptableNumberings_compIso
    {φ ψ : ℕ → ℕ →. ℕ}
    (hφ : PaperLib.Computability.IsAcceptableNumbering 1 (fun e v ↦ φ e (v 0)))
    (hψ : PaperLib.Computability.IsAcceptableNumbering 1 (fun e v ↦ ψ e (v 0))) :
    ∃ e : ℕ ≃ ℕ, e.Computable ∧ ∀ i : ℕ, φ i = ψ (e i) := by
  obtain ⟨e, he_comp, he_eq⟩ := rogersTheorem_acceptableNumberings_compIso hφ hψ
  exact ⟨e, he_comp, fun i ↦ funext fun x ↦ congrFun (he_eq i) (fun _ ↦ x)⟩

/-- The canonical unary numbering `(ofNat Code e).eval` is an acceptable `1`-ary numbering. -/
theorem isAcceptableNumbering_unaryCodeNumbering :
    PaperLib.Computability.IsAcceptableNumbering 1
      (fun e (v : Fin 1 → ℕ) ↦ (ofNat Code e).eval (v 0) : ℕ → (Fin 1 → ℕ) →. ℕ) := by
  let ψ : ℕ → (Fin 1 → ℕ) →. ℕ := fun e v ↦ (ofNat Code e).eval (v 0)
  change PaperLib.Computability.IsAcceptableNumbering 1 ψ
  rw [PaperLib.Computability.isAcceptableNumbering_iff]
  have hpart₂ : Partrec₂ ψ :=
    Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst)
      (Computable.fin_app.comp Computable.snd (Computable.const (0 : Fin 1)))
  have hvec_comp : Computable (fun x : ℕ ↦ (fun _ : Fin 1 ↦ x)) := by
    have hv := Computable.vector_ofFn (fun _ : Fin 1 ↦ Computable.id (α := ℕ))
    have h : Computable (fun x : ℕ ↦ (List.Vector.ofFn (fun _ : Fin 1 ↦ x)).get) :=
      Computable.encode_iff.mp ((Computable.encode.comp hv).of_eq fun _ ↦ rfl)
    exact h.of_eq fun x ↦ by funext i; simp
  have hcomp : PaperLib.Computability.IsComputableNumbering 1 ψ := by
    rw [PaperLib.Computability.isComputableNumbering_iff]
    refine ⟨fun e ↦ hpart₂.comp (Computable.const e) Computable.id, fun f hf ↦ ?_, hpart₂⟩
    obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (hf.comp hvec_comp))
    refine ⟨encode c, funext fun v ↦ ?_⟩
    simp only [ψ, Denumerable.ofNat_encode, hc]
    congr 1; funext i; rw [Fin.eq_zero i]
  refine ⟨hcomp, fun θ hθ ↦ ?_⟩
  have hθ_nat : Nat.Partrec (Nat.unpaired fun e x ↦ θ e (fun _ ↦ x)) :=
    Partrec₂.unpaired'.mpr (hθ.partrec₂.comp Computable.fst (hvec_comp.comp Computable.snd))
  obtain ⟨c₀, hc₀⟩ := Code.exists_code.mp hθ_nat
  refine ⟨fun e ↦ encode (c₀.curry e),
    Computable.encode.comp (Code.primrec₂_curry.to_comp.comp (Computable.const c₀) Computable.id),
    fun e ↦ funext fun v ↦ ?_⟩
  simp only [ψ, Denumerable.ofNat_encode, Code.eval_curry, hc₀, Nat.unpaired, Nat.unpair_pair]
  congr 1; funext i; rw [Fin.eq_zero i]

/-- Transporting an acceptable numbering along a computable permutation preserves acceptability. -/
theorem isAcceptableNumbering_comp_equiv {n : ℕ} {φ : ℕ → (Fin n → ℕ) →. ℕ}
    (hφ : PaperLib.Computability.IsAcceptableNumbering n φ) {σ : ℕ ≃ ℕ} (hσ : σ.Computable) :
    PaperLib.Computability.IsAcceptableNumbering n (fun i ↦ φ (σ i)) := by
  have hφ' := PaperLib.Computability.isAcceptableNumbering_iff.mp hφ
  rw [PaperLib.Computability.isAcceptableNumbering_iff]
  have hcomp : PaperLib.Computability.IsComputableNumbering n (fun i ↦ φ (σ i)) := by
    rw [PaperLib.Computability.isComputableNumbering_iff]
    refine ⟨fun i ↦ hφ.isComputableNumbering.partrec (σ i), fun f hf ↦ ?_,
      hφ.isComputableNumbering.partrec₂.comp (hσ.1.comp Computable.fst) Computable.snd⟩
    obtain ⟨e, he⟩ := hφ.isComputableNumbering.exists_index hf
    exact ⟨σ.symm e, by simpa using he⟩
  refine ⟨hcomp, fun θ hθ ↦ ?_⟩
  obtain ⟨r, hr_comp, hr_eq⟩ := hφ'.2 θ hθ
  exact ⟨fun i ↦ σ.symm (r i), hσ.symm.1.comp hr_comp, fun i ↦ by simpa using hr_eq i⟩

/-- Concrete non-vacuity witness for Rogers's Isomorphism Theorem on `stdNumbering n` and its
transposition swapping indices `0` and `1`. -/
private theorem rogersTheorem_stdNumbering_swap_witness (n : ℕ) :
    PaperLib.Computability.IsAcceptableNumbering n (PaperLib.Computability.stdNumbering n) ∧
    PaperLib.Computability.IsAcceptableNumbering n
      (fun i ↦ PaperLib.Computability.stdNumbering n (Equiv.swap 0 1 i)) ∧
    ∃ e : ℕ ≃ ℕ, e.Computable ∧
      ∀ i : ℕ, PaperLib.Computability.stdNumbering n i =
        PaperLib.Computability.stdNumbering n (Equiv.swap 0 1 (e i)) := by
  have hstd := PaperLib.Computability.isAcceptableNumbering_stdNumbering n
  have hswap_comp : (Equiv.swap (0 : ℕ) 1).Computable := by
    have hf : Computable (fun i : ℕ ↦ (Equiv.swap (0 : ℕ) 1) i) := by
      have h0 : Computable (fun i : ℕ ↦ decide (i = 0)) :=
        (PrimrecPred.decide (Primrec.eq.comp Primrec.id (Primrec.const 0))).to_comp
      have h1 : Computable (fun i : ℕ ↦ decide (i = 1)) :=
        (PrimrecPred.decide (Primrec.eq.comp Primrec.id (Primrec.const 1))).to_comp
      refine (Computable.cond h0 (Computable.const 1)
        (Computable.cond h1 (Computable.const 0) Computable.id)).of_eq fun i ↦ ?_
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi1 : i = 1
        · subst hi1; simp
        · simp [hi0, hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    exact ⟨hf, hf⟩
  have hswap := isAcceptableNumbering_comp_equiv hstd hswap_comp
  exact ⟨hstd, hswap, rogersTheorem_acceptableNumberings_compIso hstd hswap⟩

/-! ## Section 2: Blum Complexity Measures on Arbitrary Numberings -/

/-- Abstract Blum complexity measure relative to a unary partial numbering `φ : ℕ → ℕ →. ℕ`:
1. `(Φ e x).Dom ↔ (φ e x).Dom` for all `e, x : ℕ`;
2. the step relation `k ∈ Φ e x` is a computable predicate of `((e, x), k)`. -/
def IsBlumComplexityMeasure (φ Φ : ℕ → ℕ →. ℕ) : Prop :=
  (∀ e x : ℕ, (Φ e x).Dom ↔ (φ e x).Dom) ∧
    ComputablePred (fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ Φ p.1.1 p.1.2)

/-- Definitional unfolding lemma for `IsBlumComplexityMeasure`. -/
theorem isBlumComplexityMeasure_def (φ Φ : ℕ → ℕ →. ℕ) :
    IsBlumComplexityMeasure φ Φ =
      ((∀ e x : ℕ, (Φ e x).Dom ↔ (φ e x).Dom) ∧
        ComputablePred (fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ Φ p.1.1 p.1.2)) := by
  rfl

/-- Characterization lemma for `IsBlumComplexityMeasure`. -/
theorem isBlumComplexityMeasure_iff {φ Φ : ℕ → ℕ →. ℕ} :
    IsBlumComplexityMeasure φ Φ ↔
      (∀ e x : ℕ, (Φ e x).Dom ↔ (φ e x).Dom) ∧
        ComputablePred (fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ Φ p.1.1 p.1.2) := by
  rfl

/-- First Blum axiom: cost is defined iff the computation halts. -/
theorem IsBlumComplexityMeasure.dom_iff {φ Φ : ℕ → ℕ →. ℕ}
    (h : IsBlumComplexityMeasure φ Φ) (e x : ℕ) : (Φ e x).Dom ↔ (φ e x).Dom :=
  h.1 e x

/-- Second Blum axiom: the relation `k ∈ Φ e x` is decidable. -/
theorem IsBlumComplexityMeasure.computablePred_mem {φ Φ : ℕ → ℕ →. ℕ}
    (h : IsBlumComplexityMeasure φ Φ) :
    ComputablePred (fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ Φ p.1.1 p.1.2) :=
  h.2

/-- Pulling back a Blum complexity measure along any total computable index translation `f`. -/
theorem IsBlumComplexityMeasure.comp_computable {φ Φ : ℕ → ℕ →. ℕ}
    (h : IsBlumComplexityMeasure φ Φ) {f : ℕ → ℕ} (hf : Computable f) :
    IsBlumComplexityMeasure (fun i ↦ φ (f i)) (fun i ↦ Φ (f i)) :=
  ⟨fun i x ↦ h.dom_iff (f i) x, computablePred_comp h.computablePred_mem
    (Computable.pair
      (Computable.pair (hf.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst))
      Computable.snd)⟩

/-- Transporting a Blum complexity measure along a computable permutation `e : ℕ ≃ ℕ`. -/
theorem IsBlumComplexityMeasure.comp_equiv {φ ψ Ψ : ℕ → ℕ →. ℕ}
    (h : IsBlumComplexityMeasure ψ Ψ) {e : ℕ ≃ ℕ} (he : e.Computable)
    (hφ : ∀ i, φ i = ψ (e i)) :
    IsBlumComplexityMeasure φ (fun i ↦ Ψ (e i)) := by
  have h' := h.comp_computable he.1
  have hfun : φ = fun i ↦ ψ (e i) := funext hφ
  rwa [hfun]

/-- Equivalence between `Computability.IsBlumMeasure` on `Code` and
`IsBlumComplexityMeasure` on the canonical `Code` numbering. -/
theorem isBlumMeasure_iff_isBlumComplexityMeasure {Φ : Code → ℕ →. ℕ} :
    Computability.IsBlumMeasure Φ ↔
      IsBlumComplexityMeasure (fun e ↦ (ofNat Code e).eval) (fun e ↦ Φ (ofNat Code e)) := by
  rw [Computability.isBlumMeasure_iff, isBlumComplexityMeasure_iff]
  constructor
  · rintro ⟨hdom, hpred⟩
    exact ⟨fun e x ↦ hdom (ofNat Code e) x, computablePred_comp hpred
      (Computable.pair
        (Computable.pair ((Computable.ofNat Code).comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst))
        Computable.snd)⟩
  · rintro ⟨hdom, hpred⟩
    refine ⟨fun c x ↦ by simpa [Denumerable.ofNat_encode] using hdom (encode c) x, ?_⟩
    have hmap : Computable (fun p : (Code × ℕ) × ℕ ↦ ((encode p.1.1, p.1.2), p.2)) :=
      Computable.pair
        (Computable.pair (Computable.encode.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst))
        Computable.snd
    have hcomp := computablePred_comp hpred hmap
    simpa [Denumerable.ofNat_encode] using hcomp

/-- Converse equivalence starting from `Φ : ℕ → ℕ →. ℕ`. -/
theorem isBlumComplexityMeasure_codeNumbering_iff {Φ : ℕ → ℕ →. ℕ} :
    IsBlumComplexityMeasure (fun e ↦ (ofNat Code e).eval) Φ ↔
      Computability.IsBlumMeasure (fun c ↦ Φ (encode c)) := by
  rw [isBlumMeasure_iff_isBlumComplexityMeasure]
  simp [Denumerable.encode_ofNat]

/-- Positive witness: `Computability.stepBlumMeasure` is a Blum complexity measure on the
canonical `Code` numbering. -/
theorem isBlumComplexityMeasure_stepBlumMeasure :
    IsBlumComplexityMeasure (fun e ↦ (ofNat Code e).eval)
      (fun e ↦ Computability.stepBlumMeasure (ofNat Code e)) :=
  isBlumMeasure_iff_isBlumComplexityMeasure.mp Computability.instIsBlumMeasureStep

/-- Negative sharpness witness for Axiom 1: the everywhere-defined zero cost violates domain
equivalence for the canonical `Code` numbering. -/
theorem not_isBlumComplexityMeasure_const_zero :
    ¬ IsBlumComplexityMeasure (fun e ↦ (ofNat Code e).eval) (fun _ _ ↦ Part.some 0) := by
  intro h
  obtain ⟨c_none, hc_none⟩ := Code.exists_code.mp Nat.Partrec.none
  have hdom := (h.dom_iff (encode c_none) 0).mp (Part.some_dom 0)
  rw [Denumerable.ofNat_encode, hc_none] at hdom
  exact Part.not_none_dom hdom

/-- Negative sharpness witness for Axiom 2: assigning cost `0` whenever `(ofNat Code e).eval x`
halts satisfies Axiom 1 (domain equivalence) yet fails Axiom 2 (decidability of the cost
relation), because the halting problem is undecidable. -/
theorem not_isBlumComplexityMeasure_halting_assert :
    (∀ e x, (Part.assert ((ofNat Code e).eval x).Dom (fun _ ↦ Part.some 0)).Dom ↔
      ((ofNat Code e).eval x).Dom) ∧
    ¬ IsBlumComplexityMeasure (fun e ↦ (ofNat Code e).eval)
        (fun e x ↦ Part.assert ((ofNat Code e).eval x).Dom (fun _ ↦ Part.some 0)) := by
  refine ⟨fun e x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩, fun h ↦ ?_⟩
  have hdiag : ComputablePred (· ∈ {e : ℕ | ((ofNat Code e).eval e).Dom}) := by
    have hpred := computablePred_comp h.computablePred_mem
      (Computable.pair (Computable.pair (Computable.id (α := ℕ)) (Computable.id (α := ℕ)))
        (Computable.const (0 : ℕ)))
    simpa [Part.mem_assert_iff] using hpred
  have hmem := Computability.computable_predChar_iff.mpr hdiag
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hmem.partrec)
  have hdom : ∀ x, (c.eval x).Dom := fun x ↦ by rw [hc]; trivial
  have hrun : {e : ℕ | ((ofNat Code e).eval e).Dom} ∈
      Computability.predComplexityClass Computability.stepBlumMeasure
        (Computability.codeCost Computability.stepBlumMeasure c hdom) := by
    rw [Computability.mem_predComplexityClass_iff, Computability.mem_complexityClass_iff]
    exact ⟨c, fun x ↦ by rw [hc]; exact Part.mem_some _,
      Computability.runsWithinAE_codeCost (Φ := Computability.stepBlumMeasure) c hdom⟩
  exact (Computability.notMem_predComplexityClass_halting Computability.stepBlumMeasure _).1 hrun

/-! ## Section 3: Blum's Speedup Theorem, Borodin's Gap, and Blum Compression -/

/-- Monotone strict upper bound `speedupBound r x y` satisfying `r x y < speedupBound r x y`
and monotonicity in `y`. -/
private def speedupBound (r : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => r x 0 + 1
  | y + 1 => max (speedupBound r x y) (r x (y + 1) + 1)

private lemma lt_speedupBound (r : ℕ → ℕ → ℕ) (x y : ℕ) : r x y < speedupBound r x y := by
  cases y with
  | zero => exact Nat.lt_succ_self _
  | succ y => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

private lemma speedupBound_mono (r : ℕ → ℕ → ℕ) (x : ℕ) {y₁ y₂ : ℕ} (h : y₁ ≤ y₂) :
    speedupBound r x y₁ ≤ speedupBound r x y₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_max_left _ _)

private lemma computable₂_speedupBound {r : ℕ → ℕ → ℕ} (hr : Computable₂ r) :
    Computable₂ (speedupBound r) := by
  have hbase : Computable (fun p : ℕ × ℕ ↦ r p.1 0 + 1) :=
    Computable.succ.comp (hr.comp Computable.fst (Computable.const 0))
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦ max q.2 (r p.1 (q.1 + 1) + 1)) :=
    Computable₂.mk (computable_max.comp
      (Computable.snd.comp Computable.snd)
      (Computable.succ.comp (hr.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.fst.comp Computable.snd)))))
  have hrec := Computable.nat_rec (f := Prod.snd) Computable.snd hbase hstep
  refine Computable₂.mk (hrec.of_eq fun p ↦ ?_)
  induction p.2 with
  | zero => rfl
  | succ y ih => change max (Nat.rec _ _ y) (r p.1 (y + 1) + 1) = _; rw [ih]; rfl

/-- Existence of a computable finite-table patching operator `patchCode : Code → List ℕ → Code`. -/
private lemma exists_patchCode :
    ∃ patchCode : Code → List ℕ → Code, Computable₂ patchCode ∧
      ∀ (c : Code) (T : List ℕ) (x : ℕ),
        (patchCode c T).eval x = if h : x < T.length then Part.some T[x] else c.eval x := by
  let patchEval : (Code × List ℕ) × ℕ →. ℕ := fun q ↦
    if decide (q.2 < q.1.2.length) then Part.some (q.1.2[q.2]?.getD 0) else q.1.1.eval q.2
  have hpart : Partrec patchEval :=
    partrec_ite_right
      (primrec_decide_lt.to_comp.comp
        (Computable.pair Computable.snd
          (Computable.list_length.comp (Computable.snd.comp Computable.fst))))
      (Computable.option_getD
        (Computable.list_getElem?.comp (Computable.snd.comp Computable.fst) Computable.snd)
        (Computable.const 0))
      (Code.eval_part.comp (Computable.fst.comp Computable.fst) Computable.snd)
  obtain ⟨u_patch, hu_patch⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hpart)
  let patchCode : Code → List ℕ → Code := fun c T ↦ u_patch.curry (encode (c, T))
  refine ⟨patchCode,
    Computable₂.mk (Code.primrec₂_curry.to_comp.comp (Computable.const u_patch) Computable.encode),
    fun c T x ↦ ?_⟩
  rw [Code.eval_curry, hu_patch]
  dsimp only
  have hpair : Nat.pair (@encode (Code × List ℕ) Primcodable.prod.toEncodable (c, T)) x =
      @encode ((Code × List ℕ) × ℕ) Primcodable.prod.toEncodable ((c, T), x) := rfl
  rw [hpair, @decode₂_encode ((Code × List ℕ) × ℕ) Primcodable.prod.toEncodable]
  have hstep : ((Part.some ((c, T), x)).bind fun a ↦ (patchEval a).map encode) =
      patchEval ((c, T), x) := by
    rw [Part.bind_some]; exact part_map_encode_nat _
  rw [show (↑(some ((c, T), x)) : Part _) = Part.some ((c, T), x) from rfl, hstep]
  by_cases hx : x < T.length
  · simp [patchEval, hx]
  · simp [patchEval, hx]

/-- Maximum Blum cost over all finite patches `T` with `encode T < b`. -/
private def maxPatchedCost (Φ : Code → ℕ →. ℕ) (patchCode : Code → List ℕ → Code)
    (c : Code) (y : ℕ) : ℕ →. ℕ
  | 0 => Part.some 0
  | b + 1 =>
    (maxPatchedCost Φ patchCode c y b).bind fun m ↦
      (Φ (patchCode c ((decode (α := List ℕ) b).getD [])) y).map (fun v ↦ max m v)

private lemma partrec_maxPatchedCost_nat (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {patchCode : Code → List ℕ → Code} (hpatch : Computable₂ patchCode) :
    Partrec₂ (fun a b : ℕ ↦ maxPatchedCost Φ patchCode (ofNat Code a.unpair.1) a.unpair.2 b) := by
  have hstep : Partrec₂ (fun (q : ℕ × ℕ) (r : ℕ × ℕ) ↦
      (Φ (patchCode (ofNat Code q.1.unpair.1)
        ((decode (α := List ℕ) r.1).getD [])) q.1.unpair.2).map (fun v ↦ max r.2 v)) := by
    have hcode : Computable (fun s : (ℕ × ℕ) × (ℕ × ℕ) ↦
        patchCode (ofNat Code s.1.1.unpair.1) ((decode (α := List ℕ) s.2.1).getD [])) :=
      hpatch.comp
        ((Computable.ofNat Code).comp (computable_unpair_fst.comp
          (Computable.fst.comp Computable.fst)))
        (computable_decodeList.comp (Computable.fst.comp Computable.snd))
    have hΦ : Partrec (fun s : (ℕ × ℕ) × (ℕ × ℕ) ↦
        Φ (patchCode (ofNat Code s.1.1.unpair.1)
          ((decode (α := List ℕ) s.2.1).getD [])) s.1.1.unpair.2) :=
      (Computability.IsBlumMeasure.partrec₂ (Φ := Φ)).comp hcode
        (computable_unpair_snd.comp (Computable.fst.comp Computable.fst))
    exact Partrec.map hΦ (Computable₂.mk (computable_max.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd))
  have hrec := Partrec.nat_rec (f := fun q : ℕ × ℕ ↦ q.2)
    Computable.snd (Partrec.const' (Part.some (0 : ℕ))) hstep
  refine hrec.of_eq fun q ↦ ?_
  induction q.2 with
  | zero => rfl
  | succ b ih =>
    change (Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some 0) _ b).bind _ = _
    rw [ih]; rfl

private lemma dom_maxPatchedCost (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {patchCode : Code → List ℕ → Code}
    (hpatch_eval : ∀ c T x, (patchCode c T).eval x =
      if h : x < T.length then Part.some T[x] else c.eval x)
    {c : Code} {y : ℕ} (hc : (c.eval y).Dom) (b : ℕ) :
    (maxPatchedCost Φ patchCode c y b).Dom := by
  induction b with
  | zero => simp [maxPatchedCost]
  | succ b ih =>
    simp only [maxPatchedCost, Part.bind_dom]
    refine ⟨ih, Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ (Part.get_mem ?_)⟩⟩
    rw [Computability.IsBlumMeasure.dom_iff (Φ := Φ), hpatch_eval]
    split_ifs
    · exact Part.some_dom _
    · exact hc

private lemma le_of_mem_maxPatchedCost (Φ : Code → ℕ →. ℕ)
    {patchCode : Code → List ℕ → Code} {c : Code} {y b M v : ℕ} {T : List ℕ}
    (hT : encode T < b) (hM : M ∈ maxPatchedCost Φ patchCode c y b)
    (hv : v ∈ Φ (patchCode c T) y) : v ≤ M := by
  induction b generalizing M with
  | zero => exact absurd hT (Nat.not_lt_zero _)
  | succ b ih =>
    simp only [maxPatchedCost, Part.mem_bind_iff, Part.mem_map_iff] at hM
    rcases hM with ⟨m, hm, w, hw, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hT with hlt | heq
    · exact le_trans (ih hlt hm) (le_max_left _ _)
    · rw [← heq, encodek] at hw
      simp only [Option.getD_some] at hw
      rw [Part.mem_unique hv hw]
      exact le_max_right _ _

/-- Stage cancellation condition: program `j` halts on `y` within `R y M`, where `M` is
`maxPatchedCost (e.curry (j + 1)) y (y + 1)`. -/
private noncomputable def cancelCond (Φ : Code → ℕ →. ℕ) (patchCode : Code → List ℕ → Code)
    (R : ℕ → ℕ → ℕ) (e : Code) (j y : ℕ) : Part Bool :=
  (maxPatchedCost Φ patchCode (e.curry (j + 1)) y (y + 1)).map
    (fun M ↦ (Computability.costWithin Φ ((ofNat Code j, y), R y M)).isSome)

private lemma partrec_cancelCond_nat (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {patchCode : Code → List ℕ → Code} (hpatch : Computable₂ patchCode)
    {R : ℕ → ℕ → ℕ} (hR : Computable₂ R) :
    Partrec₂ (fun a y : ℕ ↦ cancelCond Φ patchCode R (ofNat Code a.unpair.1) a.unpair.2 y) := by
  have hcurry : Computable (fun q : ℕ × ℕ ↦
      encode ((ofNat Code q.1.unpair.1).curry (q.1.unpair.2 + 1))) :=
    Computable.encode.comp (Code.primrec₂_curry.to_comp.comp
      ((Computable.ofNat Code).comp (computable_unpair_fst.comp Computable.fst))
      (Computable.succ.comp (computable_unpair_snd.comp Computable.fst)))
  have hmax : Partrec (fun q : ℕ × ℕ ↦
      maxPatchedCost Φ patchCode ((ofNat Code q.1.unpair.1).curry (q.1.unpair.2 + 1))
        q.2 (q.2 + 1)) :=
    ((partrec_maxPatchedCost_nat Φ hpatch).comp
      (computable_natPair.comp hcurry Computable.snd)
      (Computable.succ.comp Computable.snd)).of_eq fun q ↦ by simp [Denumerable.ofNat_encode]
  have htest : Computable₂ (fun (q : ℕ × ℕ) (M : ℕ) ↦
      (Computability.costWithin Φ ((ofNat Code q.1.unpair.2, q.2), R q.2 M)).isSome) :=
    Computable₂.mk (Primrec.option_isSome.to_comp.comp
      ((Computability.computable_costWithin (Φ := Φ)).comp
        (Computable.pair
          (Computable.pair
            ((Computable.ofNat Code).comp
              (computable_unpair_snd.comp (Computable.fst.comp Computable.fst)))
            (Computable.snd.comp Computable.fst))
          (hR.comp (Computable.snd.comp Computable.fst) Computable.snd))))
  exact Partrec.map hmax htest

private lemma dom_cancelCond (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {patchCode : Code → List ℕ → Code}
    (hpatch_eval : ∀ c T x, (patchCode c T).eval x =
      if h : x < T.length then Part.some T[x] else c.eval x)
    (R : ℕ → ℕ → ℕ) {e : Code} {j y : ℕ}
    (hdom : ((e.curry (j + 1)).eval y).Dom) :
    (cancelCond Φ patchCode R e j y).Dom :=
  Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ (Part.get_mem (dom_maxPatchedCost Φ hpatch_eval hdom _))⟩

/-- Whether `cancelCond` fired at some stage `y` strictly between `j` and `m`. -/
private noncomputable def anyCancelBefore (Φ : Code → ℕ →. ℕ) (patchCode : Code → List ℕ → Code)
    (R : ℕ → ℕ → ℕ) (e : Code) (j : ℕ) : ℕ → Part Bool
  | 0 => Part.some false
  | m + 1 =>
    if j < m then
      (anyCancelBefore Φ patchCode R e j m).bind fun prev ↦
        (cancelCond Φ patchCode R e j m).map (fun cur ↦ prev || cur)
    else Part.some false

private lemma partrec_anyCancelBefore_nat (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {patchCode : Code → List ℕ → Code} (hpatch : Computable₂ patchCode)
    {R : ℕ → ℕ → ℕ} (hR : Computable₂ R) :
    Partrec₂ (fun a m : ℕ ↦
      anyCancelBefore Φ patchCode R (ofNat Code a.unpair.1) a.unpair.2 m) := by
  have hc : Computable₂ (fun a m : ℕ ↦ decide (a.unpair.2 < m)) :=
    Computable₂.mk (primrec_decide_lt.to_comp.comp
      (Computable.pair (computable_unpair_snd.comp Computable.fst) Computable.snd))
  have hcc : Partrec (fun s : ℕ × (ℕ × Bool) ↦
      cancelCond Φ patchCode R (ofNat Code s.1.unpair.1) s.1.unpair.2 s.2.1) :=
    (partrec_cancelCond_nat Φ hpatch hR).comp Computable.fst (Computable.fst.comp Computable.snd)
  have hor : Computable₂ (fun (s : ℕ × (ℕ × Bool)) (cur : Bool) ↦ s.2.2 || cur) :=
    Computable₂.mk ((Computable.cond (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable.const true) Computable.snd).of_eq fun s ↦ by cases s.1.2.2 <;> rfl)
  refine partrec_nat_rec_ite_nat hc (Partrec.map hcc hor)
    (fun _ ↦ rfl)
    (fun a m ↦ by simp only [anyCancelBefore, decide_eq_true_eq])
    (fun a m hcm ↦ ?_)
  have hnot : ¬ a.unpair.2 < m := by simpa [decide_eq_false_iff_not] using hcm
  cases m with
  | zero => rfl
  | succ m' => simp [anyCancelBefore, show ¬ a.unpair.2 < m' by omega]

private lemma dom_anyCancelBefore (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {patchCode : Code → List ℕ → Code}
    (hpatch_eval : ∀ c T x, (patchCode c T).eval x =
      if h : x < T.length then Part.some T[x] else c.eval x)
    (R : ℕ → ℕ → ℕ) {e : Code} {j m : ℕ}
    (hdom : ∀ y, j < y → y < m → ((e.curry (j + 1)).eval y).Dom) :
    (anyCancelBefore Φ patchCode R e j m).Dom := by
  induction m with
  | zero => simp [anyCancelBefore]
  | succ m ih =>
    simp only [anyCancelBefore]
    split_ifs with hjm
    · simp only [Part.bind_dom]
      exact ⟨ih (fun y hy1 hy2 ↦ hdom y hy1 (Nat.lt_succ_of_lt hy2)),
        Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ (Part.get_mem
          (dom_cancelCond Φ hpatch_eval R (hdom m hjm (Nat.lt_succ_self m))))⟩⟩
    · simp

private lemma false_mem_anyCancelBefore_iff (Φ : Code → ℕ →. ℕ)
    {patchCode : Code → List ℕ → Code} {R : ℕ → ℕ → ℕ} {e : Code} {j m : ℕ}
    (hdom : ∀ y, j < y → y < m → (cancelCond Φ patchCode R e j y).Dom) :
    false ∈ anyCancelBefore Φ patchCode R e j m ↔
      ∀ y, j < y → y < m → false ∈ cancelCond Φ patchCode R e j y := by
  induction m with
  | zero => simp [anyCancelBefore]
  | succ m ih =>
    simp only [anyCancelBefore]
    split_ifs with hjm
    · simp only [Part.mem_bind_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨prev, hprev, cur, hcur, hor⟩ y hy1 hy2
        have hp : prev = false := by cases prev <;> simp_all
        have hc : cur = false := by cases cur <;> simp_all
        subst hp; subst hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy2 with hlt | rfl
        · exact (ih (fun z hz1 hz2 ↦ hdom z hz1 (Nat.lt_succ_of_lt hz2))).mp hprev y hy1 hlt
        · exact hcur
      · intro hall
        exact ⟨false, (ih (fun z hz1 hz2 ↦ hdom z hz1 (Nat.lt_succ_of_lt hz2))).mpr
          (fun y hy1 hy2 ↦ hall y hy1 (Nat.lt_succ_of_lt hy2)),
          false, hall m hjm (Nat.lt_succ_self m), rfl⟩
    · exact ⟨fun _ y hy1 hy2 ↦ by omega, fun _ ↦ Part.mem_some false⟩

/-- Whether program `j` is cancelled for the first time at stage `x`. -/
private noncomputable def cancelledAt (Φ : Code → ℕ →. ℕ) (patchCode : Code → List ℕ → Code)
    (R : ℕ → ℕ → ℕ) (e : Code) (j x : ℕ) : Part Bool :=
  (anyCancelBefore Φ patchCode R e j x).bind fun prev ↦
    (cancelCond Φ patchCode R e j x).map (fun cur ↦ !prev && cur)

private lemma partrec_cancelledAt_nat (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {patchCode : Code → List ℕ → Code} (hpatch : Computable₂ patchCode)
    {R : ℕ → ℕ → ℕ} (hR : Computable₂ R) :
    Partrec₂ (fun a x : ℕ ↦ cancelledAt Φ patchCode R (ofNat Code a.unpair.1) a.unpair.2 x) := by
  have hcc : Partrec (fun r : (ℕ × ℕ) × Bool ↦
      cancelCond Φ patchCode R (ofNat Code r.1.1.unpair.1) r.1.1.unpair.2 r.1.2) :=
    (partrec_cancelCond_nat Φ hpatch hR).comp
      (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)
  have hcomb : Computable₂ (fun (r : (ℕ × ℕ) × Bool) (cur : Bool) ↦ !r.2 && cur) :=
    Computable₂.mk ((Computable.cond (Computable.snd.comp Computable.fst)
      (Computable.const false) Computable.snd).of_eq fun s ↦ by cases s.1.2 <;> rfl)
  exact Partrec.bind (partrec_anyCancelBefore_nat Φ hpatch hR) (Partrec.map hcc hcomb)

/-- Diagonalization term for index `j` at stage `x`. -/
private noncomputable def diagTerm (Φ : Code → ℕ →. ℕ) (patchCode : Code → List ℕ → Code)
    (R : ℕ → ℕ → ℕ) (e : Code) (j x : ℕ) : Part ℕ :=
  (cancelledAt Φ patchCode R e j x).bind fun b ↦
    if b then (ofNat Code j).eval x else Part.some 0

private lemma partrec_diagTerm_nat (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {patchCode : Code → List ℕ → Code} (hpatch : Computable₂ patchCode)
    {R : ℕ → ℕ → ℕ} (hR : Computable₂ R) :
    Partrec₂ (fun a x : ℕ ↦ diagTerm Φ patchCode R (ofNat Code a.unpair.1) a.unpair.2 x) := by
  refine Partrec.bind (partrec_cancelledAt_nat Φ hpatch hR) ?_
  exact partrec_ite_left Computable.snd
    (Code.eval_part.comp
      ((Computable.ofNat Code).comp
        (computable_unpair_snd.comp (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.fst))
    (Computable.const 0)

/-- Sum of `diagTerm` over `j ∈ [k, m)` at stage `x`. -/
private noncomputable def diagSum (Φ : Code → ℕ →. ℕ) (patchCode : Code → List ℕ → Code)
    (R : ℕ → ℕ → ℕ) (e : Code) (k x : ℕ) : ℕ →. ℕ
  | 0 => Part.some 0
  | m + 1 =>
    if k ≤ m then
      (diagSum Φ patchCode R e k x m).bind fun s ↦
        (diagTerm Φ patchCode R e m x).map (fun t ↦ s + t)
    else Part.some 0

private lemma partrec_diagSum_nat (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {patchCode : Code → List ℕ → Code} (hpatch : Computable₂ patchCode)
    {R : ℕ → ℕ → ℕ} (hR : Computable₂ R) :
    Partrec₂ (fun a m : ℕ ↦
      diagSum Φ patchCode R (ofNat Code a.unpair.1) a.unpair.2.unpair.1 a.unpair.2.unpair.2 m) := by
  have hc : Computable₂ (fun a m : ℕ ↦ decide (a.unpair.2.unpair.1 ≤ m)) := by
    have h1 : Primrec (fun p : ℕ × ℕ ↦ p.1.unpair.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
    exact Computable₂.mk (PrimrecPred.decide (Primrec.nat_le.comp h1 Primrec.snd)).to_comp
  have hdt : Partrec (fun s : ℕ × (ℕ × ℕ) ↦
      diagTerm Φ patchCode R (ofNat Code s.1.unpair.1) s.2.1 s.1.unpair.2.unpair.2) :=
    ((partrec_diagTerm_nat Φ hpatch hR).comp
      (computable_natPair.comp (computable_unpair_fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (computable_unpair_snd.comp (computable_unpair_snd.comp Computable.fst))).of_eq
      fun s ↦ by simp only [Nat.unpair_pair]
  have hadd : Computable₂ (fun (s : ℕ × (ℕ × ℕ)) (t : ℕ) ↦ s.2.2 + t) :=
    Computable₂.mk (Primrec.nat_add.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)
  refine partrec_nat_rec_ite_nat hc (Partrec.map hdt hadd)
    (fun _ ↦ rfl)
    (fun a m ↦ by simp only [diagSum, decide_eq_true_eq])
    (fun a m hcm ↦ ?_)
  have hnot : ¬ a.unpair.2.unpair.1 ≤ m := by simpa [decide_eq_false_iff_not] using hcm
  cases m with
  | zero => rfl
  | succ m' => simp [diagSum, show ¬ a.unpair.2.unpair.1 ≤ m' by omega]

private lemma diagSum_le_of_mem (Φ : Code → ℕ →. ℕ) {patchCode : Code → List ℕ → Code}
    {R : ℕ → ℕ → ℕ} {e : Code} {k x m j t s : ℕ}
    (hkj : k ≤ j) (hjm : j < m)
    (ht : t ∈ diagTerm Φ patchCode R e j x)
    (hs : s ∈ diagSum Φ patchCode R e k x m) : t ≤ s := by
  induction m generalizing s with
  | zero => exact absurd hjm (Nat.not_lt_zero _)
  | succ m ih =>
    have hkm : k ≤ m := by omega
    simp only [diagSum, hkm, ↓reduceIte, Part.mem_bind_iff, Part.mem_map_iff] at hs
    rcases hs with ⟨s', hs', t', ht', rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | rfl
    · exact le_trans (ih hlt hs') (Nat.le_add_right _ _)
    · rw [Part.mem_unique ht ht']; exact Nat.le_add_left _ _

private lemma diagSum_eq_of_zero_prefix (Φ : Code → ℕ →. ℕ) {patchCode : Code → List ℕ → Code}
    {R : ℕ → ℕ → ℕ} {e : Code} {k x m : ℕ}
    (hzero : ∀ j < k, diagTerm Φ patchCode R e j x = Part.some 0) :
    diagSum Φ patchCode R e 0 x m = diagSum Φ patchCode R e k x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [diagSum, Nat.zero_le, ↓reduceIte, ih]
    by_cases hkm : k ≤ m
    · simp [hkm]
    · have hz : diagSum Φ patchCode R e k x m = Part.some 0 := by
        cases m with
        | zero => rfl
        | succ m' => simp [diagSum, show ¬ k ≤ m' by omega]
      rw [hz, hzero m (Nat.lt_of_not_le hkm)]; simp [hkm]

/-- **Blum's Speedup Theorem** for any `Computability.IsBlumMeasure Φ` on `Code`:
for every total computable speedup factor `r : ℕ → ℕ → ℕ`, there exists a total computable
function `f : ℕ → ℕ` such that every program `c` computing `f` is outperformed almost
everywhere by another program `c'` computing `f` by a factor of `r`. -/
theorem blum_speedup (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {r : ℕ → ℕ → ℕ} (hr : Computable₂ r) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ c : Code, (∀ x, f x ∈ c.eval x) →
        ∃ c' : Code, (∀ x, f x ∈ c'.eval x) ∧
          ∃ N : ℕ, ∀ x ≥ N, ∀ u ∈ Φ c x, ∀ v ∈ Φ c' x, r x v < u := by
  let R := speedupBound r
  have hR_comp : Computable₂ R := computable₂_speedupBound hr
  obtain ⟨patchCode, hpatch_comp, hpatch_eval⟩ := exists_patchCode
  let G : Code → ℕ →. ℕ := fun e p ↦
    if p.unpair.2 < p.unpair.1 then Part.some 0
    else (diagSum Φ patchCode R e p.unpair.1 p.unpair.2 p.unpair.2).map (· + 1)
  have hG : Partrec₂ G := by
    have hcond : Computable (fun q : Code × ℕ ↦ decide (q.2.unpair.2 < q.2.unpair.1)) :=
      primrec_decide_lt.to_comp.comp
        (Computable.pair (computable_unpair_snd.comp Computable.snd)
          (computable_unpair_fst.comp Computable.snd))
    have hds : Partrec (fun q : Code × ℕ ↦
        diagSum Φ patchCode R q.1 q.2.unpair.1 q.2.unpair.2 q.2.unpair.2) :=
      ((partrec_diagSum_nat Φ hpatch_comp hR_comp).comp
        (computable_natPair.comp (Computable.encode.comp Computable.fst) Computable.snd)
        (computable_unpair_snd.comp Computable.snd)).of_eq fun q ↦ by
          simp [Denumerable.ofNat_encode]
    have hsucc : Computable₂ (fun (_ : Code × ℕ) (n : ℕ) ↦ n + 1) :=
      Computable₂.mk (Computable.succ.comp Computable.snd)
    refine (partrec_ite_right hcond (Computable.const 0) (Partrec.map hds hsucc)).of_eq fun q ↦ ?_
    by_cases h : q.2.unpair.2 < q.2.unpair.1 <;> simp [G, h]
  obtain ⟨e, he⟩ := Code.fixed_point₂ hG
  let P : ℕ → Code := fun k ↦ e.curry k
  have hP_eval : ∀ k x, (P k).eval x =
      if x < k then Part.some 0 else (diagSum Φ patchCode R e k x x).map (· + 1) := by
    intro k x; simp [P, Code.eval_curry, he, G]
  have hTotal_aux : ∀ d k x, x - k = d → ((P k).eval x).Dom := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k x hxk
      rw [hP_eval]
      split_ifs with hlt
      · exact Part.some_dom 0
      · have hdom_cc : ∀ j, k ≤ j → j < x → ∀ y, j < y → y ≤ x → ((P (j + 1)).eval y).Dom :=
          fun j hkj _ y hjy hyx ↦ ih (y - (j + 1)) (by omega) (j + 1) y rfl
        have hdom_sum : ∀ m ≤ x, (diagSum Φ patchCode R e k x m).Dom := by
          intro m hm
          induction m with
          | zero => simp [diagSum]
          | succ m ihm =>
            simp only [diagSum]
            split_ifs with hkm
            · simp only [Part.bind_dom]
              refine ⟨ihm (Nat.le_of_succ_le hm), Part.dom_iff_mem.mpr ⟨_, Part.mem_map _
                (Part.get_mem ?_)⟩⟩
              have hdom_ab := dom_anyCancelBefore Φ hpatch_eval R
                (fun y hy1 hy2 ↦ hdom_cc m hkm hm y hy1 (Nat.le_of_lt hy2))
              have hdom_c := dom_cancelCond Φ hpatch_eval R (hdom_cc m hkm hm x hm le_rfl)
              have hdom_ca : (cancelledAt Φ patchCode R e m x).Dom :=
                Part.dom_iff_mem.mpr ⟨_, Part.mem_bind (Part.get_mem hdom_ab)
                  (Part.mem_map _ (Part.get_mem hdom_c))⟩
              simp only [diagTerm, Part.bind_dom]
              refine ⟨hdom_ca, ?_⟩
              split_ifs with hb
              · have htrue : true ∈ cancelledAt Φ patchCode R e m x := by
                  rw [← hb]; exact Part.get_mem hdom_ca
                simp only [cancelledAt, Part.mem_bind_iff, Part.mem_map_iff] at htrue
                rcases htrue with ⟨_, _, cur, hcur, hbool⟩
                have hcur_t : cur = true := by cases cur <;> simp_all
                subst hcur_t
                simp only [cancelCond, Part.mem_map_iff] at hcur
                rcases hcur with ⟨M, _, his⟩
                rcases Computability.costWithin_isSome_iff.mp his with ⟨u, _, hu⟩
                exact (Computability.IsBlumMeasure.dom_iff (Φ := Φ) (ofNat Code m) x).mp
                  (Part.dom_iff_mem.mpr ⟨u, hu⟩)
              · exact Part.some_dom 0
            · exact Part.some_dom 0
        exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ (Part.get_mem (hdom_sum x le_rfl))⟩
  have hTotal : ∀ k x, ((P k).eval x).Dom := fun k x ↦ hTotal_aux (x - k) k x rfl
  have hdom_cc_all : ∀ j y, (cancelCond Φ patchCode R e j y).Dom :=
    fun j y ↦ dom_cancelCond Φ hpatch_eval R (hTotal (j + 1) y)
  have hdom_ab_all : ∀ j m, (anyCancelBefore Φ patchCode R e j m).Dom :=
    fun j m ↦ dom_anyCancelBefore Φ hpatch_eval R (fun y _ _ ↦ hTotal (j + 1) y)
  have hdom_ca_all : ∀ j x, (cancelledAt Φ patchCode R e j x).Dom := fun j x ↦
    Part.dom_iff_mem.mpr ⟨_, Part.mem_bind (Part.get_mem (hdom_ab_all j x))
      (Part.mem_map _ (Part.get_mem (hdom_cc_all j x)))⟩
  have hCancel_unique : ∀ j x₁ x₂, j < x₁ → j < x₂ →
      true ∈ cancelledAt Φ patchCode R e j x₁ →
      true ∈ cancelledAt Φ patchCode R e j x₂ → x₁ = x₂ := by
    intro j x₁ x₂ hx₁ hx₂ h1 h2
    by_contra hne
    have haux : ∀ a b, j < a → a < b → true ∈ cancelledAt Φ patchCode R e j a →
        true ∈ cancelledAt Φ patchCode R e j b → False := by
      intro a b hja hab ha hb
      simp only [cancelledAt, Part.mem_bind_iff, Part.mem_map_iff] at ha hb
      rcases ha with ⟨_, _, ca, hca, hba⟩
      rcases hb with ⟨pb, hpb, _, _, hbb⟩
      have hcat : ca = true := by cases ca <;> simp_all
      have hpbf : pb = false := by cases pb <;> simp_all
      subst hcat; subst hpbf
      exact Bool.false_ne_true (Part.mem_unique
        ((false_mem_anyCancelBefore_iff Φ (fun y _ _ ↦ hdom_cc_all j y)).mp hpb a hja hab) hca)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux x₁ x₂ hx₁ hlt h1 h2
    · exact haux x₂ x₁ hx₂ hgt h2 h1
  let f : ℕ → ℕ := fun x ↦ ((P 0).eval x).get (hTotal 0 x)
  have hf_mem : ∀ x, f x ∈ (P 0).eval x := fun x ↦ Part.get_mem (hTotal 0 x)
  refine ⟨f, (Code.eval_part.comp (Computable.const (P 0)) Computable.id).of_eq_tot hf_mem,
    fun c hc ↦ ?_⟩
  let j : ℕ := encode c
  have hj_never : ∀ x > j, false ∈ cancelledAt Φ patchCode R e j x := by
    intro x hxj
    have hmem_b := Part.get_mem (hdom_ca_all j x)
    cases hval : (cancelledAt Φ patchCode R e j x).get (hdom_ca_all j x) with
    | false => rwa [hval] at hmem_b
    | true =>
      exfalso; rw [hval] at hmem_b
      have hfx : f x ∈ (P 0).eval x := hf_mem x
      rw [hP_eval] at hfx
      simp only [Nat.not_lt_zero, ↓reduceIte, Part.mem_map_iff] at hfx
      rcases hfx with ⟨s, hs, hfx_eq⟩
      have hdt : f x ∈ diagTerm Φ patchCode R e j x := by
        simp only [diagTerm, Part.mem_bind_iff]
        exact ⟨true, hmem_b, by simpa [j, Denumerable.ofNat_encode] using hc x⟩
      have hle : f x ≤ s := diagSum_le_of_mem Φ (Nat.zero_le j) hxj hdt hs
      omega
  have hj_cond_false : ∀ x > j, false ∈ cancelCond Φ patchCode R e j x := by
    intro x hxj
    by_contra hnotf
    have hex : ∃ y, j < y ∧ true ∈ cancelCond Φ patchCode R e j y := by
      refine ⟨x, hxj, ?_⟩
      have hm := Part.get_mem (hdom_cc_all j x)
      cases hv : (cancelCond Φ patchCode R e j x).get (hdom_cc_all j x) with
      | true => rwa [hv] at hm
      | false => rw [hv] at hm; exact absurd hm hnotf
    classical
    let y₀ := Nat.find hex
    have hy₀ := Nat.find_spec hex
    have hab_f := (false_mem_anyCancelBefore_iff Φ (fun y _ _ ↦ hdom_cc_all j y)).mpr
      fun y hjy hyy₀ ↦ by
        have hnot := Nat.find_min hex hyy₀
        have hm := Part.get_mem (hdom_cc_all j y)
        cases hv : (cancelCond Φ patchCode R e j y).get (hdom_cc_all j y) with
        | false => rwa [hv] at hm
        | true => rw [hv] at hm; exact absurd ⟨hjy, hm⟩ hnot
    have hca_t : true ∈ cancelledAt Φ patchCode R e j y₀ := by
      simp only [cancelledAt, Part.mem_bind_iff, Part.mem_map_iff]
      exact ⟨false, hab_f, true, hy₀.2, rfl⟩
    exact Bool.false_ne_true (Part.mem_unique (hj_never y₀ hy₀.1) hca_t)
  have hex_x₀ : ∃ x₀ : ℕ, j < x₀ ∧
      ∀ i ≤ j, ∀ x ≥ x₀, false ∈ cancelledAt Φ patchCode R e i x := by
    have hbound : ∀ m : ℕ, ∃ B : ℕ,
        ∀ i < m, ∀ x ≥ B, i < x → false ∈ cancelledAt Φ patchCode R e i x := by
      intro m
      induction m with
      | zero => exact ⟨0, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      | succ m ih =>
        rcases ih with ⟨B, hB⟩
        by_cases hexm : ∃ x > m, true ∈ cancelledAt Φ patchCode R e m x
        · rcases hexm with ⟨xm, hxm, htrue⟩
          refine ⟨max B (xm + 1), fun i hi x hx hix ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hB i hlt x (le_trans (le_max_left _ _) hx) hix
          · have hmem := Part.get_mem (hdom_ca_all i x)
            cases hv : (cancelledAt Φ patchCode R e i x).get (hdom_ca_all i x) with
            | false => rwa [hv] at hmem
            | true =>
              rw [hv] at hmem
              have := hCancel_unique i xm x hxm hix htrue hmem
              have := le_trans (le_max_right B (xm + 1)) hx
              omega
        · push Not at hexm
          refine ⟨B, fun i hi x hx hix ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hB i hlt x hx hix
          · have hmem := Part.get_mem (hdom_ca_all i x)
            cases hv : (cancelledAt Φ patchCode R e i x).get (hdom_ca_all i x) with
            | false => rwa [hv] at hmem
            | true => rw [hv] at hmem; exact absurd hmem (hexm x hix)
    obtain ⟨B, hB⟩ := hbound (j + 1)
    refine ⟨max B (j + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _),
      fun i hij x hx ↦ hB i (Nat.lt_succ_of_le hij) x (le_trans (le_max_left _ _) hx)
        (by have := le_trans (le_max_right B (j + 1)) hx; omega)⟩
  obtain ⟨x₀, hx₀_gt, hx₀_none⟩ := hex_x₀
  let T : List ℕ := (List.range x₀).map f
  let c' : Code := patchCode (P (j + 1)) T
  have hc'_eval : ∀ x, f x ∈ c'.eval x := by
    intro x
    simp only [c', hpatch_eval]
    by_cases hx : x < T.length
    · simp only [hx, ↓reduceDIte]; simp [T]
    · simp only [hx, ↓reduceDIte]
      have hge : x₀ ≤ x := Nat.le_of_not_lt (by simpa [T] using hx)
      have hzero : ∀ i < j + 1, diagTerm Φ patchCode R e i x = Part.some 0 := fun i hi ↦ by
        simp [diagTerm, Part.eq_some_iff.mpr (hx₀_none i (Nat.le_of_lt_succ hi) x hge)]
      have hpeq : (P (j + 1)).eval x = (P 0).eval x := by
        rw [hP_eval, hP_eval]
        simp [show ¬ x < j + 1 by omega, diagSum_eq_of_zero_prefix Φ hzero]
      rw [hpeq]; exact hf_mem x
  refine ⟨c', hc'_eval, max (j + 1) (encode T), fun x hx u hu v hv ↦ ?_⟩
  have hxj : j < x := by have := le_trans (le_max_left (j + 1) (encode T)) hx; omega
  have hxT : encode T < x + 1 :=
    Nat.lt_succ_of_le (le_trans (le_max_right (j + 1) (encode T)) hx)
  have hcc_f := hj_cond_false x hxj
  simp only [cancelCond, Part.mem_map_iff] at hcc_f
  rcases hcc_f with ⟨M, hM, his_f⟩
  have hvM : v ≤ M := le_of_mem_maxPatchedCost Φ hxT hM hv
  have hu_gt : R x M < u := by
    by_contra hle
    have his_t : (Computability.costWithin Φ ((ofNat Code j, x), R x M)).isSome = true :=
      Computability.costWithin_isSome_iff.mpr
        ⟨u, Nat.le_of_not_lt hle, by simpa [j, Denumerable.ofNat_encode] using hu⟩
    exact Bool.false_ne_true (his_f.symm.trans his_t)
  exact lt_of_lt_of_le (lt_speedupBound r x v)
    (le_trans (speedupBound_mono r x hvM) (Nat.le_of_lt hu_gt))

/-- Blum's Speedup Theorem transported via Rogers's Isomorphism Theorem to any acceptable unary
numbering `φ` and any abstract Blum complexity measure `IsBlumComplexityMeasure φ Φ`. -/
theorem blum_speedup_of_isBlumComplexityMeasure {φ Φ : ℕ → ℕ →. ℕ}
    (hφ : PaperLib.Computability.IsAcceptableNumbering 1 (fun e v ↦ φ e (v 0)))
    (hΦ : IsBlumComplexityMeasure φ Φ) {r : ℕ → ℕ → ℕ} (hr : Computable₂ r) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ i : ℕ, (∀ x, f x ∈ φ i x) →
        ∃ i' : ℕ, (∀ x, f x ∈ φ i' x) ∧
          ∃ N : ℕ, ∀ x ≥ N, ∀ u ∈ Φ i x, ∀ v ∈ Φ i' x, r x v < u := by
  obtain ⟨σ, hσ_comp, hσ_eq⟩ :=
    rogersTheorem_unary_acceptableNumberings_compIso isAcceptableNumbering_unaryCodeNumbering hφ
  let Ψ : Code → ℕ →. ℕ := fun c x ↦ Φ (σ (encode c)) x
  have hΨ : Computability.IsBlumMeasure Ψ := by
    rw [isBlumMeasure_iff_isBlumComplexityMeasure]
    have htrans := hΦ.comp_equiv hσ_comp hσ_eq
    have hfun : (fun e x ↦ Φ (σ (encode (ofNat Code e))) x) = (fun e ↦ Φ (σ e)) := by
      funext e x; simp [Denumerable.encode_ofNat]
    simpa only [Ψ, hfun] using htrans
  obtain ⟨f, hf_comp, hspeed⟩ := blum_speedup Ψ hr
  refine ⟨f, hf_comp, fun i hi ↦ ?_⟩
  let c : Code := ofNat Code (σ.symm i)
  have hc : ∀ x, f x ∈ c.eval x := fun x ↦ by
    have heq := congrFun (hσ_eq (σ.symm i)) x
    have hi' : f x ∈ φ (σ (σ.symm i)) x := by simpa using hi x
    simpa [c, heq] using hi'
  obtain ⟨c', hc', N, hN⟩ := hspeed c hc
  refine ⟨σ (encode c'), fun x ↦ ?_, N, fun x hx u hu v hv ↦ ?_⟩
  · have heq := congrFun (hσ_eq (encode c')) x
    have hc'' : f x ∈ (ofNat Code (encode c')).eval x := by
      simpa [Denumerable.ofNat_encode] using hc' x
    rw [← heq]; exact hc''
  · exact hN x hx u (by simpa [Ψ, c, Denumerable.encode_ofNat] using hu) v hv

/-- **Blum's Compression Theorem** (via McCreight–Meyer honesty): every Blum measure `Φ`
admits a computable monotone compression function `g : ℕ → ℕ → ℕ` such that for every total
program `c`, both the predicate and function complexity classes strictly expand from
`codeCost Φ c hc` to `x ↦ g x (codeCost Φ c hc x)`. -/
theorem blum_compression (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ] :
    ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → g x₁ y₁ ≤ g x₂ y₂) ∧
      ∀ (c : Code) (hc : ∀ x, (c.eval x).Dom),
        Computability.predComplexityClass Φ (Computability.codeCost Φ c hc) ⊂
          Computability.predComplexityClass Φ (fun x ↦ g x (Computability.codeCost Φ c hc x)) ∧
        Computability.complexityClass Φ (Computability.codeCost Φ c hc) ⊂
          Computability.complexityClass Φ (fun x ↦ g x (Computability.codeCost Φ c hc x)) := by
  let g : ℕ → ℕ → ℕ := fun x y ↦
    Computability.hierarchyEnvelope Φ x (max y (Computability.honestyEnvelope Φ x y))
  have hg_comp : Computable₂ g :=
    (Computability.computable₂_hierarchyEnvelope Φ).comp₂ Computable.fst.to₂
      (computable_max.comp₂ Computable.snd.to₂ (Computability.computable₂_honestyEnvelope Φ))
  have hg_mono : ∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → g x₁ y₁ ≤ g x₂ y₂ :=
    fun _ _ _ _ hx hy ↦ Computability.hierarchyEnvelope_mono hx
      (max_le_max hy (Computability.honestyEnvelope_mono hx hy))
  refine ⟨g, hg_comp, hg_mono, fun c hc ↦ ?_⟩
  have hhon := Computability.isHonestIn_codeCost Φ c hc
  exact ⟨Computability.predComplexityClass_ssubset_of_isHonestIn Φ hhon,
    Computability.complexityClass_ssubset_of_isHonestIn Φ hhon⟩

/-- **Borodin's Gap Theorem**: for any computable non-decreasing gap `r` (`∀ y, y ≤ r y`) and
computable lower bound `b`, there is a computable time bound `t ≥ b` with no new functions or
predicates between complexity bounds `t` and `r ∘ t`. -/
theorem borodin_gap (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ]
    {r b : ℕ → ℕ} (hr_comp : Computable r) (hr_le : ∀ y, y ≤ r y) (hb_comp : Computable b) :
    ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, b x ≤ t x) ∧
      Computability.complexityClass Φ t = Computability.complexityClass Φ (r ∘ t) ∧
      Computability.predComplexityClass Φ t = Computability.predComplexityClass Φ (r ∘ t) := by
  obtain ⟨t, ht_comp, ht_ge, _, hfc, hpc⟩ :=
    Computability.exists_computable_borodin_gap Φ hr_comp hr_le hb_comp
  exact ⟨t, ht_comp, ht_ge, hfc, hpc⟩

/-- **Blum Complexity Trilogy** (Compression, Borodin Gap, and Blum Speedup) for any
`Computability.IsBlumMeasure Φ`. -/
theorem blumCompression_borodinGap_speedup (Φ : Code → ℕ →. ℕ) [Computability.IsBlumMeasure Φ] :
    (∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → g x₁ y₁ ≤ g x₂ y₂) ∧
      ∀ (c : Code) (hc : ∀ x, (c.eval x).Dom),
        Computability.predComplexityClass Φ (Computability.codeCost Φ c hc) ⊂
          Computability.predComplexityClass Φ (fun x ↦ g x (Computability.codeCost Φ c hc x)) ∧
        Computability.complexityClass Φ (Computability.codeCost Φ c hc) ⊂
          Computability.complexityClass Φ (fun x ↦ g x (Computability.codeCost Φ c hc x))) ∧
    (∀ {r b : ℕ → ℕ}, Computable r → (∀ y, y ≤ r y) → Computable b →
      ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, b x ≤ t x) ∧
        Computability.complexityClass Φ t = Computability.complexityClass Φ (r ∘ t) ∧
        Computability.predComplexityClass Φ t = Computability.predComplexityClass Φ (r ∘ t)) ∧
    (∀ {r : ℕ → ℕ → ℕ}, Computable₂ r →
      ∃ f : ℕ → ℕ, Computable f ∧
        ∀ c : Code, (∀ x, f x ∈ c.eval x) →
          ∃ c' : Code, (∀ x, f x ∈ c'.eval x) ∧
            ∃ N : ℕ, ∀ x ≥ N, ∀ u ∈ Φ c x, ∀ v ∈ Φ c' x, r x v < u) :=
  ⟨blum_compression Φ, fun hr hle hb ↦ borodin_gap Φ hr hle hb, fun hr ↦ blum_speedup Φ hr⟩

/-! ## Section 4: Dekker's Hypersimple Theorem -/

/-- **Dekker's Theorem (set form)**: every noncomputable computably enumerable set `B ⊆ ℕ` is
Turing-equivalent to a hypersimple set `A ⊆ ℕ` (constructed as Dekker's deficiency set). -/
theorem dekker_exists_hypersimple_turingEquivalent {B : Set ℕ}
    (hB : REPred (· ∈ B)) (hnc : ¬ ComputablePred (· ∈ B)) :
    ∃ A : Set ℕ, A.Hypersimple ∧ ¬ ComputablePred (· ∈ A) ∧
      A.oracle ≡ᵀ B.oracle ∧ TuringDegree.ofSet A = TuringDegree.ofSet B := by
  have hBinf : B.Infinite := Set.Infinite.of_not_computablePred hnc
  obtain ⟨f, hf_comp, hf_inj, hf_range⟩ :=
    Set.Infinite.exists_injective_computable_range_eq hBinf hB
  have hnc_range : ¬ ComputablePred (· ∈ Set.range f) := by rwa [hf_range]
  have hhs := TauCeti.hypersimple_dekkerDeficiency hf_comp hf_inj hnc_range
  have hequiv : (TauCeti.dekkerDeficiency f).oracle ≡ᵀ B.oracle := by
    rw [← hf_range]
    exact TauCeti.turingEquivalent_dekkerDeficiency_range hf_comp hf_inj
  exact ⟨TauCeti.dekkerDeficiency f, hhs, hhs.not_computablePred, hequiv,
    TuringDegree.ofSet_eq_ofSet_iff.mpr hequiv⟩

/-- **Dekker's Theorem (degree form)**: every nonzero computably enumerable Turing degree
contains a hypersimple set. -/
theorem dekker_hypersimple_inEveryNonzeroCEDegree {d : TuringDegree}
    (hd : d.IsCE) (hbot : d ≠ ⊥) :
    ∃ A : Set ℕ, A.Hypersimple ∧ TuringDegree.ofSet A = d := by
  obtain ⟨B, hB_re, hB_deg⟩ := TuringDegree.isCE_iff.mp hd
  have hnc : ¬ ComputablePred (· ∈ B) := fun hcomp ↦
    hbot (by rw [← hB_deg, TuringDegree.ofSet_eq_bot_iff]; exact hcomp)
  obtain ⟨A, hA_hs, _, _, hA_deg⟩ := dekker_exists_hypersimple_turingEquivalent hB_re hnc
  exact ⟨A, hA_hs, hA_deg.trans hB_deg⟩

/-- Strengthened degree form of Dekker's Theorem also recording noncomputability of the
hypersimple representative `A`. -/
theorem dekker_hypersimple_not_computablePred_inEveryNonzeroCEDegree {d : TuringDegree}
    (hd : d.IsCE) (hbot : d ≠ ⊥) :
    ∃ A : Set ℕ, A.Hypersimple ∧ ¬ ComputablePred (· ∈ A) ∧ TuringDegree.ofSet A = d := by
  obtain ⟨A, hA_hs, hA_deg⟩ := dekker_hypersimple_inEveryNonzeroCEDegree hd hbot
  exact ⟨A, hA_hs, hA_hs.not_computablePred, hA_deg⟩

/-- Concrete witness for Dekker's Theorem at the halting Turing degree `0'`: there exists a
noncomputable hypersimple set whose Turing degree is `TuringDegree.halting`. -/
theorem exists_hypersimple_ofSet_eq_halting :
    ∃ A : Set ℕ, A.Hypersimple ∧ ¬ ComputablePred (· ∈ A) ∧
      TuringDegree.ofSet A = TuringDegree.halting :=
  dekker_hypersimple_not_computablePred_inEveryNonzeroCEDegree
    TuringDegree.isCE_halting TuringDegree.halting_ne_bot

end PaperLib.Computability.Partrec
