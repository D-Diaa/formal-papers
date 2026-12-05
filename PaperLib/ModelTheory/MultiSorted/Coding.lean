module

public import PaperLib.ModelTheory.MultiSorted.Syntax
public import Mathlib.Computability.Primrec.List

/-!
# Effective Multi-Sorted First-Order Gödel Coding

Equips effective multi-sorted first-order languages (`EffectiveMSLanguage`) over a `Primcodable`
sort type with canonical primitive recursive Gödel encodings (`Primcodable`) of closed
(free-variable-free) multi-sorted terms, bounded formulas, and sentences (`L.MSSentence`).

## Main declarations

- `FirstOrder.MSLanguage.primrec_of_eq_none_of_ge`: primitive recursiveness of finitely supported
  option-valued functions on `ℕ`.
- `FirstOrder.MSLanguage.EffectiveMSLanguage`, `EffectiveMSLanguage.ofBounded`,
  `instEffectiveMSLanguageEmpty`: effective multi-sorted language interface, finite-bound
  constructor, and instance for the empty language.
- `FirstOrder.MSLanguage.finOptionSequence`, `FirstOrder.MSLanguage.BVar.toNat`: dependent
  `Fin`-tuple option sequencing and de Bruijn index extraction.
- `FirstOrder.MSLanguage.MSTerm.encodeClosed`, `MSTerm.decodeClosed`,
  `MSTerm.decodeClosed_encodeClosed`: Gödel encoding and decoding of closed terms.
- `FirstOrder.MSLanguage.MSBoundedFormula.encodeClosed`, `MSBoundedFormula.decodeClosed`,
  `MSBoundedFormula.decodeClosed_encodeClosed`, `MSBoundedFormula.instPrimcodableClosed`:
  Gödel encoding, decoding, and `Primcodable` instance on closed bounded formulas and sentences.
-/

public section

namespace FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

/-- Primitive recursiveness of any option-valued function on `ℕ` vanishing above a finite bound. -/
lemma primrec_of_eq_none_of_ge {α : Type*} [Primcodable α] (f : ℕ → Option α) (N : ℕ)
    (hN : ∀ k, N ≤ k → f k = none) : Primrec f := by
  let l : List (Option α) := (List.range N).map f
  refine (Primrec.option_bind (Primrec.list_getElem?₁ l) Primrec₂.right).of_eq fun k ↦ ?_
  by_cases hk : k < N
  · simp [l, hk]
  · have hlen : l.length ≤ k := by simp [l]; omega
    rw [List.getElem?_eq_none hlen, Option.bind_none]
    exact (hN k (Nat.le_of_not_lt hk)).symm

/-- Typeclass equipping a multi-sorted language `L` over a `Primcodable` sort type `S` with
primitive recursive symbol coding and signature recovery. -/
class EffectiveMSLanguage (S : Type) [Primcodable S] [DecidableEq S]
    (L : MSLanguage.{0, 0, 0} S) where
  /-- Encodes a function symbol of `L` as a natural number. -/
  encodeFunc : ∀ {n : ℕ} {σ : Fin n → S} {s : S}, L.Functions n σ s → ℕ
  /-- Decodes a natural number back to a typed function symbol of `L`, if valid. -/
  decodeFunc : ℕ → Option (Σ (n : ℕ) (σ : Fin n → S) (s : S), L.Functions n σ s)
  /-- Roundtrip decoding of `encodeFunc`. -/
  decodeFunc_encodeFunc : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s),
    decodeFunc (encodeFunc f) = some ⟨n, σ, s, f⟩
  /-- Roundtrip encoding of `decodeFunc`. -/
  encodeFunc_of_decodeFunc : ∀ {k x}, decodeFunc k = some x → encodeFunc x.2.2.2 = k
  /-- Primitive recursiveness of recovering a function symbol's signature from its code. -/
  primrec_funcSig : Primrec (fun k ↦ (decodeFunc k).map fun x ↦ (List.ofFn x.2.1, x.2.2.1))
  /-- Encodes a relation symbol of `L` as a natural number. -/
  encodeRel : ∀ {n : ℕ} {σ : Fin n → S}, L.Relations n σ → ℕ
  /-- Decodes a natural number back to a typed relation symbol of `L`, if valid. -/
  decodeRel : ℕ → Option (Σ (n : ℕ) (σ : Fin n → S), L.Relations n σ)
  /-- Roundtrip decoding of `encodeRel`. -/
  decodeRel_encodeRel : ∀ {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ),
    decodeRel (encodeRel R) = some ⟨n, σ, R⟩
  /-- Roundtrip encoding of `decodeRel`. -/
  encodeRel_of_decodeRel : ∀ {k x}, decodeRel k = some x → encodeRel x.2.2 = k
  /-- Primitive recursiveness of recovering a relation symbol's signature from its code. -/
  primrec_relSig : Primrec (fun k ↦ (decodeRel k).map fun x ↦ List.ofFn x.2.1)

/-- Constructs `EffectiveMSLanguage S L` automatically when both decoders vanish above finite
bounds `funcBound` and `relBound`. -/
@[expose, instance_reducible]
def EffectiveMSLanguage.ofBounded {S : Type} [Primcodable S] [DecidableEq S]
    {L : MSLanguage.{0, 0, 0} S}
    (encodeFunc : ∀ {n : ℕ} {σ : Fin n → S} {s : S}, L.Functions n σ s → ℕ)
    (decodeFunc : ℕ → Option (Σ (n : ℕ) (σ : Fin n → S) (s : S), L.Functions n σ s))
    (decodeFunc_encodeFunc : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s),
      decodeFunc (encodeFunc f) = some ⟨n, σ, s, f⟩)
    (funcBound : ℕ) (hfunc : ∀ k, funcBound ≤ k → decodeFunc k = none)
    (encodeRel : ∀ {n : ℕ} {σ : Fin n → S}, L.Relations n σ → ℕ)
    (decodeRel : ℕ → Option (Σ (n : ℕ) (σ : Fin n → S), L.Relations n σ))
    (decodeRel_encodeRel : ∀ {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ),
      decodeRel (encodeRel R) = some ⟨n, σ, R⟩)
    (relBound : ℕ) (hrel : ∀ k, relBound ≤ k → decodeRel k = none) :
    EffectiveMSLanguage S L where
  encodeFunc := encodeFunc
  decodeFunc k := (decodeFunc k).filter (fun x ↦ encodeFunc x.2.2.2 = k)
  decodeFunc_encodeFunc f := by simp [decodeFunc_encodeFunc]
  encodeFunc_of_decodeFunc {k x} h := by
    cases hd : decodeFunc k with
    | none => simp [hd] at h
    | some y =>
      simp only [hd, Option.filter_some, decide_eq_true_eq] at h
      split_ifs at h with hp; cases h; exact hp
  primrec_funcSig := primrec_of_eq_none_of_ge _ funcBound fun k hk ↦ by simp [hfunc k hk]
  encodeRel := encodeRel
  decodeRel k := (decodeRel k).filter (fun x ↦ encodeRel x.2.2 = k)
  decodeRel_encodeRel R := by simp [decodeRel_encodeRel]
  encodeRel_of_decodeRel {k x} h := by
    cases hd : decodeRel k with
    | none => simp [hd] at h
    | some y =>
      simp only [hd, Option.filter_some, decide_eq_true_eq] at h
      split_ifs at h with hp; cases h; exact hp
  primrec_relSig := primrec_of_eq_none_of_ge _ relBound fun k hk ↦ by simp [hrel k hk]

/-- The empty multi-sorted language over any `Primcodable` sort type is effective. -/
instance instEffectiveMSLanguageEmpty (S : Type) [Primcodable S] [DecidableEq S] :
    EffectiveMSLanguage S (MSLanguage.empty.{0, 0, 0} S) :=
  EffectiveMSLanguage.ofBounded
    (fun f ↦ PEmpty.elim f) (fun _ ↦ none) (fun f ↦ PEmpty.elim f) 0 (fun _ _ ↦ rfl)
    (fun R ↦ PEmpty.elim R) (fun _ ↦ none) (fun R ↦ PEmpty.elim R) 0 (fun _ _ ↦ rfl)

namespace CodingAux

private lemma lt_pair_of_pos {a b : ℕ} (ha : 0 < a) : b < Nat.pair a b :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_left ha) (Nat.add_le_pair a b)

lemma pair_succ_ne_zero (a b : ℕ) : Nat.pair (a + 1) b ≠ 0 := fun h ↦ by
  have := lt_pair_of_pos (Nat.succ_pos a) (b := b)
  rw [h] at this; exact Nat.not_lt_zero _ this

private lemma pair_eq_of_unpair {c a b : ℕ} (h1 : c.unpair.1 = a) (h2 : c.unpair.2 = b) :
    Nat.pair a b = c := by
  rw [← h1, ← h2, Nat.pair_unpair]

private lemma lt_encode_list {a : ℕ} {l : List ℕ} (h : a ∈ l) : a < Encodable.encode l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    change a < (Nat.pair x (Encodable.encode xs)) + 1
    rcases h with rfl | hmem
    · exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
    · exact Nat.lt_succ_of_le (le_trans (le_of_lt (ih hmem)) (Nat.right_le_pair _ _))

private lemma unpair_right_lt {c : ℕ} (h : c.unpair.1 ≠ 0) : c.unpair.2 < c := by
  have := lt_pair_of_pos (Nat.pos_of_ne_zero h) (b := c.unpair.2)
  rwa [Nat.pair_unpair] at this

lemma unpair_sub_lt {c : ℕ} (h : c.unpair.1 ≠ 0) :
    c.unpair.2.unpair.1 < c ∧ c.unpair.2.unpair.2 < c :=
  ⟨lt_of_le_of_lt (Nat.unpair_left_le _) (unpair_right_lt h),
   lt_of_le_of_lt (Nat.unpair_right_le _) (unpair_right_lt h)⟩

lemma lt_of_mem_ofNat_unpair {c m : ℕ} (h0 : c.unpair.1 ≠ 0)
    (hm : m ∈ Denumerable.ofNat (List ℕ) c.unpair.2) : m < c :=
  lt_trans (lt_encode_list hm) (by rw [Denumerable.encode_ofNat]; exact unpair_right_lt h0)

lemma pTag : Primrec (fun c : ℕ ↦ c.unpair.1) := Primrec.fst.comp Primrec.unpair

lemma pPay : Primrec (fun c : ℕ ↦ c.unpair.2) := Primrec.snd.comp Primrec.unpair

lemma pP1 : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.1) :=
  Primrec.fst.comp (Primrec.unpair.comp pPay)

lemma pP2 : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp pPay)

lemma pPair {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ Nat.pair (f a) (g a) :=
  Primrec₂.comp Primrec₂.natPair hf hg

lemma pCons {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β} {g : α → List β}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a :: g a :=
  Primrec₂.comp Primrec.list_cons hf hg

private lemma primrec_decode₂ {α : Type*} [Primcodable α] : Primrec (Encodable.decode₂ α) := by
  refine (Primrec.option_bind
    (g := fun n (a : α) ↦ if Encodable.encode a = n then some a else none) .decode <|
    Primrec₂.mk <| Primrec.ite (Primrec.eq.comp (Primrec.encode.comp .snd) .fst)
      (Primrec.option_some.comp .snd) (.const none)).of_eq fun n ↦ ?_
  simp only [Encodable.decode₂]
  cases Encodable.decode (α := α) n with | none => rfl | some a => simp [Option.guard]

lemma primrec_cases5 {α β : Type*} [Primcodable α] [Primcodable β]
    {t : α → ℕ} {f0 f1 f2 f3 f4 fd : α → β} (ht : Primrec t) (h0 : Primrec f0)
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4) (hd : Primrec fd) :
    Primrec fun a ↦ if t a = 0 then f0 a else if t a = 1 then f1 a else
      if t a = 2 then f2 a else if t a = 3 then f3 a else
      if t a = 4 then f4 a else fd a :=
  Primrec.ite (Primrec.eq.comp ht (.const 0)) h0 <|
    Primrec.ite (Primrec.eq.comp ht (.const 1)) h1 <|
    Primrec.ite (Primrec.eq.comp ht (.const 2)) h2 <|
    Primrec.ite (Primrec.eq.comp ht (.const 3)) h3 <|
    Primrec.ite (Primrec.eq.comp ht (.const 4)) h4 hd

lemma primrec_omega {α β : Type*} [Primcodable α] [Primcodable β]
    (f : α → β) {m : α → ℕ} {l : α → List α} {g : α × List β → β}
    (hm : Primrec m) (hl : Primrec l) (hg : Primrec g)
    (hlt : ∀ a b, b ∈ l a → m b < m a) (heq : ∀ a, g (a, (l a).map f) = f a) : Primrec f :=
  Primrec.nat_omega_rec' f hm hl (g := fun a rs ↦ some (g (a, rs)))
    (Primrec₂.option_some_iff.mpr (Primrec₂.mk hg)) hlt fun a ↦ congrArg some (heq a)

/-- Lists immediate subterm recursion children of an encoded term node. -/
@[expose] def termChildren {α : Type*} (p : α × ℕ) : List (α × ℕ) :=
  if p.2.unpair.1 = 0 then [] else (Denumerable.ofNat (List ℕ) p.2.unpair.2).map (p.1, ·)

lemma termChildren_lt {α : Type*} : ∀ p q : α × ℕ, q ∈ termChildren p → q.2 < p.2 := by
  rintro ⟨a, c⟩ ⟨a', m⟩ hm; simp only [termChildren] at hm; split_ifs at hm with h0
  · cases hm
  · simp only [List.mem_map, Prod.mk.injEq] at hm; rcases hm with ⟨m', hm', _, rfl⟩
    exact lt_of_mem_ofNat_unpair h0 hm'

lemma primrec_termChildren {α : Type*} [Primcodable α] : Primrec (termChildren (α := α)) :=
  Primrec.ite (Primrec.eq.comp (pTag.comp .snd) (.const 0)) (.const [])
    (Primrec.list_map ((Primrec.ofNat (List ℕ)).comp (pPay.comp .snd))
      (Primrec₂.pair.comp (Primrec.fst.comp .fst) .snd))

end CodingAux

open CodingAux

/-- Sequences a dependent `Fin n`-indexed tuple of `Option`s into an `Option` tuple. -/
def finOptionSequence : ∀ {n : ℕ} {P : Fin n → Type*}, (∀ i, Option (P i)) → Option (∀ i, P i)
  | 0, _, _ => some fun i ↦ i.elim0
  | _ + 1, _, f => match f 0, finOptionSequence (fun i ↦ f i.succ) with
    | some x, some xs => some (Fin.cases x xs) | _, _ => none

private lemma finOptionSequence_eq_some_iff : ∀ {n : ℕ} {P : Fin n → Type*}
    {f : ∀ i, Option (P i)} {g : ∀ i, P i},
    finOptionSequence f = some g ↔ ∀ i, f i = some (g i)
  | 0, _, _, _ => ⟨fun _ i ↦ i.elim0, fun _ ↦ congrArg some (funext fun i ↦ i.elim0)⟩
  | _ + 1, _, f, g => by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [finOptionSequence] at h; cases h0 : f 0 with
      | none => simp [h0] at h
      | some x => cases h1 : finOptionSequence (fun i ↦ f i.succ) with
        | none => simp [h0, h1] at h
        | some xs =>
          simp only [h0, h1, Option.some.injEq] at h; subst h
          exact Fin.cases (by simpa using h0) (fun j ↦ by
            simpa using (finOptionSequence_eq_some_iff.mp h1) j)
    · have h1 := finOptionSequence_eq_some_iff.mpr fun i ↦ h i.succ
      simp only [finOptionSequence, h 0, h1]
      congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma finOptionSequence_isSome_iff {n : ℕ} {P : Fin n → Type*}
    (f : ∀ i, Option (P i)) : (finOptionSequence f).isSome ↔ ∀ i, (f i).isSome := by
  simp only [Option.isSome_iff_exists, finOptionSequence_eq_some_iff]
  exact ⟨fun ⟨g, hg⟩ i ↦ ⟨g i, hg i⟩,
    fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

private lemma list_map_eq_ofFn_iff {α β : Type*} (f : α → Option β) (cs : List α)
    {n : ℕ} (σ : Fin n → β) :
    cs.map f = (List.ofFn σ).map some ↔
      ∃ hlen : cs.length = n, ∀ i : Fin n, f (cs[i.1]'(hlen ▸ i.2)) = some (σ i) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hlen, hget⟩ ↦ List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
    have hi' : i < n := by simpa [hlen] using hi
    simp only [List.getElem_map, List.getElem_ofFn]; exact hget ⟨i, hi'⟩⟩
  have hlen : cs.length = n := by have := congrArg List.length heq; simpa using this
  exact ⟨hlen, fun i ↦ by
    have := congrArg (fun l ↦ l[i.1]?) heq; simpa [hlen, i.2] using this⟩

/-- De Bruijn index of a bound variable `v : BVar Γ s`. -/
@[expose] def BVar.toNat {S : Type*} : ∀ {Γ : List S} {s : S}, BVar Γ s → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => v.toNat + 1

@[simp, grind =] lemma BVar.toNat_zero {S : Type*} {s : S} {Γ : List S} :
    (BVar.zero (s := s) (Γ := Γ)).toNat = 0 := rfl

@[simp, grind =] lemma BVar.toNat_succ {S : Type*} {s₀ s : S} {Γ : List S} (v : BVar Γ s) :
    (BVar.succ (s' := s₀) v).toNat = v.toNat + 1 := rfl

private def BVar.ofNatAny? {S : Type*} : ∀ (Γ : List S), ℕ → Option (Σ s : S, BVar Γ s)
  | [], _ => none
  | s :: _, 0 => some ⟨s, .zero⟩
  | _ :: Γ, i + 1 => (BVar.ofNatAny? Γ i).map fun ⟨s, v⟩ ↦ ⟨s, .succ v⟩

private lemma BVar.ofNatAny?_toNat {S : Type*} :
    ∀ {Γ : List S} {s : S} (v : BVar Γ s), BVar.ofNatAny? Γ v.toNat = some ⟨s, v⟩
  | _, _, .zero => rfl
  | _, _, .succ v => by simp [BVar.ofNatAny?, BVar.ofNatAny?_toNat v]

private lemma BVar.toNat_of_ofNatAny? {S : Type*} :
    ∀ {Γ : List S} {i : ℕ} {x : Σ s : S, BVar Γ s},
      BVar.ofNatAny? Γ i = some x → x.2.toNat = i
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: Γ, i + 1, _, h => by
    simp only [BVar.ofNatAny?, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨s, w⟩, hw, rfl⟩; exact congrArg Nat.succ (BVar.toNat_of_ofNatAny? hw)

private lemma BVar.map_fst_ofNatAny? {S : Type*} :
    ∀ (Γ : List S) (i : ℕ), (BVar.ofNatAny? Γ i).map Sigma.fst = Γ[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: Γ, i + 1 => by
    simp only [BVar.ofNatAny?, Option.map_map, Function.comp_def, List.getElem?_cons_succ]
    exact BVar.map_fst_ofNatAny? Γ i

section CodingInstances
variable {S : Type} [Primcodable S] [DecidableEq S]
  {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L]

/-- Gödel encoding of closed (free-variable-free) multi-sorted terms in context `Γ`. -/
@[expose] def MSTerm.encodeClosed {Γ : List S} :
    ∀ {s : S}, L.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) s → ℕ
  | _, .var (.inl e) => e.elim
  | _, .var (.inr v) => Nat.pair 0 v.toNat
  | _, .func f ts => Nat.pair (EffectiveMSLanguage.encodeFunc (S := S) f + 1)
      (Encodable.encode (List.ofFn fun i ↦ encodeClosed (ts i)))

@[simp, grind =] lemma MSTerm.encodeClosed_var_inr {Γ : List S} {s : S} (v : BVar Γ s) :
    (MSTerm.var (.inr v) : L.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) s).encodeClosed =
      Nat.pair 0 v.toNat := rfl

@[simp, grind =] lemma MSTerm.encodeClosed_func {Γ : List S} {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (ts : ∀ i, L.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) (σ i)) :
    (MSTerm.func f ts).encodeClosed =
      Nat.pair (EffectiveMSLanguage.encodeFunc (S := S) f + 1)
        (Encodable.encode (List.ofFn fun i ↦ (ts i).encodeClosed)) := rfl

private def MSTerm.decodeAny (Γ : List S) (c : ℕ) :
    Option (Σ s : S, L.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) s) :=
  if h0 : c.unpair.1 = 0 then
    (BVar.ofNatAny? Γ c.unpair.2).map fun ⟨s, v⟩ ↦ ⟨s, .var (.inr v)⟩
  else (EffectiveMSLanguage.decodeFunc (S := S) (L := L) (c.unpair.1 - 1)).bind fun ⟨n, σ, s, f⟩ ↦
    let cs := Denumerable.ofNat (List ℕ) c.unpair.2
    if hlen : cs.length = n then
      (finOptionSequence fun i : Fin n ↦
        have : cs[i.1]'(hlen ▸ i.2) < c := lt_of_mem_ofNat_unpair h0 (List.getElem_mem _)
        (decodeAny Γ (cs[i.1]'(hlen ▸ i.2))).bind fun ⟨s', t⟩ ↦
          if hs : s' = σ i then some (hs ▸ t) else none).map fun ts ↦ ⟨s, .func f ts⟩
    else none
termination_by c

/-- Partial Gödel decoder for closed multi-sorted terms in context `Γ` and sort `s`. -/
def MSTerm.decodeClosed (Γ : List S) (s : S) (c : ℕ) :
    Option (L.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) s) :=
  (MSTerm.decodeAny Γ c).bind fun ⟨s', t⟩ ↦ if hs : s' = s then some (hs ▸ t) else none

private lemma MSTerm.decodeAny_encodeClosed {Γ : List S} {s : S}
    (t : L.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) s) :
    MSTerm.decodeAny Γ t.encodeClosed = some ⟨s, t⟩ := by
  induction t with
  | var x =>
    rcases x with e | v
    · exact e.elim
    · rw [MSTerm.decodeAny]; simp [BVar.ofNatAny?_toNat]
  | @func n σ s f ts ih =>
    rw [MSTerm.decodeAny]
    simp only [MSTerm.encodeClosed_func, Nat.unpair_pair, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceDIte, Nat.add_sub_cancel, EffectiveMSLanguage.decodeFunc_encodeFunc,
      Option.bind_some, Denumerable.ofNat_encode, List.length_ofFn]
    have hseq : (finOptionSequence fun i : Fin n ↦ (MSTerm.decodeAny Γ (ts i).encodeClosed).bind
        fun ⟨s', t⟩ ↦ if hs : s' = σ i then some (hs ▸ t) else none) = some ts :=
      finOptionSequence_eq_some_iff.mpr fun i ↦ by simp [ih i]
    simp [hseq]

/-- Decoding an encoded closed term recovers the original term. -/
@[simp] theorem MSTerm.decodeClosed_encodeClosed {Γ : List S} {s : S}
    (t : L.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) s) :
    MSTerm.decodeClosed Γ s t.encodeClosed = some t := by
  simp [MSTerm.decodeClosed, MSTerm.decodeAny_encodeClosed]

private lemma MSTerm.encodeClosed_of_decodeAny (Γ : List S) (c : ℕ) :
    ∀ x, MSTerm.decodeAny (L := L) Γ c = some x → x.2.encodeClosed = c := by
  intro x hx; rw [MSTerm.decodeAny] at hx; split_ifs at hx with h0
  · simp only [Option.map_eq_some_iff] at hx; rcases hx with ⟨⟨s, v⟩, hv, rfl⟩
    exact pair_eq_of_unpair h0 (BVar.toNat_of_ofNatAny? hv).symm
  · simp only [Option.bind_eq_some_iff] at hx
    rcases hx with ⟨⟨n, σ, s, f⟩, hf, hrest⟩; split_ifs at hrest with hlen
    simp only [Option.map_eq_some_iff] at hrest; rcases hrest with ⟨ts, hts, rfl⟩
    have hts' := finOptionSequence_eq_some_iff.mp hts
    have hlist : (List.ofFn fun i ↦ (ts i).encodeClosed) =
        Denumerable.ofNat (List ℕ) c.unpair.2 := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
      have hi' : i < n := by simpa using hi
      have hti := hts' ⟨i, hi'⟩
      simp only [Option.bind_eq_some_iff] at hti; rcases hti with ⟨⟨s', t⟩, ht, hst⟩
      split_ifs at hst with hs; cases hs; cases hst
      have _hlt := lt_of_mem_ofNat_unpair h0 (List.getElem_mem (n := i) (by omega))
      simpa [hi'] using encodeClosed_of_decodeAny Γ _ _ ht
    have hk : EffectiveMSLanguage.encodeFunc (S := S) f + 1 = c.unpair.1 := by
      rw [EffectiveMSLanguage.encodeFunc_of_decodeFunc hf]; omega
    simp only [MSTerm.encodeClosed_func, hk, hlist, Denumerable.encode_ofNat]
    exact Nat.pair_unpair c
termination_by c

private lemma MSTerm.encodeClosed_of_decodeClosed {Γ : List S} {s : S} {c : ℕ}
    {t : L.MSTerm (fun u ↦ Empty ⊕ BVar Γ u) s} (h : MSTerm.decodeClosed Γ s c = some t) :
    t.encodeClosed = c := by
  simp only [MSTerm.decodeClosed, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨s', t'⟩, ht', hs⟩; split_ifs at hs with heq; cases heq; cases hs
  exact MSTerm.encodeClosed_of_decodeAny Γ c _ ht'

private lemma MSTerm.isSome_decodeClosed_iff (Γ : List S) (s : S) (c : ℕ) :
    (MSTerm.decodeClosed (L := L) Γ s c).isSome ↔
      (MSTerm.decodeAny (L := L) Γ c).map Sigma.fst = some s := by
  simp only [MSTerm.decodeClosed]; cases MSTerm.decodeAny (L := L) Γ c with
  | none => simp | some x => rcases x with ⟨s', t⟩; by_cases h : s' = s <;> simp [h]

private lemma isSome_finSeq_decodeClosed_iff (Γ : List S) (cs : List ℕ) {n : ℕ} (σ : Fin n → S) :
    (if hlen : cs.length = n then
      (finOptionSequence fun i : Fin n ↦
        MSTerm.decodeClosed (L := L) Γ (σ i) (cs[i.1]'(hlen ▸ i.2))).isSome
    else false) = true ↔
      cs.map (fun m ↦ (MSTerm.decodeAny (L := L) Γ m).map Sigma.fst) =
        (List.ofFn σ).map some := by
  by_cases hlen : cs.length = n
  · simp only [hlen, ↓reduceDIte, finOptionSequence_isSome_iff]
    rw [list_map_eq_ofFn_iff]
    exact ⟨fun h ↦ ⟨hlen, fun i ↦ (MSTerm.isSome_decodeClosed_iff Γ (σ i) _).mp (h i)⟩,
      fun ⟨_, h⟩ i ↦ (MSTerm.isSome_decodeClosed_iff Γ (σ i) _).mpr (h i)⟩
  · simp only [hlen, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rw [list_map_eq_ofFn_iff]; rintro ⟨h, _⟩; exact hlen h

private lemma primrec_termSort :
    Primrec (fun p : List S × ℕ ↦ (MSTerm.decodeAny (L := L) p.1 p.2).map Sigma.fst) := by
  let g : (List S × ℕ) × List (Option S) → Option S := fun q ↦
    if q.1.2.unpair.1 = 0 then q.1.1[q.1.2.unpair.2]?
    else Option.casesOn ((EffectiveMSLanguage.decodeFunc (S := S) (L := L)
        (q.1.2.unpair.1 - 1)).map fun x ↦ (List.ofFn x.2.1, x.2.2.1)) none fun x ↦
      if q.2 = x.1.map some then some x.2 else none
  have hg : Primrec g :=
    Primrec.ite (Primrec.eq.comp (pTag.comp (Primrec.snd.comp .fst)) (.const 0))
      (Primrec.list_getElem?.comp (Primrec.fst.comp .fst) (pPay.comp (Primrec.snd.comp .fst)))
      (Primrec.option_casesOn (EffectiveMSLanguage.primrec_funcSig.comp
          (Primrec.pred.comp (pTag.comp (Primrec.snd.comp .fst)))) (.const none)
        (Primrec₂.mk <| Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .fst)
          (Primrec.list_map (Primrec.fst.comp .snd)
            (Primrec₂.mk (Primrec.option_some.comp .snd))))
          (Primrec.option_some.comp (Primrec.snd.comp .snd)) (.const none)))
  refine primrec_omega _ .snd primrec_termChildren hg termChildren_lt ?_
  rintro ⟨Γ, c⟩; rw [MSTerm.decodeAny]; dsimp only [g]; split_ifs with h0
  · simp only [Option.map_map, Function.comp_def]; exact (BVar.map_fst_ofNatAny? Γ _).symm
  · simp only [termChildren, h0, ↓reduceIte, List.map_map, Function.comp_def]
    cases hf : EffectiveMSLanguage.decodeFunc (S := S) (L := L) (c.unpair.1 - 1) with
    | none => rfl
    | some x =>
      rcases x with ⟨n, σ, s, f⟩; simp only [Option.bind_some, Option.map_some]
      have his := isSome_finSeq_decodeClosed_iff (L := L) Γ
        (Denumerable.ofNat (List ℕ) c.unpair.2) σ
      by_cases hlen : (Denumerable.ofNat (List ℕ) c.unpair.2).length = n
      · simp only [hlen, ↓reduceDIte] at his ⊢
        cases hseq : finOptionSequence (fun i : Fin n ↦
            MSTerm.decodeClosed (L := L) Γ (σ i)
              ((Denumerable.ofNat (List ℕ) c.unpair.2)[i.1]'(hlen ▸ i.2))) with
        | none =>
          have hne : (Denumerable.ofNat (List ℕ) c.unpair.2).map
              (fun m ↦ (MSTerm.decodeAny (L := L) Γ m).map Sigma.fst) ≠
              (List.ofFn σ).map some :=
            fun h ↦ by have := his.mpr h; simp [hseq] at this
          simp only [hne, ↓reduceIte]
          change none = Option.map _ (Option.map _ _)
          simp [MSTerm.decodeClosed] at hseq; simp [hseq]
        | some ts =>
          have heq := his.mp (by simp [hseq])
          simp only [heq, ↓reduceIte]
          change some s = Option.map _ (Option.map _ _)
          simp [MSTerm.decodeClosed] at hseq; simp [hseq]
      · simp only [hlen, ↓reduceDIte, Bool.false_eq_true, false_iff] at his ⊢
        simp only [his, ↓reduceIte]; rfl

/-- Gödel encoding of closed (free-variable-free) multi-sorted bounded formulas. -/
@[expose] def MSBoundedFormula.encodeClosed :
    ∀ {Γ : List S}, L.MSBoundedFormula (fun _ ↦ Empty) Γ → ℕ
  | _, .falsum => 0
  | _, .equal (s := s) t₁ t₂ =>
      Nat.pair 1 (Nat.pair (Encodable.encode s) (Nat.pair t₁.encodeClosed t₂.encodeClosed))
  | _, .rel R ts => Nat.pair 2 (Nat.pair (EffectiveMSLanguage.encodeRel (S := S) R)
      (Encodable.encode (List.ofFn fun i ↦ (ts i).encodeClosed)))
  | _, .imp φ₁ φ₂ => Nat.pair 3 (Nat.pair φ₁.encodeClosed φ₂.encodeClosed)
  | _, .all s φ => Nat.pair 4 (Nat.pair (Encodable.encode s) φ.encodeClosed)

@[simp, grind =] lemma MSBoundedFormula.encodeClosed_falsum {Γ : List S} :
    (MSBoundedFormula.falsum : L.MSBoundedFormula (fun _ ↦ Empty) Γ).encodeClosed = 0 := rfl

@[simp, grind =] lemma MSBoundedFormula.encodeClosed_equal {Γ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) s) :
    (MSBoundedFormula.equal t₁ t₂).encodeClosed =
      Nat.pair 1 (Nat.pair (Encodable.encode s) (Nat.pair t₁.encodeClosed t₂.encodeClosed)) := rfl

@[simp, grind =] lemma MSBoundedFormula.encodeClosed_rel {Γ : List S} {n : ℕ} {σ : Fin n → S}
    (R : L.Relations n σ) (ts : ∀ i, L.MSTerm (fun t ↦ Empty ⊕ BVar Γ t) (σ i)) :
    (MSBoundedFormula.rel R ts).encodeClosed =
      Nat.pair 2 (Nat.pair (EffectiveMSLanguage.encodeRel (S := S) R)
        (Encodable.encode (List.ofFn fun i ↦ (ts i).encodeClosed))) := rfl

@[simp, grind =] lemma MSBoundedFormula.encodeClosed_imp {Γ : List S}
    (φ₁ φ₂ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    (φ₁.imp φ₂).encodeClosed = Nat.pair 3 (Nat.pair φ₁.encodeClosed φ₂.encodeClosed) := rfl

@[simp, grind =] lemma MSBoundedFormula.encodeClosed_all {Γ : List S} (s : S)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (s :: Γ)) :
    (φ.all s).encodeClosed = Nat.pair 4 (Nat.pair (Encodable.encode s) φ.encodeClosed) := rfl

@[simp, grind =] lemma MSBoundedFormula.encodeClosed_ex {Γ : List S} (s : S)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (s :: Γ)) :
    (φ.ex s).encodeClosed = Nat.pair 3 (Nat.pair (Nat.pair 4 (Nat.pair (Encodable.encode s)
      (Nat.pair 3 (Nat.pair φ.encodeClosed 0)))) 0) := rfl

/-- Partial Gödel decoder for closed multi-sorted bounded formulas in context `Γ`. -/
def MSBoundedFormula.decodeClosed (Γ : List S) (c : ℕ) :
    Option (L.MSBoundedFormula (fun _ ↦ Empty) Γ) :=
  let p := c.unpair.2.unpair
  if c.unpair.1 = 0 then if c.unpair.2 = 0 then some .falsum else none
  else if c.unpair.1 = 1 then
    (Encodable.decode₂ S p.1).bind fun s ↦ (MSTerm.decodeClosed Γ s p.2.unpair.1).bind
      fun t₁ ↦ (MSTerm.decodeClosed Γ s p.2.unpair.2).map fun t₂ ↦ .equal t₁ t₂
  else if c.unpair.1 = 2 then
    (EffectiveMSLanguage.decodeRel (S := S) (L := L) p.1).bind fun ⟨n, σ, R⟩ ↦
      let cs := Denumerable.ofNat (List ℕ) p.2
      if hlen : cs.length = n then (finOptionSequence fun i : Fin n ↦
        MSTerm.decodeClosed Γ (σ i) (cs[i.1]'(hlen ▸ i.2))).map fun ts ↦ .rel R ts else none
  else if h3 : c.unpair.1 = 3 then
    have : p.1 < c := (unpair_sub_lt (by omega)).1
    have : p.2 < c := (unpair_sub_lt (by omega)).2
    (decodeClosed Γ p.1).bind fun φ₁ ↦ (decodeClosed Γ p.2).map fun φ₂ ↦ .imp φ₁ φ₂
  else if h4 : c.unpair.1 = 4 then
    (Encodable.decode₂ S p.1).bind fun s ↦
      have : p.2 < c := (unpair_sub_lt (by omega)).2
      (decodeClosed (s :: Γ) p.2).map fun φ ↦ .all s φ
  else none
termination_by c

/-- Decoding an encoded closed bounded formula recovers the original formula. -/
@[simp] theorem MSBoundedFormula.decodeClosed_encodeClosed {Γ : List S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    MSBoundedFormula.decodeClosed Γ φ.encodeClosed = some φ := by
  induction φ with
  | falsum => rw [MSBoundedFormula.decodeClosed]; simp
  | equal t₁ t₂ =>
    rw [MSBoundedFormula.decodeClosed]
    simp [Encodable.decode₂_encode]
  | @rel Γ n σ R ts =>
    rw [MSBoundedFormula.decodeClosed]
    simp only [MSBoundedFormula.encodeClosed_rel, Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceIte,
      EffectiveMSLanguage.decodeRel_encodeRel, Option.bind_some, Denumerable.ofNat_encode,
      List.length_ofFn, ↓reduceDIte]
    simp only [List.getElem_ofFn, Fin.eta, MSTerm.decodeClosed_encodeClosed]
    rw [finOptionSequence_eq_some_iff.mpr fun _ ↦ rfl]; rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [MSBoundedFormula.decodeClosed]; simp [ih₁, ih₂]
  | all s φ ih =>
    rw [MSBoundedFormula.decodeClosed]
    simp [Encodable.decode₂_encode, ih]

private lemma MSBoundedFormula.encodeClosed_of_decodeClosed (Γ : List S) (c : ℕ) :
    ∀ φ, MSBoundedFormula.decodeClosed (L := L) Γ c = some φ → φ.encodeClosed = c := by
  intro φ hφ; rw [MSBoundedFormula.decodeClosed] at hφ
  rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp only [htag, ↓reduceIte] at hφ; split_ifs at hφ with hz; cases hφ
    exact pair_eq_of_unpair htag hz
  · simp only [htag, Nat.reduceEqDiff, ↓reduceIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hφ
    rcases hφ with ⟨s, hs, t₁, ht1, t₂, ht2, rfl⟩
    simp only [MSBoundedFormula.encodeClosed, Encodable.decode₂_eq_some.mp hs,
      MSTerm.encodeClosed_of_decodeClosed ht1, MSTerm.encodeClosed_of_decodeClosed ht2,
      Nat.pair_unpair]; exact pair_eq_of_unpair htag rfl
  · simp only [htag, Nat.reduceEqDiff, ↓reduceIte, Option.bind_eq_some_iff] at hφ
    rcases hφ with ⟨⟨n, σ, R⟩, hR, hrest⟩; split_ifs at hrest with hlen
    simp only [Option.map_eq_some_iff] at hrest; rcases hrest with ⟨ts, hts, rfl⟩
    have hts' := finOptionSequence_eq_some_iff.mp hts
    have hlist : (List.ofFn fun i ↦ (ts i).encodeClosed) =
        Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2 :=
      List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
        have hi' : i < n := by simpa using hi
        simpa [hi'] using MSTerm.encodeClosed_of_decodeClosed (hts' ⟨i, hi'⟩)
    simp only [MSBoundedFormula.encodeClosed, EffectiveMSLanguage.encodeRel_of_decodeRel hR,
      hlist, Denumerable.encode_ofNat, Nat.pair_unpair]; exact pair_eq_of_unpair htag rfl
  · simp only [htag, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hφ
    rcases hφ with ⟨φ₁, h1, φ₂, h2, rfl⟩
    have ⟨_, _⟩ := unpair_sub_lt (c := c) (by omega)
    simp only [MSBoundedFormula.encodeClosed,
      encodeClosed_of_decodeClosed Γ c.unpair.2.unpair.1 φ₁ h1,
      encodeClosed_of_decodeClosed Γ c.unpair.2.unpair.2 φ₂ h2, Nat.pair_unpair]
    exact pair_eq_of_unpair htag rfl
  · simp only [htag, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hφ
    rcases hφ with ⟨s, hs, ψ, hψ, rfl⟩
    have : c.unpair.2.unpair.2 < c := (unpair_sub_lt (c := c) (by omega)).2
    simp only [MSBoundedFormula.encodeClosed, Encodable.decode₂_eq_some.mp hs,
      encodeClosed_of_decodeClosed (s :: Γ) c.unpair.2.unpair.2 ψ hψ, Nat.pair_unpair]
    exact pair_eq_of_unpair htag rfl
  · simp [htag] at hφ
termination_by c

private lemma primrec_isValidFormula :
    Primrec (fun x : List S × ℕ ↦ (MSBoundedFormula.decodeClosed (L := L) x.1 x.2).isSome) := by
  let ts : List S × ℕ → Option S := fun p ↦ (MSTerm.decodeAny (L := L) p.1 p.2).map Sigma.fst
  let hts : Primrec₂ (fun (Γ : List S) (m : ℕ) ↦ ts (Γ, m)) := Primrec₂.mk primrec_termSort
  let l : List S × ℕ → List (List S × ℕ) := fun x ↦
    if x.2.unpair.1 = 3 then [(x.1, x.2.unpair.2.unpair.1), (x.1, x.2.unpair.2.unpair.2)]
    else if x.2.unpair.1 = 4 then
      Option.casesOn (Encodable.decode₂ S x.2.unpair.2.unpair.1) [] fun s ↦
        [(s :: x.1, x.2.unpair.2.unpair.2)]
    else []
  have hlt : ∀ x y, y ∈ l x → y.2 < x.2 := by
    rintro ⟨Γ, c⟩ ⟨Γ', m⟩ hm; simp only [l] at hm; split_ifs at hm with h3 h4
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (unpair_sub_lt (by omega)).1
      · exact (unpair_sub_lt (by omega)).2
    · cases hs : Encodable.decode₂ S c.unpair.2.unpair.1 with
      | none => simp [hs] at hm
      | some s =>
        simp only [hs, List.mem_singleton, Prod.mk.injEq] at hm
        rw [hm.2]; exact (unpair_sub_lt (by omega)).2
    · cases hm
  have hl : Primrec l :=
    Primrec.ite (Primrec.eq.comp (pTag.comp .snd) (.const 3))
      (pCons (Primrec.pair .fst (pP1.comp .snd))
        (pCons (Primrec.pair .fst (pP2.comp .snd)) (.const [])))
      (Primrec.ite (Primrec.eq.comp (pTag.comp .snd) (.const 4))
        (Primrec.option_casesOn (primrec_decode₂.comp (pP1.comp .snd)) (.const [])
          (Primrec₂.mk <| pCons (Primrec.pair (pCons .snd (Primrec.fst.comp .fst))
            (pP2.comp (Primrec.snd.comp .fst))) (.const []))) (.const []))
  let g : (List S × ℕ) × List Bool → Bool := fun q ↦
    let p := q.1.2.unpair.2.unpair
    if q.1.2.unpair.1 = 0 then decide (q.1.2.unpair.2 = 0)
    else if q.1.2.unpair.1 = 1 then Option.casesOn (Encodable.decode₂ S p.1) false fun s ↦
      decide (ts (q.1.1, p.2.unpair.1) = some s ∧ ts (q.1.1, p.2.unpair.2) = some s)
    else if q.1.2.unpair.1 = 2 then Option.casesOn
        ((EffectiveMSLanguage.decodeRel (S := S) (L := L) p.1).map fun x ↦ List.ofFn x.2.1) false
        fun σs ↦ decide ((Denumerable.ofNat (List ℕ) p.2).map (fun m ↦ ts (q.1.1, m)) =
          σs.map some)
    else if q.1.2.unpair.1 = 3 then q.2.getD 0 false && q.2.getD 1 false
    else if q.1.2.unpair.1 = 4 then Option.casesOn (Encodable.decode₂ S p.1) false fun _ ↦
      q.2.getD 0 false
    else false
  have pc : Primrec fun q : (List S × ℕ) × List Bool ↦ q.1.2 := Primrec.snd.comp .fst
  have pΓ : Primrec fun q : (List S × ℕ) × List Bool ↦ q.1.1 := Primrec.fst.comp .fst
  have hg : Primrec g := primrec_cases5 (pTag.comp pc)
    (Primrec.eq.comp (pPay.comp pc) (.const 0)).decide
    (Primrec.option_casesOn (primrec_decode₂.comp (pP1.comp pc)) (.const false) <| Primrec₂.mk <|
      ((Primrec.eq.comp (hts.comp (pΓ.comp .fst) (Primrec.fst.comp (Primrec.unpair.comp
          (pP2.comp (pc.comp .fst))))) (Primrec.option_some.comp .snd)).and
        (Primrec.eq.comp (hts.comp (pΓ.comp .fst) (Primrec.snd.comp (Primrec.unpair.comp
          (pP2.comp (pc.comp .fst))))) (Primrec.option_some.comp .snd))).decide)
    (Primrec.option_casesOn (EffectiveMSLanguage.primrec_relSig.comp (pP1.comp pc))
      (.const false) <| Primrec₂.mk <| (Primrec.eq.comp
        (Primrec.list_map ((Primrec.ofNat (List ℕ)).comp (pP2.comp (pc.comp .fst)))
          (Primrec₂.mk <| hts.comp (pΓ.comp (Primrec.fst.comp .fst)) .snd))
        (Primrec.list_map .snd (Primrec₂.mk (Primrec.option_some.comp .snd)))).decide)
    ((Primrec.dom_bool₂ (· && ·)).comp ((Primrec.list_getD false).comp .snd (.const 0))
      ((Primrec.list_getD false).comp .snd (.const 1)))
    (Primrec.option_casesOn (primrec_decode₂.comp (pP1.comp pc)) (.const false) <| Primrec₂.mk <|
      (Primrec.list_getD false).comp (Primrec.snd.comp .fst) (.const 0)) (.const false)
  refine primrec_omega _ .snd hl hg hlt ?_
  rintro ⟨Γ, c⟩; rw [MSBoundedFormula.decodeClosed]; dsimp only [g]
  rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _
  · by_cases hz : c.unpair.2 = 0 <;> simp [hz]
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    cases hs : Encodable.decode₂ S c.unpair.2.unpair.1 with
    | none => rfl
    | some s =>
      have p1 := MSTerm.isSome_decodeClosed_iff (L := L) Γ s c.unpair.2.unpair.2.unpair.1
      have p2 := MSTerm.isSome_decodeClosed_iff (L := L) Γ s c.unpair.2.unpair.2.unpair.2
      simp only [Option.bind_some]
      cases h1' : MSTerm.decodeClosed (L := L) Γ s c.unpair.2.unpair.2.unpair.1 <;>
        cases h2' : MSTerm.decodeClosed (L := L) Γ s c.unpair.2.unpair.2.unpair.2 <;>
        simp [ts, ← p1, ← p2, h1', h2']
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    cases hR : EffectiveMSLanguage.decodeRel (S := S) (L := L) c.unpair.2.unpair.1 with
    | none => rfl
    | some x =>
      rcases x with ⟨n, σ, R⟩; simp only [Option.bind_some, Option.map_some]
      have his := isSome_finSeq_decodeClosed_iff (L := L) Γ
        (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2) σ
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← his]
      by_cases hlen : (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2).length = n <;> simp [hlen]
  · simp only [l, htag, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ]
    cases MSBoundedFormula.decodeClosed (L := L) Γ c.unpair.2.unpair.1 <;>
      cases MSBoundedFormula.decodeClosed (L := L) Γ c.unpair.2.unpair.2 <;> rfl
  · simp only [l, htag, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte]
    cases hs : Encodable.decode₂ S c.unpair.2.unpair.1 with
    | none => rfl | some s => simp
  · simp

/-- `Primcodable` instance on closed multi-sorted bounded formulas `L.MSBoundedFormula _ Γ`,
specializing at `Γ = []` to `Primcodable L.MSSentence`. -/
instance MSBoundedFormula.instPrimcodableClosed {Γ : List S} :
    Primcodable (L.MSBoundedFormula (fun _ ↦ Empty) Γ) where
  encode := MSBoundedFormula.encodeClosed
  decode := MSBoundedFormula.decodeClosed Γ
  encodek := MSBoundedFormula.decodeClosed_encodeClosed
  prim := by
    have hp : Primrec (fun c : ℕ ↦
        if (MSBoundedFormula.decodeClosed (L := L) Γ c).isSome then c + 1 else 0) :=
      Primrec.ite (Primrec.eq.comp (primrec_isValidFormula.comp
        (Primrec.pair (.const Γ) .id)) (.const true)) .succ (.const 0)
    refine (Primrec.nat_iff.mp hp).of_eq fun c ↦ ?_
    cases h : MSBoundedFormula.decodeClosed (L := L) Γ c with
    | none => simp
    | some φ =>
      simp only [Option.isSome_some, ↓reduceIte, Encodable.encode_some, Nat.succ_eq_add_one]
      exact congrArg (· + 1) (MSBoundedFormula.encodeClosed_of_decodeClosed Γ c φ h).symm

end CodingInstances
end FirstOrder.MSLanguage
