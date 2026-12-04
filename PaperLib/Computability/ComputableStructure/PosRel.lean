module

public import PaperLib.Computability.ComputableStructure.Basic
public import PaperLib.Computability.ComputableStructure.Dimension

import PaperLib.Computability.TuringDegree.Enumeration.Basic

/-!
# Positive-Arity Relational Reduction for Computable Structures

This module defines the canonical positive-arity relational lift `posRelLanguage L` of an
arbitrary relational language `L`, shifting $0$-ary relation symbols into unary
constant-in-the-element relation symbols while preserving:

- `IsRelational` (`instIsRelationalPosRelLanguage`) and positive arity
  (`instIsEmptyPosRelRelationsZero`);
- `ComputableLanguage` (`instComputableLanguagePosRelLanguage`);
- structure-isomorphism correspondence (`posRelEquivOfAgree`, `posRelEquiv`);
- computable presentations (`isComputableOn_posRelStructure`, `posRelCopy`) and isomorphism spectra
  (`isomorphismSpectrum_posRelCopy`).

## Main declarations

- `FirstOrder.Language.posRelLanguage`, `FirstOrder.Language.posRelStructure`.
- `FirstOrder.Language.posRelEquivOfAgree`, `FirstOrder.Language.posRelEquiv`.
- `FirstOrder.Language.isComputableOn_posRelStructure`, `FirstOrder.Language.posRelCopy`,
  `FirstOrder.Language.isomorphismSpectrum_posRelCopy`.
-/

@[expose] public section

open scoped Computability
open Encodable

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

end Helpers

/-- Converts an arbitrary relational language `L` into a positive-arity relational language by
lifting `0`-ary relations into unary relations (`L.Relations 0 ⊕ L.Relations 1`) and keeping
all positive arities intact (`n = 0` becomes `Empty`). -/
def posRelLanguage (L : Language.{0, 0}) : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 0 => Empty
    | 1 => L.Relations 0 ⊕ L.Relations 1
    | n + 2 => L.Relations (n + 2)

instance instIsRelationalPosRelLanguage (L : Language.{0, 0}) :
    (posRelLanguage L).IsRelational := fun _ ↦ by
  change IsEmpty Empty; exact inferInstance

instance instIsEmptyPosRelRelationsZero (L : Language.{0, 0}) :
    IsEmpty ((posRelLanguage L).Relations 0) := by
  change IsEmpty Empty; exact inferInstance

/-- Relation symbol encoding for `posRelLanguage L`. -/
def posRelEnc {L : Language.{0, 0}} [ComputableLanguage L] :
    ∀ n : ℕ, (posRelLanguage L).Relations n → ℕ
  | 0, r => Empty.elim r
  | 1, Sum.inl r => 2 * ComputableLanguage.encodeRel (L := L) r
  | 1, Sum.inr r => 2 * ComputableLanguage.encodeRel (L := L) r + 1
  | _ + 2, r => ComputableLanguage.encodeRel (L := L) r

lemma posRelEnc_injective {L : Language.{0, 0}} [ComputableLanguage L] (n : ℕ) :
    Function.Injective (posRelEnc (L := L) n) := by
  intro r₁ r₂ h
  rcases n with _ | _ | k
  · exact Empty.elim r₁
  · rcases r₁ with r₁ | r₁ <;> rcases r₂ with r₂ | r₂ <;> dsimp [posRelEnc] at h
    · exact congrArg Sum.inl (ComputableLanguage.encodeRel_injective (L := L) (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (ComputableLanguage.encodeRel_injective (L := L) (by omega))
  · exact ComputableLanguage.encodeRel_injective (L := L) (n := k + 2) h

instance instComputableLanguagePosRelLanguage (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputableLanguage (posRelLanguage L) where
  encodeFunc {n} f := Empty.elim f
  encodeFunc_injective {n} f := Empty.elim f
  encodeRel {n} r := posRelEnc n r
  encodeRel_injective {n} := posRelEnc_injective n
  computablePred_funcRange :=
    (PaperLib.ComputablePred.empty (α := ℕ × ℕ)).of_eq fun _ ↦
      ⟨False.elim, fun ⟨f, _⟩ ↦ Empty.elim f⟩
  computablePred_relRange := by
    have h0 : ComputablePred fun p : ℕ × ℕ ↦ relRange L (0, p.2 / 2) :=
      computablePred_comp_pred (relRange L) (computablePred_relRange L)
        ((Computable.const 0).pair
          (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
    have h1 : ComputablePred fun p : ℕ × ℕ ↦ relRange L (1, p.2 / 2) :=
      computablePred_comp_pred (relRange L) (computablePred_relRange L)
        ((Computable.const 1).pair
          (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
    have hm0 : ComputablePred fun p : ℕ × ℕ ↦ p.2 % 2 = 0 :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0)).computablePred
    have hm1 : ComputablePred fun p : ℕ × ℕ ↦ p.2 % 2 = 1 :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 1)).computablePred
    have hCase1 : ComputablePred fun p : ℕ × ℕ ↦
        (p.2 % 2 = 0 ∧ relRange L (0, p.2 / 2)) ∨
        (p.2 % 2 = 1 ∧ relRange L (1, p.2 / 2)) :=
      computablePred_or (computablePred_and hm0 h0) (computablePred_and hm1 h1)
    have hp := computablePred_or
      (computablePred_and (Computable.fst.computablePred_eq (Computable.const 1)) hCase1)
      (computablePred_and
        (computablePred_comp_pred (fun k : ℕ ↦ 2 ≤ k)
          (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).computablePred Computable.fst)
        (computablePred_relRange L))
    refine hp.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro (⟨rfl, ⟨_, r, hr⟩ | ⟨_, r, hr⟩⟩ | ⟨hn, r, hr⟩)
      · refine ⟨Sum.inl r, ?_⟩; dsimp [posRelEnc] at hr ⊢; omega
      · refine ⟨Sum.inr r, ?_⟩; dsimp [posRelEnc] at hr ⊢; omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact ⟨r, hr⟩
    · rintro ⟨r, hr⟩
      rcases n with _ | _ | k
      · exact Empty.elim r
      · left; refine ⟨rfl, ?_⟩
        rcases r with r | r <;> dsimp [posRelEnc] at hr
        · exact Or.inl ⟨by omega, r, by dsimp only; omega⟩
        · exact Or.inr ⟨by omega, r, by dsimp only; omega⟩
      · right; refine ⟨by omega, r, hr⟩

/-- Structure on `M` in `posRelLanguage L` induced by an `L`-structure on `M`. -/
@[instance_reducible]
def posRelStructure (L : Language.{0, 0}) (M : Type*) [L.Structure M] :
    (posRelLanguage L).Structure M where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs := match n, r with
    | 0, r => Empty.elim r
    | 1, Sum.inl r => Structure.RelMap (L := L) r (finZeroElim : Fin 0 → M)
    | 1, Sum.inr r => Structure.RelMap (L := L) r xs
    | k + 2, r => Structure.RelMap (L := L) (n := k + 2) r xs

@[simp]
theorem posRelStructure_relMap_inl (L : Language.{0, 0}) (M : Type*) [L.Structure M]
    (r : L.Relations 0) (xs : Fin 1 → M) :
    @Structure.RelMap (posRelLanguage L) M (posRelStructure L M) 1 (Sum.inl r) xs ↔
      Structure.RelMap (L := L) r (finZeroElim : Fin 0 → M) := Iff.rfl

@[simp]
theorem posRelStructure_relMap_inr (L : Language.{0, 0}) (M : Type*) [L.Structure M]
    (r : L.Relations 1) (xs : Fin 1 → M) :
    @Structure.RelMap (posRelLanguage L) M (posRelStructure L M) 1 (Sum.inr r) xs ↔
      Structure.RelMap (L := L) r xs := Iff.rfl

@[simp]
theorem posRelStructure_relMap_add (L : Language.{0, 0}) (M : Type*) [L.Structure M]
    (k : ℕ) (r : L.Relations (k + 2)) (xs : Fin (k + 2) → M) :
    @Structure.RelMap (posRelLanguage L) M (posRelStructure L M) (k + 2) r xs ↔
      Structure.RelMap (L := L) r xs := Iff.rfl

/-- An isomorphism `M ≃[L] N` over a relational language induces an isomorphism
`M ≃[posRelLanguage L] N`, and conversely whenever `M` and `N` agree on `0`-ary relations. -/
def posRelEquivOfAgree (L : Language.{0, 0}) [L.IsRelational] {M N : Type*}
    [L.Structure M] [L.Structure N]
    (hZero : ∀ r : L.Relations 0, Structure.RelMap r (finZeroElim : Fin 0 → M) ↔
      Structure.RelMap r (finZeroElim : Fin 0 → N)) :
    (M ≃[L] N) ≃
      (@Language.Equiv (posRelLanguage L) M N (posRelStructure L M) (posRelStructure L N)) :=
  let _ := posRelStructure L M
  let _ := posRelStructure L N
  { toFun := fun e ↦
      { toEquiv := e.toEquiv
        map_fun' := fun f ↦ Empty.elim f
        map_rel' := fun {n} r xs ↦ match n, r, xs with
          | 0, r, _ => Empty.elim r
          | 1, Sum.inl r, _ => by
            rw [posRelStructure_relMap_inl, posRelStructure_relMap_inl]
            exact (hZero r).symm
          | 1, Sum.inr r, xs => by
            rw [posRelStructure_relMap_inr, posRelStructure_relMap_inr]
            exact e.map_rel (n := 1) r xs
          | k + 2, r, xs => by
            change Structure.RelMap (L := L) (n := k + 2) r (e.toEquiv ∘ xs) ↔
              Structure.RelMap (L := L) (n := k + 2) r xs
            exact e.map_rel (n := k + 2) r xs }
    invFun := fun e ↦
      { toEquiv := e.toEquiv
        map_fun' := fun f ↦ isEmptyElim f
        map_rel' := fun {n} r xs ↦ match n, r, xs with
          | 0, r, xs => by
            have hx : xs = finZeroElim := funext finZeroElim
            have hcx : (fun i ↦ e (xs i)) = finZeroElim := funext finZeroElim
            change Structure.RelMap r (fun i ↦ e (xs i)) ↔ Structure.RelMap r xs
            rw [hcx, hx]; exact (hZero r).symm
          | 1, r, xs => by
            rw [← posRelStructure_relMap_inr L N, ← posRelStructure_relMap_inr L M]
            exact e.map_rel (n := 1) (Sum.inr r) xs
          | k + 2, r, xs => by
            change Structure.RelMap (L := L) (n := k + 2) r (e.toEquiv ∘ xs) ↔
              Structure.RelMap (L := L) (n := k + 2) r xs
            exact e.map_rel (n := k + 2) r xs }
    left_inv := fun e ↦ by cases e; rfl
    right_inv := fun e ↦ by cases e; rfl }

/-- Over nonempty structures in a relational language `L`, `L`-isomorphisms correspond
bijectively (preserving the underlying equivalence) to `(posRelLanguage L)`-isomorphisms. -/
def posRelEquiv (L : Language.{0, 0}) [L.IsRelational] {M N : Type*}
    [Nonempty M] [L.Structure M] [L.Structure N] :
    (M ≃[L] N) ≃
      (@Language.Equiv (posRelLanguage L) M N (posRelStructure L M) (posRelStructure L N)) :=
  let _ := posRelStructure L M
  let _ := posRelStructure L N
  { toFun := fun e ↦
      { toEquiv := e.toEquiv
        map_fun' := fun f ↦ Empty.elim f
        map_rel' := fun {n} r xs ↦ match n, r, xs with
          | 0, r, _ => Empty.elim r
          | 1, Sum.inl r, _ => by
            rw [posRelStructure_relMap_inl, posRelStructure_relMap_inl]
            have h0 := e.map_rel (n := 0) r (finZeroElim : Fin 0 → M)
            have hc : (⇑e ∘ (finZeroElim : Fin 0 → M)) = (finZeroElim : Fin 0 → N) :=
              funext finZeroElim
            exact hc ▸ h0
          | 1, Sum.inr r, xs => by
            rw [posRelStructure_relMap_inr, posRelStructure_relMap_inr]
            exact e.map_rel (n := 1) r xs
          | k + 2, r, xs => by
            change Structure.RelMap (L := L) (n := k + 2) r (e.toEquiv ∘ xs) ↔
              Structure.RelMap (L := L) (n := k + 2) r xs
            exact e.map_rel (n := k + 2) r xs }
    invFun := fun e ↦
      { toEquiv := e.toEquiv
        map_fun' := fun f ↦ isEmptyElim f
        map_rel' := fun {n} r xs ↦ match n, r, xs with
          | 0, r, xs => by
            obtain ⟨m₀⟩ := ‹Nonempty M›
            have hx : xs = finZeroElim := funext finZeroElim
            have hcx : (fun i ↦ e (xs i)) = finZeroElim := funext finZeroElim
            change Structure.RelMap r (fun i ↦ e (xs i)) ↔ Structure.RelMap r xs
            rw [hcx, hx]
            have hm := e.map_rel (n := 1) (Sum.inl r) (fun _ ↦ m₀)
            rwa [posRelStructure_relMap_inl, posRelStructure_relMap_inl] at hm
          | 1, r, xs => by
            rw [← posRelStructure_relMap_inr L N, ← posRelStructure_relMap_inr L M]
            exact e.map_rel (n := 1) (Sum.inr r) xs
          | k + 2, r, xs => by
            change Structure.RelMap (L := L) (n := k + 2) r (e.toEquiv ∘ xs) ↔
              Structure.RelMap (L := L) (n := k + 2) r xs
            exact e.map_rel (n := k + 2) r xs }
    left_inv := fun e ↦ by cases e; rfl
    right_inv := fun e ↦ by cases e; rfl }

theorem isComputableOn_posRelStructure {L : Language.{0, 0}} [ComputableLanguage L]
    [L.IsRelational] {M : Type*} (ι : M ↪ ℕ) [L.Structure M]
    (hM : IsComputableOn L ι) :
    @IsComputableOn (posRelLanguage L) _ M ι (posRelStructure L M) := by
  classical
  let _ := posRelStructure L M
  rw [@isComputableOn_of_isRelational_iff (posRelLanguage L) _ _ M ι (posRelStructure L M)]
  have hMR := (@isComputableOn_of_isRelational_iff L _ _ M ι _).mp hM
  refine ⟨hMR.1, ?_⟩
  let relP : ℕ × ℕ × List ℕ → Prop := fun q ↦
    ∃ (r : L.Relations q.1) (xs : Fin q.1 → M),
      ComputableLanguage.encodeRel r = q.2.1 ∧
      (List.ofFn fun i ↦ ι (xs i)) = q.2.2 ∧ Structure.RelMap r xs
  have hRelPred : ComputablePred relP := hMR.2
  let tag0 : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      p.1 = 1 ∧ p.2.1 % 2 = 0 ∧ p.2.2.length = 1 ∧ p.2.2[0]?.getD 0 ∈ Set.range ι ∧
      relP (0, p.2.1 / 2, []) :=
    computablePred_and (Computable.fst.computablePred_eq (Computable.const 1)) <|
      computablePred_and
        ((Primrec.nat_mod.to_comp.comp (Computable.fst.comp Computable.snd)
          (Computable.const 2)).computablePred_eq (Computable.const 0)) <|
        computablePred_and
          ((Computable.list_length.comp (Computable.snd.comp Computable.snd)).computablePred_eq
            (Computable.const 1)) <|
          computablePred_and
            (computablePred_comp_pred (· ∈ Set.range ι) hMR.1
              (Primrec.option_getD.to_comp.comp
                (Primrec.list_getElem?.to_comp.comp (Computable.snd.comp Computable.snd)
                  (Computable.const 0))
                (Computable.const 0)))
            (computablePred_comp_pred relP hRelPred
              ((Computable.const 0).pair
                ((Primrec.nat_div.to_comp.comp (Computable.fst.comp Computable.snd)
                  (Computable.const 2)).pair (Computable.const []))))
  let tag1 : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      p.1 = 1 ∧ p.2.1 % 2 = 1 ∧ relP (1, p.2.1 / 2, p.2.2) :=
    computablePred_and (Computable.fst.computablePred_eq (Computable.const 1)) <|
      computablePred_and
        ((Primrec.nat_mod.to_comp.comp (Computable.fst.comp Computable.snd)
          (Computable.const 2)).computablePred_eq (Computable.const 1))
        (computablePred_comp_pred relP hRelPred
          ((Computable.const 1).pair
            ((Primrec.nat_div.to_comp.comp (Computable.fst.comp Computable.snd)
              (Computable.const 2)).pair (Computable.snd.comp Computable.snd))))
  let tagGe2 : ComputablePred fun p : ℕ × ℕ × List ℕ ↦ 2 ≤ p.1 ∧ relP p :=
    computablePred_and
      (computablePred_comp_pred (fun k : ℕ ↦ 2 ≤ k)
        (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).computablePred Computable.fst)
      hRelPred
  refine (computablePred_or tag0 (computablePred_or tag1 tagGe2)).of_eq fun ⟨n, rCode, args⟩ ↦ ?_
  constructor
  · rintro (⟨rfl, hmod, hlen, hmem, r, xs0, hr, _, hrel⟩ |
      ⟨rfl, hmod, r, xs, hr, hargs, hrel⟩ | ⟨hn, r, xs, hr, hargs, hrel⟩)
    · rcases args with _ | ⟨a, _ | _⟩
      · exact absurd hlen (by simp)
      · obtain ⟨m, rfl⟩ := hmem
        have hdiv : 2 * ComputableLanguage.encodeRel (L := L) r = rCode := by
          dsimp only [relP] at hr hmod; omega
        refine ⟨Sum.inl r, fun _ ↦ m, hdiv, by simp, ?_⟩
        rw [posRelStructure_relMap_inl]
        have hxs0 : xs0 = finZeroElim := funext finZeroElim
        exact hxs0 ▸ hrel
      · exact absurd hlen (by simp)
    · have hdiv : 2 * ComputableLanguage.encodeRel (L := L) r + 1 = rCode := by
        dsimp only [relP] at hr hmod; omega
      refine ⟨Sum.inr r, xs, hdiv, hargs, ?_⟩
      rwa [posRelStructure_relMap_inr]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      refine ⟨r, xs, hr, hargs, ?_⟩
      rwa [posRelStructure_relMap_add]
  · rintro ⟨r, xs, hr, hargs, hrel⟩
    rcases n with _ | _ | k
    · exact Empty.elim r
    · rcases r with r | r
      · left; dsimp only [tag0]
        have hr' : 2 * ComputableLanguage.encodeRel (L := L) r = rCode := hr
        have hmod : rCode % 2 = 0 := by omega
        have hr'' : ComputableLanguage.encodeRel (L := L) r = rCode / 2 := by omega
        have hargs' : args = List.ofFn fun i ↦ ι (xs i) := hargs.symm
        rw [posRelStructure_relMap_inl] at hrel
        refine ⟨rfl, hmod, by rw [hargs']; simp, ?_, r, finZeroElim, hr'', by simp, hrel⟩
        rw [hargs']; simp
      · right; left; dsimp only [tag1]
        have hr' : 2 * ComputableLanguage.encodeRel (L := L) r + 1 = rCode := hr
        have hmod : rCode % 2 = 1 := by omega
        have hr'' : ComputableLanguage.encodeRel (L := L) r = rCode / 2 := by omega
        have hargs' : (List.ofFn fun i ↦ ι (xs i)) = args := hargs
        rw [posRelStructure_relMap_inr] at hrel
        exact ⟨rfl, hmod, r, xs, hr'', hargs', hrel⟩
    · right; right
      change Structure.RelMap (L := L) (n := k + 2) r xs at hrel
      exact ⟨by omega, r, xs, hr, hargs, hrel⟩

/-- Lifts a `ComputableCopy L` over a relational language to `ComputableCopy (posRelLanguage L)`
with the exact same carrier subset of `ℕ`. -/
def posRelCopy {L : Language.{0, 0}} [ComputableLanguage L] [L.IsRelational]
    (A : ComputableCopy L) : ComputableCopy (posRelLanguage L) where
  carrier := A.carrier
  carrier_computable := A.carrier_computable
  str := @posRelStructure L A.carrier A.str
  isComputable := @isComputableOn_posRelStructure L _ _ A.carrier
    ⟨Subtype.val, Subtype.val_injective⟩ A.str A.isComputable

theorem isomorphismSpectrum_posRelCopy {L : Language.{0, 0}} [ComputableLanguage L]
    [L.IsRelational] (A B : ComputableCopy L)
    (hZero : Nonempty A.carrier ∨
      ∀ r : L.Relations 0,
        @Structure.RelMap L A.carrier A.str 0 r (finZeroElim : Fin 0 → A.carrier) ↔
        @Structure.RelMap L B.carrier B.str 0 r (finZeroElim : Fin 0 → B.carrier)) :
    isomorphismSpectrum (posRelLanguage L) (posRelCopy A) (posRelCopy B) =
      isomorphismSpectrum L A B := by
  let _ := A.str; let _ := B.str
  let _ := (posRelCopy A).str; let _ := (posRelCopy B).str
  ext d
  simp only [mem_isomorphismSpectrum_iff]
  constructor
  · rintro ⟨e, he⟩
    have hZ : ∀ r : L.Relations 0, Structure.RelMap r (finZeroElim : Fin 0 → A.carrier) ↔
        Structure.RelMap r (finZeroElim : Fin 0 → B.carrier) := by
      rcases hZero with ⟨⟨a₀⟩⟩ | h
      · intro r
        have hm := (e.map_rel (n := 1) (Sum.inl r) (fun _ ↦ a₀)).symm
        change Structure.RelMap (L := L) r finZeroElim ↔
          Structure.RelMap (L := L) r finZeroElim at hm
        exact hm
      · exact h
    refine ⟨(posRelEquivOfAgree L hZ).symm e, ?_⟩
    have hdeg : A.isoDeg ((posRelEquivOfAgree L hZ).symm e) = (posRelCopy A).isoDeg e := by
      rw [ComputableCopy.isoDeg_def, ComputableCopy.isoDeg_def, codedMapDeg_def, codedMapDeg_def]
      rfl
    exact hdeg.trans_le he
  · rintro ⟨e, he⟩
    have hZ : ∀ r : L.Relations 0, Structure.RelMap r (finZeroElim : Fin 0 → A.carrier) ↔
        Structure.RelMap r (finZeroElim : Fin 0 → B.carrier) := fun r ↦ by
      have h0 := e.map_rel (n := 0) r (finZeroElim : Fin 0 → A.carrier)
      have hc : (⇑e ∘ (finZeroElim : Fin 0 → A.carrier)) = (finZeroElim : Fin 0 → B.carrier) :=
        funext finZeroElim
      exact (hc ▸ h0).symm
    let e' : (posRelCopy A).carrier ≃[posRelLanguage L] (posRelCopy B).carrier :=
      posRelEquivOfAgree L hZ e
    refine ⟨e', ?_⟩
    have hdeg : (posRelCopy A).isoDeg e' = A.isoDeg e := by
      rw [ComputableCopy.isoDeg_def, ComputableCopy.isoDeg_def, codedMapDeg_def, codedMapDeg_def]
      rfl
    exact hdeg.trans_le he

end FirstOrder.Language
