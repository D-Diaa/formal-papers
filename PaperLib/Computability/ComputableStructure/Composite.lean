module

public import PaperLib.Computability.ComputableStructure.Basic
public import PaperLib.Computability.ComputableStructure.Dimension

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Computably Composite Structures

This module develops computably composite structures over positive-arity relational languages:

1. **Composite language and structure (`muLanguage`, `compositeLanguage`, `CompositeCarrier`,
   `compositeStructure`)**: adjoins the binary attachment predicate $\mu$ to `L_S` and `L_C` over
   the disjoint union `S ⊕ (Σ x : S, A x)`.
2. **Uniform computability and `ComputableCopy.composite`**: defines
   `ComputableCopy.IsUniformlyComputableOn`, proves computability of `compositeStructure` along
   `compCarrierTagEmb` (`isComputableOn_compositeStructure`), and lifts `S : ComputableCopy L_S`
   together with a uniformly computable family `A : S.carrier → ComputableCopy L_C` to
   `ComputableCopy.composite S A hA_unif`.

## Main declarations

- `FirstOrder.Language.muLanguage`, `FirstOrder.Language.compositeLanguage`,
  `FirstOrder.Language.muRelSymbol`, `FirstOrder.Language.baseRelSymbol`,
  `FirstOrder.Language.compRelSymbol`.
- `FirstOrder.Language.CompositeCarrier`, `FirstOrder.Language.compositeStructure`,
  `FirstOrder.Language.compCarrierTagEmb`,
  `FirstOrder.Language.isComputableOn_compositeStructure`,
  `FirstOrder.Language.ComputableCopy.IsUniformlyComputableOn`,
  `FirstOrder.Language.ComputableCopy.composite`,
  `FirstOrder.Language.ComputableCopy.compositeEquiv`,
  `FirstOrder.Language.ComputableCopy.isUniformlyComputableOn_of_isRelational_rel`.
-/

@[expose] public section

open scoped Computability
open Encodable

namespace FirstOrder.Language

open FirstOrder

/-! ### Private Helpers -/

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

private lemma computable_of_mem_or_const {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} (hp : ComputablePred p) {f g : α → β}
    (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ by classical exact if p a then f a else g a := by
  classical
  exact (Computable.cond hp.decide hf hg).of_eq fun a ↦ by by_cases ha : p a <;> simp [ha]

private lemma computableIn_if {O : Set (ℕ →. ℕ)} {p : ℕ → Prop} [DecidablePred p]
    (hp : ComputableIn O fun n ↦ decide (p n)) {f g : ℕ → ℕ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun n ↦ if p n then f n else g n :=
  (Nat.RecursiveIn.cond hp hf hg).of_eq fun n ↦ by by_cases h : p n <;> simp [h]

end Helpers

/-! ### 1. Composite Language, Carrier, and Structure -/

section CompositeDefs

/-- The single binary relation language `{μ}` used to bind component structures to base vertices. -/
def muLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

instance instIsRelationalMuLanguage : muLanguage.IsRelational := fun _ ↦ by
  change IsEmpty Empty; exact inferInstance

instance instIsEmptyMuRelationsZero : IsEmpty (muLanguage.Relations 0) := by
  change IsEmpty Empty; exact inferInstance

instance instComputableLanguageMuLanguage : ComputableLanguage muLanguage where
  encodeFunc {n} f := Empty.elim f
  encodeFunc_injective {n} f := Empty.elim f
  encodeRel {n} r := match n, r with | 2, () => 0
  encodeRel_injective {n} r₁ r₂ _ := by
    rcases n with _ | _ | _ | n
    · exact Empty.elim r₁
    · exact Empty.elim r₁
    · cases r₁; cases r₂; rfl
    · exact Empty.elim r₁
  computablePred_funcRange :=
    (PaperLib.ComputablePred.empty (α := ℕ × ℕ)).of_eq fun _ ↦
      ⟨False.elim, fun ⟨f, _⟩ ↦ Empty.elim f⟩
  computablePred_relRange := by
    have hp := computablePred_and
      (Computable.fst.computablePred_eq (Computable.const 2))
      (Computable.snd.computablePred_eq (Computable.const 0))
    refine hp.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨(), rfl⟩
    · rintro ⟨r, hr⟩
      rcases n with _ | _ | _ | k
      · exact Empty.elim r
      · exact Empty.elim r
      · cases r; exact ⟨rfl, hr.symm⟩
      · exact Empty.elim r

/-- The relational language of a composite structure over base language `L_S` and component
language `L_C`, adjoining the binary attachment predicate `μ` to `L_S` and `L_C`. -/
def compositeLanguage (L_S L_C : Language.{0, 0}) : Language.{0, 0} where
  Functions _ := Empty
  Relations n := muLanguage.Relations n ⊕ (L_S.Relations n ⊕ L_C.Relations n)

instance instIsRelationalCompositeLanguage (L_S L_C : Language.{0, 0}) :
    (compositeLanguage L_S L_C).IsRelational := fun _ ↦ by
  change IsEmpty Empty; exact inferInstance

instance instIsEmptyCompositeRelationsZero (L_S L_C : Language.{0, 0})
    [IsEmpty (L_S.Relations 0)] [IsEmpty (L_C.Relations 0)] :
    IsEmpty ((compositeLanguage L_S L_C).Relations 0) := by
  change IsEmpty (muLanguage.Relations 0 ⊕ (L_S.Relations 0 ⊕ L_C.Relations 0))
  exact instIsEmptySum

/-- Relation symbol encoding for `compositeLanguage L_S L_C`. -/
def compositeRelEnc {L_S L_C : Language.{0, 0}} [ComputableLanguage L_S]
    [ComputableLanguage L_C] {n : ℕ} : (compositeLanguage L_S L_C).Relations n → ℕ
  | Sum.inl r => match n, r with
    | 2, () => 0
    | 0, r => Empty.elim r
    | 1, r => Empty.elim r
    | _ + 3, r => Empty.elim r
  | Sum.inr (Sum.inl R) => 2 * (2 * ComputableLanguage.encodeRel (L := L_S) R) + 1
  | Sum.inr (Sum.inr Q) => 2 * (2 * ComputableLanguage.encodeRel (L := L_C) Q + 1) + 1

lemma compositeRelEnc_injective {L_S L_C : Language.{0, 0}} [ComputableLanguage L_S]
    [ComputableLanguage L_C] {n : ℕ} :
    Function.Injective (compositeRelEnc (L_S := L_S) (L_C := L_C) (n := n)) := by
  intro r₁ r₂ h
  rcases r₁ with r₁ | ⟨r₁ | r₁⟩ <;> rcases r₂ with r₂ | ⟨r₂ | r₂⟩
  · rcases n with _ | _ | _ | k
    · exact Empty.elim r₁
    · exact Empty.elim r₁
    · cases r₁; cases r₂; rfl
    · exact Empty.elim r₁
  · rcases n with _ | _ | _ | k <;> try exact Empty.elim r₁
    cases r₁; dsimp [compositeRelEnc] at h; omega
  · rcases n with _ | _ | _ | k <;> try exact Empty.elim r₁
    cases r₁; dsimp [compositeRelEnc] at h; omega
  · rcases n with _ | _ | _ | k <;> try exact Empty.elim r₂
    cases r₂; dsimp [compositeRelEnc] at h; omega
  · dsimp [compositeRelEnc] at h
    exact congrArg (Sum.inr ∘ Sum.inl)
      (ComputableLanguage.encodeRel_injective (L := L_S) (by omega))
  · dsimp [compositeRelEnc] at h; omega
  · rcases n with _ | _ | _ | k <;> try exact Empty.elim r₂
    cases r₂; dsimp [compositeRelEnc] at h; omega
  · dsimp [compositeRelEnc] at h; omega
  · dsimp [compositeRelEnc] at h
    exact congrArg (Sum.inr ∘ Sum.inr)
      (ComputableLanguage.encodeRel_injective (L := L_C) (by omega))

lemma computablePred_compositeRelRange (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] :
    ComputablePred fun p : ℕ × ℕ ↦
      ∃ r : (compositeLanguage L_S L_C).Relations p.1, compositeRelEnc r = p.2 := by
  have hmu := computablePred_and
    (Computable.fst.computablePred_eq (Computable.const 2))
    (Computable.snd.computablePred_eq (Computable.const 0))
  have hS := computablePred_and
    ((Primrec.nat_mod.to_comp.comp Computable.snd (Computable.const 2)).computablePred_eq
      (Computable.const 1)) <|
    computablePred_and
      ((Primrec.nat_mod.to_comp.comp
        (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2))
        (Computable.const 2)).computablePred_eq (Computable.const 0))
      (computablePred_comp_pred (relRange L_S) (computablePred_relRange L_S)
        (Computable.fst.pair
          (Primrec.nat_div.to_comp.comp
            (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2))
            (Computable.const 2))))
  have hC := computablePred_and
    ((Primrec.nat_mod.to_comp.comp Computable.snd (Computable.const 2)).computablePred_eq
      (Computable.const 1)) <|
    computablePred_and
      ((Primrec.nat_mod.to_comp.comp
        (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2))
        (Computable.const 2)).computablePred_eq (Computable.const 1))
      (computablePred_comp_pred (relRange L_C) (computablePred_relRange L_C)
        (Computable.fst.pair
          (Primrec.nat_div.to_comp.comp
            (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2))
            (Computable.const 2))))
  refine (computablePred_or hmu (computablePred_or hS hC)).of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hm1, hm2, hR⟩ | ⟨hm1, hm2, hQ⟩)
    · exact ⟨Sum.inl (), rfl⟩
    · rw [relRange_iff] at hR; obtain ⟨R, hR⟩ := hR
      refine ⟨Sum.inr (Sum.inl R), ?_⟩
      dsimp only [compositeRelEnc]; dsimp only at hR; omega
    · rw [relRange_iff] at hQ; obtain ⟨Q, hQ⟩ := hQ
      refine ⟨Sum.inr (Sum.inr Q), ?_⟩
      dsimp only [compositeRelEnc]; dsimp only at hQ; omega
  · rintro ⟨r, hr⟩
    rcases r with r | ⟨R | Q⟩
    · rcases n with _ | _ | _ | k <;> try exact Empty.elim r
      cases r; exact Or.inl ⟨rfl, hr.symm⟩
    · right; left
      dsimp only [compositeRelEnc] at hr
      refine ⟨by omega, by omega, ?_⟩
      rw [relRange_iff]; exact ⟨R, by dsimp only; omega⟩
    · right; right
      dsimp only [compositeRelEnc] at hr
      refine ⟨by omega, by omega, ?_⟩
      rw [relRange_iff]; exact ⟨Q, by dsimp only; omega⟩

instance instComputableLanguageCompositeLanguage (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] :
    ComputableLanguage (compositeLanguage L_S L_C) where
  encodeFunc {_} f := Empty.elim f
  encodeFunc_injective {_} f := Empty.elim f
  encodeRel {_} r := compositeRelEnc r
  encodeRel_injective {_} := compositeRelEnc_injective
  computablePred_funcRange :=
    (PaperLib.ComputablePred.empty (α := ℕ × ℕ)).of_eq fun _ ↦
      ⟨False.elim, fun ⟨f, _⟩ ↦ Empty.elim f⟩
  computablePred_relRange := computablePred_compositeRelRange L_S L_C

/-- The binary attachment symbol `μ` in `compositeLanguage L_S L_C`. -/
def muRelSymbol (L_S L_C : Language.{0, 0}) : (compositeLanguage L_S L_C).Relations 2 :=
  Sum.inl ()

/-- Embeds a base relation symbol `R : L_S.Relations n` into `compositeLanguage L_S L_C`. -/
def baseRelSymbol {L_S L_C : Language.{0, 0}} {n : ℕ} (R : L_S.Relations n) :
    (compositeLanguage L_S L_C).Relations n :=
  Sum.inr (Sum.inl R)

/-- Embeds a component relation symbol `Q : L_C.Relations n` into `compositeLanguage L_S L_C`. -/
def compRelSymbol {L_S L_C : Language.{0, 0}} {n : ℕ} (Q : L_C.Relations n) :
    (compositeLanguage L_S L_C).Relations n :=
  Sum.inr (Sum.inr Q)

@[simp]
theorem encodeRel_muRelSymbol (L_S L_C : Language.{0, 0})
    [ComputableLanguage L_S] [ComputableLanguage L_C] :
    ComputableLanguage.encodeRel (L := compositeLanguage L_S L_C) (muRelSymbol L_S L_C) = 0 := rfl

@[simp]
theorem encodeRel_baseRelSymbol {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C] {n : ℕ} (R : L_S.Relations n) :
    ComputableLanguage.encodeRel (L := compositeLanguage L_S L_C) (baseRelSymbol R) =
      2 * (2 * ComputableLanguage.encodeRel (L := L_S) R) + 1 := rfl

@[simp]
theorem encodeRel_compRelSymbol {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C] {n : ℕ} (Q : L_C.Relations n) :
    ComputableLanguage.encodeRel (L := compositeLanguage L_S L_C) (compRelSymbol Q) =
      2 * (2 * ComputableLanguage.encodeRel (L := L_C) Q + 1) + 1 := rfl

/-- Language homomorphism `L_S →ᴸ compositeLanguage L_S L_C`. -/
def compositeBaseLHom (L_S L_C : Language.{0, 0}) [L_S.IsRelational] :
    L_S →ᴸ compositeLanguage L_S L_C where
  onFunction {_} f := isEmptyElim f
  onRelation {_} R := baseRelSymbol R

/-- Language homomorphism `L_C →ᴸ compositeLanguage L_S L_C`. -/
def compositeCompLHom (L_S L_C : Language.{0, 0}) [L_C.IsRelational] :
    L_C →ᴸ compositeLanguage L_S L_C where
  onFunction {_} f := isEmptyElim f
  onRelation {_} Q := compRelSymbol Q

/-- The underlying disjoint carrier `S ⊕ (Σ x : S, A x)` of a composite structure `S[A]`. -/
abbrev CompositeCarrier (S : Type*) (A : S → Type*) : Type _ :=
  S ⊕ (Σ x : S, A x)

/-- Relation interpretation for `compositeLanguage L_S L_C` on `CompositeCarrier S A`. -/
def compositeRelMap {L_S L_C : Language.{0, 0}}
    {S : Type*} {A : S → Type*} [L_S.Structure S] [∀ x, L_C.Structure (A x)]
    {n : ℕ} : (compositeLanguage L_S L_C).Relations n →
      (Fin n → CompositeCarrier S A) → Prop
  | Sum.inl r, xs => match n, r with
    | 2, () =>
        (∃ x : S, ∃ a : A x, xs 0 = Sum.inr ⟨x, a⟩ ∧ xs 1 = Sum.inl x) ∨
        (∃ x : S, xs 0 = Sum.inl x ∧ xs 1 = Sum.inl x)
    | 0, r => Empty.elim r
    | 1, r => Empty.elim r
    | _ + 3, r => Empty.elim r
  | Sum.inr (Sum.inl R), xs =>
      ∃ xs' : Fin n → S, xs = (Sum.inl ∘ xs') ∧ Structure.RelMap R xs'
  | Sum.inr (Sum.inr Q), xs =>
      ∃ (x : S) (as' : Fin n → A x),
        xs = (fun i ↦ Sum.inr ⟨x, as' i⟩) ∧ Structure.RelMap Q as'

/-- The composite `(compositeLanguage L_S L_C)`-structure `S[A]` on `CompositeCarrier S A`. -/
@[instance_reducible]
def compositeStructure (L_S L_C : Language.{0, 0})
    (S : Type*) (A : S → Type*) [L_S.Structure S] [∀ x, L_C.Structure (A x)] :
    (compositeLanguage L_S L_C).Structure (CompositeCarrier S A) where
  funMap {n} f := ((instIsRelationalCompositeLanguage L_S L_C n).elim f)
  RelMap := @compositeRelMap L_S L_C S A _ _

section CompositeSimps

variable {L_S L_C : Language.{0, 0}} {S : Type*} {A : S → Type*}
  [L_S.Structure S] [∀ x, L_C.Structure (A x)]

@[simp]
theorem composite_relMap_mu (z₁ z₂ : CompositeCarrier S A) :
    @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
      (compositeStructure L_S L_C S A) 2 (muRelSymbol L_S L_C) ![z₁, z₂] ↔
      (∃ x : S, ∃ a : A x, z₁ = Sum.inr ⟨x, a⟩ ∧ z₂ = Sum.inl x) ∨
      (∃ x : S, z₁ = Sum.inl x ∧ z₂ = Sum.inl x) := by
  change ((∃ x : S, ∃ a : A x,
      (![z₁, z₂] : Fin 2 → CompositeCarrier S A) 0 = Sum.inr ⟨x, a⟩ ∧
      (![z₁, z₂] : Fin 2 → CompositeCarrier S A) 1 = Sum.inl x) ∨
    (∃ x : S, (![z₁, z₂] : Fin 2 → CompositeCarrier S A) 0 = Sum.inl x ∧
      (![z₁, z₂] : Fin 2 → CompositeCarrier S A) 1 = Sum.inl x)) ↔ _
  simp

theorem composite_relMap_base_iff_exists {n : ℕ} (R : L_S.Relations n)
    (xs : Fin n → CompositeCarrier S A) :
    @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
      (compositeStructure L_S L_C S A) n (baseRelSymbol R) xs ↔
      ∃ xs' : Fin n → S, xs = Sum.inl ∘ xs' ∧ Structure.RelMap R xs' := Iff.rfl

theorem composite_relMap_comp_iff_exists {n : ℕ} (Q : L_C.Relations n)
    (xs : Fin n → CompositeCarrier S A) :
    @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
      (compositeStructure L_S L_C S A) n (compRelSymbol Q) xs ↔
      ∃ (x : S) (as' : Fin n → A x),
        xs = (fun i ↦ Sum.inr ⟨x, as' i⟩) ∧ Structure.RelMap Q as' := Iff.rfl

@[simp]
theorem composite_relMap_base {n : ℕ} (R : L_S.Relations n) (xs : Fin n → S) :
    @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
      (compositeStructure L_S L_C S A) n (baseRelSymbol R) (Sum.inl ∘ xs) ↔
      Structure.RelMap R xs := by
  rw [composite_relMap_base_iff_exists]
  constructor
  · rintro ⟨xs', hxs, hrel⟩
    have hfun : xs = xs' := funext fun i ↦ Sum.inl.inj (congrFun hxs i)
    exact hfun ▸ hrel
  · intro hrel; exact ⟨xs, rfl, hrel⟩

@[simp]
theorem composite_relMap_comp [IsEmpty (L_C.Relations 0)]
    {n : ℕ} (Q : L_C.Relations n) (x : S) (as' : Fin n → A x) :
    @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
      (compositeStructure L_S L_C S A) n (compRelSymbol Q) (fun i ↦ Sum.inr ⟨x, as' i⟩) ↔
      Structure.RelMap Q as' := by
  rw [composite_relMap_comp_iff_exists]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isEmptyElim Q
  · constructor
    · rintro ⟨x', as'', hEq, hrel⟩
      have hi0 := Sum.inr.inj (congrFun hEq ⟨0, hn⟩)
      obtain rfl : x = x' := congrArg Sigma.fst hi0
      have has : as' = as'' := funext fun i ↦ eq_of_heq
        ((Sigma.mk.inj_iff.mp (Sum.inr.inj (congrFun hEq i))).2)
      exact has ▸ hrel
    · intro hrel; exact ⟨x, as', rfl, hrel⟩

theorem mem_base_iff_relMap_mu_self (z : CompositeCarrier S A) :
    (∃ x : S, z = Sum.inl x) ↔
      @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
        (compositeStructure L_S L_C S A) 2 (muRelSymbol L_S L_C) ![z, z] := by
  rw [composite_relMap_mu]
  constructor
  · rintro ⟨x, rfl⟩; exact Or.inr ⟨x, rfl, rfl⟩
  · rintro (⟨x, a, h1, h2⟩ | ⟨x, hx, _⟩)
    · rw [h1] at h2; cases h2
    · exact ⟨x, hx⟩

theorem mem_comp_iff_relMap_mu_ne (z : CompositeCarrier S A) (x : S) :
    (∃ a : A x, z = Sum.inr ⟨x, a⟩) ↔
      @Structure.RelMap (compositeLanguage L_S L_C) (CompositeCarrier S A)
        (compositeStructure L_S L_C S A) 2 (muRelSymbol L_S L_C) ![z, Sum.inl x] ∧
      z ≠ Sum.inl x := by
  rw [composite_relMap_mu]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Or.inl ⟨x, a, rfl, rfl⟩, by simp⟩
  · rintro ⟨⟨x', a', h1, h2⟩ | ⟨x', h1, h2⟩, hne⟩
    · obtain rfl : x' = x := (Sum.inl.inj h2).symm
      exact ⟨a', h1⟩
    · obtain rfl : x' = x := (Sum.inl.inj h2).symm
      exact absurd h1 hne

end CompositeSimps

end CompositeDefs

/-! ### 3. Computability of Composite Structures and Copy Construction -/

section CompositeComputable

/-- Uniform computability of a family of `ComputableCopy L` indexed by `U : Set ℕ`. -/
def ComputableCopy.IsUniformlyComputableOn {L : Language.{0, 0}} [ComputableLanguage L]
    (U : Set ℕ) (A : U → ComputableCopy L) : Prop :=
  ComputablePred (· ∈ U) ∧
  ComputablePred (fun p : ℕ × ℕ ↦ ∃ h : p.1 ∈ U, p.2 ∈ (A ⟨p.1, h⟩).carrier) ∧
  ComputablePred (fun p : ℕ × ℕ ↦ ∃ h : p.1 ∈ U, p.2 ∈ (A ⟨p.1, h⟩).diagram)

theorem ComputableCopy.IsUniformlyComputableOn.ofFamilyOn {L : Language.{0, 0}}
    [ComputableLanguage L] {U : Set ℕ} (F : ℕ → ComputableCopy L)
    (hF : @IsUniformlyComputableFamilyOn L _ U (fun n ↦ (F n).carrier)
      (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩) (fun n ↦ (F n).str)) :
    ComputableCopy.IsUniformlyComputableOn U (fun x ↦ F x.1) := by
  refine ⟨hF.1, ?_, ?_⟩
  · refine hF.2.1.of_eq fun ⟨n, b⟩ ↦ ⟨fun ⟨hn, hb⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hb⟩ ↦ ⟨hn, ?_⟩⟩
    · simpa using hb
    · simpa using hb
  · refine hF.2.2.of_eq fun ⟨n, c⟩ ↦ ⟨fun ⟨hn, hc⟩ ↦ ⟨hn, hc⟩, fun ⟨hn, hc⟩ ↦ ⟨hn, hc⟩⟩

theorem ComputableCopy.isUniformlyComputableOn_iff_exists_code {L : Language.{0, 0}}
    [ComputableLanguage L] (U : Set ℕ) (A : U → ComputableCopy L) :
    ComputableCopy.IsUniformlyComputableOn U A ↔
      ComputablePred (· ∈ U) ∧
      ∃ f : ℕ → Nat.Partrec.Code, Computable f ∧
        ∀ i (hi : i ∈ U) (c : ℕ),
          (f i).eval c = Part.some ((A ⟨i, hi⟩).diagram.indicator 1 c) := by
  classical
  constructor
  · rintro ⟨hU, _, hD⟩
    refine ⟨hU, ?_⟩
    let P : ℕ → ℕ → Prop := fun i c ↦ ∃ h : i ∈ U, c ∈ (A ⟨i, h⟩).diagram
    let chi : ℕ → ℕ := fun z ↦ if P z.unpair.1 z.unpair.2 then 1 else 0
    have hchi : Computable chi := ComputablePred.ite (Computable.const 1) (Computable.const 0)
      (computablePred_comp_pred (fun q : ℕ × ℕ ↦ P q.1 q.2) hD Computable.unpair)
    obtain ⟨cD, hcD⟩ := Nat.Partrec.Code.exists_code.mp hchi.partrec
    refine ⟨cD.curry,
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cD) Primrec.id).to_comp,
      fun i hi c ↦ ?_⟩
    rw [Nat.Partrec.Code.eval_curry]
    have hspec : cD.eval (Nat.pair i c) = Part.some (chi (Nat.pair i c)) := by
      simpa [Encodable.decode_nat, encode_nat] using congrFun hcD (Nat.pair i c)
    rw [hspec]; dsimp only [chi]; rw [Nat.unpair_pair]
    split_ifs with hc
    · rw [Set.indicator_of_mem (by obtain ⟨hi', hmem⟩ := hc; exact hmem), Pi.one_apply]
    · have hc' : c ∉ (A ⟨i, hi⟩).diagram := fun hmem ↦ hc ⟨hi, hmem⟩
      rw [Set.indicator_of_notMem hc']
  · rintro ⟨hU, f, hf, hfSpec⟩
    have hD : ComputablePred fun p : ℕ × ℕ ↦ ∃ h : p.1 ∈ U, p.2 ∈ (A ⟨p.1, h⟩).diagram := by
      let g : ℕ × ℕ →. ℕ := fun p ↦
        bif decide (p.1 ∈ U) then (f p.1).eval p.2 else Part.some 0
      have hg : Partrec g := Partrec.cond (hU.decide.comp Computable.fst)
        (Nat.Partrec.Code.eval_part.comp (hf.comp Computable.fst) Computable.snd)
        (Computable.const 0).partrec
      let gTot : ℕ × ℕ → ℕ := fun p ↦
        if h : p.1 ∈ U then (A ⟨p.1, h⟩).diagram.indicator 1 p.2 else 0
      have hgTot : Computable gTot := hg.of_eq_tot fun p ↦ by
        by_cases hp : p.1 ∈ U <;> simp [g, gTot, hp, fun h ↦ hfSpec p.1 h p.2]
      refine (hgTot.computablePred_eq (Computable.const 1)).of_eq fun p ↦ ?_
      dsimp only [gTot]; by_cases hp : p.1 ∈ U <;> simp [hp, Set.indicator]
    have hC : ComputablePred fun p : ℕ × ℕ ↦ ∃ h : p.1 ∈ U, p.2 ∈ (A ⟨p.1, h⟩).carrier := by
      refine (computablePred_comp_pred
        (fun p : ℕ × ℕ ↦ ∃ h : p.1 ∈ U, p.2 ∈ (A ⟨p.1, h⟩).diagram) hD
        (Computable.fst.pair (primrec₂_eqAtomCode.to_comp.comp Computable.snd
          Computable.snd))).of_eq fun ⟨n, x⟩ ↦ ?_
      refine exists_congr fun hn ↦ ?_
      simp [ComputableCopy.diagram_def]
    exact ⟨hU, hC, hD⟩

/-- Pairing embedding `CompositeCarrier S A ↪ ℕ` mapping `Sum.inl x` to `Nat.pair 0 (ι_S x)` and
`Sum.inr ⟨x, a⟩` to `Nat.pair 1 (Nat.pair (ι_S x) (ι_A x a))`. -/
def compCarrierTagEmb {S : Type*} {A : S → Type*}
    (ι_S : S ↪ ℕ) (ι_A : ∀ x : S, A x ↪ ℕ) : CompositeCarrier S A ↪ ℕ where
  toFun
    | Sum.inl x => Nat.pair 0 (ι_S x)
    | Sum.inr ⟨x, a⟩ => Nat.pair 1 (Nat.pair (ι_S x) (ι_A x a))
  inj' z₁ z₂ h := by
    rcases z₁ with x₁ | ⟨x₁, a₁⟩ <;> rcases z₂ with x₂ | ⟨x₂, a₂⟩
    · simp only [Nat.pair_eq_pair, true_and] at h
      exact congrArg Sum.inl (ι_S.injective h)
    · simp only [Nat.pair_eq_pair] at h; omega
    · simp only [Nat.pair_eq_pair] at h; omega
    · simp only [Nat.pair_eq_pair, true_and] at h
      obtain rfl : x₁ = x₂ := ι_S.injective h.1
      exact congrArg (fun a ↦ (Sum.inr ⟨x₁, a⟩ : CompositeCarrier S A))
        ((ι_A x₁).injective h.2)

@[simp]
theorem compCarrierTagEmb_inl {S : Type*} {A : S → Type*}
    (ι_S : S ↪ ℕ) (ι_A : ∀ x : S, A x ↪ ℕ) (x : S) :
    compCarrierTagEmb ι_S ι_A (Sum.inl x) = Nat.pair 0 (ι_S x) := rfl

@[simp]
theorem compCarrierTagEmb_inr {S : Type*} {A : S → Type*}
    (ι_S : S ↪ ℕ) (ι_A : ∀ x : S, A x ↪ ℕ) (x : S) (a : A x) :
    compCarrierTagEmb ι_S ι_A (Sum.inr ⟨x, a⟩) = Nat.pair 1 (Nat.pair (ι_S x) (ι_A x a)) := rfl

/-- Computability of `compositeStructure` along `compCarrierTagEmb ι_S ι_A`. -/
theorem isComputableOn_compositeStructure {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    [L_S.IsRelational] [IsEmpty (L_C.Relations 0)]
    {S : Type*} {A : S → Type*} [L_S.Structure S] [∀ x, L_C.Structure (A x)]
    (ι_S : S ↪ ℕ) (ι_A : ∀ x : S, A x ↪ ℕ)
    (hS : IsComputableOn L_S ι_S)
    (hA_range : ComputablePred fun p : ℕ × ℕ ↦
      ∃ x : S, ι_S x = p.1 ∧ p.2 ∈ Set.range (ι_A x))
    (hA_rel : ComputablePred fun q : ℕ × ℕ × ℕ × List ℕ ↦
      ∃ (x : S) (r : L_C.Relations q.2.1) (as' : Fin q.2.1 → A x),
        ι_S x = q.1 ∧ ComputableLanguage.encodeRel r = q.2.2.1 ∧
        (List.ofFn fun i ↦ ι_A x (as' i)) = q.2.2.2 ∧ Structure.RelMap r as') :
    @IsComputableOn (compositeLanguage L_S L_C) _ (CompositeCarrier S A)
      (compCarrierTagEmb ι_S ι_A) (compositeStructure L_S L_C S A) := by
  classical
  let _ := compositeStructure L_S L_C S A
  let ι := compCarrierTagEmb ι_S ι_A
  rw [@isComputableOn_of_isRelational_iff (compositeLanguage L_S L_C) _ _
    (CompositeCarrier S A) ι (compositeStructure L_S L_C S A)]
  have hS_unif := (@isComputableOn_of_isRelational_iff L_S _ _ S ι_S _).mp hS
  let rangeP : ℕ × ℕ → Prop := fun p ↦ ∃ x : S, ι_S x = p.1 ∧ p.2 ∈ Set.range (ι_A x)
  have hRange : ComputablePred (· ∈ Set.range ι) := by
    have hp := computablePred_or
      (computablePred_and
        ((Computable.fst.comp Computable.unpair).computablePred_eq (Computable.const 0))
        (computablePred_comp_pred (· ∈ Set.range ι_S) hS_unif.1
          (Computable.snd.comp Computable.unpair)))
      (computablePred_and
        ((Computable.fst.comp Computable.unpair).computablePred_eq (Computable.const 1))
        (computablePred_comp_pred rangeP hA_range
          (Computable.unpair.comp (Computable.snd.comp Computable.unpair))))
    refine hp.of_eq fun z ↦ ⟨?_, ?_⟩
    · rintro (⟨h0, x, hx⟩ | ⟨h1, x, hx, a, ha⟩)
      · exact ⟨Sum.inl x, by rw [compCarrierTagEmb_inl, hx, ← h0, Nat.pair_unpair]⟩
      · refine ⟨Sum.inr ⟨x, a⟩, ?_⟩
        rw [compCarrierTagEmb_inr, hx, ha, Nat.pair_unpair, ← h1, Nat.pair_unpair]
    · rintro ⟨x | ⟨x, a⟩, rfl⟩
      · left; exact ⟨by simp [ι], x, by simp [ι]⟩
      · right; exact ⟨by simp [ι], x, by simp [ι], a, by simp [ι]⟩
  refine ⟨hRange, ?_⟩
  let allTag0 : ComputablePred fun l : List ℕ ↦
      ∀ c ∈ l, c.unpair.1 = 0 ∧ c.unpair.2 ∈ Set.range ι_S :=
    ComputablePred.forall_mem_list Computable.id <|
      computablePred_and
        ((Computable.fst.comp (Computable.unpair.comp Computable.snd)).computablePred_eq
          (Computable.const 0))
        (computablePred_comp_pred (· ∈ Set.range ι_S) hS_unif.1
          (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  let hall1 : ComputablePred fun q : ℕ × List ℕ ↦
      ∀ c ∈ q.2, c.unpair.1 = 1 ∧ c.unpair.2.unpair.1 = q.1 ∧
        ∃ x : S, ι_S x = q.1 ∧ c.unpair.2.unpair.2 ∈ Set.range (ι_A x) := by
    have hinner : ComputablePred fun p : (ℕ × List ℕ) × ℕ ↦
        p.2.unpair.1 = 1 ∧ p.2.unpair.2.unpair.1 = p.1.1 ∧
        rangeP (p.2.unpair.2.unpair.1, p.2.unpair.2.unpair.2) :=
      computablePred_and
        ((Computable.fst.comp (Computable.unpair.comp Computable.snd)).computablePred_eq
          (Computable.const 1)) <|
        computablePred_and
          ((Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
            (Computable.unpair.comp Computable.snd)))).computablePred_eq
            (Computable.fst.comp Computable.fst))
          (computablePred_comp_pred rangeP hA_range
            (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))))
    refine (ComputablePred.forall_mem_list Computable.snd hinner).of_eq fun q ↦
      forall₂_congr fun c _ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨hx, x, hxq, ha⟩; exact ⟨hx, x, hx ▸ hxq, ha⟩
    · rintro ⟨hx, x, hxq, ha⟩; exact ⟨hx, x, hx.symm ▸ hxq, ha⟩
  have hMu : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      p.1 = 2 ∧ p.2.1 = 0 ∧ p.2.2.length = 2 ∧
      p.2.2[0]?.getD 0 ∈ Set.range ι ∧ p.2.2[1]?.getD 0 ∈ Set.range ι ∧
      ((p.2.2[0]?.getD 0).unpair.1 = 1 ∧ (p.2.2[1]?.getD 0).unpair.1 = 0 ∧
          (p.2.2[0]?.getD 0).unpair.2.unpair.1 = (p.2.2[1]?.getD 0).unpair.2 ∨
       (p.2.2[0]?.getD 0).unpair.1 = 0 ∧ (p.2.2[1]?.getD 0).unpair.1 = 0 ∧
          (p.2.2[0]?.getD 0).unpair.2 = (p.2.2[1]?.getD 0).unpair.2) := by
    let get0 : ℕ × ℕ × List ℕ → ℕ := fun p ↦ p.2.2[0]?.getD 0
    let get1 : ℕ × ℕ × List ℕ → ℕ := fun p ↦ p.2.2[1]?.getD 0
    have hg0 : Computable get0 := Primrec.option_getD.to_comp.comp
      (Primrec.list_getElem?.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
      (Computable.const 0)
    have hg1 : Computable get1 := Primrec.option_getD.to_comp.comp
      (Primrec.list_getElem?.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 1))
      (Computable.const 0)
    exact computablePred_and (Computable.fst.computablePred_eq (Computable.const 2)) <|
      computablePred_and
        ((Computable.fst.comp Computable.snd).computablePred_eq (Computable.const 0)) <|
      computablePred_and
        ((Computable.list_length.comp (Computable.snd.comp Computable.snd)).computablePred_eq
          (Computable.const 2)) <|
      computablePred_and (computablePred_comp_pred (· ∈ Set.range ι) hRange hg0) <|
      computablePred_and (computablePred_comp_pred (· ∈ Set.range ι) hRange hg1) <|
      computablePred_or
        (computablePred_and
          ((Computable.fst.comp (Computable.unpair.comp hg0)).computablePred_eq
            (Computable.const 1))
          (computablePred_and
            ((Computable.fst.comp (Computable.unpair.comp hg1)).computablePred_eq
              (Computable.const 0))
            ((Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
              (Computable.unpair.comp hg0)))).computablePred_eq
              (Computable.snd.comp (Computable.unpair.comp hg1)))))
        (computablePred_and
          ((Computable.fst.comp (Computable.unpair.comp hg0)).computablePred_eq
            (Computable.const 0))
          (computablePred_and
            ((Computable.fst.comp (Computable.unpair.comp hg1)).computablePred_eq
              (Computable.const 0))
            ((Computable.snd.comp (Computable.unpair.comp hg0)).computablePred_eq
              (Computable.snd.comp (Computable.unpair.comp hg1)))))
  let sRelP : ℕ × ℕ × List ℕ → Prop := fun p ↦
    ∃ (r : L_S.Relations p.1) (xs : Fin p.1 → S),
      ComputableLanguage.encodeRel r = p.2.1 ∧
      (List.ofFn fun i ↦ ι_S (xs i)) = p.2.2 ∧ Structure.RelMap r xs
  let cRelP : ℕ × ℕ × ℕ × List ℕ → Prop := fun q ↦
    ∃ (x : S) (r : L_C.Relations q.2.1) (as' : Fin q.2.1 → A x),
      ι_S x = q.1 ∧ ComputableLanguage.encodeRel r = q.2.2.1 ∧
      (List.ofFn fun i ↦ ι_A x (as' i)) = q.2.2.2 ∧ Structure.RelMap r as'
  have hBase : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      p.2.1 % 2 = 1 ∧ (p.2.1 / 2) % 2 = 0 ∧
      (∀ c ∈ p.2.2, c.unpair.1 = 0 ∧ c.unpair.2 ∈ Set.range ι_S) ∧
      sRelP (p.1, (p.2.1 / 2) / 2, p.2.2.map fun c ↦ c.unpair.2) := by
    have hmap : Computable fun l : List ℕ ↦ l.map (fun c ↦ c.unpair.2) :=
      Computable.list_map Computable.id
        (Computable.snd.comp (Computable.unpair.comp Computable.snd))
    exact computablePred_and
      ((Primrec.nat_mod.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.const 2)).computablePred_eq (Computable.const 1)) <|
      computablePred_and
        ((Primrec.nat_mod.to_comp.comp
          (Primrec.nat_div.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 2))
          (Computable.const 2)).computablePred_eq (Computable.const 0)) <|
      computablePred_and
        (computablePred_comp_pred _ allTag0 (Computable.snd.comp Computable.snd)) <|
        computablePred_comp_pred sRelP hS_unif.2
          (Computable.fst.pair
            ((Primrec.nat_div.to_comp.comp
              (Primrec.nat_div.to_comp.comp (Computable.fst.comp Computable.snd)
                (Computable.const 2))
              (Computable.const 2)).pair (hmap.comp (Computable.snd.comp Computable.snd))))
  have hComp : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
      p.2.1 % 2 = 1 ∧ (p.2.1 / 2) % 2 = 1 ∧
      0 < p.2.2.length ∧
      (∀ c ∈ p.2.2, c.unpair.1 = 1 ∧
        c.unpair.2.unpair.1 = (p.2.2[0]?.getD 0).unpair.2.unpair.1 ∧
        ∃ x : S, ι_S x = (p.2.2[0]?.getD 0).unpair.2.unpair.1 ∧
          c.unpair.2.unpair.2 ∈ Set.range (ι_A x)) ∧
      cRelP ((p.2.2[0]?.getD 0).unpair.2.unpair.1, p.1, (p.2.1 / 2) / 2,
        p.2.2.map fun c ↦ c.unpair.2.unpair.2) := by
    let xCodeFn : ℕ × ℕ × List ℕ → ℕ := fun p ↦ (p.2.2[0]?.getD 0).unpair.2.unpair.1
    have hxCode : Computable xCodeFn := Computable.fst.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp
        (Primrec.option_getD.to_comp.comp
          (Primrec.list_getElem?.to_comp.comp (Computable.snd.comp Computable.snd)
            (Computable.const 0)) (Computable.const 0)))))
    have hmap : Computable fun l : List ℕ ↦ l.map (fun c ↦ c.unpair.2.unpair.2) :=
      Computable.list_map Computable.id
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp
          (Computable.unpair.comp Computable.snd))))
    exact computablePred_and
      ((Primrec.nat_mod.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.const 2)).computablePred_eq (Computable.const 1)) <|
      computablePred_and
        ((Primrec.nat_mod.to_comp.comp
          (Primrec.nat_div.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 2))
          (Computable.const 2)).computablePred_eq (Computable.const 1)) <|
      computablePred_and
        (computablePred_comp_pred (fun k : ℕ ↦ 0 < k)
          (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id).computablePred
          (Computable.list_length.comp (Computable.snd.comp Computable.snd))) <|
      computablePred_and
        (computablePred_comp_pred _ hall1 (hxCode.pair (Computable.snd.comp Computable.snd))) <|
        computablePred_comp_pred cRelP hA_rel
          (hxCode.pair (Computable.fst.pair
            ((Primrec.nat_div.to_comp.comp
              (Primrec.nat_div.to_comp.comp (Computable.fst.comp Computable.snd)
                (Computable.const 2))
              (Computable.const 2)).pair (hmap.comp (Computable.snd.comp Computable.snd)))))
  refine (computablePred_or hMu (computablePred_or hBase hComp)).of_eq fun ⟨n, rCode, args⟩ ↦ ?_
  constructor
  · rintro (⟨rfl, hr0, hlen, hg0, hg1, hcase⟩ | ⟨hm1, hm2, hall, r, xs, hr, hmap, hrel⟩ |
      ⟨hm1, hm2, hlenPos, hall, x, r, as', hxCode, hr, hmap, hrel⟩)
    · rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
      obtain ⟨z₀, hz₀⟩ := hg0; obtain ⟨z₁, hz₁⟩ := hg1
      dsimp only at hz₀ hz₁ hcase
      refine ⟨muRelSymbol L_S L_C, ![z₀, z₁], ?_, by simp [hz₀, hz₁], ?_⟩
      · rw [encodeRel_muRelSymbol, hr0]
      · rw [composite_relMap_mu]
        rcases hcase with ⟨ha1, hb0, hxab⟩ | ⟨ha0, hb0, hxab⟩
        · left
          rcases z₀ with x₀ | ⟨x₀, a₀⟩ <;> rcases z₁ with x₁ | ⟨x₁, b₁⟩
          · simp only [ι, compCarrierTagEmb_inl] at hz₀; rw [← hz₀] at ha1; simp at ha1
          · simp only [ι, compCarrierTagEmb_inr] at hz₁; rw [← hz₁] at hb0; simp at hb0
          · simp only [ι, compCarrierTagEmb_inr, compCarrierTagEmb_inl] at hz₀ hz₁
            rw [← hz₀, ← hz₁] at hxab
            simp only [Nat.unpair_pair] at hxab
            exact ⟨x₀, a₀, rfl, congrArg Sum.inl (ι_S.injective hxab.symm)⟩
          · simp only [ι, compCarrierTagEmb_inr] at hz₁; rw [← hz₁] at hb0; simp at hb0
        · right
          rcases z₀ with x₀ | ⟨x₀, a₀⟩ <;> rcases z₁ with x₁ | ⟨x₁, b₁⟩
          · simp only [ι, compCarrierTagEmb_inl] at hz₀ hz₁
            rw [← hz₀, ← hz₁] at hxab
            simp only [Nat.unpair_pair] at hxab
            exact ⟨x₀, rfl, congrArg Sum.inl (ι_S.injective hxab.symm)⟩
          · simp only [ι, compCarrierTagEmb_inr] at hz₁; rw [← hz₁] at hb0; simp at hb0
          · simp only [ι, compCarrierTagEmb_inr] at hz₀; rw [← hz₀] at ha0; simp at ha0
          · simp only [ι, compCarrierTagEmb_inr] at hz₀; rw [← hz₀] at ha0; simp at ha0
    · refine ⟨baseRelSymbol r, Sum.inl ∘ xs, ?_, ?_, (composite_relMap_base r xs).mpr hrel⟩
      · rw [encodeRel_baseRelSymbol]; dsimp only [sRelP] at hr; dsimp only at hr hm1 hm2 ⊢; omega
      · have hlen' : args.length = n := by
          have := congrArg List.length hmap; simp only [List.length_ofFn, List.length_map] at this
          exact this.symm
        refine List.ext_getElem (by simp [hlen']) fun i hi₁ hi₂ ↦ ?_
        have hi_lt : i < n := by simpa using hi₁
        have halli := (List.forall_mem_iff_getElem.mp hall) i (hlen' ▸ hi_lt)
        have hmi := congrArg (·[i]?) hmap
        simp only [List.getElem?_ofFn, hi_lt, ↓reduceDIte, List.getElem?_map,
          List.getElem?_eq_getElem (hlen'.symm ▸ hi_lt), Option.map_some, Option.some.injEq] at hmi
        simp only [List.getElem_ofFn, Function.comp_apply, ι, compCarrierTagEmb_inl]
        rw [hmi, ← halli.1, Nat.pair_unpair]
    · refine ⟨compRelSymbol r, fun i ↦ Sum.inr ⟨x, as' i⟩, ?_, ?_,
        (composite_relMap_comp r x as').mpr hrel⟩
      · rw [encodeRel_compRelSymbol]; dsimp only [cRelP] at hr; dsimp only at hr hm1 hm2 ⊢; omega
      · have hlen' : args.length = n := by
          have := congrArg List.length hmap; simp only [List.length_ofFn, List.length_map] at this
          exact this.symm
        refine List.ext_getElem (by simp [hlen']) fun i hi₁ hi₂ ↦ ?_
        have hi_lt : i < n := by simpa using hi₁
        have halli := (List.forall_mem_iff_getElem.mp hall) i (hlen' ▸ hi_lt)
        have hmi := congrArg (·[i]?) hmap
        simp only [List.getElem?_ofFn, hi_lt, ↓reduceDIte, List.getElem?_map,
          List.getElem?_eq_getElem (hlen'.symm ▸ hi_lt), Option.map_some, Option.some.injEq] at hmi
        have hfst : args[i].unpair.2.unpair.1 = ι_S x := halli.2.1.trans hxCode.symm
        have hpair : Nat.pair 1 (Nat.pair (ι_S x) (ι_A x (as' ⟨i, hi_lt⟩))) = args[i] := by
          rw [← hfst, hmi, Nat.pair_unpair, ← halli.1, Nat.pair_unpair]
        simpa [ι, compCarrierTagEmb_inr] using hpair
  · rintro ⟨r, xs, hr, hargs, hrel⟩
    rcases r with r | ⟨r | r⟩
    · rcases n with _ | _ | _ | k
      · exact Empty.elim r
      · exact Empty.elim r
      · left; cases r
        have hmu : rCode = 0 := by
          change ComputableLanguage.encodeRel (muRelSymbol L_S L_C) = rCode at hr
          rw [encodeRel_muRelSymbol] at hr; exact hr.symm
        have hxs : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
        have hmu' : (∃ x : S, ∃ a : A x, xs 0 = Sum.inr ⟨x, a⟩ ∧ xs 1 = Sum.inl x) ∨
            (∃ x : S, xs 0 = Sum.inl x ∧ xs 1 = Sum.inl x) :=
          (composite_relMap_mu (xs 0) (xs 1)).mp (hxs ▸ hrel)
        have hargs' : args = List.ofFn fun i ↦ ι (xs i) := hargs.symm
        have ha0 : args[0]?.getD 0 = ι (xs 0) := by rw [hargs']; simp
        have ha1 : args[1]?.getD 0 = ι (xs 1) := by rw [hargs']; simp
        refine ⟨rfl, hmu, by rw [hargs']; simp, ⟨xs 0, ha0.symm⟩, ⟨xs 1, ha1.symm⟩, ?_⟩
        rw [ha0, ha1]
        rcases hmu' with ⟨x, a, h0, h1⟩ | ⟨x, h0, h1⟩
        · left; simp [h0, h1, ι]
        · right; simp [h0, h1, ι]
      · exact Empty.elim r
    · right; left
      obtain ⟨xs', rfl, hrel'⟩ := (composite_relMap_base_iff_exists r xs).mp hrel
      have hr' : ComputableLanguage.encodeRel (L := compositeLanguage L_S L_C)
          (baseRelSymbol r) = rCode := hr
      rw [encodeRel_baseRelSymbol] at hr'
      have hmod1 : rCode % 2 = 1 := by omega
      have hmod2 : (rCode / 2) % 2 = 0 := by omega
      have henc : ComputableLanguage.encodeRel (L := L_S) r = (rCode / 2) / 2 := by omega
      refine ⟨hmod1, hmod2, ?_, r, xs', henc, ?_, hrel'⟩
      · intro c hc; rw [← hargs, List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; simp [ι]
      · rw [← hargs, List.map_ofFn]
        change (List.ofFn fun i ↦ ι_S (xs' i)) = List.ofFn fun i ↦ (ι (Sum.inl (xs' i))).unpair.2
        simp [ι]
    · right; right
      obtain ⟨x, as', rfl, hrel'⟩ := (composite_relMap_comp_iff_exists r xs).mp hrel
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact isEmptyElim r
      · have hr' : ComputableLanguage.encodeRel (L := compositeLanguage L_S L_C)
            (compRelSymbol r) = rCode := hr
        rw [encodeRel_compRelSymbol] at hr'
        have hmod1 : rCode % 2 = 1 := by omega
        have hmod2 : (rCode / 2) % 2 = 1 := by omega
        have henc : ComputableLanguage.encodeRel (L := L_C) r = (rCode / 2) / 2 := by omega
        have hargs' : args = List.ofFn fun i ↦ ι (Sum.inr ⟨x, as' i⟩) := hargs.symm
        have ha0 : (args[0]?.getD 0).unpair.2.unpair.1 = ι_S x := by
          rw [hargs']; simp [hn, ι]
        refine ⟨hmod1, hmod2, by rw [hargs']; simp [hn], ?_, x, r, as', ha0.symm, henc, ?_, hrel'⟩
        · intro c hc; rw [hargs', List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc
          simp [ι, ha0]
        · rw [hargs', List.map_ofFn]
          change (List.ofFn fun i ↦ ι_A x (as' i)) =
            List.ofFn fun i ↦ (ι (Sum.inr ⟨x, as' i⟩)).unpair.2.unpair.2
          simp [ι]

/-- Canonical tag embedding `CompositeCarrier S.carrier (fun x ↦ (A x).carrier) ↪ ℕ`. -/
def ComputableCopy.compositeEmb {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C) :
    CompositeCarrier S.carrier (fun x ↦ (A x).carrier) ↪ ℕ :=
  compCarrierTagEmb ⟨Subtype.val, Subtype.val_injective⟩
    (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)

theorem ComputableCopy.compositeEmb_def {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C) :
    ComputableCopy.compositeEmb S A =
      compCarrierTagEmb ⟨Subtype.val, Subtype.val_injective⟩
        (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩) := rfl

@[simp]
theorem ComputableCopy.compositeEmb_inl {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C) (x : S.carrier) :
    ComputableCopy.compositeEmb S A (Sum.inl x) = Nat.pair 0 x.1 := rfl

@[simp]
theorem ComputableCopy.compositeEmb_inr {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C)
    (x : S.carrier) (a : (A x).carrier) :
    ComputableCopy.compositeEmb S A (Sum.inr ⟨x, a⟩) = Nat.pair 1 (Nat.pair x.1 a.1) := rfl

theorem composite_isComputableOn_range {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    [L_S.IsRelational] [IsEmpty (L_C.Relations 0)]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C)
    (hA_unif : ComputableCopy.IsUniformlyComputableOn S.carrier A) :
    let _ := S.str
    let _ : ∀ x : S.carrier, L_C.Structure (A x).carrier := fun x ↦ (A x).str
    let ι := ComputableCopy.compositeEmb S A
    let eRange : CompositeCarrier S.carrier (fun x ↦ (A x).carrier) ≃ Set.range ι :=
      ⟨fun z ↦ ⟨ι z, z, rfl⟩, fun w ↦ Classical.choose w.2,
        fun z ↦ ι.injective (Classical.choose_spec (⟨z, rfl⟩ : ∃ z', ι z' = ι z)),
        fun w ↦ Subtype.ext (Classical.choose_spec w.2)⟩
    let sRange := @Equiv.inducedStructure (compositeLanguage L_S L_C) _ _
      (compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)) eRange
    @IsComputableOn (compositeLanguage L_S L_C) _ (Set.range ι)
      ⟨Subtype.val, Subtype.val_injective⟩ sRange := by
  classical
  let _ := S.str
  let _ : ∀ x : S.carrier, L_C.Structure (A x).carrier := fun x ↦ (A x).str
  let ι_S : S.carrier ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let ι_A : ∀ x : S.carrier, (A x).carrier ↪ ℕ := fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩
  let ι := ComputableCopy.compositeEmb S A
  let eRange : CompositeCarrier S.carrier (fun x ↦ (A x).carrier) ≃ Set.range ι :=
    ⟨fun z ↦ ⟨ι z, z, rfl⟩, fun w ↦ Classical.choose w.2,
      fun z ↦ ι.injective (Classical.choose_spec (⟨z, rfl⟩ : ∃ z', ι z' = ι z)),
      fun w ↦ Subtype.ext (Classical.choose_spec w.2)⟩
  let sComp := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let sRange := @Equiv.inducedStructure (compositeLanguage L_S L_C) _ _ sComp eRange
  let eIso := @Equiv.inducedStructureEquiv (compositeLanguage L_S L_C) _ _ sComp eRange
  have hS : @IsComputableOn L_S _ S.carrier ι_S S.str := S.isComputable
  have hA_rng : ComputablePred fun p : ℕ × ℕ ↦
      ∃ x : S.carrier, ι_S x = p.1 ∧ p.2 ∈ Set.range (ι_A x) := by
    refine hA_unif.2.1.of_eq fun ⟨n, b⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨hn, hb⟩; exact ⟨⟨n, hn⟩, rfl, ⟨⟨b, hb⟩, rfl⟩⟩
    · rintro ⟨⟨n, hn⟩, rfl, ⟨⟨y, hy⟩, hyb⟩⟩; exact ⟨hn, hyb ▸ hy⟩
  have hA_rel : ComputablePred fun q : ℕ × ℕ × ℕ × List ℕ ↦
      ∃ (x : S.carrier) (r : L_C.Relations q.2.1) (as' : Fin q.2.1 → (A x).carrier),
        ι_S x = q.1 ∧ ComputableLanguage.encodeRel r = q.2.2.1 ∧
        (List.ofFn fun i ↦ ι_A x (as' i)) = q.2.2.2 ∧
        @Structure.RelMap L_C (A x).carrier (A x).str q.2.1 r as' := by
    let diagP : ℕ × ℕ → Prop := fun p ↦ ∃ h : p.1 ∈ S.carrier, p.2 ∈ (A ⟨p.1, h⟩).diagram
    have hcode : Computable fun q : ℕ × ℕ × ℕ × List ℕ ↦
        (q.1, relAtomCode q.2.1 q.2.2.1 q.2.2.2) :=
      Computable.fst.pair <| primrec_relAtomCode.to_comp.comp Computable.snd
    refine (computablePred_comp_pred diagP hA_unif.2.2 hcode).of_eq
      fun ⟨n, m, rCode, args⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨hn, hc⟩
      dsimp only [diagP] at hn hc
      rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff] at hc
      obtain ⟨r, as', hr, hargs, hrel⟩ := hc
      exact ⟨⟨n, hn⟩, r, as', rfl, hr, hargs, hrel⟩
    · rintro ⟨⟨n, hn⟩, r, as', rfl, hr, hargs, hrel⟩
      refine ⟨hn, ?_⟩
      rw [ComputableCopy.diagram_def, relAtomCode_mem_atomicDiagramOn_iff]
      exact ⟨r, as', hr, hargs, hrel⟩
  have hComp : @IsComputableOn (compositeLanguage L_S L_C) _
      (CompositeCarrier S.carrier (fun x ↦ (A x).carrier)) ι sComp :=
    isComputableOn_compositeStructure ι_S ι_A hS hA_rng hA_rel
  have hEqD : @atomicDiagramOn (compositeLanguage L_S L_C) _ (Set.range ι)
      ⟨Subtype.val, Subtype.val_injective⟩ sRange =
      @atomicDiagramOn (compositeLanguage L_S L_C) _
        (CompositeCarrier S.carrier (fun x ↦ (A x).carrier)) ι sComp :=
    @atomicDiagramOn_eq_of_equiv (compositeLanguage L_S L_C) _ _ _ sComp sRange ι
      ⟨Subtype.val, Subtype.val_injective⟩ eIso fun _ ↦ rfl
  rw [isComputableOn_iff_computablePred_atomicDiagramOn, hEqD]
  exact hComp.2

/-- Canonical computable copy of `S[A]` when `S : ComputableCopy L_S` and `A : S.carrier →
ComputableCopy L_C` is uniformly computable on `S.carrier`. -/
noncomputable def ComputableCopy.composite {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    [L_S.IsRelational] [IsEmpty (L_C.Relations 0)]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C)
    (hA_unif : ComputableCopy.IsUniformlyComputableOn S.carrier A) :
    ComputableCopy (compositeLanguage L_S L_C) :=
  let _ := S.str
  let _ : ∀ x : S.carrier, L_C.Structure (A x).carrier := fun x ↦ (A x).str
  let ι := ComputableCopy.compositeEmb S A
  let eRange : CompositeCarrier S.carrier (fun x ↦ (A x).carrier) ≃ Set.range ι :=
    ⟨fun z ↦ ⟨ι z, z, rfl⟩, fun w ↦ Classical.choose w.2,
      fun z ↦ ι.injective (Classical.choose_spec (⟨z, rfl⟩ : ∃ z', ι z' = ι z)),
      fun w ↦ Subtype.ext (Classical.choose_spec w.2)⟩
  let sComp := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let sRange := @Equiv.inducedStructure (compositeLanguage L_S L_C) _ _ sComp eRange
  @ComputableCopy.ofIsComputableOn (compositeLanguage L_S L_C) _ (Set.range ι) sRange
    (composite_isComputableOn_range S A hA_unif)

theorem ComputableCopy.composite_carrier_eq {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    [L_S.IsRelational] [IsEmpty (L_C.Relations 0)]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C)
    (hA_unif : ComputableCopy.IsUniformlyComputableOn S.carrier A) :
    (ComputableCopy.composite S A hA_unif).carrier =
      Set.range (ComputableCopy.compositeEmb S A) := rfl

/-- Canonical `L`-isomorphism between `CompositeCarrier S.carrier (fun x ↦ (A x).carrier)`
(with `compositeStructure`) and `(ComputableCopy.composite S A hA_unif).carrier`. -/
noncomputable def ComputableCopy.compositeEquiv {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    [L_S.IsRelational] [IsEmpty (L_C.Relations 0)]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C)
    (hA_unif : ComputableCopy.IsUniformlyComputableOn S.carrier A) :
    @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S.carrier (fun x ↦ (A x).carrier))
      (ComputableCopy.composite S A hA_unif).carrier
      (compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier))
      (ComputableCopy.composite S A hA_unif).str := by
  classical
  let _ := S.str
  let _ : ∀ x : S.carrier, L_C.Structure (A x).carrier := fun x ↦ (A x).str
  let ι := ComputableCopy.compositeEmb S A
  let eRange : CompositeCarrier S.carrier (fun x ↦ (A x).carrier) ≃ Set.range ι :=
    ⟨fun z ↦ ⟨ι z, z, rfl⟩, fun w ↦ Classical.choose w.2,
      fun z ↦ ι.injective (Classical.choose_spec (⟨z, rfl⟩ : ∃ z', ι z' = ι z)),
      fun w ↦ Subtype.ext (Classical.choose_spec w.2)⟩
  exact @Equiv.inducedStructureEquiv (compositeLanguage L_S L_C) _ _
    (compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)) eRange

@[simp]
theorem ComputableCopy.compositeEquiv_val {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    [L_S.IsRelational] [IsEmpty (L_C.Relations 0)]
    (S : ComputableCopy L_S) (A : S.carrier → ComputableCopy L_C)
    (hA_unif : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (z : CompositeCarrier S.carrier (fun x ↦ (A x).carrier)) :
    (ComputableCopy.compositeEquiv S A hA_unif z : ℕ) =
      ComputableCopy.compositeEmb S A z := rfl

/-- Over a relational language `L`, a family `A : U → ComputableCopy L` is uniformly computable on
`U` whenever `· ∈ U`, fiber carrier membership, and fiber relation satisfaction are computable. -/
theorem ComputableCopy.isUniformlyComputableOn_of_isRelational_rel
    {L : Language.{0, 0}} [ComputableLanguage L] [L.IsRelational]
    (U : Set ℕ) (A : U → ComputableCopy L)
    (hU : ComputablePred (· ∈ U))
    (hC : ComputablePred fun p : ℕ × ℕ ↦ ∃ h : p.1 ∈ U, p.2 ∈ (A ⟨p.1, h⟩).carrier)
    (hR : ComputablePred fun q : ℕ × ℕ × ℕ × List ℕ ↦
      ∃ (h : q.1 ∈ U) (r : L.Relations q.2.1) (xs : Fin q.2.1 → (A ⟨q.1, h⟩).carrier),
        ComputableLanguage.encodeRel r = q.2.2.1 ∧
        (List.ofFn fun i ↦ (xs i : ℕ)) = q.2.2.2 ∧
        @Structure.RelMap L (A ⟨q.1, h⟩).carrier (A ⟨q.1, h⟩).str q.2.1 r xs) :
    ComputableCopy.IsUniformlyComputableOn U A := by
  refine ⟨hU, hC, ?_⟩
  let tag : ℕ → ℕ := fun c ↦ c.unpair.1
  let body : ℕ → ℕ := fun c ↦ c.unpair.2
  let n2 : ℕ → ℕ := fun c ↦ (body c).unpair.1
  let f2 : ℕ → ℕ := fun c ↦ (body c).unpair.2.unpair.1
  let args2 : ℕ → List ℕ := fun c ↦ Denumerable.ofNat (List ℕ) (body c).unpair.2.unpair.2
  have htag : Computable tag := Computable.fst.comp Computable.unpair
  have hbody : Computable body := Computable.snd.comp Computable.unpair
  have hn2 : Computable n2 := Computable.fst.comp (Computable.unpair.comp hbody)
  have hf2 : Computable f2 := Computable.fst.comp
    (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp hbody)))
  have hargs2 : Computable args2 := (Computable.ofNat (List ℕ)).comp <|
    Computable.snd.comp <| Computable.unpair.comp <| Computable.snd.comp <|
      Computable.unpair.comp hbody
  have h0 : ComputablePred fun p : ℕ × ℕ ↦
      tag p.2 = 0 ∧ (body p.2).unpair.1 = (body p.2).unpair.2 ∧
      ∃ h : p.1 ∈ U, (body p.2).unpair.1 ∈ (A ⟨p.1, h⟩).carrier :=
    computablePred_and ((htag.comp Computable.snd).computablePred_eq (Computable.const 0)) <|
      computablePred_and
        ((Computable.fst.comp
          (Computable.unpair.comp (hbody.comp Computable.snd))).computablePred_eq
          (Computable.snd.comp (Computable.unpair.comp (hbody.comp Computable.snd))))
        (computablePred_comp_pred
          (fun p : ℕ × ℕ ↦ ∃ h : p.1 ∈ U, p.2 ∈ (A ⟨p.1, h⟩).carrier) hC
          (Computable.fst.pair
            (Computable.fst.comp (Computable.unpair.comp (hbody.comp Computable.snd)))))
  have h1 : ComputablePred fun p : ℕ × ℕ ↦
      tag p.2 = 1 ∧ ∃ (h : p.1 ∈ U) (r : L.Relations (n2 p.2))
        (xs : Fin (n2 p.2) → (A ⟨p.1, h⟩).carrier),
        ComputableLanguage.encodeRel r = f2 p.2 ∧
        (List.ofFn fun i ↦ (xs i : ℕ)) = args2 p.2 ∧
        @Structure.RelMap L (A ⟨p.1, h⟩).carrier (A ⟨p.1, h⟩).str (n2 p.2) r xs :=
    computablePred_and ((htag.comp Computable.snd).computablePred_eq (Computable.const 1)) <|
      computablePred_comp_pred _ hR
        (Computable.fst.pair
          ((hn2.comp Computable.snd).pair
            ((hf2.comp Computable.snd).pair (hargs2.comp Computable.snd))))
  refine (computablePred_or h0 h1).of_eq fun ⟨u, c⟩ ↦ ⟨?_, ?_⟩
  · rintro (⟨ht0, heq, hu, hx⟩ | ⟨ht1, hu, r, xs, hr, hargs, hrel⟩)
    · have hc : c = eqAtomCode (body c).unpair.1 (body c).unpair.2 := by
        rw [eqAtomCode_def, ← ht0, Nat.pair_unpair, Nat.pair_unpair]
      refine ⟨hu, ?_⟩
      rw [ComputableCopy.diagram_def, hc, eqAtomCode_mem_atomicDiagramOn_iff]
      exact ⟨by simpa using hx, heq⟩
    · have hc : c = relAtomCode (n2 c) (f2 c) (args2 c) := by
        rw [relAtomCode_def, ← ht1, Denumerable.encode_ofNat]; simp [tag, body, n2, f2]
      refine ⟨hu, ?_⟩
      rw [ComputableCopy.diagram_def, hc, relAtomCode_mem_atomicDiagramOn_iff]
      exact ⟨r, xs, hr, hargs, hrel⟩
  · rintro ⟨hu, hc⟩
    rw [ComputableCopy.diagram_def, mem_atomicDiagramOn_iff] at hc
    rcases hc with ⟨x, y, hxy, hEq⟩ | ⟨n, r, xs, hrel, hEq⟩ | ⟨n, f, xs, _⟩
    · left
      dsimp only [Function.Embedding.coeFn_mk] at hEq
      rw [hEq]
      exact ⟨by simp [tag, eqAtomCode_def], by simp [body, eqAtomCode_def, hxy], hu, by
        simp [body, eqAtomCode_def]⟩
    · right
      dsimp only [Function.Embedding.coeFn_mk] at hEq
      rw [hEq]
      refine ⟨by simp [tag, relAtomCode_def], hu, ?_⟩
      have hn2 : n2 (relAtomCode n (ComputableLanguage.encodeRel r)
          (List.ofFn fun i ↦ (xs i : ℕ))) = n := by
        simp [n2, body, relAtomCode_def]
      rw [hn2]
      refine ⟨r, xs, ?_, ?_, hrel⟩
      · simp [f2, body, relAtomCode_def]
      · simp [args2, body, relAtomCode_def]
    · exact isEmptyElim f

end CompositeComputable

end FirstOrder.Language
