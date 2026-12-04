module

public import PaperLib.Computability.Halting.Completeness
public import TauCeti.Computability.Simple.Post

import PaperLib.Computability.Halting.MyhillIsomorphism
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Productive Sets, Creative Sets, and Post's Theorem for Strong Degrees

This module formalizes Post's structural theory of productive and creative sets on
primitive-codable and denumerable carriers, Myhill's five-way characterization of creative sets
and computable isomorphism of creative sets, and Post's separation of simple sets from many-one
and one-one completeness in `ManyOneDegree`.

## Main declarations

- `Nat.Partrec.Code.aug`, `Nat.Partrec.Code.domSet_aug_eq_union`,
  `Nat.Partrec.Code.exists_primrec_domSet_preimage`.
- `Set.IsProductiveFun`, `Set.IsProductive`, `Set.IsCreative`,
  `Set.IsProductive.of_manyOneReducible`, `Set.IsProductive.exists_infinite_rePred_subset`,
  `Set.IsProductive.not_immune`, `Set.IsProductive.exists_injective_isProductiveFun`.
- `Nat.Partrec.Code.isCreative_haltingSet`, `Nat.Partrec.isCreative_diagonalHaltingSet`,
  `Set.tfae_isCreative`, `Set.IsCreative.exists_computable_equiv`.
- `Set.Simple.not_isCreative`, `Set.Simple.not_isManyOneComplete`,
  `Set.Simple.not_isOneOneComplete`,
  `TauCeti.manyOneDegree_singleton_zero_lt_postSimpleSet_lt_diagonalHaltingSet`.
-/

public section

open Encodable Denumerable

/-! ### Uniform Domain Operators on `Nat.Partrec.Code` -/

namespace Nat.Partrec.Code

private def emptyDom : Code := rfind' (comp succ zero)

private theorem eval_emptyDom (x : ℕ) : emptyDom.eval x = Part.none := by
  rw [emptyDom, eval]
  refine Part.eq_none_iff.2 fun z hz ↦ ?_
  rw [Nat.unpaired, Part.mem_map_iff] at hz
  obtain ⟨n, hn, -⟩ := hz
  have hspec := (Nat.mem_rfind.1 hn).1
  have hconst : comp succ zero = Code.const 1 := rfl
  rw [hconst, eval_const] at hspec; simp at hspec

private theorem domSet_emptyDom {α : Type*} [Primcodable α] :
    emptyDom.domSet (α := α) = ∅ := by ext a; simp [eval_emptyDom]

private theorem rePred_augPred :
    REPred fun q : ℕ ↦ q.unpair.2 = q.unpair.1.unpair.2 ∨
      ((ofNat Code q.unpair.1.unpair.1).eval q.unpair.2).Dom := by
  have hp1 : PrimrecPred fun q : ℕ ↦ q.unpair.2 = q.unpair.1.unpair.2 :=
    _root_.Primrec.eq.comp (_root_.Primrec.snd.comp _root_.Primrec.unpair)
      (_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp
        (_root_.Primrec.fst.comp _root_.Primrec.unpair)))
  have hp2 : REPred fun q : ℕ ↦ ((ofNat Code q.unpair.1.unpair.1).eval q.unpair.2).Dom :=
    (eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp
      (Computable.unpair.comp (Computable.fst.comp Computable.unpair))))
      (Computable.snd.comp Computable.unpair)).dom_re
  exact (Computable.computablePred hp1.decide.to_comp).to_re.or hp2

private noncomputable def augBaseCode : Code :=
  (TauCeti.Enumeration.rePred_iff_exists_code.1 rePred_augPred).choose

private theorem eval_augBaseCode_dom (c : Code) (m n : ℕ) :
    (augBaseCode.eval (Nat.pair (Nat.pair (encode c) m) n)).Dom ↔ n = m ∨ (c.eval n).Dom := by
  have hc := (TauCeti.Enumeration.rePred_iff_exists_code.1 rePred_augPred).choose_spec
    (Nat.pair (Nat.pair (encode c) m) n)
  simpa [augBaseCode] using hc.symm

/-- Uniform single-point domain-augmentation operator on `Nat.Partrec.Code`: for `c : Code` and
`a : α`, `(aug c a).domSet = c.domSet ∪ {a}`. -/
noncomputable def aug {α : Type*} [Primcodable α] (c : Code) (a : α) : Code :=
  curry augBaseCode (Nat.pair (encode c) (encode a))

/-- `Nat.Partrec.Code.aug` is primitive recursive in both arguments. -/
theorem primrec₂_aug {α : Type*} [Primcodable α] : Primrec₂ (aug (α := α)) :=
  primrec₂_curry.comp (_root_.Primrec.const augBaseCode) <|
    Primrec₂.natPair.comp (_root_.Primrec.encode.comp _root_.Primrec.fst)
      (_root_.Primrec.encode.comp _root_.Primrec.snd)

/-- `Nat.Partrec.Code.aug` is computable in both arguments. -/
theorem computable₂_aug {α : Type*} [Primcodable α] : Computable₂ (aug (α := α)) :=
  primrec₂_aug.to_comp

/-- Evaluating `aug c a` at `n` halts if and only if `n = encode a` or `c` halts on `n`. -/
@[simp, grind =] theorem eval_aug_dom {α : Type*} [Primcodable α] (c : Code) (a : α) (n : ℕ) :
    ((aug c a).eval n).Dom ↔ n = encode a ∨ (c.eval n).Dom := by
  rw [aug, eval_curry]; exact eval_augBaseCode_dom c (encode a) n

/-- Single-point domain augmentation inserts `a` into `c.domSet`. -/
@[simp, grind =] theorem domSet_aug {α : Type*} [Primcodable α] (c : Code) (a : α) :
    (aug c a).domSet = insert a c.domSet := by ext x; simp [encode_injective.eq_iff]

/-- Union presentation `(aug c a).domSet = c.domSet ∪ {a}` of single-point domain augmentation. -/
theorem domSet_aug_eq_union {α : Type*} [Primcodable α] (c : Code) (a : α) :
    (aug c a).domSet = c.domSet ∪ {a} := by rw [Set.union_singleton, domSet_aug]

/-- Given a computable map `r : α → β`, there exists a primitive recursive code transformer
`ψ : Code → Code` satisfying `(ψ c).domSet = r ⁻¹' c.domSet` for every `c : Code`. -/
theorem exists_primrec_domSet_preimage {α β : Type*} [Primcodable α] [Primcodable β]
    {r : α → β} (hr : Computable r) :
    ∃ ψ : Code → Code, _root_.Primrec ψ ∧ ∀ c : Code, (ψ c).domSet = r ⁻¹' c.domSet := by
  let F : ℕ → ℕ →. ℕ := fun e m ↦
    (decode (α := α) m : Part α).bind fun x ↦ (ofNat Code e).eval (encode (r x))
  have hF : Partrec₂ F :=
    (Computable.decode.comp Computable.snd).ofOption.bind <|
      (eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.fst))
        (Computable.encode.comp (hr.comp Computable.snd))).to₂
  obtain ⟨cF, hcF⟩ := exists_code.1 hF
  refine ⟨fun c ↦ curry cF (encode c),
    primrec₂_curry.comp (_root_.Primrec.const cF) _root_.Primrec.encode, fun c ↦ ?_⟩
  ext x
  have heq := congrArg Part.Dom (congrFun hcF (Nat.pair (encode c) (encode x)))
  rw [mem_domSet, eval_curry]; simpa [F, encodek, ofNat_encode] using heq

end Nat.Partrec.Code

/-! ### Productive Functions, Productive Sets, and Creative Sets -/

namespace Set

section Primcodable

variable {α : Type*} [Primcodable α]

/-- A map `f : Nat.Partrec.Code → α` is a **productive function** for `P : Set α` if `f` is
computable and produces a point `f c ∈ P \ c.domSet` whenever `c.domSet ⊆ P`. -/
def IsProductiveFun (P : Set α) (f : Nat.Partrec.Code → α) : Prop :=
  Computable f ∧ ∀ c : Nat.Partrec.Code, c.domSet ⊆ P → f c ∈ P \ c.domSet

/-- Definitional unfolding of `Set.IsProductiveFun`. -/
theorem isProductiveFun_def (P : Set α) (f : Nat.Partrec.Code → α) :
    P.IsProductiveFun f =
      (Computable f ∧ ∀ c, c.domSet ⊆ P → f c ∈ P \ c.domSet) := (rfl)

/-- Characterization of `Set.IsProductiveFun`. -/
@[simp, grind =] theorem isProductiveFun_iff {P : Set α} {f : Nat.Partrec.Code → α} :
    P.IsProductiveFun f ↔
      Computable f ∧ ∀ c : Nat.Partrec.Code, c.domSet ⊆ P → f c ∈ P \ c.domSet := Iff.rfl

/-- Every productive function is computable. -/
theorem IsProductiveFun.computable {P : Set α} {f : Nat.Partrec.Code → α}
    (hf : P.IsProductiveFun f) : Computable f := hf.1

/-- A productive function `f` for `P` maps any `c` with `c.domSet ⊆ P` into `P \ c.domSet`. -/
theorem IsProductiveFun.mem_diff {P : Set α} {f : Nat.Partrec.Code → α}
    (hf : P.IsProductiveFun f) {c : Nat.Partrec.Code} (hc : c.domSet ⊆ P) :
    f c ∈ P \ c.domSet := hf.2 c hc

/-- A subset `P : Set α` is **productive** if it admits a productive function. -/
def IsProductive (P : Set α) : Prop := ∃ f : Nat.Partrec.Code → α, P.IsProductiveFun f

/-- Definitional unfolding of `Set.IsProductive`. -/
theorem isProductive_def (P : Set α) :
    P.IsProductive = ∃ f : Nat.Partrec.Code → α, P.IsProductiveFun f := (rfl)

/-- Characterization of `Set.IsProductive`. -/
@[simp, grind =] theorem isProductive_iff {P : Set α} :
    P.IsProductive ↔ ∃ f : Nat.Partrec.Code → α, P.IsProductiveFun f := Iff.rfl

/-- Any productive function witnesses productivity of the underlying set. -/
theorem IsProductiveFun.isProductive {P : Set α} {f : Nat.Partrec.Code → α}
    (hf : P.IsProductiveFun f) : P.IsProductive := ⟨f, hf⟩

/-- A subset `C : Set α` is **creative** if `C` is c.e. and its complement `Cᶜ` is productive. -/
def IsCreative (C : Set α) : Prop := REPred (· ∈ C) ∧ Cᶜ.IsProductive

/-- Definitional unfolding of `Set.IsCreative`. -/
theorem isCreative_def (C : Set α) : C.IsCreative = (REPred (· ∈ C) ∧ Cᶜ.IsProductive) := (rfl)

/-- Characterization of `Set.IsCreative`. -/
@[simp, grind =] theorem isCreative_iff {C : Set α} :
    C.IsCreative ↔ REPred (· ∈ C) ∧ Cᶜ.IsProductive := Iff.rfl

/-- Every creative set has computably enumerable membership. -/
theorem IsCreative.rePred {C : Set α} (hC : C.IsCreative) : REPred (· ∈ C) := hC.1

/-- The complement of every creative set is productive. -/
theorem IsCreative.isProductive_compl {C : Set α} (hC : C.IsCreative) : Cᶜ.IsProductive := hC.2

/-! ### Non-Enumerability, Strong Reductions, and Infinite Computably Enumerable Subsets -/

/-- No productive set has computably enumerable membership. -/
theorem IsProductive.not_rePred {P : Set α} (hP : P.IsProductive) : ¬ REPred (· ∈ P) := by
  intro hre
  obtain ⟨f, hf⟩ := hP
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.rePred_iff_exists_domSet.1 hre
  have hmem : f c ∈ P \ c.domSet := hf.mem_diff hc.le
  exact hmem.2 (hc.symm ▸ hmem.1)

/-- No productive set has computable membership. -/
theorem IsProductive.not_computablePred {P : Set α} (hP : P.IsProductive) :
    ¬ ComputablePred (· ∈ P) := fun hcomp ↦ hP.not_rePred hcomp.to_re

/-- The complement of a creative set is not computably enumerable. -/
theorem IsCreative.not_rePred_compl {C : Set α} (hC : C.IsCreative) : ¬ REPred (· ∈ Cᶜ) :=
  hC.isProductive_compl.not_rePred

/-- No creative set has computable membership. -/
theorem IsCreative.not_computablePred {C : Set α} (hC : C.IsCreative) :
    ¬ ComputablePred (· ∈ C) := fun hcomp ↦ hC.not_rePred_compl hcomp.not.to_re

/-- Productivity transfers upward along many-one reductions. -/
theorem IsProductive.of_manyOneReducible {β : Type*} [Primcodable β] {P : Set α} {Q : Set β}
    (hred : (· ∈ P) ≤₀ (· ∈ Q)) (hP : P.IsProductive) : Q.IsProductive := by
  obtain ⟨r, hr, hiff⟩ := hred
  obtain ⟨f, hf⟩ := hP
  obtain ⟨ψ, hψ, hdom⟩ := Nat.Partrec.Code.exists_primrec_domSet_preimage hr
  refine ⟨fun c ↦ r (f (ψ c)), hr.comp (hf.computable.comp hψ.to_comp), fun c hc ↦ ?_⟩
  have hsub : (ψ c).domSet ⊆ P := fun x hx ↦ (hiff x).2 (hc (by rwa [hdom c] at hx))
  obtain ⟨hmemP, hnotDom⟩ := hf.mem_diff hsub
  exact ⟨(hiff (f (ψ c))).1 hmemP, fun hrc ↦ hnotDom (by rwa [hdom c])⟩

/-- Productivity transfers upward along one-one reductions. -/
theorem IsProductive.of_oneOneReducible {β : Type*} [Primcodable β] {P : Set α} {Q : Set β}
    (hred : (· ∈ P) ≤₁ (· ∈ Q)) (hP : P.IsProductive) : Q.IsProductive :=
  hP.of_manyOneReducible hred.to_many_one

private noncomputable def augChain (f : Nat.Partrec.Code → α) (d : Nat.Partrec.Code) :
    ℕ → Nat.Partrec.Code
  | 0 => d | k + 1 => Nat.Partrec.Code.aug (augChain f d k) (f (augChain f d k))

private theorem computable₂_augChain {f : Nat.Partrec.Code → α} (hf : Computable f) :
    Computable₂ (augChain f) := by
  have hrec : Computable fun p : Nat.Partrec.Code × ℕ ↦
      Nat.rec (motive := fun _ ↦ Nat.Partrec.Code) p.1
        (fun _ ih ↦ Nat.Partrec.Code.aug ih (f ih)) p.2 :=
    Computable.nat_rec Computable.snd Computable.fst
      (Nat.Partrec.Code.computable₂_aug.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.snd.comp Computable.snd))).to₂
  refine Computable₂.mk (hrec.of_eq fun ⟨d, n⟩ ↦ ?_)
  dsimp only; induction n with | zero => rfl | succ n ih => rw [augChain, ← ih]

private theorem domSet_augChain_of_subset {P : Set α} {f : Nat.Partrec.Code → α}
    (hf : P.IsProductiveFun f) {d : Nat.Partrec.Code} (hd : d.domSet ⊆ P) (k : ℕ) :
    (augChain f d k).domSet = d.domSet ∪ {a | ∃ i < k, f (augChain f d i) = a} ∧
      (augChain f d k).domSet ⊆ P := by
  induction k with
  | zero => exact ⟨by ext a; simp [augChain], hd⟩
  | succ k ih =>
    obtain ⟨hdom, hsub⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [augChain, Nat.Partrec.Code.domSet_aug_eq_union, hdom]
      ext a
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl fun ⟨i, hi, ha⟩ ↦ Or.inr ⟨i, Or.inl hi, ha⟩)
          fun ha ↦ Or.inr ⟨k, Or.inr rfl, ha.symm⟩,
        fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨i, hi, ha⟩ ↦
          hi.elim (fun hik ↦ Or.inl (Or.inr ⟨i, hik, ha⟩)) fun hik ↦ Or.inr (ha.symm.trans
            (hik ▸ rfl))⟩
    · rw [augChain, Nat.Partrec.Code.domSet_aug]
      exact Set.insert_subset (hf.mem_diff hsub).1 hsub

private theorem injective_apply_augChain {P : Set α} {f : Nat.Partrec.Code → α}
    (hf : P.IsProductiveFun f) {d : Nat.Partrec.Code} (hd : d.domSet ⊆ P) :
    Function.Injective fun k : ℕ ↦ f (augChain f d k) := by
  have hlt : ∀ {i j : ℕ}, i < j → f (augChain f d i) ≠ f (augChain f d j) := by
    intro i j hij heq
    obtain ⟨hdom, hsub⟩ := domSet_augChain_of_subset hf hd j
    have hin : f (augChain f d j) ∈ (augChain f d j).domSet := by
      rw [hdom]; exact Or.inr ⟨i, hij, heq⟩
    exact (hf.mem_diff hsub).2 hin
  intro i j heq
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  exacts [False.elim (hlt hij heq), rfl, False.elim (hlt hji heq.symm)]

private theorem apply_augChain_mem_diff {P : Set α} {f : Nat.Partrec.Code → α}
    (hf : P.IsProductiveFun f) {d : Nat.Partrec.Code} (hd : d.domSet ⊆ P) (k : ℕ) :
    f (augChain f d k) ∈ P \ d.domSet := by
  obtain ⟨hdom, hsub⟩ := domSet_augChain_of_subset hf hd k
  obtain ⟨hmemP, hnotDom⟩ := hf.mem_diff hsub
  exact ⟨hmemP, fun hmemd ↦ hnotDom (hdom ▸ Or.inl hmemd)⟩

/-- Every productive subset `P : Set α` contains an infinite c.e. subset `W ⊆ P`. -/
theorem IsProductive.exists_infinite_rePred_subset {P : Set α} (hP : P.IsProductive) :
    ∃ W : Set α, W ⊆ P ∧ REPred (· ∈ W) ∧ W.Infinite := by
  obtain ⟨f, hf⟩ := hP
  let d₀ : Nat.Partrec.Code := Nat.Partrec.Code.emptyDom
  have hd₀ : d₀.domSet (α := α) ⊆ P := by simp [d₀, Nat.Partrec.Code.domSet_emptyDom]
  let xSeq : ℕ → α := fun k ↦ f (augChain f d₀ k)
  have hxComp : Computable xSeq :=
    hf.computable.comp ((computable₂_augChain hf.computable).comp (Computable.const d₀)
      Computable.id)
  have hrel : ComputablePred fun q : α × ℕ ↦ encode (xSeq q.2) = encode q.1 :=
    Computable.computablePred <|
      Primrec.eq.decide.to_comp.comp (Computable.encode.comp (hxComp.comp Computable.snd))
        (Computable.encode.comp Computable.fst)
  have hre : REPred (· ∈ Set.range xSeq) :=
    (ComputablePred.rePred_exists
      (p := fun (a : α) (k : ℕ) ↦ encode (xSeq k) = encode a) hrel).of_eq fun a ↦ by
      simp [Set.mem_range, encode_injective.eq_iff]
  exact ⟨Set.range xSeq, Set.range_subset_iff.2 fun k ↦ (apply_augChain_mem_diff hf hd₀ k).1,
    hre, Set.infinite_range_of_injective (injective_apply_augChain hf hd₀)⟩

/-- Every productive set is infinite. -/
theorem IsProductive.infinite {P : Set α} (hP : P.IsProductive) : P.Infinite := by
  obtain ⟨W, hWP, -, hWinf⟩ := hP.exists_infinite_rePred_subset; exact hWinf.mono hWP

/-- No productive set is immune (`Set.Immune`). -/
theorem IsProductive.not_immune {P : Set α} (hP : P.IsProductive) : ¬ P.Immune := by
  intro himm
  obtain ⟨W, hWP, hWre, hWinf⟩ := hP.exists_infinite_rePred_subset
  exact himm.not_subset W hWre hWinf hWP

end Primcodable

end Set

section EquivalenceTransfer

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Many-one equivalence preserves and reflects productivity. -/
theorem ManyOneEquiv.isProductive_iff {P : Set α} {Q : Set β}
    (h : ManyOneEquiv (· ∈ P) (· ∈ Q)) : P.IsProductive ↔ Q.IsProductive :=
  ⟨fun hP ↦ hP.of_manyOneReducible h.1, fun hQ ↦ hQ.of_manyOneReducible h.2⟩

/-- One-one equivalence preserves and reflects productivity. -/
theorem OneOneEquiv.isProductive_iff {P : Set α} {Q : Set β}
    (h : OneOneEquiv (· ∈ P) (· ∈ Q)) : P.IsProductive ↔ Q.IsProductive :=
  h.to_many_one.isProductive_iff

/-- Many-one equivalence preserves and reflects creativity. -/
theorem ManyOneEquiv.isCreative_iff {C₁ : Set α} {C₂ : Set β}
    (h : ManyOneEquiv (· ∈ C₁) (· ∈ C₂)) : C₁.IsCreative ↔ C₂.IsCreative :=
  and_congr h.rePred_iff h.compl.isProductive_iff

/-- One-one equivalence preserves and reflects creativity. -/
theorem OneOneEquiv.isCreative_iff {C₁ : Set α} {C₂ : Set β}
    (h : OneOneEquiv (· ∈ C₁) (· ∈ C₂)) : C₁.IsCreative ↔ C₂.IsCreative :=
  h.to_many_one.isCreative_iff

end EquivalenceTransfer

/-! ### Injective Productive Functions on Denumerable Carriers -/

namespace Set

private lemma exists_lt_notMem_of_injective {α : Type*} {y : ℕ → α}
    (hy : Function.Injective y) (S : List α) : ∃ j < S.length + 1, y j ∉ S := by
  classical
  by_contra hall
  push Not at hall
  have hsub : (Finset.range (S.length + 1)).image y ⊆ S.toFinset := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    exact List.mem_toFinset.2 (hall j (Finset.mem_range.1 hj))
  have hcard : S.length + 1 ≤ S.length :=
    calc S.length + 1
        = ((Finset.range (S.length + 1)).image y).card := by
          rw [Finset.card_image_of_injective _ hy, Finset.card_range]
      _ ≤ S.toFinset.card := Finset.card_le_card hsub
      _ ≤ S.length := List.toFinset_card_le S
  exact Nat.not_succ_le_self S.length hcard

section InjectiveProductive

variable {α : Type*} [Denumerable α]

private def freshPred (S : List α) (x : α) : Bool := !(S.any fun y ↦ encode y == encode x)

private lemma freshPred_eq_true_iff (S : List α) (x : α) : freshPred S x = true ↔ x ∉ S := by
  simp only [freshPred, Bool.not_eq_true', List.any_eq_false]
  exact ⟨fun h hx ↦ h x hx (beq_iff_eq.2 rfl),
    fun hx y hy hbeq ↦ hx (encode_injective (beq_iff_eq.1 hbeq) ▸ hy)⟩

private lemma primrec₂_freshPred : Primrec₂ (freshPred (α := α)) := by
  have hmem : PrimrecRel fun (y : α) (q : List α × α) ↦ encode y = encode q.2 :=
    Primrec.eq.comp (Primrec.encode.comp Primrec.fst)
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))
  have hex : PrimrecPred fun q : List α × α ↦ ∃ y ∈ q.1, encode y = encode q.2 :=
    hmem.exists_mem_list.comp Primrec.fst Primrec.id
  have hnot : Primrec fun q : List α × α ↦ freshPred q.1 q.2 :=
    hex.not.decide.of_eq fun ⟨S, x⟩ ↦ by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, freshPred_eq_true_iff]
      exact ⟨fun h hx ↦ h ⟨x, hx, rfl⟩, fun hx ⟨y, hy, heq⟩ ↦ hx (encode_injective heq ▸ hy)⟩
  exact hnot.to₂

private noncomputable def candList (f : Nat.Partrec.Code → α) (S : List α) : List α :=
  (List.range (S.length + 1)).map fun j ↦ f (augChain f (ofNat Nat.Partrec.Code S.length) j)

private theorem computable_candList {f : Nat.Partrec.Code → α} (hf : Computable f) :
    Computable (candList f) := by
  have hg : Computable₂ fun (d : Nat.Partrec.Code) (j : ℕ) ↦ f (augChain f d j) :=
    hf.comp₂ (computable₂_augChain hf)
  have hmap : Computable fun p : Nat.Partrec.Code × ℕ ↦
      Nat.rec (motive := fun _ ↦ List α) [] (fun k L ↦ L ++ [f (augChain f p.1 k)]) p.2 :=
    Computable.nat_rec Computable.snd (Computable.const [])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hg.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd))).to₂
  have hmap_eq : ∀ (d : Nat.Partrec.Code) (m : ℕ),
      Nat.rec (motive := fun _ ↦ List α) [] (fun k L ↦ L ++ [f (augChain f d k)]) m =
        (List.range m).map fun j ↦ f (augChain f d j) := by
    intro d m; induction m with
    | zero => rfl
    | succ m ih => rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
  refine (hmap.to₂.comp ((Computable.ofNat Nat.Partrec.Code).comp Computable.list_length)
    (Computable.succ.comp Computable.list_length)).of_eq fun S ↦ ?_
  exact hmap_eq (ofNat Nat.Partrec.Code S.length) (S.length + 1)

private noncomputable def prodStep (f : Nat.Partrec.Code → α) (S : List α) : α :=
  ((candList f S ++ (List.range (S.length + 1)).map (ofNat α)).find? (freshPred S)).getD (ofNat α 0)

private theorem computable_prodStep {f : Nat.Partrec.Code → α} (hf : Computable f) :
    Computable (prodStep f) := by
  have hfb : Primrec fun S : List α ↦ (List.range (S.length + 1)).map (ofNat α) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
      ((Primrec.ofNat α).comp Primrec.snd).to₂
  have hfind : Primrec₂ fun (L S : List α) ↦ L.find? (freshPred S) :=
    (Primrec.list_find? Primrec.fst
      (primrec₂_freshPred.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact Computable.option_getD
    (hfind.to_comp.comp (Computable.list_append.comp (computable_candList hf) hfb.to_comp)
      Computable.id)
    (Computable.const (ofNat α 0))

private theorem prodStep_notMem (f : Nat.Partrec.Code → α) (S : List α) : prodStep f S ∉ S := by
  obtain ⟨m, hm, hnotMem⟩ := exists_lt_notMem_of_injective (Denumerable.eqv α).symm.injective S
  have hsome :
      ((candList f S ++ (List.range (S.length + 1)).map (ofNat α)).find? (freshPred S)).isSome =
        true := by
    rw [List.find?_isSome]
    exact ⟨ofNat α m, List.mem_append_right _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩),
      (freshPred_eq_true_iff S _).2 hnotMem⟩
  cases hfind : (candList f S ++ (List.range (S.length + 1)).map (ofNat α)).find? (freshPred S) with
  | none => simp [hfind] at hsome
  | some z =>
    simpa [prodStep, hfind] using
      (freshPred_eq_true_iff S z).1 (@List.find?_some _ (freshPred S) z _ hfind)

private theorem prodStep_mem_diff_of_subset {P : Set α} {f : Nat.Partrec.Code → α}
    (hf : P.IsProductiveFun f) {S : List α} {c : Nat.Partrec.Code}
    (hlen : S.length = encode c) (hc : c.domSet ⊆ P) : prodStep f S ∈ P \ c.domSet := by
  obtain ⟨j, hj, hnotMem⟩ := exists_lt_notMem_of_injective (injective_apply_augChain hf hc) S
  have hcand_eq : candList f S = (List.range (encode c + 1)).map fun i ↦ f (augChain f c i) := by
    simp [candList, hlen]
  have hsome : ((candList f S).find? (freshPred S)).isSome = true := by
    rw [List.find?_isSome, hcand_eq]
    exact ⟨f (augChain f c j), List.mem_map.2 ⟨j, List.mem_range.2 (hlen ▸ hj), rfl⟩,
      (freshPred_eq_true_iff S _).2 hnotMem⟩
  cases hfind : (candList f S).find? (freshPred S) with
  | none => simp [hfind] at hsome
  | some z =>
    have hzMem : z ∈ candList f S := List.mem_of_find?_eq_some hfind
    rw [hcand_eq, List.mem_map] at hzMem
    obtain ⟨i, -, rfl⟩ := hzMem
    have happend :
        (candList f S ++ (List.range (S.length + 1)).map (ofNat α)).find? (freshPred S) =
          some (f (augChain f c i)) := by rw [List.find?_append, hfind]; rfl
    simpa [prodStep, happend] using apply_augChain_mem_diff hf hc i

private noncomputable def prodHist (f : Nat.Partrec.Code → α) : ℕ → List α
  | 0 => [] | n + 1 => prodHist f n ++ [prodStep f (prodHist f n)]

private theorem length_prodHist (f : Nat.Partrec.Code → α) (n : ℕ) : (prodHist f n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [prodHist, ih]

private theorem mem_prodHist_of_lt (f : Nat.Partrec.Code → α) {i n : ℕ} (hin : i < n) :
    prodStep f (prodHist f i) ∈ prodHist f n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hin)
  | succ n ih =>
    rw [prodHist, List.mem_append, List.mem_singleton]
    rcases Nat.of_le_succ (Nat.succ_le_of_lt hin) with hle | hsucc
    · exact Or.inl (ih (Nat.lt_of_succ_le hle))
    · obtain rfl := Nat.succ.inj hsucc; exact Or.inr rfl

/-- On any denumerable carrier `α`, every productive set `P : Set α` admits an **injective**
productive function `g : Nat.Partrec.Code → α`. -/
theorem IsProductive.exists_injective_isProductiveFun {P : Set α} (hP : P.IsProductive) :
    ∃ g : Nat.Partrec.Code → α, Function.Injective g ∧ P.IsProductiveFun g := by
  obtain ⟨f, hf⟩ := hP
  have hstep : Computable (prodStep f) := computable_prodStep hf.computable
  have hhist_aux : Computable fun n : ℕ ↦
      Nat.rec (motive := fun _ ↦ List α) [] (fun _ L ↦ L ++ [prodStep f L]) (id n) :=
    Computable.nat_rec Computable.id (Computable.const [])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hstep.comp (Computable.snd.comp Computable.snd))).to₂
  have hhist : Computable (prodHist f) := hhist_aux.of_eq fun n ↦ by
    dsimp only [id]; induction n with | zero => rfl | succ n ih => rw [prodHist, ← ih]
  let u : ℕ → α := fun n ↦ prodStep f (prodHist f n)
  have huInj : Function.Injective u := by
    have hlt : ∀ {i j : ℕ}, i < j → u i ≠ u j := fun hij heq ↦ by
      have hmem : u _ ∈ prodHist f _ := mem_prodHist_of_lt f hij
      rw [heq] at hmem; exact prodStep_notMem f _ hmem
    intro i j heq
    rcases Nat.lt_trichotomy i j with hij | rfl | hji
    exacts [False.elim (hlt hij heq), rfl, False.elim (hlt hji heq.symm)]
  exact ⟨fun c ↦ u (encode c), huInj.comp encode_injective,
    (hstep.comp hhist).comp Computable.encode, fun c hc ↦
      prodStep_mem_diff_of_subset hf (length_prodHist f (encode c)) hc⟩

end InjectiveProductive

end Set

/-! ### Creativity of Canonical Halting Sets and Myhill's Creative Characterization -/

namespace Nat.Partrec.Code

/-- The identity map `id : Code → Code` is a productive function for `Code.haltingSetᶜ`. -/
theorem isProductiveFun_compl_haltingSet_id : haltingSetᶜ.IsProductiveFun id := by
  refine ⟨Computable.id, fun c hc ↦ ?_⟩
  have hnotHalt : c ∉ haltingSet := fun hh ↦ hc (mem_domSet.2 (mem_haltingSet.1 hh)) hh
  exact ⟨hnotHalt, fun hdom ↦ hnotHalt (mem_haltingSet.2 (mem_domSet.1 hdom))⟩

/-- The complement `Code.haltingSetᶜ` of the self-halting set is productive. -/
theorem isProductive_compl_haltingSet : haltingSetᶜ.IsProductive :=
  isProductiveFun_compl_haltingSet_id.isProductive

/-- The self-halting set `Code.haltingSet` is creative. -/
theorem isCreative_haltingSet : haltingSet.IsCreative :=
  ⟨isOneOneComplete_haltingSet.rePred, isProductive_compl_haltingSet⟩

end Nat.Partrec.Code

namespace Nat.Partrec

/-- The complement `Nat.Partrec.diagonalHaltingSetᶜ` of the diagonal halting set is productive. -/
theorem isProductive_compl_diagonalHaltingSet : diagonalHaltingSetᶜ.IsProductive :=
  oneOneEquiv_haltingSet_diagonalHaltingSet.compl.isProductive_iff.1
    Code.isProductive_compl_haltingSet

/-- The classical numerical diagonal halting set `Nat.Partrec.diagonalHaltingSet` is creative. -/
theorem isCreative_diagonalHaltingSet : diagonalHaltingSet.IsCreative :=
  ⟨isOneOneComplete_diagonalHaltingSet.rePred, isProductive_compl_diagonalHaltingSet⟩

end Nat.Partrec

/-- Every many-one complete subset of a primitive-codable carrier is creative. -/
theorem REPred.IsManyOneComplete.isCreative {α : Type*} [Primcodable α] {C : Set α}
    (hC : REPred.IsManyOneComplete (· ∈ C)) : C.IsCreative :=
  ⟨hC.rePred, Nat.Partrec.Code.isProductive_compl_haltingSet.of_manyOneReducible
    (hC.manyOneReducible Nat.Partrec.Code.isOneOneComplete_haltingSet.rePred).compl⟩

/-- Every one-one complete subset of a primitive-codable carrier is creative. -/
theorem REPred.IsOneOneComplete.isCreative {α : Type*} [Primcodable α] {C : Set α}
    (hC : REPred.IsOneOneComplete (· ∈ C)) : C.IsCreative := hC.isManyOneComplete.isCreative

namespace Set

section MyhillCreative

variable {α : Type*} [Denumerable α]

/-- On a denumerable carrier `α`, every creative subset `C : Set α` is one-one complete, via an
injective productive function for `Cᶜ` and `Nat.Partrec.Code.fixedPointParam`. -/
theorem IsCreative.isOneOneComplete {C : Set α} (hC : C.IsCreative) :
    REPred.IsOneOneComplete (· ∈ C) := by
  rw [REPred.isOneOneComplete_iff]
  refine ⟨hC.rePred, fun q hq ↦ ?_⟩
  obtain ⟨p, hpInj, hpProd⟩ := hC.isProductive_compl.exists_injective_isProductiveFun
  obtain ⟨cA, hcA⟩ := TauCeti.Enumeration.rePred_iff_exists_code.1 hq
  let guardOpt : ℕ → Option ℕ := fun m ↦
    cond (m.unpair.2.unpair.2 == encode (p (ofNat Nat.Partrec.Code m.unpair.2.unpair.1)))
      (some m.unpair.1) none
  have hguard : Computable guardOpt :=
    Computable.cond
      (Primrec.beq.to_comp.comp
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))
        (Computable.encode.comp (hpProd.computable.comp ((Computable.ofNat Nat.Partrec.Code).comp
          (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))))))
      (Computable.option_some.comp (Computable.fst.comp Computable.unpair))
      (Computable.const none)
  let H : ℕ →. ℕ := fun m ↦ (guardOpt m : Part ℕ).bind fun z ↦ cA.eval z
  have hH : Nat.Partrec H := Partrec.nat_iff.1 <| hguard.ofOption.bind
    (Nat.Partrec.Code.eval_part.comp (Computable.const cA) Computable.snd).to₂
  obtain ⟨cH, hcH⟩ := Nat.Partrec.Code.exists_code.1 hH
  let r : ℕ → Nat.Partrec.Code := Nat.Partrec.Code.fixedPointParam cH
  have hrComp : Computable r :=
    Nat.Partrec.Code.computable₂_fixedPointParam.comp (Computable.const cH) Computable.id
  have hdom : ∀ (a : ℕ) (x : α), x ∈ (r a).domSet ↔ x = p (r a) ∧ q a := by
    intro a x
    rw [Nat.Partrec.Code.mem_domSet]
    have heval : (r a).eval (encode x) = H (Nat.pair a (Nat.pair (encode (r a)) (encode x))) := by
      dsimp only [r]; rw [Nat.Partrec.Code.eval_fixedPointParam, hcH]
    rw [heval]; dsimp only [H, guardOpt]; simp only [Nat.unpair_pair, ofNat_encode]
    cases hbeq : (encode x == encode (p (r a)))
    · have hne : x ≠ p (r a) := fun h ↦ by simp [h] at hbeq
      simp [hne]
    · have heq : x = p (r a) := encode_injective (beq_iff_eq.1 hbeq)
      simpa [heq] using (hcA a).symm
  refine ⟨fun a ↦ p (r a), hpProd.computable.comp hrComp,
    hpInj.comp (Nat.Partrec.Code.fixedPointParam_injective cH), fun a ↦ ⟨fun hqa ↦ ?_, fun hm ↦ ?_⟩⟩
  · by_contra hnotC
    exact (hpProd.mem_diff (fun x hx ↦ ((hdom a x).1 hx).1 ▸ hnotC)).2
      ((hdom a (p (r a))).2 ⟨rfl, hqa⟩)
  · by_contra hnqa
    exact (hpProd.mem_diff fun x hx ↦ False.elim (hnqa ((hdom a x).1 hx).2)).1 hm

/-- On a denumerable carrier `α`, every creative subset `C : Set α` is many-one complete. -/
theorem IsCreative.isManyOneComplete {C : Set α} (hC : C.IsCreative) :
    REPred.IsManyOneComplete (· ∈ C) := hC.isOneOneComplete.isManyOneComplete

/-- **Myhill's Characterization of Creative Sets**: for `C : Set α` on `[Denumerable α]`,
creativity, `m`-completeness, `1`-completeness, `1`-equivalence to `Code.haltingSet`, and
computable isomorphism to `Code.haltingSet` are all equivalent. -/
theorem tfae_isCreative {C : Set α} :
    [C.IsCreative, REPred.IsManyOneComplete (· ∈ C), REPred.IsOneOneComplete (· ∈ C),
      OneOneEquiv (· ∈ C) (· ∈ Nat.Partrec.Code.haltingSet),
      ∃ e : α ≃ Nat.Partrec.Code,
        e.Computable ∧ ∀ a, a ∈ C ↔ e a ∈ Nat.Partrec.Code.haltingSet].TFAE := by
  tfae_have 1 → 3 := IsCreative.isOneOneComplete
  tfae_have 3 → 4 := fun h ↦ h.oneOneEquiv Nat.Partrec.Code.isOneOneComplete_haltingSet
  tfae_have 4 → 5 := OneOneEquiv.exists_computable_equiv
  tfae_have 5 → 2 := fun h ↦
    ((oneOneEquiv_iff_exists_computable_equiv.2 h).to_many_one.isManyOneComplete_iff).2
      Nat.Partrec.Code.isOneOneComplete_haltingSet.isManyOneComplete
  tfae_have 2 → 1 := REPred.IsManyOneComplete.isCreative
  tfae_finish

/-- On a denumerable carrier, creativity coincides with many-one completeness. -/
theorem isCreative_iff_isManyOneComplete {C : Set α} :
    C.IsCreative ↔ REPred.IsManyOneComplete (· ∈ C) := tfae_isCreative.out 1 2

/-- On a denumerable carrier, creativity coincides with one-one completeness. -/
theorem isCreative_iff_isOneOneComplete {C : Set α} :
    C.IsCreative ↔ REPred.IsOneOneComplete (· ∈ C) := tfae_isCreative.out 1 3

/-- On a denumerable carrier, creativity coincides with one-one equivalence to `Code.haltingSet`. -/
theorem isCreative_iff_oneOneEquiv_haltingSet {C : Set α} :
    C.IsCreative ↔ OneOneEquiv (· ∈ C) (· ∈ Nat.Partrec.Code.haltingSet) := tfae_isCreative.out 1 4

/-- On a denumerable carrier, creativity coincides with computable isomorphism to
`Code.haltingSet`. -/
theorem isCreative_iff_exists_computable_equiv_haltingSet {C : Set α} :
    C.IsCreative ↔ ∃ e : α ≃ Nat.Partrec.Code,
      e.Computable ∧ ∀ a, a ∈ C ↔ e a ∈ Nat.Partrec.Code.haltingSet := tfae_isCreative.out 1 5

/-- Any two creative sets on denumerable carriers are one-one equivalent. -/
theorem IsCreative.oneOneEquiv {β : Type*} [Denumerable β] {C₁ : Set α} {C₂ : Set β}
    (h₁ : C₁.IsCreative) (h₂ : C₂.IsCreative) : OneOneEquiv (· ∈ C₁) (· ∈ C₂) :=
  h₁.isOneOneComplete.oneOneEquiv h₂.isOneOneComplete

/-- **Computable isomorphism of creative sets**: any two creative subsets on denumerable carriers
admit a computable bijection `e : α ≃ β` transporting `C₁` onto `C₂`. -/
theorem IsCreative.exists_computable_equiv {β : Type*} [Denumerable β] {C₁ : Set α} {C₂ : Set β}
    (h₁ : C₁.IsCreative) (h₂ : C₂.IsCreative) :
    ∃ e : α ≃ β, e.Computable ∧ ∀ a, a ∈ C₁ ↔ e a ∈ C₂ :=
  (h₁.oneOneEquiv h₂).exists_computable_equiv

/-- Set-image form of computable isomorphism between creative sets on denumerable carriers. -/
theorem IsCreative.exists_computable_equiv_image {β : Type*} [Denumerable β]
    {C₁ : Set α} {C₂ : Set β} (h₁ : C₁.IsCreative) (h₂ : C₂.IsCreative) :
    ∃ e : α ≃ β, e.Computable ∧ e '' C₁ = C₂ :=
  oneOneEquiv_mem_iff_exists_computable_equiv.1 (h₁.oneOneEquiv h₂)

end MyhillCreative

/-! ### Post's Theorem for Many-One Degrees of Simple Sets -/

section SimpleNotCreative

variable {α : Type*} [Primcodable α]

/-- The complement of a simple set is immune and therefore not productive. -/
theorem Simple.not_isProductive_compl {A : Set α} (hA : A.Simple) : ¬ Aᶜ.IsProductive :=
  fun hP ↦ hP.not_immune hA.immune_compl

/-- **No simple set is creative.** -/
theorem Simple.not_isCreative {A : Set α} (hA : A.Simple) : ¬ A.IsCreative :=
  fun hC ↦ hA.not_isProductive_compl hC.isProductive_compl

/-- **Post's Theorem for `m`-completeness**: no simple set is many-one complete. -/
theorem Simple.not_isManyOneComplete {A : Set α} (hA : A.Simple) :
    ¬ REPred.IsManyOneComplete (· ∈ A) := fun hm ↦ hA.not_isCreative hm.isCreative

/-- **Post's Theorem for `1`-completeness**: no simple set is one-one complete. -/
theorem Simple.not_isOneOneComplete {A : Set α} (hA : A.Simple) :
    ¬ REPred.IsOneOneComplete (· ∈ A) := fun h1 ↦ hA.not_isManyOneComplete h1.isManyOneComplete

end SimpleNotCreative

end Set

namespace TauCeti

/-- `TauCeti.postSimpleSet` does not have computable membership. -/
theorem not_computablePred_postSimpleSet : ¬ ComputablePred (· ∈ postSimpleSet) :=
  simple_postSimpleSet.not_computablePred

/-- `TauCeti.postSimpleSet` is not creative. -/
theorem not_isCreative_postSimpleSet : ¬ postSimpleSet.IsCreative :=
  simple_postSimpleSet.not_isCreative

/-- `TauCeti.postSimpleSet` is not many-one complete. -/
theorem not_isManyOneComplete_postSimpleSet : ¬ REPred.IsManyOneComplete (· ∈ postSimpleSet) :=
  simple_postSimpleSet.not_isManyOneComplete

/-- `TauCeti.postSimpleSet` is not one-one complete. -/
theorem not_isOneOneComplete_postSimpleSet : ¬ REPred.IsOneOneComplete (· ∈ postSimpleSet) :=
  simple_postSimpleSet.not_isOneOneComplete

/-- The singleton `{0} : Set ℕ` is many-one reducible to `TauCeti.postSimpleSet`. -/
theorem manyOneReducible_singleton_zero_postSimpleSet :
    (· ∈ ({0} : Set ℕ)) ≤₀ (· ∈ postSimpleSet) := by
  have huniv : REPred (· ∈ (Set.univ : Set ℕ)) :=
    (Computable.computablePred (Computable.const true)).to_re
  obtain ⟨aPos, -, haPos⟩ := simple_postSimpleSet.inter_nonempty huniv Set.infinite_univ
  obtain ⟨aNeg, haNeg⟩ := infinite_compl_postSimpleSet.nonempty
  let f : ℕ → ℕ := fun n ↦ Nat.casesOn n aPos fun _ ↦ aNeg
  have hf : Primrec f :=
    Primrec.nat_casesOn Primrec.id (Primrec.const aPos) (Primrec.const aNeg).to₂
  refine ⟨f, hf.to_comp, fun n ↦ ?_⟩
  cases n <;> simp [f, haPos, show aNeg ∉ postSimpleSet from haNeg]

/-- `TauCeti.postSimpleSet` is not many-one reducible to `{0} : Set ℕ`. -/
theorem not_manyOneReducible_postSimpleSet_singleton_zero :
    ¬ ((· ∈ postSimpleSet) ≤₀ (· ∈ ({0} : Set ℕ))) := by
  intro hred
  have hcomp0 : ComputablePred (· ∈ ({0} : Set ℕ)) :=
    Computable.computablePred (Primrec.eq.decide.comp Primrec.id (Primrec.const 0)).to_comp
  exact not_computablePred_postSimpleSet
    (ComputablePred.computable_of_manyOneReducible hred hcomp0)

/-- `TauCeti.postSimpleSet` is one-one reducible to `Nat.Partrec.diagonalHaltingSet`. -/
theorem oneOneReducible_postSimpleSet_diagonalHaltingSet :
    (· ∈ postSimpleSet) ≤₁ (· ∈ Nat.Partrec.diagonalHaltingSet) :=
  Nat.Partrec.isOneOneComplete_diagonalHaltingSet.oneOneReducible rePred_mem_postSimpleSet

/-- `TauCeti.postSimpleSet` is many-one reducible to `Nat.Partrec.diagonalHaltingSet`. -/
theorem manyOneReducible_postSimpleSet_diagonalHaltingSet :
    (· ∈ postSimpleSet) ≤₀ (· ∈ Nat.Partrec.diagonalHaltingSet) :=
  oneOneReducible_postSimpleSet_diagonalHaltingSet.to_many_one

/-- `Nat.Partrec.diagonalHaltingSet` is not many-one reducible to `TauCeti.postSimpleSet`. -/
theorem not_manyOneReducible_diagonalHaltingSet_postSimpleSet :
    ¬ ((· ∈ Nat.Partrec.diagonalHaltingSet) ≤₀ (· ∈ postSimpleSet)) := by
  intro hred
  apply not_isManyOneComplete_postSimpleSet
  rw [REPred.isManyOneComplete_iff]
  exact ⟨rePred_mem_postSimpleSet, fun p hp ↦
    (Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.manyOneReducible hp).trans
      hred⟩

/-- `Nat.Partrec.diagonalHaltingSet` is not one-one reducible to `TauCeti.postSimpleSet`. -/
theorem not_oneOneReducible_diagonalHaltingSet_postSimpleSet :
    ¬ ((· ∈ Nat.Partrec.diagonalHaltingSet) ≤₁ (· ∈ postSimpleSet)) :=
  fun hred ↦ not_manyOneReducible_diagonalHaltingSet_postSimpleSet hred.to_many_one

/-- In `ManyOneDegree`, `ManyOneDegree.of {0} < ManyOneDegree.of TauCeti.postSimpleSet`. -/
theorem manyOneDegree_singleton_zero_lt_postSimpleSet :
    ManyOneDegree.of ({0} : Set ℕ) < ManyOneDegree.of postSimpleSet :=
  lt_iff_le_not_ge.2 ⟨ManyOneDegree.of_le_of.2 manyOneReducible_singleton_zero_postSimpleSet,
    fun hle ↦ not_manyOneReducible_postSimpleSet_singleton_zero (ManyOneDegree.of_le_of.1 hle)⟩

/-- In `ManyOneDegree`, `ManyOneDegree.of postSimpleSet < ManyOneDegree.of diagonalHaltingSet`. -/
theorem manyOneDegree_postSimpleSet_lt_diagonalHaltingSet :
    ManyOneDegree.of postSimpleSet < ManyOneDegree.of Nat.Partrec.diagonalHaltingSet :=
  lt_iff_le_not_ge.2 ⟨ManyOneDegree.of_le_of.2 manyOneReducible_postSimpleSet_diagonalHaltingSet,
    fun hle ↦ not_manyOneReducible_diagonalHaltingSet_postSimpleSet
      (ManyOneDegree.of_le_of.1 hle)⟩

/-- **Post's Theorem for Many-One Degrees**: `TauCeti.postSimpleSet` occupies a c.e. many-one
degree strictly intermediate between `{0}` and `Nat.Partrec.diagonalHaltingSet`. -/
theorem manyOneDegree_singleton_zero_lt_postSimpleSet_lt_diagonalHaltingSet :
    ManyOneDegree.of ({0} : Set ℕ) < ManyOneDegree.of postSimpleSet ∧
      ManyOneDegree.of postSimpleSet < ManyOneDegree.of Nat.Partrec.diagonalHaltingSet :=
  ⟨manyOneDegree_singleton_zero_lt_postSimpleSet,
    manyOneDegree_postSimpleSet_lt_diagonalHaltingSet⟩

end TauCeti

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

namespace Set

/-- Positive non-vacuity witness on `ℕ`: there exists a productive subset of `ℕ`. -/
theorem exists_set_nat_isProductive : ∃ P : Set ℕ, P.IsProductive :=
  ⟨Nat.Partrec.diagonalHaltingSetᶜ, Nat.Partrec.isProductive_compl_diagonalHaltingSet⟩

/-- Positive non-vacuity witness on any denumerable carrier `α`: there exists a productive subset
of `α` admitting an injective productive function. -/
theorem exists_set_isProductive (α : Type*) [Denumerable α] :
    ∃ (P : Set α) (g : Nat.Partrec.Code → α), Function.Injective g ∧ P.IsProductiveFun g := by
  let P : Set α := {a | encode a ∈ Nat.Partrec.diagonalHaltingSetᶜ}
  have heqv : OneOneEquiv (· ∈ P) (· ∈ Nat.Partrec.diagonalHaltingSetᶜ) :=
    ⟨⟨encode, Computable.encode, encode_injective, fun _ ↦ Iff.rfl⟩,
      ⟨ofNat α, Computable.ofNat α, (Denumerable.eqv α).symm.injective, fun n ↦ by simp [P]⟩⟩
  obtain ⟨g, hginj, hg⟩ :=
    (heqv.isProductive_iff.2
      Nat.Partrec.isProductive_compl_diagonalHaltingSet).exists_injective_isProductiveFun
  exact ⟨P, g, hginj, hg⟩

/-- No function is a productive function for the empty set `∅ : Set α`. -/
theorem not_isProductiveFun_empty {α : Type*} [Primcodable α] (f : Nat.Partrec.Code → α) :
    ¬ (∅ : Set α).IsProductiveFun f :=
  fun hf ↦ (hf.mem_diff (c := Nat.Partrec.Code.emptyDom)
    (by simp [Nat.Partrec.Code.domSet_emptyDom])).1

/-- No constant function is a productive function for any subset `P : Set α`. -/
theorem not_isProductiveFun_const {α : Type*} [Primcodable α] (P : Set α) (a : α) :
    ¬ P.IsProductiveFun (fun _ ↦ a) := by
  intro hf
  have haP : a ∈ P :=
    (hf.mem_diff (c := Nat.Partrec.Code.emptyDom) (by simp [Nat.Partrec.Code.domSet_emptyDom])).1
  have hsub : (Nat.Partrec.Code.aug Nat.Partrec.Code.emptyDom a).domSet ⊆ P := by
    simp [Nat.Partrec.Code.domSet_emptyDom, haP]
  exact (hf.mem_diff hsub).2 (by simp)

/-- Negative non-tautology witness for `Set.IsProductiveFun` on `ℕ`: even for a productive subset
of `ℕ`, there exists a computable map `Nat.Partrec.Code → ℕ` that is not a productive function for
it. -/
theorem exists_not_isProductiveFun :
    ∃ (P : Set ℕ) (f : Nat.Partrec.Code → ℕ),
      P.IsProductive ∧ Computable f ∧ ¬ P.IsProductiveFun f :=
  ⟨Nat.Partrec.diagonalHaltingSetᶜ, fun _ ↦ 0,
    Nat.Partrec.isProductive_compl_diagonalHaltingSet, Computable.const 0,
    not_isProductiveFun_const _ 0⟩

/-- Negative non-tautology witness on `ℕ`: `TauCeti.postSimpleSetᶜ` is infinite and non-c.e., yet
immune and therefore not productive. -/
theorem exists_set_nat_infinite_not_rePred_not_isProductive :
    ∃ P : Set ℕ, P.Infinite ∧ ¬ REPred (· ∈ P) ∧ ¬ P.IsProductive :=
  ⟨TauCeti.postSimpleSetᶜ, TauCeti.infinite_compl_postSimpleSet,
    TauCeti.simple_postSimpleSet.immune_compl.not_rePred,
    TauCeti.simple_postSimpleSet.not_isProductive_compl⟩

/-- Positive non-vacuity witness on `ℕ`: `Nat.Partrec.diagonalHaltingSet` is creative. -/
theorem exists_set_nat_isCreative : ∃ C : Set ℕ, C.IsCreative :=
  ⟨Nat.Partrec.diagonalHaltingSet, Nat.Partrec.isCreative_diagonalHaltingSet⟩

/-- Positive non-vacuity witness on any denumerable carrier `α`: there exists a creative subset. -/
theorem exists_set_isCreative (α : Type*) [Denumerable α] : ∃ C : Set α, C.IsCreative := by
  obtain ⟨C, hC⟩ := REPred.exists_set_isOneOneComplete α; exact ⟨C, hC.isCreative⟩

/-- Negative non-tautology witness on `ℕ`: `TauCeti.postSimpleSet` is c.e. and undecidable, yet
not creative. -/
theorem exists_set_nat_rePred_not_computablePred_not_isCreative :
    ∃ C : Set ℕ, REPred (· ∈ C) ∧ ¬ ComputablePred (· ∈ C) ∧ ¬ C.IsCreative :=
  ⟨TauCeti.postSimpleSet, TauCeti.rePred_mem_postSimpleSet,
    TauCeti.not_computablePred_postSimpleSet, TauCeti.not_isCreative_postSimpleSet⟩

/-- Negative non-tautology witness on any denumerable carrier `α`: there exists a c.e.,
undecidable subset of `α` that is not creative. -/
theorem exists_set_rePred_not_computablePred_not_isCreative (α : Type*) [Denumerable α] :
    ∃ C : Set α, REPred (· ∈ C) ∧ ¬ ComputablePred (· ∈ C) ∧ ¬ C.IsCreative := by
  let C : Set α := {a | encode a ∈ TauCeti.postSimpleSet}
  have heqv : OneOneEquiv (· ∈ C) (· ∈ TauCeti.postSimpleSet) :=
    ⟨⟨encode, Computable.encode, encode_injective, fun _ ↦ Iff.rfl⟩,
      ⟨ofNat α, Computable.ofNat α, (Denumerable.eqv α).symm.injective, fun n ↦ by simp [C]⟩⟩
  exact ⟨C, heqv.rePred_iff.2 TauCeti.rePred_mem_postSimpleSet,
    fun hcomp ↦ TauCeti.not_computablePred_postSimpleSet (heqv.computablePred_iff.1 hcomp),
    fun hC ↦ TauCeti.not_isCreative_postSimpleSet (heqv.isCreative_iff.1 hC)⟩

end Set

end
