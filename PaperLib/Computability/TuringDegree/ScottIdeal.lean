module

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.TuringDegree.TotalDegree
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.SetTheory.Descriptive.Tree

import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Relativized PA Degrees and Scott Ideals

This module develops computability relative to total Turing degrees (`TuringDegree.Total`),
relativized **PA degrees** (`TuringDegree.Total.IsPARelativeTo`), and **Scott ideals**
(`TuringDegree.IsScottIdeal`) on `Order.Ideal TuringDegree.Total`, including:

1. **Computability relative to a total Turing degree** (`TuringDegree.Total.ComputableIn`):
   invariant under choice of set representative `ofSet A = a`, monotone in `a`, and closed under
   primitive recursive combinators, `nat_rec`, and bounded-witness search `find_bool`.
2. **Relativized PA degrees** (`TuringDegree.Total.IsPARelativeTo b a`): `b` computes an
   infinite path through every `a`-computable infinite binary tree. We establish
   `b.IsPARelativeTo a → a ≤ b`, monotonicity, `a.jump.IsPARelativeTo a`,
   `¬ a.IsPARelativeTo a` (via bounded diagonal simulation `Code.evaln`), and the equivalence with
   computing paths through every `a`-computable infinite finitely branching `ℕ`-tree
   (`isPARelativeTo_iff_computes_path_finiteBranching`, where `a` computes both node membership
   and the finite branching-count function `τ ↦ Nat.card ...`).
3. **Scott ideals** (`TuringDegree.IsScottIdeal`): order ideals `I : Order.Ideal Total` closed
   under relative PA extensions, together with proper countable witnesses
   (`isScottIdeal_arithmeticalIdeal`, `exists_isScottIdeal`) and non-Scott witnesses
   (`not_isScottIdeal_bot`, `not_isScottIdeal_principal`).

## Main declarations

- `TuringDegree.Total.ComputableIn`, `TuringDegree.Total.computableIn_iff_ofSet`,
  `TuringDegree.Total.computableIn_bot_iff`, `TuringDegree.Total.ComputableIn.find_bool`,
  `TuringDegree.Total.ofFun_le_iff_computableIn`,
  `TuringDegree.Total.ofSet_le_iff_computableIn_indicator`,
  `TuringDegree.Total.ofSet_setOf_bool_le_iff_computableIn`.
- `TuringDegree.Total.IsPARelativeTo`, `TuringDegree.Total.IsPARelativeTo.le`,
  `TuringDegree.Total.isPARelativeTo_jump`, `TuringDegree.Total.not_isPARelativeTo_self`,
  `TuringDegree.Total.IsPARelativeTo.exists_path_of_finiteBranching`,
  `TuringDegree.Total.isPARelativeTo_iff_computes_path_finiteBranching`.
- `TuringDegree.IsScottIdeal`, `TuringDegree.isScottIdeal_top`,
  `TuringDegree.isScottIdeal_arithmeticalIdeal`, `TuringDegree.exists_isScottIdeal`,
  `TuringDegree.not_isScottIdeal_bot`, `TuringDegree.not_isScottIdeal_principal`,
  `TuringDegree.IsScottIdeal.exists_infinitePath`,
  `TuringDegree.IsScottIdeal.exists_path_of_finiteBranching`.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single
open scoped Computability

namespace TuringDegree

namespace Total

section TotalComputableIn

/-- A total function `f : α → β` between `Primcodable` types is computable relative to a total
Turing degree `a : Total` if it is computable relative to `A.oracle` for some set representative
`ofSet A = a`. -/
@[expose] def ComputableIn {α β : Type*} [Primcodable α] [Primcodable β] (a : Total)
    (f : α → β) : Prop :=
  ∃ A : Set ℕ, ofSet A = a ∧ _root_.ComputableIn {A.oracle} f

/-- Definitional unfolding of `TuringDegree.Total.ComputableIn`. -/
theorem computableIn_def {α β : Type*} [Primcodable α] [Primcodable β] (a : Total) (f : α → β) :
    a.ComputableIn f = ∃ A : Set ℕ, ofSet A = a ∧ _root_.ComputableIn {A.oracle} f := rfl

private theorem computableIn_of_turingReducible {α β : Type*} [Primcodable α] [Primcodable β]
    {A B : Set ℕ} (hAB : A.oracle ≤ᵀ B.oracle) {f : α → β}
    (hf : _root_.ComputableIn {A.oracle} f) : _root_.ComputableIn {B.oracle} f :=
  hf.subst fun _ hg ↦ (Set.mem_singleton_iff.mp hg) ▸ hAB

/-- For any set representative `ofSet A = a`, `a.ComputableIn f` holds iff `f` is computable in
`A.oracle`. -/
theorem computableIn_iff_ofSet {α β : Type*} [Primcodable α] [Primcodable β]
    {A : Set ℕ} {a : Total} (ha : ofSet A = a) {f : α → β} :
    a.ComputableIn f ↔ _root_.ComputableIn {A.oracle} f := by
  refine ⟨fun ⟨B, hBa, hf⟩ ↦ ?_, fun hf ↦ ⟨A, ha, hf⟩⟩
  have hBA : B.oracle ≤ᵀ A.oracle :=
    (ofSet_eq_ofSet_iff.mp (hBa.trans ha.symm)).1
  exact computableIn_of_turingReducible hBA hf

/-- Relative computability is monotone upward in the total degree `a`. -/
theorem ComputableIn.mono {α β : Type*} [Primcodable α] [Primcodable β]
    {a b : Total} (hab : a ≤ b) {f : α → β} (hf : a.ComputableIn f) : b.ComputableIn f := by
  induction b using Total.ind with
  | _ B =>
    obtain ⟨A, rfl, hA⟩ := hf
    exact ⟨B, rfl, computableIn_of_turingReducible (ofSet_le_ofSet_iff.mp hab) hA⟩

/-- A function is computable in `⊥ : Total` iff it is computable. -/
theorem computableIn_bot_iff {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β} :
    (⊥ : Total).ComputableIn f ↔ Computable f := by
  rw [computableIn_iff_ofSet ofSet_empty]
  exact computableIn_empty_oracle_iff

/-- Every computable function is computable relative to any total degree `a`. -/
theorem ComputableIn.of_computable {α β : Type*} [Primcodable α] [Primcodable β]
    (a : Total) {f : α → β} (hf : Computable f) : a.ComputableIn f :=
  (computableIn_bot_iff.mpr hf).mono bot_le

/-- Constant functions are computable relative to any total degree. -/
theorem ComputableIn.const {α β : Type*} [Primcodable α] [Primcodable β] (a : Total) (b : β) :
    a.ComputableIn (fun _ : α ↦ b) :=
  ComputableIn.of_computable a (_root_.Computable.const b)

/-- The identity function is computable relative to any total degree. -/
theorem ComputableIn.id {α : Type*} [Primcodable α] (a : Total) :
    a.ComputableIn (fun x : α ↦ x) :=
  ComputableIn.of_computable a _root_.Computable.id

/-- Composition of total functions computable relative to `a`. -/
theorem ComputableIn.comp {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {a : Total} {f : β → γ} {g : α → β} (hf : a.ComputableIn f) (hg : a.ComputableIn g) :
    a.ComputableIn (fun x ↦ f (g x)) := by
  induction a using Total.ind with
  | _ A =>
    rw [computableIn_iff_ofSet rfl] at hf hg ⊢
    exact _root_.ComputableIn.comp hf hg

/-- Pairing of total functions computable relative to `a`. -/
theorem ComputableIn.pair {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {a : Total} {f : α → β} {g : α → γ} (hf : a.ComputableIn f) (hg : a.ComputableIn g) :
    a.ComputableIn (fun x ↦ (f x, g x)) := by
  induction a using Total.ind with
  | _ A =>
    rw [computableIn_iff_ofSet rfl] at hf hg ⊢
    exact _root_.ComputableIn.pair hf hg

/-- Primitive recursion for functions computable relative to `a`. -/
theorem ComputableIn.nat_rec {α β : Type*} [Primcodable α] [Primcodable β]
    {a : Total} {f : α → ℕ} {g : α → β} {h : α → ℕ × β → β}
    (hf : a.ComputableIn f) (hg : a.ComputableIn g)
    (hh : a.ComputableIn (fun p : α × (ℕ × β) ↦ h p.1 p.2)) :
    a.ComputableIn (fun x ↦ Nat.rec (motive := fun _ ↦ β) (g x) (fun n y ↦ h x (n, y)) (f x)) := by
  induction a using Total.ind with
  | _ A =>
    rw [computableIn_iff_ofSet rfl] at hf hg hh ⊢
    exact _root_.ComputableIn.nat_rec hf hg hh

/-- Congruence along pointwise equality for `TuringDegree.Total.ComputableIn`. -/
theorem ComputableIn.of_eq {α β : Type*} [Primcodable α] [Primcodable β] {a : Total}
    {f g : α → β} (hf : a.ComputableIn f) (h : ∀ x, f x = g x) : a.ComputableIn g := by
  induction a using Total.ind with
  | _ A =>
    rw [computableIn_iff_ofSet rfl] at hf ⊢
    exact hf.of_eq fun x ↦ by simp [h x]

private theorem computableIn_find_bool_aux {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {c : α × ℕ → Bool} (hc : _root_.ComputableIn O c) (hex : ∀ x, ∃ y, c (x, y) = true) :
    _root_.ComputableIn O (fun x ↦ Nat.find (hex x)) := by
  classical
  have hnot : _root_.ComputableIn O (fun p : α × ℕ ↦ !c p) := Primrec.not.computableIn.comp hc
  refine (Nat.RecursiveIn.rfind hnot).of_eq fun m ↦ ?_
  cases e : decode (α := α) m with
  | none => simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some x =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some,
      encode_nat]
    have hrfind : (Nat.rfind fun y ↦ Part.some (decide (encode (!c (x, y)) = 0))) =
        Nat.rfind fun y ↦ Part.some (c (x, y)) := by
      congr 1; funext y; cases c (x, y) <;> rfl
    rw [hrfind, Part.eq_some_iff]
    refine Nat.mem_rfind.2 ⟨?_, fun {y} hy ↦ ?_⟩
    · simpa using Nat.find_spec (hex x)
    · simpa using Nat.find_min (hex x) hy

/-- Unbounded search `Nat.find` for a total Boolean predicate computable relative to `a`. -/
theorem ComputableIn.find_bool {α : Type*} [Primcodable α] {a : Total}
    {c : α × ℕ → Bool} (hc : a.ComputableIn c) (hex : ∀ x, ∃ y, c (x, y) = true) :
    a.ComputableIn (fun x ↦ Nat.find (hex x)) := by
  induction a using Total.ind with
  | _ A =>
    rw [computableIn_iff_ofSet rfl] at hc ⊢
    exact computableIn_find_bool_aux hc hex

/-- A total function `g : ℕ → ℕ` has degree `ofFun g ≤ a` iff `g` is computable in `a`. -/
theorem ofFun_le_iff_computableIn {g : ℕ → ℕ} {a : Total} :
    ofFun g ≤ a ↔ a.ComputableIn g := by
  induction a using Total.ind with
  | _ A =>
    rw [computableIn_iff_ofSet rfl, ← toTuringDegree_le_toTuringDegree_iff,
      toTuringDegree_ofFun, toTuringDegree_ofSet, TuringDegree.ofFun_le_ofSet_iff]

/-- A set `B : Set ℕ` has degree `ofSet B ≤ a` iff `B.indicator 1` is computable in `a`. -/
theorem ofSet_le_iff_computableIn_indicator {B : Set ℕ} {a : Total} :
    ofSet B ≤ a ↔ a.ComputableIn (B.indicator 1 : ℕ → ℕ) := by
  induction a using Total.ind with
  | _ A =>
    rw [ofSet_le_ofSet_iff, Set.turingReducible_iff_computableIn_indicator,
      computableIn_iff_ofSet rfl]

/-- A Boolean predicate `p : ℕ → Bool` defines a set `{n | p n = true}` of degree `≤ a` iff `p`
is computable in `a`. -/
theorem ofSet_setOf_bool_le_iff_computableIn {p : ℕ → Bool} {a : Total} :
    ofSet {n : ℕ | p n = true} ≤ a ↔ a.ComputableIn p := by
  rw [ofSet_le_iff_computableIn_indicator]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ((ComputableIn.of_computable a
        (Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp).comp h).of_eq fun n ↦ ?_
    cases hp : p n <;> simp [Set.indicator, hp]
  · refine ((ComputableIn.of_computable a
        (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).to_comp).comp h).of_eq
      fun n ↦ ?_
    cases hp : p n <;> simp [Set.indicator, hp]

end TotalComputableIn

section PARelative

/-- A total degree `b` is **PA relative to `a`** (`b ≫ a`) if `b` computes an infinite path
through every `a`-computable infinite binary tree `T : Set (List Bool)`. -/
@[expose] def IsPARelativeTo (b a : Total) : Prop :=
  ∀ T : Set (List Bool), Computability.IsBinaryTree T → T.Infinite →
    (∃ mem : List Bool → Bool, a.ComputableIn mem ∧ ∀ w, mem w = true ↔ w ∈ T) →
    ∃ X ∈ Computability.infinitePaths T, b.ComputableIn X

/-- Definitional unfolding of `TuringDegree.Total.IsPARelativeTo`. -/
theorem isPARelativeTo_def (b a : Total) :
    b.IsPARelativeTo a =
      ∀ T : Set (List Bool), Computability.IsBinaryTree T → T.Infinite →
        (∃ mem : List Bool → Bool, a.ComputableIn mem ∧ ∀ w, mem w = true ↔ w ∈ T) →
        ∃ X ∈ Computability.infinitePaths T, b.ComputableIn X := rfl

/-- Unfolding equivalence for `TuringDegree.Total.IsPARelativeTo`. -/
theorem isPARelativeTo_iff {b a : Total} :
    b.IsPARelativeTo a ↔
      ∀ T : Set (List Bool), Computability.IsBinaryTree T → T.Infinite →
        (∃ mem : List Bool → Bool, a.ComputableIn mem ∧ ∀ w, mem w = true ↔ w ∈ T) →
        ∃ X ∈ Computability.infinitePaths T, b.ComputableIn X := Iff.rfl

private lemma list_getElem!_append_left {α : Type*} [Inhabited α] {u r : List α} {i : ℕ}
    (hi : i < u.length) : (u ++ r)[i]! = u[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma and_decide_eq {P Q : Prop} [Decidable P] [Decidable Q] (b : Bool)
    (h : (P ∧ b = true) ↔ Q) : (decide P && b) = decide Q := by
  by_cases hP : P <;> cases b <;> by_cases hQ : Q <;> simp_all

private lemma decide_eq_bool_of_iff {P : Prop} [Decidable P] {b : Bool} (h : P ↔ b = true) :
    decide P = b := by
  by_cases hP : P <;> cases b <;> simp_all

private theorem computableIn_set_bool_of_ofSet {A : Set ℕ} :
    let _ := Classical.propDecidable
    _root_.ComputableIn {A.oracle} (fun n : ℕ ↦ decide (n ∈ A)) := by
  classical
  have hcomp1 : _root_.Computable (fun n : ℕ ↦ n == 1) :=
    (Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp
  refine (hcomp1.computableIn.comp (Set.computableIn_indicator A)).of_eq fun n ↦ ?_
  by_cases hn : n ∈ A <;> simp [Set.indicator, hn]

/-- If `b` is PA relative to `a`, then `a ≤ b`. -/
theorem IsPARelativeTo.le {b a : Total} (h : b.IsPARelativeTo a) : a ≤ b := by
  classical
  induction a using Total.ind with
  | _ A =>
    let T : Set (List Bool) := {w : List Bool | ∀ i < w.length, w[i]! = decide (i ∈ A)}
    have hbin : Computability.IsBinaryTree T := by
      rw [Computability.isBinaryTree_iff]
      intro u v huv hv i hi; obtain ⟨r, rfl⟩ := huv
      simpa [list_getElem!_append_left hi] using hv i (hi.trans_le (by simp))
    have hpref : ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ decide (i.1 ∈ A)) ∈ T := fun n i hi ↦ by
      simp only [List.length_ofFn] at hi; simp [hi]
    have hinf : T.Infinite := Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ List.ofFn (fun i : Fin n ↦ decide (i.1 ∈ A)))
      (fun _ _ hmn ↦ by simpa using congrArg List.length hmn) hpref
    have hcomp : (ofSet A).ComputableIn (fun w : List Bool ↦ decide (w ∈ T)) := by
      rw [computableIn_iff_ofSet rfl]
      have hstep : ComputableIn₂ {A.oracle}
          (fun (w : List Bool) (p : ℕ × Bool) ↦
            p.2 && (w.getD p.1 false == decide (p.1 ∈ A))) := by
        have hget : _root_.Computable (fun p : List Bool × ℕ ↦ p.1.getD p.2 false) :=
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
            (Primrec.const false)).to_comp
        have hdec : _root_.ComputableIn {A.oracle} (fun p : List Bool × (ℕ × Bool) ↦
            p.1.getD p.2.1 false == decide (p.2.1 ∈ A)) :=
          Primrec.beq.computableIn.comp
            ((hget.computableIn.comp (_root_.ComputableIn.fst.pair
              (_root_.ComputableIn.fst.comp _root_.ComputableIn.snd))).pair
              (computableIn_set_bool_of_ofSet.comp
                (_root_.ComputableIn.fst.comp _root_.ComputableIn.snd)))
        exact Primrec.and.computableIn.comp
          ((_root_.ComputableIn.snd.comp _root_.ComputableIn.snd).pair hdec)
      have hrec := _root_.ComputableIn.nat_rec Primrec.list_length.computableIn
        (_root_.ComputableIn.const true) hstep
      refine hrec.of_eq fun w ↦ ?_
      have hfold : ∀ k ≤ w.length,
          Nat.rec true (fun n y ↦ y && (w.getD n false == decide (n ∈ A))) k =
            decide (∀ i < k, w[i]! = decide (i ∈ A)) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show Nat.rec true (fun n y ↦ y && (w.getD n false == decide (n ∈ A))) (k + 1) =
              ((Nat.rec true (fun n y ↦ y && (w.getD n false == decide (n ∈ A))) k) &&
                (w.getD k false == decide (k ∈ A))) from rfl,
            ih (Nat.le_of_succ_le hk)]
          have hget_eq : w.getD k false = w[k]! := by
            rw [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
          rw [hget_eq]
          refine and_decide_eq _ ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦
            ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), beq_iff_eq.mpr (h k (Nat.lt_succ_self k))⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact h1 i hi
          · exact beq_iff_eq.mp h2
      dsimp only; rw [hfold w.length le_rfl]; simp [T]
    obtain ⟨X, hXT, hXb⟩ :=
      h T hbin hinf ⟨fun w : List Bool ↦ decide (w ∈ T), hcomp, fun _ ↦ decide_eq_true_iff⟩
    have hX_eq : X = fun n : ℕ ↦ decide (n ∈ A) := by
      funext n
      have hxn := ((Computability.mem_infinitePaths_iff.mp hXT) (n + 1)) n (by simp)
      have hget : (List.ofFn fun i : Fin (n + 1) ↦ X i)[n]! = X n := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
          Option.getD_some, List.getElem_ofFn]
      exact hget.symm.trans hxn
    have hA_eq : {n : ℕ | decide (n ∈ A) = true} = A := by ext n; simp
    rw [hX_eq] at hXb; simpa [hA_eq] using ofSet_setOf_bool_le_iff_computableIn.mpr hXb

/-- `IsPARelativeTo` is upward-closed in the first argument. -/
theorem IsPARelativeTo.mono_left {b b' a : Total} (hbb' : b ≤ b') (h : b.IsPARelativeTo a) :
    b'.IsPARelativeTo a := fun T hbin hinf hT ↦
  let ⟨X, hXT, hXb⟩ := h T hbin hinf hT; ⟨X, hXT, hXb.mono hbb'⟩

/-- `IsPARelativeTo` is downward-closed in the second argument. -/
theorem IsPARelativeTo.mono_right {b a a' : Total} (haa' : a' ≤ a) (h : b.IsPARelativeTo a) :
    b.IsPARelativeTo a' := fun T hbin hinf ⟨mem, hT, hm⟩ ↦ h T hbin hinf ⟨mem, hT.mono haa', hm⟩

/-- The Turing jump `a.jump` is PA relative to `a`: `A.jump` computes the leftmost infinite path
through every `a`-computable infinite binary tree. -/
theorem isPARelativeTo_jump (a : Total) : a.jump.IsPARelativeTo a := by
  classical
  induction a using Total.ind with
  | _ A =>
    rintro T hbin hinf ⟨memT, hT, hmT⟩
    rw [computableIn_iff_ofSet rfl] at hT
    let P : List Bool → Prop :=
      fun u ↦ ∃ d : ℕ, ∀ v ∈ Computability.allBinaryWords d, u ++ v ∉ T
    have hall : _root_.ComputableIn {A.oracle}
        (fun p : List Bool × ℕ ↦
          (Computability.allBinaryWords p.2).all fun v ↦ !memT (p.1 ++ v)) := by
      have hwords : _root_.Computable (fun d : ℕ ↦ Computability.allBinaryWords d) :=
        Computability.primrec_allBinaryWords.to_comp
      have hrec : _root_.ComputableIn {A.oracle}
          (fun p : List Bool × ℕ ↦
            let L := Computability.allBinaryWords p.2
            Nat.rec (motive := fun _ ↦ Bool) true
              (fun i b ↦ b && !memT (p.1 ++ L.getD i [])) L.length) := by
        have hL : _root_.Computable (fun p : List Bool × ℕ ↦
            Computability.allBinaryWords p.2) := hwords.comp _root_.Computable.snd
        have hstep : ComputableIn₂ {A.oracle}
            (fun (q : List Bool × ℕ) (r : ℕ × Bool) ↦
              r.2 && !memT (q.1 ++ (Computability.allBinaryWords q.2).getD r.1 [])) := by
          have hget : _root_.Computable (fun q : (List Bool × ℕ) × (ℕ × Bool) ↦
              (Computability.allBinaryWords q.1.2).getD q.2.1 []) :=
            (Primrec.option_getD.comp (Primrec.list_getElem?.comp
              (Computability.primrec_allBinaryWords.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.fst.comp Primrec.snd)) (Primrec.const [])).to_comp
          have happ : _root_.Computable (fun q : (List Bool × ℕ) × (ℕ × Bool) ↦
              q.1.1 ++ (Computability.allBinaryWords q.1.2).getD q.2.1 []) :=
            Primrec.list_append.to_comp.comp
              (_root_.Computable.fst.comp _root_.Computable.fst) hget
          have hnotmem : _root_.ComputableIn {A.oracle}
              (fun q : (List Bool × ℕ) × (ℕ × Bool) ↦
                !memT (q.1.1 ++ (Computability.allBinaryWords q.1.2).getD q.2.1 [])) :=
            Primrec.not.computableIn.comp (hT.comp happ.computableIn)
          exact Primrec.and.computableIn.comp
            ((_root_.ComputableIn.snd.comp _root_.ComputableIn.snd).pair hnotmem)
        exact _root_.ComputableIn.nat_rec (Primrec.list_length.to_comp.comp hL).computableIn
          (_root_.ComputableIn.const true) hstep
      refine hrec.of_eq fun ⟨u, d⟩ ↦ ?_
      let L := Computability.allBinaryWords d
      have haux : ∀ k ≤ L.length,
          Nat.rec (motive := fun _ ↦ Bool) true
              (fun i b ↦ b && !memT (u ++ L.getD i [])) k =
            decide (∀ i < k, u ++ L.getD i [] ∉ T) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show Nat.rec (motive := fun _ ↦ Bool) true
                (fun i b ↦ b && !memT (u ++ L.getD i [])) (k + 1) =
              ((Nat.rec (motive := fun _ ↦ Bool) true
                (fun i b ↦ b && !memT (u ++ L.getD i [])) k) &&
                !memT (u ++ L.getD k [])) from rfl,
            ih (Nat.le_of_succ_le hk)]
          refine and_decide_eq _ ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦
            ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), by
              have hk' : memT (u ++ L.getD k []) = false :=
                Bool.eq_false_iff.mpr ((hmT _).not.mpr (h k (Nat.lt_succ_self k)))
              simp only [List.getD_eq_getElem?_getD, Bool.not_eq_eq_eq_not,
                Bool.not_true] at hk' ⊢
              exact hk'⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact h1 i hi
          · exact (hmT _).not.mp (Bool.eq_false_iff.mp (by simpa using h2))
      dsimp only
      rw [haux L.length le_rfl]
      refine congrArg Part.some (decide_eq_bool_of_iff ?_)
      simp only [List.all_eq_true, Bool.not_eq_true']
      refine ⟨fun h v hv ↦ Bool.eq_false_iff.mpr ((hmT _).not.mpr ?_),
        fun h i hi ↦ (hmT _).not.mp (Bool.eq_false_iff.mp ?_)⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        simpa [L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h i hi
      · simpa [L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
          h _ (List.getElem_mem hi)
    have hP_sig : TauCeti.ArithmeticalHierarchy.IsSigma A 1 P :=
      TauCeti.ArithmeticalHierarchy.isSigma_one_iff.mpr ⟨_, hall, fun u ↦ by
        simp only [P, List.all_eq_true, Computability.mem_allBinaryWords_iff, Bool.not_eq_true']
        exact exists_congr fun d ↦
          forall_congr' fun v ↦ imp_congr_right fun _ ↦
            (hmT _).not.symm.trans Bool.eq_false_iff.symm⟩
    obtain ⟨f, hf, _, hiff⟩ := hP_sig.oneOneReducible_jump
    have hP_jump : _root_.ComputableIn {A.jump.oracle} (fun u : List Bool ↦ decide (P u)) :=
      (computableIn_set_bool_of_ofSet.comp hf.computableIn).of_eq fun u ↦
        congrArg Part.some (decide_eq_decide.mpr (hiff u).symm)
    let nextNode : List Bool → List Bool :=
      fun u ↦ if P (u ++ [false]) then u ++ [true] else u ++ [false]
    let nodeSeq : ℕ → List Bool := fun n ↦ nextNode^[n] []
    let X : ℕ → Bool := fun n ↦ decide (P (nodeSeq n ++ [false]))
    have hnext_comp : _root_.ComputableIn {A.jump.oracle} nextNode := by
      have hguard : _root_.ComputableIn {A.jump.oracle}
          (fun u : List Bool ↦ decide (P (u ++ [false]))) :=
        hP_jump.comp ((Primrec.list_append.comp Primrec.id (Primrec.const [false])).computableIn)
      have hcond : _root_.Computable (fun p : Bool × (List Bool × List Bool) ↦
          cond p.1 p.2.1 p.2.2) :=
        (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)).to_comp
      have hbranches : _root_.Computable (fun u : List Bool ↦ (u ++ [true], u ++ [false])) :=
        ((Primrec.list_append.comp Primrec.id (Primrec.const [true])).pair
          (Primrec.list_append.comp Primrec.id (Primrec.const [false]))).to_comp
      refine (hcond.computableIn.comp (hguard.pair hbranches.computableIn)).of_eq fun u ↦ ?_
      by_cases hPu : P (u ++ [false]) <;> simp [nextNode, hPu]
    have hnodeSeq_comp : _root_.ComputableIn {A.jump.oracle} nodeSeq := by
      have hstep : ComputableIn₂ {A.jump.oracle} (fun (_ : ℕ) (p : ℕ × List Bool) ↦
          nextNode p.2) :=
        hnext_comp.comp (_root_.ComputableIn.snd.comp _root_.ComputableIn.snd)
      refine (_root_.ComputableIn.nat_rec _root_.ComputableIn.id
        (_root_.ComputableIn.const ([] : List Bool)) hstep).of_eq fun n ↦ ?_
      induction n with
      | zero => rfl
      | succ n ih =>
        have ih' : Nat.rec [] (fun m b ↦ nextNode (m, b).2) n = nodeSeq n := by simpa using ih
        dsimp only [id_eq]
        rw [show nodeSeq (n + 1) = nextNode (nodeSeq n) from Function.iterate_succ_apply' _ _ _,
          ← ih']
    have hX_comp : _root_.ComputableIn {A.jump.oracle} X :=
      hP_jump.comp ((Primrec.list_append.comp Primrec.id (Primrec.const [false])).computableIn.comp
        hnodeSeq_comp)
    have hExtInf_not_P : ∀ u : List Bool, {v ∈ T | u <+: v}.Infinite ↔ ¬ P u := fun u ↦ by
      refine ⟨fun hinf_u ⟨d, hd⟩ ↦ ?_, fun hnotP hfin_u ↦ ?_⟩
      · obtain ⟨v, hv, huv⟩ := hbin.forall_depth_exists_ext_of_infinite hinf_u d
        exact hd v hv huv
      · exact hnotP (Computability.exists_depth_no_ext_of_finite hfin_u)
    have hnodeSeq_inf : ∀ n : ℕ, {v ∈ T | nodeSeq n <+: v}.Infinite := by
      intro n
      induction n with
      | zero => simpa [nodeSeq] using hinf
      | succ n ih =>
        rw [show nodeSeq (n + 1) = nextNode (nodeSeq n) from Function.iterate_succ_apply' _ _ _]
        dsimp only [nextNode]
        split_ifs with hfalse
        · exact (Computability.IsBinaryTree.infinite_extensions_append_false_or_true ih
            ).resolve_left ((hExtInf_not_P _).not.mpr (not_not.mpr hfalse))
        · exact (hExtInf_not_P _).mpr hfalse
    have hofFn : ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ X i) = nodeSeq n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hstep : nodeSeq (n + 1) = nodeSeq n ++ [X n] := by
          rw [show nodeSeq (n + 1) = nextNode (nodeSeq n) from Function.iterate_succ_apply' _ _ _]
          dsimp only [nextNode, X]
          cases h : decide (P (nodeSeq n ++ [false]))
          · simp [decide_eq_false_iff_not.mp h]
          · simp [of_decide_eq_true h]
        simp only [List.ofFn_succ', Fin.val_castSucc, Fin.val_last, List.concat_eq_append, ih,
          hstep]
    refine ⟨X, Computability.mem_infinitePaths_iff.mpr fun n ↦ ?_, ?_⟩
    · rw [hofFn]; exact hbin.mem_of_infinite_extensions (hnodeSeq_inf n)
    · rw [jump_ofSet, computableIn_iff_ofSet rfl]; exact hX_comp

private theorem computableIn_evaln_setAnswers (A : Set ℕ) :
    _root_.ComputableIn {A.oracle}
      (fun p : ℕ × Code × ℕ ↦ Code.evaln (Code.setAnswers A) p.1 p.2.1 p.2.2) := by
  have hpref : _root_.ComputableIn {A.oracle}
      (fun k : ℕ ↦ (List.range k).map (A.indicator (1 : ℕ → ℕ))) := by
    have h2 : ComputableIn₂ {A.oracle} (fun (_ : ℕ) n ↦ A.indicator (1 : ℕ → ℕ) n) :=
      (Set.computableIn_indicator A).comp _root_.ComputableIn.snd
    exact (ComputableIn₂.list_range_map h2).comp
      (_root_.ComputableIn.id.pair _root_.ComputableIn.id)
  have hargs : _root_.ComputableIn {A.oracle}
      (fun p : ℕ × Code × ℕ ↦
        ((List.range p.1).map (A.indicator (1 : ℕ → ℕ)), p.1, p.2.1, p.2.2)) :=
    (hpref.comp _root_.ComputableIn.fst).pair _root_.ComputableIn.id
  refine (Code.primrec_evaln_list.computableIn.comp hargs).of_eq fun ⟨k, c, n⟩ ↦ ?_
  dsimp only
  rw [Code.evaln_range_map,
    show Code.setAnswers A = fun z ↦ some (A.indicator 1 z) from funext (Code.setAnswers_apply A)]

/-- No total Turing degree is PA relative to itself (`¬ a.IsPARelativeTo a`). -/
theorem not_isPARelativeTo_self (a : Total) : ¬ a.IsPARelativeTo a := by
  classical
  induction a using Total.ind with
  | _ A =>
    intro hpa
    let avoids : List Bool → ℕ → Bool := fun w e ↦
      match Code.evaln (Code.setAnswers A) w.length (ofNat Code e) e with
      | none => true
      | some d => decide (w[e]! ≠ decide (d.output = 0))
    let T : Set (List Bool) := {w : List Bool | ∀ e < w.length, avoids w e = true}
    have hbin : Computability.IsBinaryTree T := by
      rw [Computability.isBinaryTree_iff]
      intro u v huv hv e he
      obtain ⟨r, rfl⟩ := huv
      have huv : u.length ≤ (u ++ r).length := by simp
      have hve := hv e (he.trans_le huv)
      dsimp only [avoids] at hve ⊢
      cases hu : Code.evaln (Code.setAnswers A) u.length (ofNat Code e) e with
      | none => simp
      | some d =>
        have hv_eval : Code.evaln (Code.setAnswers A) (u ++ r).length (ofNat Code e) e =
            some d := Code.evaln_mono huv hu
        rw [hv_eval] at hve
        simpa [list_getElem!_append_left he] using hve
    have hinf : T.Infinite := by
      let wit : ℕ → List Bool := fun n ↦
        List.ofFn fun e : Fin n ↦
          match Code.evaln (Code.setAnswers A) n (ofNat Code e.1) e.1 with
          | none => false
          | some d => !decide (d.output = 0)
      have hwit_mem : ∀ n : ℕ, wit n ∈ T := by
        intro n e he
        have he' : e < n := by simpa [wit] using he
        dsimp only [avoids]
        rw [show (wit n).length = n by simp [wit]]
        cases hc : Code.evaln (Code.setAnswers A) n (ofNat Code e) e with
        | none => rfl
        | some d =>
          have hget : (wit n)[e]! = !decide (d.output = 0) := by simp [wit, he', hc]
          rw [hget]; simp
      refine Set.infinite_of_injective_forall_mem (f := wit) (fun m n hmn ↦ ?_) hwit_mem
      simpa [wit] using congrArg List.length hmn
    have hcompT : (ofSet A).ComputableIn (fun w : List Bool ↦ decide (w ∈ T)) := by
      rw [computableIn_iff_ofSet rfl]
      have havoids : _root_.ComputableIn {A.oracle} (fun p : List Bool × ℕ ↦ avoids p.1 p.2) := by
        have heval : _root_.ComputableIn {A.oracle}
            (fun p : List Bool × ℕ ↦
              Code.evaln (Code.setAnswers A) p.1.length (ofNat Code p.2) p.2) :=
          (computableIn_evaln_setAnswers A).comp
            ((Primrec.list_length.to_comp.comp _root_.Computable.fst).computableIn.pair
              (((Primrec.ofNat Code).to_comp.comp _root_.Computable.snd).computableIn.pair
                _root_.ComputableIn.snd))
        have hget : _root_.Computable (fun p : List Bool × ℕ ↦ p.1.getD p.2 false) :=
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
            (Primrec.const false)).to_comp
        have hcomb : _root_.Computable
            (fun q : Bool × Option Code.Halt ↦
              Option.casesOn (motive := fun _ ↦ Bool) q.2 true fun d ↦
                !(q.1 == (d.output == 0))) :=
          (Primrec.option_casesOn Primrec.snd (Primrec.const true)
            (Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.fst)
              (Primrec.beq.comp (Code.Halt.primrec_output.comp Primrec.snd)
                (Primrec.const 0)))).to₂).to_comp
        refine (hcomb.computableIn.comp (hget.computableIn.pair heval)).of_eq fun ⟨w, e⟩ ↦ ?_
        dsimp only [avoids]
        cases Code.evaln (Code.setAnswers A) w.length (ofNat Code e) e with
        | none => rfl
        | some d =>
          cases hwg : w.getD e false <;> cases hdo : d.output == 0 <;>
            simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD] at hwg ⊢ <;>
            simp_all [beq_iff_eq]
      have hstep : ComputableIn₂ {A.oracle}
          (fun (w : List Bool) (p : ℕ × Bool) ↦ p.2 && avoids w p.1) :=
        Primrec.and.computableIn.comp
          ((_root_.ComputableIn.snd.comp _root_.ComputableIn.snd).pair
            (havoids.comp (_root_.ComputableIn.fst.pair
              (_root_.ComputableIn.fst.comp _root_.ComputableIn.snd))))
      have hrec := _root_.ComputableIn.nat_rec Primrec.list_length.computableIn
        (_root_.ComputableIn.const true) hstep
      refine hrec.of_eq fun w ↦ ?_
      have hfold : ∀ k ≤ w.length,
          Nat.rec true (fun e b ↦ b && avoids w e) k = decide (∀ e < k, avoids w e = true) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show Nat.rec true (fun e b ↦ b && avoids w e) (k + 1) =
              ((Nat.rec true (fun e b ↦ b && avoids w e) k) && avoids w k) from rfl,
            ih (Nat.le_of_succ_le hk)]
          refine and_decide_eq _ ⟨fun ⟨h1, h2⟩ e he ↦ ?_, fun h ↦
            ⟨fun e he ↦ h e (Nat.lt_succ_of_lt he), h k (Nat.lt_succ_self k)⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
          · exact h1 e he
          · exact h2
      dsimp only
      rw [hfold w.length le_rfl]
      simp [T]
    obtain ⟨X, hXT, hXa⟩ :=
      hpa T hbin hinf ⟨fun w : List Bool ↦ decide (w ∈ T), hcompT, fun _ ↦ decide_eq_true_iff⟩
    rw [computableIn_iff_ofSet rfl] at hXa
    let g : ℕ → ℕ := fun n ↦ if X n then 0 else 1
    have hg : Nat.RecursiveIn {A.oracle} (fun n : ℕ ↦ Part.some (g n)) := by
      have hg' : _root_.ComputableIn {A.oracle} g :=
        ((Primrec.cond Primrec.id (Primrec.const 0)
          (Primrec.const 1)).to_comp.computableIn.comp hXa).of_eq fun n ↦ by
          cases h : X n <;> simp [g, h]
      exact RecursiveIn.iff_nat.mp hg'
    obtain ⟨c, hc⟩ := Code.exists_code.mp hg
    have hmem_eval : g (encode c) ∈ Code.eval A.oracle c (encode c) := by
      rw [hc]; exact Part.mem_some (g (encode c))
    have hσ : ∀ z y : ℕ, y ∈ A.oracle z → Code.setAnswers A z = some y := fun z y hy ↦ by
      rw [Set.oracle_apply, Part.mem_some_iff] at hy
      rw [Code.setAnswers_apply, hy]
    obtain ⟨k, d, hd, hdout⟩ := Code.exists_evaln_eq_some_of_mem_eval hσ hmem_eval
    let N := max k (encode c + 1)
    have hdN : Code.evaln (Code.setAnswers A) N (ofNat Code (encode c)) (encode c) = some d := by
      rw [ofNat_encode]; exact Code.evaln_mono (le_max_left _ _) hd
    let σ := List.ofFn fun i : Fin N ↦ X i
    have hσT : σ ∈ T := Computability.mem_infinitePaths_iff.mp hXT N
    have he_lt : encode c < σ.length := by
      simp [σ, N, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right k _)]
    have hav := hσT (encode c) he_lt
    have hlen : σ.length = N := by simp [σ]
    dsimp only [avoids] at hav
    rw [hlen, hdN] at hav
    have hσ_at : σ[encode c]! = X (encode c) := by
      have hlt : encode c < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right k _)
      simp [σ, hlt]
    rw [hσ_at] at hav
    dsimp only at hav
    rw [hdout] at hav
    cases hX : X (encode c) <;> simp [g, hX] at hav

section FinitelyBranchingTrees

private lemma level_finite_of_finiteBranching (T : Descriptive.tree ℕ)
    (hfin : ∀ τ ∈ T, {x : ℕ | τ ++ [x] ∈ T}.Finite) :
    ∀ n : ℕ, {τ : List ℕ | τ ∈ T ∧ τ.length = n}.Finite
  | 0 =>
    (Set.finite_singleton ([] : List ℕ)).subset fun _ ⟨_, hlen⟩ ↦ List.length_eq_zero_iff.mp hlen
  | n + 1 => by
    have ih := level_finite_of_finiteBranching T hfin n
    have hsub : {τ : List ℕ | τ ∈ T ∧ τ.length = n + 1} ⊆
        ⋃ τ ∈ {τ : List ℕ | τ ∈ T ∧ τ.length = n},
          (fun x ↦ τ ++ [x]) '' {x : ℕ | τ ++ [x] ∈ T} := by
      intro σ ⟨hσT, hlen⟩
      have hne : σ ≠ [] := fun h ↦ by simp [h] at hlen
      let τ := σ.dropLast
      let x := σ.getLast hne
      have hσ_eq : τ ++ [x] = σ := List.dropLast_concat_getLast hne
      have hτT : τ ∈ T := Descriptive.Tree.mem_of_append (hσ_eq ▸ hσT)
      have hτlen : τ.length = n := by
        have hlen' := congrArg List.length hσ_eq
        simp only [List.length_append, List.length_singleton] at hlen'
        omega
      exact Set.mem_iUnion₂.mpr ⟨τ, ⟨hτT, hτlen⟩, x, by simpa [hσ_eq] using hσT, hσ_eq⟩
    refine (ih.biUnion fun τ hτ ↦ (hfin τ hτ.1).image _).subset hsub

private lemma level_nonempty_of_infinite_finiteBranching (T : Descriptive.tree ℕ)
    (hinf : (T : Set (List ℕ)).Infinite) (hfin : ∀ τ ∈ T, {x : ℕ | τ ++ [x] ∈ T}.Finite)
    (n : ℕ) : ∃ τ : List ℕ, τ ∈ T ∧ τ.length = n := by
  by_contra hnone
  push Not at hnone
  have hsub : (T : Set (List ℕ)) ⊆ ⋃ k ∈ Finset.range n, {τ : List ℕ | τ ∈ T ∧ τ.length = k} := by
    intro τ hτ
    by_cases hlt : τ.length < n
    · exact Set.mem_iUnion₂.mpr ⟨τ.length, Finset.mem_range.mpr hlt, hτ, rfl⟩
    · have htake_mem : τ.take n ∈ T := Descriptive.Tree.mem_of_prefix (List.take_prefix n τ) hτ
      have htake_len : (τ.take n).length = n := List.length_take_of_le (Nat.le_of_not_lt hlt)
      exact False.elim (hnone (τ.take n) htake_mem htake_len)
  exact hinf (((Finset.finite_toSet (Finset.range n)).biUnion fun k _ ↦
    level_finite_of_finiteBranching T hfin k).subset hsub)

private lemma natCard_eq_finset_card {S : Set ℕ} {F : Finset ℕ} (h : ∀ x, x ∈ S ↔ x ∈ F) :
    Nat.card S = F.card :=
  (Nat.card_congr ⟨fun x ↦ ⟨x.1, (h x.1).mp x.2⟩, fun x ↦ ⟨x.1, (h x.1).mpr x.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
    ((@Nat.card_eq_fintype_card (↥F) inferInstance).trans (Fintype.card_coe F))

private theorem computableIn_find_lt {b : Total} {len : ℕ → ℕ} (hlen : b.ComputableIn len)
    (hex : ∀ n : ℕ, ∃ k : ℕ, decide (n < len k) = true) :
    b.ComputableIn (fun n : ℕ ↦ Nat.find (hex n)) :=
  ComputableIn.find_bool
    ((ComputableIn.of_computable b Primrec.nat_lt.decide.to_comp).comp
      ((ComputableIn.of_computable b Computable.fst).pair
        (hlen.comp (ComputableIn.of_computable b Computable.snd))))
    hex

private lemma exists_filterRange_length_eq (T : Descriptive.tree ℕ) (memT : List ℕ → Bool)
    (hmem : ∀ τ, memT τ = true ↔ τ ∈ T)
    (hfin : ∀ τ ∈ T, {x : ℕ | τ ++ [x] ∈ T}.Finite) (τ : List ℕ) :
    ∃ N : ℕ, ((List.range N).filter fun x ↦ memT (τ ++ [x])).length =
      Nat.card {x : ℕ | τ ++ [x] ∈ T} := by
  classical
  by_cases hτ : τ ∈ T
  · have hF : {x : ℕ | τ ++ [x] ∈ T}.Finite := hfin τ hτ
    let F : Finset ℕ := hF.toFinset
    let N : ℕ := F.sup id + 1
    let L : List ℕ := (List.range N).filter fun x ↦ memT (τ ++ [x])
    have htoFinset : L.toFinset = F := by
      ext x
      simp only [L, F, List.mem_toFinset, List.mem_filter, List.mem_range,
        hmem, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id)
        (hF.mem_toFinset.mpr hx)), hx⟩⟩
    refine ⟨N, ?_⟩
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), htoFinset]
    exact (natCard_eq_finset_card fun x ↦ hF.mem_toFinset.symm).symm
  · have hempty : {x : ℕ | τ ++ [x] ∈ T} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hmem_x ↦ hτ (Descriptive.Tree.mem_of_append hmem_x)
    exact ⟨0, by rw [hempty]; simp⟩

private theorem computableIn_ite {α β : Type*} [Primcodable α] [Primcodable β] {a : Total}
    {c : α → Bool} {t e : α → β} (hc : a.ComputableIn c) (ht : a.ComputableIn t)
    (he : a.ComputableIn e) : a.ComputableIn (fun x ↦ if c x then t x else e x) := by
  have hcond : Computable (fun r : Bool × (β × β) ↦ cond r.1 r.2.1 r.2.2) :=
    (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  refine ((ComputableIn.of_computable a hcond).comp (hc.pair (ht.pair he))).of_eq fun x ↦ ?_
  cases c x <;> rfl

private def fbStep (memT : List ℕ → Bool) (children : List ℕ → List ℕ)
    (s : Option (List ℕ × ℕ)) (bit : Bool) : Option (List ℕ × ℕ) :=
  match s with
  | none => none
  | some (τ, cur) =>
    if bit then
      if memT τ && decide (cur < (children τ).length) then
        some (τ ++ [(children τ).getD cur 0], 0)
      else none
    else some (τ, cur + 1)

private def fbRun (memT : List ℕ → Bool) (children : List ℕ → List ℕ)
    (w : List Bool) : Option (List ℕ × ℕ) :=
  w.foldl (fbStep memT children) (some ([], 0))

private def fbAccepts (memT : List ℕ → Bool) (children : List ℕ → List ℕ)
    (w : List Bool) : Bool :=
  match fbRun memT children w with
  | none => false
  | some (τ, cur) => memT τ && (decide (cur = 0) || decide (cur < (children τ).length))

private theorem computableIn_fbStep {a : Total} {memT : List ℕ → Bool}
    {children : List ℕ → List ℕ} (hmem : a.ComputableIn memT)
    (hch : a.ComputableIn children) :
    a.ComputableIn (fun p : Option (List ℕ × ℕ) × Bool ↦ fbStep memT children p.1 p.2) := by
  let q : Option (List ℕ × ℕ) × Bool → List ℕ × ℕ := fun p ↦ p.1.getD ([], 0)
  have hq : a.ComputableIn q :=
    ComputableIn.of_computable a
      (Primrec.option_getD.comp Primrec.fst (Primrec.const ([], 0))).to_comp
  have hτ : a.ComputableIn (fun p ↦ (q p).1) :=
    (ComputableIn.of_computable a Computable.fst).comp hq
  have hcur : a.ComputableIn (fun p ↦ (q p).2) :=
    (ComputableIn.of_computable a Computable.snd).comp hq
  have hchq : a.ComputableIn (fun p ↦ children (q p).1) := hch.comp hτ
  have hlt : a.ComputableIn (fun p ↦ decide ((q p).2 < (children (q p).1).length)) :=
    (ComputableIn.of_computable a Primrec.nat_lt.decide.to_comp).comp
      (hcur.pair ((ComputableIn.of_computable a Primrec.list_length.to_comp).comp hchq))
  have hcond : a.ComputableIn (fun p ↦
      memT (q p).1 && decide ((q p).2 < (children (q p).1).length)) :=
    (ComputableIn.of_computable a Primrec.and.to_comp).comp ((hmem.comp hτ).pair hlt)
  have hext : a.ComputableIn (fun p ↦
      (some ((q p).1 ++ [(children (q p).1).getD (q p).2 0], 0) : Option (List ℕ × ℕ))) := by
    have helem : a.ComputableIn (fun p ↦ (children (q p).1).getD (q p).2 0) :=
      (ComputableIn.of_computable a (Primrec.list_getD (0 : ℕ)).to_comp).comp (hchq.pair hcur)
    have hlist : a.ComputableIn (fun p ↦ (q p).1 ++ [(children (q p).1).getD (q p).2 0]) :=
      (ComputableIn.of_computable a Primrec.list_append.to_comp).comp
        (hτ.pair ((ComputableIn.of_computable a
          (Primrec.list_cons.comp Primrec.id (Primrec.const [])).to_comp).comp helem))
    exact (ComputableIn.of_computable a Primrec.option_some.to_comp).comp
      (hlist.pair (ComputableIn.const a 0))
  have hfalse : a.ComputableIn (fun p ↦ (some ((q p).1, (q p).2 + 1) : Option (List ℕ × ℕ))) :=
    (ComputableIn.of_computable a Primrec.option_some.to_comp).comp
      (hτ.pair ((ComputableIn.of_computable a Primrec.succ.to_comp).comp hcur))
  have hthen := computableIn_ite hcond hext (ComputableIn.const a none)
  have hbody := computableIn_ite (ComputableIn.of_computable a Computable.snd) hthen hfalse
  refine (computableIn_ite
    (ComputableIn.of_computable a (Primrec.option_isSome.comp Primrec.fst).to_comp)
    hbody (ComputableIn.const a none)).of_eq fun ⟨s, bit⟩ ↦ ?_
  cases s with
  | none => rfl
  | some p => cases bit <;> rfl

private theorem computableIn_fbRun {a : Total} {memT : List ℕ → Bool}
    {children : List ℕ → List ℕ} (hmem : a.ComputableIn memT)
    (hch : a.ComputableIn children) : a.ComputableIn (fbRun memT children) := by
  have hstep : a.ComputableIn
      (fun r : List Bool × (ℕ × Option (List ℕ × ℕ)) ↦
        fbStep memT children r.2.2 (r.1.getD r.2.1 false)) := by
    have hbit : a.ComputableIn
        (fun r : List Bool × (ℕ × Option (List ℕ × ℕ)) ↦ r.1.getD r.2.1 false) :=
      ComputableIn.of_computable a
        ((Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst
          (Primrec.fst.comp Primrec.snd)) (Primrec.const false)).to_comp)
    exact (computableIn_fbStep hmem hch).comp
      ((ComputableIn.of_computable a (Computable.snd.comp Computable.snd)).pair hbit)
  have hrec := ComputableIn.nat_rec
    (h := fun (w : List Bool) (p : ℕ × Option (List ℕ × ℕ)) ↦
      fbStep memT children p.2 (w.getD p.1 false))
    (ComputableIn.of_computable a Primrec.list_length.to_comp)
    (ComputableIn.const a (some (([] : List ℕ), 0))) hstep
  refine hrec.of_eq fun w ↦ ?_
  have hfold : ∀ k ≤ w.length,
      Nat.rec (some (([] : List ℕ), 0)) (fun i s ↦ fbStep memT children s (w.getD i false)) k =
        (w.take k).foldl (fbStep memT children) (some ([], 0)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < w.length := hk
      have hget : w.getD k false = w[k] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]; rfl
      rw [show Nat.rec (some (([] : List ℕ), 0))
            (fun i s ↦ fbStep memT children s (w.getD i false)) (k + 1) =
          fbStep memT children
            (Nat.rec (some (([] : List ℕ), 0))
              (fun i s ↦ fbStep memT children s (w.getD i false)) k) (w.getD k false) from rfl,
        ih (Nat.le_of_succ_le hk), hget, List.take_succ_eq_append_getElem hk_lt, List.foldl_append]
      rfl
  dsimp only
  rw [hfold w.length le_rfl, List.take_length]; rfl

private theorem computableIn_fbAccepts {a : Total} {memT : List ℕ → Bool}
    {children : List ℕ → List ℕ} (hmem : a.ComputableIn memT)
    (hch : a.ComputableIn children) : a.ComputableIn (fbAccepts memT children) := by
  have hrun := computableIn_fbRun hmem hch
  have hq : a.ComputableIn (fun w : List Bool ↦ (fbRun memT children w).getD ([], 0)) :=
    (ComputableIn.of_computable a
      (Primrec.option_getD.comp Primrec.id (Primrec.const ([], 0))).to_comp).comp hrun
  have hτ : a.ComputableIn (fun w ↦ ((fbRun memT children w).getD ([], 0)).1) :=
    (ComputableIn.of_computable a Computable.fst).comp hq
  have hcur : a.ComputableIn (fun w ↦ ((fbRun memT children w).getD ([], 0)).2) :=
    (ComputableIn.of_computable a Computable.snd).comp hq
  have hlt : a.ComputableIn
      (fun w ↦ decide (((fbRun memT children w).getD ([], 0)).2 <
        (children ((fbRun memT children w).getD ([], 0)).1).length)) :=
    (ComputableIn.of_computable a Primrec.nat_lt.decide.to_comp).comp
      (hcur.pair ((ComputableIn.of_computable a Primrec.list_length.to_comp).comp
        (hch.comp hτ)))
  have hzero : a.ComputableIn (fun w ↦ decide (((fbRun memT children w).getD ([], 0)).2 = 0)) :=
    (ComputableIn.of_computable a
      (Primrec.eq.decide.comp Primrec.id (Primrec.const 0)).to_comp).comp hcur
  have hgood : a.ComputableIn (fun w ↦
      memT ((fbRun memT children w).getD ([], 0)).1 &&
        (decide (((fbRun memT children w).getD ([], 0)).2 = 0) ||
          decide (((fbRun memT children w).getD ([], 0)).2 <
            (children ((fbRun memT children w).getD ([], 0)).1).length))) :=
    (ComputableIn.of_computable a Primrec.and.to_comp).comp
      ((hmem.comp hτ).pair ((ComputableIn.of_computable a Primrec.or.to_comp).comp
        (hzero.pair hlt)))
  refine (computableIn_ite
    ((ComputableIn.of_computable a Primrec.option_isSome.to_comp).comp hrun)
    hgood (ComputableIn.const a false)).of_eq fun w ↦ ?_
  dsimp only [fbAccepts]
  cases fbRun memT children w <;> rfl

private lemma fbRun_append (memT : List ℕ → Bool) (children : List ℕ → List ℕ)
    (w r : List Bool) :
    fbRun memT children (w ++ r) = r.foldl (fbStep memT children) (fbRun memT children w) :=
  List.foldl_append

private lemma fbAccepts_prefix_step (memT : List ℕ → Bool) (children : List ℕ → List ℕ)
    (w : List Bool) (bit : Bool)
    (hacc : fbAccepts memT children (w ++ [bit]) = true) :
    fbAccepts memT children w = true := by
  dsimp only [fbAccepts] at hacc ⊢
  rw [fbRun_append] at hacc
  cases hw : fbRun memT children w with
  | none => rw [hw] at hacc; simp [fbStep] at hacc
  | some p =>
    rcases p with ⟨τ, cur⟩
    rw [hw] at hacc
    cases bit
    · simp only [List.foldl_cons, List.foldl_nil, fbStep, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hacc
      rcases hacc with ⟨hτ, hzero | hlt⟩
      · exact absurd hzero (Nat.succ_ne_zero _)
      · simp [hτ, Nat.lt_of_succ_lt hlt]
    · simp only [List.foldl_cons, List.foldl_nil, fbStep, ↓reduceIte] at hacc
      split_ifs at hacc with hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp [hcond.1, hcond.2]

private lemma isBinaryTree_fbTree (memT : List ℕ → Bool) (children : List ℕ → List ℕ) :
    Computability.IsBinaryTree {w : List Bool | fbAccepts memT children w = true} :=
  Computability.isBinaryTree_iff.mpr fun u v huv hv ↦ by
    obtain ⟨r, rfl⟩ := huv
    induction r using List.reverseRecOn with
    | nil => simpa using hv
    | append_singleton r bit ih =>
      rw [← List.append_assoc] at hv
      exact ih (fbAccepts_prefix_step memT children (u ++ r) bit hv)

private lemma fbRun_replicate_false (memT : List ℕ → Bool) (children : List ℕ → List ℕ)
    (w : List Bool) (τ : List ℕ) (cur : ℕ) (hw : fbRun memT children w = some (τ, cur)) :
    ∀ k : ℕ, fbRun memT children (w ++ List.replicate k false) = some (τ, cur + k)
  | 0 => by simpa using hw
  | k + 1 => by
    rw [List.replicate_succ', ← List.append_assoc, fbRun_append,
      fbRun_replicate_false memT children w τ cur hw k]
    simp [fbStep, Nat.add_assoc]

private lemma exists_word_fbRun_eq (T : Descriptive.tree ℕ) (memT : List ℕ → Bool)
    (hmem : ∀ σ, memT σ = true ↔ σ ∈ T) (children : List ℕ → List ℕ)
    (hch : ∀ τ x, x ∈ children τ ↔ τ ++ [x] ∈ T) :
    ∀ τ ∈ T, ∃ w : List Bool,
      fbAccepts memT children w = true ∧
        fbRun memT children w = some (τ, 0) := by
  intro τ hτ
  induction τ using List.reverseRecOn with
  | nil => exact ⟨[], by simp [fbAccepts, fbRun, (hmem []).mpr hτ], rfl⟩
  | append_singleton τ x ih =>
    have hτ_mem : τ ∈ T := Descriptive.Tree.mem_of_append hτ
    obtain ⟨w, _, hw⟩ := ih hτ_mem
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hch τ x).mpr hτ)
    let w' := w ++ List.replicate i false ++ [true]
    have hrep := fbRun_replicate_false memT children w τ 0 hw i
    have hrun' : fbRun memT children w' = some (τ ++ [x], 0) := by
      rw [show w' = (w ++ List.replicate i false) ++ [true] from rfl, fbRun_append, hrep]
      simp only [List.foldl_cons, List.foldl_nil, fbStep, ↓reduceIte, zero_add,
        (hmem τ).mpr hτ_mem, hi, decide_true, Bool.and_self]
      have hgetD : (children τ).getD i 0 = x := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hget
      rw [hgetD]
    exact ⟨w', by simp [fbAccepts, hrun', (hmem (τ ++ [x])).mpr hτ], hrun'⟩

private lemma fbRun_pref_step (T : Descriptive.tree ℕ) (memT : List ℕ → Bool)
    (hmem : ∀ σ, memT σ = true ↔ σ ∈ T) (children : List ℕ → List ℕ)
    {X : ℕ → Bool}
    (hpath : X ∈ Computability.infinitePaths
      {w : List Bool | fbAccepts memT children w = true})
    (k : ℕ) :
    ∃ (τ : List ℕ) (cur : ℕ) (τ' : List ℕ) (cur' : ℕ),
      fbRun memT children (List.ofFn fun i : Fin k ↦ X i) = some (τ, cur) ∧
      fbRun memT children (List.ofFn fun i : Fin (k + 1) ↦ X i) =
        some (τ', cur') ∧
      τ ∈ T ∧ τ' ∈ T ∧
      (X k = false → τ' = τ ∧ cur' = cur + 1 ∧ cur' < (children τ).length) ∧
      (X k = true → ∃ x, τ' = τ ++ [x] ∧ cur' = 0) := by
  have hacc := Computability.mem_infinitePaths_iff.mp hpath k
  have hacc' := Computability.mem_infinitePaths_iff.mp hpath (k + 1)
  have hstep_pref : (List.ofFn fun i : Fin (k + 1) ↦ X i) =
      (List.ofFn fun i : Fin k ↦ X i) ++ [X k] := by
    rw [List.ofFn_succ']; simp [List.concat_eq_append]
  dsimp only [Set.mem_ofPred_eq, fbAccepts] at hacc hacc'
  cases hk : fbRun memT children (List.ofFn fun i : Fin k ↦ X i) with
  | none => rw [hk] at hacc; simp at hacc
  | some p =>
    rcases p with ⟨τ, cur⟩
    rw [hk] at hacc
    simp only [Bool.and_eq_true] at hacc
    have hstep_eq : fbRun memT children (List.ofFn fun i : Fin (k + 1) ↦ X i) =
        fbStep memT children (some (τ, cur)) (X k) := by
      rw [hstep_pref, fbRun_append, hk]; rfl
    cases hXk : X k
    · rw [hXk] at hstep_eq
      simp only [fbStep, Bool.false_eq_true, ↓reduceIte] at hstep_eq
      rw [hstep_eq] at hacc'
      simp only [Bool.and_eq_true] at hacc'
      have hcur_lt : cur + 1 < (children τ).length :=
        decide_eq_true_eq.mp ((Bool.or_eq_true _ _ |>.mp hacc'.2).resolve_left (by simp))
      exact ⟨τ, cur, τ, cur + 1, rfl, hstep_eq, (hmem τ).mp hacc.1, (hmem τ).mp hacc'.1,
        fun _ ↦ ⟨rfl, rfl, hcur_lt⟩, fun h ↦ by simp at h⟩
    · rw [hXk] at hstep_eq
      simp only [fbStep, ↓reduceIte] at hstep_eq
      split_ifs at hstep_eq with hcond
      · rw [hstep_eq] at hacc'
        simp only [Bool.and_eq_true] at hacc'
        exact ⟨τ, cur, τ ++ [(children τ).getD cur 0], 0, rfl, hstep_eq,
          (hmem τ).mp hacc.1, (hmem (τ ++ [(children τ).getD cur 0])).mp hacc'.1,
          fun h ↦ by simp at h, fun _ ↦ ⟨(children τ).getD cur 0, rfl, rfl⟩⟩
      · rw [hstep_eq] at hacc'; simp at hacc'

private lemma fbRun_pref_mono_prefix (T : Descriptive.tree ℕ) (memT : List ℕ → Bool)
    (hmem : ∀ σ, memT σ = true ↔ σ ∈ T) (children : List ℕ → List ℕ)
    {X : ℕ → Bool}
    (hpath : X ∈ Computability.infinitePaths
      {w : List Bool | fbAccepts memT children w = true})
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ((fbRun memT children (List.ofFn fun i : Fin k₁ ↦ X i)).getD ([], 0)).1 <+:
    ((fbRun memT children (List.ofFn fun i : Fin k₂ ↦ X i)).getD ([], 0)).1 := by
  induction k₂, hk using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih =>
    obtain ⟨τ, cur, τ', cur', hm, hm', _, _, hfalse, htrue⟩ :=
      fbRun_pref_step T memT hmem children hpath m
    have hstep : ((fbRun memT children
        (List.ofFn fun i : Fin m ↦ X i)).getD ([], 0)).1 <+:
      ((fbRun memT children
        (List.ofFn fun i : Fin (m + 1) ↦ X i)).getD ([], 0)).1 := by
      rw [hm, hm']
      cases hXm : X m
      · obtain ⟨rfl, _⟩ := hfalse hXm; exact List.prefix_rfl
      · obtain ⟨x, rfl, _⟩ := htrue hXm; exact List.prefix_append _ _
    exact ih.trans hstep

private lemma fbRun_pref_exists_true (T : Descriptive.tree ℕ) (memT : List ℕ → Bool)
    (hmem : ∀ σ, memT σ = true ↔ σ ∈ T) (children : List ℕ → List ℕ)
    {X : ℕ → Bool}
    (hpath : X ∈ Computability.infinitePaths
      {w : List Bool | fbAccepts memT children w = true})
    (k : ℕ) : ∃ k' ≥ k, X k' = true := by
  by_contra hnone
  push Not at hnone
  have hall_false : ∀ m : ℕ, X (k + m) = false := fun m ↦
    Bool.eq_false_iff.mpr (hnone (k + m) (Nat.le_add_right k m))
  obtain ⟨τ, cur, _, _, hk, _, _, _, _, _⟩ := fbRun_pref_step T memT hmem children hpath k
  have hcur_eq : ∀ m : ℕ,
      fbRun memT children (List.ofFn fun i : Fin (k + m) ↦ X i) =
        some (τ, cur + m) := by
    intro m
    induction m with
    | zero => simpa using hk
    | succ m ih =>
      obtain ⟨τm, curm, τm', curm', hm, hm', _, _, hfalse, _⟩ :=
        fbRun_pref_step T memT hmem children hpath (k + m)
      rcases Prod.mk.inj (Option.some.inj (hm.symm.trans ih)) with ⟨rfl, hcur_m⟩
      obtain ⟨hτ', hcur', _⟩ := hfalse (hall_false m)
      rw [← Nat.add_assoc, hm', hτ', hcur', hcur_m, Nat.add_assoc]
  let m := (children τ).length + 1
  obtain ⟨τm, curm, τm', curm', hm, _, _, _, hfalse, _⟩ :=
    fbRun_pref_step T memT hmem children hpath (k + m)
  rcases Prod.mk.inj (Option.some.inj (hm.symm.trans (hcur_eq m))) with ⟨rfl, hcur_m⟩
  obtain ⟨_, hcur', hlt⟩ := hfalse (hall_false m)
  rw [hcur', hcur_m] at hlt
  omega

private lemma fbRun_pref_exists_length_gt (T : Descriptive.tree ℕ) (memT : List ℕ → Bool)
    (hmem : ∀ σ, memT σ = true ↔ σ ∈ T) (children : List ℕ → List ℕ)
    {X : ℕ → Bool}
    (hpath : X ∈ Computability.infinitePaths
      {w : List Bool | fbAccepts memT children w = true}) :
    ∀ n : ℕ, ∃ k : ℕ, n <
      ((fbRun memT children (List.ofFn fun i : Fin k ↦ X i)).getD ([], 0)).1.length
  | 0 => by
    obtain ⟨k', _, hXk'⟩ := fbRun_pref_exists_true T memT hmem children hpath 0
    obtain ⟨τ, cur, τ', cur', _, hk'1, _, _, _, htrue⟩ :=
      fbRun_pref_step T memT hmem children hpath k'
    obtain ⟨x, rfl, _⟩ := htrue hXk'
    refine ⟨k' + 1, ?_⟩
    rw [hk'1]
    simp
  | n + 1 => by
    obtain ⟨k, hk⟩ := fbRun_pref_exists_length_gt T memT hmem children hpath n
    obtain ⟨k', hk_le, hXk'⟩ := fbRun_pref_exists_true T memT hmem children hpath k
    have hpref := fbRun_pref_mono_prefix T memT hmem children hpath hk_le
    have hlen_le := List.IsPrefix.length_le hpref
    obtain ⟨τ, cur, τ', cur', hk', hk'1, _, _, _, htrue⟩ :=
      fbRun_pref_step T memT hmem children hpath k'
    obtain ⟨x, rfl, _⟩ := htrue hXk'
    refine ⟨k' + 1, ?_⟩
    rw [hk'] at hlen_le
    rw [hk'1]
    dsimp only [Option.getD_some] at hlen_le ⊢
    simp only [List.length_append, List.length_singleton]
    omega

/-- Every PA degree `b` relative to `a` computes an infinite path through every `a`-computable
infinite finitely branching descriptive tree `T : Descriptive.tree ℕ` (whose branching count
`τ ↦ Nat.card {x | τ ++ [x] ∈ T}` is also `a`-computable). -/
theorem IsPARelativeTo.exists_path_of_finiteBranching {b a : Total} (hpa : b.IsPARelativeTo a)
    (T : Descriptive.tree ℕ) (hinf : (T : Set (List ℕ)).Infinite)
    (hfin : ∀ τ ∈ T, {x : ℕ | τ ++ [x] ∈ T}.Finite)
    (hmem : ∃ mem : List ℕ → Bool, a.ComputableIn mem ∧ ∀ τ, mem τ = true ↔ τ ∈ T)
    (hbr : a.ComputableIn (fun τ : List ℕ ↦ Nat.card {x : ℕ | τ ++ [x] ∈ T})) :
    ∃ f : ℕ → ℕ, (∀ n : ℕ, List.ofFn (fun i : Fin n ↦ f i) ∈ T) ∧ b.ComputableIn f := by
  classical
  obtain ⟨memT, hmem_comp, hmem_iff⟩ := hmem
  have hab : a ≤ b := hpa.le
  let filterRange : List ℕ → ℕ → List ℕ := fun τ N ↦ (List.range N).filter fun x ↦ memT (τ ++ [x])
  have hfilter_comp : a.ComputableIn (fun p : List ℕ × ℕ ↦ filterRange p.1 p.2) := by
    have hstep : a.ComputableIn (fun q : (List ℕ × ℕ) × (ℕ × List ℕ) ↦
        if memT (q.1.1 ++ [q.2.1]) then q.2.2 ++ [q.2.1] else q.2.2) := by
      have hguard : a.ComputableIn (fun q : (List ℕ × ℕ) × (ℕ × List ℕ) ↦
          memT (q.1.1 ++ [q.2.1])) :=
        hmem_comp.comp (ComputableIn.of_computable a
          (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))).to_comp)
      exact computableIn_ite hguard
        (ComputableIn.of_computable a
          (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))).to_comp)
        (ComputableIn.of_computable a (Computable.snd.comp Computable.snd))
    refine (ComputableIn.nat_rec
      (h := fun (q : List ℕ × ℕ) (p : ℕ × List ℕ) ↦
        if memT (q.1 ++ [p.1]) then p.2 ++ [p.1] else p.2)
      (ComputableIn.of_computable a Computable.snd)
      (ComputableIn.const a ([] : List ℕ)) hstep).of_eq fun ⟨τ, N⟩ ↦ ?_
    induction N with
    | zero => rfl
    | succ N ih =>
      simp only [filterRange, List.range_succ, List.filter_append, List.filter_cons,
        List.filter_nil, ih]
      cases memT (τ ++ [N]) <;> simp
  have hex_bound : ∀ τ : List ℕ,
      ∃ N : ℕ, decide ((filterRange τ N).length = Nat.card {x : ℕ | τ ++ [x] ∈ T}) = true :=
    fun τ ↦ let ⟨N, hN⟩ := exists_filterRange_length_eq T memT hmem_iff hfin τ
      ⟨N, decide_eq_true hN⟩
  have hbound_comp : a.ComputableIn (fun τ : List ℕ ↦ Nat.find (hex_bound τ)) := by
    have hpred : a.ComputableIn (fun p : List ℕ × ℕ ↦
        decide ((filterRange p.1 p.2).length = Nat.card {x : ℕ | p.1 ++ [x] ∈ T})) :=
      (ComputableIn.of_computable a Primrec.beq.to_comp).comp
        (((ComputableIn.of_computable a Primrec.list_length.to_comp).comp hfilter_comp).pair
          (hbr.comp (ComputableIn.of_computable a Computable.fst)))
    exact ComputableIn.find_bool hpred hex_bound
  let children : List ℕ → List ℕ := fun τ ↦ filterRange τ (Nat.find (hex_bound τ))
  have hchildren_comp : a.ComputableIn children :=
    hfilter_comp.comp ((ComputableIn.id a).pair hbound_comp)
  have hchildren_nodup : ∀ τ, (children τ).Nodup := fun τ ↦ List.nodup_range.filter _
  have hchildren_len : ∀ τ, (children τ).length = Nat.card {x : ℕ | τ ++ [x] ∈ T} := fun τ ↦
    of_decide_eq_true (Nat.find_spec (hex_bound τ))
  have hchildren_mem : ∀ τ x, x ∈ children τ ↔ τ ++ [x] ∈ T := by
    intro τ x
    refine ⟨fun hx ↦ (hmem_iff _).mp (List.mem_filter.mp hx).2, fun hmem_x ↦ ?_⟩
    by_contra hnot
    by_cases hτ : τ ∈ T
    · have hF : {y : ℕ | τ ++ [y] ∈ T}.Finite := hfin τ hτ
      let S : Finset ℕ := (children τ).toFinset
      let F : Finset ℕ := hF.toFinset
      have hSF : S ⊆ F := fun y hy ↦
        hF.mem_toFinset.mpr ((hmem_iff _).mp (List.mem_filter.mp (List.mem_toFinset.mp hy)).2)
      have hS_ssub : S ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hSF, fun heq ↦ by
        have hxS : x ∈ S := by rw [heq]; exact hF.mem_toFinset.mpr hmem_x
        exact hnot (List.mem_toFinset.mp hxS)⟩
      have hcard_lt : S.card < F.card := Finset.card_lt_card hS_ssub
      have hS_eq : S.card = (children τ).length := List.toFinset_card_of_nodup (hchildren_nodup τ)
      have hF_eq : F.card = Nat.card {y : ℕ | τ ++ [y] ∈ T} :=
        (natCard_eq_finset_card fun y ↦ hF.mem_toFinset.symm).symm
      exact absurd (hS_eq ▸ hF_eq ▸ hcard_lt) (not_lt_of_ge (hchildren_len τ).ge)
    · exact hτ (Descriptive.Tree.mem_of_append hmem_x)
  let Tbin : Set (List Bool) := {w : List Bool | fbAccepts memT children w = true}
  have hbin : Computability.IsBinaryTree Tbin := isBinaryTree_fbTree memT children
  have hinf_bin : Tbin.Infinite := by
    have hwit : ∀ τ : {τ : List ℕ // τ ∈ T},
        ∃ w : List Bool, w ∈ Tbin ∧ fbRun memT children w = some (τ.1, 0) := fun τ ↦
      exists_word_fbRun_eq T memT hmem_iff children hchildren_mem τ.1 τ.2
    choose wit hwit using hwit
    have hinj : Function.Injective wit := fun τ₁ τ₂ heq ↦ by
      have hrun := congrArg (fbRun memT children) heq
      rw [(hwit τ₁).2, (hwit τ₂).2] at hrun
      exact Subtype.ext (congrArg Prod.fst (Option.some.inj hrun))
    have : Infinite {τ : List ℕ // τ ∈ T} := hinf.to_subtype
    exact Set.infinite_of_injective_forall_mem hinj fun τ ↦ (hwit τ).1
  have hcomp_bin : ∃ mem : List Bool → Bool, a.ComputableIn mem ∧ ∀ w, mem w = true ↔ w ∈ Tbin :=
    ⟨fbAccepts memT children, computableIn_fbAccepts hmem_comp hchildren_comp, fun _ ↦ Iff.rfl⟩
  obtain ⟨X, hXT, hXb⟩ := hpa Tbin hbin hinf_bin hcomp_bin
  let pref : ℕ → List Bool := fun k ↦ List.ofFn fun i : Fin k ↦ X i
  have hpref_comp : b.ComputableIn pref := by
    have hstep : b.ComputableIn (fun p : ℕ × (ℕ × List Bool) ↦ p.2.2 ++ [X p.2.1]) :=
      (ComputableIn.of_computable b Primrec.list_concat.to_comp).comp
        ((ComputableIn.of_computable b (Computable.snd.comp Computable.snd)).pair
          (hXb.comp (ComputableIn.of_computable b (Computable.fst.comp Computable.snd))))
    refine (ComputableIn.nat_rec
      (h := fun (_ : ℕ) (p : ℕ × List Bool) ↦ p.2 ++ [X p.1])
      (ComputableIn.id b) (ComputableIn.const b ([] : List Bool)) hstep).of_eq fun k ↦ ?_
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show Nat.rec ([] : List Bool) (fun n acc ↦ acc ++ [X n]) (k + 1) =
          ((Nat.rec ([] : List Bool) (fun n acc ↦ acc ++ [X n]) k) ++ [X k]) from rfl, ih,
        show pref (k + 1) = pref k ++ [X k] from by
          simp only [pref, List.ofFn_succ', Fin.val_castSucc, Fin.val_last,
            List.concat_eq_append]]
  have hrun_b : b.ComputableIn (fun k ↦ (fbRun memT children (pref k)).getD ([], 0)) :=
    (ComputableIn.of_computable b
      (Primrec.option_getD.comp Primrec.id (Primrec.const ([], 0))).to_comp).comp
      (((computableIn_fbRun hmem_comp hchildren_comp).mono hab).comp hpref_comp)
  have hτ_b : b.ComputableIn (fun k ↦ ((fbRun memT children (pref k)).getD ([], 0)).1) :=
    (ComputableIn.of_computable b Computable.fst).comp hrun_b
  let lenτ : ℕ → ℕ := fun k ↦ ((fbRun memT children (pref k)).getD ([], 0)).1.length
  have hlenτ_b : b.ComputableIn lenτ :=
    (ComputableIn.of_computable b Primrec.list_length.to_comp).comp hτ_b
  have hex_k : ∀ n : ℕ, ∃ k : ℕ, decide (n < lenτ k) = true := fun n ↦
    let ⟨k, hk⟩ := fbRun_pref_exists_length_gt T memT hmem_iff children hXT n
    ⟨k, decide_eq_true hk⟩
  let kOf : ℕ → ℕ := fun n ↦ Nat.find (hex_k n)
  have hkOf_comp : b.ComputableIn kOf := computableIn_find_lt hlenτ_b hex_k
  let f : ℕ → ℕ := fun n ↦ ((fbRun memT children (pref (kOf n))).getD ([], 0)).1.getD n 0
  refine ⟨f, fun n ↦ ?_, (ComputableIn.of_computable b (Primrec.list_getD (0 : ℕ)).to_comp).comp
      ((hτ_b.comp hkOf_comp).pair (ComputableIn.id b))⟩
  rcases n with _ | n
  · obtain ⟨τ₀, hτ₀⟩ := hinf.nonempty
    exact Descriptive.Tree.mem_of_prefix τ₀.nil_prefix hτ₀
  · have hn_lt : n < ((fbRun memT children (pref (kOf n))).getD ([], 0)).1.length :=
      of_decide_eq_true (Nat.find_spec (hex_k n))
    have hk_pos : 0 < kOf n := by
      by_contra h0
      have hk0 : kOf n = 0 := Nat.le_zero.mp (not_lt.mp h0)
      rw [hk0] at hn_lt
      simp [pref, fbRun] at hn_lt
    let m := kOf n - 1
    have hm_succ : m + 1 = kOf n := Nat.sub_add_cancel hk_pos
    have hm_not : ¬ (n < ((fbRun memT children (pref m)).getD ([], 0)).1.length) := fun hm ↦
      Nat.find_min (hex_k n) (Nat.sub_lt hk_pos Nat.one_pos) (decide_eq_true hm)
    obtain ⟨τm, curm, τ, cur, hm, hm1, _, _, hfalse, htrue⟩ :=
      fbRun_pref_step T memT hmem_iff children hXT m
    rw [hm_succ] at hm1
    have hτ_eq : ((fbRun memT children (pref (kOf n))).getD ([], 0)).1 = τ := by
      rw [hm1]; rfl
    have hτ_len : τ.length = n + 1 := by
      rw [hτ_eq] at hn_lt
      have hm_le : τm.length ≤ n := by
        have hm' : ((fbRun memT children (pref m)).getD ([], 0)).1 = τm := by rw [hm]; rfl
        rw [hm'] at hm_not
        exact Nat.le_of_not_lt hm_not
      cases hXm : X m
      · obtain ⟨rfl, _⟩ := hfalse hXm; omega
      · obtain ⟨x, rfl, _⟩ := htrue hXm
        simp only [List.length_append, List.length_singleton] at hn_lt ⊢; omega
    have hlist_eq : List.ofFn (fun i : Fin (n + 1) ↦ f i) = τ := by
      apply List.ext_getElem
      · simp [hτ_len]
      · intro i hi₁ _
        have hi_le : i ≤ n := by simpa using hi₁
        have hki_le : kOf i ≤ kOf n := Nat.find_min' (hex_k i)
          (decide_eq_true (lt_of_le_of_lt hi_le hn_lt))
        have hpref_i := fbRun_pref_mono_prefix T memT hmem_iff children hXT hki_le
        have hi_lt_i : i < ((fbRun memT children (pref (kOf i))).getD ([], 0)).1.length :=
          of_decide_eq_true (Nat.find_spec (hex_k i))
        have hgetD_i : f i = ((fbRun memT children (pref (kOf i))).getD ([], 0)).1[i]'hi_lt_i := by
          dsimp only [f]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt_i]; rfl
        simp only [List.getElem_ofFn, hgetD_i, ← hτ_eq]
        exact List.IsPrefix.getElem hpref_i hi_lt_i
    rwa [hlist_eq]

/-- **Characterization of relativized PA degrees via finitely branching trees**: `b` is PA
relative to `a` if and only if `b` computes an infinite path through every `a`-computable
infinite finitely branching tree `T : Descriptive.tree ℕ` (with `a`-computable branching
cardinality). -/
theorem isPARelativeTo_iff_computes_path_finiteBranching {b a : Total} :
    b.IsPARelativeTo a ↔
      ∀ T : Descriptive.tree ℕ, (T : Set (List ℕ)).Infinite →
        (∀ τ ∈ T, {x : ℕ | τ ++ [x] ∈ T}.Finite) →
        (∃ mem : List ℕ → Bool, a.ComputableIn mem ∧ ∀ τ, mem τ = true ↔ τ ∈ T) →
        a.ComputableIn (fun τ : List ℕ ↦ Nat.card {x : ℕ | τ ++ [x] ∈ T}) →
        ∃ f : ℕ → ℕ, (∀ n : ℕ, List.ofFn (fun i : Fin n ↦ f i) ∈ T) ∧ b.ComputableIn f := by
  refine ⟨fun hpa T hinf hfin hmem hbr ↦
    hpa.exists_path_of_finiteBranching T hinf hfin hmem hbr,
    fun hfb Tbin hbin hinf ⟨memB, hcomp, hmemB⟩ ↦ ?_⟩
  classical
  let encodeWord : List Bool → List ℕ := fun w ↦ w.map fun c ↦ if c then 1 else 0
  let decodeWord : List ℕ → List Bool := fun τ ↦ τ.map (· == 1)
  have hdec_enc : ∀ w : List Bool, decodeWord (encodeWord w) = w := fun w ↦ by
    induction w with
    | nil => rfl
    | cons c w ih => cases c <;> simp [encodeWord, decodeWord, ih]
  have henc_inj : Function.Injective encodeWord := fun w₁ w₂ h ↦ by
    have := congrArg decodeWord h
    rwa [hdec_enc, hdec_enc] at this
  let T : Descriptive.tree ℕ :=
    ⟨{τ : List ℕ | (∀ x ∈ τ, x ≤ 1) ∧ decodeWord τ ∈ Tbin}, fun τ x ⟨hle, hdec⟩ ↦
      ⟨fun y hy ↦ hle y (List.mem_append_left _ hy),
        Computability.isBinaryTree_iff.mp hbin (List.prefix_append _ _)
          (by simpa [decodeWord] using hdec)⟩⟩
  have hT_inf : (T : Set (List ℕ)).Infinite := by
    have : Infinite {w : List Bool // w ∈ Tbin} := hinf.to_subtype
    refine Set.infinite_of_injective_forall_mem
      (f := fun w : {w : List Bool // w ∈ Tbin} ↦ encodeWord w.1) ?_ ?_
    · exact henc_inj.comp Subtype.val_injective
    · intro ⟨w, hw⟩
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [encodeWord, List.mem_map] at hx
        obtain ⟨c, _, rfl⟩ := hx
        cases c <;> simp
      · simpa [hdec_enc] using hw
  have hT_fin : ∀ τ ∈ T, {x : ℕ | τ ++ [x] ∈ T}.Finite := fun τ _ ↦
    (Finset.finite_toSet {0, 1}).subset fun x hx ↦ by
      have hxle := hx.1 x (by simp)
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      omega
  have hT_mem : ∃ mem : List ℕ → Bool, a.ComputableIn mem ∧ ∀ τ, mem τ = true ↔ τ ∈ T := by
    have hle_comp : Computable (fun τ : List ℕ ↦ τ.all (· ≤ 1)) := by
      have hget : Computable (fun q : List ℕ × (ℕ × Bool) ↦ q.1.getD q.2.1 0) :=
        (Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
      have hle : Computable (fun q : List ℕ × (ℕ × Bool) ↦ decide (q.1.getD q.2.1 0 ≤ 1)) :=
        Primrec.nat_le.decide.to_comp.comp hget (Computable.const 1)
      have hstep : Computable (fun q : List ℕ × (ℕ × Bool) ↦
          q.2.2 && decide (q.1.getD q.2.1 0 ≤ 1)) :=
        Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) hle
      refine (Computable.nat_rec Primrec.list_length.to_comp (Computable.const true)
        hstep.to₂).of_eq fun τ ↦ ?_
      have hfold : ∀ k ≤ τ.length,
          Nat.rec true (fun i b ↦ b && decide (τ.getD i 0 ≤ 1)) k =
            (τ.take k).all (· ≤ 1) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          have hk_lt : k < τ.length := hk
          have hget : τ.getD k 0 = τ[k] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]; rfl
          rw [show Nat.rec true (fun i b ↦ b && decide (τ.getD i 0 ≤ 1)) (k + 1) =
              ((Nat.rec true (fun i b ↦ b && decide (τ.getD i 0 ≤ 1)) k) &&
                decide (τ.getD k 0 ≤ 1)) from rfl,
            ih (Nat.le_of_succ_le hk), hget, List.take_succ_eq_append_getElem hk_lt,
            List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      dsimp only
      rw [hfold τ.length le_rfl, List.take_length]
    have hdec_comp : Computable decodeWord := by
      have hget : Computable (fun q : List ℕ × (ℕ × List Bool) ↦ q.1.getD q.2.1 0) :=
        (Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
      have hbit : Computable (fun q : List ℕ × (ℕ × List Bool) ↦ q.1.getD q.2.1 0 == 1) :=
        Primrec.beq.to_comp.comp hget (Computable.const 1)
      have hstep : Computable (fun q : List ℕ × (ℕ × List Bool) ↦
          q.2.2 ++ [q.1.getD q.2.1 0 == 1]) :=
        Primrec.list_concat.to_comp.comp (Computable.snd.comp Computable.snd) hbit
      refine (Computable.nat_rec Primrec.list_length.to_comp (Computable.const ([] : List Bool))
        hstep.to₂).of_eq fun τ ↦ ?_
      have hfold : ∀ k ≤ τ.length,
          Nat.rec ([] : List Bool) (fun i acc ↦ acc ++ [τ.getD i 0 == 1]) k =
            decodeWord (τ.take k) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          have hk_lt : k < τ.length := hk
          have hget : τ.getD k 0 = τ[k] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]; rfl
          rw [show Nat.rec ([] : List Bool) (fun i acc ↦ acc ++ [τ.getD i 0 == 1]) (k + 1) =
              ((Nat.rec ([] : List Bool) (fun i acc ↦ acc ++ [τ.getD i 0 == 1]) k) ++
                [τ.getD k 0 == 1]) from rfl,
            ih (Nat.le_of_succ_le hk), hget, List.take_succ_eq_append_getElem hk_lt]
          simp only [decodeWord, List.map_append, List.map_cons, List.map_nil]
      dsimp only
      rw [hfold τ.length le_rfl, List.take_length]
    refine ⟨fun τ ↦ τ.all (· ≤ 1) && memB (decodeWord τ),
      (ComputableIn.of_computable a Primrec.and.to_comp).comp
        ((ComputableIn.of_computable a hle_comp).pair
          (hcomp.comp (ComputableIn.of_computable a hdec_comp))), fun τ ↦ ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hmemB]
    rfl
  have hT_br : a.ComputableIn (fun τ : List ℕ ↦ Nat.card {x : ℕ | τ ++ [x] ∈ T}) := by
    obtain ⟨memT, hmemT_comp, hmemT_iff⟩ := hT_mem
    have h0 : a.ComputableIn (fun τ : List ℕ ↦ if memT (τ ++ [0]) then 1 else 0) :=
      computableIn_ite
        (hmemT_comp.comp (ComputableIn.of_computable a
          (Primrec.list_concat.comp Primrec.id (Primrec.const 0)).to_comp))
        (ComputableIn.const a 1) (ComputableIn.const a 0)
    have h1 : a.ComputableIn (fun τ : List ℕ ↦ if memT (τ ++ [1]) then 1 else 0) :=
      computableIn_ite
        (hmemT_comp.comp (ComputableIn.of_computable a
          (Primrec.list_concat.comp Primrec.id (Primrec.const 1)).to_comp))
        (ComputableIn.const a 1) (ComputableIn.const a 0)
    refine ((ComputableIn.of_computable a Primrec.nat_add.to_comp).comp (h0.pair h1)).of_eq
      fun τ ↦ ?_
    let S : Set ℕ := {x : ℕ | τ ++ [x] ∈ T}
    let F : Finset ℕ := ({0, 1} : Finset ℕ).filter fun x ↦ τ ++ [x] ∈ T
    have hcard_S : Nat.card S = F.card := natCard_eq_finset_card fun x ↦ by
      simp only [S, F, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hx ↦ ⟨by have hxle := hx.1 x (by simp); omega, hx⟩, And.right⟩
    rw [hcard_S]
    by_cases hmem0 : τ ++ [0] ∈ T <;> by_cases hmem1 : τ ++ [1] ∈ T <;>
      simp [F, Finset.filter_insert, Finset.filter_singleton, hmem0, hmem1, hmemT_iff]
  obtain ⟨f, hfT, hf_comp⟩ := hfb T hT_inf hT_fin hT_mem hT_br
  let X : ℕ → Bool := fun n ↦ f n == 1
  have hX_comp : b.ComputableIn X :=
    (ComputableIn.of_computable b
      (Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp).comp hf_comp
  refine ⟨X, Computability.mem_infinitePaths_iff.mpr fun n ↦ ?_, hX_comp⟩
  have hfn := hfT n
  have hdec_fn : decodeWord (List.ofFn fun i : Fin n ↦ f i) =
      List.ofFn fun i : Fin n ↦ X i := by
    simp [decodeWord, X, List.map_ofFn]; rfl
  exact hdec_fn ▸ hfn.2

end FinitelyBranchingTrees

end PARelative

end Total

section ScottIdeal

open Total

/-- An order ideal `I : Order.Ideal TuringDegree.Total` is a **Scott ideal** if for every `a ∈ I`,
there exists `b ∈ I` that is PA relative to `a`. -/
@[expose] def IsScottIdeal (I : Order.Ideal Total) : Prop :=
  ∀ a ∈ I, ∃ b ∈ I, b.IsPARelativeTo a

/-- Definitional unfolding of `TuringDegree.IsScottIdeal`. -/
theorem isScottIdeal_def (I : Order.Ideal Total) :
    IsScottIdeal I = ∀ a ∈ I, ∃ b ∈ I, b.IsPARelativeTo a := rfl

/-- Characterization of `TuringDegree.IsScottIdeal`. -/
@[simp, grind =] theorem isScottIdeal_iff {I : Order.Ideal Total} :
    IsScottIdeal I ↔ ∀ a ∈ I, ∃ b ∈ I, b.IsPARelativeTo a := Iff.rfl

/-- The top ideal `⊤` of all total Turing degrees is a Scott ideal. -/
theorem isScottIdeal_top : IsScottIdeal ⊤ := fun a _ ↦
  ⟨a.jump, trivial, Total.isPARelativeTo_jump a⟩

/-- For every oracle set `Z : Set ℕ`, the arithmetical ideal `Total.arithmeticalIdeal Z` is a
Scott ideal. -/
theorem isScottIdeal_arithmeticalIdeal (Z : Set ℕ) : IsScottIdeal (arithmeticalIdeal Z) :=
  fun a ha ↦ ⟨a.jump, jump_mem_arithmeticalIdeal ha, Total.isPARelativeTo_jump a⟩

/-- Non-vacuity and properness witness: there exists a proper countable Scott ideal
(`arithmeticalIdeal ∅ ≠ ⊤`). -/
theorem exists_isScottIdeal :
    ∃ I : Order.Ideal Total, I ≠ ⊤ ∧ IsScottIdeal I ∧ (I : Set Total).Countable := by
  refine ⟨arithmeticalIdeal ∅, fun heq ↦ ?_, isScottIdeal_arithmeticalIdeal ∅, ?_⟩
  · have hmem : omegaJumpZero ∈ (⊤ : Order.Ideal Total) := trivial
    rw [← heq, mem_arithmeticalIdeal_iff] at hmem
    exact not_isArithmetical_omegaJumpZero hmem
  · exact (Total.countable_Iic omegaJumpZero).mono fun a ha ↦
      (iterate_jump_bot_le_omegaJumpZero (isArithmetical_iff_exists_le_iterate_jump_bot.mp
        (mem_arithmeticalIdeal_iff.mp ha)).choose).trans'
        (isArithmetical_iff_exists_le_iterate_jump_bot.mp
          (mem_arithmeticalIdeal_iff.mp ha)).choose_spec

/-- No principal ideal `Order.Ideal.principal a` is a Scott ideal. -/
theorem not_isScottIdeal_principal (a : Total) :
    ¬ IsScottIdeal (Order.Ideal.principal a) := fun h ↦ by
  obtain ⟨b, hb, hpa⟩ := h a (Order.Ideal.mem_principal.mpr le_rfl)
  exact Total.not_isPARelativeTo_self a
    (le_antisymm (Order.Ideal.mem_principal.mp hb) hpa.le ▸ hpa)

/-- The minimal computable ideal `⊥ = {⊥}` is not a Scott ideal. -/
theorem not_isScottIdeal_bot : ¬ IsScottIdeal ⊥ := not_isScottIdeal_principal ⊥

/-- A Scott ideal `I` contains a degree `b` computing an infinite path through every `a`-computable
infinite binary tree (`a ∈ I`). -/
theorem IsScottIdeal.exists_infinitePath {I : Order.Ideal Total} (hI : IsScottIdeal I)
    {a : Total} (ha : a ∈ I) (T : Set (List Bool)) (hbin : Computability.IsBinaryTree T)
    (hinf : T.Infinite)
    (hmem : ∃ mem : List Bool → Bool, a.ComputableIn mem ∧ ∀ w, mem w = true ↔ w ∈ T) :
    ∃ b ∈ I, ∃ X ∈ Computability.infinitePaths T, b.ComputableIn X :=
  let ⟨b, hb, hpa⟩ := hI a ha
  let ⟨X, hXT, hXb⟩ := hpa T hbin hinf hmem
  ⟨b, hb, X, hXT, hXb⟩

/-- A Scott ideal `I` contains a degree `b` computing an infinite path through every `a`-computable
infinite finitely branching descriptive tree `T : Descriptive.tree ℕ` (`a ∈ I`). -/
theorem IsScottIdeal.exists_path_of_finiteBranching {I : Order.Ideal Total} (hI : IsScottIdeal I)
    {a : Total} (ha : a ∈ I) (T : Descriptive.tree ℕ) (hinf : (T : Set (List ℕ)).Infinite)
    (hfin : ∀ τ ∈ T, {x : ℕ | τ ++ [x] ∈ T}.Finite)
    (hmem : ∃ mem : List ℕ → Bool, a.ComputableIn mem ∧ ∀ τ, mem τ = true ↔ τ ∈ T)
    (hbr : a.ComputableIn (fun τ : List ℕ ↦ Nat.card {x : ℕ | τ ++ [x] ∈ T})) :
    ∃ b ∈ I, ∃ f : ℕ → ℕ, (∀ n : ℕ, List.ofFn (fun i : Fin n ↦ f i) ∈ T) ∧ b.ComputableIn f :=
  let ⟨b, hb, hpa⟩ := hI a ha
  let ⟨f, hfT, hfb⟩ := hpa.exists_path_of_finiteBranching T hinf hfin hmem hbr
  ⟨b, hb, f, hfT, hfb⟩

end ScottIdeal

end TuringDegree
