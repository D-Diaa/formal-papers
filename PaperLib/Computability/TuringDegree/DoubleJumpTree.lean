module

public import PaperLib.Computability.TuringDegree.SplittingTree

import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Recursion

/-!
# Double-Jump Oracle Decision and Sigma-2 Splitting-Tree Forcing

Develops relativized single- and double-jump decision and bounded search combinators (`X'`, `X''`),
the primitive recursive bounded `Σ₂` double-jump test `jump2Test`, the `Σ₂` avoidance subtree
`SplittingTree.killSigma2Subtree`, its uniform primitive recursive oracle-code transformer
`SplittingTree.killSigma2Code`, and structural splitting helpers (`exists_split_diff_index`,
`HasESplit`) under standard Lean axioms.

## Main declarations

- `TuringDegree.computableIn_find_of_forall_exists`,
  `TuringDegree.computableIn_jump_decide_exists`,
  `TuringDegree.computableIn_jump_decide_forall`,
  `TuringDegree.computableIn_jump_jump_decide_exists_forall`,
  `TuringDegree.findOrElse`, `TuringDegree.computableIn_jump_findOrElse`,
  `TuringDegree.computableIn_list_map`, `TuringDegree.computableIn_list_flatMap`.
- `TuringDegree.jump2Test`, `TuringDegree.primrec_jump2Test`,
  `TuringDegree.jump2Test_of_isPrefix`, `TuringDegree.mem_jump_jump_iff_exists_forall_jump2Test`.
- `TuringDegree.SplittingTree.encodeOracleCode`,
  `TuringDegree.SplittingTree.isComputedByCode_encodeOracleCode`,
  `TuringDegree.SplittingTree.killSigma2Subtree`,
  `TuringDegree.SplittingTree.not_mem_jump_jump_of_killSigma2Subtree`,
  `TuringDegree.SplittingTree.killSigma2Code`,
  `TuringDegree.SplittingTree.isComputedByCode_killSigma2Code`,
  `TuringDegree.SplittingTree.mem_jump_jump_of_forall_prefix_jump2Test`,
  `TuringDegree.SplittingTree.exists_split_diff_index`,
  `TuringDegree.SplittingTree.HasESplit`,
  `TuringDegree.SplittingTree.forall_hasESplit_iff_dense`.

## Formalization notes

None.
-/

public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single

namespace TuringDegree

/-! ### Oracle decision and bounded search combinators -/

section DecisionCombinators

private theorem recursiveIn_of_isEmpty {α σ : Type*} [Primcodable α] [Primcodable σ]
    (hEmpty : ¬ Nonempty α) (O : Set (ℕ →. ℕ)) (f : α →. σ) : RecursiveIn O f :=
  RecursiveIn.none.of_eq fun a ↦ False.elim (hEmpty ⟨a⟩)

/-- Searching for the least witness `w` with `P a w = true` is computable in `O` whenever
existence holds for every `a : α`. -/
theorem computableIn_find_of_forall_exists {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)}
    {P : α → ℕ → Bool} (hP : ComputableIn₂ O P) (hEx : ∀ a : α, ∃ w : ℕ, P a w = true) :
    ComputableIn O (fun a : α ↦ Nat.find (hEx a)) := by
  classical
  by_cases hα : Nonempty α
  · have : Inhabited α := ⟨Classical.arbitrary α⟩
    let decA (n : ℕ) : α := (decode (α := α) n).getD default
    have hdec : Primrec decA := Primrec.option_getD.comp Primrec.decode (Primrec.const default)
    have hmat : ComputableIn₂ O (fun (n w : ℕ) ↦ cond (P (decA n) w) 0 1) :=
      (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
        (hP.comp (ComputableIn.pair (hdec.computableIn.comp ComputableIn.fst) ComputableIn.snd))
    have hrfind : Nat.RecursiveIn O
        (fun n : ℕ ↦ Nat.rfind fun w ↦ Part.some (P (decA n) w)) :=
      (ComputableIn₂.iff_nat.mp hmat).rfind.of_eq fun n ↦ by
        congr 1; funext w
        simp only [Nat.unpair_pair, Part.map_eq_map, Part.map_some]
        cases P (decA n) w <;> rfl
    have hnat : ComputableIn O (fun n : ℕ ↦ Nat.find (hEx (decA n))) :=
      RecursiveIn.iff_nat.mpr <| hrfind.of_eq fun n ↦ Part.eq_some_iff.mpr <| Nat.mem_rfind.mpr
        ⟨Part.mem_some_iff.mpr (Nat.find_spec (hEx (decA n))).symm, fun {_} hlt ↦
          Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hEx (decA n)) hlt)).symm⟩
    have ha (a : α) : decA (encode a) = a := by simp [decA, Encodable.encodek]
    exact (hnat.comp Primrec.encode.computableIn).of_eq fun a ↦ by
      dsimp only [Function.comp_apply]; simp only [ha]
  · exact recursiveIn_of_isEmpty hα O _

private theorem exists_recursiveIn_rfind_of_nonempty {α : Type*} [Primcodable α] [Inhabited α]
    {Z : Set ℕ} {P : α → ℕ → Bool} (hP : ComputableIn₂ {Z.oracle} P) :
    Nat.RecursiveIn {Z.oracle}
      (fun n : ℕ ↦ Nat.rfind fun w ↦ Part.some (P ((decode (α := α) n).getD default) w)) := by
  let decA (n : ℕ) : α := (decode (α := α) n).getD default
  have hdec : Primrec decA := Primrec.option_getD.comp Primrec.decode (Primrec.const default)
  have hmat : ComputableIn₂ {Z.oracle} (fun (n w : ℕ) ↦ cond (P (decA n) w) 0 1) :=
    (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
      (hP.comp (ComputableIn.pair (hdec.computableIn.comp ComputableIn.fst) ComputableIn.snd))
  exact (ComputableIn₂.iff_nat.mp hmat).rfind.of_eq fun n ↦ by
    congr 1; funext w
    simp only [Nat.unpair_pair, Part.map_eq_map, Part.map_some]
    cases P (decA n) w <;> rfl

/-- Deciding a `Σ₁(Z)` existential predicate `∃ w, P a w = true` is computable in `Z.jump.oracle`.
-/
theorem computableIn_jump_decide_exists {α : Type*} [Primcodable α] {Z : Set ℕ}
    {P : α → ℕ → Bool} (hP : ComputableIn₂ {Z.oracle} P) :
    ComputableIn {Z.jump.oracle}
      (fun a : α ↦ @decide (∃ w : ℕ, P a w = true) (Classical.propDecidable _)) := by
  classical
  by_cases hα : Nonempty α
  · have : Inhabited α := ⟨Classical.arbitrary α⟩
    let decA (n : ℕ) : α := (decode (α := α) n).getD default
    have hrf := exists_recursiveIn_rfind_of_nonempty (Z := Z) hP
    have hred := Set.turingReducible_jump_of_recursiveIn Z hrf
    have hind : ComputableIn {Z.jump.oracle}
        ({n : ℕ | (Nat.rfind fun w ↦ Part.some (P (decA n) w)).Dom}.indicator (1 : ℕ → ℕ)) :=
      (Set.turingReducible_iff_computableIn_indicator _ _).mp hred
    refine ((Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp
      (hind.comp Primrec.encode.computableIn)).of_eq fun a ↦ congrArg Part.some ?_
    have ha : decA (encode a) = a := by simp [decA, Encodable.encodek]
    have hdom : (Nat.rfind fun w ↦ Part.some (P a w)).Dom ↔ ∃ w : ℕ, P a w = true := by
      rw [Part.dom_iff_mem]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun hex ↦ ⟨Nat.find hex, Nat.mem_rfind.mpr
        ⟨Part.mem_some_iff.mpr (Nat.find_spec hex).symm, fun {_} hlt ↦
          Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hlt)).symm⟩⟩⟩
      exact (Part.mem_some_iff.mp (Nat.mem_rfind.mp hw).1).symm
    dsimp only [Function.comp_apply]
    by_cases hex : ∃ w : ℕ, P a w = true
    · have hmem : encode a ∈ {n : ℕ | (Nat.rfind fun w ↦ Part.some (P (decA n) w)).Dom} := by
        simpa [decA, ha, hdom] using hex
      simp [Set.indicator_of_mem hmem, hex]
    · have hnot : encode a ∉ {n : ℕ | (Nat.rfind fun w ↦ Part.some (P (decA n) w)).Dom} := by
        simpa [decA, ha, hdom] using hex
      simp [Set.indicator_of_notMem hnot, hex]
  · exact recursiveIn_of_isEmpty hα {Z.jump.oracle} _

/-- Deciding a `Π₁(Z)` universal predicate `∀ w, P a w = true` is computable in `Z.jump.oracle`.
-/
theorem computableIn_jump_decide_forall {α : Type*} [Primcodable α] {Z : Set ℕ}
    {P : α → ℕ → Bool} (hP : ComputableIn₂ {Z.oracle} P) :
    ComputableIn {Z.jump.oracle}
      (fun a : α ↦ @decide (∀ w : ℕ, P a w = true) (Classical.propDecidable _)) := by
  classical
  have hnot : ComputableIn₂ {Z.oracle} (fun a w ↦ !P a w) := Primrec.not.computableIn.comp hP
  have hEx := computableIn_jump_decide_exists (Z := Z) hnot
  refine (Primrec.not.computableIn.comp hEx).of_eq fun a ↦ congrArg Part.some ?_
  dsimp only [Function.comp_apply]
  rw [← decide_not]; exact decide_eq_decide.mpr (by simp)

/-- Deciding a `Σ₂(X)` predicate `∃ u, ∀ v, P a u v = true` is computable in `X.jump.jump.oracle`.
-/
theorem computableIn_jump_jump_decide_exists_forall {α : Type*} [Primcodable α] {X : Set ℕ}
    {P : α → ℕ → ℕ → Bool}
    (hP : ComputableIn {X.oracle} (fun p : α × ℕ × ℕ ↦ P p.1 p.2.1 p.2.2)) :
    ComputableIn {X.jump.jump.oracle}
      (fun a : α ↦ @decide (∃ u : ℕ, ∀ v : ℕ, P a u v = true) (Classical.propDecidable _)) := by
  classical
  have hQ : ComputableIn₂ {X.oracle} (fun (q : α × ℕ) (v : ℕ) ↦ P q.1 q.2 v) :=
    hP.comp (ComputableIn.pair (ComputableIn.fst.comp ComputableIn.fst)
      (ComputableIn.pair (ComputableIn.snd.comp ComputableIn.fst) ComputableIn.snd))
  have hF : ComputableIn₂ {X.jump.oracle} (fun a u ↦ decide (∀ v : ℕ, P a u v = true)) :=
    computableIn_jump_decide_forall hQ
  refine (computableIn_jump_decide_exists (Z := X.jump) hF).of_eq fun a ↦
    congrArg Part.some ?_
  dsimp only; exact decide_eq_decide.mpr (by simp)

/-- Deciding a negated `Σ₂(X)` predicate `∃ u, ∀ v, P a u v = false` is computable in
`X.jump.jump.oracle`. -/
theorem computableIn_jump_jump_decide_exists_forall_false {α : Type*} [Primcodable α]
    {X : Set ℕ} {P : α → ℕ → ℕ → Bool}
    (hP : ComputableIn {X.oracle} (fun p : α × ℕ × ℕ ↦ P p.1 p.2.1 p.2.2)) :
    ComputableIn {X.jump.jump.oracle}
      (fun a : α ↦ @decide (∃ u : ℕ, ∀ v : ℕ, P a u v = false) (Classical.propDecidable _)) := by
  classical
  refine (computableIn_jump_jump_decide_exists_forall (X := X)
    (P := fun a u v ↦ !P a u v) (Primrec.not.computableIn.comp hP)).of_eq fun a ↦
    congrArg Part.some ?_
  dsimp only; exact decide_eq_decide.mpr (by simp)

/-- Guarded witness search: returns `f a (Nat.find h)` if `∃ w, P a w = true`, else `g a`. -/
noncomputable def findOrElse {α β : Type*} (P : α → ℕ → Bool) (f : α → ℕ → β) (g : α → β)
    (a : α) : β := by
  classical
  exact if h : ∃ w : ℕ, P a w = true then f a (Nat.find h) else g a

/-- Definitional unfolding of `TuringDegree.findOrElse`. -/
theorem findOrElse_def {α β : Type*} (P : α → ℕ → Bool) (f : α → ℕ → β) (g : α → β)
    (a : α) :
    findOrElse P f g a = by
      classical
      exact if h : ∃ w : ℕ, P a w = true then f a (Nat.find h) else g a := by rfl

/-- Reduction of `findOrElse` on the existential branch. -/
theorem findOrElse_of_exists {α β : Type*} {P : α → ℕ → Bool} {f : α → ℕ → β} {g : α → β}
    {a : α} (h : ∃ w : ℕ, P a w = true) : findOrElse P f g a = f a (Nat.find h) := by
  classical
  exact dite_eq_iff.mpr (Or.inl ⟨h, rfl⟩)

/-- Reduction of `findOrElse` on the non-existential fallback branch. -/
theorem findOrElse_of_not_exists {α β : Type*} {P : α → ℕ → Bool} {f : α → ℕ → β} {g : α → β}
    {a : α} (h : ¬ ∃ w : ℕ, P a w = true) : findOrElse P f g a = g a := by
  classical
  exact dite_eq_iff.mpr (Or.inr ⟨h, rfl⟩)

/-- Guarded `Nat.find` computation relative to `Z.jump.oracle` when `P` is computable in
`Z.oracle` and both branches `f`, `g` are computable in `Z.jump.oracle`. -/
theorem computableIn_jump_findOrElse {α β : Type*} [Primcodable α] [Primcodable β]
    {Z : Set ℕ} {P : α → ℕ → Bool} {f : α → ℕ → β} {g : α → β}
    (hP : ComputableIn₂ {Z.oracle} P) (hf : ComputableIn₂ {Z.jump.oracle} f)
    (hg : ComputableIn {Z.jump.oracle} g) :
    ComputableIn {Z.jump.oracle} (findOrElse P f g) := by
  classical
  by_cases hα : Nonempty α
  · have : Inhabited α := ⟨Classical.arbitrary α⟩
    let decA (n : ℕ) : α := (decode (α := α) n).getD default
    have hdec : Primrec decA := Primrec.option_getD.comp Primrec.decode (Primrec.const default)
    have hguard : ComputableIn {Z.jump.oracle}
        (fun n : ℕ ↦ decide (∃ w : ℕ, P (decA n) w = true)) :=
      (computableIn_jump_decide_exists hP).comp hdec.computableIn
    have hsearch : Nat.RecursiveIn {Z.jump.oracle}
        (fun n : ℕ ↦ Nat.rfind fun w ↦ Part.some (P (decA n) w)) :=
      (exists_recursiveIn_rfind_of_nonempty (Z := Z) hP).subst fun _ hg ↦
        Set.mem_singleton_iff.mp hg ▸ (RecursiveIn.iff_nat.mp Z.turingReducible_jump)
    have hf_dec : ComputableIn {Z.jump.oracle} (fun q : ℕ × ℕ ↦ f (decA q.1) q.2) :=
      hf.comp (ComputableIn.pair (hdec.computableIn.comp ComputableIn.fst) ComputableIn.snd)
    have hf_nat : Nat.RecursiveIn {Z.jump.oracle}
        (fun k : ℕ ↦ Part.some (encode (f (decA k.unpair.1) k.unpair.2))) :=
      Nat.RecursiveIn.of_eq hf_dec fun k ↦ by simp
    have htrue : Nat.RecursiveIn {Z.jump.oracle}
        (fun n : ℕ ↦ (Nat.rfind fun w ↦ Part.some (P (decA n) w)).map
          fun w ↦ encode (f (decA n) w)) :=
      (hf_nat.comp (Nat.Primrec.id.recursiveIn.pair hsearch)).of_eq fun n ↦ by
        ext x; simp [Seq.seq, eq_comm]
    have hfalse : Nat.RecursiveIn {Z.jump.oracle} (fun n : ℕ ↦ Part.some (encode (g (decA n)))) :=
      RecursiveIn.iff_nat.mp (hg.comp hdec.computableIn)
    have hnat : ComputableIn {Z.jump.oracle} (fun n : ℕ ↦ findOrElse P f g (decA n)) := by
      refine (Nat.RecursiveIn.cond hguard htrue hfalse).of_eq fun n ↦ ?_
      by_cases hex : ∃ w : ℕ, P (decA n) w = true
      · have hmem : Nat.find hex ∈ Nat.rfind fun w ↦ Part.some (P (decA n) w) :=
          Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec hex).symm, fun {_} hlt ↦
            Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hlt)).symm⟩
        simp [hex, Part.eq_some_iff.mpr hmem, findOrElse_of_exists hex]
      · simp [hex, findOrElse_of_not_exists hex]
    have ha (a : α) : decA (encode a) = a := by simp [decA, Encodable.encodek]
    exact (hnat.comp Primrec.encode.computableIn).of_eq fun a ↦ by
      dsimp only [Function.comp_apply]; simp only [ha]
  · exact recursiveIn_of_isEmpty hα {Z.jump.oracle} _

end DecisionCombinators

/-- Mapping an `O`-computable binary function over an `O`-computable list is `O`-computable. -/
theorem computableIn_list_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Inhabited β] {O : Set (ℕ →. ℕ)} {l : α → List β} {f : α → β → γ}
    (hl : ComputableIn O l) (hf : ComputableIn₂ O f) :
    ComputableIn O (fun a ↦ (l a).map (f a)) := by
  have hentry : ComputableIn₂ O (fun a i ↦ f a ((l a).getD i default)) :=
    hf.comp (ComputableIn.pair ComputableIn.fst
      ((Primrec.list_getD default).computableIn.comp
        (ComputableIn.pair (hl.comp ComputableIn.fst) ComputableIn.snd)))
  refine (hentry.list_range_map.comp
    (ComputableIn.pair ComputableIn.id (Primrec.list_length.computableIn.comp hl))).of_eq
    fun a ↦ congrArg Part.some ?_
  dsimp only [Function.comp_apply]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, hi]

/-- Flat-mapping an `O`-computable list-valued function over an `O`-computable list is
`O`-computable. -/
theorem computableIn_list_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Inhabited β] {O : Set (ℕ →. ℕ)} {l : α → List β} {f : α → β → List γ}
    (hl : ComputableIn O l) (hf : ComputableIn₂ O f) :
    ComputableIn O (fun a ↦ (l a).flatMap (f a)) :=
  (Primrec.list_flatten.computableIn.comp (computableIn_list_map hl hf)).of_eq fun a ↦ by
    dsimp only [Function.comp_apply]; rw [List.flatMap_def]

/-! ### Bounded `Σ₂` double-jump test `jump2Test` -/

private theorem primrec_bool_toNat : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl

private theorem primrec_evaln_boolList : Primrec (fun p : List Bool × ℕ × Code × ℕ ↦
    Code.evaln (fun z ↦ (p.1.map Bool.toNat)[z]?) p.2.1 p.2.2.1 p.2.2.2) :=
  Code.primrec_evaln_list.comp <| Primrec.pair
    (Primrec.list_map Primrec.fst (primrec_bool_toNat.comp Primrec.snd).to₂) Primrec.snd

private theorem primrec_list_all_id : Primrec (fun l : List Bool ↦ l.all id) := by
  have hstep : Primrec₂ fun (_ : List Bool) (bs : Bool × Bool) ↦ bs.1 && bs.2 :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr Primrec.id (Primrec.const true) hstep).of_eq fun l ↦ ?_
  dsimp only [id_eq]; induction l with | nil => rfl | cons b l ih => simp [List.all_cons, ← ih]

private theorem primrec_decide_isPrefix :
    Primrec (fun q : List Bool × List Bool ↦ decide (q.1 <+: q.2)) :=
  ((Primrec.eq (α := List Bool)).decide.comp Primrec.fst
    (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)).of_eq
    fun ⟨_, _⟩ ↦ by simp [List.prefix_iff_eq_take]

private theorem evaln_boolList_eq_of_isPrefix {u v : List Bool} {s e m : ℕ} {d : Code.Halt}
    (hpre : u <+: v) (hlen : s ≤ u.length)
    (hd : Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) s (ofNat Code e) m = some d) :
    Code.evaln (fun z ↦ (v.map Bool.toNat)[z]?) s (ofNat Code e) m = some d := by
  refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
  have hz_lt : z < u.length := lt_of_lt_of_le hz ((Code.evaln_use_le hd).trans hlen)
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hz_lt,
    List.getElem?_eq_getElem (hz_lt.trans_le hpre.length_le), hpre.getElem hz_lt]

/-- Bounded `Σ₂` double-jump approximation test: unpacks `(k, bs, Smax)` from `m`, verifies
that `bs` has length `k` and witnesses halting of `ofNat Code e` on `e` in `k` steps, and checks
compatibility of finite prefix `u` with every active (`Smax`-bounded) or passive coordinate
`i < k` of `bs`. -/
def jump2Test (e m : ℕ) (u : List Bool) : Bool :=
  let dec := (decode (α := ℕ × List Bool × ℕ) m).getD (0, [], 0)
  let k := dec.1
  let bs := dec.2.1
  let Smax := dec.2.2
  (bs.length == k) &&
    (Code.evaln (fun z ↦ (bs.map Bool.toNat)[z]?) k (ofNat Code e) e).isSome &&
    ((List.range k).map fun i ↦
      if bs.getD i false then
        decide (u.length ≤ Smax) ||
          (Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) Smax (ofNat Code i) i).isSome
      else
        (Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) u.length (ofNat Code i) i).isNone).all id

/-- Definitional unfolding of `TuringDegree.jump2Test`. -/
theorem jump2Test_def (e m : ℕ) (u : List Bool) :
    jump2Test e m u =
      (let dec := (decode (α := ℕ × List Bool × ℕ) m).getD (0, [], 0)
      let k := dec.1
      let bs := dec.2.1
      let Smax := dec.2.2
      (bs.length == k) &&
        (Code.evaln (fun z ↦ (bs.map Bool.toNat)[z]?) k (ofNat Code e) e).isSome &&
        ((List.range k).map fun i ↦
          if bs.getD i false then
            decide (u.length ≤ Smax) ||
              (Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) Smax (ofNat Code i) i).isSome
          else
            (Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) u.length
              (ofNat Code i) i).isNone).all id) := by rfl

@[simp, grind =] theorem jump2Test_eq_true_iff {e m : ℕ} {u : List Bool} :
    jump2Test e m u = true ↔
      let dec := (decode (α := ℕ × List Bool × ℕ) m).getD (0, [], 0)
      let k := dec.1
      let bs := dec.2.1
      let Smax := dec.2.2
      bs.length = k ∧
        (Code.evaln (fun z ↦ (bs.map Bool.toNat)[z]?) k (ofNat Code e) e).isSome = true ∧
        ∀ i < k,
          (bs.getD i false = true →
            u.length ≤ Smax ∨
              (Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) Smax (ofNat Code i) i).isSome = true) ∧
          (bs.getD i false = false →
            (Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) u.length
              (ofNat Code i) i).isNone = true) := by
  rw [jump2Test_def]
  dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_map, List.all_eq_true, List.mem_range,
    Function.comp_apply, id_eq]
  rw [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
  cases ((decode (α := ℕ × List Bool × ℕ) m).getD (0, [], 0)).2.1.getD i false <;>
    simp [Bool.or_eq_true]

/-- The uncurried bounded double-jump test `(e, m, u) ↦ jump2Test e m u` is primitive
recursive. -/
theorem primrec_jump2Test :
    Primrec (fun p : ℕ × ℕ × List Bool ↦ jump2Test p.1 p.2.1 p.2.2) := by
  let P := ℕ × ℕ × List Bool
  have hdec : Primrec (fun p : P ↦ (decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)) :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const (0, [], 0))
  have hk : Primrec (fun p : P ↦ ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).1) :=
    Primrec.fst.comp hdec
  have hbs : Primrec (fun p : P ↦ ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hdec)
  have hS : Primrec (fun p : P ↦ ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.2) :=
    Primrec.snd.comp (Primrec.snd.comp hdec)
  have hu : Primrec (fun p : P ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have he : Primrec (fun p : P ↦ p.1) := Primrec.fst
  have hlen : Primrec (fun p : P ↦
      ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.1.length ==
        ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).1) :=
    Primrec.beq.comp (Primrec.list_length.comp hbs) hk
  have hdiag : Primrec (fun p : P ↦ (Code.evaln (fun z ↦
      (((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.1.map Bool.toNat)[z]?)
      ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).1
      (ofNat Code p.1) p.1).isSome) :=
    Primrec.option_isSome.comp <| primrec_evaln_boolList.comp <|
      Primrec.pair hbs (Primrec.pair hk (Primrec.pair ((Primrec.ofNat Code).comp he) he))
  have hentry : Primrec₂ (fun (p : P) (i : ℕ) ↦
      if ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.1.getD i false then
        decide (p.2.2.length ≤ ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.2) ||
          (Code.evaln (fun z ↦ (p.2.2.map Bool.toNat)[z]?)
            ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.2
            (ofNat Code i) i).isSome
      else
        (Code.evaln (fun z ↦ (p.2.2.map Bool.toNat)[z]?) p.2.2.length
          (ofNat Code i) i).isNone) := by
    have hpi : Primrec (fun q : P × ℕ ↦ q.2) := Primrec.snd
    have hp1 : Primrec (fun q : P × ℕ ↦ q.1) := Primrec.fst
    have hbit : Primrec (fun q : P × ℕ ↦
        (((decode (α := ℕ × List Bool × ℕ) q.1.2.1).getD (0, [], 0)).2.1).getD q.2 false) :=
      (Primrec.list_getD false).comp (hbs.comp hp1) hpi
    have ht1 : Primrec (fun q : P × ℕ ↦ decide (q.1.2.2.length ≤
        ((decode (α := ℕ × List Bool × ℕ) q.1.2.1).getD (0, [], 0)).2.2)) :=
      Primrec.nat_le.decide.comp (Primrec.list_length.comp (hu.comp hp1)) (hS.comp hp1)
    have ht2 : Primrec (fun q : P × ℕ ↦
        (Code.evaln (fun z ↦ (q.1.2.2.map Bool.toNat)[z]?)
          ((decode (α := ℕ × List Bool × ℕ) q.1.2.1).getD (0, [], 0)).2.2
          (ofNat Code q.2) q.2).isSome) :=
      Primrec.option_isSome.comp <| primrec_evaln_boolList.comp <|
        Primrec.pair (hu.comp hp1)
          (Primrec.pair (hS.comp hp1) (Primrec.pair ((Primrec.ofNat Code).comp hpi) hpi))
    have hf1 : Primrec (fun q : P × ℕ ↦
        (Code.evaln (fun z ↦ (q.1.2.2.map Bool.toNat)[z]?) q.1.2.2.length
          (ofNat Code q.2) q.2).isNone) :=
      (Primrec.not.comp <| Primrec.option_isSome.comp <| primrec_evaln_boolList.comp <|
        Primrec.pair (hu.comp hp1)
          (Primrec.pair (Primrec.list_length.comp (hu.comp hp1))
            (Primrec.pair ((Primrec.ofNat Code).comp hpi) hpi))).of_eq fun q ↦ by
        cases Code.evaln (fun z ↦ (q.1.2.2.map Bool.toNat)[z]?) q.1.2.2.length
          (ofNat Code q.2) q.2 <;> rfl
    exact (Primrec.cond hbit (Primrec.or.comp ht1 ht2) hf1).of_eq fun ⟨p, i⟩ ↦ by
      cases hb : ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.1.getD i false
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      · simp only [hb, ↓reduceIte, Bool.cond_true]
  have hall : Primrec (fun p : P ↦ ((List.range
      ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).1).map fun i ↦
      if ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.1.getD i false then
        decide (p.2.2.length ≤ ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.2) ||
          (Code.evaln (fun z ↦ (p.2.2.map Bool.toNat)[z]?)
            ((decode (α := ℕ × List Bool × ℕ) p.2.1).getD (0, [], 0)).2.2
            (ofNat Code i) i).isSome
      else
        (Code.evaln (fun z ↦ (p.2.2.map Bool.toNat)[z]?) p.2.2.length
          (ofNat Code i) i).isNone).all id) :=
    primrec_list_all_id.comp (Primrec.list_map (Primrec.list_range.comp hk) hentry)
  exact (Primrec.and.comp (Primrec.and.comp hlen hdiag) hall).of_eq fun p ↦ rfl

/-- Downward prefix monotonicity of `jump2Test`: if `u <+: v` and `jump2Test e m v = true`, then
`jump2Test e m u = true`. -/
theorem jump2Test_of_isPrefix {e m : ℕ} {u v : List Bool} (huv : u <+: v)
    (hv : jump2Test e m v = true) : jump2Test e m u = true := by
  rw [jump2Test_eq_true_iff] at hv ⊢
  obtain ⟨hlen, hdiag, hall⟩ := hv
  refine ⟨hlen, hdiag, fun i hi ↦ ⟨fun htrue ↦ ?_, fun hfalse ↦ ?_⟩⟩
  · have hv' := (hall i hi).1 htrue
    by_cases hle : u.length ≤ ((decode (α := ℕ × List Bool × ℕ) m).getD (0, [], 0)).2.2
    · exact .inl hle
    · have hvle : ¬ v.length ≤ ((decode (α := ℕ × List Bool × ℕ) m).getD (0, [], 0)).2.2 :=
        fun hv_le ↦ hle (huv.length_le.trans hv_le)
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hv'.resolve_left hvle)
      refine .inr (Option.isSome_iff_exists.mpr ⟨d, ?_⟩)
      refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
      have hzu : z < u.length := lt_of_lt_of_le hz (by
        have hdu := Code.evaln_use_le hd; omega)
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hzu,
        List.getElem?_eq_getElem (hzu.trans_le huv.length_le), huv.getElem hzu]
  · have hnone := (hall i hi).2 hfalse
    rw [Option.isNone_iff_eq_none] at hnone ⊢
    by_contra hne
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
    have hdv := Code.evaln_mono huv.length_le (evaln_boolList_eq_of_isPrefix huv le_rfl hd)
    rw [hnone] at hdv; simp at hdv

/-- Exact `Σ₂` characterization of double-jump membership via `jump2Test`. -/
theorem mem_jump_jump_iff_exists_forall_jump2Test {y : Set ℕ} {e : ℕ} :
    e ∈ y.jump.jump ↔ ∃ m : ℕ, ∀ t : ℕ, jump2Test e m (y.oraclePrefix t) = true := by
  classical
  constructor
  · intro he
    rw [Set.mem_jump, Part.dom_iff_mem] at he
    obtain ⟨w, hw⟩ := he
    have hyj : y.jump.oracle = ((y.jump.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) :=
      funext y.jump.oracle_apply
    rw [hyj, Code.mem_eval_iff_exists_evaln_range_map] at hw
    obtain ⟨k, d, hd, -⟩ := hw
    let bs : List Bool := y.jump.oraclePrefix k
    have hbs_map : bs.map Bool.toNat = (List.range k).map (y.jump.indicator (1 : ℕ → ℕ)) :=
      Set.map_toNat_oraclePrefix y.jump k
    have hd_bs : Code.evaln (fun z ↦ (bs.map Bool.toNat)[z]?) k (ofNat Code e) e = some d := by
      simpa [hbs_map] using hd
    have hsFun : ∀ i : ℕ, ∃ s : ℕ, i ∈ y.jump →
        ∃ d' : Code.Halt,
          Code.evaln (fun z ↦ some (y.indicator (1 : ℕ → ℕ) z)) s (ofNat Code i) i = some d' := by
      intro i
      by_cases hi : i ∈ y.jump
      · rw [Set.mem_jump, Part.dom_iff_mem] at hi
        obtain ⟨yi, hyi⟩ := hi
        have hyo : y.oracle = ((y.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) := funext y.oracle_apply
        rw [hyo, Code.mem_eval_iff_exists_evaln_range_map] at hyi
        obtain ⟨si, di, hdi, -⟩ := hyi
        rw [Code.evaln_range_map] at hdi
        exact ⟨si, fun _ ↦ ⟨di, hdi⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    let sFun (i : ℕ) : ℕ := (hsFun i).choose
    let Smax : ℕ := (Finset.range k).sup sFun
    refine ⟨encode (k, bs, Smax), fun t ↦ ?_⟩
    rw [jump2Test_eq_true_iff]
    have hdec : (decode (α := ℕ × List Bool × ℕ) (encode (k, bs, Smax))).getD (0, [], 0) =
        (k, bs, Smax) := by simp [Encodable.encodek]
    rw [hdec]; dsimp only
    refine ⟨Set.length_oraclePrefix y.jump k, Option.isSome_iff_exists.mpr ⟨d, hd_bs⟩,
      fun i hi ↦ ⟨fun htrue ↦ ?_, fun hfalse ↦ ?_⟩⟩
    · have hij : i ∈ y.jump := by
        have hk' : i < bs.length := by simpa [bs] using hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at htrue
        simpa [bs] using htrue
      obtain ⟨di, hdi⟩ := (hsFun i).choose_spec hij
      have hmono := Code.evaln_mono (Finset.le_sup (Finset.mem_range.mpr hi) (f := sFun)) hdi
      by_cases ht : t ≤ Smax
      · exact .inl (by simpa using ht)
      · refine .inr (Option.isSome_iff_exists.mpr ⟨di, ?_⟩)
        refine Code.evaln_eq_some_of_eqOn hmono fun z hz ↦ ?_
        have hzt : z < t := lt_of_lt_of_le hz (by
          have hdu := Code.evaln_use_le hmono; omega)
        have hzt' : z < (y.oraclePrefix t).length := by simpa using hzt
        rw [List.getElem?_map, List.getElem?_eq_getElem hzt', Option.map_some,
          Set.getElem_oraclePrefix, Set.toNat_memBool]
    · have hij : i ∉ y.jump := by
        have hk' : i < bs.length := by simpa [bs] using hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at hfalse
        simpa [bs] using hfalse
      rw [Option.isNone_iff_eq_none]
      by_contra hne
      obtain ⟨di, hdi⟩ := Option.ne_none_iff_exists'.mp hne
      have hmem := Code.evaln_sound hdi fun _ _ _ hv ↦
        (y.extendsOraclePrefix_oraclePrefix t).mem_oracle_of_getElem?_map hv
      exact hij (Set.mem_jump.mpr (Part.dom_iff_mem.mpr ⟨di.output, hmem⟩))
  · rintro ⟨m, hm⟩
    let dec := (decode (α := ℕ × List Bool × ℕ) m).getD (0, [], 0)
    let k := dec.1; let bs := dec.2.1; let Smax := dec.2.2
    have hm0 := jump2Test_eq_true_iff.mp (hm 0)
    dsimp only at hm0
    obtain ⟨hlen, hdiag, _⟩ := hm0
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hdiag
    have hmem_bs (i : ℕ) (hi : i < k) : bs.getD i false = true ↔ i ∈ y.jump := by
      constructor
      · intro htrue
        have hS := (jump2Test_eq_true_iff.mp (hm (Smax + 1))).2.2 i hi |>.1 htrue
        have hnot : ¬ (y.oraclePrefix (Smax + 1)).length ≤ Smax := by simp
        obtain ⟨di, hdi⟩ := Option.isSome_iff_exists.mp (hS.resolve_left hnot)
        have hmem := Code.evaln_sound hdi fun _ _ _ hv ↦
          (y.extendsOraclePrefix_oraclePrefix (Smax + 1)).mem_oracle_of_getElem?_map hv
        exact Set.mem_jump.mpr (Part.dom_iff_mem.mpr ⟨di.output, hmem⟩)
      · intro hij
        by_contra hne
        have hfalse : bs.getD i false = false := Bool.eq_false_iff.mpr hne
        rw [Set.mem_jump, Part.dom_iff_mem] at hij
        obtain ⟨yi, hyi⟩ := hij
        have hyo : y.oracle = ((y.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) := funext y.oracle_apply
        rw [hyo, Code.mem_eval_iff_exists_evaln_range_map] at hyi
        obtain ⟨t, di, hdi, -⟩ := hyi
        have hnone := (jump2Test_eq_true_iff.mp (hm t)).2.2 i hi |>.2 hfalse
        rw [Option.isNone_iff_eq_none, Set.length_oraclePrefix] at hnone
        have hdi' : Code.evaln (fun z ↦ ((y.oraclePrefix t).map Bool.toNat)[z]?)
            t (ofNat Code i) i = some di := by simpa [Set.map_toNat_oraclePrefix] using hdi
        rw [hnone] at hdi'; simp at hdi'
    have hsound : d.output ∈ Code.eval y.jump.oracle (ofNat Code e) e := by
      refine Code.evaln_sound hd fun z hz v hv ↦ ?_
      have hzk : z < k := lt_of_lt_of_le hz (Code.evaln_use_le hd)
      have hzbs : z < bs.length := hlen ▸ hzk
      rw [List.getElem?_map, List.getElem?_eq_getElem hzbs, Option.map_some,
        Option.some.injEq] at hv
      have hget : bs.getD z false = bs[z] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hzbs, Option.getD_some]
      rw [Set.oracle_apply, Part.mem_some_iff, ← hv]
      by_cases hzj : z ∈ y.jump
      · have htrue : bs[z] = true := hget ▸ (hmem_bs z hzk).mpr hzj
        simp [htrue, Set.indicator_of_mem hzj]
      · have hfalse : bs[z] = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hzj ((hmem_bs z hzk).mp (hget ▸ ht))
        simp [hfalse, Set.indicator_of_notMem hzj]
    exact Set.mem_jump.mpr (Part.dom_iff_mem.mpr ⟨d.output, hsound⟩)

/-! ### `SplittingTree` codes, `Σ₂` avoidance subtrees, and splitting helpers -/

namespace SplittingTree

/-- Canonical oracle code computing `(encodeOracle X).toFun` relative to `X.oracle`. -/
noncomputable def encodeOracleCode (X : Set ℕ) : Code :=
  (computableIn_iff_exists_isComputedByCode.mp (computableIn_encodeOracle X)).choose

/-- `encodeOracleCode X` computes `encodeOracle X` relative to `X.oracle`. -/
theorem isComputedByCode_encodeOracleCode (X : Set ℕ) :
    (encodeOracle X).IsComputedByCode X (encodeOracleCode X) :=
  (computableIn_iff_exists_isComputedByCode.mp (computableIn_encodeOracle X)).choose_spec

/-- Any splitting tree computed by a code relative to `X.oracle` is computable in `X.oracle`. -/
theorem IsComputedByCode.computableIn {T : SplittingTree} {X : Set ℕ} {c : Code}
    (hc : T.IsComputedByCode X c) : ComputableIn {X.oracle} T.toFun :=
  computableIn_iff_exists_isComputedByCode.mpr ⟨c, hc⟩

/-- Any splitting tree computed by a code relative to `X.oracle` is computable in `Y.oracle`
whenever `X.oracle ≤ᵀ Y.oracle`. -/
theorem IsComputedByCode.computableIn_of_turingReducible {T : SplittingTree} {X Y : Set ℕ}
    {c : Code} (hc : T.IsComputedByCode X c) (hXY : X.oracle ≤ᵀ Y.oracle) :
    ComputableIn {Y.oracle} T.toFun :=
  ComputableIn.mono_oracle hXY hc.computableIn

/-- Any path along a subtree of `encodeOracle X` computes `X.oracle`. -/
theorem IsSubtreeOf.oracle_turingReducible_pathAt_of_encodeOracle {T : SplittingTree}
    {X : Set ℕ} (hTX : T.IsSubtreeOf (encodeOracle X)) (r : Set ℕ) :
    X.oracle ≤ᵀ (T.pathAt r).oracle := by
  have hone : OneOneReducible (· ∈ X) (· ∈ T.pathAt r) := by
    refine ⟨fun k ↦ 2 * k, Primrec.nat_double.to_comp, fun _ _ h ↦ by dsimp at h; omega, ?_⟩
    intro k
    obtain ⟨τ, hτ⟩ := exists_apply_prefix_oraclePrefix_of_isSubtreeOf hTX r (2 * k + 1)
    have hk_pref : 2 * k < ((T.pathAt r).oraclePrefix (2 * k + 1)).length := by simp
    have hk_enc : 2 * k < (encodeOracle X τ).length := lt_of_lt_of_le hk_pref hτ.length_le
    have hget := hτ.getElem hk_pref
    rw [Set.getElem_oraclePrefix, getElem_encodeOracle_two_mul X τ k hk_enc] at hget
    dsimp only
    rw [← Set.memBool_eq_true_iff, ← hget, Set.memBool_eq_true_iff]
  exact hone.to_many_one.turingReducible_oracle

private def killWitBool (e m : ℕ) (δ u : List Bool) (b : Bool) (n : ℕ) : Bool :=
  decide ((δ ++ [b]) <+: List.ofNatBool n) && !jump2Test e m u

private theorem primrec_killWitBool :
    Primrec (fun q : ℕ × ℕ × List Bool × List Bool × Bool × ℕ ↦
      killWitBool q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) := by
  let Q := ℕ × ℕ × List Bool × List Bool × Bool × ℕ
  have he : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hm : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hδ : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hu : Primrec (fun q : Q ↦ q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec (fun q : Q ↦ q.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hn : Primrec (fun q : Q ↦ q.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hp1 := primrec_decide_isPrefix.comp
    (Primrec.pair (Primrec.list_concat.comp hδ hb) (Primrec.list_ofNatBool.comp hn))
  have hp2 := Primrec.not.comp (primrec_jump2Test.comp (Primrec.pair he (Primrec.pair hm hu)))
  exact Primrec.and.comp hp1 hp2

private theorem killWitBool_eq_true_iff {e m : ℕ} {δ u : List Bool} {b : Bool} {n : ℕ} :
    killWitBool e m δ u b n = true ↔
      (δ ++ [b]) <+: List.ofNatBool n ∧ jump2Test e m u = false := by
  simp [killWitBool]

private theorem exists_killWit (T : SplittingTree) (e : ℕ)
    (hKill : ∀ (δ : List Bool) (m : ℕ), ∃ τ' : List Bool, δ <+: τ' ∧ jump2Test e m (T τ') = false)
    (m : ℕ) (δ : List Bool) (b : Bool) :
    ∃ n : ℕ, killWitBool e m δ (T (List.ofNatBool n)) b n = true := by
  obtain ⟨τ', hpre, htest⟩ := hKill (δ ++ [b]) m
  exact ⟨encode τ', killWitBool_eq_true_iff.mpr (by simp [hpre, htest])⟩

private noncomputable def killDom (T : SplittingTree) (e : ℕ)
    (hKill : ∀ (δ : List Bool) (m : ℕ), ∃ τ' : List Bool, δ <+: τ' ∧ jump2Test e m (T τ') = false) :
    SplittingTree :=
  ofStep [] (fun σ δ b ↦ List.ofNatBool (Nat.find (exists_killWit T e hKill σ.length δ b)))
    (fun σ δ b ↦ by
      have hpre := (killWitBool_eq_true_iff.mp
        (Nat.find_spec (exists_killWit T e hKill σ.length δ b))).1
      exact ⟨(List.prefix_append δ [b]).trans hpre, lt_of_lt_of_le (by simp) hpre.length_le⟩)
    fun σ δ ↦ by
      have h0 := (killWitBool_eq_true_iff.mp
        (Nat.find_spec (exists_killWit T e hKill σ.length δ false))).1
      have h1 := (killWitBool_eq_true_iff.mp
        (Nat.find_spec (exists_killWit T e hKill σ.length δ true))).1
      have hbot {a b : List Bool} {x y : Bool} (hx : δ ++ [x] <+: a) (hy : δ ++ [y] <+: b)
          (hxy : a <+: b) (hne : x ≠ y) : False := by
        have hc := (hx.trans hxy).getElem (show δ.length < (δ ++ [x]).length by simp)
        have hd := hy.getElem (show δ.length < (δ ++ [y]).length by simp)
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hc hd
        exact hne (hc.trans hd.symm)
      exact ⟨fun h ↦ hbot h0 h1 h Bool.false_ne_true, fun h ↦ hbot h1 h0 h Bool.false_ne_true.symm⟩

/-- Subtree of `T` avoiding `e` in the double jump `y.jump.jump`: at each depth `m = σ.length`,
both children pick extensions forcing `jump2Test e m` to return `false`. -/
noncomputable def killSigma2Subtree (T : SplittingTree) (e : ℕ)
    (hKill : ∀ (δ : List Bool) (m : ℕ), ∃ τ' : List Bool, δ <+: τ' ∧ jump2Test e m (T τ') = false) :
    SplittingTree :=
  T.comp (killDom T e hKill)

/-- `T.killSigma2Subtree e hKill` is a subtree of `T`. -/
theorem killSigma2Subtree_isSubtreeOf (T : SplittingTree) (e : ℕ)
    (hKill : ∀ (δ : List Bool) (m : ℕ), ∃ τ' : List Bool, δ <+: τ' ∧ jump2Test e m (T τ') = false) :
    (T.killSigma2Subtree e hKill).IsSubtreeOf T := T.comp_isSubtreeOf _

/-- Every set `y` extending nodes of every length on `T.killSigma2Subtree e hKill` satisfies
`e ∉ y.jump.jump`. -/
theorem not_mem_jump_jump_of_killSigma2Subtree {T : SplittingTree} {e : ℕ}
    (hKill : ∀ (δ : List Bool) (m : ℕ), ∃ τ' : List Bool, δ <+: τ' ∧ jump2Test e m (T τ') = false)
    {y : Set ℕ}
    (hy : ∀ n : ℕ, ∃ σ : List Bool,
      σ.length = n ∧ Set.ExtendsOraclePrefix ((T.killSigma2Subtree e hKill) σ) y) :
    e ∉ y.jump.jump := by
  intro he
  obtain ⟨m, hm⟩ := mem_jump_jump_iff_exists_forall_jump2Test.mp he
  obtain ⟨σ, hlen, hext⟩ := hy (m + 1)
  have hne : σ ≠ [] := fun h ↦ by simp [h] at hlen
  have hsplit := List.dropLast_append_getLast hne
  have hdrop_len : σ.dropLast.length = m := by simp [hlen]
  set σ₀ := σ.dropLast; set b := σ.getLast hne
  have hfalse : jump2Test e m ((T.killSigma2Subtree e hKill) σ) = false := by
    have hgoal : jump2Test e σ₀.length ((T.killSigma2Subtree e hKill) (σ₀ ++ [b])) = false := by
      rw [killSigma2Subtree, comp_apply, killDom, ofStep_append_singleton]
      exact (killWitBool_eq_true_iff.mp
        (Nat.find_spec (exists_killWit T e hKill σ₀.length (killDom T e hKill σ₀) b))).2
    rwa [hdrop_len, hsplit] at hgoal
  set u := (T.killSigma2Subtree e hKill) σ
  have hpre : u <+: y.oraclePrefix u.length := hext.isPrefix_oraclePrefix le_rfl
  have htrue : jump2Test e m u = true := jump2Test_of_isPrefix hpre (hm u.length)
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

private theorem recursiveIn_evalUniversal (X : Set ℕ) :
    Nat.RecursiveIn {X.oracle}
      (fun p : ℕ ↦ Code.eval X.oracle (ofNat Code p.unpair.1) p.unpair.2) := by
  have hXO : X.oracle = ((X.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) := funext X.oracle_apply
  exact (Code.recursiveIn_eval X.oracle Code.universal).of_eq fun p ↦ by
    rw [hXO, ← Nat.pair_unpair p, Code.eval_universal, Nat.unpair_pair]

private noncomputable def findKillWitFn (X : Set ℕ) (w : ℕ) : Part ℕ :=
  Nat.rfind fun n ↦
    (Code.eval X.oracle (ofNat Code w.unpair.1.unpair.1) (encode (List.ofNatBool n))).map fun y ↦
      killWitBool w.unpair.1.unpair.2.unpair.1 w.unpair.1.unpair.2.unpair.2
        (List.ofNatBool w.unpair.2.unpair.1) (List.ofNatBool y)
        w.unpair.2.unpair.2.bodd n

private theorem recursiveIn_findKillWitFn (X : Set ℕ) :
    Nat.RecursiveIn {X.oracle} (findKillWitFn X) := by
  have u1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have u2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have heval := (recursiveIn_evalUniversal X).comp_primrec <| Primrec.nat_iff.mp <|
    Primrec₂.natPair.comp (u1.comp (u1.comp u1))
      (Primrec.encode.comp (Primrec.list_ofNatBool.comp u2))
  have hw := u1.comp u1
  have hn := u2.comp u1
  have hchk := Primrec.cond (primrec_killWitBool.comp <|
    Primrec.pair (u1.comp (u2.comp (u1.comp hw))) <|
    Primrec.pair (u2.comp (u2.comp (u1.comp hw))) <|
    Primrec.pair (Primrec.list_ofNatBool.comp (u1.comp (u2.comp hw))) <|
    Primrec.pair (Primrec.list_ofNatBool.comp u2) <|
    Primrec.pair (Primrec.nat_bodd.comp (u2.comp (u2.comp hw))) hn)
    (Primrec.const 0) (Primrec.const 1)
  refine (Nat.RecursiveIn.rfind
    ((Nat.Primrec.id.recursiveIn.pair heval).map_primrec (Primrec.nat_iff.mp hchk))).of_eq
    fun w ↦ ?_
  dsimp only [findKillWitFn]; congr 1; funext n
  simp only [Seq.seq, Part.coe_some, Part.map_eq_map, Part.map_some, Part.bind_some,
    Part.map_map, Function.comp_def, id_eq, Nat.unpair_pair]
  congr 1; funext y
  cases killWitBool w.unpair.1.unpair.2.unpair.1 w.unpair.1.unpair.2.unpair.2
      (List.ofNatBool w.unpair.2.unpair.1) (List.ofNatBool y) w.unpair.2.unpair.2.bodd n <;> simp

private noncomputable def iterKillDomFn (X : Set ℕ) (ak : ℕ) : Part ℕ :=
  Nat.rec (Part.some (encode ([] : List Bool)))
    (fun y IH ↦ IH >>= fun δenc ↦
      (findKillWitFn X (Nat.pair (Nat.pair ak.unpair.1.unpair.1.unpair.1
        (Nat.pair ak.unpair.1.unpair.1.unpair.2 y))
        (Nat.pair δenc ((List.ofNatBool ak.unpair.1.unpair.2).getD y false).toNat))).map
        fun n ↦ encode (List.ofNatBool n)) ak.unpair.2

private theorem recursiveIn_iterKillDomFn (X : Set ℕ) :
    Nat.RecursiveIn {X.oracle} (iterKillDomFn X) := by
  have u1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have u2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have harg := Primrec₂.natPair.comp
    (Primrec₂.natPair.comp (u1.comp (u1.comp u1))
      (Primrec₂.natPair.comp (u2.comp (u1.comp u1)) (u1.comp u2)))
    (Primrec₂.natPair.comp (u2.comp u2)
      (primrec_bool_toNat.comp ((Primrec.list_getD false).comp
        (Primrec.list_ofNatBool.comp (u2.comp u1)) (u1.comp u2))))
  have hstep := ((recursiveIn_findKillWitFn X).comp_primrec (Primrec.nat_iff.mp harg)).map_primrec
    (Primrec.nat_iff.mp (Primrec.encode.comp Primrec.list_ofNatBool))
  have hbase : Nat.RecursiveIn {X.oracle} (fun _ : ℕ ↦ Part.some (encode ([] : List Bool))) :=
    (Primrec.nat_iff.mp (Primrec.const (encode ([] : List Bool)))).recursiveIn
  refine (Nat.RecursiveIn.prec hbase hstep).of_eq fun ak ↦ ?_
  rw [← Nat.pair_unpair ak]; generalize ak.unpair.1 = a, ak.unpair.2 = k
  simp only [iterKillDomFn, Nat.unpair_pair]

private theorem exists_masterKillSigma2Code (X : Set ℕ) :
    ∃ m : Code, ∀ (c : Code) (e : ℕ) (T : SplittingTree)
      (hKill : ∀ (δ : List Bool) (m : ℕ), ∃ τ' : List Bool, δ <+: τ' ∧ jump2Test e m (T τ') = false)
      (σ : List Bool), T.IsComputedByCode X c →
      Code.eval X.oracle m (Nat.pair (Nat.pair (encode c) e) (encode σ)) =
        Part.some (encode ((T.killSigma2Subtree e hKill) σ)) := by
  have u1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have u2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have htop := Primrec₂.natPair.comp Primrec.id
    (Primrec.list_length.comp (Primrec.list_ofNatBool.comp u2))
  have hdom := (recursiveIn_iterKillDomFn X).comp_primrec (Primrec.nat_iff.mp htop)
  have hfin := Primrec₂.natPair.comp (u1.comp (u1.comp u1)) u2
  obtain ⟨m, hm⟩ := Code.exists_code_of_recursiveIn <| (recursiveIn_evalUniversal X).comp
    ((Nat.Primrec.id.recursiveIn.pair hdom).map_primrec (Primrec.nat_iff.mp hfin))
  refine ⟨m, fun c e T hKill σ hc ↦ ?_⟩
  rw [isComputedByCode_iff] at hc
  have hfind_eq (k : ℕ) (δ : List Bool) (b : Bool) :
      findKillWitFn X (Nat.pair (Nat.pair (encode c) (Nat.pair e k))
        (Nat.pair (encode δ) b.toNat)) =
        Part.some (Nat.find (exists_killWit T e hKill k δ b)) := by
    let w := Nat.pair (Nat.pair (encode c) (Nat.pair e k)) (Nat.pair (encode δ) b.toNat)
    change findKillWitFn X w = _
    dsimp only [findKillWitFn]
    have hbodd : b.toNat.bodd = b := by cases b <;> rfl
    have hbody : (fun n ↦
        (Code.eval X.oracle (ofNat Code w.unpair.1.unpair.1) (encode (List.ofNatBool n))).map
          fun y ↦ killWitBool w.unpair.1.unpair.2.unpair.1 w.unpair.1.unpair.2.unpair.2
            (List.ofNatBool w.unpair.2.unpair.1) (List.ofNatBool y)
            w.unpair.2.unpair.2.bodd n) =
        fun n ↦ Part.some (killWitBool e k δ (T (List.ofNatBool n)) b n) :=
      funext fun n ↦ by simp [w, hc, hbodd]
    rw [hbody]
    have hex := exists_killWit T e hKill k δ b
    exact Part.eq_some_iff.mpr (Nat.mem_rfind.mpr
      ⟨Part.mem_some_iff.mpr (Nat.find_spec hex).symm,
        fun {_} hlt ↦ Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hlt)).symm⟩)
  set a := Nat.pair (Nat.pair (encode c) e) (encode σ)
  have hiter_eq (k : ℕ) (hk : k ≤ σ.length) :
      iterKillDomFn X (Nat.pair a k) = Part.some (encode (killDom T e hKill (σ.take k))) := by
    induction k with
    | zero => simp [iterKillDomFn, killDom]
    | succ k ih =>
      have hklt : k < σ.length := Nat.lt_of_succ_le hk
      have hprev := ih hklt.le
      simp only [iterKillDomFn, Nat.unpair_pair] at hprev ⊢
      rw [hprev, Part.bind_eq_bind, Part.bind_some]
      simp only [a, Nat.unpair_pair, List.ofNatBool_encode, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hklt, Option.getD_some, hfind_eq, Part.map_some,
        List.take_succ_eq_append_getElem hklt, killDom, ofStep_append_singleton,
        List.length_take, Nat.min_eq_left hklt.le]
  have hdom_top := hiter_eq σ.length le_rfl
  rw [List.take_length] at hdom_top
  rw [congrFun hm a]
  simp [Seq.seq, Part.bind_eq_bind, a, hdom_top, hc, killSigma2Subtree]

/-- Uniform primitive recursive `X`-code transformer for `T.killSigma2Subtree e hKill`. -/
noncomputable def killSigma2Code (X : Set ℕ) (c : Code) (e : ℕ) : Code :=
  Code.curry (exists_masterKillSigma2Code X).choose (Nat.pair (encode c) e)

/-- `killSigma2Code X` is primitive recursive in `(c, e)`. -/
theorem primrec₂_killSigma2Code (X : Set ℕ) : Primrec₂ (killSigma2Code X) :=
  Code.primrec₂_curry.comp (Primrec.const _)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd)

/-- `killSigma2Code X` is computable in `(c, e)`. -/
theorem computable₂_killSigma2Code (X : Set ℕ) : Computable₂ (killSigma2Code X) :=
  (primrec₂_killSigma2Code X).to_comp

/-- Whenever `c` computes `T` relative to `X.oracle`, `killSigma2Code X c e` computes
`T.killSigma2Subtree e hKill` relative to `X.oracle`. -/
theorem isComputedByCode_killSigma2Code {T : SplittingTree} {X : Set ℕ} {c : Code} {e : ℕ}
    (hc : T.IsComputedByCode X c)
    (hKill : ∀ (δ : List Bool) (m : ℕ), ∃ τ' : List Bool, δ <+: τ' ∧ jump2Test e m (T τ') = false) :
    (T.killSigma2Subtree e hKill).IsComputedByCode X (killSigma2Code X c e) :=
  isComputedByCode_iff.mpr fun σ ↦ by
    rw [killSigma2Code, Code.eval_curry]
    exact (exists_masterKillSigma2Code X).choose_spec c e T hKill σ hc

/-- If `T` is computable in `X.oracle`, so is `T.killSigma2Subtree e hKill`. -/
theorem computableIn_killSigma2Subtree {T : SplittingTree} {X : Set ℕ} {e : ℕ}
    (hT : ComputableIn {X.oracle} T.toFun)
    (hKill : ∀ (δ : List Bool) (m : ℕ), ∃ τ' : List Bool, δ <+: τ' ∧ jump2Test e m (T τ') = false) :
    ComputableIn {X.oracle} (T.killSigma2Subtree e hKill).toFun :=
  let ⟨c, hc⟩ := computableIn_iff_exists_isComputedByCode.mp hT
  computableIn_iff_exists_isComputedByCode.mpr
    ⟨killSigma2Code X c e, isComputedByCode_killSigma2Code hc hKill⟩

/-- YES-branch double-jump forcing: if `jump2Test e m (T τ') = true` holds for all extensions `τ'`
of `δ`, then every set `y` extending nodes of every length on `T.cone δ` satisfies
`e ∈ y.jump.jump`. -/
theorem mem_jump_jump_of_forall_prefix_jump2Test {T : SplittingTree} {δ : List Bool}
    {e m : ℕ} (hAll : ∀ τ' : List Bool, δ <+: τ' → jump2Test e m (T τ') = true)
    {y : Set ℕ}
    (hy : ∀ n : ℕ, ∃ σ : List Bool, σ.length = n ∧ Set.ExtendsOraclePrefix ((T.cone δ) σ) y) :
    e ∈ y.jump.jump := by
  refine mem_jump_jump_iff_exists_forall_jump2Test.mpr ⟨m, fun t ↦ ?_⟩
  obtain ⟨σ, hpre⟩ := forall_exists_oraclePrefix_prefix_of_forall_exists_length hy t
  rw [cone_apply] at hpre
  exact jump2Test_of_isPrefix hpre (hAll (δ ++ σ) (List.prefix_append δ σ))

/-- Any two prefix-incomparable Boolean lists differ at an index below `min u₀.length u₁.length`.
-/
theorem exists_diff_index_of_incomparable {u₀ u₁ : List Bool}
    (h₀ : ¬ u₀ <+: u₁) (h₁ : ¬ u₁ <+: u₀) :
    ∃ m₀ : ℕ, m₀ < min u₀.length u₁.length ∧ u₀[m₀]? ≠ u₁[m₀]? := by
  by_contra hall
  push Not at hall
  have hcoord (j : ℕ) (hj : j < min u₀.length u₁.length) : u₀[j] = u₁[j] := by
    have h0 : j < u₀.length := lt_of_lt_of_le hj (min_le_left _ _)
    have h1 : j < u₁.length := lt_of_lt_of_le hj (min_le_right _ _)
    have heq := hall j hj
    rwa [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, Option.some.injEq] at heq
  rcases le_total u₀.length u₁.length with hle | hle
  · apply h₀
    refine List.prefix_iff_eq_take.mpr <| List.ext_getElem (by simp [hle]) fun j hj _ ↦ ?_
    simp only [List.getElem_take]
    exact hcoord j (by simpa [min_eq_left hle] using hj)
  · apply h₁
    refine List.prefix_iff_eq_take.mpr <| List.ext_getElem (by simp [hle]) fun j hj _ ↦ ?_
    simp only [List.getElem_take]
    exact (hcoord j (by simpa [min_eq_right hle] using hj)).symm

/-- Immediate children `T (σ ++ [false])` and `T (σ ++ [true])` differ at an index below
`min (T (σ ++ [false])).length (T (σ ++ [true])).length`. -/
theorem exists_split_diff_index (T : SplittingTree) (σ : List Bool) :
    ∃ m₀ : ℕ, m₀ < min (T (σ ++ [false])).length (T (σ ++ [true])).length ∧
      (T (σ ++ [false]))[m₀]? ≠ (T (σ ++ [true]))[m₀]? :=
  exists_diff_index_of_incomparable
    (T.incomparable_children σ).1 (T.incomparable_children σ).2

/-- Predicate asserting that `T` admits an `e`-splitting pair of extensions above node `δ`. -/
def HasESplit (T : SplittingTree) (e : ℕ) (δ : List Bool) : Prop :=
  ∃ (σ₁ σ₂ : List Bool) (m s : ℕ), splitsAtBool e (T (δ ++ σ₁)) (T (δ ++ σ₂)) m s = true

/-- Definitional unfolding of `TuringDegree.SplittingTree.HasESplit`. -/
theorem hasESplit_def (T : SplittingTree) (e : ℕ) (δ : List Bool) :
    T.HasESplit e δ =
      ∃ (σ₁ σ₂ : List Bool) (m s : ℕ),
        splitsAtBool e (T (δ ++ σ₁)) (T (δ ++ σ₂)) m s = true := by rfl

@[simp, grind =] theorem hasESplit_iff {T : SplittingTree} {e : ℕ} {δ : List Bool} :
    T.HasESplit e δ ↔
      ∃ (σ₁ σ₂ : List Bool) (m s : ℕ),
        splitsAtBool e (T (δ ++ σ₁)) (T (δ ++ σ₂)) m s = true := Iff.rfl

/-- Negated form of `HasESplit` asserting absence of `e`-splittings above `δ`. -/
theorem not_hasESplit_iff {T : SplittingTree} {e : ℕ} {δ : List Bool} :
    ¬ T.HasESplit e δ ↔
      ∀ (σ₁ σ₂ : List Bool) (m s : ℕ),
        splitsAtBool e (T (δ ++ σ₁)) (T (δ ++ σ₂)) m s = false := by
  simp only [hasESplit_iff, not_exists, Bool.not_eq_true]

/-- Equivalence between `∀ δ, T.HasESplit e δ` and density of strict-extension `e`-splittings
on `T` required by `T.eSplitSubtree`. -/
theorem forall_hasESplit_iff_dense (T : SplittingTree) (e : ℕ) :
    (∀ δ : List Bool, T.HasESplit e δ) ↔
      (∀ τ : List Bool, ∃ τ₀ τ₁ m s,
        τ <+: τ₀ ∧ τ <+: τ₁ ∧ τ ≠ τ₀ ∧ τ ≠ τ₁ ∧ splitsAtBool e (T τ₀) (T τ₁) m s = true) := by
  refine ⟨fun h τ ↦ ?_, fun h δ ↦ ?_⟩
  · obtain ⟨σ₁, σ₂, m, s, hsp⟩ := h τ
    obtain ⟨hi₀, hi₁, -⟩ := splitsAtBool_eq_true_iff.mp hsp
    have hne₁ : τ ≠ τ ++ σ₁ := fun heq ↦ by
      have hs1 : σ₁ = [] := by simpa using congrArg List.length heq.symm
      rw [hs1, List.append_nil] at hi₀
      exact hi₀ (T.prefix_iff.mpr (List.prefix_append τ σ₂))
    have hne₂ : τ ≠ τ ++ σ₂ := fun heq ↦ by
      have hs2 : σ₂ = [] := by simpa using congrArg List.length heq.symm
      rw [hs2, List.append_nil] at hi₁
      exact hi₁ (T.prefix_iff.mpr (List.prefix_append τ σ₁))
    exact ⟨τ ++ σ₁, τ ++ σ₂, m, s, List.prefix_append τ σ₁, List.prefix_append τ σ₂,
      hne₁, hne₂, hsp⟩
  · obtain ⟨τ₀, τ₁, m, s, ⟨σ₁, rfl⟩, ⟨σ₂, rfl⟩, -, -, hsp⟩ := h δ
    exact ⟨σ₁, σ₂, m, s, hsp⟩

/-- Equivalence between non-existence of a non-`e`-splitting cone on `T` and density of
`e`-splittings on `T`. -/
theorem not_exists_not_hasESplit_iff_dense (T : SplittingTree) (e : ℕ) :
    (¬ ∃ δ : List Bool,
      ∀ (σ₁ σ₂ : List Bool) (m s : ℕ), splitsAtBool e (T (δ ++ σ₁)) (T (δ ++ σ₂)) m s = false) ↔
      (∀ τ : List Bool, ∃ τ₀ τ₁ m s,
        τ <+: τ₀ ∧ τ <+: τ₁ ∧ τ ≠ τ₀ ∧ τ ≠ τ₁ ∧ splitsAtBool e (T τ₀) (T τ₁) m s = true) := by
  rw [← forall_hasESplit_iff_dense]
  constructor
  · intro h δ; by_contra hno; exact h ⟨δ, not_hasESplit_iff.mp hno⟩
  · rintro h ⟨δ, hno⟩; exact (not_hasESplit_iff.mpr hno) (h δ)

end SplittingTree

end TuringDegree
