module

public import PaperLib.Computability.Automata.Recognisable
public import PaperLib.ModelTheory.Buchi.Automata
public import PaperLib.ModelTheory.Buchi.Language
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Synchronous Büchi Automaton Compiler and Decidability of Büchi Arithmetic

Formalizes Büchi's automaton-based decidability theorem for the complete first-order theory
`FirstOrder.Buchi.buchiTheory b` of $\langle \mathbb{N}, 0, S, +, V_b \rangle$ ($b \ge 2$)
over `FirstOrder.Language.buchi`:
1. Positional base-$b$ digit extraction (`Nat.ofDigits_div_pow_mod`), fixed-length injectivity,
   and global surjectivity of `Nat.evalTupleWord`.
2. Explicit `ComputableLanguage Language.buchi` instance (`0 ↦ 0, S ↦ 1, + ↦ 2, V_b ↦ 3`).
3. Trailing-zero-invariant synchronous `FinDFA` formula compiler (`compileFormula`,
   `evalBool_compileFormula_iff`) recognizing `Nat.evalTupleWord b W` satisfying `φ`.
4. Primitive recursive compilation on Gödel codes yielding computable sentence decision procedures
   (`decideSentenceCode`, `decideSentence`, `computable_decideSentenceCode`,
   `computable_decideSentence`, `computablePred_realize_sentence`) and decidability of
   `buchiTheory b` (`isDecidable_buchiTheory`).

All theorems in this module hold under standard Lean axioms.

## Main declarations

* `Nat.ofDigits_div_pow_mod`, `Nat.eq_of_evalTupleWord_eq_of_length_eq`,
  `Nat.exists_evalTupleWord_eq`
* `FirstOrder.Language.instComputableLanguageBuchi`, `FirstOrder.Language.encodeFunc_buchiZero`,
  `FirstOrder.Language.encodeFunc_buchiSucc`, `FirstOrder.Language.encodeFunc_buchiAdd`,
  `FirstOrder.Language.encodeFunc_buchiVp`
* `FirstOrder.Buchi.compileFormula`, `FirstOrder.Buchi.evalBool_compileFormula_iff`,
  `FirstOrder.Buchi.decideSentenceCode`, `FirstOrder.Buchi.decideSentence`,
  `FirstOrder.Buchi.decideSentence_def`, `FirstOrder.Buchi.decideSentence_eq_true_iff`,
  `FirstOrder.Buchi.computable_decideSentenceCode`, `FirstOrder.Buchi.computable_decideSentence`,
  `FirstOrder.Buchi.computablePred_realize_sentence`, `FirstOrder.Buchi.isDecidable_buchiTheory`,
  `FirstOrder.Buchi.decideSentence_two_vp_four`,
  `FirstOrder.Buchi.decideSentence_two_vp_false_example`
-/

public section

/-! ### 1. Positional Digit Extraction and Base-`p` Tuple Word Helpers -/

namespace Nat

/-- Extracts the `i`-th base-`b` digit from `Nat.ofDigits b l` whenever `2 ≤ b` and every
entry of `l` is strictly less than `b`. -/
theorem ofDigits_div_pow_mod {b : ℕ} (hb : 2 ≤ b) (l : List ℕ) (hl : ∀ x ∈ l, x < b) :
    ∀ (i : ℕ) (hi : i < l.length), (Nat.ofDigits b l / b ^ i) % b = l[i]'hi := by
  induction l with
  | nil => intro _ hi; simp at hi
  | cons a t ih =>
    have ha := hl a List.mem_cons_self
    intro i hi; cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.ofDigits_cons, List.getElem_cons_zero]
      rw [mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    | succ j =>
      simp only [pow_succ', ← Nat.div_div_eq_div_mul, Nat.ofDigits_cons, List.getElem_cons_succ]
      have hdiv : (a + b * Nat.ofDigits b t) / b = Nat.ofDigits b t := by
        rw [mul_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
      rw [hdiv]
      exact ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) j (Nat.lt_of_succ_lt_succ hi)

/-- Equal-length base-`p` tuple words decoding to the same `k`-tuple of naturals are equal. -/
theorem eq_of_evalTupleWord_eq_of_length_eq {p k : ℕ} {w₁ w₂ : List (Fin k → Fin p)}
    (hlen : w₁.length = w₂.length) (heq : evalTupleWord p w₁ = evalTupleWord p w₂) :
    w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a₁ t₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      have hhd : a₁ = a₂ := funext fun j ↦ by
        have hj := congrFun heq j; simp only [evalTupleWord_cons] at hj
        have hmod := congrArg (· % p) hj
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (a₁ j).isLt, Nat.mod_eq_of_lt (a₂ j).isLt] at hmod
        exact Fin.ext hmod
      have htl : evalTupleWord p t₁ = evalTupleWord p t₂ := funext fun j ↦ by
        have hj := congrFun heq j; simp only [evalTupleWord_cons, hhd] at hj
        exact Nat.eq_of_mul_eq_mul_left (a₂ j).pos (Nat.add_left_cancel hj)
      rw [hhd, ih (Nat.succ.inj hlen) htl]

/-- Every `k`-tuple of naturals is decoded from some base-`p` tuple word (`2 ≤ p`). -/
theorem exists_evalTupleWord_eq {p k : ℕ} (hp : 2 ≤ p) (x : Fin k → ℕ) :
    ∃ W : List (Fin k → Fin p), evalTupleWord p W = x := by
  have hx : ∀ j : Fin k, x j < p ^ (Finset.univ.sup x) := fun j ↦
    lt_of_le_of_lt (Finset.le_sup (f := x) (Finset.mem_univ j))
      (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp _))
  obtain ⟨W, _, hW⟩ := exists_evalTupleWord_eq_of_forall_lt_pow hp hx; exact ⟨W, hW⟩

end Nat

/-! ### 2. `ComputableLanguage` Instance for `FirstOrder.Language.buchi` -/

namespace FirstOrder.Language

open FirstOrder

private def buchiEncodeFunc {n : ℕ} : buchiFunc n → ℕ
  | .zero => 0 | .succ => 1 | .add => 2 | .vp => 3
private lemma buchiEncodeFunc_injective {n : ℕ} :
    Function.Injective (buchiEncodeFunc (n := n)) := fun f₁ f₂ h ↦ by
  cases f₁ <;> cases f₂ <;> first | rfl | cases h
private lemma computablePred_buchiFuncRange :
    ComputablePred fun p : ℕ × ℕ ↦
      ∃ f : Language.buchi.Functions p.1, buchiEncodeFunc f = p.2 := by
  let L : List (ℕ × ℕ) := [(0, 0), (1, 1), (2, 2), (1, 3)]
  have hmem : Primrec fun p : ℕ × ℕ ↦ L.foldr (fun q acc ↦ decide (p = q) || acc) false :=
    Primrec.list_foldr (Primrec.const L) (Primrec.const false)
      (Primrec.or.comp ((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hpred : ComputablePred fun p : ℕ × ℕ ↦ p ∈ L :=
    (Computable.computablePred (p := fun p : ℕ × ℕ ↦
        (L.foldr (fun q acc ↦ decide (p = q) || acc) false) = true)
      (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq fun p ↦ by simp [L]
  refine hpred.of_eq fun ⟨n, c⟩ ↦ ?_
  simp only [L, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  refine ⟨?_, fun ⟨f, hf⟩ ↦ by cases f <;> simp [buchiEncodeFunc] at hf ⊢ <;> omega⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals first
    | exact ⟨buchiFunc.zero, rfl⟩ | exact ⟨buchiFunc.succ, rfl⟩
    | exact ⟨buchiFunc.add, rfl⟩ | exact ⟨buchiFunc.vp, rfl⟩
private lemma computablePred_buchiRelRange :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ r : Language.buchi.Relations p.1, Empty.elim r = p.2 :=
  (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ false = true)
    (Computable.const false)).of_eq fun _ ↦ by simp

/-- `FirstOrder.Language.buchi` is a computable first-order language with function codes
`0 ↦ 0`, `S ↦ 1`, `+ ↦ 2`, and `V_p ↦ 3`. -/
@[no_expose]
instance instComputableLanguageBuchi : ComputableLanguage Language.buchi where
  encodeFunc := buchiEncodeFunc
  encodeFunc_injective {_} := buchiEncodeFunc_injective
  encodeRel r := r.elim
  encodeRel_injective {_} r₁ _ _ := r₁.elim
  computablePred_funcRange := computablePred_buchiFuncRange
  computablePred_relRange := computablePred_buchiRelRange

/-- Gödel code of `buchiFunc.zero` in `ComputableLanguage Language.buchi`. -/
@[simp] theorem encodeFunc_buchiZero :
    ComputableLanguage.encodeFunc (L := Language.buchi)
      (buchiFunc.zero : Language.buchi.Functions 0) = 0 := by rfl

/-- Gödel code of `buchiFunc.succ` in `ComputableLanguage Language.buchi`. -/
@[simp] theorem encodeFunc_buchiSucc :
    ComputableLanguage.encodeFunc (L := Language.buchi)
      (buchiFunc.succ : Language.buchi.Functions 1) = 1 := by rfl

/-- Gödel code of `buchiFunc.add` in `ComputableLanguage Language.buchi`. -/
@[simp] theorem encodeFunc_buchiAdd :
    ComputableLanguage.encodeFunc (L := Language.buchi)
      (buchiFunc.add : Language.buchi.Functions 2) = 2 := by rfl

/-- Gödel code of `buchiFunc.vp` in `ComputableLanguage Language.buchi`. -/
@[simp] theorem encodeFunc_buchiVp :
    ComputableLanguage.encodeFunc (L := Language.buchi)
      (buchiFunc.vp : Language.buchi.Functions 1) = 3 := by rfl

end FirstOrder.Language

/-! ### 3. Synchronous Base-`b` `RawDFA` Operations and Correctness -/

namespace FirstOrder.Buchi

open FirstOrder FirstOrder.Language

private abbrev snoc {α : Type*} {k : ℕ} (f : Fin k → α) (x : α) : Fin (k + 1) → α := Fin.snoc f x
private lemma digit_add_mul_eq_iff {b d₁ x₁ d₂ x₂ : ℕ} (hb : 0 < b) (hd₁ : d₁ < b)
    (hd₂ : d₂ < b) : d₁ + b * x₁ = d₂ + b * x₂ ↔ d₁ = d₂ ∧ x₁ = x₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hm : d₁ = d₂ := by
    have := congrArg (· % b) h
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at this
  exact ⟨hm, Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel (hm ▸ h))⟩
private def hasBit (s q : ℕ) : Bool := (s / 2 ^ q) % 2 == 1
private def packPred (n : ℕ) (P : ℕ → Bool) : ℕ :=
  Nat.ofDigits 2 ((List.range n).map fun q ↦ (P q).toNat)
private lemma packPred_lt (n : ℕ) (P : ℕ → Bool) : packPred n P < 2 ^ n := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2)
    (l := (List.range n).map fun q ↦ (P q).toNat) (by decide)
    (by intro x hx; rw [List.mem_map] at hx; obtain ⟨q, _, rfl⟩ := hx; cases P q <;> decide)
  simpa [packPred] using h
private lemma hasBit_packPred {n q : ℕ} (hq : q < n) (P : ℕ → Bool) :
    hasBit (packPred n P) q = P q := by
  have h := Nat.ofDigits_div_pow_mod (b := 2) (by decide)
    ((List.range n).map fun i ↦ (P i).toNat)
    (by intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; cases P i <;> decide)
    q (by simp [hq])
  simp only [List.getElem_map, List.getElem_range] at h
  rw [hasBit, packPred, h]; cases P q <;> rfl
private lemma any_range_iterate_iff {α : Type*} [Fintype α] (f : α → α) (P : α → Bool) (s : α) :
    ((List.range (Fintype.card α)).any fun m ↦ P (f^[m] s)) = true ↔ ∃ m, P (f^[m] s) = true := by
  simp only [List.any_eq_true, List.mem_range]
  refine ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun hex ↦ ?_⟩
  classical
  let m := Nat.find hex; refine ⟨m, ?_, Nat.find_spec hex⟩; by_contra! hge
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) ↦ f^[i.val] s) (by simp)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij.symm))
  have hjle : j.val ≤ m := Nat.le_of_lt_succ (j.isLt.trans_le (Nat.succ_le_succ hge))
  have hred : f^[m - (j.val - i.val)] s = f^[m] s := by
    rw [show m - (j.val - i.val) = (m - j.val) + i.val by omega, Function.iterate_add_apply, heq,
      ← Function.iterate_add_apply, show (m - j.val) + j.val = m by omega]
  exact Nat.find_min hex (by omega : m - (j.val - i.val) < m) (hred.symm ▸ Nat.find_spec hex)

private abbrev RawDFA := ℕ × ℕ × List (List ℕ) × List Bool
private def rawStep (T : List (List ℕ)) (q u : ℕ) : ℕ := (T[q]?.getD [])[u]?.getD 0
private def rawAcc (acc : List Bool) (q : ℕ) : Bool := acc[q]?.getD false
private def rawCoord (b u i : ℕ) : ℕ := (u / b ^ i) % b
private def idxOfTuple (b : ℕ) {k : ℕ} (d : Fin k → Fin b) : ℕ :=
  Nat.ofDigits b ((List.finRange k).map fun i ↦ (d i).val)
private lemma idxOfTuple_lt {b k : ℕ} (hb : 2 ≤ b) (d : Fin k → Fin b) :
    idxOfTuple b d < b ^ k := by
  have h := Nat.ofDigits_lt_base_pow_length (b := b)
    (l := (List.finRange k).map fun i ↦ (d i).val) (by omega)
    (fun x hx ↦ by rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (d i).isLt)
  simpa [idxOfTuple] using h
private lemma rawCoord_idxOfTuple {b k : ℕ} (hb : 2 ≤ b) (d : Fin k → Fin b) (i : Fin k) :
    rawCoord b (idxOfTuple b d) i.val = (d i).val := by
  have h := Nat.ofDigits_div_pow_mod hb ((List.finRange k).map fun j ↦ (d j).val)
    (fun x hx ↦ by rw [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx; exact (d j).isLt)
    i.val (by simp)
  simpa [rawCoord, idxOfTuple] using h
private lemma idxOfTuple_zero {b k : ℕ} [NeZero b] : idxOfTuple b (0 : Fin k → Fin b) = 0 := by
  suffices ∀ l : List ℕ, (∀ x ∈ l, x = 0) → Nat.ofDigits b l = 0 by
    exact this _ (fun x hx ↦ by rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl)
  intro l hl; induction l with
  | nil => rfl
  | cons a t ih =>
    rw [Nat.ofDigits_cons, hl a List.mem_cons_self,
      ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)]
    simp
private lemma idxOfTuple_snoc {b k : ℕ} (d : Fin k → Fin b) (c : Fin b) :
    idxOfTuple b (snoc d c) = idxOfTuple b d + b ^ k * c.val := by
  simp [idxOfTuple, List.finRange_succ_last, snoc, Nat.ofDigits_append, Function.comp_def]
private def RawWF (k b : ℕ) (R : RawDFA) : Prop :=
  0 < R.1 ∧ R.2.1 < R.1 ∧ R.2.2.1.length = R.1 ∧
  (∀ r ∈ R.2.2.1, r.length = b ^ k ∧ ∀ x ∈ r, x < R.1) ∧ R.2.2.2.length = R.1
private lemma rawStep_lt {k b : ℕ} {R : RawDFA} (h : RawWF k b R) {q u : ℕ} (hq : q < R.1)
    (hu : u < b ^ k) : rawStep R.2.2.1 q u < R.1 := by
  have hql : q < R.2.2.1.length := h.2.2.1 ▸ hq
  have hrow := h.2.2.2.1 _ (List.getElem_mem hql)
  have hul : u < R.2.2.1[q].length := hrow.1 ▸ hu
  simpa [rawStep, hql, hul] using hrow.2 _ (List.getElem_mem hul)
private def rawEvalFrom {k b : ℕ} (R : RawDFA) (q : ℕ) : List (Fin k → Fin b) → ℕ
  | [] => q
  | d :: W => rawEvalFrom R (rawStep R.2.2.1 q (idxOfTuple b d)) W
private lemma rawEvalFrom_append {k b : ℕ} (R : RawDFA) (q : ℕ) (U V : List (Fin k → Fin b)) :
    rawEvalFrom R q (U ++ V) = rawEvalFrom R (rawEvalFrom R q U) V := by
  induction U generalizing q with | nil => rfl | cons _ _ ih => exact ih _
private lemma rawEvalFrom_lt {k b : ℕ} (hb : 2 ≤ b) {R : RawDFA} (h : RawWF k b R)
    {q : ℕ} (hq : q < R.1) (W : List (Fin k → Fin b)) : rawEvalFrom R q W < R.1 := by
  induction W generalizing q with
  | nil => exact hq
  | cons d W ih => exact ih (rawStep_lt h hq (idxOfTuple_lt hb d))
private def rawEvalBool {k b : ℕ} (R : RawDFA) (W : List (Fin k → Fin b)) : Bool :=
  rawAcc R.2.2.2 (rawEvalFrom R R.2.1 W)
private def rawZeroInv (R : RawDFA) : Prop :=
  ∀ q < R.1, rawAcc R.2.2.2 (rawStep R.2.2.1 q 0) = rawAcc R.2.2.2 q
private lemma rawEvalBool_congr {k b : ℕ} (hb : 2 ≤ b) [NeZero b] {R : RawDFA} (hW : RawWF k b R)
    (hZ : rawZeroInv R) {W₁ W₂ : List (Fin k → Fin b)}
    (h : Nat.evalTupleWord b W₁ = Nat.evalTupleWord b W₂) :
    rawEvalBool R W₁ = rawEvalBool R W₂ := by
  have hrep : ∀ W m, rawEvalBool R (W ++ List.replicate m 0) = rawEvalBool R W := fun W m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ', ← List.append_assoc, rawEvalBool, rawEvalFrom_append, rawEvalFrom,
        rawEvalFrom, idxOfTuple_zero (b := b) (k := k), hZ _ (rawEvalFrom_lt hb hW hW.2.1 _)]
      exact ih
  let L := max W₁.length W₂.length
  have heq : W₁ ++ List.replicate (L - W₁.length) 0 = W₂ ++ List.replicate (L - W₂.length) 0 :=
    Nat.eq_of_evalTupleWord_eq_of_length_eq (by simp; omega)
      (by simp [Nat.evalTupleWord_append_replicate_zero, h])
  rw [← hrep W₁ (L - W₁.length), ← hrep W₂ (L - W₂.length), heq]
private def toFinDFA {k b : ℕ} (hb : 2 ≤ b) (R : RawDFA) (h : RawWF k b R) :
    FinDFA (Fin k → Fin b) where
  stateCount := R.1; start := ⟨R.2.1, h.2.1⟩
  step q d := ⟨rawStep R.2.2.1 q.val (idxOfTuple b d), rawStep_lt h q.isLt (idxOfTuple_lt hb d)⟩
  accept q := rawAcc R.2.2.2 q.val
private lemma evalBool_toFinDFA {k b : ℕ} (hb : 2 ≤ b) (R : RawDFA) (h : RawWF k b R)
    (W : List (Fin k → Fin b)) : (toFinDFA hb R h).evalBool W = rawEvalBool R W := by
  have hfrom : ∀ (q : Fin R.1), ((toFinDFA hb R h).evalFrom q W).val = rawEvalFrom R q.val W := by
    induction W with | nil => intro _; rfl | cons d W ih => intro q; exact ih _
  exact congrArg (rawAcc R.2.2.2) (hfrom ⟨R.2.1, h.2.1⟩)

private def rawCompl (R : RawDFA) : RawDFA := (R.1, R.2.1, R.2.2.1, R.2.2.2.map (!·))
private def rawProd (op : Bool → Bool → Bool) (k b : ℕ) (R₁ R₂ : RawDFA) : RawDFA :=
  (R₁.1 * R₂.1, R₂.2.1 + R₂.1 * R₁.2.1,
    (List.range (R₁.1 * R₂.1)).map fun q ↦ (List.range (b ^ k)).map fun u ↦
      rawStep R₂.2.2.1 (q % R₂.1) u + R₂.1 * rawStep R₁.2.2.1 (q / R₂.1) u,
    (List.range (R₁.1 * R₂.1)).map fun q ↦
      op (rawAcc R₁.2.2.2 (q / R₂.1)) (rawAcc R₂.2.2.2 (q % R₂.1)))
private def rawStepMask (k b Q : ℕ) (T : List (List ℕ)) (s u : ℕ) : ℕ :=
  packPred Q fun q' ↦ (List.range Q).any fun q ↦
    hasBit s q && (List.range b).any fun c ↦ rawStep T q (u + b ^ k * c) == q'
private def rawProj (k b : ℕ) (R : RawDFA) : RawDFA :=
  let Q := R.1; let T := R.2.2.1; let acc := R.2.2.2
  (2 ^ Q, packPred Q (· == R.2.1),
    (List.range (2 ^ Q)).map fun s ↦ (List.range (b ^ k)).map fun u ↦ rawStepMask k b Q T s u,
    (List.range (2 ^ Q)).map fun s ↦ (List.range (2 ^ Q)).any fun m ↦
      let z := (fun v ↦ rawStepMask k b Q T v 0)^[m] s
      (List.range Q).any fun q ↦ hasBit z q && rawAcc acc q)
private def succStep (b q dx dy : ℕ) : ℕ :=
  if q == 0 then 0
  else if q == 1 then (if dx + 1 == dy then 2 else if dx + 1 == b && dy == 0 then 1 else 0)
  else if dx == dy then 2 else 0
private def addStep (b q dx dy dz : ℕ) : ℕ :=
  if q < 2 then (let s := dx + dy + q; if s % b == dz then (if s < b then 0 else 1) else 2) else 2
private def vpStep (q dx dy : ℕ) : ℕ :=
  if q == 0 then (if dx == 0 && dy == 0 then 0 else if dx != 0 && dy == 1 then 1 else 2)
  else if q == 1 && dy == 0 then 1 else 2
private def rawTable (Q start k b : ℕ) (step : ℕ → ℕ → ℕ) (acc : List Bool) : RawDFA :=
  (Q, start, (List.range Q).map fun q ↦ (List.range (b ^ k)).map fun u ↦ step q u, acc)
private def rawFalsum (k b : ℕ) : RawDFA := rawTable 1 0 k b (fun _ _ ↦ 0) [false]
private def rawEqVar (k b i j : ℕ) : RawDFA :=
  rawTable 2 0 k b (fun q u ↦ if q == 0 && rawCoord b u i == rawCoord b u j then 0 else 1)
    [true, false]
private def rawEqZero (k b i : ℕ) : RawDFA :=
  rawTable 2 0 k b (fun q u ↦ if q == 0 && rawCoord b u i == 0 then 0 else 1) [true, false]
private def rawEqSucc (k b i j : ℕ) : RawDFA :=
  rawTable 3 1 k b (fun q u ↦ succStep b q (rawCoord b u i) (rawCoord b u j))
    [false, false, true]
private def rawEqAdd (k b i j l : ℕ) : RawDFA :=
  rawTable 3 0 k b (fun q u ↦ addStep b q (rawCoord b u i) (rawCoord b u j) (rawCoord b u l))
    [true, false, false]
private def rawEqVal (k b i j : ℕ) : RawDFA :=
  rawTable 3 0 k b (fun q u ↦ vpStep q (rawCoord b u i) (rawCoord b u j)) [true, true, false]
private lemma rawTable_wf {Q start k b : ℕ} (hQ : 0 < Q) (hstart : start < Q) (step : ℕ → ℕ → ℕ)
    (hs : ∀ q < Q, ∀ u < b ^ k, step q u < Q) (acc : List Bool) (ha : acc.length = Q) :
    RawWF k b (rawTable Q start k b step acc) :=
  ⟨hQ, hstart, by simp [rawTable], fun r hr ↦ by
    rw [rawTable, List.mem_map] at hr; obtain ⟨q, hq, rfl⟩ := hr
    exact ⟨by simp, fun x hx ↦ by
      rw [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx
      exact hs q (List.mem_range.mp hq) u (List.mem_range.mp hu)⟩, ha⟩
private lemma rawStep_rawTable {Q start k b : ℕ} (step : ℕ → ℕ → ℕ) (acc : List Bool)
    {q u : ℕ} (hq : q < Q) (hu : u < b ^ k) :
    rawStep (rawTable Q start k b step acc).2.2.1 q u = step q u := by
  simp [rawTable, rawStep, hq, hu]

private lemma rawCompl_spec {k b : ℕ} (hb : 2 ≤ b) {R : RawDFA} (hW : RawWF k b R)
    (hZ : rawZeroInv R) :
    RawWF k b (rawCompl R) ∧ rawZeroInv (rawCompl R) ∧
      ∀ W : List (Fin k → Fin b), rawEvalBool (rawCompl R) W = !(rawEvalBool R W) := by
  have hacc : ∀ q < R.1, rawAcc (rawCompl R).2.2.2 q = !(rawAcc R.2.2.2 q) := fun q hq ↦ by
    simp [rawCompl, rawAcc, hW.2.2.2.2 ▸ hq]
  have hZ' : rawZeroInv (rawCompl R) := fun q hq ↦ by
    change rawAcc (rawCompl R).2.2.2 (rawStep R.2.2.1 q 0) = rawAcc (rawCompl R).2.2.2 q
    rw [hacc _ (rawStep_lt hW hq (Nat.pow_pos (by omega))), hacc q hq, hZ q hq]
  refine ⟨⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, by simp [rawCompl, hW.2.2.2.2]⟩, hZ', fun W ↦ ?_⟩
  have hfrom : ∀ q, rawEvalFrom (rawCompl R) q W = rawEvalFrom R q W := by
    induction W with | nil => intro _; rfl | cons d W ih => intro q; exact ih _
  rw [rawEvalBool, hfrom]; exact hacc _ (rawEvalFrom_lt hb hW hW.2.1 W)

private lemma rawProd_spec {k b : ℕ} (hb : 2 ≤ b) (op : Bool → Bool → Bool) {R₁ R₂ : RawDFA}
    (hW₁ : RawWF k b R₁) (hZ₁ : rawZeroInv R₁) (hW₂ : RawWF k b R₂) (hZ₂ : rawZeroInv R₂) :
    RawWF k b (rawProd op k b R₁ R₂) ∧ rawZeroInv (rawProd op k b R₁ R₂) ∧
      ∀ W : List (Fin k → Fin b),
        rawEvalBool (rawProd op k b R₁ R₂) W = op (rawEvalBool R₁ W) (rawEvalBool R₂ W) := by
  have hQ₁ := hW₁.1; have hQ₂ := hW₂.1
  have hpair : ∀ a < R₁.1, ∀ c < R₂.1, c + R₂.1 * a < R₁.1 * R₂.1 := fun a ha c hc ↦
    calc c + R₂.1 * a < R₂.1 + R₂.1 * a := Nat.add_lt_add_right hc _
      _ = (a + 1) * R₂.1 := by ring
      _ ≤ R₁.1 * R₂.1 := Nat.mul_le_mul_right _ ha
  have hstep : ∀ q < R₁.1 * R₂.1, ∀ u < b ^ k,
      rawStep (rawProd op k b R₁ R₂).2.2.1 q u =
        rawStep R₂.2.2.1 (q % R₂.1) u + R₂.1 * rawStep R₁.2.2.1 (q / R₂.1) u :=
    fun q hq u hu ↦ by simp [rawProd, rawStep, hq, hu]
  have hacc : ∀ q < R₁.1 * R₂.1, rawAcc (rawProd op k b R₁ R₂).2.2.2 q =
      op (rawAcc R₁.2.2.2 (q / R₂.1)) (rawAcc R₂.2.2.2 (q % R₂.1)) := fun q hq ↦ by
    simp [rawProd, rawAcc, hq]
  have hW : RawWF k b (rawProd op k b R₁ R₂) :=
    ⟨Nat.mul_pos hQ₁ hQ₂, hpair _ hW₁.2.1 _ hW₂.2.1, by simp [rawProd], fun r hr ↦ by
      rw [rawProd, List.mem_map] at hr; obtain ⟨q, hq, rfl⟩ := hr
      have hq' := List.mem_range.mp hq
      exact ⟨by simp, fun x hx ↦ by
        rw [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx
        exact hpair _ (rawStep_lt hW₁ ((Nat.div_lt_iff_lt_mul hQ₂).mpr hq')
          (List.mem_range.mp hu)) _
          (rawStep_lt hW₂ (Nat.mod_lt q hQ₂) (List.mem_range.mp hu))⟩, by simp [rawProd]⟩
  have hZ : rawZeroInv (rawProd op k b R₁ R₂) := fun q hq ↦ by
    have hq' : q < R₁.1 * R₂.1 := hq
    have hs₁ := rawStep_lt hW₁ ((Nat.div_lt_iff_lt_mul hQ₂).mpr hq') (Nat.pow_pos (by omega))
    have hs₂ := rawStep_lt hW₂ (Nat.mod_lt q hQ₂) (Nat.pow_pos (by omega))
    rw [hstep q hq' 0 (Nat.pow_pos (by omega)), hacc _ (hpair _ hs₁ _ hs₂), hacc q hq',
      Nat.add_mul_div_left _ _ hQ₂, Nat.div_eq_of_lt hs₂, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs₂, hZ₁ _ ((Nat.div_lt_iff_lt_mul hQ₂).mpr hq'), hZ₂ _ (Nat.mod_lt q hQ₂)]
  refine ⟨hW, hZ, fun W ↦ ?_⟩
  have hfrom : ∀ q₁ < R₁.1, ∀ q₂ < R₂.1,
      rawEvalFrom (rawProd op k b R₁ R₂) (q₂ + R₂.1 * q₁) W =
        rawEvalFrom R₂ q₂ W + R₂.1 * rawEvalFrom R₁ q₁ W := by
    induction W with
    | nil => intro _ _ _ _; rfl
    | cons d W ih =>
      intro q₁ hq₁ q₂ hq₂; rw [rawEvalFrom, rawEvalFrom, rawEvalFrom,
        hstep _ (hpair _ hq₁ _ hq₂) _ (idxOfTuple_lt hb d),
        Nat.add_mul_div_left _ _ hQ₂, Nat.div_eq_of_lt hq₂, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq₂]
      exact ih _ (rawStep_lt hW₁ hq₁ (idxOfTuple_lt hb d)) _
        (rawStep_lt hW₂ hq₂ (idxOfTuple_lt hb d))
  rw [rawEvalBool, show (rawProd op k b R₁ R₂).2.1 = R₂.2.1 + R₂.1 * R₁.2.1 from rfl,
    hfrom _ hW₁.2.1 _ hW₂.2.1]
  have he₁ := rawEvalFrom_lt hb hW₁ hW₁.2.1 W; have he₂ := rawEvalFrom_lt hb hW₂ hW₂.2.1 W
  rw [hacc _ (hpair _ he₁ _ he₂), Nat.add_mul_div_left _ _ hQ₂, Nat.div_eq_of_lt he₂, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he₂]; rfl

private lemma hasBit_rawStepMask {k b : ℕ} {R : RawDFA} (s : ℕ) (d : Fin k → Fin b)
    {q' : ℕ} (hq' : q' < R.1) :
    hasBit (rawStepMask k b R.1 R.2.2.1 s (idxOfTuple b d)) q' = true ↔
      ∃ q < R.1, ∃ c : Fin b,
        hasBit s q = true ∧ rawStep R.2.2.1 q (idxOfTuple b (snoc d c)) = q' := by
  rw [rawStepMask, hasBit_packPred hq']
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨q, hq, hbq, c, hc, hst⟩ ↦
      ⟨q, hq, ⟨c, hc⟩, hbq, (idxOfTuple_snoc d ⟨c, hc⟩).symm ▸ hst⟩,
    fun ⟨q, hq, c, hbq, hst⟩ ↦ ⟨q, hq, hbq, c.val, c.isLt, idxOfTuple_snoc d c ▸ hst⟩⟩

private lemma rawProj_spec {k b : ℕ} (hb : 2 ≤ b) [NeZero b] {R : RawDFA}
    (hW : RawWF (k + 1) b R) (hZ : rawZeroInv R) :
    RawWF k b (rawProj k b R) ∧ rawZeroInv (rawProj k b R) ∧
      ∀ W : List (Fin k → Fin b), rawEvalBool (rawProj k b R) W = true ↔
        ∃ x : ℕ, ∃ Wx : List (Fin (k + 1) → Fin b),
          Nat.evalTupleWord b Wx = snoc (Nat.evalTupleWord b W) x ∧ rawEvalBool R Wx = true := by
  have hstepP : ∀ s < 2 ^ R.1, ∀ u < b ^ k,
      rawStep (rawProj k b R).2.2.1 s u = rawStepMask k b R.1 R.2.2.1 s u := fun s hs u hu ↦ by
    simp [rawProj, rawStep, hs, hu]
  have hW' : RawWF k b (rawProj k b R) := ⟨Nat.pow_pos (by decide), packPred_lt _ _,
    by simp [rawProj], fun r hr ↦ by
      rw [rawProj, List.mem_map] at hr; obtain ⟨s, _, rfl⟩ := hr
      exact ⟨by simp, fun x hx ↦ by
        rw [List.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx; exact packPred_lt _ _⟩,
    by simp [rawProj]⟩
  have hacc : ∀ s < 2 ^ R.1, rawAcc (rawProj k b R).2.2.2 s = true ↔
      ∃ m : ℕ, ∃ q < R.1,
        hasBit ((fun v ↦ rawStepMask k b R.1 R.2.2.1 v 0)^[m] s) q = true ∧
          rawAcc R.2.2.2 q = true := fun s hs ↦ by
    have hiter : ∀ m, ((fun u : Fin (2 ^ R.1) ↦ ⟨rawStepMask k b R.1 R.2.2.1 u.val 0,
        packPred_lt _ _⟩)^[m] ⟨s, hs⟩).val = (fun v ↦ rawStepMask k b R.1 R.2.2.1 v 0)^[m] s :=
      fun m ↦ by induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have h1 := any_range_iterate_iff (α := Fin (2 ^ R.1))
      (fun u ↦ ⟨rawStepMask k b R.1 R.2.2.1 u.val 0, packPred_lt _ _⟩)
      (fun z ↦ (List.range R.1).any fun q ↦ hasBit z.val q && rawAcc R.2.2.2 q) ⟨s, hs⟩
    simp only [Fintype.card_fin, hiter] at h1
    rw [show rawAcc (rawProj k b R).2.2.2 s = ((List.range (2 ^ R.1)).any fun m ↦
      (List.range R.1).any fun q ↦
        hasBit ((fun v ↦ rawStepMask k b R.1 R.2.2.1 v 0)^[m] s) q && rawAcc R.2.2.2 q) by
      simp [rawProj, rawAcc, hs], h1]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  have hZ' : rawZeroInv (rawProj k b R) := fun s hs ↦ by
    have hs' : s < 2 ^ R.1 := hs
    rw [hstepP s hs' 0 (Nat.pow_pos (by omega))]; apply Bool.eq_iff_iff.mpr
    rw [hacc _ (by rw [rawStepMask]; exact packPred_lt _ _), hacc s hs']
    refine ⟨fun ⟨m, q, hq, hbq, ha⟩ ↦
      ⟨m + 1, q, hq, by rwa [Function.iterate_succ_apply], ha⟩, ?_⟩
    rintro ⟨_ | m, q, hq, hbq, ha⟩
    · have h0 : snoc (0 : Fin k → Fin b) (0 : Fin b) = 0 := funext (Fin.lastCases
        (Fin.snoc_last 0 0) fun i ↦ Fin.snoc_castSucc 0 0 i)
      have hql := rawStep_lt hW hq (Nat.pow_pos (by omega))
      have hq' := (hasBit_rawStepMask (R := R) s 0 hql).mpr
        ⟨q, hq, 0, hbq, by rw [h0, idxOfTuple_zero]⟩
      rw [idxOfTuple_zero] at hq'; exact ⟨0, rawStep R.2.2.1 q 0, hql, hq', by rwa [hZ q hq]⟩
    · exact ⟨m, q, hq, by rwa [Function.iterate_succ_apply] at hbq, ha⟩
  refine ⟨hW', hZ', fun W ↦ ?_⟩
  have hbit : ∀ (U : List (Fin k → Fin b)) (q : ℕ), q < R.1 →
      (hasBit (rawEvalFrom (rawProj k b R) (rawProj k b R).2.1 U) q = true ↔
        ∃ cs : List (Fin b), cs.length = U.length ∧
          rawEvalFrom R R.2.1 (List.zipWith snoc U cs) = q) := by
    intro U; induction U using List.reverseRecOn with
    | nil =>
      intro q hq; simp only [rawEvalFrom, rawProj, hasBit_packPred hq, beq_iff_eq]
      exact ⟨fun h ↦ ⟨[], rfl, h.symm⟩,
        fun ⟨cs, hl, he⟩ ↦ by cases cs <;> [exact he.symm; simp at hl]⟩
    | append_singleton U d ih =>
      intro q hq; rw [rawEvalFrom_append, rawEvalFrom, rawEvalFrom,
        hstepP _ (rawEvalFrom_lt hb hW' hW'.2.1 U) _ (idxOfTuple_lt hb d),
        hasBit_rawStepMask _ d hq]
      refine ⟨fun ⟨q₀, hq₀, c, hbq₀, hst⟩ ↦ ?_, fun ⟨cs, hlen, hev⟩ ↦ ?_⟩
      · obtain ⟨cs, hlen, hev⟩ := (ih q₀ hq₀).mp hbq₀
        exact ⟨cs ++ [c], by simp [hlen], by rw [List.zipWith_append (h := hlen.symm),
          List.zipWith_cons_cons, List.zipWith_nil_right, rawEvalFrom_append, rawEvalFrom,
          rawEvalFrom, hev, hst]⟩
      · have hne : cs ≠ [] := by rintro rfl; simp at hlen
        obtain ⟨cs', c, rfl⟩ := (List.eq_nil_or_concat cs).resolve_left hne
        rw [List.concat_eq_append] at hlen hev
        have hlen' : cs'.length = U.length := by simpa using hlen
        rw [List.zipWith_append (h := hlen'.symm), List.zipWith_cons_cons, List.zipWith_nil_right,
          rawEvalFrom_append, rawEvalFrom, rawEvalFrom] at hev
        exact ⟨_, rawEvalFrom_lt hb hW hW.2.1 _, c, (ih _ (rawEvalFrom_lt hb hW hW.2.1 _)).mpr
          ⟨cs', hlen', rfl⟩, hev⟩
  have hit : ∀ m, (fun v ↦ rawStepMask k b R.1 R.2.2.1 v 0)^[m]
      (rawEvalFrom (rawProj k b R) (rawProj k b R).2.1 W) =
      rawEvalFrom (rawProj k b R) (rawProj k b R).2.1 (W ++ List.replicate m 0) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', List.replicate_succ', ← List.append_assoc,
        rawEvalFrom_append, rawEvalFrom, rawEvalFrom, idxOfTuple_zero, ih,
        hstepP _ (rawEvalFrom_lt hb hW' hW'.2.1 _) 0 (Nat.pow_pos (by omega))]
  have hzip : ∀ m (cs : List (Fin b)), cs.length = W.length + m →
      Nat.evalTupleWord b (List.zipWith snoc (W ++ List.replicate m (0 : Fin k → Fin b)) cs) =
        snoc (Nat.evalTupleWord b W) (Nat.evalDigitsWord b cs) := fun m cs hlen ↦ by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Nat.evalTupleWord_def, snoc, Fin.snoc_last]
      exact congrArg (Nat.evalDigitsWord b)
        (List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp)
    · rw [snoc, Fin.snoc_castSucc]
      have hm : List.map (fun d : Fin (k + 1) → Fin b ↦ d i.castSucc)
          (List.zipWith snoc (W ++ List.replicate m (0 : Fin k → Fin b)) cs) =
          List.map (fun d : Fin k → Fin b ↦ d i) (W ++ List.replicate m 0) :=
        List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by
          simp only [List.getElem_map, List.getElem_zipWith, snoc, Fin.snoc_castSucc]
      rw [Nat.evalTupleWord_def, hm, ← Nat.evalTupleWord_def,
        Nat.evalTupleWord_append_replicate_zero]
  rw [rawEvalBool, hacc _ (rawEvalFrom_lt hb hW' hW'.2.1 W)]
  refine ⟨fun ⟨m, q, hq, hbq, ha⟩ ↦ ?_, fun ⟨x, Wx, hWx, ha⟩ ↦ ?_⟩
  · rw [hit] at hbq; obtain ⟨cs, hlen, hev⟩ := (hbit _ q hq).mp hbq
    exact ⟨_, _, hzip m cs (by simpa using hlen), by rw [rawEvalBool, hev]; exact ha⟩
  · have hxlt : x < b ^ (W.length + x) := lt_of_lt_of_le Nat.lt_two_pow_self
      ((Nat.pow_le_pow_left hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
    obtain ⟨cs, hlen, hval⟩ := Nat.exists_evalDigitsWord_eq_of_lt_pow hb hxlt
    let Wx' := List.zipWith snoc (W ++ List.replicate x (0 : Fin k → Fin b)) cs
    have hWx' : Nat.evalTupleWord b Wx' = snoc (Nat.evalTupleWord b W) x := hval ▸ hzip x cs hlen
    have hev : rawEvalBool R Wx' = true := by
      rwa [rawEvalBool_congr hb hW hZ (hWx'.trans hWx.symm)]
    exact ⟨x, rawEvalFrom R R.2.1 Wx', rawEvalFrom_lt hb hW hW.2.1 _,
      hit x ▸ (hbit _ _ (rawEvalFrom_lt hb hW hW.2.1 _)).mpr ⟨cs, by simp [hlen], rfl⟩, hev⟩

private lemma rawEqVar_spec {k b : ℕ} (hb : 2 ≤ b) (i j : Fin k) :
    RawWF k b (rawEqVar k b i.val j.val) ∧ rawZeroInv (rawEqVar k b i.val j.val) ∧
      ∀ W : List (Fin k → Fin b),
        rawEvalBool (rawEqVar k b i.val j.val) W = true ↔
          Nat.evalTupleWord b W i = Nat.evalTupleWord b W j := by
  refine ⟨rawTable_wf (by decide) (by decide) _ (fun _ _ _ _ ↦ by split_ifs <;> decide)
    [true, false] rfl, fun q hq ↦ by
    have hq' : q < 2 := hq; rw [rawEqVar, rawStep_rawTable _ _ hq' (Nat.pow_pos (by omega))]
    interval_cases q <;> simp [rawTable, rawAcc, rawCoord], fun W ↦ ?_⟩
  suffices ∀ q < 2, rawAcc (rawEqVar k b i.val j.val).2.2.2
      (rawEvalFrom (rawEqVar k b i.val j.val) q W) = true ↔
      q = 0 ∧ Nat.evalTupleWord b W i = Nat.evalTupleWord b W j by
    simpa [rawEvalBool, rawEqVar, rawTable] using this 0 (by decide)
  induction W with
  | nil => intro q hq; interval_cases q <;> simp [rawEvalFrom, rawEqVar, rawTable, rawAcc]
  | cons d W ih =>
    intro q hq
    rw [rawEvalFrom, show rawStep (rawEqVar k b i.val j.val).2.2.1 q (idxOfTuple b d) =
      if q == 0 && (d i).val == (d j).val then 0 else 1 by
        rw [rawEqVar, rawStep_rawTable _ _ hq (idxOfTuple_lt hb d),
          rawCoord_idxOfTuple hb, rawCoord_idxOfTuple hb], ih _ (by split_ifs <;> decide)]
    simp only [Nat.evalTupleWord_cons, digit_add_mul_eq_iff (by omega) (d i).2 (d j).2]
    interval_cases q
    · by_cases hd : (d i).val = (d j).val <;> simp [hd]
    · simp
private lemma rawEqZero_spec {k b : ℕ} (hb : 2 ≤ b) (i : Fin k) :
    RawWF k b (rawEqZero k b i.val) ∧ rawZeroInv (rawEqZero k b i.val) ∧
      ∀ W : List (Fin k → Fin b),
        rawEvalBool (rawEqZero k b i.val) W = true ↔ Nat.evalTupleWord b W i = 0 := by
  refine ⟨rawTable_wf (by decide) (by decide) _ (fun _ _ _ _ ↦ by split_ifs <;> decide)
    [true, false] rfl, fun q hq ↦ by
    have hq' : q < 2 := hq; rw [rawEqZero, rawStep_rawTable _ _ hq' (Nat.pow_pos (by omega))]
    interval_cases q <;> simp [rawTable, rawAcc, rawCoord], fun W ↦ ?_⟩
  suffices ∀ q < 2, rawAcc (rawEqZero k b i.val).2.2.2
      (rawEvalFrom (rawEqZero k b i.val) q W) = true ↔ q = 0 ∧ Nat.evalTupleWord b W i = 0 by
    simpa [rawEvalBool, rawEqZero, rawTable] using this 0 (by decide)
  induction W with
  | nil => intro q hq; interval_cases q <;> simp [rawEvalFrom, rawEqZero, rawTable, rawAcc]
  | cons d W ih =>
    intro q hq
    rw [rawEvalFrom, show rawStep (rawEqZero k b i.val).2.2.1 q (idxOfTuple b d) =
      if q == 0 && (d i).val == 0 then 0 else 1 by
        rw [rawEqZero, rawStep_rawTable _ _ hq (idxOfTuple_lt hb d), rawCoord_idxOfTuple hb],
      ih _ (by split_ifs <;> decide)]
    simp only [Nat.evalTupleWord_cons]
    have h0 := digit_add_mul_eq_iff (x₁ := Nat.evalTupleWord b W i) (d₂ := 0) (x₂ := 0)
      (by omega) (d i).2 (by omega)
    rw [mul_zero, add_zero] at h0; rw [h0]
    interval_cases q
    · by_cases hd : (d i).val = 0 <;> simp [hd]
    · simp
private lemma rawEqSucc_spec {k b : ℕ} (hb : 2 ≤ b) (i j : Fin k) :
    RawWF k b (rawEqSucc k b i.val j.val) ∧ rawZeroInv (rawEqSucc k b i.val j.val) ∧
      ∀ W : List (Fin k → Fin b),
        rawEvalBool (rawEqSucc k b i.val j.val) W = true ↔
          Nat.evalTupleWord b W i + 1 = Nat.evalTupleWord b W j := by
  refine ⟨rawTable_wf (by decide) (by decide) _
    (fun _ _ _ _ ↦ by dsimp [succStep]; split_ifs <;> decide) [false, false, true] rfl,
    fun q hq ↦ by
      have hq' : q < 3 := hq; rw [rawEqSucc, rawStep_rawTable _ _ hq' (Nat.pow_pos (by omega))]
      have hb1 : (1 == b) = false := beq_false_of_ne (by omega)
      interval_cases q <;> simp [rawTable, rawAcc, rawCoord, succStep, hb1], fun W ↦ ?_⟩
  suffices ∀ q < 3, rawAcc (rawEqSucc k b i.val j.val).2.2.2
      (rawEvalFrom (rawEqSucc k b i.val j.val) q W) = true ↔
      (q = 1 ∧ Nat.evalTupleWord b W i + 1 = Nat.evalTupleWord b W j) ∨
      (q = 2 ∧ Nat.evalTupleWord b W i = Nat.evalTupleWord b W j) by
    simpa [rawEvalBool, rawEqSucc, rawTable] using this 1 (by decide)
  induction W with
  | nil => intro q hq; interval_cases q <;> simp [rawEvalFrom, rawEqSucc, rawTable, rawAcc]
  | cons d W ih =>
    intro q hq; have hb0 : 0 < b := by omega
    rw [rawEvalFrom, show rawStep (rawEqSucc k b i.val j.val).2.2.1 q (idxOfTuple b d) =
      succStep b q (d i).val (d j).val by
        rw [rawEqSucc, rawStep_rawTable _ _ hq (idxOfTuple_lt hb d),
          rawCoord_idxOfTuple hb, rawCoord_idxOfTuple hb],
      ih _ (by dsimp [succStep]; split_ifs <;> decide)]
    simp only [Nat.evalTupleWord_cons]
    set X := Nat.evalTupleWord b W i; set Y := Nat.evalTupleWord b W j
    interval_cases q
    · simp [succStep]
    · by_cases h1 : (d i).val + 1 = (d j).val
      · rw [show succStep b 1 (d i).val (d j).val = 2 by simp [succStep, h1],
          show (d i).val + b * X + 1 = (d j).val + b * X by omega,
          digit_add_mul_eq_iff hb0 (d j).2 (d j).2]; simp
      · by_cases h2 : (d i).val + 1 = b ∧ (d j).val = 0
        · rw [show succStep b 1 (d i).val (d j).val = 1 by simp [succStep, h2.1, h2.2, hb0.ne'],
            show (d i).val + b * X + 1 = 0 + b * (X + 1) by nlinarith [h2.1], h2.2,
            digit_add_mul_eq_iff hb0 hb0 hb0]; simp
        · have hs : succStep b 1 (d i).val (d j).val = 0 := by
            simp only [succStep, beq_iff_eq, Bool.and_eq_true]; simp [h1, h2]
          rw [hs]; simp only [zero_ne_one, false_and, OfNat.zero_ne_ofNat, or_self, true_and,
            OfNat.one_ne_ofNat, or_false, false_iff, ne_eq]; intro heq
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt (d i).2) with hlt | heqp
          · exact h1 ((digit_add_mul_eq_iff hb0 hlt (d j).2).mp
              (by omega : ((d i).val + 1) + b * X = (d j).val + b * Y)).1
          · exact h2 ⟨heqp, ((digit_add_mul_eq_iff hb0 hb0 (d j).2).mp
              (by nlinarith [heqp] : 0 + b * (X + 1) = (d j).val + b * Y)).1.symm⟩
    · rw [digit_add_mul_eq_iff hb0 (d i).2 (d j).2]
      by_cases hd : (d i).val = (d j).val <;> simp [succStep, hd]

private lemma rawEqAdd_spec {k b : ℕ} (hb : 2 ≤ b) (i j l : Fin k) :
    RawWF k b (rawEqAdd k b i.val j.val l.val) ∧ rawZeroInv (rawEqAdd k b i.val j.val l.val) ∧
      ∀ W : List (Fin k → Fin b),
        rawEvalBool (rawEqAdd k b i.val j.val l.val) W = true ↔
          Nat.evalTupleWord b W i + Nat.evalTupleWord b W j = Nat.evalTupleWord b W l := by
  refine ⟨rawTable_wf (by decide) (by decide) _
    (fun _ _ _ _ ↦ by dsimp [addStep]; split_ifs <;> decide) [true, false, false] rfl,
    fun q hq ↦ by
      have hq' : q < 3 := hq; rw [rawEqAdd, rawStep_rawTable _ _ hq' (Nat.pow_pos (by omega))]
      interval_cases q <;> simp [rawTable, rawAcc, rawCoord, addStep, Nat.mod_eq_of_lt hb,
        show 0 < b by omega], fun W ↦ ?_⟩
  suffices ∀ q < 3, rawAcc (rawEqAdd k b i.val j.val l.val).2.2.2
      (rawEvalFrom (rawEqAdd k b i.val j.val l.val) q W) = true ↔
      q < 2 ∧ Nat.evalTupleWord b W i + Nat.evalTupleWord b W j + q = Nat.evalTupleWord b W l by
    simpa [rawEvalBool, rawEqAdd, rawTable] using this 0 (by decide)
  induction W with
  | nil => intro q hq; interval_cases q <;> simp [rawEvalFrom, rawEqAdd, rawTable, rawAcc]
  | cons d W ih =>
    intro q hq
    have hst : rawStep (rawEqAdd k b i.val j.val l.val).2.2.1 q (idxOfTuple b d) =
        addStep b q (d i).val (d j).val (d l).val := by
      rw [rawEqAdd, rawStep_rawTable _ _ hq (idxOfTuple_lt hb d),
        rawCoord_idxOfTuple hb, rawCoord_idxOfTuple hb, rawCoord_idxOfTuple hb]
    rw [rawEvalFrom, hst, ih _ (by dsimp [addStep]; split_ifs <;> decide)]
    simp only [Nat.evalTupleWord_cons]
    have hrew : ((d i).val + b * Nat.evalTupleWord b W i) +
        ((d j).val + b * Nat.evalTupleWord b W j) + q =
        ((d i).val + (d j).val + q) % b + b * (Nat.evalTupleWord b W i +
          Nat.evalTupleWord b W j + ((d i).val + (d j).val + q) / b) := by
      have hm := Nat.mod_add_div ((d i).val + (d j).val + q) b
      rw [Nat.mul_add, Nat.mul_add]; omega
    rw [hrew, digit_add_mul_eq_iff (by omega) (Nat.mod_lt _ (by omega)) (d l).2]
    have hdiv : q < 2 → ((d i).val + (d j).val + q) / b =
        if (d i).val + (d j).val + q < b then 0 else 1 := fun hq2 ↦ by
      have hs2 : (d i).val + (d j).val + q < 2 * b := by have := (d i).2; have := (d j).2; omega
      split_ifs with hlt
      · exact Nat.div_eq_of_lt hlt
      · exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hs2))
          (Nat.div_pos (Nat.le_of_not_lt hlt) (by omega))
    by_cases hq2 : q < 2
    · rw [hdiv hq2]; dsimp [addStep]
      by_cases hm : ((d i).val + (d j).val + q) % b = (d l).val <;> simp [hq2, hm]
      split_ifs <;> simp
    · simp [addStep, hq2]

private lemma rawEqVal_spec {k b : ℕ} (hb : 2 ≤ b) (i j : Fin k) :
    RawWF k b (rawEqVal k b i.val j.val) ∧ rawZeroInv (rawEqVal k b i.val j.val) ∧
      ∀ W : List (Fin k → Fin b),
        rawEvalBool (rawEqVal k b i.val j.val) W = true ↔
          Nat.powVal b (Nat.evalTupleWord b W i) = Nat.evalTupleWord b W j := by
  refine ⟨rawTable_wf (by decide) (by decide) _
    (fun _ _ _ _ ↦ by dsimp [vpStep]; split_ifs <;> decide) [true, true, false] rfl,
    fun q hq ↦ by
      have hq' : q < 3 := hq; rw [rawEqVal, rawStep_rawTable _ _ hq' (Nat.pow_pos (by omega))]
      interval_cases q <;> simp [rawTable, rawAcc, rawCoord, vpStep], fun W ↦ ?_⟩
  suffices ∀ q < 3, rawAcc (rawEqVal k b i.val j.val).2.2.2
      (rawEvalFrom (rawEqVal k b i.val j.val) q W) = true ↔
      (q = 0 ∧ Nat.powVal b (Nat.evalTupleWord b W i) = Nat.evalTupleWord b W j) ∨
      (q = 1 ∧ Nat.evalTupleWord b W j = 0) by
    simpa [rawEvalBool, rawEqVal, rawTable] using this 0 (by decide)
  induction W with
  | nil => intro q hq; interval_cases q <;> simp [rawEvalFrom, rawEqVal, rawTable, rawAcc]
  | cons d W ih =>
    intro q hq; have hb0 : 0 < b := by omega
    rw [rawEvalFrom, show rawStep (rawEqVal k b i.val j.val).2.2.1 q (idxOfTuple b d) =
      vpStep q (d i).val (d j).val by
        rw [rawEqVal, rawStep_rawTable _ _ hq (idxOfTuple_lt hb d),
          rawCoord_idxOfTuple hb, rawCoord_idxOfTuple hb],
      ih _ (by dsimp [vpStep]; split_ifs <;> decide)]
    simp only [Nat.evalTupleWord_cons]
    set X := Nat.evalTupleWord b W i; set Y := Nat.evalTupleWord b W j
    have hY0 : (d j).val + b * Y = 0 ↔ (d j).val = 0 ∧ Y = 0 := by
      simpa using digit_add_mul_eq_iff (d₂ := 0) (x₂ := 0) hb0 (d j).2 hb0
    interval_cases q
    · by_cases hdx : (d i).val = 0
      · have hbp : Nat.powVal b (0 + b * X) = 0 + b * Nat.powVal b X := by
          rw [zero_add, zero_add, Nat.powVal_mul_left hb]
        by_cases hdy : (d j).val = 0
        · simp only [vpStep, hdx, hdy, beq_self_eq_true, Bool.and_self, ↓reduceIte, true_and,
            Nat.zero_ne_one, false_and, or_false]
          rw [hbp, digit_add_mul_eq_iff hb0 hb0 hb0]; simp
        · rw [(show vpStep 0 (d i).val (d j).val = 2 by simp [vpStep, hdx, hdy])]
          simp only [OfNat.ofNat_ne_zero, false_and, OfNat.ofNat_ne_one, or_self,
            true_and, zero_ne_one, Nat.add_eq_zero_iff, mul_eq_zero, or_false, false_iff, ne_eq]
          exact fun heq ↦ hdy ((digit_add_mul_eq_iff hb0 hb0 (d j).2).mp (hbp ▸ hdx ▸ heq)).1.symm
      · have hbp : Nat.powVal b ((d i).val + b * X) = 1 + b * 0 := by
          rw [add_comm (d i).val, Nat.powVal_mul_add_of_lt hb X (Nat.pos_of_ne_zero hdx) (d i).2]
          simp
        rw [hbp, (digit_add_mul_eq_iff hb0 hb (d j).2).trans
          (by tauto : (1 = (d j).val ∧ 0 = Y) ↔ (d j).val = 1 ∧ Y = 0)]
        by_cases hdy1 : (d j).val = 1 <;> simp [vpStep, hdx, hdy1]
    · rw [hY0]; by_cases hdy0 : (d j).val = 0 <;> simp [vpStep, hdy0]
    · simp [vpStep]

/-! ### 4. Raw Recursive Term and Formula Compilers -/

private def termSubargs (p : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  let k := p.1; let c := p.2.2; let body := c.unpair.2
  if c.unpair.1 == 1 then
    let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    if body.unpair.1 == 1 then
      match args with | [t₀] => if t₀ < c then [(k + 1, k, t₀)] else [] | _ => []
    else if body.unpair.1 == 2 then
      match args with
      | [t₀, t₁] => if t₀ < c && t₁ < c then [(k + 2, k, t₀), (k + 2, k + 1, t₁)] else []
      | _ => []
    else []
  else []
private lemma termSubargs_lt (p q : ℕ × ℕ × ℕ) (hq : q ∈ termSubargs p) : q.2.2 < p.2.2 := by
  unfold termSubargs at hq; dsimp only at hq
  rcases hargs : Denumerable.ofNat (List ℕ) p.2.2.unpair.2.unpair.2.unpair.2 with
    _ | ⟨a, _ | ⟨b', _ | _⟩⟩ <;> simp only [hargs] at hq
  all_goals split_ifs at hq <;> simp only [List.not_mem_nil, List.mem_cons, or_false,
    Bool.and_eq_true, decide_eq_true_eq] at *
  · rcases hq with rfl; exact ‹_›
  · rcases hq with rfl | rfl <;> tauto
private noncomputable def termCombine (b : ℕ) (p : ℕ × ℕ × ℕ) (res : List RawDFA) : RawDFA :=
  let k := p.1; let out := p.2.1; let c := p.2.2; let body := c.unpair.2
  if c.unpair.1 == 0 then rawEqVar k b (body / 2) out
  else if c.unpair.1 == 1 then
    if body.unpair.1 == 0 then rawEqZero k b out
    else if body.unpair.1 == 1 then
      if body.unpair.2.unpair.1 == 1 then
        rawProj k b (rawProd (· && ·) (k + 1) b (res[0]?.getD (rawFalsum 0 b))
          (rawEqSucc (k + 1) b k out))
      else if body.unpair.2.unpair.1 == 3 then
        rawProj k b (rawProd (· && ·) (k + 1) b (res[0]?.getD (rawFalsum 0 b))
          (rawEqVal (k + 1) b k out))
      else rawFalsum k b
    else if body.unpair.1 == 2 then
      rawProj k b (rawProj (k + 1) b (rawProd (· && ·) (k + 2) b
        (rawProd (· && ·) (k + 2) b (res[0]?.getD (rawFalsum 0 b)) (res[1]?.getD (rawFalsum 0 b)))
        (rawEqAdd (k + 2) b k (k + 1) out)))
    else rawFalsum k b
  else rawFalsum k b
private noncomputable def compileTermRaw (b : ℕ) (p : ℕ × ℕ × ℕ) : RawDFA :=
  termCombine b p ((termSubargs p).attach.map fun ⟨q, _hq⟩ ↦ compileTermRaw b q)
termination_by p.2.2
decreasing_by exact termSubargs_lt p q _hq
private lemma compileTermRaw_eq (b : ℕ) (p : ℕ × ℕ × ℕ) :
    compileTermRaw b p = termCombine b p ((termSubargs p).map (compileTermRaw b)) := by
  rw [compileTermRaw]
  change termCombine b p ((termSubargs p).attach.map (compileTermRaw b ∘ Subtype.val)) = _
  rw [← List.map_map, List.attach_map_subtype_val]
private def formSubargs (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  let k := p.1; let c := p.2; let body := c.unpair.2
  if c.unpair.1 == 3 then
    if body.unpair.1 < c && body.unpair.2 < c then [(k, body.unpair.1), (k, body.unpair.2)]
    else []
  else if c.unpair.1 == 4 then if body < c then [(k + 1, body)] else [] else []
private lemma formSubargs_lt (p q : ℕ × ℕ) (hq : q ∈ formSubargs p) : q.2 < p.2 := by
  unfold formSubargs at hq; dsimp only at hq
  split_ifs at hq with h1 h2 h3 h4
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    rcases List.mem_cons.mp hq with rfl | hq2
    · exact h2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2; subst hq2; exact h2.2
  · simp at hq
  · simp only [List.mem_singleton] at hq; subst hq; exact h4
  · simp at hq
  · simp at hq
private noncomputable def formCombine (b : ℕ) (p : ℕ × ℕ) (res : List RawDFA) : RawDFA :=
  let k := p.1; let c := p.2; let body := c.unpair.2
  if c.unpair.1 == 0 then rawFalsum k b
  else if c.unpair.1 == 1 then
    rawProj k b (rawProd (· && ·) (k + 1) b
      (compileTermRaw b (k + 1, k, body.unpair.1)) (compileTermRaw b (k + 1, k, body.unpair.2)))
  else if c.unpair.1 == 3 then
    rawProd (· || ·) k b (rawCompl (res[0]?.getD (rawFalsum 0 b))) (res[1]?.getD (rawFalsum 0 b))
  else if c.unpair.1 == 4 then
    rawCompl (rawProj k b (rawCompl (res[0]?.getD (rawFalsum 0 b))))
  else rawFalsum k b
private noncomputable def compileFormulaRaw (b : ℕ) (p : ℕ × ℕ) : RawDFA :=
  formCombine b p ((formSubargs p).attach.map fun ⟨q, _hq⟩ ↦ compileFormulaRaw b q)
termination_by p.2
decreasing_by exact formSubargs_lt p q _hq
private lemma snoc_castLE {k m : ℕ} (f : Fin k → ℕ) (x : ℕ) (hm : m ≤ k) :
    snoc f x ∘ Fin.castLE (hm.trans (Nat.le_succ k)) = f ∘ Fin.castLE hm :=
  funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ ℕ) x f (Fin.castLE hm j)

private lemma compileUnaryTerm_spec {b m k : ℕ} (hb : 2 ≤ b) [NeZero b] (hm : m ≤ k) (out : Fin k)
    (t₀ : Language.buchi.Term (Empty ⊕ Fin m)) (op : ℕ → ℕ) (Rop : RawDFA)
    (h₀ : RawWF (k + 1) b (compileTermRaw b (k + 1, k, encodeTerm t₀)) ∧
      rawZeroInv (compileTermRaw b (k + 1, k, encodeTerm t₀)) ∧
      ∀ W : List (Fin (k + 1) → Fin b),
        rawEvalBool (compileTermRaw b (k + 1, k, encodeTerm t₀)) W = true ↔
          @Term.realize Language.buchi ℕ (buchiStructureNat b) _
            (Sum.elim Empty.elim (Nat.evalTupleWord b W ∘ Fin.castLE (hm.trans (Nat.le_succ k))))
            t₀ = Nat.evalTupleWord b W (Fin.last k))
    (hop : RawWF (k + 1) b Rop ∧ rawZeroInv Rop ∧
      ∀ W : List (Fin (k + 1) → Fin b),
        rawEvalBool Rop W = true ↔
          op (Nat.evalTupleWord b W (Fin.last k)) = Nat.evalTupleWord b W out.castSucc) :
    let R := rawProj k b (rawProd (· && ·) (k + 1) b
      (compileTermRaw b (k + 1, k, encodeTerm t₀)) Rop)
    RawWF k b R ∧ rawZeroInv R ∧ ∀ W : List (Fin k → Fin b), rawEvalBool R W = true ↔
      op (@Term.realize Language.buchi ℕ (buchiStructureNat b) _
        (Sum.elim Empty.elim (Nat.evalTupleWord b W ∘ Fin.castLE hm)) t₀) =
        Nat.evalTupleWord b W out := by
  obtain ⟨hW₀, hZ₀, hev₀⟩ := h₀; obtain ⟨hWo, hZo, hevo⟩ := hop
  obtain ⟨hWp, hZp, hevp⟩ := rawProd_spec hb (· && ·) hW₀ hZ₀ hWo hZo
  obtain ⟨hWr, hZr, hevr⟩ := rawProj_spec hb hWp hZp
  refine ⟨hWr, hZr, fun W ↦ ?_⟩
  rw [hevr]; simp only [hevp, Bool.and_eq_true, hev₀, hevo]
  refine ⟨fun ⟨x, Wx, hWx, ht, hv⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hc : Nat.evalTupleWord b Wx ∘ Fin.castLE (hm.trans (Nat.le_succ k)) =
        Nat.evalTupleWord b W ∘ Fin.castLE hm := by rw [hWx]; exact snoc_castLE _ _ hm
    have hlast : Nat.evalTupleWord b Wx (Fin.last k) = x := by simp [hWx, snoc]
    have hout : Nat.evalTupleWord b Wx out.castSucc = Nat.evalTupleWord b W out := by
      simp [hWx, snoc]
    rw [hc, hlast] at ht; rw [hlast, hout] at hv; rw [ht]; exact hv
  · let x := @Term.realize Language.buchi ℕ (buchiStructureNat b) _
      (Sum.elim Empty.elim (Nat.evalTupleWord b W ∘ Fin.castLE hm)) t₀
    obtain ⟨Wx, hWx⟩ := Nat.exists_evalTupleWord_eq hb (snoc (Nat.evalTupleWord b W) x)
    refine ⟨x, Wx, hWx, by rw [hWx, snoc_castLE _ x hm]; simp [snoc, x],
      by rw [hWx]; simp [snoc, x, h]⟩

private lemma compileTermRaw_spec {b m : ℕ} (hb : 2 ≤ b) [NeZero b]
    (t : Language.buchi.Term (Empty ⊕ Fin m)) :
    ∀ {k : ℕ} (hm : m ≤ k) (out : Fin k),
      RawWF k b (compileTermRaw b (k, out.val, encodeTerm t)) ∧
      rawZeroInv (compileTermRaw b (k, out.val, encodeTerm t)) ∧
      ∀ W : List (Fin k → Fin b),
        rawEvalBool (compileTermRaw b (k, out.val, encodeTerm t)) W = true ↔
          @Term.realize Language.buchi ℕ (buchiStructureNat b) _
            (Sum.elim Empty.elim (Nat.evalTupleWord b W ∘ Fin.castLE hm)) t =
            Nat.evalTupleWord b W out := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    intro k hm out
    have hdiv : (2 * Encodable.encode i + 1) / 2 = i.val := by
      change (2 * i.val + 1) / 2 = i.val; omega
    have heq : compileTermRaw b (k, out.val, encodeTerm (Term.var (Sum.inr i) :
        Language.buchi.Term (Empty ⊕ Fin m))) = rawEqVar k b (Fin.castLE hm i).val out.val := by
      rw [compileTermRaw_eq]; simp [termCombine, encodeTerm_var, varCode_def, hdiv]
    rw [heq]; exact rawEqVar_spec hb (Fin.castLE hm i) out
  | @func n f ts ih =>
    intro k hm out; cases f with
    | zero =>
      have heq : compileTermRaw b (k, out.val, encodeTerm (Term.func zeroFunc ts)) =
          rawEqZero k b out.val := by
        rw [compileTermRaw_eq]; simp [termCombine, encodeTerm_func, funcCode_def]
      change RawWF k b (compileTermRaw b (k, out.val, encodeTerm (Term.func zeroFunc ts))) ∧ _
      rw [heq]; obtain ⟨hW, hZ, hev⟩ := rawEqZero_spec hb out
      exact ⟨hW, hZ, fun W ↦ (hev W).trans eq_comm⟩
    | succ =>
      have hsub : termSubargs (k, out.val, encodeTerm (Term.func succFunc ts)) =
          [(k + 1, k, encodeTerm (ts 0))] := by
        have hlt0 : encodeTerm (ts 0) < encodeTerm (Term.func succFunc ts) :=
          lt_funcCode_of_mem (List.mem_ofFn.mpr ⟨0, rfl⟩)
        simp only [termSubargs, encodeTerm_func, funcCode_def, Nat.unpair_pair,
          Denumerable.ofNat_encode, List.ofFn_succ, Fin.isValue, List.ofFn_zero, BEq.rfl,
          ↓reduceIte] at hlt0 ⊢
        exact ite_eq_left_iff.mpr fun h ↦ absurd hlt0 h
      have heq : compileTermRaw b (k, out.val, encodeTerm (Term.func succFunc ts)) =
          rawProj k b (rawProd (· && ·) (k + 1) b (compileTermRaw b (k + 1, k, encodeTerm (ts 0)))
            (rawEqSucc (k + 1) b k out.val)) := by
        rw [compileTermRaw_eq, hsub]; dsimp only [List.map, termCombine]
        rw [encodeTerm_func, funcCode_def, Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair]
        simp only [encodeFunc_buchiSucc, BEq.rfl, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
          List.getElem?_cons_zero, Option.getD_some]
      change RawWF k b (compileTermRaw b (k, out.val, encodeTerm (Term.func succFunc ts))) ∧ _
      rw [heq]
      exact compileUnaryTerm_spec hb hm out (ts 0) (· + 1) (rawEqSucc (k + 1) b k out.val)
        (ih 0 (hm.trans (Nat.le_succ k)) (Fin.last k))
        (rawEqSucc_spec (k := k + 1) hb (Fin.last k) out.castSucc)
    | vp =>
      have hsub : termSubargs (k, out.val, encodeTerm (Term.func vpFunc ts)) =
          [(k + 1, k, encodeTerm (ts 0))] := by
        have hlt0 : encodeTerm (ts 0) < encodeTerm (Term.func vpFunc ts) :=
          lt_funcCode_of_mem (List.mem_ofFn.mpr ⟨0, rfl⟩)
        simp only [termSubargs, encodeTerm_func, funcCode_def, Nat.unpair_pair,
          Denumerable.ofNat_encode, List.ofFn_succ, Fin.isValue, List.ofFn_zero, BEq.rfl,
          ↓reduceIte] at hlt0 ⊢
        exact ite_eq_left_iff.mpr fun h ↦ absurd hlt0 h
      have heq : compileTermRaw b (k, out.val, encodeTerm (Term.func vpFunc ts)) =
          rawProj k b (rawProd (· && ·) (k + 1) b (compileTermRaw b (k + 1, k, encodeTerm (ts 0)))
            (rawEqVal (k + 1) b k out.val)) := by
        rw [compileTermRaw_eq, hsub]; dsimp only [List.map, termCombine]
        rw [encodeTerm_func, funcCode_def, Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair]
        simp only [encodeFunc_buchiVp, BEq.rfl, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
          List.getElem?_cons_zero, Option.getD_some]
      change RawWF k b (compileTermRaw b (k, out.val, encodeTerm (Term.func vpFunc ts))) ∧ _
      rw [heq]
      exact compileUnaryTerm_spec hb hm out (ts 0) (Nat.powVal b) (rawEqVal (k + 1) b k out.val)
        (ih 0 (hm.trans (Nat.le_succ k)) (Fin.last k))
        (rawEqVal_spec (k := k + 1) hb (Fin.last k) out.castSucc)
    | add =>
      have hsub : termSubargs (k, out.val, encodeTerm (Term.func addFunc ts)) =
          [(k + 2, k, encodeTerm (ts 0)), (k + 2, k + 1, encodeTerm (ts 1))] := by
        have hlt0 : encodeTerm (ts 0) < encodeTerm (Term.func addFunc ts) :=
          lt_funcCode_of_mem (List.mem_ofFn.mpr ⟨0, rfl⟩)
        have hlt1 : encodeTerm (ts 1) < encodeTerm (Term.func addFunc ts) :=
          lt_funcCode_of_mem (List.mem_ofFn.mpr ⟨1, rfl⟩)
        simp only [termSubargs, encodeTerm_func, funcCode_def, Nat.unpair_pair,
          Denumerable.ofNat_encode, List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one,
          List.ofFn_zero, BEq.rfl, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at hlt0 hlt1 ⊢
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlt0, hlt1⟩ h
      have heq : compileTermRaw b (k, out.val, encodeTerm (Term.func addFunc ts)) =
          rawProj k b (rawProj (k + 1) b (rawProd (· && ·) (k + 2) b
            (rawProd (· && ·) (k + 2) b (compileTermRaw b (k + 2, k, encodeTerm (ts 0)))
              (compileTermRaw b (k + 2, k + 1, encodeTerm (ts 1))))
            (rawEqAdd (k + 2) b k (k + 1) out.val))) := by
        rw [compileTermRaw_eq, hsub]; dsimp only [List.map, termCombine]
        rw [encodeTerm_func, funcCode_def, Nat.unpair_pair, Nat.unpair_pair]
        simp only [BEq.rfl, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      change RawWF k b (compileTermRaw b (k, out.val, encodeTerm (Term.func addFunc ts))) ∧ _
      rw [heq]; have hm2 : m ≤ k + 2 := hm.trans (Nat.le_add_right k 2)
      let u₀ : Fin (k + 2) := (Fin.last k).castSucc; let u₁ : Fin (k + 2) := Fin.last (k + 1)
      have h₀ := ih 0 hm2 u₀; have h₁ := ih 1 hm2 u₁
      have ha := rawEqAdd_spec (k := k + 2) hb u₀ u₁ out.castSucc.castSucc
      simp only [u₀, u₁, Fin.val_castSucc, Fin.val_last] at h₀ h₁ ha
      obtain ⟨hW₀, hZ₀, hev₀⟩ := h₀; obtain ⟨hW₁, hZ₁, hev₁⟩ := h₁; obtain ⟨hWa, hZa, heva⟩ := ha
      obtain ⟨hW12, hZ12, hev12⟩ := rawProd_spec hb (· && ·) hW₀ hZ₀ hW₁ hZ₁
      obtain ⟨hWM, hZM, hevM⟩ := rawProd_spec hb (· && ·) hW12 hZ12 hWa hZa
      obtain ⟨hWP₁, hZP₁, hevP₁⟩ := rawProj_spec hb hWM hZM
      obtain ⟨hWP₂, hZP₂, hevP₂⟩ := rawProj_spec hb hWP₁ hZP₁
      refine ⟨hWP₂, hZP₂, fun W ↦ ?_⟩; rw [hevP₂]
      refine ⟨fun ⟨x₀, W₁, hW₁, hp₁⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨x₁, W₂, hW₂, hm'⟩ := (hevP₁ W₁).mp hp₁
        rw [hevM, Bool.and_eq_true, hev12, Bool.and_eq_true, hev₀, hev₁, heva] at hm'
        rcases hm' with ⟨⟨ht₀, ht₁⟩, hadd⟩
        have hc : Nat.evalTupleWord b W₂ ∘ Fin.castLE hm2 =
            Nat.evalTupleWord b W ∘ Fin.castLE hm := by
          rw [hW₂, snoc_castLE _ _ (hm.trans (Nat.le_succ k)), hW₁, snoc_castLE]
        have hu₀ : Nat.evalTupleWord b W₂ u₀ = x₀ := by simp [u₀, hW₂, hW₁, snoc]
        have hu₁ : Nat.evalTupleWord b W₂ u₁ = x₁ := by simp [u₁, hW₂, snoc]
        have hout : Nat.evalTupleWord b W₂ out.castSucc.castSucc = Nat.evalTupleWord b W out := by
          simp [hW₂, hW₁, snoc]
        rw [hc, hu₀] at ht₀; rw [hc, hu₁] at ht₁; rw [hu₀, hu₁, hout] at hadd
        change @Term.realize Language.buchi ℕ (buchiStructureNat b) _
          (Sum.elim Empty.elim (Nat.evalTupleWord b W ∘ Fin.castLE hm)) (ts 0) +
          @Term.realize Language.buchi ℕ (buchiStructureNat b) _
          (Sum.elim Empty.elim (Nat.evalTupleWord b W ∘ Fin.castLE hm)) (ts 1) = _
        rw [ht₀, ht₁]; exact hadd
      · let x₀ := @Term.realize Language.buchi ℕ (buchiStructureNat b) _
          (Sum.elim Empty.elim (Nat.evalTupleWord b W ∘ Fin.castLE hm)) (ts 0)
        let x₁ := @Term.realize Language.buchi ℕ (buchiStructureNat b) _
          (Sum.elim Empty.elim (Nat.evalTupleWord b W ∘ Fin.castLE hm)) (ts 1)
        obtain ⟨W₁, hW₁⟩ := Nat.exists_evalTupleWord_eq hb (snoc (Nat.evalTupleWord b W) x₀)
        obtain ⟨W₂, hW₂⟩ := Nat.exists_evalTupleWord_eq hb
          (snoc (snoc (Nat.evalTupleWord b W) x₀) x₁)
        refine ⟨x₀, W₁, hW₁, (hevP₁ W₁).mpr ⟨x₁, W₂, hW₁ ▸ hW₂, ?_⟩⟩
        rw [hevM, Bool.and_eq_true, hev12, Bool.and_eq_true, hev₀, hev₁, heva, hW₂]
        have hc : snoc (snoc (Nat.evalTupleWord b W) x₀) x₁ ∘ Fin.castLE hm2 =
            Nat.evalTupleWord b W ∘ Fin.castLE hm :=
          (snoc_castLE _ _ (hm.trans (Nat.le_succ k))).trans (snoc_castLE _ _ hm)
        have hadd : @Term.realize Language.buchi ℕ (buchiStructureNat b) _
            (Sum.elim Empty.elim (Nat.evalTupleWord b W ∘ Fin.castLE hm))
            (Term.func addFunc ts) = x₀ + x₁ := rfl
        rw [hc]; rw [hadd] at h
        exact ⟨⟨by simp [x₀, snoc], by simp [x₁, snoc]⟩, by simpa [x₀, x₁, snoc] using h⟩

private lemma compileFormulaRaw_spec {b k : ℕ} (hb : 2 ≤ b) [NeZero b]
    (φ : Language.buchi.BoundedFormula Empty k) :
    RawWF k b (compileFormulaRaw b (k, encodeBoundedFormula φ)) ∧
    rawZeroInv (compileFormulaRaw b (k, encodeBoundedFormula φ)) ∧
    ∀ W : List (Fin k → Fin b),
      rawEvalBool (compileFormulaRaw b (k, encodeBoundedFormula φ)) W = true ↔
        @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat b) Empty k φ Empty.elim
          (Nat.evalTupleWord b W) := by
  let _ : Language.buchi.Structure ℕ := buchiStructureNat b
  induction φ with
  | @falsum k' =>
    rw [(show compileFormulaRaw b (k', encodeBoundedFormula
        (BoundedFormula.falsum : Language.buchi.BoundedFormula Empty k')) = rawFalsum k' b by
      rw [compileFormulaRaw]; simp [formCombine, falsumCode_def])]
    have hW : RawWF k' b (rawFalsum k' b) := rawTable_wf (by decide) (by decide)
      (fun _ _ ↦ 0) (fun _ _ _ _ ↦ by decide) [false] rfl
    refine ⟨hW, fun q hq ↦ by
      have hq' : q < 1 := hq; interval_cases q
      rw [rawFalsum, rawStep_rawTable _ _ (by decide) (Nat.pow_pos (by omega))], fun W ↦ ?_⟩
    rw [rawEvalBool, show (rawFalsum k' b).2.1 = 0 from rfl,
      Nat.lt_one_iff.mp (rawEvalFrom_lt hb hW Nat.zero_lt_one W)]
    simp [rawFalsum, rawTable, rawAcc, BoundedFormula.Realize]
  | @equal k' t₁ t₂ =>
    rw [(show compileFormulaRaw b (k', encodeBoundedFormula (BoundedFormula.equal t₁ t₂)) =
        rawProj k' b (rawProd (· && ·) (k' + 1) b (compileTermRaw b (k' + 1, k', encodeTerm t₁))
          (compileTermRaw b (k' + 1, k', encodeTerm t₂))) by
      rw [compileFormulaRaw]; simp [formCombine, equalCode_def])]
    obtain ⟨hW₁, hZ₁, hev₁⟩ := compileTermRaw_spec hb t₁ (Nat.le_succ k') (Fin.last k')
    obtain ⟨hW₂, hZ₂, hev₂⟩ := compileTermRaw_spec hb t₂ (Nat.le_succ k') (Fin.last k')
    obtain ⟨hWp, hZp, hevp⟩ := rawProd_spec hb (· && ·) hW₁ hZ₁ hW₂ hZ₂
    obtain ⟨hWr, hZr, hevr⟩ := rawProj_spec hb hWp hZp
    refine ⟨hWr, hZr, fun W ↦ ?_⟩
    change rawEvalBool (rawProj k' b (rawProd (· && ·) (k' + 1) b
      (compileTermRaw b (k' + 1, (Fin.last k').val, encodeTerm t₁))
      (compileTermRaw b (k' + 1, (Fin.last k').val, encodeTerm t₂)))) W = true ↔ _
    rw [hevr]; change _ ↔ Term.realize _ t₁ = Term.realize _ t₂
    simp only [hevp, Bool.and_eq_true, hev₁, hev₂]
    refine ⟨fun ⟨y, Wy, hWy, h1, h2⟩ ↦ ?_, fun heq' ↦ ?_⟩
    · have hc : Nat.evalTupleWord b Wy ∘ Fin.castLE (Nat.le_succ k') = Nat.evalTupleWord b W := by
        rw [hWy]; simpa using snoc_castLE (Nat.evalTupleWord b W) y (le_refl k')
      rw [hc] at h1 h2; exact h1.trans h2.symm
    · let y := @Term.realize Language.buchi ℕ (buchiStructureNat b) _
        (Sum.elim Empty.elim (Nat.evalTupleWord b W)) t₁
      obtain ⟨Wy, hWy⟩ := Nat.exists_evalTupleWord_eq hb (snoc (Nat.evalTupleWord b W) y)
      have hc : snoc (Nat.evalTupleWord b W) y ∘ Fin.castLE (Nat.le_succ k') =
          Nat.evalTupleWord b W := by simpa using snoc_castLE _ y (le_refl k')
      refine ⟨y, Wy, hWy, by rw [hWy, hc]; simp [snoc, y], by rw [hWy, hc]; simp [snoc, y, heq']⟩
  | rel R _ => exact R.elim
  | @imp k' φ₁ φ₂ ih₁ ih₂ =>
    have h1 := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h2 := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    rw [impCode_def] at h1 h2
    rw [(show compileFormulaRaw b (k', encodeBoundedFormula (φ₁.imp φ₂)) =
        rawProd (· || ·) k' b (rawCompl (compileFormulaRaw b (k', encodeBoundedFormula φ₁)))
          (compileFormulaRaw b (k', encodeBoundedFormula φ₂)) by
      rw [compileFormulaRaw]
      simp [formSubargs, formCombine, encodeBoundedFormula_imp, impCode_def, h1, h2])]
    obtain ⟨hW₁, hZ₁, hev₁⟩ := ih₁; obtain ⟨hW₂, hZ₂, hev₂⟩ := ih₂
    obtain ⟨hWc, hZc, hevc⟩ := rawCompl_spec hb hW₁ hZ₁
    obtain ⟨hWp, hZp, hevp⟩ := rawProd_spec hb (· || ·) hWc hZc hW₂ hZ₂
    refine ⟨hWp, hZp, fun W ↦ ?_⟩
    rw [hevp, Bool.or_eq_true, hevc, Bool.not_eq_true', BoundedFormula.realize_imp, ← hev₁,
      ← hev₂]
    cases rawEvalBool (compileFormulaRaw b (k', encodeBoundedFormula φ₁)) W <;>
      cases rawEvalBool (compileFormulaRaw b (k', encodeBoundedFormula φ₂)) W <;> simp
  | @all k' φ ih =>
    have h1 := lt_allCode (encodeBoundedFormula φ); rw [allCode_def] at h1
    rw [(show compileFormulaRaw b (k', encodeBoundedFormula φ.all) = rawCompl (rawProj k' b
        (rawCompl (compileFormulaRaw b (k' + 1, encodeBoundedFormula φ)))) by
      rw [compileFormulaRaw]
      simp [formSubargs, formCombine, encodeBoundedFormula_all, allCode_def, h1])]
    obtain ⟨hW₀, hZ₀, hev₀⟩ := ih; obtain ⟨hWc, hZc, hevc⟩ := rawCompl_spec hb hW₀ hZ₀
    obtain ⟨hWp, hZp, hevp⟩ := rawProj_spec hb hWc hZc
    obtain ⟨hWr, hZr, hevr⟩ := rawCompl_spec hb hWp hZp
    refine ⟨hWr, hZr, fun W ↦ ?_⟩
    rw [hevr, Bool.not_eq_true', ← Bool.not_eq_true, hevp, BoundedFormula.realize_all]; push Not
    refine ⟨fun h x ↦ ?_, fun h x Wx hWx ↦ ?_⟩
    · obtain ⟨Wx, hWx⟩ := Nat.exists_evalTupleWord_eq hb (snoc (Nat.evalTupleWord b W) x)
      have hnc := h x Wx hWx; rw [hevc] at hnc
      cases hval : rawEvalBool (compileFormulaRaw b (k' + 1, encodeBoundedFormula φ)) Wx
      · simp [hval] at hnc
      · simpa [hWx, snoc] using (hev₀ Wx).mp hval
    · rw [hevc, (hev₀ Wx).mpr (hWx.symm ▸ h x)]; simp

/-- Compiles a bounded formula `φ : Language.buchi.BoundedFormula Empty k` (`2 ≤ b`) into a
trailing-zero-invariant synchronous base-`b` `FinDFA (Fin k → Fin b)`. -/
noncomputable def compileFormula {b k : ℕ} (hb : 2 ≤ b) [NeZero b]
    (φ : Language.buchi.BoundedFormula Empty k) : FinDFA (Fin k → Fin b) :=
  toFinDFA hb (compileFormulaRaw b (k, encodeBoundedFormula φ)) (compileFormulaRaw_spec hb φ).1

/-- **Büchi Automaton Compilation Theorem**: for `2 ≤ b`, `compileFormula hb φ` accepts `W` if
and only if `φ` holds of `Nat.evalTupleWord b W` in `buchiStructureNat b`. -/
@[simp]
theorem evalBool_compileFormula_iff {b k : ℕ} (hb : 2 ≤ b) [NeZero b]
    (φ : Language.buchi.BoundedFormula Empty k) (W : List (Fin k → Fin b)) :
    (compileFormula hb φ).evalBool W = true ↔
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat b) Empty k φ Empty.elim
        (Nat.evalTupleWord b W) := by
  rw [compileFormula, evalBool_toFinDFA]; exact (compileFormulaRaw_spec hb φ).2.2 W

/-! ### 5. Effective Sentence Decision Procedure and Büchi's Decidability Theorem -/

/-- Effective sentence decision function operating directly on Gödel codes `c : ℕ`. -/
noncomputable def decideSentenceCode (b c : ℕ) : Bool :=
  if 2 ≤ b then let R := compileFormulaRaw b (0, c); rawAcc R.2.2.2 R.2.1 else false

/-- Boolean decision procedure for `Language.buchi` sentences in `buchiStructureNat b`
(`2 ≤ b`). -/
noncomputable def decideSentence (b : ℕ) (σ : Language.buchi.Sentence) : Bool :=
  decideSentenceCode b (encodeSentence σ)

/-- Definitional unfolding of `decideSentence`. -/
theorem decideSentence_def (b : ℕ) (σ : Language.buchi.Sentence) :
    decideSentence b σ = decideSentenceCode b (encodeSentence σ) := by rfl

/-- `decideSentence b σ = true` iff `σ` holds in `buchiStructureNat b` (`2 ≤ b`). -/
@[simp]
theorem decideSentence_eq_true_iff {b : ℕ} (hb : 2 ≤ b) (σ : Language.buchi.Sentence) :
    decideSentence b σ = true ↔ @Sentence.Realize Language.buchi ℕ (buchiStructureNat b) σ := by
  have : NeZero b := ⟨by omega⟩
  rw [decideSentence_def, decideSentenceCode, encodeSentence_def, encodeFormula_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hb h]
  have hspec := (compileFormulaRaw_spec hb σ).2.2 []
  change rawEvalBool (b := b) (k := 0) (compileFormulaRaw b (0, encodeBoundedFormula σ)) [] =
    true ↔ _
  rw [hspec]; let _ : Language.buchi.Structure ℕ := buchiStructureNat b
  simp only [Sentence.Realize, Formula.Realize]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize σ)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _))

section PrimrecProofs
open Primrec (fst snd pair const beq cond ite nat_add nat_mul nat_div nat_mod nat_lt nat_iterate
  unpair list_map list_range list_foldr list_cons list_getElem? list_length option_getD
  option_some)

private lemma primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (nat_iterate snd (const 1) (nat_mul.comp (fst.comp fst) snd).to₂).to₂.of_eq fun a n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => dsimp only at ih ⊢; rw [Function.iterate_succ_apply', ih, pow_succ']
private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).any (p a) :=
  (list_foldr hf (const false)
    (Primrec.or.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a ↦ by
    dsimp only; induction f a with | nil => rfl | cons x xs ih => simp [ih]
private lemma primrec_packPred {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) : Primrec fun a ↦ packPred (n a) (p a) := by
  have htn : Primrec fun b : Bool ↦ b.toNat :=
    (cond Primrec.id (const 1) (const 0)).of_eq fun b ↦ by cases b <;> rfl
  have hl := list_map (list_range.comp hn) (htn.comp hp).to₂
  exact (list_foldr hl (const 0)
    (nat_add.comp (fst.comp snd) (nat_mul.comp (const 2) (snd.comp snd))).to₂).of_eq fun a ↦ by
      dsimp [packPred]; induction (List.range (n a)).map (fun q ↦ (p a q).toNat) with
      | nil => rfl | cons d l ih => simp [Nat.ofDigits_cons, ih]
private lemma primrec_hasBit : Primrec₂ hasBit :=
  (beq.comp (nat_mod.comp (nat_div.comp fst (primrec₂_pow.comp (const 2) snd)) (const 2))
    (const 1)).to₂
private lemma primrec_rawStep : Primrec fun p : List (List ℕ) × ℕ × ℕ ↦ rawStep p.1 p.2.1 p.2.2 :=
  option_getD.comp (list_getElem?.comp (option_getD.comp (list_getElem?.comp fst (fst.comp snd))
    (const [])) (snd.comp snd)) (const 0)
private lemma primrec_rawAcc : Primrec₂ rawAcc :=
  (option_getD.comp (list_getElem?.comp fst snd) (const false)).to₂
private lemma primrec_rawCompl : Primrec rawCompl :=
  fst.pair <| (fst.comp snd).pair <| (fst.comp (snd.comp snd)).pair <|
    list_map (snd.comp (snd.comp snd)) (Primrec.not.comp snd).to₂
private lemma primrec_rawProd (op : Bool → Bool → Bool) (hop : Primrec₂ op) (b : ℕ) :
    Primrec fun p : ℕ × RawDFA × RawDFA ↦ rawProd op p.1 b p.2.1 p.2.2 := by
  have hk : Primrec fun p : ℕ × RawDFA × RawDFA ↦ p.1 := fst
  have hR₁ : Primrec fun p : ℕ × RawDFA × RawDFA ↦ p.2.1 := fst.comp snd
  have hR₂ : Primrec fun p : ℕ × RawDFA × RawDFA ↦ p.2.2 := snd.comp snd
  have hQ₁ := fst.comp hR₁; have hQ₂ := fst.comp hR₂
  have hq₁ := fst.comp (snd.comp hR₁); have hq₂ := fst.comp (snd.comp hR₂)
  have hT₁ := fst.comp (snd.comp (snd.comp hR₁)); have hT₂ := fst.comp (snd.comp (snd.comp hR₂))
  have hA₁ := snd.comp (snd.comp (snd.comp hR₁)); have hA₂ := snd.comp (snd.comp (snd.comp hR₂))
  have hQ := nat_mul.comp hQ₁ hQ₂; have hbk := primrec₂_pow.comp (const b) hk
  have hT := list_map (list_range.comp hQ) (list_map (list_range.comp (hbk.comp fst))
    (nat_add.comp (primrec_rawStep.comp ((hT₂.comp (fst.comp fst)).pair
        ((nat_mod.comp (snd.comp fst) (hQ₂.comp (fst.comp fst))).pair snd)))
      (nat_mul.comp (hQ₂.comp (fst.comp fst)) (primrec_rawStep.comp
        ((hT₁.comp (fst.comp fst)).pair ((nat_div.comp (snd.comp fst)
          (hQ₂.comp (fst.comp fst))).pair snd))))).to₂).to₂
  have hA := list_map (list_range.comp hQ)
    (hop.comp (primrec_rawAcc.comp (hA₁.comp fst) (nat_div.comp snd (hQ₂.comp fst)))
      (primrec_rawAcc.comp (hA₂.comp fst) (nat_mod.comp snd (hQ₂.comp fst)))).to₂
  exact hQ.pair <| (nat_add.comp hq₂ (nat_mul.comp hQ₂ hq₁)).pair <| hT.pair hA
private lemma primrec_rawStepMask (b : ℕ) :
    Primrec fun x : (ℕ × ℕ × List (List ℕ)) × ℕ × ℕ ↦
      rawStepMask x.1.1 b x.1.2.1 x.1.2.2 x.2.1 x.2.2 := by
  let S := (ℕ × ℕ × List (List ℕ)) × ℕ × ℕ
  have hQ : Primrec fun x : S ↦ x.1.2.1 := fst.comp (snd.comp fst)
  have hInner : Primrec fun y : (S × ℕ) × ℕ ↦ hasBit y.1.1.2.1 y.2 && (List.range b).any fun c ↦
      rawStep y.1.1.1.2.2 y.2 (y.1.1.2.2 + b ^ y.1.1.1.1 * c) == y.1.2 := by
    let Y := (S × ℕ) × ℕ
    have hs : Primrec fun y : Y ↦ y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
    have hT : Primrec fun y : Y ↦ y.1.1.1.2.2 := snd.comp (snd.comp (fst.comp (fst.comp fst)))
    have hu : Primrec fun y : Y ↦ y.1.1.2.2 := snd.comp (snd.comp (fst.comp fst))
    have hk : Primrec fun y : Y ↦ y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
    have hq' : Primrec fun y : Y ↦ y.1.2 := snd.comp fst; have hq : Primrec fun y : Y ↦ y.2 := snd
    exact Primrec.and.comp (primrec_hasBit.comp hs hq) <| primrec_list_any (const (List.range b))
      (beq.comp (primrec_rawStep.comp ((hT.comp fst).pair ((hq.comp fst).pair (nat_add.comp
        (hu.comp fst) (nat_mul.comp (primrec₂_pow.comp (const b) (hk.comp fst)) snd)))))
        (hq'.comp fst)).to₂
  exact primrec_packPred hQ (primrec_list_any (list_range.comp (hQ.comp fst)) hInner.to₂).to₂
private lemma primrec_rawProj (b : ℕ) : Primrec fun p : ℕ × RawDFA ↦ rawProj p.1 b p.2 := by
  have hk : Primrec fun p : ℕ × RawDFA ↦ p.1 := fst
  have hQ : Primrec fun p : ℕ × RawDFA ↦ p.2.1 := fst.comp snd
  have hq₀ : Primrec fun p : ℕ × RawDFA ↦ p.2.2.1 := fst.comp (snd.comp snd)
  have hT : Primrec fun p : ℕ × RawDFA ↦ p.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hA : Primrec fun p : ℕ × RawDFA ↦ p.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have h2Q := primrec₂_pow.comp (const 2) hQ; have hbk := primrec₂_pow.comp (const b) hk
  have hctx := hk.pair (hQ.pair hT)
  have hst := list_map (list_range.comp h2Q) (list_map (list_range.comp (hbk.comp fst))
    ((primrec_rawStepMask b).comp
      ((hctx.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))).to₂).to₂
  have hit : Primrec fun y : ((ℕ × RawDFA) × ℕ) × ℕ ↦
      (fun v ↦ rawStepMask y.1.1.1 b y.1.1.2.1 y.1.1.2.2.2.1 v 0)^[y.2] y.1.2 :=
    nat_iterate snd (snd.comp fst) ((primrec_rawStepMask b).comp
      ((hctx.comp (fst.comp (fst.comp fst))).pair (snd.pair (const 0)))).to₂
  have hacc := list_map (list_range.comp h2Q) (primrec_list_any (list_range.comp (h2Q.comp fst))
    (primrec_list_any (list_range.comp (hQ.comp (fst.comp fst))) (Primrec.and.comp
      (primrec_hasBit.comp (hit.comp fst) snd)
      (primrec_rawAcc.comp (hA.comp (fst.comp (fst.comp fst))) snd)).to₂).to₂).to₂
  exact h2Q.pair ((primrec_packPred hQ (beq.comp snd (hq₀.comp fst)).to₂).pair (hst.pair hacc))
private lemma primrec_rawTable {α : Type*} [Primcodable α] (Q start b : ℕ) (acc : List Bool)
    {k : α → ℕ} {step : α → ℕ × ℕ → ℕ} (hk : Primrec k) (hs : Primrec₂ step) :
    Primrec fun a ↦ rawTable Q start (k a) b (fun q u ↦ step a (q, u)) acc :=
  (const Q).pair <| (const start).pair <| (list_map (const (List.range Q)) (list_map
    (list_range.comp (primrec₂_pow.comp (const b) (hk.comp fst)))
    (hs.comp (fst.comp fst) ((snd.comp fst).pair snd)).to₂).to₂).pair (const acc)
private lemma primrec_rawCoord (b : ℕ) : Primrec fun x : ℕ × ℕ ↦ rawCoord b x.1 x.2 :=
  nat_mod.comp (nat_div.comp fst (primrec₂_pow.comp (const b) snd)) (const b)
private lemma primrec_rawFalsum (b : ℕ) : Primrec fun k : ℕ ↦ rawFalsum k b :=
  (primrec_rawTable 1 0 b [false] (Primrec.id : Primrec fun k : ℕ ↦ k)
    ((const (0 : ℕ) : Primrec fun _ : ℕ × (ℕ × ℕ) ↦ 0).to₂)).of_eq fun _ ↦ rfl
private lemma primrec_coordStep (b : ℕ) {α : Type*} [Primcodable α] {idx : α → ℕ}
    (hi : Primrec idx) : Primrec fun p : α × (ℕ × ℕ) ↦ rawCoord b p.2.2 (idx p.1) :=
  (primrec_rawCoord b).comp ((snd.comp snd).pair (hi.comp fst))
private lemma primrec_rawEqVar (b : ℕ) : Primrec fun x : ℕ × ℕ × ℕ ↦ rawEqVar x.1 b x.2.1 x.2.2 :=
  primrec_rawTable 2 0 b [true, false] fst <| (cond (Primrec.and.comp
    (beq.comp (fst.comp snd) (const 0)) (beq.comp (primrec_coordStep b (fst.comp snd))
      (primrec_coordStep b (snd.comp snd)))) (const 0) (const 1)).to₂.of_eq fun _ _ ↦
    cond_eq_ite _ _ _
private lemma primrec_rawEqZero (b : ℕ) : Primrec fun x : ℕ × ℕ ↦ rawEqZero x.1 b x.2 :=
  primrec_rawTable 2 0 b [true, false] fst <| (cond (Primrec.and.comp
    (beq.comp (fst.comp snd) (const 0)) (beq.comp (primrec_coordStep b snd) (const 0)))
    (const 0) (const 1)).to₂.of_eq fun _ _ ↦ cond_eq_ite _ _ _
private lemma primrec_succStep (b : ℕ) :
    Primrec fun x : ℕ × ℕ × ℕ ↦ succStep b x.1 x.2.1 x.2.2 :=
  (cond (beq.comp fst (const 0)) (const 0) (cond (beq.comp fst (const 1))
    (cond (beq.comp (Primrec.succ.comp (fst.comp snd)) (snd.comp snd)) (const 2)
      (cond (Primrec.and.comp (beq.comp (Primrec.succ.comp (fst.comp snd)) (const b))
        (beq.comp (snd.comp snd) (const 0))) (const 1) (const 0)))
    (cond (beq.comp (fst.comp snd) (snd.comp snd)) (const 2) (const 0)))).of_eq fun x ↦ by
    dsimp [succStep]; simp [cond_eq_ite]
private lemma primrec_rawEqSucc (b : ℕ) :
    Primrec fun x : ℕ × ℕ × ℕ ↦ rawEqSucc x.1 b x.2.1 x.2.2 :=
  primrec_rawTable 3 1 b [false, false, true] fst <| ((primrec_succStep b).comp
    ((fst.comp snd).pair <| (primrec_coordStep b (fst.comp snd)).pair
      (primrec_coordStep b (snd.comp snd)))).to₂
private lemma primrec_addStep (b : ℕ) :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ ↦ addStep b x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hs : Primrec fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.1 + x.2.2.1 + x.1 :=
    nat_add.comp (nat_add.comp (fst.comp snd) (fst.comp (snd.comp snd))) fst
  exact (ite (nat_lt.comp fst (const 2)) (cond (beq.comp (nat_mod.comp hs (const b))
    (snd.comp (snd.comp snd))) (ite (nat_lt.comp hs (const b)) (const 0) (const 1)) (const 2))
    (const 2)).of_eq fun x ↦ by dsimp [addStep]; rw [cond_eq_ite]
private lemma primrec_rawEqAdd (b : ℕ) :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ ↦ rawEqAdd x.1 b x.2.1 x.2.2.1 x.2.2.2 :=
  primrec_rawTable 3 0 b [true, false, false] fst <| ((primrec_addStep b).comp
    ((fst.comp snd).pair <| (primrec_coordStep b (fst.comp snd)).pair <|
      (primrec_coordStep b (fst.comp (snd.comp snd))).pair
      (primrec_coordStep b (snd.comp (snd.comp snd))))).to₂
private lemma primrec_vpStep : Primrec fun x : ℕ × ℕ × ℕ ↦ vpStep x.1 x.2.1 x.2.2 :=
  (cond (beq.comp fst (const 0)) (cond (Primrec.and.comp (beq.comp (fst.comp snd) (const 0))
      (beq.comp (snd.comp snd) (const 0))) (const 0) (cond (Primrec.and.comp
      (Primrec.not.comp (beq.comp (fst.comp snd) (const 0))) (beq.comp (snd.comp snd) (const 1)))
      (const 1) (const 2))) (cond (Primrec.and.comp (beq.comp fst (const 1))
      (beq.comp (snd.comp snd) (const 0))) (const 1) (const 2))).of_eq fun x ↦ by
    dsimp [vpStep, bne]; simp only [cond_eq_ite]
private lemma primrec_rawEqVal (b : ℕ) : Primrec fun x : ℕ × ℕ × ℕ ↦ rawEqVal x.1 b x.2.1 x.2.2 :=
  primrec_rawTable 3 0 b [true, true, false] fst <| (primrec_vpStep.comp ((fst.comp snd).pair <|
    (primrec_coordStep b (fst.comp snd)).pair (primrec_coordStep b (snd.comp snd)))).to₂
private lemma primrec_compileTermRaw (b : ℕ) : Primrec (compileTermRaw b) := by
  have hpAnd := primrec_rawProd (· && ·) Primrec.and b
  have hl : Primrec termSubargs := by
    let Q := ℕ × ℕ × ℕ
    have hk : Primrec fun p : Q ↦ p.1 := fst; have hc : Primrec fun p : Q ↦ p.2.2 := snd.comp snd
    have hbd := snd.comp (unpair.comp hc)
    have hargs := (Primrec.ofNat (List ℕ)).comp
      (snd.comp (unpair.comp (snd.comp (unpair.comp hbd))))
    have ha0 := option_getD.comp (list_getElem?.comp hargs (const 0)) (const 0)
    have ha1 := option_getD.comp (list_getElem?.comp hargs (const 1)) (const 0)
    have hc1 := ite (Primrec.eq.comp (list_length.comp hargs) (const 1))
      (ite (nat_lt.comp ha0 hc) (list_cons.comp ((Primrec.succ.comp hk).pair (hk.pair ha0))
        (const [])) (const [])) (const [])
    have hc2 := ite (Primrec.eq.comp (list_length.comp hargs) (const 2))
      (ite ((nat_lt.comp ha0 hc).and (nat_lt.comp ha1 hc))
        (list_cons.comp ((Primrec.succ.comp (Primrec.succ.comp hk)).pair (hk.pair ha0))
          (list_cons.comp ((Primrec.succ.comp (Primrec.succ.comp hk)).pair
            ((Primrec.succ.comp hk).pair ha1)) (const []))) (const [])) (const [])
    refine (cond (beq.comp (fst.comp (unpair.comp hc)) (const 1))
      (cond (beq.comp (fst.comp (unpair.comp hbd)) (const 1)) hc1
        (cond (beq.comp (fst.comp (unpair.comp hbd)) (const 2)) hc2 (const [])))
      (const [])).of_eq fun p ↦ by
      dsimp [termSubargs]
      rcases hargs : Denumerable.ofNat (List ℕ) p.2.2.unpair.2.unpair.2.unpair.2 with
        _ | ⟨a, _ | ⟨b', _ | _⟩⟩ <;> simp [cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
  have hg : Primrec₂ fun p (res : List RawDFA) ↦ some (termCombine b p res) := by
    let P := (ℕ × ℕ × ℕ) × List RawDFA
    have hk : Primrec fun x : P ↦ x.1.1 := fst.comp fst
    have hout : Primrec fun x : P ↦ x.1.2.1 := fst.comp (snd.comp fst)
    have hc : Primrec fun x : P ↦ x.1.2.2 := snd.comp (snd.comp fst)
    have hres : Primrec fun x : P ↦ x.2 := snd; have hbd := snd.comp (unpair.comp hc)
    have hfcode := fst.comp (unpair.comp (snd.comp (unpair.comp hbd)))
    have hr0 := option_getD.comp (list_getElem?.comp hres (const 0)) (const (rawFalsum 0 b))
    have hr1 := option_getD.comp (list_getElem?.comp hres (const 1)) (const (rawFalsum 0 b))
    have hk1 := Primrec.succ.comp hk; have hk2 := Primrec.succ.comp hk1
    have hsucc := (primrec_rawProj b).comp (hk.pair (hpAnd.comp (hk1.pair (hr0.pair
      ((primrec_rawEqSucc b).comp (hk1.pair (hk.pair hout)))))))
    have hval := (primrec_rawProj b).comp (hk.pair (hpAnd.comp (hk1.pair (hr0.pair
      ((primrec_rawEqVal b).comp (hk1.pair (hk.pair hout)))))))
    have hadd := (primrec_rawProj b).comp (hk.pair ((primrec_rawProj b).comp (hk1.pair
      (hpAnd.comp (hk2.pair ((hpAnd.comp (hk2.pair (hr0.pair hr1))).pair
        ((primrec_rawEqAdd b).comp (hk2.pair (hk.pair (hk1.pair hout))))))))))
    exact (option_some.comp <| cond (beq.comp (fst.comp (unpair.comp hc)) (const 0))
      ((primrec_rawEqVar b).comp (hk.pair ((nat_div.comp hbd (const 2)).pair hout)))
      (cond (beq.comp (fst.comp (unpair.comp hc)) (const 1))
        (cond (beq.comp (fst.comp (unpair.comp hbd)) (const 0))
          ((primrec_rawEqZero b).comp (hk.pair hout))
          (cond (beq.comp (fst.comp (unpair.comp hbd)) (const 1))
            (cond (beq.comp hfcode (const 1)) hsucc (cond (beq.comp hfcode (const 3)) hval
              ((primrec_rawFalsum b).comp hk)))
            (cond (beq.comp (fst.comp (unpair.comp hbd)) (const 2)) hadd
              ((primrec_rawFalsum b).comp hk)))) ((primrec_rawFalsum b).comp hk))).to₂.of_eq
      fun p res ↦ by dsimp only [termCombine]; simp only [cond_eq_ite]
  exact Primrec.nat_omega_rec' (compileTermRaw b) (snd.comp snd) hl hg termSubargs_lt fun p ↦
    congrArg some (compileTermRaw_eq b p).symm
private lemma primrec_compileFormulaRaw (b : ℕ) : Primrec (compileFormulaRaw b) := by
  have hfal := primrec_rawFalsum b; have hpAnd := primrec_rawProd (· && ·) Primrec.and b
  have hpOr := primrec_rawProd (· || ·) Primrec.or b
  have hl : Primrec formSubargs := by
    have hk : Primrec fun p : ℕ × ℕ ↦ p.1 := fst; have hc : Primrec fun p : ℕ × ℕ ↦ p.2 := snd
    have hbd := snd.comp (unpair.comp hc)
    have hb1 := fst.comp (unpair.comp hbd); have hb2 := snd.comp (unpair.comp hbd)
    exact (cond (beq.comp (fst.comp (unpair.comp hc)) (const 3))
      (ite ((nat_lt.comp hb1 hc).and (nat_lt.comp hb2 hc))
        (list_cons.comp (hk.pair hb1) (list_cons.comp (hk.pair hb2) (const []))) (const []))
      (cond (beq.comp (fst.comp (unpair.comp hc)) (const 4))
        (ite (nat_lt.comp hbd hc) (list_cons.comp ((Primrec.succ.comp hk).pair hbd) (const []))
          (const [])) (const []))).of_eq fun p ↦ by
      dsimp [formSubargs]; simp [cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
  have hg : Primrec₂ fun p (res : List RawDFA) ↦ some (formCombine b p res) := by
    let P := (ℕ × ℕ) × List RawDFA
    have hk : Primrec fun x : P ↦ x.1.1 := fst.comp fst
    have hc : Primrec fun x : P ↦ x.1.2 := snd.comp fst
    have hk1 := Primrec.succ.comp hk; have hc0 := fst.comp (unpair.comp hc)
    have hbd := snd.comp (unpair.comp hc)
    have hr0 := option_getD.comp (list_getElem?.comp (snd : Primrec fun x : P ↦ x.2) (const 0))
      (const (rawFalsum 0 b))
    have hr1 := option_getD.comp (list_getElem?.comp (snd : Primrec fun x : P ↦ x.2) (const 1))
      (const (rawFalsum 0 b))
    have heq := (primrec_rawProj b).comp (hk.pair (hpAnd.comp (hk1.pair
      (((primrec_compileTermRaw b).comp (hk1.pair (hk.pair (fst.comp (unpair.comp hbd))))).pair
       ((primrec_compileTermRaw b).comp (hk1.pair (hk.pair (snd.comp (unpair.comp hbd)))))))))
    exact (option_some.comp <| cond (beq.comp hc0 (const 0)) (hfal.comp hk)
      (cond (beq.comp hc0 (const 1)) heq (cond (beq.comp hc0 (const 3))
        (hpOr.comp (hk.pair ((primrec_rawCompl.comp hr0).pair hr1)))
        (cond (beq.comp hc0 (const 4)) (primrec_rawCompl.comp ((primrec_rawProj b).comp (hk.pair
          (primrec_rawCompl.comp hr0)))) (hfal.comp hk))))).to₂.of_eq fun p res ↦ by
      dsimp only [formCombine]; simp only [cond_eq_ite]
  refine Primrec.nat_omega_rec' (compileFormulaRaw b) snd hl hg formSubargs_lt fun p ↦ ?_
  conv_rhs => rw [compileFormulaRaw]
  conv_lhs => rw [← List.attach_map_subtype_val (formSubargs p), List.map_map]
  rfl
end PrimrecProofs

/-- `decideSentenceCode b` is computable for every `b : ℕ`. -/
theorem computable_decideSentenceCode (b : ℕ) : Computable (decideSentenceCode b) := by
  by_cases hb : 2 ≤ b
  · have hR := (primrec_compileFormulaRaw b).comp ((Primrec.const 0).pair Primrec.id)
    exact (primrec_rawAcc.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hR)))
      (Primrec.fst.comp (Primrec.snd.comp hR))).to_comp.of_eq fun c ↦ by
      simp [decideSentenceCode, hb]
  · exact (Computable.const false).of_eq fun c ↦ by simp [decideSentenceCode, hb]

/-- For any computable family of sentence codes `f : α → Language.buchi.Sentence`,
`decideSentence b ∘ f` is computable. -/
theorem computable_decideSentence {α : Type*} [Primcodable α] (b : ℕ)
    (f : α → Language.buchi.Sentence) (hf : Computable (fun a ↦ encodeSentence (f a))) :
    Computable (fun a ↦ decideSentence b (f a)) :=
  (computable_decideSentenceCode b).comp hf

/-- For any computable family of sentence codes `f : α → Language.buchi.Sentence`, truth of `f a`
in `buchiStructureNat b` (`2 ≤ b`) is a computable predicate on `α`. -/
theorem computablePred_realize_sentence {α : Type*} [Primcodable α] {b : ℕ} (hb : 2 ≤ b)
    (f : α → Language.buchi.Sentence) (hf : Computable (fun a ↦ encodeSentence (f a))) :
    ComputablePred fun a ↦ @Sentence.Realize Language.buchi ℕ (buchiStructureNat b) (f a) :=
  (Computable.computablePred (p := fun a ↦ decideSentence b (f a) = true)
    ((computable_decideSentence b f hf).of_eq fun _ ↦ by simp)).of_eq fun a ↦
    decideSentence_eq_true_iff hb (f a)

/-- **Büchi's Decidability Theorem**: for every base `b ≥ 2`, the complete first-order theory
`buchiTheory b` of $\langle \mathbb{N}, 0, S, +, V_b \rangle$ is decidable. -/
theorem isDecidable_buchiTheory {b : ℕ} (hb : 2 ≤ b) : (buchiTheory b).IsDecidable := by
  rw [buchiTheory_def]; let _ : Language.buchi.Structure ℕ := buchiStructureNat b
  rw [(Theory.completeTheory_isDeductivelyClosed (L := Language.buchi) ℕ).isDecidable_iff]
  classical
  have hdec : ComputablePred fun c : ℕ ↦
      isSentenceCode Language.buchi c ∧ decideSentenceCode b c = true :=
    Computable.computablePred <| (Primrec.and.to_comp.comp
      (computablePred_isSentenceCode Language.buchi).decide
      (computable_decideSentenceCode b)).of_eq fun _ ↦ by simp
  refine hdec.of_eq fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨σ, rfl⟩, h⟩
    exact ⟨σ, Language.mem_completeTheory.mpr ((decideSentence_eq_true_iff hb σ).mp h), rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, rfl⟩, (decideSentence_eq_true_iff hb σ).mpr (Language.mem_completeTheory.mp hσ)⟩

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- Concrete positive witness: the decision procedure accepts `V_2(4) = 4` in base `2`. -/
theorem decideSentence_two_vp_four :
    decideSentence 2
      ((vpTerm (4 : Language.buchi.Term _) =' 4) : Language.buchi.Sentence) = true := by
  rw [decideSentence_eq_true_iff (by decide)]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
    realize_vpTerm, realize_ofNat_buchiStructureNat, buchiVp_buchiStructureNat]
  exact Nat.powVal_pow (p := 2) (by decide) 2

/-- Concrete negative witness: the decision procedure rejects `V_2(6) = 6` in base `2`. -/
theorem decideSentence_two_vp_false_example :
    decideSentence 2
      ((vpTerm (6 : Language.buchi.Term _) =' 6) : Language.buchi.Sentence) = false := by
  rw [Bool.eq_false_iff, ne_eq, decideSentence_eq_true_iff (by decide)]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
    realize_vpTerm, realize_ofNat_buchiStructureNat, buchiVp_buchiStructureNat]
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.powVal_mul_left (by decide),
    Nat.powVal_eq_one_of_not_dvd (by decide)]; decide

end FirstOrder.Buchi
