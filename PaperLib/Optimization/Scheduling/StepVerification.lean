module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Optimization.Scheduling.StepDeterioration

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Optimization.Scheduling.StepEncoding
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Polynomial-Time Certificate Verification for Step-Deteriorating Scheduling

Unconditional standard Lean axioms membership in $\mathrm{NP}$ for the single-machine
step-deteriorating
scheduling decision languages `Scheduling.stepDetTardinessLanguage` (under
`Scheduling.encodeStepDetTardiness`) and `Scheduling.stepDetCompletionLanguage` (under
`Scheduling.encodeStepDetCompletion`).

Given an encoded instance over `Scheduling.StepDetSymbol` and a Boolean witness `w : List Bool` of
length $n^2$ representing an $n \times n$ permutation matrix, the `ArrayMachine` verifier checks row
and column uniqueness in polynomial time, simulates recursive start times, step-deteriorating
processing times, and clamped tardinesses in signed LSB-first binary arithmetic, and compares total
tardiness against the instance threshold. Zero-due-date specialization transfers $\mathrm{NP}$
membership from `stepDetTardinessLanguage` to `stepDetCompletionLanguage`.

## Main declarations

- `Scheduling.inNP_stepDetTardinessLanguage`: unconditional membership of
  `stepDetTardinessLanguage` in $\mathrm{NP}$ under `encodeStepDetTardiness`.
- `Scheduling.inNP_stepDetCompletionLanguage`: unconditional membership of
  `stepDetCompletionLanguage` in $\mathrm{NP}$ under `encodeStepDetCompletion`.
-/

public section

namespace Scheduling

open Computability

section CertificateVerification

private abbrev idB : List Bool → List Bool := id

private abbrev idSym : List StepDetSymbol → List StepDetSymbol := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea idB (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma plen {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length idB)

/-! ### Delimiter-Indexed Signed-Integer Token Extraction -/

private def isDelim : StepDetSymbol → Bool
  | .fieldSep | .jobSep | .threshSep => true
  | _ => false

private def extractToken : List StepDetSymbol → ℕ → List StepDetSymbol
  | [], _ => []
  | s :: ss, 0 => if isDelim s then [] else s :: extractToken ss 0
  | s :: ss, k + 1 => if isDelim s then extractToken ss k else extractToken ss (k + 1)

private lemma extractToken_append_delim_zero {A B : List StepDetSymbol} {sep : StepDetSymbol}
    (hA : ∀ s ∈ A, isDelim s = false) (hsep : isDelim sep = true) :
    extractToken (A ++ sep :: B) 0 = A := by
  induction A with
  | nil => simp [extractToken, hsep]
  | cons a as ih =>
    simp [extractToken, hA a List.mem_cons_self, ih fun s hs ↦ hA s (List.mem_cons_of_mem a hs)]

private lemma extractToken_append_delim_succ {A B : List StepDetSymbol} {sep : StepDetSymbol}
    (hA : ∀ s ∈ A, isDelim s = false) (hsep : isDelim sep = true) (k : ℕ) :
    extractToken (A ++ sep :: B) (k + 1) = extractToken B k := by
  induction A with
  | nil => simp [extractToken, hsep]
  | cons a as ih =>
    simp [extractToken, hA a List.mem_cons_self, ih fun s hs ↦ hA s (List.mem_cons_of_mem a hs)]

private lemma extractToken_all_nonDelim {A : List StepDetSymbol}
    (hA : ∀ s ∈ A, isDelim s = false) : extractToken A 0 = A := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    simp [extractToken, hA a List.mem_cons_self, ih fun s hs ↦ hA s (List.mem_cons_of_mem a hs)]

private lemma isDelim_eq_false_of_mem_encodeIntBin {z : ℤ} {s : StepDetSymbol}
    (hs : s ∈ encodeIntBin z) : isDelim s = false := by
  cases hs' : s <;> simp only [isDelim]
  · exact (fieldSep_notMem_encodeIntBin z (hs' ▸ hs)).elim
  · exact (jobSep_notMem_encodeIntBin z (hs' ▸ hs)).elim
  · exact (threshSep_notMem_encodeIntBin z (hs' ▸ hs)).elim

private lemma extractToken_encodeStepDetTardiness_jobs
    (jobs : List (ℤ × ℤ × ℤ × ℤ)) (thr : ℤ) :
    (∀ (j : ℕ) (hj : j < jobs.length),
      let t := jobs[j]
      let L := (jobs.flatMap fun q ↦ encodeIntBin q.1 ++ [.fieldSep] ++ encodeIntBin q.2.1 ++
        [.fieldSep] ++ encodeIntBin q.2.2.1 ++ [.fieldSep] ++ encodeIntBin q.2.2.2 ++ [.jobSep]) ++
        [.threshSep] ++ encodeIntBin thr
      extractToken L (4 * j) = encodeIntBin t.1 ∧
      extractToken L (4 * j + 1) = encodeIntBin t.2.1 ∧
      extractToken L (4 * j + 2) = encodeIntBin t.2.2.1 ∧
      extractToken L (4 * j + 3) = encodeIntBin t.2.2.2) ∧
    extractToken ((jobs.flatMap fun q ↦ encodeIntBin q.1 ++ [.fieldSep] ++ encodeIntBin q.2.1 ++
      [.fieldSep] ++ encodeIntBin q.2.2.1 ++ [.fieldSep] ++ encodeIntBin q.2.2.2 ++ [.jobSep]) ++
      [.threshSep] ++ encodeIntBin thr) (4 * jobs.length + 1) = encodeIntBin thr := by
  induction jobs with
  | nil =>
    refine ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩
    simp only [List.flatMap_nil, List.nil_append, List.length_nil, Nat.mul_zero, zero_add]
    change extractToken ([] ++ StepDetSymbol.threshSep :: encodeIntBin thr) (0 + 1) = _
    rw [extractToken_append_delim_succ (by simp) rfl 0]
    exact extractToken_all_nonDelim fun s hs ↦ isDelim_eq_false_of_mem_encodeIntBin hs
  | cons q qs ih =>
    have hnd : ∀ {z : ℤ}, ∀ s ∈ encodeIntBin z, isDelim s = false :=
      fun _ h ↦ isDelim_eq_false_of_mem_encodeIntBin h
    have hstep : ∀ R (k : ℕ),
        extractToken (encodeIntBin q.1 ++ [.fieldSep] ++ encodeIntBin q.2.1 ++ [.fieldSep] ++
          encodeIntBin q.2.2.1 ++ [.fieldSep] ++ encodeIntBin q.2.2.2 ++ [.jobSep] ++ R) (k + 4) =
        extractToken R k := fun R k ↦ by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [show k + 4 = k + 3 + 1 by omega, extractToken_append_delim_succ hnd rfl,
        show k + 3 = k + 2 + 1 by omega, extractToken_append_delim_succ hnd rfl,
        show k + 2 = k + 1 + 1 by omega, extractToken_append_delim_succ hnd rfl,
        extractToken_append_delim_succ hnd rfl]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · cases j with
      | zero =>
        simp only [List.flatMap_cons, List.getElem_cons_zero, Nat.mul_zero, zero_add,
          List.append_assoc, List.cons_append, List.nil_append]
        refine ⟨extractToken_append_delim_zero hnd rfl, ?_, ?_, ?_⟩
        · rw [show (1 : ℕ) = 0 + 1 from rfl, extractToken_append_delim_succ hnd rfl 0]
          exact extractToken_append_delim_zero hnd rfl
        · rw [show (2 : ℕ) = 1 + 1 from rfl, extractToken_append_delim_succ hnd rfl 1,
            show (1 : ℕ) = 0 + 1 from rfl, extractToken_append_delim_succ hnd rfl 0]
          exact extractToken_append_delim_zero hnd rfl
        · rw [show (3 : ℕ) = 2 + 1 from rfl, extractToken_append_delim_succ hnd rfl 2,
            show (2 : ℕ) = 1 + 1 from rfl, extractToken_append_delim_succ hnd rfl 1,
            show (1 : ℕ) = 0 + 1 from rfl, extractToken_append_delim_succ hnd rfl 0]
          exact extractToken_append_delim_zero hnd rfl
      | succ j =>
        have hj' : j < qs.length := Nat.lt_of_succ_lt_succ hj
        have hih := ih.1 j hj'
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hrew := fun r : ℕ ↦ hstep ((qs.flatMap fun q ↦ encodeIntBin q.1 ++ [.fieldSep] ++
          encodeIntBin q.2.1 ++ [.fieldSep] ++ encodeIntBin q.2.2.1 ++ [.fieldSep] ++
          encodeIntBin q.2.2.2 ++ [.jobSep]) ++ [.threshSep] ++ encodeIntBin thr) (4 * j + r)
        simp only [List.append_assoc] at hrew hih ⊢
        exact ⟨by rw [show 4 * (j + 1) = 4 * j + 0 + 4 by omega, hrew 0]; exact hih.1,
          by rw [show 4 * (j + 1) + 1 = 4 * j + 1 + 4 by omega, hrew 1]; exact hih.2.1,
          by rw [show 4 * (j + 1) + 2 = 4 * j + 2 + 4 by omega, hrew 2]; exact hih.2.2.1,
          by rw [show 4 * (j + 1) + 3 = 4 * j + 3 + 4 by omega, hrew 3]; exact hih.2.2.2⟩
    · simp only [List.flatMap_cons, List.length_cons]
      have hrew := hstep ((qs.flatMap fun q ↦ encodeIntBin q.1 ++ [.fieldSep] ++
        encodeIntBin q.2.1 ++ [.fieldSep] ++ encodeIntBin q.2.2.1 ++ [.fieldSep] ++
        encodeIntBin q.2.2.2 ++ [.jobSep]) ++ [.threshSep] ++ encodeIntBin thr)
        (4 * qs.length + 1)
      simp only [List.append_assoc] at hrew ih ⊢
      rw [show 4 * (qs.length + 1) + 1 = (4 * qs.length + 1) + 4 by omega, hrew]
      exact ih.2

private def nCount (L : List StepDetSymbol) : ℕ :=
  ((List.range L.length).filter fun p ↦ (L.map (· == .jobSep)).getD p false).length

private lemma nCount_cons (s : StepDetSymbol) (ss : List StepDetSymbol) :
    nCount (s :: ss) = (if s == .jobSep then 1 else 0) + nCount ss := by
  simp only [nCount, List.length_cons, List.range_succ_eq_map, List.map_cons, List.filter_cons,
    List.getD_cons_zero, List.filter_map]
  have hfg : ((fun p ↦ ((s == .jobSep) :: ss.map (· == .jobSep)).getD p false) ∘ Nat.succ) =
      fun p ↦ (ss.map (· == .jobSep)).getD p false := funext fun _ ↦ rfl
  rw [hfg]
  split_ifs <;> simp [Nat.add_comm]

private lemma nCount_append (A B : List StepDetSymbol) :
    nCount (A ++ B) = nCount A + nCount B := by
  induction A with
  | nil => simp [nCount]
  | cons a as ih => rw [List.cons_append, nCount_cons, nCount_cons, ih, Nat.add_assoc]

private lemma nCount_eq_zero_of_notMem {A : List StepDetSymbol} (h : StepDetSymbol.jobSep ∉ A) :
    nCount A = 0 := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    have ha : (a == .jobSep) = false := beq_false_of_ne fun heq ↦ h (heq ▸ List.mem_cons_self)
    rw [nCount_cons, ha, ih fun hm ↦ h (List.mem_cons_of_mem a hm)]; simp

private lemma nCount_encodeStepDetTardiness (inst : StepDetTardinessDecision) :
    nCount (encodeStepDetTardiness inst) = inst.jobs.length := by
  rw [encodeStepDetTardiness_def, nCount_append, nCount_append,
    nCount_eq_zero_of_notMem (A := [.threshSep]) (by simp),
    nCount_eq_zero_of_notMem (jobSep_notMem_encodeIntBin inst.threshold), add_zero, add_zero]
  induction inst.jobs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, nCount_append, ih, List.length_cons]
    simp only [nCount_append, nCount_eq_zero_of_notMem (jobSep_notMem_encodeIntBin _),
      nCount_eq_zero_of_notMem (A := [.fieldSep]) (by simp)]
    have hj : nCount [StepDetSymbol.jobSep] = 1 := rfl
    rw [hj]; omega

private def delimBefore (L : List StepDetSymbol) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ (L.map isDelim).getD q false).length

private lemma delimBefore_zero (L : List StepDetSymbol) : delimBefore L 0 = 0 := rfl

private lemma delimBefore_cons_succ (s : StepDetSymbol) (ss : List StepDetSymbol) (p : ℕ) :
    delimBefore (s :: ss) (p + 1) = (if isDelim s then 1 else 0) + delimBefore ss p := by
  simp only [delimBefore, List.range_succ_eq_map, List.map_cons, List.filter_cons,
    List.getD_cons_zero, List.filter_map]
  have hfg : ((fun q ↦ (isDelim s :: ss.map isDelim).getD q false) ∘ Nat.succ) =
      fun q ↦ (ss.map isDelim).getD q false := funext fun _ ↦ rfl
  rw [hfg]
  split_ifs <;> simp [Nat.add_comm]

private def tokNeg (L : List StepDetSymbol) (k : ℕ) : Bool :=
  (List.range L.length).any fun p ↦
    (L.map (· == .negSign)).getD p false && decide (delimBefore L p = k)

private def tokMag (L : List StepDetSymbol) (k : ℕ) : List Bool :=
  (List.range L.length).flatMap fun p ↦
    if !((L.map isDelim).getD p false) && !((L.map (· == .negSign)).getD p false) &&
        decide (delimBefore L p = k) then
      [(L.map (· == .bit1)).getD p false]
    else []

private def tokSgn (L : List StepDetSymbol) (k : ℕ) : List Bool :=
  sgnMk (tokNeg L k) (tokMag L k)

private lemma length_tokMag_le (L : List StepDetSymbol) (k : ℕ) :
    (tokMag L k).length ≤ L.length := by
  dsimp only [tokMag]
  have haux : ∀ r : List ℕ, (r.flatMap fun p ↦
      if !((L.map isDelim).getD p false) && !((L.map (· == .negSign)).getD p false) &&
          decide (delimBefore L p = k) then
        [(L.map (· == .bit1)).getD p false]
      else []).length ≤ r.length := fun r ↦ by
    induction r with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> (simp only [List.length_cons, List.length_nil]; omega)
  exact (haux (List.range L.length)).trans (by simp)

private lemma length_tokSgn_le (L : List StepDetSymbol) (k : ℕ) :
    (tokSgn L k).length ≤ L.length + 1 := by
  rw [tokSgn, length_sgnMk]; exact Nat.add_le_add_right (length_tokMag_le L k) 1

private lemma tokNeg_eq_extractToken (L : List StepDetSymbol) (k : ℕ) :
    tokNeg L k = (extractToken L k).any (· == .negSign) := by
  induction L generalizing k with
  | nil => simp [tokNeg, extractToken]
  | cons s ss ih =>
    simp only [tokNeg, List.length_cons, List.range_succ_eq_map, List.any_cons, List.any_map,
      List.map_cons, List.getD_cons_zero, delimBefore_zero]
    have hfg : (fun x ↦ ((s == .negSign) :: ss.map (· == .negSign)).getD (x + 1) false &&
        decide (delimBefore (s :: ss) (x + 1) = k)) =
        fun x ↦ (ss.map (· == .negSign)).getD x false &&
          decide ((if isDelim s then 1 else 0) + delimBefore ss x = k) :=
      funext fun x ↦ by rw [delimBefore_cons_succ]; rfl
    rw [show (fun p ↦ ((s == .negSign) :: ss.map (· == .negSign)).getD p false &&
        decide (delimBefore (s :: ss) p = k)) ∘ Nat.succ =
        fun x ↦ (ss.map (· == .negSign)).getD x false &&
          decide ((if isDelim s then 1 else 0) + delimBefore ss x = k) from hfg]
    cases k with
    | zero =>
      cases hd : isDelim s
      · simp [extractToken, hd, ← ih 0, tokNeg]
      · have hs : (s == .negSign) = false := by cases s <;> simp [isDelim] at hd ⊢
        simp [extractToken, hd, hs]
    | succ k =>
      cases hd : isDelim s
      · simp [extractToken, hd, ← ih (k + 1), tokNeg]
      · have hs : (s == .negSign) = false := by cases s <;> simp [isDelim] at hd ⊢
        have heq : ∀ x, decide (1 + delimBefore ss x = k + 1) = decide (delimBefore ss x = k) :=
          fun x ↦ decide_eq_decide.mpr ⟨by omega, by omega⟩
        simp [extractToken, hd, hs, heq, ← ih k, tokNeg]

private lemma tokMag_eq_extractToken (L : List StepDetSymbol) (k : ℕ) :
    tokMag L k = (extractToken L k).filterMap
      (fun s ↦ if isDelim s || (s == .negSign) then none else some (s == .bit1)) := by
  induction L generalizing k with
  | nil => simp [tokMag, extractToken]
  | cons s ss ih =>
    simp only [tokMag, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.map_cons, List.getD_cons_zero]
    have hdb0 : decide (delimBefore (s :: ss) 0 = k) = decide (0 = k) := rfl
    have hfg : (fun a ↦
        if !((isDelim s :: ss.map isDelim).getD a.succ false) &&
            !(((s == .negSign) :: ss.map (· == .negSign)).getD a.succ false) &&
            decide (delimBefore (s :: ss) a.succ = k) then
          [((s == .bit1) :: ss.map (· == .bit1)).getD a.succ false]
        else []) =
        fun x ↦ if !((ss.map isDelim).getD x false) && !((ss.map (· == .negSign)).getD x false) &&
            decide ((if isDelim s then 1 else 0) + delimBefore ss x = k) then
          [(ss.map (· == .bit1)).getD x false]
        else [] := funext fun x ↦ by simp [delimBefore_cons_succ]
    rw [hdb0, hfg]
    cases k with
    | zero =>
      cases hd : isDelim s
      · simp only [extractToken, hd, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
          decide_true, Bool.and_true, zero_add, List.filterMap_cons, Bool.false_or]
        rw [← tokMag, ih 0]
        cases hn : (s == .negSign) <;> simp
      · have hne0 : ∀ x, decide (1 + delimBefore ss x = 0) = false := fun _ ↦ by simp
        simp only [extractToken, hd, ↓reduceIte, Bool.not_true, Bool.false_and, hne0,
          Bool.and_false, Bool.false_eq_true, List.nil_append, List.filterMap_nil,
          List.flatMap_eq_nil_iff]
        intro _ _; trivial
    | succ k =>
      have hhead :
          (if (!isDelim s && !(s == .negSign) && decide (0 = k + 1)) = true then [s == .bit1]
            else []) = [] := by simp
      rw [hhead, List.nil_append]
      cases hd : isDelim s
      · simp only [extractToken, hd, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih (k + 1)
      · have heq : ∀ x, decide (1 + delimBefore ss x = k + 1) = decide (delimBefore ss x = k) :=
          fun x ↦ decide_eq_decide.mpr ⟨by omega, by omega⟩
        simp only [extractToken, hd, ↓reduceIte, heq]
        exact ih k

private lemma binVal_filterMap_encodeNatBin (n : ℕ) :
    binVal ((encodeNatBin n).filterMap
      (fun s ↦ if isDelim s || (s == .negSign) then none else some (s == .bit1))) = n := by
  by_cases hn : n = 0
  · subst hn; simp [encodeNatBin_zero, isDelim]
  · rw [encodeNatBin_def]; simp only [hn, ↓reduceIte, List.filterMap_map]
    have hcomp : ((fun s ↦ if isDelim s || (s == .negSign) then none else some (s == .bit1)) ∘
        fun d : ℕ ↦ if d = 0 then StepDetSymbol.bit0 else .bit1) =
        fun d : ℕ ↦ some (decide (d ≠ 0)) := funext fun d ↦ by
      by_cases hd : d = 0 <;> simp [hd, isDelim]
    have hfm : List.filterMap (fun d : ℕ ↦ some (decide (d ≠ 0))) (Nat.digits 2 n) =
        (Nat.digits 2 n).map (fun d ↦ decide (d ≠ 0)) := by simp
    rw [hcomp, hfm]
    have hdig : ∀ ds : List ℕ, (∀ d ∈ ds, d < 2) →
        binVal (ds.map fun d ↦ decide (d ≠ 0)) = Nat.ofDigits 2 ds := fun ds hlt ↦ by
      induction ds with
      | nil => exact binVal_nil
      | cons d ds ih =>
        have hd2 := hlt d List.mem_cons_self
        have hd_eq : (decide (d ≠ 0)).toNat = d := by interval_cases d <;> rfl
        rw [List.map_cons, binVal_cons, hd_eq,
          ih fun x hx ↦ hlt x (List.mem_cons_of_mem d hx), Nat.ofDigits_cons]
    rw [hdig _ fun _ hd ↦ Nat.digits_lt_base (by decide) hd, Nat.ofDigits_digits]

private lemma sgnVal_tokSgn_of_extractToken {L : List StepDetSymbol} {k : ℕ} {z : ℤ}
    (h : extractToken L k = encodeIntBin z) : sgnVal (tokSgn L k) = z := by
  rw [tokSgn, sgnVal_sgnMk, tokNeg_eq_extractToken, tokMag_eq_extractToken, h]
  cases z with
  | ofNat n =>
    have hneg : (encodeIntBin (Int.ofNat n)).any (· == .negSign) = false := by
      change (encodeNatBin n).any (· == .negSign) = false
      rw [List.any_eq_false]
      intro s hs; cases s <;> simp_all [negSign_notMem_encodeNatBin]
    rw [hneg]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg Nat.cast (binVal_filterMap_encodeNatBin n)
  | negSucc n =>
    have hhead : (isDelim .negSign || (StepDetSymbol.negSign == .negSign)) = true := rfl
    rw [encodeIntBin_negSucc, List.any_cons, List.filterMap_cons, hhead]
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
    rw [binVal_filterMap_encodeNatBin (n + 1)]; omega

private lemma psymMap {α αΓ : Type} {ea : α → List αΓ} {f : α → List StepDetSymbol}
    (hf : ComputableInPolyTime ea idSym f) (q : StepDetSymbol → Bool) :
    ComputableInPolyTime ea idB (fun x ↦ (f x).map q) :=
  hf.comp (computableInPolyTime_map q)

private lemma computableInPolyTime_nCount : ComputableInPolyTime idSym unaryUnit nCount :=
  (computableInPolyTime_length idSym).count_lt
    (pgetD (psymMap pfst (· == .jobSep)) psnd)

private lemma computableInPolyTime_delimBefore :
    ComputableInPolyTime (encodeProdList idSym unaryUnit) unaryUnit
      (fun p ↦ delimBefore p.1 p.2) :=
  (psnd (ea := idSym) (eb := unaryUnit)).count_lt
    (pgetD (psymMap (pfst.comp pfst) isDelim) psnd)

private lemma computableInPolyTime_tokNeg :
    ComputableInPolyTime (encodeProdList idSym unaryUnit) encodeBool
      (fun p ↦ tokNeg p.1 p.2) := by
  let enc1 := encodeProdList idSym unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hL : ComputableInPolyTime enc2 idSym (fun q ↦ q.1.1) := pfst.comp pfst
  have hk : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hp : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  exact (pfst.comp (computableInPolyTime_length idSym)).exists_lt
    ((pgetD (psymMap hL (· == .negSign)) hp).and
      (peq ((hL.prodMk hp).comp computableInPolyTime_delimBefore) hk))

private lemma computableInPolyTime_tokMag :
    ComputableInPolyTime (encodeProdList idSym unaryUnit) idB
      (fun p ↦ tokMag p.1 p.2) := by
  let enc1 := encodeProdList idSym unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hL : ComputableInPolyTime enc2 idSym (fun q ↦ q.1.1) := pfst.comp pfst
  have hk : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hp : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hcond := ((pgetD (psymMap hL isDelim) hp).not.and
    (pgetD (psymMap hL (· == .negSign)) hp).not).and
    (peq ((hL.prodMk hp).comp computableInPolyTime_delimBefore) hk)
  have hbit := pcons (pgetD (psymMap hL (· == .bit1)) hp) (pconst [])
  exact (pfst.comp (computableInPolyTime_length idSym)).build_flatMap_bool
    (ComputableInPolyTime.ite hcond hbit (pconst []))

private lemma computableInPolyTime_tokSgn :
    ComputableInPolyTime (encodeProdList idSym unaryUnit) idB
      (fun p ↦ tokSgn p.1 p.2) :=
  (computableInPolyTime_tokNeg.prodMk computableInPolyTime_tokMag).comp
    computableInPolyTime_sgnMk

/-! ### Permutation-Matrix Certificate Decoding and Schedule Simulation -/

private def validPermMatrix (n : ℕ) (w : List Bool) : Bool :=
  decide (w.length = n * n) &&
    ((List.range n).all fun r ↦
      decide (((List.range n).filter fun j ↦ w.getD (r * n + j) false).length = 1)) &&
    ((List.range n).all fun j ↦
      decide (((List.range n).filter fun r ↦ w.getD (r * n + j) false).length = 1))

private def selJob (n : ℕ) (w : List Bool) (r : ℕ) : ℕ :=
  ((List.range n).filter fun k ↦
    !((List.range (k + 1)).any fun j ↦ w.getD (r * n + j) false)).length

private lemma exists_unique_of_length_filter_eq_one {α : Type*} {xs : List α} {P : α → Bool}
    (h : (xs.filter P).length = 1) :
    ∃ x₀ ∈ xs, P x₀ = true ∧ ∀ x ∈ xs, P x = true → x = x₀ := by
  cases hf : xs.filter P with
  | nil => simp [hf] at h
  | cons x₀ rest =>
    have hr : rest = [] := by simpa [hf] using h
    rw [hr] at hf
    have hx₀ : x₀ ∈ xs ∧ P x₀ = true := List.mem_filter.mp (by rw [hf]; simp)
    exact ⟨x₀, hx₀.1, hx₀.2, fun x hx hPx ↦ by
      have hm : x ∈ [x₀] := hf ▸ List.mem_filter.mpr ⟨hx, hPx⟩
      simpa using hm⟩

private lemma length_filter_lt_range (n j₀ : ℕ) (hj₀ : j₀ ≤ n) :
    ((List.range n).filter fun k ↦ decide (k < j₀)).length = j₀ := by
  induction n with
  | zero =>
    have hz : j₀ = 0 := by omega
    subst hz; rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hlt : n < j₀
    · have heq : j₀ = n + 1 := by omega
      have hall : ((List.range n).filter fun k ↦ decide (k < j₀)) = List.range n :=
        List.filter_eq_self.mpr fun k hk ↦ decide_eq_true (by have := List.mem_range.mp hk; omega)
      rw [hall, List.length_append, List.length_range]; simp [hlt]; omega
    · simp [hlt, ih (by omega)]

private lemma selJob_eq_of_unique {n r j₀ : ℕ} {w : List Bool} (hj₀ : j₀ < n)
    (htrue : w.getD (r * n + j₀) false = true)
    (huniq : ∀ j < n, w.getD (r * n + j) false = true → j = j₀) :
    selJob n w r = j₀ := by
  have hfilt : ((List.range n).filter fun k ↦
      !((List.range (k + 1)).any fun j ↦ w.getD (r * n + j) false)) =
      (List.range n).filter fun k ↦ decide (k < j₀) := by
    refine List.filter_congr fun k hk ↦ ?_
    have hk_lt : k < n := List.mem_range.mp hk
    by_cases hkj : k < j₀
    · simp only [hkj, decide_true, Bool.not_eq_true', List.any_eq_false, List.mem_range]
      intro j hj
      cases hg : w.getD (r * n + j) false
      · decide
      · have hj_eq := huniq j (by omega) hg; omega
    · simp only [hkj, decide_false]
      rw [Bool.not_eq_false', List.any_eq_true]
      exact ⟨j₀, List.mem_range.mpr (by omega), htrue⟩
  rw [selJob, hfilt, length_filter_lt_range n j₀ (Nat.le_of_lt hj₀)]

private lemma validPermMatrix_spec {n : ℕ} {w : List Bool} (hv : validPermMatrix n w = true) :
    (∀ r < n, selJob n w r < n ∧ w.getD (r * n + selJob n w r) false = true) ∧
    ∃ π : List (Fin n), π.Perm (List.finRange n) ∧
      π.length = n ∧ ∀ (r : ℕ) (hr : r < π.length), (π[r]).1 = selJob n w r := by
  simp only [validPermMatrix, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv
  obtain ⟨⟨_, hrow⟩, hcol⟩ := hv
  have hrow_ex : ∀ r < n, selJob n w r < n ∧ w.getD (r * n + selJob n w r) false = true ∧
      ∀ j < n, w.getD (r * n + j) false = true → j = selJob n w r := fun r hr ↦ by
    obtain ⟨j₀, hj₀m, htrue, huniq⟩ := exists_unique_of_length_filter_eq_one (hrow r hr)
    have hj₀ : j₀ < n := List.mem_range.mp hj₀m
    have hs : selJob n w r = j₀ :=
      selJob_eq_of_unique hj₀ htrue fun j hj hg ↦ huniq j (List.mem_range.mpr hj) hg
    rw [hs]; exact ⟨hj₀, htrue, fun j hj hg ↦ huniq j (List.mem_range.mpr hj) hg⟩
  let f : Fin n → Fin n := fun r ↦ ⟨selJob n w r.1, (hrow_ex r.1 r.2).1⟩
  have hinj : Function.Injective f := fun r₁ r₂ heq ↦ by
    have hval : selJob n w r₁.1 = selJob n w r₂.1 := Fin.mk.inj heq
    let j := selJob n w r₁.1
    have hj : j < n := (hrow_ex r₁.1 r₁.2).1
    obtain ⟨r₀, _, _, hcuniq⟩ := exists_unique_of_length_filter_eq_one (hcol j hj)
    have hr1 : r₁.1 = r₀ := hcuniq r₁.1 (List.mem_range.mpr r₁.2) (hrow_ex r₁.1 r₁.2).2.1
    have hr2 : r₂.1 = r₀ :=
      hcuniq r₂.1 (List.mem_range.mpr r₂.2)
        (by dsimp only [j]; rw [hval]; exact (hrow_ex r₂.1 r₂.2).2.1)
    exact Fin.ext (hr1.trans hr2.symm)
  have hsurj : ∀ j : Fin n, j ∈ (List.finRange n).map f := fun j ↦ by
    obtain ⟨r₀, hr₀m, htrue, _⟩ := exists_unique_of_length_filter_eq_one (hcol j.1 j.2)
    have hr₀ : r₀ < n := List.mem_range.mp hr₀m
    have hs : selJob n w r₀ = j.1 := ((hrow_ex r₀ hr₀).2.2 j.1 j.2 htrue).symm
    exact List.mem_map.mpr ⟨⟨r₀, hr₀⟩, List.mem_finRange _, Fin.ext hs⟩
  have hperm : ((List.finRange n).map f).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map hinj) (List.nodup_finRange n)).mpr
      fun j ↦ ⟨fun _ ↦ List.mem_finRange j, fun _ ↦ hsurj j⟩
  exact ⟨fun r hr ↦ ⟨(hrow_ex r hr).1, (hrow_ex r hr).2.1⟩,
    (List.finRange n).map f, hperm, by simp, fun r hr ↦ by simp [f]⟩

private def permToMatrix {n : ℕ} (π : List (Fin n)) : List Bool :=
  (List.range n).flatMap fun r ↦
    (List.range n).map fun j ↦ decide (if hr : r < π.length then (π[r]).1 = j else false)

private lemma getD_flatMap_range_sq (n : ℕ) (g : ℕ → ℕ → Bool) :
    ((List.range n).flatMap fun r ↦ (List.range n).map (g r)).length = n * n ∧
    ∀ {r j : ℕ}, r < n → j < n →
      (((List.range n).flatMap fun r' ↦ (List.range n).map (g r')).getD (r * n + j) false) =
        g r j := by
  have haux : ∀ m : ℕ,
      ((List.range m).flatMap fun r ↦ (List.range n).map (g r)).length = m * n ∧
      ∀ {r j : ℕ}, r < m → j < n →
        (((List.range m).flatMap fun r' ↦ (List.range n).map (g r')).getD (r * n + j) false) =
          g r j := fun m ↦ by
    induction m with
    | zero => exact ⟨by simp, fun hr ↦ (Nat.not_lt_zero _ hr).elim⟩
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      refine ⟨by rw [List.length_append, ih.1, List.length_map, List.length_range]; ring,
        fun {r j} hr hj ↦ ?_⟩
      by_cases hrm : r < m
      · have hlt : r * n + j <
            ((List.range m).flatMap fun r' ↦ (List.range n).map (g r')).length := by
          rw [ih.1]
          calc r * n + j < r * n + n := Nat.add_lt_add_left hj _
            _ = (r + 1) * n := by ring
            _ ≤ m * n := Nat.mul_le_mul_right n hrm
        rw [List.getD_append _ _ _ _ hlt]
        exact ih.2 hrm hj
      · have heq : r = m := by omega
        subst heq
        have hle : ((List.range r).flatMap fun r' ↦ (List.range n).map (g r')).length ≤
            r * n + j := by rw [ih.1]; omega
        rw [List.getD_append_right _ _ _ _ hle, ih.1, Nat.add_sub_cancel_left,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa), List.getElem_map,
          List.getElem_range]
        rfl
  exact haux n

private lemma validPermMatrix_permToMatrix {n : ℕ} {π : List (Fin n)}
    (hperm : π.Perm (List.finRange n)) :
    (permToMatrix π).length = n * n ∧
    validPermMatrix n (permToMatrix π) = true ∧
    ∀ (r : ℕ) (hr : r < n),
      selJob n (permToMatrix π) r = (π[r]'(by simp [hperm.length_eq, hr])).1 := by
  have hlen : π.length = n := by simpa using hperm.length_eq
  have hnodup : π.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  let g : ℕ → ℕ → Bool := fun r j ↦ decide (if hr : r < π.length then (π[r]).1 = j else false)
  have hsq := getD_flatMap_range_sq n g
  have hrow_filt : ∀ (r : ℕ) (hr : r < n),
      ((List.range n).filter fun j ↦ (permToMatrix π).getD (r * n + j) false) =
        [(π[r]'(by omega)).1] := fun r hr ↦ by
    have hr' : r < π.length := by omega
    have hcongr : ((List.range n).filter fun j ↦ (permToMatrix π).getD (r * n + j) false) =
        (List.range n).filter fun j ↦ decide (j = (π[r]'hr').1) := by
      refine List.filter_congr fun j hj ↦ ?_
      rw [permToMatrix, hsq.2 hr (List.mem_range.mp hj)]
      simp only [g, hr', ↓reduceDIte]
      exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩
    rw [hcongr]
    have hsub : ∀ m : ℕ, (π[r]'hr').1 < m →
        ((List.range m).filter fun j ↦ decide (j = (π[r]'hr').1)) = [(π[r]'hr').1] := fun m hm ↦ by
      induction m with
      | zero => exact (Nat.not_lt_zero _ hm).elim
      | succ m ih =>
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
        by_cases hrm : (π[r]'hr').1 < m
        · have hne : m ≠ (π[r]'hr').1 := by omega
          simp [ih hrm, hne]
        · have heq : m = (π[r]'hr').1 := by omega
          have hnone : ((List.range m).filter fun j ↦ decide (j = (π[r]'hr').1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro j hj; simp [heq ▸ List.mem_range.mp hj |> Nat.ne_of_lt]
          rw [hnone]; simp [heq]
    exact hsub n (π[r]'hr').2
  have hcol_filt : ∀ (j : ℕ) (hj : j < n),
      (((List.range n).filter fun r ↦ (permToMatrix π).getD (r * n + j) false)).length = 1 :=
    fun j hj ↦ by
      have hmem : (⟨j, hj⟩ : Fin n) ∈ π := hperm.mem_iff.mpr (List.mem_finRange _)
      obtain ⟨r₀, hr₀, hget⟩ := List.getElem_of_mem hmem
      have hr₀n : r₀ < n := by omega
      have hcongr : ((List.range n).filter fun r ↦ (permToMatrix π).getD (r * n + j) false) =
          (List.range n).filter fun r ↦ decide (r = r₀) := by
        refine List.filter_congr fun r hr ↦ ?_
        have hrn : r < n := List.mem_range.mp hr
        have hr' : r < π.length := by omega
        rw [permToMatrix, hsq.2 hrn hj]
        simp only [g, hr', ↓reduceDIte]
        refine decide_eq_decide.mpr ⟨fun heq ↦ ?_,
          fun heq ↦ by subst heq; exact congrArg Fin.val hget⟩
        have hfeq : π[r]'hr' = π[r₀]'hr₀ := Fin.ext (heq.trans (congrArg Fin.val hget).symm)
        exact (List.Nodup.getElem_inj_iff hnodup).mp hfeq
      rw [hcongr]
      have hsub : ∀ m : ℕ, r₀ < m →
          ((List.range m).filter fun r ↦ decide (r = r₀)).length = 1 := fun m hm ↦ by
        induction m with
        | zero => exact (Nat.not_lt_zero _ hm).elim
        | succ m ih =>
          rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
          by_cases hrm : r₀ < m
          · have hne : m ≠ r₀ := by omega
            simp [ih hrm, hne]
          · have heq : m = r₀ := by omega
            have hnone : ((List.range m).filter fun r ↦ decide (r = r₀)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro r hr; simp [heq ▸ List.mem_range.mp hr |> Nat.ne_of_lt]
            rw [hnone]; simp [heq]
      exact hsub n hr₀n
  refine ⟨hsq.1, ?_, fun r hr ↦ ?_⟩
  · simp only [validPermMatrix, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    exact ⟨⟨hsq.1, fun r hr ↦ by rw [hrow_filt r hr]; rfl⟩, hcol_filt⟩
  · have hr' : r < π.length := by omega
    refine selJob_eq_of_unique (π[r]'hr').2 ?_ fun j hj hg ↦ ?_
    · rw [permToMatrix, hsq.2 hr (π[r]'hr').2]; simp [g, hr']
    · rw [permToMatrix, hsq.2 hr hj] at hg
      simp only [g, hr', ↓reduceDIte, decide_eq_true_eq] at hg
      exact hg.symm

private def startSimStep (p : (((List StepDetSymbol × List Bool) × ℕ) × ℕ) × List Bool) :
    List Bool :=
  let L := p.1.1.1.1
  let w := p.1.1.1.2
  let k := p.1.2
  let st := p.2
  let j := selJob (nCount L) w k
  let aj := tokSgn L (4 * j)
  let bj := tokSgn L (4 * j + 1)
  let hj := tokSgn L (4 * j + 2)
  let proc := if sgnLe st hj then aj else sgnAdd aj bj
  sgnAdd st proc

private def startSim (Lw : List StepDetSymbol × List Bool) (r : ℕ) : List Bool :=
  iterUnary startSimStep (fun _ ↦ []) (Lw, r) (min r (nCount Lw.1))

private lemma startSim_iter_props (Lw : List StepDetSymbol × List Bool) (r k : ℕ) :
    (iterUnary startSimStep (fun _ ↦ []) (Lw, r) k).length ≤ Lw.1.length + 3 + 2 * k := by
  rcases Lw with ⟨L, w⟩; dsimp only
  induction k with
  | zero => rw [iterUnary_zero]; simp
  | succ k ih =>
    rw [iterUnary_succ]; dsimp only [startSimStep]
    let j := selJob (nCount L) w k
    have haj := length_tokSgn_le L (4 * j)
    have hbj := length_tokSgn_le L (4 * j + 1)
    have hab := length_sgnAdd_le (tokSgn L (4 * j)) (tokSgn L (4 * j + 1))
    let proc := if sgnLe (iterUnary startSimStep (fun _ ↦ []) ((L, w), r) k) (tokSgn L (4 * j + 2))
      then tokSgn L (4 * j) else sgnAdd (tokSgn L (4 * j)) (tokSgn L (4 * j + 1))
    have hproc : proc.length ≤ L.length + 3 := by dsimp only [proc]; split_ifs <;> omega
    have hst := length_sgnAdd_le (iterUnary startSimStep (fun _ ↦ []) ((L, w), r) k) proc
    change (sgnAdd (iterUnary startSimStep (fun _ ↦ []) ((L, w), r) k) proc).length ≤
      L.length + 3 + 2 * (k + 1)
    omega

private lemma length_startSim_le (Lw : List StepDetSymbol × List Bool) (r : ℕ) :
    (startSim Lw r).length ≤ 3 * Lw.1.length + 3 := by
  have hn : nCount Lw.1 ≤ Lw.1.length := (List.length_filter_le _ _).trans (by simp)
  have hm : min r (nCount Lw.1) ≤ Lw.1.length := (Nat.min_le_right _ _).trans hn
  have h := startSim_iter_props Lw r (min r (nCount Lw.1))
  dsimp only [startSim]; omega

private def totalTardStep (p : ((List StepDetSymbol × List Bool) × ℕ) × List Bool) : List Bool :=
  let L := p.1.1.1
  let w := p.1.1.2
  let k := p.1.2
  let tot := p.2
  let st := startSim p.1.1 k
  let j := selJob (nCount L) w k
  let aj := tokSgn L (4 * j)
  let bj := tokSgn L (4 * j + 1)
  let hj := tokSgn L (4 * j + 2)
  let dj := tokSgn L (4 * j + 3)
  let proc := if sgnLe st hj then aj else sgnAdd aj bj
  let comp := sgnAdd st proc
  let tard := sgnMaxZero (sgnSub comp dj)
  sgnAdd tot tard

private def totalTardSim (Lw : List StepDetSymbol × List Bool) : List Bool :=
  iterUnary totalTardStep (fun _ ↦ []) Lw (nCount Lw.1)

private lemma totalTard_iter_len (Lw : List StepDetSymbol × List Bool) (k : ℕ) :
    (iterUnary totalTardStep (fun _ ↦ []) Lw k).length ≤ 3 * Lw.1.length + 9 + 2 * k := by
  rcases Lw with ⟨L, w⟩; dsimp only
  induction k with
  | zero => rw [iterUnary_zero]; simp
  | succ k ih =>
    rw [iterUnary_succ]; dsimp only [totalTardStep]
    let j := selJob (nCount L) w k
    have hst := length_startSim_le (L, w) k
    dsimp only at hst
    have haj := length_tokSgn_le L (4 * j)
    have hbj := length_tokSgn_le L (4 * j + 1)
    have hdj := length_tokSgn_le L (4 * j + 3)
    have hab := length_sgnAdd_le (tokSgn L (4 * j)) (tokSgn L (4 * j + 1))
    let proc := if sgnLe (startSim (L, w) k) (tokSgn L (4 * j + 2))
      then tokSgn L (4 * j) else sgnAdd (tokSgn L (4 * j)) (tokSgn L (4 * j + 1))
    have hproc : proc.length ≤ L.length + 3 := by dsimp only [proc]; split_ifs <;> omega
    let comp := sgnAdd (startSim (L, w) k) proc
    have hcomp : comp.length ≤ max (startSim (L, w) k).length proc.length + 2 :=
      length_sgnAdd_le (startSim (L, w) k) proc
    have hsub := length_sgnSub_le comp (tokSgn L (4 * j + 3))
    let tard := sgnMaxZero (sgnSub comp (tokSgn L (4 * j + 3)))
    have hmax : tard.length ≤ (sgnSub comp (tokSgn L (4 * j + 3))).length :=
      length_sgnMaxZero_le (sgnSub comp (tokSgn L (4 * j + 3)))
    have htot := length_sgnAdd_le (iterUnary totalTardStep (fun _ ↦ []) (L, w) k) tard
    change (sgnAdd (iterUnary totalTardStep (fun _ ↦ []) (L, w) k) tard).length ≤
      3 * L.length + 9 + 2 * (k + 1)
    omega

private def verifyWords (Lw : List StepDetSymbol × List Bool) : Bool :=
  validPermMatrix (nCount Lw.1) Lw.2 &&
    sgnLe (totalTardSim Lw) (tokSgn Lw.1 (4 * nCount Lw.1 + 1))

private lemma computableInPolyTime_validPermMatrix :
    ComputableInPolyTime (encodeProdList unaryUnit idB) encodeBool
      (fun p ↦ validPermMatrix p.1 p.2) := by
  let enc0 := encodeProdList unaryUnit idB
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit Prod.fst := pfst
  have hw0 : ComputableInPolyTime enc0 idB Prod.snd := psnd
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hw2 : ComputableInPolyTime enc2 idB (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hrow_cnt := hn1.count_lt (pgetD hw2 (padd (pmul hi2 hn2) hj2))
  have hcol_cnt := hn1.count_lt (pgetD hw2 (padd (pmul hj2 hn2) hi2))
  exact ((peq (plen hw0) (pmul hn0 hn0)).and
    (hn0.forall_lt (peq hrow_cnt (pconst 1)))).and
    (hn0.forall_lt (peq hcol_cnt (pconst 1)))

private lemma computableInPolyTime_selJob :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit idB) unaryUnit) unaryUnit
      (fun p ↦ selJob p.1.1 p.1.2 p.2) := by
  let enc0 := encodeProdList (encodeProdList unaryUnit idB) unaryUnit
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hw2 : ComputableInPolyTime enc2 idB (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hr2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hk1 : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hany := (padd hk1 (pconst 1)).exists_lt (pgetD hw2 (padd (pmul hr2 hn2) hj2))
  exact hn0.count_lt hany.not

private lemma computableInPolyTime_startSim :
    ComputableInPolyTime (encodeProdList (encodeProdList idSym idB) unaryUnit) idB
      (fun p ↦ startSim p.1 p.2) := by
  let enc0 := encodeProdList (encodeProdList idSym idB) unaryUnit
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 idB
  have hr0 : ComputableInPolyTime enc0 unaryUnit Prod.snd := psnd
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ nCount p.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_nCount
  have hmin : ComputableInPolyTime enc0 unaryUnit (fun p ↦ min p.2 (nCount p.1.1)) :=
    (ComputableInPolyTime.ite (ple hr0 hn0) hr0 hn0).of_eq fun p ↦ by
      by_cases h : p.2 ≤ nCount p.1.1 <;> simp [h, Nat.le_of_not_le]
  have hL : ComputableInPolyTime enc2 idSym (fun p ↦ p.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hw : ComputableInPolyTime enc2 idB (fun p ↦ p.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hk : ComputableInPolyTime enc2 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime enc2 idB Prod.snd := psnd
  have hj := (((hL.comp computableInPolyTime_nCount).prodMk hw).prodMk hk).comp
    computableInPolyTime_selJob
  have hc4 : ComputableInPolyTime enc2 unaryUnit (fun _ ↦ 4) := pconst 4
  have haj := (hL.prodMk (pmul hc4 hj)).comp computableInPolyTime_tokSgn
  have hbj := (hL.prodMk (padd (pmul hc4 hj) (pconst 1))).comp computableInPolyTime_tokSgn
  have hhj := (hL.prodMk (padd (pmul hc4 hj) (pconst 2))).comp computableInPolyTime_tokSgn
  have hproc := ComputableInPolyTime.ite
    ((hst.prodMk hhj).comp computableInPolyTime_sgnLe)
    haj ((haj.prodMk hbj).comp computableInPolyTime_sgnAdd)
  have hstep : ComputableInPolyTime enc2 idB startSimStep :=
    (hst.prodMk hproc).comp computableInPolyTime_sgnAdd
  exact hmin.iterate_unary (pconst []) hstep (Polynomial.C 3 * Polynomial.X + Polynomial.C 3)
    fun ⟨⟨L, w⟩, r⟩ k hk_le ↦ by
      dsimp only at hk_le
      have hn : nCount L ≤ L.length := (List.length_filter_le _ _).trans (by simp)
      have hkL : k ≤ L.length := hk_le.trans ((Nat.min_le_right _ _).trans hn)
      have hlen := startSim_iter_props (L, w) r k
      dsimp only at hlen
      simp only [enc0, length_encodeProdList, idSym, idB, id_eq, length_unaryUnit,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega

private lemma computableInPolyTime_totalTardSim :
    ComputableInPolyTime (encodeProdList idSym idB) idB totalTardSim := by
  let enc0 := encodeProdList idSym idB
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 idB
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ nCount p.1) :=
    pfst.comp computableInPolyTime_nCount
  have hLw : ComputableInPolyTime enc2 enc0 (fun p ↦ p.1.1) := pfst.comp pfst
  have hL : ComputableInPolyTime enc2 idSym (fun p ↦ p.1.1.1) := hLw.comp pfst
  have hw : ComputableInPolyTime enc2 idB (fun p ↦ p.1.1.2) := hLw.comp psnd
  have hk : ComputableInPolyTime enc2 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have htot : ComputableInPolyTime enc2 idB Prod.snd := psnd
  have hst := (hLw.prodMk hk).comp computableInPolyTime_startSim
  have hj := (((hL.comp computableInPolyTime_nCount).prodMk hw).prodMk hk).comp
    computableInPolyTime_selJob
  have hc4 : ComputableInPolyTime enc2 unaryUnit (fun _ ↦ 4) := pconst 4
  have haj := (hL.prodMk (pmul hc4 hj)).comp computableInPolyTime_tokSgn
  have hbj := (hL.prodMk (padd (pmul hc4 hj) (pconst 1))).comp computableInPolyTime_tokSgn
  have hhj := (hL.prodMk (padd (pmul hc4 hj) (pconst 2))).comp computableInPolyTime_tokSgn
  have hdj := (hL.prodMk (padd (pmul hc4 hj) (pconst 3))).comp computableInPolyTime_tokSgn
  have hproc := ComputableInPolyTime.ite
    ((hst.prodMk hhj).comp computableInPolyTime_sgnLe)
    haj ((haj.prodMk hbj).comp computableInPolyTime_sgnAdd)
  have hcomp := (hst.prodMk hproc).comp computableInPolyTime_sgnAdd
  have htard := ((hcomp.prodMk hdj).comp computableInPolyTime_sgnSub).comp
    computableInPolyTime_sgnMaxZero
  have hstep : ComputableInPolyTime enc2 idB totalTardStep :=
    (htot.prodMk htard).comp computableInPolyTime_sgnAdd
  exact hn0.iterate_unary (pconst []) hstep (Polynomial.C 5 * Polynomial.X + Polynomial.C 9)
    fun ⟨L, w⟩ k hk_le ↦ by
      dsimp only at hk_le
      have hn : nCount L ≤ L.length := (List.length_filter_le _ _).trans (by simp)
      have hkL : k ≤ L.length := hk_le.trans hn
      have hlen := totalTard_iter_len (L, w) k
      dsimp only at hlen
      simp only [enc0, length_encodeProdList, idSym, idB, id_eq,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega

private lemma computableInPolyTime_verifyWords :
    ComputableInPolyTime (encodeProdList idSym idB) encodeBool verifyWords := by
  let enc0 := encodeProdList idSym idB
  have hn : ComputableInPolyTime enc0 unaryUnit (fun p ↦ nCount p.1) :=
    pfst.comp computableInPolyTime_nCount
  have hv := (hn.prodMk psnd).comp computableInPolyTime_validPermMatrix
  have hthr := (pfst.prodMk (padd (pmul (pconst 4) hn) (pconst 1))).comp
    computableInPolyTime_tokSgn
  exact hv.and ((computableInPolyTime_totalTardSim.prodMk hthr).comp computableInPolyTime_sgnLe)

private lemma sgnVal_totalTardSim_eq (inst : StepDetTardinessDecision) (w : List Bool)
    {π : List (Fin inst.jobs.length)} (hlen : π.length = inst.jobs.length)
    (hsel : ∀ (k : ℕ) (hk : k < π.length), (π[k]).1 = selJob inst.jobs.length w k) :
    sgnVal (totalTardSim (encodeStepDetTardiness inst, w)) =
      stepTotalTardiness (fun j ↦ (inst.jobs[j]).1) (fun j ↦ (inst.jobs[j]).2.1)
        (fun j ↦ (inst.jobs[j]).2.2.1) (fun j ↦ (inst.jobs[j]).2.2.2) π := by
  let L := encodeStepDetTardiness inst
  let n := inst.jobs.length
  let a : Fin n → ℤ := fun j ↦ (inst.jobs[j]).1
  let b : Fin n → ℤ := fun j ↦ (inst.jobs[j]).2.1
  let h : Fin n → ℤ := fun j ↦ (inst.jobs[j]).2.2.1
  let d : Fin n → ℤ := fun j ↦ (inst.jobs[j]).2.2.2
  have hn_eq : nCount L = n := nCount_encodeStepDetTardiness inst
  have htok := (extractToken_encodeStepDetTardiness_jobs inst.jobs inst.threshold).1
  have hstart : ∀ r ≤ n,
      sgnVal (startSim (L, w) r) = stepMakespan a b h (π.take r) := fun r hr ↦ by
    have hmin : min r (nCount L) = r := by rw [hn_eq]; exact Nat.min_eq_left hr
    rw [startSim, hmin]
    have haux : ∀ k ≤ r,
        sgnVal (iterUnary startSimStep (fun _ ↦ []) ((L, w), r) k) =
          stepMakespan a b h (π.take k) := fun k hk ↦ by
      induction k with
      | zero => simp [iterUnary_zero]
      | succ k ih =>
        have hkπ : k < π.length := by omega
        rw [iterUnary_succ]; dsimp only [startSimStep]
        rw [hn_eq, ← hsel k hkπ]
        let jk : Fin n := π[k]'hkπ
        have hjk := htok jk.1 jk.2
        have haj : sgnVal (tokSgn L (4 * jk.1)) = a jk :=
          sgnVal_tokSgn_of_extractToken (by simpa [L, encodeStepDetTardiness_def, a] using hjk.1)
        have hbj : sgnVal (tokSgn L (4 * jk.1 + 1)) = b jk :=
          sgnVal_tokSgn_of_extractToken (by simpa [L, encodeStepDetTardiness_def, b] using hjk.2.1)
        have hhj : sgnVal (tokSgn L (4 * jk.1 + 2)) = h jk :=
          sgnVal_tokSgn_of_extractToken
            (by simpa [L, encodeStepDetTardiness_def, h] using hjk.2.2.1)
        rw [sgnVal_sgnAdd, ih (by omega), sgnLe_eq_decide, ih (by omega), hhj,
          List.take_succ_eq_append_getElem hkπ]
        conv_rhs =>
          rw [stepMakespan_def, stepMakespanAux_append, ← stepMakespan_def, stepMakespanAux_cons,
            stepMakespanAux_nil]
        congr 1
        change sgnVal (if decide (stepMakespan a b h (π.take k) ≤ h jk) then
            tokSgn L (4 * jk.1) else sgnAdd (tokSgn L (4 * jk.1)) (tokSgn L (4 * jk.1 + 1))) =
          stepProcTime a b h jk (stepMakespan a b h (π.take k))
        by_cases hle : stepMakespan a b h (π.take k) ≤ h jk
        · simp [hle, haj, stepProcTime_apply]
        · simp [hle, sgnVal_sgnAdd, haj, hbj, stepProcTime_apply]
    exact haux r le_rfl
  rw [totalTardSim, hn_eq]
  have htot : ∀ k ≤ n,
      sgnVal (iterUnary totalTardStep (fun _ ↦ []) (L, w) k) =
        stepTotalTardiness a b h d (π.take k) := fun k hk ↦ by
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      have hkπ : k < π.length := by omega
      rw [iterUnary_succ]; dsimp only [totalTardStep]
      rw [hn_eq, ← hsel k hkπ]
      let jk : Fin n := π[k]'hkπ
      have hjk := htok jk.1 jk.2
      have haj : sgnVal (tokSgn L (4 * jk.1)) = a jk :=
        sgnVal_tokSgn_of_extractToken (by simpa [L, encodeStepDetTardiness_def, a] using hjk.1)
      have hbj : sgnVal (tokSgn L (4 * jk.1 + 1)) = b jk :=
        sgnVal_tokSgn_of_extractToken (by simpa [L, encodeStepDetTardiness_def, b] using hjk.2.1)
      have hhj : sgnVal (tokSgn L (4 * jk.1 + 2)) = h jk :=
        sgnVal_tokSgn_of_extractToken (by simpa [L, encodeStepDetTardiness_def, h] using hjk.2.2.1)
      have hdj : sgnVal (tokSgn L (4 * jk.1 + 3)) = d jk :=
        sgnVal_tokSgn_of_extractToken (by simpa [L, encodeStepDetTardiness_def, d] using hjk.2.2.2)
      have hst_eq := hstart k (by omega)
      have hproc_eq : sgnVal (if sgnLe (startSim (L, w) k) (tokSgn L (4 * jk.1 + 2)) then
          tokSgn L (4 * jk.1) else sgnAdd (tokSgn L (4 * jk.1)) (tokSgn L (4 * jk.1 + 1))) =
          stepProcTime a b h jk (stepMakespan a b h (π.take k)) := by
        rw [sgnLe_eq_decide, hst_eq, hhj]
        by_cases hle : stepMakespan a b h (π.take k) ≤ h jk
        · simp [hle, haj, stepProcTime_apply]
        · simp [hle, sgnVal_sgnAdd, haj, hbj, stepProcTime_apply]
      rw [sgnVal_sgnAdd, ih (by omega), sgnVal_sgnMaxZero, sgnVal_sgnSub, sgnVal_sgnAdd,
        hst_eq, hproc_eq, hdj, List.take_succ_eq_append_getElem hkπ, stepTotalTardiness_append,
        stepTotalTardinessAux_cons, stepTotalTardinessAux_nil, add_zero, tardiness_apply]
  rw [htot n le_rfl, List.take_of_length_le (by omega)]

/-- Unconditional membership of `stepDetTardinessLanguage` in $\mathrm{NP}$ under
`encodeStepDetTardiness`, verified via $n \times n$ permutation-matrix certificates and signed
binary `ArrayMachine` schedule simulation. -/
theorem inNP_stepDetTardinessLanguage : InNP encodeStepDetTardiness stepDetTardinessLanguage := by
  rw [inNP_iff]
  let V : StepDetTardinessDecision × List Bool → Bool :=
    fun p ↦ verifyWords (encodeStepDetTardiness p.1, p.2)
  have henc : ComputableInPolyTime encodeStepDetTardiness idSym encodeStepDetTardiness :=
    (computableInPolyTime_id idSym).reencode fun _ ↦ rfl
  have hV : ComputableInPolyTime (encodeProdList encodeStepDetTardiness id) encodeBool V :=
    (((pfst (ea := encodeStepDetTardiness) (eb := idB)).comp henc).prodMk
      (psnd (ea := encodeStepDetTardiness) (eb := idB))).comp computableInPolyTime_verifyWords
  refine ⟨Polynomial.X ^ 2, V, hV, fun inst ↦ ?_⟩
  let L := encodeStepDetTardiness inst
  have hn_eq : nCount L = inst.jobs.length := nCount_encodeStepDetTardiness inst
  have hthr : sgnVal (tokSgn L (4 * inst.jobs.length + 1)) = inst.threshold :=
    sgnVal_tokSgn_of_extractToken
      (by simpa [L, encodeStepDetTardiness_def] using
        (extractToken_encodeStepDetTardiness_jobs inst.jobs inst.threshold).2)
  rw [mem_stepDetTardinessLanguage_iff]
  constructor
  · rintro ⟨π, hperm, hle⟩
    obtain ⟨hw_len, hvalid, hsel⟩ := validPermMatrix_permToMatrix hperm
    refine ⟨permToMatrix π, ?_, ?_⟩
    · simp only [hw_len, Polynomial.eval_pow, Polynomial.eval_X]
      have hnL : inst.jobs.length ≤ L.length := by
        rw [← hn_eq]; exact (List.length_filter_le _ _).trans (by simp)
      calc inst.jobs.length * inst.jobs.length
          ≤ L.length * L.length := Nat.mul_le_mul hnL hnL
        _ = L.length ^ 2 := (sq L.length).symm
    · dsimp only [V, verifyWords]
      rw [Bool.and_eq_true, hn_eq]
      refine ⟨hvalid, ?_⟩
      rw [sgnLe_eq_decide, hthr, decide_eq_true_eq,
        sgnVal_totalTardSim_eq inst (permToMatrix π) (by simpa using hperm.length_eq)
          fun k hk ↦ (hsel k (by simpa [hperm.length_eq] using hk)).symm]
      exact hle
  · rintro ⟨w, _, hv⟩
    dsimp only [V, verifyWords] at hv
    rw [Bool.and_eq_true, hn_eq] at hv
    obtain ⟨_, π, hperm, hlen, hsel⟩ := validPermMatrix_spec hv.1
    refine ⟨π, hperm, ?_⟩
    rw [sgnLe_eq_decide, hthr, decide_eq_true_eq,
      sgnVal_totalTardSim_eq inst w hlen hsel] at hv
    exact hv.2

/-! ### Zero-Due-Date Transfer for `inNP_stepDetCompletionLanguage` -/

private lemma stepTotalCompletionTimeAux_map {J₁ J₂ R : Type*} [AddCommMonoid R] [LinearOrder R]
    (f : J₁ → J₂) (a b h : J₂ → R) (t : R) (π : List J₁) :
    stepTotalCompletionTimeAux a b h t (π.map f) =
      stepTotalCompletionTimeAux (a ∘ f) (b ∘ f) (h ∘ f) t π := by
  induction π generalizing t with
  | nil => simp [stepTotalCompletionTimeAux_nil]
  | cons x xs ih =>
    simp [stepTotalCompletionTimeAux_cons, stepProcTime_apply, ih]

private def completionToZeroDueTardiness (inst : StepDetCompletionDecision) :
    StepDetTardinessDecision where
  jobs := inst.jobs.map fun t ↦ ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ), 0)
  threshold := (inst.threshold : ℤ)

private lemma completionToZeroDueTardiness_mem_iff (inst : StepDetCompletionDecision) :
    inst ∈ stepDetCompletionLanguage ↔
      completionToZeroDueTardiness inst ∈ stepDetTardinessLanguage := by
  rw [mem_stepDetCompletionLanguage_iff, mem_stepDetTardinessLanguage_iff]
  have hlen : (completionToZeroDueTardiness inst).jobs.length = inst.jobs.length := by
    simp [completionToZeroDueTardiness]
  have hfin_cast : ∀ {n m : ℕ} (h : n = m),
      (List.finRange n).map (Fin.cast h) = List.finRange m := by
    intro n m h; subst h; simp
  have heval : ∀ π : List (Fin (completionToZeroDueTardiness inst).jobs.length),
      stepTotalTardiness (fun j ↦ ((completionToZeroDueTardiness inst).jobs[j]).1)
        (fun j ↦ ((completionToZeroDueTardiness inst).jobs[j]).2.1)
        (fun j ↦ ((completionToZeroDueTardiness inst).jobs[j]).2.2.1)
        (fun j ↦ ((completionToZeroDueTardiness inst).jobs[j]).2.2.2) π =
      ((stepTotalCompletionTime (fun j ↦ (inst.jobs[j]).1) (fun j ↦ (inst.jobs[j]).2.1)
        (fun j ↦ (inst.jobs[j]).2.2) (π.map (Fin.cast hlen)) : ℕ) : ℤ) := fun π ↦ by
    have ha : (fun j : Fin (completionToZeroDueTardiness inst).jobs.length ↦
        ((completionToZeroDueTardiness inst).jobs[j]).1) =
        (fun j : Fin inst.jobs.length ↦ ((inst.jobs[j]).1 : ℤ)) ∘ Fin.cast hlen :=
      funext fun j ↦ by
        change ((inst.jobs.map fun t ↦ ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ), (0 : ℤ)))[j.1]).1 =
          (inst.jobs[j.1]).1
        simp
    have hb : (fun j : Fin (completionToZeroDueTardiness inst).jobs.length ↦
        ((completionToZeroDueTardiness inst).jobs[j]).2.1) =
        (fun j : Fin inst.jobs.length ↦ ((inst.jobs[j]).2.1 : ℤ)) ∘ Fin.cast hlen :=
      funext fun j ↦ by
        change ((inst.jobs.map fun t ↦ ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ), (0 : ℤ)))[j.1]).2.1 =
          (inst.jobs[j.1]).2.1
        simp
    have hh : (fun j : Fin (completionToZeroDueTardiness inst).jobs.length ↦
        ((completionToZeroDueTardiness inst).jobs[j]).2.2.1) =
        (fun j : Fin inst.jobs.length ↦ ((inst.jobs[j]).2.2 : ℤ)) ∘ Fin.cast hlen :=
      funext fun j ↦ by
        change
          ((inst.jobs.map fun t ↦ ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ), (0 : ℤ)))[j.1]).2.2.1 =
            (inst.jobs[j.1]).2.2
        simp
    have hd : (fun j : Fin (completionToZeroDueTardiness inst).jobs.length ↦
        ((completionToZeroDueTardiness inst).jobs[j]).2.2.2) = fun _ ↦ (0 : ℤ) :=
      funext fun j ↦ by
        change
          ((inst.jobs.map fun t ↦ ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ), (0 : ℤ)))[j.1]).2.2.2 = 0
        simp
    rw [ha, hb, hh, hd, stepTotalTardiness_zero_eq_stepTotalCompletionTime
      (fun j _ ↦ by simp [Function.comp_apply])
      (fun j _ ↦ by simp [Function.comp_apply]),
      stepTotalCompletionTime_def, ← stepTotalCompletionTimeAux_map,
      ← stepTotalCompletionTime_def, stepTotalCompletionTime_natCast]
  constructor
  · rintro ⟨π, hperm, hle⟩
    refine ⟨π.map (Fin.cast hlen.symm),
      by simpa only [hfin_cast hlen.symm] using hperm.map (Fin.cast hlen.symm), ?_⟩
    rw [heval, List.map_map]
    have hid : (Fin.cast hlen ∘ Fin.cast hlen.symm) = id := funext fun _ ↦ by ext; simp
    rw [hid, List.map_id]; exact Int.ofNat_le.mpr hle
  · rintro ⟨π, hperm, hle⟩
    rw [heval] at hle
    exact ⟨π.map (Fin.cast hlen),
      by simpa only [hfin_cast hlen] using hperm.map (Fin.cast hlen),
      Int.ofNat_le.mp hle⟩

private def expandZeroDueSym (s : StepDetSymbol) : List StepDetSymbol :=
  if s == .jobSep then [.fieldSep, .bit0, .jobSep] else [s]

private lemma encodeStepDetTardiness_completionToZeroDue (inst : StepDetCompletionDecision) :
    encodeStepDetTardiness (completionToZeroDueTardiness inst) =
      (encodeStepDetCompletion inst).flatMap expandZeroDueSym := by
  have hnot : ∀ {A : List StepDetSymbol}, StepDetSymbol.jobSep ∉ A →
      A.flatMap expandZeroDueSym = A := by
    intro A hA; induction A with
    | nil => rfl
    | cons a as ih =>
      have ha : (a == .jobSep) = false := beq_false_of_ne fun heq ↦ hA (heq ▸ List.mem_cons_self)
      simp [expandZeroDueSym, ha, ih fun hm ↦ hA (List.mem_cons_of_mem a hm)]
  rw [encodeStepDetTardiness_def, encodeStepDetCompletion_def, completionToZeroDueTardiness,
    List.flatMap_map, List.flatMap_append, List.flatMap_append, List.flatMap_assoc,
    hnot (jobSep_notMem_encodeNatBin inst.threshold), encodeIntBin_natCast]
  have hthr : ([StepDetSymbol.threshSep]).flatMap expandZeroDueSym = [.threshSep] := rfl
  rw [hthr]; congr 2; refine List.flatMap_congr fun t _ ↦ ?_
  simp only [List.flatMap_append, hnot (jobSep_notMem_encodeNatBin _), encodeIntBin_natCast,
    encodeIntBin_zero]
  have hf : ([StepDetSymbol.fieldSep]).flatMap expandZeroDueSym = [.fieldSep] := rfl
  have hj : ([StepDetSymbol.jobSep]).flatMap expandZeroDueSym = [.fieldSep, .bit0, .jobSep] := rfl
  rw [hf, hj]; simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma list_flatMap_eq_range_getD {α β : Type*} (L : List α) (d : α) (g : α → List β) :
    L.flatMap g = (List.range L.length).flatMap fun p ↦ g (L.getD p d) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.getD_cons_zero, List.flatMap_map, ih]
    rfl

private lemma computableInPolyTime_completionToZeroDue :
    ComputableInPolyTime encodeStepDetCompletion encodeStepDetTardiness
      completionToZeroDueTardiness := by
  let gBits : StepDetSymbol → List Bool := fun s ↦ (expandZeroDueSym s).flatMap symToRevTriplet
  let buildRev : List StepDetSymbol → List Bool := fun L ↦
    ((List.range L.length).flatMap fun p ↦ gBits (L.getD p .bit0)).reverse
  let enc1 := encodeProdList idSym unaryUnit
  have hL : ComputableInPolyTime enc1 idSym Prod.fst := pfst
  have hp : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
  have hchunk : ComputableInPolyTime enc1 idB (fun q ↦ gBits (q.1.getD q.2 .bit0)) := by
    have hb1 := pgetD (psymMap hL (· == .bit1)) hp
    have hns := pgetD (psymMap hL (· == .negSign)) hp
    have hfs := pgetD (psymMap hL (· == .fieldSep)) hp
    have hjs := pgetD (psymMap hL (· == .jobSep)) hp
    have hts := pgetD (psymMap hL (· == .threshSep)) hp
    refine (ComputableInPolyTime.ite hb1 (pconst (gBits .bit1)) <|
      ComputableInPolyTime.ite hns (pconst (gBits .negSign)) <|
      ComputableInPolyTime.ite hfs (pconst (gBits .fieldSep)) <|
      ComputableInPolyTime.ite hjs (pconst (gBits .jobSep)) <|
      ComputableInPolyTime.ite hts (pconst (gBits .threshSep)) <|
      pconst (gBits .bit0)).of_eq fun ⟨L, p⟩ ↦ ?_
    have hget : ∀ q : StepDetSymbol → Bool, q .bit0 = false →
        (L.map q).getD p false = q (L.getD p .bit0) := fun q hq0 ↦ by
      by_cases hlt : p < L.length <;> simp [List.getD_eq_getElem?_getD, hlt, hq0]
    dsimp only
    rw [hget (· == .bit1) rfl, hget (· == .negSign) rfl, hget (· == .fieldSep) rfl,
      hget (· == .jobSep) rfl, hget (· == .threshSep) rfl]
    cases L.getD p .bit0 <;> rfl
  have hbuild : ComputableInPolyTime idSym idB buildRev :=
    ((computableInPolyTime_length idSym).build_flatMap_bool hchunk).comp
      computableInPolyTime_list_reverse
  exact (hbuild.comp computableInPolyTime_revDecode).reencode fun inst ↦ by
    dsimp only [Function.comp_apply, buildRev, gBits]
    rw [← list_flatMap_eq_range_getD (encodeStepDetCompletion inst) .bit0
      (fun s ↦ (expandZeroDueSym s).flatMap symToRevTriplet), ← List.flatMap_assoc,
      revDecode_flatMap_reverse, encodeStepDetTardiness_completionToZeroDue]

/-- Unconditional membership of `stepDetCompletionLanguage` in $\mathrm{NP}$ under
`encodeStepDetCompletion`. -/
theorem inNP_stepDetCompletionLanguage :
    InNP encodeStepDetCompletion stepDetCompletionLanguage := by
  exact InNP.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨completionToZeroDueTardiness, computableInPolyTime_completionToZeroDue,
        completionToZeroDueTardiness_mem_iff⟩)
    inNP_stepDetTardinessLanguage

end CertificateVerification

end Scheduling
