module

public import PaperLib.Computability.CommunicationComplexity.LogRank.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aho--Ullman--Yannakakis Protocol Simulation and Protocol Log-Rank Bridge

Constructive deterministic protocol simulation from a disjoint monochromatic `1`-rectangle
partition (`Matrix.exists_interactiveProtocol_of_binaryRank`), yielding the implication
`Matrix.LogRankConjecture → Matrix.ProtocolLogRankConjecture` and equivalence
`Matrix.logRankConjecture_iff_protocol`.
-/

public section

open scoped BigOperators

namespace Matrix

section ProtocolBridge

open CommunicationComplexity

private def decodeFin {b : ℕ} (v : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if v i then 2 ^ i.1 else 0

private lemma decodeFin_encode {b n : ℕ} (hn : n < 2 ^ b) :
    decodeFin (fun i : Fin b ↦ Nat.testBit n i.1) = n := by
  induction b generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at hn
    obtain rfl : n = 0 := by omega
    simp [decodeFin]
  | succ b ih =>
    rw [decodeFin, Fin.sum_univ_succ]
    have hdiv : n / 2 < 2 ^ b := by rw [Nat.pow_succ] at hn; omega
    have ih' := ih hdiv
    simp only [decodeFin] at ih'
    have htail : (∑ i : Fin b, if Nat.testBit n i.succ.1 then 2 ^ i.succ.1 else 0) =
        2 * ∑ i : Fin b, if Nat.testBit (n / 2) i.1 then 2 ^ i.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, Nat.testBit_succ]
      split_ifs <;> ring
    rw [htail, ih']
    have h0 : Nat.testBit n (0 : Fin (b + 1)).1 = decide (n % 2 = 1) := by
      simp [Nat.testBit_zero]
    rw [h0, Fin.val_zero, pow_zero]
    by_cases hmod : n % 2 = 1
    · simp only [hmod, decide_true, ↓reduceIte]; omega
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private def decodeOpt (p b : ℕ) (v : Fin b → Bool) : Option (Fin p) :=
  let k := decodeFin v
  if hk : 0 < k ∧ k ≤ p then some ⟨k - 1, by omega⟩ else none

private def encodeOpt {p : ℕ} (b : ℕ) (x : Option (Fin p)) (i : Fin b) : Bool :=
  match x with
  | none => false
  | some l => Nat.testBit (l.1 + 1) i.1

private lemma decodeOpt_encodeOpt_none (p b : ℕ) :
    decodeOpt p b (encodeOpt b (none : Option (Fin p))) = none := by
  have hz : decodeFin (encodeOpt b (none : Option (Fin p))) = 0 := by simp [decodeFin, encodeOpt]
  simp [decodeOpt, hz]

private lemma decodeOpt_encodeOpt_some {p b : ℕ} (hb : p + 1 ≤ 2 ^ b) (l : Fin p) :
    decodeOpt p b (encodeOpt b (some l)) = some l := by
  have hlt : l.1 + 1 < 2 ^ b := by omega
  have heq : decodeFin (encodeOpt b (some l)) = l.1 + 1 := by
    change decodeFin (fun i : Fin b ↦ Nat.testBit (l.1 + 1) i.1) = l.1 + 1
    exact decodeFin_encode hlt
  have hcond : 0 < l.1 + 1 ∧ l.1 + 1 ≤ p := ⟨by omega, l.isLt⟩
  simp [decodeOpt, heq, hcond]

private lemma partialTranscript_eq_prefixTranscript {X Y Z : Type*} {c : ℕ}
    (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) (m : ℕ) (hm : m ≤ c) :
    P.partialTranscript x y m hm = prefixTranscript hm (P.transcript x y) := by
  suffices h : ∀ (d m : ℕ) (hmd : m + d = c) (i : Fin m),
      P.partialTranscript x y m (by omega) i =
        P.partialTranscript x y c le_rfl ⟨i.1, by omega⟩ by
    ext i
    simpa [InteractiveProtocol.transcript_eq, prefixTranscript_apply] using
      h (c - m) m (Nat.add_sub_of_le hm) i
  intro d
  induction d with
  | zero => intro m hmd i; subst hmd; rfl
  | succ d ih =>
    intro m hmd i
    have hm1 : m + 1 ≤ c := by omega
    exact (P.partialTranscript_succ_lt x y m hm1
      (i := ⟨i.1, Nat.lt_succ_of_lt i.2⟩) i.2).symm.trans
      (ih (m + 1) (by omega) ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

private def auyStageStep {p b : ℕ} (rowAdj colAdj : Fin p → Fin p → Bool)
    (S : Finset (Fin p)) (τs : Fin (2 * b + 2) → Bool) : Bool ⊕ Finset (Fin p) :=
  if S = ∅ then Sum.inl false
  else
    let aMsg := decodeOpt p b (fun i : Fin b ↦ τs ⟨i.1, by omega⟩)
    let bConf := τs ⟨b, by omega⟩
    let bMsg := decodeOpt p b (fun i : Fin b ↦ τs ⟨b + 1 + i.1, by omega⟩)
    let aConf := τs ⟨2 * b + 1, by omega⟩
    match aMsg with
    | some l =>
      if bConf then Sum.inl true
      else Sum.inr (S.filter fun l' ↦ l' ≠ l ∧ rowAdj l l')
    | none =>
      match bMsg with
      | none => Sum.inl false
      | some l =>
        if aConf then Sum.inl true
        else Sum.inr (S.filter fun l' ↦ l' ≠ l ∧ colAdj l l')

private def auyEvalStages {p b : ℕ} (rowAdj colAdj : Fin p → Fin p → Bool) :
    ∀ s : ℕ, (Fin (s * (2 * b + 2)) → Bool) → Bool ⊕ Finset (Fin p)
  | 0, _ => Sum.inr Finset.univ
  | s + 1, hist =>
    let W := 2 * b + 2
    match auyEvalStages rowAdj colAdj s
        (prefixTranscript (Nat.mul_le_mul_right W (Nat.le_succ s)) hist) with
    | Sum.inl ans => Sum.inl ans
    | Sum.inr S => auyStageStep rowAdj colAdj S
        (fun j : Fin W ↦ hist ⟨s * W + j.1, by
          have hj : j.1 < 2 * b + 2 := j.isLt
          change s * (2 * b + 2) + j.1 < (s + 1) * (2 * b + 2)
          linarith⟩)

private lemma auyEvalStages_congr {p b : ℕ} (rowAdj colAdj : Fin p → Fin p → Bool)
    {s₁ s₂ : ℕ} (hs : s₁ = s₂) {v₁ : Fin (s₁ * (2 * b + 2)) → Bool}
    {v₂ : Fin (s₂ * (2 * b + 2)) → Bool}
    (hv : ∀ i : Fin (s₁ * (2 * b + 2)), v₁ i = v₂ ⟨i.1, hs ▸ i.2⟩) :
    auyEvalStages rowAdj colAdj s₁ v₁ = auyEvalStages rowAdj colAdj s₂ v₂ := by
  subst hs; congr 1; ext i; exact hv i

private def auyEvalPrefix {p k : ℕ} (b : ℕ) (rowAdj colAdj : Fin p → Fin p → Bool)
    (t : Fin k) (hist : Fin t.1 → Bool) : Bool ⊕ Finset (Fin p) :=
  let W := 2 * b + 2
  auyEvalStages rowAdj colAdj (t.1 / W) (prefixTranscript (Nat.div_mul_le_self t.1 W) hist)

private lemma auyEvalPrefix_eq {X Y : Type*} {p b k : ℕ}
    (rowAdj colAdj : Fin p → Fin p → Bool) (P : InteractiveProtocol X Y Bool k)
    (x : X) (y : Y) {s : ℕ} {j : ℕ} (hjk : s * (2 * b + 2) + j < k) (hjW : j < 2 * b + 2) :
    auyEvalPrefix b rowAdj colAdj ⟨s * (2 * b + 2) + j, hjk⟩
      (P.partialTranscript x y (s * (2 * b + 2) + j) hjk.le) =
      auyEvalStages rowAdj colAdj s
        (prefixTranscript (by omega : s * (2 * b + 2) ≤ k) (P.transcript x y)) := by
  let W := 2 * b + 2
  have hdiv : (s * W + j) / W = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < W), Nat.div_eq_of_lt hjW, zero_add]
  refine auyEvalStages_congr rowAdj colAdj hdiv fun i ↦ ?_
  rw [prefixTranscript_apply, partialTranscript_eq_prefixTranscript P x y (s * W + j) hjk.le]
  rfl

/-- **Aho--Ullman--Yannakakis Deterministic Protocol Simulation**: for any real matrix `M` with
binary rank `p`, the indicator `fun p ↦ decide (M p.1 p.2 = 1)` is computed by a deterministic
interactive protocol of cost at most `2 * (Nat.clog 2 (p + 1)) * (Nat.clog 2 (p + 1) + 1)` bits.
-/
theorem exists_interactiveProtocol_of_binaryRank {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} :
    ∃ (k : ℕ) (P : InteractiveProtocol X Y Bool k),
      k ≤ 2 * (Nat.clog 2 (M.binaryRank + 1)) * (Nat.clog 2 (M.binaryRank + 1) + 1) ∧
      P.Computes fun p : X × Y ↦ decide (M p.1 p.2 = 1) := by
  classical
  set p := M.binaryRank
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M
  let rowAdj : Fin p → Fin p → Bool := fun l l' ↦ decide ((A l ∩ A l').Nonempty)
  let colAdj : Fin p → Fin p → Bool := fun l l' ↦ decide ((B l ∩ B l').Nonempty)
  let b := Nat.clog 2 (p + 1)
  let W := 2 * b + 2
  have hb : p + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide) (p + 1)
  let sRow : Finset (Fin p) → Finset (Fin p) := fun S ↦
    S.filter fun l ↦ (S.filter fun l' ↦ l' ≠ l ∧ rowAdj l l').card ≤ (S.card - 1) / 2
  let k := b * W
  let P : InteractiveProtocol X Y Bool k :=
    { aliceSpeaks := fun t ↦ decide (t.1 % W < b ∨ t.1 % W = 2 * b + 1)
      aliceBit := fun t x hist ↦
        let r := t.1 % W
        match auyEvalPrefix b rowAdj colAdj t hist with
        | Sum.inl _ => false
        | Sum.inr S =>
          if hr : r < b then
            encodeOpt b (if h : ∃ l ∈ sRow S, x ∈ A l then some h.choose else none) ⟨r, hr⟩
          else if r = 2 * b + 1 then
            let slice : Fin b → Bool := fun i ↦
              if h : (t.1 / W) * W + b + 1 + i.1 < t.1 then
                hist ⟨(t.1 / W) * W + b + 1 + i.1, h⟩
              else false
            match decodeOpt p b slice with
            | none => false
            | some l => decide (x ∈ A l)
          else false
      bobBit := fun t y hist ↦
        let r := t.1 % W
        match auyEvalPrefix b rowAdj colAdj t hist with
        | Sum.inl _ => false
        | Sum.inr S =>
          if r = b then
            let slice : Fin b → Bool := fun i ↦
              if h : (t.1 / W) * W + i.1 < t.1 then hist ⟨(t.1 / W) * W + i.1, h⟩ else false
            match decodeOpt p b slice with
            | none => false
            | some l => decide (y ∈ B l)
          else if hr : b + 1 ≤ r ∧ r < 2 * b + 1 then
            encodeOpt b (if h : ∃ l ∈ S \ sRow S, y ∈ B l then some h.choose else none)
              ⟨r - (b + 1), by omega⟩
          else false
      out := fun τ ↦
        match auyEvalStages rowAdj colAdj b τ with
        | Sum.inl ans => ans
        | Sum.inr _ => false }
  have hk_eq : k ≤ 2 * Nat.clog 2 (M.binaryRank + 1) * (Nat.clog 2 (M.binaryRank + 1) + 1) :=
    Nat.le_of_eq (by dsimp [k, W, b, p]; ring)
  refine ⟨k, P, hk_eq, fun x y ↦ ?_⟩
  have hinv : ∀ s (hs : s ≤ b),
      let st := auyEvalStages rowAdj colAdj s
        (prefixTranscript (Nat.mul_le_mul_right W hs) (P.transcript x y))
      (∀ ans, st = Sum.inl ans → ans = decide (∃ l : Fin p, x ∈ A l ∧ y ∈ B l)) ∧
      (∀ S, st = Sum.inr S → S.card ≤ p / 2 ^ s ∧ ∀ l : Fin p, x ∈ A l → y ∈ B l → l ∈ S) := by
    intro s hs
    induction s with
    | zero =>
      simp only [auyEvalStages, Nat.pow_zero, Nat.div_one]
      exact ⟨fun _ h ↦ absurd h (by simp), fun S hS ↦ by
        obtain rfl : Finset.univ = S := Sum.inr.inj hS
        exact ⟨by simp, fun l _ _ ↦ Finset.mem_univ l⟩⟩
    | succ s ih =>
      have hs' : s ≤ b := by omega
      obtain ⟨ih_inl, ih_inr⟩ := ih hs'
      have hsW : s * W ≤ k := Nat.mul_le_mul_right W hs'
      have hs1W : (s + 1) * W ≤ k := Nat.mul_le_mul_right W hs
      have hpref : prefixTranscript (Nat.mul_le_mul_right W (Nat.le_succ s))
          (prefixTranscript hs1W (P.transcript x y)) =
          prefixTranscript hsW (P.transcript x y) := rfl
      simp only [auyEvalStages, hpref]
      cases hst : auyEvalStages rowAdj colAdj s (prefixTranscript hsW (P.transcript x y)) with
      | inl ans =>
        refine ⟨fun ans' h ↦ ?_, fun _ h ↦ absurd h (by simp)⟩
        obtain rfl : ans = ans' := Sum.inl.inj h
        exact ih_inl ans hst
      | inr S =>
        obtain ⟨hScard, hSmem⟩ := ih_inr S hst
        have hkW : s * W + W ≤ k := by nlinarith
        let τs : Fin W → Bool := fun j ↦ P.transcript x y ⟨s * W + j.1, by omega⟩
        have hmatch : (match (Sum.inr S : Bool ⊕ Finset (Fin p)) with
            | Sum.inl ans => Sum.inl ans
            | Sum.inr S => auyStageStep rowAdj colAdj S
                (fun j : Fin W ↦ prefixTranscript hs1W (P.transcript x y) ⟨s * W + j.1, by
                  have hj : j.1 < 2 * b + 2 := j.isLt
                  change s * (2 * b + 2) + j.1 < (s + 1) * (2 * b + 2); linarith⟩)) =
            auyStageStep rowAdj colAdj S τs := rfl
        rw [hmatch]
        have hbit : ∀ j : Fin W, τs j = P.stepBit x y ⟨s * W + j.1, by omega⟩
            (P.partialTranscript x y (s * W + j.1) (by omega)) := fun j ↦ by
          have hpt : τs j = P.partialTranscript x y (s * W + j.1 + 1) (by omega)
              ⟨s * W + j.1, Nat.lt_succ_self _⟩ := by
            rw [partialTranscript_eq_prefixTranscript P x y (s * W + j.1 + 1) (by omega)]
            rfl
          rw [hpt, P.partialTranscript_succ_self x y (s * W + j.1) (by omega)]
        have hmod_add : ∀ j (hj : j < W), (s * W + j) % W = j := fun j hj ↦ by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        have hdiv_add : ∀ j (hj : j < W), (s * W + j) / W = s := fun j hj ↦ by
          have hW0 : 0 < W := by dsimp [W]; omega
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt hj, zero_add]
        have hpref_st : ∀ j (hj : j < W) (hjkW : s * W + j < k),
            auyEvalPrefix b rowAdj colAdj ⟨s * W + j, hjkW⟩
              (P.partialTranscript x y (s * W + j) hjkW.le) = Sum.inr S := fun j hj hjkW ↦ by
          have hjk : s * (2 * b + 2) + j < k := hjkW
          rw [auyEvalPrefix_eq rowAdj colAdj P x y hjk hj, hst]
        have haMsg_val : ∀ (i : Fin b), τs ⟨i.1, by omega⟩ =
            encodeOpt b (if h : ∃ l ∈ sRow S, x ∈ A l then some h.choose else none) i := fun i ↦ by
          rw [hbit, InteractiveProtocol.stepBit_eq]
          have hsp : P.aliceSpeaks ⟨s * W + i.1, by omega⟩ = true := by
            simp [P, hmod_add i.1 (by omega), i.isLt]
          rw [hsp]
          simp only [↓reduceIte, P, hpref_st i.1 (by omega) (by omega), hmod_add i.1 (by omega)]
          simp [i.isLt]
        have hbConf_val : ∀ l : Fin p,
            decodeOpt p b (fun i : Fin b ↦ τs ⟨i.1, by omega⟩) = some l →
            τs ⟨b, by omega⟩ = decide (y ∈ B l) := fun l hl ↦ by
          rw [hbit, InteractiveProtocol.stepBit_eq]
          have hsp : P.aliceSpeaks ⟨s * W + b, by omega⟩ = false := by
            simp [P, hmod_add b (by omega), show b ≠ 2 * b + 1 by omega]
          rw [hsp]
          simp only [Bool.false_eq_true, ↓reduceIte, P, hpref_st b (by omega) (by omega),
            hmod_add b (by omega), ↓reduceIte, hdiv_add b (by omega)]
          have hslice : (fun i : Fin b ↦ if h : s * W + i.1 < s * W + b then
              P.partialTranscript x y (s * W + b) (by omega) ⟨s * W + i.1, h⟩ else false) =
              (fun i : Fin b ↦ τs ⟨i.1, by omega⟩) := by
            ext i
            split_ifs with hi
            · rw [partialTranscript_eq_prefixTranscript P x y (s * W + b) (by omega)]; rfl
            · exfalso; exact hi (Nat.add_lt_add_left i.isLt _)
          rw [hslice, hl]
        have hbMsg_val : ∀ (i : Fin b), τs ⟨b + 1 + i.1, by omega⟩ =
            encodeOpt b (if h : ∃ l ∈ S \ sRow S, y ∈ B l then some h.choose else none) i := by
          intro i
          rw [hbit, InteractiveProtocol.stepBit_eq]
          have hsp : P.aliceSpeaks ⟨s * W + (b + 1 + i.1), by omega⟩ = false := by
            simp [P, hmod_add (b + 1 + i.1) (by omega)]; omega
          rw [hsp]
          simp only [Bool.false_eq_true, ↓reduceIte, P,
            hpref_st (b + 1 + i.1) (by omega) (by omega), hmod_add (b + 1 + i.1) (by omega)]
          have hne : b + 1 + i.1 ≠ b := by omega
          have hrb : b + 1 ≤ b + 1 + i.1 ∧ b + 1 + i.1 < 2 * b + 1 := by omega
          simp only [hne, ↓reduceIte, hrb]
          exact congrArg (encodeOpt b _) (Fin.ext (by simp))
        have haConf_val : ∀ l : Fin p,
            decodeOpt p b (fun i : Fin b ↦ τs ⟨b + 1 + i.1, by omega⟩) = some l →
            τs ⟨2 * b + 1, by omega⟩ = decide (x ∈ A l) := fun l hl ↦ by
          rw [hbit, InteractiveProtocol.stepBit_eq]
          have hsp : P.aliceSpeaks ⟨s * W + (2 * b + 1), by omega⟩ = true := by
            simp [P, hmod_add (2 * b + 1) (by omega)]
          rw [hsp]
          simp only [↓reduceIte, P, hpref_st (2 * b + 1) (by omega) (by omega),
            hmod_add (2 * b + 1) (by omega), show ¬ 2 * b + 1 < b by omega, ↓reduceDIte,
            hdiv_add (2 * b + 1) (by omega)]
          have hslice : (fun i : Fin b ↦ if h : s * W + b + 1 + i.1 < s * W + (2 * b + 1) then
              P.partialTranscript x y (s * W + (2 * b + 1)) (by omega)
                ⟨s * W + b + 1 + i.1, h⟩ else false) =
              (fun i : Fin b ↦ τs ⟨b + 1 + i.1, by omega⟩) := by
            ext i
            split_ifs with hi
            · rw [partialTranscript_eq_prefixTranscript P x y (s * W + (2 * b + 1)) (by omega)]
              exact congrArg (P.transcript x y) (Fin.ext (by simp [Nat.add_assoc]))
            · exfalso; exact hi (by omega)
          rw [hslice, hl]
        by_cases hS0 : S = ∅
        · have hstep : auyStageStep rowAdj colAdj S τs = Sum.inl false := by
            simp [auyStageStep, hS0]
          rw [hstep]
          refine ⟨fun ans h ↦ ?_, fun _ h ↦ absurd h (by simp)⟩
          obtain rfl : ans = false := (Sum.inl.inj h).symm
          rw [eq_comm, decide_eq_false_iff_not]
          rintro ⟨l, hx, hy⟩
          exact Finset.notMem_empty l (hS0 ▸ hSmem l hx hy)
        · by_cases haEx : ∃ l ∈ sRow S, x ∈ A l
          · let l := haEx.choose
            have hl : l ∈ sRow S ∧ x ∈ A l := haEx.choose_spec
            have haDec : decodeOpt p b (fun i : Fin b ↦ τs ⟨i.1, by omega⟩) = some l := by
              have hfun : (fun i : Fin b ↦ τs ⟨i.1, by omega⟩) = encodeOpt b (some l) := by
                ext i; rw [haMsg_val i]; split_ifs; rfl
              rw [hfun, decodeOpt_encodeOpt_some hb]
            have hconf := hbConf_val l haDec
            by_cases hyB : y ∈ B l
            · have hstep : auyStageStep rowAdj colAdj S τs = Sum.inl true := by
                simp [auyStageStep, hS0, haDec, hconf, hyB]
              rw [hstep]
              refine ⟨fun ans h ↦ ?_, fun _ h ↦ absurd h (by simp)⟩
              obtain rfl : ans = true := (Sum.inl.inj h).symm
              exact (decide_eq_true ⟨l, hl.2, hyB⟩).symm
            · let S' := S.filter fun l' ↦ l' ≠ l ∧ rowAdj l l'
              have hstep : auyStageStep rowAdj colAdj S τs = Sum.inr S' := by
                simp [auyStageStep, hS0, haDec, hconf, hyB, S']
              rw [hstep]
              refine ⟨fun _ h ↦ absurd h (by simp), fun S₀ h ↦ ?_⟩
              obtain rfl : S' = S₀ := Sum.inr.inj h
              have hdiv2 : (S.card - 1) / 2 ≤ p / 2 ^ (s + 1) := by
                rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right (by omega)
              refine ⟨(Finset.mem_filter.mp hl.1).2.trans hdiv2, fun l' hx' hy' ↦
                Finset.mem_filter.mpr ⟨hSmem l' hx' hy', fun heq ↦ hyB (heq ▸ hy'),
                  decide_eq_true ⟨x, hl.2, hx'⟩⟩⟩
          · have haDec : decodeOpt p b (fun i : Fin b ↦ τs ⟨i.1, by omega⟩) = none := by
              have hfun : (fun i : Fin b ↦ τs ⟨i.1, by omega⟩) =
                  encodeOpt b (none : Option (Fin p)) := by
                ext i; rw [haMsg_val i]; split_ifs; rfl
              rw [hfun, decodeOpt_encodeOpt_none]
            by_cases hbEx : ∃ l ∈ S \ sRow S, y ∈ B l
            · let l := hbEx.choose
              have hl : l ∈ S \ sRow S ∧ y ∈ B l := hbEx.choose_spec
              have hbDec : decodeOpt p b (fun i : Fin b ↦ τs ⟨b + 1 + i.1, by omega⟩) = some l := by
                have hfun : (fun i : Fin b ↦ τs ⟨b + 1 + i.1, by omega⟩) =
                    encodeOpt b (some l) := by
                  ext i; rw [hbMsg_val i]; split_ifs; rfl
                rw [hfun, decodeOpt_encodeOpt_some hb]
              have hconf := haConf_val l hbDec
              by_cases hxA : x ∈ A l
              · have hstep : auyStageStep rowAdj colAdj S τs = Sum.inl true := by
                  simp [auyStageStep, hS0, haDec, hbDec, hconf, hxA]
                rw [hstep]
                refine ⟨fun ans h ↦ ?_, fun _ h ↦ absurd h (by simp)⟩
                obtain rfl : ans = true := (Sum.inl.inj h).symm
                exact (decide_eq_true ⟨l, hxA, hl.2⟩).symm
              · let S' := S.filter fun l' ↦ l' ≠ l ∧ colAdj l l'
                have hstep : auyStageStep rowAdj colAdj S τs = Sum.inr S' := by
                  simp [auyStageStep, hS0, haDec, hbDec, hconf, hxA, S']
                rw [hstep]
                refine ⟨fun _ h ↦ absurd h (by simp), fun S₀ h ↦ ?_⟩
                obtain rfl : S' = S₀ := Sum.inr.inj h
                have hcol_le : S'.card ≤ (S.card - 1) / 2 := by
                  let SA := S.filter fun l' ↦ l' ≠ l ∧ rowAdj l l'
                  have hsubA : SA ⊆ S.erase l := fun l' hm ↦
                    Finset.mem_erase.mpr
                      ⟨(Finset.mem_filter.mp hm).2.1, (Finset.mem_filter.mp hm).1⟩
                  have hsubB : S' ⊆ S.erase l := fun l' hm ↦
                    Finset.mem_erase.mpr
                      ⟨(Finset.mem_filter.mp hm).2.1, (Finset.mem_filter.mp hm).1⟩
                  have hAB : Disjoint SA S' := Finset.disjoint_left.mpr fun l' hlA hlB ↦ by
                    have hA := (Finset.mem_filter.mp hlA).2
                    have hB := (Finset.mem_filter.mp hlB).2
                    obtain ⟨u, hu₁, hu₂⟩ := of_decide_eq_true hA.2
                    obtain ⟨v, hv₁, hv₂⟩ := of_decide_eq_true hB.2
                    exact hA.1 (hP.eq_of_mem hu₂ hv₂ hu₁ hv₁)
                  have hsum : SA.card + S'.card ≤ S.card - 1 := by
                    calc SA.card + S'.card
                        = (SA ∪ S').card := (Finset.card_union_of_disjoint hAB).symm
                      _ ≤ (S.erase l).card := Finset.card_le_card (Finset.union_subset hsubA hsubB)
                      _ = S.card - 1 := Finset.card_erase_of_mem (Finset.mem_sdiff.mp hl.1).1
                  have hnot : ¬ SA.card ≤ (S.card - 1) / 2 := fun hle ↦
                    (Finset.mem_sdiff.mp hl.1).2
                      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hl.1).1, hle⟩)
                  omega
                have hdiv2 : (S.card - 1) / 2 ≤ p / 2 ^ (s + 1) := by
                  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right (by omega)
                refine ⟨hcol_le.trans hdiv2, fun l' hx' hy' ↦
                  Finset.mem_filter.mpr ⟨hSmem l' hx' hy', fun heq ↦ hxA (heq ▸ hx'),
                    decide_eq_true ⟨y, hl.2, hy'⟩⟩⟩
            · have hbDec : decodeOpt p b (fun i : Fin b ↦ τs ⟨b + 1 + i.1, by omega⟩) = none := by
                have hfun : (fun i : Fin b ↦ τs ⟨b + 1 + i.1, by omega⟩) =
                    encodeOpt b (none : Option (Fin p)) := by
                  ext i; rw [hbMsg_val i]; split_ifs; rfl
                rw [hfun, decodeOpt_encodeOpt_none]
              have hstep : auyStageStep rowAdj colAdj S τs = Sum.inl false := by
                simp [auyStageStep, hS0, haDec, hbDec]
              rw [hstep]
              refine ⟨fun ans h ↦ ?_, fun _ h ↦ absurd h (by simp)⟩
              obtain rfl : ans = false := (Sum.inl.inj h).symm
              rw [eq_comm, decide_eq_false_iff_not]
              rintro ⟨l, hx, hy⟩
              have hlS := hSmem l hx hy
              by_cases hlRow : l ∈ sRow S
              · exact haEx ⟨l, hlRow, hx⟩
              · exact hbEx ⟨l, Finset.mem_sdiff.mpr ⟨hlS, hlRow⟩, hy⟩
  obtain ⟨h_inl, h_inr⟩ := hinv b le_rfl
  change (match auyEvalStages rowAdj colAdj b (P.transcript x y) with
    | Sum.inl ans => ans
    | Sum.inr _ => false) = decide (M x y = 1)
  have hdec : decide (∃ l : Fin p, x ∈ A l ∧ y ∈ B l) = decide (M x y = 1) := by
    rw [decide_eq_decide]
    exact ⟨fun ⟨l, hx, hy⟩ ↦ hP.apply_eq_one hx hy, hP.exists_mem⟩
  rw [← hdec]
  have hpref_id : prefixTranscript (le_rfl : b * W ≤ k) (P.transcript x y) = P.transcript x y := by
    ext i; rfl
  rw [hpref_id] at h_inl h_inr
  cases hfin : auyEvalStages rowAdj colAdj b (P.transcript x y) with
  | inl ans => exact h_inl ans hfin
  | inr S =>
    obtain ⟨hcard, hmem⟩ := h_inr S hfin
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp
      (hcard.trans_eq (Nat.div_eq_of_lt (by omega : p < 2 ^ b))))
    rw [eq_comm, decide_eq_false_iff_not]
    rintro ⟨l, hx, hy⟩
    exact Finset.notMem_empty l (hS0 ▸ hmem l hx hy)

/-- Protocol formulation of the Log-Rank Conjecture: every `{0, 1}`-matrix `M` has a
deterministic interactive protocol computing `decide (M i j = 1)` of cost at most
`C * (log₂ max(rank M, 2)) ^ c`. -/
def ProtocolLogRankConjecture : Prop :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    M.IsZeroOne → ∃ (k : ℕ) (P : InteractiveProtocol (Fin m) (Fin n) Bool k),
      P.Computes (fun p : Fin m × Fin n ↦ decide (M p.1 p.2 = 1)) ∧
      (k : ℝ) ≤ C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c

/-- Definitional unfolding of `Matrix.ProtocolLogRankConjecture`. -/
theorem protocolLogRankConjecture_def :
    ProtocolLogRankConjecture =
      (∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        M.IsZeroOne → ∃ (k : ℕ) (P : InteractiveProtocol (Fin m) (Fin n) Bool k),
          P.Computes (fun p : Fin m × Fin n ↦ decide (M p.1 p.2 = 1)) ∧
          (k : ℝ) ≤ C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) := by rfl

/-- Logical equivalence unfolding `Matrix.ProtocolLogRankConjecture`. -/
@[simp]
theorem protocolLogRankConjecture_iff :
    ProtocolLogRankConjecture ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        M.IsZeroOne → ∃ (k : ℕ) (P : InteractiveProtocol (Fin m) (Fin n) Bool k),
          P.Computes (fun p : Fin m × Fin n ↦ decide (M p.1 p.2 = 1)) ∧
          (k : ℝ) ≤ C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c := Iff.rfl

private lemma one_le_logb_two_max_two (k : ℕ) : (1 : ℝ) ≤ Real.logb 2 (max k 2 : ℝ) := by
  have h2 : (2 : ℝ) ≤ (max k 2 : ℝ) := by exact_mod_cast le_max_right k 2
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (max k 2 : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-- `Matrix.LogRankConjecture` implies `Matrix.ProtocolLogRankConjecture` via the
Aho--Ullman--Yannakakis protocol simulation. -/
theorem logRankConjecture_imp_protocol : LogRankConjecture → ProtocolLogRankConjecture := by
  rw [logRankConjecture_iff]
  rintro ⟨C₀, hC₀, c₀, hc₀, hmain⟩
  refine ⟨4 * (C₀ + 1) ^ 2, by positivity, 2 * c₀, by positivity, fun m n M hM ↦ ?_⟩
  obtain ⟨k, P, hk_le, hP⟩ := exists_interactiveProtocol_of_binaryRank (M := M)
  refine ⟨k, P, hP, ?_⟩
  set L := Nat.clog 2 (M.binaryRank + 1)
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (max M.rank 2 : ℝ) := one_le_logb_two_max_two M.rank
  have hL_le : (L : ℝ) ≤ (C₀ + 1) * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c₀ := by
    by_cases h0 : L = 0
    · rw [h0, Nat.cast_zero]; positivity
    · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr h0
      have hgt1 : 1 < M.binaryRank + 1 := by
        by_contra! hle
        have h1 : M.binaryRank + 1 = 1 := by omega
        exact h0 (by simp [L, h1])
      have hpow_lt : 2 ^ (L - 1) < M.binaryRank + 1 :=
        Nat.pow_pred_clog_lt_self 2 hgt1
      have hpow_le : (2 : ℝ) ^ (L - 1) ≤ (M.binaryRank : ℝ) := by
        exact_mod_cast (by omega : 2 ^ (L - 1) ≤ M.binaryRank)
      have hbin := hpow_le.trans (hmain m n M hM)
      have hlog_pow : ((L - 1 : ℕ) : ℝ) ≤ C₀ * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c₀ := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
        calc ((L - 1 : ℕ) : ℝ)
            = Real.logb 2 ((2 : ℝ) ^ (L - 1)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          _ ≤ Real.logb 2 ((2 : ℝ) ^ (C₀ * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c₀)) :=
              Real.logb_le_logb_of_le (by norm_num) h2pos hbin
          _ = C₀ * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c₀ := by
              rw [Real.logb_rpow (by norm_num) (by norm_num)]
      have hL_sub : (L : ℝ) - 1 = ((L - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hL1, Nat.cast_one]
      have hone_le_rpow : (1 : ℝ) ≤ (Real.logb 2 (max M.rank 2 : ℝ)) ^ c₀ :=
        Real.one_le_rpow hlog_ge hc₀.le
      linarith
  have hk_real : (k : ℝ) ≤ 4 * (L : ℝ) ^ 2 := by
    change k ≤ 2 * L * (L + 1) at hk_le
    have hk_nat : k ≤ 4 * L ^ 2 := by
      rcases Nat.eq_zero_or_pos L with hL0 | hLpos
      · rw [hL0] at hk_le ⊢; simpa using hk_le
      · have h1 : L + 1 ≤ 2 * L := by omega
        calc k ≤ 2 * L * (L + 1) := hk_le
          _ ≤ 2 * L * (2 * L) := Nat.mul_le_mul_left (2 * L) h1
          _ = 4 * L ^ 2 := by ring
    exact_mod_cast hk_nat
  have hsq : (L : ℝ) ^ 2 ≤ (C₀ + 1) ^ 2 * (Real.logb 2 (max M.rank 2 : ℝ)) ^ (2 * c₀) := by
    calc (L : ℝ) ^ 2
        ≤ ((C₀ + 1) * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c₀) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
      _ = (C₀ + 1) ^ 2 * ((Real.logb 2 (max M.rank 2 : ℝ)) ^ c₀) ^ 2 := by ring
      _ = (C₀ + 1) ^ 2 * (Real.logb 2 (max M.rank 2 : ℝ)) ^ (2 * c₀) := by
          congr 1
          rw [← Real.rpow_natCast ((Real.logb 2 (max M.rank 2 : ℝ)) ^ c₀) 2,
            ← Real.rpow_mul (zero_le_one.trans hlog_ge)]
          ring_nf
  nlinarith

/-- `Matrix.LogRankConjecture` is equivalent to `Matrix.ProtocolLogRankConjecture`. -/
theorem logRankConjecture_iff_protocol : LogRankConjecture ↔ ProtocolLogRankConjecture := by
  refine ⟨logRankConjecture_imp_protocol, ?_⟩
  rw [logRankConjecture_iff]
  rintro ⟨C, hC, c, hc, hmain⟩
  refine ⟨C, hC, c, hc, fun m n M hM ↦ ?_⟩
  obtain ⟨k, P, hP, hk⟩ := hmain m n M hM
  have hbin : (M.binaryRank : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast binaryRank_le_two_pow_of_computes hP
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) := by
    rw [← Real.rpow_natCast (2 : ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
  exact hbin.trans hpow

end ProtocolBridge

end Matrix


