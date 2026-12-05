module

public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.BinaryInstanceDecoding
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.DynamicProgramming

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounded-Cardinality Enumeration for Extremal Knapsack

Exact `O(n^{K+1})` bounded-cardinality enumeration solvers (`Optimization.boundedCardPackSol`,
`Optimization.boundedCardCoverSol`) for minimum-cost maximal knapsack packing and maximum-profit
minimal knapsack cover, together with correctness, exact optimality, and deterministic
polynomial-time computability (`Computability.ComputableInPolyTime`) for every fixed constant
cardinality bound `K`.

## Main declarations

- **Bounded-cardinality decoding & solvers**: `Optimization.decodeBoundedSubset`,
  `Optimization.decodeBoundedSubset_def`, `Optimization.boundedCardPackSol`,
  `Optimization.boundedCardPackSol_def`, `Optimization.boundedCardCoverSol`,
  `Optimization.boundedCardCoverSol_def`.
- **Correctness & exact optimality**: `Optimization.isMaximalPacking_boundedCardPackSol`,
  `Optimization.totalValue_boundedCardPackSol_eq`, `Optimization.natCast_boundedCardPackSol_eq`,
  `Optimization.isMinimalCover_boundedCardCoverSol`,
  `Optimization.totalValue_boundedCardCoverSol_eq`, `Optimization.natCast_boundedCardCoverSol_eq`.
- **Digit membership & polynomial time**: `Optimization.baseDigit`, `Optimization.baseDigit_def`,
  `Optimization.baseDigit_eq`, `Optimization.memBoundedSubsetBool`,
  `Optimization.memBoundedSubsetBool_def`, `Optimization.memBoundedSubsetBool_eq`,
  `Optimization.computableInPolyTime_boundedCardPackSol`,
  `Optimization.computableInPolyTime_boundedCardCoverSol`.
-/

public section

namespace Optimization

open Computability PaperLib.Computability.Complexity.MaxKCover

section PolyTimeHelpers
private abbrev idB : List Bool → List Bool := id

private abbrev PackInst := ExtremalKnapsackInstance

private abbrev encPack : PackInst → List Bool := encodeExtremalKnapsackTuple

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pbinAdd {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binAdd (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinLe {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea idB (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma pappend {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma ppad {w : α → ℕ} {f : α → List Bool} (hw : ComputableInPolyTime ea unaryUnit w)
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea idB (fun x ↦ padBitsRight (w x) (f x)) :=
  (hw.prodMk hf).comp computableInPolyTime_padBitsRight

private lemma pread {f : α → List Bool} {s l : α → ℕ} (hf : ComputableInPolyTime ea idB f)
    (hs : ComputableInPolyTime ea unaryUnit s) (hl : ComputableInPolyTime ea unaryUnit l) :
    ComputableInPolyTime ea idB (fun x ↦ readSlice (f x) (s x) (l x)) :=
  ((hf.prodMk hs).prodMk hl).comp computableInPolyTime_readSlice

private lemma prepF [Finite αΓ] {w : α → ℕ} (hw : ComputableInPolyTime ea unaryUnit w) :
    ComputableInPolyTime ea idB (fun x ↦ List.replicate (w x) false) :=
  (hw.prodMk (pconst false)).comp computableInPolyTime_list_replicate
end PolyTimeHelpers

/-! ### Section 1: Exact Bounded-Cardinality Enumeration -/

section BoundedEnumeration

/-- Decodes `t : ℕ` in base `n + 1` of length `K` into a subset of `Fin n` of cardinality at most
`K`, treating digit `n` as a skip sentinel. -/
def decodeBoundedSubset (K n t : ℕ) : Finset (Fin n) :=
  ((List.range K).filterMap fun r ↦
    let d := (t / (n + 1) ^ r) % (n + 1)
    if h : d < n then some ⟨d, h⟩ else none).toFinset

/-- Definitional unfolding lemma for `Optimization.decodeBoundedSubset`. -/
lemma decodeBoundedSubset_def (K n t : ℕ) :
    decodeBoundedSubset K n t =
      ((List.range K).filterMap fun r ↦
        let d := (t / (n + 1) ^ r) % (n + 1)
        if h : d < n then some ⟨d, h⟩ else none).toFinset := by
  unfold decodeBoundedSubset; rfl

/-- Zero-cardinality evaluation of `Optimization.decodeBoundedSubset`. -/
@[simp] lemma decodeBoundedSubset_zero (n t : ℕ) : decodeBoundedSubset 0 n t = ∅ := by
  simp [decodeBoundedSubset_def]

private def baseDigitsSum (n : ℕ) (dig : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0 | k + 1 => baseDigitsSum n dig k + dig k * (n + 1) ^ k

private lemma exists_decodeBoundedSubset_eq {K n : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ K) :
    ∃ t < (n + 1) ^ K, decodeBoundedSubset K n t = S := by
  let l := S.toList; have hlen : l.length ≤ K := by simpa [l] using hS
  let dig (r : ℕ) : ℕ := if hr : r < l.length then (l[r]).1 else n
  have hdig_lt : ∀ r, dig r < n + 1 := fun r ↦ by
    dsimp only [dig]; split_ifs with hr
    exacts [(l[r]).2.trans (Nat.lt_succ_self n), Nat.lt_succ_self n]
  have hsum_lt : ∀ k, baseDigitsSum n dig k < (n + 1) ^ k := fun k ↦ by
    induction k with
    | zero => simp [baseDigitsSum]
    | succ k ih =>
      rw [baseDigitsSum, pow_succ]; have hd := hdig_lt k
      have hmul : dig k * (n + 1) ^ k ≤ n * (n + 1) ^ k := Nat.mul_le_mul_right _ (by omega)
      have hring : (n + 1) ^ k + n * (n + 1) ^ k = (n + 1) ^ k * (n + 1) := by ring
      omega
  have hsum_split : ∀ k r, r < k → ∃ q, baseDigitsSum n dig k =
      baseDigitsSum n dig r + dig r * (n + 1) ^ r + q * (n + 1) ^ (r + 1) := fun k ↦ by
    induction k with
    | zero => intro _ h; simp at h
    | succ k ih =>
      intro r hr; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hlt
      · exact ⟨0, by simp [baseDigitsSum]⟩
      · obtain ⟨q, hq⟩ := ih r hlt
        refine ⟨q + dig k * (n + 1) ^ (k - (r + 1)), ?_⟩
        have hp : (n + 1) ^ k = (n + 1) ^ (k - (r + 1)) * (n + 1) ^ (r + 1) := by
          rw [← pow_add, show k - (r + 1) + (r + 1) = k by omega]
        rw [baseDigitsSum, hq, hp]; ring
  have hdig_eq : ∀ r < K, (baseDigitsSum n dig K / (n + 1) ^ r) % (n + 1) = dig r := fun r hr ↦ by
    obtain ⟨q, hq⟩ := hsum_split K r hr
    have hpow_pos : 0 < (n + 1) ^ r := Nat.pow_pos (Nat.succ_pos n)
    rw [hq, show q * (n + 1) ^ (r + 1) = (q * (n + 1)) * (n + 1) ^ r by rw [pow_succ]; ring,
      Nat.add_mul_div_right _ _ hpow_pos, Nat.add_mul_div_right _ _ hpow_pos,
      Nat.div_eq_of_lt (hsum_lt r), zero_add, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (hdig_lt r)]
  refine ⟨baseDigitsSum n dig K, hsum_lt K, ?_⟩
  ext x; rw [decodeBoundedSubset_def, List.mem_toFinset, List.mem_filterMap]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨r, hr, hopt⟩; dsimp only at hopt; rw [hdig_eq r (List.mem_range.mp hr)] at hopt
    by_cases hrl : r < l.length
    · simp only [dig, hrl, ↓reduceDIte, Fin.is_lt, Option.some.injEq] at hopt
      rw [← hopt]; exact Finset.mem_toList.mp (List.getElem_mem hrl)
    · simp [dig, hrl] at hopt
  · obtain ⟨r, hrl, hrx⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
    refine ⟨r, List.mem_range.mpr (hrl.trans_le hlen), ?_⟩
    dsimp only; rw [hdig_eq r (hrl.trans_le hlen)]
    have : dig r = x.1 := by dsimp only [dig]; rw [dite_eq_left hrl]; exact congrArg Fin.val hrx
    simp [this]

/-- Exact `O(n^{K+1})` bounded-cardinality enumeration witness for minimum-cost
maximal packing. -/
def boundedCardPackSol (K n : ℕ) (w v : Fin n → ℕ) (c : ℕ) : Finset (Fin n) :=
  let cands := (List.range ((n + 1) ^ K)).map fun t ↦
    let S := decodeBoundedSubset K n t
    if IsMaximalPacking w c S then some (totalValue v S, S) else none
  match pickBestOpt true cands with | none => ∅ | some (_, P) => P

/-- Definitional unfolding lemma for `Optimization.boundedCardPackSol`. -/
lemma boundedCardPackSol_def (K n : ℕ) (w v : Fin n → ℕ) (c : ℕ) :
    boundedCardPackSol K n w v c =
      let cands := (List.range ((n + 1) ^ K)).map fun t ↦
        let S := decodeBoundedSubset K n t
        if IsMaximalPacking w c S then some (totalValue v S, S) else none
      match pickBestOpt true cands with | none => ∅ | some (_, P) => P := by
  unfold boundedCardPackSol; rfl

/-- Exact `O(n^{K+1})` bounded-cardinality enumeration witness for maximum-profit
minimal cover. -/
def boundedCardCoverSol (K n : ℕ) (w v : Fin n → ℕ) (d : ℕ) : Finset (Fin n) :=
  let cands := (List.range ((n + 1) ^ K)).map fun t ↦
    let S := decodeBoundedSubset K n t
    if IsMinimalCover w d S then some (totalValue v S, S) else none
  match pickBestOpt false cands with | none => ∅ | some (_, C) => C

/-- Definitional unfolding lemma for `Optimization.boundedCardCoverSol`. -/
lemma boundedCardCoverSol_def (K n : ℕ) (w v : Fin n → ℕ) (d : ℕ) :
    boundedCardCoverSol K n w v d =
      let cands := (List.range ((n + 1) ^ K)).map fun t ↦
        let S := decodeBoundedSubset K n t
        if IsMinimalCover w d S then some (totalValue v S, S) else none
      match pickBestOpt false cands with | none => ∅ | some (_, C) => C := by
  unfold boundedCardCoverSol; rfl

private lemma boundedCard_select_sound {K n : ℕ} (isMin : Bool) (P : Finset (Fin n) → Prop)
    [DecidablePred P] (v : Fin n → ℕ) {S₀ : Finset (Fin n)} (hP₀ : P S₀) (hS₀ : S₀.card ≤ K) :
    let res := match pickBestOpt isMin ((List.range ((n + 1) ^ K)).map fun t ↦
        let S := decodeBoundedSubset K n t; if P S then some (totalValue v S, S) else none) with
      | none => ∅ | some (_, S) => S
    P res ∧ if isMin then totalValue v res ≤ totalValue v S₀
      else totalValue v S₀ ≤ totalValue v res := by
  obtain ⟨t₀, ht₀, hdec⟩ := exists_decodeBoundedSubset_eq hS₀
  let fCand : ℕ → Option (ℕ × Finset (Fin n)) := fun t ↦
    let S := decodeBoundedSubset K n t; if P S then some (totalValue v S, S) else none
  obtain ⟨val, S, hpick, hopt⟩ := mem_pickBestOpt_opt isMin ((List.range ((n + 1) ^ K)).map fCand)
    (List.mem_map.mpr ⟨t₀, List.mem_range.mpr ht₀, by
      dsimp only [fCand]; rw [hdec, ite_eq_left hP₀]⟩)
  obtain ⟨t₁, _, ht₁⟩ := List.mem_map.mp (pickBestOpt_some_mem isMin _ hpick)
  by_cases hPS : P (decodeBoundedSubset K n t₁)
  · have ht₁' : some (totalValue v (decodeBoundedSubset K n t₁), decodeBoundedSubset K n t₁) =
        some (val, S) := by simpa [fCand, hPS] using ht₁
    cases ht₁'; change P (match pickBestOpt isMin ((List.range ((n + 1) ^ K)).map fCand) with
      | none => ∅ | some (_, S) => S) ∧ _; rw [hpick]; exact ⟨hPS, hopt⟩
  · simp [fCand, hPS] at ht₁

/-- Whenever all weights are positive and every maximal packing has cardinality `≤ K`,
`boundedCardPackSol K n w v c` returns a maximal packing. -/
theorem isMaximalPacking_boundedCardPackSol (K n : ℕ) (w v : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (c : ℕ)
    (hcard : ∀ P : Finset (Fin n), IsMaximalPacking w c P → P.card ≤ K) :
    IsMaximalPacking w c (boundedCardPackSol K n w v c) := by
  obtain ⟨Popt, hPopt, _⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat w v hw c
  rw [boundedCardPackSol_def]
  exact (boundedCard_select_sound true (IsMaximalPacking w c) v hPopt (hcard Popt hPopt)).1

/-- Whenever all weights are positive and every maximal packing has cardinality `≤ K`,
`boundedCardPackSol K n w v c` attains `optMinMaxPackNat w v c`. -/
theorem totalValue_boundedCardPackSol_eq (K n : ℕ) (w v : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (c : ℕ)
    (hcard : ∀ P : Finset (Fin n), IsMaximalPacking w c P → P.card ≤ K) :
    totalValue v (boundedCardPackSol K n w v c) = optMinMaxPackNat w v c := by
  obtain ⟨Popt, hPopt, hvopt⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat w v hw c
  have hs := boundedCard_select_sound true (IsMaximalPacking w c) v hPopt (hcard Popt hPopt)
  change IsMaximalPacking w c (boundedCardPackSol K n w v c) ∧
    totalValue v (boundedCardPackSol K n w v c) ≤ totalValue v Popt at hs
  have hle := optMinMaxPackNat_le_of_isMaximalPacking w v c hs.1; omega

/-- Real-cast optimality of `boundedCardPackSol K n w v c` under cardinality bound `K`. -/
theorem natCast_boundedCardPackSol_eq (K n : ℕ) (w v : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (c : ℕ)
    (hcard : ∀ P : Finset (Fin n), IsMaximalPacking w c P → P.card ≤ K) :
    (↑(totalValue v (boundedCardPackSol K n w v c)) : ℝ) =
      optMinMaxPack w (fun i ↦ (v i : ℝ)) c := by
  rw [totalValue_boundedCardPackSol_eq K n w v hw c hcard, natCast_optMinMaxPackNat w v hw c]

/-- Whenever `d ≤ totalWeight w Finset.univ` and every minimal cover has cardinality `≤ K`,
`boundedCardCoverSol K n w v d` returns a minimal cover. -/
theorem isMinimalCover_boundedCardCoverSol (K n : ℕ) (w v : Fin n → ℕ)
    (_hw : ∀ i, 0 < w i) (d : ℕ) (hd : d ≤ totalWeight w Finset.univ)
    (hcard : ∀ C : Finset (Fin n), IsMinimalCover w d C → C.card ≤ K) :
    IsMinimalCover w d (boundedCardCoverSol K n w v d) := by
  obtain ⟨Copt, hCopt, _⟩ := exists_isMinimalCover_eq_optMaxMinCoverNat w v d hd
  rw [boundedCardCoverSol_def]
  exact (boundedCard_select_sound false (IsMinimalCover w d) v hCopt (hcard Copt hCopt)).1

/-- Whenever `d ≤ totalWeight w Finset.univ` and every minimal cover has cardinality `≤ K`,
`boundedCardCoverSol K n w v d` attains `optMaxMinCoverNat w v d`. -/
theorem totalValue_boundedCardCoverSol_eq (K n : ℕ) (w v : Fin n → ℕ)
    (_hw : ∀ i, 0 < w i) (d : ℕ) (hd : d ≤ totalWeight w Finset.univ)
    (hcard : ∀ C : Finset (Fin n), IsMinimalCover w d C → C.card ≤ K) :
    totalValue v (boundedCardCoverSol K n w v d) = optMaxMinCoverNat w v d := by
  obtain ⟨Copt, hCopt, hvopt⟩ := exists_isMinimalCover_eq_optMaxMinCoverNat w v d hd
  have hs := boundedCard_select_sound false (IsMinimalCover w d) v hCopt (hcard Copt hCopt)
  change IsMinimalCover w d (boundedCardCoverSol K n w v d) ∧
    totalValue v Copt ≤ totalValue v (boundedCardCoverSol K n w v d) at hs
  have hle := le_optMaxMinCoverNat_of_isMinimalCover w v d hs.1; omega

/-- Real-cast optimality of `boundedCardCoverSol K n w v d` under cardinality bound `K`. -/
theorem natCast_boundedCardCoverSol_eq (K n : ℕ) (w v : Fin n → ℕ)
    (_hw : ∀ i, 0 < w i) (d : ℕ) (hd : d ≤ totalWeight w Finset.univ)
    (hcard : ∀ C : Finset (Fin n), IsMinimalCover w d C → C.card ≤ K) :
    (↑(totalValue v (boundedCardCoverSol K n w v d)) : ℝ) =
      optMaxMinCover w (fun i ↦ (v i : ℝ)) d := by
  rw [totalValue_boundedCardCoverSol_eq K n w v _hw d hd hcard,
    natCast_optMaxMinCoverNat w v d hd]

end BoundedEnumeration

/-! ### Section 2: Polynomial-Time Bounded-Cardinality Enumeration -/

section BoundedComplexity

/-- Recursive `r`-th base-`(n + 1)` digit of `t`. -/
def baseDigit (n t : ℕ) : ℕ → ℕ
  | 0 => t % (n + 1) | r + 1 => baseDigit n (t / (n + 1)) r

/-- Definitional unfolding lemma for `Optimization.baseDigit`. -/
lemma baseDigit_def (n t r : ℕ) :
    baseDigit n t r =
      match r with | 0 => t % (n + 1) | r' + 1 => baseDigit n (t / (n + 1)) r' := by
  cases r <;> rfl

/-- Zero-index digit evaluation of `Optimization.baseDigit`. -/
@[simp] lemma baseDigit_zero (n t : ℕ) : baseDigit n t 0 = t % (n + 1) := by
  rw [baseDigit_def]

/-- Closed-form identity `baseDigit n t r = (t / (n + 1) ^ r) % (n + 1)`. -/
lemma baseDigit_eq (n t r : ℕ) : baseDigit n t r = (t / (n + 1) ^ r) % (n + 1) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih => rw [baseDigit, ih, Nat.div_div_eq_div_mul, pow_succ']

/-- Boolean membership test checking whether `i` appears among the first `K` base-`(n + 1)`
digits of `t`. -/
def memBoundedSubsetBool (n t i : ℕ) : ℕ → Bool
  | 0 => false | K + 1 => decide (baseDigit n t K = i) || memBoundedSubsetBool n t i K

/-- Definitional unfolding lemma for `Optimization.memBoundedSubsetBool`. -/
lemma memBoundedSubsetBool_def (n t i K : ℕ) :
    memBoundedSubsetBool n t i K =
      match K with
      | 0 => false
      | K' + 1 => decide (baseDigit n t K' = i) || memBoundedSubsetBool n t i K' := by
  cases K <;> rfl

/-- Zero-cardinality evaluation of `Optimization.memBoundedSubsetBool`. -/
@[simp] lemma memBoundedSubsetBool_zero (n t i : ℕ) : memBoundedSubsetBool n t i 0 = false := by
  rw [memBoundedSubsetBool_def]

/-- Equivalence between `memBoundedSubsetBool n t i K` and
`⟨i, hi⟩ ∈ decodeBoundedSubset K n t`. -/
lemma memBoundedSubsetBool_eq (K n t : ℕ) {i : ℕ} (hi : i < n) :
    memBoundedSubsetBool n t i K = decide (⟨i, hi⟩ ∈ decodeBoundedSubset K n t) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [memBoundedSubsetBool, ih]
    have hstep : decodeBoundedSubset (K + 1) n t = decodeBoundedSubset K n t ∪
        (if h : (t / (n + 1) ^ K) % (n + 1) < n then
          {⟨(t / (n + 1) ^ K) % (n + 1), h⟩} else ∅) := by
      rw [decodeBoundedSubset_def, List.range_succ, List.filterMap_append, List.toFinset_append,
        ← decodeBoundedSubset_def, List.filterMap_cons, List.filterMap_nil]
      by_cases hlt : (t / (n + 1) ^ K) % (n + 1) < n <;> simp [hlt]
    rw [hstep, Bool.or_comm]; simp only [Finset.mem_union, baseDigit_eq]
    rw [Bool.decide_or]; congr 1
    by_cases hlt : (t / (n + 1) ^ K) % (n + 1) < n
    · rw [dite_eq_left hlt]; simp [Fin.ext_iff, eq_comm]
    · rw [dite_eq_right hlt]; simp only [Finset.notMem_empty, decide_false]
      exact decide_eq_false (fun heq ↦ hlt (heq ▸ hi))

private lemma computableInPolyTime_baseDigit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn ft : α → ℕ} (hfn : ComputableInPolyTime ea unaryUnit fn)
    (hft : ComputableInPolyTime ea unaryUnit ft) (r : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ baseDigit (fn a) (ft a) r) := by
  induction r generalizing ft with
  | zero => exact (pmod hft (padd hfn (pconst 1))).of_eq fun _ ↦ rfl
  | succ r ih => exact ih (pdiv hft (padd hfn (pconst 1)))

private lemma computableInPolyTime_memBoundedSubsetBool {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fn ft fi : α → ℕ} (hfn : ComputableInPolyTime ea unaryUnit fn)
    (hft : ComputableInPolyTime ea unaryUnit ft) (hfi : ComputableInPolyTime ea unaryUnit fi)
    (K : ℕ) :
    ComputableInPolyTime ea encodeBool (fun a ↦ memBoundedSubsetBool (fn a) (ft a) (fi a) K) := by
  induction K with
  | zero => exact pconst false
  | succ K ih => exact (peq (computableInPolyTime_baseDigit hfn hft K) hfi).or ih

private lemma betterOpt_assoc_bc {n : ℕ} (isMin : Bool) (a b c : Option (ℕ × Finset (Fin n))) :
    betterOpt isMin (betterOpt isMin a b) c = betterOpt isMin a (betterOpt isMin b c) := by
  rcases a with _ | ⟨va, Sa⟩ <;> rcases b with _ | ⟨vb, Sb⟩ <;> rcases c with _ | ⟨vc, Sc⟩
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · cases isMin <;> simp only [betterOpt_def, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> rfl
  · cases isMin <;> simp only [betterOpt_def, Bool.false_eq_true, ↓reduceIte]
    · by_cases h1 : vb ≤ va <;> by_cases h2 : vc ≤ vb <;>
        by_cases h3 : vc ≤ va <;> simp [h1, h2, h3] <;> omega
    · by_cases h1 : va ≤ vb <;> by_cases h2 : vb ≤ vc <;>
        by_cases h3 : va ≤ vc <;> simp [h1, h2, h3] <;> omega

private lemma iterUnary_betterCellBits_eq_bc {n : ℕ} (isMin : Bool) (W_b m : ℕ)
    (f : ℕ → Option (ℕ × Finset (Fin n))) (cand : ℕ → List Bool)
    (hf_lt : ∀ k < m, ∀ p, f k = some p → p.1 < 2 ^ W_b)
    (hcand : ∀ k < m, cand k = encDPCell W_b n (f k)) :
    iterUnary (fun p ↦ betterCellBits isMin W_b p.2 (cand p.1.2))
      (fun _ ↦ List.replicate (1 + W_b + n) false) () m =
      encDPCell W_b n (pickBestOpt isMin ((List.range m).map f)) := by
  have hfold : ∀ (xs : List (Option (ℕ × Finset (Fin n)))) (y : Option (ℕ × Finset (Fin n))),
      betterOpt isMin (pickBestOpt isMin xs) y = pickBestOpt isMin (xs ++ [y]) := fun xs y ↦ by
    induction xs with
    | nil => cases y <;> simp [pickBestOpt_nil, pickBestOpt_cons, betterOpt_def]
    | cons x xs ihx =>
      rw [List.cons_append]; simp only [pickBestOpt_cons]; rw [← ihx, betterOpt_assoc_bc]
  have hinv : ∀ r ≤ m,
      iterUnary (fun p ↦ betterCellBits isMin W_b p.2 (cand p.1.2))
        (fun _ ↦ List.replicate (1 + W_b + n) false) () r =
      encDPCell W_b n (pickBestOpt isMin ((List.range r).map f)) := by
    intro r; induction r with
    | zero => intro _; rw [iterUnary_zero]; simp [pickBestOpt_nil, encDPCell_def]
    | succ r ih =>
      intro hr; rw [iterUnary_succ]; dsimp only
      rw [ih (by omega), hcand r (by omega), List.range_succ, List.map_append,
        List.map_singleton, ← hfold]
      refine betterCellBits_encDPCell isMin W_b n _ _ (fun p hp ↦ ?_) (hf_lt r (by omega))
      obtain ⟨k, hk, hfk⟩ := List.mem_map.mp (pickBestOpt_some_mem isMin _ hp)
      exact hf_lt k (by have := List.mem_range.mp hk; omega) p hfk
  exact hinv m le_rfl

private lemma iterUnary_ext_param_bc {α : Type}
    (step1 : (α × ℕ) × List Bool → List Bool) (init1 : α → List Bool)
    (step2 : α → ℕ → List Bool → List Bool) (init2 : α → List Bool)
    (hinit : ∀ a, init1 a = init2 a)
    (hstep : ∀ a k acc, step1 ((a, k), acc) = step2 a k acc) (a : α) :
    ∀ k, iterUnary step1 init1 a k =
      iterUnary (fun p : (Unit × ℕ) × List Bool ↦ step2 a p.1.2 p.2) (fun _ ↦ init2 a) () k := by
  intro k; induction k with
  | zero => rw [iterUnary_zero, iterUnary_zero, hinit]
  | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih, hstep]

private lemma computableInPolyTime_boundedCard_aux (isMin : Bool) (K : ℕ) :
    ComputableInPolyTime encPack encodeFinsetNat
      (fun x : PackInst ↦
        (if isMin then boundedCardPackSol K x.1 x.2.1 x.2.2.1 x.2.2.2
         else boundedCardCoverSol K x.1 x.2.1 x.2.2.1 x.2.2.2).map Fin.valEmbedding) := by
  let e1 := encodeProdList encPack unaryUnit; let e2 := encodeProdList e1 unaryUnit
  have hL0 : ComputableInPolyTime encPack idB encPack :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hn0 : ComputableInPolyTime encPack unaryUnit (fun x ↦ x.1) := computableInPolyTime_n
  have hWb0 := padd (padd (hL0.comp (computableInPolyTime_length idB)) hn0) (pconst 2)
  have hcellW0 := padd (padd (pconst 1) hWb0) hn0
  have hlim0 : ComputableInPolyTime encPack unaryUnit (fun x ↦ (x.1 + 1) ^ K) :=
    (hn0.comp (computableInPolyTime_evalPoly_unary unaryUnit ((Polynomial.X + 1) ^ K))).of_eq
      fun _ ↦ by simp
  have hx1 : ComputableInPolyTime e1 encPack (fun p ↦ p.1) := pfst
  have ht1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.2) := psnd
  have hL1 : ComputableInPolyTime e1 idB (fun p ↦ encPack p.1) := pfst.comp hL0
  have hn1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.1.1) := pfst.comp hn0
  have hWb1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ (encPack p.1).length + p.1.1 + 2) :=
    pfst.comp hWb0
  have hcellW1 : ComputableInPolyTime e1 unaryUnit
      (fun p ↦ 1 + ((encPack p.1).length + p.1.1 + 2) + p.1.1) := pfst.comp hcellW0
  have hmask1 : ComputableInPolyTime e1 idB
      (fun p : PackInst × ℕ ↦
        (List.range p.1.1).map fun i ↦ memBoundedSubsetBool p.1.1 p.2 i K) :=
    hn1.build_bool_list
      (computableInPolyTime_memBoundedSubsetBool (pfst.comp hn1) (pfst.comp ht1) psnd K)
  have hwSum1 := ((hx1.prodMk (pconst 2)).prodMk hmask1).comp computableInPolyTime_candSumBits_gen
  have hvSum1 := ((hx1.prodMk (padd (pconst 2) hn1)).prodMk hmask1).comp
    computableInPolyTime_candSumBits_gen
  have hbnd1 := (hL1.prodMk (pconst 1)).comp computableInPolyTime_decodeTok
  have hvalid1 : ComputableInPolyTime e1 encodeBool
      (fun p : PackInst × ℕ ↦
        let S := decodeBoundedSubset K p.1.1 p.2
        if isMin then decide (IsMaximalPacking p.1.2.1 p.1.2.2.2 S)
        else decide (IsMinimalCover p.1.2.1 p.1.2.2.2 S)) := by
    have hw_j2 : ComputableInPolyTime e2 idB (fun q ↦ decodeTok (encPack q.1.1) (2 + q.2)) :=
      ((pfst.comp hL1).prodMk (padd (pconst 2) psnd)).comp computableInPolyTime_decodeTok
    have htrue : ComputableInPolyTime e1 encodeBool _ :=
      (pbinLe hwSum1 hbnd1).and ((hn1.exists_lt
        ((pgetD (pfst.comp hmask1) psnd).not.and
          (pbinLe (pbinAdd (pfst.comp hwSum1) hw_j2) (pfst.comp hbnd1)))).not)
    have hfalse : ComputableInPolyTime e1 encodeBool _ :=
      (pbinLe hbnd1 hwSum1).and ((hn1.exists_lt
        ((pgetD (pfst.comp hmask1) psnd).and
          (pbinLe (pbinAdd (pfst.comp hbnd1) hw_j2) (pfst.comp hwSum1)))).not)
    have haux : ∀ p : PackInst × ℕ,
        (∀ j, ((List.range p.1.1).map fun i ↦
            memBoundedSubsetBool p.1.1 p.2 i K).getD j false =
            if h : j < p.1.1 then decide (⟨j, h⟩ ∈ decodeBoundedSubset K p.1.1 p.2)
            else false) ∧
        binVal (candSumBits (encPack p.1) p.1.1 2 ((encPack p.1).length + p.1.1 + 2)
            ((List.range p.1.1).map fun i ↦ memBoundedSubsetBool p.1.1 p.2 i K)) =
          totalWeight p.1.2.1 (decodeBoundedSubset K p.1.1 p.2) ∧
        binVal (decodeTok (encPack p.1) 1) = p.1.2.2.2 := by
      intro p
      set S := decodeBoundedSubset K p.1.1 p.2
      have hmask_get : ∀ j, ((List.range p.1.1).map fun i ↦
          memBoundedSubsetBool p.1.1 p.2 i K).getD j false =
          if h : j < p.1.1 then decide (⟨j, h⟩ ∈ S) else false := fun j ↦ by
        by_cases hj : j < p.1.1
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj])]
          simp [hj, memBoundedSubsetBool_eq K p.1.1 p.2 hj, S]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
          simp [hj]
      have hfilt : Finset.univ.filter (fun j : Fin p.1.1 ↦
          ((List.range p.1.1).map fun i ↦
            memBoundedSubsetBool p.1.1 p.2 i K).getD j.1 false = true) = S := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hmask_get j.1]; simp
      exact ⟨hmask_get, by rw [(binVal_candSumBits p.1 _).1, hfilt, totalWeight_def],
        by rw [(decodeTok_encPack p.1).2.1, binVal_encodeBinaryNat]⟩
    have hex_iff : ∀ n (P : ℕ → Bool),
        ((List.range n).any P = true) ↔ ∃ j : Fin n, P j.1 = true := fun n P ↦ by
      rw [List.any_eq_true]
      exact ⟨fun ⟨j, hj, hp⟩ ↦ ⟨⟨j, List.mem_range.mp hj⟩, hp⟩,
        fun ⟨j, hp⟩ ↦ ⟨j.1, List.mem_range.mpr j.2, hp⟩⟩
    cases isMin
    · refine hfalse.of_eq fun p ↦ ?_
      dsimp only [Function.comp_apply, idB, id]; simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨hmask_get, hws, hbd⟩ := haux p
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      rw [Bool.and_eq_true, binLe_eq_decide, hbd, hws, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, hex_iff, isMinimalCover_iff]
      simp only [decide_eq_true_eq, Bool.and_eq_true, hmask_get, Fin.is_lt, ↓reduceDIte,
        Fin.eta, binLe_eq_decide, binVal_binAdd, (decodeTok_encPack p.1).2.2.1,
        binVal_encodeBinaryNat, hbd, hws]
      refine and_congr_right fun _ ↦ ⟨fun hno j hj ↦ ?_, fun hmin ⟨j, hj, _⟩ ↦ ?_⟩
      · have hle : p.1.2.1 j ≤ totalWeight p.1.2.1 (decodeBoundedSubset K p.1.1 p.2) := by
          rw [totalWeight_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
        by_contra hnot; have h1 := totalWeight_erase p.1.2.1 hj; exact hno ⟨j, hj, by omega⟩
      · have hle : p.1.2.1 j ≤ totalWeight p.1.2.1 (decodeBoundedSubset K p.1.1 p.2) := by
          rw [totalWeight_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
        have h1 := totalWeight_erase p.1.2.1 hj; have h2 := hmin j hj; omega
    · refine htrue.of_eq fun p ↦ ?_
      dsimp only [Function.comp_apply, idB, id]; simp only [↓reduceIte]
      have ⟨hmask_get, hws, hbd⟩ := haux p
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      rw [Bool.and_eq_true, binLe_eq_decide, hws, hbd, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, hex_iff, isMaximalPacking_iff]
      simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', hmask_get, Fin.is_lt,
        ↓reduceDIte, Fin.eta, decide_eq_false_iff_not, binLe_eq_decide, binVal_binAdd,
        (decodeTok_encPack p.1).2.2.1, binVal_encodeBinaryNat, hws, hbd]
      refine and_congr_right fun _ ↦ ⟨fun hno j hj ↦ ?_, fun hmax ⟨j, hj, _⟩ ↦ ?_⟩
      · by_contra hnot; exact hno ⟨j, hj, by omega⟩
      · have h2 := hmax j hj; omega
  let candCell (p : PackInst × ℕ) : List Bool :=
    let W_b := (encPack p.1).length + p.1.1 + 2; let S := decodeBoundedSubset K p.1.1 p.2
    let valid := if isMin then decide (IsMaximalPacking p.1.2.1 p.1.2.2.2 S)
      else decide (IsMinimalCover p.1.2.1 p.1.2.2.2 S)
    if valid then
      true :: padBitsRight W_b (candSumBits (encPack p.1) p.1.1 (2 + p.1.1) W_b
        ((List.range p.1.1).map fun i ↦ memBoundedSubsetBool p.1.1 p.2 i K)) ++
        ((List.range p.1.1).map fun i ↦ memBoundedSubsetBool p.1.1 p.2 i K)
    else List.replicate (1 + W_b + p.1.1) false
  have hcand1 : ComputableInPolyTime e1 idB candCell :=
    ComputableInPolyTime.ite hvalid1 (pcons (pconst true) (pappend (ppad hWb1 hvSum1) hmask1))
      (prepF hcellW1)
  let loopRes (x : PackInst) : List Bool :=
    let W_b := (encPack x).length + x.1 + 2
    iterUnary (fun ((_, t), acc) ↦ betterCellBits isMin W_b acc (candCell (x, t)))
      (fun _ ↦ List.replicate (1 + W_b + x.1) false) () ((x.1 + 1) ^ K)
  have hloop0 : ComputableInPolyTime encPack idB loopRes :=
    (hlim0.iterate_unary_bounded (prepF hcellW0)
      (((pfst.comp hWb1).prodMk (psnd.prodMk
        (((pfst.comp pfst).prodMk (pfst.comp psnd)).comp hcand1))).comp
        (computableInPolyTime_betterCellBits isMin))
      hcellW0 (fun x j hj ↦ by
        induction j with
        | zero => simp [iterUnary_zero]
        | succ j ih =>
          rw [iterUnary_succ]; dsimp only [Function.comp_apply]
          have hcl : (candCell (x, j)).length ≤ 1 + ((encPack x).length + x.1 + 2) + x.1 := by
            dsimp only [candCell]
            by_cases hv : (if isMin then decide (IsMaximalPacking x.2.1 x.2.2.2
              (decodeBoundedSubset K x.1 j)) else decide (IsMinimalCover x.2.1 x.2.2.2
              (decodeBoundedSubset K x.1 j))) = true
            · simp [hv]
            · simp [hv]
          exact length_betterCellBits_le isMin _ _ _ _ (ih (by omega)) hcl)).of_eq fun x ↦
      iterUnary_ext_param_bc _ _
        (fun a t acc ↦ betterCellBits isMin ((encPack a).length + a.1 + 2) acc (candCell (a, t)))
        (fun a ↦ List.replicate (1 + ((encPack a).length + a.1 + 2) + a.1) false)
        (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) x ((x.1 + 1) ^ K)
  refine
    PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
    (pread hloop0 (padd (pconst 1) hWb0) hn0) fun x ↦ ?_
  dsimp only [Function.comp_apply, idB, id]
  set W_b := (encPack x).length + x.1 + 2
  let fCand (t : ℕ) : Option (ℕ × Finset (Fin x.1)) :=
    let S := decodeBoundedSubset K x.1 t
    let ok := if isMin then IsMaximalPacking x.2.1 x.2.2.2 S else IsMinimalCover x.2.1 x.2.2.2 S
    if ok then some (totalValue x.2.2.1 S, S) else none
  have hloop_eq : loopRes x =
      encDPCell W_b x.1 (pickBestOpt isMin ((List.range ((x.1 + 1) ^ K)).map fCand)) := by
    refine iterUnary_betterCellBits_eq_bc isMin W_b ((x.1 + 1) ^ K) fCand
      (fun t ↦ candCell (x, t)) (fun t _ p hp ↦ ?_) (fun t _ ↦ ?_)
    · dsimp only [fCand] at hp
      by_cases hok : (if isMin then IsMaximalPacking x.2.1 x.2.2.2 (decodeBoundedSubset K x.1 t)
        else IsMinimalCover x.2.1 x.2.2.2 (decodeBoundedSubset K x.1 t))
      · simp only [hok, ↓reduceIte, Option.some.injEq] at hp
        subst hp; exact (subset_sum_lt_pow_Wb x (decodeBoundedSubset K x.1 t)).2
      · simp [hok] at hp
    · dsimp only [candCell, fCand]
      set S := decodeBoundedSubset K x.1 t
      have hmask_get : ∀ j, ((List.range x.1).map fun i ↦
          memBoundedSubsetBool x.1 t i K).getD j false =
          if h : j < x.1 then decide (⟨j, h⟩ ∈ S) else false := fun j ↦ by
        by_cases hj : j < x.1
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj])]
          simp [hj, memBoundedSubsetBool_eq K x.1 t hj, S]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
          simp [hj]
      have hfilt : Finset.univ.filter (fun j : Fin x.1 ↦
          ((List.range x.1).map fun i ↦
            memBoundedSubsetBool x.1 t i K).getD j.1 false = true) = S := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hmask_get j.1]; simp
      have hvs : padBitsRight W_b (candSumBits (encPack x) x.1 (2 + x.1) W_b
          ((List.range x.1).map fun i ↦ memBoundedSubsetBool x.1 t i K)) =
          padBitsRight W_b (encodeBinaryNat (totalValue x.2.2.1 S)) := by
        have hlt := (subset_sum_lt_pow_Wb x S).2
        exact padBitsRight_eq_of_binVal_eq
          (by rw [(binVal_candSumBits x _).2, hfilt, ← totalValue_def]; exact hlt)
          (by simpa using hlt)
          (by rw [(binVal_candSumBits x _).2, hfilt, totalValue_def, binVal_encodeBinaryNat])
      have hmask_eq : ((List.range x.1).map fun i ↦ memBoundedSubsetBool x.1 t i K) =
          (List.range x.1).map fun j ↦ if h : j < x.1 then decide (⟨j, h⟩ ∈ S) else false := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        simp only [List.length_map, List.length_range] at hj
        have hg := hmask_get j
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]),
          Option.getD_some] at hg
        simp [hj, hg]
      cases isMin
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; split_ifs
        · rw [hvs, hmask_eq]; simp [encDPCell_def, W_b]
        · simp [encDPCell_def, W_b]
      · simp only [↓reduceIte, decide_eq_true_eq]; split_ifs
        · rw [hvs, hmask_eq]; simp [encDPCell_def, W_b]
        · simp [encDPCell_def, W_b]
  rw [hloop_eq]
  cases hp : pickBestOpt isMin ((List.range ((x.1 + 1) ^ K)).map fCand) with
  | none =>
    have hsol : (if isMin then boundedCardPackSol K x.1 x.2.1 x.2.2.1 x.2.2.2
        else boundedCardCoverSol K x.1 x.2.1 x.2.2.1 x.2.2.2) = ∅ := by
      cases isMin <;> simp [boundedCardPackSol_def, boundedCardCoverSol_def, fCand] at hp ⊢ <;>
        simp [hp]
    rw [hsol]; ext i; rw [mem_decodeBoolListToFinsetNat_iff, readSlice_def, encDPCell_def]
    by_cases hi : i < x.1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), List.getElem_map,
        List.getElem_range, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      simp
  | some p =>
    rcases p with ⟨val, S⟩
    have hsol : (if isMin then boundedCardPackSol K x.1 x.2.1 x.2.2.1 x.2.2.2
        else boundedCardCoverSol K x.1 x.2.1 x.2.2.1 x.2.2.2) = S := by
      cases isMin <;> simp [boundedCardPackSol_def, boundedCardCoverSol_def, fCand] at hp ⊢ <;>
        simp [hp]
    rw [hsol, readSlice_encDPCell_sol, ← finsetToNat_def]
    exact finsetToNat_eq_decode_of_mask S _ fun j ↦ by by_cases hj : j < x.1 <;> simp [hj]

/-- For every fixed `K : ℕ`, `boundedCardPackSol K` is computable in polynomial time on
binary-encoded instances. -/
theorem computableInPolyTime_boundedCardPackSol (K : ℕ) :
    ComputableInPolyTime encodeExtremalKnapsackTuple encodeFinsetNat
      (fun x : ExtremalKnapsackInstance ↦
        (boundedCardPackSol K x.1 x.2.1 x.2.2.1 x.2.2.2).map Fin.valEmbedding) :=
  computableInPolyTime_boundedCard_aux true K

/-- For every fixed `K : ℕ`, `boundedCardCoverSol K` is computable in polynomial time on
binary-encoded instances. -/
theorem computableInPolyTime_boundedCardCoverSol (K : ℕ) :
    ComputableInPolyTime encodeExtremalKnapsackTuple encodeFinsetNat
      (fun x : ExtremalKnapsackInstance ↦
        (boundedCardCoverSol K x.1 x.2.1 x.2.2.1 x.2.2.2).map Fin.valEmbedding) :=
  computableInPolyTime_boundedCard_aux false K

end BoundedComplexity

end Optimization
