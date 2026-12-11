module

public import PaperLib.InformationTheory.Cryptography.FunctionSecretSharing.DPF
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import Mathlib.Data.ZMod.Basic
import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tree-based distributed comparison and interval functions

A two-party *distributed comparison function* (DCF) splits the comparison function `f^<_{α,β}` on
`d`-bit inputs (value `β` when `x < α` lexicographically, zero otherwise) over an arbitrary abelian
group `G` into two short keys `k₀, k₁` such that `Eval(k₀, x) + Eval(k₁, x) = f^<_{α,β}(x)` for
every `x`, while each key alone is computationally indistinguishable from a uniformly random key
(proved in `DCFPrivacy.lean`). This module formalizes the single-tree construction of
Boyle–Gilboa–Ishai (CCS 2016) with the compact per-level value-correction recurrence of
Boyle–Chandran–Gilboa–Gupta–Ishai–Kumar–Rathee (EUROCRYPT 2021, Figure 1), together with the
derived *distributed interval function* (DIF) for `f_{[a,b],β}`.

Both parties walk down the binary tree along their input `x`, using a length-expanding generator
`G : {0,1}^λ → {0,1}^{2λ+2m+2}` whose output is parsed as
`s_L (λ) ‖ v_L (m) ‖ t_L (1) ‖ s_R (λ) ‖ v_R (m) ‖ t_R (1)`.
On the path to `α`, their control bits differ, and the per-level value correction `vCW` absorbs the
accumulated share difference so that stepping off the path to `x < α` deposits `β` while stepping
off to `x > α` deposits `0`; thereafter both parties hold identical states and their signed
contributions `(-1)^b · u` cancel in any abelian group `G` (not necessarily of characteristic `2`).

By parameterizing the leaf payload independently (`genCompFn α β_lt β_eq`), we obtain both strict
`<` (`β_eq = 0`) and non-strict `≤` (`β_eq = β`) comparisons directly, so the closed-interval
function `intervalFn a b β x = compLeFn b β x - compFn a β x` (when `a ≤ b`) avoids endpoint
overflow even at `b = 1^d`.

## Main definitions

* `bitLt`, `bitLe`, `bitsToNat`: MSB-first lexicographic order on `Fin d → Bool` and its binary
  value.
* `compFn`, `compLeFn`, `intervalFn`, `genCompFn`: comparison and closed-interval target functions.
* `signed`: group negation controlled by a party or control bit (`(-1)^b · v`).
* `DCFCorrectionWord`, `DCFKey`, `dcfGenAux`, `dcfGen`, `dcfLeGen`, `dcfEval`: the tree-DCF
  construction over an arbitrary abelian group `G`.
* `zmodPow2ToBits`, `bitsToZModPow2`, `encZModPow2`, `encDCFKey`: fixed-width wire encoding for
  `G = ZMod (2 ^ m)`.
* `DIFKey`, `difGen`, `difGenZMod`, `difEval`, `encDIFKey`: two-key distributed interval function
  for `f_{[a,b],β}`.

## Main results

* `bitLt_eq_true_iff_bitsToNat_lt`, `bitLe_eq_true_iff_bitsToNat_le`: equivalence of
  lexicographic bit order with `ℕ` order.
* `dcfEval_add_eq_genCompFn`, `dcfEval_add_eq_compFn`, `dcfEval_add_eq_compLeFn`: exact
  correctness over any abelian group `G`, for every generator and parameter.
* `dcfKey_bitLength_eq`: encoded `ZMod (2 ^ m)` DCF keys have exact length
  `(d + 1) * lam + (d + 1) * m + 2 * d + 1` bits.
* `difEval_add_eq_intervalFn`, `difKey_bitLength_eq`: exact correctness (including `b = 1^d` and
  `a > b`) and key length `2 * ((d + 1) * lam + (d + 1) * m + 2 * d + 1)` for interval FSS.

## References

* E. Boyle, N. Gilboa, Y. Ishai, *Function Secret Sharing: Improvements and Extensions*,
  CCS 2016, doi:10.1145/2976749.2978429.
* E. Boyle, N. Chandran, N. Gilboa, D. Gupta, Y. Ishai, N. Kumar, M. Rathee,
  *Function Secret Sharing for Mixed-Mode and Fixed-Point Secure Computation*,
  EUROCRYPT 2021, doi:10.1007/978-3-030-77886-6_30, Figure 1.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.FunctionSecretSharing

open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString

/-! ### Bit-string extensionality helpers for `DPF` operations -/

/-- Explicit `List.range` characterization of `chunk`. -/
theorem chunk_eq_map_range (w : List Bool) (off n : ℕ) :
    chunk w off n = (List.range n).map fun i => w.getD (off + i) false := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.length_map, List.length_range] at h₂
  have hget := getD_chunk (w := w) (off := off) (n := n) (i := i) h₂
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁] at hget
  simpa using hget

/-- Explicit `List.range` characterization of `xorBits`. -/
theorem xorBits_eq_map_range (n : ℕ) (u v : List Bool) :
    xorBits n u v = (List.range n).map fun i => u.getD i false ^^ v.getD i false := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.length_map, List.length_range] at h₂
  have hget := getD_xorBits (n := n) (i := i) u v h₂
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁] at hget
  simpa using hget

/-! ### Layer 1: Comparison and interval functions -/

/-- MSB-first strict lexicographic comparison on `d`-bit vectors. -/
def bitLt : {d : ℕ} → (Fin d → Bool) → (Fin d → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, x, y => (!x 0 && y 0) || (x 0 == y 0 && bitLt (Fin.tail x) (Fin.tail y))

/-- MSB-first non-strict lexicographic comparison on `d`-bit vectors. -/
def bitLe {d : ℕ} (x y : Fin d → Bool) : Bool :=
  bitLt x y || decide (x = y)

/-- MSB-first natural-number decoding of a `d`-bit vector. -/
def bitsToNat : {d : ℕ} → (Fin d → Bool) → ℕ
  | 0, _ => 0
  | d + 1, x => (if x 0 then 2 ^ d else 0) + bitsToNat (Fin.tail x)

/-- Every `d`-bit vector decodes strictly below `2 ^ d`. -/
theorem bitsToNat_lt_two_pow : ∀ {d : ℕ} (x : Fin d → Bool), bitsToNat x < 2 ^ d
  | 0, _ => by simp [bitsToNat]
  | d + 1, x => by
    have ih := bitsToNat_lt_two_pow (Fin.tail x)
    simp only [bitsToNat, pow_succ]
    cases x 0 <;> simp <;> omega

/-- MSB-first decoding `bitsToNat` is injective. -/
theorem bitsToNat_injective : ∀ {d : ℕ}, Function.Injective (bitsToNat (d := d))
  | 0, _, _, _ => funext fun i => i.elim0
  | d + 1, x, y, h => by
    have hx := bitsToNat_lt_two_pow (Fin.tail x)
    have hy := bitsToNat_lt_two_pow (Fin.tail y)
    simp only [bitsToNat] at h
    have h0 : x 0 = y 0 := by
      cases hx0 : x 0 <;> cases hy0 : y 0 <;>
        simp only [hx0, hy0, ↓reduceIte, Bool.false_eq_true] at h
      · rfl
      · omega
      · omega
      · rfl
    have ht : Fin.tail x = Fin.tail y := bitsToNat_injective (by rw [h0] at h; omega)
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht]

/-- `bitLt` coincides with `<` on `bitsToNat`. -/
theorem bitLt_eq_true_iff_bitsToNat_lt :
    ∀ {d : ℕ} (x y : Fin d → Bool), bitLt x y = true ↔ bitsToNat x < bitsToNat y
  | 0, _, _ => by simp [bitLt, bitsToNat]
  | d + 1, x, y => by
    have hx := bitsToNat_lt_two_pow (Fin.tail x)
    have hy := bitsToNat_lt_two_pow (Fin.tail y)
    have ih := bitLt_eq_true_iff_bitsToNat_lt (Fin.tail x) (Fin.tail y)
    simp only [bitLt, bitsToNat]
    cases x 0 <;> cases y 0 <;> simp [ih] <;> omega

/-- `bitLe` coincides with `≤` on `bitsToNat`. -/
theorem bitLe_eq_true_iff_bitsToNat_le {d : ℕ} (x y : Fin d → Bool) :
    bitLe x y = true ↔ bitsToNat x ≤ bitsToNat y := by
  simp only [bitLe, Bool.or_eq_true, decide_eq_true_eq, bitLt_eq_true_iff_bitsToNat_lt,
    ← bitsToNat_injective.eq_iff]
  omega

/-- Strict comparison function `f^<_{α,β}(x)`: `β` if `x < α` and `0` otherwise. -/
def compFn {d : ℕ} {G : Type*} [Zero G] (α : Fin d → Bool) (β : G) (x : Fin d → Bool) : G :=
  if bitLt x α then β else 0

/-- Non-strict comparison function `f^≤_{α,β}(x)`: `β` if `x ≤ α` and `0` otherwise. -/
def compLeFn {d : ℕ} {G : Type*} [Zero G] (α : Fin d → Bool) (β : G) (x : Fin d → Bool) : G :=
  if bitLe x α then β else 0

/-- Closed-interval function `f_{[a,b],β}(x)`: `β` if `a ≤ x ≤ b` and `0` otherwise. -/
def intervalFn {d : ℕ} {G : Type*} [Zero G] (a b : Fin d → Bool) (β : G)
    (x : Fin d → Bool) : G :=
  if bitLe a x && bitLe x b then β else 0

/-- Public unfolding lemma for `intervalFn` across Lean 4 module boundaries. -/
theorem intervalFn_apply {d : ℕ} {G : Type*} [Zero G] (a b : Fin d → Bool) (β : G)
    (x : Fin d → Bool) :
    intervalFn a b β x = if bitLe a x && bitLe x b then β else 0 := by rfl

/-- Generalized comparison function: `β_lt` if `x < α`, `β_eq` if `x = α`, and `0` if `x > α`. -/
def genCompFn {d : ℕ} {G : Type*} [Zero G] (α : Fin d → Bool) (β_lt β_eq : G)
    (x : Fin d → Bool) : G :=
  if bitLt x α then β_lt else if x = α then β_eq else 0

/-- Setting `β_eq = 0` recovers the strict comparison function `compFn`. -/
theorem genCompFn_zero_eq_compFn {d : ℕ} {G : Type*} [Zero G] (α : Fin d → Bool) (β : G)
    (x : Fin d → Bool) : genCompFn α β 0 x = compFn α β x := by
  simp [genCompFn, compFn]

/-- Setting `β_eq = β` recovers the non-strict comparison function `compLeFn`. -/
theorem genCompFn_self_eq_compLeFn {d : ℕ} {G : Type*} [Zero G] (α : Fin d → Bool) (β : G)
    (x : Fin d → Bool) : genCompFn α β β x = compLeFn α β x := by
  unfold genCompFn compLeFn bitLe
  by_cases hlt : bitLt x α = true
  · simp [hlt]
  · by_cases heq : x = α <;> simp [hlt, heq]

/-- When `a ≤ b`, the closed interval `[a, b]` decomposes without overflow as `f^≤_b - f^<_a`. -/
theorem intervalFn_eq_compLeFn_sub_compFn {d : ℕ} {G : Type*} [AddCommGroup G]
    {a b : Fin d → Bool} (hab : bitLe a b = true) (β : G) (x : Fin d → Bool) :
    intervalFn a b β x = compLeFn b β x - compFn a β x := by
  rw [bitLe_eq_true_iff_bitsToNat_le] at hab
  unfold intervalFn compLeFn compFn
  by_cases hax : bitLe a x = true
  · have hax' := (bitLe_eq_true_iff_bitsToNat_le a x).mp hax
    have hxa : bitLt x a = false := by
      cases h : bitLt x a
      · rfl
      · have := (bitLt_eq_true_iff_bitsToNat_lt x a).mp h; omega
    by_cases hxb : bitLe x b = true <;> simp [hax, hxb, hxa]
  · have hax' : ¬ bitsToNat a ≤ bitsToNat x := fun h =>
      hax ((bitLe_eq_true_iff_bitsToNat_le a x).mpr h)
    have hxa : bitLt x a = true := (bitLt_eq_true_iff_bitsToNat_lt x a).mpr (by omega)
    have hxb : bitLe x b = true := (bitLe_eq_true_iff_bitsToNat_le x b).mpr (by omega)
    simp [hax, hxa, hxb]

/-- When `a > b`, the closed interval `[a, b]` is empty. -/
theorem intervalFn_of_bitLe_false {d : ℕ} {G : Type*} [Zero G]
    {a b : Fin d → Bool} (hab : bitLe a b = false) (β : G) (x : Fin d → Bool) :
    intervalFn a b β x = 0 := by
  have hab' : ¬ bitsToNat a ≤ bitsToNat b := fun h => by
    have := (bitLe_eq_true_iff_bitsToNat_le a b).mpr h
    simp [hab] at this
  unfold intervalFn
  have hfalse : (bitLe a x && bitLe x b) = false := by
    cases h1 : bitLe a x
    · rfl
    · cases h2 : bitLe x b
      · rfl
      · have := (bitLe_eq_true_iff_bitsToNat_le a x).mp h1
        have := (bitLe_eq_true_iff_bitsToNat_le x b).mp h2
        omega
  simp [hfalse]

private theorem genCompFn_cons {d : ℕ} {G : Type*} [Zero G] (α x : Fin (d + 1) → Bool)
    (β_lt β_eq : G) (h : x 0 = α 0) :
    genCompFn α β_lt β_eq x = genCompFn (Fin.tail α) β_lt β_eq (Fin.tail x) := by
  unfold genCompFn
  have hlt : bitLt x α = bitLt (Fin.tail x) (Fin.tail α) := by simp [bitLt, h]
  have heq : (x = α) ↔ (Fin.tail x = Fin.tail α) := by
    constructor
    · rintro rfl; rfl
    · intro ht; rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail α, h, ht]
  simp [hlt, heq]

private theorem genCompFn_off_path {d : ℕ} {G : Type*} [Zero G] (α x : Fin (d + 1) → Bool)
    (β_lt β_eq : G) (h : x 0 = !α 0) :
    genCompFn α β_lt β_eq x = if α 0 then β_lt else 0 := by
  unfold genCompFn
  have hne : x ≠ α := fun hx => by
    have := congrFun hx 0
    rw [h] at this
    cases α 0 <;> simp at this
  have hlt : bitLt x α = α 0 := by
    simp only [bitLt, h]
    cases α 0 <;> rfl
  simp [hne, hlt]

/-! ### Layer 2: Algebraic DCF construction and exact correctness -/

/-- Conditional negation `(-1)^b · v` in an abelian group: `v` if `false`, `-v` if `true`. -/
def signed {G : Type*} [AddCommGroup G] (b : Bool) (v : G) : G :=
  if b then -v else v

@[simp] theorem signed_false {G : Type*} [AddCommGroup G] (v : G) : signed false v = v := by
  simp [signed]

@[simp] theorem signed_true {G : Type*} [AddCommGroup G] (v : G) : signed true v = -v := by
  simp [signed]

@[simp] theorem signed_zero {G : Type*} [AddCommGroup G] (b : Bool) : signed b (0 : G) = 0 := by
  cases b <;> simp [signed]

theorem signed_add {G : Type*} [AddCommGroup G] (b : Bool) (u v : G) :
    signed b (u + v) = signed b u + signed b v := by
  cases b <;> simp [signed, add_comm]

theorem signed_sub {G : Type*} [AddCommGroup G] (b : Bool) (u v : G) :
    signed b (u - v) = signed b u - signed b v := by
  cases b <;> simp [signed, sub_eq_add_neg, add_comm]

theorem signed_neg {G : Type*} [AddCommGroup G] (b : Bool) (v : G) :
    signed b (-v) = -signed b v := by
  cases b <;> simp [signed]

@[simp] theorem signed_involutive {G : Type*} [AddCommGroup G] (b : Bool) (v : G) :
    signed b (signed b v) = v := by
  cases b <;> simp [signed]

theorem signed_false_add_signed_true {G : Type*} [AddCommGroup G] (v : G) :
    signed false v + signed true v = 0 := by
  simp [signed]

theorem signed_not {G : Type*} [AddCommGroup G] (b : Bool) (v : G) :
    signed (!b) v = -signed b v := by
  cases b <;> simp [signed]

private theorem ite_sub_ite_of_xor_true {G : Type*} [AddCommGroup G] {t₀ t₁ : Bool}
    (ht : (t₀ ^^ t₁) = true) (c : G) :
    (if t₀ then c else 0) - (if t₁ then c else 0) = signed t₁ c := by
  cases t₀ <;> cases t₁ <;> simp_all [signed]

/-- The seed slice `s_L` (`false`) or `s_R` (`true`) of a DCF expansion
`s_L (lam) ‖ v_L (m) ‖ t_L (1) ‖ s_R (lam) ‖ v_R (m) ‖ t_R (1)`. -/
def dcfExpSeed (lam m : ℕ) (w : List Bool) (bit : Bool) : List Bool :=
  chunk w (if bit then lam + m + 1 else 0) lam

/-- The group-value slice `v_L` (`false`) or `v_R` (`true`) of a DCF expansion. -/
def dcfExpVal (lam m : ℕ) (w : List Bool) (bit : Bool) : List Bool :=
  chunk w (if bit then 2 * lam + m + 1 else lam) m

/-- The control bit `t_L` (`false`) or `t_R` (`true`) of a DCF expansion. -/
def dcfExpCtrl (lam m : ℕ) (w : List Bool) (bit : Bool) : Bool :=
  w.getD (if bit then 2 * lam + 2 * m + 1 else lam + m) false

theorem dcfExpSeed_def (lam m : ℕ) (w : List Bool) (bit : Bool) :
    dcfExpSeed lam m w bit = chunk w (if bit then lam + m + 1 else 0) lam := by
  rw [dcfExpSeed]

theorem dcfExpVal_def (lam m : ℕ) (w : List Bool) (bit : Bool) :
    dcfExpVal lam m w bit = chunk w (if bit then 2 * lam + m + 1 else lam) m := by
  rw [dcfExpVal]

theorem dcfExpCtrl_def (lam m : ℕ) (w : List Bool) (bit : Bool) :
    dcfExpCtrl lam m w bit = w.getD (if bit then 2 * lam + 2 * m + 1 else lam + m) false := by
  rw [dcfExpCtrl]

@[simp] theorem length_dcfExpSeed (lam m : ℕ) (w : List Bool) (bit : Bool) :
    (dcfExpSeed lam m w bit).length = lam := by
  simp [dcfExpSeed]

@[simp] theorem length_dcfExpVal (lam m : ℕ) (w : List Bool) (bit : Bool) :
    (dcfExpVal lam m w bit).length = m := by
  simp [dcfExpVal]

/-- A DCF level correction word `(sCW, vCW, tLCW, tRCW)`. -/
abbrev DCFCorrectionWord (G : Type*) := List Bool × G × Bool × Bool

/-- The control correction bit on side `bit`. -/
def dcfCWCtrl {G : Type*} (cw : DCFCorrectionWord G) (bit : Bool) : Bool :=
  if bit then cw.2.2.2 else cw.2.2.1

theorem dcfCWCtrl_def {G : Type*} (cw : DCFCorrectionWord G) (bit : Bool) :
    dcfCWCtrl cw bit = if bit then cw.2.2.2 else cw.2.2.1 := by
  rw [dcfCWCtrl]

/-- A tree-DCF key for `d`-bit inputs with output group `G`. Just as in `DPFKey`, the initial
control bit `ctrl` doubles as the party index `b ∈ {false, true}`. -/
structure DCFKey (d : ℕ) (G : Type*) where
  /-- The initial seed `s^{(0)}`. -/
  seed : List Bool
  /-- The initial control bit `t^{(0)}`, which also serves as the party index `b`. -/
  ctrl : Bool
  /-- The correction word of each level. -/
  cw : Fin d → DCFCorrectionWord G
  /-- The leaf output correction word. -/
  cwOut : G
  /-- Every seed correction has the length of the initial seed. -/
  length_cw : ∀ ℓ, (cw ℓ).1.length = seed.length

/-- The Boyle+ EUROCRYPT '21 (Figure 1) level correction word at a level with path bit `a`,
payload `β_lt`, party-1 control bit `t₁`, expansions `w₀, w₁`, and running share-sum `vAcc`. -/
def dcfLevelCW {G : Type*} [AddCommGroup G] (conv : List Bool → G) (lam m : ℕ) (a : Bool)
    (β_lt : G) (t₁ : Bool) (w₀ w₁ : List Bool) (vAcc : G) : DCFCorrectionWord G :=
  (xorBits lam (dcfExpSeed lam m w₀ (!a)) (dcfExpSeed lam m w₁ (!a)),
    signed t₁ (conv (dcfExpVal lam m w₁ (!a)) - conv (dcfExpVal lam m w₀ (!a)) - vAcc +
      if a then β_lt else 0),
    dcfExpCtrl lam m w₀ false ^^ dcfExpCtrl lam m w₁ false ^^ !a,
    dcfExpCtrl lam m w₀ true ^^ dcfExpCtrl lam m w₁ true ^^ a)

theorem dcfLevelCW_def {G : Type*} [AddCommGroup G] (conv : List Bool → G) (lam m : ℕ) (a : Bool)
    (β_lt : G) (t₁ : Bool) (w₀ w₁ : List Bool) (vAcc : G) :
    dcfLevelCW conv lam m a β_lt t₁ w₀ w₁ vAcc =
      (xorBits lam (dcfExpSeed lam m w₀ (!a)) (dcfExpSeed lam m w₁ (!a)),
        signed t₁ (conv (dcfExpVal lam m w₁ (!a)) - conv (dcfExpVal lam m w₀ (!a)) - vAcc +
          if a then β_lt else 0),
        dcfExpCtrl lam m w₀ false ^^ dcfExpCtrl lam m w₁ false ^^ !a,
        dcfExpCtrl lam m w₀ true ^^ dcfExpCtrl lam m w₁ true ^^ a) := by
  rw [dcfLevelCW]

@[simp] theorem length_dcfLevelCW {G : Type*} [AddCommGroup G] (conv : List Bool → G)
    (lam m : ℕ) (a : Bool) (β_lt : G) (t₁ : Bool) (w₀ w₁ : List Bool) (vAcc : G) :
    (dcfLevelCW conv lam m a β_lt t₁ w₀ w₁ vAcc).1.length = lam := by
  simp [dcfLevelCW]

/-- Updated on-path accumulator `V_α'` after applying `vCW` at a level with path bit `a`. -/
def dcfNextAcc {G : Type*} [AddCommGroup G] (conv : List Bool → G) (lam m : ℕ) (a : Bool)
    (t₁ : Bool) (w₀ w₁ : List Bool) (vAcc vCW : G) : G :=
  vAcc + (conv (dcfExpVal lam m w₀ a) - conv (dcfExpVal lam m w₁ a)) + signed t₁ vCW

theorem dcfNextAcc_def {G : Type*} [AddCommGroup G] (conv : List Bool → G) (lam m : ℕ) (a : Bool)
    (t₁ : Bool) (w₀ w₁ : List Bool) (vAcc vCW : G) :
    dcfNextAcc conv lam m a t₁ w₀ w₁ vAcc vCW =
      vAcc + (conv (dcfExpVal lam m w₀ a) - conv (dcfExpVal lam m w₁ a)) + signed t₁ vCW := by
  rw [dcfNextAcc]

/-- One DCF state transition from expansion `w` and control bit `t` along child bit `x`. -/
def dcfStepW {G : Type*} (lam m : ℕ) (w : List Bool) (t : Bool) (cw : DCFCorrectionWord G)
    (x : Bool) : List Bool × Bool :=
  (if t then xorBits lam (dcfExpSeed lam m w x) cw.1 else dcfExpSeed lam m w x,
    dcfExpCtrl lam m w x ^^ (t && dcfCWCtrl cw x))

theorem dcfStepW_def {G : Type*} (lam m : ℕ) (w : List Bool) (t : Bool) (cw : DCFCorrectionWord G)
    (x : Bool) :
    dcfStepW lam m w t cw x =
      (if t then xorBits lam (dcfExpSeed lam m w x) cw.1 else dcfExpSeed lam m w x,
        dcfExpCtrl lam m w x ^^ (t && dcfCWCtrl cw x)) := by
  rw [dcfStepW]

/-- One DCF state transition expanding the seed with `prg`. -/
def dcfStep {G : Type*} (prg : List Bool → List Bool) (lam m : ℕ) (σ : List Bool × Bool)
    (cw : DCFCorrectionWord G) (x : Bool) : List Bool × Bool :=
  dcfStepW lam m (prg σ.1) σ.2 cw x

theorem dcfStep_def {G : Type*} (prg : List Bool → List Bool) (lam m : ℕ) (σ : List Bool × Bool)
    (cw : DCFCorrectionWord G) (x : Bool) :
    dcfStep prg lam m σ cw x = dcfStepW lam m (prg σ.1) σ.2 cw x := by
  rw [dcfStep]

/-- On the path `α`, the two control bits remain complementary. -/
theorem dcfStepW_ctrl_on_path {G : Type*} [AddCommGroup G] (conv : List Bool → G) (lam m : ℕ)
    (a : Bool) (β_lt : G) (w₀ w₁ : List Bool) (vAcc : G) {t₀ t₁ : Bool}
    (ht : (t₀ ^^ t₁) = true) :
    ((dcfStepW lam m w₀ t₀ (dcfLevelCW conv lam m a β_lt t₁ w₀ w₁ vAcc) a).2 ^^
      (dcfStepW lam m w₁ t₁ (dcfLevelCW conv lam m a β_lt t₁ w₀ w₁ vAcc) a).2) = true := by
  simp only [dcfStepW, dcfCWCtrl, dcfLevelCW]
  cases a <;> cases t₀ <;> cases t₁ <;> cases dcfExpCtrl lam m w₀ false <;>
    cases dcfExpCtrl lam m w₁ false <;> cases dcfExpCtrl lam m w₀ true <;>
    cases dcfExpCtrl lam m w₁ true <;> simp_all

/-- Off the path (`!a`), the two parties land on the exact same state `(seed, ctrl)`. -/
theorem dcfStepW_off_path {G : Type*} [AddCommGroup G] (conv : List Bool → G) (lam m : ℕ)
    (a : Bool) (β_lt : G) (w₀ w₁ : List Bool) (vAcc : G) {t₀ t₁ : Bool}
    (ht : (t₀ ^^ t₁) = true) :
    dcfStepW lam m w₀ t₀ (dcfLevelCW conv lam m a β_lt t₁ w₀ w₁ vAcc) (!a) =
      dcfStepW lam m w₁ t₁ (dcfLevelCW conv lam m a β_lt t₁ w₀ w₁ vAcc) (!a) := by
  cases t₀ <;> cases t₁ <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, Bool.false_eq_true] at ht
  · simp only [dcfStepW, dcfLevelCW, dcfCWCtrl, Prod.mk.injEq, Bool.false_and, Bool.xor_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨(xorBits_xorBits_cancel _ (length_dcfExpSeed _ _ _ _)).symm, ?_⟩
    cases a <;> simp <;> cases dcfExpCtrl lam m w₀ _ <;> cases dcfExpCtrl lam m w₁ _ <;> rfl
  · simp only [dcfStepW, dcfLevelCW, dcfCWCtrl, Prod.mk.injEq, Bool.false_and, Bool.xor_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [xorBits_comm lam (dcfExpSeed lam m w₀ _) (dcfExpSeed lam m w₁ _)]
      exact xorBits_xorBits_cancel _ (length_dcfExpSeed _ _ _ _)
    · cases a <;> simp

/-- Generate the `d` level correction words and leaf correction word along `α`. -/
def dcfGenCWs {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) (β_lt β_eq : G) :
    (d : ℕ) → (Fin d → Bool) → List Bool × Bool → List Bool × Bool → G →
      (Fin d → DCFCorrectionWord G) × G
  | 0, _, σ₀, σ₁, vAcc =>
    (Fin.elim0, signed σ₁.2 (convLeaf σ₁.1 - convLeaf σ₀.1 - vAcc + β_eq))
  | d + 1, α, σ₀, σ₁, vAcc =>
    let w₀ := prg σ₀.1
    let w₁ := prg σ₁.1
    let cw := dcfLevelCW conv lam m (α 0) β_lt σ₁.2 w₀ w₁ vAcc
    let vAcc' := dcfNextAcc conv lam m (α 0) σ₁.2 w₀ w₁ vAcc cw.2.1
    let rest := dcfGenCWs prg conv convLeaf lam m β_lt β_eq d (Fin.tail α)
      (dcfStepW lam m w₀ σ₀.2 cw (α 0)) (dcfStepW lam m w₁ σ₁.2 cw (α 0)) vAcc'
    (Fin.cons cw rest.1, rest.2)

theorem dcfGenCWs_zero {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) (β_lt β_eq : G) (α : Fin 0 → Bool)
    (σ₀ σ₁ : List Bool × Bool) (vAcc : G) :
    dcfGenCWs prg conv convLeaf lam m β_lt β_eq 0 α σ₀ σ₁ vAcc =
      (Fin.elim0, signed σ₁.2 (convLeaf σ₁.1 - convLeaf σ₀.1 - vAcc + β_eq)) := by
  simp [dcfGenCWs]

theorem dcfGenCWs_succ {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) (β_lt β_eq : G) (d : ℕ) (α : Fin (d + 1) → Bool)
    (σ₀ σ₁ : List Bool × Bool) (vAcc : G) :
    let w₀ := prg σ₀.1
    let w₁ := prg σ₁.1
    let cw := dcfLevelCW conv lam m (α 0) β_lt σ₁.2 w₀ w₁ vAcc
    let vAcc' := dcfNextAcc conv lam m (α 0) σ₁.2 w₀ w₁ vAcc cw.2.1
    let rest := dcfGenCWs prg conv convLeaf lam m β_lt β_eq d (Fin.tail α)
      (dcfStepW lam m w₀ σ₀.2 cw (α 0)) (dcfStepW lam m w₁ σ₁.2 cw (α 0)) vAcc'
    dcfGenCWs prg conv convLeaf lam m β_lt β_eq (d + 1) α σ₀ σ₁ vAcc =
      (Fin.cons cw rest.1, rest.2) := by
  simp [dcfGenCWs]

theorem length_dcfGenCWs {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) (β_lt β_eq : G) :
    ∀ (d : ℕ) (α : Fin d → Bool) (σ₀ σ₁ : List Bool × Bool) (vAcc : G) (ℓ : Fin d),
      ((dcfGenCWs prg conv convLeaf lam m β_lt β_eq d α σ₀ σ₁ vAcc).1 ℓ).1.length = lam
  | 0, _, _, _, _, ℓ => ℓ.elim0
  | d + 1, α, σ₀, σ₁, vAcc, ℓ => by
    refine Fin.cases ?_ (fun ℓ => ?_) ℓ
    · simp [dcfGenCWs]
    · simpa [dcfGenCWs] using length_dcfGenCWs prg conv convLeaf lam m β_lt β_eq d _ _ _ _ ℓ

/-- Generalized tree-DCF key generator for `genCompFn α β_lt β_eq` over any `[AddCommGroup G]`. -/
noncomputable def dcfGenAux {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m d : ℕ) (α : Fin d → Bool) (β_lt β_eq : G) :
    ProbComp (DCFKey d G × DCFKey d G) := do
  let v₀ ← ProbComp.uniform (Fin lam → Bool)
  let v₁ ← ProbComp.uniform (Fin lam → Bool)
  let r := dcfGenCWs prg conv convLeaf lam m β_lt β_eq d α
    (List.ofFn v₀, false) (List.ofFn v₁, true) 0
  pure (⟨List.ofFn v₀, false, r.1, r.2, fun ℓ => by simp [r, length_dcfGenCWs]⟩,
    ⟨List.ofFn v₁, true, r.1, r.2, fun ℓ => by simp [r, length_dcfGenCWs]⟩)

theorem eval_dcfGenAux {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m d : ℕ) (α : Fin d → Bool) (β_lt β_eq : G) :
    ProbComp.eval (dcfGenAux prg conv convLeaf lam m d α β_lt β_eq) =
      (PMF.uniformOfFintype (Fin lam → Bool)).bind fun v₀ =>
        (PMF.uniformOfFintype (Fin lam → Bool)).map fun v₁ =>
          let r := dcfGenCWs prg conv convLeaf lam m β_lt β_eq d α
            (List.ofFn v₀, false) (List.ofFn v₁, true) 0
          (⟨List.ofFn v₀, false, r.1, r.2, fun ℓ => by simp [r, length_dcfGenCWs]⟩,
            ⟨List.ofFn v₁, true, r.1, r.2, fun ℓ => by simp [r, length_dcfGenCWs]⟩) := by
  simp only [dcfGenAux, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map,
    Function.comp_def]

/-- Strict comparison (`<`) tree-DCF key generator (`β_eq = 0`). -/
noncomputable def dcfGen {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m d : ℕ) (α : Fin d → Bool) (β : G) :
    ProbComp (DCFKey d G × DCFKey d G) :=
  dcfGenAux prg conv convLeaf lam m d α β 0

/-- Non-strict comparison (`≤`) tree-DCF key generator (`β_eq = β`). -/
noncomputable def dcfLeGen {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m d : ℕ) (α : Fin d → Bool) (β : G) :
    ProbComp (DCFKey d G × DCFKey d G) :=
  dcfGenAux prg conv convLeaf lam m d α β β

/-- Recursive evaluator accumulating signed level contributions and the leaf correction. -/
def dcfEvalPath {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) (party : Bool) :
    (d : ℕ) → (Fin d → DCFCorrectionWord G) → G → (Fin d → Bool) → List Bool × Bool → G
  | 0, _, cwOut, _, σ => signed party (convLeaf σ.1 + if σ.2 then cwOut else 0)
  | d + 1, cw, cwOut, x, σ =>
    let w := prg σ.1
    let contrib := signed party (conv (dcfExpVal lam m w (x 0)) + if σ.2 then (cw 0).2.1 else 0)
    contrib + dcfEvalPath prg conv convLeaf lam m party d (Fin.tail cw) cwOut (Fin.tail x)
      (dcfStepW lam m w σ.2 (cw 0) (x 0))

/-- Evaluate a DCF key `k` at input `x` using `k.ctrl` as the party index. -/
def dcfEval {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) {d : ℕ} (k : DCFKey d G) (x : Fin d → Bool) : G :=
  dcfEvalPath prg conv convLeaf lam m k.ctrl d k.cw k.cwOut x (k.seed, k.ctrl)

private theorem dcfEvalPath_add_same {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) :
    ∀ (d : ℕ) (cw : Fin d → DCFCorrectionWord G) (cwOut : G) (x : Fin d → Bool)
      (σ : List Bool × Bool),
      dcfEvalPath prg conv convLeaf lam m false d cw cwOut x σ +
        dcfEvalPath prg conv convLeaf lam m true d cw cwOut x σ = 0
  | 0, _, cwOut, _, σ => signed_false_add_signed_true _
  | d + 1, cw, cwOut, x, σ => by
    simp only [dcfEvalPath]
    have ih := dcfEvalPath_add_same prg conv convLeaf lam m d (Fin.tail cw) cwOut (Fin.tail x)
      (dcfStepW lam m (prg σ.1) σ.2 (cw 0) (x 0))
    have hc := signed_false_add_signed_true
      (conv (dcfExpVal lam m (prg σ.1) (x 0)) + if σ.2 then (cw 0).2.1 else 0)
    calc _ = (signed false _ + signed true _) +
            (dcfEvalPath prg conv convLeaf lam m false d (Fin.tail cw) cwOut (Fin.tail x) _ +
              dcfEvalPath prg conv convLeaf lam m true d (Fin.tail cw) cwOut (Fin.tail x) _) := by
          abel
      _ = 0 + 0 := by rw [hc, ih]
      _ = 0 := add_zero 0

/-- Core DCF correctness invariant: from any two states with complementary control bits and any
starting accumulator `vAcc`, the signed evaluations plus `vAcc` equal `genCompFn α β_lt β_eq x`. -/
theorem dcfEvalPath_add_eq_genCompFn {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) (β_lt β_eq : G) :
    ∀ (d : ℕ) (α x : Fin d → Bool) (σ₀ σ₁ : List Bool × Bool) (vAcc : G),
      (σ₀.2 ^^ σ₁.2) = true →
      vAcc +
        (dcfEvalPath prg conv convLeaf lam m false d
            (dcfGenCWs prg conv convLeaf lam m β_lt β_eq d α σ₀ σ₁ vAcc).1
            (dcfGenCWs prg conv convLeaf lam m β_lt β_eq d α σ₀ σ₁ vAcc).2 x σ₀ +
          dcfEvalPath prg conv convLeaf lam m true d
            (dcfGenCWs prg conv convLeaf lam m β_lt β_eq d α σ₀ σ₁ vAcc).1
            (dcfGenCWs prg conv convLeaf lam m β_lt β_eq d α σ₀ σ₁ vAcc).2 x σ₁) =
        genCompFn α β_lt β_eq x
  | 0, α, x, σ₀, σ₁, vAcc, ht => by
    have hx : x = α := funext fun i => i.elim0
    subst hx
    simp only [dcfEvalPath, dcfGenCWs, genCompFn, bitLt, Bool.false_eq_true, ↓reduceIte,
      signed_false, signed_true]
    set c := signed σ₁.2 (convLeaf σ₁.1 - convLeaf σ₀.1 - vAcc + β_eq)
    have hdiff := ite_sub_ite_of_xor_true ht c
    have hsc : signed σ₁.2 c = convLeaf σ₁.1 - convLeaf σ₀.1 - vAcc + β_eq :=
      signed_involutive _ _
    calc vAcc + ((convLeaf σ₀.1 + if σ₀.2 then c else 0) +
            -(convLeaf σ₁.1 + if σ₁.2 then c else 0))
        = vAcc + (convLeaf σ₀.1 - convLeaf σ₁.1) +
            ((if σ₀.2 then c else 0) - (if σ₁.2 then c else 0)) := by abel
      _ = vAcc + (convLeaf σ₀.1 - convLeaf σ₁.1) + signed σ₁.2 c := by rw [hdiff]
      _ = vAcc + (convLeaf σ₀.1 - convLeaf σ₁.1) +
            (convLeaf σ₁.1 - convLeaf σ₀.1 - vAcc + β_eq) := by rw [hsc]
      _ = β_eq := by abel
  | d + 1, α, x, σ₀, σ₁, vAcc, ht => by
    simp only [dcfEvalPath, dcfGenCWs, Fin.cons_zero, Fin.tail_cons, signed_false, signed_true]
    set cw := dcfLevelCW conv lam m (α 0) β_lt σ₁.2 (prg σ₀.1) (prg σ₁.1) vAcc
    set vAcc' := dcfNextAcc conv lam m (α 0) σ₁.2 (prg σ₀.1) (prg σ₁.1) vAcc cw.2.1
    have hdiff := ite_sub_ite_of_xor_true ht cw.2.1
    have hlevel :
        (conv (dcfExpVal lam m (prg σ₀.1) (x 0)) + if σ₀.2 then cw.2.1 else 0) +
          -(conv (dcfExpVal lam m (prg σ₁.1) (x 0)) + if σ₁.2 then cw.2.1 else 0) =
        (conv (dcfExpVal lam m (prg σ₀.1) (x 0)) - conv (dcfExpVal lam m (prg σ₁.1) (x 0))) +
          signed σ₁.2 cw.2.1 := by
      rw [← hdiff]; abel
    by_cases hx : x 0 = α 0
    · rw [genCompFn_cons α x β_lt β_eq hx, hx]
      have hctrl := dcfStepW_ctrl_on_path conv lam m (α 0) β_lt (prg σ₀.1) (prg σ₁.1) vAcc ht
      have ih := dcfEvalPath_add_eq_genCompFn prg conv convLeaf lam m β_lt β_eq d
        (Fin.tail α) (Fin.tail x)
        (dcfStepW lam m (prg σ₀.1) σ₀.2 cw (α 0))
        (dcfStepW lam m (prg σ₁.1) σ₁.2 cw (α 0)) vAcc' hctrl
      rw [← ih]
      have hl' := hlevel
      rw [hx] at hl'
      simp only [vAcc', dcfNextAcc]
      calc _ = vAcc + ((conv (dcfExpVal lam m (prg σ₀.1) (α 0)) + if σ₀.2 then cw.2.1 else 0) +
              -(conv (dcfExpVal lam m (prg σ₁.1) (α 0)) + if σ₁.2 then cw.2.1 else 0)) +
              (dcfEvalPath prg conv convLeaf lam m false d _ _ (Fin.tail x) _ +
                dcfEvalPath prg conv convLeaf lam m true d _ _ (Fin.tail x) _) := by abel
        _ = _ := by rw [hl']; abel
    · have hxa : x 0 = !α 0 := by cases h1 : x 0 <;> cases h2 : α 0 <;> simp_all
      rw [genCompFn_off_path α x β_lt β_eq hxa, hxa]
      have hsame := dcfStepW_off_path conv lam m (α 0) β_lt (prg σ₀.1) (prg σ₁.1) vAcc ht
      have htail :
          dcfEvalPath prg conv convLeaf lam m false d
            (dcfGenCWs prg conv convLeaf lam m β_lt β_eq d (Fin.tail α)
              (dcfStepW lam m (prg σ₀.1) σ₀.2 cw (α 0))
              (dcfStepW lam m (prg σ₁.1) σ₁.2 cw (α 0)) vAcc').1
            (dcfGenCWs prg conv convLeaf lam m β_lt β_eq d (Fin.tail α)
              (dcfStepW lam m (prg σ₀.1) σ₀.2 cw (α 0))
              (dcfStepW lam m (prg σ₁.1) σ₁.2 cw (α 0)) vAcc').2
            (Fin.tail x) (dcfStepW lam m (prg σ₀.1) σ₀.2 cw (!α 0)) +
          dcfEvalPath prg conv convLeaf lam m true d
            (dcfGenCWs prg conv convLeaf lam m β_lt β_eq d (Fin.tail α)
              (dcfStepW lam m (prg σ₀.1) σ₀.2 cw (α 0))
              (dcfStepW lam m (prg σ₁.1) σ₁.2 cw (α 0)) vAcc').1
            (dcfGenCWs prg conv convLeaf lam m β_lt β_eq d (Fin.tail α)
              (dcfStepW lam m (prg σ₀.1) σ₀.2 cw (α 0))
              (dcfStepW lam m (prg σ₁.1) σ₁.2 cw (α 0)) vAcc').2
            (Fin.tail x) (dcfStepW lam m (prg σ₁.1) σ₁.2 cw (!α 0)) = 0 := by
        rw [hsame]
        exact dcfEvalPath_add_same prg conv convLeaf lam m d _ _ _ _
      have hl' := hlevel
      rw [hxa] at hl'
      have hsc : signed σ₁.2 cw.2.1 =
          conv (dcfExpVal lam m (prg σ₁.1) (!α 0)) - conv (dcfExpVal lam m (prg σ₀.1) (!α 0)) -
            vAcc + if α 0 then β_lt else 0 := signed_involutive _ _
      calc _ = vAcc + ((conv (dcfExpVal lam m (prg σ₀.1) (!α 0)) + if σ₀.2 then cw.2.1 else 0) +
              -(conv (dcfExpVal lam m (prg σ₁.1) (!α 0)) + if σ₁.2 then cw.2.1 else 0)) +
              (dcfEvalPath prg conv convLeaf lam m false d _ _ (Fin.tail x) _ +
                dcfEvalPath prg conv convLeaf lam m true d _ _ (Fin.tail x) _) := by abel
        _ = vAcc + ((conv (dcfExpVal lam m (prg σ₀.1) (!α 0)) -
              conv (dcfExpVal lam m (prg σ₁.1) (!α 0))) + signed σ₁.2 cw.2.1) + 0 := by
            rw [hl', htail]
        _ = if α 0 then β_lt else 0 := by rw [hsc]; abel

/-- **Exact DCF correctness (generalized payload).** For any `[AddCommGroup G]`, any generator and
converters, every key pair in the support of `dcfGenAux` sums to `genCompFn α β_lt β_eq`. -/
theorem dcfEval_add_eq_genCompFn {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m d : ℕ) (α : Fin d → Bool) (β_lt β_eq : G)
    {k₀ k₁ : DCFKey d G}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dcfGenAux prg conv convLeaf lam m d α β_lt β_eq)).support)
    (x : Fin d → Bool) :
    dcfEval prg conv convLeaf lam m k₀ x + dcfEval prg conv convLeaf lam m k₁ x =
      genCompFn α β_lt β_eq x := by
  simp only [dcfGenAux, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hk
  obtain ⟨v₀, -, v₁, -, rfl, rfl⟩ := hk
  simpa only [dcfEval, zero_add] using dcfEvalPath_add_eq_genCompFn prg conv convLeaf lam m β_lt
    β_eq d α x (List.ofFn v₀, false) (List.ofFn v₁, true) 0 rfl

/-- **Exact DCF correctness (`<`).** For any `[AddCommGroup G]`, every key pair in the support of
`dcfGen` sums to `compFn α β`. -/
theorem dcfEval_add_eq_compFn {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m d : ℕ) (α : Fin d → Bool) (β : G)
    {k₀ k₁ : DCFKey d G}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dcfGen prg conv convLeaf lam m d α β)).support)
    (x : Fin d → Bool) :
    dcfEval prg conv convLeaf lam m k₀ x + dcfEval prg conv convLeaf lam m k₁ x =
      compFn α β x := by
  rw [dcfEval_add_eq_genCompFn prg conv convLeaf lam m d α β 0 hk x, genCompFn_zero_eq_compFn]

/-- **Exact DCF correctness (`≤`).** For any `[AddCommGroup G]`, every key pair in the support of
`dcfLeGen` sums to `compLeFn α β`. -/
theorem dcfEval_add_eq_compLeFn {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m d : ℕ) (α : Fin d → Bool) (β : G)
    {k₀ k₁ : DCFKey d G}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dcfLeGen prg conv convLeaf lam m d α β)).support)
    (x : Fin d → Bool) :
    dcfEval prg conv convLeaf lam m k₀ x + dcfEval prg conv convLeaf lam m k₁ x =
      compLeFn α β x := by
  rw [dcfEval_add_eq_genCompFn prg conv convLeaf lam m d α β β hk x, genCompFn_self_eq_compLeFn]

/-- Every key pair generated by `dcfGenAux` has seed length `lam`. -/
theorem seed_length_of_mem_support_dcfGenAux {G : Type} [AddCommGroup G]
    {prg : List Bool → List Bool} {conv convLeaf : List Bool → G} {lam m d : ℕ}
    {α : Fin d → Bool} {β_lt β_eq : G} {k₀ k₁ : DCFKey d G}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dcfGenAux prg conv convLeaf lam m d α β_lt β_eq)).support) :
    k₀.seed.length = lam ∧ k₁.seed.length = lam := by
  simp only [dcfGenAux, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hk
  obtain ⟨v₀, -, v₁, -, rfl, rfl⟩ := hk
  simp

/-! ### Layer 3a: Fixed-width encoding (`ZMod (2 ^ m)`) and key size -/

/-- Little-endian `m`-bit encoding of `x : ZMod (2 ^ m)`. -/
def zmodPow2ToBits (m : ℕ) (x : ZMod (2 ^ m)) : List Bool :=
  (List.range m).map fun i => x.val.testBit i

/-- Little-endian decoding of the first `m` bits of `w` (padded with `false`) into `ℕ`. -/
def bitsToNatLE : ℕ → List Bool → ℕ
  | 0, _ => 0
  | m + 1, w => (if w.headD false then 1 else 0) + 2 * bitsToNatLE m w.tail

/-- Little-endian decoding of the first `m` bits of `w` (padded with `false`) into `ZMod (2^m)`. -/
def bitsToZModPow2 (m : ℕ) (w : List Bool) : ZMod (2 ^ m) :=
  (bitsToNatLE m w : ZMod (2 ^ m))

@[simp] theorem length_zmodPow2ToBits (m : ℕ) (x : ZMod (2 ^ m)) :
    (zmodPow2ToBits m x).length = m := by
  simp [zmodPow2ToBits]

theorem bitsToNatLE_lt : ∀ (m : ℕ) (w : List Bool), bitsToNatLE m w < 2 ^ m
  | 0, _ => by simp [bitsToNatLE]
  | m + 1, w => by
    have ih := bitsToNatLE_lt m w.tail
    simp only [bitsToNatLE, pow_succ]
    cases w.headD false <;> simp <;> omega

private theorem testBit_add_two_mul (b : Bool) (n i : ℕ) :
    ((if b then 1 else 0) + 2 * n).testBit i = match i with | 0 => b | k + 1 => n.testBit k := by
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    cases b <;> simp [Nat.add_mod]
  | succ k =>
    rw [Nat.testBit_succ]
    have hdiv : ((if b then 1 else 0) + 2 * n) / 2 = n := by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    rw [hdiv]

theorem testBit_bitsToNatLE : ∀ (m : ℕ) (w : List Bool) (i : ℕ),
    (bitsToNatLE m w).testBit i = (decide (i < m) && w.getD i false)
  | 0, _, i => by simp [bitsToNatLE]
  | m + 1, w, i => by
    rw [bitsToNatLE, testBit_add_two_mul]
    cases i with
    | zero => cases w <;> simp
    | succ k =>
      dsimp only
      rw [testBit_bitsToNatLE m w.tail k]
      cases w <;> simp

theorem val_bitsToZModPow2 (m : ℕ) (w : List Bool) :
    (bitsToZModPow2 m w).val = bitsToNatLE m w :=
  ZMod.val_natCast_of_lt (bitsToNatLE_lt m w)

/-- Re-encoding `bitsToZModPow2 m w` returns the first `m` padded bits of `w`. -/
theorem zmodPow2ToBits_bitsToZModPow2 (m : ℕ) (w : List Bool) :
    zmodPow2ToBits m (bitsToZModPow2 m w) = chunk w 0 m := by
  rw [chunk_eq_map_range, zmodPow2ToBits]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp [val_bitsToZModPow2, testBit_bitsToNatLE, hi]

/-- Decoding inverts `zmodPow2ToBits m`. -/
theorem bitsToZModPow2_zmodPow2ToBits (m : ℕ) (x : ZMod (2 ^ m)) :
    bitsToZModPow2 m (zmodPow2ToBits m x) = x := by
  apply ZMod.val_injective
  rw [val_bitsToZModPow2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bitsToNatLE]
  by_cases hi : i < m
  · simp [zmodPow2ToBits, hi]
  · have hlt : x.val < 2 ^ i := lt_of_lt_of_le (ZMod.val_lt x)
      (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt]

theorem zmodPow2ToBits_injective (m : ℕ) : Function.Injective (zmodPow2ToBits m) :=
  Function.LeftInverse.injective (bitsToZModPow2_zmodPow2ToBits m)

/-- The fixed-width `m`-bit embedding of `ZMod (2 ^ m)`. -/
@[expose] def encZModPow2 (m : ℕ) : ZMod (2 ^ m) ↪ List Bool :=
  ⟨zmodPow2ToBits m, zmodPow2ToBits_injective m⟩

@[simp] theorem encZModPow2_apply (m : ℕ) (x : ZMod (2 ^ m)) :
    encZModPow2 m x = zmodPow2ToBits m x := rfl

theorem bitsToZModPow2_append (m : ℕ) {l : List Bool} (hl : l.length = m) (r : List Bool) :
    bitsToZModPow2 m (l ++ r) = bitsToZModPow2 m l := by
  apply zmodPow2ToBits_injective
  rw [zmodPow2ToBits_bitsToZModPow2, zmodPow2ToBits_bitsToZModPow2, chunk_append_zero hl]
  simpa only [List.append_nil] using (chunk_append_zero (r := []) hl).symm

/-- Little-endian equivalence between `Fin m → Bool` and `ZMod (2 ^ m)`. -/
def bitsEquivZModPow2 (m : ℕ) : (Fin m → Bool) ≃ ZMod (2 ^ m) where
  toFun v := bitsToZModPow2 m (List.ofFn v)
  invFun x i := x.val.testBit i.val
  left_inv v := funext fun i => by
    simp [val_bitsToZModPow2, testBit_bitsToNatLE, i.isLt, List.getD_eq_getElem?_getD]
  right_inv x := by
    dsimp only
    have hof : List.ofFn (fun i : Fin m => x.val.testBit i.val) = zmodPow2ToBits m x := by
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      simp [zmodPow2ToBits]
    rw [hof, bitsToZModPow2_zmodPow2ToBits]

/-- Decoding a uniform `lam`-bit string with `m ≤ lam` yields a uniform `ZMod (2 ^ m)` element. -/
theorem uniformList_map_bitsToZModPow2 {lam m : ℕ} (h : m ≤ lam) :
    (uniformList lam).map (bitsToZModPow2 m) = PMF.uniformOfFintype (ZMod (2 ^ m)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [uniformList_add m r, PMF.map_bind]
  have hdrop : ∀ u : List Bool, u ∈ (uniformList m).support →
      ((uniformList r).map (u ++ ·)).map (bitsToZModPow2 m) = PMF.pure (bitsToZModPow2 m u) := by
    intro u hu
    have hlen : u.length = m := BitString.length_of_mem_support_uniformList hu
    rw [PMF.map_comp]
    have hconst : (bitsToZModPow2 m ∘ (u ++ ·)) = fun _ => bitsToZModPow2 m u :=
      funext fun v => bitsToZModPow2_append m hlen v
    rw [hconst]
    exact PMF.map_const _ _
  calc (uniformList m).bind (fun u => ((uniformList r).map (u ++ ·)).map (bitsToZModPow2 m))
      = (uniformList m).bind (fun u => PMF.pure (bitsToZModPow2 m u)) :=
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ hdrop
    _ = (uniformList m).map (bitsToZModPow2 m) := rfl
    _ = (PMF.uniformOfFintype (Fin m → Bool)).map (bitsEquivZModPow2 m) := by
        simp [uniformList, PMF.map_comp, Function.comp_def, bitsEquivZModPow2]
    _ = PMF.uniformOfFintype (ZMod (2 ^ m)) :=
        Cslib.Probability.PMF.uniformOfFintype_map_equiv (bitsEquivZModPow2 m)

/-- Encoding a uniform `ZMod (2 ^ m)` element produces a uniform `m`-bit word. -/
theorem uniformOfFintype_map_zmodPow2ToBits (m : ℕ) :
    (PMF.uniformOfFintype (ZMod (2 ^ m))).map (zmodPow2ToBits m) = uniformList m := by
  rw [← uniformList_map_bitsToZModPow2 (le_refl m), PMF.map_comp]
  refine (Cslib.Probability.PMF.map_congr_on_support _ _ id fun u hu => ?_).trans (PMF.map_id _)
  simp only [Function.comp_apply, id_eq, zmodPow2ToBits_bitsToZModPow2]
  simpa only [List.append_nil] using
    chunk_append_zero (r := []) (BitString.length_of_mem_support_uniformList hu)

/-- Wire encoding of a `ZMod (2 ^ m)` DCF correction word: `sCW ‖ vCW ‖ tLCW ‖ tRCW`. -/
def dcfCWWord (m : ℕ) (cw : DCFCorrectionWord (ZMod (2 ^ m))) : List Bool :=
  cw.1 ++ zmodPow2ToBits m cw.2.1 ++ [cw.2.2.1, cw.2.2.2]

theorem dcfCWWord_def (m : ℕ) (cw : DCFCorrectionWord (ZMod (2 ^ m))) :
    dcfCWWord m cw = cw.1 ++ zmodPow2ToBits m cw.2.1 ++ [cw.2.2.1, cw.2.2.2] := by
  rw [dcfCWWord]

/-- Wire encoding of all `d` level correction words in order. -/
def dcfCWsWord (m : ℕ) : (d : ℕ) → (Fin d → DCFCorrectionWord (ZMod (2 ^ m))) → List Bool
  | 0, _ => []
  | d + 1, c => dcfCWWord m (c 0) ++ dcfCWsWord m d (Fin.tail c)

theorem dcfCWsWord_zero (m : ℕ) (c : Fin 0 → DCFCorrectionWord (ZMod (2 ^ m))) :
    dcfCWsWord m 0 c = [] := by
  simp [dcfCWsWord]

theorem dcfCWsWord_succ (m d : ℕ) (c : Fin (d + 1) → DCFCorrectionWord (ZMod (2 ^ m))) :
    dcfCWsWord m (d + 1) c = dcfCWWord m (c 0) ++ dcfCWsWord m d (Fin.tail c) := by
  simp [dcfCWsWord]

/-- Flat wire encoding `seed ‖ ctrl ‖ cw₀ ‖ ⋯ ‖ cw_{d-1} ‖ cwOut` of a `ZMod (2 ^ m)` DCF key. -/
def encodeDCFKey {d : ℕ} (m : ℕ) (k : DCFKey d (ZMod (2 ^ m))) : List Bool :=
  k.seed ++ k.ctrl :: (dcfCWsWord m d k.cw ++ zmodPow2ToBits m k.cwOut)

theorem encodeDCFKey_def {d : ℕ} (m : ℕ) (k : DCFKey d (ZMod (2 ^ m))) :
    encodeDCFKey m k = k.seed ++ k.ctrl :: (dcfCWsWord m d k.cw ++ zmodPow2ToBits m k.cwOut) := by
  rw [encodeDCFKey]

/-- Decode a single `ZMod (2 ^ m)` correction word with `lam`-bit seed correction. -/
def decodeDCFCW (lam m : ℕ) (w : List Bool) : DCFCorrectionWord (ZMod (2 ^ m)) :=
  (chunk w 0 lam, bitsToZModPow2 m (chunk w lam m),
    w.getD (lam + m) false, w.getD (lam + m + 1) false)

theorem decodeDCFCW_def (lam m : ℕ) (w : List Bool) :
    decodeDCFCW lam m w =
      (chunk w 0 lam, bitsToZModPow2 m (chunk w lam m),
        w.getD (lam + m) false, w.getD (lam + m + 1) false) := by
  rw [decodeDCFCW]

/-- Decode `d` consecutive `ZMod (2 ^ m)` correction words. -/
def decodeDCFCWs (lam m : ℕ) :
    (d : ℕ) → List Bool → Fin d → DCFCorrectionWord (ZMod (2 ^ m))
  | 0, _ => Fin.elim0
  | d + 1, w => Fin.cons (decodeDCFCW lam m w) (decodeDCFCWs lam m d (w.drop (lam + m + 2)))

theorem length_decodeDCFCWs (lam m : ℕ) : ∀ (d : ℕ) (w : List Bool) (ℓ : Fin d),
    (decodeDCFCWs lam m d w ℓ).1.length = lam
  | 0, _, ℓ => ℓ.elim0
  | d + 1, w, ℓ => by
    refine Fin.cases ?_ (fun ℓ => ?_) ℓ
    · simp [decodeDCFCWs, decodeDCFCW]
    · simpa [decodeDCFCWs] using length_decodeDCFCWs lam m d _ ℓ

/-- Parse a `ZMod (2 ^ m)` DCF key with `lam`-bit seeds from its wire encoding. -/
def decodeDCFKey (d lam m : ℕ) (w : List Bool) : DCFKey d (ZMod (2 ^ m)) where
  seed := chunk w 0 lam
  ctrl := w.getD lam false
  cw := decodeDCFCWs lam m d (w.drop (lam + 1))
  cwOut := bitsToZModPow2 m (w.drop (lam + 1 + d * (lam + m + 2)))
  length_cw ℓ := by simp [length_decodeDCFCWs]

@[simp] theorem length_dcfCWWord (m : ℕ) (cw : DCFCorrectionWord (ZMod (2 ^ m))) :
    (dcfCWWord m cw).length = cw.1.length + m + 2 := by
  simp only [dcfCWWord, List.length_append, length_zmodPow2ToBits, List.length_cons,
    List.length_nil]

theorem length_dcfCWsWord {lam m : ℕ} :
    ∀ {d : ℕ} {c : Fin d → DCFCorrectionWord (ZMod (2 ^ m))},
      (∀ ℓ, (c ℓ).1.length = lam) → (dcfCWsWord m d c).length = d * (lam + m + 2)
  | 0, _, _ => by simp [dcfCWsWord]
  | d + 1, c, hc => by
    simp only [dcfCWsWord, List.length_append, length_dcfCWWord, hc 0,
      length_dcfCWsWord (c := Fin.tail c) (fun ℓ => hc ℓ.succ)]
    ring

/-- Exact bit length of an encoded `ZMod (2 ^ m)` DCF key. -/
theorem length_encodeDCFKey {d : ℕ} (m : ℕ) (k : DCFKey d (ZMod (2 ^ m))) :
    (encodeDCFKey m k).length = (d + 1) * k.seed.length + (d + 1) * m + 2 * d + 1 := by
  simp only [encodeDCFKey, List.length_append, List.length_cons, length_dcfCWsWord k.length_cw,
    length_zmodPow2ToBits]
  ring

theorem decodeDCFCW_dcfCWWord_append {lam m : ℕ} {cw : DCFCorrectionWord (ZMod (2 ^ m))}
    (hcw : cw.1.length = lam) (r : List Bool) :
    decodeDCFCW lam m (dcfCWWord m cw ++ r) = cw := by
  obtain ⟨s, v, tL, tR⟩ := cw
  simp only at hcw
  subst hcw
  simp only [decodeDCFCW, dcfCWWord, List.append_assoc, List.cons_append, List.nil_append,
    Prod.mk.injEq]
  have h1 : chunk (s ++ (zmodPow2ToBits m v ++ tL :: tR :: r)) 0 s.length = s :=
    chunk_append_zero rfl
  have h2 : chunk (s ++ (zmodPow2ToBits m v ++ tL :: tR :: r)) s.length m =
      zmodPow2ToBits m v := by
    have := chunk_append_offset s (zmodPow2ToBits m v ++ tL :: tR :: r) 0 m
    simp only [Nat.add_zero] at this
    rw [this, chunk_append_zero (length_zmodPow2ToBits m v)]
  have h3 : (s ++ (zmodPow2ToBits m v ++ tL :: tR :: r)).getD (s.length + m) false = tL := by
    rw [← List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp),
      show s.length + m - (s ++ zmodPow2ToBits m v).length = 0 by simp]
    rfl
  have h4 : (s ++ (zmodPow2ToBits m v ++ tL :: tR :: r)).getD (s.length + m + 1) false = tR := by
    rw [← List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp),
      show s.length + m + 1 - (s ++ zmodPow2ToBits m v).length = 1 by simp]
    rfl
  exact ⟨h1, by rw [h2, bitsToZModPow2_zmodPow2ToBits], h3, h4⟩

theorem decodeDCFCWs_dcfCWsWord_append {lam m : ℕ} :
    ∀ {d : ℕ} {c : Fin d → DCFCorrectionWord (ZMod (2 ^ m))},
      (∀ ℓ, (c ℓ).1.length = lam) → ∀ r,
        decodeDCFCWs lam m d (dcfCWsWord m d c ++ r) = c
  | 0, c, _, _ => funext fun ℓ => ℓ.elim0
  | d + 1, c, hc, r => by
    simp only [decodeDCFCWs, dcfCWsWord, List.append_assoc,
      decodeDCFCW_dcfCWWord_append (hc 0)]
    have hlen : (dcfCWWord m (c 0)).length = lam + m + 2 := by simp [hc 0]
    have hdrop : (dcfCWWord m (c 0) ++ (dcfCWsWord m d (Fin.tail c) ++ r)).drop (lam + m + 2) =
        dcfCWsWord m d (Fin.tail c) ++ r := by
      rw [← hlen, List.drop_left]
    rw [hdrop, decodeDCFCWs_dcfCWsWord_append (c := Fin.tail c) (fun ℓ => hc ℓ.succ)]
    exact Fin.cons_self_tail c

/-- Decoding inverts `encodeDCFKey` for keys with `lam`-bit seeds. -/
theorem decodeDCFKey_encodeDCFKey {d lam m : ℕ} {k : DCFKey d (ZMod (2 ^ m))}
    (hk : k.seed.length = lam) :
    decodeDCFKey d lam m (encodeDCFKey m k) = k := by
  obtain ⟨seed, ctrl, cw, cwOut, hcw⟩ := k
  simp only at hk
  subst hk
  simp only [decodeDCFKey, encodeDCFKey, DCFKey.mk.injEq]
  refine ⟨chunk_append_zero rfl, by simp, ?_, ?_⟩
  · rw [show seed ++ ctrl :: (dcfCWsWord m d cw ++ zmodPow2ToBits m cwOut) =
        (seed ++ [ctrl]) ++ (dcfCWsWord m d cw ++ zmodPow2ToBits m cwOut) by simp,
      List.drop_left' (by simp)]
    exact decodeDCFCWs_dcfCWsWord_append hcw _
  · rw [show seed ++ ctrl :: (dcfCWsWord m d cw ++ zmodPow2ToBits m cwOut) =
        (seed ++ ctrl :: dcfCWsWord m d cw) ++ zmodPow2ToBits m cwOut by simp,
      List.drop_left' (by simp [length_dcfCWsWord hcw]; omega)]
    exact bitsToZModPow2_zmodPow2ToBits m cwOut

theorem encodeDCFKey_injective (d m : ℕ) :
    Function.Injective (encodeDCFKey (d := d) m) := by
  intro k₁ k₂ h
  have hlen : k₁.seed.length = k₂.seed.length := by
    have := congrArg List.length h
    rw [length_encodeDCFKey, length_encodeDCFKey] at this
    have h' : (d + 1) * k₁.seed.length = (d + 1) * k₂.seed.length := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) h'
  rw [← decodeDCFKey_encodeDCFKey (lam := k₁.seed.length) rfl, h,
    decodeDCFKey_encodeDCFKey hlen.symm]

/-- Injective flat wire encoding of `ZMod (2 ^ m)` DCF keys. -/
@[expose] def encDCFKey (d m : ℕ) : DCFKey d (ZMod (2 ^ m)) ↪ List Bool :=
  ⟨encodeDCFKey m, encodeDCFKey_injective d m⟩

@[simp] theorem encDCFKey_apply {d m : ℕ} (k : DCFKey d (ZMod (2 ^ m))) :
    encDCFKey d m k = encodeDCFKey m k := rfl

/-- Generalized `ZMod (2 ^ m)` DCF generator using `bitsToZModPow2 m` for both converters. -/
noncomputable def dcfGenAuxZMod (G : List Bool → List Bool) (lam m d : ℕ) (α : Fin d → Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ProbComp (DCFKey d (ZMod (2 ^ m)) × DCFKey d (ZMod (2 ^ m))) :=
  dcfGenAux G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m d α β_lt β_eq

theorem dcfGenAuxZMod_def (G : List Bool → List Bool) (lam m d : ℕ) (α : Fin d → Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    dcfGenAuxZMod G lam m d α β_lt β_eq =
      dcfGenAux G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m d α β_lt β_eq := by
  rw [dcfGenAuxZMod]

/-- Strict `<` `ZMod (2 ^ m)` DCF generator. -/
noncomputable def dcfGenZMod (G : List Bool → List Bool) (lam m d : ℕ) (α : Fin d → Bool)
    (β : ZMod (2 ^ m)) :
    ProbComp (DCFKey d (ZMod (2 ^ m)) × DCFKey d (ZMod (2 ^ m))) :=
  dcfGen G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m d α β

theorem dcfGenZMod_eq_aux (G : List Bool → List Bool) (lam m d : ℕ) (α : Fin d → Bool)
    (β : ZMod (2 ^ m)) :
    dcfGenZMod G lam m d α β = dcfGenAuxZMod G lam m d α β 0 := by
  rw [dcfGenZMod, dcfGen, dcfGenAuxZMod]

/-- Non-strict `≤` `ZMod (2 ^ m)` DCF generator. -/
noncomputable def dcfLeGenZMod (G : List Bool → List Bool) (lam m d : ℕ) (α : Fin d → Bool)
    (β : ZMod (2 ^ m)) :
    ProbComp (DCFKey d (ZMod (2 ^ m)) × DCFKey d (ZMod (2 ^ m))) :=
  dcfLeGen G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m d α β

/-- **DCF key length (exact).** Every `ZMod (2 ^ m)` DCF key has exact wire length
`(d + 1) * lam + (d + 1) * m + 2 * d + 1` bits, i.e. `O(d * (lam + log₂ |G|))`. -/
theorem dcfKey_bitLength_eq {G : List Bool → List Bool} {lam m d : ℕ} {α : Fin d → Bool}
    {β : ZMod (2 ^ m)} {k₀ k₁ : DCFKey d (ZMod (2 ^ m))}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dcfGenZMod G lam m d α β)).support) (b : Bool) :
    (encDCFKey d m (if b then k₁ else k₀)).length =
      (d + 1) * lam + (d + 1) * m + 2 * d + 1 := by
  obtain ⟨h₀, h₁⟩ := seed_length_of_mem_support_dcfGenAux hk
  cases b <;> simp [length_encodeDCFKey, h₀, h₁]

theorem dcfKey_bitLength_le {G : List Bool → List Bool} {lam m d : ℕ} {α : Fin d → Bool}
    {β : ZMod (2 ^ m)} {k₀ k₁ : DCFKey d (ZMod (2 ^ m))}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dcfGenZMod G lam m d α β)).support) (b : Bool) :
    (encDCFKey d m (if b then k₁ else k₀)).length ≤
      (d + 1) * lam + (d + 1) * m + 2 * d + 1 :=
  (dcfKey_bitLength_eq hk b).le

/-! ### Layer 4a: Distributed interval function (`f_{[a,b],β}`) construction and correctness -/

/-- A two-party distributed interval function (DIF) key, holding one `≤` DCF key (`hi`) and one
`<` DCF key (`lo`) with matching seed lengths. -/
structure DIFKey (d : ℕ) (G : Type*) where
  /-- Upper-bound (`≤ b`) DCF key. -/
  hi : DCFKey d G
  /-- Lower-bound (`< a`) DCF key. -/
  lo : DCFKey d G
  /-- Both component DCF keys use the same seed length. -/
  seed_length_eq : hi.seed.length = lo.seed.length

/-- Generate two-party DIF keys for the closed interval `[a, b]` with payload `β`.
When `a > b`, both component keys share payload `0` (so the empty interval evaluates to `0`). -/
noncomputable def difGen {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m d : ℕ) (a b : Fin d → Bool) (β : G) :
    ProbComp (DIFKey d G × DIFKey d G) := do
  let β' : G := if bitLe a b then β else 0
  let vHi₀ ← ProbComp.uniform (Fin lam → Bool)
  let vHi₁ ← ProbComp.uniform (Fin lam → Bool)
  let vLo₀ ← ProbComp.uniform (Fin lam → Bool)
  let vLo₁ ← ProbComp.uniform (Fin lam → Bool)
  let rHi := dcfGenCWs prg conv convLeaf lam m β' β' d b
    (List.ofFn vHi₀, false) (List.ofFn vHi₁, true) 0
  let rLo := dcfGenCWs prg conv convLeaf lam m β' 0 d a
    (List.ofFn vLo₀, false) (List.ofFn vLo₁, true) 0
  pure (⟨⟨List.ofFn vHi₀, false, rHi.1, rHi.2, fun ℓ => by simp [rHi, length_dcfGenCWs]⟩,
      ⟨List.ofFn vLo₀, false, rLo.1, rLo.2, fun ℓ => by simp [rLo, length_dcfGenCWs]⟩, by simp⟩,
    ⟨⟨List.ofFn vHi₁, true, rHi.1, rHi.2, fun ℓ => by simp [rHi, length_dcfGenCWs]⟩,
      ⟨List.ofFn vLo₁, true, rLo.1, rLo.2, fun ℓ => by simp [rLo, length_dcfGenCWs]⟩, by simp⟩)

/-- Evaluate a DIF key `k` at input `x` as `Eval(k.hi, x) - Eval(k.lo, x)`. -/
def difEval {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) {d : ℕ} (k : DIFKey d G) (x : Fin d → Bool) : G :=
  dcfEval prg conv convLeaf lam m k.hi x - dcfEval prg conv convLeaf lam m k.lo x

/-- **Exact DIF correctness.** For any `[AddCommGroup G]` and *all* `a, b : Fin d → Bool`
(including `b = fun _ => true` without overflow, and `a > b`), every key pair sums to
`intervalFn a b β x`. -/
theorem difEval_add_eq_intervalFn {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m d : ℕ) (a b : Fin d → Bool) (β : G)
    {k₀ k₁ : DIFKey d G}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (difGen prg conv convLeaf lam m d a b β)).support)
    (x : Fin d → Bool) :
    difEval prg conv convLeaf lam m k₀ x + difEval prg conv convLeaf lam m k₁ x =
      intervalFn a b β x := by
  simp only [difGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hk
  obtain ⟨vHi₀, -, vHi₁, -, vLo₀, -, vLo₁, -, rfl, rfl⟩ := hk
  set β' : G := if bitLe a b then β else 0
  have hHi := dcfEvalPath_add_eq_genCompFn prg conv convLeaf lam m β' β' d b x
    (List.ofFn vHi₀, false) (List.ofFn vHi₁, true) 0 rfl
  have hLo := dcfEvalPath_add_eq_genCompFn prg conv convLeaf lam m β' 0 d a x
    (List.ofFn vLo₀, false) (List.ofFn vLo₁, true) 0 rfl
  simp only [zero_add, genCompFn_self_eq_compLeFn, genCompFn_zero_eq_compFn] at hHi hLo
  simp only [difEval, dcfEval]
  have hsub :
      (dcfEvalPath prg conv convLeaf lam m false d
          (dcfGenCWs prg conv convLeaf lam m β' β' d b
            (List.ofFn vHi₀, false) (List.ofFn vHi₁, true) 0).1
          (dcfGenCWs prg conv convLeaf lam m β' β' d b
            (List.ofFn vHi₀, false) (List.ofFn vHi₁, true) 0).2 x (List.ofFn vHi₀, false) -
        dcfEvalPath prg conv convLeaf lam m false d
          (dcfGenCWs prg conv convLeaf lam m β' 0 d a
            (List.ofFn vLo₀, false) (List.ofFn vLo₁, true) 0).1
          (dcfGenCWs prg conv convLeaf lam m β' 0 d a
            (List.ofFn vLo₀, false) (List.ofFn vLo₁, true) 0).2 x (List.ofFn vLo₀, false)) +
      (dcfEvalPath prg conv convLeaf lam m true d
          (dcfGenCWs prg conv convLeaf lam m β' β' d b
            (List.ofFn vHi₀, false) (List.ofFn vHi₁, true) 0).1
          (dcfGenCWs prg conv convLeaf lam m β' β' d b
            (List.ofFn vHi₀, false) (List.ofFn vHi₁, true) 0).2 x (List.ofFn vHi₁, true) -
        dcfEvalPath prg conv convLeaf lam m true d
          (dcfGenCWs prg conv convLeaf lam m β' 0 d a
            (List.ofFn vLo₀, false) (List.ofFn vLo₁, true) 0).1
          (dcfGenCWs prg conv convLeaf lam m β' 0 d a
            (List.ofFn vLo₀, false) (List.ofFn vLo₁, true) 0).2 x (List.ofFn vLo₁, true)) =
      compLeFn b β' x - compFn a β' x := by
    rw [← hHi, ← hLo]; abel
  rw [hsub]
  cases hab : bitLe a b
  · simp [β', hab, compLeFn, compFn, intervalFn_of_bitLe_false hab]
  · simp only [β', hab, ↓reduceIte]
    exact (intervalFn_eq_compLeFn_sub_compFn hab β x).symm

/-- Flat wire encoding `encDCFKey hi ‖ encDCFKey lo` of a `ZMod (2 ^ m)` DIF key. -/
def encodeDIFKey {d : ℕ} (m : ℕ) (k : DIFKey d (ZMod (2 ^ m))) : List Bool :=
  encodeDCFKey m k.hi ++ encodeDCFKey m k.lo

theorem length_encodeDIFKey {d : ℕ} (m : ℕ) (k : DIFKey d (ZMod (2 ^ m))) :
    (encodeDIFKey m k).length =
      2 * ((d + 1) * k.hi.seed.length + (d + 1) * m + 2 * d + 1) := by
  simp only [encodeDIFKey, List.length_append, length_encodeDCFKey, k.seed_length_eq]
  ring

theorem encodeDIFKey_injective (d m : ℕ) :
    Function.Injective (encodeDIFKey (d := d) m) := by
  intro k₁ k₂ h
  have hlen : k₁.hi.seed.length = k₂.hi.seed.length := by
    have := congrArg List.length h
    rw [length_encodeDIFKey, length_encodeDIFKey] at this
    have h' : (d + 1) * k₁.hi.seed.length = (d + 1) * k₂.hi.seed.length := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) h'
  have hEqLen : (encodeDCFKey m k₁.hi).length = (encodeDCFKey m k₂.hi).length := by
    simp [length_encodeDCFKey, hlen]
  obtain ⟨hHi, hLo⟩ := List.append_inj h hEqLen
  have hHi' := encodeDCFKey_injective d m hHi
  have hLo' := encodeDCFKey_injective d m hLo
  cases k₁; cases k₂; simp_all

/-- Injective flat wire encoding of `ZMod (2 ^ m)` DIF keys. -/
@[expose] def encDIFKey (d m : ℕ) : DIFKey d (ZMod (2 ^ m)) ↪ List Bool :=
  ⟨encodeDIFKey m, encodeDIFKey_injective d m⟩

@[simp] theorem encDIFKey_apply {d m : ℕ} (k : DIFKey d (ZMod (2 ^ m))) :
    encDIFKey d m k = encodeDIFKey m k := rfl

/-- `ZMod (2 ^ m)` DIF key generator using `bitsToZModPow2 m`. -/
noncomputable def difGenZMod (G : List Bool → List Bool) (lam m d : ℕ) (a b : Fin d → Bool)
    (β : ZMod (2 ^ m)) :
    ProbComp (DIFKey d (ZMod (2 ^ m)) × DIFKey d (ZMod (2 ^ m))) :=
  difGen G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m d a b β

/-- Public unfolding lemma for `difGenZMod` across Lean 4 module boundaries. -/
theorem difGenZMod_eq (G : List Bool → List Bool) (lam m d : ℕ) (a b : Fin d → Bool)
    (β : ZMod (2 ^ m)) :
    difGenZMod G lam m d a b β =
      difGen G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m d a b β := by rfl

/-- The encoded party-`party` DIF key is the concatenation of two independent encoded DCF keys. -/
theorem map_eval_difGenZMod (G : List Bool → List Bool) (lam m d : ℕ)
    (a b : Fin d → Bool) (β : ZMod (2 ^ m)) (party : Bool) :
    let β' : ZMod (2 ^ m) := if bitLe a b then β else 0
    (ProbComp.eval (difGenZMod G lam m d a b β)).map
        (fun p => encDIFKey d m (if party then p.2 else p.1)) =
      ((ProbComp.eval (dcfGenAuxZMod G lam m d b β' β')).map
          (fun p => encDCFKey d m (if party then p.2 else p.1))).bind fun wHi =>
        ((ProbComp.eval (dcfGenAuxZMod G lam m d a β' 0)).map
            (fun p => encDCFKey d m (if party then p.2 else p.1))).map fun wLo =>
          wHi ++ wLo := by
  intro β'
  simp only [difGenZMod, difGen, dcfGenAuxZMod, dcfGenAux, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
    PMF.bind_bind, PMF.pure_bind, encDIFKey_apply, encDCFKey_apply, encodeDIFKey]
  cases party <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- **DIF key length (exact).** Every `ZMod (2 ^ m)` DIF key encodes in
`2 * ((d + 1) * lam + (d + 1) * m + 2 * d + 1)` bits. -/
theorem difKey_bitLength_eq {G : List Bool → List Bool} {lam m d : ℕ} {a b : Fin d → Bool}
    {β : ZMod (2 ^ m)} {k₀ k₁ : DIFKey d (ZMod (2 ^ m))}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (difGenZMod G lam m d a b β)).support) (party : Bool) :
    (encDIFKey d m (if party then k₁ else k₀)).length =
      2 * ((d + 1) * lam + (d + 1) * m + 2 * d + 1) := by
  simp only [difGenZMod, difGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
    PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hk
  obtain ⟨vHi₀, -, vHi₁, -, vLo₀, -, vLo₁, -, rfl, rfl⟩ := hk
  cases party <;> simp [length_encodeDIFKey]

/-! ### Non-vacuity witnesses (non-characteristic-2 groups) -/

/-- Toy DCF expansion `s ↦ s ‖ s[0..m) ‖ 0 ‖ s ‖ s[0..m) ‖ 0` (not pseudorandom). -/
def toyDCFExp (m : ℕ) (s : List Bool) : List Bool :=
  s ++ chunk s 0 m ++ [false] ++ s ++ chunk s 0 m ++ [false]

/-- Non-vacuity witness over `G = ZMod 7` (characteristic `7 ≠ 2`), `d = 3`, `lam = 4`:
`β = 2` has `-β = 5 ≠ 2`, and generated keys satisfy exact correctness at `x < α`, `x = α`,
and `x > α`. -/
example :
    let conv : List Bool → ZMod 7 := fun w => (bitsToNatLE 3 w : ZMod 7)
    let α : Fin 3 → Bool := ![true, false, false]
    let xLt : Fin 3 → Bool := ![false, true, true]
    let xGt : Fin 3 → Bool := ![true, false, true]
    let β : ZMod 7 := 2
    (-β ≠ β) ∧
      ∃ k : DCFKey 3 (ZMod 7) × DCFKey 3 (ZMod 7),
        k ∈ (ProbComp.eval (dcfGen (toyDCFExp 3) conv conv 4 3 3 α β)).support ∧
        dcfEval (toyDCFExp 3) conv conv 4 3 k.1 xLt +
          dcfEval (toyDCFExp 3) conv conv 4 3 k.2 xLt = β ∧
        dcfEval (toyDCFExp 3) conv conv 4 3 k.1 α +
          dcfEval (toyDCFExp 3) conv conv 4 3 k.2 α = 0 ∧
        dcfEval (toyDCFExp 3) conv conv 4 3 k.1 xGt +
          dcfEval (toyDCFExp 3) conv conv 4 3 k.2 xGt = 0 := by
  intro conv α xLt xGt β
  refine ⟨by decide, ?_⟩
  obtain ⟨k, hk⟩ := (ProbComp.eval (dcfGen (toyDCFExp 3) conv conv 4 3 3 α β)).support_nonempty
  have hc := dcfEval_add_eq_compFn (toyDCFExp 3) conv conv 4 3 3 α β hk
  exact ⟨k, hk, by rw [hc]; decide, by rw [hc]; decide, by rw [hc]; decide⟩

/-- Non-vacuity witness over `G = ZMod (2 ^ 3)` (`ZMod 8`, non-char-2), `d = 3`, `lam = 4`:
exact DCF correctness at `x < α`, `x = α`, `x > α` and exact key length `35` bits. -/
example :
    let α : Fin 3 → Bool := ![true, false, true]
    let xLt : Fin 3 → Bool := ![false, true, false]
    let xGt : Fin 3 → Bool := ![true, true, false]
    let β : ZMod (2 ^ 3) := 3
    (-β ≠ β) ∧
      ∃ k : DCFKey 3 (ZMod (2 ^ 3)) × DCFKey 3 (ZMod (2 ^ 3)),
        k ∈ (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 α β)).support ∧
        (encDCFKey 3 3 k.1).length = 35 ∧
        dcfEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.1 xLt +
          dcfEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.2 xLt = β ∧
        dcfEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.1 α +
          dcfEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.2 α = 0 ∧
        dcfEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.1 xGt +
          dcfEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.2 xGt = 0 := by
  intro α xLt xGt β
  refine ⟨by decide, ?_⟩
  obtain ⟨k, hk⟩ := (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 α β)).support_nonempty
  have hc := dcfEval_add_eq_compFn (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3)
    4 3 3 α β hk
  have hlen := dcfKey_bitLength_eq hk false
  exact ⟨k, hk, by simpa using hlen, by rw [hc]; decide, by rw [hc]; decide, by rw [hc]; decide⟩

/-- Non-vacuity witness for DIF over `ZMod 7` including the top boundary `b = fun _ => true`. -/
example :
    let conv : List Bool → ZMod 7 := fun w => (bitsToNatLE 3 w : ZMod 7)
    let a : Fin 3 → Bool := ![true, false, true]
    let bTop : Fin 3 → Bool := fun _ => true
    let xOut : Fin 3 → Bool := ![true, false, false]
    let β : ZMod 7 := 4
    ∃ k : DIFKey 3 (ZMod 7) × DIFKey 3 (ZMod 7),
      k ∈ (ProbComp.eval (difGen (toyDCFExp 3) conv conv 4 3 3 a bTop β)).support ∧
      difEval (toyDCFExp 3) conv conv 4 3 k.1 a +
        difEval (toyDCFExp 3) conv conv 4 3 k.2 a = β ∧
      difEval (toyDCFExp 3) conv conv 4 3 k.1 bTop +
        difEval (toyDCFExp 3) conv conv 4 3 k.2 bTop = β ∧
      difEval (toyDCFExp 3) conv conv 4 3 k.1 xOut +
        difEval (toyDCFExp 3) conv conv 4 3 k.2 xOut = 0 := by
  intro conv a bTop xOut β
  obtain ⟨k, hk⟩ := (ProbComp.eval (difGen (toyDCFExp 3) conv conv 4 3 3 a bTop β)).support_nonempty
  have hi := difEval_add_eq_intervalFn (toyDCFExp 3) conv conv 4 3 3 a bTop β hk
  exact ⟨k, hk, by rw [hi]; decide, by rw [hi]; decide, by rw [hi]; decide⟩

/-- Non-vacuity witness for DIF over `ZMod (2 ^ 3)` including `b = fun _ => true` (exact key length
`70` bits) and empty interval `a > b`. -/
example :
    let a : Fin 3 → Bool := ![true, true, false]
    let bTop : Fin 3 → Bool := fun _ => true
    let bLow : Fin 3 → Bool := ![false, true, true]
    (∃ k : DIFKey 3 (ZMod (2 ^ 3)) × DIFKey 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support ∧
      (encDIFKey 3 3 k.1).length = 70 ∧
      difEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.1 bTop +
        difEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.2 bTop = 5) ∧
    (∃ k : DIFKey 3 (ZMod (2 ^ 3)) × DIFKey 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support ∧
      ∀ x, difEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.1 x +
        difEval (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3) 4 3 k.2 x = 0) := by
  intro a bTop bLow
  constructor
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3)
      4 3 3 a bTop 5 hk
    have hlen := difKey_bitLength_eq hk false
    exact ⟨k, hk, by simpa using hlen, by rw [hi]; decide⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) (bitsToZModPow2 3) (bitsToZModPow2 3)
      4 3 3 a bLow 5 hk
    exact ⟨k, hk, fun x => by rw [hi, intervalFn_of_bitLe_false (by decide)]⟩

end PaperLib.InformationTheory.Cryptography.FunctionSecretSharing
