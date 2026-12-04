module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuPartitions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fast $S_9$ Partition Action and Stack Multiplicity Classification

This module builds the bit-packed 18-bit canonical partition table, the kernel-native $S_9$ action
`Matrix.actPartFast` with its general soundness theorem `Matrix.actPart_perm9OfCode_val`, the
fast orthogonality test `Matrix.partOrthoFast`, explicit transitivity witnesses `Matrix.permOfIdx`,
and the complete 512-mask classification of `Matrix.stackMult`.

## Main declarations

* `Matrix.packWords`, `Matrix.nib`, `Matrix.getColor`, `Matrix.get8`, `Matrix.get9`, `Matrix.get6`
* `Matrix.partTable`, `Matrix.idxOfCode18`, `Matrix.validPerm9Code`, `Matrix.perm9OfCode`,
  `Matrix.actPartFast`, `Matrix.actPart_perm9OfCode_val`
* `Matrix.partOrthoFast`, `Matrix.partOrthoFast_eq`
* `Matrix.permOfIdx`, `Matrix.actPart_permOfIdx_zero`, `Matrix.mix0Pair`,
  `Matrix.stackMult_zero_eq`, `Matrix.sum_stackMult_eq`, `Matrix.stackMult_unique_third`
-/

@[expose] public section

namespace Matrix

section BitPacking

/-- Pairwise combine adjacent `bits`-wide words in a list for logarithmic-depth bit packing. -/
def packWordsPairs (bits : ℕ) : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a + (b <<< bits)) :: packWordsPairs bits rest

/-- Fuel-bounded balanced pairwise merger backing `Matrix.packWords`. -/
def packWordsLoop (fuel bits : ℕ) (xs : List ℕ) : ℕ :=
  match fuel, xs with
  | _, [] => 0
  | _, [a] => a
  | 0, _ => 0
  | fuel + 1, a :: b :: rest =>
      packWordsLoop fuel (2 * bits) ((a + (b <<< bits)) :: packWordsPairs bits rest)

/-- Pack a list of `bits`-wide unsigned integers (little-endian) into a single natural number. -/
def packWords (bits : ℕ) (xs : List ℕ) : ℕ :=
  packWordsLoop 16 bits xs

/-- Extract the 4-bit nibble at index `x` from `code`. -/
def nib (code x : ℕ) : ℕ :=
  (code >>> (4 * x)) % 16

/-- Extract the 2-bit color at index `x` from an 18-bit partition code `pcode`. -/
def getColor (pcode x : ℕ) : ℕ :=
  (pcode >>> (2 * x)) % 4

/-- Extract the `idx`-th 8-bit byte from `w`. -/
def get8 (w idx : ℕ) : ℕ :=
  (w >>> (8 * idx)) % 256

/-- Extract the `idx`-th 9-bit value from `w`. -/
def get9 (w idx : ℕ) : ℕ :=
  (w >>> (9 * idx)) % 512

/-- Extract the `idx`-th 6-bit value from `w`. -/
def get6 (w idx : ℕ) : ℕ :=
  (w >>> (6 * idx)) % 64

/-- Unfolding lemma for `Matrix.get8`. -/
@[simp]
lemma get8_def (w idx : ℕ) : get8 w idx = (w >>> (8 * idx)) % 256 :=
  rfl

/-- Unfolding lemma for `Matrix.get9`. -/
@[simp]
lemma get9_def (w idx : ℕ) : get9 w idx = (w >>> (9 * idx)) % 512 :=
  rfl

private lemma testBit_one_shiftLeft (k y : ℕ) :
    (1 <<< k).testBit y = decide (k = y) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

/-- Nine-bit union mask of `f : Fin 9 → Fin 9`. -/
def mask9 (f : Fin 9 → Fin 9) : ℕ :=
  (1 <<< (f 0).val) ||| ((1 <<< (f 1).val) ||| ((1 <<< (f 2).val) |||
    ((1 <<< (f 3).val) ||| ((1 <<< (f 4).val) ||| ((1 <<< (f 5).val) |||
      ((1 <<< (f 6).val) ||| ((1 <<< (f 7).val) ||| (1 <<< (f 8).val))))))))

/-- `Matrix.mask9 f = 511` if and only if `f : Fin 9 → Fin 9` is bijective. -/
lemma mask9_eq_511_iff_bijective (f : Fin 9 → Fin 9) :
    mask9 f = 511 ↔ Function.Bijective f := by
  constructor
  · intro h
    refine Finite.surjective_iff_bijective.mp fun y ↦ ?_
    have hbit : (mask9 f).testBit y.val = true := by
      rw [h]
      fin_cases y <;> rfl
    simp only [mask9, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
      decide_eq_true_eq] at hbit
    rcases hbit with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact ⟨0, Fin.ext h0⟩
    · exact ⟨1, Fin.ext h1⟩
    · exact ⟨2, Fin.ext h2⟩
    · exact ⟨3, Fin.ext h3⟩
    · exact ⟨4, Fin.ext h4⟩
    · exact ⟨5, Fin.ext h5⟩
    · exact ⟨6, Fin.ext h6⟩
    · exact ⟨7, Fin.ext h7⟩
    · exact ⟨8, Fin.ext h8⟩
  · intro hbij
    apply Nat.eq_of_testBit_eq
    intro y
    by_cases hy : y < 9
    · obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
      have hfx : (f x).val = y := congrArg Fin.val hx
      have h511 : (511 : ℕ).testBit y = true := by
        have hfin : (⟨y, hy⟩ : Fin 9).val = y := rfl
        rw [← hfin]
        generalize (⟨y, hy⟩ : Fin 9) = yf
        fin_cases yf <;> rfl
      rw [h511]
      simp only [mask9, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
        decide_eq_true_eq]
      fin_cases x
      · exact Or.inl hfx
      · exact Or.inr (Or.inl hfx)
      · exact Or.inr (Or.inr (Or.inl hfx))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hfx)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfx))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfx)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfx))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfx)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfx)))))))
    · have h511 : (511 : ℕ).testBit y = false := by
        apply Nat.testBit_lt_two_pow
        have h29 : (512 : ℕ) = 2 ^ 9 := by decide
        have hle : 2 ^ 9 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hy)
        omega
      rw [h511]
      have hne : ∀ x : Fin 9, (f x).val ≠ y := fun x h ↦ hy (h ▸ (f x).isLt)
      simp only [mask9, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      exact ⟨hne 0, hne 1, hne 2, hne 3, hne 4, hne 5, hne 6, hne 7, hne 8⟩

end BitPacking

section FastAction

/-- Packed 18-bit codes for all 280 canonical 3-partitions of `Fin 9`. -/
def partTable : ℕ := packWords 252 [
  0x6a4426910a6442a5105a9019a4096901a6409990296406a5026940a6502a540,
  0x96241a4909924294906a1426850a6142a4505a8419a1096841a610998429610,
  0xa1942895058a41929094a41a190986429190689426250a4942a1505a2419890,
  0x8664225904a9421a5089942295052a41869091a418990926428590629424a50,
  0x16a40669025a40699026640a5901a9409a5029940a95046a41269085a412990,
  0x6a1126844a6112a4445a8119a0496811a6049981296046a4126904a6412a504,
  0x94a11a184986129184689126244a4912a1445a211988496211a484992129484,
  0x89912294452a11868491a118984926128584629124a44a1912894458a119284,
  0x26610a5841a9109a4429910a94446a11268485a1129848661225844a9121a44,
  0x5a091982496091a4249909294246a0526814a6052a41416a10668425a106984,
  0x628524a14a1852891458891922494891a124984929124688526214a4852a114,
  0x8589129248649225244a8521a14898522914528918624918918924924928524,
  0xa4252a05416890662425890692426490a5241a8509a1429850a914468912624,
  0x921928464622524894a125288545829190a494291a064981929064682526094,
  0x4629124a48529128648619224644a25218948925228545229184a4912918864,
  0x60a524294a065282541629064a425290686426190a4641a250989429250a854,
  0x84691226484992216448a52129488652225450a9181a4906918264909928164,
  0x826520a5414a9061a424690626424990a16418a50929428650a25444a9121a4,
  0x21990896412a508694226508a5441a9109a4816910a6481992096442a520694,
  0x05a9019a4096901a6409990296406a5026940a6502a5411a9049a4216904a64]

/-- 18-bit code of canonical 3-partition `p`. -/
def partCode (p : ℕ) : ℕ :=
  (partTable >>> (18 * p)) % 262144

/-- Encode `f : Fin 9 → Fin 3` as an 18-bit natural number (2 bits per coordinate). -/
def encode18 (f : Fin 9 → Fin 3) : ℕ :=
  (f 0).val + 4 * ((f 1).val + 4 * ((f 2).val + 4 * ((f 3).val + 4 *
    ((f 4).val + 4 * ((f 5).val + 4 * ((f 6).val + 4 * ((f 7).val + 4 * (f 8).val)))))))

private lemma getColor_val (n k : ℕ) : getColor n k = (n / 2 ^ (2 * k)) % 4 := by
  dsimp only [getColor]; rw [Nat.shiftRight_eq_div_pow]

/-- Extracting coordinate `x` from `Matrix.encode18 f` recovers `(f x).val`. -/
lemma encode18_getColor (f : Fin 9 → Fin 3) (x : Fin 9) :
    getColor (encode18 f) x.val = (f x).val := by
  have h0 := (f 0).isLt; have h1 := (f 1).isLt; have h2 := (f 2).isLt
  have h3 := (f 3).isLt; have h4 := (f 4).isLt; have h5 := (f 5).isLt
  have h6 := (f 6).isLt; have h7 := (f 7).isLt; have h8 := (f 8).isLt
  rw [getColor_val]; dsimp only [encode18]
  match x with
  | ⟨0, _⟩ => dsimp only; change _ = (f 0).val; omega
  | ⟨1, _⟩ => dsimp only; change _ = (f 1).val; omega
  | ⟨2, _⟩ => dsimp only; change _ = (f 2).val; omega
  | ⟨3, _⟩ => dsimp only; change _ = (f 3).val; omega
  | ⟨4, _⟩ => dsimp only; change _ = (f 4).val; omega
  | ⟨5, _⟩ => dsimp only; change _ = (f 5).val; omega
  | ⟨6, _⟩ => dsimp only; change _ = (f 6).val; omega
  | ⟨7, _⟩ => dsimp only; change _ = (f 7).val; omega
  | ⟨8, _⟩ => dsimp only; change _ = (f 8).val; omega

private lemma encode18_lt (f : Fin 9 → Fin 3) : encode18 f < 262144 := by
  have h0 := (f 0).isLt; have h1 := (f 1).isLt; have h2 := (f 2).isLt
  have h3 := (f 3).isLt; have h4 := (f 4).isLt; have h5 := (f 5).isLt
  have h6 := (f 6).isLt; have h7 := (f 7).isLt; have h8 := (f 8).isLt
  dsimp only [encode18]; omega

private lemma getColor_mod_262144 (n : ℕ) (x : Fin 9) :
    getColor (n % 262144) x.val = getColor n x.val := by
  rw [getColor_val, getColor_val]
  match x with
  | ⟨0, _⟩ => dsimp only; omega
  | ⟨1, _⟩ => dsimp only; omega
  | ⟨2, _⟩ => dsimp only; omega
  | ⟨3, _⟩ => dsimp only; omega
  | ⟨4, _⟩ => dsimp only; omega
  | ⟨5, _⟩ => dsimp only; omega
  | ⟨6, _⟩ => dsimp only; omega
  | ⟨7, _⟩ => dsimp only; omega
  | ⟨8, _⟩ => dsimp only; omega

private lemma eq_of_div4_mod4 {a b : ℕ} (hm : a % 4 = b % 4) (hd : a / 4 = b / 4) : a = b := by
  omega

private lemma eq_of_getColor_eq {a b : ℕ} (ha : a < 262144) (hb : b < 262144)
    (h : ∀ x : Fin 9, getColor a x.val = getColor b x.val) : a = b := by
  have hk : ∀ k : ℕ, k < 9 → (a / 4 ^ k) % 4 = (b / 4 ^ k) % 4 := fun k hk ↦ by
    have h1 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; rfl
    rw [h1]; simpa [getColor_val] using h ⟨k, hk⟩
  have hstep : ∀ k : ℕ, k < 9 → a / 4 ^ (k + 1) = b / 4 ^ (k + 1) → a / 4 ^ k = b / 4 ^ k :=
    fun k hlt hnext ↦ eq_of_div4_mod4 (hk k hlt) (by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]; exact hnext)
  have h9 : a / 4 ^ 9 = b / 4 ^ 9 := by omega
  have h8 := hstep 8 (by decide) h9
  have h7 := hstep 7 (by decide) h8
  have h6 := hstep 6 (by decide) h7
  have h5 := hstep 5 (by decide) h6
  have h4 := hstep 4 (by decide) h5
  have h3 := hstep 3 (by decide) h4
  have h2 := hstep 2 (by decide) h3
  have h1 := hstep 1 (by decide) h2
  have h0 := hstep 0 (by decide) h1
  simpa using h0

private def checkPartEntry (n : ℕ) : Bool :=
  if h : n < 280 then
    let p : Fin 280 := ⟨n, h⟩
    let pc := partTable >>> (18 * n)
    Nat.beq (getColor pc 0) (partOfIdx p 0).val &&
    Nat.beq (getColor pc 1) (partOfIdx p 1).val &&
    Nat.beq (getColor pc 2) (partOfIdx p 2).val &&
    Nat.beq (getColor pc 3) (partOfIdx p 3).val &&
    Nat.beq (getColor pc 4) (partOfIdx p 4).val &&
    Nat.beq (getColor pc 5) (partOfIdx p 5).val &&
    Nat.beq (getColor pc 6) (partOfIdx p 6).val &&
    Nat.beq (getColor pc 7) (partOfIdx p 7).val &&
    Nat.beq (getColor pc 8) (partOfIdx p 8).val
  else true

/-- `Matrix.partTable` matches `Matrix.partOfIdx` on all 280 partitions and 9 coordinates. -/
theorem partTable_getColor (p : Fin 280) (x : Fin 9) :
    getColor (partTable >>> (18 * p.val)) x.val = (partOfIdx p x).val := by
  have hcheck : checkPow2 checkPartEntry 9 0 = true := by decide
  have hp := forall_of_checkPow2 hcheck p.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le p.isLt (by decide))
  simp only [checkPartEntry, p.isLt, dite_true, Bool.and_eq_true, Nat.beq_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  fin_cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

/-- `Matrix.partCode p.val` equals `Matrix.encode18 (Matrix.partOfIdx p)`. -/
lemma partCode_eq_encode18 (p : Fin 280) :
    partCode p.val = encode18 (partOfIdx p) :=
  eq_of_getColor_eq (Nat.mod_lt _ (by decide)) (encode18_lt _) fun x ↦ by
    rw [partCode, getColor_mod_262144, partTable_getColor, encode18_getColor]

/-- Fast kernel-native canonical index loop over coordinates `1..8` of an 18-bit 3-coloring. -/
def idxLoop (f c0 x a1 b1 r0 c1 rem c d : ℕ) : ℕ :=
  match x with
  | 0 =>
    let i := a1 - 1
    let j := b1 - 1
    let p := i * (15 - i) / 2 + (j - i - 1)
    let q := c * (9 - c) / 2 + (d - c - 1)
    p * 10 + q
  | k + 1 =>
    let pos := 9 - x
    let v := (f >>> (2 * pos)) % 4
    match Nat.beq v c0 with
    | true =>
      match Nat.beq a1 0 with
      | true => idxLoop f c0 k pos b1 r0 c1 rem c d
      | false => idxLoop f c0 k a1 pos r0 c1 rem c d
    | false =>
      match Nat.beq r0 0 with
      | true => idxLoop f c0 k a1 b1 pos v 0 c d
      | false =>
        match Nat.beq v c1 with
        | true =>
          match Nat.beq c 9 with
          | true => idxLoop f c0 k a1 b1 r0 c1 (rem + 1) rem d
          | false => idxLoop f c0 k a1 b1 r0 c1 (rem + 1) c rem
        | false => idxLoop f c0 k a1 b1 r0 c1 (rem + 1) c d

/-- Fast canonical partition index (in `0..279`) of an 18-bit balanced 3-coloring `f`. -/
def idxOfCode18 (f : ℕ) : ℕ :=
  idxLoop f (f % 4) 8 0 0 0 0 0 9 9

private lemma nat_beq_fin_perm (σ : Equiv.Perm (Fin 3)) (a b : Fin 3) :
    Nat.beq (σ a).val (σ b).val = Nat.beq a.val b.val := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : Nat.beq (σ a).val (σ b).val = false := by
      simp only [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
      exact fun hv ↦ h (σ.injective (Fin.ext hv))
    have h2 : Nat.beq a.val b.val = false := by
      simp only [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
      exact fun hv ↦ h (Fin.ext hv)
    rw [h1, h2]

private lemma idxLoop_comp_perm (σ : Equiv.Perm (Fin 3)) (f : Fin 9 → Fin 3)
    (x a1 b1 r0 : ℕ) (c0 c1 : Fin 3) (rem c d : ℕ) (hx : x ≤ 8) :
    idxLoop (encode18 (σ ∘ f)) (σ c0).val x a1 b1 r0 (σ c1).val rem c d =
      idxLoop (encode18 f) c0.val x a1 b1 r0 c1.val rem c d := by
  induction x generalizing a1 b1 r0 c1 rem c d with
  | zero => simp only [idxLoop]
  | succ k ih =>
    have hpos : 9 - (k + 1) < 9 := by omega
    let xp : Fin 9 := ⟨9 - (k + 1), hpos⟩
    have hv1 : (encode18 (σ ∘ f) >>> (2 * (9 - (k + 1)))) % 4 = (σ (f xp)).val :=
      encode18_getColor (σ ∘ f) xp
    have hv2 : (encode18 f >>> (2 * (9 - (k + 1)))) % 4 = (f xp).val :=
      encode18_getColor f xp
    simp only [idxLoop, hv1, hv2, nat_beq_fin_perm]
    cases Nat.beq (f xp).val c0.val with
    | true =>
      cases Nat.beq a1 0 <;> exact ih _ _ _ c1 _ _ _ (by omega)
    | false =>
      cases Nat.beq r0 0 with
      | true => exact ih _ _ _ (f xp) _ _ _ (by omega)
      | false =>
        cases Nat.beq (f xp).val c1.val with
        | true => cases Nat.beq c 9 <;> exact ih _ _ _ c1 _ _ _ (by omega)
        | false => exact ih _ _ _ c1 _ _ _ (by omega)

/-- `Matrix.idxOfCode18` is invariant under post-composing with any color permutation `σ`. -/
lemma idxOfCode18_comp_perm (σ : Equiv.Perm (Fin 3)) (f : Fin 9 → Fin 3) :
    idxOfCode18 (encode18 (σ ∘ f)) = idxOfCode18 (encode18 f) := by
  have hc0a : encode18 (σ ∘ f) % 4 = (σ (f 0)).val := encode18_getColor (σ ∘ f) 0
  have hc0b : encode18 f % 4 = (f 0).val := encode18_getColor f 0
  unfold idxOfCode18
  rw [hc0a, hc0b]
  have hstep : ∀ x a1 b1 rem c d, x ≤ 8 →
      idxLoop (encode18 (σ ∘ f)) (σ (f 0)).val x a1 b1 0 0 rem c d =
        idxLoop (encode18 f) (f 0).val x a1 b1 0 0 rem c d := by
    intro x
    induction x with
    | zero => intro _ _ _ _ _ _; simp only [idxLoop]
    | succ k ih =>
      intro a1 b1 rem c d hx
      have hpos : 9 - (k + 1) < 9 := by omega
      let xp : Fin 9 := ⟨9 - (k + 1), hpos⟩
      have hv1 : (encode18 (σ ∘ f) >>> (2 * (9 - (k + 1)))) % 4 = (σ (f xp)).val :=
        encode18_getColor (σ ∘ f) xp
      have hv2 : (encode18 f >>> (2 * (9 - (k + 1)))) % 4 = (f xp).val :=
        encode18_getColor f xp
      simp only [idxLoop, hv1, hv2, nat_beq_fin_perm]
      cases Nat.beq (f xp).val (f 0).val with
      | true => cases Nat.beq a1 0 <;> exact ih _ _ _ _ _ (by omega)
      | false =>
        exact idxLoop_comp_perm σ f k a1 b1 (9 - (k + 1)) (f 0) (f xp) 0 c d (by omega)
  exact hstep 8 0 0 0 9 9 (by omega)

/-- `Matrix.idxOfCode18` recovers `q.val` on every canonical partition code `Matrix.partCode q`. -/
theorem idxOfCode18_partCode (q : Fin 280) : idxOfCode18 (partCode q.val) = q.val := by
  have hcheck : checkPow2
      (fun n ↦ if Nat.ble 280 n then true else Nat.beq (idxOfCode18 (partCode n)) n) 9 0 =
      true := by
    decide
  have hq := forall_of_checkPow2 hcheck q.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le q.isLt (by decide))
  have hble : Nat.ble 280 q.val = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simpa [hble, Nat.beq_eq] using hq

/-- For every balanced 3-coloring `f`, `Matrix.idxOfCode18 (Matrix.encode18 f)` equals the
canonical index `(Matrix.idxOfPart (Matrix.canonize3 f)).val`. -/
theorem idxOfCode18_encode18_eq {f : Fin 9 → Fin 3} (hf : IsBalanced3 f) :
    idxOfCode18 (encode18 f) = (idxOfPart (canonize3 f)).val := by
  let q := idxOfPart (canonize3 f)
  have hfq : f = canonColorPerm hf ∘ partOfIdx q := by
    funext x
    have h1 := congrFun (canonize3_eq_symm_comp hf) x
    have h2 : partOfIdx q = canonize3 f := partOfIdx_idxOfPart (isCanonPart3_canonize3 hf)
    simp only [Function.comp_apply, h2, h1, Equiv.apply_symm_apply]
  calc idxOfCode18 (encode18 f)
      = idxOfCode18 (encode18 (canonColorPerm hf ∘ partOfIdx q)) := by rw [← hfq]
    _ = idxOfCode18 (encode18 (partOfIdx q)) := idxOfCode18_comp_perm _ _
    _ = idxOfCode18 (partCode q.val) := by rw [partCode_eq_encode18]
    _ = q.val := idxOfCode18_partCode q

/-- Check whether a 36-bit hex code represents a valid permutation of `Fin 9`. -/
def validPerm9Code (code : ℕ) : Bool :=
  let v0 := nib code 0; let v1 := nib code 1; let v2 := nib code 2
  let v3 := nib code 3; let v4 := nib code 4; let v5 := nib code 5
  let v6 := nib code 6; let v7 := nib code 7; let v8 := nib code 8
  Nat.blt v0 9 && Nat.blt v1 9 && Nat.blt v2 9 &&
  Nat.blt v3 9 && Nat.blt v4 9 && Nat.blt v5 9 &&
  Nat.blt v6 9 && Nat.blt v7 9 && Nat.blt v8 9 &&
  Nat.beq
    ((1 <<< v0) ||| ((1 <<< v1) ||| ((1 <<< v2) ||| ((1 <<< v3) ||| ((1 <<< v4) |||
      ((1 <<< v5) ||| ((1 <<< v6) ||| ((1 <<< v7) ||| (1 <<< v8))))))))) 511

/-- Every nibble of a valid 36-bit permutation code is strictly less than `9`. -/
lemma validPerm9Code_lt {code : ℕ} (h : validPerm9Code code = true) (x : Fin 9) :
    nib code x.val < 9 := by
  simp only [validPerm9Code, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, _⟩
  fin_cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

/-- The nibble map of a valid 36-bit permutation code is bijective on `Fin 9`. -/
lemma validPerm9Code_bijective {code : ℕ} (h : validPerm9Code code = true) :
    Function.Bijective (fun x : Fin 9 ↦ (⟨nib code x.val, validPerm9Code_lt h x⟩ : Fin 9)) := by
  rw [← mask9_eq_511_iff_bijective]
  simp only [validPerm9Code, Bool.and_eq_true, Nat.beq_eq] at h
  exact h.2

/-- Permutation `g : Equiv.Perm (Fin 9)` whose inverse `g.symm` is encoded by the 36-bit `code`. -/
noncomputable def perm9OfCode (code : ℕ) : Equiv.Perm (Fin 9) :=
  if h : validPerm9Code code = true then
    (Equiv.ofBijective (fun x : Fin 9 ↦ ⟨nib code x.val, validPerm9Code_lt h x⟩)
      (validPerm9Code_bijective h)).symm
  else 1

/-- For any valid 36-bit `code`, `(Matrix.perm9OfCode code).symm x` equals `Matrix.nib code x`. -/
lemma perm9OfCode_symm_val {code : ℕ} (h : validPerm9Code code = true) (x : Fin 9) :
    ((perm9OfCode code).symm x).val = nib code x.val := by
  simp only [perm9OfCode, h, dite_true, Equiv.symm_symm, Equiv.ofBijective_apply]

/-- Fast kernel-native $S_9$ action on canonical partition indices `0..279` using a 36-bit inverse
permutation code `ginvCode`. -/
def actPartFast (ginvCode p : ℕ) : ℕ :=
  let pc := partTable >>> (18 * p)
  let f :=
    getColor pc (nib ginvCode 0) + 4 * (getColor pc (nib ginvCode 1) + 4 *
      (getColor pc (nib ginvCode 2) + 4 * (getColor pc (nib ginvCode 3) + 4 *
        (getColor pc (nib ginvCode 4) + 4 * (getColor pc (nib ginvCode 5) + 4 *
          (getColor pc (nib ginvCode 6) + 4 * (getColor pc (nib ginvCode 7) + 4 *
            getColor pc (nib ginvCode 8))))))))
  idxOfCode18 f

/-- Master soundness theorem: for any valid 36-bit code and any `p : Fin 280`,
`Matrix.actPartFast` agrees exactly with `Matrix.actPart (Matrix.perm9OfCode code) p`. -/
theorem actPart_perm9OfCode_val {code : ℕ} (h : validPerm9Code code = true) (p : Fin 280) :
    (actPart (perm9OfCode code) p).val = actPartFast code p.val := by
  have hbal := isBalanced3_comp_right (isCanonPart3_partOfIdx p).1 (perm9OfCode code).symm
  rw [actPart_def, ← idxOfCode18_encode18_eq hbal]
  unfold actPartFast encode18
  have hc : ∀ x : Fin 9,
      getColor (partTable >>> (18 * p.val)) (nib code x.val) =
        (partOfIdx p ((perm9OfCode code).symm x)).val := fun x ↦ by
    rw [← perm9OfCode_symm_val h x, partTable_getColor]
  simp only [Function.comp_apply, ← hc]
  rfl

/-- Convenience corollary: if `Matrix.actPartFast code p.val = q.val`, then
`Matrix.actPart (Matrix.perm9OfCode code) p = q`. -/
lemma actPart_perm9OfCode_eq {code : ℕ} (h : validPerm9Code code = true) {p q : Fin 280}
    (hq : actPartFast code p.val = q.val) :
    actPart (perm9OfCode code) p = q :=
  Fin.ext ((actPart_perm9OfCode_val h p).trans hq)

/-- Fast 9-bit bitmask orthogonality check on canonical 3-partition indices `p, q : ℕ`. -/
def partOrthoFast (p q : ℕ) : Bool :=
  let pc := partTable >>> (18 * p)
  let qc := partTable >>> (18 * q)
  let m :=
    (1 <<< (3 * getColor pc 0 + getColor qc 0)) |||
    ((1 <<< (3 * getColor pc 1 + getColor qc 1)) |||
    ((1 <<< (3 * getColor pc 2 + getColor qc 2)) |||
    ((1 <<< (3 * getColor pc 3 + getColor qc 3)) |||
    ((1 <<< (3 * getColor pc 4 + getColor qc 4)) |||
    ((1 <<< (3 * getColor pc 5 + getColor qc 5)) |||
    ((1 <<< (3 * getColor pc 6 + getColor qc 6)) |||
    ((1 <<< (3 * getColor pc 7 + getColor qc 7)) |||
     (1 <<< (3 * getColor pc 8 + getColor qc 8)))))))))
  Nat.beq m 511

/-- `Matrix.partOrthoFast` agrees exactly with `Matrix.partOrtho` on all `p, q : Fin 280`. -/
theorem partOrthoFast_eq (p q : Fin 280) : partOrthoFast p.val q.val = partOrtho p q := by
  let f : Fin 9 → Fin 9 := fun x ↦
    ⟨3 * (partOfIdx p x).val + (partOfIdx q x).val, by
      have hp := (partOfIdx p x).isLt; have hq := (partOfIdx q x).isLt; omega⟩
  have hpt : ∀ (r : Fin 280) (k : ℕ) (hk : k < 9),
      getColor (partTable >>> (18 * r.val)) k = (partOfIdx r ⟨k, hk⟩).val :=
    fun r k hk ↦ partTable_getColor r ⟨k, hk⟩
  have hmask : partOrthoFast p.val q.val = Nat.beq (mask9 f) 511 := by
    dsimp only [partOrthoFast, mask9, f]
    rw [hpt p 0 (by decide), hpt p 1 (by decide), hpt p 2 (by decide), hpt p 3 (by decide),
      hpt p 4 (by decide), hpt p 5 (by decide), hpt p 6 (by decide), hpt p 7 (by decide),
      hpt p 8 (by decide), hpt q 0 (by decide), hpt q 1 (by decide), hpt q 2 (by decide),
      hpt q 3 (by decide), hpt q 4 (by decide), hpt q 5 (by decide), hpt q 6 (by decide),
      hpt q 7 (by decide), hpt q 8 (by decide)]
    rfl
  rw [hmask, Bool.eq_iff_iff, Nat.beq_eq, mask9_eq_511_iff_bijective,
    ← Finite.injective_iff_bijective, partOrtho_eq_true_iff]
  constructor
  · intro hinj x y hxy
    apply hinj
    apply Fin.ext
    have h1 := congrArg Fin.val (Prod.mk.inj hxy).1
    have h2 := congrArg Fin.val (Prod.mk.inj hxy).2
    simp only [f]
    omega
  · intro hinj x y hxy
    apply hinj
    have hv := congrArg Fin.val hxy
    simp only [f] at hv
    have hp1 := (partOfIdx p x).isLt; have hq1 := (partOfIdx q x).isLt
    have hp2 := (partOfIdx p y).isLt; have hq2 := (partOfIdx q y).isLt
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

end FastAction

section TransitivityAndStackMult

/-- Packed 36-bit inverse codes for `Matrix.permOfIdx` on `Fin 280`. -/
def permOfIdxTable : ℕ := packWords 288 [
  0x854763210587463210857463210875463210587643210857643210875643210876543210,
  0x857462310875462310587642310857642310875642310876542310548763210584763210,
  0x587624310857624310875624310876524310548762310584762310854762310587462310,
  0x875264310876254310548726310584726310854726310587426310857426310875426310,
  0x548276310584276310854276310587246310857246310875246310587264310857264310,
  0x852476310582746310852746310872546310582764310852764310872564310872654310,
  0x825746310827546310528764310825764310827564310827654310542876310582476310,
  0x258764310285764310287564310287654310524876310528476310825476310528746310,
  0x875642130876542130254876310258476310285476310258746310285746310287546310,
  0x548762130584762130854762130587462130857462130875462130587642130857642130,
  0x854726130587426130857426130875426130587624130857624130875624130876524130,
  0x857246130875246130587264130857264130875264130876254130548726130584726130,
  0x582764130852764130872564130872654130548276130584276130854276130587246130,
  0x827564130827654130542876130582476130852476130582746130852746130872546130,
  0x524876130528476130825476130528746130825746130827546130528764130825764130,
  0x285476130258746130285746130287546130258764130285764130287564130287654130,
  0x857421630875421630587621430857621430875621430876521430254876130258476130,
  0x587261430857261430875261430876251430548721630584721630854721630587421630,
  0x872561430872651430548271630584271630854271630587241630857241630875241630,
  0x542871630582471630852471630582741630852741630872541630582761430852761430,
  0x825471630528741630825741630827541630528761430825761430827561430827651430,
  0x285741630287541630258761430285761430287561430287651430524871630528471630,
  0x587216430857216430875216430876215430254871630258471630285471630258741630,
  0x872516430872615430548217630584217630854217630587214630857214630875214630,
  0x542817630582417630852417630582714630852714630872514630582716430852716430,
  0x825417630528714630825714630827514630528716430825716430827516430827615430,
  0x285714630287514630258716430285716430287516430287615430524817630528417630,
  0x582176430852176430872156430872165430254817630258417630285417630258714630,
  0x827156430827165430542187630582147630852147630582174630852174630872154630,
  0x524187630528147630825147630528174630825174630827154630528176430825176430,
  0x285147630258174630285174630287154630258176430285176430287156430287165430,
  0x821574630821754630521876430821576430821756430821765430254187630258147630,
  0x251876430281576430281756430281765430521487630521847630821547630521874630,
  0x218756430218765430251487630251847630281547630251874630281574630281754630,
  0x215487630215847630218547630215874630218574630218754630215876430218576430]

/-- 36-bit inverse permutation code mapping partition `0` to partition `p`. -/
def permOfIdxCode (p : ℕ) : ℕ :=
  (permOfIdxTable >>> (36 * p)) % 68719476736

private theorem permOfIdxCode_spec (p : Fin 280) :
    validPerm9Code (permOfIdxCode p.val) = true ∧ actPartFast (permOfIdxCode p.val) 0 = p.val := by
  have hcheck : checkPow2
      (fun n ↦ if Nat.ble 280 n then true else
        let c := permOfIdxCode n
        validPerm9Code c && Nat.beq (actPartFast c 0) n) 9 0 = true := by
    decide
  have hp := forall_of_checkPow2 hcheck p.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le p.isLt (by decide))
  have hble : Nat.ble 280 p.val = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simpa [hble, Bool.and_eq_true, Nat.beq_eq] using hp

/-- Explicit symbol permutation `Matrix.permOfIdx p` mapping canonical partition `0` to `p`. -/
noncomputable def permOfIdx (p : Fin 280) : Equiv.Perm (Fin 9) :=
  perm9OfCode (permOfIdxCode p.val)

/-- `Matrix.permOfIdx p` maps canonical partition `0` to `p`. -/
@[simp]
theorem actPart_permOfIdx_zero (p : Fin 280) : actPart (permOfIdx p) 0 = p :=
  actPart_perm9OfCode_eq (permOfIdxCode_spec p).1 (permOfIdxCode_spec p).2

/-- `Matrix.permOfIdxCode p.val` is valid for all `p : Fin 280`. -/
lemma validPerm9Code_permOfIdxCode (p : Fin 280) : validPerm9Code (permOfIdxCode p.val) = true :=
  (permOfIdxCode_spec p).1

/-- Packed 30-bit records `(p1, p2, mask)` for the 54 mixed pairs with `p0 = 0`. -/
def mix0Table : ℕ := packWords 240 [
  0x56c32098db0f0256ac290756b0cc1c3ac3d06db30b0135cc36048f310011,
  0x490250f08c048362501c0cca409832130130b05407429190270a19b0a027,
  0x6b4651656d1bc583b47915db51a04f5d472138f51f04d430111011406c3d,
  0x248581bca21886e1284f1a05216465188631919d190635746e188dd1e061,
  0x1450f235213f0852850621061440834284d1f11215c79488611e08a13872,
  0x378853f0ee23cfb3d8b73e9093e8b7225042d849438b5444fb23c914148e,
  0x00000000000000067883441ae2350f6d8b54395e211065b88e415762d904]

/-- 6-bit lookup mapping each mask `m < 512` to `t < 54`, `54` (pure), or `55` (invalid). -/
def invMaskTable : ℕ := packWords 192 [
  0xdf7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df6,
  0xdf7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7,
  0xdf7df7df7df7df7dcaddc9f7df7dcbdddab7df7df7df7df7,
  0xdf7df7df7df7df7df7df7df7df7df7df7df7df7dc9ddb937,
  0xdf7df7df7df7df7dcdddfa37df7dcede0af7df7df7df7df7,
  0xdf7df7df7df7df7df7df7df7df7df7df7df7df7dccdde977,
  0xdef6371b7df7df7df7df7df7df7df7df7df7df7df7df7df7,
  0xdf7df7df7df7ded4b7037df7dee5770f7df7df7df7df7df7,
  0xdf7df7df7df7df7dd0de2a77df7dd1de3b37df7df7df7df7,
  0xdf7df7df7df7df7df7df7df7df7df7df7df7df7dcfde19b7,
  0xdf26771f7df7df7df7df7df7df7df7df7df7df7df7df7df7,
  0xdf7df7df7df7df04f7077df7df15b7137df7df7df7df7df7,
  0xdf56b7237df7df7df7df7df7df7df7df7df7df7df7df7df7,
  0xdf7df7df7df7df35370b7df7df45f7177df7df7df7df7df7,
  0xdf7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7,
  0xdb7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7]

/-- Raw 30-bit entry `(p1, p2, mask)` for the `t`-th mixed pair with `p0 = 0`. -/
def mix0Entry (t : ℕ) : ℕ :=
  (mix0Table >>> (30 * t)) % 1073741824

/-- First mixed partner `p₁` for `p₀ = 0` at index `t < 54`. -/
def mix0P1 (t : ℕ) : ℕ := mix0Entry t % 1024

/-- Second mixed partner `p₂` for `p₀ = 0` at index `t < 54`. -/
def mix0P2 (t : ℕ) : ℕ := (mix0Entry t >>> 10) % 1024

/-- 9-bit derangement mask for `p₀ = 0` at index `t < 54`. -/
def mix0Mask (t : ℕ) : ℕ := mix0Entry t >>> 20

/-- Both coordinates of `Matrix.mix0Pair t` are strictly less than `280`. -/
lemma mix0_bounds (t : Fin 54) : mix0P1 t.val < 280 ∧ mix0P2 t.val < 280 := by
  have hcheck : checkPow2
      (fun n ↦ if Nat.ble 54 n then true else Nat.blt (mix0P1 n) 280 && Nat.blt (mix0P2 n) 280)
      6 0 = true := by
    decide
  have ht := forall_of_checkPow2 hcheck t.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le t.isLt (by decide))
  have hble : Nat.ble 54 t.val = false := by simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simpa [hble, Bool.and_eq_true, Nat.blt_eq] using ht

/-- The 54 mixed stack partner pairs `(p₁, p₂)` paired with partition `0`. -/
def mix0Pair (t : Fin 54) : Fin 280 × Fin 280 :=
  (⟨mix0P1 t.val, (mix0_bounds t).1⟩, ⟨mix0P2 t.val, (mix0_bounds t).2⟩)

/-- `Matrix.mix0Pair` has strictly increasing first coordinate, hence is injective on its first
coordinate. -/
lemma mix0Pair_fst_strictMono : StrictMono (fun t : Fin 54 ↦ (mix0Pair t).1) := by
  have hcheck : checkPow2
      (fun n ↦ if Nat.ble 53 n then true else Nat.blt (mix0P1 n) (mix0P1 (Nat.add n 1)))
      6 0 = true := by
    decide
  have hstep : ∀ i : ℕ, i < 53 → mix0P1 i < mix0P1 (i + 1) := fun i hi ↦ by
    have h := forall_of_checkPow2 hcheck i (Nat.zero_le _) (by omega)
    have hble : Nat.ble 53 i = false := by simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    simpa [hble, Nat.blt_eq, Nat.add_eq] using h
  intro a b hab
  have hlt : a.val < b.val := hab
  change mix0P1 a.val < mix0P1 b.val
  have hind : ∀ d : ℕ, a.val + d + 1 < 54 → mix0P1 a.val < mix0P1 (a.val + d + 1) := by
    intro d
    induction d with
    | zero => intro h; exact hstep a.val (by omega)
    | succ d ih =>
      intro h
      exact Nat.lt_trans (ih (by omega)) (hstep (a.val + d + 1) (by omega))
  have hd : b.val = a.val + (b.val - a.val - 1) + 1 := by omega
  rw [hd]
  exact hind (b.val - a.val - 1) (by omega)

/-- The three components `(0, (mix0Pair t).1, (mix0Pair t).2)` are pairwise distinct. -/
lemma mix0Pair_ne (t : Fin 54) :
    (mix0Pair t).1 ≠ 0 ∧ (mix0Pair t).2 ≠ 0 ∧ (mix0Pair t).1 ≠ (mix0Pair t).2 := by
  have hcheck : checkPow2
      (fun n ↦ if Nat.ble 54 n then true else
        let a := mix0P1 n; let b := mix0P2 n
        !(Nat.beq a 0) && !(Nat.beq b 0) && !(Nat.beq a b)) 6 0 = true := by
    decide
  have ht := forall_of_checkPow2 hcheck t.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le t.isLt (by decide))
  have hble : Nat.ble 54 t.val = false := by simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simp only [hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, Nat.beq_eq] at ht
  exact ⟨fun h ↦ ht.1.1 (congrArg Fin.val h), fun h ↦ ht.1.2 (congrArg Fin.val h),
    fun h ↦ ht.2 (congrArg Fin.val h)⟩

private def maskF1 (m : Fin 512) (x : Fin 9) : Fin 3 :=
  partOfIdx 0 x + if Nat.testBit m.val x.val then 2 else 1

private def maskF2 (m : Fin 512) (x : Fin 9) : Fin 3 :=
  thirdColor (partOfIdx 0 x) (maskF1 m x)

private lemma maskF1_ne_zero (m : Fin 512) (x : Fin 9) : maskF1 m x ≠ partOfIdx 0 x := by
  unfold maskF1
  generalize partOfIdx 0 x = c
  cases Nat.testBit m.val x.val <;> fin_cases c <;> decide

private lemma fin3_add_cases (a b : Fin 3) (hne : a ≠ b) : b = a + 1 ∨ b = a + 2 := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma maskF1_injective : Function.Injective maskF1 := by
  intro m₁ m₂ h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 9
  · have hx := congrFun h ⟨k, hk⟩
    unfold maskF1 at hx
    generalize partOfIdx 0 ⟨k, hk⟩ = c at hx
    cases hb1 : Nat.testBit m₁.val k <;> cases hb2 : Nat.testBit m₂.val k
    · rfl
    · rw [hb1, hb2] at hx; fin_cases c <;> exact absurd hx (by decide)
    · rw [hb1, hb2] at hx; fin_cases c <;> exact absurd hx (by decide)
    · rfl
  · have h1 : m₁.val.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m₁.isLt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.not_lt.mp hk)))
    have h2 : m₂.val.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m₂.isLt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.not_lt.mp hk)))
    rw [h1, h2]

private lemma testBit_bit_zero (b : Bool) (n : ℕ) :
    Nat.testBit ((if b then 1 else 0) + 2 * n) 0 = b := by
  cases b <;> simp [Nat.testBit_zero]

private lemma testBit_bit_succ (b : Bool) (n k : ℕ) :
    Nat.testBit ((if b then 1 else 0) + 2 * n) (k + 1) = Nat.testBit n k := by
  rw [Nat.testBit_succ]
  cases b
  · simp
  · have h : (1 + 2 * n) / 2 = n := by omega
    simp [h]

private lemma maskF1_surjective (g : Fin 9 → Fin 3) (hg : ∀ x, g x ≠ partOfIdx 0 x) :
    ∃ m : Fin 512, maskF1 m = g := by
  let b : Fin 9 → Bool := fun x ↦ decide (g x = partOfIdx 0 x + 2)
  let bit : Fin 9 → ℕ := fun x ↦ if b x then 1 else 0
  let mv : ℕ :=
    bit 0 + 2 * (bit 1 + 2 * (bit 2 + 2 * (bit 3 + 2 *
      (bit 4 + 2 * (bit 5 + 2 * (bit 6 + 2 * (bit 7 + 2 * (bit 8 + 2 * 0))))))))
  have hb : ∀ x : Fin 9, bit x ≤ 1 := fun x ↦ by dsimp [bit]; cases b x <;> decide
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
  have h5 := hb 5; have h6 := hb 6; have h7 := hb 7; have h8 := hb 8
  have hmv : mv < 512 := by dsimp only [mv]; omega
  refine ⟨⟨mv, hmv⟩, funext fun x ↦ ?_⟩
  have hbit : Nat.testBit mv x.val = b x := by
    fin_cases x
    · exact testBit_bit_zero (b 0) _
    · exact (testBit_bit_succ (b 0) _ 0).trans (testBit_bit_zero (b 1) _)
    · exact (testBit_bit_succ (b 0) _ 1).trans ((testBit_bit_succ (b 1) _ 0).trans
        (testBit_bit_zero (b 2) _))
    · exact (testBit_bit_succ (b 0) _ 2).trans ((testBit_bit_succ (b 1) _ 1).trans
        ((testBit_bit_succ (b 2) _ 0).trans (testBit_bit_zero (b 3) _)))
    · exact (testBit_bit_succ (b 0) _ 3).trans ((testBit_bit_succ (b 1) _ 2).trans
        ((testBit_bit_succ (b 2) _ 1).trans ((testBit_bit_succ (b 3) _ 0).trans
          (testBit_bit_zero (b 4) _))))
    · exact (testBit_bit_succ (b 0) _ 4).trans ((testBit_bit_succ (b 1) _ 3).trans
        ((testBit_bit_succ (b 2) _ 2).trans ((testBit_bit_succ (b 3) _ 1).trans
          ((testBit_bit_succ (b 4) _ 0).trans (testBit_bit_zero (b 5) _)))))
    · exact (testBit_bit_succ (b 0) _ 5).trans ((testBit_bit_succ (b 1) _ 4).trans
        ((testBit_bit_succ (b 2) _ 3).trans ((testBit_bit_succ (b 3) _ 2).trans
          ((testBit_bit_succ (b 4) _ 1).trans ((testBit_bit_succ (b 5) _ 0).trans
            (testBit_bit_zero (b 6) _))))))
    · exact (testBit_bit_succ (b 0) _ 6).trans ((testBit_bit_succ (b 1) _ 5).trans
        ((testBit_bit_succ (b 2) _ 4).trans ((testBit_bit_succ (b 3) _ 3).trans
          ((testBit_bit_succ (b 4) _ 2).trans ((testBit_bit_succ (b 5) _ 1).trans
            ((testBit_bit_succ (b 6) _ 0).trans (testBit_bit_zero (b 7) _)))))))
    · exact (testBit_bit_succ (b 0) _ 7).trans ((testBit_bit_succ (b 1) _ 6).trans
        ((testBit_bit_succ (b 2) _ 5).trans ((testBit_bit_succ (b 3) _ 4).trans
          ((testBit_bit_succ (b 4) _ 3).trans ((testBit_bit_succ (b 5) _ 2).trans
            ((testBit_bit_succ (b 6) _ 1).trans ((testBit_bit_succ (b 7) _ 0).trans
              (testBit_bit_zero (b 8) _))))))))
  unfold maskF1
  rw [hbit]
  rcases fin3_add_cases (partOfIdx 0 x) (g x) (hg x).symm with h1 | h2
  · have hnb : b x = false := by
      simp only [b, decide_eq_false_iff_not, h1]
      generalize partOfIdx 0 x = c; fin_cases c <;> decide
    rw [hnb, h1]; rfl
  · have hb : b x = true := by simp [b, h2]
    rw [hb, h2]; rfl

private lemma thirdColor_ne_left {a b : Fin 3} (h : a ≠ b) : thirdColor a b ≠ a := by
  revert h; fin_cases a <;> fin_cases b <;> decide

private lemma thirdColor_ne_right {a b : Fin 3} (h : a ≠ b) : thirdColor a b ≠ b := by
  revert h; fin_cases a <;> fin_cases b <;> decide

private lemma thirdColor_eq_of_ne {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    c = thirdColor a b := by
  revert hab hca hcb; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma stackMult_zero_eq_six_mul_masks (p₁ p₂ : Fin 280) :
    stackMult 0 p₁ p₂ =
      6 * (Finset.univ.filter fun m : Fin 512 ↦
        IsBalanced3 (maskF1 m) ∧ IsBalanced3 (maskF2 m) ∧
          idxOfPart (canonize3 (maskF1 m)) = p₁ ∧
          idxOfPart (canonize3 (maskF2 m)) = p₂).card := by
  classical
  rw [stackMult_def]
  let P (m : Fin 512) : Prop :=
    IsBalanced3 (maskF1 m) ∧ IsBalanced3 (maskF2 m) ∧
      idxOfPart (canonize3 (maskF1 m)) = p₁ ∧ idxOfPart (canonize3 (maskF2 m)) = p₂
  let e : {t : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
        IsDisjointTriple (t.1 ∘ partOfIdx 0) (t.2.1 ∘ partOfIdx p₁) (t.2.2 ∘ partOfIdx p₂)} ≃
      Equiv.Perm (Fin 3) × {m : Fin 512 // P m} :=
    { toFun := fun ⟨⟨σ₀, σ₁, σ₂⟩, hdisj⟩ ↦
        let g₁ : Fin 9 → Fin 3 := (σ₀⁻¹ * σ₁) ∘ partOfIdx p₁
        let g₂ : Fin 9 → Fin 3 := (σ₀⁻¹ * σ₂) ∘ partOfIdx p₂
        have hg₁ne : ∀ x, g₁ x ≠ partOfIdx 0 x := fun x h ↦ by
          have := congrArg σ₀ h
          simp only [g₁, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
            Equiv.apply_symm_apply] at this
          exact (hdisj x).1 this.symm
        let m := Classical.choose (maskF1_surjective g₁ hg₁ne)
        have hm1 : maskF1 m = g₁ := Classical.choose_spec (maskF1_surjective g₁ hg₁ne)
        have hm2 : maskF2 m = g₂ := funext fun x ↦ by
          have h01 : partOfIdx 0 x ≠ g₁ x := (hg₁ne x).symm
          have h02 : partOfIdx 0 x ≠ g₂ x := fun h ↦ by
            have := congrArg σ₀ h
            simp only [g₂, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
              Equiv.apply_symm_apply] at this
            exact (hdisj x).2.1 this
          have h12 : g₁ x ≠ g₂ x := fun h ↦ by
            have := congrArg σ₀ h
            simp only [g₁, g₂, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
              Equiv.apply_symm_apply] at this
            exact (hdisj x).2.2 this
          unfold maskF2
          rw [hm1]
          exact (thirdColor_eq_of_ne h01 h02.symm h12.symm).symm
        have hbal1 : IsBalanced3 (maskF1 m) := by
          rw [hm1]
          exact isBalanced3_comp_left (isCanonPart3_partOfIdx p₁).1 (σ₀⁻¹ * σ₁)
        have hbal2 : IsBalanced3 (maskF2 m) := by
          rw [hm2]
          exact isBalanced3_comp_left (isCanonPart3_partOfIdx p₂).1 (σ₀⁻¹ * σ₂)
        have hp1 : idxOfPart (canonize3 (maskF1 m)) = p₁ := by
          rw [hm1, canonize3_comp_perm _ (isCanonPart3_partOfIdx p₁).1,
            canonize3_eq_symm_comp (isCanonPart3_partOfIdx p₁).1,
            canonColorPerm_eq_one_of_isCanonPart3 (isCanonPart3_partOfIdx p₁)]
          exact idxOfPart_partOfIdx p₁
        have hp2 : idxOfPart (canonize3 (maskF2 m)) = p₂ := by
          rw [hm2, canonize3_comp_perm _ (isCanonPart3_partOfIdx p₂).1,
            canonize3_eq_symm_comp (isCanonPart3_partOfIdx p₂).1,
            canonColorPerm_eq_one_of_isCanonPart3 (isCanonPart3_partOfIdx p₂)]
          exact idxOfPart_partOfIdx p₂
        (σ₀, ⟨m, hbal1, hbal2, hp1, hp2⟩)
      invFun := fun ⟨σ₀, ⟨m, hbal1, hbal2, hp1, hp2⟩⟩ ↦
        let σ₁ := σ₀ * canonColorPerm hbal1
        let σ₂ := σ₀ * canonColorPerm hbal2
        have h1 : σ₁ ∘ partOfIdx p₁ = σ₀ ∘ maskF1 m := funext fun x ↦ by
          simp only [σ₁, Function.comp_apply, Equiv.Perm.mul_apply, ← hp1,
            partOfIdx_idxOfPart (isCanonPart3_canonize3 hbal1)]
          rw [canonize3_eq_symm_comp hbal1]
          simp
        have h2 : σ₂ ∘ partOfIdx p₂ = σ₀ ∘ maskF2 m := funext fun x ↦ by
          simp only [σ₂, Function.comp_apply, Equiv.Perm.mul_apply, ← hp2,
            partOfIdx_idxOfPart (isCanonPart3_canonize3 hbal2)]
          rw [canonize3_eq_symm_comp hbal2]
          simp
        ⟨(σ₀, σ₁, σ₂), fun x ↦ by
          rw [h1, h2]
          simp only [Function.comp_apply]
          refine ⟨fun h ↦ (maskF1_ne_zero m x) (σ₀.injective h).symm,
            fun h ↦ (thirdColor_ne_left (maskF1_ne_zero m x).symm) (σ₀.injective h).symm,
            fun h ↦ (thirdColor_ne_right (maskF1_ne_zero m x).symm) (σ₀.injective h).symm⟩⟩
      left_inv := fun ⟨⟨σ₀, σ₁, σ₂⟩, hdisj⟩ ↦ by
        have hcp : ∀ {f₁ f₂ : Fin 9 → Fin 3} (h₁ : IsBalanced3 f₁) (h₂ : IsBalanced3 f₂),
            f₁ = f₂ → canonColorPerm h₁ = canonColorPerm h₂ := by
          rintro _ _ _ _ rfl; rfl
        refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
        · dsimp only
          generalize_proofs hsurj hbal1
          have hm1 : maskF1 (Classical.choose hsurj) = (σ₀⁻¹ * σ₁) ∘ partOfIdx p₁ :=
            Classical.choose_spec hsurj
          rw [hcp hbal1 (isBalanced3_comp_left (isCanonPart3_partOfIdx p₁).1 (σ₀⁻¹ * σ₁)) hm1,
            canonColorPerm_comp_isCanonPart3 _ (isCanonPart3_partOfIdx p₁)]
          simp
        · dsimp only
          generalize_proofs hsurj hbal2
          have hm1 : maskF1 (Classical.choose hsurj) = (σ₀⁻¹ * σ₁) ∘ partOfIdx p₁ :=
            Classical.choose_spec hsurj
          have hcomp : maskF2 (Classical.choose hsurj) = (σ₀⁻¹ * σ₂) ∘ partOfIdx p₂ := by
            funext x
            have h01 : partOfIdx 0 x ≠ ((σ₀⁻¹ * σ₁) ∘ partOfIdx p₁) x := fun h ↦ by
              have := congrArg σ₀ h
              simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
                Equiv.apply_symm_apply] at this
              exact (hdisj x).1 this
            have h02 : partOfIdx 0 x ≠ ((σ₀⁻¹ * σ₂) ∘ partOfIdx p₂) x := fun h ↦ by
              have := congrArg σ₀ h
              simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
                Equiv.apply_symm_apply] at this
              exact (hdisj x).2.1 this
            have h12 : ((σ₀⁻¹ * σ₁) ∘ partOfIdx p₁) x ≠ ((σ₀⁻¹ * σ₂) ∘ partOfIdx p₂) x :=
              fun h ↦ by
                have := congrArg σ₀ h
                simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
                  Equiv.apply_symm_apply] at this
                exact (hdisj x).2.2 this
            unfold maskF2
            rw [hm1]
            exact (thirdColor_eq_of_ne h01 h02.symm h12.symm).symm
          rw [hcp hbal2 (isBalanced3_comp_left (isCanonPart3_partOfIdx p₂).1 (σ₀⁻¹ * σ₂)) hcomp,
            canonColorPerm_comp_isCanonPart3 _ (isCanonPart3_partOfIdx p₂)]
          simp
      right_inv := fun ⟨σ₀, ⟨m, hbal1, hbal2, hp1, hp2⟩⟩ ↦ by
        refine Prod.ext rfl (Subtype.ext ?_)
        dsimp only
        apply maskF1_injective
        generalize_proofs hsurj
        refine (Classical.choose_spec hsurj).trans ?_
        funext x
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply, ← hp1, partOfIdx_idxOfPart (isCanonPart3_canonize3 hbal1)]
        rw [canonize3_eq_symm_comp hbal1]
        simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_subtype]
  rfl

private def maskCode1 (m : ℕ) : ℕ :=
  let c0 := (0 + (1 + (m >>> 0) % 2)) % 3
  let c1 := (0 + (1 + (m >>> 1) % 2)) % 3
  let c2 := (0 + (1 + (m >>> 2) % 2)) % 3
  let c3 := (1 + (1 + (m >>> 3) % 2)) % 3
  let c4 := (1 + (1 + (m >>> 4) % 2)) % 3
  let c5 := (1 + (1 + (m >>> 5) % 2)) % 3
  let c6 := (2 + (1 + (m >>> 6) % 2)) % 3
  let c7 := (2 + (1 + (m >>> 7) % 2)) % 3
  let c8 := (2 + (1 + (m >>> 8) % 2)) % 3
  c0 + 4 * (c1 + 4 * (c2 + 4 * (c3 + 4 * (c4 + 4 * (c5 + 4 * (c6 + 4 * (c7 + 4 * c8)))))))

private def maskCode2 (m : ℕ) : ℕ :=
  let c0 := (0 + (2 - (m >>> 0) % 2)) % 3
  let c1 := (0 + (2 - (m >>> 1) % 2)) % 3
  let c2 := (0 + (2 - (m >>> 2) % 2)) % 3
  let c3 := (1 + (2 - (m >>> 3) % 2)) % 3
  let c4 := (1 + (2 - (m >>> 4) % 2)) % 3
  let c5 := (1 + (2 - (m >>> 5) % 2)) % 3
  let c6 := (2 + (2 - (m >>> 6) % 2)) % 3
  let c7 := (2 + (2 - (m >>> 7) % 2)) % 3
  let c8 := (2 + (2 - (m >>> 8) % 2)) % 3
  c0 + 4 * (c1 + 4 * (c2 + 4 * (c3 + 4 * (c4 + 4 * (c5 + 4 * (c6 + 4 * (c7 + 4 * c8)))))))

private def countCode18 (f c : ℕ) : ℕ :=
  (if Nat.beq (getColor f 0) c then 1 else 0) + (if Nat.beq (getColor f 1) c then 1 else 0) +
  (if Nat.beq (getColor f 2) c then 1 else 0) + (if Nat.beq (getColor f 3) c then 1 else 0) +
  (if Nat.beq (getColor f 4) c then 1 else 0) + (if Nat.beq (getColor f 5) c then 1 else 0) +
  (if Nat.beq (getColor f 6) c then 1 else 0) + (if Nat.beq (getColor f 7) c then 1 else 0) +
  (if Nat.beq (getColor f 8) c then 1 else 0)

private def isBalCode18 (f : ℕ) : Bool :=
  Nat.beq (countCode18 f 0) 3 && Nat.beq (countCode18 f 1) 3 && Nat.beq (countCode18 f 2) 3

private lemma isBalCode18_encode18_iff (f : Fin 9 → Fin 3) :
    isBalCode18 (encode18 f) = true ↔ IsBalanced3 f := by
  have hcount : ∀ c : Fin 3,
      countCode18 (encode18 f) c.val = (Finset.univ.filter fun x : Fin 9 ↦ f x = c).card := by
    intro c
    rw [Finset.card_filter]
    have h9 : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [h9]
    have hite : ∀ a b : Fin 3,
        (if Nat.beq a.val b.val = true then (1 : ℕ) else 0) = if a = b then 1 else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have h0 : getColor (encode18 f) 0 = (f 0).val := encode18_getColor f 0
    have h1 : getColor (encode18 f) 1 = (f 1).val := encode18_getColor f 1
    have h2 : getColor (encode18 f) 2 = (f 2).val := encode18_getColor f 2
    have h3 : getColor (encode18 f) 3 = (f 3).val := encode18_getColor f 3
    have h4 : getColor (encode18 f) 4 = (f 4).val := encode18_getColor f 4
    have h5 : getColor (encode18 f) 5 = (f 5).val := encode18_getColor f 5
    have h6 : getColor (encode18 f) 6 = (f 6).val := encode18_getColor f 6
    have h7 : getColor (encode18 f) 7 = (f 7).val := encode18_getColor f 7
    have h8 : getColor (encode18 f) 8 = (f 8).val := encode18_getColor f 8
    dsimp only [countCode18]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    simp only [hite, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    omega
  simp only [isBalCode18, Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ c
    rw [← hcount c]
    fin_cases c
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨⟨(hcount 0).trans (h 0), (hcount 1).trans (h 1)⟩, (hcount 2).trans (h 2)⟩

private lemma partOfIdx_zero_val :
    partOfIdx 0 0 = 0 ∧ partOfIdx 0 1 = 0 ∧ partOfIdx 0 2 = 0 ∧
    partOfIdx 0 3 = 1 ∧ partOfIdx 0 4 = 1 ∧ partOfIdx 0 5 = 1 ∧
    partOfIdx 0 6 = 2 ∧ partOfIdx 0 7 = 2 ∧ partOfIdx 0 8 = 2 := by
  decide

private lemma shiftRight_mod_two (m k : ℕ) :
    (m >>> k) % 2 = if Nat.testBit m k then 1 else 0 := by
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  cases hm : (m >>> k) % 2 with
  | zero => simp
  | succ r =>
    have hlt : (m >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hr : r = 0 := by omega
    subst hr; simp

private lemma maskCode1_eq_encode18 (m : Fin 512) : maskCode1 m.val = encode18 (maskF1 m) := by
  have hp0 := partOfIdx_zero_val
  have hcase : ∀ (a : Fin 3) (b : Bool),
      (a.val + (1 + if b then 1 else 0)) % 3 = (a + if b then (2 : Fin 3) else 1).val := by
    intro a b; fin_cases a <;> cases b <;> decide
  unfold maskCode1 encode18 maskF1
  simp only [hp0, shiftRight_mod_two]
  have h0 := hcase 0 (Nat.testBit m.val 0); have h1 := hcase 0 (Nat.testBit m.val 1)
  have h2 := hcase 0 (Nat.testBit m.val 2); have h3 := hcase 1 (Nat.testBit m.val 3)
  have h4 := hcase 1 (Nat.testBit m.val 4); have h5 := hcase 1 (Nat.testBit m.val 5)
  have h6 := hcase 2 (Nat.testBit m.val 6); have h7 := hcase 2 (Nat.testBit m.val 7)
  have h8 := hcase 2 (Nat.testBit m.val 8)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  rfl

private lemma maskCode2_eq_encode18 (m : Fin 512) : maskCode2 m.val = encode18 (maskF2 m) := by
  have hp0 := partOfIdx_zero_val
  have hcase : ∀ (a : Fin 3) (b : Bool),
      (a.val + (2 - if b then 1 else 0)) % 3 =
        (thirdColor a (a + if b then (2 : Fin 3) else 1)).val := by
    intro a b; fin_cases a <;> cases b <;> decide
  unfold maskCode2 encode18 maskF2 maskF1
  simp only [hp0, shiftRight_mod_two]
  have h0 := hcase 0 (Nat.testBit m.val 0); have h1 := hcase 0 (Nat.testBit m.val 1)
  have h2 := hcase 0 (Nat.testBit m.val 2); have h3 := hcase 1 (Nat.testBit m.val 3)
  have h4 := hcase 1 (Nat.testBit m.val 4); have h5 := hcase 1 (Nat.testBit m.val 5)
  have h6 := hcase 2 (Nat.testBit m.val 6); have h7 := hcase 2 (Nat.testBit m.val 7)
  have h8 := hcase 2 (Nat.testBit m.val 8)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  rfl

private def checkMask512 (m : ℕ) : Bool :=
  let tag := get6 invMaskTable m
  let c1 := maskCode1 m
  let c2 := maskCode2 m
  if Nat.beq tag 55 then
    !(isBalCode18 c1)
  else if Nat.beq tag 54 then
    (Nat.beq m 0 || Nat.beq m 511) && isBalCode18 c1 && isBalCode18 c2 &&
      Nat.beq (idxOfCode18 c1) 0 && Nat.beq (idxOfCode18 c2) 0
  else
    Nat.blt tag 54 && Nat.beq (mix0Mask tag) m && isBalCode18 c1 && isBalCode18 c2 &&
      Nat.beq (idxOfCode18 c1) (mix0P1 tag) && Nat.beq (idxOfCode18 c2) (mix0P2 tag)

private lemma mask512_spec (m : Fin 512) : checkMask512 m.val = true := by
  have hcheck : checkPow2 checkMask512 9 0 = true := by decide
  exact forall_of_checkPow2 hcheck m.val (Nat.zero_le _) m.isLt

private lemma mix0Mask_inv (t : Fin 54) :
    mix0Mask t.val < 512 ∧ get6 invMaskTable (mix0Mask t.val) = t.val := by
  have hcheck : checkPow2
      (fun n ↦ if Nat.ble 54 n then true else
        let m := mix0Mask n
        Nat.blt m 512 && Nat.beq (get6 invMaskTable m) n) 6 0 = true := by
    decide
  have ht := forall_of_checkPow2 hcheck t.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le t.isLt (by decide))
  have hble : Nat.ble 54 t.val = false := by simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simpa [hble, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] using ht

/-- Complete classification of `Matrix.stackMult 0 p₁ p₂`: equal to `12` at `(0, 0)`, `6` on each
of the 54 pairs `Matrix.mix0Pair t`, and `0` elsewhere. -/
theorem stackMult_zero_eq (p₁ p₂ : Fin 280) :
    stackMult 0 p₁ p₂ =
      (if p₁ = 0 ∧ p₂ = 0 then 12 else 0) +
        6 * ∑ t : Fin 54, if p₁ = (mix0Pair t).1 ∧ p₂ = (mix0Pair t).2 then 1 else 0 := by
  rw [stackMult_zero_eq_six_mul_masks]
  let S := Finset.univ.filter fun m : Fin 512 ↦
    IsBalanced3 (maskF1 m) ∧ IsBalanced3 (maskF2 m) ∧
      idxOfPart (canonize3 (maskF1 m)) = p₁ ∧ idxOfPart (canonize3 (maskF2 m)) = p₂
  have hmem : ∀ m : Fin 512, m ∈ S ↔
      ((m = 0 ∨ m = 511) ∧ p₁ = 0 ∧ p₂ = 0) ∨
        ∃ t : Fin 54, m.val = mix0Mask t.val ∧ p₁ = (mix0Pair t).1 ∧ p₂ = (mix0Pair t).2 := by
    intro m
    have hm := mask512_spec m
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold checkMask512 at hm
    by_cases h55 : Nat.beq (get6 invMaskTable m.val) 55 = true
    · simp only [h55, ↓reduceIte, Bool.not_eq_true'] at hm
      rw [maskCode1_eq_encode18] at hm
      constructor
      · intro h
        have htrue := (isBalCode18_encode18_iff (maskF1 m)).mpr h.1
        rw [htrue] at hm; exact absurd hm (by decide)
      · rintro (⟨h0511, _, _⟩ | ⟨t, ht, _, _⟩)
        · rcases h0511 with rfl | rfl
          · have h0 : get6 invMaskTable (0 : Fin 512).val = 54 := by decide
            rw [h0] at h55; exact absurd h55 (by decide)
          · have h511 : get6 invMaskTable (511 : Fin 512).val = 54 := by decide
            rw [h511] at h55; exact absurd h55 (by decide)
        · rw [ht, (mix0Mask_inv t).2] at h55
          have hne : t.val ≠ 55 := by omega
          exact absurd (Eq.mp Nat.beq_eq h55) hne
    · by_cases h54 : Nat.beq (get6 invMaskTable m.val) 54 = true
      · simp only [h55, h54, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
          Nat.beq_eq] at hm
        obtain ⟨⟨⟨⟨hm0511, hb1⟩, hb2⟩, hi1⟩, hi2⟩ := hm
        rw [maskCode1_eq_encode18] at hb1 hi1
        rw [maskCode2_eq_encode18] at hb2 hi2
        have hbal1 := (isBalCode18_encode18_iff (maskF1 m)).mp hb1
        have hbal2 := (isBalCode18_encode18_iff (maskF2 m)).mp hb2
        rw [idxOfCode18_encode18_eq hbal1] at hi1
        rw [idxOfCode18_encode18_eq hbal2] at hi2
        have h0511 : m = 0 ∨ m = 511 := by
          rcases hm0511 with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        constructor
        · rintro ⟨_, _, rfl, rfl⟩
          exact Or.inl ⟨h0511, Fin.ext hi1, Fin.ext hi2⟩
        · rintro (⟨_, rfl, rfl⟩ | ⟨t, ht, _, _⟩)
          · exact ⟨hbal1, hbal2, Fin.ext hi1, Fin.ext hi2⟩
          · rw [ht, (mix0Mask_inv t).2] at h54
            have hne : t.val ≠ 54 := by omega
            exact absurd (Eq.mp Nat.beq_eq h54) hne
      · simp only [h55, h54, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
          Nat.beq_eq] at hm
        obtain ⟨⟨⟨⟨⟨htlt, hmeq⟩, hb1⟩, hb2⟩, hi1⟩, hi2⟩ := hm
        let t0 : Fin 54 := ⟨get6 invMaskTable m.val, htlt⟩
        rw [maskCode1_eq_encode18] at hb1 hi1
        rw [maskCode2_eq_encode18] at hb2 hi2
        have hbal1 := (isBalCode18_encode18_iff (maskF1 m)).mp hb1
        have hbal2 := (isBalCode18_encode18_iff (maskF2 m)).mp hb2
        rw [idxOfCode18_encode18_eq hbal1] at hi1
        rw [idxOfCode18_encode18_eq hbal2] at hi2
        constructor
        · rintro ⟨_, _, rfl, rfl⟩
          exact Or.inr ⟨t0, hmeq.symm, Fin.ext hi1, Fin.ext hi2⟩
        · rintro (⟨h0511, _, _⟩ | ⟨t, ht, rfl, rfl⟩)
          · rcases h0511 with rfl | rfl
            · have h0 : get6 invMaskTable (0 : Fin 512).val = 54 := by decide
              rw [h0] at h54
              exact absurd (Eq.mpr Nat.beq_eq rfl) h54
            · have h511 : get6 invMaskTable (511 : Fin 512).val = 54 := by decide
              rw [h511] at h54
              exact absurd (Eq.mpr Nat.beq_eq rfl) h54
          · have htt : t0 = t := Fin.ext (by simp [t0, ht, (mix0Mask_inv t).2])
            subst htt
            exact ⟨hbal1, hbal2, Fin.ext hi1, Fin.ext hi2⟩
  by_cases h00 : p₁ = 0 ∧ p₂ = 0
  · obtain ⟨rfl, rfl⟩ := h00
    have hS : S = {0, 511} := by
      ext m
      rw [hmem m]
      simp only [Finset.mem_insert, Finset.mem_singleton, and_true]
      constructor
      · rintro (h | ⟨t, _, h0, _⟩)
        · exact h
        · exact absurd h0.symm (mix0Pair_ne t).1
      · intro h; exact Or.inl h
    have hsum0 : (∑ t : Fin 54, if (0 : Fin 280) = (mix0Pair t).1 ∧ (0 : Fin 280) = (mix0Pair t).2
        then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [(mix0Pair_ne t).1.symm]
    change 6 * S.card = _
    rw [hS, hsum0]
    decide
  · have hsum_cases : ∀ t₁ t₂ : Fin 54,
        (p₁ = (mix0Pair t₁).1 ∧ p₂ = (mix0Pair t₁).2) →
        (p₁ = (mix0Pair t₂).1 ∧ p₂ = (mix0Pair t₂).2) → t₁ = t₂ := fun t₁ t₂ h₁ h₂ ↦
      mix0Pair_fst_strictMono.injective (h₁.1.symm.trans h₂.1)
    by_cases hex : ∃ t : Fin 54, p₁ = (mix0Pair t).1 ∧ p₂ = (mix0Pair t).2
    · obtain ⟨t, ht1, ht2⟩ := hex
      have hS : S = {⟨mix0Mask t.val, (mix0Mask_inv t).1⟩} := by
        ext m
        rw [hmem m, Finset.mem_singleton]
        constructor
        · rintro (⟨_, h1, h2⟩ | ⟨t', hmt, h1, h2⟩)
          · exact absurd ⟨h1, h2⟩ h00
          · have htt : t' = t := hsum_cases t' t ⟨h1, h2⟩ ⟨ht1, ht2⟩
            subst htt; exact Fin.ext hmt
        · rintro rfl
          exact Or.inr ⟨t, rfl, ht1, ht2⟩
      have hsum1 : (∑ t' : Fin 54,
          if p₁ = (mix0Pair t').1 ∧ p₂ = (mix0Pair t').2 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single t]
        · simp [ht1, ht2]
        · intro t' _ hne
          have hnot : ¬ (p₁ = (mix0Pair t').1 ∧ p₂ = (mix0Pair t').2) := fun h ↦
            hne (hsum_cases t' t h ⟨ht1, ht2⟩)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ t) h
      change 6 * S.card = _
      rw [hS, hsum1, Finset.card_singleton]; simp [h00]
    · have hS : S = ∅ := by
        ext m
        rw [hmem m]
        simp only [Finset.notMem_empty, iff_false, not_or]
        exact ⟨fun h ↦ h00 h.2, fun ⟨t, _, h1, h2⟩ ↦ hex ⟨t, h1, h2⟩⟩
      have hsum0 : (∑ t : Fin 54, if p₁ = (mix0Pair t).1 ∧ p₂ = (mix0Pair t).2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          have hnot : ¬ (p₁ = (mix0Pair t).1 ∧ p₂ = (mix0Pair t).2) := fun h ↦ hex ⟨t, h.1, h.2⟩
          simp [hnot]
      change 6 * S.card = _
      rw [hS, hsum0, Finset.card_empty]; simp [h00]

/-- Exact summation identity for `Matrix.stackMult p₀ p₁ p₂` over `(p₁, p₂) : Fin 280 × Fin 280`. -/
theorem sum_stackMult_eq (p₀ : Fin 280) (F : Fin 280 → Fin 280 → ℕ) :
    (∑ p₁ : Fin 280, ∑ p₂ : Fin 280, stackMult p₀ p₁ p₂ * F p₁ p₂) =
      12 * F p₀ p₀ +
        6 * ∑ t : Fin 54,
          F (actPart (permOfIdx p₀) (mix0Pair t).1) (actPart (permOfIdx p₀) (mix0Pair t).2) := by
  have hg0 : actPart (permOfIdx p₀) 0 = p₀ := actPart_permOfIdx_zero p₀
  generalize permOfIdx p₀ = g at hg0 ⊢
  have h1 : (∑ p₁ : Fin 280, ∑ p₂ : Fin 280, stackMult p₀ p₁ p₂ * F p₁ p₂) =
      ∑ q₁ : Fin 280, ∑ q₂ : Fin 280,
        stackMult 0 q₁ q₂ * F (actPart g q₁) (actPart g q₂) := by
    refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun p₁ ↦ ?_
    refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun p₂ ↦ ?_
    simp only [actPartEquiv_symm_apply]
    have hp1 : actPart g (actPart g⁻¹ p₁) = p₁ := by
      rw [← actPart_mul, mul_inv_cancel, actPart_one]
    have hp2 : actPart g (actPart g⁻¹ p₂) = p₂ := by
      rw [← actPart_mul, mul_inv_cancel, actPart_one]
    have hs : stackMult p₀ p₁ p₂ = stackMult 0 (actPart g⁻¹ p₁) (actPart g⁻¹ p₂) := by
      rw [← stackMult_actPart g 0 (actPart g⁻¹ p₁) (actPart g⁻¹ p₂), hg0, hp1, hp2]
    rw [hs, hp1, hp2]
  rw [h1]
  simp_rw [stackMult_zero_eq, Nat.add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single (0 : Fin 280)]
    · rw [Finset.sum_eq_single (0 : Fin 280)]
      · simp [hg0]
      · intro q₂ _ hq₂; simp [hq₂]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro q₁ _ hq₁
      exact Finset.sum_eq_zero fun q₂ _ ↦ by simp [hq₁]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcomm2 : (∑ q₂ : Fin 280, ∑ q₁ : Fin 280, ∑ t : Fin 54,
        6 * (if q₁ = (mix0Pair t).1 ∧ q₂ = (mix0Pair t).2 then 1 else 0) *
          F (actPart g q₁) (actPart g q₂)) =
        ∑ t : Fin 54, ∑ q₂ : Fin 280, ∑ q₁ : Fin 280,
          6 * (if q₁ = (mix0Pair t).1 ∧ q₂ = (mix0Pair t).2 then 1 else 0) *
            F (actPart g q₁) (actPart g q₂) := by
      trans ∑ q₂ : Fin 280, ∑ t : Fin 54, ∑ q₁ : Fin 280,
          6 * (if q₁ = (mix0Pair t).1 ∧ q₂ = (mix0Pair t).2 then 1 else 0) *
            F (actPart g q₁) (actPart g q₂)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    rw [hcomm2]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single (mix0Pair t).2]
    · rw [Finset.sum_eq_single (mix0Pair t).1]
      · simp
      · intro q₁ _ hq₁; simp [hq₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q₂ _ hq₂
      exact Finset.sum_eq_zero fun q₁ _ ↦ by simp [hq₂]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `Matrix.stackMult p₀ p₁ p₂ = 6` implies `(p₁, p₂)` is an image of a unique `Matrix.mix0Pair t`
under `Matrix.permOfIdx p₀`, and in particular `p₂` is uniquely determined by `(p₀, p₁)`. -/
lemma stackMult_eq_six_iff (p₀ p₁ p₂ : Fin 280) :
    stackMult p₀ p₁ p₂ = 6 ↔
      ∃ t : Fin 54, p₁ = actPart (permOfIdx p₀) (mix0Pair t).1 ∧
        p₂ = actPart (permOfIdx p₀) (mix0Pair t).2 := by
  have hg0 : actPart (permOfIdx p₀) 0 = p₀ := actPart_permOfIdx_zero p₀
  generalize permOfIdx p₀ = g at hg0 ⊢
  have hs : stackMult p₀ p₁ p₂ = stackMult 0 (actPart g⁻¹ p₁) (actPart g⁻¹ p₂) := by
    rw [← stackMult_actPart g 0 (actPart g⁻¹ p₁) (actPart g⁻¹ p₂), hg0,
      ← actPart_mul, mul_inv_cancel, actPart_one, ← actPart_mul, mul_inv_cancel, actPart_one]
  rw [hs, stackMult_zero_eq]
  constructor
  · intro h
    by_cases h0 : actPart g⁻¹ p₁ = 0 ∧ actPart g⁻¹ p₂ = 0
    · simp only [h0, and_self, ↓reduceIte] at h
      omega
    · simp only [h0, ↓reduceIte, zero_add] at h
      have hpos : 0 < ∑ t : Fin 54,
          if actPart g⁻¹ p₁ = (mix0Pair t).1 ∧ actPart g⁻¹ p₂ = (mix0Pair t).2 then 1 else 0 := by
        omega
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hpair : actPart g⁻¹ p₁ = (mix0Pair t).1 ∧ actPart g⁻¹ p₂ = (mix0Pair t).2 := by
        by_contra hc; simp [hc] at ht
      refine ⟨t, ?_, ?_⟩
      · rw [← hpair.1, ← actPart_mul, mul_inv_cancel, actPart_one]
      · rw [← hpair.2, ← actPart_mul, mul_inv_cancel, actPart_one]
  · rintro ⟨t, rfl, rfl⟩
    have h1 : actPart g⁻¹ (actPart g (mix0Pair t).1) = (mix0Pair t).1 := by
      rw [← actPart_mul, inv_mul_cancel, actPart_one]
    have h2 : actPart g⁻¹ (actPart g (mix0Pair t).2) = (mix0Pair t).2 := by
      rw [← actPart_mul, inv_mul_cancel, actPart_one]
    rw [h1, h2]
    have hne : ¬ ((mix0Pair t).1 = 0 ∧ (mix0Pair t).2 = 0) := fun h ↦ (mix0Pair_ne t).1 h.1
    simp only [hne, ↓reduceIte, zero_add]
    have hsum1 : (∑ t' : Fin 54,
        if (mix0Pair t).1 = (mix0Pair t').1 ∧ (mix0Pair t).2 = (mix0Pair t').2
        then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne'
        have hn : ¬ ((mix0Pair t).1 = (mix0Pair t').1 ∧ (mix0Pair t).2 = (mix0Pair t').2) :=
          fun h ↦ hne' (mix0Pair_fst_strictMono.injective h.1.symm)
        simp [hn]
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [hsum1]

/-- Uniqueness of the third partition in a mixed stack: `(p₀, p₁)` uniquely determines `p₂`. -/
lemma stackMult_unique_third {p₀ p₁ p₂ p₂' : Fin 280}
    (h1 : stackMult p₀ p₁ p₂ = 6) (h2 : stackMult p₀ p₁ p₂' = 6) : p₂ = p₂' := by
  obtain ⟨t₁, ht1a, ht1b⟩ := (stackMult_eq_six_iff p₀ p₁ p₂).mp h1
  obtain ⟨t₂, ht2a, ht2b⟩ := (stackMult_eq_six_iff p₀ p₁ p₂').mp h2
  generalize permOfIdx p₀ = g at ht1a ht1b ht2a ht2b
  have hfst : (mix0Pair t₁).1 = (mix0Pair t₂).1 :=
    (actPartEquiv g).injective (by simp only [actPartEquiv_apply]; exact ht1a.symm.trans ht2a)
  have ht : t₁ = t₂ := mix0Pair_fst_strictMono.injective hfst
  rw [ht1b, ht2b, ht]

/-- First coordinate value of `Matrix.mix0Pair`. -/
@[simp]
lemma mix0Pair_fst_val (t : Fin 54) : (mix0Pair t).1.val = mix0P1 t.val :=
  rfl

/-- Second coordinate value of `Matrix.mix0Pair`. -/
@[simp]
lemma mix0Pair_snd_val (t : Fin 54) : (mix0Pair t).2.val = mix0P2 t.val :=
  rfl

/-- Unfolding lemma for `Matrix.permOfIdx`. -/
lemma permOfIdx_eq_perm9OfCode (p : Fin 280) : permOfIdx p = perm9OfCode (permOfIdxCode p.val) :=
  rfl

end TransitivityAndStackMult

end Matrix
