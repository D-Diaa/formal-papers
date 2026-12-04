module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted Binary Expansion of Bounded Integer Variables

Reusable mixed-integer presolve infrastructure for binarizing bounded integer variables
`z ∈ [ℓ, u] ∩ ℤ` via shifted positional binary expansions `ℓ + ∑_{p=0}^{m-1} 2^p bx_p` of minimal
logarithmic bit-width `m = ⌈log₂(u - ℓ + 1)⌉`.

## Main declarations

- **Interval cardinality and logarithmic bit-width**: `PaperLib.Optimization.intIntervalLen`,
  `PaperLib.Optimization.intIntervalLen_eq_zero_of_lt`, `PaperLib.Optimization.intIntervalLen_pos`,
  `PaperLib.Optimization.intIntervalLen_cast`,
  `PaperLib.Optimization.card_Icc_int_eq_intIntervalLen`, `PaperLib.Optimization.intBitWidth`,
  `PaperLib.Optimization.intBitWidth_self`,
  `PaperLib.Optimization.intIntervalLen_le_two_pow_intBitWidth`,
  `PaperLib.Optimization.two_pow_pred_lt_intIntervalLen`.
- **Unshifted and shifted positional binary decoding and encoding**:
  `PaperLib.Optimization.unshiftedBinaryDecodeNat`,
  `PaperLib.Optimization.unshiftedBinaryDecodeReal`,
  `PaperLib.Optimization.unshiftedBinaryDecodeReal_nonneg`,
  `PaperLib.Optimization.unshiftedBinaryDecodeReal_le_two_pow_sub_one`,
  `PaperLib.Optimization.shiftedBinaryDecodeReal`,
  `PaperLib.Optimization.shiftedBinaryDecodeReal_zero`,
  `PaperLib.Optimization.shiftedBinaryEncode`,
  `PaperLib.Optimization.isBinaryVec_shiftedBinaryEncode`.
- **Bijection, uniqueness, and bundled equivalence**:
  `PaperLib.Optimization.shiftedBinaryDecodeReal_encode_of_lt`,
  `PaperLib.Optimization.shiftedBinaryDecodeReal_encode`,
  `PaperLib.Optimization.exists_int_eq_shiftedBinaryDecodeReal`,
  `PaperLib.Optimization.shiftedBinaryEncode_decode`,
  `PaperLib.Optimization.shiftedBinaryDecodeReal_injective_of_isBinaryVec`,
  `PaperLib.Optimization.existsUnique_int_mem_Icc_of_isBinaryVec_decode_le`,
  `PaperLib.Optimization.shiftedBinaryEquivIcc`,
  `PaperLib.Optimization.shiftedBinaryEquivIcc_coe_apply`,
  `PaperLib.Optimization.shiftedBinaryEquivIcc_symm_apply`.
- **Power-of-two exactness and sharpness witnesses**:
  `PaperLib.Optimization.forall_isBinaryVec_shiftedBinaryDecodeReal_le_iff`,
  `PaperLib.Optimization.exists_isBinaryVec_shiftedBinaryDecodeReal_gt_two`,
  `PaperLib.Optimization.not_exists_isBinaryVec_unshifted_mem_four_five`.
-/

public section

open Optimization

namespace PaperLib.Optimization

/-! ### Integer interval cardinality and logarithmic bit-width -/

/-- Number of integers in `[ℓ, u] ∩ ℤ`, equal to `0` when `u < ℓ`. -/
def intIntervalLen (ℓ u : ℤ) : ℕ := (u - ℓ + 1).toNat

lemma intIntervalLen_def (ℓ u : ℤ) :
    intIntervalLen ℓ u = if ℓ ≤ u then (u - ℓ + 1).natAbs else 0 := by
  rw [intIntervalLen]
  split_ifs <;> omega

@[simp, grind =]
theorem intIntervalLen_eq_zero_of_lt {ℓ u : ℤ} (h : u < ℓ) : intIntervalLen ℓ u = 0 := by
  rw [intIntervalLen]
  omega

/-- When `ℓ ≤ u`, the integer interval `[ℓ, u] ∩ ℤ` has positive length. -/
theorem intIntervalLen_pos {ℓ u : ℤ} (h : ℓ ≤ u) : 0 < intIntervalLen ℓ u := by
  rw [intIntervalLen]
  omega

/-- When `ℓ ≤ u`, casting `intIntervalLen ℓ u` to `ℤ` yields `u - ℓ + 1`. -/
theorem intIntervalLen_cast {ℓ u : ℤ} (h : ℓ ≤ u) :
    (intIntervalLen ℓ u : ℤ) = u - ℓ + 1 := by
  rw [intIntervalLen]
  omega

/-- When `ℓ ≤ u`, the finite interval `Finset.Icc ℓ u` has cardinality `intIntervalLen ℓ u`. -/
theorem card_Icc_int_eq_intIntervalLen {ℓ u : ℤ} (h : ℓ ≤ u) :
    (Finset.Icc ℓ u).card = intIntervalLen ℓ u := by
  apply Nat.cast_injective (R := ℤ)
  rw [intIntervalLen_cast h, Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
  ring

/-- Minimal binary bit-width `⌈log₂(intIntervalLen ℓ u)⌉` for encoding `[ℓ, u] ∩ ℤ`. -/
def intBitWidth (ℓ u : ℤ) : ℕ := Nat.clog 2 (intIntervalLen ℓ u)

lemma intBitWidth_def (ℓ u : ℤ) : intBitWidth ℓ u = Nat.clog 2 (intIntervalLen ℓ u) := by
  rw [intBitWidth]

@[simp, grind =]
theorem intBitWidth_self (ℓ : ℤ) : intBitWidth ℓ ℓ = 0 := by
  simp [intBitWidth, intIntervalLen]

/-- The integer interval length `intIntervalLen ℓ u` never exceeds `2 ^ intBitWidth ℓ u`. -/
theorem intIntervalLen_le_two_pow_intBitWidth (ℓ u : ℤ) :
    intIntervalLen ℓ u ≤ 2 ^ intBitWidth ℓ u :=
  Nat.le_pow_clog Nat.one_lt_two (intIntervalLen ℓ u)

/-- Whenever `1 ≤ intBitWidth ℓ u`, `2 ^ (intBitWidth ℓ u - 1)` is strictly smaller than
`intIntervalLen ℓ u` (minimality of the logarithmic bit-width). -/
theorem two_pow_pred_lt_intIntervalLen {ℓ u : ℤ} (h : 1 ≤ intBitWidth ℓ u) :
    2 ^ (intBitWidth ℓ u - 1) < intIntervalLen ℓ u :=
  Nat.pow_lt_of_lt_clog (by rw [← intBitWidth_def]; omega)

/-! ### Positional binary decoding and encoding -/

/-- Unshifted natural-number positional decoding `∑ p : Fin m, bits p * 2 ^ (p : ℕ)`. -/
def unshiftedBinaryDecodeNat {m : ℕ} (bits : Fin m → ℕ) : ℕ :=
  ∑ p : Fin m, bits p * 2 ^ (p : ℕ)

lemma unshiftedBinaryDecodeNat_def {m : ℕ} (bits : Fin m → ℕ) :
    unshiftedBinaryDecodeNat bits = ∑ p : Fin m, bits p * 2 ^ (p : ℕ) := by
  rw [unshiftedBinaryDecodeNat]

@[simp, grind =]
lemma unshiftedBinaryDecodeNat_apply {m : ℕ} (bits : Fin m → ℕ) :
    unshiftedBinaryDecodeNat bits = ∑ p : Fin m, bits p * 2 ^ (p : ℕ) := by
  rw [unshiftedBinaryDecodeNat]

/-- Unshifted real positional decoding `∑ p : Fin m, bx p * 2 ^ (p : ℕ)`. -/
def unshiftedBinaryDecodeReal {m : ℕ} (bx : Fin m → ℝ) : ℝ :=
  ∑ p : Fin m, bx p * (2 : ℝ) ^ (p : ℕ)

lemma unshiftedBinaryDecodeReal_def {m : ℕ} (bx : Fin m → ℝ) :
    unshiftedBinaryDecodeReal bx = ∑ p : Fin m, bx p * (2 : ℝ) ^ (p : ℕ) := by
  rw [unshiftedBinaryDecodeReal]

@[simp, grind =]
lemma unshiftedBinaryDecodeReal_apply {m : ℕ} (bx : Fin m → ℝ) :
    unshiftedBinaryDecodeReal bx = ∑ p : Fin m, bx p * (2 : ℝ) ^ (p : ℕ) := by
  rw [unshiftedBinaryDecodeReal]

private lemma sum_two_pow_fin (m : ℕ) :
    (∑ p : Fin m, (2 : ℝ) ^ (p : ℕ)) = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Every binary vector has nonnegative unshifted binary decoding. -/
theorem unshiftedBinaryDecodeReal_nonneg {m : ℕ} {bx : Fin m → ℝ} (hbin : IsBinaryVec bx) :
    0 ≤ unshiftedBinaryDecodeReal bx := by
  rw [unshiftedBinaryDecodeReal_def]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hbin p).nonneg (by positivity)

/-- Every `m`-bit binary vector has unshifted binary decoding at most `2 ^ m - 1`. -/
theorem unshiftedBinaryDecodeReal_le_two_pow_sub_one {m : ℕ} {bx : Fin m → ℝ}
    (hbin : IsBinaryVec bx) : unshiftedBinaryDecodeReal bx ≤ (2 : ℝ) ^ m - 1 := by
  rw [unshiftedBinaryDecodeReal_def, ← sum_two_pow_fin m]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hbin p).le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (p : ℕ))

/-- Lower-bound-shifted real positional decoding `(ℓ : ℝ) + ∑ p : Fin m, bx p * 2 ^ (p : ℕ)`. -/
def shiftedBinaryDecodeReal (ℓ : ℤ) {m : ℕ} (bx : Fin m → ℝ) : ℝ :=
  (ℓ : ℝ) + unshiftedBinaryDecodeReal bx

lemma shiftedBinaryDecodeReal_def (ℓ : ℤ) {m : ℕ} (bx : Fin m → ℝ) :
    shiftedBinaryDecodeReal ℓ bx = (ℓ : ℝ) + unshiftedBinaryDecodeReal bx := by
  rw [shiftedBinaryDecodeReal]

@[simp, grind =]
lemma shiftedBinaryDecodeReal_apply (ℓ : ℤ) {m : ℕ} (bx : Fin m → ℝ) :
    shiftedBinaryDecodeReal ℓ bx = (ℓ : ℝ) + unshiftedBinaryDecodeReal bx := by
  rw [shiftedBinaryDecodeReal]

@[simp]
lemma shiftedBinaryDecodeReal_zero {m : ℕ} :
    shiftedBinaryDecodeReal 0 = (unshiftedBinaryDecodeReal : (Fin m → ℝ) → ℝ) := by
  ext bx
  simp

/-- Binary encoding of `z - ℓ` into `m` bits over `ℝ`, extracting bit `p` of `(z - ℓ).toNat`. -/
def shiftedBinaryEncode (ℓ : ℤ) (m : ℕ) (z : ℤ) (p : Fin m) : ℝ :=
  (((z - ℓ).toNat / 2 ^ (p : ℕ)) % 2 : ℕ)

lemma shiftedBinaryEncode_def (ℓ : ℤ) (m : ℕ) (z : ℤ) :
    shiftedBinaryEncode ℓ m z = fun p : Fin m ↦
      if ℓ ≤ z then ((((z - ℓ).natAbs / 2 ^ (p : ℕ)) % 2 : ℕ) : ℝ) else 0 := by
  ext p
  rw [shiftedBinaryEncode]
  split_ifs with h
  · have hEq : (z - ℓ).toNat = (z - ℓ).natAbs := by omega
    rw [hEq]
  · have hZero : (z - ℓ).toNat = 0 := by omega
    simp [hZero]

@[simp, grind =]
lemma shiftedBinaryEncode_apply (ℓ : ℤ) (m : ℕ) (z : ℤ) (p : Fin m) :
    shiftedBinaryEncode ℓ m z p =
      if ℓ ≤ z then ((((z - ℓ).natAbs / 2 ^ (p : ℕ)) % 2 : ℕ) : ℝ) else 0 :=
  congr_fun (shiftedBinaryEncode_def ℓ m z) p

/-! ### Core bijection, uniqueness, and bundled equivalence -/

/-- `shiftedBinaryEncode ℓ m z` is always a `{0, 1}`-valued vector. -/
theorem isBinaryVec_shiftedBinaryEncode (ℓ : ℤ) (m : ℕ) (z : ℤ) :
    IsBinaryVec (shiftedBinaryEncode ℓ m z) := by
  intro p
  rw [shiftedBinaryEncode, isBinary_iff]
  rcases Nat.mod_two_eq_zero_or_one ((z - ℓ).toNat / 2 ^ (p : ℕ)) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma sum_mod_div_two_pow (n m : ℕ) :
    (∑ p : Fin m, ((n / 2 ^ (p : ℕ)) % 2) * 2 ^ (p : ℕ)) = n % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hk : 0 < 2 ^ m := by positivity
    have hdiv := Nat.div_add_mod n (2 ^ m)
    have hq := Nat.div_add_mod (n / 2 ^ m) 2
    have hmod_lt : n % 2 ^ m < 2 ^ m := Nat.mod_lt n hk
    have hbit_lt : (n / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hlt : n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m < 2 ^ (m + 1) := by
      rw [Nat.pow_succ]
      nlinarith
    have hn_eq :
        n = n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m + ((n / 2 ^ m) / 2) * 2 ^ (m + 1) := by
      rw [Nat.pow_succ]
      nlinarith
    conv_rhs => rw [hn_eq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Whenever `ℓ ≤ z` and `z - ℓ < 2 ^ m`, shifted binary decoding left-inverts
`shiftedBinaryEncode ℓ m z`. -/
theorem shiftedBinaryDecodeReal_encode_of_lt {ℓ z : ℤ} {m : ℕ}
    (hℓ : ℓ ≤ z) (hlt : z - ℓ < (2 : ℤ) ^ m) :
    shiftedBinaryDecodeReal ℓ (shiftedBinaryEncode ℓ m z) = (z : ℝ) := by
  rw [shiftedBinaryDecodeReal_def, unshiftedBinaryDecodeReal_def]
  have hn_cast : (((z - ℓ).toNat : ℤ)) = z - ℓ := Int.toNat_of_nonneg (sub_nonneg.mpr hℓ)
  have hn_lt : (z - ℓ).toNat < 2 ^ m := by
    have hlt' : (((z - ℓ).toNat : ℤ)) < ((2 ^ m : ℕ) : ℤ) := by
      rw [hn_cast]
      simpa using hlt
    exact Int.ofNat_lt.mp hlt'
  have hsum_real :
      (∑ p : Fin m, shiftedBinaryEncode ℓ m z p * (2 : ℝ) ^ (p : ℕ)) =
        (((z - ℓ).toNat : ℕ) : ℝ) := by
    simp only [shiftedBinaryEncode]
    norm_cast
    rw [sum_mod_div_two_pow, Nat.mod_eq_of_lt hn_lt]
  rw [hsum_real]
  have hreal : (((z - ℓ).toNat : ℕ) : ℝ) = (z : ℝ) - (ℓ : ℝ) := by
    calc (((z - ℓ).toNat : ℕ) : ℝ)
      _ = (((z - ℓ).toNat : ℤ) : ℝ) := by norm_cast
      _ = ((z - ℓ : ℤ) : ℝ) := by rw [hn_cast]
      _ = (z : ℝ) - (ℓ : ℝ) := by push_cast; rfl
  linarith

/-- For every integer `z ∈ [ℓ, u]`, shifted binary decoding at bit-width `intBitWidth ℓ u`
recovers `z`. -/
theorem shiftedBinaryDecodeReal_encode {ℓ u z : ℤ} (hℓ : ℓ ≤ z) (hu : z ≤ u) :
    shiftedBinaryDecodeReal ℓ (shiftedBinaryEncode ℓ (intBitWidth ℓ u) z) = (z : ℝ) := by
  refine shiftedBinaryDecodeReal_encode_of_lt hℓ ?_
  have hlen : (intIntervalLen ℓ u : ℤ) = u - ℓ + 1 := intIntervalLen_cast (hℓ.trans hu)
  have hpow : (intIntervalLen ℓ u : ℤ) ≤ (2 : ℤ) ^ intBitWidth ℓ u := by
    exact_mod_cast intIntervalLen_le_two_pow_intBitWidth ℓ u
  linarith

private lemma unshiftedBinaryDecodeNat_lt_two_pow {m : ℕ} {bits : Fin m → ℕ}
    (hbits : ∀ p, bits p ≤ 1) : unshiftedBinaryDecodeNat bits < 2 ^ m := by
  induction m with
  | zero => simp [unshiftedBinaryDecodeNat]
  | succ m ih =>
    rw [unshiftedBinaryDecodeNat, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev :
        (∑ x : Fin m, bits x.castSucc * 2 ^ (x : ℕ)) < 2 ^ m :=
      ih (fun x ↦ hbits x.castSucc)
    have hlast : bits (Fin.last m) * 2 ^ m ≤ 1 * 2 ^ m :=
      Nat.mul_le_mul_right (2 ^ m) (hbits (Fin.last m))
    rw [Nat.pow_succ]
    omega

private lemma div_two_pow_mod_two_unshiftedBinaryDecodeNat {m : ℕ} {bits : Fin m → ℕ}
    (hbits : ∀ p, bits p ≤ 1) (p : Fin m) :
    (unshiftedBinaryDecodeNat bits / 2 ^ (p : ℕ)) % 2 = bits p := by
  induction m with
  | zero => exact p.elim0
  | succ m ih =>
    rw [unshiftedBinaryDecodeNat, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set S : ℕ := ∑ q : Fin m, bits q.castSucc * 2 ^ (q : ℕ)
    have hS : S < 2 ^ m := unshiftedBinaryDecodeNat_lt_two_pow (fun q ↦ hbits q.castSucc)
    refine Fin.lastCases ?_ (fun q ↦ ?_) p
    · simp only [Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ m), Nat.div_eq_of_lt hS, zero_add]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hbits (Fin.last m)))
    · simp only [Fin.val_castSucc]
      have hq_lt : (q : ℕ) < m := q.isLt
      have hpow_split : 2 ^ m = 2 * 2 ^ (m - 1 - (q : ℕ)) * 2 ^ (q : ℕ) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]
        congr 1
        omega
      have hterm :
          bits (Fin.last m) * 2 ^ m =
            (bits (Fin.last m) * 2 ^ (m - 1 - (q : ℕ)) * 2) * 2 ^ (q : ℕ) := by
        rw [hpow_split]
        ring
      rw [hterm, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (q : ℕ)),
        Nat.add_mul_mod_self_right]
      exact ih (fun r ↦ hbits r.castSucc) q

private lemma exists_nat_bits_of_isBinaryVec {m : ℕ} {bx : Fin m → ℝ}
    (hbin : IsBinaryVec bx) :
    ∃ bits : Fin m → ℕ,
      (∀ p, bits p ≤ 1) ∧
      (∀ p, ((bits p : ℕ) : ℝ) = bx p) ∧
      unshiftedBinaryDecodeReal bx = (unshiftedBinaryDecodeNat bits : ℝ) := by
  classical
  let bits : Fin m → ℕ := fun p ↦ if bx p = 0 then 0 else 1
  have hbits_le : ∀ p, bits p ≤ 1 := by
    intro p
    dsimp only [bits]
    split_ifs <;> omega
  have hbits_cast : ∀ p, ((bits p : ℕ) : ℝ) = bx p := by
    intro p
    dsimp only [bits]
    rcases hbin p with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨bits, hbits_le, hbits_cast, ?_⟩
  rw [unshiftedBinaryDecodeReal_def, unshiftedBinaryDecodeNat_def]
  push_cast
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hbits_cast p]

/-- Every `m`-bit binary vector decodes under `shiftedBinaryDecodeReal ℓ` to an integer
`z ∈ [ℓ, ℓ + 2^m - 1]`. -/
theorem exists_int_eq_shiftedBinaryDecodeReal {ℓ : ℤ} {m : ℕ} {bx : Fin m → ℝ}
    (hbin : IsBinaryVec bx) :
    ∃ z : ℤ, ℓ ≤ z ∧ z ≤ ℓ + (2 : ℤ) ^ m - 1 ∧ shiftedBinaryDecodeReal ℓ bx = (z : ℝ) := by
  obtain ⟨bits, hbits_le, -, hdecode_eq⟩ := exists_nat_bits_of_isBinaryVec hbin
  have hlt : unshiftedBinaryDecodeNat bits < 2 ^ m := unshiftedBinaryDecodeNat_lt_two_pow hbits_le
  refine ⟨ℓ + (unshiftedBinaryDecodeNat bits : ℤ), by omega, ?_, ?_⟩
  · have hlt_int : (unshiftedBinaryDecodeNat bits : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast hlt
    omega
  · rw [shiftedBinaryDecodeReal_def, hdecode_eq]
    push_cast
    ring

/-- If a binary vector `bx` decodes to the integer `z`, then `shiftedBinaryEncode ℓ m z = bx`. -/
theorem shiftedBinaryEncode_decode {ℓ : ℤ} {m : ℕ} {bx : Fin m → ℝ}
    (hbin : IsBinaryVec bx) {z : ℤ} (hz : shiftedBinaryDecodeReal ℓ bx = (z : ℝ)) :
    shiftedBinaryEncode ℓ m z = bx := by
  obtain ⟨bits, hbits_le, hbits_cast, hdecode_eq⟩ := exists_nat_bits_of_isBinaryVec hbin
  have hz_eq : z = ℓ + (unshiftedBinaryDecodeNat bits : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    rw [← hz, shiftedBinaryDecodeReal_def, hdecode_eq]
    push_cast
    ring
  have htoNat : (z - ℓ).toNat = unshiftedBinaryDecodeNat bits := by omega
  ext p
  rw [shiftedBinaryEncode, htoNat,
    div_two_pow_mod_two_unshiftedBinaryDecodeNat hbits_le p, hbits_cast p]

/-- `shiftedBinaryDecodeReal ℓ` is injective on `{0, 1}`-valued vectors of length `m`. -/
theorem shiftedBinaryDecodeReal_injective_of_isBinaryVec {ℓ : ℤ} {m : ℕ}
    {bx₁ bx₂ : Fin m → ℝ} (h₁ : IsBinaryVec bx₁) (h₂ : IsBinaryVec bx₂)
    (heq : shiftedBinaryDecodeReal ℓ bx₁ = shiftedBinaryDecodeReal ℓ bx₂) : bx₁ = bx₂ := by
  obtain ⟨z, -, -, hz₁⟩ := exists_int_eq_shiftedBinaryDecodeReal (ℓ := ℓ) h₁
  have hz₂ : shiftedBinaryDecodeReal ℓ bx₂ = (z : ℝ) := heq.symm.trans hz₁
  rw [← shiftedBinaryEncode_decode h₁ hz₁, shiftedBinaryEncode_decode h₂ hz₂]

/-- Every binary vector `bx` satisfying `shiftedBinaryDecodeReal ℓ bx ≤ u` decodes to a unique
integer `z ∈ [ℓ, u]`. -/
theorem existsUnique_int_mem_Icc_of_isBinaryVec_decode_le {ℓ u : ℤ} {m : ℕ}
    {bx : Fin m → ℝ} (hbin : IsBinaryVec bx) (hle : shiftedBinaryDecodeReal ℓ bx ≤ (u : ℝ)) :
    ∃! z : ℤ, (ℓ ≤ z ∧ z ≤ u) ∧ shiftedBinaryDecodeReal ℓ bx = (z : ℝ) := by
  obtain ⟨z, hℓz, -, hz⟩ := exists_int_eq_shiftedBinaryDecodeReal (ℓ := ℓ) hbin
  have hzu : z ≤ u := Int.cast_le (R := ℝ).mp (hz ▸ hle)
  refine ⟨z, ⟨⟨hℓz, hzu⟩, hz⟩, fun z' ⟨_, hz'⟩ ↦ ?_⟩
  exact Int.cast_injective (α := ℝ) (hz'.symm.trans hz)

/-- Explicit bijection between binary vectors of length `intBitWidth ℓ u` satisfying the upper
bound `shiftedBinaryDecodeReal ℓ bx ≤ u` and integers `z ∈ [ℓ, u]`. -/
noncomputable def shiftedBinaryEquivIcc {ℓ u : ℤ} (h : ℓ ≤ u) :
    {bx : Fin (intBitWidth ℓ u) → ℝ // IsBinaryVec bx ∧ shiftedBinaryDecodeReal ℓ bx ≤ (u : ℝ)} ≃
      {z : ℤ // ℓ ≤ z ∧ z ≤ u} where
  toFun bx :=
    ⟨Classical.choose (existsUnique_int_mem_Icc_of_isBinaryVec_decode_le bx.2.1 bx.2.2).exists,
      (Classical.choose_spec
        (existsUnique_int_mem_Icc_of_isBinaryVec_decode_le bx.2.1 bx.2.2).exists).1⟩
  invFun z :=
    ⟨shiftedBinaryEncode ℓ (intBitWidth ℓ u) z.1,
      isBinaryVec_shiftedBinaryEncode ℓ (intBitWidth ℓ u) z.1, by
        have hlt : z.1 - ℓ < (2 : ℤ) ^ intBitWidth ℓ u := by
          have hlen : (intIntervalLen ℓ u : ℤ) = u - ℓ + 1 := intIntervalLen_cast h
          have hpow : (intIntervalLen ℓ u : ℤ) ≤ (2 : ℤ) ^ intBitWidth ℓ u := by
            exact_mod_cast intIntervalLen_le_two_pow_intBitWidth ℓ u
          have hzu : z.1 ≤ u := z.2.2
          linarith
        rw [shiftedBinaryDecodeReal_encode_of_lt z.2.1 hlt]
        exact_mod_cast z.2.2⟩
  left_inv bx := by
    ext p
    have hspec :=
      (Classical.choose_spec
        (existsUnique_int_mem_Icc_of_isBinaryVec_decode_le bx.2.1 bx.2.2).exists).2
    exact congr_fun (shiftedBinaryEncode_decode bx.2.1 hspec) p
  right_inv z := by
    ext
    apply Int.cast_injective (α := ℝ)
    dsimp only
    generalize_proofs pf
    exact (Classical.choose_spec pf).2.symm.trans (shiftedBinaryDecodeReal_encode z.2.1 z.2.2)

@[simp, grind =]
theorem shiftedBinaryEquivIcc_coe_apply {ℓ u : ℤ} (h : ℓ ≤ u)
    (bx : {bx : Fin (intBitWidth ℓ u) → ℝ //
      IsBinaryVec bx ∧ shiftedBinaryDecodeReal ℓ bx ≤ (u : ℝ)}) :
    ((shiftedBinaryEquivIcc h bx).val : ℝ) = shiftedBinaryDecodeReal ℓ bx.val :=
  (Classical.choose_spec
    (existsUnique_int_mem_Icc_of_isBinaryVec_decode_le bx.2.1 bx.2.2).exists).2.symm

@[simp, grind =]
theorem shiftedBinaryEquivIcc_symm_apply {ℓ u : ℤ} (h : ℓ ≤ u)
    (z : {z : ℤ // ℓ ≤ z ∧ z ≤ u}) :
    ((shiftedBinaryEquivIcc h).symm z).val =
      shiftedBinaryEncode ℓ (intBitWidth ℓ u) z.val := by
  rw [shiftedBinaryEquivIcc]
  rfl

/-! ### Power-of-two exactness criterion and sharpness witnesses -/

/-- For `ℓ ≤ u`, every binary vector of length `intBitWidth ℓ u` satisfies
`shiftedBinaryDecodeReal ℓ bx ≤ u` automatically (without an explicit upper-bound inequality) if
and only if `intIntervalLen ℓ u` is an exact power of two `2 ^ intBitWidth ℓ u`. -/
theorem forall_isBinaryVec_shiftedBinaryDecodeReal_le_iff {ℓ u : ℤ} (h : ℓ ≤ u) :
    (∀ bx : Fin (intBitWidth ℓ u) → ℝ, IsBinaryVec bx → shiftedBinaryDecodeReal ℓ bx ≤ (u : ℝ)) ↔
      intIntervalLen ℓ u = 2 ^ intBitWidth ℓ u := by
  have hcast : (intIntervalLen ℓ u : ℝ) = (u : ℝ) - (ℓ : ℝ) + 1 := by
    have hℤ := intIntervalLen_cast h
    exact_mod_cast hℤ
  refine ⟨fun hall ↦ ?_, fun hpow bx hbin ↦ ?_⟩
  · have hone := hall 1 isBinaryVec_one
    have hsum : shiftedBinaryDecodeReal ℓ (1 : Fin (intBitWidth ℓ u) → ℝ) =
        (ℓ : ℝ) + ((2 : ℝ) ^ intBitWidth ℓ u - 1) := by
      rw [shiftedBinaryDecodeReal_def, unshiftedBinaryDecodeReal_def, ← sum_two_pow_fin]
      simp
    have hge_real : ((2 ^ intBitWidth ℓ u : ℕ) : ℝ) ≤ (intIntervalLen ℓ u : ℝ) := by
      push_cast
      linarith
    have hge : 2 ^ intBitWidth ℓ u ≤ intIntervalLen ℓ u := Nat.cast_le.mp hge_real
    exact le_antisymm (intIntervalLen_le_two_pow_intBitWidth ℓ u) hge
  · have hle := unshiftedBinaryDecodeReal_le_two_pow_sub_one hbin
    have hpow_real : ((2 : ℝ) ^ intBitWidth ℓ u) = (intIntervalLen ℓ u : ℝ) := by
      have : ((2 ^ intBitWidth ℓ u : ℕ) : ℝ) = (intIntervalLen ℓ u : ℝ) := by rw [hpow]
      simpa using this
    rw [shiftedBinaryDecodeReal_def]
    linarith

/-- Non-power-of-two sharpness witness on `[0, 2]`: since `intIntervalLen 0 2 = 3` requires
`intBitWidth 0 2 = 2` bits, the all-ones binary vector decodes to `3 > 2`, demonstrating that the
explicit upper-bound constraint `shiftedBinaryDecodeReal ℓ bx ≤ u` cannot be omitted in general. -/
theorem exists_isBinaryVec_shiftedBinaryDecodeReal_gt_two :
    ∃ bx : Fin (intBitWidth 0 2) → ℝ, IsBinaryVec bx ∧ (2 : ℝ) < shiftedBinaryDecodeReal 0 bx := by
  refine ⟨1, isBinaryVec_one, ?_⟩
  have hbw : intBitWidth 0 2 = 2 := by rw [intBitWidth, intIntervalLen]; decide
  have hsum : shiftedBinaryDecodeReal 0 (1 : Fin (intBitWidth 0 2) → ℝ) =
      (2 : ℝ) ^ intBitWidth 0 2 - 1 := by
    rw [shiftedBinaryDecodeReal_zero, unshiftedBinaryDecodeReal_def, ← sum_two_pow_fin]
    simp
  have hpow : (2 : ℝ) ^ intBitWidth 0 2 - 1 = 3 := by
    rw [hbw]
    norm_num
  linarith

/-- Shift-necessity witness on `[4, 5]`: although `intBitWidth 4 5 = 1` bit suffices for the
shifted binary expansion `4 + bx₀ ∈ {4, 5}`, no binary vector of length `intBitWidth 4 5` has
unshifted binary decoding in `[4, 5]`. -/
theorem not_exists_isBinaryVec_unshifted_mem_four_five :
    ¬ ∃ bx : Fin (intBitWidth 4 5) → ℝ,
      IsBinaryVec bx ∧ (4 : ℝ) ≤ unshiftedBinaryDecodeReal bx ∧
        unshiftedBinaryDecodeReal bx ≤ 5 := by
  rintro ⟨bx, hbin, h4, -⟩
  have hle := unshiftedBinaryDecodeReal_le_two_pow_sub_one hbin
  have hbw : intBitWidth 4 5 = 1 := by rw [intBitWidth, intIntervalLen]; decide
  have hpow : (2 : ℝ) ^ intBitWidth 4 5 - 1 = 1 := by
    rw [hbw]
    norm_num
  linarith

end PaperLib.Optimization
