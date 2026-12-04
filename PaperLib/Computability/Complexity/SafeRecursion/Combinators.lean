module

public import PaperLib.Computability.Complexity.SafeRecursion.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Combinators, Polynomial Bit-Length Clocks, and Fixed-Width Tuple Packing for Safe Recursion

This module develops reusable programming combinators inside the Bellantoni–Cook safe-normal
function algebra `Computability.BellantoniCook`, proved entirely under standard Lean axioms.

## Main declarations

- **Constants, conditionals, and finite dispatch**:
  `Computability.BellantoniCook.constNat`, `Computability.BellantoniCook.iteZero`,
  `Computability.BellantoniCook.eqConst`, `Computability.BellantoniCook.caseFin`.
- **Bit-length polynomial clocks**:
  `Computability.bcPad`, `Computability.bcSmash`,
  `Computability.BellantoniCook.bcPad`, `Computability.BellantoniCook.comp_bcPad`,
  `Computability.BellantoniCook.bcSmash`, `Computability.BellantoniCook.comp_bcSmash`,
  `Computability.BellantoniCook.exists_bitLength_poly_clock`.
- **Fixed-width bit operations and tuple packing**:
  `Computability.bcShiftRight`, `Computability.bcGetBit`, `Computability.bitRev`,
  `Computability.bcRevMerge`, `Computability.bcPack2`, `Computability.bcFst`,
  `Computability.bcSnd`, `Computability.bcPackFin`, `Computability.bcUnpackFin`, together with
  their inversion theorems and `Computability.BellantoniCook` closures.
- **Constant-bit arithmetic and bounded normal iteration**:
  `Computability.BellantoniCook.comp_divTwoPow`, `Computability.BellantoniCook.comp_modTwoPow`,
  `Computability.BellantoniCook.comp_mulTwoPowAdd`, `Computability.BellantoniCook.iterNormal`.
-/

public section

namespace Computability

/-! ### Private Arithmetic and Iteration Helpers -/

private lemma size_div_two_add_one {x : ℕ} (hx : x ≠ 0) : (x / 2).size + 1 = x.size := by
  have hpos : 0 < x.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hx)
  have hle1 : x.size ≤ (x / 2).size + 1 := by
    rw [Nat.size_le, pow_succ']
    have h : x / 2 < 2 ^ (x / 2).size := Nat.size_le.mp le_rfl
    omega
  have hle2 : (x / 2).size ≤ x.size - 1 := by
    rw [Nat.size_le]
    have h : x < 2 ^ x.size := Nat.size_le.mp le_rfl
    have hpow : 2 ^ x.size = 2 * 2 ^ (x.size - 1) := by
      conv_lhs => rw [show x.size = (x.size - 1) + 1 by omega, pow_succ']
    omega
  omega

private lemma size_bcSucc_true (y : ℕ) : (bcSucc true y).size = y.size + 1 := by
  rw [bcSucc_true]
  have hle : (2 * y + 1).size ≤ y.size + 1 := by
    rw [Nat.size_le, pow_succ']
    have hy : y < 2 ^ y.size := Nat.size_le.mp le_rfl
    omega
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have hpos : 0 < y.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hy0)
    have hge : 2 ^ (y.size - 1) ≤ y := by
      by_contra hlt; push Not at hlt
      have : y.size ≤ y.size - 1 := Nat.size_le.mpr hlt; omega
    have hpow : 2 ^ y.size = 2 * 2 ^ (y.size - 1) := by
      conv_lhs => rw [show y.size = (y.size - 1) + 1 by omega, pow_succ']
    have hgt : ¬ (2 * y + 1).size ≤ y.size := by rw [Nat.size_le]; omega
    omega

private lemma size_iterate_bcSucc_true (k y : ℕ) : ((bcSucc true)^[k] y).size = k + y.size := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', size_bcSucc_true, ih]; omega

private lemma iterNormal_aux {m n : ℕ}
    {init : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    {step : List.Vector ℕ m → List.Vector ℕ (n + 1) → ℕ}
    (hinit : BellantoniCook init) (hstep : BellantoniCook step) :
    BellantoniCook (fun (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) ↦
      (fun r ↦ step xs.tail (vecSnoc ys r))^[xs.head.size] (init xs.tail ys)) := by
  have hstep' := hstep.weakenNormal
  refine (BellantoniCook.srec hinit hstep' hstep').of_eq fun xs ys ↦ ?_
  obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x ::ᵥ xs' :=
    ⟨xs.head, xs.tail, (List.Vector.cons_head_tail xs).symm⟩
  simp only [List.Vector.head_cons, List.Vector.tail_cons]
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [safeRecOnNotation_def]
      simp only [List.Vector.head_cons, List.Vector.tail_cons, hx, ↓reduceIte, ite_self]
      rw [ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)),
        ← size_div_two_add_one hx, Function.iterate_succ_apply']

/-! ### Section 1: Constants, Conditionals, and Finite Dispatch -/

/-- Every natural number constant `c` belongs to `Computability.BellantoniCook` at any arity
`(m; n)`. -/
theorem BellantoniCook.constNat (m n c : ℕ) :
    BellantoniCook (m := m) (n := n) (fun _ _ ↦ c) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rcases eq_or_ne c 0 with rfl | hc
    · exact BellantoniCook.constZero m n
    · rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
      · exact (BellantoniCook.comp_bcSucc false (ih k (by omega))).of_eq fun _ _ ↦ by simp
      · exact (BellantoniCook.comp_bcSucc true (ih k (by omega))).of_eq fun _ _ ↦ by simp

/-- Zero-test conditional `if w = 0 then f₀ else f₁` preserves membership in
`Computability.BellantoniCook`. -/
theorem BellantoniCook.iteZero {m n : ℕ}
    {w f₀ f₁ : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hw : BellantoniCook w) (hf₀ : BellantoniCook f₀) (hf₁ : BellantoniCook f₁) :
    BellantoniCook (fun xs ys ↦ if w xs ys = 0 then f₀ xs ys else f₁ xs ys) :=
  (BellantoniCook.comp_bcCond hw hf₀ hf₁ hf₁).of_eq fun xs ys ↦ by simp [bcCond_def]

/-- Equality test against a fixed natural constant `c`, returning `0` on equality and `1`
otherwise, preserves membership in `Computability.BellantoniCook`. -/
theorem BellantoniCook.eqConst {m n : ℕ} (c : ℕ)
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ} (hf : BellantoniCook f) :
    BellantoniCook (fun xs ys ↦ if f xs ys = c then 0 else 1) := by
  induction c using Nat.strong_induction_on generalizing f with
  | ind c ih =>
    rcases eq_or_ne c 0 with rfl | hc
    · exact BellantoniCook.iteZero hf (BellantoniCook.constNat m n 0)
        (BellantoniCook.constNat m n 1)
    · rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
      · have hk : k ≠ 0 := by omega
        have hrec := ih k (by omega) (BellantoniCook.comp_bcPred hf)
        refine (BellantoniCook.comp_bcCond hf (BellantoniCook.constNat m n 1) hrec
          (BellantoniCook.constNat m n 1)).of_eq fun xs ys ↦ ?_
        simp only [bcCond_def, bcPred_def]
        by_cases h0 : f xs ys = 0
        · simp [h0, hk]
        · by_cases hev : f xs ys % 2 = 0
          · simp [h0, hev, show f xs ys / 2 = k ↔ f xs ys = 2 * k by omega]
          · simp [h0, hev, show f xs ys ≠ 2 * k by omega]
      · have hrec := ih k (by omega) (BellantoniCook.comp_bcPred hf)
        refine (BellantoniCook.comp_bcCond hf (BellantoniCook.constNat m n 1)
          (BellantoniCook.constNat m n 1) hrec).of_eq fun xs ys ↦ ?_
        simp only [bcCond_def, bcPred_def]
        by_cases h0 : f xs ys = 0
        · simp [h0]
        · by_cases hev : f xs ys % 2 = 0
          · simp [h0, hev, show f xs ys ≠ 2 * k + 1 by omega]
          · simp [h0, hev, show f xs ys / 2 = k ↔ f xs ys = 2 * k + 1 by omega]

/-- Finite branch dispatch on a key in `0, …, D - 1` with a fallback branch preserves membership in
`Computability.BellantoniCook`. -/
theorem BellantoniCook.caseFin {m n D : ℕ}
    {key : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    {branches : Fin D → List.Vector ℕ m → List.Vector ℕ n → ℕ}
    {fallback : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hkey : BellantoniCook key) (hbr : ∀ i, BellantoniCook (branches i))
    (hfb : BellantoniCook fallback) :
    BellantoniCook (fun xs ys ↦
      if h : key xs ys < D then branches ⟨key xs ys, h⟩ xs ys else fallback xs ys) := by
  induction D generalizing fallback with
  | zero => exact hfb.of_eq fun xs ys ↦ by simp
  | succ D ih =>
    have hfb' : BellantoniCook (fun xs ys ↦
        if key xs ys = D then branches (Fin.last D) xs ys else fallback xs ys) :=
      (BellantoniCook.iteZero (BellantoniCook.eqConst D hkey) (hbr (Fin.last D)) hfb).of_eq
        fun xs ys ↦ by by_cases h : key xs ys = D <;> simp [h]
    refine (ih (branches := fun i ↦ branches i.castSucc) (fun i ↦ hbr i.castSucc) hfb').of_eq
      fun xs ys ↦ ?_
    by_cases hlt : key xs ys < D
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · by_cases heq : key xs ys = D
      · simp [heq]; rfl
      · simp [hlt, heq, show ¬ key xs ys < D + 1 by omega]

/-! ### Section 2: Bit-Length Polynomial Clocks -/

/-- Binary length-padding combinator: appends `x.size` ones to the binary representation of `y`,
so `(bcPad x y).size = x.size + y.size`. -/
def bcPad (x y : ℕ) : ℕ :=
  (bcSucc true)^[x.size] y

/-- Definitional unfolding of `Computability.bcPad`. -/
lemma bcPad_def (x y : ℕ) : bcPad x y = (bcSucc true)^[x.size] y := by rfl

@[simp]
lemma bcPad_zero (y : ℕ) : bcPad 0 y = y := by simp [bcPad_def]

/-- Exact binary length of `Computability.bcPad`. -/
theorem bcPad_size (x y : ℕ) : (bcPad x y).size = x.size + y.size := by
  rw [bcPad_def, size_iterate_bcSucc_true]

/-- Membership of `Computability.bcPad` in `Computability.BellantoniCook`. -/
theorem BellantoniCook.bcPad :
    BellantoniCook (m := 1) (n := 1) (fun xs ys ↦ Computability.bcPad xs.head ys.head) := by
  have hinit : BellantoniCook (m := 0) (n := 1) (fun _ ys ↦ ys.get 0) := BellantoniCook.projSafe 0
  have hstep : BellantoniCook (m := 0) (n := 2) (fun _ ys ↦ bcSucc true (ys.get 1)) :=
    BellantoniCook.comp_bcSucc true (BellantoniCook.projSafe 1)
  refine (iterNormal_aux hinit hstep).of_eq fun xs ys ↦ ?_
  simp only [bcPad_def, List.Vector.get_zero]
  have hfn : (fun r ↦ bcSucc true ((vecSnoc ys r).get 1)) = bcSucc true :=
    funext fun r ↦ congrArg (bcSucc true) (vecSnoc_get_last ys r)
  rw [hfn]

/-- Composition closure with `Computability.bcPad` (normal length argument, safe value). -/
theorem BellantoniCook.comp_bcPad {m n : ℕ}
    {fx : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    {fy : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hfx : BellantoniCook fx) (hfy : BellantoniCook fy) :
    BellantoniCook (fun xs ys ↦ Computability.bcPad (fx xs List.Vector.nil) (fy xs ys)) :=
  (BellantoniCook.comp BellantoniCook.bcPad
    (gs := fun _ ↦ fx) (fun _ ↦ hfx) (ts := fun _ ↦ fy) (fun _ ↦ hfy)).of_eq fun _ _ ↦ by simp

/-- Binary length-multiplying smash combinator: iterates `bcPad y` `x.size` times from `0`, so
`(bcSmash x y).size = x.size * y.size`. -/
def bcSmash (x y : ℕ) : ℕ :=
  (bcPad y)^[x.size] 0

/-- Definitional unfolding of `Computability.bcSmash`. -/
lemma bcSmash_def (x y : ℕ) : bcSmash x y = (bcPad y)^[x.size] 0 := by rfl

@[simp]
lemma bcSmash_zero (y : ℕ) : bcSmash 0 y = 0 := by simp [bcSmash_def]

/-- Exact binary length of `Computability.bcSmash`. -/
theorem bcSmash_size (x y : ℕ) : (bcSmash x y).size = x.size * y.size := by
  rw [bcSmash_def]
  have h : ∀ k : ℕ, ((bcPad y)^[k] 0).size = k * y.size := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', bcPad_size, ih]; ring
  exact h x.size

/-- Membership of `Computability.bcSmash` in `Computability.BellantoniCook`. -/
theorem BellantoniCook.bcSmash :
    BellantoniCook (m := 2) (n := 0)
      (fun xs _ ↦ Computability.bcSmash (xs.get 0) (xs.get 1)) := by
  have hinit : BellantoniCook (m := 1) (n := 0) (fun _ _ ↦ 0) := BellantoniCook.constZero 1 0
  have hstep : BellantoniCook (m := 1) (n := 1)
      (fun xs ys ↦ Computability.bcPad (xs.get 0) (ys.get 0)) :=
    BellantoniCook.comp_bcPad (BellantoniCook.projNormal 0) (BellantoniCook.projSafe 0)
  refine (iterNormal_aux hinit hstep).of_eq fun xs ys ↦ ?_
  simp only [bcSmash_def, List.Vector.get_zero]
  have hfn : (fun r ↦ Computability.bcPad xs.tail.head (vecSnoc ys r).head) =
      Computability.bcPad (xs.get 1) := by
    funext r
    have h1 : xs.tail.head = xs.get 1 := by
      rw [← List.Vector.get_zero, List.Vector.get_tail_succ]
      rfl
    have h2 : (vecSnoc ys r).head = r := by
      simpa [List.Vector.get_zero] using vecSnoc_get_last ys r
    rw [h1, h2]
  rw [hfn]

/-- Composition closure with `Computability.bcSmash` on two normal-only functions. -/
theorem BellantoniCook.comp_bcSmash {m : ℕ}
    {fx fy : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    (hfx : BellantoniCook fx) (hfy : BellantoniCook fy) :
    BellantoniCook (m := m) (n := 0)
      (fun xs _ ↦ Computability.bcSmash (fx xs List.Vector.nil) (fy xs List.Vector.nil)) := by
  let gs : Fin 2 → List.Vector ℕ m → List.Vector ℕ 0 → ℕ
    | ⟨0, _⟩ => fx
    | ⟨1, _⟩ => fy
  have hgs : ∀ i, BellantoniCook (gs i) := by
    intro i; fin_cases i
    · exact hfx
    · exact hfy
  exact (BellantoniCook.comp BellantoniCook.bcSmash hgs
    (ts := fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0)).of_eq fun _ _ ↦ rfl

private lemma exists_bitLength_sum_fin {m : ℕ} :
    ∀ {r : ℕ} (fs : Fin r → List.Vector ℕ m → List.Vector ℕ 0 → ℕ),
      (∀ i, BellantoniCook (fs i)) →
      ∃ c : List.Vector ℕ m → List.Vector ℕ 0 → ℕ, BellantoniCook c ∧
        ∀ xs, (c xs List.Vector.nil).size = ∑ i : Fin r, (fs i xs List.Vector.nil).size
  | 0, _, _ => ⟨fun _ _ ↦ 0, BellantoniCook.constZero m 0, fun _ ↦ by simp⟩
  | _ + 1, fs, hfs => by
    obtain ⟨c', hc', hsz'⟩ := exists_bitLength_sum_fin (fun i ↦ fs i.succ) (fun i ↦ hfs i.succ)
    refine ⟨fun xs ys ↦ bcPad (fs 0 xs List.Vector.nil) (c' xs ys),
      BellantoniCook.comp_bcPad (hfs 0) hc', fun xs ↦ ?_⟩
    rw [bcPad_size, hsz', Fin.sum_univ_succ]

private lemma exists_bitLength_pow {m : ℕ} (s : List.Vector ℕ m → List.Vector ℕ 0 → ℕ)
    (hs : BellantoniCook s) (d : ℕ) :
    ∃ c : List.Vector ℕ m → List.Vector ℕ 0 → ℕ, BellantoniCook c ∧
      ∀ xs, (c xs List.Vector.nil).size = (s xs List.Vector.nil).size ^ d := by
  induction d with
  | zero => exact ⟨fun _ _ ↦ 1, BellantoniCook.constNat m 0 1, fun _ ↦ by simp⟩
  | succ d ih =>
    obtain ⟨c, hc, hsz⟩ := ih
    refine ⟨fun xs _ ↦ bcSmash (c xs List.Vector.nil) (s xs List.Vector.nil),
      BellantoniCook.comp_bcSmash hc hs, fun xs ↦ ?_⟩
    rw [bcSmash_size, hsz, pow_succ]

/-- For every arity `m` and every polynomial `p : Polynomial ℕ`, there exists a normal-only
`Computability.BellantoniCook` clock `c` whose binary length dominates `p(‖xs‖)`. -/
theorem BellantoniCook.exists_bitLength_poly_clock (m : ℕ) (p : Polynomial ℕ) :
    ∃ c : List.Vector ℕ m → List.Vector ℕ 0 → ℕ, BellantoniCook c ∧
      ∀ xs : List.Vector ℕ m, p.eval (vecBitLengthSum xs) ≤ (c xs List.Vector.nil).size := by
  obtain ⟨s, hs, hssz⟩ := exists_bitLength_sum_fin (m := m) (r := m)
    (fun i xs _ ↦ xs.get i) (fun i ↦ BellantoniCook.projNormal i)
  have hsum : ∀ xs : List.Vector ℕ m, (s xs List.Vector.nil).size = vecBitLengthSum xs :=
    fun xs ↦ by rw [hssz xs, vecBitLengthSum_def]
  have hterm : ∀ i : Fin (p.natDegree + 1),
      ∃ t : List.Vector ℕ m → List.Vector ℕ 0 → ℕ, BellantoniCook t ∧
        ∀ xs, (t xs List.Vector.nil).size = p.coeff i.1 * (vecBitLengthSum xs) ^ i.1 := by
    intro i
    obtain ⟨powC, hpowC, hpowSz⟩ := exists_bitLength_pow s hs i.1
    let coeffVal : ℕ := (bcSucc true)^[p.coeff i.1] 0
    refine ⟨fun xs _ ↦ Computability.bcSmash coeffVal (powC xs List.Vector.nil),
      BellantoniCook.comp_bcSmash (BellantoniCook.constNat m 0 coeffVal) hpowC, fun xs ↦ ?_⟩
    rw [bcSmash_size, hpowSz, hsum, size_iterate_bcSucc_true, Nat.size_zero, add_zero]
  choose ts hts htsz using hterm
  obtain ⟨c, hc, hcsz⟩ := exists_bitLength_sum_fin ts hts
  refine ⟨c, hc, fun xs ↦ ?_⟩
  rw [hcsz, Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ (htsz i xs).symm)

/-! ### Section 3: Fixed-Width Bit Operations and Tuple Packing -/

/-- Binary right shift of `y` by `u.size` bits: `bcShiftRight u y = y / 2 ^ u.size`. -/
def bcShiftRight (u y : ℕ) : ℕ :=
  y / 2 ^ u.size

/-- Definitional unfolding of `Computability.bcShiftRight`. -/
lemma bcShiftRight_def (u y : ℕ) : bcShiftRight u y = y / 2 ^ u.size := by rfl

@[simp]
lemma bcShiftRight_zero (y : ℕ) : bcShiftRight 0 y = y := by simp [bcShiftRight_def]

private lemma iterate_bcPred (k y : ℕ) : bcPred^[k] y = y / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, bcPred_def, Nat.div_div_eq_div_mul, pow_succ]

/-- Membership of `Computability.bcShiftRight` in `Computability.BellantoniCook`. -/
theorem BellantoniCook.bcShiftRight :
    BellantoniCook (m := 1) (n := 1) (fun xs ys ↦ Computability.bcShiftRight xs.head ys.head) := by
  have hinit : BellantoniCook (m := 0) (n := 1) (fun _ ys ↦ ys.get 0) := BellantoniCook.projSafe 0
  have hstep : BellantoniCook (m := 0) (n := 2) (fun _ ys ↦ bcPred (ys.get 1)) :=
    BellantoniCook.comp_bcPred (BellantoniCook.projSafe 1)
  refine (iterNormal_aux hinit hstep).of_eq fun xs ys ↦ ?_
  simp only [bcShiftRight_def, List.Vector.get_zero]
  have hfn : (fun r ↦ bcPred ((vecSnoc ys r).get 1)) = bcPred :=
    funext fun r ↦ congrArg bcPred (vecSnoc_get_last ys r)
  rw [hfn, iterate_bcPred]

/-- Composition closure with `Computability.bcShiftRight`. -/
theorem BellantoniCook.comp_bcShiftRight {m n : ℕ}
    {fu : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    {fy : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hfu : BellantoniCook fu) (hfy : BellantoniCook fy) :
    BellantoniCook (fun xs ys ↦ Computability.bcShiftRight (fu xs List.Vector.nil) (fy xs ys)) :=
  (BellantoniCook.comp BellantoniCook.bcShiftRight
    (gs := fun _ ↦ fu) (fun _ ↦ hfu) (ts := fun _ ↦ fy) (fun _ ↦ hfy)).of_eq fun _ _ ↦ by simp

/-- Extract the bit of `y` at position `u.size`: `bcGetBit u y = (y / 2 ^ u.size) % 2`. -/
def bcGetBit (u y : ℕ) : ℕ :=
  (y / 2 ^ u.size) % 2

/-- Definitional unfolding of `Computability.bcGetBit`. -/
lemma bcGetBit_def (u y : ℕ) : bcGetBit u y = (y / 2 ^ u.size) % 2 := by rfl

@[simp]
lemma bcGetBit_zero (y : ℕ) : bcGetBit 0 y = y % 2 := by simp [bcGetBit_def]

/-- Membership of `Computability.bcGetBit` in `Computability.BellantoniCook`. -/
theorem BellantoniCook.bcGetBit :
    BellantoniCook (m := 1) (n := 1) (fun xs ys ↦ Computability.bcGetBit xs.head ys.head) := by
  refine (BellantoniCook.comp_bcCond BellantoniCook.bcShiftRight
    (BellantoniCook.constNat 1 1 0) (BellantoniCook.constNat 1 1 0)
    (BellantoniCook.constNat 1 1 1)).of_eq fun xs ys ↦ ?_
  simp only [bcCond_def, bcShiftRight_def, bcGetBit_def]
  set q := ys.head / 2 ^ xs.head.size
  by_cases h0 : q = 0
  · simp [h0]
  · by_cases hev : q % 2 = 0
    · simp [h0, hev]
    · simp [h0, show q % 2 = 1 by omega]

/-- Reversal of the lowest `k` binary digits of `a`. -/
def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, a => 2 * bitRev k a + (a / 2 ^ k) % 2

/-- Definitional unfolding of `Computability.bitRev`. -/
lemma bitRev_def (k a : ℕ) :
    bitRev k a = match k with
      | 0 => 0
      | j + 1 => 2 * bitRev j a + (a / 2 ^ j) % 2 := by
  cases k <;> rfl

@[simp]
lemma bitRev_zero (a : ℕ) : bitRev 0 a = 0 := by rfl

@[simp]
lemma bitRev_succ (k a : ℕ) : bitRev (k + 1) a = 2 * bitRev k a + (a / 2 ^ k) % 2 := by rfl

/-- The `k`-bit reversal of `a` is strictly less than `2 ^ k`. -/
theorem bitRev_lt (k a : ℕ) : bitRev k a < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bitRev_succ, pow_succ']
    have hbit : (a / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega

private lemma bitRev_div_two_pow_mod_two :
    ∀ (k j : ℕ), j < k → ∀ a : ℕ, (bitRev k a / 2 ^ j) % 2 = (a / 2 ^ (k - 1 - j)) % 2
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, 0, _, a => by
    simp only [bitRev_succ, pow_zero, Nat.div_one, Nat.add_sub_cancel, Nat.sub_zero]; omega
  | k + 1, j + 1, hj, a => by
    have hlt : j < k := Nat.lt_of_succ_lt_succ hj
    have hdiv : bitRev (k + 1) a / 2 ^ (j + 1) = bitRev k a / 2 ^ j := by
      rw [bitRev_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      have hbit : (a / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [show (2 * bitRev k a + (a / 2 ^ k) % 2) / 2 = bitRev k a by omega]
    rw [hdiv, bitRev_div_two_pow_mod_two k j hlt a, show k + 1 - 1 - (j + 1) = k - 1 - j by omega]

/-- Double `k`-bit reversal recovers `a % 2 ^ k`. -/
theorem bitRev_bitRev (k a : ℕ) : bitRev k (bitRev k a) = a % 2 ^ k := by
  have hprefix : ∀ j : ℕ, j ≤ k → bitRev j (bitRev k a) = (a / 2 ^ (k - j)) % 2 ^ j := by
    intro j hj
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      have hjlt : j < k := Nat.lt_of_succ_le hj
      rw [bitRev_succ, ih (Nat.le_of_succ_le hj), bitRev_div_two_pow_mod_two k j hjlt a,
        show k - 1 - j = k - (j + 1) by omega]
      set q := a / 2 ^ (k - (j + 1))
      have hq : a / 2 ^ (k - j) = q / 2 := by
        dsimp only [q]
        rw [Nat.div_div_eq_div_mul, ← pow_succ, show k - (j + 1) + 1 = k - j by omega]
      rw [hq]
      have hrem : 2 * ((q / 2) % 2 ^ j) + q % 2 < 2 ^ (j + 1) := by
        have h1 : (q / 2) % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
        have h2 : q % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [pow_succ']; omega
      have hdecomp : q = 2 ^ (j + 1) * ((q / 2) / 2 ^ j) + (2 * ((q / 2) % 2 ^ j) + q % 2) := by
        have h1 := Nat.div_add_mod q 2
        have h2 := Nat.div_add_mod (q / 2) (2 ^ j)
        rw [pow_succ']; linarith
      conv_rhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  simpa using hprefix k le_rfl

/-- Merge `b` above the reversed lowest `u.size` bits of `a`:
`bcRevMerge u a b = 2 ^ u.size * b + bitRev u.size a`. -/
def bcRevMerge (u a b : ℕ) : ℕ :=
  2 ^ u.size * b + bitRev u.size a

/-- Definitional unfolding of `Computability.bcRevMerge`. -/
lemma bcRevMerge_def (u a b : ℕ) : bcRevMerge u a b = 2 ^ u.size * b + bitRev u.size a := by rfl

@[simp]
lemma bcRevMerge_zero (a b : ℕ) : bcRevMerge 0 a b = b := by simp [bcRevMerge_def]

/-- Membership of `Computability.bcRevMerge` in `Computability.BellantoniCook`. -/
theorem BellantoniCook.bcRevMerge :
    BellantoniCook (m := 1) (n := 2)
      (fun xs ys ↦ Computability.bcRevMerge xs.head (ys.get 0) (ys.get 1)) := by
  let g : List.Vector ℕ 0 → List.Vector ℕ 2 → ℕ := fun _ ys ↦ ys.get 1
  let step : List.Vector ℕ 1 → List.Vector ℕ 3 → ℕ := fun xs ys ↦
    bcCond (Computability.bcGetBit (xs.get 0) (ys.get 0))
      (bcSucc false (ys.get 2)) (bcSucc false (ys.get 2)) (bcSucc true (ys.get 2))
  have hg : BellantoniCook g := BellantoniCook.projSafe 1
  have hbit : BellantoniCook (m := 1) (n := 3)
      (fun xs ys ↦ Computability.bcGetBit (xs.get 0) (ys.get 0)) :=
    (BellantoniCook.comp BellantoniCook.bcGetBit
      (gs := fun _ xs _ ↦ xs.get 0) (fun _ ↦ BellantoniCook.projNormal 0)
      (ts := fun _ _ ys ↦ ys.get 0) (fun _ ↦ BellantoniCook.projSafe 0)).of_eq fun _ _ ↦ by simp
  have hstep : BellantoniCook step :=
    BellantoniCook.comp_bcCond hbit
      (BellantoniCook.comp_bcSucc false (BellantoniCook.projSafe 2))
      (BellantoniCook.comp_bcSucc false (BellantoniCook.projSafe 2))
      (BellantoniCook.comp_bcSucc true (BellantoniCook.projSafe 2))
  refine (BellantoniCook.srec hg hstep hstep).of_eq fun xs ys ↦ ?_
  obtain ⟨u, rfl⟩ : ∃ u, xs = u ::ᵥ List.Vector.nil := by
    refine ⟨xs.head, ?_⟩
    have htail : xs.tail = List.Vector.nil := by ext i; exact i.elim0
    rw [← htail]; exact (List.Vector.cons_head_tail xs).symm
  simp only [List.Vector.head_cons]
  set a := ys.get 0
  set b := ys.get 1
  have hstep_eq : ∀ k r : ℕ,
      bcCond (Computability.bcGetBit k a) (bcSucc false r) (bcSucc false r) (bcSucc true r) =
        2 * r + (a / 2 ^ k.size) % 2 := by
    intro k r
    simp only [bcCond_def, bcGetBit_def, bcSucc_false, bcSucc_true]
    have hlt : (a / 2 ^ k.size) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h0 : (a / 2 ^ k.size) % 2 = 0
    · simp [h0]
    · simp [show (a / 2 ^ k.size) % 2 = 1 by omega]
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rcases eq_or_ne u 0 with rfl | hu
    · simp [g, b]
    · rw [safeRecOnNotation_def]
      simp only [List.Vector.head_cons, List.Vector.tail_cons, hu, ↓reduceIte, ite_self]
      rw [ih (u / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hu) (by decide))]
      set r := Computability.bcRevMerge (u / 2) a b
      have h0 : (vecSnoc ys r).get 0 = a := by
        simpa [a] using vecSnoc_get_castSucc ys r (0 : Fin 2)
      have h2 : (vecSnoc ys r).get 2 = r := vecSnoc_get_last ys r
      dsimp only [step]
      rw [List.Vector.get_zero, List.Vector.head_cons, h0, h2, hstep_eq]
      dsimp only [r]
      rw [bcRevMerge_def, bcRevMerge_def, ← size_div_two_add_one hu, pow_succ', bitRev_succ]
      ring

/-- Fixed-width pair packing: stores `a % 2 ^ w.size` in the low `w.size` bits and `b` above. -/
def bcPack2 (w a b : ℕ) : ℕ :=
  a % 2 ^ w.size + 2 ^ w.size * b

/-- Definitional unfolding of `Computability.bcPack2`. -/
lemma bcPack2_def (w a b : ℕ) : bcPack2 w a b = a % 2 ^ w.size + 2 ^ w.size * b := by rfl

@[simp]
lemma bcPack2_zero (a b : ℕ) : bcPack2 0 a b = b := by simp [bcPack2_def, Nat.mod_one]

/-- Pair packing expressed via double bit-reversal merge. -/
theorem bcPack2_eq_bcRevMerge (w a b : ℕ) :
    bcPack2 w a b = bcRevMerge w (bcRevMerge w a 0) b := by
  rw [bcPack2_def, bcRevMerge_def, bcRevMerge_def, mul_zero, zero_add, bitRev_bitRev, add_comm]

/-- Membership of `Computability.bcPack2` in `Computability.BellantoniCook`. -/
theorem BellantoniCook.bcPack2 :
    BellantoniCook (m := 1) (n := 2)
      (fun xs ys ↦ Computability.bcPack2 xs.head (ys.get 0) (ys.get 1)) := by
  let ts1 : Fin 2 → List.Vector ℕ 1 → List.Vector ℕ 2 → ℕ
    | ⟨0, _⟩ => fun _ ys ↦ ys.get 0
    | ⟨1, _⟩ => fun _ _ ↦ 0
  have hts1 : ∀ j, BellantoniCook (ts1 j) := by
    intro j; fin_cases j
    · exact BellantoniCook.projSafe 0
    · exact BellantoniCook.constZero 1 2
  have hinner : BellantoniCook (m := 1) (n := 2)
      (fun xs ys ↦ Computability.bcRevMerge xs.head (ys.get 0) 0) :=
    (BellantoniCook.comp BellantoniCook.bcRevMerge
      (gs := fun _ xs _ ↦ xs.get 0) (fun _ ↦ BellantoniCook.projNormal 0) hts1).of_eq
      fun _ _ ↦ by simp [ts1]
  let ts2 : Fin 2 → List.Vector ℕ 1 → List.Vector ℕ 2 → ℕ
    | ⟨0, _⟩ => fun xs ys ↦ Computability.bcRevMerge xs.head (ys.get 0) 0
    | ⟨1, _⟩ => fun _ ys ↦ ys.get 1
  have hts2 : ∀ j, BellantoniCook (ts2 j) := by
    intro j; fin_cases j
    · exact hinner
    · exact BellantoniCook.projSafe 1
  exact (BellantoniCook.comp BellantoniCook.bcRevMerge
    (gs := fun _ xs _ ↦ xs.get 0) (fun _ ↦ BellantoniCook.projNormal 0) hts2).of_eq
    fun _ _ ↦ by simp [ts2, bcPack2_eq_bcRevMerge]

/-- Composition closure with `Computability.bcPack2`. -/
theorem BellantoniCook.comp_bcPack2 {m n : ℕ}
    {fw : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    {fa fb : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hfw : BellantoniCook fw) (hfa : BellantoniCook fa) (hfb : BellantoniCook fb) :
    BellantoniCook (fun xs ys ↦
      Computability.bcPack2 (fw xs List.Vector.nil) (fa xs ys) (fb xs ys)) := by
  let ts : Fin 2 → List.Vector ℕ m → List.Vector ℕ n → ℕ
    | ⟨0, _⟩ => fa
    | ⟨1, _⟩ => fb
  have hts : ∀ j, BellantoniCook (ts j) := by
    intro j; fin_cases j
    · exact hfa
    · exact hfb
  exact (BellantoniCook.comp BellantoniCook.bcPack2
    (gs := fun _ ↦ fw) (fun _ ↦ hfw) hts).of_eq fun _ _ ↦ by simp [ts]

/-- Low `w.size` bits of `z`: `bcFst w z = z % 2 ^ w.size`. -/
def bcFst (w z : ℕ) : ℕ :=
  z % 2 ^ w.size

/-- Definitional unfolding of `Computability.bcFst`. -/
lemma bcFst_def (w z : ℕ) : bcFst w z = z % 2 ^ w.size := by rfl

@[simp]
lemma bcFst_zero (z : ℕ) : bcFst 0 z = 0 := by simp [bcFst_def, Nat.mod_one]

/-- High bits of `z` above bit `w.size`: `bcSnd w z = z / 2 ^ w.size`. -/
def bcSnd (w z : ℕ) : ℕ :=
  z / 2 ^ w.size

/-- Definitional unfolding of `Computability.bcSnd`. -/
lemma bcSnd_def (w z : ℕ) : bcSnd w z = z / 2 ^ w.size := by rfl

@[simp]
lemma bcSnd_zero (z : ℕ) : bcSnd 0 z = z := by simp [bcSnd_def]

/-- First projection recovers `a` from `bcPack2 w a b` whenever `a < 2 ^ w.size`. -/
theorem bcFst_bcPack2 (w a b : ℕ) (ha : a < 2 ^ w.size) :
    bcFst w (bcPack2 w a b) = a := by
  rw [bcFst_def, bcPack2_def, Nat.mod_eq_of_lt ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

/-- Second projection recovers `b` from `bcPack2 w a b` whenever `a < 2 ^ w.size`. -/
theorem bcSnd_bcPack2 (w a b : ℕ) (ha : a < 2 ^ w.size) :
    bcSnd w (bcPack2 w a b) = b := by
  rw [bcSnd_def, bcPack2_def, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt ha, zero_add]

/-- Membership of `Computability.bcFst` in `Computability.BellantoniCook`. -/
theorem BellantoniCook.bcFst :
    BellantoniCook (m := 1) (n := 1) (fun xs ys ↦ Computability.bcFst xs.head ys.head) :=
  (BellantoniCook.comp_bcPack2 (BellantoniCook.projNormal 0) (BellantoniCook.projSafe 0)
    (BellantoniCook.constZero 1 1)).of_eq fun _ _ ↦ by simp [bcPack2_def, bcFst_def]

/-- Membership of `Computability.bcSnd` in `Computability.BellantoniCook`. -/
theorem BellantoniCook.bcSnd :
    BellantoniCook (m := 1) (n := 1) (fun xs ys ↦ Computability.bcSnd xs.head ys.head) :=
  BellantoniCook.bcShiftRight.of_eq fun _ _ ↦ by simp [bcShiftRight_def, bcSnd_def]

/-- Composition closure with `Computability.bcFst`. -/
theorem BellantoniCook.comp_bcFst {m n : ℕ}
    {fw : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    {fz : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hfw : BellantoniCook fw) (hfz : BellantoniCook fz) :
    BellantoniCook (fun xs ys ↦ Computability.bcFst (fw xs List.Vector.nil) (fz xs ys)) :=
  (BellantoniCook.comp BellantoniCook.bcFst
    (gs := fun _ ↦ fw) (fun _ ↦ hfw) (ts := fun _ ↦ fz) (fun _ ↦ hfz)).of_eq fun _ _ ↦ by simp

/-- Composition closure with `Computability.bcSnd`. -/
theorem BellantoniCook.comp_bcSnd {m n : ℕ}
    {fw : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    {fz : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hfw : BellantoniCook fw) (hfz : BellantoniCook fz) :
    BellantoniCook (fun xs ys ↦ Computability.bcSnd (fw xs List.Vector.nil) (fz xs ys)) :=
  (BellantoniCook.comp BellantoniCook.bcSnd
    (gs := fun _ ↦ fw) (fun _ ↦ hfw) (ts := fun _ ↦ fz) (fun _ ↦ hfz)).of_eq fun _ _ ↦ by simp

/-- Fixed-width packing of a finite tuple `v : Fin r → ℕ` using `w.size` bits per coordinate. -/
def bcPackFin : ∀ {r : ℕ}, ℕ → (Fin r → ℕ) → ℕ
  | 0, _, _ => 0
  | _ + 1, w, v => bcPack2 w (v 0) (bcPackFin w (fun i ↦ v i.succ))

/-- Definitional unfolding of `Computability.bcPackFin`. -/
lemma bcPackFin_def {r : ℕ} (w : ℕ) (v : Fin r → ℕ) :
    bcPackFin w v = match r, v with
      | 0, _ => 0
      | _ + 1, v => bcPack2 w (v 0) (bcPackFin w (fun i ↦ v i.succ)) := by
  cases r <;> rfl

@[simp]
lemma bcPackFin_zero (w : ℕ) (v : Fin 0 → ℕ) : bcPackFin w v = 0 := by rfl

@[simp]
lemma bcPackFin_succ {r : ℕ} (w : ℕ) (v : Fin (r + 1) → ℕ) :
    bcPackFin w v = bcPack2 w (v 0) (bcPackFin w (fun i ↦ v i.succ)) := by rfl

/-- Extract coordinate `i : Fin r` from a fixed-width packed tuple with field width `w.size`. -/
def bcUnpackFin : ∀ {r : ℕ}, ℕ → Fin r → ℕ → ℕ
  | 0, _, i, _ => i.elim0
  | _ + 1, w, i, z => Fin.cases (bcFst w z) (fun j ↦ bcUnpackFin w j (bcSnd w z)) i

/-- Definitional unfolding of `Computability.bcUnpackFin`. -/
lemma bcUnpackFin_def {r : ℕ} (w : ℕ) (i : Fin r) (z : ℕ) :
    bcUnpackFin w i z = match r, i with
      | 0, i => i.elim0
      | _ + 1, i => Fin.cases (bcFst w z) (fun j ↦ bcUnpackFin w j (bcSnd w z)) i := by
  cases r <;> rfl

@[simp]
lemma bcUnpackFin_zero {r : ℕ} (w z : ℕ) :
    bcUnpackFin (r := r + 1) w 0 z = bcFst w z := by rfl

@[simp]
lemma bcUnpackFin_succ {r : ℕ} (w : ℕ) (j : Fin r) (z : ℕ) :
    bcUnpackFin w j.succ z = bcUnpackFin w j (bcSnd w z) := by rfl

/-- Unpacking coordinate `i` of `bcPackFin w v` recovers `v i` whenever every entry is
strictly below `2 ^ w.size`. -/
theorem bcUnpackFin_bcPackFin {r : ℕ} {w : ℕ} {v : Fin r → ℕ}
    (hv : ∀ i, v i < 2 ^ w.size) (i : Fin r) :
    bcUnpackFin w i (bcPackFin w v) = v i := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ ?_ i
    · rw [bcPackFin_succ, bcUnpackFin_zero, bcFst_bcPack2 _ _ _ (hv 0)]
    · intro j
      rw [bcPackFin_succ, bcUnpackFin_succ, bcSnd_bcPack2 _ _ _ (hv 0)]
      exact ih (fun k ↦ hv k.succ) j

/-- Composition closure with `Computability.bcPackFin`. -/
theorem BellantoniCook.comp_bcPackFin {r m n : ℕ}
    {fw : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    {fs : Fin r → List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hfw : BellantoniCook fw) (hfs : ∀ i, BellantoniCook (fs i)) :
    BellantoniCook (fun xs ys ↦
      Computability.bcPackFin (fw xs List.Vector.nil) (fun i ↦ fs i xs ys)) := by
  induction r with
  | zero => exact (BellantoniCook.constZero m n).of_eq fun _ _ ↦ rfl
  | succ r ih =>
    exact (BellantoniCook.comp_bcPack2 hfw (hfs 0)
      (ih (fs := fun i ↦ fs i.succ) (fun i ↦ hfs i.succ))).of_eq fun _ _ ↦ rfl

/-- Composition closure with `Computability.bcUnpackFin`. -/
theorem BellantoniCook.comp_bcUnpackFin {r m n : ℕ} (i : Fin r)
    {fw : List.Vector ℕ m → List.Vector ℕ 0 → ℕ}
    {fz : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hfw : BellantoniCook fw) (hfz : BellantoniCook fz) :
    BellantoniCook (fun xs ys ↦
      Computability.bcUnpackFin (fw xs List.Vector.nil) i (fz xs ys)) := by
  induction r generalizing fz with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ ?_ i
    · exact (BellantoniCook.comp_bcFst hfw hfz).of_eq fun _ _ ↦ rfl
    · intro j
      exact (ih j (BellantoniCook.comp_bcSnd hfw hfz)).of_eq fun _ _ ↦ rfl

/-! ### Section 4: Fixed-Width Constant-Bit Arithmetic and Bounded Normal Iteration -/

/-- Division by a constant power of two `2 ^ b` preserves membership in
`Computability.BellantoniCook`. -/
theorem BellantoniCook.comp_divTwoPow (b : ℕ) {m n : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ} (hf : BellantoniCook f) :
    BellantoniCook (fun xs ys ↦ f xs ys / 2 ^ b) := by
  induction b with
  | zero => exact hf.of_eq fun _ _ ↦ by simp
  | succ b ih =>
    exact (BellantoniCook.comp_bcPred ih).of_eq fun _ _ ↦ by
      rw [bcPred_def, Nat.div_div_eq_div_mul, pow_succ]

/-- Remainder modulo a constant power of two `2 ^ b` preserves membership in
`Computability.BellantoniCook`. -/
theorem BellantoniCook.comp_modTwoPow (b : ℕ) {m n : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ} (hf : BellantoniCook f) :
    BellantoniCook (fun xs ys ↦ f xs ys % 2 ^ b) := by
  let w : ℕ := (bcSucc true)^[b] 0
  have hw : w.size = b := by simp [w, size_iterate_bcSucc_true]
  exact (BellantoniCook.comp_bcFst (BellantoniCook.constNat m 0 w) hf).of_eq fun _ _ ↦ by
    rw [bcFst_def, hw]

/-- Constant-width bit concatenation `fc % 2 ^ b + 2 ^ b * fs` preserves membership in
`Computability.BellantoniCook`. -/
theorem BellantoniCook.comp_mulTwoPowAdd (b : ℕ) {m n : ℕ}
    {fc fs : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hfc : BellantoniCook fc) (hfs : BellantoniCook fs) :
    BellantoniCook (fun xs ys ↦ fc xs ys % 2 ^ b + 2 ^ b * fs xs ys) := by
  let w : ℕ := (bcSucc true)^[b] 0
  have hw : w.size = b := by simp [w, size_iterate_bcSucc_true]
  exact (BellantoniCook.comp_bcPack2 (BellantoniCook.constNat m 0 w) hfc hfs).of_eq fun _ _ ↦ by
    rw [bcPack2_def, hw]

/-- Bounded normal iteration: iterating a safe step function `xs.head.size` times from an initial
safe value preserves membership in `Computability.BellantoniCook`. -/
theorem BellantoniCook.iterNormal {m n : ℕ}
    {init : List.Vector ℕ m → List.Vector ℕ n → ℕ}
    {step : List.Vector ℕ m → List.Vector ℕ (n + 1) → ℕ}
    (hinit : BellantoniCook init) (hstep : BellantoniCook step) :
    BellantoniCook (fun (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) ↦
      (fun r ↦ step xs.tail (vecSnoc ys r))^[xs.head.size] (init xs.tail ys)) :=
  iterNormal_aux hinit hstep

end Computability
