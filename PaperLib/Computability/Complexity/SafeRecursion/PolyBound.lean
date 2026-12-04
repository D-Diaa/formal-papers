module

public import PaperLib.Computability.Complexity.SafeRecursion.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring

/-!
# Polymax Bounding Lemma and Polynomial-Time Soundness for Safe Recursion

This module establishes the Bellantoni–Cook polymax binary-length bounding lemma
(`Computability.BellantoniCook.exists_poly_bitLength_bound`), exponential non-membership
(`Computability.not_bellantoniCook_two_pow`), and deterministic polynomial-time soundness
(`Computability.BellantoniCook.fpTimeTwoSorted` and `Computability.BellantoniCook.fpTime`) for
the safe-normal function algebra `Computability.BellantoniCook`, proved entirely under standard
Lean axioms.

## Main declarations

- **Polymax length bound**: `Computability.BellantoniCook.exists_poly_bitLength_bound`.
- **Exponential sharpness**: `Computability.exists_nat_poly_eval_lt_two_pow`,
  `Computability.not_bellantoniCook_two_pow`.
- **Polynomial-time soundness**: `Computability.BellantoniCook.fpTimeTwoSorted`,
  `Computability.BellantoniCook.fpTime`.
-/

public section

namespace Computability

/-! ### Section 1: Binary-Length Helpers and Polymax Bounding Lemma -/

private lemma size_bcSucc_le (b : Bool) (y : ℕ) : (bcSucc b y).size ≤ y.size + 1 := by
  rw [Nat.size_le, pow_succ', bcSucc_def]
  have hy : y < 2 ^ y.size := Nat.size_le.mp le_rfl
  cases b <;> simp <;> omega

private lemma size_bcPred_le (y : ℕ) : (bcPred y).size ≤ y.size := by
  rw [bcPred_def]
  exact Nat.size_le_size (Nat.div_le_self y 2)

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

private lemma size_two_pow (n : ℕ) : (2 ^ n).size = n + 1 := by
  have h1 : (2 ^ n).size ≤ n + 1 := by
    rw [Nat.size_le, pow_succ']
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  have h2 : ¬ (2 ^ n).size ≤ n := by
    rw [Nat.size_le]
    exact lt_irrefl _
  omega

private lemma eval_sum_fin {r : ℕ} (ps : Fin r → Polynomial ℕ) (x : ℕ) :
    (∑ i : Fin r, ps i).eval x = ∑ i : Fin r, (ps i).eval x := by
  classical
  have h : ∀ s : Finset (Fin r), (∑ i ∈ s, ps i).eval x = ∑ i ∈ s, (ps i).eval x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  exact h Finset.univ

/-- Bellantoni–Cook polymax bounding lemma: every function `f` in `Computability.BellantoniCook`
satisfies `|f(xs; ys)| ≤ p(‖xs‖) + max |ys|` for some polynomial `p : Polynomial ℕ`. -/
theorem BellantoniCook.exists_poly_bitLength_bound {m n : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ} (hf : BellantoniCook f) :
    ∃ p : Polynomial ℕ, ∀ (xs : List.Vector ℕ m) (ys : List.Vector ℕ n),
      (f xs ys).size ≤ p.eval (vecBitLengthSum xs) + vecBitLengthMax ys := by
  induction hf with
  | zero =>
    refine ⟨0, fun _ _ ↦ by simp⟩
  | projNormal j =>
    refine ⟨Polynomial.X, fun xs ys ↦ ?_⟩
    simpa using (get_size_le_vecBitLengthSum xs j).trans (Nat.le_add_right _ _)
  | projSafe j =>
    refine ⟨0, fun xs ys ↦ ?_⟩
    simpa using get_size_le_vecBitLengthMax ys j
  | succ b =>
    refine ⟨1, fun _ ys ↦ ?_⟩
    have h0 : (ys.head).size ≤ vecBitLengthMax ys := by
      simpa [List.Vector.get_zero] using get_size_le_vecBitLengthMax ys 0
    have h1 := size_bcSucc_le b ys.head
    simp only [Polynomial.eval_one]
    omega
  | pred =>
    refine ⟨0, fun _ ys ↦ ?_⟩
    have h0 : (ys.head).size ≤ vecBitLengthMax ys := by
      simpa [List.Vector.get_zero] using get_size_le_vecBitLengthMax ys 0
    have h1 := size_bcPred_le ys.head
    simp only [Polynomial.eval_zero, zero_add]
    exact h1.trans h0
  | cond =>
    refine ⟨0, fun _ ys ↦ ?_⟩
    simp only [Polynomial.eval_zero, zero_add, bcCond_def]
    split_ifs
    · exact get_size_le_vecBitLengthMax ys 1
    · exact get_size_le_vecBitLengthMax ys 2
    · exact get_size_le_vecBitLengthMax ys 3
  | @comp r s m n h gs ts _ _ _ ihh ihgs ihts =>
    obtain ⟨ph, hph⟩ := ihh
    choose pg hpg using ihgs
    choose pt hpt using ihts
    let Q : Polynomial ℕ := ∑ i : Fin r, pg i
    let R : Polynomial ℕ := ∑ j : Fin s, pt j
    refine ⟨ph.comp Q + R, fun xs ys ↦ ?_⟩
    have hQ : vecBitLengthSum (List.Vector.ofFn fun i ↦ gs i xs List.Vector.nil) ≤
        Q.eval (vecBitLengthSum xs) := by
      rw [vecBitLengthSum_def, eval_sum_fin]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa using hpg i xs List.Vector.nil
    have hR : vecBitLengthMax (List.Vector.ofFn fun j ↦ ts j xs ys) ≤
        R.eval (vecBitLengthSum xs) + vecBitLengthMax ys := by
      rw [vecBitLengthMax_le_iff]
      intro j
      simp only [List.Vector.get_ofFn]
      have hj1 := hpt j xs ys
      have hj2 : (pt j).eval (vecBitLengthSum xs) ≤ R.eval (vecBitLengthSum xs) := by
        rw [eval_sum_fin]
        exact Finset.single_le_sum (f := fun k : Fin s ↦ (pt k).eval (vecBitLengthSum xs))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hmain := hph (List.Vector.ofFn fun i ↦ gs i xs List.Vector.nil)
      (List.Vector.ofFn fun j ↦ ts j xs ys)
    have hmono : ph.eval (vecBitLengthSum (List.Vector.ofFn fun i ↦ gs i xs List.Vector.nil)) ≤
        ph.eval (Q.eval (vecBitLengthSum xs)) := Polynomial.monotone_eval_nat ph hQ
    simp only [Polynomial.eval_add, Polynomial.eval_comp]
    omega
  | @srec m n g h₀ h₁ _ _ _ ihg ih₀ ih₁ =>
    obtain ⟨pg, hpg⟩ := ihg
    obtain ⟨p0, hp0⟩ := ih₀
    obtain ⟨p1, hp1⟩ := ih₁
    let q : Polynomial ℕ := p0 + p1
    refine ⟨Polynomial.X * q + pg, fun xs ys ↦ ?_⟩
    have hrec : ∀ (x : ℕ) (xs' : List.Vector ℕ m),
        (safeRecOnNotation g h₀ h₁ (x ::ᵥ xs') ys).size ≤
          x.size * q.eval (x.size + vecBitLengthSum xs') +
            pg.eval (vecBitLengthSum xs') + vecBitLengthMax ys := by
      intro x
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        intro xs'
        rcases eq_or_ne x 0 with rfl | hx
        · simp only [safeRecOnNotation_zero, Nat.size_zero, zero_mul, zero_add]
          exact hpg xs' ys
        · have hxlt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)
          have hsz : (x / 2).size + 1 = x.size := size_div_two_add_one hx
          have hle_arg : (x / 2).size + vecBitLengthSum xs' ≤ x.size + vecBitLengthSum xs' := by
            omega
          have hq_mono : q.eval ((x / 2).size + vecBitLengthSum xs') ≤
              q.eval (x.size + vecBitLengthSum xs') :=
            Polynomial.monotone_eval_nat q hle_arg
          have hih := ih (x / 2) hxlt xs'
          have hih' : (safeRecOnNotation g h₀ h₁ ((x / 2) ::ᵥ xs') ys).size ≤
              (x / 2).size * q.eval (x.size + vecBitLengthSum xs') +
                pg.eval (vecBitLengthSum xs') + vecBitLengthMax ys :=
            hih.trans (Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq_mono) _) _)
          have hmax : vecBitLengthMax
              (vecSnoc ys (safeRecOnNotation g h₀ h₁ ((x / 2) ::ᵥ xs') ys)) ≤
              (x / 2).size * q.eval (x.size + vecBitLengthSum xs') +
                pg.eval (vecBitLengthSum xs') + vecBitLengthMax ys := by
            rw [vecBitLengthMax_snoc, max_le_iff]
            exact ⟨Nat.le_add_left _ _, hih'⟩
          rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
          · have hk : k ≠ 0 := by omega
            have hdiv : (2 * k) / 2 = k := by omega
            rw [hdiv] at hsz hle_arg hmax
            rw [safeRecOnNotation_two_mul g h₀ h₁ hk]
            have hstep := hp0 (k ::ᵥ xs') (vecSnoc ys (safeRecOnNotation g h₀ h₁ (k ::ᵥ xs') ys))
            rw [vecBitLengthSum_cons] at hstep
            have hp0_le : p0.eval (k.size + vecBitLengthSum xs') ≤
                q.eval ((2 * k).size + vecBitLengthSum xs') := by
              have h1 : p0.eval (k.size + vecBitLengthSum xs') ≤
                  q.eval (k.size + vecBitLengthSum xs') := by
                simp only [q, Polynomial.eval_add]
                exact Nat.le_add_right _ _
              exact h1.trans (Polynomial.monotone_eval_nat q hle_arg)
            have hmul : (2 * k).size * q.eval ((2 * k).size + vecBitLengthSum xs') =
                q.eval ((2 * k).size + vecBitLengthSum xs') +
                  k.size * q.eval ((2 * k).size + vecBitLengthSum xs') := by
              rw [← hsz, Nat.add_mul, one_mul, Nat.add_comm]
            omega
          · have hdiv : (2 * k + 1) / 2 = k := by omega
            rw [hdiv] at hsz hle_arg hmax
            rw [safeRecOnNotation_two_mul_add_one]
            have hstep := hp1 (k ::ᵥ xs') (vecSnoc ys (safeRecOnNotation g h₀ h₁ (k ::ᵥ xs') ys))
            rw [vecBitLengthSum_cons] at hstep
            have hp1_le : p1.eval (k.size + vecBitLengthSum xs') ≤
                q.eval ((2 * k + 1).size + vecBitLengthSum xs') := by
              have h1 : p1.eval (k.size + vecBitLengthSum xs') ≤
                  q.eval (k.size + vecBitLengthSum xs') := by
                simp only [q, Polynomial.eval_add]
                exact Nat.le_add_left _ _
              exact h1.trans (Polynomial.monotone_eval_nat q hle_arg)
            have hmul : (2 * k + 1).size * q.eval ((2 * k + 1).size + vecBitLengthSum xs') =
                q.eval ((2 * k + 1).size + vecBitLengthSum xs') +
                  k.size * q.eval ((2 * k + 1).size + vecBitLengthSum xs') := by
              rw [← hsz, Nat.add_mul, one_mul, Nat.add_comm]
            omega
    have hsplit : xs = xs.head ::ᵥ xs.tail := (List.Vector.cons_head_tail xs).symm
    have hbound := hrec xs.head xs.tail
    rw [← hsplit] at hbound
    have hsum : vecBitLengthSum xs = xs.head.size + vecBitLengthSum xs.tail := by
      conv_lhs => rw [hsplit]
      exact vecBitLengthSum_cons xs.head xs.tail
    have hhead_le : xs.head.size ≤ vecBitLengthSum xs := by omega
    have htail_le : vecBitLengthSum xs.tail ≤ vecBitLengthSum xs := by omega
    have hpg_mono : pg.eval (vecBitLengthSum xs.tail) ≤ pg.eval (vecBitLengthSum xs) :=
      Polynomial.monotone_eval_nat pg htail_le
    have hmul_le : xs.head.size * q.eval (vecBitLengthSum xs) ≤
        vecBitLengthSum xs * q.eval (vecBitLengthSum xs) :=
      Nat.mul_le_mul_right _ hhead_le
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    rw [← hsum] at hbound
    omega

/-! ### Section 2: Exponential Non-Membership -/

private lemma sq_le_two_pow_of_four_le : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 2 * k + 1 ≤ k * k := by nlinarith
    have h2 : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
    rw [h2, pow_succ']
    omega

private lemma eval_nat_le_sum_coeff_mul_pow (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (m + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hid : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : m ^ i ≤ (m + 1) ^ p.natDegree :=
    (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos m) hid)
  exact Nat.mul_le_mul_left _ hpow

/-- Every polynomial `p : Polynomial ℕ` is eventually strictly dominated by `n ↦ 2 ^ n`
(in fact `p.eval (n + 1) < 2 ^ n` for some `n : ℕ`). -/
theorem exists_nat_poly_eval_lt_two_pow (p : Polynomial ℕ) :
    ∃ n : ℕ, p.eval (n + 1) < 2 ^ n := by
  let C : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  let B : ℕ := C + 1
  let d : ℕ := p.natDegree
  let k : ℕ := max 4 (B + d + 1)
  refine ⟨2 ^ k, ?_⟩
  have hk4 : 4 ≤ k := le_max_left _ _
  have hkBd : B + d + 1 ≤ k := le_max_right _ _
  have h1 : p.eval (2 ^ k + 1) ≤ C * (2 ^ k + 2) ^ d :=
    eval_nat_le_sum_coeff_mul_pow p (2 ^ k + 1)
  have h2 : 2 ^ k + 2 ≤ 2 ^ (k + 1) := by
    have h2k : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    rw [pow_succ']
    omega
  have h3 : C * (2 ^ k + 2) ^ d < B * (2 ^ (k + 1)) ^ d := by
    have hpow_le : (2 ^ k + 2) ^ d ≤ (2 ^ (k + 1)) ^ d := Nat.pow_le_pow_left h2 d
    have hpos : 0 < (2 ^ (k + 1)) ^ d := by positivity
    calc C * (2 ^ k + 2) ^ d
      _ ≤ C * (2 ^ (k + 1)) ^ d := Nat.mul_le_mul_left C hpow_le
      _ < B * (2 ^ (k + 1)) ^ d := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) hpos
  have h4 : B * (2 ^ (k + 1)) ^ d < 2 ^ (B + (k + 1) * d) := by
    conv_rhs => rw [pow_add, pow_mul]
    have hB : B < 2 ^ B := Nat.lt_two_pow_self
    exact Nat.mul_lt_mul_of_pos_right hB (by positivity)
  have h5 : B + (k + 1) * d ≤ k * k := by
    have hBd : B + d ≤ k := by omega
    have hd1 : d + 1 ≤ k := by omega
    calc B + (k + 1) * d
      _ = (B + d) + k * d := by ring
      _ ≤ k + k * d := Nat.add_le_add_right hBd _
      _ = k * (d + 1) := by ring
      _ ≤ k * k := Nat.mul_le_mul_left k hd1
  have h6 : 2 ^ (B + (k + 1) * d) ≤ 2 ^ (2 ^ k) :=
    Nat.pow_le_pow_right (by decide) (h5.trans (sq_le_two_pow_of_four_le k hk4))
  exact (h1.trans_lt h3).trans (h4.trans_le h6)

/-- Exponential growth `x ↦ 2 ^ x` does not belong to `Computability.BellantoniCook`. -/
theorem not_bellantoniCook_two_pow :
    ¬ BellantoniCook (fun (xs : List.Vector ℕ 1) (_ : List.Vector ℕ 0) ↦ 2 ^ xs.head) := by
  intro hbc
  obtain ⟨p, hp⟩ := hbc.exists_poly_bitLength_bound
  obtain ⟨n, hn⟩ := exists_nat_poly_eval_lt_two_pow p
  have hspec := hp ((2 ^ n) ::ᵥ List.Vector.nil) List.Vector.nil
  simp only [List.Vector.head_cons, vecBitLengthSum_cons, vecBitLengthSum_nil, add_zero,
    vecBitLengthMax_nil, size_two_pow] at hspec
  omega

/-! ### Section 3: Polynomial-Time Vector and Shift Primitives -/

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma reencode_target {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma encBinPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma encBinListPoly :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool) encodeBinaryNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma encVecPoly (m : ℕ) :
    ComputableInPolyTime (encodeBinaryNatVec m) (id : List Bool → List Bool)
      (encodeBinaryNatVec m) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_natOfBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  reencode_target computableInPolyTime_stripTrailingFalse fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

private lemma computableInPolyTime_vecToList (m : ℕ) :
    ComputableInPolyTime (encodeBinaryNatVec m) encodeBinaryNatList List.Vector.toList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun v ↦
    (encodeBinaryNatVec_def m v).symm

private lemma computableInPolyTime_vecGet (m : ℕ) (i : Fin m) :
    ComputableInPolyTime (encodeBinaryNatVec m) encodeBinaryNat (fun v ↦ v.get i) := by
  have h := ((computableInPolyTime_vecToList m).prodMk
    (pconst (ea := encodeBinaryNatVec m) (eb := unaryUnit) i.1)).comp
    computableInPolyTime_getD_binaryNatList
  refine h.of_eq fun v ↦ ?_
  dsimp only [Function.comp_apply]
  have hi : i.1 < v.toList.length := by simp [v.toList_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private lemma computableInPolyTime_vecHead (m : ℕ) :
    ComputableInPolyTime (encodeBinaryNatVec (m + 1)) encodeBinaryNat List.Vector.head :=
  (computableInPolyTime_vecGet (m + 1) 0).of_eq fun v ↦ by simp [List.Vector.get_zero]

private lemma computableInPolyTime_singleton_binaryNatList :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNatList (fun a : ℕ ↦ [a]) := by
  have h := (pconst (ea := encodeBinaryNat) (eb := unaryUnit) 1).build_binaryNatList
    (pfst (ea := encodeBinaryNat) (eb := unaryUnit))
  refine h.of_eq fun a ↦ ?_
  simp

private lemma encodeBinaryNatList_append (l₁ l₂ : List ℕ) :
    encodeBinaryNatList (l₁ ++ l₂) = encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
  simp only [encodeBinaryNatList_def, List.flatMap_append]

private lemma computableInPolyTime_vecCons (m : ℕ) :
    ComputableInPolyTime (encodeProdList encodeBinaryNat (encodeBinaryNatVec m))
      (encodeBinaryNatVec (m + 1)) (fun p ↦ p.1 ::ᵥ p.2) := by
  have h1 : ComputableInPolyTime (encodeProdList encodeBinaryNat (encodeBinaryNatVec m)) id
      (fun p : ℕ × List.Vector ℕ m ↦ encodeBinaryNatList [p.1]) :=
    (pfst.comp computableInPolyTime_singleton_binaryNatList).comp encBinListPoly
  have h2 : ComputableInPolyTime (encodeProdList encodeBinaryNat (encodeBinaryNatVec m)) id
      (fun p : ℕ × List.Vector ℕ m ↦ encodeBinaryNatVec m p.2) :=
    psnd.comp (encVecPoly m)
  refine reencode_target ((h1.prodMk h2).comp computableInPolyTime_list_append) fun ⟨a, v⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeBinaryNatVec_def, List.Vector.toList_cons,
    show a :: v.toList = [a] ++ v.toList from rfl,
    encodeBinaryNatList_append, ← encodeBinaryNatVec_def]

private lemma computableInPolyTime_vecSnoc (m : ℕ) :
    ComputableInPolyTime (encodeProdList (encodeBinaryNatVec m) encodeBinaryNat)
      (encodeBinaryNatVec (m + 1)) (fun p ↦ vecSnoc p.1 p.2) := by
  have h1 : ComputableInPolyTime (encodeProdList (encodeBinaryNatVec m) encodeBinaryNat) id
      (fun p : List.Vector ℕ m × ℕ ↦ encodeBinaryNatVec m p.1) :=
    pfst.comp (encVecPoly m)
  have h2 : ComputableInPolyTime (encodeProdList (encodeBinaryNatVec m) encodeBinaryNat) id
      (fun p : List.Vector ℕ m × ℕ ↦ encodeBinaryNatList [p.2]) :=
    (psnd.comp computableInPolyTime_singleton_binaryNatList).comp encBinListPoly
  refine reencode_target ((h1.prodMk h2).comp computableInPolyTime_list_append) fun ⟨v, a⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeBinaryNatVec_def, vecSnoc_toList, encodeBinaryNatList_append, ← encodeBinaryNatVec_def]

private lemma computableInPolyTime_vecOfFn {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {r : ℕ} {fs : Fin r → α → ℕ}
    (hfs : ∀ i, ComputableInPolyTime ea encodeBinaryNat (fs i)) :
    ComputableInPolyTime ea (encodeBinaryNatVec r) (fun x ↦ List.Vector.ofFn fun i ↦ fs i x) := by
  induction r with
  | zero =>
    refine (pconst (ea := ea) (eb := encodeBinaryNatVec 0) List.Vector.nil).of_eq fun x ↦ ?_
    ext i
    exact i.elim0
  | succ r ih =>
    have htail := ih (fs := fun i ↦ fs i.succ) (fun i ↦ hfs i.succ)
    refine (((hfs 0).prodMk htail).comp (computableInPolyTime_vecCons r)).of_eq fun x ↦ ?_
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

private lemma computableInPolyTime_vecTail (m : ℕ) :
    ComputableInPolyTime (encodeBinaryNatVec (m + 1)) (encodeBinaryNatVec m) List.Vector.tail := by
  refine (computableInPolyTime_vecOfFn (r := m)
    (fs := fun i v ↦ v.get i.succ) (fun i ↦ computableInPolyTime_vecGet (m + 1) i.succ)).of_eq ?_
  intro v
  ext i
  simp

private lemma encodeBinaryNat_eq_cons' {n : ℕ} (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma encodeBinaryNat_div_two_pow (x k : ℕ) :
    encodeBinaryNat (x / 2 ^ k) = (encodeBinaryNat x).drop k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [encodeBinaryNat_eq_cons' hx, List.drop_succ_cons, ← ih (x / 2), Nat.div_div_eq_div_mul,
        pow_succ']

private lemma computableInPolyTime_divTwoPow_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p ↦ p.1 / 2 ^ p.2) := by
  let enc := encodeProdList encodeBinaryNat unaryUnit
  let init : ℕ × ℕ → List Bool := fun p ↦ encodeBinaryNat p.1
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦ q.2.tail
  have hbound : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hinit : ComputableInPolyTime enc id init := pfst.comp encBinPoly
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id) id step :=
    psnd.comp computableInPolyTime_list_tail
  have hinv : ∀ (p : ℕ × ℕ) (j : ℕ), iterUnary step init p j = (encodeBinaryNat p.1).drop j := by
    intro p j
    induction j with
    | zero => simp [init]
    | succ j ih =>
      rw [iterUnary_succ, ih]
      simp [step, List.tail_drop]
  have hiter := hbound.iterate_unary hinit hstep Polynomial.X fun ⟨x, k⟩ j _ ↦ by
    rw [hinv (x, k) j, Polynomial.eval_X, length_encodeProdList, List.length_drop]
    omega
  refine reencode_target hiter fun ⟨x, k⟩ ↦ ?_
  rw [hinv (x, k) k, encodeBinaryNat_div_two_pow]

private lemma computableInPolyTime_bcSucc (b : Bool) :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat (bcSucc b) := by
  have h2 : ComputableInPolyTime encodeBinaryNat encodeBinaryNat (fun y ↦ y + y) :=
    ((computableInPolyTime_id encodeBinaryNat).prodMk
      (computableInPolyTime_id encodeBinaryNat)).comp computableInPolyTime_add_binary
  cases b
  · exact h2.of_eq fun y ↦ by simp [bcSucc_def]; omega
  · exact ((h2.prodMk (pconst 1)).comp computableInPolyTime_add_binary).of_eq fun y ↦ by
      simp [bcSucc_def]; omega

private lemma computableInPolyTime_bcPred :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat bcPred :=
  computableInPolyTime_divTwo_binary.of_eq fun x ↦ (bcPred_def x).symm

private lemma computableInPolyTime_bcCond_vec :
    ComputableInPolyTime (encodeBinaryNatVec 4) encodeBinaryNat
      (fun ys ↦ bcCond (ys.get 0) (ys.get 1) (ys.get 2) (ys.get 3)) := by
  have hw := computableInPolyTime_vecGet 4 0
  have hx := computableInPolyTime_vecGet 4 1
  have hy := computableInPolyTime_vecGet 4 2
  have hz := computableInPolyTime_vecGet 4 3
  have hzero : ComputableInPolyTime (encodeBinaryNatVec 4) encodeBool
      (fun ys : List.Vector ℕ 4 ↦ decide (ys.get 0 = 0)) :=
    (hw.prodMk (pconst 0)).comp computableInPolyTime_eq_binary
  have hodd : ComputableInPolyTime (encodeBinaryNatVec 4) encodeBool
      (fun ys : List.Vector ℕ 4 ↦ decide (ys.get 0 % 2 = 1)) :=
    hw.comp computableInPolyTime_modTwo_binary
  refine (ComputableInPolyTime.ite hzero hx (ComputableInPolyTime.ite hodd hz hy)).of_eq fun ys ↦ ?_
  simp only [bcCond_def, List.Vector.get_zero]
  by_cases h0 : ys.head = 0
  · simp [h0]
  · by_cases hmod : ys.head % 2 = 0
    · simp [h0, hmod]
    · have hone : ys.head % 2 = 1 := by omega
      simp [h0, hone]

/-! ### Section 4: Polynomial-Time Soundness -/

private lemma div_two_pow_ne_zero_of_lt_size {x r : ℕ} (hr : r < x.size) : x / 2 ^ r ≠ 0 := by
  have hxne : x ≠ 0 := by
    intro h0
    subst h0
    simp at hr
  have hge : 2 ^ (x.size - 1) ≤ x := by
    by_contra hlt
    push Not at hlt
    have hle : x.size ≤ x.size - 1 := Nat.size_le.mpr hlt
    have hpos : 0 < x.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hxne)
    omega
  have hpow : 2 ^ r ≤ 2 ^ (x.size - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle : 2 ^ r ≤ x := hpow.trans hge
  have hpos : 1 ≤ x / 2 ^ r := Nat.div_pos hle (by positivity)
  omega

/-- Two-sorted polynomial-time soundness: every function in `Computability.BellantoniCook` is
computable in polynomial time (`Computability.FPTimeTwoSorted`). -/
theorem BellantoniCook.fpTimeTwoSorted {m n : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ} (hf : BellantoniCook f) :
    FPTimeTwoSorted f := by
  induction hf with
  | zero =>
    exact fpTimeTwoSorted_iff.mpr (pconst 0)
  | @projNormal m n j =>
    exact fpTimeTwoSorted_iff.mpr (pfst.comp (computableInPolyTime_vecGet m j))
  | @projSafe m n j =>
    exact fpTimeTwoSorted_iff.mpr (psnd.comp (computableInPolyTime_vecGet n j))
  | succ b =>
    exact fpTimeTwoSorted_iff.mpr
      ((psnd.comp (computableInPolyTime_vecHead 0)).comp (computableInPolyTime_bcSucc b))
  | pred =>
    exact fpTimeTwoSorted_iff.mpr
      ((psnd.comp (computableInPolyTime_vecHead 0)).comp computableInPolyTime_bcPred)
  | cond =>
    exact fpTimeTwoSorted_iff.mpr (psnd.comp computableInPolyTime_bcCond_vec)
  | @comp r s m n h gs ts _ _ _ ihh ihgs ihts =>
    rw [fpTimeTwoSorted_iff] at ihh ⊢
    let enc := encodeProdList (encodeBinaryNatVec m) (encodeBinaryNatVec n)
    have hgs' : ∀ i : Fin r, ComputableInPolyTime enc encodeBinaryNat
        (fun p : List.Vector ℕ m × List.Vector ℕ n ↦ gs i p.1 List.Vector.nil) := by
      intro i
      have hi := fpTimeTwoSorted_iff.mp (ihgs i)
      exact (pfst.prodMk (pconst List.Vector.nil)).comp hi
    have hts' : ∀ j : Fin s, ComputableInPolyTime enc encodeBinaryNat
        (fun p : List.Vector ℕ m × List.Vector ℕ n ↦ ts j p.1 p.2) :=
      fun j ↦ fpTimeTwoSorted_iff.mp (ihts j)
    have hG := computableInPolyTime_vecOfFn hgs'
    have hT := computableInPolyTime_vecOfFn hts'
    exact (hG.prodMk hT).comp ihh
  | @srec m n g h₀ h₁ hg hh₀ hh₁ ihg ih₀ ih₁ =>
    obtain ⟨P, hP⟩ := (BellantoniCook.srec hg hh₀ hh₁).exists_poly_bitLength_bound
    rw [fpTimeTwoSorted_iff] at ihg ih₀ ih₁ ⊢
    let enc := encodeProdList (encodeBinaryNatVec (m + 1)) (encodeBinaryNatVec n)
    let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
    let bound : List.Vector ℕ (m + 1) × List.Vector ℕ n → ℕ :=
      fun p ↦ (encodeBinaryNat p.1.head).length
    let init : List.Vector ℕ (m + 1) × List.Vector ℕ n → List Bool :=
      fun p ↦ encodeBinaryNat (g p.1.tail p.2)
    let step : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool → List Bool := fun q ↦
      let x := q.1.1.1.head
      let xs := q.1.1.1.tail
      let ys := q.1.1.2
      let k := (encodeBinaryNat x).length - q.1.2
      let u := x / 2 ^ k
      let v := x / 2 ^ (k - 1)
      let acc := natOfBits q.2
      encodeBinaryNat (if decide (v % 2 = 1) then h₁ (u ::ᵥ xs) (vecSnoc ys acc)
        else h₀ (u ::ᵥ xs) (vecSnoc ys acc))
    have hbound : ComputableInPolyTime enc unaryUnit bound :=
      (pfst.comp (computableInPolyTime_vecHead m)).comp computableInPolyTime_natBitLength_binary
    have hinit : ComputableInPolyTime enc id init :=
      (((pfst.comp (computableInPolyTime_vecTail m)).prodMk psnd).comp ihg).comp encBinPoly
    have hx : ComputableInPolyTime encStep encodeBinaryNat
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦ q.1.1.1.head) :=
      (pfst.comp (pfst.comp pfst)).comp (computableInPolyTime_vecHead m)
    have hxs : ComputableInPolyTime encStep (encodeBinaryNatVec m)
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦ q.1.1.1.tail) :=
      (pfst.comp (pfst.comp pfst)).comp (computableInPolyTime_vecTail m)
    have hys : ComputableInPolyTime encStep (encodeBinaryNatVec n)
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦ q.1.1.2) :=
      pfst.comp (pfst.comp psnd)
    have hk : ComputableInPolyTime encStep unaryUnit
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦
          (encodeBinaryNat q.1.1.1.head).length - q.1.2) :=
      ((hx.comp computableInPolyTime_natBitLength_binary).prodMk (pfst.comp psnd)).comp
        computableInPolyTime_sub_unary
    have hkm1 : ComputableInPolyTime encStep unaryUnit
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦
          ((encodeBinaryNat q.1.1.1.head).length - q.1.2) - 1) :=
      (hk.prodMk (pconst 1)).comp computableInPolyTime_sub_unary
    have hu : ComputableInPolyTime encStep encodeBinaryNat
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦
          q.1.1.1.head / 2 ^ ((encodeBinaryNat q.1.1.1.head).length - q.1.2)) :=
      (hx.prodMk hk).comp computableInPolyTime_divTwoPow_binary
    have hv : ComputableInPolyTime encStep encodeBinaryNat
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦
          q.1.1.1.head / 2 ^ (((encodeBinaryNat q.1.1.1.head).length - q.1.2) - 1)) :=
      (hx.prodMk hkm1).comp computableInPolyTime_divTwoPow_binary
    have hcond : ComputableInPolyTime encStep encodeBool
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦
          decide (q.1.1.1.head / 2 ^ (((encodeBinaryNat q.1.1.1.head).length - q.1.2) - 1) % 2 =
            1)) :=
      hv.comp computableInPolyTime_modTwo_binary
    have harg1 : ComputableInPolyTime encStep (encodeBinaryNatVec (m + 1))
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦
          (q.1.1.1.head / 2 ^ ((encodeBinaryNat q.1.1.1.head).length - q.1.2)) ::ᵥ
            q.1.1.1.tail) :=
      (hu.prodMk hxs).comp (computableInPolyTime_vecCons m)
    have harg2 : ComputableInPolyTime encStep (encodeBinaryNatVec (n + 1))
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦
          vecSnoc q.1.1.2 (natOfBits q.2)) :=
      (hys.prodMk (psnd.comp computableInPolyTime_natOfBits)).comp
        (computableInPolyTime_vecSnoc n)
    have hstep0 : ComputableInPolyTime encStep encodeBinaryNat
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦
          h₀ ((q.1.1.1.head / 2 ^ ((encodeBinaryNat q.1.1.1.head).length - q.1.2)) ::ᵥ
            q.1.1.1.tail) (vecSnoc q.1.1.2 (natOfBits q.2))) :=
      (harg1.prodMk harg2).comp ih₀
    have hstep1 : ComputableInPolyTime encStep encodeBinaryNat
        (fun q : ((List.Vector ℕ (m + 1) × List.Vector ℕ n) × ℕ) × List Bool ↦
          h₁ ((q.1.1.1.head / 2 ^ ((encodeBinaryNat q.1.1.1.head).length - q.1.2)) ::ᵥ
            q.1.1.1.tail) (vecSnoc q.1.1.2 (natOfBits q.2))) :=
      (harg1.prodMk harg2).comp ih₁
    have hstep : ComputableInPolyTime encStep id step :=
      (ComputableInPolyTime.ite hcond hstep1 hstep0).comp encBinPoly
    have hinv : ∀ (p : List.Vector ℕ (m + 1) × List.Vector ℕ n) (j : ℕ), j ≤ bound p →
        iterUnary step init p j =
          encodeBinaryNat (safeRecOnNotation g h₀ h₁
            ((p.1.head / 2 ^ (bound p - j)) ::ᵥ p.1.tail) p.2) := by
      intro p j hj
      induction j with
      | zero =>
        simp only [iterUnary_zero, init, Nat.sub_zero, bound, length_encodeBinaryNat]
        have hlt : p.1.head < 2 ^ p.1.head.size := Nat.size_le.mp le_rfl
        rw [Nat.div_eq_of_lt hlt, safeRecOnNotation_zero]
      | succ j ih =>
        rw [iterUnary_succ, ih (Nat.le_of_succ_le hj)]
        dsimp only [step, bound]
        rw [natOfBits_encodeBinaryNat]
        set x := p.1.head
        set xs := p.1.tail
        set ys := p.2
        set L := (encodeBinaryNat x).length
        set k := L - j
        have hL : L = x.size := length_encodeBinaryNat x
        have hjL : j < L := hj
        have hk1 : 1 ≤ k := by omega
        have hkm1_eq : L - (j + 1) = k - 1 := by omega
        have hv_div : (x / 2 ^ (k - 1)) / 2 = x / 2 ^ k := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ, show k - 1 + 1 = k by omega]
        have hv_ne : x / 2 ^ (k - 1) ≠ 0 :=
          div_two_pow_ne_zero_of_lt_size (by omega)
        rw [hkm1_eq]
        rcases Nat.even_or_odd' (x / 2 ^ (k - 1)) with ⟨u, hu_eq | hu_eq⟩
        · have hu_val : x / 2 ^ k = u := by rw [← hv_div, hu_eq]; omega
          have hu_ne : u ≠ 0 := by omega
          have hmod : (x / 2 ^ (k - 1)) % 2 = 0 := by omega
          simp only [hmod, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, hu_val]
          rw [hu_eq, safeRecOnNotation_two_mul g h₀ h₁ hu_ne]
        · have hu_val : x / 2 ^ k = u := by rw [← hv_div, hu_eq]; omega
          have hmod : (x / 2 ^ (k - 1)) % 2 = 1 := by omega
          simp only [hmod, decide_true, ↓reduceIte, hu_val]
          rw [hu_eq, safeRecOnNotation_two_mul_add_one]
    have hiter := hbound.iterate_unary hinit hstep (P + Polynomial.X) fun p j hj ↦ by
      rw [hinv p j hj, length_encodeBinaryNat]
      have h1 := hP ((p.1.head / 2 ^ (bound p - j)) ::ᵥ p.1.tail) p.2
      have hdiv_sz : (p.1.head / 2 ^ (bound p - j)).size ≤ p.1.head.size :=
        Nat.size_le_size (Nat.div_le_self _ _)
      have hsum_le : vecBitLengthSum ((p.1.head / 2 ^ (bound p - j)) ::ᵥ p.1.tail) ≤
          vecBitLengthSum p.1 := by
        rw [vecBitLengthSum_cons]
        have hsplit : vecBitLengthSum p.1 = p.1.head.size + vecBitLengthSum p.1.tail := by
          conv_lhs => rw [← List.Vector.cons_head_tail p.1]
          exact vecBitLengthSum_cons p.1.head p.1.tail
        omega
      have hlen1 : vecBitLengthSum p.1 ≤ (enc p).length := by
        dsimp only [enc]
        rw [length_encodeProdList, length_encodeBinaryNatVec]
        omega
      have hlen2 : vecBitLengthMax p.2 ≤ (enc p).length := by
        dsimp only [enc]
        rw [length_encodeProdList, length_encodeBinaryNatVec, length_encodeBinaryNatVec]
        have hms := vecBitLengthMax_le_vecBitLengthSum p.2
        omega
      have hPmono : P.eval (vecBitLengthSum ((p.1.head / 2 ^ (bound p - j)) ::ᵥ p.1.tail)) ≤
          P.eval (enc p).length :=
        Polynomial.monotone_eval_nat P (hsum_le.trans hlen1)
      simp only [Polynomial.eval_add, Polynomial.eval_X]
      omega
    refine reencode_target hiter fun p ↦ ?_
    rw [hinv p (bound p) le_rfl, Nat.sub_self, pow_zero, Nat.div_one, List.Vector.cons_head_tail]

/-- Single-sorted polynomial-time soundness: every function `f(xs;)` in
`Computability.BellantoniCook` (with zero safe arguments) belongs to `Computability.FPTime`. -/
theorem BellantoniCook.fpTime {m : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ 0 → ℕ} (hf : BellantoniCook f) :
    FPTime (fun xs ↦ f xs List.Vector.nil) := by
  rw [fpTime_iff]
  have h2 := fpTimeTwoSorted_iff.mp hf.fpTimeTwoSorted
  exact ((computableInPolyTime_id (encodeBinaryNatVec m)).prodMk
    (pconst (ea := encodeBinaryNatVec m) (eb := encodeBinaryNatVec 0) List.Vector.nil)).comp h2

end Computability
