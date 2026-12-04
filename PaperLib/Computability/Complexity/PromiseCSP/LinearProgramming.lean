module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
import PaperLib.Computability.Complexity.PromiseCSP.RoundedEllipsoid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khachiyan's Theorem: Rational Linear-Programming Feasibility is in `P`

This module proves **Khachiyan's theorem** (1979) under standard Lean axioms: deciding feasibility
of finite systems of integer-coefficient linear inequalities over $\mathbb{Q}$
(`Cslib.Complexity.LPFeasibility`) belongs to deterministic polynomial time `P` on multi-tape
Turing machines (`lpFeasibility_mem_P`).

Given a constraint system $C = \{a_i^\top x \le b_i\}_{i < m}$ of encoded bit-length $s \ge 1$,
every row has length at most $s$ and all entries satisfy $|a_{i,j}|, |b_i| \le 2^s$. Using the
Cramer basic-solution and integer Farkas certificate bounds $N_1, N_2 \le 2^E$ with
$E = (3 s + 3) \cdot 6 s$ (`Matrix.exists_int_mulVec_le`,
`Matrix.exists_int_farkas_certificate`), we perturb and bound the system with multiplier
$Q = 2^{E + s + 1}$:
$$Q\, a_i^\top x \le Q\, b_i + 1 \quad (i < m), \qquad -2^E - 1 \le x_j \le 2^E + 1 \quad (j < s).$$
This polyhedron lies inside the Euclidean ball $B(0, 2^L)$ for $L = E + 3 s + 5$, contains a
closed Euclidean ball $B(z, 2^{-L})$ around a basic rational solution $z = p / d$ whenever $C$ is
feasible, and is empty whenever $C$ is infeasible because an integer Farkas multiplier $y \ge 0$
with $y^\top A = 0$, $y^\top b \le -1$, and $y_i \le 2^E$ yields
$0 \le Q (y^\top b) + \sum_i y_i \le -Q + m 2^E < 0$. Applying the polynomial-time fixed-precision
dyadic rounded ellipsoid procedure `decideRoundedEllipsoid` decides `LPFeasibility` in `P`.

## Main definitions

* `PaperLib.Computability.PCSP.decideLP`: executable polynomial-time decision procedure for
  rational linear-programming feasibility `Cslib.Complexity.LPFeasibility`.
* `PaperLib.Computability.PCSP.decideNonnegEqLP` and `decideCoordPosLP`: executable polynomial-time
  decision procedures for nonnegative rational linear equations and Charnes–Cooper homogenized
  coordinate positivity.

## Main results

* `PaperLib.Computability.PCSP.decideLP_eq_true_iff`: `decideLP C = true ↔ C ∈ LPFeasibility`.
* `PaperLib.Computability.PCSP.computableInPolyTime_decideLP`: `decideLP` is computable in
  deterministic polynomial time on a multi-tape Turing machine.
* `PaperLib.Computability.PCSP.lpFeasibility_mem_P`: **Khachiyan's theorem**,
  `LPFeasibility ∈ P LPFeasibility.encSystem`.

## References

* L. G. Khachiyan, *A polynomial algorithm in linear programming*, Dokl. Akad. Nauk SSSR
  **244** (1979), 1093–1096 (Soviet Math. Dokl. **20**, 191–194).
* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986,
  ISBN 978-0-471-90854-8, Chapter 13.
* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Algorithms and Combinatorics **2**, Springer, 1988, ISBN 978-3-540-13624-8.
-/

public section

open scoped Nat

namespace PaperLib.Computability.PCSP

open Cslib.Complexity Matrix Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open PaperLib.Computability.Complexity

/-! ### Perturbed full-dimensional reduction and executable LP decision procedure -/

private def lpBasicExp (s : ℕ) : ℕ := (3 * s + 3) * (6 * s)

private def lpScaleExp (s : ℕ) : ℕ := lpBasicExp s + s + 1

private def lpRadiusExp (s : ℕ) : ℕ := lpScaleExp s + 2 * s + 4

private def lpAugRows (C : List LinearInequality) (s : ℕ) : List (List ℤ) :=
  let Q : ℤ := (2 : ℤ) ^ lpScaleExp s
  let orig := C.map fun c => (List.range s).map fun j => Q * c.coeffs.getD j 0
  let posBox := (List.range s).map fun k =>
    (List.range s).map fun j => if j = k then (1 : ℤ) else 0
  let negBox := (List.range s).map fun k =>
    (List.range s).map fun j => if j = k then (-1 : ℤ) else 0
  orig ++ (posBox ++ negBox)

private def lpAugRhs (C : List LinearInequality) (s : ℕ) : List ℤ :=
  let Q : ℤ := (2 : ℤ) ^ lpScaleExp s
  let B : ℤ := (2 : ℤ) ^ lpBasicExp s + 1
  (C.map fun c => Q * c.bound + 1) ++ ((List.range (2 * s)).map fun _ => B)

/-- Executable polynomial-time decision procedure for rational linear-programming feasibility
`Cslib.Complexity.LPFeasibility` via Khachiyan's rounded ellipsoid method. -/
def decideLP (C : List LinearInequality) : Bool :=
  let s := (LPFeasibility.encSystem C).length
  if s = 0 then true
  else decideRoundedEllipsoid s (lpRadiusExp s) (lpAugRows C s) (lpAugRhs C s)

/-! ### Encoding size bounds and characterization of the perturbed polyhedron -/

private theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem factorial_mul_pow_le {k l s B : ℕ} (hk : k ≤ 3 * s) (hl : l ≤ s + 1)
    (hB : B + 1 ≤ 2 ^ (s + 1)) :
    k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ 2 ^ lpBasicExp s := by
  set M := 2 ^ (3 * s + 3)
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hkM : k ≤ M := (by omega : k ≤ 3 * s + 3).trans Nat.lt_two_pow_self.le
  have hbase : l * (B + 1) ^ 2 + 1 ≤ M := by
    have h1 : l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := by
      have : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (s + 1) := (by omega : l + 1 ≤ s + 2).trans Nat.lt_two_pow_self
    have h3 : (B + 1) ^ 2 ≤ 2 ^ (2 * s + 2) :=
      (Nat.pow_le_pow_left hB 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := h1
      _ ≤ 2 ^ (s + 1) * 2 ^ (2 * s + 2) := Nat.mul_le_mul h2 h3
      _ = M := by dsimp only [M]; rw [← pow_add]; ring_nf
  calc k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ M ^ k * M ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkM k))
          (Nat.pow_le_pow_left hbase k)
    _ = M ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ M ^ (6 * s) := Nat.pow_le_pow_right hM1 (by omega)
    _ = 2 ^ lpBasicExp s := by dsimp only [M, lpBasicExp]; rw [← pow_mul]

private theorem lp_entry_abs_le {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C)
    {z : ℤ} (hz : z ∈ c.coeffs ∨ z = c.bound) :
    |z| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) := by
  have hlen : (encIntBin z).length ≤ (LPFeasibility.encSystem C).length := by
    refine le_trans ?_ (length_le_encList_of_mem _ hc)
    rcases hz with hz | rfl
    · exact (length_le_encList_of_mem _ hz).trans (encLinearInequality_coeffs_length_le c)
    · exact encLinearInequality_bound_length_le c
  rw [length_encIntBin] at hlen
  have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have h2 : 2 ^ z.natAbs.size ≤ 2 ^ (LPFeasibility.encSystem C).length :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Int.natCast_natAbs]
  exact_mod_cast (h1.trans_le h2).le

private theorem lp_coeffs_len_le {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.coeffs.length ≤ (LPFeasibility.encSystem C).length :=
  (length_le_length_encList _ _).trans
    ((encLinearInequality_coeffs_length_le c).trans (length_le_encList_of_mem _ hc))

private theorem lp_abs_matrix_le (C : List LinearInequality) (n : ℕ)
    (i : Fin C.length) (j : Fin n) :
    |LPFeasibility.matrix C n i j| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) := by
  simp only [LPFeasibility.matrix, of_apply]
  by_cases hj : j.val < C[i.val].coeffs.length
  · exact lp_entry_abs_le (List.getElem_mem i.isLt)
      (Or.inl (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))
  · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity

private theorem lp_abs_rhs_le (C : List LinearInequality) (i : Fin C.length) :
    |LPFeasibility.rhs C i| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) :=
  lp_entry_abs_le (List.getElem_mem i.isLt) (Or.inr rfl)

private theorem mem_lpAugPolyhedron_iff (C : List LinearInequality) (s : ℕ) (x : Fin s → ℝ) :
    x ∈ intPolyhedron s (lpAugRows C s) (lpAugRhs C s) ↔
      (∀ i : Fin C.length,
        (2 : ℝ) ^ lpScaleExp s *
            (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j) ≤
          (2 : ℝ) ^ lpScaleExp s * (C[i.val].bound : ℝ) + 1) ∧
      (∀ k : Fin s, |x k| ≤ (2 : ℝ) ^ lpBasicExp s + 1) := by
  have hlen : (lpAugRows C s).length = C.length + (s + s) := by
    simp [lpAugRows]
  have hrow_orig : ∀ i : Fin C.length,
      (∑ j : Fin s, (((lpAugRows C s).getD i.val []).getD j.val 0 : ℝ) * x j ≤
        ((lpAugRhs C s).getD i.val 0 : ℝ)) ↔
      (2 : ℝ) ^ lpScaleExp s * (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j) ≤
        (2 : ℝ) ^ lpScaleExp s * (C[i.val].bound : ℝ) + 1 := fun i => by
    have hr : (lpAugRows C s).getD i.val [] =
        (List.range s).map fun j => (2 : ℤ) ^ lpScaleExp s * C[i.val].coeffs.getD j 0 := by
      dsimp only [lpAugRows]
      rw [List.getD_append _ _ _ _ (by simp [i.isLt]),
        List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map]
    have hb : (lpAugRhs C s).getD i.val 0 = (2 : ℤ) ^ lpScaleExp s * C[i.val].bound + 1 := by
      dsimp only [lpAugRhs]
      rw [List.getD_append _ _ _ _ (by simp [i.isLt]),
        List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map]
    rw [hr, hb, Finset.mul_sum]
    have hsum : (∑ j : Fin s,
        ((((List.range s).map fun j => (2 : ℤ) ^ lpScaleExp s * C[i.val].coeffs.getD j 0).getD
          j.val 0 : ℤ) : ℝ) * x j) =
        ∑ j : Fin s, (2 : ℝ) ^ lpScaleExp s * ((C[i.val].coeffs.getD j.val 0 : ℝ) * x j) :=
      Finset.sum_congr rfl fun j _ => by
        rw [getD_map_range _ 0 j.isLt]; push_cast; ring
    rw [hsum]; push_cast; rfl
  have hrow_pos : ∀ k : Fin s,
      (∑ j : Fin s, (((lpAugRows C s).getD (C.length + k.val) []).getD j.val 0 : ℝ) * x j ≤
        ((lpAugRhs C s).getD (C.length + k.val) 0 : ℝ)) ↔
      x k ≤ (2 : ℝ) ^ lpBasicExp s + 1 := fun k => by
    have hr : (lpAugRows C s).getD (C.length + k.val) [] =
        (List.range s).map fun j => if j = k.val then (1 : ℤ) else 0 := by
      dsimp only [lpAugRows]
      rw [List.getD_append_right _ _ _ _ (by simp),
        show C.length + k.val - (C.map _).length = k.val by simp,
        List.getD_append _ _ _ _ (by simp [k.isLt]), getD_map_range _ [] k.isLt]
    have hb : (lpAugRhs C s).getD (C.length + k.val) 0 = (2 : ℤ) ^ lpBasicExp s + 1 := by
      dsimp only [lpAugRhs]
      rw [List.getD_append_right _ _ _ _ (by simp),
        show C.length + k.val - (C.map _).length = k.val by simp,
        getD_map_range _ 0 (by omega)]
    rw [hr, hb]
    have hsum : (∑ j : Fin s,
        ((((List.range s).map fun j => if j = k.val then (1 : ℤ) else 0).getD
          j.val 0 : ℤ) : ℝ) * x j) = x k := by
      rw [Fintype.sum_eq_single k fun j hj => by
        rw [getD_map_range _ 0 j.isLt]
        have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
        simp [hne]]
      rw [getD_map_range _ 0 k.isLt]; simp
    rw [hsum]; push_cast; rfl
  have hrow_neg : ∀ k : Fin s,
      (∑ j : Fin s, (((lpAugRows C s).getD (C.length + s + k.val) []).getD j.val 0 : ℝ) * x j ≤
        ((lpAugRhs C s).getD (C.length + s + k.val) 0 : ℝ)) ↔
      -x k ≤ (2 : ℝ) ^ lpBasicExp s + 1 := fun k => by
    have hr : (lpAugRows C s).getD (C.length + s + k.val) [] =
        (List.range s).map fun j => if j = k.val then (-1 : ℤ) else 0 := by
      dsimp only [lpAugRows]
      rw [List.getD_append_right _ _ _ _ (by simp; omega),
        show C.length + s + k.val - (C.map _).length = s + k.val by simp; omega,
        List.getD_append_right _ _ _ _ (by simp),
        show s + k.val - ((List.range s).map _).length = k.val by simp,
        getD_map_range _ [] k.isLt]
    have hb : (lpAugRhs C s).getD (C.length + s + k.val) 0 = (2 : ℤ) ^ lpBasicExp s + 1 := by
      dsimp only [lpAugRhs]
      rw [List.getD_append_right _ _ _ _ (by simp; omega),
        show C.length + s + k.val - (C.map _).length = s + k.val by simp; omega,
        getD_map_range _ 0 (by omega)]
    rw [hr, hb]
    have hsum : (∑ j : Fin s,
        ((((List.range s).map fun j => if j = k.val then (-1 : ℤ) else 0).getD
          j.val 0 : ℤ) : ℝ) * x j) = -x k := by
      rw [Fintype.sum_eq_single k fun j hj => by
        rw [getD_map_range _ 0 j.isLt]
        have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
        simp [hne]]
      rw [getD_map_range _ 0 k.isLt]; simp
    rw [hsum]; push_cast; rfl
  constructor
  · intro hx
    refine ⟨fun i => (hrow_orig i).mp (hx i.val (by rw [hlen]; omega)), fun k => ?_⟩
    have hp := (hrow_pos k).mp (hx (C.length + k.val) (by rw [hlen]; omega))
    have hn := (hrow_neg k).mp (hx (C.length + s + k.val) (by rw [hlen]; omega))
    exact abs_le.mpr ⟨by linarith, hp⟩
  · rintro ⟨horig, hbox⟩ idx hidx
    rw [hlen] at hidx
    by_cases h1 : idx < C.length
    · exact (hrow_orig ⟨idx, h1⟩).mpr (horig ⟨idx, h1⟩)
    · by_cases h2 : idx < C.length + s
      · let k : Fin s := ⟨idx - C.length, by omega⟩
        have heq : idx = C.length + k.val := by dsimp only [k]; omega
        rw [heq]; exact (hrow_pos k).mpr (abs_le.mp (hbox k)).2
      · let k : Fin s := ⟨idx - C.length - s, by omega⟩
        have heq : idx = C.length + s + k.val := by dsimp only [k]; omega
        rw [heq]; exact (hrow_neg k).mpr (by linarith [(abs_le.mp (hbox k)).1])

/-! ### Correctness and polynomial-time complexity of `decideLP` -/

/-- `decideLP C = true` if and only if the integer-coefficient linear inequality system `C` admits
a rational solution (`C ∈ Cslib.Complexity.LPFeasibility`). -/
theorem decideLP_eq_true_iff (C : List LinearInequality) :
    decideLP C = true ↔ C ∈ LPFeasibility := by
  dsimp only [decideLP]
  set s := (LPFeasibility.encSystem C).length with hs_def
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte, true_iff]
    have hCnil : C = [] := by
      have hcl : C.length ≤ s := length_le_length_encList _ C
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hCnil]; exact ⟨0, by simp⟩
  simp only [hs0, ↓reduceIte]
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
  set E := lpBasicExp s
  set qExp := lpScaleExp s
  set L := lpRadiusExp s
  have hL1 : 1 ≤ L := by dsimp only [L, lpRadiusExp]; omega
  have hrow : ∀ c ∈ C, c.coeffs.length ≤ s := fun _ hc => lp_coeffs_len_le hc
  have hm_le : C.length ≤ s := length_le_length_encList _ C
  have h2s_gt : s < 2 ^ s := Nat.lt_two_pow_self
  have h2s_pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  constructor
  · intro hdec
    obtain ⟨x, hx⟩ := decideRoundedEllipsoid_sound s L (lpAugRows C s) (lpAugRhs C s) hdec
    obtain ⟨horig, _⟩ := (mem_lpAugPolyhedron_iff C s x).mp hx
    by_contra hnot
    have hnoQ : ¬ ∃ xQ : Fin s → ℚ,
        (LPFeasibility.matrix C s).map (Int.cast : ℤ → ℚ) *ᵥ xQ ≤
          fun i => (LPFeasibility.rhs C i : ℚ) :=
      fun h => hnot ((LPFeasibility.mem_iff_exists_mulVec_le hrow).mpr h)
    obtain ⟨y, hy0, hyA, hyb, hyN⟩ :=
      exists_int_farkas_certificate (lp_abs_matrix_le C s) (lp_abs_rhs_le C) hnoQ
    simp only [Fintype.card_fin] at hyN
    have hN2 : (C.length ! * ((s + 1) * (2 ^ s + 1) ^ 2 + 1) ^ C.length : ℕ) ≤ 2 ^ E :=
      factorial_mul_pow_le (by omega) le_rfl (by rw [pow_succ]; omega)
    have hy_le : ∀ i : Fin C.length, (y i : ℝ) ≤ (2 : ℝ) ^ E := fun i => by
      have hz : y i ≤ ((2 ^ E : ℕ) : ℤ) := (hyN i).trans (by exact_mod_cast hN2)
      exact_mod_cast hz
    have hy_nn : ∀ i : Fin C.length, (0 : ℝ) ≤ (y i : ℝ) := fun i => by exact_mod_cast hy0 i
    set Q : ℝ := (2 : ℝ) ^ qExp
    have hsum_ineq :
        ∑ i : Fin C.length, (y i : ℝ) *
            (Q * ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j) ≤
          ∑ i : Fin C.length, (y i : ℝ) * (Q * (C[i.val].bound : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (horig i) (hy_nn i)
    have hlhs0 : ∑ i : Fin C.length, (y i : ℝ) *
        (Q * ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j) = 0 := by
      calc ∑ i : Fin C.length, (y i : ℝ) *
              (Q * ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j)
          = ∑ i : Fin C.length, ∑ j : Fin s,
              Q * ((y i : ℝ) * (C[i.val].coeffs.getD j.val 0 : ℝ)) * x j :=
            Finset.sum_congr rfl fun i _ => by
              simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin s, Q *
              (∑ i : Fin C.length, (y i : ℝ) * (C[i.val].coeffs.getD j.val 0 : ℝ)) * x j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by simp only [Finset.mul_sum, Finset.sum_mul]
        _ = 0 := Finset.sum_eq_zero fun j _ => by
            have hj0 : ∑ i : Fin C.length, y i * C[i.val].coeffs.getD j.val 0 = 0 :=
              congrFun hyA j
            have hjR : ∑ i : Fin C.length, (y i : ℝ) * (C[i.val].coeffs.getD j.val 0 : ℝ) = 0 := by
              exact_mod_cast hj0
            rw [hjR, mul_zero, zero_mul]
    have hyb_le : ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ -1 := by
      have hz : y ⬝ᵥ LPFeasibility.rhs C ≤ -1 := by omega
      exact_mod_cast hz
    have hrhs_eq : ∑ i : Fin C.length, (y i : ℝ) * (Q * (C[i.val].bound : ℝ) + 1) =
        Q * ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) + ∑ i : Fin C.length, (y i : ℝ) := by
      simp only [dotProduct, LPFeasibility.rhs, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hysum_lt : ∑ i : Fin C.length, (y i : ℝ) < Q := by
      have h1 : ∑ i : Fin C.length, (y i : ℝ) ≤ (C.length : ℝ) * (2 : ℝ) ^ E := by
        calc ∑ i : Fin C.length, (y i : ℝ) ≤ ∑ _i : Fin C.length, (2 : ℝ) ^ E :=
              Finset.sum_le_sum fun i _ => hy_le i
          _ = (C.length : ℝ) * (2 : ℝ) ^ E := by simp
      have hcl_lt : (C.length : ℝ) < (2 : ℝ) ^ (s + 1) := by
        have hn : C.length < 2 ^ (s + 1) := by
          have : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        exact_mod_cast hn
      calc ∑ i : Fin C.length, (y i : ℝ) ≤ (C.length : ℝ) * (2 : ℝ) ^ E := h1
        _ < (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ E :=
            mul_lt_mul_of_pos_right hcl_lt (by positivity)
        _ = Q := by dsimp only [Q, qExp, lpScaleExp]; rw [← pow_add]; congr 1; ring
    have hQnn : 0 ≤ Q := by positivity
    have hQyb : Q * ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ -Q := by
      linarith [mul_le_mul_of_nonneg_left hyb_le hQnn]
    linarith
  · intro hfeas
    have houter : intPolyhedron s (lpAugRows C s) (lpAugRhs C s) ⊆
        {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ L) ^ 2} := by
      intro x hx
      obtain ⟨_, hbox⟩ := (mem_lpAugPolyhedron_iff C s x).mp hx
      have hcoord : ∀ k : Fin s, x k ^ 2 ≤ ((2 : ℝ) ^ (E + 1)) ^ 2 := fun k => by
        have h1 : |x k| ≤ (2 : ℝ) ^ (E + 1) := by
          have h2E : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith [hbox k]
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsR : (s : ℝ) ≤ ((2 : ℝ) ^ s) ^ 2 := by
        have h1 : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h2s_gt.le
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
        nlinarith
      calc x ⬝ᵥ x = ∑ k : Fin s, x k ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _k : Fin s, ((2 : ℝ) ^ (E + 1)) ^ 2 := Finset.sum_le_sum fun k _ => hcoord k
        _ = (s : ℝ) * ((2 : ℝ) ^ (E + 1)) ^ 2 := by simp
        _ ≤ ((2 : ℝ) ^ s) ^ 2 * ((2 : ℝ) ^ (E + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hsR (by positivity)
        _ = ((2 : ℝ) ^ (E + s + 1)) ^ 2 := by rw [← mul_pow, ← pow_add]; congr 2; ring
        _ ≤ ((2 : ℝ) ^ L) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (pow_le_pow_right₀ (by norm_num)
                (by dsimp only [L, lpRadiusExp, lpScaleExp]; omega)) 2
    obtain ⟨xQ, hxQ⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hrow).mp hfeas
    obtain ⟨d, p, hd, hAp, hdN, hpN⟩ :=
      exists_int_mulVec_le (lp_abs_matrix_le C s) (lp_abs_rhs_le C) hxQ
    simp only [Fintype.card_fin] at hdN hpN
    have hN1 : ((2 * s + C.length)! * (C.length * (2 ^ s + 1) ^ 2 + 1) ^ (2 * s + C.length) :
        ℕ) ≤ 2 ^ E :=
      factorial_mul_pow_le (by omega) (by omega) (by rw [pow_succ]; omega)
    let z : Fin s → ℝ := fun j => (p j : ℝ) / (d : ℝ)
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le one_pos hdR
    have hz_abs : ∀ j : Fin s, |z j| ≤ (2 : ℝ) ^ E := fun j => by
      have hpj : |p j| ≤ ((2 ^ E : ℕ) : ℤ) := (hpN j).trans (by exact_mod_cast hN1)
      have hpR : |(p j : ℝ)| ≤ (2 : ℝ) ^ E := by exact_mod_cast hpj
      dsimp only [z]; rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      exact hpR.trans (le_mul_of_one_le_right (by positivity) hdR)
    have hz_feas : ∀ i : Fin C.length,
        ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * z j ≤ (C[i.val].bound : ℝ) := fun i => by
      have hi : ((∑ j : Fin s, C[i.val].coeffs.getD j.val 0 * p j : ℤ) : ℝ) ≤
          (d : ℝ) * (C[i.val].bound : ℝ) := by
        simpa only [mulVec, dotProduct, LPFeasibility.matrix, of_apply, LPFeasibility.rhs,
          Pi.smul_apply, smul_eq_mul, Int.cast_mul] using (Int.cast_le (R := ℝ)).mpr (hAp i)
      have hmul : (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * z j) * (d : ℝ) =
          ((∑ j : Fin s, C[i.val].coeffs.getD j.val 0 * p j : ℤ) : ℝ) := by
        rw [Finset.sum_mul, Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [z]; rw [Int.cast_mul, mul_assoc, div_mul_cancel₀ _ hd_pos.ne']
      exact le_of_mul_le_mul_right (by linarith) hd_pos
    refine decideRoundedEllipsoid_complete hs1 hL1 (lpAugRows C s) (lpAugRhs C s) houter
      (z := z) fun x hx => ?_
    rw [Set.mem_ofPred_eq] at hx
    have hdiff : ∀ j : Fin s, |x j - z j| ≤ ((2 : ℝ) ^ L)⁻¹ := fun j => by
      have hj2 : (x j - z j) ^ 2 ≤ (((2 : ℝ) ^ L)⁻¹) ^ 2 :=
        (Finset.single_le_sum (f := fun k : Fin s => (x k - z k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (by simpa [dotProduct, sq] using hx)
      exact abs_le_of_sq_le_sq hj2 (by positivity)
    rw [mem_lpAugPolyhedron_iff]
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have hsplit : ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j =
          (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * z j) +
            ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have herr : (2 : ℝ) ^ qExp *
          (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j)) ≤ 1 := by
        have hterm : ∀ j : Fin s,
            |(C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j)| ≤
              (2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹ := fun j => by
          have ha : |(C[i.val].coeffs.getD j.val 0 : ℝ)| ≤ (2 : ℝ) ^ s := by
            have haz : |C[i.val].coeffs.getD j.val 0| ≤ ((2 ^ s : ℕ) : ℤ) :=
              lp_abs_matrix_le C s i j
            exact_mod_cast haz
          rw [abs_mul]
          exact mul_le_mul ha (hdiff j) (abs_nonneg _) (by positivity)
        have hsum_le : ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j) ≤
            (s : ℝ) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹) := by
          calc ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j)
              ≤ ∑ j : Fin s, |(C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j)| :=
                Finset.sum_le_sum fun j _ => le_abs_self _
            _ ≤ ∑ _j : Fin s, (2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹ :=
                Finset.sum_le_sum fun j _ => hterm j
            _ = (s : ℝ) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹) := by simp
        have hsR : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h2s_gt.le
        calc (2 : ℝ) ^ qExp * (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j))
            ≤ (2 : ℝ) ^ qExp * ((s : ℝ) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ ≤ (2 : ℝ) ^ qExp * ((2 : ℝ) ^ s * ((2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹)) := by gcongr
          _ = (2 : ℝ) ^ (qExp + 2 * s) / (2 : ℝ) ^ L := by
              rw [div_eq_mul_inv, pow_add, two_mul, pow_add]; ring
          _ ≤ 1 := (div_le_one (by positivity)).mpr
              (pow_le_pow_right₀ (by norm_num) (by dsimp only [L, lpRadiusExp]; omega))
      rw [hsplit, mul_add]
      linarith [mul_le_mul_of_nonneg_left (hz_feas i) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ qExp)]
    · have h1 : ((2 : ℝ) ^ L)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have htri : |x k| ≤ |z k| + |x k - z k| := by
        simpa only [add_sub_cancel] using abs_add_le (z k) (x k - z k)
      linarith [hz_abs k, hdiff k]

section PolyTime

attribute [local irreducible] encIntBin

private theorem unary_eq_poly {α : Type} {E : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f E encUnary) (hg : ComputableInPolyTime g E encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) E encBool := by
  have h := bool_and.comp ((unary_le' hf hg).prod (unary_le' hg hf))
  convert h using 1; funext x; dsimp only [Function.comp_apply]
  by_cases hfg : f x = g x
  · simp [hfg]
  · rw [decide_eq_false hfg, eq_comm, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_false_iff_not]; omega

/-- `decideLP` is computable in deterministic polynomial time on a multi-tape Turing machine with
respect to `Cslib.Complexity.LPFeasibility.encSystem`. -/
@[fun_prop] theorem computableInPolyTime_decideLP :
    ComputableInPolyTime decideLP LPFeasibility.encSystem encBool := by
  let ES := LPFeasibility.encSystem
  have hs : ComputableInPolyTime (fun C => (ES C).length) ES encUnary := encoding_length ES
  have hE : ComputableInPolyTime (fun C => lpBasicExp (ES C).length) ES encUnary :=
    unary_mul' (unary_add' (unary_mul' (const 3) hs) (const 3)) (unary_mul' (const 6) hs)
  have hqExp : ComputableInPolyTime (fun C => lpScaleExp (ES C).length) ES encUnary :=
    unary_add' (unary_add' hE hs) (const 1)
  have hL : ComputableInPolyTime (fun C => lpRadiusExp (ES C).length) ES encUnary :=
    unary_add' (unary_add' hqExp (unary_mul' (const 2) hs)) (const 4)
  have hQ : ComputableInPolyTime (fun C => (2 : ℤ) ^ lpScaleExp (ES C).length) ES encIntBin :=
    intBin_pow.comp ((const (2 : ℤ)).prod hqExp)
  have hB : ComputableInPolyTime (fun C => (2 : ℤ) ^ lpBasicExp (ES C).length + 1) ES encIntBin :=
    intBin_add' (intBin_pow.comp ((const (2 : ℤ)).prod hE)) (const (1 : ℤ))
  have hcoeffs : ComputableInPolyTime LinearInequality.coeffs encLinearInequality
      (encList encIntBin) := by fun_prop
  have hbound : ComputableInPolyTime LinearInequality.bound encLinearInequality encIntBin := by
    fun_prop
  let origElem (p : List LinearInequality × LinearInequality) (j : ℕ) : ℤ :=
    (2 : ℤ) ^ lpScaleExp (ES p.1).length * p.2.coeffs.getD j 0
  have horigElem : ComputableInPolyTime (fun q => origElem q.1 q.2)
      (encPair (encPair ES encLinearInequality) encUnary) encIntBin :=
    intBin_mul'
      (hQ.comp ((fst ES encLinearInequality).comp (fst (encPair ES encLinearInequality) encUnary)))
      (listGetDWithInput
        (hcoeffs.comp ((snd ES encLinearInequality).comp
          (fst (encPair ES encLinearInequality) encUnary)))
        (snd (encPair ES encLinearInequality) encUnary) 0)
  have horigRows := mapWithInput
    (f := fun C c => (List.range (ES C).length).map (origElem (C, c))) (id' (encIn := ES))
    (mapWithInput (f := origElem) (unary_range' (hs.comp (fst ES encLinearInequality))) horigElem)
  let posElem (p : List LinearInequality × ℕ) (j : ℕ) : ℤ := if j = p.2 then 1 else 0
  have hposElem : ComputableInPolyTime (fun q => posElem q.1 q.2)
      (encPair (encPair ES encUnary) encUnary) encIntBin :=
    (ComputableInPolyTime.ite'
      (unary_eq_poly (snd (encPair ES encUnary) encUnary)
        ((snd ES encUnary).comp (fst (encPair ES encUnary) encUnary)))
      (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq
      fun _ => by simp only [posElem, Function.comp_apply, decide_eq_true_eq]
  have hposBox := mapWithInput (f := fun C k => (List.range (ES C).length).map (posElem (C, k)))
    (unary_range' hs)
    (mapWithInput (f := posElem) (unary_range' (hs.comp (fst ES encUnary))) hposElem)
  let negElem (p : List LinearInequality × ℕ) (j : ℕ) : ℤ := if j = p.2 then -1 else 0
  have hnegElem : ComputableInPolyTime (fun q => negElem q.1 q.2)
      (encPair (encPair ES encUnary) encUnary) encIntBin :=
    (ComputableInPolyTime.ite'
      (unary_eq_poly (snd (encPair ES encUnary) encUnary)
        ((snd ES encUnary).comp (fst (encPair ES encUnary) encUnary)))
      (const (encOut := encIntBin) (-1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq
      fun _ => by simp only [negElem, Function.comp_apply, decide_eq_true_eq]
  have hnegBox := mapWithInput (f := fun C k => (List.range (ES C).length).map (negElem (C, k)))
    (unary_range' hs)
    (mapWithInput (f := negElem) (unary_range' (hs.comp (fst ES encUnary))) hnegElem)
  have hrows := listAppend' horigRows (listAppend' hposBox hnegBox)
  have horigRhs := mapWithInput
    (f := fun C c => (2 : ℤ) ^ lpScaleExp (ES C).length * c.bound + 1) (id' (encIn := ES))
    (intBin_add' (intBin_mul' (hQ.comp (fst ES encLinearInequality))
      (hbound.comp (snd ES encLinearInequality))) (const (1 : ℤ)))
  have hboxRhs := mapWithInput
    (f := fun C (_ : ℕ) => (2 : ℤ) ^ lpBasicExp (ES C).length + 1)
    (unary_range' (unary_mul' (const 2) hs))
    (hB.comp (fst ES encUnary))
  have hrhs := listAppend' horigRhs hboxRhs
  have hell := computableInPolyTime_decideRoundedEllipsoid.comp
    ((hs.prod hL).prod (hrows.prod hrhs))
  have hall := ComputableInPolyTime.ite' (unary_eq_poly hs (const 0))
    (const (encOut := encBool) true) hell
  refine hall.of_enc_eq fun C => congrArg encBool ?_
  simp only [decideLP, lpAugRows, lpAugRhs, origElem, posElem, negElem,
    decide_eq_true_eq, Function.comp_apply]; rfl

end PolyTime

/-- **Khachiyan's theorem** (1979): rational linear-programming feasibility
`Cslib.Complexity.LPFeasibility` belongs to deterministic polynomial time `P` on multi-tape
Turing machines. -/
theorem lpFeasibility_mem_P : LPFeasibility ∈ P LPFeasibility.encSystem :=
  mem_P.mpr ⟨decideLP, computableInPolyTime_decideLP, fun C => (decideLP_eq_true_iff C).symm⟩

/-! ### Nonnegative rational equation systems and Charnes–Cooper coordinate positivity -/

private def unitIneq (len idx : ℕ) (sgn bnd : ℤ) : LinearInequality :=
  { coeffs := (List.range len).map fun j => if j = idx then sgn else 0, bound := bnd }

private def ineqHolds (c : LinearInequality) (x : ℕ → ℚ) : Prop :=
  ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ (c.bound : ℚ)

private theorem ineqHolds_unitIneq {len idx : ℕ} (hidx : idx < len) (sgn bnd : ℤ) (x : ℕ → ℚ) :
    ineqHolds (unitIneq len idx sgn bnd) x ↔ (sgn : ℚ) * x idx ≤ (bnd : ℚ) := by
  unfold ineqHolds unitIneq
  simp only [List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range]
  have hsum : (∑ j : Fin len,
      ((((List.range len).map fun k => if k = idx then sgn else 0).getD j.val 0 : ℤ) : ℚ) *
        x j.val) = (sgn : ℚ) * x idx := by
    rw [Fintype.sum_eq_single ⟨idx, hidx⟩ fun j hj => by
      have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
      rw [getD_map_range _ 0 j.isLt]; simp [hne] ]
    rw [getD_map_range _ 0 hidx]; simp
  rw [hsum]

private def nonnegEqToLP (nCols : ℕ) (eqs : List (List ℤ × ℤ)) : List LinearInequality :=
  (eqs.map fun e => { coeffs := (List.range nCols).map fun j => e.1.getD j 0, bound := e.2 }) ++
  ((eqs.map fun e => { coeffs := (List.range nCols).map fun j => -e.1.getD j 0, bound := -e.2 }) ++
   ((List.range nCols).map fun k => unitIneq nCols k (-1) 0))

/-- Polynomial-time decision procedure for nonnegative rational feasibility
$\exists r \in \mathbb{Q}_{\ge 0}^n,\; A r = b$ of a list of integer equations `eqs` in `nCols`
variables. -/
def decideNonnegEqLP (nCols : ℕ) (eqs : List (List ℤ × ℤ)) : Bool :=
  decideLP (nonnegEqToLP nCols eqs)

/-- `decideNonnegEqLP nCols eqs = true` if and only if the equation system `eqs` admits an entrywise
nonnegative rational solution `r : Fin nCols → ℚ`. -/
theorem decideNonnegEqLP_eq_true_iff (nCols : ℕ) (eqs : List (List ℤ × ℤ)) :
    decideNonnegEqLP nCols eqs = true ↔
      ∃ r : Fin nCols → ℚ, (∀ j, 0 ≤ r j) ∧
        ∀ e ∈ eqs, ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * r j = (e.2 : ℚ) := by
  unfold decideNonnegEqLP; rw [decideLP_eq_true_iff]
  change (∃ x : ℕ → ℚ, ∀ c ∈ nonnegEqToLP nCols eqs, ineqHolds c x) ↔ _
  have hpos : ∀ (e : List ℤ × ℤ) (x : ℕ → ℚ),
      ineqHolds { coeffs := (List.range nCols).map fun j => e.1.getD j 0, bound := e.2 } x ↔
        ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val ≤ (e.2 : ℚ) := fun e x => by
    unfold ineqHolds
    simp only [List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range]
    have h : ∀ j : Fin nCols,
        (((List.range nCols).map fun k => e.1.getD k 0).getD j.val 0 : ℚ) =
          (e.1.getD j.val 0 : ℚ) := fun j => by rw [getD_map_range _ 0 j.isLt]
    simp only [h]
  have hneg : ∀ (e : List ℤ × ℤ) (x : ℕ → ℚ),
      ineqHolds { coeffs := (List.range nCols).map fun j => -e.1.getD j 0, bound := -e.2 } x ↔
        -(∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) ≤ -(e.2 : ℚ) := fun e x => by
    unfold ineqHolds
    simp only [List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range, Int.cast_neg]
    have h : (∑ j : Fin nCols,
        ((((List.range nCols).map fun k => -e.1.getD k 0).getD j.val 0 : ℤ) : ℚ) * x j.val) =
        -(∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [getD_map_range _ 0 j.isLt]; push_cast; ring
    rw [h]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x j.val, fun j => ?_, fun e he => ?_⟩
    · have hc : unitIneq nCols j.val (-1) 0 ∈ nonnegEqToLP nCols eqs :=
        List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩))
      have h := (ineqHolds_unitIneq j.isLt (-1) 0 x).mp (hx _ hc)
      push_cast at h; linarith
    · have h1 := (hpos e x).mp (hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
      have h2 := (hneg e x).mp (hx _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))))
      linarith
  · rintro ⟨r, hr_nn, hr_eq⟩
    let x : ℕ → ℚ := fun k => if hk : k < nCols then r ⟨k, hk⟩ else 0
    have hxj : ∀ j : Fin nCols, x j.val = r j := fun j => by simp [x]
    refine ⟨x, fun c hc => ?_⟩
    simp only [nonnegEqToLP, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨k, hk, rfl⟩
    · rw [hpos]; simp only [hxj]; exact (hr_eq e he).le
    · rw [hneg]; simp only [hxj]; linarith [hr_eq e he]
    · rw [ineqHolds_unitIneq hk]; simp only [x, hk, ↓reduceDIte]; push_cast
      linarith [hr_nn ⟨k, hk⟩]

private def homogCoeffs (nCols : ℕ) (e : List ℤ × ℤ) (sgn : ℤ) : List ℤ :=
  ((List.range nCols).map fun j => sgn * e.1.getD j 0) ++ [sgn * (-e.2)]

private def coordPosLP (nCols : ℕ) (eqs : List (List ℤ × ℤ)) (j₀ : ℕ) : List LinearInequality :=
  (eqs.map fun e => { coeffs := homogCoeffs nCols e 1, bound := 0 }) ++
  ((eqs.map fun e => { coeffs := homogCoeffs nCols e (-1), bound := 0 }) ++
   (((List.range nCols).map fun k => unitIneq (nCols + 1) k (-1) 0) ++
    [unitIneq (nCols + 1) nCols (-1) (-1),
     unitIneq (nCols + 1) j₀ 1 1,
     unitIneq (nCols + 1) j₀ (-1) (-1)]))

/-- Charnes–Cooper homogenized polynomial-time decision procedure testing whether a bounded
nonnegative rational equation system `eqs` in `nCols` variables admits a solution with strictly
positive `j₀`-th coordinate. -/
def decideCoordPosLP (nCols : ℕ) (eqs : List (List ℤ × ℤ)) (j₀ : ℕ) : Bool :=
  decideLP (coordPosLP nCols eqs j₀)

private theorem ineqHolds_homog (nCols : ℕ) (e : List ℤ × ℤ) (sgn : ℤ) (x : ℕ → ℚ) :
    ineqHolds { coeffs := homogCoeffs nCols e sgn, bound := 0 } x ↔
      (sgn : ℚ) * ((∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) -
        (e.2 : ℚ) * x nCols) ≤ 0 := by
  unfold ineqHolds homogCoeffs
  have hlen : (((List.range nCols).map fun j => sgn * e.1.getD j 0) ++ [sgn * (-e.2)]).length =
      nCols + 1 := by simp
  rw [hlen, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, Int.cast_zero]
  have hfirst : (∑ j : Fin nCols,
      (((((List.range nCols).map fun k => sgn * e.1.getD k 0) ++ [sgn * (-e.2)]).getD
        j.val 0 : ℤ) : ℚ) * x j.val) =
      (sgn : ℚ) * ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_append _ _ _ _ (by simp [j.isLt]), getD_map_range _ 0 j.isLt]; push_cast; ring
  have hlast : (((((List.range nCols).map fun k => sgn * e.1.getD k 0) ++ [sgn * (-e.2)]).getD
      nCols 0 : ℤ) : ℚ) * x nCols = -((sgn : ℚ) * ((e.2 : ℚ) * x nCols)) := by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, List.length_range, Nat.sub_self, List.getD_cons_zero]
    push_cast; ring
  rw [hfirst, hlast, mul_sub, ← sub_eq_add_neg]

/-- When every nonnegative solution `r` of `eqs` satisfies `r j₀ ≤ 1`,
`decideCoordPosLP nCols eqs j₀.val = true` if and only if `eqs` admits a nonnegative rational
solution `r` with `0 < r j₀`. -/
theorem decideCoordPosLP_eq_true_iff {nCols : ℕ} (eqs : List (List ℤ × ℤ)) (j₀ : Fin nCols)
    (hub : ∀ r : Fin nCols → ℚ, (∀ j, 0 ≤ r j) →
      (∀ e ∈ eqs, ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * r j = (e.2 : ℚ)) → r j₀ ≤ 1) :
    decideCoordPosLP nCols eqs j₀.val = true ↔
      ∃ r : Fin nCols → ℚ, (∀ j, 0 ≤ r j) ∧
        (∀ e ∈ eqs, ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * r j = (e.2 : ℚ)) ∧ 0 < r j₀ := by
  unfold decideCoordPosLP; rw [decideLP_eq_true_iff]
  change (∃ x : ℕ → ℚ, ∀ c ∈ coordPosLP nCols eqs j₀.val, ineqHolds c x) ↔ _
  have hj₀ : j₀.val < nCols + 1 := Nat.lt_succ_of_lt j₀.isLt
  have hnC : nCols < nCols + 1 := Nat.lt_succ_self nCols
  constructor
  · rintro ⟨x, hx⟩
    have ht1 : 1 ≤ x nCols := by
      have h := (ineqHolds_unitIneq hnC (-1) (-1) x).mp (hx _ (by simp [coordPosLP]))
      push_cast at h; linarith
    have ht_pos : 0 < x nCols := lt_of_lt_of_le one_pos ht1
    have hxj0 : x j₀.val = 1 := by
      have h1 := (ineqHolds_unitIneq hj₀ 1 1 x).mp (hx _ (by simp [coordPosLP]))
      have h2 := (ineqHolds_unitIneq hj₀ (-1) (-1) x).mp (hx _ (by simp [coordPosLP]))
      push_cast at h1 h2; linarith
    refine ⟨fun j => x j.val / x nCols, fun j => ?_, fun e he => ?_, ?_⟩
    · have hc : unitIneq (nCols + 1) j.val (-1) 0 ∈ coordPosLP nCols eqs j₀.val :=
        List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)))
      have h := (ineqHolds_unitIneq (Nat.lt_succ_of_lt j.isLt) (-1) 0 x).mp (hx _ hc)
      push_cast at h; exact div_nonneg (by linarith) ht_pos.le
    · have h1 := (ineqHolds_homog nCols e 1 x).mp
        (hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
      have h2 := (ineqHolds_homog nCols e (-1) x).mp
        (hx _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))))
      push_cast at h1 h2
      calc ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * (x j.val / x nCols)
          = (∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) / x nCols := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
        _ = (e.2 : ℚ) * x nCols / x nCols := by congr 1; linarith
        _ = (e.2 : ℚ) := mul_div_cancel_right₀ _ ht_pos.ne'
    · dsimp only; rw [hxj0]; exact div_pos one_pos ht_pos
  · rintro ⟨r, hr_nn, hr_eq, hr_pos⟩
    let t : ℚ := (r j₀)⁻¹
    have ht1 : 1 ≤ t := by
      dsimp only [t]; rw [le_inv_comm₀ one_pos hr_pos, inv_one]; exact hub r hr_nn hr_eq
    have ht_nn : 0 ≤ t := le_trans zero_le_one ht1
    let x : ℕ → ℚ := fun k =>
      if hk : k < nCols then t * r ⟨k, hk⟩ else if k = nCols then t else 0
    have hxj : ∀ j : Fin nCols, x j.val = t * r j := fun j => by simp [x]
    have hxn : x nCols = t := by simp [x]
    have hxj0 : x j₀.val = 1 := by rw [hxj j₀]; exact inv_mul_cancel₀ hr_pos.ne'
    have hhom : ∀ e ∈ eqs,
        (∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) - (e.2 : ℚ) * x nCols = 0 :=
      fun e he => by
        simp only [hxj, hxn]
        have hs : (∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * (t * r j)) =
            t * ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * r j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hs, hr_eq e he]; ring
    refine ⟨x, fun c hc => ?_⟩
    simp only [coordPosLP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · rw [ineqHolds_homog, hhom e he, mul_zero]
    · rw [ineqHolds_homog, hhom e he, mul_zero]
    · rw [ineqHolds_unitIneq (Nat.lt_succ_of_lt hk), hxj ⟨k, hk⟩]
      have hm := mul_nonneg ht_nn (hr_nn ⟨k, hk⟩); push_cast; linarith
    · rw [ineqHolds_unitIneq hnC, hxn]; push_cast; linarith
    · rw [ineqHolds_unitIneq hj₀, hxj0]; norm_num
    · rw [ineqHolds_unitIneq hj₀, hxj0]; norm_num

section EqLPPolyTime

attribute [local irreducible] encIntBin

private theorem ineqMk_poly {α : Type} {E : α ↪ List Bool} {cs : α → List ℤ} {b : α → ℤ}
    (hcs : ComputableInPolyTime cs E (encList encIntBin))
    (hb : ComputableInPolyTime b E encIntBin) :
    ComputableInPolyTime (fun x => LinearInequality.mk (cs x) (b x)) E encLinearInequality :=
  (by fun_prop : ComputableInPolyTime (fun p : List ℤ × ℤ => LinearInequality.mk p.1 p.2)
    (encPair (encList encIntBin) encIntBin) encLinearInequality).comp (hcs.prod hb)

private theorem unitIneq_poly {α : Type} {E : α ↪ List Bool} {len idx : α → ℕ}
    (sgn bnd : ℤ) (hlen : ComputableInPolyTime len E encUnary)
    (hidx : ComputableInPolyTime idx E encUnary) :
    ComputableInPolyTime (fun x => unitIneq (len x) (idx x) sgn bnd) E encLinearInequality := by
  let fn (x : α) (j : ℕ) : ℤ := if j = idx x then sgn else 0
  have hfn : ComputableInPolyTime (fun p : α × ℕ => fn p.1 p.2)
      (encPair E encUnary) encIntBin :=
    (ComputableInPolyTime.ite' (unary_eq_poly (snd E encUnary) (hidx.comp (fst E encUnary)))
      (const (encOut := encIntBin) sgn) (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq
      fun _ => congrArg encIntBin (by simp [fn])
  exact ineqMk_poly (mapWithInput (f := fn) (unary_range' hlen) hfn)
    (const (encOut := encIntBin) bnd)

/-- `decideNonnegEqLP` is computable in deterministic polynomial time on multi-tape Turing
machines. -/
@[fun_prop] theorem computableInPolyTime_decideNonnegEqLP :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ × ℤ) => decideNonnegEqLP p.1 p.2)
      (encPair encUnary (encList (encPair (encList encIntBin) encIntBin))) encBool := by
  let ER := encPair (encList encIntBin) encIntBin
  let EI := encPair encUnary (encList ER)
  have hnC := fst encUnary (encList ER)
  have heqs := snd encUnary (encList ER)
  have he1 := (fst (encList encIntBin) encIntBin).comp (snd EI ER)
  have he2 := (snd (encList encIntBin) encIntBin).comp (snd EI ER)
  let posEl (p : (ℕ × List (List ℤ × ℤ)) × (List ℤ × ℤ)) (j : ℕ) : ℤ := p.2.1.getD j 0
  have hposEl : ComputableInPolyTime (fun q => posEl q.1 q.2)
      (encPair (encPair EI ER) encUnary) encIntBin :=
    listGetDWithInput (he1.comp (fst (encPair EI ER) encUnary)) (snd (encPair EI ER) encUnary) 0
  have hpos := mapWithInput
    (f := fun x e => LinearInequality.mk ((List.range x.1).map (posEl (x, e))) e.2) heqs
    (ineqMk_poly (mapWithInput (f := posEl) (unary_range' (hnC.comp (fst EI ER))) hposEl) he2)
  let negEl (p : (ℕ × List (List ℤ × ℤ)) × (List ℤ × ℤ)) (j : ℕ) : ℤ := -p.2.1.getD j 0
  have hneg := mapWithInput
    (f := fun x e => LinearInequality.mk ((List.range x.1).map (negEl (x, e))) (-e.2)) heqs
    (ineqMk_poly (mapWithInput (f := negEl) (unary_range' (hnC.comp (fst EI ER)))
      (intBin_neg.comp hposEl)) (intBin_neg.comp he2))
  have hnn := mapWithInput (f := fun (x : ℕ × List (List ℤ × ℤ)) k => unitIneq x.1 k (-1) 0)
    (unary_range' hnC) (unitIneq_poly (-1) 0 (hnC.comp (fst EI encUnary)) (snd EI encUnary))
  exact computableInPolyTime_decideLP.comp (listAppend' hpos (listAppend' hneg hnn))

/-- `decideCoordPosLP` is computable in deterministic polynomial time on multi-tape Turing
machines. -/
@[fun_prop] theorem computableInPolyTime_decideCoordPosLP :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ × ℤ)) × ℕ => decideCoordPosLP p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair (encList encIntBin) encIntBin))) encUnary)
      encBool := by
  let ER := encPair (encList encIntBin) encIntBin
  let EP := encPair encUnary (encList ER)
  let EI := encPair EP encUnary
  have hnC := (fst encUnary (encList ER)).comp (fst EP encUnary)
  have heqs := (snd encUnary (encList ER)).comp (fst EP encUnary)
  have hj₀ := snd EP encUnary
  have homog (sgn : ℤ) : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ × ℤ)) × ℕ =>
        x.1.2.map fun e => LinearInequality.mk (homogCoeffs x.1.1 e sgn) 0) EI
      LPFeasibility.encSystem := by
    let el (p : ((ℕ × List (List ℤ × ℤ)) × ℕ) × (List ℤ × ℤ)) (j : ℕ) : ℤ := sgn * p.2.1.getD j 0
    have he1 := (fst (encList encIntBin) encIntBin).comp (snd EI ER)
    have he2 := (snd (encList encIntBin) encIntBin).comp (snd EI ER)
    have hel : ComputableInPolyTime (fun q => el q.1 q.2)
        (encPair (encPair EI ER) encUnary) encIntBin :=
      intBin_mul' (const (encOut := encIntBin) sgn)
        (listGetDWithInput (he1.comp (fst (encPair EI ER) encUnary))
          (snd (encPair EI ER) encUnary) 0)
    have htail := (cons encIntBin).comp
      ((intBin_mul' (const (encOut := encIntBin) sgn) (intBin_neg.comp he2)).prod
        (const (encOut := encList encIntBin) []))
    have hcs : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ × ℤ)) × ℕ) × (List ℤ × ℤ) =>
        homogCoeffs p.1.1.1 p.2 sgn) (encPair EI ER) (encList encIntBin) :=
      (listAppend' (mapWithInput (f := el) (unary_range' (hnC.comp (fst EI ER))) hel)
        htail).of_enc_eq fun _ => rfl
    exact mapWithInput (f := fun x e => LinearInequality.mk (homogCoeffs x.1.1 e sgn) 0) heqs
      (ineqMk_poly hcs (const (encOut := encIntBin) (0 : ℤ)))
  have hnC1 := unary_add' hnC (const 1)
  have hnn := mapWithInput (f := fun x k => unitIneq (x.1.1 + 1) k (-1) 0) (unary_range' hnC)
    (unitIneq_poly (-1) 0 (hnC1.comp (fst EI encUnary)) (snd EI encUnary))
  let cI := fun {h t} (hh : ComputableInPolyTime h EI encLinearInequality)
    (ht : ComputableInPolyTime t EI LPFeasibility.encSystem) =>
    (cons encLinearInequality).comp (hh.prod ht)
  have hextra := cI (unitIneq_poly (-1) (-1) hnC1 hnC)
    (cI (unitIneq_poly 1 1 hnC1 hj₀)
      (cI (unitIneq_poly (-1) (-1) hnC1 hj₀) (const (encOut := LPFeasibility.encSystem) [])))
  exact computableInPolyTime_decideLP.comp
    (listAppend' (homog 1) (listAppend' (homog (-1)) (listAppend' hnn hextra)))

end EqLPPolyTime

end PaperLib.Computability.PCSP
