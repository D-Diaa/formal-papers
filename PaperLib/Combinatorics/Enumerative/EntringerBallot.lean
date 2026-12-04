/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.Combinatorics.PermutationPattern.Catalan

/-!
# Entringer, Ballot, and Seidel–Genocchi Combinatorial Arrays

This module defines the Entringer numbers $E_{n,k}$, Catalan ballot numbers $C_{n,k}$ (counting
$132$-avoiding permutations with prescribed first entry), and Seidel–Genocchi triangle entries
$g_{n,k}$ and Genocchi numbers $G_n$, together with their canonical permutation subsets and
fundamental boundary, recurrence, and sum identities. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Equiv.Perm.downUpPermsWithFirst`, `Equiv.Perm.entringerCount`: down-up alternating permutations
  $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ with prescribed initial entry $\sigma(0) = k$, and
  their cardinality.
* `Equiv.Perm.avoids132WithFirst`, `Equiv.Perm.ballotPermCount`: $132$-avoiding permutations
  $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ with prescribed initial entry $\tau(0) = k$, and their
  cardinality.
* `Combinatorics.entringerNumber`: 1-indexed Entringer triangle $E_{n,k}$ satisfying Seidel's
  boustrophedon recurrence $E_{n,k} = E_{n,k-1} + E_{n-1,n-k+1}$.
* `Combinatorics.ballotTriangle`: 1-indexed Catalan ballot triangle $C_{n,k}$ satisfying
  $C_{n,k} = C_{n,k-1} + C_{n-1,k}$.
* `Combinatorics.seidelGenocchiEntry`, `Combinatorics.seidelGenocchiNumber`: 1-indexed
  Seidel–Genocchi triangle $g_{n,k}$ and Genocchi numbers $G_n = g_{n, \lceil n / 2 \rceil}$.

## Main results

* `Equiv.Perm.mem_downUpPermsWithFirst`, `Equiv.Perm.sum_entringerCount`,
  `Equiv.Perm.entringerCount_zero_of_two_le`: membership, partition identity
  `∑ k : Fin (n + 1), entringerCount (n + 1) k = Nat.eulerZigzag (n + 1)`, and vanishing of
  `entringerCount (n + 2) 0`.
* `Equiv.Perm.mem_avoids132WithFirst`, `Equiv.Perm.sum_ballotPermCount`: membership and partition
  identity `∑ k : Fin (n + 1), ballotPermCount (n + 1) k = catalan (n + 1)`.
* `Combinatorics.entringerNumber_boustrophedon`, `Combinatorics.ballotTriangle_rec`,
  `Combinatorics.ballotTriangle_one_one`, `Combinatorics.seidelGenocchiNumber_small`: defining
  recurrences, base values, and concrete evaluations.

## References

* L. Comtet, *Advanced Combinatorics: The Art of Finite and Infinite Expansions* (1974), D. Reidel
  Publishing Co., Dordrecht, Chapter 1 and Chapter 6, `ISBN 90-277-0441-4`,
  `doi:10.1007/978-94-010-2196-8`.
* M. Bóna, *Combinatorics of Permutations*, 3rd ed. (2022), Chapman and Hall/CRC,
  `doi:10.1201/9780429274107`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2* (1999), Cambridge Studies in Advanced
  Mathematics **62**, Chapter 6 (Section 6.2 and Exercise 6.19), `ISBN 0-521-56069-1`.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], 2nd ed. (2012), Cambridge
  Studies in Advanced Mathematics **49**, Chapter 1 (Section 1.6), `ISBN 978-1-107-60262-5`.
* C. Poupard, *Two Other Interpretations of the Entringer Numbers*, European J. Combin. **18**
  (1997), no. 8, 939–943, `doi:10.1006/eujc.1997.0147`.
* J. Riordan and P. R. Stein, *Proof of a conjecture on Genocchi numbers*, Discrete Math. **5**
  (1973), no. 4, 381–388, `doi:10.1016/0012-365x(73)90131-3`.
* J. M. Gandhi, *A Conjectured Representation of Genocchi Numbers*, Amer. Math. Monthly **77**
  (1970), no. 5, 505–506, `doi:10.1080/00029890.1970.11992528`.
* A. G. Kuznetsov, I. M. Pak, and A. E. Postnikov, *Increasing trees and alternating
  permutations*, Russian Math. Surveys **49** (1994), no. 6, 79–114,
  `doi:10.1070/rm1994v049n06abeh002448`.

## Tags

Entringer numbers, alternating permutations, Euler zigzag numbers, ballot numbers,
132-avoiding permutations, Catalan numbers, Seidel-Genocchi numbers
-/

public section

namespace Equiv.Perm

section EntringerPerms

/-- The finset of down-up alternating permutations `σ : Perm (Fin n)` (`σ 0 > σ 1 < σ 2 > ...`)
whose first entry `σ 0` equals `k` (for `n ≥ 1`). -/
@[expose]
def downUpPermsWithFirst : (n : ℕ) → Fin n → Finset (Perm (Fin n))
  | 0, k => Fin.elim0 k
  | n + 1, k => (downUpPerms (n + 1)).filter fun σ ↦ σ 0 = k

/-- Definitional unfolding of `Equiv.Perm.downUpPermsWithFirst` on `n + 1`. -/
theorem downUpPermsWithFirst_succ (n : ℕ) (k : Fin (n + 1)) :
    downUpPermsWithFirst (n + 1) k = (downUpPerms (n + 1)).filter fun σ ↦ σ 0 = k := rfl

/-- Membership characterization for `Equiv.Perm.downUpPermsWithFirst`. -/
@[simp]
theorem mem_downUpPermsWithFirst {n : ℕ} {k : Fin (n + 1)} {σ : Perm (Fin (n + 1))} :
    σ ∈ downUpPermsWithFirst (n + 1) k ↔ σ.IsDownUp ∧ σ 0 = k := by
  simp [downUpPermsWithFirst_succ, mem_downUpPerms_iff]

/-- The Entringer count `E_{n, k}`: the number of down-up alternating permutations in
`Perm (Fin n)` starting with `k`. -/
@[expose]
def entringerCount (n : ℕ) (k : Fin n) : ℕ :=
  (downUpPermsWithFirst n k).card

/-- Definitional unfolding of `Equiv.Perm.entringerCount`. -/
theorem entringerCount_def (n : ℕ) (k : Fin n) :
    entringerCount n k = (downUpPermsWithFirst n k).card := rfl

/-- Summing `entringerCount (n + 1) k` over `k : Fin (n + 1)` recovers `Nat.eulerZigzag (n + 1)`. -/
theorem sum_entringerCount (n : ℕ) :
    ∑ k : Fin (n + 1), entringerCount (n + 1) k = Nat.eulerZigzag (n + 1) := by
  rw [Nat.eulerZigzag_def, ← card_downUpPerms_eq_card_upDownPerms]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin (n + 1)) ↦ σ 0)
    fun _ _ ↦ Finset.mem_univ _).symm

/-- For `n + 2 ≥ 2`, no down-up alternating permutation of `Fin (n + 2)` starts with `0`. -/
@[simp]
theorem entringerCount_zero_of_two_le (n : ℕ) :
    entringerCount (n + 2) 0 = 0 := by
  rw [entringerCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_downUpPermsWithFirst, isDownUp_iff] at hσ
  have hlt : σ ⟨1, by omega⟩ < σ 0 := by simpa using hσ.1 0 (by omega)
  rw [hσ.2] at hlt
  exact Fin.not_lt_zero _ hlt

end EntringerPerms

section BallotPerms

/-- The finset of $132$-avoiding permutations `τ : Perm (Fin n)` with `τ 0 = k` (for `n ≥ 1`). -/
@[expose]
def avoids132WithFirst : (n : ℕ) → Fin n → Finset (Perm (Fin n))
  | 0, k => Fin.elim0 k
  | n + 1, k => (avoidsFinset (n + 1) PatternPerm.perm132).filter fun τ ↦ τ 0 = k

/-- Definitional unfolding of `Equiv.Perm.avoids132WithFirst` on `n + 1`. -/
theorem avoids132WithFirst_succ (n : ℕ) (k : Fin (n + 1)) :
    avoids132WithFirst (n + 1) k =
      (avoidsFinset (n + 1) PatternPerm.perm132).filter fun τ ↦ τ 0 = k := rfl

/-- Membership characterization for `Equiv.Perm.avoids132WithFirst`. -/
@[simp]
theorem mem_avoids132WithFirst {n : ℕ} {k : Fin (n + 1)} {τ : Perm (Fin (n + 1))} :
    τ ∈ avoids132WithFirst (n + 1) k ↔ τ.AvoidsPattern PatternPerm.perm132 ∧ τ 0 = k := by
  simp [avoids132WithFirst_succ, mem_avoidsFinset]

/-- The ballot count `C_{n, k}`: the number of $132$-avoiding permutations in `Perm (Fin n)`
with first entry `k`. -/
@[expose]
def ballotPermCount (n : ℕ) (k : Fin n) : ℕ :=
  (avoids132WithFirst n k).card

/-- Definitional unfolding of `Equiv.Perm.ballotPermCount`. -/
theorem ballotPermCount_def (n : ℕ) (k : Fin n) :
    ballotPermCount n k = (avoids132WithFirst n k).card := rfl

/-- Summing `ballotPermCount (n + 1) k` over `k : Fin (n + 1)` recovers `catalan (n + 1)`. -/
theorem sum_ballotPermCount (n : ℕ) :
    ∑ k : Fin (n + 1), ballotPermCount (n + 1) k = catalan (n + 1) := by
  rw [← card_avoidsFinset_perm132 (n + 1)]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun τ : Perm (Fin (n + 1)) ↦ τ 0)
    fun _ _ ↦ Finset.mem_univ _).symm

end BallotPerms

end Equiv.Perm

namespace Combinatorics

section Triangles

/-- Seidel–Entringer triangle entry `entringerNumber n k` (1-indexed: $E_{1,1} = 1$, $E_{n,0} = 0$,
and $E_{n,k} = E_{n,k-1} + E_{n-1,n-k+1}$ for $1 \le k \le n$). -/
@[expose]
def entringerNumber : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 1 => 1
  | 1, _ => 0
  | _n + 2, 0 => 0
  | n + 2, k + 1 =>
      if k + 1 ≤ n + 2 then
        entringerNumber (n + 2) k + entringerNumber (n + 1) (n + 2 - k)
      else 0

/-- Definitional boustrophedon recurrence for `Combinatorics.entringerNumber`. -/
theorem entringerNumber_boustrophedon {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 2) :
    entringerNumber (n + 2) k =
      entringerNumber (n + 2) (k - 1) + entringerNumber (n + 1) (n + 2 - (k - 1)) := by
  rcases k with _ | k
  · omega
  · simp [entringerNumber, hkn]

/-- Concrete witness for the Entringer triangle: $E_{4,3} = 2$ and $E_{5,4} = 5$. -/
theorem entringerNumber_witness : entringerNumber 4 3 = 2 ∧ entringerNumber 5 4 = 5 := by
  simp [entringerNumber]

/-- Ballot triangle entry `ballotTriangle n k` (1-indexed: $C_{1,1} = 1$, $C_{n,0} = 0$, and
$C_{n,k} = C_{n,k-1} + C_{n-1,k}$ for $1 \le k \le n$). -/
@[expose]
def ballotTriangle : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 1 => 1
  | 1, _ => 0
  | _n + 2, 0 => 0
  | n + 2, k + 1 =>
      if k + 1 ≤ n + 2 then
        ballotTriangle (n + 2) k + ballotTriangle (n + 1) (k + 1)
      else 0

/-- Definitional recurrence for `Combinatorics.ballotTriangle`. -/
theorem ballotTriangle_rec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 2) :
    ballotTriangle (n + 2) k = ballotTriangle (n + 2) (k - 1) + ballotTriangle (n + 1) k := by
  rcases k with _ | k
  · omega
  · simp [ballotTriangle, hkn]

/-- Concrete witness for the ballot triangle: $C_{4,3} = 5$ and $C_{5,4} = 14$. -/
theorem ballotTriangle_witness : ballotTriangle 4 3 = 5 ∧ ballotTriangle 5 4 = 14 := by
  simp [ballotTriangle]

/-- Base value $C_{1,1} = 1$ for `Combinatorics.ballotTriangle`. -/
@[simp]
theorem ballotTriangle_one_one : ballotTriangle 1 1 = 1 := by
  simp [ballotTriangle]

/-- Seidel–Genocchi triangle entry `seidelGenocchiEntry n k` (1-indexed: $g_{1,1} = 1$, and for
$n \ge 2$ and $1 \le k \le \lceil n / 2 \rceil$,
$g_{n,k} = \sum_{i = \lfloor n / 2 \rfloor + 1 - k}^{\lceil (n - 1) / 2 \rceil} g_{n-1,i}$). -/
@[expose]
def seidelGenocchiEntry : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 1 => 1
  | 1, _ => 0
  | n + 2, k =>
      if 1 ≤ k ∧ k ≤ (n + 3) / 2 then
        ∑ i ∈ Finset.Icc ((n + 2) / 2 + 1 - k) ((n + 2) / 2), seidelGenocchiEntry (n + 1) i
      else 0

/-- The $n$-th Seidel–Genocchi number $G_n = g_{n, \lceil n / 2 \rceil}$ (for $n \ge 1$). -/
@[expose]
def seidelGenocchiNumber (n : ℕ) : ℕ :=
  seidelGenocchiEntry n ((n + 1) / 2)

/-- Definitional unfolding of `Combinatorics.seidelGenocchiNumber`. -/
theorem seidelGenocchiNumber_def (n : ℕ) :
    seidelGenocchiNumber n = seidelGenocchiEntry n ((n + 1) / 2) := rfl

/-- Concrete values of the Seidel–Genocchi sequence $G_1, \dots, G_6 = 1, 1, 1, 2, 3, 8$. -/
theorem seidelGenocchiNumber_small :
    seidelGenocchiNumber 1 = 1 ∧
    seidelGenocchiNumber 2 = 1 ∧
    seidelGenocchiNumber 3 = 1 ∧
    seidelGenocchiNumber 4 = 2 ∧
    seidelGenocchiNumber 5 = 3 ∧
    seidelGenocchiNumber 6 = 8 := by
  decide

end Triangles

end Combinatorics
