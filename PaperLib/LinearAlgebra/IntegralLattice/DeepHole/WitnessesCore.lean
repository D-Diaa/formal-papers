/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.IntegralLattice.DualScaling
public import PaperLib.LinearAlgebra.IntegralLattice.LeechDeepHole
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.AlcoveRigidity
import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.CoveringRadius

/-!
# Computable Verification Engine for the 23 Leech Lattice Deep Holes

This module provides a small, kernel-reducible (`decide`) verification engine and soundness proofs
for explicit deep-hole representatives of the Leech lattice `TauCeti.leechLattice`.

Given an integer Coxeter number `h ≥ 2`, an integer 24-tuple `w_num` representing the rational
vector `w = (1 / (2 h)) • w_num ∈ ℚ²⁴`, and a finite list of weighted integer 24-tuples `(m_k, a_k)`
representing nearest lattice vectors `x_k = (1 / 2) • a_k ∈ Λ`:

1. `isLeechIntList a` decides `vecOfList a ∈ leechLattice.carrier` (sound and complete via
   `TauCeti.mem_leechLattice_carrier_iff_exists` and `TauCeti.BinaryGolay.mem_code_iff`).
2. `checkHole h w_num verts` verifies `‖w‖² = 2`, `h • w ∈ Λ`, `d • w ∉ Λ` for every proper
   divisor `1 ≤ d < h` of `h`, every `x_k ∈ Λ` satisfies `‖x_k - w‖² = 2`, and
   `∑ m_k • (x_k - w) = 0` with `m_k > 0` and `∑ m_k = h`.
3. `checkDistinctNearest` and `checkConnectedNearest` verify additional nearest-vector sets and
   connected components in the Coxeter-graph adjacency `⟨x - w, y - w⟩ ≠ 0` to distinguish the five
   pairs of Niemeier root systems sharing the same Coxeter number (`h ∈ {30, 18, 12, 10, 6}`).

The master theorem `exists_hole_of_checkHole` combines Conway's convex-combination criterion
(`isLeechDeepHole_of_convexCombination`), `exists_rootfulNiemeierType_vectorNeighbor`,
`alcoveRigidity_of_convexRelation`, and `exists_component_card_le_of_connected_nearestVectors`.

## References

* J. H. Conway, R. A. Parker, and N. J. A. Sloane, *The covering radius of the Leech lattice*,
  Proc. R. Soc. Lond. A 380 (1982), 261–290, doi:10.1098/rspa.1982.0042.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Ch. 23–25, doi:10.1007/978-1-4757-6568-7.
-/

public section

namespace PaperLib.LinearAlgebra.IntegralLattice.DeepHole

open TauCeti BinaryGolay IntegralLattice

/-! ## Section 1: Computable checkers -/

/-- Rational vector `(1 / 2) • a` associated with an integer list `a` of length `24`. -/
@[expose] def vecOfList (a : List ℤ) : Fin 24 → ℚ :=
  fun i ↦ ((a.getD i.val 0 : ℤ) : ℚ) / 2

/-- Coordinate evaluation of `vecOfList`. -/
@[simp]
theorem vecOfList_apply (a : List ℤ) (i : Fin 24) :
    vecOfList a i = ((a.getD i.val 0 : ℤ) : ℚ) / 2 := rfl

/-- Rational vector `(1 / (2 h)) • w_num` associated with `h : ℕ` and an integer list `w_num`. -/
@[expose] def holeVec (h : ℕ) (w_num : List ℤ) : Fin 24 → ℚ :=
  fun i ↦ ((w_num.getD i.val 0 : ℤ) : ℚ) / (2 * (h : ℚ))

/-- Coordinate evaluation of `holeVec`. -/
@[simp]
theorem holeVec_apply (h : ℕ) (w_num : List ℤ) (i : Fin 24) :
    holeVec h w_num i = ((w_num.getD i.val 0 : ℤ) : ℚ) / (2 * (h : ℚ)) := rfl

/-- Entry `(i, j)` of the `12 × 12` parity-check block `TauCeti.BinaryGolay.block` as a `Bool`. -/
@[expose] def golayBlockBool (i j : ℕ) : Bool :=
  if i == 0 then j != 0
  else if j == 0 then true
  else
    let r := (i + j - 2) % 11
    r == 0 || r == 1 || r == 3 || r == 4 || r == 5 || r == 9

/-- Parity of `b[k]` for `b : List ℤ`. -/
@[expose] def bitAt (b : List ℤ) (k : ℕ) : Bool :=
  b.getD k 0 % 2 != 0

/-- Computable membership test for `(fun i ↦ (b[i] : ZMod 2)) ∈ BinaryGolay.code`. -/
@[expose] def isGolayList (b : List ℤ) : Bool :=
  (List.range 12).all fun j ↦
    bitAt b (12 + j) ==
      (List.range 12).foldl (fun acc i ↦ xor acc (bitAt b i && golayBlockBool i j)) false

/-- Computable membership test for `vecOfList a ∈ leechLattice.carrier`. -/
@[expose] def isLeechIntList (a : List ℤ) : Bool :=
  a.length == 24 &&
  let m : ℤ := a.getD 0 0 % 2
  a.all (fun x ↦ x % 2 == m) &&
  (a.sum - 4 * m) % 8 == 0 &&
  isGolayList (a.map fun x ↦ (x - m) / 2)

/-- Integer dot product of two length-24 lists. -/
@[expose] def dotList (a b : List ℤ) : ℤ :=
  (List.range 24).foldl (fun acc i ↦ acc + a.getD i 0 * b.getD i 0) 0

/-- Scaled inner product `8 h² ⟨vecOfList a - holeVec h w_num, vecOfList b - holeVec h w_num⟩`. -/
@[expose] def innerScaled (h : ℕ) (w_num a b : List ℤ) : ℤ :=
  (List.range 24).foldl
    (fun acc i ↦
      acc + ((h : ℤ) * a.getD i 0 - w_num.getD i 0) *
        ((h : ℤ) * b.getD i 0 - w_num.getD i 0)) 0

/-- Scaled squared distance `8 h² ‖vecOfList a - holeVec h w_num‖²`. -/
@[expose] def distSqScaled (h : ℕ) (w_num a : List ℤ) : ℤ :=
  innerScaled h w_num a a

/-- Check that `(1 / k) • vecOfList w_num ∉ leechLattice.carrier` for `k ≥ 2`. -/
@[expose] def checkNotDiv (k : ℕ) (w_num : List ℤ) : Bool :=
  w_num.any (fun x ↦ x % (k : ℤ) != 0) || !isLeechIntList (w_num.map fun x ↦ x / (k : ℤ))

/-- Check that no proper divisor `1 ≤ d < h` of `h` satisfies `d • holeVec h w_num ∈ Λ`. -/
@[expose] def checkNoProperDiv (h : ℕ) (w_num : List ℤ) : Bool :=
  (List.range h).all fun d ↦ d == 0 || h % d != 0 || checkNotDiv (h / d) w_num

/-- Check whether `xs` is a list of pairwise distinct integer lists (all length 24). -/
@[expose] def listNodup : List (List ℤ) → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y ↦ y == x)) && listNodup xs

/-- Full computable certificate for a norm-`2` deep hole of exact order `h`. -/
@[expose] def checkHole (h : ℕ) (w_num : List ℤ) (verts : List (ℕ × List ℤ)) : Bool :=
  2 ≤ h &&
  w_num.length == 24 &&
  !verts.isEmpty &&
  dotList w_num w_num == 16 * (h : ℤ) * (h : ℤ) &&
  isLeechIntList w_num &&
  checkNoProperDiv h w_num &&
  listNodup (verts.map Prod.snd) &&
  (verts.map Prod.fst).sum == h &&
  verts.all (fun p ↦
    0 < p.1 && p.2.length == 24 && isLeechIntList p.2 &&
      distSqScaled h w_num p.2 == 16 * (h : ℤ) * (h : ℤ)) &&
  (List.range 24).all (fun i ↦
    (verts.map fun p ↦ (p.1 : ℤ) * p.2.getD i 0).sum == w_num.getD i 0)

/-- Computable certificate for a list of pairwise distinct nearest lattice vectors of `w`. -/
@[expose] def checkDistinctNearest (h : ℕ) (w_num : List ℤ) (xs : List (List ℤ)) : Bool :=
  listNodup xs &&
  xs.all (fun a ↦
    a.length == 24 && isLeechIntList a && distSqScaled h w_num a == 16 * (h : ℤ) * (h : ℤ))

/-- Computable certificate for a BFS-ordered connected component of nearest lattice vectors. -/
@[expose] def checkConnectedNearest (h : ℕ) (w_num : List ℤ) (us : List (List ℤ)) : Bool :=
  !us.isEmpty &&
  checkDistinctNearest h w_num us &&
  (List.range us.length).all fun k ↦
    k == 0 || (List.range k).any fun j ↦
      innerScaled h w_num (us.getD j []) (us.getD k []) != 0

/-! ## Section 2: Soundness and completeness of `isLeechIntList` -/

private lemma foldl_add_eq_sum {n : ℕ} (f : ℕ → ℤ) :
    (List.range n).foldl (fun acc i ↦ acc + f i) 0 = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

private lemma list_sum_eq_fin_sum (a : List ℤ) (ha : a.length = 24) :
    a.sum = ∑ i : Fin 24, a.getD i.val 0 := by
  have h1 : a = (List.finRange 24).map (fun i : Fin 24 ↦ a.getD i.val 0) := by
    apply List.ext_getElem
    · simp [ha]
    · intro k hk1 hk2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
  conv_lhs => rw [h1]
  rw [Fin.sum_univ_def]

private lemma golayBlockBool_eq (i j : Fin 12) :
    (if golayBlockBool i.val j.val then (1 : ZMod 2) else 0) = BinaryGolay.block i j := by
  rw [BinaryGolay.block_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma bool_to_zmod2_xor (a b : Bool) :
    (if xor a b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) + (if b then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

private lemma bool_to_zmod2_and (a b : Bool) :
    (if a && b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) * (if b then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

private lemma int_cast_zmod2_eq_bool (x : ℤ) :
    (x : ZMod 2) = if (x % 2 != 0) then (1 : ZMod 2) else 0 := by
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := Int.emod_two_eq_zero_or_one x
  have hcast : (x : ZMod 2) = ((x % 2 : ℤ) : ZMod 2) := by
    have hdiv := Int.emod_add_mul_ediv x 2
    have := congrArg (Int.cast (R := ZMod 2)) hdiv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at this
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, add_zero] at this
    exact this.symm
  rw [hcast]
  rcases hmod with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

private lemma foldl_xor_eq_sum {n : ℕ} (f : ℕ → Bool) :
    (if (List.range n).foldl (fun acc i ↦ xor acc (f i)) false then (1 : ZMod 2) else 0) =
      ∑ i : Fin n, (if f i.val then (1 : ZMod 2) else 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      bool_to_zmod2_xor, ih, Fin.sum_univ_castSucc]
    rfl

private theorem isGolayList_iff (b : List ℤ) :
    isGolayList b = true ↔ (fun i : Fin 24 ↦ (b.getD i.val 0 : ZMod 2)) ∈ BinaryGolay.code := by
  rw [BinaryGolay.mem_code_iff]
  have hbit (k : ℕ) : (b.getD k 0 : ZMod 2) = if bitAt b k then 1 else 0 :=
    int_cast_zmod2_eq_bool _
  constructor
  · intro h
    simp only [isGolayList, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    refine ⟨fun i : Fin 12 ↦ (b.getD i.val 0 : ZMod 2), ?_⟩
    ext k
    by_cases hk : k.val < 12
    · let i : Fin 12 := ⟨k.val, hk⟩
      have hk_eq : k = i.castAdd 12 := Fin.ext rfl
      rw [hk_eq, Fin.append_left]
      rfl
    · let j : Fin 12 := ⟨k.val - 12, by omega⟩
      have hk_eq : k = j.natAdd 12 := Fin.ext (by dsimp [j]; omega)
      rw [hk_eq, Fin.append_right, Matrix.vecMul, dotProduct]
      have hj := h j.val j.isLt
      change _ = (b.getD (12 + j.val) 0 : ZMod 2)
      rw [hbit (12 + j.val), hj, foldl_xor_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [bool_to_zmod2_and, golayBlockBool_eq, ← hbit i.val]
  · rintro ⟨x, hx⟩
    simp only [isGolayList, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro j hj
    have hx_left (i : Fin 12) : x i = (b.getD i.val 0 : ZMod 2) := by
      have h1 := congrFun hx (i.castAdd 12)
      simpa [Fin.append_left] using h1
    have hx_right := congrFun hx ((⟨j, hj⟩ : Fin 12).natAdd 12)
    simp only [Fin.append_right, Matrix.vecMul, dotProduct, Fin.val_natAdd] at hx_right
    have hlhs : (if bitAt b (12 + j) then (1 : ZMod 2) else 0) =
        (if (List.range 12).foldl (fun acc i ↦ xor acc (bitAt b i && golayBlockBool i j)) false
          then (1 : ZMod 2) else 0) := by
      rw [← hbit (12 + j), ← hx_right, foldl_xor_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [bool_to_zmod2_and, golayBlockBool_eq i ⟨j, hj⟩, ← hbit i.val, hx_left i]
    cases h1 : bitAt b (12 + j) <;>
      cases h2 : (List.range 12).foldl (fun acc i ↦ xor acc (bitAt b i && golayBlockBool i j)) false
    · rfl
    · simp [h1, h2] at hlhs
    · simp [h1, h2] at hlhs
    · rfl

private lemma getD_map_div (a : List ℤ) (ha : a.length = 24) (m : ℤ) (k : Fin 24) :
    (a.map fun x ↦ (x - m) / 2).getD k.val 0 = (a.getD k.val 0 - m) / 2 := by
  have hk : k.val < a.length := by omega
  have hk' : k.val < (a.map fun x ↦ (x - m) / 2).length := by simp [hk]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk']

private theorem isLeechIntList_iff (a : List ℤ) (ha : a.length = 24) :
    isLeechIntList a = true ↔ vecOfList a ∈ leechLattice.carrier := by
  rw [mem_leechLattice_carrier_iff_exists]
  constructor
  · intro h
    simp only [isLeechIntList, ha, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hpar, hmod8⟩, hgol⟩
    let m : ℤ := a.getD 0 0 % 2
    have hm01 : m = 0 ∨ m = 1 := Int.emod_two_eq_zero_or_one _
    let b : Fin 24 → ℤ := fun i ↦ (a.getD i.val 0 - m) / 2
    have h2bm (i : Fin 24) : 2 * b i + m = a.getD i.val 0 := by
      have hi : a.getD i.val 0 % 2 = m := by
        have hk : i.val < a.length := by omega
        have hmem : a[i.val] ∈ a := List.getElem_mem hk
        have hget : a.getD i.val 0 = a[i.val] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        rw [hget]
        exact hpar _ hmem
      dsimp only [b]
      omega
    have hcode : (fun i : Fin 24 ↦ (b i : ZMod 2)) ∈ BinaryGolay.code := by
      have h1 := (isGolayList_iff (a.map fun x ↦ (x - m) / 2)).mp hgol
      have heq : (fun i : Fin 24 ↦ ((a.map fun x ↦ (x - m) / 2).getD i.val 0 : ZMod 2)) =
          fun i : Fin 24 ↦ (b i : ZMod 2) := by
        funext i
        rw [getD_map_div a ha m i]
      exact heq ▸ h1
    have hsum8 : ∑ i : Fin 24, (2 * b i + m) ≡ 4 * m [ZMOD 8] := by
      have hsum_eq : ∑ i : Fin 24, (2 * b i + m) = a.sum := by
        rw [list_sum_eq_fin_sum a ha]
        exact Finset.sum_congr rfl fun i _ ↦ h2bm i
      rw [hsum_eq, Int.ModEq]
      omega
    refine ⟨m, hm01, b, hcode, hsum8, ?_⟩
    funext i
    simp only [vecOfList, h2bm i]
  · rintro ⟨m, hm01, b, hcode, hsum8, heq⟩
    have ha_eq (i : Fin 24) : a.getD i.val 0 = 2 * b i + m := by
      have h1 := congrFun heq i
      simp only [vecOfList] at h1
      have h2 : ((a.getD i.val 0 : ℤ) : ℚ) = ((2 * b i + m : ℤ) : ℚ) := by linarith
      exact_mod_cast h2
    have hm_eq : a.getD 0 0 % 2 = m := by
      have h0 := ha_eq 0
      change a.getD 0 0 = 2 * b 0 + m at h0
      omega
    simp only [isLeechIntList, ha, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have h1 := ha_eq ⟨k, ha ▸ hk⟩
      have hget : a.getD k 0 = a[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rw [← hget, h1, hm_eq]
      omega
    · have hsum_eq : a.sum = ∑ i : Fin 24, (2 * b i + m) := by
        rw [list_sum_eq_fin_sum a ha]
        exact Finset.sum_congr rfl fun i _ ↦ ha_eq i
      rw [hsum_eq, hm_eq]
      rw [Int.ModEq] at hsum8
      omega
    · rw [isGolayList_iff]
      have hmap_eq : (fun i : Fin 24 ↦ ((a.map fun x ↦ (x - a.getD 0 0 % 2) / 2).getD i.val 0 :
          ZMod 2)) = fun i : Fin 24 ↦ (b i : ZMod 2) := by
        funext i
        rw [getD_map_div a ha _ i, ha_eq i, hm_eq]
        have : (2 * b i + m - m) / 2 = b i := by omega
        rw [this]
      rw [hmap_eq]
      exact hcode

/-! ## Section 3: Soundness of geometric and divisibility checkers -/

private lemma leechLattice_form_holeVec_self (h : ℕ) (hh : 0 < h) (w_num : List ℤ)
    (hdot : dotList w_num w_num = 16 * (h : ℤ) * (h : ℤ)) :
    leechLattice.form (holeVec h w_num) (holeVec h w_num) = 2 := by
  rw [leechLattice_form, ConstructionA.form_apply, dotProduct]
  have hsum : ∑ i : Fin 24, ((w_num.getD i.val 0 : ℤ) : ℚ) * ((w_num.getD i.val 0 : ℤ) : ℚ) =
      (16 * (h : ℤ) * (h : ℤ) : ℚ) := by
    have h1 : (∑ i : Fin 24, w_num.getD i.val 0 * w_num.getD i.val 0 : ℤ) =
        16 * (h : ℤ) * (h : ℤ) := by
      unfold dotList at hdot
      rw [foldl_add_eq_sum] at hdot
      exact hdot
    exact_mod_cast h1
  have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have h2 : ∑ i : Fin 24, holeVec h w_num i * holeVec h w_num i =
      (∑ i : Fin 24, ((w_num.getD i.val 0 : ℤ) : ℚ) * ((w_num.getD i.val 0 : ℤ) : ℚ)) /
        (4 * (h : ℚ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [holeVec]; ring
  rw [h2, hsum]
  push_cast
  field_simp [hh0]
  ring

private lemma leechLattice_form_sub_holeVec (h : ℕ) (hh : 0 < h) (w_num a b : List ℤ) :
    leechLattice.form (vecOfList a - holeVec h w_num) (vecOfList b - holeVec h w_num) =
      (innerScaled h w_num a b : ℚ) / (8 * (h : ℚ) ^ 2) := by
  rw [leechLattice_form, ConstructionA.form_apply, dotProduct]
  have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : (innerScaled h w_num a b : ℚ) =
      ∑ i : Fin 24,
        (((h : ℚ) * (a.getD i.val 0 : ℚ) - (w_num.getD i.val 0 : ℚ)) *
          ((h : ℚ) * (b.getD i.val 0 : ℚ) - (w_num.getD i.val 0 : ℚ))) := by
    unfold innerScaled
    rw [foldl_add_eq_sum]
    push_cast
    rfl
  rw [h1]
  have h2 : ∑ i : Fin 24, (vecOfList a - holeVec h w_num) i * (vecOfList b - holeVec h w_num) i =
      (∑ i : Fin 24,
        (((h : ℚ) * (a.getD i.val 0 : ℚ) - (w_num.getD i.val 0 : ℚ)) *
          ((h : ℚ) * (b.getD i.val 0 : ℚ) - (w_num.getD i.val 0 : ℚ)))) /
        (4 * (h : ℚ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, vecOfList, holeVec]
    field_simp [hh0]
    ring
  rw [h2]
  ring

private lemma leechLattice_form_sub_holeVec_eq_two (h : ℕ) (hh : 0 < h) (w_num a : List ℤ)
    (hdist : distSqScaled h w_num a = 16 * (h : ℤ) * (h : ℤ)) :
    leechLattice.form (vecOfList a - holeVec h w_num) (vecOfList a - holeVec h w_num) = 2 := by
  rw [leechLattice_form_sub_holeVec h hh w_num a a]
  change (distSqScaled h w_num a : ℚ) / (8 * (h : ℚ) ^ 2) = 2
  rw [hdist]
  have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp [hh0]
  ring

private lemma vecOfList_injective_on_len24 {a b : List ℤ} (ha : a.length = 24) (hb : b.length = 24)
    (heq : vecOfList a = vecOfList b) : a = b := by
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  have h1 := congrFun heq ⟨k, ha ▸ hk1⟩
  simp only [vecOfList] at h1
  have h2 : ((a.getD k 0 : ℤ) : ℚ) = ((b.getD k 0 : ℤ) : ℚ) := by linarith
  have h3 : a.getD k 0 = b.getD k 0 := by exact_mod_cast h2
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
    List.getElem?_eq_getElem hk2] using h3

private lemma listNodup_sound : ∀ xs : List (List ℤ), listNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx ↦ h.1 x hx rfl, listNodup_sound xs h.2⟩

private lemma not_mem_leech_of_checkNotDiv (h d : ℕ) (hh0 : 0 < h) (hd0 : 0 < d) (hdh : d ∣ h)
    (w_num : List ℤ) (hlen : w_num.length = 24)
    (hcheck : checkNotDiv (h / d) w_num = true) :
    d • holeVec h w_num ∉ leechLattice.carrier := by
  let k : ℕ := h / d
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hh0 hdh) hd0
  have hdk : d * k = h := Nat.mul_div_cancel' hdh
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  have hdw (i : Fin 24) :
      (d • holeVec h w_num) i = ((w_num.getD i.val 0 : ℤ) : ℚ) / (2 * (k : ℚ)) := by
    simp only [Pi.smul_apply, nsmul_eq_mul, holeVec]
    have h1 : (h : ℚ) = (d : ℚ) * (k : ℚ) := by exact_mod_cast hdk.symm
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [h1]
    field_simp [hdq, hk0]
  intro hmem
  simp only [checkNotDiv, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hcheck
  rcases hcheck with ⟨x, hx_mem, hnotdiv⟩ | hfalse
  · obtain ⟨m, _, b, _, _, hvec⟩ := (mem_leechLattice_carrier_iff_exists _).mp hmem
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx_mem
    have hcoord := congrFun hvec ⟨idx, hlen ▸ hidx⟩
    rw [hdw ⟨idx, hlen ▸ hidx⟩] at hcoord
    have hget : w_num.getD idx 0 = w_num[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [hget] at hcoord
    have hmul : ((w_num[idx] : ℤ) : ℚ) =
        (((2 * b ⟨idx, hlen ▸ hidx⟩ + m) * (k : ℤ) : ℤ) : ℚ) := by
      push_cast at hcoord ⊢
      field_simp [hk0] at hcoord
      linarith
    have hint : w_num[idx] = (2 * b ⟨idx, hlen ▸ hidx⟩ + m) * (k : ℤ) := by exact_mod_cast hmul
    apply hnotdiv
    rw [hint, Int.mul_emod_left]
  · by_cases hall : ∀ x ∈ w_num, x % (k : ℤ) = 0
    · have hlen_map : (w_num.map fun x ↦ x / (k : ℤ)).length = 24 := by simp [hlen]
      have hvec_eq : d • holeVec h w_num = vecOfList (w_num.map fun x ↦ x / (k : ℤ)) := by
        funext i
        rw [hdw i]
        simp only [vecOfList]
        have hi : i.val < w_num.length := by omega
        have hi' : i.val < (w_num.map fun x ↦ x / (k : ℤ)).length := by simp [hi]
        have hget1 : w_num.getD i.val 0 = w_num[i.val] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        have hget2 : (w_num.map fun x ↦ x / (k : ℤ)).getD i.val 0 = w_num[i.val] / (k : ℤ) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        rw [hget1, hget2]
        have hdiv : w_num[i.val] = (w_num[i.val] / (k : ℤ)) * (k : ℤ) := by
          have hmod := hall w_num[i.val] (List.getElem_mem hi)
          have h := Int.emod_add_mul_ediv w_num[i.val] (k : ℤ)
          rw [hmod, zero_add, mul_comm] at h
          exact h.symm
        have hcast : ((w_num[i.val] : ℤ) : ℚ) = ((w_num[i.val] / (k : ℤ) : ℤ) : ℚ) * (k : ℚ) := by
          conv_lhs => rw [hdiv]
          push_cast; rfl
        rw [hcast]
        field_simp [hk0]
      rw [hvec_eq] at hmem
      have htrue := (isLeechIntList_iff _ hlen_map).mpr hmem
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    · push Not at hall
      obtain ⟨x, hx_mem, hnotdiv⟩ := hall
      obtain ⟨m, _, b, _, _, hvec⟩ := (mem_leechLattice_carrier_iff_exists _).mp hmem
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx_mem
      have hcoord := congrFun hvec ⟨idx, hlen ▸ hidx⟩
      rw [hdw ⟨idx, hlen ▸ hidx⟩] at hcoord
      have hget : w_num.getD idx 0 = w_num[idx] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      rw [hget] at hcoord
      have hmul : ((w_num[idx] : ℤ) : ℚ) =
          (((2 * b ⟨idx, hlen ▸ hidx⟩ + m) * (k : ℤ) : ℤ) : ℚ) := by
        push_cast at hcoord ⊢
        field_simp [hk0] at hcoord
        linarith
      have hint : w_num[idx] = (2 * b ⟨idx, hlen ▸ hidx⟩ + m) * (k : ℤ) := by exact_mod_cast hmul
      apply hnotdiv
      rw [hint, Int.mul_emod_left]

/-! ## Section 4: Master verification theorem -/

/-- **Master computable deep-hole verification theorem**: if `checkHole h w_num verts = true`, then
`w = holeVec h w_num` is a norm-`2` deep hole of `TauCeti.leechLattice` whose Kneser vector
neighbor `Λ^{[w]}` is isometric to `r.lattice` for a rootful Niemeier type `r` of Coxeter number
`r.coxeterNumber = h`, and any certified list of distinct (resp. BFS-connected) nearest vectors
bounds `24 + r.components.length` (resp. `max_i (rank_i + 1)`). -/
theorem exists_hole_of_checkHole (h : ℕ) (w_num : List ℤ) (verts : List (ℕ × List ℤ))
    (hcheck : checkHole h w_num verts = true) :
    let w := holeVec h w_num
    ∃ (hw : leechLattice.form w w = 2) (r : RootfulNiemeierType),
      IsLeechDeepHole w ∧
      Nonempty (IntegralLattice.Isometry
        (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩) r.lattice) ∧
      r.coxeterNumber = h ∧
      (∀ xs : List (List ℤ), checkDistinctNearest h w_num xs = true →
        xs.length ≤ 24 + r.components.length) ∧
      (∀ us : List (List ℤ), checkConnectedNearest h w_num us = true →
        ∃ i : Fin r.components.length, us.length ≤ (r.componentType i).rank + 1) := by
  classical
  dsimp only
  simp only [checkHole, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, List.mem_range] at hcheck
  rcases hcheck with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hh2, hlen_w⟩, hne_v⟩, hdot_w⟩, hw_leech⟩, hno_div⟩, hnodup_v⟩, hsum_m⟩, hall_v⟩,
      hbar_v⟩
  have hh_pos : 0 < h := by omega
  let w : Fin 24 → ℚ := holeVec h w_num
  have hw2 : leechLattice.form w w = 2 := leechLattice_form_holeVec_self h hh_pos w_num hdot_w
  -- Build the finite set `s` of nearest vectors and strictly positive rational weights `c`.
  have hv_len : ∀ p ∈ verts, p.2.length = 24 := fun p hp ↦ (hall_v p hp).1.1.2
  have hv_mem : ∀ p ∈ verts, vecOfList p.2 ∈ leechLattice.carrier := fun p hp ↦
    (isLeechIntList_iff p.2 (hv_len p hp)).mp (hall_v p hp).1.2
  have hv_dist : ∀ p ∈ verts, leechLattice.form (vecOfList p.2 - w) (vecOfList p.2 - w) = 2 :=
    fun p hp ↦ leechLattice_form_sub_holeVec_eq_two h hh_pos w_num p.2 (hall_v p hp).2
  have hv_pos : ∀ p ∈ verts, 0 < p.1 := fun p hp ↦ (hall_v p hp).1.1.1
  have hv_nodup : (verts.map Prod.snd).Nodup := listNodup_sound _ hnodup_v
  have hv_inj : ∀ i j : Fin verts.length,
      vecOfList (verts[i]).2 = vecOfList (verts[j]).2 → i = j := by
    intro i j hij
    have hlen_i : (verts[i]).2.length = 24 := hv_len _ (List.getElem_mem i.isLt)
    have hlen_j : (verts[j]).2.length = 24 := hv_len _ (List.getElem_mem j.isLt)
    have heq := vecOfList_injective_on_len24 hlen_i hlen_j hij
    have h1 : (verts.map Prod.snd)[i.val]'(by simp [i.isLt]) =
        (verts.map Prod.snd)[j.val]'(by simp [j.isLt]) := by
      simpa using heq
    have hval := (List.Nodup.getElem_inj_iff hv_nodup).mp h1
    exact Fin.ext hval
  let u : Fin verts.length → Fin 24 → ℚ := fun i ↦ vecOfList (verts[i]).2
  have hu_inj : Function.Injective u := fun i j h ↦ hv_inj i j h
  let s : Finset (Fin 24 → ℚ) := Finset.univ.image u
  let c : (Fin 24 → ℚ) → ℚ := fun x ↦
    if hx : ∃ i : Fin verts.length, u i = x then ((verts[hx.choose]).1 : ℚ) / (h : ℚ) else 0
  have hc_apply (i : Fin verts.length) : c (u i) = ((verts[i]).1 : ℚ) / (h : ℚ) := by
    have hx : ∃ j, u j = u i := ⟨i, rfl⟩
    simp only [c, hx, ↓reduceDIte]
    have hch : hx.choose = i := hu_inj hx.choose_spec
    simp only [hch]
  have hs_ne : s.Nonempty := by
    have hpos_len : 0 < verts.length := List.length_pos_iff.mpr hne_v
    exact ⟨u ⟨0, hpos_len⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hs_sub (x : Fin 24 → ℚ) (hx : x ∈ s) :
      x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hv_mem _ (List.getElem_mem i.isLt), hv_dist _ (List.getElem_mem i.isLt)⟩
  have hc_pos (x : Fin 24 → ℚ) (hx : x ∈ s) : 0 < c x := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hc_apply i]
    exact div_pos (by exact_mod_cast hv_pos _ (List.getElem_mem i.isLt)) (by exact_mod_cast hh_pos)
  have hc_sum_one : ∑ x ∈ s, c x = 1 := by
    rw [Finset.sum_image (fun i _ j _ h ↦ hu_inj h)]
    simp_rw [hc_apply, ← Finset.sum_div]
    have hsum_nat : ∑ i : Fin verts.length, (verts[i]).1 = h := by
      rw [← hsum_m, Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp
    have hsum_q : ∑ i : Fin verts.length, ((verts[i]).1 : ℚ) = (h : ℚ) := by
      exact_mod_cast hsum_nat
    have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh_pos.ne'
    rw [hsum_q, div_self hh0]
  have hsum_x : ∑ x ∈ s, c x • x = w := by
    rw [Finset.sum_image (fun i _ j _ h ↦ hu_inj h)]
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc_apply, u, vecOfList, w, holeVec]
    have hbar := hbar_v k.val k.isLt
    have hsum_int : ∑ i : Fin verts.length, ((verts[i]).1 : ℤ) * (verts[i]).2.getD k.val 0 =
        w_num.getD k.val 0 := by
      rw [← hbar, Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2; simp
    have hsum_q : ∑ i : Fin verts.length,
        ((verts[i]).1 : ℚ) * ((verts[i]).2.getD k.val 0 : ℚ) = (w_num.getD k.val 0 : ℚ) := by
      exact_mod_cast hsum_int
    have hlhs : ∑ i : Fin verts.length,
        ((verts[i]).1 : ℚ) / (h : ℚ) * (((verts[i]).2.getD k.val 0 : ℤ) : ℚ) / 2 =
        (∑ i : Fin verts.length, ((verts[i]).1 : ℚ) * ((verts[i]).2.getD k.val 0 : ℚ)) /
          (2 * (h : ℚ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hrew : ∑ i : Fin verts.length,
        ((verts[i]).1 : ℚ) / (h : ℚ) * ((((verts[i]).2.getD k.val 0 : ℤ) : ℚ) / 2) =
        ∑ i : Fin verts.length,
          ((verts[i]).1 : ℚ) / (h : ℚ) * (((verts[i]).2.getD k.val 0 : ℤ) : ℚ) / 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, hlhs, hsum_q]
  have hsum0 : ∑ x ∈ s, c x • (x - w) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum_one, one_smul, hsum_x,
      sub_self]
  have hhole : IsLeechDeepHole w :=
    isLeechDeepHole_of_convexCombination hs_sub (fun x hx ↦ (hc_pos x hx).le)
      (by rw [hc_sum_one]; norm_num) (by rw [hc_sum_one, one_smul]; exact hsum_x)
  obtain ⟨r, ⟨e⟩⟩ := exists_rootfulNiemeierType_vectorNeighbor hw2
  obtain ⟨hord, T, _, hT_mem, hT_card, _, _, _⟩ :=
    alcoveRigidity_of_convexRelation hw2 r e s c hs_ne hs_sub hc_pos hsum0
  -- Exact order `r.coxeterNumber = h`.
  have hhw_mem : h • w ∈ leechLattice.carrier := by
    have heq : h • w = vecOfList w_num := by
      funext i
      simp only [Pi.smul_apply, nsmul_eq_mul, w, holeVec, vecOfList]
      have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh_pos.ne'
      field_simp [hh0]
    rw [heq]
    exact (isLeechIntList_iff w_num hlen_w).mp hw_leech
  have hdiv : r.coxeterNumber ∣ h := (hord h hh_pos).mp hhw_mem
  have hcox : r.coxeterNumber = h := by
    have hle : r.coxeterNumber ≤ h := Nat.le_of_dvd hh_pos hdiv
    by_contra hne
    have hlt : r.coxeterNumber < h := lt_of_le_of_ne hle hne
    have hpos_r : 0 < r.coxeterNumber := by cases r <;> decide
    simp only [checkNoProperDiv, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at hno_div
    have hd_chk := hno_div r.coxeterNumber hlt
    have hmod0 : h % r.coxeterNumber = 0 := Nat.mod_eq_zero_of_dvd hdiv
    rcases hd_chk with (h0 | hmodne) | hchk_div
    · omega
    · exact hmodne hmod0
    · exact not_mem_leech_of_checkNotDiv h r.coxeterNumber hh_pos hpos_r hdiv w_num hlen_w hchk_div
        ((hord r.coxeterNumber hpos_r).mpr dvd_rfl)
  refine ⟨hw2, r, hhole, ⟨e⟩, hcox, ?_, ?_⟩
  · -- Distinct nearest vectors cardinality bound.
    intro xs hxs
    simp only [checkDistinctNearest, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hxs
    rcases hxs with ⟨hnodup_xs, hall_xs⟩
    have hnod : xs.Nodup := listNodup_sound xs hnodup_xs
    have hlen_xs : ∀ a ∈ xs, a.length = 24 := fun a ha ↦ (hall_xs a ha).1.1
    let f : Fin xs.length → Fin 24 → ℚ := fun i ↦ vecOfList xs[i]
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 := vecOfList_injective_on_len24 (hlen_xs _ (List.getElem_mem i.isLt))
        (hlen_xs _ (List.getElem_mem j.isLt)) hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp h1)
    have hf_sub : Finset.univ.image f ⊆ T := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [hT_mem, mem_nearestVectors]
      have ha := hall_xs _ (List.getElem_mem i.isLt)
      exact ⟨(isLeechIntList_iff _ ha.1.1).mp ha.1.2,
        leechLattice_form_sub_holeVec_eq_two h hh_pos w_num _ ha.2⟩
    have hcard := Finset.card_le_card hf_sub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, hT_card]
      at hcard
    exact hcard
  · -- Connected component size bound.
    intro us hus
    simp only [checkConnectedNearest, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true, bne_iff_ne, ne_eq] at hus
    rcases hus with ⟨⟨hne_us, hdist_us⟩, hbfs⟩
    simp only [checkDistinctNearest, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hdist_us
    rcases hdist_us with ⟨hnodup_us, hall_us⟩
    have hnod : us.Nodup := listNodup_sound us hnodup_us
    have hlen_us : ∀ a ∈ us, a.length = 24 := fun a ha ↦ (hall_us a ha).1.1
    let f : Fin us.length → Fin 24 → ℚ := fun i ↦ vecOfList us[i]
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 := vecOfList_injective_on_len24 (hlen_us _ (List.getElem_mem i.isLt))
        (hlen_us _ (List.getElem_mem j.isLt)) hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp h1)
    let U : Finset (Fin 24 → ℚ) := Finset.univ.image f
    have hpos_len : 0 < us.length := List.length_pos_iff.mpr hne_us
    have hU_ne : U.Nonempty := ⟨f ⟨0, hpos_len⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hU_sub (x : Fin 24 → ℚ) (hx : x ∈ U) : x ∈ nearestVectors w := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_nearestVectors]
      have ha := hall_us _ (List.getElem_mem i.isLt)
      exact ⟨(isLeechIntList_iff _ ha.1.1).mp ha.1.2,
        leechLattice_form_sub_holeVec_eq_two h hh_pos w_num _ ha.2⟩
    let R : (Fin 24 → ℚ) → (Fin 24 → ℚ) → Prop :=
      fun a b ↦ a ∈ U ∧ b ∈ U ∧ leechLattice.form (a - w) (b - w) ≠ 0
    have hR_symm {a b : Fin 24 → ℚ} (hab : R a b) : R b a :=
      ⟨hab.2.1, hab.1, by rw [leechLattice.isSymm.eq]; exact hab.2.2⟩
    have hreach0 : ∀ k (hk : k < us.length),
        Relation.ReflTransGen R (f ⟨0, hpos_len⟩) (f ⟨k, hk⟩) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0; exact Relation.ReflTransGen.refl
        · rcases hbfs k hk with h0 | ⟨j, hj_lt, hip_ne⟩
          · exact absurd h0 hk0
          · have hj : j < us.length := lt_trans hj_lt hk
            have hprev := ih j hj_lt hj
            refine hprev.tail ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
              Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
            have hgetj : us.getD j [] = us[j] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            have hgetk : us.getD k [] = us[k] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
            rw [hgetj, hgetk] at hip_ne
            change leechLattice.form (vecOfList us[j] - holeVec h w_num)
              (vecOfList us[k] - holeVec h w_num) ≠ 0
            rw [leechLattice_form_sub_holeVec h hh_pos w_num us[j] us[k]]
            have hh0 : (8 * (h : ℚ) ^ 2) ≠ 0 := by positivity
            exact div_ne_zero (by exact_mod_cast hip_ne) hh0
    have hRTG_symm {a b : Fin 24 → ℚ} (h : Relation.ReflTransGen R a b) :
        Relation.ReflTransGen R b a := by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact (Relation.ReflTransGen.single (hR_symm hstep)).trans ih
    have hU_conn (x : Fin 24 → ℚ) (hx : x ∈ U) (y : Fin 24 → ℚ) (hy : y ∈ U) :
        Relation.ReflTransGen R x y := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact (hRTG_symm (hreach0 i.val i.isLt)).trans (hreach0 j.val j.isLt)
    obtain ⟨i, hi⟩ := exists_component_card_le_of_connected_nearestVectors
      hw2 r e s c hs_ne hs_sub hc_pos hsum0 U hU_ne hU_sub hU_conn
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hi
    exact ⟨i, hi⟩

end PaperLib.LinearAlgebra.IntegralLattice.DeepHole
