/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valued Quivers and Combinatorial Mutation Rules

This module formalizes skew-symmetrizable valued quivers `QuantumCluster.ValuedQuiver` over
arbitrary (possibly infinite) vertex and mutable-index types `(K, Kex)` with mutable embedding
`row : Kex ↪ K`, together with the combinatorial three-rule `(R)`/`(NC)`/`(C)` valued quiver
mutation algorithm `algQuiverMutation`, its exact equivalence with `TauCeti.matrixMutation`,
involutivity, the bridge `ofExchangeMatrix` from `TauCeti.ExchangeMatrix`, and a non-simply-laced
rank-2 (`B_2`) witness.

## Main declarations

* `QuantumCluster.ValuedQuiver`, `QuantumCluster.ValuedQuiver.toMatrix`,
  `QuantumCluster.ValuedQuiver.ofMatrix`, `QuantumCluster.ValuedQuiver.ofExchangeMatrix`
* `QuantumCluster.ValuedQuiver.twoPathFwd`, `QuantumCluster.ValuedQuiver.twoPathBwd`,
  `QuantumCluster.ValuedQuiver.algQuiverWeightPair`, `QuantumCluster.ValuedQuiver.algQuiverMutation`
* `QuantumCluster.ValuedQuiver.algQuiverMutation_eq_matrixMutation`,
  `QuantumCluster.ValuedQuiver.algQuiverMutation_algQuiverMutation`,
  `QuantumCluster.ValuedQuiver.algQuiverMutation_ofExchangeMatrix`
* `QuantumCluster.b2ValuedQuiver`, `QuantumCluster.b2ValuedQuiver_mutate_zero_toMatrix`
-/

public section

open Matrix

namespace QuantumCluster

/-! ### 1. Valued Quivers and Matrix Bridges -/

/-- A skew-symmetrizable valued quiver on vertex set `K` with mutable embedding `row : Kex ↪ K`,
nonnegative directed arrow multiplicities `outWeight` (`i → row j`) and `inWeight`
(`row j → i`), positive vertex weights `d`, no 2-cycles, and skew-symmetrizability on the
mutable principal block. -/
@[ext]
structure ValuedQuiver (K Kex : Type*) where
  /-- Embedding of mutable vertices into all vertices. -/
  row : Kex ↪ K
  /-- Multiplicity of the directed arrow `i → row j`. -/
  outWeight : K → Kex → ℕ
  /-- Multiplicity of the directed arrow `row j → i`. -/
  inWeight : K → Kex → ℕ
  /-- Positive vertex symmetrizer weights on mutable indices. -/
  d : Kex → ℕ
  /-- Positivity `0 < d k` for all mutable indices. -/
  d_pos : ∀ k : Kex, 0 < d k
  /-- No oriented 2-cycles between `i` and `row j`. -/
  no_two_cycle : ∀ (i : K) (j : Kex), outWeight i j = 0 ∨ inWeight i j = 0
  /-- Skew-symmetrizability `(d i) * b_{row i, j} = -(d j) * b_{row j, i}` on mutable pairs. -/
  skew_symm : ∀ i j : Kex,
    (d i : ℤ) * ((outWeight (row i) j : ℤ) - (inWeight (row i) j : ℤ)) =
      -((d j : ℤ) * ((outWeight (row j) i : ℤ) - (inWeight (row j) i : ℤ)))

namespace ValuedQuiver

section MatrixBridge

variable {K Kex : Type*}

/-- Self-outward arrow weight at any mutable vertex vanishes. -/
@[simp, grind =]
theorem outWeight_row_self (Q : ValuedQuiver K Kex) (k : Kex) :
    Q.outWeight (Q.row k) k = 0 := by
  have h := Q.skew_symm k k
  have hd : (0 : ℤ) < (Q.d k : ℤ) := Int.natCast_pos.mpr (Q.d_pos k)
  have heq : (Q.outWeight (Q.row k) k : ℤ) - (Q.inWeight (Q.row k) k : ℤ) = 0 := by
    nlinarith
  rcases Q.no_two_cycle (Q.row k) k with h0 | h0 <;> omega

/-- Self-inward arrow weight at any mutable vertex vanishes. -/
@[simp, grind =]
theorem inWeight_row_self (Q : ValuedQuiver K Kex) (k : Kex) :
    Q.inWeight (Q.row k) k = 0 := by
  have h := Q.skew_symm k k
  have hd : (0 : ℤ) < (Q.d k : ℤ) := Int.natCast_pos.mpr (Q.d_pos k)
  have heq : (Q.outWeight (Q.row k) k : ℤ) - (Q.inWeight (Q.row k) k : ℤ) = 0 := by
    nlinarith
  rcases Q.no_two_cycle (Q.row k) k with h0 | h0 <;> omega

/-- Signed exchange matrix `B_{i j} = outWeight i j - inWeight i j` attached to a valued quiver. -/
def toMatrix (Q : ValuedQuiver K Kex) : Matrix K Kex ℤ :=
  Matrix.of fun i j ↦ (Q.outWeight i j : ℤ) - (Q.inWeight i j : ℤ)

/-- Unapplied definitional unfolding of `ValuedQuiver.toMatrix`. -/
theorem toMatrix_def (Q : ValuedQuiver K Kex) :
    Q.toMatrix = Matrix.of fun i j ↦ (Q.outWeight i j : ℤ) - (Q.inWeight i j : ℤ) := by
  with_unfolding_all rfl

/-- Entrywise evaluation of `ValuedQuiver.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply (Q : ValuedQuiver K Kex) (i : K) (j : Kex) :
    Q.toMatrix i j = (Q.outWeight i j : ℤ) - (Q.inWeight i j : ℤ) := by
  with_unfolding_all rfl

/-- Diagonal entries of `Q.toMatrix` at mutable rows vanish. -/
@[grind =]
theorem toMatrix_diag_zero (Q : ValuedQuiver K Kex) (k : Kex) :
    Q.toMatrix (Q.row k) k = 0 := by
  simp [toMatrix_apply]

/-- The positive part of `Q.toMatrix i j` equals `Q.outWeight i j`. -/
@[grind =]
theorem toMatrix_posPart (Q : ValuedQuiver K Kex) (i : K) (j : Kex) :
    (Q.toMatrix i j)⁺ = (Q.outWeight i j : ℤ) := by
  rw [toMatrix_apply]
  rcases Q.no_two_cycle i j with h | h <;> simp [h]

/-- The negative part of `Q.toMatrix i j` equals `Q.inWeight i j`. -/
@[grind =]
theorem toMatrix_negPart (Q : ValuedQuiver K Kex) (i : K) (j : Kex) :
    (Q.toMatrix i j)⁻ = (Q.inWeight i j : ℤ) := by
  rw [toMatrix_apply]
  rcases Q.no_two_cycle i j with h | h <;> simp [h]

/-- Two valued quivers with identical `row`, `d`, and `toMatrix` are equal. -/
theorem ext_of_toMatrix {Q₁ Q₂ : ValuedQuiver K Kex} (hrow : Q₁.row = Q₂.row)
    (hd : Q₁.d = Q₂.d) (hB : Q₁.toMatrix = Q₂.toMatrix) : Q₁ = Q₂ := by
  cases Q₁ with | mk r₁ out₁ in₁ d₁ dp₁ ntc₁ sk₁ =>
  cases Q₂ with | mk r₂ out₂ in₂ d₂ dp₂ ntc₂ sk₂ =>
  dsimp only at hrow hd
  subst hrow hd
  have hpos_eq : ∀ a b : ℕ, a = 0 ∨ b = 0 → (((a : ℤ) - (b : ℤ))⁺ : ℤ) = (a : ℤ) := by
    rintro a b (rfl | rfl) <;> simp
  have hneg_eq : ∀ a b : ℕ, a = 0 ∨ b = 0 → (((a : ℤ) - (b : ℤ))⁻ : ℤ) = (b : ℤ) := by
    rintro a b (rfl | rfl) <;> simp
  have hout : out₁ = out₂ := funext fun i ↦ funext fun j ↦ by
    have he := congrArg (fun M : Matrix K Kex ℤ ↦ (M i j)⁺) hB
    rw [toMatrix_apply, toMatrix_apply, hpos_eq _ _ (ntc₁ i j), hpos_eq _ _ (ntc₂ i j)] at he
    exact Int.ofNat.inj he
  have hin : in₁ = in₂ := funext fun i ↦ funext fun j ↦ by
    have he := congrArg (fun M : Matrix K Kex ℤ ↦ (M i j)⁻) hB
    rw [toMatrix_apply, toMatrix_apply, hneg_eq _ _ (ntc₁ i j), hneg_eq _ _ (ntc₂ i j)] at he
    exact Int.ofNat.inj he
  subst hout hin
  rfl

/-- Construct a `ValuedQuiver` from a rectangular exchange matrix `B` and positive weights `d`
satisfying skew-symmetrizability on the mutable principal block. -/
def ofMatrix (row : Kex ↪ K) (B : Matrix K Kex ℤ) (d : Kex → ℕ) (hd : ∀ k, 0 < d k)
    (hskew : ∀ i j : Kex, (d i : ℤ) * B (row i) j = -((d j : ℤ) * B (row j) i)) :
    ValuedQuiver K Kex where
  row := row
  outWeight i j := (B i j)⁺.toNat
  inWeight i j := (B i j)⁻.toNat
  d := d
  d_pos := hd
  no_two_cycle i j := by
    rcases le_total (B i j) 0 with h | h
    · left; simp [posPart_eq_zero.mpr h]
    · right; simp [negPart_eq_zero.mpr h]
  skew_symm i j := by
    have hsub : ∀ z : ℤ, ((z⁺.toNat : ℤ) - (z⁻.toNat : ℤ)) = z := fun z ↦ by
      rw [Int.toNat_of_nonneg (posPart_nonneg z), Int.toNat_of_nonneg (negPart_nonneg z),
        posPart_sub_negPart]
    rw [hsub, hsub]
    exact hskew i j

/-- Mutable embedding of `ofMatrix`. -/
@[simp, grind =]
theorem ofMatrix_row (row : Kex ↪ K) (B : Matrix K Kex ℤ) (d : Kex → ℕ) (hd : ∀ k, 0 < d k)
    (hskew : ∀ i j : Kex, (d i : ℤ) * B (row i) j = -((d j : ℤ) * B (row j) i)) :
    (ofMatrix row B d hd hskew).row = row := by
  with_unfolding_all rfl

/-- Outward weights of `ofMatrix`. -/
@[simp, grind =]
theorem ofMatrix_outWeight (row : Kex ↪ K) (B : Matrix K Kex ℤ) (d : Kex → ℕ) (hd : ∀ k, 0 < d k)
    (hskew : ∀ i j : Kex, (d i : ℤ) * B (row i) j = -((d j : ℤ) * B (row j) i))
    (i : K) (j : Kex) :
    (ofMatrix row B d hd hskew).outWeight i j = (B i j)⁺.toNat := by
  with_unfolding_all rfl

/-- Inward weights of `ofMatrix`. -/
@[simp, grind =]
theorem ofMatrix_inWeight (row : Kex ↪ K) (B : Matrix K Kex ℤ) (d : Kex → ℕ) (hd : ∀ k, 0 < d k)
    (hskew : ∀ i j : Kex, (d i : ℤ) * B (row i) j = -((d j : ℤ) * B (row j) i))
    (i : K) (j : Kex) :
    (ofMatrix row B d hd hskew).inWeight i j = (B i j)⁻.toNat := by
  with_unfolding_all rfl

/-- Signed matrix of `ofMatrix` recovers `B`. -/
@[simp, grind =]
theorem toMatrix_ofMatrix (row : Kex ↪ K) (B : Matrix K Kex ℤ) (d : Kex → ℕ) (hd : ∀ k, 0 < d k)
    (hskew : ∀ i j : Kex, (d i : ℤ) * B (row i) j = -((d j : ℤ) * B (row j) i)) :
    (ofMatrix row B d hd hskew).toMatrix = B := by
  ext i j
  simp only [toMatrix_apply, ofMatrix_outWeight, ofMatrix_inWeight,
    Int.toNat_of_nonneg (posPart_nonneg _), Int.toNat_of_nonneg (negPart_nonneg _),
    posPart_sub_negPart]

/-- Canonical `ValuedQuiver` attached to a `TauCeti.ExchangeMatrix`. -/
def ofExchangeMatrix {row : Kex ↪ K} (E : TauCeti.ExchangeMatrix row) : ValuedQuiver K Kex :=
  ofMatrix row E.matrix (fun k ↦ (E.symmetrizer k).toNat)
    (fun k ↦ Int.lt_toNat.mpr (E.symmetrizer_pos k))
    fun i j ↦ by
      rw [Int.toNat_of_nonneg (E.symmetrizer_pos i).le,
        Int.toNat_of_nonneg (E.symmetrizer_pos j).le]
      exact E.symmetrizer_mul_matrix i j

/-- Definitional unfolding of `ofExchangeMatrix`. -/
theorem ofExchangeMatrix_def {row : Kex ↪ K} (E : TauCeti.ExchangeMatrix row) :
    ofExchangeMatrix E =
      ofMatrix row E.matrix (fun k ↦ (E.symmetrizer k).toNat)
        (fun k ↦ Int.lt_toNat.mpr (E.symmetrizer_pos k))
        (fun i j ↦ by
          rw [Int.toNat_of_nonneg (E.symmetrizer_pos i).le,
            Int.toNat_of_nonneg (E.symmetrizer_pos j).le]
          exact E.symmetrizer_mul_matrix i j) := by
  with_unfolding_all rfl

/-- Mutable embedding of `ofExchangeMatrix E`. -/
@[simp, grind =]
theorem ofExchangeMatrix_row {row : Kex ↪ K} (E : TauCeti.ExchangeMatrix row) :
    (ofExchangeMatrix E).row = row := by
  with_unfolding_all rfl

/-- Vertex symmetrizer weights of `ofExchangeMatrix E`. -/
@[simp, grind =]
theorem ofExchangeMatrix_d {row : Kex ↪ K} (E : TauCeti.ExchangeMatrix row) (k : Kex) :
    (ofExchangeMatrix E).d k = (E.symmetrizer k).toNat := by
  with_unfolding_all rfl

/-- Outward arrow weights of `ofExchangeMatrix E`. -/
@[simp, grind =]
theorem ofExchangeMatrix_outWeight {row : Kex ↪ K} (E : TauCeti.ExchangeMatrix row)
    (i : K) (j : Kex) :
    (ofExchangeMatrix E).outWeight i j = (E.matrix i j)⁺.toNat := by
  with_unfolding_all rfl

/-- Inward arrow weights of `ofExchangeMatrix E`. -/
@[simp, grind =]
theorem ofExchangeMatrix_inWeight {row : Kex ↪ K} (E : TauCeti.ExchangeMatrix row)
    (i : K) (j : Kex) :
    (ofExchangeMatrix E).inWeight i j = (E.matrix i j)⁻.toNat := by
  with_unfolding_all rfl

/-- Signed matrix of `ofExchangeMatrix E` equals `E.matrix`. -/
@[simp, grind =]
theorem toMatrix_ofExchangeMatrix {row : Kex ↪ K} (E : TauCeti.ExchangeMatrix row) :
    (ofExchangeMatrix E).toMatrix = E.matrix :=
  toMatrix_ofMatrix _ _ _ _ _

end MatrixBridge

/-! ### 2. Combinatorial `(R)/(NC)/(C)` Valued Quiver Mutation -/

section AlgorithmicMutation

variable {K Kex : Type*}

/-- Forward length-2 path multiplicity `i → row k → row j` through `k`. -/
def twoPathFwd (Q : ValuedQuiver K Kex) (k : Kex) (i : K) (j : Kex) : ℕ :=
  Q.outWeight i k * Q.outWeight (Q.row k) j

/-- Unfolding of `twoPathFwd`. -/
theorem twoPathFwd_def (Q : ValuedQuiver K Kex) (k : Kex) (i : K) (j : Kex) :
    Q.twoPathFwd k i j = Q.outWeight i k * Q.outWeight (Q.row k) j := by
  with_unfolding_all rfl

/-- Backward length-2 path multiplicity `row j → row k → i` through `k`. -/
def twoPathBwd (Q : ValuedQuiver K Kex) (k : Kex) (i : K) (j : Kex) : ℕ :=
  Q.inWeight i k * Q.inWeight (Q.row k) j

/-- Unfolding of `twoPathBwd`. -/
theorem twoPathBwd_def (Q : ValuedQuiver K Kex) (k : Kex) (i : K) (j : Kex) :
    Q.twoPathBwd k i j = Q.inWeight i k * Q.inWeight (Q.row k) j := by
  with_unfolding_all rfl

/-- Combinatorial `(R)`/`(NC)`/`(C)` valued quiver weight pair `(out', in')` after mutating
`Q` at `k`:
* **(R)** incident to `k` (`i = row k ∨ j = k`): reverse arrow (`(inWeight i j, outWeight i j)`),
* **(C)** 3-cycle cancellation when a length-2 path opposes an existing arrow,
* **(NC)** non-cancelling path addition otherwise. -/
def algQuiverWeightPair [DecidableEq K] [DecidableEq Kex] (Q : ValuedQuiver K Kex)
    (k : Kex) (i : K) (j : Kex) : ℕ × ℕ :=
  if i = Q.row k ∨ j = k then
    (Q.inWeight i j, Q.outWeight i j)
  else
    let fwd := Q.twoPathFwd k i j
    let bwd := Q.twoPathBwd k i j
    if 0 < fwd then
      if 0 < Q.inWeight i j then
        if fwd ≤ Q.inWeight i j then (0, Q.inWeight i j - fwd)
        else (fwd - Q.inWeight i j, 0)
      else
        (Q.outWeight i j + fwd, 0)
    else if 0 < bwd then
      if 0 < Q.outWeight i j then
        if bwd ≤ Q.outWeight i j then (Q.outWeight i j - bwd, 0)
        else (0, bwd - Q.outWeight i j)
      else
        (0, Q.inWeight i j + bwd)
    else
      (Q.outWeight i j, Q.inWeight i j)

/-- Unapplied definitional unfolding of `algQuiverWeightPair`. -/
theorem algQuiverWeightPair_def [DecidableEq K] [DecidableEq Kex] (Q : ValuedQuiver K Kex)
    (k : Kex) (i : K) (j : Kex) :
    Q.algQuiverWeightPair k i j =
      if i = Q.row k ∨ j = k then
        (Q.inWeight i j, Q.outWeight i j)
      else
        let fwd := Q.twoPathFwd k i j
        let bwd := Q.twoPathBwd k i j
        if 0 < fwd then
          if 0 < Q.inWeight i j then
            if fwd ≤ Q.inWeight i j then (0, Q.inWeight i j - fwd)
            else (fwd - Q.inWeight i j, 0)
          else
            (Q.outWeight i j + fwd, 0)
        else if 0 < bwd then
          if 0 < Q.outWeight i j then
            if bwd ≤ Q.outWeight i j then (Q.outWeight i j - bwd, 0)
            else (0, bwd - Q.outWeight i j)
          else
            (0, Q.inWeight i j + bwd)
        else
          (Q.outWeight i j, Q.inWeight i j) := by
  with_unfolding_all rfl

/-- Rule **(R)**: arrows incident to the mutated vertex `k` are reversed. -/
theorem algQuiverWeightPair_rev [DecidableEq K] [DecidableEq Kex] (Q : ValuedQuiver K Kex)
    {k : Kex} {i : K} {j : Kex} (h : i = Q.row k ∨ j = k) :
    Q.algQuiverWeightPair k i j = (Q.inWeight i j, Q.outWeight i j) := by
  rw [algQuiverWeightPair_def]
  simp [h]

private theorem algQuiverWeightPair_no_two_cycle [DecidableEq K] [DecidableEq Kex]
    (Q : ValuedQuiver K Kex) (k : Kex) (i : K) (j : Kex) :
    (Q.algQuiverWeightPair k i j).1 = 0 ∨ (Q.algQuiverWeightPair k i j).2 = 0 := by
  rw [algQuiverWeightPair_def]
  simp only []
  split_ifs <;>
    first
    | exact (Q.no_two_cycle i j).symm
    | exact Q.no_two_cycle i j
    | (left; rfl)
    | (right; rfl)

private theorem algQuiverWeightPair_signed [DecidableEq K] [DecidableEq Kex]
    (Q : ValuedQuiver K Kex) (k : Kex) (i : K) (j : Kex) :
    ((Q.algQuiverWeightPair k i j).1 : ℤ) - ((Q.algQuiverWeightPair k i j).2 : ℤ) =
      TauCeti.matrixMutation Q.row Q.toMatrix k i j := by
  rw [TauCeti.matrixMutation_apply, algQuiverWeightPair_def]
  simp only [toMatrix_posPart, toMatrix_negPart]
  simp only [toMatrix_apply, twoPathFwd_def, twoPathBwd_def]
  split_ifs with hk hfwd hin hle hbwd hout hble
  · ring
  · have hout0 : Q.outWeight i j = 0 := (Q.no_two_cycle i j).resolve_right (by omega)
    have hbw0 : Q.inWeight i k * Q.inWeight (Q.row k) j = 0 := by
      rcases Q.no_two_cycle i k with h1 | h1
      · exfalso; simp [h1] at hfwd
      · simp [h1]
    push_cast [hle]
    rw [hout0, Nat.cast_zero,
      show (Q.inWeight i k : ℤ) * Q.inWeight (Q.row k) j = 0 from by exact_mod_cast hbw0]
    ring
  · have hout0 : Q.outWeight i j = 0 := (Q.no_two_cycle i j).resolve_right (by omega)
    have hbw0 : Q.inWeight i k * Q.inWeight (Q.row k) j = 0 := by
      rcases Q.no_two_cycle i k with h1 | h1
      · exfalso; simp [h1] at hfwd
      · simp [h1]
    have hle' : Q.inWeight i j ≤ Q.outWeight i k * Q.outWeight (Q.row k) j :=
      Nat.le_of_not_le hle
    push_cast [hle']
    rw [hout0, Nat.cast_zero,
      show (Q.inWeight i k : ℤ) * Q.inWeight (Q.row k) j = 0 from by exact_mod_cast hbw0]
    ring
  · have hin0 : Q.inWeight i j = 0 := by omega
    have hbw0 : Q.inWeight i k * Q.inWeight (Q.row k) j = 0 := by
      rcases Q.no_two_cycle i k with h1 | h1
      · exfalso; simp [h1] at hfwd
      · simp [h1]
    push_cast
    rw [hin0, Nat.cast_zero,
      show (Q.inWeight i k : ℤ) * Q.inWeight (Q.row k) j = 0 from by exact_mod_cast hbw0]
    ring
  · have hin0 : Q.inWeight i j = 0 := (Q.no_two_cycle i j).resolve_left (by omega)
    have hfw0 : Q.outWeight i k * Q.outWeight (Q.row k) j = 0 := Nat.eq_zero_of_not_pos hfwd
    push_cast [hble]
    rw [hin0, Nat.cast_zero,
      show (Q.outWeight i k : ℤ) * Q.outWeight (Q.row k) j = 0 from by exact_mod_cast hfw0]
    ring
  · have hin0 : Q.inWeight i j = 0 := (Q.no_two_cycle i j).resolve_left (by omega)
    have hfw0 : Q.outWeight i k * Q.outWeight (Q.row k) j = 0 := Nat.eq_zero_of_not_pos hfwd
    have hble' : Q.outWeight i j ≤ Q.inWeight i k * Q.inWeight (Q.row k) j :=
      Nat.le_of_not_le hble
    push_cast [hble']
    rw [hin0, Nat.cast_zero,
      show (Q.outWeight i k : ℤ) * Q.outWeight (Q.row k) j = 0 from by exact_mod_cast hfw0]
    ring
  · have hout0 : Q.outWeight i j = 0 := by omega
    have hfw0 : Q.outWeight i k * Q.outWeight (Q.row k) j = 0 := Nat.eq_zero_of_not_pos hfwd
    push_cast
    rw [hout0, Nat.cast_zero,
      show (Q.outWeight i k : ℤ) * Q.outWeight (Q.row k) j = 0 from by exact_mod_cast hfw0]
    ring
  · have hfw0 : Q.outWeight i k * Q.outWeight (Q.row k) j = 0 := Nat.eq_zero_of_not_pos hfwd
    have hbw0 : Q.inWeight i k * Q.inWeight (Q.row k) j = 0 := Nat.eq_zero_of_not_pos hbwd
    rw [show (Q.outWeight i k : ℤ) * Q.outWeight (Q.row k) j = 0 from by exact_mod_cast hfw0,
      show (Q.inWeight i k : ℤ) * Q.inWeight (Q.row k) j = 0 from by exact_mod_cast hbw0]
    ring

/-- Combinatorial valued quiver mutation in direction `k : Kex` implementing the literal
`(R)`/`(NC)`/`(C)` rules. -/
def algQuiverMutation [DecidableEq K] [DecidableEq Kex] (Q : ValuedQuiver K Kex)
    (k : Kex) : ValuedQuiver K Kex where
  row := Q.row
  outWeight i j := (Q.algQuiverWeightPair k i j).1
  inWeight i j := (Q.algQuiverWeightPair k i j).2
  d := Q.d
  d_pos := Q.d_pos
  no_two_cycle i j := algQuiverWeightPair_no_two_cycle Q k i j
  skew_symm i j := by
    rw [algQuiverWeightPair_signed, algQuiverWeightPair_signed]
    have hsk : (Q.toMatrix.submatrix Q.row id).IsSkewSymmetrizer (fun m ↦ (Q.d m : ℤ)) :=
      { pos := fun m ↦ Int.natCast_pos.mpr (Q.d_pos m)
        mul_apply := fun a b ↦ by simpa using Q.skew_symm a b }
    have hmut := hsk.matrixMutation k
    rw [TauCeti.matrixMutation_refl_submatrix_row] at hmut
    exact hmut.mul_apply i j

/-- Definitional unfolding of `algQuiverMutation`. -/
theorem algQuiverMutation_def [DecidableEq K] [DecidableEq Kex] (Q : ValuedQuiver K Kex)
    (k : Kex) :
    Q.algQuiverMutation k =
      { row := Q.row
        outWeight := fun i j ↦ (Q.algQuiverWeightPair k i j).1
        inWeight := fun i j ↦ (Q.algQuiverWeightPair k i j).2
        d := Q.d
        d_pos := Q.d_pos
        no_two_cycle := by with_unfolding_all exact (Q.algQuiverMutation k).no_two_cycle
        skew_symm := by with_unfolding_all exact (Q.algQuiverMutation k).skew_symm } := by
  apply ext_of_toMatrix <;> with_unfolding_all rfl

/-- Mutable embedding is preserved by `algQuiverMutation`. -/
@[simp, grind =]
theorem algQuiverMutation_row [DecidableEq K] [DecidableEq Kex] (Q : ValuedQuiver K Kex)
    (k : Kex) : (Q.algQuiverMutation k).row = Q.row := by
  with_unfolding_all rfl

/-- Symmetrizer weights are preserved by `algQuiverMutation`. -/
@[simp, grind =]
theorem algQuiverMutation_d [DecidableEq K] [DecidableEq Kex] (Q : ValuedQuiver K Kex)
    (k : Kex) : (Q.algQuiverMutation k).d = Q.d := by
  with_unfolding_all rfl

/-- Outward weights of `Q.algQuiverMutation k`. -/
@[simp, grind =]
theorem algQuiverMutation_outWeight [DecidableEq K] [DecidableEq Kex] (Q : ValuedQuiver K Kex)
    (k : Kex) (i : K) (j : Kex) :
    (Q.algQuiverMutation k).outWeight i j = (Q.algQuiverWeightPair k i j).1 := by
  with_unfolding_all rfl

/-- Inward weights of `Q.algQuiverMutation k`. -/
@[simp, grind =]
theorem algQuiverMutation_inWeight [DecidableEq K] [DecidableEq Kex] (Q : ValuedQuiver K Kex)
    (k : Kex) (i : K) (j : Kex) :
    (Q.algQuiverMutation k).inWeight i j = (Q.algQuiverWeightPair k i j).2 := by
  with_unfolding_all rfl

/-- The signed matrix of `Q.algQuiverMutation k` equals
`TauCeti.matrixMutation Q.row Q.toMatrix k`. -/
@[simp, grind =]
theorem algQuiverMutation_eq_matrixMutation [DecidableEq K] [DecidableEq Kex]
    (Q : ValuedQuiver K Kex) (k : Kex) :
    (Q.algQuiverMutation k).toMatrix = TauCeti.matrixMutation Q.row Q.toMatrix k := by
  ext i j
  rw [toMatrix_apply, algQuiverMutation_outWeight, algQuiverMutation_inWeight,
    algQuiverWeightPair_signed]

/-- Combinatorial valued quiver mutation in direction `k` is an involution. -/
@[simp, grind =]
theorem algQuiverMutation_algQuiverMutation [DecidableEq K] [DecidableEq Kex]
    (Q : ValuedQuiver K Kex) (k : Kex) :
    (Q.algQuiverMutation k).algQuiverMutation k = Q := by
  refine ext_of_toMatrix rfl rfl ?_
  simp [TauCeti.matrixMutation_matrixMutation]

/-- Combinatorial valued quiver mutation commutes with `ofExchangeMatrix`. -/
@[simp, grind =]
theorem algQuiverMutation_ofExchangeMatrix [DecidableEq K] [DecidableEq Kex]
    {row : Kex ↪ K} (E : TauCeti.ExchangeMatrix row) (k : Kex) :
    (ofExchangeMatrix E).algQuiverMutation k = ofExchangeMatrix (E.mutation k) := by
  refine ext_of_toMatrix rfl (funext fun m ↦ ?_) ?_
  · simp
  · simp

end AlgorithmicMutation

end ValuedQuiver

/-! ### 3. Rank-2 Non-Simply-Laced (`B_2`) Witness -/

section RankTwoWitness

/-- Standard rank-2 (`B_2`) valued quiver with exchange matrix `[[0, 1], [-2, 0]]` and
symmetrizer weights `(2, 1)`. -/
def b2ValuedQuiver : ValuedQuiver (Fin 2) (Fin 2) :=
  ValuedQuiver.ofMatrix (Function.Embedding.refl (Fin 2))
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0)
    (fun i ↦ if i = 0 then 2 else 1)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

/-- Definitional unfolding of `b2ValuedQuiver`. -/
theorem b2ValuedQuiver_def :
    b2ValuedQuiver =
      ValuedQuiver.ofMatrix (Function.Embedding.refl (Fin 2))
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0)
        (fun i ↦ if i = 0 then 2 else 1)
        (fun i ↦ by fin_cases i <;> decide)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) := by
  with_unfolding_all rfl

/-- Mutable embedding of `b2ValuedQuiver`. -/
@[simp] theorem b2ValuedQuiver_row :
    b2ValuedQuiver.row = Function.Embedding.refl (Fin 2) := by
  with_unfolding_all rfl

/-- Symmetrizer weights of `b2ValuedQuiver`. -/
@[simp] theorem b2ValuedQuiver_d (i : Fin 2) :
    b2ValuedQuiver.d i = if i = 0 then 2 else 1 := by
  with_unfolding_all rfl

/-- Signed exchange matrix of `b2ValuedQuiver`. -/
@[simp] theorem b2ValuedQuiver_toMatrix :
    b2ValuedQuiver.toMatrix =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0 := by
  rw [b2ValuedQuiver_def, ValuedQuiver.toMatrix_ofMatrix]

/-- Mutating `b2ValuedQuiver` at vertex `0` negates the exchange matrix to `[[0, -1], [2, 0]]`. -/
theorem b2ValuedQuiver_mutate_zero_toMatrix :
    (b2ValuedQuiver.algQuiverMutation 0).toMatrix =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 2 else 0 := by
  ext i j
  rw [ValuedQuiver.algQuiverMutation_eq_matrixMutation, b2ValuedQuiver,
    ValuedQuiver.toMatrix_ofMatrix]
  simp only [TauCeti.matrixMutation_apply, ValuedQuiver.ofMatrix_row, Function.Embedding.refl_apply,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> decide

end RankTwoWitness

end QuantumCluster
