/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import CslibFrontier.Crypto.Primitives.CorrelationRobust
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Crypto.Protocols.MPC.IKNP
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import Cslib.Probability.PMF

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# KOS '15 Actively Secure Oblivious Transfer Extension

This module formalizes the Keller–Orsini–Scholl (KOS '15) maliciously secure oblivious transfer
(OT) extension protocol over an arbitrary finite field `F` (specializing directly to $|F| = 2^s$),
extending the passive IKNP OT extension framework (`CslibFrontier.Crypto.Protocols.MPC.IKNP`) with
an information-theoretic MAC consistency check backed by vector oblivious linear evaluation
correlations (`CslibFrontier.Crypto.Protocols.VOLE.Basic`).

## Protocol overview

Given parameters `m : ℕ` (extended OTs), `κ : ℕ` (base OTs), and a finite field `F`:

1. **Base OT phase (`batchOTSpec κ (Fin (m + 1) → F)`)**:
   - The sender holds a secret key `Δ : Fin κ → Bool`.
   - The honest receiver holds choice vector `x : Fin m → F`, uniform padding `x_pad : F`
     (combined into `Fin.snoc x x_pad : Fin (m + 1) → F`), and a uniform matrix
     `T : Fin κ → Fin (m + 1) → F`, submitting `(T i, T i + Fin.snoc x x_pad)` in column `i`.
   - A malicious receiver submits arbitrary column pairs `(T i, U i)` with column differences
     `d i = U i - T i`. The sender receives `Q i = if Δ i then U i else T i`.
   - Each column `i` forms a valid `VOLECorrelation F (m + 1)` under the binary key
     `kos15DeltaVec Δ i ∈ {0, 1}` (`kos15ColumnVOLE_valid`).
2. **Consistency check phase**:
   - On random challenge `χ : Fin m → F`, the honest receiver sends
     `x_check = x_pad + ∑ j, χ j * x j` and `t_check i = T i (Fin.last m) + ∑ j, χ j * T i j`.
   - The sender computes `q_check i = Q i (Fin.last m) + ∑ j, χ j * Q i j` and checks
     `kos15Check Δ Q χ x_check t_check`: `∀ i, q_check i = t_check i + if Δ i then x_check else 0`.
3. **Output phase**:
   - For binary choices `r : Fin m → Bool` (`x j = if r j then 1 else 0`) and correlation-robust
     hash family `H : Fin m → (Fin κ → F) → L`, the sender masks `X j b` with
     `H j (q_j - b • Δ_vec)` and the receiver unmasks `Y j (r j)` with `H j t_j`, directly
     generalizing `Cslib.Crypto.Protocols.MPC.iknpMasked`.

## Main results

- `kos15_correct`: an honest receiver always passes `kos15Check`, maintains the row correlation
  `Q i j = T i j + (if Δ i then x j else 0)`, and recovers `fun j => X j (r j)`.
- `kos15_selectiveFailure_bound`: for any `(T, U, χ, x_check, t_check)`, passing over uniform `Δ`
  has probability at most `2 ^ (-(kos15BadCols d χ x_check).card)`.
- `kos15_inconsistent_columns_prob_le`: if two columns `i₁, i₂` disagree on `Fin m`, the
  probability over uniform `χ` that some `x_check` avoids both columns being bad is at most `|F|⁻¹`.
- `kos15_maliciousReceiver_soundness_honestTCheck`, `kos15_maliciousReceiver_soundness_pow_two`:
  with honest `t_check` and `Δ i₁ = Δ i₂ = true`, inconsistent columns pass with probability at
  most `|F|⁻¹` (`2 ^ (-s)` when `|F| = 2 ^ s`).
- `kos15_maliciousReceiver_soundness_pairs`, `kos15_maliciousReceiver_soundness`,
  `kos15_maliciousReceiver_soundness_of_forall_disagree`: against an arbitrary adaptive malicious
  receiver choosing `(x_check, t_check)` after seeing `χ`, `w` disjoint disagreeing pairs (or a
  subset `S` disagreeing from a majority reference `x*`, or universal disagreement `≥ w` with
  `2 * w ≤ κ`) force passing probability at most `w / |F| + 2 ^ (-w)`.
- `kos15_maliciousSender_private`: exact base-OT-hybrid simulation of `(Q, x_check, t_check)`
  against any malicious sender key `Δ` and adaptive challenge strategy `advChi`.
- `kos15_output_correlationRobust_advantage`: exact equality between the semi-honest receiver
  distinguishing advantage over `ZMod 2` and `Cslib.Crypto.CorrelationRobust.advantage`.

## References

- M. Keller, E. Orsini, and P. Scholl, *Actively Secure OT Extension with Optimal Overhead*,
  Advances in Cryptology – CRYPTO 2015, LNCS vol. 9215, Springer (2015), pp. 724–741,
  doi:10.1007/978-3-662-47989-6_35, OpenAlex:W2275295769.
- Y. Ishai, J. Kilian, K. Nissim, and E. Petrank, *Extending Oblivious Transfers Efficiently*,
  Advances in Cryptology – CRYPTO 2003, LNCS vol. 2729, Springer (2003), pp. 145–161,
  doi:10.1007/978-3-540-45146-4_9, OpenAlex:W173953576.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Finset
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Protocol Primitives, Base-OT Phase, and VOLE / IKNP Connections -/

section ProtocolDefinitions

/-- Embed a Boolean sender key `Δ : Fin κ → Bool` into `Fin κ → F` via `false ↦ 0, true ↦ 1`. -/
def kos15DeltaVec {κ : ℕ} {F : Type*} [Zero F] [One F] (Δ : Fin κ → Bool) : Fin κ → F :=
  fun i => if Δ i then 1 else 0

/-- Embed binary receiver choices `r : Fin m → Bool` into `Fin m → F` via `false ↦ 0, true ↦ 1`. -/
def kos15ChoiceVec {m : ℕ} {F : Type*} [Zero F] [One F] (r : Fin m → Bool) : Fin m → F :=
  fun j => if r j then 1 else 0

/-- Extract the `j`-th main (non-padding) row of a column-indexed `(m + 1) × κ` matrix `M`. -/
def kos15MainRow {m κ : ℕ} {F : Type*} (M : Fin κ → Fin (m + 1) → F) (j : Fin m) : Fin κ → F :=
  fun i => M i j.castSucc

/-- Base-OT column pairs `(T i, U i)` submitted by a (possibly malicious) receiver. -/
def kos15BaseOTColumns {m κ : ℕ} {F : Type*}
    (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Bool → (Fin (m + 1) → F) :=
  fun i b => if b then U i else T i

/-- Honest receiver's base-OT column pairs `(T i, T i + Fin.snoc x x_pad)`. -/
def kos15HonestColumns {m κ : ℕ} {F : Type*} [Add F]
    (x : Fin m → F) (x_pad : F) (T : Fin κ → Fin (m + 1) → F) :
    Fin κ → Bool → (Fin (m + 1) → F) :=
  kos15BaseOTColumns T (fun i => T i + Fin.snoc x x_pad)

/-- Reversed-role base-OT query tuple for `batchOTSpec κ (Fin (m + 1) → F)`: slot `0` (extension
receiver) submits column pairs `(T, U)` and slot `1` (extension sender) submits key `Δ`. -/
def kos15BaseOTQuery {m κ : ℕ} {F : Type}
    (T U : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    (s : Fin 2) → (batchOTSpec κ (Fin (m + 1) → F)).Query () s :=
  Fin.cases (kos15BaseOTColumns T U) (fun _ => Δ)

/-- Matrix `Q` received by the sender from the base OTs: `Q i = if Δ i then U i else T i`. -/
def kos15SenderMatrix {m κ : ℕ} {F : Type*}
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Fin (m + 1) → F :=
  fun i => if Δ i then U i else T i

/-- Column differences `d i = U i - T i` of a receiver's base-OT inputs `(T, U)`. -/
def kos15ColDiff {m κ : ℕ} {F : Type*} [Sub F]
    (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Fin (m + 1) → F :=
  fun i => U i - T i

/-- The KOS '15 linear combination of a padded column `v : Fin (m + 1) → F` with challenge
`χ : Fin m → F`: `v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc`. -/
def kos15LinComb {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (v : Fin (m + 1) → F) : F :=
  v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc

/-- Honest receiver's consistency-check scalar `x_check = x_pad + ∑ j, χ j * x j`. -/
def kos15HonestXCheck {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (x : Fin m → F) (x_pad : F) : F :=
  x_pad + ∑ j : Fin m, χ j * x j

/-- Honest receiver's consistency-check tag vector `t_check i = kos15LinComb χ (T i)`. -/
def kos15HonestTCheck {m κ : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (T : Fin κ → Fin (m + 1) → F) : Fin κ → F :=
  fun i => kos15LinComb χ (T i)

/-- Sender's consistency-check tag vector `q_check i = kos15LinComb χ (Q i)`. -/
def kos15QCheck {m κ : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (Q : Fin κ → Fin (m + 1) → F) : Fin κ → F :=
  fun i => kos15LinComb χ (Q i)

/-- The KOS '15 sender consistency check: for every base-OT column `i : Fin κ`,
`q_check i = t_check i + if Δ i then x_check else 0`. -/
def kos15Check {m κ : ℕ} {F : Type*} [Semiring F]
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) : Prop :=
  ∀ i : Fin κ, kos15QCheck χ Q i = t_check i + if Δ i then x_check else 0

instance {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    Decidable (kos15Check Δ Q χ x_check t_check) :=
  inferInstanceAs
    (Decidable (∀ i : Fin κ, kos15QCheck χ Q i = t_check i + if Δ i then x_check else 0))

/-- Sender's output-phase masked OT pairs `X j b + H j (q_j - b • Δ_vec)`, directly generalizing
`Cslib.Crypto.Protocols.MPC.iknpMasked` from `BitString κ` to `Fin κ → F`. -/
def kos15Masked {m κ : ℕ} {F L : Type*} [Zero F] [One F] [Sub F] [Add L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F) : Fin m → Bool → L :=
  fun j b =>
    X j b + H j (if b then kos15MainRow Q j - kos15DeltaVec Δ else kos15MainRow Q j)

/-- Receiver's output-phase unmasking `Y j (r j) - H j t_j`. -/
def kos15ReceiverOutput {m κ : ℕ} {F L : Type*} [Sub L]
    (H : Fin m → (Fin κ → F) → L) (r : Fin m → Bool)
    (T : Fin κ → Fin (m + 1) → F) (Y : Fin m → Bool → L) : Fin m → L :=
  fun j => Y j (r j) - H j (kos15MainRow T j)

/-- Each base-OT column `i : Fin κ` in KOS '15 defines a length-`(m + 1)` VOLE / IT-MAC
correlation authenticating `d i = U i - T i` under the binary MAC key `kos15DeltaVec Δ i`. -/
def kos15ColumnVOLE {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    VOLECorrelation F (m + 1) where
  u := kos15ColDiff T U i
  v := T i
  delta := kos15DeltaVec Δ i
  w := kos15SenderMatrix Δ T U i

/-- The ideal `batchOTAnswer` for `kos15BaseOTQuery T U Δ` delivers `kos15SenderMatrix Δ T U` to
the extension sender (base-OT slot `1`). -/
theorem batchOTAnswer_kos15BaseOTQuery {m κ : ℕ} {F : Type}
    (T U : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    batchOTAnswer (kos15BaseOTQuery T U Δ) 1 = kos15SenderMatrix Δ T U := by
  funext i
  change kos15BaseOTColumns T U i (Δ i) = kos15SenderMatrix Δ T U i
  rfl

/-- Every column of the KOS '15 base-OT correlation satisfies `VOLECorrelation.Valid`. -/
theorem kos15ColumnVOLE_valid {m κ : ℕ} {F : Type*} [CommRing F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).Valid := by
  intro j
  cases hΔ : Δ i <;> simp [kos15ColumnVOLE, kos15ColDiff, kos15DeltaVec, kos15SenderMatrix, hΔ]

/-- `kos15LinComb χ v` equals the standard inner product `∑ k, Fin.snoc χ 1 k * v k`. -/
theorem kos15LinComb_eq_sum_snoc {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (v : Fin (m + 1) → F) :
    kos15LinComb χ v = ∑ k : Fin (m + 1), (Fin.snoc χ (1 : F) : Fin (m + 1) → F) k * v k := by
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, one_mul, add_comm]
  simp only [kos15LinComb, Fin.snoc_castSucc]

/-- `kos15HonestXCheck χ x x_pad` is `kos15LinComb χ (Fin.snoc x x_pad)`. -/
theorem kos15HonestXCheck_eq_linComb {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (x : Fin m → F) (x_pad : F) :
    kos15HonestXCheck χ x x_pad = kos15LinComb χ (Fin.snoc x x_pad) := by
  simp [kos15HonestXCheck, kos15LinComb, Fin.snoc_last, Fin.snoc_castSucc]

/-- Additivity of `kos15LinComb χ`. -/
theorem kos15LinComb_add {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (u v : Fin (m + 1) → F) :
    kos15LinComb χ (u + v) = kos15LinComb χ u + kos15LinComb χ v := by
  simp only [kos15LinComb, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

/-- Subtraction linearity of `kos15LinComb χ`. -/
theorem kos15LinComb_sub {m : ℕ} {F : Type*} [Ring F]
    (χ : Fin m → F) (u v : Fin (m + 1) → F) :
    kos15LinComb χ (u - v) = kos15LinComb χ u - kos15LinComb χ v := by
  simp only [kos15LinComb, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  abel

/-- **VOLE linear-combination characterization of the KOS '15 consistency check**: in every column
`i`, the sender's check tag `kos15QCheck χ Q i` equals the IT-MAC linear combination
`kos15HonestTCheck χ T i + if Δ i then kos15LinComb χ (kos15ColDiff T U i) else 0`. -/
theorem kos15QCheck_eq_voleLinearComb {m κ : ℕ} {F : Type*} [CommRing F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (i : Fin κ) :
    kos15QCheck χ (kos15SenderMatrix Δ T U) i =
      kos15HonestTCheck χ T i +
        if Δ i then kos15LinComb χ (kos15ColDiff T U i) else 0 := by
  let coeff : Fin (m + 1) → F := Fin.snoc χ (1 : F)
  have hlin := (kos15ColumnVOLE_valid Δ T U i).linearComb coeff
  change ∑ k : Fin (m + 1), coeff k * kos15SenderMatrix Δ T U i k =
    (∑ k : Fin (m + 1), coeff k * kos15ColDiff T U i k) * kos15DeltaVec Δ i +
      ∑ k : Fin (m + 1), coeff k * T i k at hlin
  simp only [coeff, ← kos15LinComb_eq_sum_snoc] at hlin
  change kos15QCheck χ (kos15SenderMatrix Δ T U) i =
    kos15LinComb χ (kos15ColDiff T U i) * kos15DeltaVec Δ i + kos15HonestTCheck χ T i at hlin
  rw [hlin, add_comm]
  cases hΔ : Δ i <;> simp [kos15DeltaVec, hΔ]

/-- Canonical equivalence `Bool ≃ ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a ≠ 0)
  left_inv b := by cases b <;> decide
  right_inv a := by
    fin_cases a
    · rfl
    · rfl

/-- Over `ZMod 2`, dropping the padding row from `kos15HonestColumns` recovers
`Cslib.Crypto.Protocols.MPC.iknpColumns` under `boolEquivZMod2`. -/
theorem kos15HonestColumns_zmod2_eq_iknpColumns {m κ : ℕ}
    (r : Fin m → Bool) (x_pad : ZMod 2) (T : Fin m → BitString κ)
    (T_pad : Fin κ → ZMod 2) (i : Fin κ) (b : Bool) (j : Fin m) :
    kos15HonestColumns (kos15ChoiceVec (F := ZMod 2) r) x_pad
        (fun i' => Fin.snoc (fun j' => boolEquivZMod2 (T j' i')) (T_pad i')) i b j.castSucc =
      boolEquivZMod2 (iknpColumns r T i b j) := by
  cases b
  · simp only [kos15HonestColumns, kos15BaseOTColumns, Bool.false_eq_true, ↓reduceIte,
      Fin.snoc_castSucc, iknpColumns, Bool.false_and]
    cases T j i <;> decide
  · simp only [kos15HonestColumns, kos15BaseOTColumns, ↓reduceIte, Pi.add_apply,
      Fin.snoc_castSucc, kos15ChoiceVec, iknpColumns, Bool.true_and]
    cases r j <;> cases T j i <;> decide

/-- Over `ZMod 2`, `kos15Masked` agrees with `Cslib.Crypto.Protocols.MPC.iknpMasked` when the
main rows of `Q` match `iknpRows` under `boolEquivZMod2`. -/
theorem kos15Masked_zmod2_eq_iknpMasked {m κ : ℕ} {L : Type} [Add L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L)
    (Δ : BitString κ) (Q_main : Fin κ → BitString m) (Q_pad : Fin κ → ZMod 2) :
    kos15Masked H X Δ (fun i => Fin.snoc (fun j => boolEquivZMod2 (Q_main i j)) (Q_pad i)) =
      iknpMasked (fun j v => H j (fun i => boolEquivZMod2 (v i))) X Δ Q_main := by
  funext j b
  simp only [kos15Masked, iknpMasked]
  congr 1
  congr 1
  funext i
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, kos15MainRow, Fin.snoc_castSucc, iknpRows]
  · simp only [↓reduceIte, Pi.sub_apply, kos15MainRow, Fin.snoc_castSucc, kos15DeltaVec,
      Pi.add_apply, iknpRows]
    cases Q_main i j <;> cases Δ i <;> decide

end ProtocolDefinitions

/-! ### Correctness of KOS '15 -/

section Correctness

/-- An honest receiver always passes `kos15Check`. -/
theorem kos15Check_honest {m κ : ℕ} {F : Type*} [CommRing F]
    (Δ : Fin κ → Bool) (x : Fin m → F) (x_pad : F)
    (T : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) :
    kos15Check Δ (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)) χ
      (kos15HonestXCheck χ x x_pad) (kos15HonestTCheck χ T) := by
  intro i
  rw [kos15QCheck_eq_voleLinearComb, kos15HonestXCheck_eq_linComb]
  simp [kos15ColDiff]

/-- In an honest base-OT execution, every main entry `(i, j)` of `Q` satisfies the IKNP/KOS
correlation `Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0`. -/
theorem kos15SenderMatrix_honest_main {m κ : ℕ} {F : Type*} [AddZeroClass F]
    (Δ : Fin κ → Bool) (x : Fin m → F) (x_pad : F)
    (T : Fin κ → Fin (m + 1) → F) (i : Fin κ) (j : Fin m) :
    kos15SenderMatrix Δ T (fun i' => T i' + Fin.snoc x x_pad) i j.castSucc =
      T i j.castSucc + if Δ i then x j else 0 := by
  cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ, Fin.snoc_castSucc]

/-- **Key mask-input identity** (generalizing `Cslib.Crypto.Protocols.MPC.iknp_mask_input` to any
ring `F`): on the chosen branch `b = r j`, the sender's mask input equals the receiver's row
`kos15MainRow T j`; on the unchosen branch `b ≠ r j`, it is shifted by `± kos15DeltaVec Δ`. -/
theorem kos15_mask_input {m κ : ℕ} {F : Type*} [Ring F]
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F)
    (Δ : Fin κ → Bool) (j : Fin m) (b : Bool) :
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad)
    (if b then kos15MainRow Q j - kos15DeltaVec Δ else kos15MainRow Q j) =
      if b = r j then kos15MainRow T j
      else if r j then kos15MainRow T j + kos15DeltaVec Δ
      else kos15MainRow T j - kos15DeltaVec Δ := by
  intro Q
  funext i
  cases b <;> cases hr : r j <;> cases hΔ : Δ i <;>
    simp [Q, kos15MainRow, kos15SenderMatrix, kos15ChoiceVec, kos15DeltaVec,
      Fin.snoc_castSucc, hr, hΔ]

/-- For binary choices `r : Fin m → Bool`, an honest execution of KOS '15 delivers `X j (r j)` to
the receiver for every `j : Fin m`. -/
theorem kos15ReceiverOutput_honest {m κ : ℕ} {F L : Type*} [Ring F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad)
    kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) := by
  intro Q
  funext j
  have hmask := kos15_mask_input r x_pad T Δ j (r j)
  simp only [↓reduceIte] at hmask
  simp only [kos15ReceiverOutput, kos15Masked, Q]
  rw [hmask, add_sub_cancel_right]

/-- **Correctness of KOS '15** (Keller–Orsini–Scholl CRYPTO 2015, Figure 7):
for any honest receiver with binary choices `r : Fin m → Bool` (`x = kos15ChoiceVec r`), padding
`x_pad : F`, matrix `T`, sender key `Δ`, and challenge `χ`:
1. The receiver always passes `kos15Check`.
2. Every main entry satisfies `Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0`.
3. The output phase recovers `fun j => X j (r j)`. -/
theorem kos15_correct {m κ : ℕ} {F L : Type*} [CommRing F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F)
    (Δ : Fin κ → Bool) (χ : Fin m → F) :
    let x : Fin m → F := kos15ChoiceVec r
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
    kos15Check Δ Q χ (kos15HonestXCheck χ x x_pad) (kos15HonestTCheck χ T) ∧
      (∀ (i : Fin κ) (j : Fin m), Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0) ∧
      kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) :=
  ⟨kos15Check_honest Δ (kos15ChoiceVec r) x_pad T χ,
    fun i j => kos15SenderMatrix_honest_main Δ (kos15ChoiceVec r) x_pad T i j,
    kos15ReceiverOutput_honest H X r x_pad T Δ⟩

/-- Connection of KOS '15 correctness to `Cslib.Crypto.Protocols.MPC.batchOTAnswer`. -/
theorem kos15_correct_batchOTAnswer {m κ : ℕ} {F L : Type} [Ring F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    let U := fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad
    let Q := batchOTAnswer (kos15BaseOTQuery T U Δ) 1
    kos15ReceiverOutput H r T (kos15Masked H X Δ Q) =
      batchOTAnswer (Fin.cases X (fun _ => r)) 1 := by
  dsimp only
  rw [batchOTAnswer_kos15BaseOTQuery, kos15ReceiverOutput_honest]
  rfl

end Correctness

/-! ### Malicious Receiver Soundness and Selective-Failure Bounds -/

section MaliciousReceiverSoundness

/-- Columns `i : Fin κ` whose linear combination `kos15LinComb χ (d i)` disagrees with `x_check`. -/
def kos15BadCols {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (d : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) : Finset (Fin κ) :=
  Finset.univ.filter fun i => kos15LinComb χ (d i) ≠ x_check

/-- In a bad column `i ∈ kos15BadCols (kos15ColDiff T U) χ x_check`, two sender keys `Δ₁, Δ₂`
that both pass `kos15Check` must agree on bit `i`. -/
private lemma kos15Check_eq_on_badCol {m κ : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    {T U : Fin κ → Fin (m + 1) → F} {χ : Fin m → F} {x_check : F} {t_check : Fin κ → F}
    {Δ₁ Δ₂ : Fin κ → Bool}
    (h₁ : kos15Check Δ₁ (kos15SenderMatrix Δ₁ T U) χ x_check t_check)
    (h₂ : kos15Check Δ₂ (kos15SenderMatrix Δ₂ T U) χ x_check t_check)
    {i : Fin κ} (hi : i ∈ kos15BadCols (kos15ColDiff T U) χ x_check) :
    Δ₁ i = Δ₂ i := by
  have hne : kos15LinComb χ (kos15ColDiff T U i) ≠ x_check := by simpa [kos15BadCols] using hi
  have eq₁ := h₁ i; have eq₂ := h₂ i
  rw [kos15QCheck_eq_voleLinearComb] at eq₁ eq₂
  cases hb₁ : Δ₁ i <;> cases hb₂ : Δ₂ i
  · rfl
  · simp only [hb₁, Bool.false_eq_true, ↓reduceIte, add_zero] at eq₁
    simp only [hb₂, ↓reduceIte] at eq₂
    exact absurd (add_left_cancel (eq₁ ▸ eq₂)) hne
  · simp only [hb₁, ↓reduceIte] at eq₁
    simp only [hb₂, Bool.false_eq_true, ↓reduceIte, add_zero] at eq₂
    exact absurd (add_left_cancel (eq₂ ▸ eq₁)) hne
  · rfl

/-- Cardinality version of the KOS '15 selective-failure bound: at most `2 ^ (κ - badCols.card)`
sender keys `Δ : Fin κ → Bool` pass `kos15Check`. -/
theorem kos15_selectiveFailure_card_le {m κ : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    (Finset.univ.filter fun Δ : Fin κ → Bool =>
      kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check).card ≤
      2 ^ (κ - (kos15BadCols (kos15ColDiff T U) χ x_check).card) := by
  set B := kos15BadCols (kos15ColDiff T U) χ x_check
  set Pass := Finset.univ.filter fun Δ : Fin κ → Bool =>
    kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check
  let restrict : (Fin κ → Bool) → ({i : Fin κ // i ∉ B} → Bool) := fun Δ i => Δ i.1
  have hinj : Set.InjOn restrict (Pass : Set (Fin κ → Bool)) := by
    intro Δ₁ h₁ Δ₂ h₂ hres
    simp only [Finset.mem_coe, Pass, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    funext i
    by_cases hi : i ∈ B
    · exact kos15Check_eq_on_badCol h₁ h₂ hi
    · exact congrFun hres ⟨i, hi⟩
  have hle : Pass.card ≤ (Finset.univ : Finset ({i : Fin κ // i ∉ B} → Bool)).card :=
    Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _) hinj
  calc Pass.card
      ≤ Fintype.card ({i : Fin κ // i ∉ B} → Bool) := by simpa using hle
    _ = 2 ^ Fintype.card {i : Fin κ // i ∉ B} := by rw [Fintype.card_fun, Fintype.card_bool]
    _ = 2 ^ (κ - B.card) := by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Helper ratio `(2 : ℝ) ^ (κ - k) / (2 : ℝ) ^ κ = (2 : ℝ) ^ (-(k : ℤ))` for `k ≤ κ`. -/
private lemma two_pow_sub_div_eq_zpow_neg {κ k : ℕ} (hk : k ≤ κ) :
    (2 : ℝ) ^ (κ - k) / (2 : ℝ) ^ κ = (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
  have hpow_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  rw [zpow_neg, zpow_natCast, div_eq_iff h2k_pos.ne', ← pow_sub_mul_pow (2 : ℝ) hk]
  field_simp [hpow_ne]

/-- **Selective-failure bound on `Δ`** (KOS '15): for ANY `(T, U, χ, x_check, t_check)`, the
probability over uniform `Δ : Fin κ → Bool` that `kos15Check` passes is at most
`2 ^ (-(kos15BadCols (kos15ColDiff T U) χ x_check).card)`. -/
theorem kos15_selectiveFailure_bound {m κ : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    ((PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ : Fin κ → Bool | kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check}).toReal ≤
      (2 : ℝ) ^ (-((kos15BadCols (kos15ColDiff T U) χ x_check).card : ℤ)) := by
  set B := kos15BadCols (kos15ColDiff T U) χ x_check
  have hB_le : B.card ≤ κ := by simpa [Fintype.card_fin] using Finset.card_le_univ B
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcardR :
      ((Finset.univ.filter fun Δ : Fin κ → Bool =>
        kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check).card : ℝ) ≤
      (2 : ℝ) ^ (κ - B.card) := by
    exact_mod_cast kos15_selectiveFailure_card_le T U χ x_check t_check
  have hden : (Fintype.card (Fin κ → Bool) : ℝ) = (2 : ℝ) ^ κ := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
  rw [hden, ← two_pow_sub_div_eq_zpow_neg hB_le]
  exact div_le_div_of_nonneg_right hcardR (by positivity)

/-- Characterization: some `x_check` keeps both `i₁` and `i₂` outside `kos15BadCols d χ x_check`
if and only if `kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)`. -/
theorem exists_notMem_kos15BadCols_iff {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (d : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (i₁ i₂ : Fin κ) :
    (∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check) ↔
      kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂) := by
  simp only [kos15BadCols, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  exact ⟨fun ⟨_, h₁, h₂⟩ => h₁.trans h₂.symm, fun h => ⟨kos15LinComb χ (d i₁), rfl, h.symm⟩⟩

/-- Exact cardinality of challenges `χ : Fin m → F` on which two inconsistent columns collide:
if `d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc` over a finite field `F`, then
`|F| * #{χ | kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)} = |Fin m → F|`. -/
theorem kos15_inconsistent_columns_card_eq {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : Fin κ → Fin (m + 1) → F} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hne : d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) :
    Fintype.card F *
      (Finset.univ.filter fun χ : Fin m → F =>
        kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)).card =
      Fintype.card (Fin m → F) := by
  let a : Fin m → F := fun j => d i₁ j.castSucc - d i₂ j.castSucc
  have ha₀ : a j₀ ≠ 0 := sub_ne_zero.mpr hne
  let f : (Fin m → F) → F := fun χ => kos15LinComb χ (d i₁) - kos15LinComb χ (d i₂)
  have hshift : ∀ c : F, ∃ e : Equiv.Perm (Fin m → F), ∀ χ, f (e χ) = f χ + c := by
    intro c
    let δ : F := c / a j₀
    refine ⟨{
      toFun := fun χ => Function.update χ j₀ (χ j₀ + δ)
      invFun := fun χ => Function.update χ j₀ (χ j₀ - δ)
      left_inv := fun χ => by
        funext j; by_cases hj : j = j₀ <;> simp [hj]
      right_inv := fun χ => by
        funext j; by_cases hj : j = j₀ <;> simp [hj]
    }, fun χ => ?_⟩
    have hf_eq : ∀ χ' : Fin m → F,
        f χ' = (d i₁ (Fin.last m) - d i₂ (Fin.last m)) + ∑ j : Fin m, χ' j * a j := by
      intro χ'
      simp only [f, kos15LinComb, a, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hf_eq, hf_eq]
    dsimp only [Equiv.coe_fn_mk]
    have hsum :
        (∑ j : Fin m, Function.update χ j₀ (χ j₀ + δ) j * a j) =
          (∑ j : Fin m, χ j * a j) + δ * a j₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have herase :
          ∑ x ∈ Finset.univ.erase j₀, Function.update χ j₀ (χ j₀ + δ) x * a x =
            ∑ x ∈ Finset.univ.erase j₀, χ x * a x :=
        Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
      rw [herase, Function.update_self, add_mul]
      ring
    rw [hsum, div_mul_cancel₀ c ha₀]
    ring
  have hcard := Cslib.Probability.card_mul_card_filter_eq_of_shift (f := f) hshift 0
  have hfilt :
      (Finset.univ.filter fun χ : Fin m → F => kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)) =
      (Finset.univ.filter fun χ : Fin m → F => f χ = 0) := by
    ext χ; simp [f, sub_eq_zero]
  simpa only [hfilt] using hcard

/-- Exact probability `|F|⁻¹` that two inconsistent columns collide on uniform `χ : Fin m → F`. -/
theorem kos15_inconsistent_columns_prob_eq {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : Fin κ → Fin (m + 1) → F} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hne : d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          ∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check}).toReal =
      (Fintype.card F : ℝ)⁻¹ := by
  have hset :
      {χ : Fin m → F |
        ∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check} =
      {χ : Fin m → F | kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)} := by
    ext χ; exact exists_notMem_kos15BadCols_iff d χ i₁ i₂
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hcardR :
      (Fintype.card F : ℝ) *
        ((Finset.univ.filter fun χ : Fin m → F =>
          kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)).card : ℝ) =
      (Fintype.card (Fin m → F) : ℝ) := by
    exact_mod_cast kos15_inconsistent_columns_card_eq hne
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin m → F) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → F)
  rw [div_eq_iff htot_pos.ne', ← hcardR]
  field_simp [hF_pos.ne']

/-- **Inconsistent-column collision bound** (KOS '15): if columns `i₁, i₂` disagree on some row
`j₀ : Fin m`, then over uniform `χ : Fin m → F`, the probability that some `x_check` avoids
marking either `i₁` or `i₂` as bad is at most `(Fintype.card F : ℝ)⁻¹`. -/
theorem kos15_inconsistent_columns_prob_le {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : Fin κ → Fin (m + 1) → F} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hne : d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          ∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check}).toReal ≤
      (Fintype.card F : ℝ)⁻¹ :=
  (kos15_inconsistent_columns_prob_eq hne).le

/-- **Malicious receiver soundness with honest `t_check`** (KOS '15, part (a)): whenever
`Δ i₁ = Δ i₂ = true` and `d i₁` differs from `d i₂` on `Fin m`, any adaptive choice `advX χ` with
honest `t_check` passes `kos15Check` with probability at most `(Fintype.card F : ℝ)⁻¹` over
uniform `χ : Fin m → F`. -/
theorem kos15_maliciousReceiver_soundness_honestTCheck {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    {T U : Fin κ → Fin (m + 1) → F} {Δ : Fin κ → Bool} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc)
    (advX : (Fin m → F) → F) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (kos15HonestTCheck χ T)}).toReal ≤
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hsub :
      {χ : Fin m → F |
        kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (kos15HonestTCheck χ T)} ⊆
      {χ : Fin m → F |
        ∃ x_check : F,
          i₁ ∉ kos15BadCols (kos15ColDiff T U) χ x_check ∧
          i₂ ∉ kos15BadCols (kos15ColDiff T U) χ x_check} := by
    intro χ hchk
    refine ⟨advX χ, ?_, ?_⟩
    · have h1 := hchk i₁; rw [kos15QCheck_eq_voleLinearComb, hΔ₁] at h1
      simp only [↓reduceIte] at h1; simp [kos15BadCols, add_left_cancel h1]
    · have h2 := hchk i₂; rw [kos15QCheck_eq_voleLinearComb, hΔ₂] at h2
      simp only [↓reduceIte] at h2; simp [kos15BadCols, add_left_cancel h2]
  exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ hsub)).trans (kos15_inconsistent_columns_prob_le hne)

/-- Specialization of `kos15_maliciousReceiver_soundness_honestTCheck` to a field of size `2 ^ s`:
the passing probability is at most `2 ^ (-s)`. -/
theorem kos15_maliciousReceiver_soundness_pow_two {m κ s : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ s) {T U : Fin κ → Fin (m + 1) → F} {Δ : Fin κ → Bool}
    {i₁ i₂ : Fin κ} {j₀ : Fin m} (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc)
    (advX : (Fin m → F) → F) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (kos15HonestTCheck χ T)}).toReal ≤
      (2 : ℝ) ^ (-(s : ℤ)) := by
  have h := kos15_maliciousReceiver_soundness_honestTCheck hΔ₁ hΔ₂ hne advX
  rwa [hcard, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_neg] at h

/-- **Adaptive malicious receiver soundness from `w` disjoint disagreeing column pairs**:
if there are `w` pairwise-disjoint pairs `(a k, b k)` of base-OT columns such that `d (a k)` and
`d (b k)` disagree on `Fin m`, then for ANY adaptive malicious receiver `(advX, advT)` choosing
`(x_check, t_check)` AFTER observing `χ`, the passing probability over uniform `(Δ, χ)` is at most
`(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness_pairs {m κ w : ℕ} {F : Type*} [Field F] [Fintype F]
    {T U : Fin κ → Fin (m + 1) → F} {a b : Fin w → Fin κ}
    (ha : Function.Injective a) (hb : Function.Injective b) (hdisj : ∀ k l : Fin w, a k ≠ b l)
    (hne : ∀ k : Fin w, ∃ j : Fin m,
      kos15ColDiff T U (a k) j.castSucc ≠ kos15ColDiff T U (b k) j.castSucc)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  classical
  set d := kos15ColDiff T U
  set PassAll := Finset.univ.filter fun p : (Fin κ → Bool) × (Fin m → F) =>
    kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)
  set BadChi := Finset.univ.filter fun χ : Fin m → F =>
    ∃ k : Fin w, kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k))
  have hBadChi_mul : Fintype.card F * BadChi.card ≤ w * Fintype.card (Fin m → F) := by
    have hsub : BadChi ⊆ Finset.univ.biUnion fun k : Fin w =>
        Finset.univ.filter fun χ : Fin m → F =>
          kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k)) := by
      intro χ hχ
      rcases (Finset.mem_filter.mp hχ).2 with ⟨k, hk⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp [hk]⟩
    calc Fintype.card F * BadChi.card
        ≤ Fintype.card F * ∑ k : Fin w, (Finset.univ.filter fun χ : Fin m → F =>
            kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k))).card :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ k : Fin w, Fintype.card F * (Finset.univ.filter fun χ : Fin m → F =>
            kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k))).card := Finset.mul_sum ..
      _ = ∑ _k : Fin w, Fintype.card (Fin m → F) := Finset.sum_congr rfl fun k _ => by
            rcases hne k with ⟨j₀, hj₀⟩; exact kos15_inconsistent_columns_card_eq hj₀
      _ = w * Fintype.card (Fin m → F) := by simp [Finset.sum_const, Fintype.card_fin]
  have hw_le_κ : w ≤ κ := by
    simpa [Finset.card_image_of_injective _ ha, Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.image a)
  have hfiber_good : ∀ χ : Fin m → F, χ ∉ BadChi →
      (Finset.univ.filter fun Δ : Fin κ → Bool =>
        kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)).card ≤ 2 ^ (κ - w) := by
    intro χ hχ
    have hgood : ∀ k : Fin w, kos15LinComb χ (d (a k)) ≠ kos15LinComb χ (d (b k)) := fun k hk =>
      hχ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk⟩)
    let pick : Fin w → Fin κ := fun k => if kos15LinComb χ (d (a k)) ≠ advX χ then a k else b k
    have hpick_inj : Function.Injective pick := by
      intro k l hkl; dsimp only [pick] at hkl
      split_ifs at hkl with hk hl hl
      · exact ha hkl
      · exact absurd hkl (hdisj k l)
      · exact absurd hkl.symm (hdisj l k)
      · exact hb hkl
    have hw_le_bad : w ≤ (kos15BadCols d χ (advX χ)).card := by
      have hsub : Finset.univ.image pick ⊆ kos15BadCols d χ (advX χ) := by
        intro i hi; rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
        dsimp only [pick]; split_ifs with hk
        · simp [kos15BadCols, hk]
        · push Not at hk
          have hbk : kos15LinComb χ (d (b k)) ≠ advX χ :=
            fun hb_eq => hgood k (hk.trans hb_eq.symm)
          simp [kos15BadCols, hbk]
      calc w = (Finset.univ.image pick).card := by
            rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (kos15BadCols d χ (advX χ)).card := Finset.card_le_card hsub
    exact (kos15_selectiveFailure_card_le T U χ (advX χ) (advT χ)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left hw_le_bad κ))
  have hPassAll_eq : PassAll.card = ∑ χ : Fin m → F,
      (Finset.univ.filter fun Δ : Fin κ → Bool =>
        kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)).card := by
    have hfiber : PassAll = (Finset.univ : Finset (Fin m → F)).biUnion fun χ =>
        (Finset.univ.filter fun Δ : Fin κ → Bool =>
          kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)).map
          ⟨fun Δ => (Δ, χ), fun _ _ h => congrArg Prod.fst h⟩ := by
      ext ⟨Δ, χ⟩
      simp only [PassAll, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun h => ⟨χ, Δ, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by cases heq; exact h⟩
    rw [hfiber, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun χ _ => by simp
    · intro χ₁ _ χ₂ _ hneχ
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      simp only [Finset.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨Δ₁, _, rfl⟩; rcases hp₂ with ⟨Δ₂, _, h2⟩
      exact hneχ (congrArg Prod.snd h2).symm
  have hPassAll_le :
      PassAll.card ≤ BadChi.card * 2 ^ κ + Fintype.card (Fin m → F) * 2 ^ (κ - w) := by
    rw [hPassAll_eq]
    calc ∑ χ : Fin m → F, (Finset.univ.filter fun Δ : Fin κ → Bool =>
            kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)).card
        ≤ ∑ χ : Fin m → F, ((if χ ∈ BadChi then 2 ^ κ else 0) + 2 ^ (κ - w)) :=
          Finset.sum_le_sum fun χ _ => by
            by_cases hχ : χ ∈ BadChi
            · simp only [hχ, ↓reduceIte]
              have hle : (Finset.univ.filter fun Δ : Fin κ → Bool =>
                  kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)).card ≤ 2 ^ κ :=
                (Finset.card_le_univ _).trans_eq
                  (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
              exact le_trans hle (Nat.le_add_right _ _)
            · simp only [hχ, ↓reduceIte, zero_add]; exact hfiber_good χ hχ
      _ = BadChi.card * 2 ^ κ + Fintype.card (Fin m → F) * 2 ^ (κ - w) := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_ite_mem, Finset.sum_const, Finset.card_univ]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hden : (Fintype.card ((Fin κ → Bool) × (Fin m → F)) : ℝ) =
      (2 : ℝ) ^ κ * (Fintype.card (Fin m → F) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hchi_pos : (0 : ℝ) < (Fintype.card (Fin m → F) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → F)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
  have hBadChiR :
      (BadChi.card : ℝ) / (Fintype.card (Fin m → F) : ℝ) ≤ (w : ℝ) / (Fintype.card F : ℝ) := by
    rw [div_le_div_iff₀ hchi_pos hF_pos]
    have hmulR : (Fintype.card F : ℝ) * (BadChi.card : ℝ) ≤
        (w : ℝ) * (Fintype.card (Fin m → F) : ℝ) := by exact_mod_cast hBadChi_mul
    linarith
  have hPassAllR : (PassAll.card : ℝ) ≤
      (BadChi.card : ℝ) * (2 : ℝ) ^ κ + (Fintype.card (Fin m → F) : ℝ) * (2 : ℝ) ^ (κ - w) := by
    exact_mod_cast hPassAll_le
  rw [hden]
  calc (PassAll.card : ℝ) / ((2 : ℝ) ^ κ * (Fintype.card (Fin m → F) : ℝ))
      ≤ ((BadChi.card : ℝ) * (2 : ℝ) ^ κ +
          (Fintype.card (Fin m → F) : ℝ) * (2 : ℝ) ^ (κ - w)) /
          ((2 : ℝ) ^ κ * (Fintype.card (Fin m → F) : ℝ)) :=
        div_le_div_of_nonneg_right hPassAllR (by positivity)
    _ = (BadChi.card : ℝ) / (Fintype.card (Fin m → F) : ℝ) +
          (2 : ℝ) ^ (κ - w) / (2 : ℝ) ^ κ := by field_simp [h2k_pos.ne', hchi_pos.ne']
    _ ≤ (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
        rw [two_pow_sub_div_eq_zpow_neg hw_le_κ]; linarith

/-- **Malicious receiver soundness for columns disagreeing from a reference vector `x*`**
(KOS '15, part (b)): if `S : Finset (Fin κ)` is a set of columns whose main rows disagree with a
reference vector `x* : Fin m → F` and at least `S.card` columns agree with `x*` (for example,
when `x*` is a majority vector with `2 * S.card ≤ κ`), then against ANY adaptive malicious
receiver `(advX, advT)`, the passing probability over uniform `(Δ, χ)` is at most
`(S.card : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(S.card : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {T U : Fin κ → Fin (m + 1) → F} (x_ref : Fin m → F) (S : Finset (Fin κ))
    (hS_ne : ∀ i ∈ S, ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ x_ref j)
    (hS_maj : S.card ≤ (Finset.univ.filter fun i : Fin κ =>
      ∀ j : Fin m, kos15ColDiff T U i j.castSucc = x_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (S.card : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(S.card : ℤ)) := by
  set G := Finset.univ.filter fun i : Fin κ =>
    ∀ j : Fin m, kos15ColDiff T U i j.castSucc = x_ref j
  have hSG_disj : Disjoint S G := Finset.disjoint_left.mpr fun i hiS hiG => by
    rcases hS_ne i hiS with ⟨j, hj⟩
    exact hj ((Finset.mem_filter.mp hiG).2 j)
  obtain ⟨eS⟩ : Nonempty (Fin S.card ≃ S) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨eG⟩ : Nonempty (Fin G.card ≃ G) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let a : Fin S.card → Fin κ := fun k => (eS k).1
  let b : Fin S.card → Fin κ := fun k => (eG (Fin.castLE hS_maj k)).1
  have ha : Function.Injective a := Subtype.val_injective.comp eS.injective
  have hb : Function.Injective b :=
    Subtype.val_injective.comp (eG.injective.comp (Fin.castLE_injective hS_maj))
  have hdisj : ∀ k l : Fin S.card, a k ≠ b l := fun k l h => by
    have haS : a k ∈ S := (eS k).2
    have hbG : b l ∈ G := (eG (Fin.castLE hS_maj l)).2
    exact Finset.disjoint_left.mp hSG_disj haS (h ▸ hbG)
  have hne : ∀ k : Fin S.card, ∃ j : Fin m,
      kos15ColDiff T U (a k) j.castSucc ≠ kos15ColDiff T U (b k) j.castSucc := by
    intro k
    rcases hS_ne (a k) (eS k).2 with ⟨j, hj⟩
    have hbj : kos15ColDiff T U (b k) j.castSucc = x_ref j :=
      (Finset.mem_filter.mp (eG (Fin.castLE hS_maj k)).2).2 j
    exact ⟨j, by rwa [hbj]⟩
  exact kos15_maliciousReceiver_soundness_pairs ha hb hdisj hne advX advT

/-- Combinatorial matching lemma: in any finite set `A` of size at least `2 * w` colored by
`color : α → β`, if every color appears at most `A.card - w` times, then `A` contains `w`
pairwise-disjoint heterochromatic pairs. -/
private lemma exists_disjoint_ne_pairs {α β : Type*} [DecidableEq β] :
    ∀ (w : ℕ) (A : Finset α) (color : α → β),
      2 * w ≤ A.card →
      (∀ c : β, (A.filter fun x => color x = c).card ≤ A.card - w) →
      ∃ (a b : Fin w → α),
        (∀ k, a k ∈ A) ∧ (∀ k, b k ∈ A) ∧
        Function.Injective a ∧ Function.Injective b ∧
        (∀ k l, a k ≠ b l) ∧ (∀ k, color (a k) ≠ color (b k))
  | 0, _, _, _, _ =>
      ⟨Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
        fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | w + 1, A, color, h2w, hcap => by
      classical
      have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
      let colors := A.image color
      obtain ⟨c₁, hc₁_mem, hc₁_max⟩ :=
        Finset.exists_max_image colors (fun c => (A.filter fun x => color x = c).card)
          (hA_ne.image color)
      have hx₁_pos : 0 < (A.filter fun x => color x = c₁).card := by
        rcases Finset.mem_image.mp hc₁_mem with ⟨x, hxA, rfl⟩
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, rfl⟩⟩
      obtain ⟨x₁, hx₁_filt⟩ := Finset.card_pos.mp hx₁_pos
      have hx₁A : x₁ ∈ A := (Finset.mem_filter.mp hx₁_filt).1
      have hx₁c : color x₁ = c₁ := (Finset.mem_filter.mp hx₁_filt).2
      have hother_ne : (colors.erase c₁).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall : ∀ x ∈ A, color x = c₁ := fun x hx => by
          by_contra hne
          have hmem : color x ∈ colors.erase c₁ :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem color hx⟩
          rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
        have hfull : (A.filter fun x => color x = c₁).card = A.card := by
          rw [Finset.filter_true_of_mem hall]
        have := hcap c₁; omega
      obtain ⟨c₂, hc₂_mem, hc₂_max⟩ := Finset.exists_max_image (colors.erase c₁)
        (fun c => (A.filter fun x => color x = c).card) hother_ne
      have hc₂_ne : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂_mem).1
      have hc₂_in : c₂ ∈ colors := (Finset.mem_erase.mp hc₂_mem).2
      have hx₂_pos : 0 < (A.filter fun x => color x = c₂).card := by
        rcases Finset.mem_image.mp hc₂_in with ⟨x, hxA, rfl⟩
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, rfl⟩⟩
      obtain ⟨x₂, hx₂_filt⟩ := Finset.card_pos.mp hx₂_pos
      have hx₂A : x₂ ∈ A := (Finset.mem_filter.mp hx₂_filt).1
      have hx₂c : color x₂ = c₂ := (Finset.mem_filter.mp hx₂_filt).2
      have hx₁₂ : x₁ ≠ x₂ := fun h => hc₂_ne (hx₂c ▸ h ▸ hx₁c)
      let A' := (A.erase x₁).erase x₂
      have hA'_card : A'.card = A.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂A⟩),
          Finset.card_erase_of_mem hx₁A]
        omega
      have hcap' : ∀ c : β, (A'.filter fun x => color x = c).card ≤ A'.card - w := by
        intro c
        by_cases h1 : c = c₁
        · rw [h1]
          have hfilt : A'.filter (fun x => color x = c₁) =
              (A.filter fun x => color x = c₁).erase x₁ := by
            ext x; simp only [A', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hne1, hxA⟩, hxc⟩ => ⟨hne1, hxA, hxc⟩,
              fun ⟨hne1, hxA, hxc⟩ => ⟨⟨fun h => hc₂_ne (hx₂c.symm.trans (h ▸ hxc)), hne1, hxA⟩,
                hxc⟩⟩
          rw [hfilt, Finset.card_erase_of_mem hx₁_filt]
          have := hcap c₁; omega
        · by_cases h2 : c = c₂
          · rw [h2]
            have hfilt : A'.filter (fun x => color x = c₂) =
                (A.filter fun x => color x = c₂).erase x₂ := by
              ext x; simp only [A', Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨hne2, _, hxA⟩, hxc⟩ => ⟨hne2, hxA, hxc⟩,
                fun ⟨hne2, hxA, hxc⟩ => ⟨⟨hne2, fun h => hc₂_ne ((h ▸ hxc).symm.trans hx₁c), hxA⟩,
                  hxc⟩⟩
            rw [hfilt, Finset.card_erase_of_mem hx₂_filt]
            have := hcap c₂; omega
          · by_cases hc_in : c ∈ colors
            · set S₁ := A.filter fun x => color x = c₁
              set S₂ := A.filter fun x => color x = c₂
              set S₃ := A.filter fun x => color x = c
              have hle2 : S₃.card ≤ S₂.card := hc₂_max c (Finset.mem_erase.mpr ⟨h1, hc_in⟩)
              have hle1 : S₂.card ≤ S₁.card := hc₁_max c₂ hc₂_in
              have h12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
                hc₂_ne ((Finset.mem_filter.mp hx2).2.symm.trans (Finset.mem_filter.mp hx1).2)
              have h13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun x hx1 hx3 =>
                h1 ((Finset.mem_filter.mp hx3).2.symm.trans (Finset.mem_filter.mp hx1).2)
              have h23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun x hx2 hx3 =>
                h2 ((Finset.mem_filter.mp hx3).2.symm.trans (Finset.mem_filter.mp hx2).2)
              have hsum_le : S₁.card + S₂.card + S₃.card ≤ A.card := by
                have hsub : S₁ ∪ S₂ ∪ S₃ ⊆ A := fun x hx => by
                  simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter] at hx
                  rcases hx with (⟨hxA, _⟩ | ⟨hxA, _⟩) | ⟨hxA, _⟩ <;> exact hxA
                have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ :=
                  Finset.disjoint_union_left.mpr ⟨h13, h23⟩
                calc S₁.card + S₂.card + S₃.card
                    = (S₁ ∪ S₂).card + S₃.card := by rw [Finset.card_union_of_disjoint h12]
                  _ = (S₁ ∪ S₂ ∪ S₃).card := (Finset.card_union_of_disjoint hdisj123).symm
                  _ ≤ A.card := Finset.card_le_card hsub
              have hsub_A' : (A'.filter fun x => color x = c).card ≤ S₃.card :=
                Finset.card_le_card fun x hx => by
                  simp only [A', Finset.mem_filter, Finset.mem_erase, S₃] at hx ⊢
                  exact ⟨hx.1.2.2, hx.2⟩
              omega
            · have hzero : (A'.filter fun x => color x = c).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro x hx hxc
                have hxA : x ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
                exact hc_in (hxc ▸ Finset.mem_image_of_mem color hxA)
              omega
      obtain ⟨a', b', ha'A, hb'A, ha'inj, hb'inj, hdisj', hne'⟩ :=
        exists_disjoint_ne_pairs w A' color (by omega) hcap'
      have hA'_sub : ∀ x ∈ A', x ∈ A ∧ x ≠ x₁ ∧ x ≠ x₂ := fun x hx => by
        simp only [A', Finset.mem_erase] at hx; exact ⟨hx.2.2, hx.2.1, hx.1⟩
      refine ⟨Fin.cons x₁ a', Fin.cons x₂ b',
        fun k => Fin.cases hx₁A (fun j => (hA'_sub _ (ha'A j)).1) k,
        fun k => Fin.cases hx₂A (fun j => (hA'_sub _ (hb'A j)).1) k, ?_, ?_, ?_, ?_⟩
      · intro k l hkl
        induction k using Fin.cases <;> induction l using Fin.cases
        · rfl
        · exact absurd (by simpa using hkl.symm) (hA'_sub _ (ha'A _)).2.1
        · exact absurd (by simpa using hkl) (hA'_sub _ (ha'A _)).2.1
        · exact congrArg Fin.succ (ha'inj (by simpa using hkl))
      · intro k l hkl
        induction k using Fin.cases <;> induction l using Fin.cases
        · rfl
        · exact absurd (by simpa using hkl.symm) (hA'_sub _ (hb'A _)).2.2
        · exact absurd (by simpa using hkl) (hA'_sub _ (hb'A _)).2.2
        · exact congrArg Fin.succ (hb'inj (by simpa using hkl))
      · intro k l
        induction k using Fin.cases <;> induction l using Fin.cases
        · simpa using hx₁₂
        · simpa using (hA'_sub _ (hb'A _)).2.1.symm
        · simpa using (hA'_sub _ (ha'A _)).2.2
        · simpa using hdisj' _ _
      · intro k
        induction k using Fin.cases
        · simpa [hx₁c, hx₂c] using hc₂_ne.symm
        · simpa using hne' _

/-- **General adaptive malicious receiver soundness without majority assumption**:
if EVERY candidate vector `x* : Fin m → F` disagrees with at least `w` base-OT columns (with
`2 * w ≤ κ`), then against ANY adaptive malicious receiver `(advX, advT)`, the passing probability
over uniform `(Δ, χ)` is at most `(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness_of_forall_disagree {m κ w : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {T U : Fin κ → Fin (m + 1) → F}
    (h2w : 2 * w ≤ κ)
    (hdisagree : ∀ x_ref : Fin m → F,
      w ≤ (Finset.univ.filter fun i : Fin κ =>
        ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ x_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  let color : Fin κ → (Fin m → F) := fun i j => kos15ColDiff T U i j.castSucc
  have h2w' : 2 * w ≤ (Finset.univ : Finset (Fin κ)).card := by
    simpa [Fintype.card_fin] using h2w
  have hcap : ∀ c : Fin m → F,
      ((Finset.univ : Finset (Fin κ)).filter fun i => color i = c).card ≤
        (Finset.univ : Finset (Fin κ)).card - w := by
    intro c
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin κ))) (p := fun i => color i = c)
    have hneq :
        ((Finset.univ : Finset (Fin κ)).filter fun i => ¬ color i = c) =
        (Finset.univ.filter fun i : Fin κ =>
          ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ c j) := by
      ext i; simp [color, Function.ne_iff]
    have hw_le := hdisagree c
    rw [← hneq] at hw_le
    omega
  obtain ⟨a, b, _, _, ha, hb, hdisj, hne_col⟩ :=
    exists_disjoint_ne_pairs w (Finset.univ : Finset (Fin κ)) color h2w' hcap
  exact kos15_maliciousReceiver_soundness_pairs ha hb hdisj
    (fun k => Function.ne_iff.mp (hne_col k)) advX advT

end MaliciousReceiverSoundness

/-! ### Malicious Sender Privacy (Exact Base-OT-Hybrid Simulation) -/

section MaliciousSenderPrivacy

/-- Real distribution of the receiver's messages `(Q, x_check, t_check)` seen by a malicious sender
holding base-OT key `Δ` and adaptive challenge strategy `advChi`, in the base-OT hybrid model. -/
noncomputable def kos15RealSenderView {m κ : ℕ} {F : Type*} [CommRing F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF ((Fin κ → Fin (m + 1) → F) × F × (Fin κ → F)) := do
  let x_pad ← PMF.uniformOfFintype F
  let T ← PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)
  let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
  let χ := advChi Q
  return (Q, kos15HonestXCheck χ x x_pad, kos15HonestTCheck χ T)

/-- Explicit simulator for a malicious sender in the base-OT hybrid model: samples uniform `Q`,
computes `χ := advChi Q`, samples uniform `x_check : F`, and solves the KOS '15 check equation for
`t_check i = kos15QCheck χ Q i - if Δ i then x_check else 0`. -/
noncomputable def kos15MaliciousSenderSim {m κ : ℕ} {F : Type*} [CommRing F] [Fintype F]
    (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF ((Fin κ → Fin (m + 1) → F) × F × (Fin κ → F)) := do
  let Q ← PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)
  let χ := advChi Q
  let x_check ← PMF.uniformOfFintype F
  let t_check : Fin κ → F := fun i => kos15QCheck χ Q i - if Δ i then x_check else 0
  return (Q, x_check, t_check)

/-- For fixed `x`, `x_pad`, and `Δ`, the map `T ↦ Q` from the receiver's base-OT mask matrix to the
sender's received matrix is a bijection. -/
private def kos15SenderMatrixEquiv {m κ : ℕ} {F : Type*} [AddGroup F]
    (x : Fin m → F) (x_pad : F) (Δ : Fin κ → Bool) :
    (Fin κ → Fin (m + 1) → F) ≃ (Fin κ → Fin (m + 1) → F) where
  toFun T := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
  invFun Q i := if Δ i then Q i - Fin.snoc x x_pad else Q i
  left_inv T := by funext i; cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ]
  right_inv Q := by funext i; cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ]

/-- **Exact privacy against a malicious sender** (KOS '15, base-OT hybrid model):
for EVERY receiver input `x : Fin m → F`, EVERY malicious sender key `Δ : Fin κ → Bool`, and
EVERY adaptive challenge strategy `advChi`, the simulated view `kos15MaliciousSenderSim Δ advChi`
has the exact same `PMF` as the real receiver messages `kos15RealSenderView x Δ advChi`. -/
theorem kos15_maliciousSender_private {m κ : ℕ} {F : Type*} [CommRing F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15RealSenderView x Δ advChi = kos15MaliciousSenderSim Δ advChi := by
  let mkView (Q : Fin κ → Fin (m + 1) → F) (x_check : F) :
      PMF ((Fin κ → Fin (m + 1) → F) × F × (Fin κ → F)) :=
    PMF.pure (Q, x_check, fun i => kos15QCheck (advChi Q) Q i - if Δ i then x_check else 0)
  have hreal : kos15RealSenderView x Δ advChi =
      (PMF.uniformOfFintype F).bind fun x_pad =>
        (PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)).bind fun Q =>
          mkView Q (kos15HonestXCheck (advChi Q) x x_pad) := by
    simp only [kos15RealSenderView, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure]
    congr 1; funext x_pad
    have hrew : (fun T => PMF.pure
        (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad),
         kos15HonestXCheck (advChi (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)))
           x x_pad,
         kos15HonestTCheck
           (advChi (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad))) T)) =
        fun T => mkView (kos15SenderMatrixEquiv x x_pad Δ T)
          (kos15HonestXCheck (advChi (kos15SenderMatrixEquiv x x_pad Δ T)) x x_pad) := by
      funext T
      let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
      have ht : kos15HonestTCheck (advChi Q) T =
          fun i => kos15QCheck (advChi Q) Q i -
            if Δ i then kos15HonestXCheck (advChi Q) x x_pad else 0 := by
        funext i
        exact eq_sub_iff_add_eq.mpr (kos15Check_honest Δ x x_pad T (advChi Q) i).symm
      change PMF.pure (Q, kos15HonestXCheck (advChi Q) x x_pad, kos15HonestTCheck (advChi Q) T) =
        mkView Q (kos15HonestXCheck (advChi Q) x x_pad)
      rw [ht]
    rw [hrew]
    exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv (kos15SenderMatrixEquiv x x_pad Δ)
      (fun Q => mkView Q (kos15HonestXCheck (advChi Q) x x_pad))
  rw [hreal, PMF.bind_comm]
  simp only [kos15MaliciousSenderSim, Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure]
  congr 1; funext Q
  exact Cslib.Probability.PMF.uniformOfFintype_bind_add_right
    (∑ j : Fin m, advChi Q j * x j) (mkView Q)

/-- Immediate consequence of `kos15_maliciousSender_private`: the receiver's messages reveal zero
information about `x` to any malicious sender. -/
theorem kos15RealSenderView_indep {m κ : ℕ} {F : Type*} [CommRing F] [Fintype F]
    (x₁ x₂ : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15RealSenderView x₁ Δ advChi = kos15RealSenderView x₂ Δ advChi := by
  rw [kos15_maliciousSender_private, kos15_maliciousSender_private]

end MaliciousSenderPrivacy

/-! ### Output-Phase Correlation-Robustness Reduction (`Cslib.Crypto.CorrelationRobust`) -/

section CorrelationRobustBridge

/-- Real output-phase experiment for a semi-honest receiver over `ZMod 2`: samples uniform sender
key `Δ`, matrix `T`, and padding `x_pad`, forms the KOS '15 masked pairs, and runs `D`. -/
noncomputable def kos15OutputRealGame {m κ : ℕ} {L : Type} [AddCommGroup L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L) (r : Fin m → Bool)
    (D : (Fin m → Fin κ → ZMod 2) × (Fin m → Bool → L) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let Δ ← ProbComp.uniform (Fin κ → Bool)
    let T ← ProbComp.uniform (Fin κ → Fin (m + 1) → ZMod 2)
    let x_pad ← ProbComp.uniform (ZMod 2)
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad)
    D (kos15MainRow T, kos15Masked H X Δ Q)

/-- Ideal output-phase experiment: the receiver's chosen entries `X j (r j) + H j (t j)` are real
while the unchosen entries are replaced by independent uniform values `u j : L`. -/
noncomputable def kos15OutputIdealGame {m κ : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L) (r : Fin m → Bool)
    (D : (Fin m → Fin κ → ZMod 2) × (Fin m → Bool → L) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let t ← ProbComp.uniform (Fin m → Fin κ → ZMod 2)
    let u ← ProbComp.uniform (Fin m → L)
    D (t, fun j b => if b = r j then X j (r j) + H j (t j) else u j)

/-- Explicit reduction from a KOS '15 output-phase distinguisher `D` to a
`Cslib.Crypto.CorrelationRobust.Adversary` against `H : Fin m → (Fin κ → ZMod 2) → L`. -/
def kos15CorrelationRobustReduction {m κ : ℕ} {L : Type} [Add L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L) (r : Fin m → Bool)
    (D : (Fin m → Fin κ → ZMod 2) × (Fin m → Bool → L) → ProbComp Bool) :
    CorrelationRobust.Adversary m (Fin κ → ZMod 2) L :=
  fun p => D (p.1, fun j b => X j b + if b = r j then H j (p.1 j) else p.2 j)

/-- Bijection splitting `T : Fin κ → Fin (m + 1) → F` into main rows and padding row. -/
private def kos15MatrixSplitEquiv (m κ : ℕ) (F : Type*) :
    (Fin κ → Fin (m + 1) → F) ≃ (Fin m → Fin κ → F) × (Fin κ → F) where
  toFun T := (kos15MainRow T, fun i => T i (Fin.last m))
  invFun p i := Fin.snoc (fun j => p.1 j i) (p.2 i)
  left_inv T := by
    funext i k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, kos15MainRow]
  right_inv p := by
    ext j i
    · simp [kos15MainRow, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]

/-- Bijection `kos15DeltaVec : (Fin κ → Bool) ≃ (Fin κ → ZMod 2)`. -/
private def kos15DeltaVecZMod2Equiv (κ : ℕ) : (Fin κ → Bool) ≃ (Fin κ → ZMod 2) where
  toFun := kos15DeltaVec
  invFun s i := boolEquivZMod2.symm (s i)
  left_inv Δ := by funext i; exact boolEquivZMod2.left_inv (Δ i)
  right_inv s := by funext i; exact boolEquivZMod2.right_inv (s i)

/-- **Exact correlation-robustness advantage identity** for the KOS '15 output phase over `ZMod 2`:
every distinguisher's advantage between `kos15OutputRealGame` and `kos15OutputIdealGame` equals
`Cslib.Crypto.CorrelationRobust.advantage H (kos15CorrelationRobustReduction H X r D)`. -/
theorem kos15_output_correlationRobust_advantage {m κ : ℕ} {L : Type}
    [AddCommGroup L] [Fintype L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L) (r : Fin m → Bool)
    (D : (Fin m → Fin κ → ZMod 2) × (Fin m → Bool → L) → ProbComp Bool) :
    Game.advantage (kos15OutputRealGame H X r D) (kos15OutputIdealGame H X r D) =
      CorrelationRobust.advantage H (kos15CorrelationRobustReduction H X r D) := by
  have hreal : kos15OutputRealGame H X r D =
      CorrelationRobust.realGame H (kos15CorrelationRobustReduction H X r D) := by
    have hmask : ∀ (Δ : Fin κ → Bool) (T : Fin κ → Fin (m + 1) → ZMod 2) (x_pad : ZMod 2),
        kos15Masked H X Δ
            (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad)) =
          fun j b => X j b + if b = r j then H j (kos15MainRow T j)
            else H j (kos15MainRow T j + kos15DeltaVec Δ) := by
      intro Δ T x_pad; funext j b
      have hm := kos15_mask_input r x_pad T Δ j b
      simp only [kos15Masked]; rw [hm]
      by_cases hbr : b = r j
      · simp [hbr]
      · simp only [hbr, ↓reduceIte]
        cases hr : r j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          congr 2; funext i
          change kos15MainRow T j i - kos15DeltaVec Δ i = kos15MainRow T j i + kos15DeltaVec Δ i
          have h2 : kos15DeltaVec Δ i + kos15DeltaVec Δ i = (0 : ZMod 2) := by
            cases hΔ : Δ i <;> simp only [kos15DeltaVec, hΔ] <;> decide
          exact sub_eq_iff_eq_add.mpr (by rw [add_assoc, h2, add_zero])
        · simp
    simp only [kos15OutputRealGame, CorrelationRobust.realGame, kos15CorrelationRobustReduction,
      pmf_norm, ProbComp.eval_uniform]
    simp_rw [hmask]
    simp only [PMF.bind_const]
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (kos15DeltaVecZMod2Equiv κ),
      PMF.bind_map]
    congr 1; funext Δ
    change (PMF.uniformOfFintype (Fin κ → Fin (m + 1) → ZMod 2)).bind (fun T =>
        ProbComp.eval (D (kos15MainRow T, fun j b =>
          X j b + if b = r j then H j (kos15MainRow T j)
            else H j (kos15MainRow T j + kos15DeltaVec Δ)))) =
      (PMF.uniformOfFintype (Fin m → Fin κ → ZMod 2)).bind (fun t =>
        ProbComp.eval (D (t, fun j b =>
          X j b + if b = r j then H j (t j) else H j (t j + kos15DeltaVec Δ))))
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv
      (kos15MatrixSplitEquiv m κ (ZMod 2)).symm]
    rw [PMF.bind_map]
    have hinv : ∀ p : (Fin m → Fin κ → ZMod 2) × (Fin κ → ZMod 2),
        kos15MainRow ((kos15MatrixSplitEquiv m κ (ZMod 2)).symm p) = p.1 := fun p => by
      funext j i; simp [kos15MainRow, kos15MatrixSplitEquiv, Fin.snoc_castSucc]
    simp only [Function.comp_def, hinv]
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    congr 1; funext t
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_const]
  have hideal : kos15OutputIdealGame H X r D =
      CorrelationRobust.idealGame (kos15CorrelationRobustReduction H X r D) := by
    simp only [kos15OutputIdealGame, CorrelationRobust.idealGame, kos15CorrelationRobustReduction,
      pmf_norm, ProbComp.eval_uniform]
    congr 1; funext t
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_add_left (fun j => X j (!r j))]
    congr 1; funext w; congr 1; congr 1; congr 1; funext j b
    cases b <;> cases hr : r j <;> simp [hr]
  rw [hreal, hideal]

end CorrelationRobustBridge

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer

end

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

open PaperLib.InformationTheory.Cryptography.ObliviousTransfer
open Cslib
open Cslib.Crypto
open Cslib.Probability

-- Concrete non-vacuity witness over `F = ZMod 5` (`m = 2`, `κ = 2`), certifying `kos15_correct`,
-- `kos15_selectiveFailure_bound`, `kos15_inconsistent_columns_prob_le`,
-- `kos15_maliciousReceiver_soundness_honestTCheck`, `kos15_maliciousReceiver_soundness`, and
-- `kos15_maliciousSender_private`.
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let T : Fin 2 → Fin 3 → ZMod 5 := ![ ![1, 2, 3], ![4, 0, 1] ]
    let r : Fin 2 → Bool := ![true, false]
    let x : Fin 2 → ZMod 5 := kos15ChoiceVec r
    let x_pad : ZMod 5 := 2
    let Δ : Fin 2 → Bool := ![true, false]
    let χ : Fin 2 → ZMod 5 := ![3, 4]
    let X : Fin 2 → Bool → ZMod 5 :=
      fun j b => if j = 0 then (if b then 2 else 1) else (if b then 4 else 3)
    let H : Fin 2 → (Fin 2 → ZMod 5) → ZMod 5 := fun _ v => v 0 + v 1
    let Q_honest := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
    let U_mal : Fin 2 → Fin 3 → ZMod 5 := ![T 0 + ![1, 0, 0], T 1 + ![2, 0, 0]]
    let d_mal := kos15ColDiff T U_mal
    let advChi : (Fin 2 → Fin 3 → ZMod 5) → (Fin 2 → ZMod 5) := fun Q => ![Q 0 0, Q 1 1]
    (kos15Check Δ Q_honest χ (kos15HonestXCheck χ x x_pad) (kos15HonestTCheck χ T) ∧
      kos15ReceiverOutput H r T (kos15Masked H X Δ Q_honest) = ![2, 3]) ∧
    ((PMF.uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
        {Δ' | kos15Check Δ' (kos15SenderMatrix Δ' T U_mal) ![1, 0] 0 ![0, 0]}).toReal ≤
      (2 : ℝ) ^ (-(2 : ℤ)) ∧
    ((PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
        {χ' | ∃ x_check, 0 ∉ kos15BadCols d_mal χ' x_check ∧
          1 ∉ kos15BadCols d_mal χ' x_check}).toReal ≤ (5 : ℝ)⁻¹ ∧
    (∀ advX : (Fin 2 → ZMod 5) → ZMod 5,
      ((PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
          {χ' | kos15Check ![true, true] (kos15SenderMatrix ![true, true] T U_mal)
            χ' (advX χ') (kos15HonestTCheck χ' T)}).toReal ≤ (5 : ℝ)⁻¹) ∧
    (∀ (advX : (Fin 2 → ZMod 5) → ZMod 5) (advT : (Fin 2 → ZMod 5) → Fin 2 → ZMod 5),
      ((PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → ZMod 5))).toOuterMeasure
          {p | kos15Check p.1 (kos15SenderMatrix p.1 T U_mal) p.2 (advX p.2) (advT p.2)}).toReal ≤
        (1 : ℝ) / 5 + (2 : ℝ) ^ (-(1 : ℤ))) ∧
    kos15RealSenderView x Δ advChi = kos15MaliciousSenderSim Δ advChi := by
  intro _ T r x x_pad Δ χ X H Q_honest U_mal d_mal advChi
  have hd0 : d_mal 0 = ![1, 0, 0] := by
    funext k; fin_cases k <;> simp [d_mal, kos15ColDiff, U_mal, T]
  have hd1 : d_mal 1 = ![2, 0, 0] := by
    funext k; fin_cases k <;> simp [d_mal, kos15ColDiff, U_mal, T]
  have hne01 : d_mal 0 (0 : Fin 2).castSucc ≠ d_mal 1 (0 : Fin 2).castSucc := by
    rw [hd0, hd1]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, kos15_maliciousSender_private x Δ advChi⟩
  · have hcorr := kos15_correct H X r x_pad T Δ χ
    refine ⟨hcorr.1, ?_⟩
    rw [hcorr.2.2]; funext j; fin_cases j <;> rfl
  · have hbad : (kos15BadCols d_mal ![1, 0] (0 : ZMod 5)).card = 2 := by
      have hall : kos15BadCols d_mal ![1, 0] (0 : ZMod 5) = Finset.univ := by
        ext i; fin_cases i
        · simp only [kos15BadCols, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            kos15LinComb, Fin.sum_univ_two]
          decide
        · simp only [kos15BadCols, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            kos15LinComb, Fin.sum_univ_two]
          decide
      rw [hall, Finset.card_univ, Fintype.card_fin]
    simpa [d_mal, hbad] using kos15_selectiveFailure_bound T U_mal ![1, 0] (0 : ZMod 5) ![0, 0]
  · simpa [ZMod.card] using kos15_inconsistent_columns_prob_le (d := d_mal) hne01
  · intro advX
    simpa [ZMod.card] using kos15_maliciousReceiver_soundness_honestTCheck (T := T) (U := U_mal)
      (Δ := ![true, true]) (i₁ := 0) (i₂ := 1) (j₀ := 0) rfl rfl hne01 advX
  · intro advX advT
    let x_ref : Fin 2 → ZMod 5 := ![1, 0]
    let S : Finset (Fin 2) := {1}
    have hS_ne : ∀ i ∈ S, ∃ j : Fin 2, d_mal i j.castSucc ≠ x_ref j := by
      intro i hi; simp only [S, Finset.mem_singleton] at hi; subst hi
      exact ⟨0, by rw [hd1]; decide⟩
    have hS_maj : S.card ≤ (Finset.univ.filter fun i : Fin 2 =>
        ∀ j : Fin 2, d_mal i j.castSucc = x_ref j).card := by
      have h0mem : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 =>
          ∀ j : Fin 2, d_mal i j.castSucc = x_ref j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j; fin_cases j <;> simp [hd0, x_ref]
      simpa [S] using Finset.card_pos.mpr ⟨0, h0mem⟩
    simpa [S, ZMod.card] using kos15_maliciousReceiver_soundness x_ref S hS_ne hS_maj advX advT

-- Concrete witness over `GaloisField 2 3` (`|F| = 2^3 = 8`) certifying the `2 ^ (-s)` soundness
-- specialization `kos15_maliciousReceiver_soundness_pow_two`, and over `ZMod 2` certifying
-- `kos15_output_correlationRobust_advantage`.
example :
    (let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
     let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
     let T : Fin 2 → Fin 3 → GaloisField 2 3 := 0
     let U : Fin 2 → Fin 3 → GaloisField 2 3 := ![ ![0, 0, 0], ![1, 0, 0] ]
     ∀ advX : (Fin 2 → GaloisField 2 3) → GaloisField 2 3,
       ((PMF.uniformOfFintype (Fin 2 → GaloisField 2 3)).toOuterMeasure
           {χ | kos15Check ![true, true] (kos15SenderMatrix ![true, true] T U)
             χ (advX χ) (kos15HonestTCheck χ T)}).toReal ≤
         (2 : ℝ) ^ (-(3 : ℤ))) ∧
    (∀ (H : Fin 2 → (Fin 2 → ZMod 2) → ZMod 2) (X : Fin 2 → Bool → ZMod 2)
        (r : Fin 2 → Bool)
        (D : (Fin 2 → Fin 2 → ZMod 2) × (Fin 2 → Bool → ZMod 2) → ProbComp Bool),
      Game.advantage (kos15OutputRealGame H X r D) (kos15OutputIdealGame H X r D) =
        CorrelationRobust.advantage H (kos15CorrelationRobustReduction H X r D)) := by
  refine ⟨?_, fun H X r D => kos15_output_correlationRobust_advantage H X r D⟩
  intro _ _ T U advX
  have hcard : Fintype.card (GaloisField 2 3) = 2 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 3 (by decide)
  have hne : kos15ColDiff T U 0 (0 : Fin 2).castSucc ≠
      kos15ColDiff T U 1 (0 : Fin 2).castSucc := by
    simp [kos15ColDiff, T, U]
  exact kos15_maliciousReceiver_soundness_pow_two hcard rfl rfl hne advX

end Witnesses
