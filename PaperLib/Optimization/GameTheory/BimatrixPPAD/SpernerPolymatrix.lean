module

public import PaperLib.Optimization.GameTheory.BimatrixPPAD.BipartitePolymatrix
public import PaperLib.Optimization.GameTheory.BimatrixPPAD.SpernerCircuitEval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Polymatrix and Cleared-Integer Bimatrix Embedding of the 2D Sperner Circuit

This module embeds `spernerCircuit I` for any `I : EndOfTheLineInstance` into a bipartite
two-action rational polymatrix game (`spernerPolymatrixGame`) with a $7 \times 7$ sampling grid
and then into a single cleared-integer two-player rational bimatrix game (`spernerBimatrixGame I`).
It establishes the exact integer payoff formulas, the $\varepsilon$-WSNE reduction via the
hide-and-seek game, and the exact advantage formulas `advL_eq` and `advR_*` for every player role.

## Main declarations

- `PaperLib.Optimization.GameTheory.BimatrixPPAD.spernerBlockSize`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.spernerPlayerCount`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.spernerPolymatrixGame`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.spernerBimatrixGame`:
  bipartite polymatrix game and cleared-integer two-player bimatrix game encoding the $7 \times 7$
  sampled signed-bank Sperner circuit.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.spernerPayoff1Int`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.spernerPayoff2Int`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.spernerBimatrixGame_payoff1_eq`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.spernerBimatrixGame_payoff2_eq`:
  exact integer payoff formulas for `spernerBimatrixGame I`.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.isEpsWSNE_spernerPolymatrixGame`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.advL_eq`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.advR_zero`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.advR_one`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.advR_gate`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.advR_out1`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.advR_out2`:
  $\varepsilon$-WSNE soundness and exact player-advantage formulas.
-/

public section

namespace PaperLib.Optimization.GameTheory.BimatrixPPAD

open _root_.Computability
open _root_.GameTheory

/-! ### Dimensions, Integer Scaling, and Polymatrix Entries -/

/-- Number of Left/Right player pairs in each of the `49 = 7 × 7` sampling blocks. -/
def spernerBlockSize (m S : ℕ) : ℕ := 4 * m + S + 2

/-- Total number of Left (and Right) players in `spernerPolymatrixGame`. -/
def spernerPlayerCount (m S : ℕ) : ℕ := 2 + 49 * spernerBlockSize m S

/-- Base power of two `2 ^ (m + 3)` used to clear all denominators in the polymatrix game. -/
def spernerScalePow (m : ℕ) : ℤ := (2 : ℤ) ^ (m + 3)

/-- Common integer scaling factor `98 * 2 ^ (m + 3) = 49 * 2 ^ (m + 4)`. -/
def spernerScaleInt (m : ℕ) : ℤ := 98 * spernerScalePow m

/-- Rational scaling factor passed to `BipartitePolymatrixGame.toRatBimatrixGame`. -/
def spernerScale (m : ℕ) : ℚ := (spernerScaleInt m : ℚ)

/-- Hide-and-seek pursuit-evasion weight `M = 48 * N^2 * 2^(2*m+8) = 192 * N^2 * (2^(m+3))^2`. -/
def spernerHideSeekInt (m S : ℕ) : ℤ :=
  let N : ℤ := spernerPlayerCount m S
  192 * N ^ 2 * spernerScalePow m ^ 2

/-- Rational hide-and-seek weight `M`. -/
def spernerHideSeekM (m S : ℕ) : ℚ := (spernerHideSeekInt m S : ℚ)

/-- Target WSNE accuracy `ε = 1 / 2 ^ (2 * m + 8) = 1 / (4 * (2 ^ (m + 3)) ^ 2)`. -/
def spernerEps (m : ℕ) : ℚ := 1 / (4 * (spernerScalePow m : ℚ) ^ 2)

/-- Sampling step `h = 1 / 2 ^ (m + 3)`. -/
def spernerStepH (m : ℕ) : ℚ := 1 / (spernerScalePow m : ℚ)

/-- Constant contribution `0` or `1` of a wire code `w` (`1` iff `w = 1`). -/
def wireConstInt (w : ℕ) : ℤ := if w = 1 then 1 else 0

/-- Maps a wire code `w` inside sample block `s` to the Left player index representing its Boolean
value, or `none` for constant wires `0, 1`. Input bits `x_j` (LSB-first `j < m`) map to
`bx(s, m - 1 - j)` because the bit-extraction ladder extracts bits MSB-first. -/
def wirePlayerIdx (m S s w : ℕ) : Option ℕ :=
  let base := 2 + s * spernerBlockSize m S
  if w < 2 then none
  else if w < 2 + m then some (base + m + (m - 1 - (w - 2)))
  else if w < 2 + 2 * m then some (base + 3 * m + (m - 1 - (w - 2 - m)))
  else some (base + 4 * m + (w - (2 + 2 * m)))

/-- Integer-scaled Left bias `spernerScale m * biasL i`. -/
def biasLInt (m S i : ℕ) : ℤ :=
  let P := spernerScalePow m
  if i < 2 then 49 * P
  else
    let off := (i - 2) % spernerBlockSize m S
    if off < m ∨ (2 * m ≤ off ∧ off < 3 * m) then 49 * P else -49 * P

/-- Integer-scaled Left interaction weight `spernerScale m * weightL i j` (purely diagonal). -/
def weightLInt (m S i j : ℕ) : ℤ :=
  let P := spernerScalePow m
  if i ≠ j then 0
  else if i < 2 then -98 * P
  else
    let off := (i - 2) % spernerBlockSize m S
    if off < m ∨ (2 * m ≤ off ∧ off < 3 * m) then -98 * P else 98 * P

/-- Integer-scaled Right bias `spernerScale m * biasR j`. -/
def biasRInt (m S : ℕ) (gateCode : ℕ → ℕ × ℕ × ℕ) (out1 out2 j : ℕ) : ℤ :=
  let P := spernerScalePow m
  let B := spernerBlockSize m S
  if j = 0 then 196 * P
  else if j = 1 then 98 * P
  else
    let s := (j - 2) / B
    let off := (j - 2) % B
    let a : ℤ := (s / 7 : ℕ)
    let b : ℤ := (s % 7 : ℕ)
    if off = 0 then -49 * (2 * a + 1)
    else if off < m then 0
    else if off < 2 * m then -49 * P
    else if off = 2 * m then -49 * (2 * b + 1)
    else if off < 3 * m then 0
    else if off < 4 * m then -49 * P
    else if off < 4 * m + S then
      let g := gateCode (off - 4 * m)
      if g.1 = 0 then (1 - 2 * wireConstInt g.2.1) * (49 * P)
      else if g.1 = 1 then (2 * wireConstInt g.2.1 + 2 * wireConstInt g.2.2 - 3) * (49 * P)
      else (2 * wireConstInt g.2.1 + 2 * wireConstInt g.2.2 - 1) * (49 * P)
    else if off = 4 * m + S then (2 * wireConstInt out1 - 1) * (49 * P)
    else (2 * wireConstInt out2 - 1) * (49 * P)

/-- Integer-scaled Right interaction weight `spernerScale m * weightR j i`. -/
def weightRInt (m S : ℕ) (gateCode : ℕ → ℕ × ℕ × ℕ) (out1 out2 j i : ℕ) : ℤ :=
  let P := spernerScalePow m
  let B := spernerBlockSize m S
  if j = 0 then
    if 2 ≤ i ∧ ((i - 2) % B = 4 * m + S ∨ (i - 2) % B = 4 * m + S + 1) then -6 * P else 0
  else if j = 1 then
    if 2 ≤ i ∧ (i - 2) % B = 4 * m + S + 1 then -6 * P else 0
  else
    let s := (j - 2) / B
    let off := (j - 2) % B
    let base := 2 + s * B
    if off = 0 then
      (if i = base then 98 * P else 0) + (if i = 0 then 686 - 98 * P else 0)
    else if off < m then
      (if i = base + off then 98 * P else 0) +
      (if i = base + off - 1 then -196 * P else 0) +
      (if i = base + m + off - 1 then 98 * P else 0)
    else if off < 2 * m then
      if i = base + (off - m) then 98 * P else 0
    else if off = 2 * m then
      (if i = base + 2 * m then 98 * P else 0) + (if i = 1 then 686 - 98 * P else 0)
    else if off < 3 * m then
      (if i = base + off then 98 * P else 0) +
      (if i = base + off - 1 then -196 * P else 0) +
      (if i = base + m + off - 1 then 98 * P else 0)
    else if off < 4 * m then
      if i = base + (off - m) then 98 * P else 0
    else if off < 4 * m + S then
      let g := gateCode (off - 4 * m)
      if g.1 = 0 then
        if wirePlayerIdx m S s g.2.1 = some i then -98 * P else 0
      else
        (if wirePlayerIdx m S s g.2.1 = some i then 98 * P else 0) +
        (if wirePlayerIdx m S s g.2.2 = some i then 98 * P else 0)
    else if off = 4 * m + S then
      if wirePlayerIdx m S s out1 = some i then 98 * P else 0
    else
      if wirePlayerIdx m S s out2 = some i then 98 * P else 0

/-- Bipartite two-action polymatrix game simulating `49 = 7 × 7` shifted copies of a circuit
described by `(m, S, gateCode, out1, out2)` with global coordinates `(p 0, p 1)`. -/
def spernerPolymatrixGame (m S : ℕ) (gateCode : ℕ → ℕ × ℕ × ℕ) (out1 out2 : ℕ) :
    BipartitePolymatrixGame (spernerPlayerCount m S) where
  biasL i := (biasLInt m S i.1 : ℚ) / spernerScale m
  weightL i j := (weightLInt m S i.1 j.1 : ℚ) / spernerScale m
  biasR j := (biasRInt m S gateCode out1 out2 j.1 : ℚ) / spernerScale m
  weightR j i := (weightRInt m S gateCode out1 out2 j.1 i.1 : ℚ) / spernerScale m

/-- The cleared-integer two-player rational bimatrix game reduced from `I`. -/
def spernerBimatrixGame (I : EndOfTheLineInstance) : RatBimatrixGame :=
  let m := I.dim + 5
  let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
  let out1 := spernerOut1 I.dim I.succCircuit.size I.predCircuit.size
  let out2 := spernerOut2 I.dim I.succCircuit.size I.predCircuit.size
  (spernerPolymatrixGame m S (spernerGateCode I) out1 out2).toRatBimatrixGame
    (by dsimp [spernerPlayerCount]; omega)
    (spernerHideSeekM m S)
    (spernerScale m)

/-- Closed-form integer entry `(r, c)` of `(spernerBimatrixGame I).payoff1`. -/
def spernerPayoff1Int (I : EndOfTheLineInstance) (r c : ℕ) : ℤ :=
  let m := I.dim + 5
  let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
  let N : ℤ := spernerPlayerCount m S
  let i := r / 2
  let j := c / 2
  (if i = j then spernerScaleInt m * spernerHideSeekInt m S else 0) +
    if r % 2 = 1 then
      biasLInt m S i + if c % 2 = 1 then N * weightLInt m S i j else 0
    else 0

/-- Closed-form integer entry `(r, c)` of `(spernerBimatrixGame I).payoff2`. -/
def spernerPayoff2Int (I : EndOfTheLineInstance) (r c : ℕ) : ℤ :=
  let m := I.dim + 5
  let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
  let out1 := spernerOut1 I.dim I.succCircuit.size I.predCircuit.size
  let out2 := spernerOut2 I.dim I.succCircuit.size I.predCircuit.size
  let N : ℤ := spernerPlayerCount m S
  let i := r / 2
  let j := c / 2
  (if i = j then -(spernerScaleInt m * spernerHideSeekInt m S) else 0) +
    if c % 2 = 1 then
      biasRInt m S (spernerGateCode I) out1 out2 j +
        if r % 2 = 1 then N * weightRInt m S (spernerGateCode I) out1 out2 j i else 0
    else 0

/-! ### Definitional Lemmas and Exact Integer Payoff Identities -/

/-- Definitional formula for `spernerBlockSize`. -/
theorem spernerBlockSize_def (m S : ℕ) : spernerBlockSize m S = 4 * m + S + 2 := by rfl
/-- Definitional formula for `spernerPlayerCount`. -/
theorem spernerPlayerCount_def (m S : ℕ) :
    spernerPlayerCount m S = 2 + 49 * spernerBlockSize m S := by rfl
/-- Definitional formula for `spernerScalePow`. -/
theorem spernerScalePow_def (m : ℕ) : spernerScalePow m = (2 : ℤ) ^ (m + 3) := by rfl
/-- Definitional formula for `spernerScaleInt`. -/
theorem spernerScaleInt_def (m : ℕ) : spernerScaleInt m = 98 * spernerScalePow m := by rfl
/-- Definitional formula for `spernerEps`. -/
theorem spernerEps_def (m : ℕ) :
    spernerEps m = 1 / (4 * (spernerScalePow m : ℚ) ^ 2) := by rfl
/-- Definitional formula for `spernerStepH`. -/
theorem spernerStepH_def (m : ℕ) :
    spernerStepH m = 1 / (spernerScalePow m : ℚ) := by rfl
/-- Definitional formula for `wireConstInt`. -/
theorem wireConstInt_def (w : ℕ) :
    wireConstInt w = if w = 1 then 1 else 0 := by rfl
/-- Definitional formula for `wirePlayerIdx`. -/
theorem wirePlayerIdx_def (m S s w : ℕ) :
    wirePlayerIdx m S s w =
      if w < 2 then none
      else if w < 2 + m then some (2 + s * spernerBlockSize m S + m + (m - 1 - (w - 2)))
      else if w < 2 + 2 * m then some (2 + s * spernerBlockSize m S + 3 * m + (m - 1 - (w - 2 - m)))
      else some (2 + s * spernerBlockSize m S + 4 * m + (w - (2 + 2 * m))) := by rfl
theorem spernerHideSeekInt_def (m S : ℕ) :
    spernerHideSeekInt m S =
      192 * (spernerPlayerCount m S : ℤ) ^ 2 * spernerScalePow m ^ 2 := by rfl
/-- Definitional formula for `biasLInt`. -/
theorem biasLInt_def (m S i : ℕ) :
    biasLInt m S i =
      let P := spernerScalePow m
      if i < 2 then 49 * P
      else
        let off := (i - 2) % spernerBlockSize m S
        if off < m ∨ (2 * m ≤ off ∧ off < 3 * m) then 49 * P else -49 * P := by rfl
/-- Definitional formula for `weightLInt`. -/
theorem weightLInt_def (m S i j : ℕ) :
    weightLInt m S i j =
      let P := spernerScalePow m
      if i ≠ j then 0
      else if i < 2 then -98 * P
      else
        let off := (i - 2) % spernerBlockSize m S
        if off < m ∨ (2 * m ≤ off ∧ off < 3 * m) then -98 * P else 98 * P := by rfl
/-- Definitional formula for `biasRInt`. -/
theorem biasRInt_def (m S : ℕ) (gateCode : ℕ → ℕ × ℕ × ℕ) (out1 out2 j : ℕ) :
    biasRInt m S gateCode out1 out2 j =
      let P := spernerScalePow m; let B := spernerBlockSize m S
      if j = 0 then 196 * P
      else if j = 1 then 98 * P
      else
        let s := (j - 2) / B; let off := (j - 2) % B
        let a : ℤ := (s / 7 : ℕ); let b : ℤ := (s % 7 : ℕ)
        if off = 0 then -49 * (2 * a + 1)
        else if off < m then 0
        else if off < 2 * m then -49 * P
        else if off = 2 * m then -49 * (2 * b + 1)
        else if off < 3 * m then 0
        else if off < 4 * m then -49 * P
        else if off < 4 * m + S then
          let g := gateCode (off - 4 * m)
          if g.1 = 0 then (1 - 2 * wireConstInt g.2.1) * (49 * P)
          else if g.1 = 1 then (2 * wireConstInt g.2.1 + 2 * wireConstInt g.2.2 - 3) * (49 * P)
          else (2 * wireConstInt g.2.1 + 2 * wireConstInt g.2.2 - 1) * (49 * P)
        else if off = 4 * m + S then (2 * wireConstInt out1 - 1) * (49 * P)
        else (2 * wireConstInt out2 - 1) * (49 * P) := by rfl
/-- Definitional formula for `weightRInt`. -/
theorem weightRInt_def (m S : ℕ) (gateCode : ℕ → ℕ × ℕ × ℕ) (out1 out2 j i : ℕ) :
    weightRInt m S gateCode out1 out2 j i =
      let P := spernerScalePow m; let B := spernerBlockSize m S
      if j = 0 then
        if 2 ≤ i ∧ ((i - 2) % B = 4 * m + S ∨ (i - 2) % B = 4 * m + S + 1) then -6 * P else 0
      else if j = 1 then
        if 2 ≤ i ∧ (i - 2) % B = 4 * m + S + 1 then -6 * P else 0
      else
        let s := (j - 2) / B; let off := (j - 2) % B; let base := 2 + s * B
        if off = 0 then
          (if i = base then 98 * P else 0) + (if i = 0 then 686 - 98 * P else 0)
        else if off < m then
          (if i = base + off then 98 * P else 0) + (if i = base + off - 1 then -196 * P else 0) +
          (if i = base + m + off - 1 then 98 * P else 0)
        else if off < 2 * m then if i = base + (off - m) then 98 * P else 0
        else if off = 2 * m then
          (if i = base + 2 * m then 98 * P else 0) + (if i = 1 then 686 - 98 * P else 0)
        else if off < 3 * m then
          (if i = base + off then 98 * P else 0) + (if i = base + off - 1 then -196 * P else 0) +
          (if i = base + m + off - 1 then 98 * P else 0)
        else if off < 4 * m then if i = base + (off - m) then 98 * P else 0
        else if off < 4 * m + S then
          let g := gateCode (off - 4 * m)
          if g.1 = 0 then if wirePlayerIdx m S s g.2.1 = some i then -98 * P else 0
          else (if wirePlayerIdx m S s g.2.1 = some i then 98 * P else 0) +
            (if wirePlayerIdx m S s g.2.2 = some i then 98 * P else 0)
        else if off = 4 * m + S then if wirePlayerIdx m S s out1 = some i then 98 * P else 0
        else if wirePlayerIdx m S s out2 = some i then 98 * P else 0 := by rfl
/-- Definitional formula for `spernerPayoff1Int`. -/
theorem spernerPayoff1Int_def (I : EndOfTheLineInstance) (r c : ℕ) :
    spernerPayoff1Int I r c =
      let m := I.dim + 5; let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
      let N : ℤ := spernerPlayerCount m S; let i := r / 2; let j := c / 2
      (if i = j then spernerScaleInt m * spernerHideSeekInt m S else 0) +
        if r % 2 = 1 then
          biasLInt m S i + if c % 2 = 1 then N * weightLInt m S i j else 0
        else 0 := by rfl
/-- Definitional formula for `spernerPayoff2Int`. -/
theorem spernerPayoff2Int_def (I : EndOfTheLineInstance) (r c : ℕ) :
    spernerPayoff2Int I r c =
      let m := I.dim + 5; let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
      let out1 := spernerOut1 I.dim I.succCircuit.size I.predCircuit.size
      let out2 := spernerOut2 I.dim I.succCircuit.size I.predCircuit.size
      let N : ℤ := spernerPlayerCount m S; let i := r / 2; let j := c / 2
      (if i = j then -(spernerScaleInt m * spernerHideSeekInt m S) else 0) +
        if c % 2 = 1 then
          biasRInt m S (spernerGateCode I) out1 out2 j +
            if r % 2 = 1 then N * weightRInt m S (spernerGateCode I) out1 out2 j i else 0
        else 0 := by rfl

@[simp] theorem spernerBimatrixGame_rowsMinusOne (I : EndOfTheLineInstance) :
    (spernerBimatrixGame I).rowsMinusOne =
      2 * spernerPlayerCount (I.dim + 5)
        (spernerSize I.dim I.succCircuit.size I.predCircuit.size) - 1 :=
  BipartitePolymatrixGame.toRatBimatrixGame_rowsMinusOne _ _ _ _

@[simp] theorem spernerBimatrixGame_colsMinusOne (I : EndOfTheLineInstance) :
    (spernerBimatrixGame I).colsMinusOne =
      2 * spernerPlayerCount (I.dim + 5)
        (spernerSize I.dim I.succCircuit.size I.predCircuit.size) - 1 :=
  BipartitePolymatrixGame.toRatBimatrixGame_colsMinusOne _ _ _ _

/-- Positivity of `spernerScalePow m`. -/
theorem spernerScalePow_pos (m : ℕ) : (0 : ℚ) < (spernerScalePow m : ℚ) := by
  dsimp only [spernerScalePow]; push_cast; positivity

private lemma spernerScale_pos (m : ℕ) : 0 < spernerScale m := by
  dsimp only [spernerScale, spernerScaleInt]; push_cast
  have := spernerScalePow_pos m; positivity

theorem spernerBimatrixGame_payoff1_eq (I : EndOfTheLineInstance)
    (r : Fin ((spernerBimatrixGame I).rowsMinusOne + 1))
    (c : Fin ((spernerBimatrixGame I).colsMinusOne + 1)) :
    (spernerBimatrixGame I).payoff1 r c = (spernerPayoff1Int I r.1 c.1 : ℚ) := by
  dsimp only [spernerBimatrixGame, spernerPayoff1Int] at r c ⊢
  rw [BipartitePolymatrixGame.toRatBimatrixGame_payoff1_apply,
    BipartitePolymatrixGame.toBimatrixPayoff1_apply]
  have hsc : (spernerScaleInt (I.dim + 5) : ℚ) ≠ 0 := by
    have := (spernerScale_pos (I.dim + 5)).ne'; dsimp only [spernerScale] at this; exact this
  dsimp only [spernerPolymatrixGame, spernerHideSeekM, spernerScale]
  split_ifs <;> push_cast <;> field_simp [hsc] <;> ring

theorem spernerBimatrixGame_payoff2_eq (I : EndOfTheLineInstance)
    (r : Fin ((spernerBimatrixGame I).rowsMinusOne + 1))
    (c : Fin ((spernerBimatrixGame I).colsMinusOne + 1)) :
    (spernerBimatrixGame I).payoff2 r c = (spernerPayoff2Int I r.1 c.1 : ℚ) := by
  dsimp only [spernerBimatrixGame, spernerPayoff2Int] at r c ⊢
  rw [BipartitePolymatrixGame.toRatBimatrixGame_payoff2_apply,
    BipartitePolymatrixGame.toBimatrixPayoff2_apply]
  have hsc : (spernerScaleInt (I.dim + 5) : ℚ) ≠ 0 := by
    have := (spernerScale_pos (I.dim + 5)).ne'; dsimp only [spernerScale] at this; exact this
  dsimp only [spernerPolymatrixGame, spernerHideSeekM, spernerScale]
  split_ifs <;> push_cast <;> field_simp [hsc] <;> ring

/-! ### Bounds for the Hide-and-Seek $\varepsilon$-WSNE Reduction -/

private lemma abs_biasL_le (m S : ℕ) (gateCode : ℕ → ℕ × ℕ × ℕ) (out1 out2 : ℕ)
    (i : Fin (spernerPlayerCount m S)) :
    |(spernerPolymatrixGame m S gateCode out1 out2).biasL i| ≤ 2 := by
  dsimp only [spernerPolymatrixGame, biasLInt, spernerScale, spernerScaleInt]
  have hP : (0 : ℚ) < (spernerScalePow m : ℚ) := spernerScalePow_pos m
  have hden : (0 : ℚ) < 98 * (spernerScalePow m : ℚ) := by linarith
  split_ifs <;> push_cast <;>
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le] <;> constructor <;> linarith

private lemma abs_weightL_le (m S : ℕ) (gateCode : ℕ → ℕ × ℕ × ℕ) (out1 out2 : ℕ)
    (i j : Fin (spernerPlayerCount m S)) :
    |(spernerPolymatrixGame m S gateCode out1 out2).weightL i j| ≤ 2 := by
  dsimp only [spernerPolymatrixGame, weightLInt, spernerScale, spernerScaleInt]
  have hP : (0 : ℚ) < (spernerScalePow m : ℚ) := spernerScalePow_pos m
  have hden : (0 : ℚ) < 98 * (spernerScalePow m : ℚ) := by linarith
  split_ifs <;> (push_cast; rw [abs_le]; constructor <;>
    [rw [le_div_iff₀ hden]; rw [div_le_iff₀ hden]] <;> linarith)

private lemma sum_abs_weightL_le (m S : ℕ) (gateCode : ℕ → ℕ × ℕ × ℕ)
    (out1 out2 : ℕ) (i : Fin (spernerPlayerCount m S)) :
    ∑ j : Fin (spernerPlayerCount m S),
      |(spernerPolymatrixGame m S gateCode out1 out2).weightL i j| ≤ 6 := by
  rw [Finset.sum_eq_single i]
  · exact (abs_weightL_le m S gateCode out1 out2 i i).trans (by norm_num)
  · intro j _ hji
    dsimp only [spernerPolymatrixGame, weightLInt]
    have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Lower bound `16 ≤ spernerScalePow m` for `1 ≤ m`. -/
theorem spernerScalePow_ge_sixteen {m : ℕ} (hm : 1 ≤ m) :
    (16 : ℚ) ≤ (spernerScalePow m : ℚ) := by
  dsimp only [spernerScalePow]
  have h4 : 4 ≤ m + 3 := by omega
  have hpow : (2 : ℕ) ^ 4 ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by decide) h4
  have h16 : (16 : ℤ) ≤ (2 : ℤ) ^ (m + 3) := by exact_mod_cast hpow
  exact_mod_cast h16

private lemma abs_biasRInt_le {m S : ℕ} (hm : 1 ≤ m) (gateCode : ℕ → ℕ × ℕ × ℕ)
    (out1 out2 : ℕ) (j : Fin (spernerPlayerCount m S)) :
    |(biasRInt m S gateCode out1 out2 j.1 : ℚ)| ≤ 2 * spernerScale m := by
  have hP : (16 : ℚ) ≤ (spernerScalePow m : ℚ) := spernerScalePow_ge_sixteen hm
  have hsc : spernerScale m = 98 * (spernerScalePow m : ℚ) := by
    dsimp only [spernerScale, spernerScaleInt]; push_cast; ring
  rw [hsc]
  have hwc : ∀ w, (wireConstInt w : ℚ) = 0 ∨ (wireConstInt w : ℚ) = 1 := by
    intro w; dsimp only [wireConstInt]; split_ifs <;> simp
  have hs_lt : (j.1 - 2) / spernerBlockSize m S < 49 := by
    have hj := j.2; dsimp only [spernerPlayerCount, spernerBlockSize] at hj ⊢
    exact Nat.div_lt_of_lt_mul (by omega)
  dsimp only [biasRInt]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte]; push_cast; rw [abs_le]; constructor <;> linarith
  simp only [hj0, ↓reduceIte]
  by_cases hj1 : j.1 = 1
  · simp only [hj1, ↓reduceIte]; push_cast; rw [abs_le]; constructor <;> linarith
  simp only [hj1, ↓reduceIte]
  set s := (j.1 - 2) / spernerBlockSize m S
  set off := (j.1 - 2) % spernerBlockSize m S
  by_cases h0 : off = 0
  · simp only [h0, ↓reduceIte]
    have ha : (((s / 7 : ℕ) : ℤ) : ℚ) ≤ 6 := by exact_mod_cast (show s / 7 ≤ 6 by omega)
    have ha0 : (0 : ℚ) ≤ (((s / 7 : ℕ) : ℤ) : ℚ) := by exact_mod_cast (Nat.zero_le _)
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, Int.cast_one]
    rw [abs_le]; constructor <;> linarith
  simp only [h0, ↓reduceIte]
  by_cases h1 : off < m
  · simp only [h1, ↓reduceIte]; push_cast; rw [abs_le]; constructor <;> linarith
  simp only [h1, ↓reduceIte]
  by_cases h2 : off < 2 * m
  · simp only [h2, ↓reduceIte]; push_cast; rw [abs_le]; constructor <;> linarith
  simp only [h2, ↓reduceIte]
  by_cases h3 : off = 2 * m
  · simp only [h3, ↓reduceIte]
    have hb : (((s % 7 : ℕ) : ℤ) : ℚ) ≤ 6 := by exact_mod_cast (show s % 7 ≤ 6 by omega)
    have hb0 : (0 : ℚ) ≤ (((s % 7 : ℕ) : ℤ) : ℚ) := by exact_mod_cast (Nat.zero_le _)
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, Int.cast_one]
    rw [abs_le]; constructor <;> linarith
  simp only [h3, ↓reduceIte]
  by_cases h4 : off < 3 * m
  · simp only [h4, ↓reduceIte]; push_cast; rw [abs_le]; constructor <;> linarith
  simp only [h4, ↓reduceIte]
  by_cases h5 : off < 4 * m
  · simp only [h5, ↓reduceIte]; push_cast; rw [abs_le]; constructor <;> linarith
  simp only [h5, ↓reduceIte]
  by_cases h6 : off < 4 * m + S
  · simp only [h6, ↓reduceIte]
    set g := gateCode (off - 4 * m)
    by_cases hg0 : g.1 = 0
    · simp only [hg0, ↓reduceIte]; push_cast
      rcases hwc g.2.1 with c1 | c1 <;> (rw [c1, abs_le]; constructor <;> linarith)
    simp only [hg0, ↓reduceIte]
    by_cases hg1 : g.1 = 1
    · simp only [hg1, ↓reduceIte]; push_cast
      rcases hwc g.2.1 with c1 | c1 <;> rcases hwc g.2.2 with c2 | c2 <;>
        (rw [c1, c2, abs_le]; constructor <;> linarith)
    · simp only [hg1, ↓reduceIte]; push_cast
      rcases hwc g.2.1 with c1 | c1 <;> rcases hwc g.2.2 with c2 | c2 <;>
        (rw [c1, c2, abs_le]; constructor <;> linarith)
  simp only [h6, ↓reduceIte]
  by_cases h7 : off = 4 * m + S
  · simp only [h7, ↓reduceIte]; push_cast
    rcases hwc out1 with c1 | c1 <;> (rw [c1, abs_le]; constructor <;> linarith)
  · simp only [h7, ↓reduceIte]; push_cast
    rcases hwc out2 with c1 | c1 <;> (rw [c1, abs_le]; constructor <;> linarith)

private lemma abs_biasR_le {m S : ℕ} (hm : 1 ≤ m) (gateCode : ℕ → ℕ × ℕ × ℕ)
    (out1 out2 : ℕ) (j : Fin (spernerPlayerCount m S)) :
    |(spernerPolymatrixGame m S gateCode out1 out2).biasR j| ≤ 2 := by
  dsimp only [spernerPolymatrixGame]
  rw [abs_div, abs_of_pos (spernerScale_pos m), div_le_iff₀ (spernerScale_pos m)]
  exact abs_biasRInt_le hm gateCode out1 out2 j

private lemma abs_weightRInt_le {m S : ℕ} (hm : 1 ≤ m) (gateCode : ℕ → ℕ × ℕ × ℕ)
    (out1 out2 : ℕ) (j i : Fin (spernerPlayerCount m S)) :
    |(weightRInt m S gateCode out1 out2 j.1 i.1 : ℚ)| ≤ 2 * spernerScale m := by
  have hP : (16 : ℚ) ≤ (spernerScalePow m : ℚ) := spernerScalePow_ge_sixteen hm
  have hsc : spernerScale m = 98 * (spernerScalePow m : ℚ) := by
    dsimp only [spernerScale, spernerScaleInt]; push_cast; ring
  rw [hsc]; dsimp only [weightRInt]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  simp only [hj0, ↓reduceIte]
  by_cases hj1 : j.1 = 1
  · simp only [hj1, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  simp only [hj1, ↓reduceIte]
  set off := (j.1 - 2) % spernerBlockSize m S
  by_cases h0 : off = 0
  · simp only [h0, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  simp only [h0, ↓reduceIte]
  by_cases h1 : off < m
  · simp only [h1, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  simp only [h1, ↓reduceIte]
  by_cases h2 : off < 2 * m
  · simp only [h2, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  simp only [h2, ↓reduceIte]
  by_cases h3 : off = 2 * m
  · simp only [h3, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  simp only [h3, ↓reduceIte]
  by_cases h4 : off < 3 * m
  · simp only [h4, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  simp only [h4, ↓reduceIte]
  by_cases h5 : off < 4 * m
  · simp only [h5, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  simp only [h5, ↓reduceIte]
  by_cases h6 : off < 4 * m + S
  · simp only [h6, ↓reduceIte]
    by_cases hg0 : (gateCode (off - 4 * m)).1 = 0
    · simp only [hg0, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
    · simp only [hg0, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  simp only [h6, ↓reduceIte]
  by_cases h7 : off = 4 * m + S
  · simp only [h7, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  · simp only [h7, ↓reduceIte]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)

private lemma abs_weightR_le {m S : ℕ} (hm : 1 ≤ m) (gateCode : ℕ → ℕ × ℕ × ℕ)
    (out1 out2 : ℕ) (j i : Fin (spernerPlayerCount m S)) :
    |(spernerPolymatrixGame m S gateCode out1 out2).weightR j i| ≤ 2 := by
  dsimp only [spernerPolymatrixGame]
  rw [abs_div, abs_of_pos (spernerScale_pos m), div_le_iff₀ (spernerScale_pos m)]
  exact abs_weightRInt_le hm gateCode out1 out2 j i

private lemma sum_ite_eq_le {N : ℕ} (k : ℕ) (c : ℚ) (hc : 0 ≤ c) :
    (∑ i : Fin N, if i.1 = k then c else 0) ≤ c := by
  by_cases hk : k < N
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi; simp [show i.1 ≠ k from fun h ↦ hi (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · exact hc
    · intro i _; simp [show i.1 ≠ k by omega]

private lemma sum_ite_opt_le {N : ℕ} (o : Option ℕ) (c : ℚ) (hc : 0 ≤ c) :
    (∑ i : Fin N, if o = some i.1 then c else 0) ≤ c := by
  cases o with
  | none => simp [hc]
  | some k =>
    have heq : (∑ i : Fin N, if some k = some i.1 then c else 0) =
        ∑ i : Fin N, if i.1 = k then c else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [eq_comm]
    rw [heq]; exact sum_ite_eq_le k c hc

private lemma sum_abs_weightR_le {m S : ℕ} (hm : 1 ≤ m) (gateCode : ℕ → ℕ × ℕ × ℕ)
    (out1 out2 : ℕ) (j : Fin (spernerPlayerCount m S)) :
    ∑ i : Fin (spernerPlayerCount m S),
      |(spernerPolymatrixGame m S gateCode out1 out2).weightR j i| ≤ 6 := by
  have hP : (16 : ℚ) ≤ (spernerScalePow m : ℚ) := spernerScalePow_ge_sixteen hm
  have hsc : spernerScale m = 98 * (spernerScalePow m : ℚ) := by
    dsimp only [spernerScale, spernerScaleInt]; push_cast; ring
  have hsc_pos : 0 < spernerScale m := spernerScale_pos m
  let N := spernerPlayerCount m S
  let B := spernerBlockSize m S
  suffices hsum : (∑ i : Fin N,
      |(weightRInt m S gateCode out1 out2 j.1 i.1 : ℚ)|) ≤ 6 * spernerScale m by
    have hdiv : ∀ i : Fin N,
        |(spernerPolymatrixGame m S gateCode out1 out2).weightR j i| =
          |(weightRInt m S gateCode out1 out2 j.1 i.1 : ℚ)| / spernerScale m := fun i ↦ by
      dsimp only [spernerPolymatrixGame]; rw [abs_div, abs_of_pos hsc_pos]
    simp_rw [hdiv, ← Finset.sum_div]
    exact (div_le_iff₀ hsc_pos).mpr hsum
  rw [hsc]
  have h_le_s : ∀ i : Fin N, 2 ≤ i.1 → (i.1 - 2) / B < 49 := fun i _ ↦ by
    have hi : i.1 < 2 + 49 * B := i.2
    exact Nat.div_lt_of_lt_mul (by omega)
  by_cases hj0 : j.1 = 0
  · dsimp only [weightRInt]; simp only [hj0, ↓reduceIte]
    have hle : ∀ i : Fin N,
        |((if 2 ≤ i.1 ∧ ((i.1 - 2) % B = 4 * m + S ∨ (i.1 - 2) % B = 4 * m + S + 1)
          then -6 * spernerScalePow m else 0 : ℤ) : ℚ)| ≤
        ∑ s : Fin 49,
          ((if i.1 = 2 + s.1 * B + (4 * m + S) then 6 * (spernerScalePow m : ℚ) else 0) +
           (if i.1 = 2 + s.1 * B + (4 * m + S + 1) then 6 * (spernerScalePow m : ℚ) else 0)) := by
      intro i
      by_cases hcond : 2 ≤ i.1 ∧ ((i.1 - 2) % B = 4 * m + S ∨ (i.1 - 2) % B = 4 * m + S + 1)
      · simp only [hcond, and_self, ↓reduceIte]
        set s := (i.1 - 2) / B
        have hs : s < 49 := h_le_s i hcond.1
        have hdm : i.1 = 2 + s * B + (i.1 - 2) % B := by
          have := Nat.div_add_mod (i.1 - 2) B; rw [Nat.mul_comm] at this
          have := hcond.1; dsimp only [s]; omega
        have habs : |((-6 * spernerScalePow m : ℤ) : ℚ)| = 6 * (spernerScalePow m : ℚ) := by
          push_cast; rw [show -(6 : ℚ) * _ = -(6 * _) by ring, abs_neg, abs_of_pos (by linarith)]
        rw [habs]
        refine le_trans ?_ (Finset.single_le_sum (f := fun s : Fin 49 ↦
            (if i.1 = 2 + s.1 * B + (4 * m + S) then 6 * (spernerScalePow m : ℚ) else 0) +
            (if i.1 = 2 + s.1 * B + (4 * m + S + 1) then 6 * (spernerScalePow m : ℚ) else 0))
            (fun s _ ↦ by split_ifs <;> linarith) (Finset.mem_univ ⟨s, hs⟩))
        rcases hcond.2 with h1 | h2
        · have heq : i.1 = 2 + s * B + (4 * m + S) := by omega
          simp only [heq, ↓reduceIte]; split_ifs <;> linarith
        · have heq : i.1 = 2 + s * B + (4 * m + S + 1) := by omega
          simp only [heq, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hcond, ↓reduceIte, Int.cast_zero, abs_zero]
        exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> linarith
    calc _ ≤ ∑ i : Fin N, ∑ s : Fin 49,
            ((if i.1 = 2 + s.1 * B + (4 * m + S) then 6 * (spernerScalePow m : ℚ) else 0) +
             (if i.1 = 2 + s.1 * B + (4 * m + S + 1) then 6 * (spernerScalePow m : ℚ) else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hle i
      _ = ∑ s : Fin 49,
            ((∑ i : Fin N,
                if i.1 = 2 + s.1 * B + (4 * m + S) then 6 * (spernerScalePow m : ℚ) else 0) +
             (∑ i : Fin N,
                if i.1 = 2 + s.1 * B + (4 * m + S + 1) then
                  6 * (spernerScalePow m : ℚ) else 0)) := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_add_distrib]
      _ ≤ ∑ _s : Fin 49, (6 * (spernerScalePow m : ℚ) + 6 * (spernerScalePow m : ℚ)) :=
          Finset.sum_le_sum fun _ _ ↦ add_le_add (sum_ite_eq_le _ _ (by linarith))
            (sum_ite_eq_le _ _ (by linarith))
      _ = 6 * (98 * (spernerScalePow m : ℚ)) := by simp; ring
  by_cases hj1 : j.1 = 1
  · dsimp only [weightRInt]; simp only [hj1, ↓reduceIte]
    have hle : ∀ i : Fin N,
        |((if 2 ≤ i.1 ∧ (i.1 - 2) % B = 4 * m + S + 1
          then -6 * spernerScalePow m else 0 : ℤ) : ℚ)| ≤
        ∑ s : Fin 49,
          if i.1 = 2 + s.1 * B + (4 * m + S + 1) then 6 * (spernerScalePow m : ℚ) else 0 := by
      intro i
      by_cases hcond : 2 ≤ i.1 ∧ (i.1 - 2) % B = 4 * m + S + 1
      · simp only [hcond, and_self, ↓reduceIte]
        set s := (i.1 - 2) / B
        have hs : s < 49 := h_le_s i hcond.1
        have heq : i.1 = 2 + s * B + (4 * m + S + 1) := by
          have := Nat.div_add_mod (i.1 - 2) B; rw [Nat.mul_comm] at this
          have := hcond.1; have := hcond.2; dsimp only [s]; omega
        have habs : |((-6 * spernerScalePow m : ℤ) : ℚ)| = 6 * (spernerScalePow m : ℚ) := by
          push_cast; rw [show -(6 : ℚ) * _ = -(6 * _) by ring, abs_neg, abs_of_pos (by linarith)]
        rw [habs]
        refine le_trans (by simp [heq]) (Finset.single_le_sum (f := fun s : Fin 49 ↦
            if i.1 = 2 + s.1 * B + (4 * m + S + 1) then 6 * (spernerScalePow m : ℚ) else 0)
            (fun s _ ↦ by split_ifs <;> linarith) (Finset.mem_univ ⟨s, hs⟩))
      · simp only [hcond, ↓reduceIte, Int.cast_zero, abs_zero]
        exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> linarith
    calc _ ≤ ∑ i : Fin N, ∑ s : Fin 49,
            if i.1 = 2 + s.1 * B + (4 * m + S + 1) then 6 * (spernerScalePow m : ℚ) else 0 :=
          Finset.sum_le_sum fun i _ ↦ hle i
      _ = ∑ s : Fin 49, ∑ i : Fin N,
            if i.1 = 2 + s.1 * B + (4 * m + S + 1) then 6 * (spernerScalePow m : ℚ) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _s : Fin 49, (6 * (spernerScalePow m : ℚ)) :=
          Finset.sum_le_sum fun _ _ ↦ sum_ite_eq_le _ _ (by linarith)
      _ ≤ 6 * (98 * (spernerScalePow m : ℚ)) := by simp; linarith
  set s := (j.1 - 2) / B
  set off := (j.1 - 2) % B
  set base := 2 + s * B
  have hw_eq : ∀ i : Fin N, weightRInt m S gateCode out1 out2 j.1 i.1 =
      if off = 0 then
        (if i.1 = base then 98 * spernerScalePow m else 0) +
        (if i.1 = 0 then 686 - 98 * spernerScalePow m else 0)
      else if off < m then
        (if i.1 = base + off then 98 * spernerScalePow m else 0) +
        (if i.1 = base + off - 1 then -196 * spernerScalePow m else 0) +
        (if i.1 = base + m + off - 1 then 98 * spernerScalePow m else 0)
      else if off < 2 * m then
        if i.1 = base + (off - m) then 98 * spernerScalePow m else 0
      else if off = 2 * m then
        (if i.1 = base + 2 * m then 98 * spernerScalePow m else 0) +
        (if i.1 = 1 then 686 - 98 * spernerScalePow m else 0)
      else if off < 3 * m then
        (if i.1 = base + off then 98 * spernerScalePow m else 0) +
        (if i.1 = base + off - 1 then -196 * spernerScalePow m else 0) +
        (if i.1 = base + m + off - 1 then 98 * spernerScalePow m else 0)
      else if off < 4 * m then
        if i.1 = base + (off - m) then 98 * spernerScalePow m else 0
      else if off < 4 * m + S then
        let g := gateCode (off - 4 * m)
        if g.1 = 0 then
          if wirePlayerIdx m S s g.2.1 = some i.1 then -98 * spernerScalePow m else 0
        else
          (if wirePlayerIdx m S s g.2.1 = some i.1 then 98 * spernerScalePow m else 0) +
          (if wirePlayerIdx m S s g.2.2 = some i.1 then 98 * spernerScalePow m else 0)
      else if off = 4 * m + S then
        if wirePlayerIdx m S s out1 = some i.1 then 98 * spernerScalePow m else 0
      else
        if wirePlayerIdx m S s out2 = some i.1 then 98 * spernerScalePow m else 0 := fun i ↦ by
    dsimp only [weightRInt]; simp only [hj0, hj1, ↓reduceIte]; rfl
  simp_rw [hw_eq]
  have hbound2 : ∀ a b : ℕ,
      (∑ i : Fin N, |(((if i.1 = a then 98 * spernerScalePow m else 0) +
          (if i.1 = b then 686 - 98 * spernerScalePow m else 0) : ℤ) : ℚ)|) ≤
        6 * (98 * (spernerScalePow m : ℚ)) := fun a b ↦ by
    have htri : ∀ i : Fin N,
        |(((if i.1 = a then 98 * spernerScalePow m else 0) +
           (if i.1 = b then 686 - 98 * spernerScalePow m else 0) : ℤ) : ℚ)| ≤
        (if i.1 = a then 98 * (spernerScalePow m : ℚ) else 0) +
        (if i.1 = b then 98 * (spernerScalePow m : ℚ) else 0) := fun i ↦ by
      push_cast; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs <;> [rw [abs_of_nonneg (by linarith)]; simp]
      · split_ifs <;> [(rw [abs_le]; constructor <;> linarith); simp]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ htri i
    rw [Finset.sum_add_distrib] at h1
    have ha := sum_ite_eq_le (N := N) a (98 * (spernerScalePow m : ℚ)) (by linarith)
    have hb := sum_ite_eq_le (N := N) b (98 * (spernerScalePow m : ℚ)) (by linarith)
    linarith
  have hbound3 : ∀ a b c : ℕ,
      (∑ i : Fin N, |(((if i.1 = a then 98 * spernerScalePow m else 0) +
          (if i.1 = b then -196 * spernerScalePow m else 0) +
          (if i.1 = c then 98 * spernerScalePow m else 0) : ℤ) : ℚ)|) ≤
        6 * (98 * (spernerScalePow m : ℚ)) := fun a b c ↦ by
    have htri : ∀ i : Fin N,
        |(((if i.1 = a then 98 * spernerScalePow m else 0) +
           (if i.1 = b then -196 * spernerScalePow m else 0) +
           (if i.1 = c then 98 * spernerScalePow m else 0) : ℤ) : ℚ)| ≤
        (if i.1 = a then 98 * (spernerScalePow m : ℚ) else 0) +
        (if i.1 = b then 196 * (spernerScalePow m : ℚ) else 0) +
        (if i.1 = c then 98 * (spernerScalePow m : ℚ) else 0) := fun i ↦ by
      push_cast
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · split_ifs <;> [rw [abs_of_nonneg (by linarith)]; simp]
      · split_ifs <;> [(rw [abs_le]; constructor <;> linarith); simp]
      · split_ifs <;> [rw [abs_of_nonneg (by linarith)]; simp]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ htri i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have ha := sum_ite_eq_le (N := N) a (98 * (spernerScalePow m : ℚ)) (by linarith)
    have hb := sum_ite_eq_le (N := N) b (196 * (spernerScalePow m : ℚ)) (by linarith)
    have hc := sum_ite_eq_le (N := N) c (98 * (spernerScalePow m : ℚ)) (by linarith)
    linarith
  have hbound1 : ∀ a : ℕ,
      (∑ i : Fin N, |((if i.1 = a then 98 * spernerScalePow m else 0 : ℤ) : ℚ)|) ≤
        6 * (98 * (spernerScalePow m : ℚ)) := fun a ↦ by
    have htri : ∀ i : Fin N,
        |((if i.1 = a then 98 * spernerScalePow m else 0 : ℤ) : ℚ)| ≤
        if i.1 = a then 98 * (spernerScalePow m : ℚ) else 0 := fun i ↦ by
      push_cast; split_ifs <;> [rw [abs_of_nonneg (by linarith)]; simp]
    have h1 := (Finset.sum_le_sum fun i _ ↦ htri i).trans (sum_ite_eq_le a _ (by linarith))
    linarith
  have hboundOpt : ∀ o : Option ℕ,
      (∑ i : Fin N, |((if o = some i.1 then 98 * spernerScalePow m else 0 : ℤ) : ℚ)|) ≤
        6 * (98 * (spernerScalePow m : ℚ)) := fun o ↦ by
    have htri : ∀ i : Fin N,
        |((if o = some i.1 then 98 * spernerScalePow m else 0 : ℤ) : ℚ)| ≤
        if o = some i.1 then 98 * (spernerScalePow m : ℚ) else 0 := fun i ↦ by
      push_cast; split_ifs <;> [rw [abs_of_nonneg (by linarith)]; simp]
    have h1 := (Finset.sum_le_sum fun i _ ↦ htri i).trans (sum_ite_opt_le o _ (by linarith))
    linarith
  by_cases hoff0 : off = 0
  · simp only [hoff0, ↓reduceIte]; exact hbound2 base 0
  simp only [hoff0, ↓reduceIte]
  by_cases hoffm : off < m
  · simp only [hoffm, ↓reduceIte]; exact hbound3 (base + off) (base + off - 1) (base + m + off - 1)
  simp only [hoffm, ↓reduceIte]
  by_cases hoff2m : off < 2 * m
  · simp only [hoff2m, ↓reduceIte]; exact hbound1 (base + (off - m))
  simp only [hoff2m, ↓reduceIte]
  by_cases hoff2meq : off = 2 * m
  · simp only [hoff2meq, ↓reduceIte]; exact hbound2 (base + 2 * m) 1
  simp only [hoff2meq, ↓reduceIte]
  by_cases hoff3m : off < 3 * m
  · simp only [hoff3m, ↓reduceIte]; exact hbound3 (base + off) (base + off - 1) (base + m + off - 1)
  simp only [hoff3m, ↓reduceIte]
  by_cases hoff4m : off < 4 * m
  · simp only [hoff4m, ↓reduceIte]; exact hbound1 (base + (off - m))
  simp only [hoff4m, ↓reduceIte]
  by_cases hoffS : off < 4 * m + S
  · simp only [hoffS, ↓reduceIte]
    set g := gateCode (off - 4 * m)
    by_cases hg0 : g.1 = 0
    · simp only [hg0, ↓reduceIte]
      have htri : ∀ i : Fin N,
          |((if wirePlayerIdx m S s g.2.1 = some i.1
              then -98 * spernerScalePow m else 0 : ℤ) : ℚ)| ≤
          (if wirePlayerIdx m S s g.2.1 = some i.1 then 98 * (spernerScalePow m : ℚ) else 0) := by
        intro i; push_cast; split_ifs <;> [rw [abs_le]; simp]; constructor <;> linarith
      have h1 := (Finset.sum_le_sum fun i _ ↦ htri i).trans (sum_ite_opt_le _ _ (by linarith))
      linarith
    · simp only [hg0, ↓reduceIte]
      have htri : ∀ i : Fin N,
          |(((if wirePlayerIdx m S s g.2.1 = some i.1 then 98 * spernerScalePow m else 0) +
             (if wirePlayerIdx m S s g.2.2 = some i.1 then 98 * spernerScalePow m else 0)
              : ℤ) : ℚ)| ≤
          (if wirePlayerIdx m S s g.2.1 = some i.1 then 98 * (spernerScalePow m : ℚ) else 0) +
          (if wirePlayerIdx m S s g.2.2 = some i.1 then 98 * (spernerScalePow m : ℚ) else 0) := by
        intro i; push_cast
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
          (split_ifs <;> [rw [abs_of_nonneg (by linarith)]; simp])
      have h1 := (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ htri i).trans_eq
        Finset.sum_add_distrib
      have h2 := add_le_add
        (sum_ite_opt_le (N := N) (wirePlayerIdx m S s g.2.1) (98 * (spernerScalePow m : ℚ))
          (by linarith))
        (sum_ite_opt_le (N := N) (wirePlayerIdx m S s g.2.2) (98 * (spernerScalePow m : ℚ))
          (by linarith))
      linarith
  simp only [hoffS, ↓reduceIte]
  by_cases hoffO1 : off = 4 * m + S
  · simp only [hoffO1, ↓reduceIte]; exact hboundOpt (wirePlayerIdx m S s out1)
  · simp only [hoffO1, ↓reduceIte]; exact hboundOpt (wirePlayerIdx m S s out2)

/-- Any exact Nash equilibrium `(x, y)` of `spernerBimatrixGame I` induces an
`spernerEps (I.dim + 5)`-WSNE of `spernerPolymatrixGame`. -/
theorem isEpsWSNE_spernerPolymatrixGame (I : EndOfTheLineInstance)
    {x : Fin ((spernerBimatrixGame I).rowsMinusOne + 1) → ℚ}
    {y : Fin ((spernerBimatrixGame I).colsMinusOne + 1) → ℚ}
    (hNash : (spernerBimatrixGame I).IsNash x y) :
    let m := I.dim + 5
    let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
    let N := spernerPlayerCount m S
    let G := spernerPolymatrixGame m S (spernerGateCode I)
      (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
      (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size)
    let x' : Fin (2 * N) → ℚ := fun r ↦ x (r.cast (by
      rw [spernerBimatrixGame_rowsMinusOne]; dsimp only [N]; rw [spernerPlayerCount_def]; omega))
    let y' : Fin (2 * N) → ℚ := fun c ↦ y (c.cast (by
      rw [spernerBimatrixGame_colsMinusOne]; dsimp only [N]; rw [spernerPlayerCount_def]; omega))
    (∀ i, 0 < blockMass x' i) ∧ (∀ j, 0 < blockMass y' j) ∧
      IsEpsWSNE G (spernerEps m) (condProb x') (condProb y') := by
  set m := I.dim + 5
  have hm : 1 ≤ m := by omega
  set S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
  set N := spernerPlayerCount m S
  have hN : 0 < N := by dsimp [N, spernerPlayerCount]; omega
  have hN2 : (2 : ℚ) ≤ (N : ℚ) := by
    have : 2 ≤ N := by dsimp [N, spernerPlayerCount]; omega
    exact_mod_cast this
  have hP : (16 : ℚ) ≤ (spernerScalePow m : ℚ) := spernerScalePow_ge_sixteen hm
  set G := spernerPolymatrixGame m S (spernerGateCode I)
    (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
    (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size)
  have hM1 : 4 * (N : ℚ) * (2 + 2 * (N : ℚ)) < spernerHideSeekM m S := by
    dsimp only [spernerHideSeekM, spernerHideSeekInt]; push_cast
    have hP2 : (256 : ℚ) ≤ (spernerScalePow m : ℚ) ^ 2 := by nlinarith
    nlinarith
  have hM2 : 2 * (N : ℚ) * (2 + 2 * (N : ℚ)) * 6 ≤
      spernerEps m * spernerHideSeekM m S := by
    dsimp only [spernerEps, spernerHideSeekM, spernerHideSeekInt]; push_cast
    have hPne : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
    have hEq : 1 / (4 * (spernerScalePow m : ℚ) ^ 2) *
        (192 * (N : ℚ) ^ 2 * (spernerScalePow m : ℚ) ^ 2) = 48 * (N : ℚ) ^ 2 := by
      field_simp [hPne]; ring
    rw [hEq]; nlinarith
  exact isEpsWSNE_of_toRatBimatrixGame_isNash hN G (spernerHideSeekM m S) (spernerScale m)
    (2 + 2 * (N : ℚ)) 6 (spernerEps m) (spernerScale_pos m) (by positivity) (by norm_num)
    hM1 hM2
    (fun i j ↦ by
      have h1 := abs_biasL_le m S (spernerGateCode I)
        (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) i
      have h2 := abs_weightL_le m S (spernerGateCode I)
        (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) i j
      nlinarith)
    (fun j i ↦ by
      have h1 := abs_biasR_le hm (spernerGateCode I)
        (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) j
      have h2 := abs_weightR_le hm (spernerGateCode I)
        (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) j i
      nlinarith)
    (sum_abs_weightL_le m S (spernerGateCode I)
      (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
      (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size))
    (sum_abs_weightR_le hm (spernerGateCode I)
      (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
      (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size))
    hNash

/-! ### Exact Evaluation of Advantages, Bit-Extraction, and Circuit Simulation -/

/-- Exact Left-player advantage formula for `spernerPolymatrixGame`. -/
theorem advL_eq {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (q : Fin (spernerPlayerCount m S) → ℚ) (i : Fin (spernerPlayerCount m S)) :
    (spernerPolymatrixGame m S gateCode out1 out2).advL q i =
      if i.1 < 2 ∨ (i.1 - 2) % spernerBlockSize m S < m ∨
          (2 * m ≤ (i.1 - 2) % spernerBlockSize m S ∧
            (i.1 - 2) % spernerBlockSize m S < 3 * m) then
        1 / 2 - q i
      else q i - 1 / 2 := by
  rw [BipartitePolymatrixGame.advL_def, Finset.sum_eq_single i]
  · dsimp only [spernerPolymatrixGame, biasLInt, weightLInt, spernerScale, spernerScaleInt]
    have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases h1 : i.1 < 2
    · simp only [h1, true_or, ↓reduceIte]; push_cast; field_simp [hP]; ring
    · by_cases h2 : (i.1 - 2) % spernerBlockSize m S < m ∨
          (2 * m ≤ (i.1 - 2) % spernerBlockSize m S ∧ (i.1 - 2) % spernerBlockSize m S < 3 * m)
      · simp only [h1, h2, false_or, ↓reduceIte]; push_cast; field_simp [hP]; ring
      · simp only [h1, h2, false_or, ↓reduceIte]; push_cast; field_simp [hP]; ring
  · intro j _ hji
    dsimp only [spernerPolymatrixGame, weightLInt]
    have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_ite_fin {N : ℕ} (f : Fin N → ℚ) (k : ℕ) (hk : k < N) (c : ℚ) :
    (∑ i : Fin N, (if i.1 = k then c else 0) * f i) = c * f ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hi; simp [show i.1 ≠ k from fun h ↦ hi (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Index bound for players inside sample block `s < 49`. -/
theorem block_idx_lt {m S s off : ℕ} (hs : s < 49) (hoff : off < spernerBlockSize m S) :
    2 + s * spernerBlockSize m S + off < spernerPlayerCount m S := by
  dsimp only [spernerPlayerCount]
  have h1 : (s + 1) * spernerBlockSize m S ≤ 49 * spernerBlockSize m S :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : s * spernerBlockSize m S + off < (s + 1) * spernerBlockSize m S := by
    rw [Nat.add_mul, one_mul]; omega
  omega

/-- Division and remainder identities for a block-indexed player. -/
theorem block_div_mod {m S s off : ℕ} (hoff : off < spernerBlockSize m S) :
    (2 + s * spernerBlockSize m S + off - 2) / spernerBlockSize m S = s ∧
    (2 + s * spernerBlockSize m S + off - 2) % spernerBlockSize m S = off := by
  have hB : 0 < spernerBlockSize m S := by dsimp [spernerBlockSize]; omega
  have hsub : 2 + s * spernerBlockSize m S + off - 2 = off + spernerBlockSize m S * s := by
    rw [Nat.mul_comm]; omega
  rw [hsub, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hoff, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
  exact ⟨rfl, rfl⟩

/-- Evaluates a wire code `w` against the Left strategy vector `p` inside sample block `s`. -/
def wireValP {m S : ℕ} (p : Fin (spernerPlayerCount m S) → ℚ) (s w : ℕ) : ℚ :=
  (wireConstInt w : ℚ) +
    match wirePlayerIdx m S s w with
    | none => 0
    | some idx => if h : idx < spernerPlayerCount m S then p ⟨idx, h⟩ else 0

/-- Definitional formula for `wireValP`. -/
theorem wireValP_def {m S : ℕ} (p : Fin (spernerPlayerCount m S) → ℚ) (s w : ℕ) :
    wireValP p s w = (wireConstInt w : ℚ) +
      match wirePlayerIdx m S s w with
      | none => 0
      | some idx => if h : idx < spernerPlayerCount m S then p ⟨idx, h⟩ else 0 := by rfl

private lemma wirePlayerIdx_lt {m S s w : ℕ} (hs : s < 49) (hw : w < 2 + 2 * m + S)
    {idx : ℕ} (hidx : wirePlayerIdx m S s w = some idx) :
    idx < spernerPlayerCount m S := by
  dsimp only [wirePlayerIdx] at hidx
  by_cases h1 : w < 2
  · simp only [h1, ↓reduceIte] at hidx; cases hidx
  by_cases h2 : w < 2 + m
  · simp only [h1, h2, ↓reduceIte] at hidx; injection hidx with h; subst h
    rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)
  by_cases h3 : w < 2 + 2 * m
  · simp only [h1, h2, h3, ↓reduceIte] at hidx; injection hidx with h; subst h
    rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)
  · simp only [h1, h2, h3, ↓reduceIte] at hidx; injection hidx with h; subst h
    rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)

private lemma sum_wire_opt {m S : ℕ} (p : Fin (spernerPlayerCount m S) → ℚ)
    (s w : ℕ) (c : ℚ) :
    (∑ i : Fin (spernerPlayerCount m S),
      (if wirePlayerIdx m S s w = some i.1 then c else 0) * p i) =
    c * (match wirePlayerIdx m S s w with
      | none => 0
      | some idx => if h : idx < spernerPlayerCount m S then p ⟨idx, h⟩ else 0) := by
  cases ho : wirePlayerIdx m S s w with
  | none => simp
  | some idx =>
    by_cases h : idx < spernerPlayerCount m S
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨idx, h⟩]
      · simp
      · intro i _ hi; simp [show idx ≠ i.1 from fun heq ↦ hi (Fin.ext heq.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte, mul_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [show idx ≠ i.1 by omega]

/-- Exact Right-player advantage formula for the `x`-coordinate player `0`. -/
theorem advR_zero {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (p : Fin (spernerPlayerCount m S) → ℚ) :
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨0, by dsimp [spernerPlayerCount]; omega⟩ =
      -(1 / 49 : ℚ) * ∑ s : Fin 49,
        (3 * p ⟨2 + s.1 * spernerBlockSize m S + (4 * m + S),
                block_idx_lt s.2 (by dsimp [spernerBlockSize]; omega)⟩ +
         3 * p ⟨2 + s.1 * spernerBlockSize m S + (4 * m + S + 1),
                block_idx_lt s.2 (by dsimp [spernerBlockSize]; omega)⟩ - 2) := by
  rw [BipartitePolymatrixGame.advR_def]
  set B := spernerBlockSize m S
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hbias : (spernerPolymatrixGame m S gateCode out1 out2).biasR
      ⟨0, by dsimp [spernerPlayerCount]; omega⟩ = 2 := by
    dsimp only [spernerPolymatrixGame, biasRInt, spernerScale, spernerScaleInt]
    simp only [↓reduceIte]; push_cast; field_simp [hP]; ring
  have hwt : ∀ i : Fin (spernerPlayerCount m S),
      (spernerPolymatrixGame m S gateCode out1 out2).weightR
        ⟨0, by dsimp [spernerPlayerCount]; omega⟩ i * p i =
      ∑ s : Fin 49,
        ((if i.1 = 2 + s.1 * B + (4 * m + S) then -(3 / 49 : ℚ) else 0) * p i +
         (if i.1 = 2 + s.1 * B + (4 * m + S + 1) then -(3 / 49 : ℚ) else 0) * p i) := by
    intro i
    dsimp only [spernerPolymatrixGame, weightRInt, spernerScale, spernerScaleInt]
    simp only [↓reduceIte]
    change ((if 2 ≤ i.1 ∧ ((i.1 - 2) % B = 4 * m + S ∨ (i.1 - 2) % B = 4 * m + S + 1)
        then -6 * spernerScalePow m else 0 : ℤ) : ℚ) /
        ((98 * spernerScalePow m : ℤ) : ℚ) * p i = _
    have hcoeff : ((-6 * spernerScalePow m : ℤ) : ℚ) / ((98 * spernerScalePow m : ℤ) : ℚ) =
        -(3 / 49 : ℚ) := by push_cast; field_simp [hP]; ring
    by_cases hcond : 2 ≤ i.1 ∧ ((i.1 - 2) % B = 4 * m + S ∨ (i.1 - 2) % B = 4 * m + S + 1)
    · simp only [hcond, and_self, ↓reduceIte, hcoeff]
      set s₀ := (i.1 - 2) / B
      have hs₀ : s₀ < 49 := Nat.div_lt_of_lt_mul (by
        have := i.2; dsimp only [spernerPlayerCount] at this; omega)
      rw [Finset.sum_eq_single ⟨s₀, hs₀⟩]
      · rcases hcond.2 with h1 | h2
        · have heq : i.1 = 2 + s₀ * B + (4 * m + S) := by
            have := Nat.div_add_mod (i.1 - 2) B; rw [Nat.mul_comm] at this
            have := hcond.1; dsimp only [s₀]; omega
          simp only [heq, show 2 + s₀ * B + (4 * m + S) ≠ 2 + s₀ * B + (4 * m + S + 1) by omega,
            ↓reduceIte, zero_mul, add_zero]
        · have heq : i.1 = 2 + s₀ * B + (4 * m + S + 1) := by
            have := Nat.div_add_mod (i.1 - 2) B; rw [Nat.mul_comm] at this
            have := hcond.1; dsimp only [s₀]; omega
          simp only [heq, show 2 + s₀ * B + (4 * m + S + 1) ≠ 2 + s₀ * B + (4 * m + S) by omega,
            ↓reduceIte, zero_mul, zero_add]
      · intro s _ hsne
        have hs1 : i.1 ≠ 2 + s.1 * B + (4 * m + S) := fun h ↦ hsne <| Fin.ext <| by
          have hd := (block_div_mod (m := m) (S := S) (s := s.1)
            (off := 4 * m + S) (by dsimp [spernerBlockSize]; omega)).1
          rw [← h] at hd; exact hd.symm
        have hs2 : i.1 ≠ 2 + s.1 * B + (4 * m + S + 1) := fun h ↦ hsne <| Fin.ext <| by
          have hd := (block_div_mod (m := m) (S := S) (s := s.1)
            (off := 4 * m + S + 1) (by dsimp [spernerBlockSize]; omega)).1
          rw [← h] at hd; exact hd.symm
        simp [hs1, hs2]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp only [hcond, ↓reduceIte, Int.cast_zero, zero_div, zero_mul]
      symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hs1 : i.1 ≠ 2 + s.1 * B + (4 * m + S) := fun h ↦ hcond ⟨by omega, Or.inl <| by
        have hm := (block_div_mod (m := m) (S := S) (s := s.1)
          (off := 4 * m + S) (by dsimp [spernerBlockSize]; omega)).2; rwa [← h] at hm⟩
      have hs2 : i.1 ≠ 2 + s.1 * B + (4 * m + S + 1) := fun h ↦ hcond ⟨by omega, Or.inr <| by
        have hm := (block_div_mod (m := m) (S := S) (s := s.1)
          (off := 4 * m + S + 1) (by dsimp [spernerBlockSize]; omega)).2; rwa [← h] at hm⟩
      simp [hs1, hs2]
  rw [hbias]; simp_rw [hwt]; rw [Finset.sum_comm]
  have hsum_s : ∀ s : Fin 49,
      (∑ i : Fin (spernerPlayerCount m S),
        ((if i.1 = 2 + s.1 * B + (4 * m + S) then -(3 / 49 : ℚ) else 0) * p i +
         (if i.1 = 2 + s.1 * B + (4 * m + S + 1) then -(3 / 49 : ℚ) else 0) * p i)) =
      -(3 / 49 : ℚ) * p ⟨2 + s.1 * B + (4 * m + S),
          block_idx_lt s.2 (by dsimp [spernerBlockSize]; omega)⟩ +
      -(3 / 49 : ℚ) * p ⟨2 + s.1 * B + (4 * m + S + 1),
          block_idx_lt s.2 (by dsimp [spernerBlockSize]; omega)⟩ := fun s ↦ by
    rw [Finset.sum_add_distrib,
      sum_ite_fin p _ (block_idx_lt s.2 (by dsimp [spernerBlockSize]; omega)),
      sum_ite_fin p _ (block_idx_lt s.2 (by dsimp [spernerBlockSize]; omega))]
  simp_rw [hsum_s]; rw [Finset.mul_sum]
  rw [show (2 : ℚ) = ∑ _s : Fin 49, (2 / 49 : ℚ) by simp; ring, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; ring

/-- Exact Right-player advantage formula for the `y`-coordinate player `1`. -/
theorem advR_one {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (p : Fin (spernerPlayerCount m S) → ℚ) :
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨1, by dsimp [spernerPlayerCount]; omega⟩ =
      -(1 / 49 : ℚ) * ∑ s : Fin 49,
        (3 * p ⟨2 + s.1 * spernerBlockSize m S + (4 * m + S + 1),
                block_idx_lt s.2 (by dsimp [spernerBlockSize]; omega)⟩ - 1) := by
  rw [BipartitePolymatrixGame.advR_def]; set B := spernerBlockSize m S
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hbias : (spernerPolymatrixGame m S gateCode out1 out2).biasR
      ⟨1, by dsimp [spernerPlayerCount]; omega⟩ = 1 := by
    dsimp only [spernerPolymatrixGame, biasRInt, spernerScale, spernerScaleInt]
    simp only [one_ne_zero, ↓reduceIte]; push_cast; field_simp [hP]
  have hwt : ∀ i : Fin (spernerPlayerCount m S),
      (spernerPolymatrixGame m S gateCode out1 out2).weightR
        ⟨1, by dsimp [spernerPlayerCount]; omega⟩ i * p i =
      ∑ s : Fin 49,
        (if i.1 = 2 + s.1 * B + (4 * m + S + 1) then -(3 / 49 : ℚ) else 0) * p i := by
    intro i; dsimp only [spernerPolymatrixGame, weightRInt, spernerScale, spernerScaleInt]
    simp only [one_ne_zero, ↓reduceIte]
    change ((if 2 ≤ i.1 ∧ (i.1 - 2) % B = 4 * m + S + 1
        then -6 * spernerScalePow m else 0 : ℤ) : ℚ) /
        ((98 * spernerScalePow m : ℤ) : ℚ) * p i = _
    have hcoeff : ((-6 * spernerScalePow m : ℤ) : ℚ) / ((98 * spernerScalePow m : ℤ) : ℚ) =
        -(3 / 49 : ℚ) := by push_cast; field_simp [hP]; ring
    by_cases hcond : 2 ≤ i.1 ∧ (i.1 - 2) % B = 4 * m + S + 1
    · simp only [hcond, and_self, ↓reduceIte, hcoeff]
      set s₀ := (i.1 - 2) / B
      have hs₀ : s₀ < 49 := Nat.div_lt_of_lt_mul (by
        have := i.2; dsimp only [spernerPlayerCount] at this; omega)
      rw [Finset.sum_eq_single ⟨s₀, hs₀⟩]
      · have heq : i.1 = 2 + s₀ * B + (4 * m + S + 1) := by
          have := Nat.div_add_mod (i.1 - 2) B; rw [Nat.mul_comm] at this
          have := hcond.1; have := hcond.2; dsimp only [s₀]; omega
        simp only [heq, ↓reduceIte]
      · intro s _ hsne
        have hs2 : i.1 ≠ 2 + s.1 * B + (4 * m + S + 1) := fun h ↦ hsne <| Fin.ext <| by
          have hd := (block_div_mod (m := m) (S := S) (s := s.1)
            (off := 4 * m + S + 1) (by dsimp [spernerBlockSize]; omega)).1
          rw [← h] at hd; exact hd.symm
        simp [hs2]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp only [hcond, ↓reduceIte, Int.cast_zero, zero_div, zero_mul]
      symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hs2 : i.1 ≠ 2 + s.1 * B + (4 * m + S + 1) := fun h ↦ hcond ⟨by omega, by
        have hm := (block_div_mod (m := m) (S := S) (s := s.1)
          (off := 4 * m + S + 1) (by dsimp [spernerBlockSize]; omega)).2; rwa [← h] at hm⟩
      simp [hs2]
  rw [hbias]; simp_rw [hwt]; rw [Finset.sum_comm]
  have hsum_s : ∀ s : Fin 49,
      (∑ i : Fin (spernerPlayerCount m S),
        (if i.1 = 2 + s.1 * B + (4 * m + S + 1) then -(3 / 49 : ℚ) else 0) * p i) =
      -(3 / 49 : ℚ) * p ⟨2 + s.1 * B + (4 * m + S + 1),
          block_idx_lt s.2 (by dsimp [spernerBlockSize]; omega)⟩ := fun s ↦
    sum_ite_fin p _ (block_idx_lt s.2 (by dsimp [spernerBlockSize]; omega)) _
  simp_rw [hsum_s]; rw [Finset.mul_sum]
  rw [show (1 : ℚ) = ∑ _s : Fin 49, (1 / 49 : ℚ) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; ring

/-- Exact Right-player advantage formula for `r_x` bit `0`. -/
theorem advR_rx0 {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (hm : 1 ≤ m) (p : Fin (spernerPlayerCount m S) → ℚ) {s : ℕ} (hs : s < 49) :
    let base := 2 + s * spernerBlockSize m S
    let h := spernerStepH m
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨base, by simpa only [add_zero] using
        block_idx_lt hs (off := 0) (by dsimp [spernerBlockSize]; omega)⟩ =
      p ⟨base, by simpa only [add_zero] using
        block_idx_lt hs (off := 0) (by dsimp [spernerBlockSize]; omega)⟩ -
        ((1 - 7 * h) * p ⟨0, by dsimp [spernerPlayerCount]; omega⟩ +
          ((s / 7 : ℕ) + 1 / 2 : ℚ) * h) := by
  dsimp only; rw [BipartitePolymatrixGame.advR_def]
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hdm := block_div_mod (m := m) (S := S) (s := s) (off := 0)
    (by dsimp [spernerBlockSize]; omega)
  simp only [add_zero] at hdm
  dsimp only [spernerPolymatrixGame, biasRInt, weightRInt, spernerScale, spernerScaleInt,
    spernerStepH]
  have hne0 : ¬(2 + s * spernerBlockSize m S = 0) := (by omega)
  have hne1 : ¬(2 + s * spernerBlockSize m S = 1) := (by omega)
  simp only [hne0, hne1, hdm.1, hdm.2, ↓reduceIte]
  have hsplit : ∀ i : Fin (spernerPlayerCount m S),
      (((if i.1 = 2 + s * spernerBlockSize m S then 98 * spernerScalePow m else 0) +
        (if i.1 = 0 then 686 - 98 * spernerScalePow m else 0) : ℤ) : ℚ) /
          ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
      (if i.1 = 2 + s * spernerBlockSize m S then (1 : ℚ) else 0) * p i +
      (if i.1 = 0 then (686 - 98 * (spernerScalePow m : ℚ)) /
        (98 * (spernerScalePow m : ℚ)) else 0) * p i := fun i ↦ by
    push_cast; split_ifs <;> field_simp [hP] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib,
    sum_ite_fin p (2 + s * spernerBlockSize m S)
      (by simpa only [add_zero] using
        block_idx_lt hs (off := 0) (by dsimp [spernerBlockSize]; omega)),
    sum_ite_fin p 0 (by dsimp [spernerPlayerCount]; omega)]
  have hdiv : (((s : ℤ) / 7 : ℤ) : ℚ) = ((s / 7 : ℕ) : ℚ) := by norm_cast
  push_cast; rw [hdiv]; field_simp [hP]; ring

/-- Exact Right-player advantage formula for `r_y` bit `0`. -/
theorem advR_ry0 {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (hm : 1 ≤ m) (p : Fin (spernerPlayerCount m S) → ℚ) {s : ℕ} (hs : s < 49) :
    let base := 2 + s * spernerBlockSize m S
    let h := spernerStepH m
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨base + 2 * m, block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ =
      p ⟨base + 2 * m, block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ -
        ((1 - 7 * h) * p ⟨1, by dsimp [spernerPlayerCount]; omega⟩ +
          ((s % 7 : ℕ) + 1 / 2 : ℚ) * h) := by
  dsimp only; rw [BipartitePolymatrixGame.advR_def]
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hdm := block_div_mod (m := m) (S := S) (s := s) (off := 2 * m)
    (by dsimp [spernerBlockSize]; omega)
  dsimp only [spernerPolymatrixGame, biasRInt, weightRInt, spernerScale, spernerScaleInt,
    spernerStepH]
  have hne0 : ¬(2 + s * spernerBlockSize m S + 2 * m = 0) := (by omega)
  have hne1 : ¬(2 + s * spernerBlockSize m S + 2 * m = 1) := (by omega)
  have h0 : ¬(2 * m = 0) := (by omega); have h1 : ¬(2 * m < m) := (by omega)
  have h2 : ¬(2 * m < 2 * m) := (by omega)
  simp only [hne0, hne1, hdm.1, hdm.2, h0, h1, h2, ↓reduceIte]
  have hsplit : ∀ i : Fin (spernerPlayerCount m S),
      (((if i.1 = 2 + s * spernerBlockSize m S + 2 * m then 98 * spernerScalePow m else 0) +
        (if i.1 = 1 then 686 - 98 * spernerScalePow m else 0) : ℤ) : ℚ) /
          ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
      (if i.1 = 2 + s * spernerBlockSize m S + 2 * m then (1 : ℚ) else 0) * p i +
      (if i.1 = 1 then (686 - 98 * (spernerScalePow m : ℚ)) /
        (98 * (spernerScalePow m : ℚ)) else 0) * p i := fun i ↦ by
    push_cast; split_ifs <;> field_simp [hP] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib,
    sum_ite_fin p (2 + s * spernerBlockSize m S + 2 * m)
      (block_idx_lt hs (by dsimp [spernerBlockSize]; omega)),
    sum_ite_fin p 1 (by dsimp [spernerPlayerCount]; omega)]
  have hmod : (((s : ℤ) % 7 : ℤ) : ℚ) = ((s % 7 : ℕ) : ℚ) := by norm_cast
  push_cast; rw [hmod]; field_simp [hP]; ring

/-- Exact Right-player advantage formula for `r_x` bit `k + 1`. -/
theorem advR_rx_step {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (p : Fin (spernerPlayerCount m S) → ℚ) {s k : ℕ} (hs : s < 49) (hk : k + 1 < m) :
    let base := 2 + s * spernerBlockSize m S
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨base + (k + 1), block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ =
      p ⟨base + (k + 1), block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ -
        (2 * p ⟨base + k, block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ -
         p ⟨base + m + k, by
            rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩) := by
  dsimp only; rw [BipartitePolymatrixGame.advR_def]
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hdm := block_div_mod (m := m) (S := S) (s := s) (off := k + 1)
    (by dsimp [spernerBlockSize]; omega)
  dsimp only [spernerPolymatrixGame, biasRInt, weightRInt, spernerScale, spernerScaleInt]
  have hne0 : ¬(2 + s * spernerBlockSize m S + (k + 1) = 0) := (by omega)
  have hne1 : ¬(2 + s * spernerBlockSize m S + (k + 1) = 1) := (by omega)
  have hk0 : ¬(k + 1 = 0) := (by omega)
  simp only [hne0, hne1, hdm.1, hdm.2, hk0, hk, ↓reduceIte, Int.cast_zero, zero_div, zero_add]
  have hsplit : ∀ i : Fin (spernerPlayerCount m S),
      (((if i.1 = 2 + s * spernerBlockSize m S + (k + 1) then 98 * spernerScalePow m else 0) +
        (if i.1 = 2 + s * spernerBlockSize m S + (k + 1) - 1 then -196 * spernerScalePow m else 0) +
        (if i.1 = 2 + s * spernerBlockSize m S + m + (k + 1) - 1 then 98 * spernerScalePow m else 0)
        : ℤ) : ℚ) / ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
      (if i.1 = 2 + s * spernerBlockSize m S + (k + 1) then (1 : ℚ) else 0) * p i +
      (if i.1 = 2 + s * spernerBlockSize m S + k then (-2 : ℚ) else 0) * p i +
      (if i.1 = 2 + s * spernerBlockSize m S + m + k then (1 : ℚ) else 0) * p i := fun i ↦ by
    rw [show 2 + s * spernerBlockSize m S + (k + 1) - 1 = 2 + s * spernerBlockSize m S + k by
          omega,
        show 2 + s * spernerBlockSize m S + m + (k + 1) - 1 =
          2 + s * spernerBlockSize m S + m + k by omega]
    push_cast; split_ifs <;> field_simp [hP] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib,
    sum_ite_fin p (2 + s * spernerBlockSize m S + (k + 1))
      (block_idx_lt hs (by dsimp [spernerBlockSize]; omega)),
    sum_ite_fin p (2 + s * spernerBlockSize m S + k)
      (block_idx_lt hs (by dsimp [spernerBlockSize]; omega)),
    sum_ite_fin p (2 + s * spernerBlockSize m S + m + k)
      (by rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega))]
  ring

/-- Exact Right-player advantage formula for `r_y` bit `k + 1`. -/
theorem advR_ry_step {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (p : Fin (spernerPlayerCount m S) → ℚ) {s k : ℕ} (hs : s < 49) (hk : k + 1 < m) :
    let base := 2 + s * spernerBlockSize m S
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨base + 2 * m + (k + 1), by
        rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ =
      p ⟨base + 2 * m + (k + 1), by
          rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ -
        (2 * p ⟨base + 2 * m + k, by
            rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ -
         p ⟨base + 3 * m + k, by
            rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩) := by
  dsimp only
  rw [show (⟨2 + s * spernerBlockSize m S + 2 * m + (k + 1), by
      rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ :
      Fin (spernerPlayerCount m S)) =
    ⟨2 + s * spernerBlockSize m S + (2 * m + (k + 1)),
      block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ from Fin.ext (Nat.add_assoc _ _ _)]
  rw [BipartitePolymatrixGame.advR_def]
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hdm := block_div_mod (m := m) (S := S) (s := s) (off := 2 * m + (k + 1))
    (by dsimp [spernerBlockSize]; omega)
  dsimp only [spernerPolymatrixGame, biasRInt, weightRInt, spernerScale, spernerScaleInt]
  have hne0 : ¬(2 + s * spernerBlockSize m S + (2 * m + (k + 1)) = 0) := (by omega)
  have hne1 : ¬(2 + s * spernerBlockSize m S + (2 * m + (k + 1)) = 1) := (by omega)
  have h0 : ¬(2 * m + (k + 1) = 0) := (by omega); have h1 : ¬(2 * m + (k + 1) < m) := (by omega)
  have h2 : ¬(2 * m + (k + 1) < 2 * m) := (by omega)
  have h3 : ¬(2 * m + (k + 1) = 2 * m) := (by omega)
  have h4 : 2 * m + (k + 1) < 3 * m := (by omega)
  simp only [hne0, hne1, hdm.1, hdm.2, h0, h1, h2, h3, h4, ↓reduceIte, Int.cast_zero, zero_div,
    zero_add]
  have hsplit : ∀ i : Fin (spernerPlayerCount m S),
      (((if i.1 = 2 + s * spernerBlockSize m S + (2 * m + (k + 1))
          then 98 * spernerScalePow m else 0) +
        (if i.1 = 2 + s * spernerBlockSize m S + (2 * m + (k + 1)) - 1
          then -196 * spernerScalePow m else 0) +
        (if i.1 = 2 + s * spernerBlockSize m S + m + (2 * m + (k + 1)) - 1
          then 98 * spernerScalePow m else 0) : ℤ) : ℚ) /
          ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
      (if i.1 = 2 + s * spernerBlockSize m S + (2 * m + (k + 1)) then (1 : ℚ) else 0) * p i +
      (if i.1 = 2 + s * spernerBlockSize m S + 2 * m + k then (-2 : ℚ) else 0) * p i +
      (if i.1 = 2 + s * spernerBlockSize m S + 3 * m + k then (1 : ℚ) else 0) * p i := fun i ↦ by
    rw [show 2 + s * spernerBlockSize m S + (2 * m + (k + 1)) - 1 =
          2 + s * spernerBlockSize m S + 2 * m + k by omega,
        show 2 + s * spernerBlockSize m S + m + (2 * m + (k + 1)) - 1 =
          2 + s * spernerBlockSize m S + 3 * m + k by omega]
    push_cast; split_ifs <;> field_simp [hP] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib,
    sum_ite_fin p (2 + s * spernerBlockSize m S + (2 * m + (k + 1)))
      (block_idx_lt hs (by dsimp [spernerBlockSize]; omega)),
    sum_ite_fin p (2 + s * spernerBlockSize m S + 2 * m + k)
      (by rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)),
    sum_ite_fin p (2 + s * spernerBlockSize m S + 3 * m + k)
      (by rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega))]
  ring

/-- Exact Right-player advantage formula for `b_x` bit `k`. -/
theorem advR_bx {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (p : Fin (spernerPlayerCount m S) → ℚ) {s k : ℕ} (hs : s < 49) (hk : k < m) :
    let base := 2 + s * spernerBlockSize m S
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨base + m + k, by
        rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ =
      p ⟨base + k, block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ - 1 / 2 := by
  dsimp only
  rw [show (⟨2 + s * spernerBlockSize m S + m + k, by
      rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ :
      Fin (spernerPlayerCount m S)) =
    ⟨2 + s * spernerBlockSize m S + (m + k),
      block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ from Fin.ext (Nat.add_assoc _ _ _)]
  rw [BipartitePolymatrixGame.advR_def]
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hdm := block_div_mod (m := m) (S := S) (s := s) (off := m + k)
    (by dsimp [spernerBlockSize]; omega)
  dsimp only [spernerPolymatrixGame, biasRInt, weightRInt, spernerScale, spernerScaleInt]
  have hne0 : ¬(2 + s * spernerBlockSize m S + (m + k) = 0) := (by omega)
  have hne1 : ¬(2 + s * spernerBlockSize m S + (m + k) = 1) := (by omega)
  have h0 : ¬(m + k = 0) := (by omega); have h1 : ¬(m + k < m) := (by omega)
  have h2 : m + k < 2 * m := (by omega)
  simp only [hne0, hne1, hdm.1, hdm.2, h0, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  simp_rw [show ∀ i : Fin (spernerPlayerCount m S),
      ((if i.1 = 2 + s * spernerBlockSize m S + k then 98 * spernerScalePow m else 0 : ℤ) : ℚ) /
          ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
      (if i.1 = 2 + s * spernerBlockSize m S + k then (1 : ℚ) else 0) * p i from fun i ↦ by
    push_cast; split_ifs <;> [field_simp [hP]; simp],
    sum_ite_fin p (2 + s * spernerBlockSize m S + k)
      (block_idx_lt hs (by dsimp [spernerBlockSize]; omega))]
  push_cast; field_simp [hP]; ring

/-- Exact Right-player advantage formula for `b_y` bit `k`. -/
theorem advR_by {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (p : Fin (spernerPlayerCount m S) → ℚ) {s k : ℕ} (hs : s < 49) (hk : k < m) :
    let base := 2 + s * spernerBlockSize m S
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨base + 3 * m + k, by
        rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ =
      p ⟨base + 2 * m + k, by
        rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ -
        1 / 2 := by
  dsimp only
  rw [show (⟨2 + s * spernerBlockSize m S + 3 * m + k, by
      rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ :
      Fin (spernerPlayerCount m S)) =
    ⟨2 + s * spernerBlockSize m S + (3 * m + k),
      block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ from Fin.ext (Nat.add_assoc _ _ _)]
  rw [BipartitePolymatrixGame.advR_def]
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hdm := block_div_mod (m := m) (S := S) (s := s) (off := 3 * m + k)
    (by dsimp [spernerBlockSize]; omega)
  dsimp only [spernerPolymatrixGame, biasRInt, weightRInt, spernerScale, spernerScaleInt]
  have hne0 : ¬(2 + s * spernerBlockSize m S + (3 * m + k) = 0) := (by omega)
  have hne1 : ¬(2 + s * spernerBlockSize m S + (3 * m + k) = 1) := (by omega)
  have h0 : ¬(3 * m + k = 0) := (by omega); have h1 : ¬(3 * m + k < m) := (by omega)
  have h2 : ¬(3 * m + k < 2 * m) := (by omega); have h3 : ¬(3 * m + k = 2 * m) := (by omega)
  have h4 : ¬(3 * m + k < 3 * m) := (by omega); have h5 : 3 * m + k < 4 * m := (by omega)
  simp only [hne0, hne1, hdm.1, hdm.2, h0, h1, h2, h3, h4, h5, ↓reduceIte]
  rw [show 2 + s * spernerBlockSize m S + (3 * m + k - m) =
        2 + s * spernerBlockSize m S + 2 * m + k by omega]
  simp_rw [show ∀ i : Fin (spernerPlayerCount m S),
      ((if i.1 = 2 + s * spernerBlockSize m S + 2 * m + k
          then 98 * spernerScalePow m else 0 : ℤ) : ℚ) /
          ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
      (if i.1 = 2 + s * spernerBlockSize m S + 2 * m + k then (1 : ℚ) else 0) * p i from fun i ↦ by
    push_cast; split_ifs <;> [field_simp [hP]; simp],
    sum_ite_fin p (2 + s * spernerBlockSize m S + 2 * m + k)
      (by rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega))]
  push_cast; field_simp [hP]; ring

/-- Exact Right-player advantage formula for gate player `k`. -/
theorem advR_gate {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (hm : 1 ≤ m) (p : Fin (spernerPlayerCount m S) → ℚ) {s k : ℕ} (hs : s < 49) (hk : k < S) :
    let base := 2 + s * spernerBlockSize m S
    let g := gateCode k
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨base + 4 * m + k, by
        rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ =
      if g.1 = 0 then 1 / 2 - wireValP p s g.2.1
      else if g.1 = 1 then wireValP p s g.2.1 + wireValP p s g.2.2 - 3 / 2
      else wireValP p s g.2.1 + wireValP p s g.2.2 - 1 / 2 := by
  dsimp only
  rw [show (⟨2 + s * spernerBlockSize m S + 4 * m + k, by
      rw [Nat.add_assoc]; exact block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ :
      Fin (spernerPlayerCount m S)) =
    ⟨2 + s * spernerBlockSize m S + (4 * m + k),
      block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ from Fin.ext (Nat.add_assoc _ _ _)]
  rw [BipartitePolymatrixGame.advR_def]
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hdm := block_div_mod (m := m) (S := S) (s := s) (off := 4 * m + k)
    (by dsimp [spernerBlockSize]; omega)
  dsimp only [spernerPolymatrixGame, biasRInt, weightRInt, spernerScale, spernerScaleInt]
  have hne0 : ¬(2 + s * spernerBlockSize m S + (4 * m + k) = 0) := (by omega)
  have hne1 : ¬(2 + s * spernerBlockSize m S + (4 * m + k) = 1) := (by omega)
  have h0 : ¬(4 * m + k = 0) := (by omega); have h1 : ¬(4 * m + k < m) := (by omega)
  have h2 : ¬(4 * m + k < 2 * m) := (by omega); have h3 : ¬(4 * m + k = 2 * m) := (by omega)
  have h4 : ¬(4 * m + k < 3 * m) := (by omega); have h5 : ¬(4 * m + k < 4 * m) := (by omega)
  have h6 : 4 * m + k < 4 * m + S := (by omega)
  simp only [hne0, hne1, hdm.1, hdm.2, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte,
    Nat.add_sub_cancel_left]
  set g := gateCode k
  by_cases hg0 : g.1 = 0
  · simp only [hg0, ↓reduceIte]
    simp_rw [show ∀ i : Fin (spernerPlayerCount m S),
        ((if wirePlayerIdx m S s g.2.1 = some i.1
            then -98 * spernerScalePow m else 0 : ℤ) : ℚ) /
            ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
        (if wirePlayerIdx m S s g.2.1 = some i.1 then (-1 : ℚ) else 0) * p i from fun i ↦ by
      push_cast; split_ifs <;> [field_simp [hP]; simp], sum_wire_opt]
    dsimp only [wireValP]; push_cast; field_simp [hP]; ring
  · simp only [hg0, ↓reduceIte]
    simp_rw [show ∀ i : Fin (spernerPlayerCount m S),
        (((if wirePlayerIdx m S s g.2.1 = some i.1 then 98 * spernerScalePow m else 0) +
          (if wirePlayerIdx m S s g.2.2 = some i.1 then 98 * spernerScalePow m else 0)
            : ℤ) : ℚ) / ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
        (if wirePlayerIdx m S s g.2.1 = some i.1 then (1 : ℚ) else 0) * p i +
        (if wirePlayerIdx m S s g.2.2 = some i.1 then (1 : ℚ) else 0) * p i from fun i ↦ by
      push_cast; split_ifs <;> field_simp [hP] <;> ring, Finset.sum_add_distrib, sum_wire_opt]
    by_cases hg1 : g.1 = 1
    · simp only [hg1, ↓reduceIte]; dsimp only [wireValP]; push_cast; field_simp [hP]; ring
    · simp only [hg1, ↓reduceIte]; dsimp only [wireValP]; push_cast; field_simp [hP]; ring

/-- Exact Right-player advantage formula for color-1 output player. -/
theorem advR_out1 {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (hm : 1 ≤ m) (p : Fin (spernerPlayerCount m S) → ℚ) {s : ℕ} (hs : s < 49) :
    let base := 2 + s * spernerBlockSize m S
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨base + (4 * m + S), block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ =
      wireValP p s out1 - 1 / 2 := by
  dsimp only; rw [BipartitePolymatrixGame.advR_def]
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hdm := block_div_mod (m := m) (S := S) (s := s) (off := 4 * m + S)
    (by dsimp [spernerBlockSize]; omega)
  dsimp only [spernerPolymatrixGame, biasRInt, weightRInt, spernerScale, spernerScaleInt]
  have hne0 : ¬(2 + s * spernerBlockSize m S + (4 * m + S) = 0) := (by omega)
  have hne1 : ¬(2 + s * spernerBlockSize m S + (4 * m + S) = 1) := (by omega)
  have h0 : ¬(4 * m + S = 0) := (by omega); have h1 : ¬(4 * m + S < m) := (by omega)
  have h2 : ¬(4 * m + S < 2 * m) := (by omega); have h3 : ¬(4 * m + S = 2 * m) := (by omega)
  have h4 : ¬(4 * m + S < 3 * m) := (by omega); have h5 : ¬(4 * m + S < 4 * m) := (by omega)
  have h6 : ¬(4 * m + S < 4 * m + S) := (by omega)
  simp only [hne0, hne1, hdm.1, hdm.2, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
  simp_rw [show ∀ i : Fin (spernerPlayerCount m S),
      ((if wirePlayerIdx m S s out1 = some i.1 then 98 * spernerScalePow m else 0 : ℤ) : ℚ) /
          ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
      (if wirePlayerIdx m S s out1 = some i.1 then (1 : ℚ) else 0) * p i from fun i ↦ by
    push_cast; split_ifs <;> [field_simp [hP]; simp], sum_wire_opt]
  dsimp only [wireValP]; push_cast; field_simp [hP]; ring

/-- Exact Right-player advantage formula for color-2 output player. -/
theorem advR_out2 {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (hm : 1 ≤ m) (p : Fin (spernerPlayerCount m S) → ℚ) {s : ℕ} (hs : s < 49) :
    let base := 2 + s * spernerBlockSize m S
    (spernerPolymatrixGame m S gateCode out1 out2).advR p
      ⟨base + (4 * m + S + 1), block_idx_lt hs (by dsimp [spernerBlockSize]; omega)⟩ =
      wireValP p s out2 - 1 / 2 := by
  dsimp only; rw [BipartitePolymatrixGame.advR_def]
  have hP : (spernerScalePow m : ℚ) ≠ 0 := (spernerScalePow_pos m).ne'
  have hdm := block_div_mod (m := m) (S := S) (s := s) (off := 4 * m + S + 1)
    (by dsimp [spernerBlockSize]; omega)
  dsimp only [spernerPolymatrixGame, biasRInt, weightRInt, spernerScale, spernerScaleInt]
  have hne0 : ¬(2 + s * spernerBlockSize m S + (4 * m + S + 1) = 0) := (by omega)
  have hne1 : ¬(2 + s * spernerBlockSize m S + (4 * m + S + 1) = 1) := (by omega)
  have h0 : ¬(4 * m + S + 1 = 0) := (by omega); have h1 : ¬(4 * m + S + 1 < m) := (by omega)
  have h2 : ¬(4 * m + S + 1 < 2 * m) := (by omega); have h3 : ¬(4 * m + S + 1 = 2 * m) := (by omega)
  have h4 : ¬(4 * m + S + 1 < 3 * m) := (by omega); have h5 : ¬(4 * m + S + 1 < 4 * m) := (by omega)
  have h6 : ¬(4 * m + S + 1 < 4 * m + S) := (by omega)
  have h7 : ¬(4 * m + S + 1 = 4 * m + S) := (by omega)
  simp only [hne0, hne1, hdm.1, hdm.2, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
  simp_rw [show ∀ i : Fin (spernerPlayerCount m S),
      ((if wirePlayerIdx m S s out2 = some i.1 then 98 * spernerScalePow m else 0 : ℤ) : ℚ) /
          ((98 * spernerScalePow m : ℤ) : ℚ) * p i =
      (if wirePlayerIdx m S s out2 = some i.1 then (1 : ℚ) else 0) * p i from fun i ↦ by
    push_cast; split_ifs <;> [field_simp [hP]; simp], sum_wire_opt]
  dsimp only [wireValP]; push_cast; field_simp [hP]; ring

end PaperLib.Optimization.GameTheory.BimatrixPPAD

end
