module

public import PaperLib.Optimization.GameTheory.BimatrixPPAD.SpernerFinalBlock

/-!
# Explicit De Morgan Boolean Circuit for the 2D Signed-Bank Sperner Coloring

This module constructs, for every `I : Computability.EndOfTheLineInstance` with vertex dimension
`n = I.dim` and grid bit-width `m = n + 5`, an explicit straight-line De Morgan Boolean circuit
`spernerCircuit I : Computability.MultiCircuit (2 * m) 2` computing the two indicator bits
`(graphColor (2 ^ n) P S (2 ^ m - 1) (x, y) = 1, graphColor ... = 2)` from the `2 * m` LSB-first
coordinate bits of `(x, y) ∈ {0, ..., 2 ^ m - 1} ^ 2`.

Every gate of `spernerCircuit I` is given by a pure closed-form natural-number arithmetic formula
`spernerGateCodeRaw` / `spernerGateCode I k : ℕ × ℕ × ℕ` over the wire/gate encoding of
`PaperLib.Computability.Complexity.PPAD`, enabling a direct polynomial-time reduction.

## Main declarations

- `spernerSize`, `spernerGateCodeRaw`, `spernerGateCode`, `spernerOut1`, `spernerOut2`:
  closed-form gate count, gate-code formula, and output wire codes.
- `spernerCircuit`: `Computability.MultiCircuit (2 * (I.dim + 5)) 2`.
- `spernerCircuit`: `Computability.MultiCircuit (2 * (I.dim + 5)) 2` and block lemmas.

## References

- X. Chen, X. Deng, and S.-H. Teng, *Settling the complexity of computing two-player Nash
  equilibria*, Journal of the ACM 56(3), 2009, Article 14, doi:10.1145/1516512.1516516.
-/

public section

namespace PaperLib.Optimization.GameTheory.BimatrixPPAD

open _root_.Computability

/-! ### Closed-Form Block Gate Generators -/

/-- Base wire code of gate `0` in a circuit with `2 * (n + 5)` inputs. -/
def spernerW0 (n : ℕ) : ℕ := 2 * n + 12

/-- Gate `r < 6 * n` of an `n`-bit modulo-`2 ^ n` decrementer with contiguous input wires
`inBase + i` (`i < n`), placed at gate base `base` (with `W0 = spernerW0 n`).
Output bits are placed contiguously at wire codes `W0 + base + 5 * n + i`. -/
def decOneGate (n base inBase r : ℕ) : ℕ × ℕ × ℕ :=
  let w0 := spernerW0 n
  if r < 5 * n then
    let i := r / 5
    let j := r % 5
    let ai := inBase + i
    let bi := if i = 0 then 1 else w0 + base + 5 * (i - 1) + 3
    if j = 0 then (0, ai, 0)
    else if j = 1 then (0, bi, 0)
    else if j = 2 then (1, ai, w0 + base + 5 * i + 1)
    else if j = 3 then (1, w0 + base + 5 * i + 0, bi)
    else (2, w0 + base + 5 * i + 2, w0 + base + 5 * i + 3)
  else
    let i := r - 5 * n
    let oi := w0 + base + 5 * i + 4
    (2, oi, oi)

/-- Relocates a wire code `w` from an `n`-input subcircuit into the enclosing Sperner circuit at
gate base `base`, mapping input `i` to `inWire i`. -/
def relocSubWire (n base : ℕ) (inWire : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w = 0 then 0
  else if w = 1 then 1
  else if w < 2 + n then inWire (w - 2)
  else spernerW0 n + base + (w - (2 + n))

/-- Relocates a gate triple `(op, a, b)` from an `n`-input subcircuit. -/
def relocSubGate (n base : ℕ) (inWire : ℕ → ℕ) (g : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (g.1, relocSubWire n base inWire g.2.1, relocSubWire n base inWire g.2.2)

/-- Gate `r < sz + n` of a relocated `n`-input `n`-output subcircuit of size `sz` with gate table
`subG` and output wire table `subO`, followed by `n` contiguous identity output buffers at wire
codes `spernerW0 n + base + sz + i`. -/
def copyCircGate (n sz base : ℕ) (inWire : ℕ → ℕ)
    (subG : ℕ → ℕ × ℕ × ℕ) (subO : ℕ → ℕ) (r : ℕ) : ℕ × ℕ × ℕ :=
  if r < sz then
    relocSubGate n base inWire (subG r)
  else
    let o := relocSubWire n base inWire (subO (r - sz))
    (2, o, o)

/-- Gate `r < 2 * n` of an `n`-bit all-zero tester on contiguous wires `aBase + i`.
Result wire is `spernerW0 n + base + 2 * n - 1` (for `n ≥ 1`). -/
def allZeroGate (n base aBase r : ℕ) : ℕ × ℕ × ℕ :=
  let w0 := spernerW0 n
  let i := r / 2
  if r % 2 = 0 then (0, aBase + i, 0)
  else if i = 0 then (2, w0 + base + 0, w0 + base + 0)
  else (1, w0 + base + 2 * (i - 1) + 1, w0 + base + 2 * i)

/-- Gate `r < n` of an `n`-bit all-ones tester on contiguous wires `aBase + i`.
Result wire is `spernerW0 n + base + n - 1` (for `n ≥ 1`). -/
def allOneGate (n base aBase r : ℕ) : ℕ × ℕ × ℕ :=
  let w0 := spernerW0 n
  if r = 0 then (2, aBase, aBase)
  else (1, w0 + base + (r - 1), aBase + r)

/-- Gate `r < 6 * n` of an `n`-bit equality comparator on contiguous wires `aBase + i`, `bBase + i`.
Result wire is `spernerW0 n + base + 6 * n - 1` (for `n ≥ 1`). -/
def eqVecGate (n base aBase bBase r : ℕ) : ℕ × ℕ × ℕ :=
  let w0 := spernerW0 n
  let i := r / 6
  let j := r % 6
  let ai := aBase + i
  let bi := bBase + i
  if j = 0 then (0, ai, 0)
  else if j = 1 then (0, bi, 0)
  else if j = 2 then (1, ai, bi)
  else if j = 3 then (1, w0 + base + 6 * i + 0, w0 + base + 6 * i + 1)
  else if j = 4 then (2, w0 + base + 6 * i + 2, w0 + base + 6 * i + 3)
  else if i = 0 then (2, w0 + base + 4, w0 + base + 4)
  else (1, w0 + base + 6 * (i - 1) + 5, w0 + base + 6 * i + 4)

/-- Gate `r < 5 * n` of an `n`-bit unsigned strict less-than comparator (`a < b`) on contiguous
wires `aBase + i`, `bBase + i`. Result wire is `spernerW0 n + base + 5 * n - 1` (for `n ≥ 1`). -/
def ltVecGate (n base aBase bBase r : ℕ) : ℕ × ℕ × ℕ :=
  let w0 := spernerW0 n
  let i := r / 5
  let j := r % 5
  let ai := aBase + i
  let bi := bBase + i
  let prev := if i = 0 then 0 else w0 + base + 5 * (i - 1) + 4
  if j = 0 then (0, ai, 0)
  else if j = 1 then (1, w0 + base + 5 * i + 0, bi)
  else if j = 2 then (2, w0 + base + 5 * i + 0, bi)
  else if j = 3 then (1, w0 + base + 5 * i + 2, prev)
  else (2, w0 + base + 5 * i + 1, w0 + base + 5 * i + 3)

/-! ### Global Layout and Closed-Form `spernerGateCodeRaw` -/

/-- Total gate count of `spernerCircuit I` for `n = I.dim`, `s = I.succCircuit.size`,
`p = I.predCircuit.size`. -/
def spernerSize (n s p : ℕ) : ℕ := 98 * n + 3 * s + 3 * p + finalGateCount

/-- Wire code of the `j`-th flag (`0 ≤ j < 30`) fed into the constant-size final block. -/
def spernerFlagWire (n s p j : ℕ) : ℕ :=
  let w0 := spernerW0 n
  let bCmp := 18 * n + 3 * s + 3 * p
  if j < 4 then 2 + j
  else if j < 8 then n + 7 + (j - 4)
  else if j = 8 then n + 6
  else if j = 9 then 2 * n + 11
  else if j = 10 then w0 + bCmp + 2 * n - 1
  else if j = 11 then w0 + bCmp + 4 * n - 1
  else if j = 12 then w0 + bCmp + 6 * n - 1
  else if j = 13 then w0 + bCmp + 8 * n - 1
  else if j = 14 then w0 + bCmp + 10 * n - 1
  else if j = 15 then w0 + bCmp + 12 * n - 1
  else if j = 16 then w0 + bCmp + 13 * n - 1
  else if j = 17 then w0 + bCmp + 14 * n - 1
  else if j = 18 then w0 + bCmp + 20 * n - 1
  else if j = 19 then w0 + bCmp + 26 * n - 1
  else if j = 20 then w0 + bCmp + 32 * n - 1
  else if j = 21 then w0 + bCmp + 38 * n - 1
  else if j = 22 then w0 + bCmp + 44 * n - 1
  else if j = 23 then w0 + bCmp + 50 * n - 1
  else if j = 24 then w0 + bCmp + 55 * n - 1
  else if j = 25 then w0 + bCmp + 60 * n - 1
  else if j = 26 then w0 + bCmp + 65 * n - 1
  else if j = 27 then w0 + bCmp + 70 * n - 1
  else if j = 28 then w0 + bCmp + 75 * n - 1
  else w0 + bCmp + 80 * n - 1

/-- Relocates a wire code `w` from the 30-input final circuit `finalGateList` into the enclosing
Sperner circuit. -/
def relocFinalWire (n s p w : ℕ) : ℕ :=
  let w0 := spernerW0 n
  let bFinal := 98 * n + 3 * s + 3 * p
  if w = 0 then 0
  else if w = 1 then 1
  else if w < 32 then spernerFlagWire n s p (w - 2)
  else w0 + bFinal + (w - 32)

/-- Gate `r < 80 * n` of Block 8 (the 20 `n`-bit vector comparisons). -/
def spernerCmpGate (n s p r : ℕ) : ℕ × ℕ × ℕ :=
  let w0 := spernerW0 n
  let wXLo := 6
  let wYLo := n + 11
  let wX := w0 + 5 * n
  let wY := w0 + 11 * n
  let wS0 := w0 + 12 * n + s
  let wPS0 := w0 + 13 * n + s + p
  let wSY := w0 + 14 * n + 2 * s + p
  let wPSY := w0 + 15 * n + 2 * s + 2 * p
  let wPX := w0 + 16 * n + 2 * s + 3 * p
  let wSPX := w0 + 17 * n + 3 * s + 3 * p
  let bCmp := 18 * n + 3 * s + 3 * p
  if r < 2 * n then allZeroGate n bCmp wXLo r
  else if r < 4 * n then allZeroGate n (bCmp + 2 * n) wYLo (r - 2 * n)
  else if r < 6 * n then allZeroGate n (bCmp + 4 * n) wX (r - 4 * n)
  else if r < 8 * n then allZeroGate n (bCmp + 6 * n) wS0 (r - 6 * n)
  else if r < 10 * n then allZeroGate n (bCmp + 8 * n) wPS0 (r - 8 * n)
  else if r < 12 * n then allZeroGate n (bCmp + 10 * n) wSY (r - 10 * n)
  else if r < 13 * n then allOneGate n (bCmp + 12 * n) wXLo (r - 12 * n)
  else if r < 14 * n then allOneGate n (bCmp + 13 * n) wYLo (r - 13 * n)
  else if r < 20 * n then eqVecGate n (bCmp + 14 * n) wSY wY (r - 14 * n)
  else if r < 26 * n then eqVecGate n (bCmp + 20 * n) wPSY wY (r - 20 * n)
  else if r < 32 * n then eqVecGate n (bCmp + 26 * n) wPX wX (r - 26 * n)
  else if r < 38 * n then eqVecGate n (bCmp + 32 * n) wSPX wX (r - 32 * n)
  else if r < 44 * n then eqVecGate n (bCmp + 38 * n) wX wY (r - 38 * n)
  else if r < 50 * n then eqVecGate n (bCmp + 44 * n) wSY wX (r - 44 * n)
  else if r < 55 * n then ltVecGate n (bCmp + 50 * n) wY wX (r - 50 * n)
  else if r < 60 * n then ltVecGate n (bCmp + 55 * n) wX wSY (r - 55 * n)
  else if r < 65 * n then ltVecGate n (bCmp + 60 * n) wSY wX (r - 60 * n)
  else if r < 70 * n then ltVecGate n (bCmp + 65 * n) wX wPX (r - 65 * n)
  else if r < 75 * n then ltVecGate n (bCmp + 70 * n) wPX wY (r - 70 * n)
  else ltVecGate n (bCmp + 75 * n) wY wPX (r - 75 * n)

/-- Pure closed-form gate code `(op, a, b)` at gate index `k < spernerSize n s p`, parameterized
only by natural-number callbacks for the successor and predecessor circuit gates/outputs. -/
def spernerGateCodeRaw (n s p : ℕ)
    (succG : ℕ → ℕ × ℕ × ℕ) (succO : ℕ → ℕ)
    (predG : ℕ → ℕ × ℕ × ℕ) (predO : ℕ → ℕ) (k : ℕ) : ℕ × ℕ × ℕ :=
  let w0 := spernerW0 n
  let wX := w0 + 5 * n
  let wY := w0 + 11 * n
  let bS0 := 12 * n
  let bPS0 := 13 * n + s
  let bSY := 14 * n + s + p
  let bPSY := 15 * n + 2 * s + p
  let bPX := 16 * n + 2 * s + 2 * p
  let bSPX := 17 * n + 2 * s + 3 * p
  let bCmp := 18 * n + 3 * s + 3 * p
  let bFinal := 98 * n + 3 * s + 3 * p
  if k < 6 * n then
    decOneGate n 0 6 k
  else if k < 12 * n then
    decOneGate n (6 * n) (n + 11) (k - 6 * n)
  else if k < bPS0 then
    copyCircGate n s bS0 (fun _ ↦ 0) succG succO (k - bS0)
  else if k < bSY then
    copyCircGate n p bPS0 (fun i ↦ w0 + bS0 + s + i) predG predO (k - bPS0)
  else if k < bPSY then
    copyCircGate n s bSY (fun i ↦ wY + i) succG succO (k - bSY)
  else if k < bPX then
    copyCircGate n p bPSY (fun i ↦ w0 + bSY + s + i) predG predO (k - bPSY)
  else if k < bSPX then
    copyCircGate n p bPX (fun i ↦ wX + i) predG predO (k - bPX)
  else if k < bCmp then
    copyCircGate n s bSPX (fun i ↦ w0 + bPX + p + i) succG succO (k - bSPX)
  else if k < bFinal then
    spernerCmpGate n s p (k - bCmp)
  else
    let g := finalGateList.getD (k - bFinal) (0, 0, 0)
    (g.1, relocFinalWire n s p g.2.1, relocFinalWire n s p g.2.2)

/-- Gate code `(op, a, b)` of gate `k` in `spernerCircuit I`. -/
def spernerGateCode (I : EndOfTheLineInstance) (k : ℕ) : ℕ × ℕ × ℕ :=
  spernerGateCodeRaw I.dim I.succCircuit.size I.predCircuit.size
    (fun r ↦ if hr : r < I.succCircuit.size then encodeGateCode (I.succCircuit.gates ⟨r, hr⟩)
      else (0, 0, 0))
    (fun i ↦ if hi : i < I.dim then encodeWireNat (I.succCircuit.outputs ⟨i, hi⟩) else 0)
    (fun r ↦ if hr : r < I.predCircuit.size then encodeGateCode (I.predCircuit.gates ⟨r, hr⟩)
      else (0, 0, 0))
    (fun i ↦ if hi : i < I.dim then encodeWireNat (I.predCircuit.outputs ⟨i, hi⟩) else 0)
    k

/-- Wire code of output 0 (`color = 1`) of `spernerCircuit I`. -/
def spernerOut1 (n s p : ℕ) : ℕ := relocFinalWire n s p finalOut1

/-- Wire code of output 1 (`color = 2`) of `spernerCircuit I`. -/
def spernerOut2 (n s p : ℕ) : ℕ := relocFinalWire n s p finalOut2

/-! ### Well-Formedness of `spernerGateCode` -/

private lemma decOneGate_wf {n base inBase r : ℕ}
    (hin : inBase + n ≤ spernerW0 n + base) (hr : r < 6 * n) :
    let g := decOneGate n base inBase r
    g.1 < 3 ∧ g.2.1 < spernerW0 n + base + r ∧ g.2.2 < spernerW0 n + base + r := by
  dsimp only [decOneGate, spernerW0] at hin ⊢
  split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩

private lemma relocSubWire_lt {n base k : ℕ} {inWire : ℕ → ℕ} {w : ℕ}
    (hin : ∀ i < n, inWire i < spernerW0 n + base) (hw : w < 2 + n + k) :
    relocSubWire n base inWire w < spernerW0 n + base + k := by
  dsimp only [relocSubWire]
  split_ifs with h0 h1 h2
  · dsimp only [spernerW0]; omega
  · dsimp only [spernerW0]; omega
  · have := hin (w - 2) (by omega); omega
  · omega

private lemma copyCircGate_wf {n sz base r : ℕ} {inWire : ℕ → ℕ}
    {subG : ℕ → ℕ × ℕ × ℕ} {subO : ℕ → ℕ}
    (hin : ∀ i < n, inWire i < spernerW0 n + base)
    (hG : ∀ j < sz, (subG j).1 < 3 ∧ (subG j).2.1 < 2 + n + j ∧ (subG j).2.2 < 2 + n + j)
    (hO : ∀ i < n, subO i < 2 + n + sz) (hr : r < sz + n) :
    let g := copyCircGate n sz base inWire subG subO r
    g.1 < 3 ∧ g.2.1 < spernerW0 n + base + r ∧ g.2.2 < spernerW0 n + base + r := by
  dsimp only [copyCircGate]
  split_ifs with hlt
  · obtain ⟨h1, h2, h3⟩ := hG r hlt
    exact ⟨h1, relocSubWire_lt hin h2, relocSubWire_lt hin h3⟩
  · have ho := relocSubWire_lt hin (hO (r - sz) (by omega))
    dsimp only; exact ⟨by omega, by omega, by omega⟩

private lemma allZeroGate_wf {n base aBase r : ℕ}
    (ha : aBase + n ≤ spernerW0 n + base) (hr : r < 2 * n) :
    let g := allZeroGate n base aBase r
    g.1 < 3 ∧ g.2.1 < spernerW0 n + base + r ∧ g.2.2 < spernerW0 n + base + r := by
  dsimp only [allZeroGate, spernerW0] at *
  split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩

private lemma allOneGate_wf {n base aBase r : ℕ}
    (ha : aBase + n ≤ spernerW0 n + base) (hr : r < n) :
    let g := allOneGate n base aBase r
    g.1 < 3 ∧ g.2.1 < spernerW0 n + base + r ∧ g.2.2 < spernerW0 n + base + r := by
  dsimp only [allOneGate, spernerW0] at *
  split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩

private lemma eqVecGate_wf {n base aBase bBase r : ℕ}
    (ha : aBase + n ≤ spernerW0 n + base) (hb : bBase + n ≤ spernerW0 n + base) (hr : r < 6 * n) :
    let g := eqVecGate n base aBase bBase r
    g.1 < 3 ∧ g.2.1 < spernerW0 n + base + r ∧ g.2.2 < spernerW0 n + base + r := by
  dsimp only [eqVecGate, spernerW0] at *
  split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩

private lemma ltVecGate_wf {n base aBase bBase r : ℕ}
    (ha : aBase + n ≤ spernerW0 n + base) (hb : bBase + n ≤ spernerW0 n + base) (hr : r < 5 * n) :
    let g := ltVecGate n base aBase bBase r
    g.1 < 3 ∧ g.2.1 < spernerW0 n + base + r ∧ g.2.2 < spernerW0 n + base + r := by
  dsimp only [ltVecGate, spernerW0] at *
  split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩

private lemma spernerFlagWire_lt {n s p j : ℕ} (hn : 1 ≤ n) :
    spernerFlagWire n s p j < spernerW0 n + (98 * n + 3 * s + 3 * p) := by
  dsimp only [spernerFlagWire, spernerW0]
  have h : ∀ (P : Prop) [Decidable P] (a b c : ℕ),
      (P → a < c) → (¬ P → b < c) → (if P then a else b) < c := by
    intro P _ a b c ha hb; split_ifs with hp <;> [exact ha hp; exact hb hp]
  repeat (refine h _ _ _ _ (fun _ ↦ by omega) fun _ ↦ ?_)
  omega

private lemma relocFinalWire_lt {n s p k w : ℕ} (hn : 1 ≤ n) (hw : w < 32 + k) :
    relocFinalWire n s p w < spernerW0 n + (98 * n + 3 * s + 3 * p) + k := by
  dsimp only [relocFinalWire]
  split_ifs with h0 h1 h2
  · dsimp only [spernerW0]; omega
  · dsimp only [spernerW0]; omega
  · have := spernerFlagWire_lt (s := s) (p := p) (j := w - 2) hn; omega
  · omega

private lemma ite_wf {P : Prop} [Decidable P] {g₁ g₂ : ℕ × ℕ × ℕ} {lim : ℕ}
    (h₁ : P → g₁.1 < 3 ∧ g₁.2.1 < lim ∧ g₁.2.2 < lim)
    (h₂ : ¬ P → g₂.1 < 3 ∧ g₂.2.1 < lim ∧ g₂.2.2 < lim) :
    let g := if P then g₁ else g₂
    g.1 < 3 ∧ g.2.1 < lim ∧ g.2.2 < lim := by
  split_ifs with h <;> [exact h₁ h; exact h₂ h]

private lemma spernerCmpGate_wf {n s p r : ℕ} (hr : r < 80 * n) :
    let g := spernerCmpGate n s p r
    let bCmp := 18 * n + 3 * s + 3 * p
    g.1 < 3 ∧ g.2.1 < spernerW0 n + bCmp + r ∧ g.2.2 < spernerW0 n + bCmp + r := by
  dsimp only [spernerCmpGate]
  apply ite_wf
  · intro h; have g := allZeroGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p) (aBase := 6)
      (r := r) (by dsimp [spernerW0]; omega) (by omega); exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := allZeroGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 2 * n)
      (aBase := n + 11) (r := r - 2 * n) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := allZeroGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 4 * n)
      (aBase := spernerW0 n + 5 * n) (r := r - 4 * n) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := allZeroGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 6 * n)
      (aBase := spernerW0 n + 12 * n + s) (r := r - 6 * n) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := allZeroGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 8 * n)
      (aBase := spernerW0 n + 13 * n + s + p) (r := r - 8 * n) (by dsimp [spernerW0]; omega)
      (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := allZeroGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 10 * n)
      (aBase := spernerW0 n + 14 * n + 2 * s + p) (r := r - 10 * n) (by dsimp [spernerW0]; omega)
      (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := allOneGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 12 * n)
      (aBase := 6) (r := r - 12 * n) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := allOneGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 13 * n)
      (aBase := n + 11) (r := r - 13 * n) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := eqVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 14 * n)
      (aBase := spernerW0 n + 14 * n + 2 * s + p) (bBase := spernerW0 n + 11 * n)
      (r := r - 14 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := eqVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 20 * n)
      (aBase := spernerW0 n + 15 * n + 2 * s + 2 * p) (bBase := spernerW0 n + 11 * n)
      (r := r - 20 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := eqVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 26 * n)
      (aBase := spernerW0 n + 16 * n + 2 * s + 3 * p) (bBase := spernerW0 n + 5 * n)
      (r := r - 26 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := eqVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 32 * n)
      (aBase := spernerW0 n + 17 * n + 3 * s + 3 * p) (bBase := spernerW0 n + 5 * n)
      (r := r - 32 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := eqVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 38 * n)
      (aBase := spernerW0 n + 5 * n) (bBase := spernerW0 n + 11 * n)
      (r := r - 38 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := eqVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 44 * n)
      (aBase := spernerW0 n + 14 * n + 2 * s + p) (bBase := spernerW0 n + 5 * n)
      (r := r - 44 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := ltVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 50 * n)
      (aBase := spernerW0 n + 11 * n) (bBase := spernerW0 n + 5 * n)
      (r := r - 50 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := ltVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 55 * n)
      (aBase := spernerW0 n + 5 * n) (bBase := spernerW0 n + 14 * n + 2 * s + p)
      (r := r - 55 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := ltVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 60 * n)
      (aBase := spernerW0 n + 14 * n + 2 * s + p) (bBase := spernerW0 n + 5 * n)
      (r := r - 60 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := ltVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 65 * n)
      (aBase := spernerW0 n + 5 * n) (bBase := spernerW0 n + 16 * n + 2 * s + 3 * p)
      (r := r - 65 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  apply ite_wf
  · intro h; have g := ltVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 70 * n)
      (aBase := spernerW0 n + 16 * n + 2 * s + 3 * p) (bBase := spernerW0 n + 11 * n)
      (r := r - 70 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
    exact ⟨g.1, by omega, by omega⟩
  intro _
  have g := ltVecGate_wf (n := n) (base := 18 * n + 3 * s + 3 * p + 75 * n)
    (aBase := spernerW0 n + 11 * n) (bBase := spernerW0 n + 16 * n + 2 * s + 3 * p)
    (r := r - 75 * n) (by dsimp [spernerW0]; omega) (by dsimp [spernerW0]; omega) (by omega)
  exact ⟨g.1, by omega, by omega⟩

theorem spernerGateCode_wf (I : EndOfTheLineInstance) {k : ℕ}
    (hk : k < spernerSize I.dim I.succCircuit.size I.predCircuit.size) :
    let g := spernerGateCode I k
    g.1 < 3 ∧ g.2.1 < 2 + 2 * (I.dim + 5) + k ∧ g.2.2 < 2 + 2 * (I.dim + 5) + k := by
  have hn : 1 ≤ I.dim := Nat.succ_pos _
  have hw0 : 2 + 2 * (I.dim + 5) = spernerW0 I.dim := by dsimp [spernerW0]; omega
  rw [hw0]
  dsimp only [spernerGateCode, spernerGateCodeRaw]
  set n := I.dim; set s := I.succCircuit.size; set p := I.predCircuit.size
  have hSG : ∀ j < s, (if hr : j < s then encodeGateCode (I.succCircuit.gates ⟨j, hr⟩)
      else (0, 0, 0)).1 < 3 ∧
      (if hr : j < s then encodeGateCode (I.succCircuit.gates ⟨j, hr⟩)
      else (0, 0, 0)).2.1 < 2 + n + j ∧
      (if hr : j < s then encodeGateCode (I.succCircuit.gates ⟨j, hr⟩)
      else (0, 0, 0)).2.2 < 2 + n + j := by
    intro j hj; simp only [hj, ↓reduceDIte]; exact encodeGateCode_wf _
  have hSO : ∀ i < n, (if hi : i < n then encodeWireNat (I.succCircuit.outputs ⟨i, hi⟩)
      else 0) < 2 + n + s := by
    intro i hi; simp only [hi, ↓reduceDIte]; exact encodeWireNat_lt _
  have hPG : ∀ j < p, (if hr : j < p then encodeGateCode (I.predCircuit.gates ⟨j, hr⟩)
      else (0, 0, 0)).1 < 3 ∧
      (if hr : j < p then encodeGateCode (I.predCircuit.gates ⟨j, hr⟩)
      else (0, 0, 0)).2.1 < 2 + n + j ∧
      (if hr : j < p then encodeGateCode (I.predCircuit.gates ⟨j, hr⟩)
      else (0, 0, 0)).2.2 < 2 + n + j := by
    intro j hj; simp only [hj, ↓reduceDIte]; exact encodeGateCode_wf _
  have hPO : ∀ i < n, (if hi : i < n then encodeWireNat (I.predCircuit.outputs ⟨i, hi⟩)
      else 0) < 2 + n + p := by
    intro i hi; simp only [hi, ↓reduceDIte]; exact encodeWireNat_lt _
  apply ite_wf
  · intro h0
    simpa using decOneGate_wf (n := n) (base := 0) (inBase := 6) (r := k)
      (by dsimp [spernerW0]; omega) h0
  intro _
  apply ite_wf
  · intro h1
    rw [show spernerW0 n + k = spernerW0 n + 6 * n + (k - 6 * n) by omega]
    exact decOneGate_wf (n := n) (base := 6 * n) (inBase := n + 11) (r := k - 6 * n)
      (by dsimp [spernerW0]; omega) (by omega)
  intro _
  apply ite_wf
  · intro h2
    rw [show spernerW0 n + k = spernerW0 n + 12 * n + (k - 12 * n) by omega]
    exact copyCircGate_wf (n := n) (sz := s) (base := 12 * n) (r := k - 12 * n)
      (fun _ _ ↦ by dsimp [spernerW0]; omega) hSG hSO (by omega)
  intro _
  apply ite_wf
  · intro h3
    rw [show spernerW0 n + k = spernerW0 n + (13 * n + s) + (k - (13 * n + s)) by omega]
    exact copyCircGate_wf (n := n) (sz := p) (base := 13 * n + s) (r := k - (13 * n + s))
      (fun _ _ ↦ by dsimp [spernerW0]; omega) hPG hPO (by omega)
  intro _
  apply ite_wf
  · intro h4
    rw [show spernerW0 n + k = spernerW0 n + (14 * n + s + p) + (k - (14 * n + s + p)) by omega]
    exact copyCircGate_wf (n := n) (sz := s) (base := 14 * n + s + p)
      (r := k - (14 * n + s + p)) (fun _ _ ↦ by dsimp [spernerW0]; omega) hSG hSO (by omega)
  intro _
  apply ite_wf
  · intro h5
    rw [show spernerW0 n + k =
      spernerW0 n + (15 * n + 2 * s + p) + (k - (15 * n + 2 * s + p)) by omega]
    exact copyCircGate_wf (n := n) (sz := p) (base := 15 * n + 2 * s + p)
      (r := k - (15 * n + 2 * s + p)) (fun _ _ ↦ by dsimp [spernerW0]; omega) hPG hPO (by omega)
  intro _
  apply ite_wf
  · intro h6
    rw [show spernerW0 n + k =
      spernerW0 n + (16 * n + 2 * s + 2 * p) + (k - (16 * n + 2 * s + 2 * p)) by omega]
    exact copyCircGate_wf (n := n) (sz := p) (base := 16 * n + 2 * s + 2 * p)
      (r := k - (16 * n + 2 * s + 2 * p)) (fun _ _ ↦ by dsimp [spernerW0]; omega) hPG hPO (by omega)
  intro _
  apply ite_wf
  · intro h7
    rw [show spernerW0 n + k =
      spernerW0 n + (17 * n + 2 * s + 3 * p) + (k - (17 * n + 2 * s + 3 * p)) by omega]
    exact copyCircGate_wf (n := n) (sz := s) (base := 17 * n + 2 * s + 3 * p)
      (r := k - (17 * n + 2 * s + 3 * p)) (fun _ _ ↦ by dsimp [spernerW0]; omega) hSG hSO (by omega)
  intro _
  apply ite_wf
  · intro h8
    rw [show spernerW0 n + k =
      spernerW0 n + (18 * n + 3 * s + 3 * p) + (k - (18 * n + 3 * s + 3 * p)) by omega]
    exact spernerCmpGate_wf (n := n) (s := s) (p := p)
      (r := k - (18 * n + 3 * s + 3 * p)) (by omega)
  intro _
  have hlt : k - (98 * n + 3 * s + 3 * p) < finalGateList.length := by
    rw [spernerSize, finalGateCount_def] at hk; omega
  rw [List.getD_eq_getElem _ _ hlt]
  obtain ⟨h1, h2, h3⟩ := finalGateList_wf_get hlt
  have ha := relocFinalWire_lt (n := I.dim) (s := I.succCircuit.size) (p := I.predCircuit.size)
    (k := k - (98 * I.dim + 3 * I.succCircuit.size + 3 * I.predCircuit.size)) hn h2
  have hb := relocFinalWire_lt (n := I.dim) (s := I.succCircuit.size) (p := I.predCircuit.size)
    (k := k - (98 * I.dim + 3 * I.succCircuit.size + 3 * I.predCircuit.size)) hn h3
  dsimp only [spernerW0] at ha hb ⊢
  exact ⟨h1, by omega, by omega⟩

/-- The explicit De Morgan multi-output Boolean circuit computing the 2D signed-bank Sperner
coloring for `I : EndOfTheLineInstance`. -/
def spernerCircuit (I : EndOfTheLineInstance) : MultiCircuit (2 * (I.dim + 5)) 2 where
  size := spernerSize I.dim I.succCircuit.size I.predCircuit.size
  gates k :=
    decodeGateCode (2 * (I.dim + 5)) k.1 (spernerGateCode I k.1)
      (spernerGateCode_wf I k.2).2.1 (spernerGateCode_wf I k.2).2.2
  outputs j :=
    if j.1 = 0 then
      decodeWireCode (2 * (I.dim + 5)) (spernerSize I.dim I.succCircuit.size I.predCircuit.size)
        (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (by
          have h := relocFinalWire_lt (n := I.dim) (s := I.succCircuit.size)
            (p := I.predCircuit.size) (k := finalGateCount) (Nat.succ_pos _) finalOut1_lt
          dsimp only [spernerOut1, spernerSize, spernerW0] at h ⊢; omega)
    else
      decodeWireCode (2 * (I.dim + 5)) (spernerSize I.dim I.succCircuit.size I.predCircuit.size)
        (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size)
        (by
          have h := relocFinalWire_lt (n := I.dim) (s := I.succCircuit.size)
            (p := I.predCircuit.size) (k := finalGateCount) (Nat.succ_pos _) finalOut2_lt
          dsimp only [spernerOut2, spernerSize, spernerW0] at h ⊢; omega)

/-- The gate count of `spernerCircuit I` equals `spernerSize`. -/
@[simp] theorem spernerCircuit_size (I : EndOfTheLineInstance) :
    (spernerCircuit I).size = spernerSize I.dim I.succCircuit.size I.predCircuit.size := by rfl

/-! ### Semantic Evaluation of Every Block -/

/-- Extends `C.gateVal v` to all `ℕ` (with default `false` out of bounds). -/
def gateValNat {numIn m : ℕ} (C : MultiCircuit numIn m) (v : Fin numIn → Bool)
    (k : ℕ) : Bool :=
  if hk : k < C.size then C.gateVal v ⟨k, hk⟩ else false

private lemma evalGateCode_not {numIn : ℕ} (v : Fin numIn → Bool) (gv : ℕ → Bool) (a b : ℕ) :
    evalGateCode v gv (0, a, b) = !(evalWireCode v gv a) := by
  rw [evalGateCode_def]; rfl

private lemma evalGateCode_and {numIn : ℕ} (v : Fin numIn → Bool) (gv : ℕ → Bool) (a b : ℕ) :
    evalGateCode v gv (1, a, b) = (evalWireCode v gv a && evalWireCode v gv b) := by
  rw [evalGateCode_def]; rfl

private lemma evalGateCode_or {numIn : ℕ} (v : Fin numIn → Bool) (gv : ℕ → Bool) (a b : ℕ) :
    evalGateCode v gv (2, a, b) = (evalWireCode v gv a || evalWireCode v gv b) := by
  rw [evalGateCode_def]; rfl

theorem spernerCircuit_gateVal_eq (I : EndOfTheLineInstance)
    (v : Fin (2 * (I.dim + 5)) → Bool) {k : ℕ}
    (hk : k < spernerSize I.dim I.succCircuit.size I.predCircuit.size) :
    gateValNat (spernerCircuit I) v k =
      evalGateCode v (gateValNat (spernerCircuit I) v) (spernerGateCode I k) := by
  have hk' : k < (spernerCircuit I).size := hk
  conv_lhs => unfold gateValNat
  simp only [hk', ↓reduceDIte]
  rw [MultiCircuit.gateVal_eq]
  have hgv : (fun j : Fin k ↦ (spernerCircuit I).gateVal v ⟨j.1, lt_trans j.2 hk'⟩) =
      (fun j : Fin k ↦ gateValNat (spernerCircuit I) v j.1) := by
    funext j; dsimp only [gateValNat]; simp only [lt_trans j.2 hk', ↓reduceDIte]
  rw [hgv]
  exact evalVal_decodeGateCode v (gateValNat (spernerCircuit I) v) (spernerGateCode I k)
    (spernerGateCode_wf I hk).2.1 (spernerGateCode_wf I hk).2.2

theorem evalWire_gate {n : ℕ} (v : Fin (2 * (n + 5)) → Bool) (gv : ℕ → Bool) (k : ℕ) :
    evalWireCode v gv (spernerW0 n + k) = gv k := by
  rw [evalWireCode_def]; dsimp only [spernerW0]
  have h0 : ¬(2 * n + 12 + k = 0) := by omega
  have h1 : ¬(2 * n + 12 + k = 1) := by omega
  have h2 : ¬(2 * n + 12 + k < 2 + 2 * (n + 5)) := by omega
  simp only [h0, h1, h2, ↓reduceDIte]
  congr 1; omega

theorem evalWire_input {n : ℕ} (v : Fin (2 * (n + 5)) → Bool) (gv : ℕ → Bool)
    {i : ℕ} (hi : i < 2 * (n + 5)) :
    evalWireCode v gv (2 + i) = v ⟨i, hi⟩ := by
  rw [evalWireCode_def]
  have h0 : ¬(2 + i = 0) := by omega
  have h1 : ¬(2 + i = 1) := by omega
  have h2 : 2 + i < 2 + 2 * (n + 5) := by omega
  simp only [h0, h1, h2, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

/-- Modulo-`2 ^ n` decrement on natural numbers `< 2 ^ n`. -/
def decMod (n a : ℕ) : ℕ := if a = 0 then 2 ^ n - 1 else a - 1

private lemma testBit_decMod {n a i : ℕ} (ha : a < 2 ^ n) (hi : i < n) :
    (decMod n a).testBit i = xor (a.testBit i) (decide (a % 2 ^ i = 0)) := by
  unfold decMod
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte, Nat.zero_testBit, Nat.zero_mod, decide_true, Bool.false_xor]
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  · simp only [ha0, ↓reduceIte]
    have hpos : 0 < a := Nat.pos_of_ne_zero ha0
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hmod : a % 2 ^ i = 0
    · simp only [hmod, decide_true, Bool.xor_true]
      have hdiv : (a - 1) / 2 ^ i = a / 2 ^ i - 1 := by
        have hq : 0 < a / 2 ^ i := by
          have : 2 ^ i ≤ a := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
          exact Nat.div_pos this (Nat.two_pow_pos i)
        have hmul : a = 2 ^ i * (a / 2 ^ i) := by
          have := Nat.div_add_mod a (2 ^ i); omega
        have hsub : a - 1 = 2 ^ i * (a / 2 ^ i - 1) + (2 ^ i - 1) := by
          have h1 : 1 ≤ 2 ^ i := Nat.two_pow_pos i
          have h2 : a / 2 ^ i = (a / 2 ^ i - 1) + 1 := by omega
          calc a - 1 = 2 ^ i * ((a / 2 ^ i - 1) + 1) - 1 := by rw [← h2, ← hmul]
            _ = 2 ^ i * (a / 2 ^ i - 1) + 2 ^ i - 1 := by rw [Nat.mul_add, mul_one]
            _ = 2 ^ i * (a / 2 ^ i - 1) + (2 ^ i - 1) := by omega
        rw [hsub, Nat.mul_add_div (Nat.two_pow_pos i),
          Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos i) (by decide)), add_zero]
      rw [hdiv]
      have hq : 0 < a / 2 ^ i := by
        have : 2 ^ i ≤ a := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
        exact Nat.div_pos this (Nat.two_pow_pos i)
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    · simp only [hmod, decide_false, Bool.xor_false]
      have hdiv : (a - 1) / 2 ^ i = a / 2 ^ i := by
        have h1 : 1 ≤ a % 2 ^ i := Nat.pos_of_ne_zero hmod
        have hsub : a - 1 = 2 ^ i * (a / 2 ^ i) + (a % 2 ^ i - 1) := by
          have := Nat.div_add_mod a (2 ^ i); omega
        rw [hsub, Nat.mul_add_div (Nat.two_pow_pos i),
          Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos i))),
          add_zero]
      rw [hdiv]

theorem decOne_eval {n base inBase a : ℕ}
    {v : Fin (2 * (n + 5)) → Bool} {gv : ℕ → Bool}
    (ha : a < 2 ^ n)
    (hin : ∀ i < n, evalWireCode v gv (inBase + i) = a.testBit i)
    (hgate : ∀ r < 6 * n, gv (base + r) = evalGateCode v gv (decOneGate n base inBase r)) :
    ∀ i < n, evalWireCode v gv (spernerW0 n + base + 5 * n + i) = (decMod n a).testBit i := by
  have hborrow : ∀ i < n,
      gv (base + 5 * i + 3) = decide (a % 2 ^ (i + 1) = 0) ∧
      gv (base + 5 * i + 4) = xor (a.testBit i) (decide (a % 2 ^ i = 0)) := by
    intro i
    induction i with
    | zero =>
      intro h0
      have hg0 : gv (base + 0) = !(a.testBit 0) := by
        rw [hgate 0 (by omega)]; dsimp only [decOneGate]
        have hlt : 0 < 5 * n := by omega
        simp only [hlt, ↓reduceIte, Nat.zero_div, Nat.zero_mod, evalGateCode_not, hin 0 h0]
      have hg1 : gv (base + 1) = false := by
        rw [hgate 1 (by omega)]; dsimp only [decOneGate]
        have hlt : 1 < 5 * n := by omega
        have hdiv : 1 / 5 = 0 := by decide
        have hmod : 1 % 5 = 1 := by decide
        simp only [hlt, hdiv, hmod, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_not,
          evalWireCode_one]; rfl
      have hg2 : gv (base + 2) = false := by
        rw [hgate 2 (by omega)]; dsimp only [decOneGate]
        have hlt : 2 < 5 * n := by omega
        have hdiv : 2 / 5 = 0 := by decide
        have hmod : 2 % 5 = 2 := by decide
        simp only [hlt, hdiv, hmod, Nat.reduceEqDiff, mul_zero, add_zero, ↓reduceIte,
          evalGateCode_and]
        rw [show spernerW0 n + base + 1 = spernerW0 n + (base + 1) by omega, evalWire_gate, hg1,
          Bool.and_false]
      have hg3 : gv (base + 3) = !(a.testBit 0) := by
        rw [hgate 3 (by omega)]; dsimp only [decOneGate]
        have hlt : 3 < 5 * n := by omega
        have hdiv : 3 / 5 = 0 := by decide
        have hmod : 3 % 5 = 3 := by decide
        simp only [hlt, hdiv, hmod, Nat.reduceEqDiff, mul_zero, add_zero, ↓reduceIte,
          evalGateCode_and, evalWireCode_one, Bool.and_true]
        rw [evalWire_gate]; simpa using hg0
      have hg4 : gv (base + 4) = !(a.testBit 0) := by
        rw [hgate 4 (by omega)]; dsimp only [decOneGate]
        have hlt : 4 < 5 * n := by omega
        have hdiv : 4 / 5 = 0 := by decide
        have hmod : 4 % 5 = 4 := by decide
        simp only [hlt, hdiv, hmod, Nat.reduceEqDiff, mul_zero, add_zero, ↓reduceIte,
          evalGateCode_or]
        rw [show spernerW0 n + base + 2 = spernerW0 n + (base + 2) by omega,
          show spernerW0 n + base + 3 = spernerW0 n + (base + 3) by omega,
          evalWire_gate, evalWire_gate, hg2, hg3, Bool.false_or]
      constructor
      · simp only [mul_zero, add_zero, zero_add, pow_one, hg3, Nat.testBit_zero]
        by_cases hpar : a % 2 = 0 <;> simp [hpar, show a % 2 = 1 ↔ a % 2 ≠ 0 by omega]
      · simp only [mul_zero, add_zero, pow_zero, Nat.mod_one, decide_true, Bool.xor_true, hg4]
    | succ i ih =>
      intro hi
      obtain ⟨hprev, _⟩ := ih (by omega)
      have hdiv0 : (5 * (i + 1) + 0) / 5 = i + 1 := by omega
      have hmod0 : (5 * (i + 1) + 0) % 5 = 0 := by omega
      have hdiv1 : (5 * (i + 1) + 1) / 5 = i + 1 := by omega
      have hmod1 : (5 * (i + 1) + 1) % 5 = 1 := by omega
      have hdiv2 : (5 * (i + 1) + 2) / 5 = i + 1 := by omega
      have hmod2 : (5 * (i + 1) + 2) % 5 = 2 := by omega
      have hdiv3 : (5 * (i + 1) + 3) / 5 = i + 1 := by omega
      have hmod3 : (5 * (i + 1) + 3) % 5 = 3 := by omega
      have hdiv4 : (5 * (i + 1) + 4) / 5 = i + 1 := by omega
      have hmod4 : (5 * (i + 1) + 4) % 5 = 4 := by omega
      have hbi : evalWireCode v gv (spernerW0 n + base + 5 * i + 3) =
          decide (a % 2 ^ (i + 1) = 0) := by
        rw [show spernerW0 n + base + 5 * i + 3 = spernerW0 n + (base + 5 * i + 3) by omega,
          evalWire_gate, hprev]
      have hg0 : gv (base + 5 * (i + 1) + 0) = !(a.testBit (i + 1)) := by
        rw [show base + 5 * (i + 1) + 0 = base + (5 * (i + 1) + 0) by omega,
          hgate _ (by omega)]
        dsimp only [decOneGate]
        have hlt : 5 * (i + 1) + 0 < 5 * n := by omega
        simp only [hlt, hdiv0, hmod0, ↓reduceIte, evalGateCode_not, hin (i + 1) hi]
      have hg1 : gv (base + 5 * (i + 1) + 1) = !(decide (a % 2 ^ (i + 1) = 0)) := by
        rw [show base + 5 * (i + 1) + 1 = base + (5 * (i + 1) + 1) by omega,
          hgate _ (by omega)]
        dsimp only [decOneGate]
        have hlt : 5 * (i + 1) + 1 < 5 * n := by omega
        simp only [hlt, hdiv1, hmod1, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, evalGateCode_not, hbi]
      have hg2 : gv (base + 5 * (i + 1) + 2) =
          (a.testBit (i + 1) && !(decide (a % 2 ^ (i + 1) = 0))) := by
        rw [show base + 5 * (i + 1) + 2 = base + (5 * (i + 1) + 2) by omega,
          hgate _ (by omega)]
        dsimp only [decOneGate]
        have hlt : 5 * (i + 1) + 2 < 5 * n := by omega
        simp only [hlt, hdiv2, hmod2, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_and,
          hin (i + 1) hi]
        rw [show spernerW0 n + base + 5 * (i + 1) + 1 =
              spernerW0 n + (base + 5 * (i + 1) + 1) by omega, evalWire_gate, hg1]
      have hg3 : gv (base + 5 * (i + 1) + 3) =
          (!(a.testBit (i + 1)) && decide (a % 2 ^ (i + 1) = 0)) := by
        rw [show base + 5 * (i + 1) + 3 = base + (5 * (i + 1) + 3) by omega,
          hgate _ (by omega)]
        dsimp only [decOneGate]
        have hlt : 5 * (i + 1) + 3 < 5 * n := by omega
        simp only [hlt, hdiv3, hmod3, Nat.reduceEqDiff, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, evalGateCode_and, hbi]
        rw [show spernerW0 n + base + 5 * (i + 1) + 0 =
              spernerW0 n + (base + 5 * (i + 1) + 0) by omega, evalWire_gate, hg0]
      have hg4 : gv (base + 5 * (i + 1) + 4) =
          xor (a.testBit (i + 1)) (decide (a % 2 ^ (i + 1) = 0)) := by
        rw [show base + 5 * (i + 1) + 4 = base + (5 * (i + 1) + 4) by omega,
          hgate _ (by omega)]
        dsimp only [decOneGate]
        have hlt : 5 * (i + 1) + 4 < 5 * n := by omega
        simp only [hlt, hdiv4, hmod4, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_or]
        rw [show spernerW0 n + base + 5 * (i + 1) + 2 =
              spernerW0 n + (base + 5 * (i + 1) + 2) by omega,
            show spernerW0 n + base + 5 * (i + 1) + 3 =
              spernerW0 n + (base + 5 * (i + 1) + 3) by omega,
            evalWire_gate, evalWire_gate, hg2, hg3]
        cases a.testBit (i + 1) <;> cases decide (a % 2 ^ (i + 1) = 0) <;> rfl
      refine ⟨?_, hg4⟩
      rw [hg3, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      have hpow : 2 ^ (i + 2) = 2 ^ (i + 1) * 2 := by rw [pow_succ]
      have hdm : a % (2 ^ (i + 1) * 2) = a % 2 ^ (i + 1) + 2 ^ (i + 1) * ((a / 2 ^ (i + 1)) % 2) :=
        Nat.mod_mul
      rw [hpow, hdm]
      have hpos := Nat.two_pow_pos (i + 1)
      constructor
      · rintro ⟨hpar, hlow⟩
        have hdiv0 : a / 2 ^ (i + 1) % 2 = 0 := by omega
        rw [hlow, hdiv0]; simp
      · intro hfull
        have hlow : a % 2 ^ (i + 1) = 0 := by omega
        have hhi : a / 2 ^ (i + 1) % 2 = 0 := by nlinarith
        exact ⟨by omega, hlow⟩
  intro i hi
  rw [show spernerW0 n + base + 5 * n + i = spernerW0 n + (base + (5 * n + i)) by omega,
    evalWire_gate, hgate (5 * n + i) (by omega)]
  dsimp only [decOneGate]
  have hge : ¬(5 * n + i < 5 * n) := by omega
  simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left, evalGateCode_or]
  rw [show spernerW0 n + base + 5 * i + 4 = spernerW0 n + (base + 5 * i + 4) by omega,
    evalWire_gate, (hborrow i hi).2, Bool.or_self, testBit_decMod ha hi]

private lemma relocSubWire_eval {n base : ℕ} {v : Fin (2 * (n + 5)) → Bool} {gv : ℕ → Bool}
    {inWire : ℕ → ℕ} {u : Fin n → Bool} {C : MultiCircuit n n} {k : ℕ}
    (hin : ∀ i : Fin n, evalWireCode v gv (inWire i.1) = u i)
    (hprev : ∀ j, j < k → (hjk : j < C.size) → gv (base + j) = C.gateVal u ⟨j, hjk⟩)
    (hk : k ≤ C.size) (w : BooleanCircuit.Wire (Fin n) k) :
    evalWireCode v gv (relocSubWire n base inWire (encodeWireNat w)) =
      w.evalVal u (fun j : Fin k ↦ C.gateVal u ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  cases w with
  | const b =>
    cases b
    · rw [encodeWireNat_const_false]; dsimp only [relocSubWire]; simp only [↓reduceIte,
        evalWireCode_zero]; rfl
    · rw [encodeWireNat_const_true]; dsimp only [relocSubWire]; simp only [one_ne_zero,
        ↓reduceIte, evalWireCode_one]; rfl
  | input i =>
    rw [encodeWireNat_input]; dsimp only [relocSubWire]
    have h0 : ¬(2 + i.1 = 0) := by omega
    have h1 : ¬(2 + i.1 = 1) := by omega
    have h2 : 2 + i.1 < 2 + n := by omega
    simp only [h0, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
    exact hin i
  | gate j =>
    rw [encodeWireNat_gate]; dsimp only [relocSubWire]
    have h0 : ¬(2 + n + j.1 = 0) := by omega
    have h1 : ¬(2 + n + j.1 = 1) := by omega
    have h2 : ¬(2 + n + j.1 < 2 + n) := by omega
    simp only [h0, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [show spernerW0 n + base + j.1 = spernerW0 n + (base + j.1) by omega, evalWire_gate]
    exact hprev j.1 j.2 (lt_of_lt_of_le j.2 hk)

theorem copyCirc_eval {n base : ℕ} {v : Fin (2 * (n + 5)) → Bool} {gv : ℕ → Bool}
    {inWire : ℕ → ℕ} {u : Fin n → Bool} (C : MultiCircuit n n)
    (hin : ∀ i : Fin n, evalWireCode v gv (inWire i.1) = u i)
    (hgate : ∀ r < C.size + n,
      gv (base + r) = evalGateCode v gv (copyCircGate n C.size base inWire
        (fun j ↦ if hj : j < C.size then encodeGateCode (C.gates ⟨j, hj⟩) else (0, 0, 0))
        (fun i ↦ if hi : i < n then encodeWireNat (C.outputs ⟨i, hi⟩) else 0) r)) :
    ∀ i : Fin n, evalWireCode v gv (spernerW0 n + base + C.size + i.1) = C.eval u i := by
  have hg : ∀ r (hr : r < C.size), gv (base + r) = C.gateVal u ⟨r, hr⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rw [hgate r (by omega), MultiCircuit.gateVal_eq]
      dsimp only [copyCircGate, relocSubGate]
      simp only [hr, ↓reduceIte, ↓reduceDIte]
      cases hgr : C.gates ⟨r, hr⟩ with
      | compl w =>
        rw [encodeGateCode_compl, evalGateCode_not, BooleanCircuit.Gate.evalVal_compl,
          relocSubWire_eval hin (fun j hj hjs ↦ ih j hj hjs) hr.le w]
        cases w.evalVal u _ <;> rfl
      | inf w₁ w₂ =>
        rw [encodeGateCode_inf, evalGateCode_and, BooleanCircuit.Gate.evalVal_inf,
          relocSubWire_eval hin (fun j hj hjs ↦ ih j hj hjs) hr.le w₁,
          relocSubWire_eval hin (fun j hj hjs ↦ ih j hj hjs) hr.le w₂]
        cases w₁.evalVal u _ <;> cases w₂.evalVal u _ <;> rfl
      | sup w₁ w₂ =>
        rw [encodeGateCode_sup, evalGateCode_or, BooleanCircuit.Gate.evalVal_sup,
          relocSubWire_eval hin (fun j hj hjs ↦ ih j hj hjs) hr.le w₁,
          relocSubWire_eval hin (fun j hj hjs ↦ ih j hj hjs) hr.le w₂]
        cases w₁.evalVal u _ <;> cases w₂.evalVal u _ <;> rfl
  intro i
  rw [show spernerW0 n + base + C.size + i.1 = spernerW0 n + (base + (C.size + i.1)) by omega,
    evalWire_gate, hgate (C.size + i.1) (by omega)]
  dsimp only [copyCircGate]
  have hge : ¬(C.size + i.1 < C.size) := by omega
  simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left, i.2, ↓reduceDIte, evalGateCode_or,
    Bool.or_self]
  rw [relocSubWire_eval hin (fun j hj _ ↦ hg j hj) le_rfl (C.outputs i), MultiCircuit.eval_apply]

private lemma mod_two_pow_succ (a k : ℕ) :
    a % 2 ^ (k + 1) = a % 2 ^ k + 2 ^ k * (a / 2 ^ k % 2) := by
  rw [pow_succ, Nat.mod_mul]

theorem allZero_eval {n base aBase a : ℕ} {v : Fin (2 * (n + 5)) → Bool} {gv : ℕ → Bool}
    (hn : 1 ≤ n) (ha : a < 2 ^ n)
    (hin : ∀ i < n, evalWireCode v gv (aBase + i) = a.testBit i)
    (hgate : ∀ r < 2 * n, gv (base + r) = evalGateCode v gv (allZeroGate n base aBase r)) :
    evalWireCode v gv (spernerW0 n + base + 2 * n - 1) = decide (a = 0) := by
  have hinv : ∀ i < n, gv (base + 2 * i + 1) = decide (a % 2 ^ (i + 1) = 0) := by
    intro i
    induction i with
    | zero =>
      intro h0
      have hg0 : gv (base + 0) = !(a.testBit 0) := by
        rw [hgate 0 (by omega)]; dsimp only [allZeroGate]
        simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte, evalGateCode_not, hin 0 h0]
      rw [show base + 2 * 0 + 1 = base + 1 by omega, hgate 1 (by omega)]
      dsimp only [allZeroGate]
      have hdiv : 1 / 2 = 0 := by decide
      have hmod : 1 % 2 = 1 := by decide
      simp only [hdiv, hmod, one_ne_zero, ↓reduceIte, evalGateCode_or, add_zero, Bool.or_self]
      rw [evalWire_gate]; simpa [Nat.testBit_zero] using by
        rw [show gv base = !(a.testBit 0) by simpa using hg0, Nat.testBit_zero]
        by_cases hpar : a % 2 = 0 <;> simp [hpar, show a % 2 = 1 ↔ a % 2 ≠ 0 by omega]
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hg0 : gv (base + 2 * (i + 1)) = !(a.testBit (i + 1)) := by
        rw [hgate (2 * (i + 1)) (by omega)]; dsimp only [allZeroGate]
        have hdiv : (2 * (i + 1)) / 2 = i + 1 := by omega
        have hmod : (2 * (i + 1)) % 2 = 0 := by omega
        simp only [hdiv, hmod, ↓reduceIte, evalGateCode_not, hin (i + 1) hi]
      rw [show base + 2 * (i + 1) + 1 = base + (2 * (i + 1) + 1) by omega,
        hgate (2 * (i + 1) + 1) (by omega)]
      dsimp only [allZeroGate]
      have hdiv : (2 * (i + 1) + 1) / 2 = i + 1 := by omega
      have hmod : (2 * (i + 1) + 1) % 2 = 1 := by omega
      simp only [hdiv, hmod, one_ne_zero, Nat.add_eq_zero_iff, and_false, Nat.add_sub_cancel,
        ↓reduceIte, evalGateCode_and]
      rw [show spernerW0 n + base + 2 * i + 1 = spernerW0 n + (base + 2 * i + 1) by omega,
        show spernerW0 n + base + 2 * (i + 1) = spernerW0 n + (base + 2 * (i + 1)) by omega,
        evalWire_gate, evalWire_gate, hprev, hg0, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rw [mod_two_pow_succ a (i + 1)]
      have hpos : 0 < 2 ^ (i + 1) := Nat.two_pow_pos (i + 1)
      have hbit : a / 2 ^ (i + 1) % 2 = 0 ∨ a / 2 ^ (i + 1) % 2 = 1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit]
  rw [show spernerW0 n + base + 2 * n - 1 = spernerW0 n + (base + 2 * (n - 1) + 1) by omega,
    evalWire_gate, hinv (n - 1) (by omega), Nat.sub_add_cancel hn, Nat.mod_eq_of_lt ha]

theorem allOne_eval {n base aBase a : ℕ} {v : Fin (2 * (n + 5)) → Bool} {gv : ℕ → Bool}
    (hn : 1 ≤ n) (ha : a < 2 ^ n)
    (hin : ∀ i < n, evalWireCode v gv (aBase + i) = a.testBit i)
    (hgate : ∀ r < n, gv (base + r) = evalGateCode v gv (allOneGate n base aBase r)) :
    evalWireCode v gv (spernerW0 n + base + n - 1) = decide (a = 2 ^ n - 1) := by
  have hinv : ∀ i < n, gv (base + i) = decide (a % 2 ^ (i + 1) = 2 ^ (i + 1) - 1) := by
    intro i
    induction i with
    | zero =>
      intro h0
      rw [hgate 0 h0]; dsimp only [allOneGate]
      simp only [↓reduceIte, evalGateCode_or, Bool.or_self]
      simpa [Nat.testBit_zero] using hin 0 h0
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      rw [hgate (i + 1) hi]; dsimp only [allOneGate]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, ↓reduceIte,
        evalGateCode_and, hin (i + 1) hi]
      rw [show spernerW0 n + base + i = spernerW0 n + (base + i) by omega,
        evalWire_gate, hprev, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [mod_two_pow_succ a (i + 1), show 2 ^ (i + 1 + 1) = 2 ^ (i + 1) * 2 by rw [pow_succ]]
      have hpos : 0 < 2 ^ (i + 1) := Nat.two_pow_pos (i + 1)
      have hlt : a % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ hpos
      have hbit : a / 2 ^ (i + 1) % 2 = 0 ∨ a / 2 ^ (i + 1) % 2 = 1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] <;> omega
  rw [show spernerW0 n + base + n - 1 = spernerW0 n + (base + (n - 1)) by omega,
    evalWire_gate, hinv (n - 1) (by omega), Nat.sub_add_cancel hn, Nat.mod_eq_of_lt ha]

theorem eqVec_eval {n base aBase bBase a b : ℕ}
    {v : Fin (2 * (n + 5)) → Bool} {gv : ℕ → Bool}
    (hn : 1 ≤ n) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hina : ∀ i < n, evalWireCode v gv (aBase + i) = a.testBit i)
    (hinb : ∀ i < n, evalWireCode v gv (bBase + i) = b.testBit i)
    (hgate : ∀ r < 6 * n, gv (base + r) = evalGateCode v gv (eqVecGate n base aBase bBase r)) :
    evalWireCode v gv (spernerW0 n + base + 6 * n - 1) = decide (a = b) := by
  have heqBit : ∀ i < n, gv (base + 6 * i + 4) = (a.testBit i == b.testBit i) := by
    intro i hi
    have hg0 : gv (base + 6 * i + 0) = !(a.testBit i) := by
      rw [show base + 6 * i + 0 = base + (6 * i + 0) by omega, hgate _ (by omega)]
      dsimp only [eqVecGate]
      have hd : (6 * i + 0) / 6 = i := by omega
      have hm : (6 * i + 0) % 6 = 0 := by omega
      simp only [hd, hm, ↓reduceIte, evalGateCode_not, hina i hi]
    have hg1 : gv (base + 6 * i + 1) = !(b.testBit i) := by
      rw [show base + 6 * i + 1 = base + (6 * i + 1) by omega, hgate _ (by omega)]
      dsimp only [eqVecGate]
      have hd : (6 * i + 1) / 6 = i := by omega
      have hm : (6 * i + 1) % 6 = 1 := by omega
      simp only [hd, hm, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_not, hinb i hi]
    have hg2 : gv (base + 6 * i + 2) = (a.testBit i && b.testBit i) := by
      rw [show base + 6 * i + 2 = base + (6 * i + 2) by omega, hgate _ (by omega)]
      dsimp only [eqVecGate]
      have hd : (6 * i + 2) / 6 = i := by omega
      have hm : (6 * i + 2) % 6 = 2 := by omega
      simp only [hd, hm, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_and, hina i hi, hinb i hi]
    have hg3 : gv (base + 6 * i + 3) = (!(a.testBit i) && !(b.testBit i)) := by
      rw [show base + 6 * i + 3 = base + (6 * i + 3) by omega, hgate _ (by omega)]
      dsimp only [eqVecGate]
      have hd : (6 * i + 3) / 6 = i := by omega
      have hm : (6 * i + 3) % 6 = 3 := by omega
      simp only [hd, hm, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_and]
      rw [show spernerW0 n + base + 6 * i + 0 = spernerW0 n + (base + 6 * i + 0) by omega,
        show spernerW0 n + base + 6 * i + 1 = spernerW0 n + (base + 6 * i + 1) by omega,
        evalWire_gate, evalWire_gate, hg0, hg1]
    rw [show base + 6 * i + 4 = base + (6 * i + 4) by omega, hgate _ (by omega)]
    dsimp only [eqVecGate]
    have hd : (6 * i + 4) / 6 = i := by omega
    have hm : (6 * i + 4) % 6 = 4 := by omega
    simp only [hd, hm, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_or]
    rw [show spernerW0 n + base + 6 * i + 2 = spernerW0 n + (base + 6 * i + 2) by omega,
      show spernerW0 n + base + 6 * i + 3 = spernerW0 n + (base + 6 * i + 3) by omega,
      evalWire_gate, evalWire_gate, hg2, hg3]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hinv : ∀ i < n, gv (base + 6 * i + 5) = decide (a % 2 ^ (i + 1) = b % 2 ^ (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro h0
      rw [show base + 6 * 0 + 5 = base + 5 by omega, hgate 5 (by omega)]
      dsimp only [eqVecGate]
      have hd : 5 / 6 = 0 := by decide
      have hm : 5 % 6 = 5 := by decide
      simp only [hd, hm, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_or, Bool.or_self]
      rw [show spernerW0 n + base + 6 * 0 + 4 = spernerW0 n + (base + 6 * 0 + 4) by omega,
        evalWire_gate, heqBit 0 h0, Nat.testBit_zero, Nat.testBit_zero, pow_one]
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp [h1, h2]
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      rw [show base + 6 * (i + 1) + 5 = base + (6 * (i + 1) + 5) by omega, hgate _ (by omega)]
      dsimp only [eqVecGate]
      have hd : (6 * (i + 1) + 5) / 6 = i + 1 := by omega
      have hm : (6 * (i + 1) + 5) % 6 = 5 := by omega
      simp only [hd, hm, Nat.reduceEqDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, ↓reduceIte, evalGateCode_and]
      rw [show spernerW0 n + base + 6 * i + 5 = spernerW0 n + (base + 6 * i + 5) by omega,
        show spernerW0 n + base + 6 * (i + 1) + 4 = spernerW0 n + (base + 6 * (i + 1) + 4) by omega,
        evalWire_gate, evalWire_gate, hprev, heqBit (i + 1) hi,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rw [mod_two_pow_succ a (i + 1), mod_two_pow_succ b (i + 1)]
      have hpos := Nat.two_pow_pos (i + 1)
      have ha_lo := Nat.mod_lt a hpos; have hb_lo := Nat.mod_lt b hpos
      have ha_bit : a / 2 ^ (i + 1) % 2 = 0 ∨ a / 2 ^ (i + 1) % 2 = 1 := by omega
      have hb_bit : b / 2 ^ (i + 1) % 2 = 0 ∨ b / 2 ^ (i + 1) % 2 = 1 := by omega
      rcases ha_bit with h1 | h1 <;> rcases hb_bit with h2 | h2 <;> simp [h1, h2] <;> omega
  rw [show spernerW0 n + base + 6 * n - 1 = spernerW0 n + (base + 6 * (n - 1) + 5) by omega,
    evalWire_gate, hinv (n - 1) (by omega), Nat.sub_add_cancel hn,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ltVec_eval {n base aBase bBase a b : ℕ}
    {v : Fin (2 * (n + 5)) → Bool} {gv : ℕ → Bool}
    (hn : 1 ≤ n) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hina : ∀ i < n, evalWireCode v gv (aBase + i) = a.testBit i)
    (hinb : ∀ i < n, evalWireCode v gv (bBase + i) = b.testBit i)
    (hgate : ∀ r < 5 * n, gv (base + r) = evalGateCode v gv (ltVecGate n base aBase bBase r)) :
    evalWireCode v gv (spernerW0 n + base + 5 * n - 1) = decide (a < b) := by
  have hinv : ∀ i < n, gv (base + 5 * i + 4) = decide (a % 2 ^ (i + 1) < b % 2 ^ (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro h0
      have hg0 : gv (base + 0) = !(a.testBit 0) := by
        rw [hgate 0 (by omega)]; dsimp only [ltVecGate]
        simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte, evalGateCode_not, hina 0 h0]
      have hg1 : gv (base + 1) = (!(a.testBit 0) && b.testBit 0) := by
        rw [hgate 1 (by omega)]; dsimp only [ltVecGate]
        have hd : 1 / 5 = 0 := by decide
        have hm : 1 % 5 = 1 := by decide
        simp only [hd, hm, Nat.reduceEqDiff, mul_zero, ↓reduceIte, evalGateCode_and, hinb 0 h0]
        simp only [add_zero] at hg0 ⊢; rw [evalWire_gate, hg0]
      have hg2 : gv (base + 2) = (!(a.testBit 0) || b.testBit 0) := by
        rw [hgate 2 (by omega)]; dsimp only [ltVecGate]
        have hd : 2 / 5 = 0 := by decide
        have hm : 2 % 5 = 2 := by decide
        simp only [hd, hm, Nat.reduceEqDiff, mul_zero, ↓reduceIte, evalGateCode_or, hinb 0 h0]
        simp only [add_zero] at hg0 ⊢; rw [evalWire_gate, hg0]
      have hg3 : gv (base + 3) = false := by
        rw [hgate 3 (by omega)]; dsimp only [ltVecGate]
        have hd : 3 / 5 = 0 := by decide
        have hm : 3 % 5 = 3 := by decide
        simp only [hd, hm, Nat.reduceEqDiff, mul_zero, add_zero, ↓reduceIte, evalGateCode_and,
          evalWireCode_zero, Bool.and_false]
      rw [show base + 5 * 0 + 4 = base + 4 by omega, hgate 4 (by omega)]
      dsimp only [ltVecGate]
      have hd : 4 / 5 = 0 := by decide
      have hm : 4 % 5 = 4 := by decide
      simp only [hd, hm, Nat.reduceEqDiff, mul_zero, add_zero, ↓reduceIte, evalGateCode_or]
      rw [show spernerW0 n + base + 1 = spernerW0 n + (base + 1) by omega,
        show spernerW0 n + base + 3 = spernerW0 n + (base + 3) by omega,
        evalWire_gate, evalWire_gate, hg1, hg3, Bool.or_false,
        Nat.testBit_zero, Nat.testBit_zero, pow_one]
      have ha2 := Nat.mod_lt a (by decide : 0 < 2)
      have hb2 := Nat.mod_lt b (by decide : 0 < 2)
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]; omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hg0 : gv (base + 5 * (i + 1) + 0) = !(a.testBit (i + 1)) := by
        rw [show base + 5 * (i + 1) + 0 = base + (5 * (i + 1) + 0) by omega, hgate _ (by omega)]
        dsimp only [ltVecGate]
        have hd : (5 * (i + 1) + 0) / 5 = i + 1 := by omega
        have hm : (5 * (i + 1) + 0) % 5 = 0 := by omega
        simp only [hd, hm, ↓reduceIte, evalGateCode_not, hina (i + 1) hi]
      have hg1 : gv (base + 5 * (i + 1) + 1) = (!(a.testBit (i + 1)) && b.testBit (i + 1)) := by
        rw [show base + 5 * (i + 1) + 1 = base + (5 * (i + 1) + 1) by omega, hgate _ (by omega)]
        dsimp only [ltVecGate]
        have hd : (5 * (i + 1) + 1) / 5 = i + 1 := by omega
        have hm : (5 * (i + 1) + 1) % 5 = 1 := by omega
        simp only [hd, hm, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_and, hinb (i + 1) hi]
        rw [show spernerW0 n + base + 5 * (i + 1) + 0 =
              spernerW0 n + (base + 5 * (i + 1) + 0) by omega, evalWire_gate, hg0]
      have hg2 : gv (base + 5 * (i + 1) + 2) = (!(a.testBit (i + 1)) || b.testBit (i + 1)) := by
        rw [show base + 5 * (i + 1) + 2 = base + (5 * (i + 1) + 2) by omega, hgate _ (by omega)]
        dsimp only [ltVecGate]
        have hd : (5 * (i + 1) + 2) / 5 = i + 1 := by omega
        have hm : (5 * (i + 1) + 2) % 5 = 2 := by omega
        simp only [hd, hm, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_or, hinb (i + 1) hi]
        rw [show spernerW0 n + base + 5 * (i + 1) + 0 =
              spernerW0 n + (base + 5 * (i + 1) + 0) by omega, evalWire_gate, hg0]
      have hg3 : gv (base + 5 * (i + 1) + 3) =
          ((!(a.testBit (i + 1)) || b.testBit (i + 1)) &&
            decide (a % 2 ^ (i + 1) < b % 2 ^ (i + 1))) := by
        rw [show base + 5 * (i + 1) + 3 = base + (5 * (i + 1) + 3) by omega, hgate _ (by omega)]
        dsimp only [ltVecGate]
        have hd : (5 * (i + 1) + 3) / 5 = i + 1 := by omega
        have hm : (5 * (i + 1) + 3) % 5 = 3 := by omega
        simp only [hd, hm, Nat.reduceEqDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, ↓reduceIte, evalGateCode_and]
        rw [show spernerW0 n + base + 5 * (i + 1) + 2 =
              spernerW0 n + (base + 5 * (i + 1) + 2) by omega,
          show spernerW0 n + base + 5 * i + 4 = spernerW0 n + (base + 5 * i + 4) by omega,
          evalWire_gate, evalWire_gate, hg2, hprev]
      rw [show base + 5 * (i + 1) + 4 = base + (5 * (i + 1) + 4) by omega, hgate _ (by omega)]
      dsimp only [ltVecGate]
      have hd : (5 * (i + 1) + 4) / 5 = i + 1 := by omega
      have hm : (5 * (i + 1) + 4) % 5 = 4 := by omega
      simp only [hd, hm, Nat.reduceEqDiff, ↓reduceIte, evalGateCode_or]
      rw [show spernerW0 n + base + 5 * (i + 1) + 1 =
            spernerW0 n + (base + 5 * (i + 1) + 1) by omega,
        show spernerW0 n + base + 5 * (i + 1) + 3 =
            spernerW0 n + (base + 5 * (i + 1) + 3) by omega,
        evalWire_gate, evalWire_gate, hg1, hg3,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      rw [mod_two_pow_succ a (i + 1), mod_two_pow_succ b (i + 1)]
      have hpos := Nat.two_pow_pos (i + 1)
      have ha_lo := Nat.mod_lt a hpos; have hb_lo := Nat.mod_lt b hpos
      have ha_bit : a / 2 ^ (i + 1) % 2 = 0 ∨ a / 2 ^ (i + 1) % 2 = 1 := by omega
      have hb_bit : b / 2 ^ (i + 1) % 2 = 0 ∨ b / 2 ^ (i + 1) % 2 = 1 := by omega
      rcases ha_bit with h1 | h1 <;> rcases hb_bit with h2 | h2 <;> simp [h1, h2] <;> omega
  rw [show spernerW0 n + base + 5 * n - 1 = spernerW0 n + (base + 5 * (n - 1) + 4) by omega,
    evalWire_gate, hinv (n - 1) (by omega), Nat.sub_add_cancel hn,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem relocFinal_eval {n s p : ℕ} {v : Fin (2 * (n + 5)) → Bool} {gv : ℕ → Bool}
    {fv : Fin 30 → Bool}
    (hf : ∀ j : Fin 30, evalWireCode v gv (spernerFlagWire n s p j.1) = fv j)
    (hgate : ∀ r < finalGateCount,
      let g := finalGateList.getD r (0, 0, 0)
      gv (98 * n + 3 * s + 3 * p + r) =
        evalGateCode v gv (g.1, relocFinalWire n s p g.2.1, relocFinalWire n s p g.2.2)) :
    ∀ w < 32 + finalGateCount,
      evalWireCode v gv (relocFinalWire n s p w) = evalListWire finalGateList fv w := by
  have hreloc : ∀ (k : ℕ), (hk : k ≤ finalGateCount) →
      (∀ r < k, gv (98 * n + 3 * s + 3 * p + r) = evalGateList finalGateList fv r) →
      ∀ w < 32 + k,
        evalWireCode v gv (relocFinalWire n s p w) = evalListWire finalGateList fv w := by
    intro k hk hprev w hw
    unfold relocFinalWire
    rw [evalListWire_def, evalWireCode_def (v := fv)]
    split_ifs with h0 h1 h2
    · exact evalWireCode_zero v gv
    · exact evalWireCode_one v gv
    · exact hf ⟨w - 2, by omega⟩
    · rw [show spernerW0 n + (98 * n + 3 * s + 3 * p) + (w - 32) =
            spernerW0 n + (98 * n + 3 * s + 3 * p + (w - 32)) by omega, evalWire_gate]
      exact hprev (w - 32) (by omega)
  have hg : ∀ r < finalGateCount,
      gv (98 * n + 3 * s + 3 * p + r) = evalGateList finalGateList fv r := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      have hrL : r < finalGateList.length := by rwa [finalGateCount_def] at hr
      rw [hgate r hr, evalGateList_eq finalGateList_wf fv hrL, List.getD_eq_getElem _ _ hrL]
      obtain ⟨_, ha, hb⟩ := finalGateList_wf_get hrL
      rw [evalGateCode_def, evalGateCode_def]
      dsimp only
      rw [hreloc r hr.le (fun j hj ↦ ih j hj (lt_trans hj hr)) _ ha,
        hreloc r hr.le (fun j hj ↦ ih j hj (lt_trans hj hr)) _ hb]
      simp only [evalListWire_def]
  exact hreloc finalGateCount le_rfl hg

theorem spernerW0_def (n : ℕ) : spernerW0 n = 2 * n + 12 := by rfl

theorem decMod_def (n a : ℕ) : decMod n a = if a = 0 then 2 ^ n - 1 else a - 1 := by rfl

theorem gateValNat_def {numIn m : ℕ} (C : MultiCircuit numIn m) (v : Fin numIn → Bool) (k : ℕ) :
    gateValNat C v k = if hk : k < C.size then C.gateVal v ⟨k, hk⟩ else false := by rfl

theorem spernerSize_def (n s p : ℕ) :
    spernerSize n s p = 98 * n + 3 * s + 3 * p + finalGateCount := by rfl

theorem spernerOut1_def (n s p : ℕ) : spernerOut1 n s p = relocFinalWire n s p finalOut1 := by rfl

theorem spernerOut2_def (n s p : ℕ) : spernerOut2 n s p = relocFinalWire n s p finalOut2 := by rfl

theorem spernerCircuit_eval_output_zero (I : EndOfTheLineInstance)
    (v : Fin (2 * (I.dim + 5)) → Bool) :
    (spernerCircuit I).eval v ⟨0, by decide⟩ =
      evalWireCode v (gateValNat (spernerCircuit I) v)
        (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size) := by
  rw [MultiCircuit.eval_apply]
  have hgv : (fun j : Fin (spernerCircuit I).size ↦ (spernerCircuit I).gateVal v j) =
      (fun j : Fin (spernerCircuit I).size ↦ gateValNat (spernerCircuit I) v j.1) := by
    funext j; dsimp only [gateValNat]; simp only [j.2, ↓reduceDIte]
  rw [hgv]
  dsimp only [spernerCircuit]
  simp only [↓reduceIte]
  exact evalVal_decodeWireCode v (gateValNat (spernerCircuit I) v) _ _

theorem spernerCircuit_eval_output_one (I : EndOfTheLineInstance)
    (v : Fin (2 * (I.dim + 5)) → Bool) :
    (spernerCircuit I).eval v ⟨1, by decide⟩ =
      evalWireCode v (gateValNat (spernerCircuit I) v)
        (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) := by
  rw [MultiCircuit.eval_apply]
  have hgv : (fun j : Fin (spernerCircuit I).size ↦ (spernerCircuit I).gateVal v j) =
      (fun j : Fin (spernerCircuit I).size ↦ gateValNat (spernerCircuit I) v j.1) := by
    funext j; dsimp only [gateValNat]; simp only [j.2, ↓reduceDIte]
  rw [hgv]
  dsimp only [spernerCircuit]
  simp only [one_ne_zero, ↓reduceIte]
  exact evalVal_decodeWireCode v (gateValNat (spernerCircuit I) v) _ _

theorem spernerFlagWire_def (n s p j : ℕ) :
    spernerFlagWire n s p j =
      let w0 := spernerW0 n
      let bCmp := 18 * n + 3 * s + 3 * p
      if j < 4 then 2 + j
      else if j < 8 then n + 7 + (j - 4)
      else if j = 8 then n + 6
      else if j = 9 then 2 * n + 11
      else if j = 10 then w0 + bCmp + 2 * n - 1
      else if j = 11 then w0 + bCmp + 4 * n - 1
      else if j = 12 then w0 + bCmp + 6 * n - 1
      else if j = 13 then w0 + bCmp + 8 * n - 1
      else if j = 14 then w0 + bCmp + 10 * n - 1
      else if j = 15 then w0 + bCmp + 12 * n - 1
      else if j = 16 then w0 + bCmp + 13 * n - 1
      else if j = 17 then w0 + bCmp + 14 * n - 1
      else if j = 18 then w0 + bCmp + 20 * n - 1
      else if j = 19 then w0 + bCmp + 26 * n - 1
      else if j = 20 then w0 + bCmp + 32 * n - 1
      else if j = 21 then w0 + bCmp + 38 * n - 1
      else if j = 22 then w0 + bCmp + 44 * n - 1
      else if j = 23 then w0 + bCmp + 50 * n - 1
      else if j = 24 then w0 + bCmp + 55 * n - 1
      else if j = 25 then w0 + bCmp + 60 * n - 1
      else if j = 26 then w0 + bCmp + 65 * n - 1
      else if j = 27 then w0 + bCmp + 70 * n - 1
      else if j = 28 then w0 + bCmp + 75 * n - 1
      else w0 + bCmp + 80 * n - 1 := by rfl

theorem spernerGateCode_def (I : EndOfTheLineInstance) (k : ℕ) :
    spernerGateCode I k =
      spernerGateCodeRaw I.dim I.succCircuit.size I.predCircuit.size
        (fun r ↦ if hr : r < I.succCircuit.size then encodeGateCode (I.succCircuit.gates ⟨r, hr⟩)
          else (0, 0, 0))
        (fun i ↦ if hi : i < I.dim then encodeWireNat (I.succCircuit.outputs ⟨i, hi⟩) else 0)
        (fun r ↦ if hr : r < I.predCircuit.size then encodeGateCode (I.predCircuit.gates ⟨r, hr⟩)
          else (0, 0, 0))
        (fun i ↦ if hi : i < I.dim then encodeWireNat (I.predCircuit.outputs ⟨i, hi⟩) else 0)
        k := by rfl

theorem spernerGateCodeRaw_def (n s p : ℕ)
    (succG : ℕ → ℕ × ℕ × ℕ) (succO : ℕ → ℕ)
    (predG : ℕ → ℕ × ℕ × ℕ) (predO : ℕ → ℕ) (k : ℕ) :
    spernerGateCodeRaw n s p succG succO predG predO k =
      let w0 := spernerW0 n
      let wX := w0 + 5 * n
      let wY := w0 + 11 * n
      let bS0 := 12 * n
      let bPS0 := 13 * n + s
      let bSY := 14 * n + s + p
      let bPSY := 15 * n + 2 * s + p
      let bPX := 16 * n + 2 * s + 2 * p
      let bSPX := 17 * n + 2 * s + 3 * p
      let bCmp := 18 * n + 3 * s + 3 * p
      let bFinal := 98 * n + 3 * s + 3 * p
      if k < 6 * n then
        decOneGate n 0 6 k
      else if k < 12 * n then
        decOneGate n (6 * n) (n + 11) (k - 6 * n)
      else if k < bPS0 then
        copyCircGate n s bS0 (fun _ ↦ 0) succG succO (k - bS0)
      else if k < bSY then
        copyCircGate n p bPS0 (fun i ↦ w0 + bS0 + s + i) predG predO (k - bPS0)
      else if k < bPSY then
        copyCircGate n s bSY (fun i ↦ wY + i) succG succO (k - bSY)
      else if k < bPX then
        copyCircGate n p bPSY (fun i ↦ w0 + bSY + s + i) predG predO (k - bPSY)
      else if k < bSPX then
        copyCircGate n p bPX (fun i ↦ wX + i) predG predO (k - bPX)
      else if k < bCmp then
        copyCircGate n s bSPX (fun i ↦ w0 + bPX + p + i) succG succO (k - bSPX)
      else if k < bFinal then
        spernerCmpGate n s p (k - bCmp)
      else
        let g := finalGateList.getD (k - bFinal) (0, 0, 0)
        (g.1, relocFinalWire n s p g.2.1, relocFinalWire n s p g.2.2) := by rfl

theorem spernerCmpGate_def (n s p r : ℕ) :
    spernerCmpGate n s p r =
      let w0 := spernerW0 n
      let b0 := 18 * n + 3 * s + 3 * p
      let wX := w0 + 5 * n; let wY := w0 + 11 * n
      let wS0 := w0 + 12 * n + s; let wPS0 := w0 + 13 * n + s + p
      let wSY := w0 + 14 * n + 2 * s + p; let wPSY := w0 + 15 * n + 2 * s + 2 * p
      let wPX := w0 + 16 * n + 2 * s + 3 * p; let wSPX := w0 + 17 * n + 3 * s + 3 * p
      if r < 2 * n then allZeroGate n b0 6 r
      else if r < 4 * n then allZeroGate n (b0 + 2 * n) (n + 11) (r - 2 * n)
      else if r < 6 * n then allZeroGate n (b0 + 4 * n) wX (r - 4 * n)
      else if r < 8 * n then allZeroGate n (b0 + 6 * n) wS0 (r - 6 * n)
      else if r < 10 * n then allZeroGate n (b0 + 8 * n) wPS0 (r - 8 * n)
      else if r < 12 * n then allZeroGate n (b0 + 10 * n) wSY (r - 10 * n)
      else if r < 13 * n then allOneGate n (b0 + 12 * n) 6 (r - 12 * n)
      else if r < 14 * n then allOneGate n (b0 + 13 * n) (n + 11) (r - 13 * n)
      else if r < 20 * n then eqVecGate n (b0 + 14 * n) wSY wY (r - 14 * n)
      else if r < 26 * n then eqVecGate n (b0 + 20 * n) wPSY wY (r - 20 * n)
      else if r < 32 * n then eqVecGate n (b0 + 26 * n) wPX wX (r - 26 * n)
      else if r < 38 * n then eqVecGate n (b0 + 32 * n) wSPX wX (r - 32 * n)
      else if r < 44 * n then eqVecGate n (b0 + 38 * n) wX wY (r - 38 * n)
      else if r < 50 * n then eqVecGate n (b0 + 44 * n) wSY wX (r - 44 * n)
      else if r < 55 * n then ltVecGate n (b0 + 50 * n) wY wX (r - 50 * n)
      else if r < 60 * n then ltVecGate n (b0 + 55 * n) wX wSY (r - 55 * n)
      else if r < 65 * n then ltVecGate n (b0 + 60 * n) wSY wX (r - 60 * n)
      else if r < 70 * n then ltVecGate n (b0 + 65 * n) wX wPX (r - 65 * n)
      else if r < 75 * n then ltVecGate n (b0 + 70 * n) wPX wY (r - 70 * n)
      else ltVecGate n (b0 + 75 * n) wY wPX (r - 75 * n) := by rfl

/-- Definitional formula for `relocFinalWire`. -/
theorem relocFinalWire_def (n s p w : ℕ) :
    relocFinalWire n s p w =
      if w = 0 then 0
      else if w = 1 then 1
      else if w < 32 then spernerFlagWire n s p (w - 2)
      else spernerW0 n + (98 * n + 3 * s + 3 * p) + (w - 32) := by rfl

/-- Output wire 0 of `spernerCircuit I` is strictly below `2 + 2 * (n + 5) + spernerSize`. -/
theorem spernerOut1_lt {n s p : ℕ} (hn : 1 ≤ n) :
    spernerOut1 n s p < 2 + 2 * (n + 5) + spernerSize n s p := by
  have h := relocFinalWire_lt (s := s) (p := p) (k := finalGateCount) hn finalOut1_lt
  dsimp only [spernerOut1, spernerSize, spernerW0] at h ⊢; omega

/-- Output wire 1 of `spernerCircuit I` is strictly below `2 + 2 * (n + 5) + spernerSize`. -/
theorem spernerOut2_lt {n s p : ℕ} (hn : 1 ≤ n) :
    spernerOut2 n s p < 2 + 2 * (n + 5) + spernerSize n s p := by
  have h := relocFinalWire_lt (s := s) (p := p) (k := finalGateCount) hn finalOut2_lt
  dsimp only [spernerOut2, spernerSize, spernerW0] at h ⊢; omega

/-- Definitional formula for `decOneGate`. -/
theorem decOneGate_def (n base inBase r : ℕ) :
    decOneGate n base inBase r =
      let w0 := spernerW0 n
      if r < 5 * n then
        let i := r / 5; let j := r % 5; let ai := inBase + i
        let bi := if i = 0 then 1 else w0 + base + 5 * (i - 1) + 3
        if j = 0 then (0, ai, 0)
        else if j = 1 then (0, bi, 0)
        else if j = 2 then (1, ai, w0 + base + 5 * i + 1)
        else if j = 3 then (1, w0 + base + 5 * i + 0, bi)
        else (2, w0 + base + 5 * i + 2, w0 + base + 5 * i + 3)
      else
        let oi := w0 + base + 5 * (r - 5 * n) + 4
        (2, oi, oi) := by rfl

/-- Definitional formula for `relocSubWire`. -/
theorem relocSubWire_def (n base : ℕ) (inWire : ℕ → ℕ) (w : ℕ) :
    relocSubWire n base inWire w =
      if w = 0 then 0 else if w = 1 then 1
      else if w < 2 + n then inWire (w - 2) else spernerW0 n + base + (w - (2 + n)) := by rfl

/-- Definitional formula for `relocSubGate`. -/
theorem relocSubGate_def (n base : ℕ) (inWire : ℕ → ℕ) (g : ℕ × ℕ × ℕ) :
    relocSubGate n base inWire g =
      (g.1, relocSubWire n base inWire g.2.1, relocSubWire n base inWire g.2.2) := by rfl

/-- Definitional formula for `copyCircGate`. -/
theorem copyCircGate_def (n sz base : ℕ) (inWire : ℕ → ℕ)
    (subG : ℕ → ℕ × ℕ × ℕ) (subO : ℕ → ℕ) (r : ℕ) :
    copyCircGate n sz base inWire subG subO r =
      if r < sz then relocSubGate n base inWire (subG r)
      else let o := relocSubWire n base inWire (subO (r - sz)); (2, o, o) := by rfl

/-- Definitional formula for `allZeroGate`. -/
theorem allZeroGate_def (n base aBase r : ℕ) :
    allZeroGate n base aBase r =
      let w0 := spernerW0 n; let i := r / 2
      if r % 2 = 0 then (0, aBase + i, 0)
      else if i = 0 then (2, w0 + base + 0, w0 + base + 0)
      else (1, w0 + base + 2 * (i - 1) + 1, w0 + base + 2 * i) := by rfl

/-- Definitional formula for `allOneGate`. -/
theorem allOneGate_def (n base aBase r : ℕ) :
    allOneGate n base aBase r =
      if r = 0 then (2, aBase, aBase)
      else (1, spernerW0 n + base + (r - 1), aBase + r) := by rfl

/-- Definitional formula for `eqVecGate`. -/
theorem eqVecGate_def (n base aBase bBase r : ℕ) :
    eqVecGate n base aBase bBase r =
      let w0 := spernerW0 n; let i := r / 6; let j := r % 6
      if j = 0 then (0, aBase + i, 0)
      else if j = 1 then (0, bBase + i, 0)
      else if j = 2 then (1, aBase + i, bBase + i)
      else if j = 3 then (1, w0 + base + 6 * i + 0, w0 + base + 6 * i + 1)
      else if j = 4 then (2, w0 + base + 6 * i + 2, w0 + base + 6 * i + 3)
      else if i = 0 then (2, w0 + base + 4, w0 + base + 4)
      else (1, w0 + base + 6 * (i - 1) + 5, w0 + base + 6 * i + 4) := by rfl

/-- Definitional formula for `ltVecGate`. -/
theorem ltVecGate_def (n base aBase bBase r : ℕ) :
    ltVecGate n base aBase bBase r =
      let w0 := spernerW0 n; let i := r / 5; let j := r % 5
      let prev := if i = 0 then 0 else w0 + base + 5 * (i - 1) + 4
      if j = 0 then (0, aBase + i, 0)
      else if j = 1 then (1, w0 + base + 5 * i + 0, bBase + i)
      else if j = 2 then (2, w0 + base + 5 * i + 0, bBase + i)
      else if j = 3 then (1, w0 + base + 5 * i + 2, prev)
      else (2, w0 + base + 5 * i + 1, w0 + base + 5 * i + 3) := by rfl

end PaperLib.Optimization.GameTheory.BimatrixPPAD

end
