module

public import PaperLib.Computability.Complexity.PPAD
public import PaperLib.Computability.Complexity.RatPoly.SumSqQuad
public import PaperLib.Optimization.GameTheory.BimatrixRational

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Encodings and Polynomial-Time Cleared-Denominator Quartics for Rational Bimatrix Games

This module constructs canonical binary bit-string encodings for two-player rational bimatrix games,
defines the total search problem `GameTheory.bimatrixNashProblem` under standard Lean axioms, and
proves that the cleared-denominator Lagrange four-square quartic sum-of-squares polynomial
`GameTheory.clearedBimatrixQuarticRatPoly` and rational strategy-slice extraction
`GameTheory.extractBimatrixStrategies` are computable in deterministic polynomial time:

- **Canonical binary encoding and total search problem**: `GameTheory.ratBimatrixGameToRatVec`,
  `GameTheory.encodeRatBimatrixGame`, `GameTheory.encodeRatBimatrixGame_injective`,
  `GameTheory.IsRatBimatrixNashWitness`, `GameTheory.exists_isRatBimatrixNashWitness`, and
  `GameTheory.bimatrixNashProblem`.
- **Cleared-denominator integer payoff matrices**: `GameTheory.matrixDenProd`,
  `GameTheory.prodOtherDen`, `GameTheory.clearedMatrix`, `GameTheory.clearedMatrix_map_intCast`,
  `GameTheory.isBimatrixNash_smul_iff`, and `GameTheory.isBimatrixNash_clearedMatrix_iff`.
- **Polynomial-time cleared-denominator quartic reduction and strategy recovery**:
  `GameTheory.clearedBimatrixQuarticPoly`, `GameTheory.clearedBimatrixQuarticRatPoly`,
  `GameTheory.computableInPolyTime_clearedBimatrixQuarticRatPoly`,
  `GameTheory.extractBimatrixStrategies`,
  `GameTheory.computableInPolyTime_extractBimatrixStrategies`,
  `GameTheory.isRatBimatrixNashWitness_extractBimatrixStrategies_of_evalRatPolyEuclid_eq_zero`, and
  cross-multiplied rational comparison `GameTheory.computableInPolyTime_rat_le`.

## Main declarations

- `GameTheory.ratBimatrixGameToRatVec`, `GameTheory.encodeRatBimatrixGame`,
  `GameTheory.encodeRatBimatrixGame_injective`, `GameTheory.IsRatBimatrixNashWitness`,
  `GameTheory.bimatrixNashProblem`.
- `GameTheory.matrixDenProd`, `GameTheory.clearedMatrix`, `GameTheory.isBimatrixNash_smul_iff`,
  `GameTheory.isBimatrixNash_clearedMatrix_iff`.
- `GameTheory.clearedBimatrixQuarticPoly`, `GameTheory.clearedBimatrixQuarticRatPoly`,
  `GameTheory.computableInPolyTime_clearedBimatrixQuarticRatPoly`,
  `GameTheory.extractBimatrixStrategies`,
  `GameTheory.computableInPolyTime_extractBimatrixStrategies`,
  `GameTheory.isRatBimatrixNashWitness_extractBimatrixStrategies_of_evalRatPolyEuclid_eq_zero`,
  `GameTheory.computableInPolyTime_rat_le`.
-/

@[expose] public section

namespace GameTheory

open scoped Matrix
open Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

/-! ### 1. Canonical Binary Encoding and Total Search Problem for Rational Bimatrix Games -/

/-- Flattens a `RatBimatrixGame` into a `Computability.RatVec` of dimension
`2 + 2 * (G.rowsMinusOne + 1) * (G.colsMinusOne + 1)` storing `G.rowsMinusOne`, `G.colsMinusOne`,
and the row-major rational entries of `G.payoff1` and `G.payoff2`. -/
def ratBimatrixGameToRatVec (G : RatBimatrixGame) : RatVec :=
  let M := G.rowsMinusOne + 1; let N := G.colsMinusOne + 1
  ⟨2 + 2 * (M * N), fun k ↦
    if k.1 = 0 then (G.rowsMinusOne : ℚ)
    else if k.1 = 1 then (G.colsMinusOne : ℚ)
    else if h1 : k.1 - 2 < M * N then
      G.payoff1 ⟨(k.1 - 2) / N, (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr h1⟩
        ⟨(k.1 - 2) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩
    else
      have hMN : 1 ≤ M * N := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have h2 : k.1 - 2 - M * N < M * N := by have := k.2; omega
      G.payoff2 ⟨(k.1 - 2 - M * N) / N, (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr h2⟩
        ⟨(k.1 - 2 - M * N) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩⟩

@[simp, grind =]
lemma fst_ratBimatrixGameToRatVec (G : RatBimatrixGame) :
    (ratBimatrixGameToRatVec G).1 =
      2 + 2 * ((G.rowsMinusOne + 1) * (G.colsMinusOne + 1)) := rfl

/-- Canonical prefix-free binary bit-string encoding of a two-player rational bimatrix game. -/
def encodeRatBimatrixGame (G : RatBimatrixGame) : List Bool :=
  encodeRatVec (ratBimatrixGameToRatVec G)

/-- Definitional equality for `encodeRatBimatrixGame`. -/
theorem encodeRatBimatrixGame_def (G : RatBimatrixGame) :
    encodeRatBimatrixGame G = encodeRatVec (ratBimatrixGameToRatVec G) := rfl

private lemma div_rowMajor {M N : ℕ} (i : Fin M) (j : Fin (N + 1)) :
    (i.1 * (N + 1) + j.1) / (N + 1) = i.1 := by
  rw [Nat.mul_comm i.1 (N + 1), Nat.mul_add_div (Nat.succ_pos N), Nat.div_eq_of_lt j.2, add_zero]

private lemma mod_rowMajor {M N : ℕ} (i : Fin M) (j : Fin (N + 1)) :
    (i.1 * (N + 1) + j.1) % (N + 1) = j.1 := by
  rw [Nat.mul_comm i.1 (N + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

private lemma lt_rowMajor {M N : ℕ} (i : Fin M) (j : Fin (N + 1)) :
    i.1 * (N + 1) + j.1 < M * (N + 1) := by
  calc i.1 * (N + 1) + j.1 < i.1 * (N + 1) + (N + 1) := Nat.add_lt_add_left j.2 _
    _ = (i.1 + 1) * (N + 1) := by ring
    _ ≤ M * (N + 1) := Nat.mul_le_mul_right (N + 1) i.2

/-- `encodeRatBimatrixGame` is injective. -/
theorem encodeRatBimatrixGame_injective : Function.Injective encodeRatBimatrixGame := by
  intro G₁ G₂ h
  have hv := encodeRatVec_injective h
  have hd : (ratBimatrixGameToRatVec G₁).1 = (ratBimatrixGameToRatVec G₂).1 :=
    congrArg Sigma.fst hv
  have hget : ∀ (p : ℕ) (hp₁ : p < (ratBimatrixGameToRatVec G₁).1)
      (hp₂ : p < (ratBimatrixGameToRatVec G₂).1),
      (ratBimatrixGameToRatVec G₁).2 ⟨p, hp₁⟩ = (ratBimatrixGameToRatVec G₂).2 ⟨p, hp₂⟩ := by
    intro p hp₁ hp₂
    cases G₁ with | mk r₁ c₁ A₁ B₁ =>
    cases G₂ with | mk r₂ c₂ A₂ B₂ =>
    have hfun : HEq (ratBimatrixGameToRatVec ⟨r₁, c₁, A₁, B₁⟩).2
        (ratBimatrixGameToRatVec ⟨r₂, c₂, A₂, B₂⟩).2 := (Sigma.ext_iff.mp hv).2
    have hidx : HEq (⟨p, hp₁⟩ : Fin (ratBimatrixGameToRatVec ⟨r₁, c₁, A₁, B₁⟩).1)
        (⟨p, hp₂⟩ : Fin (ratBimatrixGameToRatVec ⟨r₂, c₂, A₂, B₂⟩).1) :=
      (Fin.heq_ext_iff hd).mpr rfl
    exact congr_heq hfun hidx
  have hr : G₁.rowsMinusOne = G₂.rowsMinusOne :=
    Nat.cast_injective (hget 0 (by simp) (by simp) : (_ : ℚ) = _)
  have hc : G₁.colsMinusOne = G₂.colsMinusOne :=
    Nat.cast_injective (hget 1 (by simp; omega) (by simp; omega) : (_ : ℚ) = _)
  cases G₁ with | mk r₁ c₁ A₁ B₁ =>
  cases G₂ with | mk r₂ c₂ A₂ B₂ =>
  dsimp only at hr hc; subst hr; subst hc; congr 1 <;> ext i j
  · let r := i.1 * (c₁ + 1) + j.1
    have hr_lt : r < (r₁ + 1) * (c₁ + 1) := lt_rowMajor i j
    have hent := hget (2 + r) (by simp; omega) (by simp; omega)
    dsimp only [ratBimatrixGameToRatVec] at hent
    simp only [show 2 + r ≠ 0 by omega, show 2 + r ≠ 1 by omega, ↓reduceIte,
      show 2 + r - 2 = r by omega, hr_lt, ↓reduceDIte] at hent
    simpa [r, div_rowMajor i j, mod_rowMajor i j] using hent
  · let r := i.1 * (c₁ + 1) + j.1
    have hr_lt : r < (r₁ + 1) * (c₁ + 1) := lt_rowMajor i j
    have hent := hget (2 + (r₁ + 1) * (c₁ + 1) + r) (by simp; omega) (by simp; omega)
    dsimp only [ratBimatrixGameToRatVec] at hent
    have hn1 : 2 + (r₁ + 1) * (c₁ + 1) + r ≠ 0 := by omega
    have hn2 : 2 + (r₁ + 1) * (c₁ + 1) + r ≠ 1 := by omega
    have hn3 : ¬ (2 + (r₁ + 1) * (c₁ + 1) + r - 2 < (r₁ + 1) * (c₁ + 1)) := by omega
    have hsub : 2 + (r₁ + 1) * (c₁ + 1) + r - 2 - (r₁ + 1) * (c₁ + 1) = r := by omega
    simp only [hn1, hn2, ↓reduceIte, hn3, ↓reduceDIte, hsub] at hent
    simpa [r, div_rowMajor i j, mod_rowMajor i j] using hent

/-- Valid rational mixed-strategy equilibrium witness pair `(w₁, w₂) : RatVec × RatVec` for a
two-player rational bimatrix game `G`. -/
def IsRatBimatrixNashWitness (G : RatBimatrixGame) (w : RatVec × RatVec) : Prop :=
  ∃ (x : Fin (G.rowsMinusOne + 1) → ℚ) (y : Fin (G.colsMinusOne + 1) → ℚ),
    w.1 = ⟨G.rowsMinusOne + 1, x⟩ ∧ w.2 = ⟨G.colsMinusOne + 1, y⟩ ∧ G.IsNash x y

/-- Definitional equality for `IsRatBimatrixNashWitness`. -/
theorem isRatBimatrixNashWitness_def (G : RatBimatrixGame) (w : RatVec × RatVec) :
    IsRatBimatrixNashWitness G w =
      (∃ (x : Fin (G.rowsMinusOne + 1) → ℚ) (y : Fin (G.colsMinusOne + 1) → ℚ),
        w.1 = ⟨G.rowsMinusOne + 1, x⟩ ∧ w.2 = ⟨G.colsMinusOne + 1, y⟩ ∧ G.IsNash x y) := rfl

@[simp, grind =]
lemma isRatBimatrixNashWitness_iff {G : RatBimatrixGame} {w : RatVec × RatVec} :
    IsRatBimatrixNashWitness G w ↔
      ∃ (x : Fin (G.rowsMinusOne + 1) → ℚ) (y : Fin (G.colsMinusOne + 1) → ℚ),
        w.1 = ⟨G.rowsMinusOne + 1, x⟩ ∧ w.2 = ⟨G.colsMinusOne + 1, y⟩ ∧ G.IsNash x y := Iff.rfl

/-- Unconditional totality of two-player rational bimatrix Nash equilibrium search (via the
Weyl–Vorob'ev rationality theorem `RatBimatrixGame.exists_rat_isNash`). -/
theorem exists_isRatBimatrixNashWitness (G : RatBimatrixGame) :
    ∃ w : RatVec × RatVec, IsRatBimatrixNashWitness G w := by
  obtain ⟨x, y, hxy⟩ := G.exists_rat_isNash
  exact ⟨(⟨G.rowsMinusOne + 1, x⟩, ⟨G.colsMinusOne + 1, y⟩), x, y, rfl, rfl, hxy⟩

/-- Canonical total search problem `BimatrixNash` of computing a rational mixed-strategy Nash
equilibrium of a two-player rational bimatrix game. -/
def bimatrixNashProblem : TotalSearchProblem RatBimatrixGame (RatVec × RatVec) :=
  ⟨IsRatBimatrixNashWitness, exists_isRatBimatrixNashWitness⟩

/-- Definitional equality for `bimatrixNashProblem`. -/
theorem bimatrixNashProblem_def :
    bimatrixNashProblem = ⟨IsRatBimatrixNashWitness, exists_isRatBimatrixNashWitness⟩ := rfl

@[simp, grind =]
lemma bimatrixNashProblem_rel (G : RatBimatrixGame) (w : RatVec × RatVec) :
    bimatrixNashProblem.rel G w ↔ IsRatBimatrixNashWitness G w := Iff.rfl

/-! ### 2. Polynomial-Time Extraction of Dimensions and Cleared-Denominator Payoffs -/

private lemma computableInPolyTime_ratBimatrixGameToRatVec :
    ComputableInPolyTime encodeRatBimatrixGame encodeRatVec ratBimatrixGameToRatVec :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma count_lt_eq_of_lt {D M : ℕ} (hM : M < D) :
    ((List.range D).filter fun t ↦ decide (t + 1 ≤ M)).length = M := by
  induction D with
  | zero => omega
  | succ d ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    by_cases hlt : M < d
    · rw [ih hlt, ite_eq_right (by simp; omega), List.length_nil, Nat.add_zero]
    · obtain rfl : M = d := by omega
      have hall : (List.range M).filter (fun t ↦ decide (t + 1 ≤ M)) = List.range M :=
        List.filter_eq_self.mpr fun t ht ↦ decide_eq_true (by rw [List.mem_range] at ht; omega)
      rw [hall, List.length_range, ite_eq_right (by simp), List.length_nil, Nat.add_zero]

private lemma computableInPolyTime_unary_of_natBits_bounded {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (D M : α → ℕ) (hD : ComputableInPolyTime ea unaryUnit D)
    (hM : ComputableInPolyTime ea (id : List Bool → List Bool) (fun a ↦ encodeBinaryNat (M a)))
    (hbound : ∀ a, M a < D a) :
    ComputableInPolyTime ea unaryUnit M := by
  have ht1 := (psnd (ea := ea).comp computableInPolyTime_succ_unary).comp
    computableInPolyTime_encodeBinaryNat
  have hcond := ((ht1.prodMk (pfst.comp hM)).comp computableInPolyTime_leBinaryNatBits).of_eq
    fun q ↦ leBinaryNatBits_encodeBinaryNat (q.2 + 1) (M q.1)
  exact (hD.count_lt hcond).of_eq fun a ↦ count_lt_eq_of_lt (hbound a)

/-- Extracting `G.rowsMinusOne` in unary from `encodeRatBimatrixGame` is computable in polynomial
time. -/
theorem computableInPolyTime_rowsMinusOne :
    ComputableInPolyTime encodeRatBimatrixGame unaryUnit RatBimatrixGame.rowsMinusOne := by
  have hD := computableInPolyTime_ratBimatrixGameToRatVec.comp computableInPolyTime_ratVec_dim
  have hent0 : ComputableInPolyTime encodeRatBimatrixGame encodeBinaryRat
      (fun G ↦ (G.rowsMinusOne : ℚ)) :=
    ((computableInPolyTime_ratBimatrixGameToRatVec.prodMk (pconst 0)).comp
      computableInPolyTime_ratVec_entry).of_eq fun G ↦ by
        dsimp only [Function.comp_apply]
        rw [dite_eq_left (by simp [fst_ratBimatrixGameToRatVec])]; rfl
  refine computableInPolyTime_unary_of_natBits_bounded _ _ hD
    ((computableInPolyTime_rat_numAbsBits hent0).of_eq fun _ ↦ by simp) fun G ↦ ?_
  have := Nat.le_mul_of_pos_right (G.rowsMinusOne + 1) (Nat.add_one_pos G.colsMinusOne)
  simp only [Function.comp_apply, fst_ratBimatrixGameToRatVec]; omega

/-- Extracting `G.colsMinusOne` in unary from `encodeRatBimatrixGame` is computable in polynomial
time. -/
theorem computableInPolyTime_colsMinusOne :
    ComputableInPolyTime encodeRatBimatrixGame unaryUnit RatBimatrixGame.colsMinusOne := by
  have hD := computableInPolyTime_ratBimatrixGameToRatVec.comp computableInPolyTime_ratVec_dim
  have hent1 : ComputableInPolyTime encodeRatBimatrixGame encodeBinaryRat
      (fun G ↦ (G.colsMinusOne : ℚ)) :=
    ((computableInPolyTime_ratBimatrixGameToRatVec.prodMk (pconst 1)).comp
      computableInPolyTime_ratVec_entry).of_eq fun G ↦ by
        dsimp only [Function.comp_apply]
        rw [dite_eq_left (by simp [fst_ratBimatrixGameToRatVec]; omega)]; rfl
  refine computableInPolyTime_unary_of_natBits_bounded _ _ hD
    ((computableInPolyTime_rat_numAbsBits hent1).of_eq fun _ ↦ by simp) fun G ↦ ?_
  have := Nat.mul_le_mul_right (G.colsMinusOne + 1) (Nat.add_one_pos G.rowsMinusOne)
  simp only [Function.comp_apply, fst_ratBimatrixGameToRatVec]; omega

/-- Extracting the row action count `G.rowsMinusOne + 1` in unary in polynomial time. -/
theorem computableInPolyTime_rowCount :
    ComputableInPolyTime encodeRatBimatrixGame unaryUnit (fun G ↦ G.rowsMinusOne + 1) :=
  computableInPolyTime_rowsMinusOne.comp computableInPolyTime_succ_unary

/-- Extracting the column action count `G.colsMinusOne + 1` in unary in polynomial time. -/
theorem computableInPolyTime_colCount :
    ComputableInPolyTime encodeRatBimatrixGame unaryUnit (fun G ↦ G.colsMinusOne + 1) :=
  computableInPolyTime_colsMinusOne.comp computableInPolyTime_succ_unary

/-- Row-major rational entry lookup into `G.payoff1` (returning `0` out of bounds). -/
def ratBimatrixPayoff1Flat (G : RatBimatrixGame) (r : ℕ) : ℚ :=
  let M := G.rowsMinusOne + 1; let N := G.colsMinusOne + 1
  if hr : r < M * N then
    G.payoff1 ⟨r / N, (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hr⟩
      ⟨r % N, Nat.mod_lt _ (Nat.succ_pos _)⟩
  else 0

/-- Row-major rational entry lookup into `G.payoff2` (returning `0` out of bounds). -/
def ratBimatrixPayoff2Flat (G : RatBimatrixGame) (r : ℕ) : ℚ :=
  let M := G.rowsMinusOne + 1; let N := G.colsMinusOne + 1
  if hr : r < M * N then
    G.payoff2 ⟨r / N, (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hr⟩
      ⟨r % N, Nat.mod_lt _ (Nat.succ_pos _)⟩
  else 0

@[simp, grind =]
lemma ratBimatrixPayoff2Flat_rowMajor (G : RatBimatrixGame)
    (i : Fin (G.rowsMinusOne + 1)) (j : Fin (G.colsMinusOne + 1)) :
    ratBimatrixPayoff2Flat G (i.1 * (G.colsMinusOne + 1) + j.1) = G.payoff2 i j := by
  dsimp only [ratBimatrixPayoff2Flat]
  rw [dite_eq_left (lt_rowMajor i j),
    show (⟨(i.1 * (G.colsMinusOne + 1) + j.1) / (G.colsMinusOne + 1), _⟩ :
      Fin (G.rowsMinusOne + 1)) = i from Fin.ext (div_rowMajor i j),
    show (⟨(i.1 * (G.colsMinusOne + 1) + j.1) % (G.colsMinusOne + 1), _⟩ :
      Fin (G.colsMinusOne + 1)) = j from Fin.ext (mod_rowMajor i j)]

/-- `ratBimatrixPayoff1Flat` is computable in polynomial time. -/
theorem computableInPolyTime_ratBimatrixPayoff1Flat :
    ComputableInPolyTime (encodeProdList encodeRatBimatrixGame unaryUnit) encodeBinaryRat
      (fun p ↦ ratBimatrixPayoff1Flat p.1 p.2) := by
  let enc := encodeProdList encodeRatBimatrixGame unaryUnit
  have hMN := (((pfst (eb := unaryUnit)).comp computableInPolyTime_rowCount).prodMk
    ((pfst (eb := unaryUnit)).comp computableInPolyTime_colCount)).comp
      computableInPolyTime_mul_unary
  have hin := (psnd.prodMk hMN).comp computableInPolyTime_lt_unary
  have hidx := ((pconst (ea := enc) 2).prodMk psnd).comp computableInPolyTime_add_unary
  have hread := (((pfst (eb := unaryUnit)).comp computableInPolyTime_ratBimatrixGameToRatVec).prodMk
    hidx).comp computableInPolyTime_ratVec_entry
  refine (ComputableInPolyTime.ite hin hread (pconst (ea := enc) (0 : ℚ))).of_eq fun ⟨G, r⟩ ↦ ?_
  dsimp only [ratBimatrixPayoff1Flat, Function.comp_apply]
  by_cases hr : r < (G.rowsMinusOne + 1) * (G.colsMinusOne + 1)
  · have hlt : 2 + r < (ratBimatrixGameToRatVec G).1 := by
      rw [fst_ratBimatrixGameToRatVec]; omega
    rw [ite_eq_left (decide_eq_true hr), dite_eq_left hlt, dite_eq_left hr]
    dsimp only [ratBimatrixGameToRatVec]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
    simp [show 2 + r - 2 = r by omega]
  · simp [hr]

/-- `ratBimatrixPayoff2Flat` is computable in polynomial time. -/
theorem computableInPolyTime_ratBimatrixPayoff2Flat :
    ComputableInPolyTime (encodeProdList encodeRatBimatrixGame unaryUnit) encodeBinaryRat
      (fun p ↦ ratBimatrixPayoff2Flat p.1 p.2) := by
  let enc := encodeProdList encodeRatBimatrixGame unaryUnit
  have hMN := (((pfst (eb := unaryUnit)).comp computableInPolyTime_rowCount).prodMk
    ((pfst (eb := unaryUnit)).comp computableInPolyTime_colCount)).comp
      computableInPolyTime_mul_unary
  have hin := (psnd.prodMk hMN).comp computableInPolyTime_lt_unary
  have hidx := (((pconst (ea := enc) 2).prodMk hMN).comp computableInPolyTime_add_unary
    |>.prodMk psnd).comp computableInPolyTime_add_unary
  have hread := (((pfst (eb := unaryUnit)).comp computableInPolyTime_ratBimatrixGameToRatVec).prodMk
    hidx).comp computableInPolyTime_ratVec_entry
  refine (ComputableInPolyTime.ite hin hread (pconst (ea := enc) (0 : ℚ))).of_eq fun ⟨G, r⟩ ↦ ?_
  dsimp only [ratBimatrixPayoff2Flat, Function.comp_apply]
  by_cases hr : r < (G.rowsMinusOne + 1) * (G.colsMinusOne + 1)
  · have hlt : 2 + (G.rowsMinusOne + 1) * (G.colsMinusOne + 1) + r <
        (ratBimatrixGameToRatVec G).1 := by
      rw [fst_ratBimatrixGameToRatVec]; omega
    rw [ite_eq_left (decide_eq_true hr), dite_eq_left hlt, dite_eq_left hr]
    dsimp only [ratBimatrixGameToRatVec]
    have hn1 : 2 + (G.rowsMinusOne + 1) * (G.colsMinusOne + 1) + r ≠ 0 := by omega
    have hn2 : 2 + (G.rowsMinusOne + 1) * (G.colsMinusOne + 1) + r ≠ 1 := by omega
    have hn3 : ¬ (2 + (G.rowsMinusOne + 1) * (G.colsMinusOne + 1) + r - 2 <
        (G.rowsMinusOne + 1) * (G.colsMinusOne + 1)) := by omega
    have hsub : 2 + (G.rowsMinusOne + 1) * (G.colsMinusOne + 1) + r - 2 -
        (G.rowsMinusOne + 1) * (G.colsMinusOne + 1) = r := by omega
    rw [ite_eq_right hn1, ite_eq_right hn2, dite_eq_right hn3]
    simp [hsub]
  · simp [hr]

/-- Product of all entry denominators of `A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ` in row-major
order. -/
def matrixDenProd {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) : ℕ :=
  ∏ r ∈ Finset.range ((m + 1) * (n + 1)),
    if hr : r < (m + 1) * (n + 1) then
      (A ⟨r / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hr⟩
        ⟨r % (n + 1), Nat.mod_lt r (Nat.succ_pos n)⟩).den
    else 1

/-- `matrixDenProd A` is strictly positive. -/
theorem matrixDenProd_pos {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    0 < matrixDenProd A :=
  Finset.prod_pos fun r hr ↦ by simp [Finset.mem_range.mp hr, Rat.den_pos]

/-- Product of all entry denominators of `A` at row-major positions `r ≠ i * (n + 1) + j`. -/
def prodOtherDen {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : ℕ :=
  ∏ r ∈ Finset.range ((m + 1) * (n + 1)),
    if r = i.1 * (n + 1) + j.1 then 1
    else if hr : r < (m + 1) * (n + 1) then
      (A ⟨r / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hr⟩
        ⟨r % (n + 1), Nat.mod_lt r (Nat.succ_pos n)⟩).den
    else 1

/-- Cleared-denominator integer matrix `A'_{i, j} := A_{i, j}.num * prodOtherDen A i j`. -/
def clearedMatrix {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦ (A i j).num * (prodOtherDen A i j : ℤ)

@[simp, grind =]
lemma clearedMatrix_apply {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    clearedMatrix A i j = (A i j).num * (prodOtherDen A i j : ℤ) := rfl

private lemma den_mul_prodOtherDen {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (A i j).den * prodOtherDen A i j = matrixDenProd A := by
  let r₀ := i.1 * (n + 1) + j.1
  have hr₀ : r₀ ∈ Finset.range ((m + 1) * (n + 1)) := Finset.mem_range.mpr (lt_rowMajor i j)
  let f : ℕ → ℕ := fun r ↦
    if hr : r < (m + 1) * (n + 1) then
      (A ⟨r / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hr⟩
        ⟨r % (n + 1), Nat.mod_lt r (Nat.succ_pos n)⟩).den
    else 1
  change (A i j).den * _ = ∏ r ∈ Finset.range ((m + 1) * (n + 1)), f r
  rw [← Finset.mul_prod_erase (Finset.range ((m + 1) * (n + 1))) f hr₀]
  have hf_r₀ : f r₀ = (A i j).den := by
    have hi' : (⟨r₀ / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (lt_rowMajor i j)⟩ :
        Fin (m + 1)) = i := Fin.ext (div_rowMajor i j)
    have hj' : (⟨r₀ % (n + 1), Nat.mod_lt r₀ (Nat.succ_pos n)⟩ : Fin (n + 1)) = j :=
      Fin.ext (mod_rowMajor i j)
    dsimp only [f]; rw [dite_eq_left (lt_rowMajor i j), hi', hj']
  rw [hf_r₀]; congr 1
  rw [prodOtherDen, ← Finset.mul_prod_erase (Finset.range ((m + 1) * (n + 1))) _ hr₀]
  rw [ite_eq_left rfl, one_mul]
  exact Finset.prod_congr rfl fun r hr ↦ ite_eq_right (Finset.ne_of_mem_erase hr)

/-- Casting `clearedMatrix A` to `ℚ` equals `(matrixDenProd A : ℚ) • A`. -/
theorem clearedMatrix_map_intCast {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    (clearedMatrix A).map (Int.cast : ℤ → ℚ) = (matrixDenProd A : ℚ) • A := by
  ext i j
  simp only [Matrix.map_apply, clearedMatrix_apply, Int.cast_mul, Int.cast_natCast,
    Matrix.smul_apply, smul_eq_mul]
  have hden_ne : ((A i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A i j).den_ne_zero
  have hnum : ((A i j).num : ℚ) = A i j * (A i j).den :=
    (div_eq_iff hden_ne).mp (Rat.num_div_den (A i j))
  rw [hnum, ← den_mul_prodOtherDen A i j, Nat.cast_mul]; ring

/-- Positive row/column rescaling preserves `IsBimatrixNash` over any linearly ordered strictly
ordered commutative ring. -/
theorem isBimatrixNash_smul_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} {A B : Matrix (Fin m) (Fin n) K} {c₁ c₂ : K} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {x : Fin m → K} {y : Fin n → K} :
    IsBimatrixNash (c₁ • A) (c₂ • B) x y ↔ IsBimatrixNash A B x y := by
  have hAy (i : Fin m) : ((c₁ • A) *ᵥ y) i = c₁ * (A *ᵥ y) i := by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hxAy : x ⬝ᵥ ((c₁ • A) *ᵥ y) = c₁ * (x ⬝ᵥ (A *ᵥ y)) := by
    simp only [dotProduct, hAy, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hBx (j : Fin n) : ((c₂ • B)ᵀ *ᵥ x) j = c₂ * (Bᵀ *ᵥ x) j := by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hyBx : y ⬝ᵥ ((c₂ • B)ᵀ *ᵥ x) = c₂ * (y ⬝ᵥ (Bᵀ *ᵥ x)) := by
    simp only [dotProduct, hBx, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [isBimatrixNash_iff, hAy, hxAy, hBx, hyBx, mul_le_mul_iff_right₀ hc₁,
    mul_le_mul_iff_right₀ hc₂]

/-- `IsBimatrixNash` on `(clearedMatrix A, clearedMatrix B)` over `ℚ` coincides with
`IsBimatrixNash A B`. -/
theorem isBimatrixNash_clearedMatrix_iff {m n : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ)
    {x : Fin (m + 1) → ℚ} {y : Fin (n + 1) → ℚ} :
    IsBimatrixNash ((clearedMatrix A).map (Int.cast : ℤ → ℚ))
        ((clearedMatrix B).map (Int.cast : ℤ → ℚ)) x y ↔
      IsBimatrixNash A B x y := by
  rw [clearedMatrix_map_intCast, clearedMatrix_map_intCast]
  exact isBimatrixNash_smul_iff (Nat.cast_pos.mpr (matrixDenProd_pos A))
    (Nat.cast_pos.mpr (matrixDenProd_pos B))

/-- Quartic sum-of-squares polynomial in `bimatrixQuadDim G.rowsMinusOne G.colsMinusOne` variables
associated to the cleared-denominator integer payoff matrices of `G : RatBimatrixGame`. -/
noncomputable def clearedBimatrixQuarticPoly (G : RatBimatrixGame) :
    MvPolynomial (Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne)) ℚ :=
  bimatrixQuarticPoly ((clearedMatrix G.payoff1).map (Int.cast : ℤ → ℚ))
    ((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ))

/-- Dense `RatPolyOfDegreeLE 4` packaging of `clearedBimatrixQuarticPoly G`. -/
noncomputable def clearedBimatrixQuarticRatPoly (G : RatBimatrixGame) : RatPolyOfDegreeLE 4 :=
  ⟨bimatrixQuadDim G.rowsMinusOne G.colsMinusOne, clearedBimatrixQuarticPoly G,
    totalDegree_bimatrixQuarticPoly_le _ _⟩

@[simp, grind =]
lemma fst_clearedBimatrixQuarticRatPoly (G : RatBimatrixGame) :
    (clearedBimatrixQuarticRatPoly G).1 = bimatrixQuadDim G.rowsMinusOne G.colsMinusOne := rfl

/-- Over any linearly ordered strictly ordered commutative `ℚ`-algebra `K`,
`clearedBimatrixQuarticPoly G` evaluates nonnegatively everywhere. -/
theorem aeval_clearedBimatrixQuarticPoly_nonneg {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Algebra ℚ K] (G : RatBimatrixGame)
    (z : Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne) → K) :
    0 ≤ MvPolynomial.aeval z (clearedBimatrixQuarticPoly G) :=
  aeval_bimatrixQuarticPoly_nonneg _ _ z

/-- For every `G : RatBimatrixGame`, `clearedBimatrixQuarticRatPoly G` evaluates nonnegatively on
`EuclideanSpace ℝ (Fin (clearedBimatrixQuarticRatPoly G).1)`. -/
theorem evalRatPolyEuclid_clearedBimatrixQuarticRatPoly_nonneg (G : RatBimatrixGame)
    (v : EuclideanSpace ℝ (Fin (clearedBimatrixQuarticRatPoly G).1)) :
    0 ≤ evalRatPolyEuclid (clearedBimatrixQuarticRatPoly G).2.1 v := by
  rw [evalRatPolyEuclid_def]; exact aeval_clearedBimatrixQuarticPoly_nonneg G (fun i ↦ v.ofLp i)

/-- Every `G : RatBimatrixGame` admits a rational vector `z` where `clearedBimatrixQuarticPoly G`
vanishes. -/
theorem exists_rat_eval_clearedBimatrixQuarticPoly_eq_zero (G : RatBimatrixGame) :
    ∃ z : Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne) → ℚ,
      MvPolynomial.eval z (clearedBimatrixQuarticPoly G) = 0 :=
  exists_rat_eval_bimatrixQuarticPoly_eq_zero _ _

/-- Every rational zero `z` of `clearedBimatrixQuarticPoly G` projects onto a rational Nash
equilibrium `(fun i ↦ z (bimatrixRowVar i), fun j ↦ z (bimatrixColVar j))` of `G`. -/
theorem isNash_of_eval_clearedBimatrixQuarticPoly_eq_zero {G : RatBimatrixGame}
    {z : Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne) → ℚ}
    (hz : MvPolynomial.eval z (clearedBimatrixQuarticPoly G) = 0) :
    G.IsNash (fun i ↦ z (bimatrixRowVar i)) (fun j ↦ z (bimatrixColVar j)) :=
  (isBimatrixNash_clearedMatrix_iff G.payoff1 G.payoff2).mp
    (isBimatrixNash_of_eval_bimatrixQuarticPoly_eq_zero hz)

/-! ### 3. Polynomial-Time Construction of `clearedBimatrixQuarticRatPoly` and Strategy Recovery -/

private lemma computableInPolyTime_rat_numIntCast {α αΓ : Type} {ea : α → List αΓ} {q : α → ℚ}
    (hq : ComputableInPolyTime ea encodeBinaryRat q) :
    ComputableInPolyTime ea encodeBinaryRat (fun a ↦ ((q a).num : ℚ)) := by
  have hsgn := computableInPolyTime_rat_isNeg hq
  have hmag := computableInPolyTime_rat_numAbsBits hq
  refine ((hsgn.prodMk hmag).comp computableInPolyTime_signedBitsToRat).of_eq fun a ↦ ?_
  dsimp only [Function.comp_apply]
  rw [signedBitsToRat_def, decodeBinaryBits_encodeBinaryNat]
  have hlt_iff : q a < 0 ↔ (q a).num < 0 := by
    have hd : (0 : ℚ) < (q a).den := Nat.cast_pos.mpr (q a).den_pos
    conv_lhs => rw [← Rat.num_div_den (q a)]
    rw [div_lt_iff₀ hd, zero_mul]; exact Int.cast_lt_zero (R := ℚ)
  by_cases hlt : q a < 0
  · have hn : (q a).num < 0 := hlt_iff.mp hlt
    have hcast : (((q a).num.natAbs : ℕ) : ℚ) = -((q a).num : ℚ) := by
      simpa [Int.cast_natCast, Int.cast_neg] using
        congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonpos hn.le)
    simp [hlt, hcast]
  · have hn : 0 ≤ (q a).num := not_lt.mp (mt hlt_iff.mpr hlt)
    have hcast : (((q a).num.natAbs : ℕ) : ℚ) = ((q a).num : ℚ) := by
      simpa [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonneg hn)
    simp [hlt, hcast]

/-- Cross-multiplied rational inequality test `a ↦ decide (p a ≤ q a)` is computable in polynomial
time whenever `p` and `q` are polynomial-time computable in `encodeBinaryRat`. -/
theorem computableInPolyTime_rat_le {α αΓ : Type} {ea : α → List αΓ} {p q : α → ℚ}
    (hp : ComputableInPolyTime ea encodeBinaryRat p)
    (hq : ComputableInPolyTime ea encodeBinaryRat q) :
    ComputableInPolyTime ea encodeBool (fun a ↦ decide (p a ≤ q a)) := by
  have hp_num := computableInPolyTime_rat_numIntCast hp
  have hq_num := computableInPolyTime_rat_numIntCast hq
  have hp_den : ComputableInPolyTime ea encodeBinaryRat (fun a ↦ (((p a).den : ℤ) : ℚ)) :=
    (computableInPolyTime_intCast_of_natBits (computableInPolyTime_rat_denBits hp)).of_eq
      fun _ ↦ by simp
  have hq_den : ComputableInPolyTime ea encodeBinaryRat (fun a ↦ (((q a).den : ℤ) : ℚ)) :=
    (computableInPolyTime_intCast_of_natBits (computableInPolyTime_rat_denBits hq)).of_eq
      fun _ ↦ by simp
  have hdiff := computableInPolyTime_intCast_sub
    (computableInPolyTime_intCast_mul hq_num hp_den)
    (computableInPolyTime_intCast_mul hp_num hq_den)
  refine (computableInPolyTime_rat_isNeg hdiff).not.of_eq fun a ↦ ?_
  have hpd : (0 : ℚ) < (p a).den := Nat.cast_pos.mpr (p a).den_pos
  have hqd : (0 : ℚ) < (q a).den := Nat.cast_pos.mpr (q a).den_pos
  have hiff : p a ≤ q a ↔
      ¬ (((q a).num : ℚ) * (p a).den - (p a).num * (q a).den < 0) := by
    rw [not_lt, sub_nonneg]
    conv_lhs => rw [← Rat.num_div_den (p a), ← Rat.num_div_den (q a)]
    exact div_le_div_iff₀ hpd hqd
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  by_cases h : p a ≤ q a
  · simp [h, hiff.mp h]
  · simp [h, not_not.mp fun hn ↦ h (hiff.mpr hn)]

private def clearedEntryFlat (sel : ∀ G : RatBimatrixGame,
    Matrix (Fin (G.rowsMinusOne + 1)) (Fin (G.colsMinusOne + 1)) ℚ)
    (G : RatBimatrixGame) (i j : ℕ) : ℤ :=
  if hi : i < G.rowsMinusOne + 1 then
    if hj : j < G.colsMinusOne + 1 then clearedMatrix (sel G) ⟨i, hi⟩ ⟨j, hj⟩ else 0
  else 0

private lemma computableInPolyTime_clearedEntryFlat
    (sel : ∀ G : RatBimatrixGame,
      Matrix (Fin (G.rowsMinusOne + 1)) (Fin (G.colsMinusOne + 1)) ℚ)
    (flat : RatBimatrixGame → ℕ → ℚ)
    (hflat : ComputableInPolyTime (encodeProdList encodeRatBimatrixGame unaryUnit)
      encodeBinaryRat (fun p ↦ flat p.1 p.2))
    (hspec : ∀ (G : RatBimatrixGame) (r : ℕ)
      (hr : r < (G.rowsMinusOne + 1) * (G.colsMinusOne + 1)),
      flat G r = sel G ⟨r / (G.colsMinusOne + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hr⟩
        ⟨r % (G.colsMinusOne + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) :
    ComputableInPolyTime
      (encodeProdList encodeRatBimatrixGame (encodeProdList unaryUnit unaryUnit))
      encodeBinaryRat (fun p ↦ (clearedEntryFlat sel p.1 p.2.1 p.2.2 : ℚ)) := by
  let enc := encodeProdList encodeRatBimatrixGame (encodeProdList unaryUnit unaryUnit)
  let encL := encodeProdList enc unaryUnit
  have hM : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.rowsMinusOne + 1) :=
    pfst.comp computableInPolyTime_rowCount
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.colsMinusOne + 1) :=
    pfst.comp computableInPolyTime_colCount
  have hi : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.1) := psnd.comp pfst
  have hj : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.2) := psnd.comp psnd
  have hin_i := (hi.prodMk hM).comp computableInPolyTime_lt_unary
  have hin_j := (hj.prodMk hN).comp computableInPolyTime_lt_unary
  have hr₀ := (((hi.prodMk hN).comp computableInPolyTime_mul_unary).prodMk hj).comp
    computableInPolyTime_add_unary
  have hMN := (hM.prodMk hN).comp computableInPolyTime_mul_unary
  have hnum := computableInPolyTime_rat_numIntCast ((pfst.prodMk hr₀).comp hflat)
  have hG_L : ComputableInPolyTime encL encodeRatBimatrixGame (fun q ↦ q.1.1) := pfst.comp pfst
  have heq_r := (psnd.prodMk (pfst.comp hr₀)).comp computableInPolyTime_eq_unary
  have hden_r := computableInPolyTime_rat_denBits ((hG_L.prodMk psnd).comp hflat)
  let F : ((RatBimatrixGame × (ℕ × ℕ)) × ℕ) → ℕ := fun q ↦
    if q.2 = q.1.2.1 * (q.1.1.colsMinusOne + 1) + q.1.2.2 then 1 else (flat q.1.1 q.2).den
  have hF : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNat (F q)) :=
    (ComputableInPolyTime.ite heq_r (pconst (ea := encL) [true]) hden_r).of_eq fun q ↦ by
      dsimp only [F, Function.comp_apply]
      by_cases h : q.2 = q.1.2.1 * (q.1.1.colsMinusOne + 1) + q.1.2.2 <;>
        simp [h, encodeBinaryNat_def, Nat.one_bits]
  have hprod := computableInPolyTime_intCast_of_natBits
    (computableInPolyTime_encodeBinaryNat_prod_range
      (fun p : RatBimatrixGame × (ℕ × ℕ) ↦ (p.1.rowsMinusOne + 1) * (p.1.colsMinusOne + 1))
      F hMN hF)
  refine (ComputableInPolyTime.ite (hin_i.and hin_j)
    (computableInPolyTime_intCast_mul hnum hprod) (pconst (ea := enc) (0 : ℚ))).of_eq
    fun ⟨G, i, j⟩ ↦ ?_
  dsimp only [clearedEntryFlat, Function.comp_apply]
  by_cases hi_lt : i < G.rowsMinusOne + 1
  · by_cases hj_lt : j < G.colsMinusOne + 1
    · have hr₀_lt : i * (G.colsMinusOne + 1) + j < (G.rowsMinusOne + 1) * (G.colsMinusOne + 1) :=
        lt_rowMajor ⟨i, hi_lt⟩ ⟨j, hj_lt⟩
      have hp_eq : flat G (i * (G.colsMinusOne + 1) + j) = sel G ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ := by
        rw [hspec G (i * (G.colsMinusOne + 1) + j) hr₀_lt]
        congr 1; exacts [Fin.ext (div_rowMajor ⟨i, hi_lt⟩ ⟨j, hj_lt⟩),
          Fin.ext (mod_rowMajor ⟨i, hi_lt⟩ ⟨j, hj_lt⟩)]
      have hpr_eq : (∏ r ∈ Finset.range ((G.rowsMinusOne + 1) * (G.colsMinusOne + 1)),
          F ((G, (i, j)), r)) = prodOtherDen (sel G) ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ :=
        Finset.prod_congr rfl fun r hr ↦ by
          have hr' := Finset.mem_range.mp hr
          dsimp only [F]; simp [hr', hspec G r hr']
      simp [hi_lt, hj_lt, hp_eq, hpr_eq, clearedMatrix_apply]
    · simp [hi_lt, hj_lt]
  · simp [hi_lt]

private def bimatrixQuadCount (G : RatBimatrixGame) : ℕ :=
  2 + 2 * (G.rowsMinusOne + 1) + 2 * (G.colsMinusOne + 1)

private lemma length_bimatrixQuadPolys {m n : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    (bimatrixQuadPolys A B).length = 2 + 2 * (m + 1) + 2 * (n + 1) := by
  rw [bimatrixQuadPolys_def]
  simp only [List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange]; omega

private noncomputable def clearedQuadPolyAt (G : RatBimatrixGame)
    (r : Fin (bimatrixQuadCount G)) :
    MvPolynomial (Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne)) ℚ :=
  let l := bimatrixQuadPolys ((clearedMatrix G.payoff1).map (Int.cast : ℤ → ℚ))
    ((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ))
  l[r.1]'(by rw [length_bimatrixQuadPolys]; exact r.2)

private lemma list_sum_sq_eq_fin_sum {R : Type*} [CommRing R] (l : List R) :
    (l.map (· ^ 2)).sum = ∑ r : Fin l.length, 1 * l[r.1] ^ 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, one_mul] at ih ⊢
    rw [ih]

private def bimatrixQuadIntCoeff (p : (RatBimatrixGame × ℕ) × List ℕ) : ℤ :=
  let G := p.1.1; let r := p.1.2; let vs := p.2
  let M := G.rowsMinusOne + 1; let N := G.colsMinusOne + 1
  let len := vs.length; let u := vs.getD 0 0; let v := vs.getD 1 0
  if r = 0 then
    if len = 0 then -1 else if len = 1 ∧ u < M then 1 else 0
  else if r = 1 then
    if len = 0 then -1 else if len = 1 ∧ M ≤ u ∧ u < M + N then 1 else 0
  else if r < 2 + M then
    let i := r - 2
    if len = 1 ∧ u = i then 1
    else if len = 2 ∧ u = v ∧ M + N + 4 * i ≤ u ∧ u < M + N + 4 * i + 4 then -1 else 0
  else if r < 2 + M + N then
    let j := r - (2 + M)
    if len = 1 ∧ u = M + j then 1
    else if len = 2 ∧ u = v ∧ 5 * M + N + 4 * j ≤ u ∧ u < 5 * M + N + 4 * j + 4 then -1 else 0
  else if r < 2 + 2 * M + N then
    let i := r - (2 + M + N)
    if len = 1 ∧ M ≤ u ∧ u < M + N then -clearedEntryFlat RatBimatrixGame.payoff1 G i (u - M)
    else if len = 2 ∧ u < M ∧ M ≤ v ∧ v < M + N then
      clearedEntryFlat RatBimatrixGame.payoff1 G u (v - M)
    else if len = 2 ∧ u = v ∧ 5 * M + 5 * N + 4 * i ≤ u ∧ u < 5 * M + 5 * N + 4 * i + 4 then -1
    else 0
  else if r < 2 + 2 * M + 2 * N then
    let j := r - (2 + 2 * M + N)
    if len = 1 ∧ u < M then -clearedEntryFlat RatBimatrixGame.payoff2 G u j
    else if len = 2 ∧ u < M ∧ M ≤ v ∧ v < M + N then
      clearedEntryFlat RatBimatrixGame.payoff2 G u (v - M)
    else if len = 2 ∧ u = v ∧ 9 * M + 5 * N + 4 * j ≤ u ∧ u < 9 * M + 5 * N + 4 * j + 4 then -1
    else 0
  else 0

private lemma pite {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : ComputableInPolyTime ea encodeBool (fun a ↦ decide (P a)))
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun a ↦ if P a then f a else g a) :=
  (ComputableInPolyTime.ite hP hf hg).of_eq fun a ↦ by by_cases h : P a <;> simp [h]

private lemma pand {α αΓ : Type} {ea : α → List αΓ}
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ComputableInPolyTime ea encodeBool (fun a ↦ decide (P a)))
    (hQ : ComputableInPolyTime ea encodeBool (fun a ↦ decide (Q a))) :
    ComputableInPolyTime ea encodeBool (fun a ↦ decide (P a ∧ Q a)) :=
  (hP.and hQ).of_eq fun a ↦ by by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

private lemma computableInPolyTime_bimatrixQuadIntCoeff :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeRatBimatrixGame unaryUnit) encodeUnaryPow2List)
      encodeBinaryRat (fun p ↦ (bimatrixQuadIntCoeff p : ℚ)) := by
  let enc := encodeProdList (encodeProdList encodeRatBimatrixGame unaryUnit) encodeUnaryPow2List
  have hG : ComputableInPolyTime enc encodeRatBimatrixGame (fun p ↦ p.1.1) := pfst.comp pfst
  have hr : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hvs : ComputableInPolyTime enc encodeUnaryPow2List (fun p ↦ p.2) := psnd
  have hM : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.rowsMinusOne + 1) :=
    hG.comp computableInPolyTime_rowCount
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.colsMinusOne + 1) :=
    hG.comp computableInPolyTime_colCount
  have hlen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.length) :=
    hvs.comp computableInPolyTime_unaryPow2List_length
  have hu : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.getD 0 0) :=
    (hvs.prodMk (pconst (ea := enc) 0)).comp computableInPolyTime_unaryPow2List_getD
  have hv : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.getD 1 0) :=
    (hvs.prodMk (pconst (ea := enc) 1)).comp computableInPolyTime_unaryPow2List_getD
  let addU := fun {f g : ((RatBimatrixGame × ℕ) × List ℕ) → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) ↦
    (((hf.prodMk hg).comp computableInPolyTime_add_unary).of_eq fun _ ↦ rfl :
      ComputableInPolyTime enc unaryUnit (fun p ↦ f p + g p))
  let subU := fun {f g : ((RatBimatrixGame × ℕ) × List ℕ) → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) ↦
    (((hf.prodMk hg).comp computableInPolyTime_sub_unary).of_eq fun _ ↦ rfl :
      ComputableInPolyTime enc unaryUnit (fun p ↦ f p - g p))
  let mulC := fun (c : ℕ) {f : ((RatBimatrixGame × ℕ) × List ℕ) → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) ↦
    ((((pconst (ea := enc) c).prodMk hf).comp computableInPolyTime_mul_unary).of_eq fun _ ↦ rfl :
      ComputableInPolyTime enc unaryUnit (fun p ↦ c * f p))
  let eqU := fun {f g : ((RatBimatrixGame × ℕ) × List ℕ) → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) ↦
    (((hf.prodMk hg).comp computableInPolyTime_eq_unary).of_eq fun _ ↦ rfl :
      ComputableInPolyTime enc encodeBool (fun p ↦ decide (f p = g p)))
  let ltU := fun {f g : ((RatBimatrixGame × ℕ) × List ℕ) → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) ↦
    (((hf.prodMk hg).comp computableInPolyTime_lt_unary).of_eq fun _ ↦ rfl :
      ComputableInPolyTime enc encodeBool (fun p ↦ decide (f p < g p)))
  let leU := fun {f g : ((RatBimatrixGame × ℕ) × List ℕ) → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) ↦
    (((hf.prodMk hg).comp computableInPolyTime_le_unary).of_eq fun _ ↦ rfl :
      ComputableInPolyTime enc encodeBool (fun p ↦ decide (f p ≤ g p)))
  let range4 := fun {off idx : ((RatBimatrixGame × ℕ) × List ℕ) → ℕ}
      (hoff : ComputableInPolyTime enc unaryUnit off)
      (hidx : ComputableInPolyTime enc unaryUnit idx) ↦
    let base := addU hoff (mulC 4 hidx)
    pand (leU base hu) (ltU hu (addU base (pconst 4)))
  have hcl1 := computableInPolyTime_clearedEntryFlat RatBimatrixGame.payoff1
    ratBimatrixPayoff1Flat computableInPolyTime_ratBimatrixPayoff1Flat
    fun G r hr ↦ by simp [ratBimatrixPayoff1Flat, hr]
  have hcl2 := computableInPolyTime_clearedEntryFlat RatBimatrixGame.payoff2
    ratBimatrixPayoff2Flat computableInPolyTime_ratBimatrixPayoff2Flat
    fun G r hr ↦ by simp [ratBimatrixPayoff2Flat, hr]
  have hMN := addU hM hN; have h5M_N := addU (mulC 5 hM) hN
  have h5M_5N := addU (mulC 5 hM) (mulC 5 hN); have h9M_5N := addU (mulC 9 hM) (mulC 5 hN)
  have h2_M := addU (pconst 2) hM; have h2_MN := addU h2_M hN
  have h2_2MN := addU (addU (pconst 2) (mulC 2 hM)) hN
  have h2_2M2N := addU (addU (pconst 2) (mulC 2 hM)) (mulC 2 hN)
  have hlen0 := eqU hlen (pconst 0); have hlen1 := eqU hlen (pconst 1)
  have hlen2 := eqU hlen (pconst 2); have huv := eqU hu hv
  have hc0 : ComputableInPolyTime enc encodeBinaryRat (fun _ ↦ ((0 : ℤ) : ℚ)) := pconst 0
  have hc1 : ComputableInPolyTime enc encodeBinaryRat (fun _ ↦ ((1 : ℤ) : ℚ)) := pconst 1
  have hcm1 : ComputableInPolyTime enc encodeBinaryRat (fun _ ↦ ((-1 : ℤ) : ℚ)) := pconst (-1)
  have hb0 := pite hlen0 hcm1 (pite (pand hlen1 (ltU hu hM)) hc1 hc0)
  have hb1 := pite hlen0 hcm1 (pite (pand hlen1 (pand (leU hM hu) (ltU hu hMN))) hc1 hc0)
  have hi_1 := subU hr (pconst 2)
  have hb2 := pite (pand hlen1 (eqU hu hi_1)) hc1
    (pite (pand hlen2 (pand huv (range4 hMN hi_1))) hcm1 hc0)
  have hj_1 := subU hr h2_M
  have hb3 := pite (pand hlen1 (eqU hu (addU hM hj_1))) hc1
    (pite (pand hlen2 (pand huv (range4 h5M_N hj_1))) hcm1 hc0)
  have hi_2 := subU hr h2_MN
  have hcl1_lin : ComputableInPolyTime enc encodeBinaryRat
      (fun p ↦ (clearedEntryFlat RatBimatrixGame.payoff1 p.1.1
        (p.1.2 - (2 + (p.1.1.rowsMinusOne + 1) + (p.1.1.colsMinusOne + 1)))
        (p.2.getD 0 0 - (p.1.1.rowsMinusOne + 1)) : ℚ)) :=
    ((hG.prodMk (hi_2.prodMk (subU hu hM))).comp hcl1).of_eq fun _ ↦ rfl
  have hb4 := pite (pand hlen1 (pand (leU hM hu) (ltU hu hMN)))
    (computableInPolyTime_intCast_neg hcl1_lin)
    (pite (pand hlen2 (pand (ltU hu hM) (pand (leU hM hv) (ltU hv hMN))))
      (((hG.prodMk (hu.prodMk (subU hv hM))).comp hcl1).of_eq fun _ ↦ rfl)
      (pite (pand hlen2 (pand huv (range4 h5M_5N hi_2))) hcm1 hc0))
  have hj_2 := subU hr h2_2MN
  have hcl2_lin : ComputableInPolyTime enc encodeBinaryRat
      (fun p ↦ (clearedEntryFlat RatBimatrixGame.payoff2 p.1.1 (p.2.getD 0 0)
        (p.1.2 - (2 + 2 * (p.1.1.rowsMinusOne + 1) + (p.1.1.colsMinusOne + 1))) : ℚ)) :=
    ((hG.prodMk (hu.prodMk hj_2)).comp hcl2).of_eq fun _ ↦ rfl
  have hb5 := pite (pand hlen1 (ltU hu hM))
    (computableInPolyTime_intCast_neg hcl2_lin)
    (pite (pand hlen2 (pand (ltU hu hM) (pand (leU hM hv) (ltU hv hMN))))
      (((hG.prodMk (hu.prodMk (subU hv hM))).comp hcl2).of_eq fun _ ↦ rfl)
      (pite (pand hlen2 (pand huv (range4 h9M_5N hj_2))) hcm1 hc0))
  exact (pite (eqU hr (pconst 0)) hb0
    (pite (eqU hr (pconst 1)) hb1
      (pite (ltU hr h2_M) hb2
        (pite (ltU hr h2_MN) hb3
          (pite (ltU hr h2_2MN) hb4
            (pite (ltU hr h2_2M2N) hb5 hc0)))))).of_eq fun p ↦ by
    dsimp only [bimatrixQuadIntCoeff, Function.comp_apply]
    simp only [apply_ite (Int.cast : ℤ → ℚ)]

private lemma coeff_slack_sum_sq {D : ℕ} (off idx : ℕ) (f : Fin 4 → Fin D)
    (hf : ∀ t : Fin 4, (f t).1 = off + 4 * idx + t.1) (u v : Fin D) :
    (∑ t : Fin 4,
      (MvPolynomial.X (f t) : MvPolynomial (Fin D) ℚ) ^ 2).coeff
        (Finsupp.single u 1 + Finsupp.single v 1) =
      if u.1 = v.1 ∧ off + 4 * idx ≤ u.1 ∧ u.1 < off + 4 * idx + 4 then 1 else 0 := by
  rw [MvPolynomial.coeff_sum]; simp only [coeff_X_sq_pair_one, Fin.ext_iff, hf]
  by_cases hcond : u.1 = v.1 ∧ off + 4 * idx ≤ u.1 ∧ u.1 < off + 4 * idx + 4
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨huv, hlo, hhi⟩
    let t₀ : Fin 4 := ⟨u.1 - (off + 4 * idx), by omega⟩
    rw [Finset.sum_eq_single t₀]
    · have ht₀ : off + 4 * idx + t₀.1 = u.1 := by dsimp [t₀]; omega
      exact ite_eq_left ⟨ht₀, ht₀.trans huv⟩
    · intro t _ hne
      simp [show off + 4 * idx + t.1 ≠ u.1 from fun heq ↦ hne (Fin.ext (by dsimp [t₀]; omega))]
    · simp
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right ?_
    rintro ⟨htu, htv⟩; exact hcond ⟨htu.symm.trans htv, by omega, by have := t.2; omega⟩

private lemma coeff_slack_sum_zero {D : ℕ} (f : Fin 4 → Fin D) :
    (∑ t : Fin 4, (MvPolynomial.X (f t) : MvPolynomial (Fin D) ℚ) ^ 2).coeff 0 = 0 := by
  rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by rw [sq, coeff_X_mul_X_zero]

private lemma coeff_slack_sum_single {D : ℕ} (f : Fin 4 → Fin D) (u : Fin D) :
    (∑ t : Fin 4, (MvPolynomial.X (f t) : MvPolynomial (Fin D) ℚ) ^ 2).coeff
      (Finsupp.single u 1) = 0 := by
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [sq, coeff_X_mul_X_single_one]

private lemma coeff_bilin_row_col_pair {m n : ℕ}
    (Cmat : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ)
    (u v : Fin (bimatrixQuadDim m n)) (huv : u.1 ≤ v.1) :
    (∑ i' : Fin (m + 1), ∑ j' : Fin (n + 1),
      MvPolynomial.C (Cmat i' j') *
        (MvPolynomial.X (bimatrixRowVar i') * MvPolynomial.X (bimatrixColVar j'))).coeff
      (Finsupp.single u 1 + Finsupp.single v 1) =
      if hu : u.1 < m + 1 then
        if hv : m + 1 ≤ v.1 ∧ v.1 < (m + 1) + (n + 1) then
          Cmat ⟨u.1, hu⟩ ⟨v.1 - (m + 1), by omega⟩
        else 0
      else 0 := by
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_X_mul_X_pair_one,
    Fin.ext_iff, val_bimatrixRowVar, val_bimatrixColVar]
  have hno (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
      ¬ (i'.1 = v.1 ∧ (m + 1) + j'.1 = u.1) := by have := i'.2; omega
  simp only [hno, or_false]
  by_cases hu : u.1 < m + 1
  · rw [dite_eq_left hu]
    by_cases hv : m + 1 ≤ v.1 ∧ v.1 < (m + 1) + (n + 1)
    · rw [dite_eq_left hv, Finset.sum_eq_single ⟨u.1, hu⟩]
      · rw [Finset.sum_eq_single ⟨v.1 - (m + 1), by omega⟩]
        · simp [show (m + 1) + (v.1 - (m + 1)) = v.1 by omega]
        · intro j' _ hne
          simp [show (m + 1) + j'.1 ≠ v.1 from fun heq ↦ hne (Fin.ext (by dsimp; omega))]
        · simp
      · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [show i'.1 ≠ u.1 from fun heq ↦ hne (Fin.ext heq)]
      · simp
    · rw [dite_eq_right hv]; exact Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun j' _ ↦ by simp [show (m + 1) + j'.1 ≠ v.1 by have := j'.2; omega]
  · rw [dite_eq_right hu]; exact Finset.sum_eq_zero fun i' _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [show i'.1 ≠ u.1 by have := i'.2; omega]

private lemma getElem_append_left' {α : Type*} {a b : List α} {k : ℕ} (hk : k < a.length)
    (h : k < (a ++ b).length) : (a ++ b)[k]'h = a[k]'hk := List.getElem_append_left hk

private lemma getElem_append_right' {α : Type*} {a b : List α} {k : ℕ} (hk : a.length ≤ k)
    (h : k < (a ++ b).length) :
    (a ++ b)[k]'h = b[k - a.length]'(by rw [List.length_append] at h; omega) :=
  List.getElem_append_right hk

private lemma clearedQuadPolyAt_cases (G : RatBimatrixGame) (r : Fin (bimatrixQuadCount G)) :
    let m := G.rowsMinusOne; let n := G.colsMinusOne; let M := m + 1; let N := n + 1
    let AQ := (clearedMatrix G.payoff1).map (Int.cast : ℤ → ℚ)
    let BQ := (clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ)
    clearedQuadPolyAt G r =
      if r.1 = 0 then (∑ i : Fin M, MvPolynomial.X (bimatrixRowVar i)) - 1
      else if r.1 = 1 then (∑ j : Fin N, MvPolynomial.X (bimatrixColVar j)) - 1
      else if h1 : r.1 < 2 + M then
        let i : Fin M := ⟨r.1 - 2, by omega⟩
        MvPolynomial.X (bimatrixRowVar i) -
          ∑ t : Fin 4, MvPolynomial.X (bimatrixRowSlackVar i t) ^ 2
      else if h2 : r.1 < 2 + M + N then
        let j : Fin N := ⟨r.1 - (2 + M), by omega⟩
        MvPolynomial.X (bimatrixColVar j) -
          ∑ t : Fin 4, MvPolynomial.X (bimatrixColSlackVar j t) ^ 2
      else if h3 : r.1 < 2 + 2 * M + N then
        let i : Fin M := ⟨r.1 - (2 + M + N), by omega⟩
        (∑ i' : Fin M, ∑ j : Fin N,
            MvPolynomial.C (AQ i' j) *
              (MvPolynomial.X (bimatrixRowVar i') * MvPolynomial.X (bimatrixColVar j))) -
          (∑ j : Fin N, MvPolynomial.C (AQ i j) * MvPolynomial.X (bimatrixColVar j)) -
          ∑ t : Fin 4, MvPolynomial.X (bimatrixRowGapSlackVar i t) ^ 2
      else
        let j : Fin N := ⟨r.1 - (2 + 2 * M + N),
          by have := r.2; dsimp [bimatrixQuadCount] at this; omega⟩
        (∑ j' : Fin N, ∑ i : Fin M,
            MvPolynomial.C (BQ i j') *
              (MvPolynomial.X (bimatrixColVar j') * MvPolynomial.X (bimatrixRowVar i))) -
          (∑ i : Fin M, MvPolynomial.C (BQ i j) * MvPolynomial.X (bimatrixRowVar i)) -
          ∑ t : Fin 4, MvPolynomial.X (bimatrixColGapSlackVar j t) ^ 2 := by
  dsimp only [clearedQuadPolyAt]
  simp only [bimatrixQuadPolys_def, List.append_assoc]
  have hr_bound : r.1 < 2 + 2 * (G.rowsMinusOne + 1) + 2 * (G.colsMinusOne + 1) := r.2
  by_cases hr0 : r.1 = 0
  · rw [getElem_append_left' (by simp [hr0])]; simp [hr0]
  · rw [ite_eq_right hr0]
    by_cases hr1 : r.1 = 1
    · rw [getElem_append_left' (by simp [hr1])]; simp [hr1]
    · rw [ite_eq_right hr1]
      by_cases h1 : r.1 < 2 + (G.rowsMinusOne + 1)
      · rw [dite_eq_left h1, getElem_append_right' (by simp; omega),
          getElem_append_left' (by simp; omega)]; simp
      · rw [dite_eq_right h1]
        by_cases h2 : r.1 < 2 + (G.rowsMinusOne + 1) + (G.colsMinusOne + 1)
        · rw [dite_eq_left h2, getElem_append_right' (by simp; omega),
            getElem_append_right' (by simp; omega), getElem_append_left' (by simp; omega)]
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange,
            List.getElem_map, List.getElem_finRange]
          have hj : (Fin.cast List.length_finRange ⟨r.1 - 2 - (G.rowsMinusOne + 1),
              by rw [List.length_finRange]; omega⟩ : Fin (G.colsMinusOne + 1)) =
              ⟨r.1 - (2 + (G.rowsMinusOne + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj]
        · rw [dite_eq_right h2]
          by_cases h3 : r.1 < 2 + 2 * (G.rowsMinusOne + 1) + (G.colsMinusOne + 1)
          · rw [dite_eq_left h3, getElem_append_right' (by simp; omega),
              getElem_append_right' (by simp; omega), getElem_append_right' (by simp; omega),
              getElem_append_left' (by simp; omega)]
            simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange,
              List.getElem_map, List.getElem_finRange]
            have hi : (Fin.cast List.length_finRange
                ⟨r.1 - 2 - (G.rowsMinusOne + 1) - (G.colsMinusOne + 1),
                  by rw [List.length_finRange]; omega⟩ :
                Fin (G.rowsMinusOne + 1)) =
                ⟨r.1 - (2 + (G.rowsMinusOne + 1) + (G.colsMinusOne + 1)), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi]
          · rw [dite_eq_right h3, getElem_append_right' (by simp; omega),
              getElem_append_right' (by simp; omega), getElem_append_right' (by simp; omega),
              getElem_append_right' (by simp; omega)]
            simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange,
              List.getElem_map, List.getElem_finRange]
            have hj : (Fin.cast List.length_finRange
                ⟨r.1 - 2 - (G.rowsMinusOne + 1) - (G.colsMinusOne + 1) - (G.rowsMinusOne + 1),
                  by rw [List.length_finRange]; omega⟩ : Fin (G.colsMinusOne + 1)) =
                ⟨r.1 - (2 + 2 * (G.rowsMinusOne + 1) + (G.colsMinusOne + 1)), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hj]

private lemma bimatrixQuadIntCoeff_spec (G : RatBimatrixGame) (r : Fin (bimatrixQuadCount G))
    (s : Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne) →₀ ℕ)
    (hs : s ∈ monomialsOfDegreeLE (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne) 2) :
    (bimatrixQuadIntCoeff ((G, r.1), monomialVarList s) : ℚ) = (clearedQuadPolyAt G r).coeff s := by
  have hr_lt : r.1 < 2 + 2 * (G.rowsMinusOne + 1) + 2 * (G.colsMinusOne + 1) := r.2
  rw [clearedQuadPolyAt_cases G r]
  dsimp only
  rcases mem_monomialsOfDegreeLE_two_cases hs with
    ⟨hvs, rfl⟩ | ⟨u, hvs, rfl⟩ | ⟨u, v, huv, hvs, rfl⟩
  · rw [hvs]; dsimp only [bimatrixQuadIntCoeff, List.length_nil]
    have hsum_row : (∑ i : Fin (G.rowsMinusOne + 1),
        (MvPolynomial.X (bimatrixRowVar i) :
          MvPolynomial (Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne)) ℚ)).coeff 0 = 0 := by
      rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ coeff_X_zero _
    have hsum_col : (∑ j : Fin (G.colsMinusOne + 1),
        (MvPolynomial.X (bimatrixColVar j) :
          MvPolynomial (Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne)) ℚ)).coeff 0 = 0 := by
      rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ coeff_X_zero _
    set M := G.rowsMinusOne + 1; set N := G.colsMinusOne + 1
    by_cases hr0 : r.1 = 0
    · rw [ite_eq_left hr0, ite_eq_left hr0, ite_eq_left rfl, MvPolynomial.coeff_sub, hsum_row]
      simp
    · rw [ite_eq_right hr0, ite_eq_right hr0]
      by_cases hr1 : r.1 = 1
      · rw [ite_eq_left hr1, ite_eq_left hr1, ite_eq_left rfl, MvPolynomial.coeff_sub, hsum_col]
        simp
      · rw [ite_eq_right hr1, ite_eq_right hr1]
        simp only [show ¬ (0 = 1) by decide, show ¬ (0 = 2) by decide, false_and, ↓reduceIte]
        by_cases h1 : r.1 < 2 + M
        · rw [ite_eq_left h1, dite_eq_left h1, MvPolynomial.coeff_sub, coeff_X_zero,
            coeff_slack_sum_zero]; simp
        · rw [ite_eq_right h1, dite_eq_right h1]
          by_cases h2 : r.1 < 2 + M + N
          · rw [ite_eq_left h2, dite_eq_left h2, MvPolynomial.coeff_sub, coeff_X_zero,
              coeff_slack_sum_zero]; simp
          · rw [ite_eq_right h2, dite_eq_right h2]
            by_cases h3 : r.1 < 2 + 2 * M + N
            · rw [ite_eq_left h3, dite_eq_left h3, Int.cast_zero, MvPolynomial.coeff_sub,
                coeff_slack_sum_zero, sub_zero, MvPolynomial.coeff_sub]
              have ha : (∑ i' : Fin M, ∑ j : Fin N,
                  MvPolynomial.C (((clearedMatrix G.payoff1).map (Int.cast : ℤ → ℚ)) i' j) *
                    (MvPolynomial.X (bimatrixRowVar i') *
                      MvPolynomial.X (bimatrixColVar j))).coeff 0 = 0 := by
                rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                  rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                    rw [MvPolynomial.coeff_C_mul, coeff_X_mul_X_zero, mul_zero]
              have hb : (∑ j : Fin N,
                  MvPolynomial.C (((clearedMatrix G.payoff1).map (Int.cast : ℤ → ℚ))
                    ⟨r.1 - (2 + M + N), by omega⟩ j) *
                    MvPolynomial.X (bimatrixColVar (m := G.rowsMinusOne) j)).coeff 0 = 0 := by
                rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                  rw [MvPolynomial.coeff_C_mul, coeff_X_zero, mul_zero]
              rw [ha, hb, sub_zero]
            · rw [ite_eq_right h3, dite_eq_right h3, ite_eq_left hr_lt, Int.cast_zero,
                MvPolynomial.coeff_sub, coeff_slack_sum_zero, sub_zero, MvPolynomial.coeff_sub]
              have ha : (∑ j' : Fin N, ∑ i : Fin M,
                  MvPolynomial.C (((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ)) i j') *
                    (MvPolynomial.X (bimatrixColVar j') *
                      MvPolynomial.X (bimatrixRowVar i))).coeff 0 = 0 := by
                rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                  rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                    rw [MvPolynomial.coeff_C_mul, coeff_X_mul_X_zero, mul_zero]
              have hb : (∑ i : Fin M,
                  MvPolynomial.C (((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ))
                    i ⟨r.1 - (2 + 2 * M + N), by omega⟩) *
                    MvPolynomial.X (bimatrixRowVar (n := G.colsMinusOne) i)).coeff 0 = 0 := by
                rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                  rw [MvPolynomial.coeff_C_mul, coeff_X_zero, mul_zero]
              rw [ha, hb, sub_zero]
  · rw [hvs]; dsimp only [bimatrixQuadIntCoeff]
    set M := G.rowsMinusOne + 1; set N := G.colsMinusOne + 1
    have h1_single : (1 : MvPolynomial (Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne))
        ℚ).coeff (Finsupp.single u 1) = 0 := by
      rw [MvPolynomial.coeff_one, ite_eq_right]
      intro h0; exact absurd (congrArg (· u) h0) (by simp)
    simp only [List.length_singleton, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide,
      false_and, true_and, ↓reduceIte, List.getD_cons_zero]
    by_cases hr0 : r.1 = 0
    · rw [ite_eq_left hr0, ite_eq_left hr0, MvPolynomial.coeff_sub, h1_single, sub_zero,
        MvPolynomial.coeff_sum]
      simp only [coeff_X_single_one, Fin.ext_iff, val_bimatrixRowVar]
      by_cases hu : u.1 < M
      · rw [ite_eq_left hu, Finset.sum_eq_single ⟨u.1, hu⟩]
        · simp
        · intro _ _ hne; exact ite_eq_right fun heq ↦ hne (Fin.ext heq)
        · simp
      · rw [ite_eq_right hu, Int.cast_zero]
        exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by have := i.2; omega)).symm
    · rw [ite_eq_right hr0, ite_eq_right hr0]
      by_cases hr1 : r.1 = 1
      · rw [ite_eq_left hr1, ite_eq_left hr1, MvPolynomial.coeff_sub, h1_single, sub_zero,
          MvPolynomial.coeff_sum]
        simp only [coeff_X_single_one, Fin.ext_iff, val_bimatrixColVar]
        by_cases hu : M ≤ u.1 ∧ u.1 < M + N
        · rw [ite_eq_left hu, Finset.sum_eq_single ⟨u.1 - M, by omega⟩]
          · rw [ite_eq_left (by dsimp [M] at *; omega)]; simp
          · intro _ _ hne; exact ite_eq_right fun heq ↦ hne (Fin.ext (by dsimp [M] at *; omega))
          · simp
        · rw [ite_eq_right hu, Int.cast_zero]
          exact (Finset.sum_eq_zero fun j _ ↦
            ite_eq_right (by have := j.2; dsimp [M] at *; omega)).symm
      · rw [ite_eq_right hr1, ite_eq_right hr1]
        by_cases h1 : r.1 < 2 + M
        · rw [ite_eq_left h1, dite_eq_left h1, MvPolynomial.coeff_sub, coeff_slack_sum_single,
            sub_zero, coeff_X_single_one]
          simp [Fin.ext_iff, val_bimatrixRowVar, eq_comm]
        · rw [ite_eq_right h1, dite_eq_right h1]
          by_cases h2 : r.1 < 2 + M + N
          · rw [ite_eq_left h2, dite_eq_left h2, MvPolynomial.coeff_sub, coeff_slack_sum_single,
              sub_zero, coeff_X_single_one]
            simp [Fin.ext_iff, val_bimatrixColVar, eq_comm, show G.rowsMinusOne + 1 = M from rfl]
          · rw [ite_eq_right h2, dite_eq_right h2]
            by_cases h3 : r.1 < 2 + 2 * M + N
            · rw [ite_eq_left h3, dite_eq_left h3, MvPolynomial.coeff_sub, coeff_slack_sum_single,
                sub_zero, MvPolynomial.coeff_sub]
              have hq0 : (∑ i' : Fin M, ∑ j : Fin N,
                  MvPolynomial.C (((clearedMatrix G.payoff1).map (Int.cast : ℤ → ℚ)) i' j) *
                    (MvPolynomial.X (bimatrixRowVar i') * MvPolynomial.X (bimatrixColVar j))).coeff
                  (Finsupp.single u 1) = 0 := by
                rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                  rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                    rw [MvPolynomial.coeff_C_mul, coeff_X_mul_X_single_one, mul_zero]
              rw [hq0, zero_sub, MvPolynomial.coeff_sum]
              simp only [MvPolynomial.coeff_C_mul, coeff_X_single_one, Fin.ext_iff,
                val_bimatrixColVar]
              have hi_lt : r.1 - (2 + M + N) < M := by omega
              by_cases hu : M ≤ u.1 ∧ u.1 < M + N
              · have hum : u.1 - M < N := by omega
                rw [ite_eq_left hu, Finset.sum_eq_single ⟨u.1 - M, hum⟩]
                · rw [ite_eq_left (by dsimp [M] at *; omega), mul_one, Int.cast_neg]
                  dsimp only [clearedEntryFlat]
                  rw [dite_eq_left hi_lt, dite_eq_left hum, Matrix.map_apply]
                · intro _ _ hne
                  rw [ite_eq_right fun heq ↦ hne (Fin.ext (by dsimp [M] at *; omega)), mul_zero]
                · simp
              · rw [ite_eq_right hu, Int.cast_zero]; symm; rw [neg_eq_zero]
                exact Finset.sum_eq_zero fun j _ ↦ by
                  rw [ite_eq_right (by have := j.2; dsimp [M, N] at *; omega), mul_zero]
            · rw [ite_eq_right h3, dite_eq_right h3, ite_eq_left hr_lt, MvPolynomial.coeff_sub,
                coeff_slack_sum_single, sub_zero, MvPolynomial.coeff_sub]
              have hq0 : (∑ j' : Fin N, ∑ i : Fin M,
                  MvPolynomial.C (((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ)) i j') *
                    (MvPolynomial.X (bimatrixColVar j') * MvPolynomial.X (bimatrixRowVar i))).coeff
                  (Finsupp.single u 1) = 0 := by
                rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                  rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                    rw [MvPolynomial.coeff_C_mul, coeff_X_mul_X_single_one, mul_zero]
              rw [hq0, zero_sub, MvPolynomial.coeff_sum]
              simp only [MvPolynomial.coeff_C_mul, coeff_X_single_one, Fin.ext_iff,
                val_bimatrixRowVar]
              have hj_lt : r.1 - (2 + 2 * M + N) < N := by omega
              by_cases hu : u.1 < M
              · rw [ite_eq_left hu, Finset.sum_eq_single ⟨u.1, hu⟩]
                · rw [ite_eq_left rfl, mul_one, Int.cast_neg]
                  dsimp only [clearedEntryFlat]
                  rw [dite_eq_left hu, dite_eq_left hj_lt, Matrix.map_apply]
                · intro _ _ hne
                  rw [ite_eq_right fun heq ↦ hne (Fin.ext heq), mul_zero]
                · simp
              · rw [ite_eq_right hu, Int.cast_zero]; symm; rw [neg_eq_zero]
                exact Finset.sum_eq_zero fun i _ ↦ by
                  rw [ite_eq_right (by have := i.2; dsimp [M] at *; omega), mul_zero]
  · rw [hvs]; dsimp only [bimatrixQuadIntCoeff]
    set M := G.rowsMinusOne + 1; set N := G.colsMinusOne + 1
    have h1_pair : (1 : MvPolynomial
        (Fin (bimatrixQuadDim G.rowsMinusOne G.colsMinusOne)) ℚ).coeff
        (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
      rw [MvPolynomial.coeff_one, ite_eq_right]
      intro h0
      have hu0 := congrArg (· u) h0
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same] at hu0
      omega
    simp only [List.length_cons, List.length_nil, show ¬ (2 = 0) by decide,
      show ¬ (2 = 1) by decide, false_and, true_and, ↓reduceIte, List.getD_cons_zero,
      List.getD_cons_succ]
    by_cases hr0 : r.1 = 0
    · rw [ite_eq_left hr0, ite_eq_left hr0, Int.cast_zero, MvPolynomial.coeff_sub, h1_pair,
        sub_zero, MvPolynomial.coeff_sum]
      exact (Finset.sum_eq_zero fun _ _ ↦ coeff_X_pair_one _ _ _).symm
    · rw [ite_eq_right hr0, ite_eq_right hr0]
      by_cases hr1 : r.1 = 1
      · rw [ite_eq_left hr1, ite_eq_left hr1, Int.cast_zero, MvPolynomial.coeff_sub, h1_pair,
          sub_zero, MvPolynomial.coeff_sum]
        exact (Finset.sum_eq_zero fun _ _ ↦ coeff_X_pair_one _ _ _).symm
      · rw [ite_eq_right hr1, ite_eq_right hr1]
        by_cases h1 : r.1 < 2 + M
        · rw [ite_eq_left h1, dite_eq_left h1, MvPolynomial.coeff_sub, coeff_X_pair_one, zero_sub,
            coeff_slack_sum_sq (M + N) (r.1 - 2) _ (fun t ↦ val_bimatrixRowSlackVar _ t) u v]
          split_ifs <;> simp
        · rw [ite_eq_right h1, dite_eq_right h1]
          by_cases h2 : r.1 < 2 + M + N
          · rw [ite_eq_left h2, dite_eq_left h2, MvPolynomial.coeff_sub, coeff_X_pair_one, zero_sub,
              coeff_slack_sum_sq (5 * M + N) (r.1 - (2 + M)) _
                (fun t ↦ val_bimatrixColSlackVar _ t) u v]
            split_ifs <;> simp
          · rw [ite_eq_right h2, dite_eq_right h2]
            by_cases h3 : r.1 < 2 + 2 * M + N
            · rw [ite_eq_left h3, dite_eq_left h3, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
              have hlin : (∑ j : Fin N,
                  MvPolynomial.C (((clearedMatrix G.payoff1).map (Int.cast : ℤ → ℚ))
                    ⟨r.1 - (2 + M + N), by omega⟩ j) *
                    MvPolynomial.X (bimatrixColVar j)).coeff
                  (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
                rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                  rw [MvPolynomial.coeff_C_mul, coeff_X_pair_one, mul_zero]
              rw [hlin, sub_zero, coeff_bilin_row_col_pair _ u v huv,
                coeff_slack_sum_sq (5 * M + 5 * N) (r.1 - (2 + M + N)) _
                  (fun t ↦ val_bimatrixRowGapSlackVar _ t) u v]
              by_cases hbil : u.1 < M ∧ M ≤ v.1 ∧ v.1 < M + N
              · rcases hbil with ⟨huM, hvlo, hvhi⟩
                have hnot_sl : ¬ (u.1 = v.1 ∧ 5 * M + 5 * N + 4 * (r.1 - (2 + M + N)) ≤ u.1 ∧
                    u.1 < 5 * M + 5 * N + 4 * (r.1 - (2 + M + N)) + 4) := by omega
                rw [dite_eq_left huM, dite_eq_left ⟨hvlo, hvhi⟩, ite_eq_left ⟨huM, hvlo, hvhi⟩,
                  ite_eq_right hnot_sl, sub_zero]
                dsimp only [clearedEntryFlat]
                rw [dite_eq_left huM, dite_eq_left (by omega : v.1 - M < N), Matrix.map_apply]
              · have hnot_bil : (if hu : u.1 < M then
                    if hv : M ≤ v.1 ∧ v.1 < M + N then
                      ((clearedMatrix G.payoff1).map (Int.cast : ℤ → ℚ))
                        ⟨u.1, hu⟩ ⟨v.1 - M, by omega⟩
                    else 0 else 0) = 0 := by
                  split_ifs with huM hvMN
                  · exact absurd ⟨huM, hvMN.1, hvMN.2⟩ hbil
                  · rfl
                  · rfl
                rw [hnot_bil, zero_sub, ite_eq_right hbil]; split_ifs <;> simp
            · rw [ite_eq_right h3, dite_eq_right h3, ite_eq_left hr_lt,
                MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
              have hlin : (∑ i : Fin M,
                  MvPolynomial.C (((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ))
                    i ⟨r.1 - (2 + 2 * M + N), by omega⟩) *
                    MvPolynomial.X (bimatrixRowVar i)).coeff
                  (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
                rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
                  rw [MvPolynomial.coeff_C_mul, coeff_X_pair_one, mul_zero]
              have hcomm_sum : (∑ j' : Fin N, ∑ i : Fin M,
                  MvPolynomial.C (((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ)) i j') *
                    (MvPolynomial.X (bimatrixColVar j') * MvPolynomial.X (bimatrixRowVar i))) =
                  ∑ i : Fin M, ∑ j' : Fin N,
                    MvPolynomial.C (((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ)) i j') *
                      (MvPolynomial.X (bimatrixRowVar i) * MvPolynomial.X (bimatrixColVar j')) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hlin, sub_zero, hcomm_sum, coeff_bilin_row_col_pair _ u v huv,
                coeff_slack_sum_sq (9 * M + 5 * N) (r.1 - (2 + 2 * M + N)) _
                  (fun t ↦ val_bimatrixColGapSlackVar _ t) u v]
              by_cases hbil : u.1 < M ∧ M ≤ v.1 ∧ v.1 < M + N
              · rcases hbil with ⟨huM, hvlo, hvhi⟩
                have hnot_sl : ¬ (u.1 = v.1 ∧ 9 * M + 5 * N + 4 * (r.1 - (2 + 2 * M + N)) ≤ u.1 ∧
                    u.1 < 9 * M + 5 * N + 4 * (r.1 - (2 + 2 * M + N)) + 4) := by omega
                rw [dite_eq_left huM, dite_eq_left ⟨hvlo, hvhi⟩, ite_eq_left ⟨huM, hvlo, hvhi⟩,
                  ite_eq_right hnot_sl, sub_zero]
                dsimp only [clearedEntryFlat]
                rw [dite_eq_left huM, dite_eq_left (by omega : v.1 - M < N), Matrix.map_apply]
              · have hnot_bil : (if hu : u.1 < M then
                    if hv : M ≤ v.1 ∧ v.1 < M + N then
                      ((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ))
                        ⟨u.1, hu⟩ ⟨v.1 - M, by omega⟩
                    else 0 else 0) = 0 := by
                  split_ifs with huM hvMN
                  · exact absurd ⟨huM, hvMN.1, hvMN.2⟩ hbil
                  · rfl
                  · rfl
                rw [hnot_bil, zero_sub, ite_eq_right hbil]; split_ifs <;> simp

/-- **Polynomial-time cleared-denominator quartic sum-of-squares reduction**: the dense
degree-at-most-`4` polynomial `clearedBimatrixQuarticRatPoly G` is computable from `G` in
deterministic polynomial time. -/
theorem computableInPolyTime_clearedBimatrixQuarticRatPoly :
    ComputableInPolyTime encodeRatBimatrixGame (encodeRatPoly 4) clearedBimatrixQuarticRatPoly := by
  have hM := computableInPolyTime_rowCount; have hN := computableInPolyTime_colCount
  have hdim : ComputableInPolyTime encodeRatBimatrixGame unaryUnit
      (fun G ↦ bimatrixQuadDim G.rowsMinusOne G.colsMinusOne) :=
    (((((pconst 9).prodMk hM).comp computableInPolyTime_mul_unary).prodMk
      (((pconst 9).prodMk hN).comp computableInPolyTime_mul_unary)).comp
        computableInPolyTime_add_unary).of_eq fun _ ↦ rfl
  have hK : ComputableInPolyTime encodeRatBimatrixGame unaryUnit bimatrixQuadCount :=
    ((((pconst 2).prodMk (((pconst 2).prodMk hM).comp computableInPolyTime_mul_unary)).comp
      computableInPolyTime_add_unary).prodMk
      (((pconst 2).prodMk hN).comp computableInPolyTime_mul_unary)).comp
        computableInPolyTime_add_unary
  exact computableInPolyTime_encodeRatPoly_sum_sq_quad
    (fun G ↦ bimatrixQuadDim G.rowsMinusOne G.colsMinusOne) bimatrixQuadCount
    (fun _ ↦ 1) clearedQuadPolyAt bimatrixQuadIntCoeff clearedBimatrixQuarticRatPoly
    hdim hK (pconst (1 : ℚ)) computableInPolyTime_bimatrixQuadIntCoeff
    (fun _ _ ↦ totalDegree_mem_bimatrixQuadPolys_le (List.getElem_mem _))
    bimatrixQuadIntCoeff_spec (fun _ ↦ rfl) fun G ↦ by
      dsimp only [clearedBimatrixQuarticRatPoly, clearedBimatrixQuarticPoly, clearedQuadPolyAt]
      rw [bimatrixQuarticPoly_def]
      let l := bimatrixQuadPolys ((clearedMatrix G.payoff1).map (Int.cast : ℤ → ℚ))
        ((clearedMatrix G.payoff2).map (Int.cast : ℤ → ℚ))
      have hlen : l.length = bimatrixQuadCount G := length_bimatrixQuadPolys _ _
      rw [list_sum_sq_eq_fin_sum l]
      exact Finset.sum_bij
        (fun (r : Fin l.length) _ ↦ (⟨r.1, hlen ▸ r.2⟩ : Fin (bimatrixQuadCount G)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, hlen.symm ▸ b.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ by simp [l]

/-- Extracts the row strategy `RatVec` of length `G.rowsMinusOne + 1` and column strategy `RatVec`
of length `G.colsMinusOne + 1` from `(G, z) : RatBimatrixGame × RatVec`. -/
def extractBimatrixStrategies (p : RatBimatrixGame × RatVec) : RatVec × RatVec :=
  let G := p.1; let z := p.2; let M := G.rowsMinusOne + 1; let N := G.colsMinusOne + 1
  (⟨M, fun i ↦ if h : i.1 < z.1 then z.2 ⟨i.1, h⟩ else 0⟩,
   ⟨N, fun j ↦ if h : M + j.1 < z.1 then z.2 ⟨M + j.1, h⟩ else 0⟩)

private lemma computableInPolyTime_ratVec_slice_vec :
    ComputableInPolyTime (encodeProdList encodeRatVec (encodeProdList unaryUnit unaryUnit))
      encodeRatVec (fun p : RatVec × (ℕ × ℕ) ↦
        ⟨p.2.2, fun j : Fin p.2.2 ↦
          if h : p.2.1 + j.1 < p.1.1 then p.1.2 ⟨p.2.1 + j.1, h⟩ else 0⟩) := by
  let enc := encodeProdList encodeRatVec (encodeProdList unaryUnit unaryUnit)
  have hlen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.2) := psnd.comp psnd
  have hhead : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : RatVec × (ℕ × ℕ) ↦ encodeBinaryNatList [p.2.2]) :=
    ((hlen.comp computableInPolyTime_encodeBinaryNat).comp
      computableInPolyTime_wrapBinaryNatBits).of_eq fun ⟨_, _, n⟩ ↦
        wrapBinaryNatBits_encodeBinaryNat n
  have hbody : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : RatVec × (ℕ × ℕ) ↦ encodeBinaryRatList ((List.range p.2.2).map fun j ↦
        if h : p.2.1 + j < p.1.1 then p.1.2 ⟨p.2.1 + j, h⟩ else 0)) :=
    computableInPolyTime_ratVec_slice.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode
        (ea := encodeBinaryRatList) (eb := id) (f := encodeBinaryRatList) fun _ ↦ rfl)
  refine ((hhead.prodMk hbody).comp computableInPolyTime_list_append).of_encode_eq
    fun ⟨v, start, len⟩ ↦ ?_
  rw [encodeRatVec_eq_append]; dsimp only [Function.comp_apply]; congr 2
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [List.length_map, List.length_finRange] at hj; simp

/-- `extractBimatrixStrategies` is computable in polynomial time. -/
theorem computableInPolyTime_extractBimatrixStrategies :
    ComputableInPolyTime (encodeProdList encodeRatBimatrixGame encodeRatVec)
      (encodeProdList encodeRatVec encodeRatVec) extractBimatrixStrategies := by
  have hM := pfst (eb := encodeRatVec).comp computableInPolyTime_rowCount
  have hN := pfst (eb := encodeRatVec).comp computableInPolyTime_colCount
  exact ((psnd.prodMk hM).comp computableInPolyTime_ratVec_take).prodMk
    ((psnd.prodMk (hM.prodMk hN)).comp computableInPolyTime_ratVec_slice_vec)

/-- If `z : Fin (clearedBimatrixQuarticRatPoly G).1 → ℚ` makes `clearedBimatrixQuarticRatPoly G`
evaluate to `0` on `EuclideanSpace ℝ`, then `extractBimatrixStrategies (G, ⟨_, z⟩)` is a valid
rational Nash equilibrium witness for `G`. -/
theorem isRatBimatrixNashWitness_extractBimatrixStrategies_of_evalRatPolyEuclid_eq_zero
    {G : RatBimatrixGame} {z : Fin (clearedBimatrixQuarticRatPoly G).1 → ℚ}
    (hz : evalRatPolyEuclid (clearedBimatrixQuarticRatPoly G).2.1 (ratVecToEuclid z) = 0) :
    IsRatBimatrixNashWitness G
      (extractBimatrixStrategies (G, ⟨(clearedBimatrixQuarticRatPoly G).1, z⟩)) := by
  rw [evalRatPolyEuclid_ratVecToEuclid, Rat.cast_eq_zero] at hz
  refine ⟨fun i ↦ z (bimatrixRowVar i), fun j ↦ z (bimatrixColVar j), ?_, ?_,
    isNash_of_eval_clearedBimatrixQuarticPoly_eq_zero hz⟩
  · dsimp only [extractBimatrixStrategies, fst_clearedBimatrixQuarticRatPoly]
    congr 1; funext i
    rw [dite_eq_left (by simpa using
      (bimatrixRowVar (m := G.rowsMinusOne) (n := G.colsMinusOne) i).2)]; rfl
  · dsimp only [extractBimatrixStrategies, fst_clearedBimatrixQuarticRatPoly]
    congr 1; funext j
    rw [dite_eq_left (by simpa using
      (bimatrixColVar (m := G.rowsMinusOne) (n := G.colsMinusOne) j).2)]; rfl

end GameTheory

end
