module

public import PaperLib.Optimization.GameTheory.ClearedBimatrix

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# One-Row $\mathrm{FP}$ Base Case, Mixed-Strategy Witness, and Totality Sharpness for Bimatrix Games

This module proves under standard Lean axioms:
1. **Unconditional $\mathrm{FP}$ base case**: $1 \times (n + 1)$ rational bimatrix games belong
   unconditionally to `Computability.InFP` (`GameTheory.oneRowBimatrixNashProblem_inFP`).
2. **Nontrivial $2 \times 2$ witness and totality sharpness**: $2 \times 2$ rational Matching
   Pennies admits a rational `bimatrixNashProblem` witness while admitting no pure witness
   (`GameTheory.exists_nontrivial_bimatrixNashProblem_witness_no_pure`), $0 \times n$ games admit no
   total search problem (`GameTheory.not_exists_total_rat_bimatrixNash_fin_zero`), and three-player
   binary-action integer games admit no rational-witness `TotalSearchProblem`
   (`GameTheory.not_exists_three_player_rat_nash_totalSearchProblem`).

## Main declarations

- `GameTheory.OneRowRatBimatrixGame`, `GameTheory.encodeOneRowRatBimatrixGame`,
  `GameTheory.oneRowBimatrixNashProblem`, `GameTheory.oneRowBimatrixNashProblem_inFP`:
  unconditional $\mathrm{FP}$ base case for $1 \times (n + 1)$ rational bimatrix games.
- `GameTheory.exists_nontrivial_bimatrixNashProblem_witness_no_pure`,
  `GameTheory.not_exists_total_rat_bimatrixNash_fin_zero`,
  `GameTheory.not_exists_three_player_rat_nash_totalSearchProblem`: nontrivial witness and
  totality sharpness counterexamples.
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

/-! ### Unconditional Base Cases (`1 × (n + 1)` in $\mathrm{FP}$) and Totality Sharpness -/

/-- Canonical $1 \times (n + 1)$ rational bimatrix game carrier (`rowsMinusOne = 0`). -/
@[ext]
structure OneRowRatBimatrixGame where
  /-- Number of column actions minus one, indexing columns by `Fin (colsMinusOne + 1)`. -/
  colsMinusOne : ℕ
  /-- Row player $0$'s $1 \times (n + 1)$ rational payoff matrix. -/
  payoff1 : Matrix (Fin 1) (Fin (colsMinusOne + 1)) ℚ
  /-- Column player $1$'s $1 \times (n + 1)$ rational payoff matrix. -/
  payoff2 : Matrix (Fin 1) (Fin (colsMinusOne + 1)) ℚ

/-- Embedding of `OneRowRatBimatrixGame` into `RatBimatrixGame` (`rowsMinusOne = 0`). -/
def OneRowRatBimatrixGame.toRatBimatrixGame (G : OneRowRatBimatrixGame) : RatBimatrixGame :=
  ⟨0, G.colsMinusOne, G.payoff1, G.payoff2⟩

@[simp, grind =]
lemma OneRowRatBimatrixGame.toRatBimatrixGame_rowsMinusOne (G : OneRowRatBimatrixGame) :
    G.toRatBimatrixGame.rowsMinusOne = 0 := rfl

@[simp, grind =]
lemma OneRowRatBimatrixGame.toRatBimatrixGame_colsMinusOne (G : OneRowRatBimatrixGame) :
    G.toRatBimatrixGame.colsMinusOne = G.colsMinusOne := rfl

@[simp, grind =]
lemma OneRowRatBimatrixGame.toRatBimatrixGame_payoff1 (G : OneRowRatBimatrixGame) :
    G.toRatBimatrixGame.payoff1 = G.payoff1 := rfl

@[simp, grind =]
lemma OneRowRatBimatrixGame.toRatBimatrixGame_payoff2 (G : OneRowRatBimatrixGame) :
    G.toRatBimatrixGame.payoff2 = G.payoff2 := rfl

/-- Binary encoding of `OneRowRatBimatrixGame` inherited from `encodeRatBimatrixGame`. -/
def encodeOneRowRatBimatrixGame (G : OneRowRatBimatrixGame) : List Bool :=
  encodeRatBimatrixGame G.toRatBimatrixGame

/-- Definitional formula for `encodeOneRowRatBimatrixGame`. -/
theorem encodeOneRowRatBimatrixGame_def (G : OneRowRatBimatrixGame) :
    encodeOneRowRatBimatrixGame G = encodeRatBimatrixGame G.toRatBimatrixGame := rfl

/-- Total search problem of computing a rational bimatrix Nash equilibrium of a $1 \times (n + 1)$
rational bimatrix game. -/
def oneRowBimatrixNashProblem : TotalSearchProblem OneRowRatBimatrixGame (RatVec × RatVec) :=
  ⟨fun G w ↦ IsRatBimatrixNashWitness G.toRatBimatrixGame w,
   fun G ↦ exists_isRatBimatrixNashWitness G.toRatBimatrixGame⟩

@[simp, grind =]
lemma oneRowBimatrixNashProblem_rel (G : OneRowRatBimatrixGame) (w : RatVec × RatVec) :
    oneRowBimatrixNashProblem.rel G w ↔ IsRatBimatrixNashWitness G.toRatBimatrixGame w := Iff.rfl

/-- **Unconditional $\mathrm{FP}$ base case**: restricted to $1 \times (n + 1)$ rational
bimatrix games, `oneRowBimatrixNashProblem` belongs unconditionally to `Computability.InFP`. -/
theorem oneRowBimatrixNashProblem_inFP :
    InFP encodeOneRowRatBimatrixGame (encodeProdList encodeRatVec encodeRatVec)
      oneRowBimatrixNashProblem := by
  have hto : ComputableInPolyTime encodeOneRowRatBimatrixGame encodeRatBimatrixGame
      OneRowRatBimatrixGame.toRatBimatrixGame :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  let encS := encodeProdList (encodeProdList encodeOneRowRatBimatrixGame unaryUnit)
    (id : List Bool → List Bool)
  have hG_S : ComputableInPolyTime encS encodeRatBimatrixGame
      (fun q ↦ q.1.1.toRatBimatrixGame) := (pfst.comp pfst).comp hto
  have hbest_idx : ComputableInPolyTime encS unaryUnit (fun q ↦ q.2.length) :=
    psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hcur_idx : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hbest_pay := (hG_S.prodMk hbest_idx).comp computableInPolyTime_ratBimatrixPayoff2Flat
  have hcur_pay := (hG_S.prodMk hcur_idx).comp computableInPolyTime_ratBimatrixPayoff2Flat
  have hrep : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ List.replicate q.1.2 true) :=
    (hcur_idx.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  let step : (OneRowRatBimatrixGame × ℕ) × List Bool → List Bool := fun q ↦
    if ratBimatrixPayoff2Flat q.1.1.toRatBimatrixGame q.2.length ≤
        ratBimatrixPayoff2Flat q.1.1.toRatBimatrixGame q.1.2 then
      List.replicate q.1.2 true
    else q.2
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite (computableInPolyTime_rat_le hbest_pay hcur_pay)
      hrep psnd).of_eq fun q ↦ by
        dsimp only [step]
        by_cases h : ratBimatrixPayoff2Flat q.1.1.toRatBimatrixGame q.2.length ≤
          ratBimatrixPayoff2Flat q.1.1.toRatBimatrixGame q.1.2 <;> simp [h]
  have hN1 : ComputableInPolyTime encodeOneRowRatBimatrixGame unaryUnit
      (fun G ↦ G.colsMinusOne + 1) :=
    (hto.comp computableInPolyTime_colCount).of_eq fun _ ↦ rfl
  have hinv : ∀ (G : OneRowRatBimatrixGame) (k : ℕ), k ≤ G.colsMinusOne + 1 →
      let b := (iterUnary step (fun _ ↦ []) G k).length
      b < G.colsMinusOne + 1 ∧ ∀ j < k,
        ratBimatrixPayoff2Flat G.toRatBimatrixGame j ≤
          ratBimatrixPayoff2Flat G.toRatBimatrixGame b := by
    intro G k hk
    induction k with
    | zero => rw [iterUnary_zero]; exact ⟨Nat.add_one_pos _, fun _ hj ↦ by omega⟩
    | succ k ih =>
      obtain ⟨hb_lt, hb_max⟩ := ih (by omega)
      rw [iterUnary_succ]; dsimp only [step]
      set b := (iterUnary step (fun _ ↦ []) G k).length
      by_cases hle : ratBimatrixPayoff2Flat G.toRatBimatrixGame b ≤
          ratBimatrixPayoff2Flat G.toRatBimatrixGame k
      · simp only [hle, ↓reduceIte, List.length_replicate]; refine ⟨by omega, fun j hj ↦ ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj'
        · exact le_rfl
        · exact (hb_max j hj').trans hle
      · simp only [hle, ↓reduceIte]; refine ⟨hb_lt, fun j hj ↦ ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj'
        · exact le_of_not_ge hle
        · exact hb_max j hj'
  rcases hN1.exists_output_length_poly with ⟨BN, hBN⟩
  let jMax : OneRowRatBimatrixGame → ℕ := fun G ↦
    (iterUnary step (fun _ ↦ []) G (G.colsMinusOne + 1)).length
  have hjMax : ComputableInPolyTime encodeOneRowRatBimatrixGame unaryUnit jMax :=
    ((hN1.iterate_unary (pconst []) hstep BN fun G k hk ↦ by
      have hlen := hBN G
      rw [length_unaryUnit] at hlen
      exact (hinv G k hk).1.le.trans hlen).comp
        (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun _ ↦ rfl
  let colOut : OneRowRatBimatrixGame → RatVec := fun G ↦
    ⟨G.colsMinusOne + 1, fun j ↦ if j.1 = jMax G then 1 else 0⟩
  have hhead : ComputableInPolyTime encodeOneRowRatBimatrixGame (id : List Bool → List Bool)
      (fun G ↦ encodeBinaryNatList [G.colsMinusOne + 1]) :=
    ((hN1.comp computableInPolyTime_encodeBinaryNat).comp
      computableInPolyTime_wrapBinaryNatBits).of_eq fun G ↦
        wrapBinaryNatBits_encodeBinaryNat (G.colsMinusOne + 1)
  let encL := encodeProdList encodeOneRowRatBimatrixGame unaryUnit
  have hchunk := ComputableInPolyTime.ite
    ((psnd.prodMk (pfst.comp hjMax)).comp computableInPolyTime_eq_unary)
    (pconst (ea := encL) (eb := (id : List Bool → List Bool)) (encodeBinaryRat 1))
    (pconst (ea := encL) (eb := (id : List Bool → List Bool)) (encodeBinaryRat 0))
  have hcolOut : ComputableInPolyTime encodeOneRowRatBimatrixGame encodeRatVec colOut := by
    refine ((hhead.prodMk (hN1.build_flatMap_bool hchunk)).comp
      computableInPolyTime_list_append).of_encode_eq fun G ↦ ?_
    rw [encodeRatVec_eq_append]; dsimp only [colOut, Function.comp_apply]; congr 1
    have hfl_rat : ∀ l : List ℚ, encodeBinaryRatList l = l.flatMap encodeBinaryRat := fun l ↦ by
      induction l with
      | nil => simp
      | cons _ _ ih => rw [encodeBinaryRatList_cons, List.flatMap_cons, ih]
    rw [hfl_rat, List.flatMap_map]
    have hfr : (List.finRange (G.colsMinusOne + 1)).map
        (fun j : Fin (G.colsMinusOne + 1) ↦ encodeBinaryRat (if j.1 = jMax G then 1 else 0)) =
        (List.range (G.colsMinusOne + 1)).map
          (fun j ↦ if decide (j = jMax G) = true then encodeBinaryRat 1 else encodeBinaryRat 0) :=
      List.ext_getElem (by simp) fun j hj _ ↦ by
        simp only [List.length_map, List.length_finRange] at hj
        by_cases he : j = jMax G <;> simp [he]
    rw [List.flatMap_def, List.flatMap_def, hfr]
  refine ⟨fun G ↦ (⟨1, fun _ ↦ 1⟩, colOut G),
    (pconst (⟨1, fun _ ↦ 1⟩ : RatVec)).prodMk hcolOut, fun G ↦ ?_⟩
  obtain ⟨hb_lt, hb_max⟩ := hinv G (G.colsMinusOne + 1) le_rfl
  let j₀ : Fin (G.colsMinusOne + 1) := ⟨jMax G, hb_lt⟩
  have hcol_eq : (fun j : Fin (G.colsMinusOne + 1) ↦ if j.1 = jMax G then (1 : ℚ) else 0) =
      Pi.single j₀ 1 := by ext j; simp [Pi.single_apply, j₀, Fin.ext_iff]
  refine ⟨fun _ ↦ 1, Pi.single j₀ 1, rfl,
    by dsimp [colOut]; rw [hcol_eq]; rfl,
    isBimatrixNash_one_row_single G.payoff1 G.payoff2 fun j ↦ ?_⟩
  have hpay_eq : ∀ c : Fin (G.colsMinusOne + 1),
      ratBimatrixPayoff2Flat G.toRatBimatrixGame c.1 = G.payoff2 0 c := fun c ↦ by
    have h := ratBimatrixPayoff2Flat_rowMajor G.toRatBimatrixGame 0 c
    rw [Fin.val_zero, zero_mul, zero_add] at h
    exact h
  rw [← hpay_eq j, ← hpay_eq j₀]; exact hb_max j.1 j.2

/-- **Nontrivial $2 \times 2$ witness for `bimatrixNashProblem`**: there exists a $2 \times 2$
`RatBimatrixGame` (rational Matching Pennies) on which `((1/2, 1/2), (1/2, 1/2))` is a valid witness
of `bimatrixNashProblem` while no pure strategy pair is a valid witness. -/
theorem exists_nontrivial_bimatrixNashProblem_witness_no_pure :
    ∃ (G : RatBimatrixGame) (w : RatVec × RatVec),
      G.rowsMinusOne = 1 ∧ G.colsMinusOne = 1 ∧
      bimatrixNashProblem.rel G w ∧
      ¬ ∃ (i₀ : Fin (G.rowsMinusOne + 1)) (j₀ : Fin (G.colsMinusOne + 1)),
        bimatrixNashProblem.rel G
          (⟨G.rowsMinusOne + 1, Pi.single i₀ 1⟩, ⟨G.colsMinusOne + 1, Pi.single j₀ 1⟩) := by
  let MP : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 1 else -1
  let G : RatBimatrixGame := ⟨1, 1, MP, -MP⟩
  refine ⟨G, (⟨2, fun _ ↦ 1 / 2⟩, ⟨2, fun _ ↦ 1 / 2⟩), rfl, rfl, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, rfl, rfl, ?_⟩
    rw [RatBimatrixGame.isNash_iff, isBimatrixNash_iff]
    refine ⟨fun _ ↦ by norm_num, by simp [G], fun _ ↦ by norm_num, by simp [G],
      fun i ↦ by fin_cases i <;> simp [G, MP, Matrix.mulVec, dotProduct],
      fun j ↦ by fin_cases j <;> simp [G, MP, Matrix.mulVec, dotProduct]⟩
  · rintro ⟨i₀, j₀, x, y, hx, hy, hNash⟩
    have hx' : x = Pi.single i₀ 1 := eq_of_heq (Sigma.ext_iff.mp hx).2.symm
    have hy' : y = Pi.single j₀ 1 := eq_of_heq (Sigma.ext_iff.mp hy).2.symm
    subst hx'; subst hy'
    have hrow := hNash.row_bestResponse; have hcol := hNash.col_bestResponse
    fin_cases i₀ <;> fin_cases j₀
    · have hc := hcol 1; simp [G, MP, Matrix.mulVec, dotProduct] at hc; linarith
    · have hr := hrow 1; simp [G, MP, Matrix.mulVec, dotProduct] at hr; linarith
    · have hr := hrow 0; simp [G, MP, Matrix.mulVec, dotProduct] at hr; linarith
    · have hc := hcol 0; simp [G, MP, Matrix.mulVec, dotProduct] at hc; linarith

/-- **Empty-action sharpness for `TotalSearchProblem`**: when the row player has zero actions
(`Fin 0`), no `TotalSearchProblem` for `IsBimatrixNash` exists over `ℚ`. -/
theorem not_exists_total_rat_bimatrixNash_fin_zero (n : ℕ) :
    ¬ ∃ P : TotalSearchProblem (Matrix (Fin 0) (Fin n) ℚ × Matrix (Fin 0) (Fin n) ℚ)
        ((Fin 0 → ℚ) × (Fin n → ℚ)),
      ∀ AB xy, P.rel AB xy ↔ IsBimatrixNash AB.1 AB.2 xy.1 xy.2 := by
  rintro ⟨P, hP⟩; obtain ⟨xy, hrel⟩ := P.total (0, 0)
  exact not_exists_isBimatrixNash_fin_zero 0 0 ⟨xy.1, xy.2, (hP (0, 0) xy).mp hrel⟩

/-- **Three-player sharpness for rational-witness `TotalSearchProblem`**: by Nash's three-player
irrationality theorem, no `TotalSearchProblem` outputting rational mixed-strategy profiles exists
for three-player binary-action integer games. -/
theorem not_exists_three_player_rat_nash_totalSearchProblem :
    ¬ ∃ P : TotalSearchProblem (Fin 3 → (Fin 3 → Fin 2) → ℤ) (Fin 3 → Fin 2 → ℚ),
      ∀ u w, P.rel u w ↔
        ∃ σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2),
          (∀ i a, (σ i).weights a = (w i a : ℝ)) ∧
          IsMixedNashEquilibrium (fun i a ↦ (u i a : ℝ)) σ := by
  rintro ⟨P, hP⟩
  obtain ⟨u, _, hno⟩ := exists_three_player_int_game_no_rational_nash
  obtain ⟨w, hw⟩ := P.total u
  obtain ⟨σ, hweights, hNash⟩ := (hP u w).mp hw
  exact hno ⟨σ, hNash, fun i a ↦ ⟨w i a, hweights i a⟩⟩

end GameTheory

end
