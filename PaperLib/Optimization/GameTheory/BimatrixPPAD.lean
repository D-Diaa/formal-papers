module

public import PaperLib.Optimization.GameTheory.BimatrixOneRow

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Optimization.GameTheory.BimatrixPPAD.PolyTimeReduction

/-!
# $\mathrm{PPAD}$-Hardness of Two-Player Rational Bimatrix Nash Equilibrium

This module proves the Daskalakis–Goldberg–Papadimitriou / Chen–Deng–Teng $\mathrm{PPAD}$-hardness
theorem for two-player rational bimatrix Nash equilibrium (`GameTheory.bimatrixNashProblem`) under
standard Lean axioms, derives the conditional $\mathrm{PPAD} = \mathrm{FP}$ collapse corollary, and
establishes base-case equivalences and unconditional sharpness theorems:

- **Symmetry, reductions, base cases, and sharpness**:
  player-transposition symmetry (`GameTheory.isBimatrixNash_transpose_iff`), single-column
  $(m + 1) \times 1$ closed-form pure equilibria
  (`GameTheory.exists_pure_rat_isBimatrixNash_one_col`), polynomial-time search reduction from
  single-row games to general bimatrix games
  (`GameTheory.polyTimeSearchReducible_oneRowBimatrixNashProblem_bimatrixNashProblem`), exact
  equivalence between $\mathrm{PPAD}$-hardness of `GameTheory.oneRowBimatrixNashProblem` and
  `Computability.PPADEqFP` (`GameTheory.isPPADHard_oneRowBimatrixNashProblem_iff_ppadEqFP`),
  failure of $\mathrm{PPAD}$-hardness for $1 \times (n + 1)$ games whenever
  `¬ Computability.PPADEqFP`
  (`GameTheory.not_isPPADHard_oneRowBimatrixNashProblem_of_not_ppadEqFP`),
  unconditional failure of totality when restricting to pure strategies
  (`GameTheory.not_exists_total_pure_bimatrixNash`),
  and unconditional failure of $\mathrm{PPAD}$-hardness under a collapsed source encoding
  (`GameTheory.not_isPPADHard_bimatrixNashProblem_of_collapsed_source_encoding`).
- **$\mathrm{PPAD}$-hardness and collapse corollary**:
  `GameTheory.dgp_cdt_bimatrixNash_isPPADHard` and
  `GameTheory.bimatrixNashProblem_ppadEqFP_of_inFP`, proved via the 2D Sperner / hide-and-seek
  bipartite polymatrix reduction in `PaperLib.Optimization.GameTheory.BimatrixPPAD.*`.

## Main declarations

- `GameTheory.isBimatrixNash_transpose_iff`, `GameTheory.exists_pure_rat_isBimatrixNash_one_col`,
  `GameTheory.polyTimeSearchReducible_oneRowBimatrixNashProblem_bimatrixNashProblem`,
  `GameTheory.isPPADHard_oneRowBimatrixNashProblem_iff_ppadEqFP`,
  `GameTheory.not_isPPADHard_oneRowBimatrixNashProblem_of_not_ppadEqFP`,
  `GameTheory.not_exists_total_pure_bimatrixNash`,
  `GameTheory.not_isPPADHard_bimatrixNashProblem_of_collapsed_source_encoding`: symmetry,
  base-case equivalence, and sharpness counterexamples under standard Lean axioms.
- `GameTheory.dgp_cdt_bimatrixNash_isPPADHard`, `GameTheory.bimatrixNashProblem_ppadEqFP_of_inFP`:
  $\mathrm{PPAD}$-hardness of two-player rational bimatrix Nash equilibrium and its
  $\mathrm{PPAD} = \mathrm{FP}$ collapse corollary under standard Lean axioms.
-/

public section

namespace GameTheory

open scoped Matrix
open Computability

/-! ### Unmarked Base Cases, Symmetry, and Sharpness (Standard Lean Axioms) -/

/-- Player-transposition symmetry of algebraic bimatrix Nash equilibrium: `(y, x)` is a bimatrix
Nash equilibrium of `(Bᵀ, Aᵀ)` iff `(x, y)` is a bimatrix Nash equilibrium of `(A, B)`. -/
theorem isBimatrixNash_transpose_iff {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} {x : Fin m → K} {y : Fin n → K} :
    IsBimatrixNash Bᵀ Aᵀ y x ↔ IsBimatrixNash A B x y := by
  simp only [isBimatrixNash_iff, Matrix.transpose_transpose]
  tauto

/-- **Closed-form `(m + 1) × 1` rational pure equilibrium base case**: every `(m + 1) × 1`
rational bimatrix game admits a pure rational Nash equilibrium `(Pi.single i_max 1, fun _ ↦ 1)`. -/
theorem exists_pure_rat_isBimatrixNash_one_col {m : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin 1) ℚ) :
    ∃ i_max : Fin (m + 1), IsBimatrixNash A B (Pi.single i_max 1) (fun _ ↦ 1) := by
  obtain ⟨i_max, hi⟩ := exists_pure_rat_isBimatrixNash_one_row Bᵀ Aᵀ
  exact ⟨i_max, isBimatrixNash_transpose_iff.mp hi⟩

/-- Single-row rational bimatrix Nash equilibrium (`oneRowBimatrixNashProblem`) reduces in
polynomial time to general two-player rational bimatrix Nash equilibrium (`bimatrixNashProblem`). -/
theorem polyTimeSearchReducible_oneRowBimatrixNashProblem_bimatrixNashProblem :
    PolyTimeSearchReducible encodeOneRowRatBimatrixGame
      (encodeProdList encodeRatVec encodeRatVec)
      encodeRatBimatrixGame
      (encodeProdList encodeRatVec encodeRatVec)
      oneRowBimatrixNashProblem bimatrixNashProblem :=
  ⟨OneRowRatBimatrixGame.toRatBimatrixGame, Prod.snd,
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl,
    computableInPolyTime_snd encodeOneRowRatBimatrixGame (encodeProdList encodeRatVec encodeRatVec),
    fun _ _ h ↦ h⟩

/-- **Unconditional $1 \times (n + 1)$ base-case characterization**: restricted to single-row
rational bimatrix games (`oneRowBimatrixNashProblem`), `Computability.IsPPADHard` holds if and
only if `Computability.PPADEqFP` holds. -/
theorem isPPADHard_oneRowBimatrixNashProblem_iff_ppadEqFP :
    IsPPADHard encodeOneRowRatBimatrixGame (encodeProdList encodeRatVec encodeRatVec)
      oneRowBimatrixNashProblem ↔ PPADEqFP := by
  refine ⟨fun hHard ↦ ppadEqFP_iff_endOfTheLine_inFP.mpr
    (InFP.of_searchReducible hHard oneRowBimatrixNashProblem_inFP), fun hCollapse ↦ ?_⟩
  obtain ⟨s, hs, hs_rel⟩ := ppadEqFP_iff_endOfTheLine_inFP.mp hCollapse
  let G₀ : OneRowRatBimatrixGame := ⟨0, 0, 0⟩
  refine ⟨fun _ ↦ G₀, fun p ↦ s p.1,
    computableInPolyTime_const encodeEndOfTheLine encodeOneRowRatBimatrixGame G₀,
    (computableInPolyTime_fst encodeEndOfTheLine
      (encodeProdList encodeRatVec encodeRatVec)).comp hs,
    fun I _ _ ↦ hs_rel I⟩

/-- **Row-dimension sharpness**: unless `Computability.PPADEqFP` holds, single-row rational bimatrix
games (`oneRowBimatrixNashProblem`) are not `PPAD`-hard. -/
theorem not_isPPADHard_oneRowBimatrixNashProblem_of_not_ppadEqFP (h : ¬ PPADEqFP) :
    ¬ IsPPADHard encodeOneRowRatBimatrixGame (encodeProdList encodeRatVec encodeRatVec)
      oneRowBimatrixNashProblem :=
  fun hHard ↦ h (isPPADHard_oneRowBimatrixNashProblem_iff_ppadEqFP.mp hHard)

/-- **Pure-strategy sharpness**: restricting rational bimatrix game witnesses to pure strategy
profiles fails totality on `RatBimatrixGame` (already on `2 × 2` rational Matching Pennies). -/
theorem not_exists_total_pure_bimatrixNash :
    ¬ ∃ P : TotalSearchProblem RatBimatrixGame (RatVec × RatVec),
      ∀ G w, P.rel G w ↔
        ∃ (i₀ : Fin (G.rowsMinusOne + 1)) (j₀ : Fin (G.colsMinusOne + 1)),
          w = (⟨G.rowsMinusOne + 1, Pi.single i₀ 1⟩, ⟨G.colsMinusOne + 1, Pi.single j₀ 1⟩) ∧
          bimatrixNashProblem.rel G w := by
  rintro ⟨P, hP⟩
  obtain ⟨G, _, _, _, _, hnopure⟩ := exists_nontrivial_bimatrixNashProblem_witness_no_pure
  obtain ⟨w, hw⟩ := P.total G
  obtain ⟨i₀, j₀, rfl, hrel⟩ := (hP G w).mp hw
  exact hnopure ⟨i₀, j₀, hrel⟩

private lemma tm2_iterate_halt {tm : Turing.FinTM2} (s : ℕ) (l : List (tm.Γ tm.k₁)) :
    (flip bind tm.step)^[s] (some (Turing.haltList tm l)) =
      if s = 0 then some (Turing.haltList tm l) else none := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [Function.iterate_succ_apply]
    change (flip bind tm.step)^[s] (tm.step (Turing.haltList tm l)) = none
    have hnone : tm.step (Turing.haltList tm l) = none := rfl
    rw [hnone]
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply]; exact ih

private lemma tm2OutputsInTime_output_unique {tm : Turing.FinTM2} {L : List (tm.Γ tm.k₀)}
    {l₁ l₂ : List (tm.Γ tm.k₁)} {m₁ m₂ : ℕ}
    (h₁ : Turing.TM2OutputsInTime tm L (some l₁) m₁)
    (h₂ : Turing.TM2OutputsInTime tm L (some l₂) m₂) : l₁ = l₂ := by
  have haux : ∀ {a b : List (tm.Γ tm.k₁)} {s₁ s₂ : ℕ}, s₁ ≤ s₂ →
      (flip bind tm.step)^[s₁] (some (Turing.initList tm L)) = some (Turing.haltList tm a) →
      (flip bind tm.step)^[s₂] (some (Turing.initList tm L)) = some (Turing.haltList tm b) →
      a = b := by
    intro a b s₁ s₂ hle ha hb
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle
    rw [hd, Function.iterate_add_apply, ha, tm2_iterate_halt] at hb
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [↓reduceIte, Option.some.injEq] at hb
      have hstk := congrArg (fun c : tm.Cfg ↦ c.stk tm.k₁) hb
      simpa [Turing.haltList] using hstk
    · simp [hd0] at hb
  rcases le_total h₁.steps h₂.steps with hle | hle
  · exact haux hle h₁.evals_in_steps h₂.evals_in_steps
  · exact (haux hle h₂.evals_in_steps h₁.evals_in_steps).symm

/-- **Encoding-injectivity sharpness**: under the collapsed constant instance encoding
`fun _ : EndOfTheLineInstance ↦ ([] : List Bool)`, `endOfTheLineProblem` admits no polynomial-time
search reduction to `bimatrixNashProblem`. -/
theorem not_isPPADHard_bimatrixNashProblem_of_collapsed_source_encoding :
    ¬ PolyTimeSearchReducible
      (fun _ : EndOfTheLineInstance ↦ ([] : List Bool)) (id : List Bool → List Bool)
      encodeRatBimatrixGame (encodeProdList encodeRatVec encodeRatVec)
      endOfTheLineProblem bimatrixNashProblem := by
  rintro ⟨f, g, hf, hg, hrel⟩
  rcases computableInPolyTime_iff.mp hf with ⟨Mf⟩
  rcases computableInPolyTime_iff.mp hg with ⟨Mg⟩
  let I₁ : EndOfTheLineInstance := twoBitPathInstance
  let I₂ : EndOfTheLineInstance :=
    ⟨0, ⟨0, fun k ↦ Fin.elim0 k, fun _ ↦ .const false⟩,
      ⟨0, fun k ↦ Fin.elim0 k, fun _ ↦ .const false⟩⟩
  have hf_eq : f I₁ = f I₂ := by
    have hmap := tm2OutputsInTime_output_unique (Mf.outputsFun I₁) (Mf.outputsFun I₂)
    exact encodeRatBimatrixGame_injective
      (List.map_injective_iff.mpr Mf.outputAlphabet.symm.injective hmap)
  obtain ⟨w, hw⟩ := bimatrixNashProblem.total (f I₁)
  have hw₂ : bimatrixNashProblem.rel (f I₂) w := hf_eq ▸ hw
  have hg_eq : g (I₁, w) = g (I₂, w) := by
    have hout₁ := Mg.outputsFun (I₁, w)
    have hout₂ := Mg.outputsFun (I₂, w)
    have henc : encodeProdList (fun _ : EndOfTheLineInstance ↦ ([] : List Bool))
        (encodeProdList encodeRatVec encodeRatVec) (I₁, w) =
        encodeProdList (fun _ : EndOfTheLineInstance ↦ ([] : List Bool))
        (encodeProdList encodeRatVec encodeRatVec) (I₂, w) := by simp only [encodeProdList_apply]
    rw [← henc] at hout₂
    exact List.map_injective_iff.mpr Mg.outputAlphabet.symm.injective
      (tm2OutputsInTime_output_unique hout₁ hout₂)
  have hsol₁ := hrel I₁ w hw
  have hsol₂ := hrel I₂ w hw₂
  have hlen₁ : (g (I₁, w)).length = 2 := hsol₁.1
  have hlen₂ : (g (I₂, w)).length = 1 := hsol₂.1
  rw [hg_eq] at hlen₁
  omega

/-! ### Daskalakis–Goldberg–Papadimitriou and Chen–Deng–Teng $\mathrm{PPAD}$-Hardness Theorem -/

/-- **Daskalakis–Goldberg–Papadimitriou and Chen–Deng–Teng Theorem**: computing a rational
mixed-strategy Nash equilibrium of a two-player rational bimatrix game
(`GameTheory.bimatrixNashProblem`) is $\mathrm{PPAD}$-hard under polynomial-time many-one search
reductions from `Computability.endOfTheLineProblem`.

Literature citation: C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The complexity of
computing a Nash equilibrium*, SIAM J. Comput. 39 (2009), no. 1, 195–259 (overview in Commun. ACM
52 (2009), no. 2, 89–97), Theorem 1.1; X. Chen and X. Deng, *Settling the complexity of
two-player Nash equilibrium*, Proc. 47th IEEE FOCS (2006), pp. 261–272; X. Chen, X. Deng, and
S.-H. Teng, *Settling the complexity of computing two-player Nash equilibria*, J. ACM 56 (2009),
no. 3, Art. 14, Corollary 1.2. -/
theorem dgp_cdt_bimatrixNash_isPPADHard :
    IsPPADHard encodeRatBimatrixGame (encodeProdList encodeRatVec encodeRatVec)
      bimatrixNashProblem :=
  PaperLib.Optimization.GameTheory.BimatrixPPAD.dgp_cdt_bimatrixNash_isPPADHard_proved

/-- **Bimatrix Nash $\mathrm{PPAD} = \mathrm{FP}$ collapse**: if `GameTheory.bimatrixNashProblem`
belongs to `Computability.InFP` (relative to `encodeRatBimatrixGame` and the product encoding of
`encodeRatVec`), then `Computability.PPADEqFP` holds. -/
theorem bimatrixNashProblem_ppadEqFP_of_inFP
    (hFP : InFP encodeRatBimatrixGame (encodeProdList encodeRatVec encodeRatVec)
      bimatrixNashProblem) :
    PPADEqFP :=
  ppadEqFP_iff_endOfTheLine_inFP.mpr
    (InFP.of_searchReducible dgp_cdt_bimatrixNash_isPPADHard hFP)

end GameTheory

end
