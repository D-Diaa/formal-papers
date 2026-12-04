module

public import PaperLib.InformationTheory.Coding.RandomSchurSquare
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Non-Asymptotic and Asymptotic Schur-Square Dimension Bounds for Random Systematic Codes

This module establishes non-asymptotic Markov and rank-stratified tail bounds and the full
asymptotic Schur-square dimension convergence theorem for uniformly random systematic linear
codes over an arbitrary finite field `F` of cardinality `q = Fintype.card F` (including
characteristic `2`), under standard Lean axioms:

1. **Characteristic-`2` rank-`3` exclusion and non-asymptotic stratified bounds**: over a field of
   characteristic `2`, every `3 × 3` principal submatrix of a symmetric zero-diagonal matrix `M`
   has determinant `2 * M₀₁ * M₀₂ * M₁₂ = 0`, so no symmetric zero-diagonal matrix has rank `3`.
   Combining `CodingTheory.sum_card_ker_quadraticEvalMap` with Markov's inequality on
   `Nat.card (LinearMap.ker (CodingTheory.quadraticEvalMap Rmat)) - 1` and stratifying nonzero
   coefficient vectors `a : StrictPair k → F` by `r = (symmZeroDiagMatrix a).rank ∈ [2, k]`
   (omitting `r = 3` when `ringChar F = 2`) yields explicit non-asymptotic cardinality and
   probability bounds (`CodingTheory.card_finrank_schurSquare_systematicCode_le_bound`,
   `CodingTheory.prob_finrank_schurSquare_systematicCode_le_bound`).
2. **Asymptotic Schur-square dimension convergence**: for every finite field `F`, any real
   parameters `α > 0` and `ε < 1` (in particular `0 < ε < 1`), and any length schedule
   `n : ℕ → ℕ` eventually satisfying `(k + 1).choose 2 ≤ n k`, the proportion of parity-check
   matrices `Rmat : Matrix (Fin k) (Fin (n k - k)) F` with
   `Module.finrank F (schurSquare (systematicCode Rmat)) ≤ (k + 1).choose 2 * (1 - α * k ^ (-ε))`
   converges to `0` as `k → ∞` (`CodingTheory.tendsto_prob_finrank_schurSquare_systematicCode`).
3. **Concrete witnesses and sharpness**: explicit parity blocks over `ZMod 2` (`k = 2, n = 4`
   and `k = 3, n = 6`) and `ZMod 3` (`k = 3, n = 6`) attain the maximal Schur-square dimension
   `(k + 1).choose 2`, while any `m × n` parity block with total length `m + n < (m + 1).choose 2`
   necessarily has strictly smaller Schur-square dimension
   (`CodingTheory.finrank_schurSquare_systematicCode_lt_of_lt`).

## Main declarations

* `CodingTheory.card_finrank_schurSquare_systematicCode_le_bound`,
  `CodingTheory.prob_finrank_schurSquare_systematicCode_le_bound`.
* `CodingTheory.tendsto_prob_finrank_schurSquare_systematicCode`.
* `CodingTheory.finrank_schurSquare_systematicCode_eq_three_zmod_two`,
  `CodingTheory.finrank_schurSquare_systematicCode_eq_six_zmod_two`,
  `CodingTheory.finrank_schurSquare_systematicCode_eq_six_zmod_three`,
  `CodingTheory.finrank_schurSquare_systematicCode_lt_of_lt`.
-/

public section

noncomputable section

namespace CodingTheory

open Matrix TauCeti

/-! ### Characteristic-2 rank exclusion and non-asymptotic stratified Markov bounds -/

section MarkovBound

private theorem exists_principal_submatrix_det_ne_zero {F ι : Type*} [Field F] [Fintype ι]
    {M : Matrix ι ι F} (hsym : M.IsSymm) :
    ∃ e : Fin M.rank ↪ ι, (M.submatrix e e).det ≠ 0 := by
  classical
  obtain ⟨s, hli, hgen⟩ := Matrix.exists_linearIndependent_generatedBy_submatrix M
  have hscard : s.card = M.rank := by
    have h1 := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy (M.submatrix ((↑) : s → ι) id)) hli
    rw [hgen, Matrix.finrank_generatedBy] at h1
    simpa using h1
  have hcol_rank : (M.submatrix id ((↑) : s → ι)).rank = s.card := by
    have hMt : (M.submatrix ((↑) : s → ι) id)ᵀ = M.submatrix id ((↑) : s → ι) := by
      ext i j; exact hsym.apply i j.1
    rw [← hMt, Matrix.rank_transpose, ← Matrix.finrank_generatedBy, hgen,
      Matrix.finrank_generatedBy, hscard]
  choose c hc using fun i ↦ Matrix.mem_generatedBy_iff.mp
    (hgen ▸ Matrix.row_mem_generatedBy M i)
  have hsub_col : M.submatrix id ((↑) : s → ι) =
      Matrix.of c * M.submatrix ((↑) : s → ι) ((↑) : s → ι) := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using (congrFun (hc i) j.1).symm
  have hss_rank : (M.submatrix ((↑) : s → ι) ((↑) : s → ι)).rank = s.card := by
    refine le_antisymm ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe s)) ?_
    calc s.card = (M.submatrix id ((↑) : s → ι)).rank := hcol_rank.symm
      _ = (Matrix.of c * M.submatrix ((↑) : s → ι) ((↑) : s → ι)).rank :=
          congrArg Matrix.rank hsub_col
      _ ≤ (M.submatrix ((↑) : s → ι) ((↑) : s → ι)).rank := Matrix.rank_mul_le_right _ _
  have hunit : IsUnit (M.submatrix ((↑) : s → ι) ((↑) : s → ι)) := by
    rw [← Matrix.mulVec_injective_iff_isUnit,
      ← Matrix.rank_eq_card_iff_mulVec_injective _, hss_rank, Fintype.card_coe]
  have hdet_s : (M.submatrix ((↑) : s → ι) ((↑) : s → ι)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  let eqv : Fin M.rank ≃ s := (Fintype.equivFinOfCardEq (by simp [hscard])).symm
  let e : Fin M.rank ↪ ι := ⟨fun i ↦ (eqv i).1, fun a b hab ↦ eqv.injective (Subtype.ext hab)⟩
  refine ⟨e, ?_⟩
  have hre : M.submatrix e e =
      Matrix.reindex eqv.symm eqv.symm (M.submatrix ((↑) : s → ι) ((↑) : s → ι)) := rfl
  rw [hre, Matrix.det_reindex_self]
  exact hdet_s

private theorem rank_ne_three_of_two_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    (h2 : (2 : F) = 0) {M : Matrix ι ι F} (hsym : M.IsSymm) (hdiag : ∀ i, M i i = 0) :
    M.rank ≠ 3 := by
  intro hr
  obtain ⟨e, hdet⟩ := exists_principal_submatrix_det_ne_zero hsym
  let e3 : Fin 3 ↪ ι :=
    (⟨Fin.cast hr.symm, Fin.cast_injective _⟩ : Fin 3 ↪ Fin M.rank).trans e
  let B : Matrix (Fin 3) (Fin 3) F := M.submatrix e3 e3
  have hBdet_ne : B.det ≠ 0 := by
    let eqv : Fin M.rank ≃ Fin 3 := (Fin.castOrderIso hr).toEquiv
    have hBeq : B = Matrix.reindex eqv eqv (M.submatrix e e) := by
      ext i j; simp [B, e3, eqv]
    rw [hBeq, Matrix.det_reindex_self]
    exact hdet
  have hBdiag : ∀ i : Fin 3, B i i = 0 := fun i ↦ hdiag (e3 i)
  have hBsym : ∀ i j : Fin 3, B i j = B j i := fun i j ↦ hsym.apply (e3 j) (e3 i)
  have hBdet_eq : B.det = 0 := by
    rw [Matrix.det_fin_three, hBdiag 0, hBdiag 1, hBdiag 2, hBsym 1 0, hBsym 2 0, hBsym 2 1]
    have hmul : B 0 1 * B 1 2 * B 0 2 + B 0 2 * B 0 1 * B 1 2 =
        (2 : F) * (B 0 1 * B 0 2 * B 1 2) := by ring
    calc 0 * 0 * 0 - 0 * B 1 2 * B 1 2 - B 0 1 * B 0 1 * 0 + B 0 1 * B 1 2 * B 0 2 +
          B 0 2 * B 0 1 * B 1 2 - B 0 2 * 0 * B 0 2
        = B 0 1 * B 1 2 * B 0 2 + B 0 2 * B 0 1 * B 1 2 := by ring
      _ = (2 : F) * (B 0 1 * B 0 2 * B 1 2) := hmul
      _ = 0 := by rw [h2, zero_mul]
  exact hBdet_ne hBdet_eq

private theorem two_eq_zero_iff_ringChar_eq_two {F : Type*} [Field F] [Finite F] :
    (2 : F) = 0 ↔ ringChar F = 2 := by
  have hp : Nat.Prime (ringChar F) :=
    (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right
      (CharP.char_ne_zero_of_finite F (ringChar F))
  rw [show (2 : F) = ((2 : ℕ) : F) from rfl, ringChar.spec, Nat.dvd_prime Nat.prime_two]
  exact ⟨fun h ↦ h.resolve_left hp.ne_one, Or.inr⟩

private theorem card_ge_three_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (h : ringChar F ≠ 2) : 3 ≤ Fintype.card F := by
  classical
  have h2 : (2 : F) ≠ 0 := mt two_eq_zero_iff_ringChar_eq_two.mp h
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_contra hlt
  have hq : Fintype.card F = 2 := by omega
  have h21 : (2 : F) ≠ 1 := fun heq ↦ one_ne_zero (by linear_combination heq : (1 : F) = 0)
  let s : Finset F := {0, 1, 2}
  have hcard : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h21.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨zero_ne_one, h2.symm⟩
  have hle : s.card ≤ Fintype.card F := Finset.card_le_univ s
  omega

/-- **Non-asymptotic Markov and rank-stratified cardinality bound**: over any finite field `F` of
cardinality `q = Fintype.card F`, for `1 ≤ k`, `c : ℕ`, and `1 ≤ δ`, the number of `k × c` parity
blocks `Rmat` whose systematic code has Schur-square dimension at most `(k + 1).choose 2 - δ` is
bounded by `((q ^ δ - 1)⁻¹)` times the rank-stratified second-moment sum over `r ∈ [2, k]`, with
the `r = 3` stratum omitted when `ringChar F = 2`. -/
theorem card_finrank_schurSquare_systematicCode_le_bound {F : Type*} [Field F] [Fintype F]
    {k c : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 1 ≤ δ) :
    ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin c) F ↦
        (Module.finrank F (schurSquare (systematicCode Rmat)) : ℝ) ≤
          ((k + 1).choose 2 : ℝ) - δ).card : ℝ) ≤
      ((Fintype.card F : ℝ) ^ δ - 1)⁻¹ *
        ((k.choose 2 : ℝ) * (Fintype.card F : ℝ) ^ (k.choose 2 - (k - 2).choose 2) *
            ((2 * (Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (k - 2)) ^ c +
          ∑ r ∈ (if ringChar F = 2 then Finset.Icc 4 k else Finset.Icc 3 k),
            (k.choose r : ℝ) * (Fintype.card F : ℝ) ^ (k.choose 2 - (k - r).choose 2) *
              ((Fintype.card F : ℝ) ^ (k - 1) +
                (Fintype.card F : ℝ) ^ ((2 * (k : ℝ) - (r : ℝ)) / 2)) ^ c) := by
  classical
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) ^ δ - 1 := sub_pos.mpr (Real.one_lt_rpow hq1 (by linarith))
  let Sbad : Finset (Matrix (Fin k) (Fin c) F) :=
    Finset.univ.filter fun Rmat ↦
      (Module.finrank F (schurSquare (systematicCode Rmat)) : ℝ) ≤ ((k + 1).choose 2 : ℝ) - δ
  have hker_nonneg : ∀ Rmat : Matrix (Fin k) (Fin c) F,
      (0 : ℝ) ≤ (Nat.card (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ) - 1 := fun Rmat ↦ by
    have hpos : 1 ≤ Nat.card (LinearMap.ker (quadraticEvalMap Rmat)) := Nat.card_pos
    exact sub_nonneg.mpr (by exact_mod_cast hpos)
  have hbad_le : ∀ Rmat ∈ Sbad,
      (q : ℝ) ^ δ - 1 ≤ (Nat.card (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ) - 1 := by
    intro Rmat hRmat
    simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at hRmat
    rw [finrank_schurSquare_systematicCode_eq Rmat] at hRmat
    have hker_le_choose : Module.finrank F (LinearMap.ker (quadraticEvalMap Rmat)) ≤
        (k + 1).choose 2 := by
      calc Module.finrank F (LinearMap.ker (quadraticEvalMap Rmat))
          ≤ Module.finrank F (StrictPair k → F) := Submodule.finrank_le _
        _ = k.choose 2 := by rw [Module.finrank_fintype_fun_eq_card, card_strictPair]
        _ ≤ (k + 1).choose 2 := Nat.choose_le_choose 2 (Nat.le_succ k)
    have hδ_le : δ ≤ (Module.finrank F (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ) := by
      rw [Nat.cast_sub hker_le_choose] at hRmat
      linarith
    have hcard_eq : (Nat.card (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ) =
        (q : ℝ) ^ (Module.finrank F (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F),
        Real.rpow_natCast]
      push_cast [q]
      rfl
    rw [hcard_eq]
    exact sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hq1.le hδ_le) 1
  have hmarkov : (Sbad.card : ℝ) * ((q : ℝ) ^ δ - 1) ≤
      ∑ Rmat : Matrix (Fin k) (Fin c) F,
        ((Nat.card (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ) - 1) := by
    calc (Sbad.card : ℝ) * ((q : ℝ) ^ δ - 1)
        = ∑ _ ∈ Sbad, ((q : ℝ) ^ δ - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ Rmat ∈ Sbad, ((Nat.card (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ) - 1) :=
          Finset.sum_le_sum hbad_le
      _ ≤ ∑ Rmat : Matrix (Fin k) (Fin c) F,
            ((Nat.card (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sbad) fun Rmat _ _ ↦
            hker_nonneg Rmat
  have hsum_eq :
      (∑ Rmat : Matrix (Fin k) (Fin c) F,
          ((Nat.card (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ) - 1)) =
        ∑ a ∈ Finset.univ.erase (0 : StrictPair k → F),
          ((Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm a u = 0).card : ℝ) ^ c := by
    have hsum_nat := sum_card_ker_quadraticEvalMap (F := F) k c
    have hsum_real : (∑ Rmat : Matrix (Fin k) (Fin c) F,
          (Nat.card (LinearMap.ker (quadraticEvalMap Rmat)) : ℝ)) =
        ∑ a : StrictPair k → F,
          ((Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm a u = 0).card : ℝ) ^ c := by
      exact_mod_cast hsum_nat
    have ha0 : ((Finset.univ.filter fun u : Fin k → F ↦
          pairQuadForm (0 : StrictPair k → F) u = 0).card : ℝ) ^ c =
        (Fintype.card (Matrix (Fin k) (Fin c) F) : ℝ) := by
      have hfilt : (Finset.univ.filter fun u : Fin k → F ↦
            pairQuadForm (0 : StrictPair k → F) u = 0) = Finset.univ := by
        ext u; simp
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      change _ = (Fintype.card (Fin k → Fin c → F) : ℝ)
      simp only [Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm k c]
    rw [Finset.sum_sub_distrib, hsum_real, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : _)),
      ha0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  let Ige3 : Finset ℕ := if ringChar F = 2 then Finset.Icc 4 k else Finset.Icc 3 k
  let Rset : Finset ℕ := insert 2 Ige3
  have h2_notin : 2 ∉ Ige3 := by
    dsimp [Ige3]; split_ifs <;> simp
  have hmaps : ∀ a ∈ Finset.univ.erase (0 : StrictPair k → F),
      (symmZeroDiagMatrix a).rank ∈ Rset := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    let r := (symmZeroDiagMatrix a).rank
    have hrk : r ≤ k :=
      (Matrix.rank_le_card_height (symmZeroDiagMatrix a)).trans_eq (Fintype.card_fin k)
    have hr0 : r ≠ 0 := by
      intro h0
      have hM0 : symmZeroDiagMatrix a = 0 := by
        by_contra hne
        have hex : ∃ i j : Fin k, symmZeroDiagMatrix a i j ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
        obtain ⟨i, j, hij⟩ := hex
        let r1 : Fin 1 ↪ Fin k := ⟨fun _ ↦ i, fun x y _ ↦ Subsingleton.elim x y⟩
        let c1 : Fin 1 ↪ Fin k := ⟨fun _ ↦ j, fun x y _ ↦ Subsingleton.elim x y⟩
        have hdet1 : ((symmZeroDiagMatrix a).submatrix r1 c1).det ≠ 0 := by
          rw [Matrix.det_fin_one]
          exact hij
        have h1 : 1 ≤ r := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r1, c1, hdet1⟩
        omega
      exact ha0 ((symmZeroDiagMatrix_eq_zero_iff a).mp hM0)
    have hr1 : r ≠ 1 := rank_ne_one_of_isSymm_diag_zero
      (isSymm_symmZeroDiagMatrix a) (symmZeroDiagMatrix_apply_self a)
    simp only [Rset, Finset.mem_insert, Ige3]
    by_cases h2 : ringChar F = 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      have hr3 : r ≠ 3 := rank_ne_three_of_two_eq_zero
        (two_eq_zero_iff_ringChar_eq_two.mpr h2)
        (isSymm_symmZeroDiagMatrix a) (symmZeroDiagMatrix_apply_self a)
      simp only [Finset.mem_Icc]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      simp only [Finset.mem_Icc]; omega
  have hstrat :
      (∑ a ∈ Finset.univ.erase (0 : StrictPair k → F),
          ((Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm a u = 0).card : ℝ) ^ c) ≤
        (k.choose 2 : ℝ) * (q : ℝ) ^ (k.choose 2 - (k - 2).choose 2) *
            ((2 * (q : ℝ) - 1) * (q : ℝ) ^ (k - 2)) ^ c +
          ∑ r ∈ Ige3,
            (k.choose r : ℝ) * (q : ℝ) ^ (k.choose 2 - (k - r).choose 2) *
              ((q : ℝ) ^ (k - 1) + (q : ℝ) ^ ((2 * (k : ℝ) - (r : ℝ)) / 2)) ^ c := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_insert h2_notin]
    refine add_le_add ?_ (Finset.sum_le_sum fun r hr ↦ ?_)
    · let fib2 := (Finset.univ.erase (0 : StrictPair k → F)).filter
        fun a ↦ (symmZeroDiagMatrix a).rank = 2
      have hterm2 : ∀ a ∈ fib2,
          ((Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm a u = 0).card : ℝ) ^ c ≤
            ((2 * (q : ℝ) - 1) * (q : ℝ) ^ (k - 2)) ^ c := by
        intro a ha
        have hrank : (symmZeroDiagMatrix a).rank = 2 := (Finset.mem_filter.mp ha).2
        have hcard2 := card_pairQuadForm_zero_rank_two_le (F := F) hrank
        have hcard2R : ((Finset.univ.filter fun u : Fin k → F ↦
              pairQuadForm a u = 0).card : ℝ) ≤
            (2 * (q : ℝ) - 1) * (q : ℝ) ^ (k - 2) := by
          have h2q : 1 ≤ 2 * q := by omega
          have hle : ((Finset.univ.filter fun u : Fin k → F ↦
                pairQuadForm a u = 0).card : ℝ) ≤
              (((2 * q - 1) * q ^ (k - 2) : ℕ) : ℝ) := by exact_mod_cast hcard2
          rw [Nat.cast_mul, Nat.cast_sub h2q, Nat.cast_pow] at hle
          push_cast at hle
          exact hle
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard2R c
      by_cases hk2 : 2 ≤ k
      · have hfib_card : (fib2.card : ℝ) ≤
            (k.choose 2 : ℝ) * (q : ℝ) ^ (k.choose 2 - (k - 2).choose 2) := by
          have hsub : fib2 ⊆ Finset.univ.filter fun a : StrictPair k → F ↦
              (symmZeroDiagMatrix a).rank = 2 := fun a ha ↦ by
            simp only [fib2, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ha.2
          have hle := (Finset.card_le_card hsub).trans (card_symmZeroDiag_rank_le)
          exact_mod_cast hle
        calc ∑ a ∈ fib2,
              ((Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm a u = 0).card : ℝ) ^ c
            ≤ ∑ _ ∈ fib2, ((2 * (q : ℝ) - 1) * (q : ℝ) ^ (k - 2)) ^ c :=
              Finset.sum_le_sum hterm2
          _ = (fib2.card : ℝ) * ((2 * (q : ℝ) - 1) * (q : ℝ) ^ (k - 2)) ^ c := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k.choose 2 : ℝ) * (q : ℝ) ^ (k.choose 2 - (k - 2).choose 2) *
                ((2 * (q : ℝ) - 1) * (q : ℝ) ^ (k - 2)) ^ c := by
              have h2q : 0 ≤ 2 * (q : ℝ) - 1 := by linarith
              have hbase : 0 ≤ (2 * (q : ℝ) - 1) * (q : ℝ) ^ (k - 2) := by positivity
              exact mul_le_mul_of_nonneg_right hfib_card (pow_nonneg hbase c)
      · have hfib_empty : fib2 = ∅ := by
          ext a; simp only [fib2, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hrank
          have := (Matrix.rank_le_card_height (symmZeroDiagMatrix a)).trans_eq
            (Fintype.card_fin k)
          omega
        have hk1 : k = 1 := by omega
        subst hk1
        change ∑ a ∈ fib2, _ ≤ _
        rw [hfib_empty, Finset.sum_empty]
        simp
    · let fibr := (Finset.univ.erase (0 : StrictPair k → F)).filter
        fun a ↦ (symmZeroDiagMatrix a).rank = r
      have htermr : ∀ a ∈ fibr,
          ((Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm a u = 0).card : ℝ) ^ c ≤
            ((q : ℝ) ^ (k - 1) + (q : ℝ) ^ ((2 * (k : ℝ) - (r : ℝ)) / 2)) ^ c := by
        intro a ha
        have hrank : (symmZeroDiagMatrix a).rank = r := (Finset.mem_filter.mp ha).2
        have hle := card_pairQuadForm_zero_le (F := F) hk a
        rw [hrank] at hle
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle c
      have hfib_card : (fibr.card : ℝ) ≤
          (k.choose r : ℝ) * (q : ℝ) ^ (k.choose 2 - (k - r).choose 2) := by
        have hsub : fibr ⊆ Finset.univ.filter fun a : StrictPair k → F ↦
            (symmZeroDiagMatrix a).rank = r := fun a ha ↦ by
          simp only [fibr, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact ha.2
        exact_mod_cast (Finset.card_le_card hsub).trans (card_symmZeroDiag_rank_le)
      calc ∑ a ∈ fibr,
            ((Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm a u = 0).card : ℝ) ^ c
          ≤ ∑ _ ∈ fibr, ((q : ℝ) ^ (k - 1) + (q : ℝ) ^ ((2 * (k : ℝ) - (r : ℝ)) / 2)) ^ c :=
            Finset.sum_le_sum htermr
        _ = (fibr.card : ℝ) *
              ((q : ℝ) ^ (k - 1) + (q : ℝ) ^ ((2 * (k : ℝ) - (r : ℝ)) / 2)) ^ c := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k.choose r : ℝ) * (q : ℝ) ^ (k.choose 2 - (k - r).choose 2) *
              ((q : ℝ) ^ (k - 1) + (q : ℝ) ^ ((2 * (k : ℝ) - (r : ℝ)) / 2)) ^ c := by
            gcongr
  have hcomb : (Sbad.card : ℝ) * ((q : ℝ) ^ δ - 1) ≤ _ :=
    hmarkov.trans (hsum_eq.symm ▸ hstrat)
  rw [← le_div_iff₀ hq_sub_pos, div_eq_inv_mul] at hcomb
  exact hcomb

/-- **Normalized non-asymptotic probability bound**: dividing
`card_finrank_schurSquare_systematicCode_le_bound` by `q ^ (k * c)` expresses the tail
probability bound in terms of normalized zero densities `(2 * q - 1) / q ^ 2` and
`q⁻¹ + q ^ (-(r : ℝ) / 2)`. -/
theorem prob_finrank_schurSquare_systematicCode_le_bound {F : Type*} [Field F] [Fintype F]
    {k c : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 1 ≤ δ) :
    ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin c) F ↦
        (Module.finrank F (schurSquare (systematicCode Rmat)) : ℝ) ≤
          ((k + 1).choose 2 : ℝ) - δ).card : ℝ) /
      (Fintype.card F : ℝ) ^ (k * c) ≤
      ((Fintype.card F : ℝ) ^ δ - 1)⁻¹ *
        ((k.choose 2 : ℝ) * (Fintype.card F : ℝ) ^ (k.choose 2 - (k - 2).choose 2) *
            ((2 * (Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2) ^ c +
          ∑ r ∈ (if ringChar F = 2 then Finset.Icc 4 k else Finset.Icc 3 k),
            (k.choose r : ℝ) * (Fintype.card F : ℝ) ^ (k.choose 2 - (k - r).choose 2) *
              ((Fintype.card F : ℝ)⁻¹ + (Fintype.card F : ℝ) ^ (-(r : ℝ) / 2)) ^ c) := by
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqkc_pos : 0 < q ^ (k * c) := pow_pos hq0 (k * c)
  have hbase := card_finrank_schurSquare_systematicCode_le_bound (F := F) (c := c) hk hδ
  have hdiv := div_le_div_of_nonneg_right hbase hqkc_pos.le
  have hpow_kc : q ^ (k * c) = (q ^ k) ^ c := by rw [pow_mul]
  have hr2 : (k.choose 2 : ℝ) * q ^ (k.choose 2 - (k - 2).choose 2) *
        ((2 * q - 1) * q ^ (k - 2)) ^ c / q ^ (k * c) =
      (k.choose 2 : ℝ) * q ^ (k.choose 2 - (k - 2).choose 2) *
        ((2 * q - 1) / q ^ 2) ^ c := by
    by_cases hk2 : 2 ≤ k
    · rw [hpow_kc, mul_div_assoc, ← div_pow]
      congr 2
      have hqk : q ^ k = q ^ (k - 2) * q ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [hqk]
      field_simp [hq0.ne']
    · have hk1 : k = 1 := by omega
      subst hk1
      simp
  have hr_ge3 : ∀ r : ℕ,
      (k.choose r : ℝ) * q ^ (k.choose 2 - (k - r).choose 2) *
          (q ^ (k - 1) + q ^ ((2 * (k : ℝ) - (r : ℝ)) / 2)) ^ c / q ^ (k * c) =
        (k.choose r : ℝ) * q ^ (k.choose 2 - (k - r).choose 2) *
          (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ c := fun r ↦ by
    rw [hpow_kc, mul_div_assoc, ← div_pow]
    congr 2
    rw [add_div]
    have h1 : q ^ (k - 1) / q ^ k = q⁻¹ := by
      have hqk : q ^ k = q ^ (k - 1) * q := by
        calc q ^ k = q ^ ((k - 1) + 1) := by congr 1; omega
          _ = q ^ (k - 1) * q := pow_succ _ _
      rw [hqk, div_mul_eq_div_div, div_self (pow_ne_zero _ hq0.ne'), one_div]
    have h2 : q ^ ((2 * (k : ℝ) - (r : ℝ)) / 2) / q ^ k = q ^ (-(r : ℝ) / 2) := by
      rw [← Real.rpow_natCast q k, ← Real.rpow_sub hq0]
      congr 1
      ring
    rw [h1, h2]
  calc ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin c) F ↦
          (Module.finrank F (schurSquare (systematicCode Rmat)) : ℝ) ≤
            ((k + 1).choose 2 : ℝ) - δ).card : ℝ) / q ^ (k * c)
      ≤ (((q ^ δ - 1)⁻¹ * _) / q ^ (k * c)) := hdiv
    _ = (q ^ δ - 1)⁻¹ * (_ / q ^ (k * c)) := mul_div_assoc _ _ _
    _ = _ := by
        congr 1
        rw [add_div, hr2]
        congr 1
        simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
        exact Finset.sum_congr rfl fun r _ ↦ hr_ge3 r

end MarkovBound

/-! ### Asymptotic convergence to full Schur-square dimension -/

section Asymptotics

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · refine ⟨(2 * m + 1) * m, ?_⟩
      rw [Nat.add_sub_cancel]; ring
  omega

private theorem choose_two_sub_choose_two_eq_two_mul_sub {k : ℕ} (hk : 2 ≤ k) :
    k.choose 2 - (k - 2).choose 2 = 2 * k - 3 := by
  have h1 := two_mul_choose_two k
  have h2 := two_mul_choose_two (k - 2)
  rcases eq_or_lt_of_le hk with rfl | hk3
  · decide
  · have h3 : 3 ≤ k := hk3
    have hsub : k - 2 - 1 = k - 3 := by omega
    rw [hsub] at h2
    have hmul : 2 * (k.choose 2 - (k - 2).choose 2) = 2 * (2 * k - 3) := by
      zify [(by omega : 1 ≤ k), hk, h3, (by omega : 3 ≤ 2 * k),
        Nat.choose_le_choose 2 (Nat.sub_le k 2)] at h1 h2 ⊢
      linarith [show (k : ℤ) * ((k : ℤ) - 1) - ((k : ℤ) - 2) * ((k : ℤ) - 3) =
        2 * (2 * (k : ℤ) - 3) from by ring]
    omega

private theorem choose_two_sub_choose_two_eq_three_mul_sub {k : ℕ} (hk : 3 ≤ k) :
    k.choose 2 - (k - 3).choose 2 = 3 * k - 6 := by
  have h1 := two_mul_choose_two k
  have h2 := two_mul_choose_two (k - 3)
  rcases eq_or_lt_of_le hk with rfl | hk4
  · decide
  · have h4 : 4 ≤ k := hk4
    have hsub : k - 3 - 1 = k - 4 := by omega
    rw [hsub] at h2
    have hmul : 2 * (k.choose 2 - (k - 3).choose 2) = 2 * (3 * k - 6) := by
      zify [(by omega : 1 ≤ k), hk, h4, (by omega : 6 ≤ 3 * k),
        Nat.choose_le_choose 2 (Nat.sub_le k 3)] at h1 h2 ⊢
      linarith [show (k : ℤ) * ((k : ℤ) - 1) - ((k : ℤ) - 3) * ((k : ℤ) - 4) =
        2 * (3 * (k : ℤ) - 6) from by ring]
    omega

private theorem four_mul_choose_diff_le_choose_two {k r : ℕ} (hk : 9 ≤ k) (hr : r ≤ k / 9) :
    4 * (k.choose 2 - (k - r).choose 2) ≤ k.choose 2 := by
  have hrk : r ≤ k := by omega
  have hle : (k - r).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
  have h1 := two_mul_choose_two k
  have h2 := two_mul_choose_two (k - r)
  have h3 : 9 * r ≤ k := by omega
  have hmul : 8 * (k.choose 2 - (k - r).choose 2) ≤ 2 * k.choose 2 := by
    zify [hk, hrk, hle, (by omega : 1 ≤ k), (by omega : 1 ≤ k - r)] at h1 h2 ⊢
    nlinarith
  omega

private theorem four_mul_sub_ten_le_choose_diff {k r : ℕ} (hr4 : 4 ≤ r) (hrk : r ≤ k) :
    4 * k - 10 ≤ k.choose 2 - (k - r).choose 2 := by
  have hmono : (k - r).choose 2 ≤ (k - 4).choose 2 := Nat.choose_le_choose 2 (by omega)
  have h4 : k.choose 2 - (k - 4).choose 2 = 4 * k - 10 := by
    rcases (by omega : k = 4 ∨ 5 ≤ k) with rfl | hk5
    · decide
    · have h1 := two_mul_choose_two k
      have h2 := two_mul_choose_two (k - 4)
      have hsub : k - 4 - 1 = k - 5 := by omega
      rw [hsub] at h2
      have hmul : 2 * (k.choose 2 - (k - 4).choose 2) = 2 * (4 * k - 10) := by
        zify [(by omega : 1 ≤ k), (by omega : 4 ≤ k), hk5, (by omega : 10 ≤ 4 * k),
          Nat.choose_le_choose 2 (Nat.sub_le k 4)] at h1 h2 ⊢
        linarith [show (k : ℤ) * ((k : ℤ) - 1) - ((k : ℤ) - 4) * ((k : ℤ) - 5) =
          2 * (4 * (k : ℤ) - 10) from by ring]
      omega
  omega

private theorem two_mul_sub_one_div_sq_le {q : ℝ} (hq : 2 ≤ q) :
    (2 * q - 1) / q ^ 2 ≤ 3 / 4 := by
  have hq0 : 0 < q := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hq0) (by norm_num)]
  nlinarith

private theorem inv_add_rpow_le_three_fourths {q : ℝ} (hq : 2 ≤ q) {r : ℕ} (hr : 4 ≤ r) :
    q⁻¹ + q ^ (-(r : ℝ) / 2) ≤ 3 / 4 := by
  have hq0 : 0 < q := by linarith
  have h1 : q⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have h2 : q ^ (-(r : ℝ) / 2) ≤ 1 / 4 := by
    have hr2 : -(r : ℝ) / 2 ≤ -2 := by
      have : (4 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    calc q ^ (-(r : ℝ) / 2) ≤ q ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hr2
      _ = (q ^ 2)⁻¹ := by rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hq0.le,
          Real.rpow_natCast]
      _ ≤ (2 ^ 2)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
      _ = 1 / 4 := by norm_num
  linarith

private theorem inv_add_rpow_le_one {q : ℝ} (hq : 2 ≤ q) {r : ℕ} (hr : 3 ≤ r) :
    q⁻¹ + q ^ (-(r : ℝ) / 2) ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have h1 : q⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have h2 : q ^ (-(r : ℝ) / 2) ≤ 1 / 2 := by
    have hr3 : -(r : ℝ) / 2 ≤ -(3 / 2 : ℝ) := by
      have : (3 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hpow : q ^ (-(r : ℝ) / 2) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hr3).trans
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by norm_num))
    have h23 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      have hsq : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(3 / 2 : ℝ))]
    linarith
  linarith

private theorem stratum_two_bound {q : ℝ} (hq : 2 ≤ q) {k c : ℕ} (hk : 2 ≤ k)
    (hc : k.choose 2 ≤ c) :
    (k.choose 2 : ℝ) * q ^ (k.choose 2 - (k - 2).choose 2) * ((2 * q - 1) / q ^ 2) ^ c ≤
      (k.choose 2 : ℝ) * (2 : ℝ) ^ (2 * k - 3) * (3 / 4 : ℝ) ^ (k.choose 2 - (2 * k - 3)) := by
  have hq0 : 0 < q := by linarith
  have h2q : 0 ≤ 2 * q - 1 := by linarith
  have hratio_nonneg : 0 ≤ (2 * q - 1) / q ^ 2 := by positivity
  have hratio_le34 : (2 * q - 1) / q ^ 2 ≤ 3 / 4 := two_mul_sub_one_div_sq_le hq
  have hratio_le1 : (2 * q - 1) / q ^ 2 ≤ 1 := hratio_le34.trans (by norm_num)
  have hm := choose_two_sub_choose_two_eq_two_mul_sub hk
  have hm_le : 2 * k - 3 ≤ k.choose 2 := by
    have : k.choose 2 - (k - 2).choose 2 ≤ k.choose 2 := Nat.sub_le _ _
    omega
  have hpow_c : ((2 * q - 1) / q ^ 2) ^ c ≤ ((2 * q - 1) / q ^ 2) ^ (k.choose 2) :=
    pow_le_pow_of_le_one hratio_nonneg hratio_le1 hc
  have hsplit : ((2 * q - 1) / q ^ 2) ^ (k.choose 2) =
      ((2 * q - 1) / q ^ 2) ^ (2 * k - 3) *
        ((2 * q - 1) / q ^ 2) ^ (k.choose 2 - (2 * k - 3)) := by
    rw [← pow_add, Nat.add_sub_of_le hm_le]
  have hq_mul : q * ((2 * q - 1) / q ^ 2) ≤ 2 := by
    have : q * ((2 * q - 1) / q ^ 2) = 2 - q⁻¹ := by field_simp [hq0.ne']
    rw [this]
    linarith [inv_pos.mpr hq0]
  calc (k.choose 2 : ℝ) * q ^ (k.choose 2 - (k - 2).choose 2) * ((2 * q - 1) / q ^ 2) ^ c
      ≤ (k.choose 2 : ℝ) * q ^ (2 * k - 3) * ((2 * q - 1) / q ^ 2) ^ (k.choose 2) := by
          rw [hm]; gcongr
    _ = (k.choose 2 : ℝ) * (q * ((2 * q - 1) / q ^ 2)) ^ (2 * k - 3) *
          ((2 * q - 1) / q ^ 2) ^ (k.choose 2 - (2 * k - 3)) := by
          rw [hsplit, mul_pow]; ring
    _ ≤ (k.choose 2 : ℝ) * (2 : ℝ) ^ (2 * k - 3) * (3 / 4 : ℝ) ^ (k.choose 2 - (2 * k - 3)) := by
          have hmul_nn : 0 ≤ q * ((2 * q - 1) / q ^ 2) := mul_nonneg hq0.le hratio_nonneg
          gcongr

private theorem stratum_split_identity {q : ℝ} (hq : 0 < q) {k r : ℕ} :
    q ^ (k.choose 2 - (k - r).choose 2) * (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ (k.choose 2) =
      (1 + q ^ (1 - (r : ℝ) / 2)) ^ (k.choose 2 - (k - r).choose 2) *
        (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ ((k - r).choose 2) := by
  have hle : (k - r).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le k r)
  have hsum : (k.choose 2 - (k - r).choose 2) + (k - r).choose 2 = k.choose 2 :=
    Nat.sub_add_cancel hle
  have hqmul : q * (q⁻¹ + q ^ (-(r : ℝ) / 2)) = 1 + q ^ (1 - (r : ℝ) / 2) := by
    rw [mul_add, mul_inv_cancel₀ hq.ne']
    congr 1
    calc q * q ^ (-(r : ℝ) / 2) = q ^ (1 : ℝ) * q ^ (-(r : ℝ) / 2) := by rw [Real.rpow_one]
      _ = q ^ (1 + -(r : ℝ) / 2) := (Real.rpow_add hq _ _).symm
      _ = q ^ (1 - (r : ℝ) / 2) := by ring_nf
  calc q ^ (k.choose 2 - (k - r).choose 2) * (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ (k.choose 2)
      = q ^ (k.choose 2 - (k - r).choose 2) *
          ((q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ (k.choose 2 - (k - r).choose 2) *
            (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ ((k - r).choose 2)) := by
          nth_rw 2 [← hsum]; rw [pow_add]
    _ = (q * (q⁻¹ + q ^ (-(r : ℝ) / 2))) ^ (k.choose 2 - (k - r).choose 2) *
          (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ ((k - r).choose 2) := by
          rw [mul_pow]; ring
    _ = (1 + q ^ (1 - (r : ℝ) / 2)) ^ (k.choose 2 - (k - r).choose 2) *
          (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ ((k - r).choose 2) := by rw [hqmul]

private theorem stratum_three_bound {q : ℝ} (hq : 3 ≤ q) {k c : ℕ} (hk : 3 ≤ k)
    (hc : k.choose 2 ≤ c) :
    (k.choose 3 : ℝ) * q ^ (k.choose 2 - (k - 3).choose 2) * (q⁻¹ + q ^ (-(3 : ℝ) / 2)) ^ c ≤
      (k.choose 3 : ℝ) * (1 + (3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 * k - 6) *
        (1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (k.choose 2 - (3 * k - 6)) := by
  have hq0 : 0 < q := by linarith
  have hbase_nonneg : 0 ≤ q⁻¹ + q ^ (-(3 : ℝ) / 2) := by positivity
  have hbase_le1 : q⁻¹ + q ^ (-(3 : ℝ) / 2) ≤ 1 := by
    simpa using inv_add_rpow_le_one (q := q) (r := 3) (by linarith) (le_refl 3)
  have hm := choose_two_sub_choose_two_eq_three_mul_sub hk
  have hle_c2 : (k - 3).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le k 3)
  have hsub_eq : (k - 3).choose 2 = k.choose 2 - (3 * k - 6) := by
    rw [← hm, Nat.sub_sub_self hle_c2]
  have h1 : 1 + q ^ (1 - (3 : ℝ) / 2) ≤ 1 + (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (1 : ℝ) - (3 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num]
    linarith [Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ)) (by norm_num) hq (by norm_num)]
  have h2 : q⁻¹ + q ^ (-(3 : ℝ) / 2) ≤ 1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hinv : q⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
    have hrp : q ^ (-(3 : ℝ) / 2) ≤ (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by norm_num)
    linarith
  have hsplit := stratum_split_identity hq0 (k := k) (r := 3)
  push_cast at hsplit
  calc (k.choose 3 : ℝ) * q ^ (k.choose 2 - (k - 3).choose 2) * (q⁻¹ + q ^ (-(3 : ℝ) / 2)) ^ c
      ≤ (k.choose 3 : ℝ) * (q ^ (k.choose 2 - (k - 3).choose 2) *
          (q⁻¹ + q ^ (-(3 : ℝ) / 2)) ^ (k.choose 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hbase_nonneg hbase_le1 hc) (by positivity)) (by positivity)
    _ = (k.choose 3 : ℝ) * (1 + q ^ (1 - (3 : ℝ) / 2)) ^ (3 * k - 6) *
          (q⁻¹ + q ^ (-(3 : ℝ) / 2)) ^ (k.choose 2 - (3 * k - 6)) := by
          rw [hsplit, hm, hsub_eq, mul_assoc]
    _ ≤ (k.choose 3 : ℝ) * (1 + (3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 * k - 6) *
          (1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (k.choose 2 - (3 * k - 6)) := by
          gcongr

private theorem stratum_mid_bound {q : ℝ} (hq : 2 ≤ q) {k c r : ℕ} (hk : 36 ≤ k)
    (hc : k.choose 2 ≤ c) (hr4 : 4 ≤ r) (hrk9 : r ≤ k / 9) :
    (k.choose r : ℝ) * q ^ (k.choose 2 - (k - r).choose 2) * (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ c ≤
      (k.choose r : ℝ) * (81 / 128 : ℝ) ^ (4 * k - 10) := by
  have hq0 : 0 < q := by linarith
  have hrk : r ≤ k := by omega
  have hbase_nonneg : 0 ≤ q⁻¹ + q ^ (-(r : ℝ) / 2) := by positivity
  have hbase_le34 : q⁻¹ + q ^ (-(r : ℝ) / 2) ≤ 3 / 4 := inv_add_rpow_le_three_fourths hq hr4
  have hbase_le1 : q⁻¹ + q ^ (-(r : ℝ) / 2) ≤ 1 := hbase_le34.trans (by norm_num)
  let m : ℕ := k.choose 2 - (k - r).choose 2
  have hm_4 : 4 * m ≤ k.choose 2 := four_mul_choose_diff_le_choose_two (by omega) hrk9
  have hm_low : 4 * k - 10 ≤ m := four_mul_sub_ten_le_choose_diff hr4 hrk
  have h3m : 3 * m ≤ (k - r).choose 2 := by
    have : (k - r).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le k r)
    omega
  have h1 : 1 + q ^ (1 - (r : ℝ) / 2) ≤ 3 / 2 := by
    have hexp : (1 : ℝ) - (r : ℝ) / 2 ≤ -1 := by
      have : (4 : ℝ) ≤ r := by exact_mod_cast hr4
      linarith
    have hrp : q ^ (1 - (r : ℝ) / 2) ≤ 1 / 2 := by
      calc q ^ (1 - (r : ℝ) / 2) ≤ q ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ = q⁻¹ := Real.rpow_neg_one q
        _ ≤ 1 / 2 := by
            rw [inv_eq_one_div]
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
    linarith
  have hpow34 : (3 / 4 : ℝ) ^ ((k - r).choose 2) ≤ (3 / 4 : ℝ) ^ (3 * m) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h3m
  have hpow81 : (81 / 128 : ℝ) ^ m ≤ (81 / 128 : ℝ) ^ (4 * k - 10) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_low
  calc (k.choose r : ℝ) * q ^ m * (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ c
      ≤ (k.choose r : ℝ) * (q ^ m * (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ (k.choose 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hbase_nonneg hbase_le1 hc) (by positivity)) (by positivity)
    _ = (k.choose r : ℝ) * ((1 + q ^ (1 - (r : ℝ) / 2)) ^ m *
          (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ ((k - r).choose 2)) := by
          rw [stratum_split_identity hq0]
    _ ≤ (k.choose r : ℝ) * ((3 / 2 : ℝ) ^ m * (3 / 4 : ℝ) ^ ((k - r).choose 2)) := by
          gcongr
    _ ≤ (k.choose r : ℝ) * ((3 / 2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (3 * m)) := by
          gcongr
    _ = (k.choose r : ℝ) * (81 / 128 : ℝ) ^ m := by
          congr 1; rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ (k.choose r : ℝ) * (81 / 128 : ℝ) ^ (4 * k - 10) := by
          gcongr

private theorem stratum_high_bound {q : ℝ} (hq : 2 ≤ q) {k c r : ℕ} (hk : 36 ≤ k)
    (hc : k.choose 2 ≤ c) (hr9 : k / 9 < r) :
    (k.choose r : ℝ) * q ^ (k.choose 2 - (k - r).choose 2) * (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ c ≤
      (k.choose r : ℝ) * Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by
  have hq0 : 0 < q := by linarith
  have hr4 : 4 ≤ r := by omega
  have hbase_nonneg : 0 ≤ q⁻¹ + q ^ (-(r : ℝ) / 2) := by positivity
  have hbase_le1 : q⁻¹ + q ^ (-(r : ℝ) / 2) ≤ 1 := inv_add_rpow_le_one hq (by omega)
  have hqinv_le1 : q⁻¹ ≤ 1 := by
    rw [inv_eq_one_div]; exact div_le_one_of_le₀ (by linarith) hq0.le
  have hkr : (k : ℝ) / 9 < (r : ℝ) := by
    have hnat : k < 9 * r := by omega
    have : (k : ℝ) < 9 * (r : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_le0 : 1 - (r : ℝ) / 2 ≤ 0 := by
    have : (4 : ℝ) ≤ r := by exact_mod_cast hr4
    linarith
  have hrp_le : q ^ (1 - (r : ℝ) / 2) ≤ (2 : ℝ) ^ (1 - (k : ℝ) / 18) := by
    calc q ^ (1 - (r : ℝ) / 2) ≤ (2 : ℝ) ^ (1 - (r : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hq hexp_le0
      _ ≤ (2 : ℝ) ^ (1 - (k : ℝ) / 18) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h1p_exp : 1 + q ^ (1 - (r : ℝ) / 2) ≤ Real.exp ((2 : ℝ) ^ (1 - (k : ℝ) / 18)) :=
    (add_le_add_right hrp_le 1).trans (by
      rw [add_comm]
      exact Real.add_one_le_exp _)
  have hsplit := stratum_split_identity hq0 (k := k) (r := r)
  have hpow_le : (1 + q ^ (1 - (r : ℝ) / 2)) ^ (k.choose 2 - (k - r).choose 2) *
        (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ ((k - r).choose 2) ≤
      (1 + q ^ (1 - (r : ℝ) / 2)) ^ (k.choose 2) := by
    have hle_c2 : (k - r).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le k r)
    have hsum : (k.choose 2 - (k - r).choose 2) + (k - r).choose 2 = k.choose 2 :=
      Nat.sub_add_cancel hle_c2
    have hterm : q⁻¹ + q ^ (-(r : ℝ) / 2) ≤ 1 + q ^ (1 - (r : ℝ) / 2) := by
      have hsub : q ^ (-(r : ℝ) / 2) ≤ q ^ (1 - (r : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith [hqinv_le1]
    calc (1 + q ^ (1 - (r : ℝ) / 2)) ^ (k.choose 2 - (k - r).choose 2) *
          (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ ((k - r).choose 2)
        ≤ (1 + q ^ (1 - (r : ℝ) / 2)) ^ (k.choose 2 - (k - r).choose 2) *
            (1 + q ^ (1 - (r : ℝ) / 2)) ^ ((k - r).choose 2) := by
            gcongr
      _ = (1 + q ^ (1 - (r : ℝ) / 2)) ^ (k.choose 2) := by
            rw [← pow_add, hsum]
  calc (k.choose r : ℝ) * q ^ (k.choose 2 - (k - r).choose 2) * (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ c
      ≤ (k.choose r : ℝ) * (q ^ (k.choose 2 - (k - r).choose 2) *
          (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ (k.choose 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hbase_nonneg hbase_le1 hc) (by positivity)) (by positivity)
    _ = (k.choose r : ℝ) * ((1 + q ^ (1 - (r : ℝ) / 2)) ^ (k.choose 2 - (k - r).choose 2) *
          (q⁻¹ + q ^ (-(r : ℝ) / 2)) ^ ((k - r).choose 2)) := by rw [hsplit]
    _ ≤ (k.choose r : ℝ) * (1 + q ^ (1 - (r : ℝ) / 2)) ^ (k.choose 2) := by
          gcongr
    _ ≤ (k.choose r : ℝ) * (Real.exp ((2 : ℝ) ^ (1 - (k : ℝ) / 18))) ^ (k.choose 2) := by
          gcongr
    _ = (k.choose r : ℝ) * Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by
          rw [← Real.exp_nat_mul]

private theorem tendsto_stratum_two :
    Filter.Tendsto
      (fun k : ℕ ↦
        (k.choose 2 : ℝ) * (2 : ℝ) ^ (2 * k - 3) * (3 / 4 : ℝ) ^ (k.choose 2 - (2 * k - 3)))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (243 / 256 : ℝ) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 16] with k hk
  have hc2 : 2 * k - 3 + 5 * k ≤ k.choose 2 := by
    have h1 := two_mul_choose_two k
    zify [show 1 ≤ k by omega, show 3 ≤ 2 * k by omega] at h1 ⊢
    nlinarith
  have hexp : 5 * k ≤ k.choose 2 - (2 * k - 3) := by omega
  have hc2_le : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 := two_mul_choose_two k
    have hle : k.choose 2 ≤ k ^ 2 := by
      zify [show 1 ≤ k by omega] at h1 ⊢; nlinarith
    exact_mod_cast hle
  have h2pow : (2 : ℝ) ^ (2 * k - 3) ≤ (4 : ℝ) ^ k := by
    calc (2 : ℝ) ^ (2 * k - 3) ≤ (2 : ℝ) ^ (2 * k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
  have h34pow : (3 / 4 : ℝ) ^ (k.choose 2 - (2 * k - 3)) ≤ (3 / 4 : ℝ) ^ (5 * k) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  calc (k.choose 2 : ℝ) * (2 : ℝ) ^ (2 * k - 3) * (3 / 4 : ℝ) ^ (k.choose 2 - (2 * k - 3))
      ≤ (k : ℝ) ^ 2 * (4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (5 * k) := by gcongr
    _ = (k : ℝ) ^ 2 * (243 / 256 : ℝ) ^ k := by
          rw [mul_assoc, pow_mul ((3 / 4 : ℝ)) 5 k, ← mul_pow]
          norm_num

private theorem tendsto_stratum_three :
    Filter.Tendsto
      (fun k : ℕ ↦
        (k.choose 3 : ℝ) * (1 + (3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 * k - 6) *
          (1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (k.choose 2 - (3 * k - 6)))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * ((64 / 75 : ℝ) ^ 3) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num) (by norm_num)
  have h3m12 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 5 := by
    have hsq : ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(1 / 2 : ℝ))]
  have h3m32 : (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 5 := by
    have hpow : (3 : ℝ) ^ (-(3 / 2 : ℝ)) = 3⁻¹ * (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (3 : ℝ) ^ (-(3 / 2 : ℝ)) = (3 : ℝ) ^ ((-1 : ℝ) + -(1 / 2 : ℝ)) := by
            congr 1; norm_num
        _ = (3 : ℝ) ^ (-1 : ℝ) * (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_add (by norm_num) _ _
        _ = 3⁻¹ * (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_neg_one]
    linarith
  have hbase1 : 1 + (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 8 / 5 := by linarith
  have hbase2 : 1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 8 / 15 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 13] with k hk
  have hc3 : (k.choose 3 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have hle : k.choose 3 ≤ k ^ 3 := by
      calc k.choose 3 ≤ Nat.descFactorial k 3 := by
            rw [Nat.choose_eq_descFactorial_div_factorial]
            exact Nat.div_le_self _ _
        _ ≤ k ^ 3 := Nat.descFactorial_le_pow k 3
    exact_mod_cast hle
  have hexp : 3 * k ≤ k.choose 2 - (3 * k - 6) := by
    have h1 := two_mul_choose_two k
    have hc2 : 3 * k - 6 + 3 * k ≤ k.choose 2 := by
      zify [show 1 ≤ k by omega, show 6 ≤ 3 * k by omega] at h1 ⊢; nlinarith
    omega
  have hpow1 : (1 + (3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 * k - 6) ≤ (8 / 5 : ℝ) ^ (3 * k) :=
    (pow_le_pow_left₀ (by positivity) hbase1 _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hpow2 : (1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (k.choose 2 - (3 * k - 6)) ≤
      (8 / 15 : ℝ) ^ (3 * k) :=
    (pow_le_pow_left₀ (by positivity) hbase2 _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp)
  calc (k.choose 3 : ℝ) * (1 + (3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 * k - 6) *
        (1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (k.choose 2 - (3 * k - 6))
      ≤ (k : ℝ) ^ 3 * (8 / 5 : ℝ) ^ (3 * k) * (8 / 15 : ℝ) ^ (3 * k) := by gcongr
    _ = (k : ℝ) ^ 3 * ((64 / 75 : ℝ) ^ 3) ^ k := by
          rw [mul_assoc, ← mul_pow, pow_mul]; norm_num

private theorem tendsto_stratum_mid :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * (81 / 128 : ℝ) ^ (4 * k - 10))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (128 / 81 : ℝ) ^ 10 * (2 * (81 / 128 : ℝ) ^ 4) ^ k)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
      2 * (81 / 128 : ℝ) ^ 4 < 1)).const_mul ((128 / 81 : ℝ) ^ 10)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  have h4k : 4 * k - 10 + 10 = 4 * k := by omega
  have heq : (81 / 128 : ℝ) ^ (4 * k - 10) = (128 / 81 : ℝ) ^ 10 * ((81 / 128 : ℝ) ^ 4) ^ k := by
    calc (81 / 128 : ℝ) ^ (4 * k - 10)
        = (81 / 128 : ℝ) ^ (4 * k - 10) *
            ((128 / 81 : ℝ) ^ 10 * (81 / 128 : ℝ) ^ 10) := by
            rw [← mul_pow, show (128 / 81 : ℝ) * (81 / 128) = 1 by norm_num, one_pow, mul_one]
      _ = (128 / 81 : ℝ) ^ 10 * ((81 / 128 : ℝ) ^ (4 * k - 10 + 10)) := by
            rw [pow_add]; ring
      _ = (128 / 81 : ℝ) ^ 10 * ((81 / 128 : ℝ) ^ 4) ^ k := by rw [h4k, pow_mul]
  rw [heq]
  have h2eq : (2 : ℝ) ^ k * ((128 / 81 : ℝ) ^ 10 * ((81 / 128 : ℝ) ^ 4) ^ k) =
      (128 / 81 : ℝ) ^ 10 * (2 * (81 / 128 : ℝ) ^ 4) ^ k := by
    rw [mul_pow]; ring
  exact h2eq.le

private theorem tendsto_stratum_high :
    Filter.Tendsto
      (fun k : ℕ ↦ 2 * (2 : ℝ) ^ (-(k : ℝ)) * Real.exp ((k.choose 2 : ℝ) *
        (2 : ℝ) ^ (1 - (k : ℝ) / 18)))
      Filter.atTop (nhds 0) := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 18 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpoly : Filter.Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) ^ 2 * r ^ k)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1).const_mul 2
  have hexp_arg : Filter.Tendsto (fun k : ℕ ↦ (k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpoly
      (Filter.Eventually.of_forall fun _ ↦ by positivity) (Filter.Eventually.of_forall fun k ↦ ?_)
    have hc2_le : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 := two_mul_choose_two k
      have hle : k.choose 2 ≤ k ^ 2 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        · zify [hk0] at h1 ⊢; nlinarith
      exact_mod_cast hle
    have hpow : (2 : ℝ) ^ (1 - (k : ℝ) / 18) = 2 * r ^ k := by
      calc (2 : ℝ) ^ (1 - (k : ℝ) / 18) = (2 : ℝ) ^ (1 + (k : ℝ) * -(1 / 18 : ℝ)) := by
            congr 1; ring
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * -(1 / 18 : ℝ)) :=
            Real.rpow_add (by norm_num) _ _
        _ = 2 * ((2 : ℝ) ^ (-(1 / 18 : ℝ))) ^ (k : ℝ) := by
            rw [Real.rpow_one, mul_comm (k : ℝ), Real.rpow_mul (by norm_num)]
        _ = 2 * r ^ k := by rw [Real.rpow_natCast]
    rw [hpow]
    calc (k.choose 2 : ℝ) * (2 * r ^ k) ≤ (k : ℝ) ^ 2 * (2 * r ^ k) := by gcongr
      _ = 2 * ((k : ℝ) ^ 2 * r ^ k) := by ring
  have hexp : Filter.Tendsto (fun k : ℕ ↦ Real.exp ((k.choose 2 : ℝ) *
        (2 : ℝ) ^ (1 - (k : ℝ) / 18))) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hexp_arg
  have hhalf : Filter.Tendsto (fun k : ℕ ↦ 2 * (2 : ℝ) ^ (-(k : ℝ))) Filter.atTop (nhds 0) := by
    have hgeom : Filter.Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
        (1 / 2 : ℝ) < 1)).const_mul 2
    refine hgeom.congr fun k ↦ ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  simpa using hhalf.mul hexp

/-- **Asymptotic full Schur-square dimension for random systematic codes**: over any finite field
`F`, for every `α > 0`, `ε < 1` (in particular `0 < ε < 1`), and length schedule `n : ℕ → ℕ`
eventually satisfying `(k + 1).choose 2 ≤ n k`, a uniformly random systematic parity block
`Rmat : Matrix (Fin k) (Fin (n k - k)) F` achieves Schur-square dimension exceeding
`(k + 1).choose 2 * (1 - α * k ^ (-ε))` with probability tending to `1` as `k → ∞`. -/
theorem tendsto_prob_finrank_schurSquare_systematicCode {F : Type*} [Field F] [Fintype F]
    (n : ℕ → ℕ) {α ε : ℝ} (hα : 0 < α) (hε1 : ε < 1)
    (hn : ∀ᶠ k in Filter.atTop, (k + 1).choose 2 ≤ n k) :
    Filter.Tendsto
      (fun k : ℕ ↦
        ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin (n k - k)) F ↦
          (Module.finrank F (schurSquare (systematicCode Rmat)) : ℝ) ≤
            ((k + 1).choose 2 : ℝ) * (1 - α * (k : ℝ) ^ (-ε))).card : ℝ) /
        (Fintype.card F : ℝ) ^ (k * (n k - k)))
      Filter.atTop (nhds 0) := by
  let q : ℕ := Fintype.card F
  have hq2_nat : 2 ≤ q := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq2_nat
  have hq0 : (0 : ℝ) < q := by linarith
  let δ : ℕ → ℝ := fun k ↦ ((k + 1).choose 2 : ℝ) * α * (k : ℝ) ^ (-ε)
  have hδ_grow : Filter.Tendsto (fun k : ℕ ↦ (α / 2) * (k : ℝ) ^ (1 - ε))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hε1)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (half_pos hα)
  have hδ_ev : ∀ᶠ k : ℕ in Filter.atTop, 2 * (k : ℝ) ≤ δ k := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      hδ_grow.eventually_ge_atTop 2] with k hk1 hk_grow
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hc_ge : (k : ℝ) ^ 2 / 2 ≤ ((k + 1).choose 2 : ℝ) := by
      have h1 := two_mul_choose_two (k + 1)
      rw [Nat.add_sub_cancel] at h1
      have hle : k ^ 2 ≤ 2 * (k + 1).choose 2 := by nlinarith
      have hleR : (k : ℝ) ^ 2 ≤ 2 * ((k + 1).choose 2 : ℝ) := by exact_mod_cast hle
      linarith
    have hrpow : (k : ℝ) ^ 2 * (k : ℝ) ^ (-ε) = (k : ℝ) * (k : ℝ) ^ (1 - ε) := by
      calc (k : ℝ) ^ 2 * (k : ℝ) ^ (-ε) = (k : ℝ) ^ ((2 : ℕ) : ℝ) * (k : ℝ) ^ (-ε) := by
            rw [Real.rpow_natCast]
        _ = (k : ℝ) ^ (2 + -ε) := by
            rw [← Real.rpow_add hk_pos]; norm_num
        _ = (k : ℝ) ^ (1 + (1 - ε)) := by ring_nf
        _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 - ε) := Real.rpow_add hk_pos _ _
        _ = (k : ℝ) * (k : ℝ) ^ (1 - ε) := by rw [Real.rpow_one]
    calc 2 * (k : ℝ) ≤ (k : ℝ) * ((α / 2) * (k : ℝ) ^ (1 - ε)) := by
          nlinarith [hk_pos]
      _ = (α / 2) * ((k : ℝ) ^ 2 * (k : ℝ) ^ (-ε)) := by rw [hrpow]; ring
      _ = ((k : ℝ) ^ 2 / 2) * α * (k : ℝ) ^ (-ε) := by ring
      _ ≤ ((k + 1).choose 2 : ℝ) * α * (k : ℝ) ^ (-ε) := by
          gcongr
  let U : ℕ → ℝ := fun k ↦
    (k.choose 2 : ℝ) * (2 : ℝ) ^ (2 * k - 3) * (3 / 4 : ℝ) ^ (k.choose 2 - (2 * k - 3)) +
    (k.choose 3 : ℝ) * (1 + (3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 * k - 6) *
      (1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (k.choose 2 - (3 * k - 6)) +
    (2 : ℝ) ^ k * (81 / 128 : ℝ) ^ (4 * k - 10) +
    2 * (2 : ℝ) ^ (-(k : ℝ)) * Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18))
  have hU_lim : Filter.Tendsto U Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) + 0 + 0 + 0 = 0 := by ring
    rw [← h0]
    exact ((tendsto_stratum_two.add tendsto_stratum_three).add tendsto_stratum_mid).add
      tendsto_stratum_high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 36, hn, hδ_ev] with k hk36 hnk hδk
  have hc_ge : k.choose 2 ≤ n k - k := by
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
    omega
  have hδ1 : 1 ≤ δ k := by
    have : (36 : ℝ) ≤ k := by exact_mod_cast hk36
    linarith
  have hqδ_inv_le1 : ((q : ℝ) ^ (δ k) - 1)⁻¹ ≤ 1 := by
    have h2pow : (2 : ℝ) ≤ (q : ℝ) ^ (δ k) := by
      calc (2 : ℝ) ≤ (q : ℝ) := hq2
        _ = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q : ℝ) ^ (δ k) := Real.rpow_le_rpow_of_exponent_le (by linarith) hδ1
    exact inv_le_one_of_one_le₀ (by linarith)
  have hqδ_inv_le2 : ((q : ℝ) ^ (δ k) - 1)⁻¹ ≤ 2 * (2 : ℝ) ^ (-δ k) := by
    have h2ge2 : (2 : ℝ) ≤ (q : ℝ) ^ (δ k) := by
      calc (2 : ℝ) ≤ (q : ℝ) := hq2
        _ = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q : ℝ) ^ (δ k) := Real.rpow_le_rpow_of_exponent_le (by linarith) hδ1
    have hhalf : (q : ℝ) ^ (δ k) / 2 ≤ (q : ℝ) ^ (δ k) - 1 := by linarith
    have hinv : ((q : ℝ) ^ (δ k) - 1)⁻¹ ≤ ((q : ℝ) ^ (δ k) / 2)⁻¹ :=
      inv_anti₀ (by linarith) hhalf
    have hpow2 : (2 : ℝ) ^ (δ k) ≤ (q : ℝ) ^ (δ k) :=
      Real.rpow_le_rpow (by norm_num) hq2 (by linarith)
    calc ((q : ℝ) ^ (δ k) - 1)⁻¹ ≤ 2 * ((q : ℝ) ^ (δ k))⁻¹ := by
          simpa [div_eq_mul_inv, mul_comm] using hinv
      _ ≤ 2 * ((2 : ℝ) ^ (δ k))⁻¹ := by
          gcongr
      _ = 2 * (2 : ℝ) ^ (-δ k) := by rw [Real.rpow_neg (by norm_num)]
  have hprob := prob_finrank_schurSquare_systematicCode_le_bound (F := F) (c := n k - k)
    (by omega : 1 ≤ k) hδ1
  have hfilt_eq : ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin (n k - k)) F ↦
        (Module.finrank F (schurSquare (systematicCode Rmat)) : ℝ) ≤
          ((k + 1).choose 2 : ℝ) * (1 - α * (k : ℝ) ^ (-ε))).card : ℝ) =
      ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin (n k - k)) F ↦
        (Module.finrank F (schurSquare (systematicCode Rmat)) : ℝ) ≤
          ((k + 1).choose 2 : ℝ) - δ k).card : ℝ) := by
    congr 2; ext Rmat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, δ]
    constructor <;> intro h <;> linarith
  rw [hfilt_eq]
  refine hprob.trans ?_
  let r2T : ℝ := (k.choose 2 : ℝ) * (q : ℝ) ^ (k.choose 2 - (k - 2).choose 2) *
    ((2 * (q : ℝ) - 1) / (q : ℝ) ^ 2) ^ (n k - k)
  let termR : ℕ → ℝ := fun r ↦
    (k.choose r : ℝ) * (q : ℝ) ^ (k.choose 2 - (k - r).choose 2) *
      ((q : ℝ)⁻¹ + (q : ℝ) ^ (-(r : ℝ) / 2)) ^ (n k - k)
  let Ige3 := if ringChar F = 2 then Finset.Icc 4 k else Finset.Icc 3 k
  have hr2_nn : 0 ≤ r2T := by
    have h2q : 0 ≤ 2 * (q : ℝ) - 1 := by linarith
    dsimp [r2T]; positivity
  have htermR_nn : ∀ r : ℕ, 0 ≤ termR r := fun r ↦ by dsimp [termR]; positivity
  have hr2_le : r2T ≤ (k.choose 2 : ℝ) * (2 : ℝ) ^ (2 * k - 3) *
      (3 / 4 : ℝ) ^ (k.choose 2 - (2 * k - 3)) :=
    stratum_two_bound hq2 (by omega) hc_ge
  have hIge3_split : (∑ r ∈ Ige3, termR r) ≤
      (if ringChar F = 2 then 0 else termR 3) +
        (∑ r ∈ Finset.Icc 4 (k / 9), termR r) +
        (∑ r ∈ Finset.Icc (k / 9 + 1) k, termR r) := by
    have hk9_ge4 : 4 ≤ k / 9 := by omega
    have hsplit4k : Finset.Icc 4 k = Finset.Icc 4 (k / 9) ∪ Finset.Icc (k / 9 + 1) k := by
      ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 4 (k / 9)) (Finset.Icc (k / 9 + 1) k) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_Icc] at hr1 hr2; omega
    have hsum4k : ∑ r ∈ Finset.Icc 4 k, termR r =
        (∑ r ∈ Finset.Icc 4 (k / 9), termR r) + (∑ r ∈ Finset.Icc (k / 9 + 1) k, termR r) := by
      rw [hsplit4k, Finset.sum_union hdisj]
    dsimp [Ige3]
    by_cases hch : ringChar F = 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hch h,
        ite_eq_left_iff.mpr fun h ↦ absurd hch h, hsum4k, zero_add]
    · have hsplit3k : Finset.Icc 3 k = insert 3 (Finset.Icc 4 k) := by
        ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h3notin : 3 ∉ Finset.Icc 4 k := by simp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hch,
        ite_eq_right_iff.mpr fun h ↦ absurd h hch, hsplit3k,
        Finset.sum_insert h3notin, hsum4k, add_assoc]
  have hr3_le : (if ringChar F = 2 then 0 else termR 3) ≤
      (k.choose 3 : ℝ) * (1 + (3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 * k - 6) *
        (1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (k.choose 2 - (3 * k - 6)) := by
    by_cases hch : ringChar F = 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hch h]; positivity
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hch]
      have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast card_ge_three_of_ringChar_ne_two hch
      exact stratum_three_bound hq3 (by omega) hc_ge
  have hmid_le : (∑ r ∈ Finset.Icc 4 (k / 9), termR r) ≤
      (2 : ℝ) ^ k * (81 / 128 : ℝ) ^ (4 * k - 10) := by
    have hsum_ch : (∑ r ∈ Finset.Icc 4 (k / 9), (k.choose r : ℝ)) ≤
        ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hr; omega))
        (fun _ _ _ ↦ Nat.cast_nonneg _)
    calc ∑ r ∈ Finset.Icc 4 (k / 9), termR r
        ≤ ∑ r ∈ Finset.Icc 4 (k / 9), (k.choose r : ℝ) * (81 / 128 : ℝ) ^ (4 * k - 10) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          simp only [Finset.mem_Icc] at hr
          exact stratum_mid_bound hq2 hk36 hc_ge hr.1 hr.2
      _ = (∑ r ∈ Finset.Icc 4 (k / 9), (k.choose r : ℝ)) * (81 / 128 : ℝ) ^ (4 * k - 10) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) * (81 / 128 : ℝ) ^ (4 * k - 10) := by
          exact mul_le_mul_of_nonneg_right hsum_ch (by positivity)
      _ = (2 : ℝ) ^ k * (81 / 128 : ℝ) ^ (4 * k - 10) := by
          have hchoose : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) = (2 : ℝ) ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [hchoose]
  have hhigh_le : (∑ r ∈ Finset.Icc (k / 9 + 1) k, termR r) ≤
      (2 : ℝ) ^ k * Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by
    have hsum_ch : (∑ r ∈ Finset.Icc (k / 9 + 1) k, (k.choose r : ℝ)) ≤
        ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hr; omega))
        (fun _ _ _ ↦ Nat.cast_nonneg _)
    calc ∑ r ∈ Finset.Icc (k / 9 + 1) k, termR r
        ≤ ∑ r ∈ Finset.Icc (k / 9 + 1) k,
            (k.choose r : ℝ) * Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          simp only [Finset.mem_Icc] at hr
          exact stratum_high_bound hq2 hk36 hc_ge (by omega)
      _ = (∑ r ∈ Finset.Icc (k / 9 + 1) k, (k.choose r : ℝ)) *
            Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) *
            Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by
          exact mul_le_mul_of_nonneg_right hsum_ch (Real.exp_nonneg _)
      _ = (2 : ℝ) ^ k * Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by
          have hchoose : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) = (2 : ℝ) ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [hchoose]
  have hpre : ((q : ℝ) ^ (δ k) - 1)⁻¹ * (r2T + ∑ r ∈ Ige3, termR r) ≤
      ((q : ℝ) ^ (δ k) - 1)⁻¹ *
        (r2T + (if ringChar F = 2 then 0 else termR 3) +
          ∑ r ∈ Finset.Icc 4 (k / 9), termR r) +
      ((q : ℝ) ^ (δ k) - 1)⁻¹ * ∑ r ∈ Finset.Icc (k / 9 + 1) k, termR r := by
    have hinv_nn : 0 ≤ ((q : ℝ) ^ (δ k) - 1)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_rpow (by linarith) (by linarith)))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hIge3_split]) hinv_nn
  have hhead : ((q : ℝ) ^ (δ k) - 1)⁻¹ *
        (r2T + (if ringChar F = 2 then 0 else termR 3) +
          ∑ r ∈ Finset.Icc 4 (k / 9), termR r) ≤
      (k.choose 2 : ℝ) * (2 : ℝ) ^ (2 * k - 3) * (3 / 4 : ℝ) ^ (k.choose 2 - (2 * k - 3)) +
      (k.choose 3 : ℝ) * (1 + (3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 * k - 6) *
        (1 / 3 + (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (k.choose 2 - (3 * k - 6)) +
      (2 : ℝ) ^ k * (81 / 128 : ℝ) ^ (4 * k - 10) := by
    have hsum_nn : 0 ≤ r2T + (if ringChar F = 2 then 0 else termR 3) +
        ∑ r ∈ Finset.Icc 4 (k / 9), termR r := by
      refine add_nonneg (add_nonneg hr2_nn ?_)
        (Finset.sum_nonneg fun r _ ↦ htermR_nn r)
      split_ifs
      · exact le_refl 0
      · exact htermR_nn 3
    calc ((q : ℝ) ^ (δ k) - 1)⁻¹ *
          (r2T + (if ringChar F = 2 then 0 else termR 3) +
            ∑ r ∈ Finset.Icc 4 (k / 9), termR r)
        ≤ 1 * (r2T + (if ringChar F = 2 then 0 else termR 3) +
            ∑ r ∈ Finset.Icc 4 (k / 9), termR r) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact add_le_add (add_le_add hr2_le hr3_le) hmid_le
  have htail : ((q : ℝ) ^ (δ k) - 1)⁻¹ * ∑ r ∈ Finset.Icc (k / 9 + 1) k, termR r ≤
      2 * (2 : ℝ) ^ (-(k : ℝ)) *
        Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by
    have hinv_nn : 0 ≤ ((q : ℝ) ^ (δ k) - 1)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_rpow (by linarith) (by linarith)))
    have h2mul : (2 : ℝ) ^ (-δ k) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [← Real.rpow_natCast 2 k, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ((q : ℝ) ^ (δ k) - 1)⁻¹ * ∑ r ∈ Finset.Icc (k / 9 + 1) k, termR r
        ≤ (2 * (2 : ℝ) ^ (-δ k)) *
            ((2 : ℝ) ^ k * Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18))) :=
          mul_le_mul hqδ_inv_le2 hhigh_le
            (Finset.sum_nonneg fun r _ ↦ htermR_nn r) (by positivity)
      _ = 2 * ((2 : ℝ) ^ (-δ k) * (2 : ℝ) ^ k) *
            Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by ring
      _ ≤ 2 * (2 : ℝ) ^ (-(k : ℝ)) *
            Real.exp ((k.choose 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) / 18)) := by gcongr
  exact hpre.trans (add_le_add hhead htail)

end Asymptotics

/-! ### Concrete witnesses over `ZMod 2` and `ZMod 3` and length sharpness -/

section Witnesses

private theorem finrank_schurSquare_offDiag_three {F : Type*} [Field F] :
    Module.finrank F (schurSquare (systematicCode
      (Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : F) else 1))) = 6 := by
  let Rmat : Matrix (Fin 3) (Fin 3) F :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : F) else 1
  have hker : LinearMap.ker (quadraticEvalMap Rmat) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    rw [mem_ker_quadraticEvalMap_iff] at ha
    ext ⟨⟨i, j⟩, hij⟩
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    simp only [pairQuadForm_def, Rmat, Matrix.of_apply] at h0 h1 h2
    have hsum : ∀ col : Fin 3, (∑ p : StrictPair 3, a p * (if p.1.1 = col then (0 : F) else 1) *
        (if p.1.2 = col then (0 : F) else 1)) =
        a ⟨(0, 1), by decide⟩ * (if (0 : Fin 3) = col then 0 else 1) *
            (if (1 : Fin 3) = col then 0 else 1) +
          a ⟨(0, 2), by decide⟩ * (if (0 : Fin 3) = col then 0 else 1) *
            (if (2 : Fin 3) = col then 0 else 1) +
          a ⟨(1, 2), by decide⟩ * (if (1 : Fin 3) = col then 0 else 1) *
            (if (2 : Fin 3) = col then 0 else 1) := fun col ↦ by
      have huniv : (Finset.univ : Finset (StrictPair 3)) =
          {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      ring
    rw [hsum 0] at h0; rw [hsum 1] at h1; rw [hsum 2] at h2
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h0
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h1
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero] at h2
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp_all
  change Module.finrank F (schurSquare (systematicCode Rmat)) = 6
  rw [finrank_schurSquare_systematicCode_eq, hker, finrank_bot, Nat.sub_zero]
  decide

/-- Concrete witness over `ZMod 2` (`k = 2`, total length `n = 4`): the `[4, 2]_2` systematic
code with all-ones `2 × 2` parity block attains maximal Schur-square dimension
`3 = (2 + 1).choose 2`. -/
theorem finrank_schurSquare_systematicCode_eq_three_zmod_two :
    Module.finrank (ZMod 2) (schurSquare (systematicCode
      (Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ZMod 2)))) = (2 + 1).choose 2 := by
  let Rmat : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have hker : LinearMap.ker (quadraticEvalMap Rmat) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    rw [mem_ker_quadraticEvalMap_iff] at ha
    ext ⟨⟨i, j⟩, hij⟩
    have h0 := ha 0
    simp only [pairQuadForm_def, Rmat, Matrix.of_apply, mul_one] at h0
    have huniv : (Finset.univ : Finset (StrictPair 2)) = {⟨(0, 1), by decide⟩} := by decide
    rw [huniv, Finset.sum_singleton] at h0
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)); simp_all
  change Module.finrank (ZMod 2) (schurSquare (systematicCode Rmat)) = (2 + 1).choose 2
  rw [finrank_schurSquare_systematicCode_eq, hker, finrank_bot, Nat.sub_zero]

/-- Concrete witness over `ZMod 2` (`k = 3`, total length `n = 6`): the `[6, 3]_2` systematic
code with off-diagonal-ones `3 × 3` parity block attains maximal Schur-square dimension
`6 = (3 + 1).choose 2`. -/
theorem finrank_schurSquare_systematicCode_eq_six_zmod_two :
    Module.finrank (ZMod 2) (schurSquare (systematicCode
      (Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : ZMod 2) else 1))) = (3 + 1).choose 2 :=
  finrank_schurSquare_offDiag_three

/-- Concrete witness over `ZMod 3` (`k = 3`, total length `n = 6`): the `[6, 3]_3` systematic
code with off-diagonal-ones `3 × 3` parity block attains maximal Schur-square dimension
`6 = (3 + 1).choose 2`. -/
theorem finrank_schurSquare_systematicCode_eq_six_zmod_three :
    Module.finrank (ZMod 3) (schurSquare (systematicCode
      (Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : ZMod 3) else 1))) = (3 + 1).choose 2 :=
  finrank_schurSquare_offDiag_three

/-- **Length sharpness witness**: whenever the total block length `m + n` is strictly smaller than
`(m + 1).choose 2`, no systematic code with an `m × n` parity block can reach Schur-square
dimension `(m + 1).choose 2`. -/
theorem finrank_schurSquare_systematicCode_lt_of_lt {F : Type*} [Field F] {m n : ℕ}
    (Rmat : Matrix (Fin m) (Fin n) F) (hlt : m + n < (m + 1).choose 2) :
    Module.finrank F (schurSquare (systematicCode Rmat)) < (m + 1).choose 2 := by
  calc Module.finrank F (schurSquare (systematicCode Rmat))
      ≤ Module.finrank F (Fin m ⊕ Fin n → F) := Submodule.finrank_le _
    _ = m + n := by simp [Module.finrank_fintype_fun_eq_card]
    _ < (m + 1).choose 2 := hlt

end Witnesses

end CodingTheory
