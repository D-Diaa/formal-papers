/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ManinShokurovModularSymbols.AtkinLehnerSymbols
public import PaperLib.NumberTheory.ManinShokurovModularSymbols.LevelElevenCocycles
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets

/-!
# Level-11 Modular Symbol Witnesses, Integral Bases, and `T₂` Eigenvalues

This module establishes concrete level-`11` modular-symbol witnesses for `Γ₀(11)` in weight `2`:
1. Stability of `Γ₀(N)` under `J`-conjugation (`gamma0_conjJ_mem`), explicit Manin reductions
   `manin_eleven_x*` reducing all twelve coset Manin symbols to `{x₀, x₂, x₃}`, and
   `span_manin_eleven_eq_top` over every commutative ring `R`.
2. Rational dimension witnesses `dim_ℚ 𝕄₂(Γ₀(11); ℚ) = 3`, `dim_ℚ 𝕊₂(Γ₀(11); ℚ) = 2`, and
   `dim_ℚ 𝕊₂^±(Γ₀(11); ℚ) = 1`.
3. Integral `ℤ`-bases and rank witnesses `rank_ℤ 𝕄₂(Γ₀(11); ℤ) = 3` (with freeness) and
   `rank_ℤ 𝕊₂(Γ₀(11); ℤ) = 2`.
4. Explicit `T₂` eigenvalue computations: `T₂ = -2` on `𝕊₂(Γ₀(11); ℚ)` and its `±`-eigenspaces,
   explicit `±`-generators `x₂` and `x₂ - 2 • x₃` over `ℚ` and `ℤ[1/2]`, the integral
   non-cuspidal eigenclass `T₂(5 x₀ - x₂) = 3(5 x₀ - x₂)`, and `T₂ T₃ = T₆` on `𝕄₂(Γ₀(11); ℤ)`.

All proofs use standard Lean axioms.
-/

public section

open DoubleCoset HeckeRing.GL2 HeckeRing.GLn Matrix MulOpposite MvPolynomial OnePoint
open Representation TensorProduct Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups MonoidAlgebra Pointwise

namespace ModularForm.ModularSymbols

section ManinReductions

/-- `Γ₀(N)` is stable under conjugation by `J = diag(-1, 1)`. -/
theorem gamma0_conjJ_mem (N : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : γ.conjJ ∈ Gamma0 N := by
  rw [mem_Gamma0_iff_dvd] at hγ ⊢
  rw [coe_conjJ, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact dvd_neg.mpr hγ

private lemma maninSymbol_gamma0_eleven_rel_S {R : Type*} [CommRing R] (k : Fin 12) :
    maninSymbol (Gamma0 11) (cosetRep11 k * S) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 k) (oneFin12 R) := by
  rw [← LinearMap.neg_apply, ← maninSymbol_mul_S]

private lemma maninSymbol_gamma0_eleven_three_term {R : Type*} [CommRing R] (k : Fin 12) :
    maninSymbol (Gamma0 11) (cosetRep11 k) (oneFin12 R) +
      maninSymbol (Gamma0 11) (cosetRep11 k * (T * S)) (oneFin12 R) +
      maninSymbol (Gamma0 11) (cosetRep11 k * (T * S) ^ 2) (oneFin12 R) = 0 := by
  have h := LinearMap.congr_fun
    (maninSymbol_add_mul_T_mul_S_add_mul_T_mul_S_sq (R := R) (Gamma0 11) (w := 0)
      (cosetRep11 k)) (oneFin12 R)
  simpa using h

/-- Manin relation at `k = 11`: `x₁₁ = -x₀` in `𝕄₂(Γ₀(11); R)`. -/
theorem manin_eleven_x11 {R : Type*} [CommRing R] :
    maninSymbol (Gamma0 11) (cosetRep11 11) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R) := by
  rw [cosetRep11_zero, cosetRep11_11]
  have h := LinearMap.congr_fun (maninSymbol_mul_S (R := R) (Gamma0 11) (w := 0) 1) (oneFin12 R)
  rw [one_mul, LinearMap.neg_apply] at h
  calc maninSymbol (Gamma0 11) 1 (oneFin12 R)
      = -(-maninSymbol (Gamma0 11) 1 (oneFin12 R)) := (neg_neg _).symm
    _ = -maninSymbol (Gamma0 11) S (oneFin12 R) := congrArg Neg.neg h.symm

/-- Manin relation at `k = 10`: `x₁₀ = 0` in `𝕄₂(Γ₀(11); R)`. -/
theorem manin_eleven_x10 {R : Type*} [CommRing R] :
    maninSymbol (Gamma0 11) (cosetRep11 10) (oneFin12 R) = 0 := by
  have h3 := maninSymbol_gamma0_eleven_three_term (R := R) 11
  have hA : maninSymbol (Gamma0 11) (cosetRep11 11 * (T * S)) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 0 ?_
    rw [cosetRep11_11, cosetRep11_zero]
    decide
  have hB : maninSymbol (Gamma0 11) (cosetRep11 11 * (T * S) ^ 2) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 10) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 10 ?_
    rw [cosetRep11_11, cosetRep11_lt 10 (by decide)]
    decide
  rw [hA, hB, manin_eleven_x11, neg_add_cancel, zero_add] at h3
  exact h3

/-- Manin relation at `k = 1`: `x₁ = 0` in `𝕄₂(Γ₀(11); R)`. -/
theorem manin_eleven_x1 {R : Type*} [CommRing R] :
    maninSymbol (Gamma0 11) (cosetRep11 1) (oneFin12 R) = 0 := by
  have hS := maninSymbol_gamma0_eleven_rel_S (R := R) 10
  have hA : maninSymbol (Gamma0 11) (cosetRep11 10 * S) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 1) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 1 ?_
    rw [cosetRep11_lt 10 (by decide), cosetRep11_lt 1 (by decide)]
    decide
  rw [hA, manin_eleven_x10, neg_zero] at hS
  exact hS

/-- Manin relation at `k = 5`: `x₅ = -x₂` in `𝕄₂(Γ₀(11); R)`. -/
theorem manin_eleven_x5 {R : Type*} [CommRing R] :
    maninSymbol (Gamma0 11) (cosetRep11 5) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
  have hS := maninSymbol_gamma0_eleven_rel_S (R := R) 2
  have hA : maninSymbol (Gamma0 11) (cosetRep11 2 * S) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 5) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 5 ?_
    rw [cosetRep11_lt 2 (by decide), cosetRep11_lt 5 (by decide)]
    decide
  rw [hA] at hS
  exact hS

/-- Manin relation at `k = 9`: `x₉ = x₂` in `𝕄₂(Γ₀(11); R)`. -/
theorem manin_eleven_x9 {R : Type*} [CommRing R] :
    maninSymbol (Gamma0 11) (cosetRep11 9) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
  have h3 := maninSymbol_gamma0_eleven_three_term (R := R) 1
  have hA : maninSymbol (Gamma0 11) (cosetRep11 1 * (T * S)) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 5) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 5 ?_
    rw [cosetRep11_lt 1 (by decide), cosetRep11_lt 5 (by decide)]
    decide
  have hB : maninSymbol (Gamma0 11) (cosetRep11 1 * (T * S) ^ 2) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 9) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 9 ?_
    rw [cosetRep11_lt 1 (by decide), cosetRep11_lt 9 (by decide)]
    decide
  rw [hA, hB, manin_eleven_x1, zero_add, manin_eleven_x5] at h3
  calc
    maninSymbol (Gamma0 11) (cosetRep11 9) (oneFin12 R)
        = - -maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) :=
          eq_neg_of_add_eq_zero_right h3
    _ = maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := neg_neg _

/-- Manin relation at `k = 6`: `x₆ = -x₂` in `𝕄₂(Γ₀(11); R)`. -/
theorem manin_eleven_x6 {R : Type*} [CommRing R] :
    maninSymbol (Gamma0 11) (cosetRep11 6) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
  have hS := maninSymbol_gamma0_eleven_rel_S (R := R) 9
  have hA : maninSymbol (Gamma0 11) (cosetRep11 9 * S) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 6) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 6 ?_
    rw [cosetRep11_lt 9 (by decide), cosetRep11_lt 6 (by decide)]
    decide
  rw [hA, manin_eleven_x9] at hS
  exact hS

/-- Manin relation at `k = 7`: `x₇ = -x₃` in `𝕄₂(Γ₀(11); R)`. -/
theorem manin_eleven_x7 {R : Type*} [CommRing R] :
    maninSymbol (Gamma0 11) (cosetRep11 7) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) := by
  have hS := maninSymbol_gamma0_eleven_rel_S (R := R) 3
  have hA : maninSymbol (Gamma0 11) (cosetRep11 3 * S) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 7) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 7 ?_
    rw [cosetRep11_lt 3 (by decide), cosetRep11_lt 7 (by decide)]
    decide
  rw [hA] at hS
  exact hS

/-- Manin relation at `k = 4`: `x₄ = x₃ - x₂` in `𝕄₂(Γ₀(11); R)`. -/
theorem manin_eleven_x4 {R : Type*} [CommRing R] :
    maninSymbol (Gamma0 11) (cosetRep11 4) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) -
        maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
  have h3 := maninSymbol_gamma0_eleven_three_term (R := R) 2
  have hA : maninSymbol (Gamma0 11) (cosetRep11 2 * (T * S)) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 7) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 7 ?_
    rw [cosetRep11_lt 2 (by decide), cosetRep11_lt 7 (by decide)]
    decide
  have hB : maninSymbol (Gamma0 11) (cosetRep11 2 * (T * S) ^ 2) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 4) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 4 ?_
    rw [cosetRep11_lt 2 (by decide), cosetRep11_lt 4 (by decide)]
    decide
  rw [hA, hB, manin_eleven_x7] at h3
  calc
    maninSymbol (Gamma0 11) (cosetRep11 4) (oneFin12 R)
        = -(maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) +
            -maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R)) :=
          eq_neg_of_add_eq_zero_right h3
    _ = maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) -
          maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by abel

/-- Manin relation at `k = 8`: `x₈ = x₂ - x₃` in `𝕄₂(Γ₀(11); R)`. -/
theorem manin_eleven_x8 {R : Type*} [CommRing R] :
    maninSymbol (Gamma0 11) (cosetRep11 8) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) -
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) := by
  have hS := maninSymbol_gamma0_eleven_rel_S (R := R) 4
  have hA : maninSymbol (Gamma0 11) (cosetRep11 4 * S) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 8) (oneFin12 R) := by
    refine maninSymbol_cosetRep11_of_cross 8 ?_
    rw [cosetRep11_lt 4 (by decide), cosetRep11_lt 8 (by decide)]
    decide
  rw [hA, manin_eleven_x4, neg_sub] at hS
  exact hS

private lemma maninSymbol_gamma0_eleven_mem_span {R : Type*} [CommRing R] (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) R 0) :
    maninSymbol (Gamma0 11) g P ∈ Submodule.span R
      {maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R),
       maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R),
       maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R)} := by
  set S3 := Submodule.span R
    {maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R),
     maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R),
     maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R)}
  have hP : P = homogeneousSubmoduleZeroEquiv R P • oneFin12 R := by
    apply (homogeneousSubmoduleZeroEquiv R).injective
    rw [_root_.map_smul, smul_eq_mul, homogeneousSubmoduleZeroEquiv_oneFin12, mul_one]
  rw [hP, _root_.map_smul]
  refine Submodule.smul_mem S3 _ ?_
  obtain ⟨k, hk⟩ := maninSymbol_gamma0_eleven_mem_cosetRep11 (R := R) g
  rw [hk]
  have hx0 : maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R) ∈ S3 :=
    Submodule.subset_span (by simp)
  have hx2 : maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) ∈ S3 :=
    Submodule.subset_span (by simp)
  have hx3 : maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) ∈ S3 :=
    Submodule.subset_span (by simp)
  rcases k with ⟨k, hk⟩
  interval_cases k
  · exact hx0
  · change maninSymbol (Gamma0 11) (cosetRep11 1) (oneFin12 R) ∈ S3
    rw [manin_eleven_x1]; exact Submodule.zero_mem S3
  · exact hx2
  · exact hx3
  · change maninSymbol (Gamma0 11) (cosetRep11 4) (oneFin12 R) ∈ S3
    rw [manin_eleven_x4]; exact Submodule.sub_mem S3 hx3 hx2
  · change maninSymbol (Gamma0 11) (cosetRep11 5) (oneFin12 R) ∈ S3
    rw [manin_eleven_x5]; exact Submodule.neg_mem S3 hx2
  · change maninSymbol (Gamma0 11) (cosetRep11 6) (oneFin12 R) ∈ S3
    rw [manin_eleven_x6]; exact Submodule.neg_mem S3 hx2
  · change maninSymbol (Gamma0 11) (cosetRep11 7) (oneFin12 R) ∈ S3
    rw [manin_eleven_x7]; exact Submodule.neg_mem S3 hx3
  · change maninSymbol (Gamma0 11) (cosetRep11 8) (oneFin12 R) ∈ S3
    rw [manin_eleven_x8]; exact Submodule.sub_mem S3 hx2 hx3
  · change maninSymbol (Gamma0 11) (cosetRep11 9) (oneFin12 R) ∈ S3
    rw [manin_eleven_x9]; exact hx2
  · change maninSymbol (Gamma0 11) (cosetRep11 10) (oneFin12 R) ∈ S3
    rw [manin_eleven_x10]; exact Submodule.zero_mem S3
  · change maninSymbol (Gamma0 11) (cosetRep11 11) (oneFin12 R) ∈ S3
    rw [manin_eleven_x11]; exact Submodule.neg_mem S3 hx0

/-- Over any commutative ring `R`, the three Manin symbols `{x₀, x₂, x₃}` span
`𝕄₂(Γ₀(11); R)`. -/
theorem span_manin_eleven_eq_top (R : Type*) [CommRing R] :
    Submodule.span R
      {maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R),
       maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R),
       maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R)} = ⊤ := by
  rw [eq_top_iff, ← span_maninSymbol_eq_top (R := R) (Gamma0 11) (w := 0)]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨g, P⟩, rfl⟩
  exact maninSymbol_gamma0_eleven_mem_span g P

end ManinReductions

section RationalDimensions

/-- **Rational modular symbols dimension witness at level `11`**:
`dim_ℚ 𝕄₂(Γ₀(11); ℚ) = 3`. -/
theorem witness_finrank_modularSymbols_gamma0_eleven :
    Module.finrank ℚ (ModularSymbols ℚ (Gamma0 11) 0) = 3 := by
  let b : Module.Basis (Fin 3) ℚ (ModularSymbols ℚ (Gamma0 11) 0) :=
    Module.Basis.mk linearIndependent_x0_x2_x3 <| by
      refine (span_manin_eleven_eq_top ℚ).ge.trans (Submodule.span_mono ?_)
      rintro _ (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- **Rational cuspidal modular symbols dimension witness at level `11`**:
`dim_ℚ 𝕊₂(Γ₀(11); ℚ) = 2`. -/
theorem witness_finrank_cuspidalModularSymbols_gamma0_eleven :
    Module.finrank ℚ (CuspidalModularSymbols ℚ (Gamma0 11) 0) = 2 := by
  have h := finrank_cuspidal_add_cusps_sub_one ℚ (Gamma0 11)
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [card_cuspOrbit_Gamma0_of_prime, witness_finrank_modularSymbols_gamma0_eleven] at h
  omega

private lemma star_x2 {R : Type*} [CommRing R] :
    starInvolution R (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0
      (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R)) =
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
  rw [starInvolution_maninSymbol, binaryFormRep_zero_eq_one, one_apply_eq_self]
  rw [maninSymbol_cosetRep11_of_cross 9 (by
    rw [coe_conjJ, cosetRep11_lt 2 (by decide), cosetRep11_lt 9 (by decide)]
    decide)]
  exact manin_eleven_x9

private lemma star_x3 {R : Type*} [CommRing R] :
    starInvolution R (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0
      (maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R)) =
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) -
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) := by
  rw [starInvolution_maninSymbol, binaryFormRep_zero_eq_one, one_apply_eq_self]
  rw [maninSymbol_cosetRep11_of_cross 8 (by
    rw [coe_conjJ, cosetRep11_lt 3 (by decide), cosetRep11_lt 8 (by decide)]
    decide)]
  exact manin_eleven_x8

private lemma span_x2_x3_eq_cuspidal :
    Submodule.span ℚ
      {maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
       maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)} =
      CuspidalModularSymbols ℚ (Gamma0 11) 0 := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · exact cosetRep11_mem_cuspidal 2 (by decide) (by decide)
    · exact cosetRep11_mem_cuspidal 3 (by decide) (by decide)
  · have hli : LinearIndependent ℚ ![
        maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)] := by
      have hcomp : ![
            maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ),
            maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
            maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)] ∘ (![1, 2] : Fin 2 → Fin 3) =
          ![maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
            maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)] := by
        ext i
        fin_cases i <;> rfl
      rw [← hcomp]
      exact linearIndependent_x0_x2_x3.comp ![1, 2] (by decide)
    have hset : Set.range ![
        maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)] =
        {maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
         maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)} := by
      ext y
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [witness_finrank_cuspidalModularSymbols_gamma0_eleven, ← hset, finrank_span_eq_card hli,
      Fintype.card_fin]

private lemma x2_mem_cuspidalPlus_rat :
    maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ) ∈
      cuspidalModularSymbolsPlus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 :=
  (mem_cuspidalModularSymbolsPlus_iff _).mpr
    ⟨cosetRep11_mem_cuspidal 2 (by decide) (by decide), star_x2⟩

private lemma x2_ne_zero_rat :
    maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ) ≠ 0 := by
  have := linearIndependent_x0_x2_x3.ne_zero (1 : Fin 3)
  simpa using this

private lemma x2_sub_two_x3_mem_cuspidalMinus_rat :
    maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ) -
        (2 : ℚ) • maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ) ∈
      cuspidalModularSymbolsMinus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 := by
  refine (mem_cuspidalModularSymbolsMinus_iff _).mpr ⟨Submodule.sub_mem _
    (cosetRep11_mem_cuspidal 2 (by decide) (by decide))
    (Submodule.smul_mem _ _ (cosetRep11_mem_cuspidal 3 (by decide) (by decide))), ?_⟩
  rw [map_sub, _root_.map_smul, star_x2, star_x3, smul_sub,
    show (2 : ℚ) = 1 + 1 by ring, add_smul, one_smul]
  abel

private lemma x2_sub_two_x3_ne_zero_rat :
    maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ) -
        (2 : ℚ) • maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ) ≠ 0 := by
  intro h0
  let c : Fin 3 → ℚ := ![0, 1, -2]
  have hlin := Fintype.linearIndependent_iff.mp linearIndependent_x0_x2_x3 c
  have hcomb : ∑ i : Fin 3, c i • ![
      maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ),
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
      maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)] i = 0 := by
    rw [Fin.sum_univ_three]
    change (0 : ℚ) • _ + (1 : ℚ) • _ + (-2 : ℚ) • _ = 0
    rw [zero_smul, zero_add, one_smul, _root_.neg_smul, ← sub_eq_add_neg]
    exact h0
  have hc1 : c 1 = 0 := hlin hcomb 1
  norm_num [c] at hc1

/-- **Rational cuspidal `±`-eigenspace dimensions at level `11`**:
`dim_ℚ 𝕊₂^+(Γ₀(11); ℚ) = 1` and `dim_ℚ 𝕊₂^-(Γ₀(11); ℚ) = 1`. -/
theorem witness_finrank_cuspidalPlus_minus_gamma0_eleven :
    Module.finrank ℚ
        (cuspidalModularSymbolsPlus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0) = 1 ∧
      Module.finrank ℚ
        (cuspidalModularSymbolsMinus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0) = 1 := by
  have hpos1 : 1 ≤ Module.finrank ℚ
      (cuspidalModularSymbolsPlus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0) :=
    Submodule.one_le_finrank_iff.mpr fun hbot ↦
      x2_ne_zero_rat (by simpa [hbot] using x2_mem_cuspidalPlus_rat)
  have hpos2 : 1 ≤ Module.finrank ℚ
      (cuspidalModularSymbolsMinus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0) :=
    Submodule.one_le_finrank_iff.mpr fun hbot ↦
      x2_sub_two_x3_ne_zero_rat (by simpa [hbot] using x2_sub_two_x3_mem_cuspidalMinus_rat)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (cuspidalModularSymbolsPlus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0)
    (cuspidalModularSymbolsMinus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0)
  rw [sup_cuspidalModularSymbolsPlus_minus,
    (disjoint_cuspidalModularSymbolsPlus_minus ℚ (Gamma0 11)
      (fun _ ↦ gamma0_conjJ_mem 11) 0).eq_bot,
    finrank_bot, add_zero, witness_finrank_cuspidalModularSymbols_gamma0_eleven] at hsum
  exact ⟨by omega, by omega⟩

end RationalDimensions

section IntegralBases

private lemma mapHomogeneousSubmodule_oneFin12 (R : Type*) [CommRing R] :
    mapHomogeneousSubmodule (algebraMap ℤ R) 0 (oneFin12 ℤ) = oneFin12 R := by
  apply (homogeneousSubmoduleZeroEquiv R).injective
  simp [homogeneousSubmoduleZeroEquiv_apply, coe_mapHomogeneousSubmodule_apply,
    homogeneousSubmoduleZeroEquiv_symm_apply, oneFin12_apply]

private lemma modularSymbolsCoe_x_rat (k : Fin 12) :
    modularSymbolsCoe ℚ (Gamma0 11) 0 (maninSymbol (Gamma0 11) (cosetRep11 k) (oneFin12 ℤ)) =
      maninSymbol (Gamma0 11) (cosetRep11 k) (oneFin12 ℚ) := by
  rw [modularSymbolsCoe_maninSymbol, mapHomogeneousSubmodule_oneFin12]

private lemma linearIndependent_x0_x2_x3_int :
    LinearIndependent ℤ ![
      maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℤ),
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ),
      maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hq := congrArg (modularSymbolsCoe ℚ (Gamma0 11) 0) hc
  rw [Fin.sum_univ_three, _root_.map_add, _root_.map_add, _root_.map_zsmul, _root_.map_zsmul,
    _root_.map_zsmul, map_zero] at hq
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
    ← Int.cast_smul_eq_zsmul ℚ] at hq
  change (c 0 : ℚ) • modularSymbolsCoe ℚ (Gamma0 11) 0
        (maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℤ)) +
      (c 1 : ℚ) • modularSymbolsCoe ℚ (Gamma0 11) 0
        (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ)) +
      (c 2 : ℚ) • modularSymbolsCoe ℚ (Gamma0 11) 0
        (maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ)) = 0 at hq
  rw [modularSymbolsCoe_x_rat, modularSymbolsCoe_x_rat, modularSymbolsCoe_x_rat] at hq
  have hli := Fintype.linearIndependent_iff.mp linearIndependent_x0_x2_x3
    (fun i ↦ (c i : ℚ))
  have hcomb : ∑ i : Fin 3, (c i : ℚ) • ![
      maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ),
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
      maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)] i = 0 := by
    rw [Fin.sum_univ_three]
    exact hq
  intro i
  exact Int.cast_eq_zero.mp (hli hcomb i)

/-- **Integral `ℤ`-basis of `𝕄₂(Γ₀(11); ℤ)`**: the three Manin symbols `{x₀, x₂, x₃}` form a
`ℤ`-basis of `ModularSymbols ℤ (Gamma0 11) 0`. -/
noncomputable def basisModularSymbolsGamma0ElevenInt :
    Module.Basis (Fin 3) ℤ (ModularSymbols ℤ (Gamma0 11) 0) :=
  Module.Basis.mk linearIndependent_x0_x2_x3_int <| by
    refine (span_manin_eleven_eq_top ℤ).ge.trans (Submodule.span_mono ?_)
    rintro _ (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Evaluation of `basisModularSymbolsGamma0ElevenInt` at index `i : Fin 3`. -/
@[simp]
theorem basisModularSymbolsGamma0ElevenInt_apply (i : Fin 3) :
    basisModularSymbolsGamma0ElevenInt i =
      ![maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℤ),
        maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ),
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ)] i := by
  rw [basisModularSymbolsGamma0ElevenInt, Module.Basis.coe_mk]

/-- The `0`-th basis vector of `basisModularSymbolsGamma0ElevenInt` is `x₀`. -/
theorem basisModularSymbolsGamma0ElevenInt_zero :
    basisModularSymbolsGamma0ElevenInt 0 =
      maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℤ) :=
  basisModularSymbolsGamma0ElevenInt_apply 0

/-- The `1`-st basis vector of `basisModularSymbolsGamma0ElevenInt` is `x₂`. -/
theorem basisModularSymbolsGamma0ElevenInt_one :
    basisModularSymbolsGamma0ElevenInt 1 =
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ) :=
  basisModularSymbolsGamma0ElevenInt_apply 1

/-- The `2`-nd basis vector of `basisModularSymbolsGamma0ElevenInt` is `x₃`. -/
theorem basisModularSymbolsGamma0ElevenInt_two :
    basisModularSymbolsGamma0ElevenInt 2 =
      maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ) :=
  basisModularSymbolsGamma0ElevenInt_apply 2

/-- **Integral rank witness for `𝕄₂(Γ₀(11); ℤ)`**: `rank_ℤ 𝕄₂(Γ₀(11); ℤ) = 3`. -/
theorem witness_finrank_modularSymbols_gamma0_eleven_int :
    Module.finrank ℤ (ModularSymbols ℤ (Gamma0 11) 0) = 3 := by
  rw [Module.finrank_eq_card_basis basisModularSymbolsGamma0ElevenInt, Fintype.card_fin]

/-- **Integral freeness witness for `𝕄₂(Γ₀(11); ℤ)`**: `ModularSymbols ℤ (Gamma0 11) 0` is a
free `ℤ`-module. -/
theorem free_modularSymbols_gamma0_eleven_int :
    Module.Free ℤ (ModularSymbols ℤ (Gamma0 11) 0) :=
  Module.Free.of_basis basisModularSymbolsGamma0ElevenInt

/-- **Integral cuspidal spanning witness at level `11`**: the cuspidal Manin symbols `{x₂, x₃}`
span `𝕊₂(Γ₀(11); ℤ)` over `ℤ`. -/
theorem span_x2_x3_eq_cuspidal_int :
    Submodule.span ℤ
      {maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ),
       maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ)} =
      CuspidalModularSymbols ℤ (Gamma0 11) 0 := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · exact cosetRep11_mem_cuspidal 2 (by decide) (by decide)
    · exact cosetRep11_mem_cuspidal 3 (by decide) (by decide)
  · intro y hy
    let c0 : ℤ := basisModularSymbolsGamma0ElevenInt.repr y 0
    let c1 : ℤ := basisModularSymbolsGamma0ElevenInt.repr y 1
    let c2 : ℤ := basisModularSymbolsGamma0ElevenInt.repr y 2
    have hy_sum : y = c0 • maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℤ) +
        c1 • maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ) +
        c2 • maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ) := by
      have hrepr := (basisModularSymbolsGamma0ElevenInt.sum_repr y).symm
      rw [Fin.sum_univ_three, basisModularSymbolsGamma0ElevenInt_zero,
        basisModularSymbolsGamma0ElevenInt_one, basisModularSymbolsGamma0ElevenInt_two] at hrepr
      exact hrepr
    have hyb : boundaryMap ℤ (Gamma0 11) 0 y = 0 := mem_cuspidalModularSymbols_iff.mp hy
    have hx2b : boundaryMap ℤ (Gamma0 11) 0
        (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ)) = 0 :=
      mem_cuspidalModularSymbols_iff.mp (cosetRep11_mem_cuspidal 2 (by decide) (by decide))
    have hx3b : boundaryMap ℤ (Gamma0 11) 0
        (maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ)) = 0 :=
      mem_cuspidalModularSymbols_iff.mp (cosetRep11_mem_cuspidal 3 (by decide) (by decide))
    have hb0 : c0 • boundaryMap ℤ (Gamma0 11) 0
        (maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℤ)) = 0 := by
      rw [hy_sum, _root_.map_add, _root_.map_add, _root_.map_zsmul, _root_.map_zsmul,
        _root_.map_zsmul, hx2b, hx3b, smul_zero, smul_zero, add_zero, add_zero] at hyb
      exact hyb
    have hq := congrArg (boundarySymbolsCoe ℚ (Gamma0 11) 0) hb0
    rw [_root_.map_zsmul, _root_.map_zero, ← boundaryMap_modularSymbolsCoe,
      modularSymbolsCoe_x_rat, ← Int.cast_smul_eq_zsmul ℚ] at hq
    have hx0_ne : boundaryMap ℚ (Gamma0 11) 0
        (maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ)) ≠ 0 := by
      rw [maninSymbol_apply, cosetRep11_zero, mapGL_S_smul_infty, mapGL_S_smul_zero, oneFin12_apply]
      exact witness_boundaryMap_gamma0_eleven_nontrivial
    have hc0 : c0 = 0 := by
      rw [smul_eq_zero] at hq
      exact Int.cast_eq_zero.mp (hq.resolve_right hx0_ne)
    rw [hy_sum, hc0, zero_smul, zero_add]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c1 (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ c2 (Submodule.subset_span (by simp)))

/-- **Integral `ℤ`-basis of `𝕊₂(Γ₀(11); ℤ)`**: the two cuspidal Manin symbols `{x₂, x₃}` form a
`ℤ`-basis of `CuspidalModularSymbols ℤ (Gamma0 11) 0`. -/
noncomputable def basisCuspidalModularSymbolsGamma0ElevenInt :
    Module.Basis (Fin 2) ℤ (CuspidalModularSymbols ℤ (Gamma0 11) 0) :=
  Module.Basis.mk
    (v := ![
      ⟨maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ),
        cosetRep11_mem_cuspidal 2 (by decide) (by decide)⟩,
      ⟨maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ),
        cosetRep11_mem_cuspidal 3 (by decide) (by decide)⟩])
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsub := congrArg (CuspidalModularSymbols ℤ (Gamma0 11) 0).subtype hc
      have hlin := Fintype.linearIndependent_iff.mp linearIndependent_x0_x2_x3_int ![0, c 0, c 1]
      have hcomb : ∑ i : Fin 3, ![0, c 0, c 1] i • ![
          maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℤ),
          maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ),
          maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ)] i = 0 := by
        simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hsub
      intro i
      fin_cases i
      · exact hlin hcomb 1
      · exact hlin hcomb 2)
    (by
      rintro ⟨y, hy⟩ _
      have hmem : y ∈ Submodule.span ℤ
          {maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ),
           maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ)} := by
        rw [span_x2_x3_eq_cuspidal_int]
        exact hy
      rw [Submodule.mem_span_pair] at hmem
      obtain ⟨a, b, hab⟩ := hmem
      have hvec : (⟨y, hy⟩ : CuspidalModularSymbols ℤ (Gamma0 11) 0) =
          a • ⟨maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ),
              cosetRep11_mem_cuspidal 2 (by decide) (by decide)⟩ +
            b • ⟨maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ),
              cosetRep11_mem_cuspidal 3 (by decide) (by decide)⟩ := by
        ext
        exact hab.symm
      rw [hvec]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩)))

/-- Evaluation of `basisCuspidalModularSymbolsGamma0ElevenInt` at index `i : Fin 2` inside
`ModularSymbols ℤ (Gamma0 11) 0`. -/
@[simp]
theorem coe_basisCuspidalModularSymbolsGamma0ElevenInt_apply (i : Fin 2) :
    (basisCuspidalModularSymbolsGamma0ElevenInt i : ModularSymbols ℤ (Gamma0 11) 0) =
      ![maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ),
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ)] i := by
  rw [basisCuspidalModularSymbolsGamma0ElevenInt, Module.Basis.coe_mk]
  fin_cases i <;> rfl

/-- The `0`-th cuspidal basis vector is `x₂`. -/
theorem coe_basisCuspidalModularSymbolsGamma0ElevenInt_zero :
    (basisCuspidalModularSymbolsGamma0ElevenInt 0 : ModularSymbols ℤ (Gamma0 11) 0) =
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℤ) :=
  coe_basisCuspidalModularSymbolsGamma0ElevenInt_apply 0

/-- The `1`-st cuspidal basis vector is `x₃`. -/
theorem coe_basisCuspidalModularSymbolsGamma0ElevenInt_one :
    (basisCuspidalModularSymbolsGamma0ElevenInt 1 : ModularSymbols ℤ (Gamma0 11) 0) =
      maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℤ) :=
  coe_basisCuspidalModularSymbolsGamma0ElevenInt_apply 1

/-- **Integral rank witness for `𝕊₂(Γ₀(11); ℤ)`**: `rank_ℤ 𝕊₂(Γ₀(11); ℤ) = 2`. -/
theorem witness_finrank_cuspidalModularSymbols_gamma0_eleven_int :
    Module.finrank ℤ (CuspidalModularSymbols ℤ (Gamma0 11) 0) = 2 := by
  rw [Module.finrank_eq_card_basis basisCuspidalModularSymbolsGamma0ElevenInt, Fintype.card_fin]

end IntegralBases

section HeckeT2Witnesses

private lemma onePoint_smul_coe (g : GL (Fin 2) ℚ) (q : ℚ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 * q + (g : Matrix (Fin 2) (Fin 2) ℚ) 1 1 ≠ 0) :
    g • (q : OnePoint ℚ) =
      (((g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 * q + (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) /
        ((g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 * q + (g : Matrix (Fin 2) (Fin 2) ℚ) 1 1) : ℚ) := by
  rw [OnePoint.smul_some_eq_ite, ite_eq_right_iff]
  exact fun h0 ↦ absurd h0 h

private lemma onePoint_smul_infty (g : GL (Fin 2) ℚ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 ≠ 0) :
    g • (∞ : OnePoint ℚ) =
      (((g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 / (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 : ℚ) :
        OnePoint ℚ) := by
  rw [OnePoint.smul_infty_eq_ite, ite_eq_right_iff]
  exact fun h0 ↦ absurd h0 h

private lemma onePoint_smul_infty_eq (g : GL (Fin 2) ℚ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0) :
    g • (∞ : OnePoint ℚ) = ∞ := by
  rw [OnePoint.smul_infty_eq_ite, ite_eq_left_iff]
  exact fun h0 ↦ absurd h h0

private lemma mapGL_sl_smul_coe (g : SL(2, ℤ)) (q : ℚ)
    (h : (g 1 0 : ℚ) * q + (g 1 1 : ℚ) ≠ 0) :
    mapGL ℚ g • (q : OnePoint ℚ) =
      (((g 0 0 : ℚ) * q + (g 0 1 : ℚ)) / ((g 1 0 : ℚ) * q + (g 1 1 : ℚ)) : ℚ) := by
  rw [onePoint_smul_coe]
  · simp
  · simpa using h

private lemma mapGL_sl_smul_infty (g : SL(2, ℤ)) (h : (g 1 0 : ℚ) ≠ 0) :
    mapGL ℚ g • (∞ : OnePoint ℚ) = (((g 0 0 : ℚ) / (g 1 0 : ℚ) : ℚ) : OnePoint ℚ) := by
  rw [onePoint_smul_infty]
  · simp
  · simpa using h

private lemma upperTriRep_two_zero_smul (q : ℚ) :
    upperTriRep 2 0 • (q : OnePoint ℚ) = ((q / 2 : ℚ) : OnePoint ℚ) := by
  rw [onePoint_smul_coe _ _ (by rw [coe_upperTriRep]; norm_num), coe_upperTriRep]
  simp

private lemma upperTriRep_two_one_smul (q : ℚ) :
    upperTriRep 2 1 • (q : OnePoint ℚ) = (((q + 1) / 2 : ℚ) : OnePoint ℚ) := by
  rw [onePoint_smul_coe _ _ (by rw [coe_upperTriRep]; norm_num), coe_upperTriRep]
  simp

private lemma scaleRep_two_smul (q : ℚ) :
    scaleRep 2 • (q : OnePoint ℚ) = ((2 * q : ℚ) : OnePoint ℚ) := by
  rw [onePoint_smul_coe _ _ (by rw [coe_scaleRep (p := 2) (by decide)]; norm_num),
    coe_scaleRep (p := 2) (by decide)]
  simp

private lemma heckeTSymbolGamma0_two_symbol (R : Type*) [CommRing R] (α β : OnePoint ℚ) :
    heckeTSymbolGamma0 R 0 11 2 (symbol (Gamma0 11) α β (oneFin12 R)) =
      symbol (Gamma0 11) (upperTriRep 2 0 • α) (upperTriRep 2 0 • β) (oneFin12 R) +
      symbol (Gamma0 11) (upperTriRep 2 1 • α) (upperTriRep 2 1 • β) (oneFin12 R) +
      symbol (Gamma0 11) (scaleRep 2 • α) (scaleRep 2 • β) (oneFin12 R) := by
  have hcop : Nat.Coprime 2 11 := by decide
  have hp : Nat.Prime 2 := Nat.prime_two
  let σ := gamma0Twist 11 2 hcop
  let A : Option (Fin 2) → Matrix (Fin 2) (Fin 2) ℤ
    | Option.some 0 => !![1, 0; 0, 2]
    | Option.some 1 => !![1, 1; 0, 2]
    | Option.none => (σ : Matrix (Fin 2) (Fin 2) ℤ) * !![2, 0; 0, 1]
  have hA : ∀ i, (primeRep σ 2 i : Matrix (Fin 2) (Fin 2) ℚ) = (A i).map (Int.cast : ℤ → ℚ) := by
    rintro (_ | j)
    · rw [primeRep_none, Units.val_mul, coe_scaleRep (p := 2) (by decide), coe_mapGL_int]
      ext r s
      fin_cases r <;> fin_cases s <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · rw [primeRep_some, coe_upperTriRep]
        ext r s; fin_cases r <;> fin_cases s <;> simp [A]
      · rw [primeRep_some, coe_upperTriRep]
        ext r s; fin_cases r <;> fin_cases s <;> simp [A]
  have hcov : doubleCoset ((diagCosetGamma0 11 ![1, 2] fun _ ↦
        Nat.coprime_one_left 11).out : GL (Fin 2) ℚ)
      ((Gamma0 11).map (mapGL ℚ)) ((Gamma0 11).map (mapGL ℚ)) =
      ⋃ i : Option (Fin 2), MulOpposite.op (primeRep σ 2 i) •
        ((Gamma0 11).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    have hdc : doubleCoset ((diagCosetGamma0 11 ![1, 2] fun _ ↦
          Nat.coprime_one_left 11).out : GL (Fin 2) ℚ)
        ((Gamma0 11).map (mapGL ℚ)) ((Gamma0 11).map (mapGL ℚ)) =
        doubleCoset (natDiagGL 2 ![1, 2]) ((Gamma0 11).map (mapGL ℚ))
          ((Gamma0 11).map (mapGL ℚ)) := by
      rw [← HeckeCoset.rep_def]
      exact (HeckeCoset.toSet_eq_doubleCoset_rep _).symm.trans (diagCosetGamma0_toSet 11 _ _)
    rw [hdc]
    exact doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_prime hp
      (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop)
  have hinj : Function.Injective fun i : Option (Fin 2) ↦
      MulOpposite.op (primeRep σ 2 i) • ((Gamma0 11).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) :=
    op_primeRep_smul_injective (G := Gamma0 11) hp.one_lt
  rw [heckeTSymbolGamma0_def, heckeSymbol_symbol_eq_sum_of_rightCosets (Gamma0 11) (Gamma0 11)
    _ _ (primeRep σ 2) A hA hcov hinj α β (oneFin12 R)]
  simp only [binaryFormRep_zero_eq_one, one_apply_eq_self, Fintype.sum_option,
    Fin.sum_univ_two, primeRep_some, primeRep_none]
  have hnone : symbol (Gamma0 11) ((mapGL ℚ σ * scaleRep 2) • α)
      ((mapGL ℚ σ * scaleRep 2) • β) (oneFin12 R) =
      symbol (Gamma0 11) (scaleRep 2 • α) (scaleRep 2 • β) (oneFin12 R) := by
    rw [mul_smul, mul_smul, symbol_mapGL_smul (Gamma0 11) (gamma0Twist_mem_Gamma0 hcop),
      binaryFormRep_zero_eq_one, one_apply_eq_self]
  rw [hnone]
  abel

private lemma heckeT2_x0 (R : Type*) [CommRing R] :
    heckeTSymbolGamma0 R 0 11 2 (maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R)) =
      (3 : R) • maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R) -
        maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
  rw [maninSymbol_apply, cosetRep11_zero, mapGL_S_smul_infty, mapGL_S_smul_zero,
    heckeTSymbolGamma0_two_symbol]
  have h0_ut0 : upperTriRep 2 0 • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_zero_smul]; norm_num
  have hinf_ut0 : upperTriRep 2 0 • (∞ : OnePoint ℚ) = ∞ :=
    onePoint_smul_infty_eq _ (by rw [coe_upperTriRep]; norm_num)
  have h0_ut1 : upperTriRep 2 1 • ((0 : ℚ) : OnePoint ℚ) = ((1 / 2 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_one_smul]; norm_num
  have hinf_ut1 : upperTriRep 2 1 • (∞ : OnePoint ℚ) = ∞ :=
    onePoint_smul_infty_eq _ (by rw [coe_upperTriRep]; norm_num)
  have h0_sc : scaleRep 2 • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
    rw [scaleRep_two_smul]; norm_num
  have hinf_sc : scaleRep 2 • (∞ : OnePoint ℚ) = ∞ :=
    onePoint_smul_infty_eq _ (by rw [coe_scaleRep (p := 2) (by decide)]; norm_num)
  have hx0 : symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ∞ (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R) := by
    rw [maninSymbol_apply, cosetRep11_zero, mapGL_S_smul_infty, mapGL_S_smul_zero]
  have hhalf : symbol (Gamma0 11) ((1 / 2 : ℚ) : OnePoint ℚ) ((0 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
    let g : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩
    have hg1 : mapGL ℚ g • (∞ : OnePoint ℚ) = ((1 / 2 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_infty g (by simp [g])]; simp [g]
    have hg2 : mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_coe g 0 (by simp [g])]; simp [g]
    rw [← hg1, ← hg2, ← maninSymbol_apply]
    rw [maninSymbol_cosetRep11_of_cross 6 (by rw [cosetRep11_lt 6 (by decide)]; decide)]
    exact manin_eleven_x6
  have hsplit : symbol (Gamma0 11) ((1 / 2 : ℚ) : OnePoint ℚ) ∞ (oneFin12 R) =
      symbol (Gamma0 11) ((1 / 2 : ℚ) : OnePoint ℚ) ((0 : ℚ) : OnePoint ℚ) (oneFin12 R) +
        symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ∞ (oneFin12 R) := by
    rw [← LinearMap.add_apply, symbol_add_symbol]
  rw [h0_ut0, hinf_ut0, h0_ut1, hinf_ut1, h0_sc, hinf_sc, hsplit, hhalf, hx0]
  have h3 : (3 : R) • maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R) +
        maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R) +
        maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R) := by
    rw [show (3 : R) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
  rw [h3]
  abel

private lemma cosetRep11_smul_infty (k : Fin 12) (hk : k.1 ≠ 11) :
    mapGL ℚ (cosetRep11 k) • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  rw [mapGL_sl_smul_infty (cosetRep11 k) (by rw [cosetRep11_lt k hk]; simp),
    cosetRep11_lt k hk]
  simp

private lemma cosetRep11_smul_zero (k : Fin 12) (hk : k.1 ≠ 11) (hk0 : k.1 ≠ 0) :
    mapGL ℚ (cosetRep11 k) • ((0 : ℚ) : OnePoint ℚ) =
      ((-1 / (k.1 : ℚ) : ℚ) : OnePoint ℚ) := by
  have hk0q : (k.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rw [mapGL_sl_smul_coe (cosetRep11 k) 0 (by rw [cosetRep11_lt k hk]; simpa using hk0q),
    cosetRep11_lt k hk]
  simp [neg_div]

private lemma heckeT2_x2 (R : Type*) [CommRing R] :
    heckeTSymbolGamma0 R 0 11 2 (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R)) =
      (-2 : R) • maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
  have hx2 : maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) =
      symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 / 2 : ℚ) : OnePoint ℚ) (oneFin12 R) := by
    rw [maninSymbol_apply, cosetRep11_smul_infty 2 (by decide),
      cosetRep11_smul_zero 2 (by decide) (by decide)]
    norm_num
  rw [hx2, heckeTSymbolGamma0_two_symbol]
  have h_ut0_0 : upperTriRep 2 0 • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_zero_smul]; norm_num
  have h_ut0_1 : upperTriRep 2 0 • ((-1 / 2 : ℚ) : OnePoint ℚ) = ((-1 / 4 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_zero_smul]; norm_num
  have h_ut1_0 : upperTriRep 2 1 • ((0 : ℚ) : OnePoint ℚ) = ((1 / 2 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_one_smul]; norm_num
  have h_ut1_1 : upperTriRep 2 1 • ((-1 / 2 : ℚ) : OnePoint ℚ) = ((1 / 4 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_one_smul]; norm_num
  have h_sc_0 : scaleRep 2 • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
    rw [scaleRep_two_smul]; norm_num
  have h_sc_1 : scaleRep 2 • ((-1 / 2 : ℚ) : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ) := by
    rw [scaleRep_two_smul]; norm_num
  have t1 : symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 / 4 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) -
        maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
    have h4 : maninSymbol (Gamma0 11) (cosetRep11 4) (oneFin12 R) =
        symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 / 4 : ℚ) : OnePoint ℚ) (oneFin12 R) := by
      rw [maninSymbol_apply, cosetRep11_smul_infty 4 (by decide),
        cosetRep11_smul_zero 4 (by decide) (by decide)]
      norm_num
    rw [← h4]
    exact manin_eleven_x4
  have t2a : symbol (Gamma0 11) ((1 / 2 : ℚ) : OnePoint ℚ) ((0 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
    let g : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩
    have hg1 : mapGL ℚ g • (∞ : OnePoint ℚ) = ((1 / 2 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_infty g (by simp [g])]; simp [g]
    have hg2 : mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_coe g 0 (by simp [g])]; simp [g]
    rw [← hg1, ← hg2, ← maninSymbol_apply]
    rw [maninSymbol_cosetRep11_of_cross 6 (by rw [cosetRep11_lt 6 (by decide)]; decide)]
    exact manin_eleven_x6
  have t2b : symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((1 / 4 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) := by
    let g : SL(2, ℤ) := ⟨!![0, 1; -1, 4], by decide⟩
    have hg1 : mapGL ℚ g • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_infty g (by simp [g])]; simp [g]
    have hg2 : mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ) = ((1 / 4 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_coe g 0 (by simp [g])]; simp [g, div_eq_mul_inv]
    rw [← hg1, ← hg2, ← maninSymbol_apply]
    rw [maninSymbol_cosetRep11_of_cross 7 (by rw [cosetRep11_lt 7 (by decide)]; decide)]
    exact manin_eleven_x7
  have t3 : symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 : ℚ) : OnePoint ℚ) (oneFin12 R) = 0 := by
    have h1 : maninSymbol (Gamma0 11) (cosetRep11 1) (oneFin12 R) =
        symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 : ℚ) : OnePoint ℚ) (oneFin12 R) := by
      rw [maninSymbol_apply, cosetRep11_smul_infty 1 (by decide),
        cosetRep11_smul_zero 1 (by decide) (by decide)]
      norm_num
    rw [← h1]
    exact manin_eleven_x1
  have t2 : symbol (Gamma0 11) ((1 / 2 : ℚ) : OnePoint ℚ) ((1 / 4 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) -
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) := by
    have hsplit := LinearMap.congr_fun
      (symbol_add_symbol (R := R) (Gamma0 11) ((1 / 2 : ℚ) : OnePoint ℚ)
        ((0 : ℚ) : OnePoint ℚ) ((1 / 4 : ℚ) : OnePoint ℚ)) (oneFin12 R)
    rw [← hsplit, LinearMap.add_apply, t2a, t2b, sub_eq_add_neg]
  rw [h_ut0_0, h_ut0_1, h_ut1_0, h_ut1_1, h_sc_0, h_sc_1, t1, t2, t3, ← hx2]
  rw [show (-2 : R) • maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) =
      -(maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) +
        maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R)) by
    rw [show (-2 : R) = -(1 + 1) by ring, _root_.neg_smul, add_smul, one_smul]]
  abel

private lemma heckeT2_x3 (R : Type*) [CommRing R] :
    heckeTSymbolGamma0 R 0 11 2 (maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R)) =
      (-2 : R) • maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) := by
  have hx3 : maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) =
      symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 / 3 : ℚ) : OnePoint ℚ) (oneFin12 R) := by
    rw [maninSymbol_apply, cosetRep11_smul_infty 3 (by decide),
      cosetRep11_smul_zero 3 (by decide) (by decide)]
    norm_num
  rw [hx3, heckeTSymbolGamma0_two_symbol]
  have h_ut0_0 : upperTriRep 2 0 • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_zero_smul]; norm_num
  have h_ut0_1 : upperTriRep 2 0 • ((-1 / 3 : ℚ) : OnePoint ℚ) = ((-1 / 6 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_zero_smul]; norm_num
  have h_ut1_0 : upperTriRep 2 1 • ((0 : ℚ) : OnePoint ℚ) = ((1 / 2 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_one_smul]; norm_num
  have h_ut1_1 : upperTriRep 2 1 • ((-1 / 3 : ℚ) : OnePoint ℚ) = ((1 / 3 : ℚ) : OnePoint ℚ) := by
    rw [upperTriRep_two_one_smul]; norm_num
  have h_sc_0 : scaleRep 2 • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
    rw [scaleRep_two_smul]; norm_num
  have h_sc_1 : scaleRep 2 • ((-1 / 3 : ℚ) : OnePoint ℚ) = ((-2 / 3 : ℚ) : OnePoint ℚ) := by
    rw [scaleRep_two_smul]; norm_num
  have t1 : symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 / 6 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) := by
    have h6 : maninSymbol (Gamma0 11) (cosetRep11 6) (oneFin12 R) =
        symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 / 6 : ℚ) : OnePoint ℚ) (oneFin12 R) := by
      rw [maninSymbol_apply, cosetRep11_smul_infty 6 (by decide),
        cosetRep11_smul_zero 6 (by decide) (by decide)]
      norm_num
    rw [← h6]
    exact manin_eleven_x6
  have t2 : symbol (Gamma0 11) ((1 / 2 : ℚ) : OnePoint ℚ) ((1 / 3 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      -maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) := by
    let g : SL(2, ℤ) := ⟨!![1, 1; 2, 3], by decide⟩
    have hg1 : mapGL ℚ g • (∞ : OnePoint ℚ) = ((1 / 2 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_infty g (by simp [g])]; simp [g]
    have hg2 : mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ) = ((1 / 3 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_coe g 0 (by simp [g])]; simp [g]
    rw [← hg1, ← hg2, ← maninSymbol_apply]
    rw [maninSymbol_cosetRep11_of_cross 7 (by rw [cosetRep11_lt 7 (by decide)]; decide)]
    exact manin_eleven_x7
  have t3a : symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      0 := by
    have h1 : maninSymbol (Gamma0 11) (cosetRep11 1) (oneFin12 R) =
        symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-1 : ℚ) : OnePoint ℚ) (oneFin12 R) := by
      rw [maninSymbol_apply, cosetRep11_smul_infty 1 (by decide),
        cosetRep11_smul_zero 1 (by decide) (by decide)]
      norm_num
    rw [← h1]
    exact manin_eleven_x1
  have t3b : symbol (Gamma0 11) ((-1 : ℚ) : OnePoint ℚ) ((-2 / 3 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) -
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) := by
    let g : SL(2, ℤ) := ⟨!![-1, 2; 1, -3], by decide⟩
    have hg1 : mapGL ℚ g • (∞ : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_infty g (by simp [g])]; simp [g]
    have hg2 : mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ) = ((-2 / 3 : ℚ) : OnePoint ℚ) := by
      rw [mapGL_sl_smul_coe g 0 (by simp [g])]; simp [g]; norm_num
    rw [← hg1, ← hg2, ← maninSymbol_apply]
    rw [maninSymbol_cosetRep11_of_cross 8 (by rw [cosetRep11_lt 8 (by decide)]; decide)]
    exact manin_eleven_x8
  have t3 : symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ((-2 / 3 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R) -
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) := by
    have hsplit := LinearMap.congr_fun
      (symbol_add_symbol (R := R) (Gamma0 11) ((0 : ℚ) : OnePoint ℚ)
        ((-1 : ℚ) : OnePoint ℚ) ((-2 / 3 : ℚ) : OnePoint ℚ)) (oneFin12 R)
    rw [← hsplit, LinearMap.add_apply, t3a, zero_add, t3b]
  rw [h_ut0_0, h_ut0_1, h_ut1_0, h_ut1_1, h_sc_0, h_sc_1, t1, t2, t3, ← hx3]
  rw [show (-2 : R) • maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) =
      -(maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R) +
        maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R)) by
    rw [show (-2 : R) = -(1 + 1) by ring, _root_.neg_smul, add_smul, one_smul]]
  abel

/-- **Action of `T₂` on rational cuspidal modular symbols at level `11`**:
`T₂` acts on `𝕊₂(Γ₀(11); ℚ)` as multiplication by `-2`. -/
theorem witness_heckeT2_cuspidal_gamma0_eleven (y : ModularSymbols ℚ (Gamma0 11) 0)
    (hy : y ∈ CuspidalModularSymbols ℚ (Gamma0 11) 0) :
    heckeTSymbolGamma0 ℚ 0 11 2 y = (-2 : ℚ) • y := by
  rw [← span_x2_x3_eq_cuspidal] at hy
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hy
  · rintro _ (rfl | rfl)
    · exact heckeT2_x2 ℚ
    · exact heckeT2_x3 ℚ
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, smul_add]
  · intro r a _ ha
    rw [_root_.map_smul, ha, smul_comm]

/-- **Action of `T₂` on the `±`-eigenspaces of `𝕊₂(Γ₀(11); ℚ)`**:
`T₂` preserves both `𝕊₂^+(Γ₀(11); ℚ)` and `𝕊₂^-(Γ₀(11); ℚ)` and acts as `-2` on each. -/
theorem witness_heckeT2_cuspidalPlus_minus_gamma0_eleven :
    (∀ y ∈ cuspidalModularSymbolsPlus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0,
      heckeTSymbolGamma0 ℚ 0 11 2 y ∈
          cuspidalModularSymbolsPlus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
        heckeTSymbolGamma0 ℚ 0 11 2 y = (-2 : ℚ) • y) ∧
    (∀ y ∈ cuspidalModularSymbolsMinus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0,
      heckeTSymbolGamma0 ℚ 0 11 2 y ∈
          cuspidalModularSymbolsMinus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
        heckeTSymbolGamma0 ℚ 0 11 2 y = (-2 : ℚ) • y) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hyc : y ∈ CuspidalModularSymbols ℚ (Gamma0 11) 0 :=
      ((mem_cuspidalModularSymbolsPlus_iff _).mp hy).1
    have ht := witness_heckeT2_cuspidal_gamma0_eleven y hyc
    rw [ht]
    exact ⟨Submodule.smul_mem _ _ hy, rfl⟩
  · have hyc : y ∈ CuspidalModularSymbols ℚ (Gamma0 11) 0 :=
      ((mem_cuspidalModularSymbolsMinus_iff _).mp hy).1
    have ht := witness_heckeT2_cuspidal_gamma0_eleven y hyc
    rw [ht]
    exact ⟨Submodule.smul_mem _ _ hy, rfl⟩

section LocalizationTwoMap

private noncomputable def loc2ToRat : Localization.Away (2 : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom ℚ) (by norm_num : IsUnit ((2 : ℤ) : ℚ))

private lemma loc2ToRat_injective : Function.Injective loc2ToRat :=
  IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers (2 : ℤ))
    (Localization.Away (2 : ℤ)) loc2ToRat
    fun a ha ↦ by
      dsimp only [loc2ToRat] at ha
      rw [IsLocalization.Away.lift_eq, Int.coe_castRingHom, Int.cast_eq_zero] at ha
      rw [ha, map_zero]

private noncomputable def divisorLocToRat :
    (Localization.Away (2 : ℤ))[OnePoint ℚ] →+ ℚ[OnePoint ℚ] :=
  let toF := (MonoidAlgebra.coeffAddEquiv :
    (Localization.Away (2 : ℤ))[OnePoint ℚ] ≃+
      (OnePoint ℚ →₀ Localization.Away (2 : ℤ))).toAddMonoidHom
  let ofF := (MonoidAlgebra.coeffAddEquiv :
    ℚ[OnePoint ℚ] ≃+ (OnePoint ℚ →₀ ℚ)).symm.toAddMonoidHom
  ofF.comp ((Finsupp.mapRange.addMonoidHom loc2ToRat.toAddMonoidHom).comp toF)

private lemma divisorLocToRat_single (α : OnePoint ℚ) (r : Localization.Away (2 : ℤ)) :
    divisorLocToRat (MonoidAlgebra.single α r) = MonoidAlgebra.single α (loc2ToRat r) := by
  dsimp only [divisorLocToRat]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  apply MonoidAlgebra.ext
  ext β
  simp [MonoidAlgebra.coeffAddEquiv]

private lemma divisorLocToRat_smul (r : Localization.Away (2 : ℤ))
    (D : (Localization.Away (2 : ℤ))[OnePoint ℚ]) :
    divisorLocToRat (r • D) = loc2ToRat r • divisorLocToRat D := by
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  | single α d =>
    rw [MonoidAlgebra.smul_single, divisorLocToRat_single, smul_eq_mul, map_mul,
      divisorLocToRat_single, MonoidAlgebra.smul_single, smul_eq_mul]

private lemma degree_divisorLocToRat (D : (Localization.Away (2 : ℤ))[OnePoint ℚ]) :
    degree ℚ (divisorLocToRat D) = loc2ToRat (degree (Localization.Away (2 : ℤ)) D) := by
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single _ _ => rw [divisorLocToRat_single, degree_single, degree_single]

private noncomputable def degreeZeroLocToRat (D : degreeZero (Localization.Away (2 : ℤ))) :
    degreeZero ℚ :=
  ⟨divisorLocToRat D.1, by
    rw [mem_degreeZero_iff, degree_divisorLocToRat,
      (mem_degreeZero_iff (R := Localization.Away (2 : ℤ))).mp D.2, map_zero]⟩

private lemma degreeZeroLocToRat_add (D₁ D₂ : degreeZero (Localization.Away (2 : ℤ))) :
    degreeZeroLocToRat (D₁ + D₂) = degreeZeroLocToRat D₁ + degreeZeroLocToRat D₂ :=
  Subtype.ext (map_add divisorLocToRat D₁.1 D₂.1)

private lemma degreeZeroLocToRat_smul (r : Localization.Away (2 : ℤ))
    (D : degreeZero (Localization.Away (2 : ℤ))) :
    degreeZeroLocToRat (r • D) = loc2ToRat r • degreeZeroLocToRat D :=
  Subtype.ext (divisorLocToRat_smul r D.1)

private lemma divisorLocToRat_divisorRep (g : SL(2, ℤ))
    (D : (Localization.Away (2 : ℤ))[OnePoint ℚ]) :
    divisorLocToRat (divisorRep (Localization.Away (2 : ℤ)) g D) =
      divisorRep ℚ g (divisorLocToRat D) := by
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single _ _ => simp only [divisorRep_single, divisorLocToRat_single]

private lemma degreeZeroLocToRat_equivariant (g : SL(2, ℤ))
    (D : degreeZero (Localization.Away (2 : ℤ))) :
    degreeZeroLocToRat (degreeZeroRep (Localization.Away (2 : ℤ)) g D) =
      degreeZeroRep ℚ g (degreeZeroLocToRat D) := Subtype.ext <| by
  change divisorLocToRat (degreeZeroRep (Localization.Away (2 : ℤ)) g D :
      (Localization.Away (2 : ℤ))[OnePoint ℚ]) =
    (degreeZeroRep ℚ g (degreeZeroLocToRat D) : ℚ[OnePoint ℚ])
  rw [coe_degreeZeroRep_apply, coe_degreeZeroRep_apply]
  exact divisorLocToRat_divisorRep g D.1

private noncomputable def binaryFormLocToRat
    (P : homogeneousSubmodule (Fin 2) (Localization.Away (2 : ℤ)) 0) :
    homogeneousSubmodule (Fin 2) ℚ 0 :=
  mapHomogeneousSubmodule loc2ToRat 0 P

private lemma binaryFormLocToRat_add
    (P₁ P₂ : homogeneousSubmodule (Fin 2) (Localization.Away (2 : ℤ)) 0) :
    binaryFormLocToRat (P₁ + P₂) = binaryFormLocToRat P₁ + binaryFormLocToRat P₂ :=
  (mapHomogeneousSubmodule loc2ToRat 0).map_add P₁ P₂

private lemma binaryFormLocToRat_smul (r : Localization.Away (2 : ℤ))
    (P : homogeneousSubmodule (Fin 2) (Localization.Away (2 : ℤ)) 0) :
    binaryFormLocToRat (r • P) = loc2ToRat r • binaryFormLocToRat P := by
  apply Subtype.ext
  simp [binaryFormLocToRat, coe_mapHomogeneousSubmodule_apply, Algebra.smul_def]

private lemma binaryFormLocToRat_equivariant (γ : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) (Localization.Away (2 : ℤ)) 0) :
    binaryFormLocToRat (binaryFormSLRep (Localization.Away (2 : ℤ)) 0 γ P) =
      binaryFormSLRep ℚ 0 γ (binaryFormLocToRat P) := by
  dsimp only [binaryFormLocToRat]
  rw [binaryFormSLRep_apply, binaryFormSLRep_apply, mapHomogeneousSubmodule_binaryFormRep]

private noncomputable def modularSymbolsLocToRatAux :
    { f : ModularSymbols (Localization.Away (2 : ℤ)) (Gamma0 11) 0 →+
        ModularSymbols ℚ (Gamma0 11) 0 //
      (∀ r x, f (r • x) = loc2ToRat r • f x) ∧
      (∀ (D : degreeZero (Localization.Away (2 : ℤ)))
        (P : homogeneousSubmodule (Fin 2) (Localization.Away (2 : ℤ)) 0),
        f (Coinvariants.mk ((symbolRep (Localization.Away (2 : ℤ)) 0).comp (Gamma0 11).subtype)
          (D ⊗ₜ P)) =
          Coinvariants.mk ((symbolRep ℚ 0).comp (Gamma0 11).subtype)
            (degreeZeroLocToRat D ⊗ₜ[ℚ] binaryFormLocToRat P)) } := by
  let _ : Module (Localization.Away (2 : ℤ)) (ModularSymbols ℚ (Gamma0 11) 0) :=
    Module.compHom (ModularSymbols ℚ (Gamma0 11) 0) loc2ToRat
  let q := Coinvariants.mk ((symbolRep ℚ 0).comp (Gamma0 11).subtype)
  let liftF : degreeZero (Localization.Away (2 : ℤ)) ⊗[Localization.Away (2 : ℤ)]
      homogeneousSubmodule (Fin 2) (Localization.Away (2 : ℤ)) 0 →ₗ[Localization.Away (2 : ℤ)]
      ModularSymbols ℚ (Gamma0 11) 0 :=
    TensorProduct.lift (LinearMap.mk₂ (Localization.Away (2 : ℤ))
      (fun D P ↦ q (degreeZeroLocToRat D ⊗ₜ[ℚ] binaryFormLocToRat P))
      (fun D₁ D₂ P ↦ by
        rw [degreeZeroLocToRat_add, TensorProduct.add_tmul, map_add])
      (fun r D P ↦ by
        rw [degreeZeroLocToRat_smul, ← TensorProduct.smul_tmul', q.map_smul]
        rfl)
      (fun D P₁ P₂ ↦ by
        rw [binaryFormLocToRat_add, TensorProduct.tmul_add, map_add])
      (fun r D P ↦ by
        rw [binaryFormLocToRat_smul, TensorProduct.tmul_smul, q.map_smul]
        rfl))
  let hom := Coinvariants.lift ((symbolRep (Localization.Away (2 : ℤ)) 0).comp (Gamma0 11).subtype)
    liftF fun γ ↦ by
      refine TensorProduct.ext' fun D P ↦ ?_
      have heq := Coinvariants.mk_self_apply ((symbolRep ℚ 0).comp (Gamma0 11).subtype) γ
        (degreeZeroLocToRat D ⊗ₜ[ℚ] binaryFormLocToRat P)
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, symbolRep_tmul,
        liftF, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at heq ⊢
      rw [degreeZeroLocToRat_equivariant, binaryFormLocToRat_equivariant]
      exact heq
  refine ⟨hom.toAddMonoidHom, fun r x ↦ hom.map_smul r x, fun D P ↦ ?_⟩
  simp [hom, liftF, q]

private noncomputable def modularSymbolsLocToRat :
    ModularSymbols (Localization.Away (2 : ℤ)) (Gamma0 11) 0 →+
      ModularSymbols ℚ (Gamma0 11) 0 :=
  modularSymbolsLocToRatAux.1

private lemma modularSymbolsLocToRat_smul (r : Localization.Away (2 : ℤ))
    (x : ModularSymbols (Localization.Away (2 : ℤ)) (Gamma0 11) 0) :
    modularSymbolsLocToRat (r • x) = loc2ToRat r • modularSymbolsLocToRat x :=
  modularSymbolsLocToRatAux.2.1 r x

private lemma modularSymbolsLocToRat_maninSymbol (g : SL(2, ℤ)) :
    modularSymbolsLocToRat
        (maninSymbol (Gamma0 11) g (oneFin12 (Localization.Away (2 : ℤ)))) =
      maninSymbol (Gamma0 11) g (oneFin12 ℚ) := by
  rw [maninSymbol_apply, maninSymbol_apply, symbol_apply, symbol_apply]
  change modularSymbolsLocToRat
      (Coinvariants.mk ((symbolRep (Localization.Away (2 : ℤ)) 0).comp (Gamma0 11).subtype)
        (⟨MonoidAlgebra.single (mapGL ℚ g • ∞) 1 -
          MonoidAlgebra.single (mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ)) 1, _⟩ ⊗ₜ
          oneFin12 (Localization.Away (2 : ℤ)))) = _
  rw [modularSymbolsLocToRat, modularSymbolsLocToRatAux.2.2]
  congr 1
  congr 1
  · apply Subtype.ext
    change divisorLocToRat (MonoidAlgebra.single (mapGL ℚ g • ∞) 1 -
        MonoidAlgebra.single (mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ)) 1) =
      MonoidAlgebra.single (mapGL ℚ g • ∞) 1 -
        MonoidAlgebra.single (mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ)) 1
    simp [map_sub, divisorLocToRat_single]
  · apply (homogeneousSubmoduleZeroEquiv ℚ).injective
    simp [binaryFormLocToRat, homogeneousSubmoduleZeroEquiv_apply,
      coe_mapHomogeneousSubmodule_apply,
      homogeneousSubmoduleZeroEquiv_symm_apply, oneFin12_apply]

end LocalizationTwoMap

private lemma cuspOrbitMk_zero_ne_infty_gamma0_eleven :
    cuspOrbitMk (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ≠ cuspOrbitMk (Gamma0 11) ∞ := by
  intro heq
  apply witness_boundaryMap_gamma0_eleven_nontrivial
  rw [boundaryMap_symbol]
  have h00 : boundaryCusp (Gamma0 11) ((0 : ℚ) : OnePoint ℚ)
        ((homogeneousSubmoduleZeroEquiv ℚ).symm 1) =
      boundaryCusp (Gamma0 11) ∞ ((homogeneousSubmoduleZeroEquiv ℚ).symm 1) := by
    apply (boundarySymbolsZeroEquiv ℚ (Gamma0 11)).injective
    simp [boundarySymbolsZeroEquiv_boundaryCusp, heq]
  rw [h00, sub_self]

private lemma loc2_cuspidal_coords
    (y : ModularSymbols (Localization.Away (2 : ℤ)) (Gamma0 11) 0)
    (hy : y ∈ CuspidalModularSymbols (Localization.Away (2 : ℤ)) (Gamma0 11) 0) :
    ∃ c₁ c₂ : Localization.Away (2 : ℤ),
      y = c₁ • maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ))) +
        c₂ • maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 (Localization.Away (2 : ℤ))) := by
  let R₂ := Localization.Away (2 : ℤ)
  have hmem : y ∈ Submodule.span R₂
      {maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R₂),
       maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R₂),
       maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R₂)} := by
    rw [span_manin_eleven_eq_top R₂]; trivial
  rw [Submodule.mem_span_insert] at hmem
  obtain ⟨c₀, z, hz, hyz⟩ := hmem
  rw [Submodule.mem_span_pair] at hz
  obtain ⟨c₁, c₂, rfl⟩ := hz
  have hyb : boundaryMap R₂ (Gamma0 11) 0 y = 0 := mem_cuspidalModularSymbols_iff.mp hy
  have hx2b : boundaryMap R₂ (Gamma0 11) 0
      (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R₂)) = 0 :=
    mem_cuspidalModularSymbols_iff.mp (cosetRep11_mem_cuspidal 2 (by decide) (by decide))
  have hx3b : boundaryMap R₂ (Gamma0 11) 0
      (maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R₂)) = 0 :=
    mem_cuspidalModularSymbols_iff.mp (cosetRep11_mem_cuspidal 3 (by decide) (by decide))
  have hb0 : c₀ • boundaryMap R₂ (Gamma0 11) 0
      (maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 R₂)) = 0 := by
    rw [hyz, map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, hx2b, hx3b,
      smul_zero, smul_zero, add_zero, add_zero] at hyb
    exact hyb
  have heq := congrArg (boundarySymbolsZeroEquiv R₂ (Gamma0 11)) hb0
  rw [_root_.map_smul, map_zero, maninSymbol_apply, cosetRep11_zero, mapGL_S_smul_infty,
    mapGL_S_smul_zero, boundaryMap_symbol, map_sub, boundarySymbolsZeroEquiv_boundaryCusp,
    boundarySymbolsZeroEquiv_boundaryCusp, homogeneousSubmoduleZeroEquiv_oneFin12] at heq
  have heval := congrFun (congrArg DFunLike.coe heq) (cuspOrbitMk (Gamma0 11) ∞)
  simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply,
    Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at heval
  rw [Finsupp.single_eq_of_ne cuspOrbitMk_zero_ne_infty_gamma0_eleven.symm,
    Finsupp.single_eq_same, zero_sub, mul_neg, mul_one, neg_eq_zero] at heval
  rw [hyz, heval, zero_smul, zero_add]
  exact ⟨c₁, c₂, rfl⟩

private lemma loc2_x2_mem_cuspidalPlus :
    maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ))) ∈
      cuspidalModularSymbolsPlus (Localization.Away (2 : ℤ)) (Gamma0 11)
        (fun _ ↦ gamma0_conjJ_mem 11) 0 :=
  (mem_cuspidalModularSymbolsPlus_iff _).mpr
    ⟨cosetRep11_mem_cuspidal 2 (by decide) (by decide), star_x2⟩

private lemma loc2_x2_ne_zero :
    maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ))) ≠ 0 := by
  intro h0
  apply x2_ne_zero_rat
  have hmap := congrArg modularSymbolsLocToRat h0
  rwa [modularSymbolsLocToRat_maninSymbol, map_zero] at hmap

private lemma loc2_um_mem_cuspidalMinus :
    maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ))) -
        (2 : Localization.Away (2 : ℤ)) •
          maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 (Localization.Away (2 : ℤ))) ∈
      cuspidalModularSymbolsMinus (Localization.Away (2 : ℤ)) (Gamma0 11)
        (fun _ ↦ gamma0_conjJ_mem 11) 0 := by
  refine (mem_cuspidalModularSymbolsMinus_iff _).mpr ⟨Submodule.sub_mem _
    (cosetRep11_mem_cuspidal 2 (by decide) (by decide))
    (Submodule.smul_mem _ _ (cosetRep11_mem_cuspidal 3 (by decide) (by decide))), ?_⟩
  let S := starInvolution (Localization.Away (2 : ℤ)) (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0
  change S _ = -(_ - _)
  rw [map_sub, S.map_smul, star_x2, star_x3, smul_sub, two_smul]
  abel

private lemma loc2_um_ne_zero :
    maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ))) -
        (2 : Localization.Away (2 : ℤ)) •
          maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 (Localization.Away (2 : ℤ))) ≠ 0 := by
  intro h0
  apply x2_sub_two_x3_ne_zero_rat
  have hmap := congrArg modularSymbolsLocToRat h0
  rw [map_sub, modularSymbolsLocToRat_smul, modularSymbolsLocToRat_maninSymbol,
    modularSymbolsLocToRat_maninSymbol, map_zero] at hmap
  simpa [loc2ToRat, map_ofNat] using hmap

private lemma mod_plus_rel {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c₁ c₂ : R) (x₂ x₃ : M) :
    c₂ • x₂ + (-(2 * c₂)) • x₃ =
      (c₁ • x₂ + c₂ • (x₂ - x₃)) - (c₁ • x₂ + c₂ • x₃) := by
  module

private lemma mod_minus_rel {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c₁ c₂ : R) (x₂ x₃ : M) :
    (2 * c₁ + c₂) • x₂ = (c₁ • x₂ + c₂ • (x₂ - x₃)) + (c₁ • x₂ + c₂ • x₃) := by
  module

private lemma mod_minus_combo {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {c₁ c₂ : R} (hc : 2 * c₁ + c₂ = 0) (x₂ x₃ : M) :
    c₁ • x₂ + c₂ • x₃ = c₁ • (x₂ - (2 : R) • x₃) := by
  have hc' : c₂ = -(2 * c₁) := eq_neg_of_add_eq_zero_right hc
  subst hc'
  module

private lemma loc2_eq_zero_of_smul_x2_add_smul_x3 {a b : Localization.Away (2 : ℤ)}
    (h : a • maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ))) +
         b • maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 (Localization.Away (2 : ℤ))) = 0) :
    a = 0 ∧ b = 0 := by
  have hrat := congrArg modularSymbolsLocToRat h
  rw [map_add, modularSymbolsLocToRat_smul, modularSymbolsLocToRat_smul,
    modularSymbolsLocToRat_maninSymbol, modularSymbolsLocToRat_maninSymbol, map_zero] at hrat
  have hlin := Fintype.linearIndependent_iff.mp linearIndependent_x0_x2_x3
    ![0, loc2ToRat a, loc2ToRat b]
  have hcomb : ∑ i : Fin 3, ![0, loc2ToRat a, loc2ToRat b] i • ![
      maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ),
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
      maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)] i = 0 := by
    rw [Fin.sum_univ_three]
    change (0 : ℚ) • _ + loc2ToRat a • _ + loc2ToRat b • _ = 0
    rw [zero_smul, zero_add]
    exact hrat
  exact ⟨loc2ToRat_injective ((hlin hcomb 1).trans (map_zero loc2ToRat).symm),
    loc2ToRat_injective ((hlin hcomb 2).trans (map_zero loc2ToRat).symm)⟩

private lemma loc2_span_x2_eq_cuspidalPlus :
    Submodule.span (Localization.Away (2 : ℤ))
        {maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ)))} =
      cuspidalModularSymbolsPlus (Localization.Away (2 : ℤ)) (Gamma0 11)
        (fun _ ↦ gamma0_conjJ_mem 11) 0 := by
  refine le_antisymm
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr loc2_x2_mem_cuspidalPlus)) ?_
  intro y hy
  obtain ⟨hyc, hstar⟩ := (mem_cuspidalModularSymbolsPlus_iff _).mp hy
  obtain ⟨c₁, c₂, hy_eq⟩ := loc2_cuspidal_coords y hyc
  let S := starInvolution (Localization.Away (2 : ℤ)) (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0
  let x2L := maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ)))
  let x3L := maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 (Localization.Away (2 : ℤ)))
  have hS : S y = c₁ • x2L + c₂ • (x2L - x3L) := by
    rw [hy_eq, map_add, S.map_smul, S.map_smul]
    exact congrArg₂ (fun a b ↦ c₁ • a + c₂ • b) star_x2 star_x3
  have hrel : c₂ • x2L + (-(2 * c₂)) • x3L = 0 := by
    rw [mod_plus_rel c₁ c₂ x2L x3L, ← hS, ← hy_eq, hstar, sub_self]
  have hc2 : c₂ = 0 := (loc2_eq_zero_of_smul_x2_add_smul_x3 hrel).1
  rw [hy_eq, hc2, zero_smul, add_zero]
  exact Submodule.smul_mem _ c₁ (Submodule.subset_span rfl)

private lemma loc2_span_um_eq_cuspidalMinus :
    Submodule.span (Localization.Away (2 : ℤ))
        {maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ))) -
          (2 : Localization.Away (2 : ℤ)) •
            maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 (Localization.Away (2 : ℤ)))} =
      cuspidalModularSymbolsMinus (Localization.Away (2 : ℤ)) (Gamma0 11)
        (fun _ ↦ gamma0_conjJ_mem 11) 0 := by
  refine le_antisymm
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr loc2_um_mem_cuspidalMinus)) ?_
  intro y hy
  obtain ⟨hyc, hstar⟩ := (mem_cuspidalModularSymbolsMinus_iff _).mp hy
  obtain ⟨c₁, c₂, hy_eq⟩ := loc2_cuspidal_coords y hyc
  let S := starInvolution (Localization.Away (2 : ℤ)) (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0
  let x2L := maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ)))
  let x3L := maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 (Localization.Away (2 : ℤ)))
  have hS : S y = c₁ • x2L + c₂ • (x2L - x3L) := by
    rw [hy_eq, map_add, S.map_smul, S.map_smul]
    exact congrArg₂ (fun a b ↦ c₁ • a + c₂ • b) star_x2 star_x3
  have hrel : (2 * c₁ + c₂) • x2L + (0 : Localization.Away (2 : ℤ)) • x3L = 0 := by
    rw [zero_smul, add_zero, mod_minus_rel c₁ c₂ x2L x3L, ← hS, ← hy_eq, hstar, neg_add_cancel]
  have hsum : 2 * c₁ + c₂ = 0 := (loc2_eq_zero_of_smul_x2_add_smul_x3 hrel).1
  have hy_um : y = c₁ • (x2L - (2 : Localization.Away (2 : ℤ)) • x3L) :=
    hy_eq.trans (mod_minus_combo hsum x2L x3L)
  rw [hy_um]
  exact Submodule.smul_mem _ c₁ (Submodule.subset_span rfl)

/-- **Explicit `±`-eigenspace generators and `T₂ = -2` action at level `11`**:
over `ℚ`, `x₂` generates `𝕊₂^+(Γ₀(11); ℚ)` and `x₂ - 2 • x₃` generates `𝕊₂^-(Γ₀(11); ℚ)`, each
nonzero and satisfying `T₂ y = (-2) • y`; the analogous generation, nontriviality, and `T₂ = -2`
eigenvalue relations hold over `ℤ[1/2]` (`Localization.Away (2 : ℤ)`). -/
theorem witness_cuspidalPlus_minus_generators_T2_gamma0_eleven :
    let x2Q := maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ)
    let x3Q := maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)
    let umQ := x2Q - (2 : ℚ) • x3Q
    let R₂ := Localization.Away (2 : ℤ)
    let x2L := maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 R₂)
    let x3L := maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 R₂)
    let umL := x2L - (2 : R₂) • x3L
    (x2Q ∈ cuspidalModularSymbolsPlus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
      x2Q ≠ 0 ∧
      Submodule.span ℚ {x2Q} =
        cuspidalModularSymbolsPlus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
      heckeTSymbolGamma0 ℚ 0 11 2 x2Q = (-2 : ℚ) • x2Q) ∧
    (umQ ∈ cuspidalModularSymbolsMinus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
      umQ ≠ 0 ∧
      Submodule.span ℚ {umQ} =
        cuspidalModularSymbolsMinus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
      heckeTSymbolGamma0 ℚ 0 11 2 umQ = (-2 : ℚ) • umQ) ∧
    (x2L ∈ cuspidalModularSymbolsPlus R₂ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
      x2L ≠ 0 ∧
      Submodule.span R₂ {x2L} =
        cuspidalModularSymbolsPlus R₂ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
      heckeTSymbolGamma0 R₂ 0 11 2 x2L = (-2 : R₂) • x2L) ∧
    (umL ∈ cuspidalModularSymbolsMinus R₂ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
      umL ≠ 0 ∧
      Submodule.span R₂ {umL} =
        cuspidalModularSymbolsMinus R₂ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 ∧
      heckeTSymbolGamma0 R₂ 0 11 2 umL = (-2 : R₂) • umL) := by
  intro x2Q x3Q umQ R₂ x2L x3L umL
  have hspanPQ : Submodule.span ℚ {x2Q} =
      cuspidalModularSymbolsPlus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x2_mem_cuspidalPlus_rat)) ?_
    rw [finrank_span_singleton x2_ne_zero_rat, witness_finrank_cuspidalPlus_minus_gamma0_eleven.1]
  have hspanMQ : Submodule.span ℚ {umQ} =
      cuspidalModularSymbolsMinus ℚ (Gamma0 11) (fun _ ↦ gamma0_conjJ_mem 11) 0 := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x2_sub_two_x3_mem_cuspidalMinus_rat)) ?_
    rw [finrank_span_singleton x2_sub_two_x3_ne_zero_rat,
      witness_finrank_cuspidalPlus_minus_gamma0_eleven.2]
  have hT2_umQ : heckeTSymbolGamma0 ℚ 0 11 2 umQ = (-2 : ℚ) • umQ :=
    witness_heckeT2_cuspidal_gamma0_eleven umQ
      ((mem_cuspidalModularSymbolsMinus_iff _).mp x2_sub_two_x3_mem_cuspidalMinus_rat).1
  have hT2_umL : heckeTSymbolGamma0 (Localization.Away (2 : ℤ)) 0 11 2
        (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ))) -
          (2 : Localization.Away (2 : ℤ)) •
            maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 (Localization.Away (2 : ℤ)))) =
      (-2 : Localization.Away (2 : ℤ)) •
        (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 (Localization.Away (2 : ℤ))) -
          (2 : Localization.Away (2 : ℤ)) •
            maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 (Localization.Away (2 : ℤ)))) := by
    rw [map_sub, _root_.map_smul, heckeT2_x2, heckeT2_x3, smul_sub, smul_smul, smul_smul,
      mul_comm (2 : Localization.Away (2 : ℤ)) (-2 : Localization.Away (2 : ℤ))]
  refine ⟨⟨x2_mem_cuspidalPlus_rat, x2_ne_zero_rat, hspanPQ, heckeT2_x2 ℚ⟩,
    ⟨x2_sub_two_x3_mem_cuspidalMinus_rat, x2_sub_two_x3_ne_zero_rat, hspanMQ, hT2_umQ⟩, ?_⟩
  dsimp only [R₂, x2L, x3L, umL]
  exact ⟨⟨loc2_x2_mem_cuspidalPlus, loc2_x2_ne_zero, loc2_span_x2_eq_cuspidalPlus, heckeT2_x2 _⟩,
    ⟨loc2_um_mem_cuspidalMinus, loc2_um_ne_zero, loc2_span_um_eq_cuspidalMinus, hT2_umL⟩⟩

/-- **Integral `T₂`-eigenclass for `{0, ∞}` at level `11`**:
in `𝕄₂(Γ₀(11); ℤ)`, letting `x₀ = {0, ∞}` and `x₂ = {0, -1/2} ∈ 𝕊₂(Γ₀(11); ℤ)`, the difference
`5 • x₀ - x₂` is a `T₂`-eigenvector with eigenvalue `3`. -/
theorem witness_maninSymbol_gamma0_eleven_five_x0_sub_x2 :
    maninSymbol (Gamma0 11) (S : SL(2, ℤ)) ((homogeneousSubmoduleZeroEquiv ℤ).symm 1) =
        symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ∞
          ((homogeneousSubmoduleZeroEquiv ℤ).symm 1) ∧
      maninSymbol (Gamma0 11) (⟨!![0, -1; 1, 2], by simp⟩ : SL(2, ℤ))
          ((homogeneousSubmoduleZeroEquiv ℤ).symm 1) ∈
        CuspidalModularSymbols ℤ (Gamma0 11) 0 ∧
      heckeTSymbolGamma0 ℤ 0 11 2
          ((5 : ℤ) • maninSymbol (Gamma0 11) (S : SL(2, ℤ))
              ((homogeneousSubmoduleZeroEquiv ℤ).symm 1) -
            maninSymbol (Gamma0 11) (⟨!![0, -1; 1, 2], by simp⟩ : SL(2, ℤ))
              ((homogeneousSubmoduleZeroEquiv ℤ).symm 1)) =
        (3 : ℤ) • ((5 : ℤ) • maninSymbol (Gamma0 11) (S : SL(2, ℤ))
            ((homogeneousSubmoduleZeroEquiv ℤ).symm 1) -
          maninSymbol (Gamma0 11) (⟨!![0, -1; 1, 2], by simp⟩ : SL(2, ℤ))
            ((homogeneousSubmoduleZeroEquiv ℤ).symm 1)) := by
  have hx0 : (S : SL(2, ℤ)) = cosetRep11 0 := cosetRep11_zero.symm
  have hx2 : (⟨!![0, -1; 1, 2], by simp⟩ : SL(2, ℤ)) = cosetRep11 2 := by
    rw [cosetRep11_lt 2 (by decide)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [maninSymbol_apply, mapGL_S_smul_infty, mapGL_S_smul_zero]
  · rw [← oneFin12_apply, hx2]
    exact cosetRep11_mem_cuspidal (R := ℤ) 2 (by decide) (by decide)
  · rw [← oneFin12_apply, hx0, hx2, map_sub, _root_.map_zsmul, heckeT2_x0, heckeT2_x2]
    module

/-- **Level-11 Hecke multiplicativity and commutativity witness**:
`T₂ T₃ = T₆` and `T₂, T₃` commute on `𝕄₂(Γ₀(11); ℤ)`. -/
theorem witness_gamma0_eleven_T2_T3_eq_T6 :
    heckeTSymbolGamma0 ℤ 0 11 2 * heckeTSymbolGamma0 ℤ 0 11 3 =
        heckeTSymbolGamma0 ℤ 0 11 6 ∧
      Commute (heckeTSymbolGamma0 ℤ 0 11 2) (heckeTSymbolGamma0 ℤ 0 11 3) :=
  ⟨(heckeTSymbolGamma0_mul_of_coprime (by decide : Nat.Coprime 2 3)).symm,
    commute_heckeTSymbolGamma0 2 3⟩

end HeckeT2Witnesses

end ModularForm.ModularSymbols
