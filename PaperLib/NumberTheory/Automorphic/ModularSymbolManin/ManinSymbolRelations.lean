/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Manin Symbol Presentation, `SL(2, ℤ)` Generators, and Continued-Fraction Decomposition

This module develops the textbook theory of formal modular symbols, Manin's two-term and
three-term relations, continued-fraction unimodular decomposition, and the projective line
`ℙ¹(ℤ / Nℤ)` right-coset indexing for `Γ₀(N)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Projective line `ℙ¹(ℚ)` (`Cusp`) and Möbius actions**: realizes cusps as `OnePoint ℚ` with
   `cuspOfPair (a b : ℤ)` and reduced coordinates `(cuspNum c, cuspDen c)`, proving equivalence
   with coprime integer pairs modulo `±1` and compatibility with `GL(2, ℚ)` / `SL(2, ℤ)`.
2. **Formal modular symbols (`ModularSymbol`)**: constructs the universal abelian group generated
   by `{α, β}` modulo antisymmetry `{α, β} + {β, α} = 0` and the three-term Chasles relation
   `{α, β} + {β, γ} = {α, γ}`, proves equivalence with the Chasles-only presentation, establishes
   `ModularSymbol.lift`, and proves nondegeneracy.
3. **`SL(2, ℤ)` generators and Manin relations**: equips `ModularSymbol` with left `GL(2, ℚ)` and
   `SL(2, ℤ)` actions, proves `S ^ 2 = -1`, `U ^ 3 = 1`, `(-U) ^ 3 = -1`, `R ^ 3 = -1` (`R = S T`),
   proves `{S, T}` and `{S, U}` generate `SL(2, ℤ)` via Euclidean descent, and derives Manin's
   two-term (`{0, ∞} + S • {0, ∞} = 0`, `g • {0, ∞} + (g * S) • {0, ∞} = 0`) and three-term
   (`{0, ∞} + U • {0, ∞} + U ^ 2 • {0, ∞} = 0`,
   `g • {0, ∞} + (g * U) • {0, ∞} + (g * U ^ 2) • {0, ∞} = 0`) relations on unimodular symbols.
4. **Continued-fraction unimodular trick**: defines `euclidCF` and `cfMatrix`, proves the
   determinant law `p_k q_{k-1} - p_{k-1} q_k = (-1) ^ n`, expands every `{a / b, ∞}` as a finite
   sum of unimodular `SL(2, ℤ)`-translates of `{0, ∞}`, and proves `unimodularSpan_eq_top`.
5. **`ℙ¹(ℤ / Nℤ)` and `Γ₀(N)` Manin symbols**: constructs `ProjLineZMod N`, proves the right-coset
   bijection `Γ₀(N) \ SL(2, ℤ) ≃ ℙ¹(ℤ / Nℤ)`, computes `|ℙ¹(ℤ / pℤ)| = p + 1` for prime `p`,
   defines `ModularSymbolQuot Γ`, and proves Manin's relations and generation for `maninSymbol N`.
6. **Concrete realizations and sharp counterexamples**: closed 0-binder continued-fraction
   decompositions of `{3/7, ∞}`, `{5/13, ∞}`, `{8/21, ∞}`, explicit `S`/`U` torsion on
   `ℙ¹(ℤ / 7ℤ)` and `ℙ¹(ℤ / 11ℤ)`, and counterexamples for determinant, Chasles, and reversal.

## Main definitions

* `Cusp`, `cuspOfPair`, `cuspNum`, `cuspDen`, `sl2CuspAct`, `gl2IntMatrixToGL`, `ModularSymbol`,
  `modSym`, `ModularSymbol.lift`, `gl2End`, `sl2End`, `baseUnimodular`, `unimodularSymbol`,
  `matS`, `matT`, `matU`, `matR`, `euclidCF`, `cfStepMatrix`, `cfMatrix`, `cfUnimodularOfPrefix`,
  `cfUnimodularMatrices`, `unimodularSpan`, `ProjLinePair`, `ProjLineZMod`, `sl2ToProjLine`,
  `gamma0RightCosetEquivProjLine`, `ModularSymbolQuot`, `modSymQuot`, `maninSymbol`.

## Main results

* `cuspOfPair_eq_iff_of_isCoprime`, `gl2IntMatrix_smul_cuspOfPair`, `sl2CuspAct_cuspOfPair`,
  `modularSymbolRel_eq_closure_chasles`, `modSym_add_swap`, `modSym_chasles`,
  `modSym_ne_zero_of_ne`, `matS_sq`, `matU_cube`, `neg_matU_cube`, `matR_cube`,
  `closure_matS_matU_eq_top`, `manin_two_term`, `manin_three_term`, `manin_three_term_R`,
  `det_cfMatrix`, `cf_unimodular_sum_eq`, `manin_cf_unimodular_decomp`, `unimodularSpan_eq_top`,
  `sl2ToProjLine_eq_iff`, `sl2ToProjLine_surjective`, `card_projLineZMod_prime`,
  `maninSymbol_two_term`, `maninSymbol_three_term`, `maninSymbol_span_eq_top`.

## References

* Ju. I. Manin, *Parabolic points and zeta-functions of modular curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. **36** (1972), 19–66 (English transl.: Math. USSR-Izv. **6** (1972), 19–64).
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press
  (1997), Sections 2.1–2.2, ISBN 978-0-521-59820-0.
* W. A. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics **79**,
  American Mathematical Society (2007), Section 8.2, ISBN 978-0-8218-3960-7.

## Tags

modular symbols, Manin symbols, continued fractions, SL(2, Z), projective line, congruence subgroups
-/

public section

open Matrix OnePoint
open scoped MatrixGroups BigOperators

namespace PaperLib.NumberTheory.Automorphic.ModularSymbolManin

/-! ### 1. Projective Line `ℙ¹(ℚ)` (`Cusp`), Coprime Integer Pairs, and Möbius Actions -/

section ProjectiveLineQ

/-- The projective line `ℙ¹(ℚ) = ℚ ∪ {∞}` of rational cusps, realized as `OnePoint ℚ`. -/
abbrev Cusp : Type := OnePoint ℚ

/-- Computable Boolean equality test on `Cusp = OnePoint ℚ`. -/
@[expose] def cuspBeq : Cusp → Cusp → Bool
  | ∞, ∞ => true
  | (p : ℚ), (q : ℚ) => decide (p = q)
  | _, _ => false

theorem cuspBeq_eq_true_iff (a b : Cusp) : cuspBeq a b = true ↔ a = b := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp [cuspBeq]

/-- Rational cusp `[a : b] ∈ ℙ¹(ℚ)` determined by an integer pair `(a, b)`, mapping `(a, 0)` to
`∞` and `(a, b)` with `b ≠ 0` to `a / b`. -/
@[expose] def cuspOfPair (a b : ℤ) : Cusp :=
  if b = 0 then ∞ else (((a : ℚ) / (b : ℚ) : ℚ) : Cusp)

/-- Canonical reduced integer numerator of a cusp (`1` at `∞`, `q.num` at `q ∈ ℚ`). -/
@[expose] def cuspNum : Cusp → ℤ
  | ∞ => 1
  | (q : ℚ) => q.num

/-- Canonical reduced nonnegative integer denominator of a cusp (`0` at `∞`, `q.den` at `q ∈ ℚ`). -/
@[expose] def cuspDen : Cusp → ℤ
  | ∞ => 0
  | (q : ℚ) => (q.den : ℤ)

@[simp] theorem cuspOfPair_zero_right (a : ℤ) : cuspOfPair a 0 = ∞ := by simp [cuspOfPair]
theorem cuspOfPair_of_ne_zero {a b : ℤ} (hb : b ≠ 0) :
    cuspOfPair a b = (((a : ℚ) / (b : ℚ) : ℚ) : Cusp) := by simp [cuspOfPair, hb]
theorem cuspOfPair_one_zero : cuspOfPair 1 0 = ∞ := cuspOfPair_zero_right 1
@[simp] theorem cuspOfPair_zero_one : cuspOfPair 0 1 = ((0 : ℚ) : Cusp) := by simp [cuspOfPair]
@[simp] theorem cuspOfPair_neg (a b : ℤ) : cuspOfPair (-a) (-b) = cuspOfPair a b := by
  by_cases hb : b = 0
  · subst hb; simp [cuspOfPair]
  · simp [cuspOfPair, hb, neg_ne_zero.mpr hb, neg_div_neg_eq]
theorem cuspOfPair_mul_left {k a b : ℤ} (hk : k ≠ 0) :
    cuspOfPair (k * a) (k * b) = cuspOfPair a b := by
  by_cases hb : b = 0
  · subst hb; simp [cuspOfPair]
  · have hkQ : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
    simp only [cuspOfPair, hb, mul_ne_zero hk hb, ↓reduceIte, Int.cast_mul,
      mul_div_mul_left _ _ hkQ]
@[simp] theorem cuspNum_infty : cuspNum ∞ = 1 := rfl
@[simp] theorem cuspDen_infty : cuspDen ∞ = 0 := rfl
@[simp] theorem cuspNum_coe (q : ℚ) : cuspNum (q : Cusp) = q.num := rfl
@[simp] theorem cuspDen_coe (q : ℚ) : cuspDen (q : Cusp) = (q.den : ℤ) := rfl
/-- Every cusp is recovered from its canonical reduced pair `(cuspNum c, cuspDen c)`. -/
@[simp] theorem cuspOfPair_cuspNum_cuspDen (c : Cusp) :
    cuspOfPair (cuspNum c) (cuspDen c) = c := by
  induction c using OnePoint.rec with
  | infty => simp [cuspOfPair]
  | coe q =>
    simp only [cuspNum_coe, cuspDen_coe, cuspOfPair, Int.natCast_ne_zero.mpr q.den_nz, ↓reduceIte,
      Int.cast_natCast, Rat.num_div_den]
/-- The canonical pair `(cuspNum c, cuspDen c)` is coprime over `ℤ`. -/
theorem isCoprime_cuspNum_cuspDen (c : Cusp) : IsCoprime (cuspNum c) (cuspDen c) := by
  induction c using OnePoint.rec with
  | infty => exact isCoprime_one_left
  | coe q => exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using q.reduced)
/-- The canonical denominator `cuspDen c` is always nonnegative. -/
theorem cuspDen_nonneg (c : Cusp) : 0 ≤ cuspDen c := by
  induction c using OnePoint.rec with
  | infty => exact le_refl 0
  | coe q => exact Int.natCast_nonneg q.den

/-- Cross-multiplication criterion for equality of cusps represented by nonzero integer pairs. -/
theorem cuspOfPair_eq_iff_det_zero {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) (h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0) :
    cuspOfPair a₁ b₁ = cuspOfPair a₂ b₂ ↔ a₁ * b₂ = a₂ * b₁ := by
  by_cases hb₁ : b₁ = 0 <;> by_cases hb₂ : b₂ = 0
  · subst hb₁ hb₂; simp [cuspOfPair]
  · subst hb₁
    have ha₁ : a₁ ≠ 0 := h₁.resolve_right (not_not.mpr rfl)
    simp only [cuspOfPair, ↓reduceIte, hb₂, infty_ne_coe, false_iff, mul_zero]
    exact mul_ne_zero ha₁ hb₂
  · subst hb₂
    have ha₂ : a₂ ≠ 0 := h₂.resolve_right (not_not.mpr rfl)
    simp only [cuspOfPair, hb₁, ↓reduceIte, coe_ne_infty, false_iff, mul_zero]
    exact Ne.symm (mul_ne_zero ha₂ hb₁)
  · simp only [cuspOfPair, hb₁, hb₂, ↓reduceIte, OnePoint.coe_eq_coe]
    rw [div_eq_div_iff (Int.cast_ne_zero.mpr hb₁) (Int.cast_ne_zero.mpr hb₂)]
    exact_mod_cast Iff.rfl

/-- **Coprime-pair realization of `ℙ¹(ℚ)`**: two coprime integer pairs define the same cusp if and
only if they coincide up to a global sign `±1`. -/
theorem cuspOfPair_eq_iff_of_isCoprime {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : IsCoprime a₁ b₁) (h₂ : IsCoprime a₂ b₂) :
    cuspOfPair a₁ b₁ = cuspOfPair a₂ b₂ ↔
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = -a₂ ∧ b₁ = -b₂) := by
  have hnz : ∀ {x y : ℤ}, IsCoprime x y → x ≠ 0 ∨ y ≠ 0 := fun h ↦ by
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨u, v, huv⟩ := h; norm_num at huv
  rw [cuspOfPair_eq_iff_det_zero (hnz h₁) (hnz h₂)]
  constructor
  · intro hdet
    obtain ⟨u₁, v₁, huv₁⟩ := h₁; obtain ⟨u₂, v₂, huv₂⟩ := h₂
    set k : ℤ := u₂ * a₁ + v₂ * b₁; set l : ℤ := u₁ * a₂ + v₁ * b₂
    have ha₁ : a₁ = k * a₂ := by
      calc a₁ = a₁ * (u₂ * a₂ + v₂ * b₂) := by rw [huv₂, mul_one]
        _ = u₂ * a₁ * a₂ + v₂ * (a₁ * b₂) := by ring
        _ = u₂ * a₁ * a₂ + v₂ * (a₂ * b₁) := by rw [hdet]
        _ = k * a₂ := by dsimp only [k]; ring
    have hb₁ : b₁ = k * b₂ := by
      calc b₁ = b₁ * (u₂ * a₂ + v₂ * b₂) := by rw [huv₂, mul_one]
        _ = u₂ * (a₂ * b₁) + v₂ * b₁ * b₂ := by ring
        _ = u₂ * (a₁ * b₂) + v₂ * b₁ * b₂ := by rw [← hdet]
        _ = k * b₂ := by dsimp only [k]; ring
    have hkl : k * l = 1 := by
      calc k * l = u₁ * (k * a₂) + v₁ * (k * b₂) := by dsimp only [l]; ring
        _ = u₁ * a₁ + v₁ * b₁ := by rw [← ha₁, ← hb₁]
        _ = 1 := huv₁
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hkl with hk | hk
    · exact Or.inl ⟨by rw [ha₁, hk, one_mul], by rw [hb₁, hk, one_mul]⟩
    · exact Or.inr ⟨by rw [ha₁, hk, neg_one_mul], by rw [hb₁, hk, neg_one_mul]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- Embed an integer `2 × 2` matrix of nonzero determinant into `GL (Fin 2) ℚ`. -/
@[expose] noncomputable def gl2IntMatrixToGL (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0) :
    GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℚ).mapMatrix M) (by
    rw [← RingHom.map_det]; exact Int.cast_ne_zero.mpr hdet)

@[simp] theorem gl2IntMatrixToGL_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0)
    (i j : Fin 2) :
    (gl2IntMatrixToGL M hdet : Matrix (Fin 2) (Fin 2) ℚ) i j = (M i j : ℚ) := rfl

theorem gl2IntMatrixToGL_eq_mapGL (g : SL(2, ℤ)) :
    gl2IntMatrixToGL (g : Matrix (Fin 2) (Fin 2) ℤ) (by rw [g.prop]; exact one_ne_zero) =
      Matrix.SpecialLinearGroup.mapGL ℚ g := by ext i j; rfl

theorem gl2IntMatrixToGL_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    gl2IntMatrixToGL (M * N) (by rw [Matrix.det_mul]; exact mul_ne_zero hM hN) =
      gl2IntMatrixToGL M hM * gl2IntMatrixToGL N hN := by
  ext i j
  simp only [gl2IntMatrixToGL, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero, map_mul]

/-- Möbius action of an invertible integer matrix on a projective pair `cuspOfPair a b`. -/
theorem gl2IntMatrix_smul_cuspOfPair (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0)
    {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    gl2IntMatrixToGL M hdet • cuspOfPair a b =
      cuspOfPair (M 0 0 * a + M 0 1 * b) (M 1 0 * a + M 1 1 * b) := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr rfl)
    simp only [cuspOfPair_zero_right, mul_zero, add_zero, OnePoint.smul_infty_eq_ite]
    change (if (M 1 0 : ℚ) = 0 then ∞ else ((M 0 0 : ℚ) / (M 1 0 : ℚ) : Cusp)) =
      cuspOfPair (M 0 0 * a) (M 1 0 * a)
    by_cases h10 : M 1 0 = 0
    · simp [h10, cuspOfPair]
    · have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
      simp only [Int.cast_ne_zero.mpr h10, ↓reduceIte, cuspOfPair, mul_ne_zero h10 ha,
        Int.cast_mul, mul_div_mul_right _ _ haQ]
  · simp only [cuspOfPair_of_ne_zero hb, OnePoint.smul_some_eq_ite]
    change (if (M 1 0 : ℚ) * ((a : ℚ) / (b : ℚ)) + (M 1 1 : ℚ) = 0 then ∞
        else (((M 0 0 : ℚ) * ((a : ℚ) / (b : ℚ)) + (M 0 1 : ℚ)) /
          ((M 1 0 : ℚ) * ((a : ℚ) / (b : ℚ)) + (M 1 1 : ℚ)) : Cusp)) =
      cuspOfPair (M 0 0 * a + M 0 1 * b) (M 1 0 * a + M 1 1 * b)
    have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hden_eq : (M 1 0 : ℚ) * ((a : ℚ) / (b : ℚ)) + (M 1 1 : ℚ) =
        ((M 1 0 * a + M 1 1 * b : ℤ) : ℚ) / (b : ℚ) := by push_cast; field_simp
    have hnum_eq : (M 0 0 : ℚ) * ((a : ℚ) / (b : ℚ)) + (M 0 1 : ℚ) =
        ((M 0 0 * a + M 0 1 * b : ℤ) : ℚ) / (b : ℚ) := by push_cast; field_simp
    rw [hden_eq, hnum_eq]
    by_cases hbot : M 1 0 * a + M 1 1 * b = 0
    · simp [hbot, cuspOfPair]
    · have hdiv_ne : ((M 1 0 * a + M 1 1 * b : ℤ) : ℚ) / (b : ℚ) ≠ 0 :=
        div_ne_zero (Int.cast_ne_zero.mpr hbot) hbQ
      simp only [hdiv_ne, ↓reduceIte, cuspOfPair, hbot, div_div_div_cancel_right₀ hbQ]

/-- Left Möbius action of `SL(2, ℤ)` on `Cusp = ℙ¹(ℚ)`. -/
@[expose] noncomputable def sl2CuspAct (g : SL(2, ℤ)) (c : Cusp) : Cusp :=
  Matrix.SpecialLinearGroup.mapGL ℚ g • c
@[simp] theorem sl2CuspAct_one (c : Cusp) : sl2CuspAct 1 c = c := by simp [sl2CuspAct]
theorem sl2CuspAct_mul (g h : SL(2, ℤ)) (c : Cusp) :
    sl2CuspAct (g * h) c = sl2CuspAct g (sl2CuspAct h c) := by
  simp [sl2CuspAct, map_mul, mul_smul]
@[simp] theorem sl2CuspAct_neg (g : SL(2, ℤ)) (c : Cusp) :
    sl2CuspAct (-g) c = sl2CuspAct g c := by
  have h : Matrix.SpecialLinearGroup.mapGL ℚ (-g) = -(Matrix.SpecialLinearGroup.mapGL ℚ g) := by
    ext i j; simp
  simp [sl2CuspAct, h]
@[simp] theorem sl2CuspAct_inv_sl2CuspAct (g : SL(2, ℤ)) (c : Cusp) :
    sl2CuspAct g⁻¹ (sl2CuspAct g c) = c := by rw [← sl2CuspAct_mul, inv_mul_cancel, sl2CuspAct_one]
@[simp] theorem sl2CuspAct_sl2CuspAct_inv (g : SL(2, ℤ)) (c : Cusp) :
    sl2CuspAct g (sl2CuspAct g⁻¹ c) = c := by rw [← sl2CuspAct_mul, mul_inv_cancel, sl2CuspAct_one]
theorem sl2CuspAct_cuspOfPair (g : SL(2, ℤ)) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    sl2CuspAct g (cuspOfPair a b) =
      cuspOfPair (g 0 0 * a + g 0 1 * b) (g 1 0 * a + g 1 1 * b) := by
  have h := gl2IntMatrix_smul_cuspOfPair (g : Matrix (Fin 2) (Fin 2) ℤ)
    (by rw [g.prop]; exact one_ne_zero) hab
  rwa [gl2IntMatrixToGL_eq_mapGL] at h
theorem sl2CuspAct_infty (g : SL(2, ℤ)) : sl2CuspAct g ∞ = cuspOfPair (g 0 0) (g 1 0) := by
  simpa using sl2CuspAct_cuspOfPair g (a := 1) (b := 0) (Or.inl one_ne_zero)
theorem sl2CuspAct_zero (g : SL(2, ℤ)) :
    sl2CuspAct g ((0 : ℚ) : Cusp) = cuspOfPair (g 0 1) (g 1 1) := by
  simpa using sl2CuspAct_cuspOfPair g (a := 0) (b := 1) (Or.inr one_ne_zero)

end ProjectiveLineQ

/-! ### 2. Formal Modular Symbols `ModularSymbol` and Universal Property -/

section FormalModularSymbols

/-- Chasles three-term relation generators `{α, β} + {β, γ} - {α, γ}`. -/
@[expose] def chaslesRelSet : Set (FreeAbelianGroup (Cusp × Cusp)) :=
  { x | ∃ α β γ : Cusp,
      x = FreeAbelianGroup.of (α, β) + FreeAbelianGroup.of (β, γ) - FreeAbelianGroup.of (α, γ) }

/-- Antisymmetry two-term relation generators `{α, β} + {β, α}`. -/
@[expose] def antisymmRelSet : Set (FreeAbelianGroup (Cusp × Cusp)) :=
  { x | ∃ α β : Cusp, x = FreeAbelianGroup.of (α, β) + FreeAbelianGroup.of (β, α) }

/-- Subgroup of modular-symbol relations generated by both antisymmetry `{α, β} + {β, α} = 0`
and the three-term Chasles relation `{α, β} + {β, γ} = {α, γ}`. -/
@[expose] def modularSymbolRel : AddSubgroup (FreeAbelianGroup (Cusp × Cusp)) :=
  AddSubgroup.closure (antisymmRelSet ∪ chaslesRelSet)

/-- Antisymmetry follows from the three-term Chasles relation, so `modularSymbolRel` equals the
subgroup generated by `chaslesRelSet` alone. -/
theorem modularSymbolRel_eq_closure_chasles :
    modularSymbolRel = AddSubgroup.closure chaslesRelSet := by
  apply le_antisymm
  · rw [modularSymbolRel, AddSubgroup.closure_le]
    rintro x (⟨α, β, rfl⟩ | hx)
    · have hself : FreeAbelianGroup.of (α, α) ∈ AddSubgroup.closure chaslesRelSet := by
        simpa [add_sub_cancel_right] using
          AddSubgroup.subset_closure (show FreeAbelianGroup.of (α, α) +
            FreeAbelianGroup.of (α, α) - FreeAbelianGroup.of (α, α) ∈ chaslesRelSet from
              ⟨α, α, α, rfl⟩)
      have h3 : FreeAbelianGroup.of (α, β) + FreeAbelianGroup.of (β, α) -
          FreeAbelianGroup.of (α, α) ∈ AddSubgroup.closure chaslesRelSet :=
        AddSubgroup.subset_closure ⟨α, β, α, rfl⟩
      simpa [sub_add_cancel] using AddSubgroup.add_mem _ h3 hself
    · exact AddSubgroup.subset_closure hx
  · exact AddSubgroup.closure_mono Set.subset_union_right

/-- The universal abelian group `𝓜₂` of formal weight-`2` modular symbols `{α, β}` for
`α, β ∈ ℙ¹(ℚ)`, modulo antisymmetry and the three-term Chasles relation. -/
abbrev ModularSymbol : Type := FreeAbelianGroup (Cusp × Cusp) ⧸ modularSymbolRel
/-- Canonical modular symbol `{α, β}` in `ModularSymbol`. -/
@[expose] def modSym (α β : Cusp) : ModularSymbol :=
  QuotientAddGroup.mk' modularSymbolRel (FreeAbelianGroup.of (α, β))
/-- Antisymmetry relation `{α, β} + {β, α} = 0`. -/
theorem modSym_add_swap (α β : Cusp) : modSym α β + modSym β α = 0 := by
  rw [modSym, modSym, ← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl ⟨α, β, rfl⟩)
/-- Reversing the endpoints negates a modular symbol: `{β, α} = -{α, β}`. -/
theorem modSym_swap (α β : Cusp) : modSym β α = -modSym α β :=
  eq_neg_of_add_eq_zero_right (modSym_add_swap α β)
/-- Three-term Chasles path-additivity relation `{α, β} + {β, γ} = {α, γ}`. -/
theorem modSym_chasles (α β γ : Cusp) : modSym α β + modSym β γ = modSym α γ := by
  apply sub_eq_zero.mp
  rw [modSym, modSym, modSym, ← map_add, ← map_sub, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr ⟨α, β, γ, rfl⟩)
/-- Degenerate modular symbols vanish: `{α, α} = 0`. -/
@[simp] theorem modSym_self (α : Cusp) : modSym α α = 0 :=
  add_eq_right.mp (modSym_chasles α α α)
/-- Basepoint decomposition `{α, β} = {α, ∞} - {β, ∞}`. -/
theorem modSym_eq_sub_infty (α β : Cusp) : modSym α β = modSym α ∞ - modSym β ∞ := by
  rw [sub_eq_add_neg, ← modSym_swap, modSym_chasles]

/-- Induction principle on `ModularSymbol` via the generators `modSym α β`. -/
theorem ModularSymbol.induction_on {P : ModularSymbol → Prop} (x : ModularSymbol)
    (h0 : P 0) (hof : ∀ α β, P (modSym α β))
    (hneg : ∀ y, P y → P (-y)) (hadd : ∀ y z, P y → P z → P (y + z)) : P x := by
  refine QuotientAddGroup.induction_on x fun y ↦ ?_
  change P (QuotientAddGroup.mk' modularSymbolRel y)
  refine FreeAbelianGroup.induction_on y (by simpa using h0) (fun ⟨α, β⟩ ↦ hof α β)
    (fun ⟨α, β⟩ h ↦ by rw [map_neg]; exact hneg _ h)
    (fun u v hu hv ↦ by rw [map_add]; exact hadd _ _ hu hv)

/-- **Universal property of `ModularSymbol`**: every Chasles-additive map `f : Cusp → Cusp → A`
into an abelian group `A` descends uniquely to an `AddMonoidHom` `ModularSymbol →+ A`. -/
@[expose] def ModularSymbol.lift {A : Type*} [AddCommGroup A] (f : Cusp → Cusp → A)
    (hf : ∀ α β γ, f α β + f β γ = f α γ) : ModularSymbol →+ A :=
  QuotientAddGroup.lift modularSymbolRel (FreeAbelianGroup.lift (fun p : Cusp × Cusp ↦ f p.1 p.2))
    (by
      rw [modularSymbolRel_eq_closure_chasles, AddSubgroup.closure_le]
      rintro x ⟨α, β, γ, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact hf α β γ)

@[simp] theorem ModularSymbol.lift_modSym {A : Type*} [AddCommGroup A] (f : Cusp → Cusp → A)
    (hf : ∀ α β γ, f α β + f β γ = f α γ) (α β : Cusp) :
    ModularSymbol.lift f hf (modSym α β) = f α β := by
  simp [ModularSymbol.lift, modSym]

/-- Two additive homomorphisms out of `ModularSymbol` agree iff they agree on all `modSym α β`. -/
theorem ModularSymbol.hom_ext {A : Type*} [AddCommGroup A]
    {φ ψ : ModularSymbol →+ A} (h : ∀ α β, φ (modSym α β) = ψ (modSym α β)) : φ = ψ :=
  AddMonoidHom.ext fun x ↦ ModularSymbol.induction_on (P := fun y ↦ φ y = ψ y) x
    (by rw [map_zero, map_zero]) h (fun _ hy ↦ by rw [map_neg, map_neg, hy])
    (fun _ _ hy hz ↦ by rw [map_add, map_add, hy, hz])

/-- Endpoint indicator functional `c ↦ 1_{β = c} - 1_{α = c}` on `ModularSymbol`. -/
@[expose] def cuspCoeffHom (c : Cusp) : ModularSymbol →+ ℤ :=
  ModularSymbol.lift (fun α β ↦ (if cuspBeq β c then (1 : ℤ) else 0) -
    if cuspBeq α c then 1 else 0) (fun α β γ ↦ by ring)

@[simp] theorem cuspCoeffHom_modSym (c α β : Cusp) :
    cuspCoeffHom c (modSym α β) =
      (if cuspBeq β c then (1 : ℤ) else 0) - if cuspBeq α c then 1 else 0 :=
  ModularSymbol.lift_modSym _ _ α β

/-- Distinct cusps produce a nonzero modular symbol `{α, β} ≠ 0`. -/
theorem modSym_ne_zero_of_ne {α β : Cusp} (h : α ≠ β) : modSym α β ≠ 0 := fun h0 ↦ by
  have hev := congrArg (cuspCoeffHom β) h0
  have hbb : cuspBeq β β = true := (cuspBeq_eq_true_iff β β).mpr rfl
  have hab : cuspBeq α β = false :=
    Bool.eq_false_iff.mpr fun ht ↦ h ((cuspBeq_eq_true_iff _ _).mp ht)
  simp [hbb, hab] at hev

/-- Reversing distinct endpoints strictly changes the modular symbol: `{β, α} ≠ {α, β}`. -/
theorem modSym_swap_ne_of_ne {α β : Cusp} (h : α ≠ β) : modSym β α ≠ modSym α β := fun heq ↦ by
  have hev := congrArg (cuspCoeffHom β) heq
  have hbb : cuspBeq β β = true := (cuspBeq_eq_true_iff β β).mpr rfl
  have hab : cuspBeq α β = false :=
    Bool.eq_false_iff.mpr fun ht ↦ h ((cuspBeq_eq_true_iff _ _).mp ht)
  simp [hbb, hab] at hev

/-- Quotient of `FreeAbelianGroup (Cusp × Cusp)` by antisymmetry alone (omitting the three-term
Chasles relation), used to certify sharpness of the Chasles relation. -/
abbrev ModularSymbolNoChasles : Type :=
  FreeAbelianGroup (Cusp × Cusp) ⧸ AddSubgroup.closure antisymmRelSet

/-- Generator `[α, β]` in the antisymmetry-only quotient `ModularSymbolNoChasles`. -/
@[expose] def modSymNoChasles (α β : Cusp) : ModularSymbolNoChasles :=
  QuotientAddGroup.mk' (AddSubgroup.closure antisymmRelSet) (FreeAbelianGroup.of (α, β))

end FormalModularSymbols

/-! ### 3. `GL(2, ℚ)` / `SL(2, ℤ)` Actions, Generators `S` and `U`, and Manin Relations -/

section SL2GeneratorsAndManin

/-- Left action of `g : GL (Fin 2) ℚ` as an additive endomorphism of `ModularSymbol`. -/
@[expose] noncomputable def gl2End (g : GL (Fin 2) ℚ) : ModularSymbol →+ ModularSymbol :=
  ModularSymbol.lift (fun α β ↦ modSym (g • α) (g • β))
    (fun α β γ ↦ modSym_chasles (g • α) (g • β) (g • γ))
@[simp] theorem gl2End_modSym (g : GL (Fin 2) ℚ) (α β : Cusp) :
    gl2End g (modSym α β) = modSym (g • α) (g • β) := ModularSymbol.lift_modSym _ _ α β
@[simp] theorem gl2End_one : gl2End (1 : GL (Fin 2) ℚ) = AddMonoidHom.id ModularSymbol :=
  ModularSymbol.hom_ext fun α β ↦ by simp
theorem gl2End_mul (g h : GL (Fin 2) ℚ) : gl2End (g * h) = (gl2End g).comp (gl2End h) :=
  ModularSymbol.hom_ext fun α β ↦ by simp [mul_smul]
@[simp] theorem gl2End_neg (g : GL (Fin 2) ℚ) : gl2End (-g) = gl2End g :=
  ModularSymbol.hom_ext fun α β ↦ by simp
/-- Left distributive action of `GL (Fin 2) ℚ` on `ModularSymbol`. -/
noncomputable instance instDistribMulActionGL2Q :
    DistribMulAction (GL (Fin 2) ℚ) ModularSymbol where
  smul g x := gl2End g x
  one_smul x := by change gl2End 1 x = x; simp
  mul_smul g h x := by change gl2End (g * h) x = gl2End g (gl2End h x); rw [gl2End_mul]; rfl
  smul_zero g := map_zero (gl2End g)
  smul_add g x y := map_add (gl2End g) x y
@[simp] theorem gl2_smul_modSym (g : GL (Fin 2) ℚ) (α β : Cusp) :
    g • modSym α β = modSym (g • α) (g • β) := gl2End_modSym g α β
@[simp] theorem neg_gl2_smul (g : GL (Fin 2) ℚ) (x : ModularSymbol) : (-g) • x = g • x := by
  change gl2End (-g) x = gl2End g x; rw [gl2End_neg]
/-- Left action of `g : SL(2, ℤ)` as an additive endomorphism of `ModularSymbol`. -/
@[expose] noncomputable def sl2End (g : SL(2, ℤ)) : ModularSymbol →+ ModularSymbol :=
  gl2End (Matrix.SpecialLinearGroup.mapGL ℚ g)
/-- Left distributive action of `SL(2, ℤ)` on `ModularSymbol`. -/
noncomputable instance instDistribMulActionSL2Z :
    DistribMulAction SL(2, ℤ) ModularSymbol where
  smul g x := sl2End g x
  one_smul x := by change gl2End (Matrix.SpecialLinearGroup.mapGL ℚ 1) x = x; simp
  mul_smul g h x := by
    change gl2End (Matrix.SpecialLinearGroup.mapGL ℚ (g * h)) x =
      gl2End (Matrix.SpecialLinearGroup.mapGL ℚ g) (gl2End (Matrix.SpecialLinearGroup.mapGL ℚ h) x)
    rw [map_mul, gl2End_mul]; rfl
  smul_zero g := map_zero (sl2End g)
  smul_add g x y := map_add (sl2End g) x y
@[simp] theorem sl2_smul_modSym (g : SL(2, ℤ)) (α β : Cusp) :
    g • modSym α β = modSym (sl2CuspAct g α) (sl2CuspAct g β) :=
  gl2End_modSym (Matrix.SpecialLinearGroup.mapGL ℚ g) α β
@[simp] theorem neg_sl2_smul (g : SL(2, ℤ)) (x : ModularSymbol) : (-g) • x = g • x := by
  have h : Matrix.SpecialLinearGroup.mapGL ℚ (-g) = -(Matrix.SpecialLinearGroup.mapGL ℚ g) := by
    ext i j; simp
  change gl2End (Matrix.SpecialLinearGroup.mapGL ℚ (-g)) x =
    gl2End (Matrix.SpecialLinearGroup.mapGL ℚ g) x
  rw [h, gl2End_neg]
/-- The fundamental unimodular modular symbol `{0, ∞}`. -/
@[expose] def baseUnimodular : ModularSymbol := modSym ((0 : ℚ) : Cusp) ∞
/-- The unimodular symbol `g • {0, ∞} = {g(0), g(∞)}` attached to `g ∈ SL(2, ℤ)`. -/
@[expose] noncomputable def unimodularSymbol (g : SL(2, ℤ)) : ModularSymbol := g • baseUnimodular
theorem unimodularSymbol_eq (g : SL(2, ℤ)) :
    unimodularSymbol g = modSym (cuspOfPair (g 0 1) (g 1 1)) (cuspOfPair (g 0 0) (g 1 0)) := by
  simp [unimodularSymbol, baseUnimodular, sl2CuspAct_zero, sl2CuspAct_infty]
@[simp] theorem unimodularSymbol_one : unimodularSymbol 1 = baseUnimodular := by
  simp [unimodularSymbol]
@[simp] theorem unimodularSymbol_neg (g : SL(2, ℤ)) :
    unimodularSymbol (-g) = unimodularSymbol g := neg_sl2_smul g baseUnimodular
theorem unimodularSymbol_mul (g h : SL(2, ℤ)) :
    unimodularSymbol (g * h) = g • unimodularSymbol h := by simp [unimodularSymbol, mul_smul]
/-- Standard elliptic generator `S = !![0, -1; 1, 0]` of `SL(2, ℤ)`. -/
abbrev matS : SL(2, ℤ) := ModularGroup.S
/-- Standard parabolic shift generator `T = !![1, 1; 0, 1]` of `SL(2, ℤ)`. -/
abbrev matT : SL(2, ℤ) := ModularGroup.T
/-- Manin order-`3` elliptic generator `U = !![0, -1; 1, -1] = S * T⁻¹` of `SL(2, ℤ)`. -/
@[expose] def matU : SL(2, ℤ) := ⟨!![0, -1; 1, -1], by decide⟩
/-- Elliptic generator `R = S * T = !![0, -1; 1, 1]` of `SL(2, ℤ)` satisfying `R ^ 3 = -1`. -/
@[expose] def matR : SL(2, ℤ) := matS * matT
@[simp] theorem coe_matU : (matU : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -1] := rfl
theorem coe_matR : (matR : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Exact order-`4` relation `S ^ 2 = -1` in `SL(2, ℤ)`. -/
theorem matS_sq : matS ^ 2 = -1 := by rw [sq]; exact ModularGroup.S_mul_S_eq
theorem matS_pow_four : matS ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, matS_sq]; simp
/-- Exact relation `U = S * T⁻¹`. -/
theorem matU_eq_matS_mul_matT_inv : matU = matS * matT⁻¹ := by
  ext i j; rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T_inv]
  fin_cases i <;> fin_cases j <;> rfl
/-- Exact order-`3` relation `U ^ 3 = 1` in `SL(2, ℤ)`. -/
theorem matU_cube : matU ^ 3 = 1 := by
  ext i j; rw [pow_succ, sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> rfl
/-- Negated cube relation `(-U) ^ 3 = -1` in `SL(2, ℤ)`. -/
theorem neg_matU_cube : (-matU) ^ 3 = -1 := by
  have h : (-matU : SL(2, ℤ)) ^ 3 = -(matU ^ 3) := by
    rw [pow_succ, sq, pow_succ, sq]; simp [mul_neg, neg_mul]
  rw [h, matU_cube]
/-- Exact relation `R ^ 3 = -1` for `R = S * T = !![0, -1; 1, 1]` in `SL(2, ℤ)`. -/
theorem matR_cube : matR ^ 3 = -1 := by
  ext i j
  rw [pow_succ, sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_matR]
  fin_cases i <;> fin_cases j <;> rfl
theorem matR_pow_six : matR ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, matR_cube]; simp
/-- Recovery of `T` from `U` and `S`: `T = U⁻¹ * S`. -/
theorem matT_eq_matU_inv_mul_matS : matT = matU⁻¹ * matS := by
  rw [matU_eq_matS_mul_matT_inv, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

private theorem matS_mul_matT_zpow_mul_apply_10 (q : ℤ) (g : SL(2, ℤ)) :
    (matS * matT ^ (-q) * g) 1 0 = g 0 0 - q * g 1 0 := by
  have hT : (matT ^ (-q) : SL(2, ℤ)) = (!![1, -q; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) :=
    ModularGroup.coe_T_zpow (-q)
  simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, hT, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **Euclidean generation of `SL(2, ℤ)` by `S` and `T`**: `Subgroup.closure {matS, matT} = ⊤`. -/
theorem closure_matS_matT_eq_top : Subgroup.closure ({matS, matT} : Set SL(2, ℤ)) = ⊤ := by
  set H : Subgroup SL(2, ℤ) := Subgroup.closure ({matS, matT} : Set SL(2, ℤ))
  have hS : matS ∈ H := Subgroup.subset_closure (by simp)
  have hT : matT ∈ H := Subgroup.subset_closure (by simp)
  have hneg1 : (-1 : SL(2, ℤ)) ∈ H := by rw [← matS_sq]; exact Subgroup.pow_mem H hS 2
  rw [eq_top_iff]; intro g _
  suffices ∀ (n : ℕ) (γ : SL(2, ℤ)), (γ 1 0).natAbs = n → γ ∈ H from this _ g rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ hγ
    by_cases hc : γ 1 0 = 0
    · have hdet : γ 0 0 * γ 1 1 = 1 := by
        have hd := γ.prop; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd; exact hd
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h00 | h00
      · have h11 : γ 1 1 = 1 := by rw [h00, one_mul] at hdet; exact hdet
        have hEq : γ = matT ^ (γ 0 1) := by
          ext i j; rw [ModularGroup.coe_T_zpow]
          fin_cases i <;> fin_cases j <;> simp [h00, h11, hc]
        rw [hEq]; exact Subgroup.zpow_mem H hT _
      · have h11 : γ 1 1 = -1 := by rw [h00, neg_one_mul] at hdet; omega
        have hEq : γ = (-1 : SL(2, ℤ)) * matT ^ (-(γ 0 1)) := by
          ext i j; rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
          fin_cases i <;> fin_cases j <;> simp [h00, h11, hc, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hEq]; exact Subgroup.mul_mem H hneg1 (Subgroup.zpow_mem H hT _)
    · set q : ℤ := γ 0 0 / γ 1 0
      set γ' : SL(2, ℤ) := matS * matT ^ (-q) * γ
      have h10' : γ' 1 0 = γ 0 0 % γ 1 0 := by
        dsimp only [γ', q]; rw [matS_mul_matT_zpow_mul_apply_10]
        have hdiv := Int.mul_ediv_add_emod (γ 0 0) (γ 1 0); linarith
      have hlt : (γ' 1 0).natAbs < n := by
        rw [← hγ, h10']
        have := Int.emod_nonneg (γ 0 0) hc; have := Int.emod_lt (γ 0 0) hc; omega
      have hpre : matS * matT ^ (-q) ∈ H := Subgroup.mul_mem H hS (Subgroup.zpow_mem H hT _)
      have hEq : γ = (matS * matT ^ (-q))⁻¹ * γ' := by dsimp only [γ']; group
      rw [hEq]; exact Subgroup.mul_mem H (Subgroup.inv_mem H hpre) (ih _ hlt γ' rfl)

/-- **Manin's `{S, U}` generation theorem**: `S = !![0, -1; 1, 0]` and `U = !![0, -1; 1, -1]`
generate the full modular group `SL(2, ℤ)`. -/
theorem closure_matS_matU_eq_top : Subgroup.closure ({matS, matU} : Set SL(2, ℤ)) = ⊤ := by
  rw [eq_top_iff, ← closure_matS_matT_eq_top, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact Subgroup.subset_closure (by simp)
  · rw [matT_eq_matU_inv_mul_matS]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
      (Subgroup.subset_closure (by simp))

/-- Action of `S` on the fundamental unimodular symbol `{0, ∞}`: `S • {0, ∞} = {∞, 0}`. -/
theorem matS_smul_baseUnimodular : matS • baseUnimodular = modSym ∞ ((0 : ℚ) : Cusp) := by
  rw [baseUnimodular, sl2_smul_modSym, sl2CuspAct_zero, sl2CuspAct_infty]; simp [cuspOfPair]

/-- **Manin's two-term relation on `{0, ∞}`**: `{0, ∞} + S • {0, ∞} = 0`. -/
theorem manin_two_term_base : baseUnimodular + matS • baseUnimodular = 0 := by
  rw [matS_smul_baseUnimodular]; exact modSym_add_swap ((0 : ℚ) : Cusp) ∞

/-- **Manin's two-term relation** on any unimodular symbol: `g • {0, ∞} + (g * S) • {0, ∞} = 0`. -/
theorem manin_two_term (g : SL(2, ℤ)) :
    unimodularSymbol g + unimodularSymbol (g * matS) = 0 := by
  rw [unimodularSymbol, unimodularSymbol, mul_smul, ← smul_add, manin_two_term_base, smul_zero]

/-- Action of `U` on `{0, ∞}`: `U • {0, ∞} = {1, 0}`. -/
theorem matU_smul_baseUnimodular :
    matU • baseUnimodular = modSym ((1 : ℚ) : Cusp) ((0 : ℚ) : Cusp) := by
  rw [baseUnimodular, sl2_smul_modSym, sl2CuspAct_zero, sl2CuspAct_infty]; simp [cuspOfPair]

/-- Action of `U ^ 2` on `{0, ∞}`: `U ^ 2 • {0, ∞} = {∞, 1}`. -/
theorem matU_sq_smul_baseUnimodular : matU ^ 2 • baseUnimodular = modSym ∞ ((1 : ℚ) : Cusp) := by
  have hU2 : ((matU ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 1; -1, 0] := by
    rw [sq, Matrix.SpecialLinearGroup.coe_mul]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [baseUnimodular, sl2_smul_modSym, sl2CuspAct_zero, sl2CuspAct_infty]
  have h01 : (matU ^ 2 : SL(2, ℤ)) 0 1 = 1 := congrFun (congrFun hU2 0) 1
  have h11 : (matU ^ 2 : SL(2, ℤ)) 1 1 = 0 := congrFun (congrFun hU2 1) 1
  have h00 : (matU ^ 2 : SL(2, ℤ)) 0 0 = -1 := congrFun (congrFun hU2 0) 0
  have h10 : (matU ^ 2 : SL(2, ℤ)) 1 0 = -1 := congrFun (congrFun hU2 1) 0
  rw [h01, h11, h00, h10]; simp [cuspOfPair]

/-- **Manin's three-term relation on `{0, ∞}`**: `{0, ∞} + U • {0, ∞} + U ^ 2 • {0, ∞} = 0`. -/
theorem manin_three_term_base :
    baseUnimodular + matU • baseUnimodular + matU ^ 2 • baseUnimodular = 0 := by
  rw [matU_smul_baseUnimodular, matU_sq_smul_baseUnimodular, baseUnimodular]
  have h1 := modSym_chasles ((1 : ℚ) : Cusp) ((0 : ℚ) : Cusp) ∞
  have h2 := modSym_add_swap ((1 : ℚ) : Cusp) ∞
  rw [← h1] at h2; rw [← h2]; abel

/-- **Manin's three-term relation** on any unimodular symbol:
`g • {0, ∞} + (g * U) • {0, ∞} + (g * U ^ 2) • {0, ∞} = 0`. -/
theorem manin_three_term (g : SL(2, ℤ)) :
    unimodularSymbol g + unimodularSymbol (g * matU) + unimodularSymbol (g * matU ^ 2) = 0 := by
  simp only [unimodularSymbol, mul_smul]
  rw [← smul_add, ← smul_add, manin_three_term_base, smul_zero]

/-- **Manin's three-term relation for `R = S * T = !![0, -1; 1, 1]`** (`R ^ 3 = -1`):
`{0, ∞} + R • {0, ∞} + R ^ 2 • {0, ∞} = 0`. -/
theorem manin_three_term_R_base :
    baseUnimodular + matR • baseUnimodular + matR ^ 2 • baseUnimodular = 0 := by
  have hR := coe_matR
  have hR2 : ((matR ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 1, 0] := by
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, coe_matR]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : matR • baseUnimodular = modSym ((-1 : ℚ) : Cusp) ((0 : ℚ) : Cusp) := by
    rw [baseUnimodular, sl2_smul_modSym, sl2CuspAct_zero, sl2CuspAct_infty]
    rw [congrFun (congrFun hR 0) 1, congrFun (congrFun hR 1) 1,
      congrFun (congrFun hR 0) 0, congrFun (congrFun hR 1) 0]; simp [cuspOfPair]
  have h2 : matR ^ 2 • baseUnimodular = modSym ∞ ((-1 : ℚ) : Cusp) := by
    rw [baseUnimodular, sl2_smul_modSym, sl2CuspAct_zero, sl2CuspAct_infty]
    rw [show (matR ^ 2 : SL(2, ℤ)) 0 1 = -1 from congrFun (congrFun hR2 0) 1,
      show (matR ^ 2 : SL(2, ℤ)) 1 1 = 0 from congrFun (congrFun hR2 1) 1,
      show (matR ^ 2 : SL(2, ℤ)) 0 0 = -1 from congrFun (congrFun hR2 0) 0,
      show (matR ^ 2 : SL(2, ℤ)) 1 0 = 1 from congrFun (congrFun hR2 1) 0]
    simp [cuspOfPair]
  rw [h1, h2, baseUnimodular]
  have t1 := modSym_chasles ((-1 : ℚ) : Cusp) ((0 : ℚ) : Cusp) ∞
  have t2 := modSym_add_swap ((-1 : ℚ) : Cusp) ∞
  rw [← t1] at t2; rw [← t2]; abel

theorem manin_three_term_R (g : SL(2, ℤ)) :
    unimodularSymbol g + unimodularSymbol (g * matR) + unimodularSymbol (g * matR ^ 2) = 0 := by
  simp only [unimodularSymbol, mul_smul]
  rw [← smul_add, ← smul_add, manin_three_term_R_base, smul_zero]

end SL2GeneratorsAndManin

/-! ### 4. Manin's Continued-Fraction Unimodular Decomposition Trick -/

section ContinuedFractionUnimodular

/-- Elementary continued-fraction step matrix `!![a, 1; 1, 0]` of determinant `-1`. -/
@[expose] def cfStepMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, 1; 1, 0]
@[simp] theorem det_cfStepMatrix (a : ℤ) : (cfStepMatrix a).det = -1 := by
  simp [cfStepMatrix, Matrix.det_fin_two]
/-- Convergent matrix `!![p_k, p_{k-1}; q_k, q_{k-1}] = ∏_{i=0}^k !![a_i, 1; 1, 0]` attached to a
finite list of integer partial quotients `cf : List ℤ`. -/
@[expose] def cfMatrix : List ℤ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | a :: rest => cfStepMatrix a * cfMatrix rest
@[simp] theorem cfMatrix_nil : cfMatrix [] = 1 := rfl
@[simp] theorem cfMatrix_cons (a : ℤ) (rest : List ℤ) :
    cfMatrix (a :: rest) = cfStepMatrix a * cfMatrix rest := rfl
theorem cfMatrix_append (l₁ l₂ : List ℤ) :
    cfMatrix (l₁ ++ l₂) = cfMatrix l₁ * cfMatrix l₂ := by
  induction l₁ with
  | nil => simp
  | cons a rest ih => simp [ih, Matrix.mul_assoc]
/-- **Continued-fraction convergent determinant law**: `det (cfMatrix cf) = (-1) ^ cf.length`. -/
theorem det_cfMatrix (cf : List ℤ) : (cfMatrix cf).det = (-1 : ℤ) ^ cf.length := by
  induction cf with
  | nil => simp
  | cons a rest ih => simp [cfMatrix_cons, Matrix.det_mul, ih, pow_succ']
/-- Entry form `p_k q_{k-1} - p_{k-1} q_k = (-1) ^ cf.length` of the convergent determinant law. -/
theorem cfMatrix_convergent_det (cf : List ℤ) :
    cfMatrix cf 0 0 * cfMatrix cf 1 1 - cfMatrix cf 0 1 * cfMatrix cf 1 0 =
      (-1 : ℤ) ^ cf.length := by rw [← Matrix.det_fin_two, det_cfMatrix]

/-- Unimodular `SL(2, ℤ)` matrix built from a nonempty prefix `cf`, satisfying
`cfUnimodularOfPrefix cf hlen • {0, ∞} = {p_k / q_k, p_{k-1} / q_{k-1}}`. -/
@[expose] def cfUnimodularOfPrefix (cf : List ℤ) (hlen : 0 < cf.length) : SL(2, ℤ) :=
  let P := cfMatrix cf
  let s : ℤ := (-1) ^ (cf.length - 1)
  ⟨!![P 0 1, s * P 0 0; P 1 1, s * P 1 0], by
    rw [Matrix.det_fin_two]
    have hdet := cfMatrix_convergent_det cf
    have hpow : (-1 : ℤ) ^ cf.length = -((-1 : ℤ) ^ (cf.length - 1)) := by
      nth_rw 1 [(Nat.sub_add_cancel hlen).symm]; rw [pow_succ]; ring
    have hs2 : ((-1 : ℤ) ^ (cf.length - 1)) * ((-1 : ℤ) ^ (cf.length - 1)) = 1 := by
      rw [← mul_pow]; simp
    dsimp only [P, s]
    calc cfMatrix cf 0 1 * ((-1) ^ (cf.length - 1) * cfMatrix cf 1 0) -
          (-1) ^ (cf.length - 1) * cfMatrix cf 0 0 * cfMatrix cf 1 1
        = -((-1) ^ (cf.length - 1)) *
            (cfMatrix cf 0 0 * cfMatrix cf 1 1 - cfMatrix cf 0 1 * cfMatrix cf 1 0) := by ring
      _ = ((-1) ^ (cf.length - 1)) * ((-1) ^ (cf.length - 1)) := by rw [hdet, hpow]; ring
      _ = 1 := hs2⟩

private theorem cfUnimodularOfPrefix_congr {l₁ l₂ : List ℤ} (h : l₁ = l₂)
    (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length) :
    cfUnimodularOfPrefix l₁ h₁ = cfUnimodularOfPrefix l₂ h₂ := by subst h; rfl

theorem unimodularSymbol_cfUnimodularOfPrefix (cf : List ℤ) (hlen : 0 < cf.length) :
    unimodularSymbol (cfUnimodularOfPrefix cf hlen) =
      modSym (cuspOfPair (cfMatrix cf 0 0) (cfMatrix cf 1 0))
        (cuspOfPair (cfMatrix cf 0 1) (cfMatrix cf 1 1)) := by
  rw [unimodularSymbol_eq]
  change modSym
      (cuspOfPair (((-1 : ℤ) ^ (cf.length - 1)) * cfMatrix cf 0 0)
        (((-1 : ℤ) ^ (cf.length - 1)) * cfMatrix cf 1 0))
      (cuspOfPair (cfMatrix cf 0 1) (cfMatrix cf 1 1)) = _
  rw [cuspOfPair_mul_left (pow_ne_zero _ (by decide))]

/-- Explicit list of `SL(2, ℤ)` unimodular convergent matrices attached to `cf : List ℤ`. -/
@[expose] def cfUnimodularMatrices (cf : List ℤ) : List SL(2, ℤ) :=
  (List.finRange cf.length).map fun k ↦
    cfUnimodularOfPrefix (cf.take (k.val + 1)) (by simp)

private theorem cfUnimodularMatrices_append_singleton (l : List ℤ) (a : ℤ) :
    cfUnimodularMatrices (l ++ [a]) =
      cfUnimodularMatrices l ++ [cfUnimodularOfPrefix (l ++ [a]) (by simp)] := by
  refine List.ext_getElem (by simp [cfUnimodularMatrices]) fun i hi₁ hi₂ ↦ ?_
  simp only [cfUnimodularMatrices, List.getElem_map, List.getElem_finRange, List.getElem_append,
    List.length_map, List.length_finRange, List.getElem_singleton]
  split_ifs with hi
  · exact cfUnimodularOfPrefix_congr (List.take_append_of_le_length (Nat.succ_le_of_lt hi)) _ _
  · have hieq : i = l.length := by
      simp only [cfUnimodularMatrices, List.length_map, List.length_finRange, List.length_append,
        List.length_singleton] at hi₁
      omega
    subst hieq
    exact cfUnimodularOfPrefix_congr
      (by simp only [Fin.val_cast, show l.length + 1 = (l ++ [a]).length by simp, List.take_length])
      _ _

/-- **Manin's continued-fraction telescoping identity**: the sum of unimodular symbols along
`cfUnimodularMatrices cf` telescopes to `{p_n / q_n, ∞}`. -/
theorem cf_unimodular_sum_eq (cf : List ℤ) :
    ((cfUnimodularMatrices cf).map unimodularSymbol).sum =
      modSym (cuspOfPair (cfMatrix cf 0 0) (cfMatrix cf 1 0)) ∞ := by
  induction cf using List.reverseRecOn with
  | nil => simp [cfUnimodularMatrices, cfMatrix]
  | append_singleton l a ih =>
    rw [cfUnimodularMatrices_append_singleton, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, ih, unimodularSymbol_cfUnimodularOfPrefix]
    have hcol : cfMatrix (l ++ [a]) 0 1 = cfMatrix l 0 0 ∧
        cfMatrix (l ++ [a]) 1 1 = cfMatrix l 1 0 := by
      rw [cfMatrix_append, cfMatrix_cons, cfMatrix_nil, Matrix.mul_one]
      constructor <;> simp [cfStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcol.1, hcol.2, add_comm, modSym_chasles]

/-- Constructive Euclidean continued-fraction expansion of `a / b` (`a : ℤ`, `b : ℕ`), terminating
by well-founded recursion on `b`. -/
@[expose] def euclidCF (a : ℤ) : ℕ → List ℤ
  | 0 => []
  | b + 1 =>
    let q : ℤ := a / ((b + 1 : ℕ) : ℤ)
    let r : ℕ := (a % ((b + 1 : ℕ) : ℤ)).toNat
    if r = 0 then [q] else q :: euclidCF ((b + 1 : ℕ) : ℤ) r
termination_by b => b
decreasing_by
  have hpos : (0 : ℤ) < ((b + 1 : ℕ) : ℤ) := by positivity
  have hlt := Int.emod_lt_of_pos a hpos
  omega

theorem euclidCF_of_dvd {a : ℤ} {b : ℕ} (hb : 0 < b) (hdvd : (b : ℤ) ∣ a) :
    euclidCF a b = [a / (b : ℤ)] := by
  cases b with
  | zero => exact absurd hb (lt_irrefl 0)
  | succ b' =>
    have hmod : a % ((b' + 1 : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
    unfold euclidCF
    simp only [hmod, Int.toNat_zero, ↓reduceIte]

theorem euclidCF_of_not_dvd {a : ℤ} {b : ℕ} (hb : 0 < b) (hndvd : ¬ ((b : ℤ) ∣ a)) :
    euclidCF a b = (a / (b : ℤ)) :: euclidCF (b : ℤ) (a % (b : ℤ)).toNat := by
  cases b with
  | zero => exact absurd hb (lt_irrefl 0)
  | succ b' =>
    have hmod_ne : a % ((b' + 1 : ℕ) : ℤ) ≠ 0 := fun h ↦ hndvd (Int.dvd_of_emod_eq_zero h)
    have hnn : 0 ≤ a % ((b' + 1 : ℕ) : ℤ) := Int.emod_nonneg a (by positivity)
    have hr_ne : (a % ((b' + 1 : ℕ) : ℤ)).toNat ≠ 0 := by omega
    conv_lhs => unfold euclidCF
    simp only [hr_ne, ↓reduceIte]

/-- The first column of `cfMatrix (euclidCF a b)` represents the exact cusp `cuspOfPair a b`
whenever `0 < b`. -/
theorem cuspOfPair_cfMatrix_euclidCF (a : ℤ) {b : ℕ} (hb : 0 < b) :
    cuspOfPair (cfMatrix (euclidCF a b) 0 0) (cfMatrix (euclidCF a b) 1 0) =
      cuspOfPair a (b : ℤ) := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hdvd : (b : ℤ) ∣ a
    · rw [euclidCF_of_dvd hb hdvd, cfMatrix_cons, cfMatrix_nil, Matrix.mul_one]
      have hbZ : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hb.ne'
      simp only [cfStepMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [cuspOfPair_of_ne_zero one_ne_zero, cuspOfPair_of_ne_zero hbZ]; congr 1
      obtain ⟨k, rfl⟩ := hdvd; rw [Int.mul_ediv_cancel_left k hbZ]
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      push_cast; field_simp
    · rw [euclidCF_of_not_dvd hb hdvd, cfMatrix_cons]
      set q : ℤ := a / (b : ℤ); set r : ℕ := (a % (b : ℤ)).toNat
      have hbpos : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
      have hnn : 0 ≤ a % (b : ℤ) := Int.emod_nonneg a hbpos.ne'
      have hmod_ne : a % (b : ℤ) ≠ 0 := fun h ↦ hdvd (Int.dvd_of_emod_eq_zero h)
      have hrpos : 0 < r := by dsimp only [r]; omega
      have hrlt : r < b := by dsimp only [r]; have := Int.emod_lt_of_pos a hbpos; omega
      have ha_eq : q * (b : ℤ) + (r : ℤ) = a := by
        rw [show (r : ℤ) = a % (b : ℤ) from Int.toNat_of_nonneg hnn, mul_comm]
        exact Int.mul_ediv_add_emod a (b : ℤ)
      have hrec := ih r hrlt (b : ℤ) hrpos
      set P := cfMatrix (euclidCF (b : ℤ) r)
      have hnzP : P 0 0 ≠ 0 ∨ P 1 0 ≠ 0 := by
        by_contra h; push Not at h
        have hdetP : P.det = (-1 : ℤ) ^ (euclidCF (b : ℤ) r).length := det_cfMatrix _
        rw [Matrix.det_fin_two, h.1, h.2] at hdetP
        have hpow_ne : (-1 : ℤ) ^ (euclidCF (b : ℤ) r).length ≠ 0 := pow_ne_zero _ (by decide)
        simp at hdetP; exact hpow_ne hdetP.symm
      have hdet_eq : P 0 0 * (r : ℤ) = (b : ℤ) * P 1 0 :=
        (cuspOfPair_eq_iff_det_zero hnzP (Or.inr (Int.natCast_ne_zero.mpr hrpos.ne'))).mp hrec
      have h00_mul : (cfStepMatrix q * P) 0 0 = q * P 0 0 + P 1 0 := by
        simp [cfStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      have h10_mul : (cfStepMatrix q * P) 1 0 = P 0 0 := by
        simp [cfStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00_mul, h10_mul]
      have hP00_ne : P 0 0 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hdet_eq
        have hP10 : P 1 0 = 0 := (mul_eq_zero.mp hdet_eq.symm).resolve_left hbpos.ne'
        rcases hnzP with h | h <;> exact h (by assumption)
      rw [cuspOfPair_eq_iff_det_zero (Or.inr hP00_ne) (Or.inr hbpos.ne')]
      apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hrpos.ne')
      calc (q * P 0 0 + P 1 0) * (b : ℤ) * (r : ℤ)
          = q * P 0 0 * (b : ℤ) * (r : ℤ) + ((b : ℤ) * P 1 0) * (r : ℤ) := by ring
        _ = (q * (b : ℤ) + (r : ℤ)) * P 0 0 * (r : ℤ) := by rw [← hdet_eq]; ring
        _ = a * P 0 0 * (r : ℤ) := by rw [ha_eq]

/-- **Manin's continued-fraction unimodular decomposition theorem**: every modular symbol
`{q, ∞}` (`q ∈ ℚ`) expands explicitly as the finite sum of unimodular `SL(2, ℤ)`-translates
`g • {0, ∞}` along the Euclidean continued-fraction convergents of `q`. -/
theorem manin_cf_unimodular_decomp (q : ℚ) :
    modSym (q : Cusp) ∞ =
      ((cfUnimodularMatrices (euclidCF q.num q.den)).map unimodularSymbol).sum := by
  rw [cf_unimodular_sum_eq, cuspOfPair_cfMatrix_euclidCF q.num q.den_pos]
  rw [cuspOfPair_of_ne_zero (Int.natCast_ne_zero.mpr q.den_nz), Int.cast_natCast, Rat.num_div_den]

/-- Additive subgroup of `ModularSymbol` generated by all unimodular symbols `g • {0, ∞}`. -/
@[expose] noncomputable def unimodularSpan : AddSubgroup ModularSymbol :=
  AddSubgroup.closure (Set.range unimodularSymbol)

/-- **Manin's generation theorem**: the unimodular symbols `{g • {0, ∞} | g ∈ SL(2, ℤ)}` generate
the entire modular symbol group `ModularSymbol`. -/
theorem unimodularSpan_eq_top : unimodularSpan = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hq : ∀ c : Cusp, modSym c ∞ ∈ unimodularSpan := fun c ↦ by
    induction c using OnePoint.rec with
    | infty => simp
    | coe q =>
      rw [manin_cf_unimodular_decomp q]
      exact AddSubgroup.list_sum_mem _ fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨g, _, rfl⟩
        exact AddSubgroup.subset_closure ⟨g, rfl⟩
  refine ModularSymbol.induction_on x (AddSubgroup.zero_mem _)
    (fun α β ↦ by rw [modSym_eq_sub_infty]; exact AddSubgroup.sub_mem _ (hq α) (hq β))
    (fun _ hy ↦ AddSubgroup.neg_mem _ hy) (fun _ _ hy hz ↦ AddSubgroup.add_mem _ hy hz)

end ContinuedFractionUnimodular

/-! ### 5. Projective Line `ℙ¹(ℤ / Nℤ)`, `Γ₀(N)` Right Cosets, and Manin Symbols -/

section ProjLineAndManinSymbols

/-- A unimodular (primitive) pair `(c, d)` in `(ℤ / Nℤ)²`, satisfying `IsCoprime c d`. -/
@[ext] structure ProjLinePair (N : ℕ) where
  /-- First homogeneous coordinate `c ∈ ℤ / Nℤ`. -/
  c : ZMod N
  /-- Second homogeneous coordinate `d ∈ ℤ / Nℤ`. -/
  d : ZMod N
  /-- Unimodularity condition `IsCoprime c d` (`∃ u v, u * c + v * d = 1`). -/
  unimodular : IsCoprime c d

/-- Base unimodular pair `(0, 1) ∈ (ℤ / Nℤ)²` corresponding to the identity coset `Γ₀(N) · 1`. -/
@[expose] def ProjLinePair.base (N : ℕ) : ProjLinePair N := ⟨0, 1, isCoprime_one_right⟩

/-- Right action of `SL(2, ℤ)` on unimodular pairs `(c, d) ↦ (c a + d c', c b + d d')`. -/
@[expose] def ProjLinePair.actRight {N : ℕ} (p : ProjLinePair N) (g : SL(2, ℤ)) :
    ProjLinePair N where
  c := p.c * (g 0 0 : ZMod N) + p.d * (g 1 0 : ZMod N)
  d := p.c * (g 0 1 : ZMod N) + p.d * (g 1 1 : ZMod N)
  unimodular := by
    obtain ⟨u, v, huv⟩ := p.unimodular
    have hdet : ((g 0 0 : ℤ) : ZMod N) * (g 1 1 : ZMod N) -
        (g 0 1 : ZMod N) * (g 1 0 : ZMod N) = 1 := by
      have hd : ((g.1.det : ℤ) : ZMod N) = 1 := by rw [g.prop]; exact Int.cast_one
      rw [Matrix.det_fin_two] at hd; push_cast at hd; exact hd
    refine ⟨u * (g 1 1 : ZMod N) - v * (g 0 1 : ZMod N),
      v * (g 0 0 : ZMod N) - u * (g 1 0 : ZMod N), ?_⟩
    calc (u * (g 1 1 : ZMod N) - v * (g 0 1 : ZMod N)) *
            (p.c * (g 0 0 : ZMod N) + p.d * (g 1 0 : ZMod N)) +
          (v * (g 0 0 : ZMod N) - u * (g 1 0 : ZMod N)) *
            (p.c * (g 0 1 : ZMod N) + p.d * (g 1 1 : ZMod N))
        = (u * p.c + v * p.d) *
            ((g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N)) := by ring
      _ = 1 := by rw [huv, hdet, one_mul]

@[simp] theorem ProjLinePair.actRight_one {N : ℕ} (p : ProjLinePair N) :
    p.actRight 1 = p := by ext <;> simp [ProjLinePair.actRight]

theorem ProjLinePair.actRight_mul {N : ℕ} (p : ProjLinePair N) (g h : SL(2, ℤ)) :
    p.actRight (g * h) = (p.actRight g).actRight h := by
  ext <;> simp only [ProjLinePair.actRight, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Int.cast_add, Int.cast_mul] <;> ring

/-- Equivalence relation on `ProjLinePair N` identifying pairs scaled by a unit `(ℤ / Nℤ)ˣ`. -/
@[expose] def projLineSetoid (N : ℕ) : Setoid (ProjLinePair N) where
  r p q := ∃ u : (ZMod N)ˣ, (u : ZMod N) * p.c = q.c ∧ (u : ZMod N) * p.d = q.d
  iseqv :=
    ⟨fun _ ↦ ⟨1, by simp, by simp⟩,
     fun ⟨u, hc, hd⟩ ↦ ⟨u⁻¹, by rw [← hc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
       Units.val_one, one_mul], by rw [← hd, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
       Units.val_one, one_mul]⟩,
     fun ⟨u, hc₁, hd₁⟩ ⟨v, hc₂, hd₂⟩ ↦ ⟨v * u, by rw [Units.val_mul, mul_assoc, hc₁, hc₂],
       by rw [Units.val_mul, mul_assoc, hd₁, hd₂]⟩⟩

/-- Finite projective line `ℙ¹(ℤ / Nℤ)` indexing right cosets `Γ₀(N) \ SL(2, ℤ)`. -/
abbrev ProjLineZMod (N : ℕ) : Type := Quotient (projLineSetoid N)
/-- Canonical quotient map `ProjLinePair N → ProjLineZMod N`. -/
@[expose] def projLineMk {N : ℕ} (p : ProjLinePair N) : ProjLineZMod N :=
  Quotient.mk (projLineSetoid N) p
/-- Base point `[(0 : 1)] ∈ ℙ¹(ℤ / Nℤ)`. -/
@[expose] def baseProjPoint (N : ℕ) : ProjLineZMod N := projLineMk (ProjLinePair.base N)
/-- Right action of `SL(2, ℤ)` on `ProjLineZMod N`. -/
@[expose] def projLineActRight {N : ℕ} (x : ProjLineZMod N) (g : SL(2, ℤ)) : ProjLineZMod N :=
  Quotient.liftOn x (fun p ↦ projLineMk (p.actRight g)) (by
    rintro p q ⟨u, hc, hd⟩; apply Quotient.sound
    refine ⟨u, ?_, ?_⟩ <;> simp only [ProjLinePair.actRight, ← hc, ← hd] <;> ring)
@[simp] theorem projLineActRight_mk {N : ℕ} (p : ProjLinePair N) (g : SL(2, ℤ)) :
    projLineActRight (projLineMk p) g = projLineMk (p.actRight g) := rfl
@[simp] theorem projLineActRight_one {N : ℕ} (x : ProjLineZMod N) :
    projLineActRight x 1 = x :=
  Quotient.inductionOn x fun p ↦ by change projLineMk (p.actRight 1) = projLineMk p; simp
theorem projLineActRight_mul {N : ℕ} (x : ProjLineZMod N) (g h : SL(2, ℤ)) :
    projLineActRight x (g * h) = projLineActRight (projLineActRight x g) h :=
  Quotient.inductionOn x fun p ↦ by
    change projLineMk (p.actRight (g * h)) = projLineMk ((p.actRight g).actRight h)
    rw [ProjLinePair.actRight_mul]
@[simp] theorem projLineActRight_neg {N : ℕ} (x : ProjLineZMod N) (g : SL(2, ℤ)) :
    projLineActRight x (-g) = projLineActRight x g :=
  Quotient.inductionOn x fun p ↦ Quotient.sound ⟨-1,
    by simp [ProjLinePair.actRight]; ring, by simp [ProjLinePair.actRight]; ring⟩
/-- Bottom-row map `SL(2, ℤ) → ℙ¹(ℤ / Nℤ)` sending `g = !![a, b; c, d]` to `[c : d] mod N`. -/
@[expose] def sl2ToProjLine (N : ℕ) (g : SL(2, ℤ)) : ProjLineZMod N :=
  projLineActRight (baseProjPoint N) g
theorem sl2ToProjLine_mul (N : ℕ) (g h : SL(2, ℤ)) :
    sl2ToProjLine N (g * h) = projLineActRight (sl2ToProjLine N g) h :=
  projLineActRight_mul (baseProjPoint N) g h

/-- **Stabilizer theorem**: `sl2ToProjLine N g = [(0 : 1)]` if and only if `g ∈ Γ₀(N)`. -/
theorem sl2ToProjLine_eq_base_iff (N : ℕ) (g : SL(2, ℤ)) :
    sl2ToProjLine N g = baseProjPoint N ↔ g ∈ CongruenceSubgroup.Gamma0 N := by
  rw [sl2ToProjLine, baseProjPoint, projLineActRight_mk, projLineMk, projLineMk, Quotient.eq]
  change (∃ u : (ZMod N)ˣ,
    (u : ZMod N) * (0 * (g 0 0 : ZMod N) + 1 * (g 1 0 : ZMod N)) = 0 ∧
    (u : ZMod N) * (0 * (g 0 1 : ZMod N) + 1 * (g 1 1 : ZMod N)) = 1) ↔
    (g 1 0 : ZMod N) = 0
  simp only [zero_mul, one_mul, zero_add]
  constructor
  · rintro ⟨u, h0, _⟩
    have h := congrArg (fun z : ZMod N ↦ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * z) h0
    simpa [← mul_assoc] using h
  · intro h10
    have hdet : ((g 0 0 : ℤ) : ZMod N) * (g 1 1 : ZMod N) = 1 := by
      have hd : ((g.1.det : ℤ) : ZMod N) = 1 := by rw [g.prop]; exact Int.cast_one
      rw [Matrix.det_fin_two] at hd; push_cast at hd; simpa [h10] using hd
    exact ⟨Units.mkOfMulEqOne (g 0 0 : ZMod N) (g 1 1 : ZMod N) hdet, by simp [h10],
      by simpa using hdet⟩

/-- **Right-coset characterization**: two matrices in `SL(2, ℤ)` map to the same point of
`ℙ¹(ℤ / Nℤ)` if and only if they lie in the same right coset `Γ₀(N) · g`. -/
theorem sl2ToProjLine_eq_iff (N : ℕ) (g₁ g₂ : SL(2, ℤ)) :
    sl2ToProjLine N g₁ = sl2ToProjLine N g₂ ↔ g₁ * g₂⁻¹ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [← sl2ToProjLine_eq_base_iff]
  constructor
  · intro h
    rw [sl2ToProjLine_mul, h, ← sl2ToProjLine_mul, mul_inv_cancel, sl2ToProjLine,
      projLineActRight_one]
  · intro h
    calc sl2ToProjLine N g₁ = sl2ToProjLine N ((g₁ * g₂⁻¹) * g₂) := by group
      _ = projLineActRight (sl2ToProjLine N (g₁ * g₂⁻¹)) g₂ := sl2ToProjLine_mul N _ _
      _ = sl2ToProjLine N g₂ := by rw [h]; rfl

private theorem prime_dvd_finset_prod_nat {q : ℕ} (hq : q.Prime) (s : Finset ℕ)
    (hd : q ∣ ∏ r ∈ s, r) : ∃ r ∈ s, q ∣ r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hq.dvd_mul.mp hd with hqa | hqt
    · exact ⟨a, Finset.mem_insert_self a t, hqa⟩
    · obtain ⟨r, hr, hqr⟩ := ih hqt; exact ⟨r, Finset.mem_insert_of_mem hr, hqr⟩

private theorem exists_coprime_int_lift {N : ℕ} [NeZero N] (p : ProjLinePair N) :
    ∃ c' d' : ℤ, (c' : ZMod N) = p.c ∧ (d' : ZMod N) = p.d ∧ IsCoprime c' d' := by
  set c₀ : ℕ := p.c.val; set d₀ : ℕ := p.d.val
  have hgcdN : Nat.Coprime (Nat.gcd c₀ d₀) N := by
    obtain ⟨u, v, huv⟩ := p.unimodular
    have hval : ((u.val * c₀ + v.val * d₀ : ℕ) : ZMod N) = 1 := by simp [c₀, d₀, huv]
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hval
    have hg1 : Nat.gcd (Nat.gcd c₀ d₀) N ∣ u.val * c₀ + v.val * d₀ :=
      dvd_add (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) _)
        (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) _)
    exact Nat.eq_one_of_dvd_one
      ((Nat.ModEq.dvd_iff (hval.of_dvd (Nat.gcd_dvd_right _ _)) (dvd_refl _)).mp hg1)
  by_cases hd0 : d₀ = 0
  · have hcN : Nat.Coprime c₀ N := by simpa [hd0] using hgcdN
    refine ⟨(c₀ : ℤ), (N : ℤ), by simp [c₀], ?_,
      Nat.isCoprime_iff_coprime.mpr (by simpa using hcN)⟩
    have : p.d = 0 := by rw [← ZMod.natCast_zmod_val p.d]; simp [d₀, hd0]
    simp [this]
  · set k : ℕ := ∏ q ∈ d₀.primeFactors.filter (fun q ↦ ¬ q ∣ c₀), q
    have hcop : Nat.Coprime (c₀ + k * N) d₀ := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hq_sum : q ∣ c₀ + k * N := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
      have hq_d : q ∣ d₀ := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
      have hq_mem : q ∈ d₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_d, hd0⟩
      by_cases hqc : q ∣ c₀
      · rcases hq_prime.dvd_mul.mp ((Nat.dvd_add_right hqc).mp hq_sum) with hqk | hqN
        · obtain ⟨r, hr_mem, hqr⟩ := prime_dvd_finset_prod_nat hq_prime _ hqk
          rw [Finset.mem_filter] at hr_mem
          have heq : q = r :=
            (Nat.prime_dvd_prime_iff_eq hq_prime (Nat.prime_of_mem_primeFactors hr_mem.1)).mp hqr
          exact hr_mem.2 (heq ▸ hqc)
        · exact hq_prime.not_dvd_one
            (hgcdN.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd hqc hq_d) hqN)
      · exact hqc ((Nat.dvd_add_left (dvd_mul_of_dvd_left
          (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hq_mem, hqc⟩)) N)).mp hq_sum)
    exact ⟨((c₀ + k * N : ℕ) : ℤ), (d₀ : ℤ), by simp [c₀], by simp [d₀],
      Nat.isCoprime_iff_coprime.mpr (by simpa using hcop)⟩

/-- **Surjectivity of `sl2ToProjLine`**: for every `N ≥ 1`, every point of `ℙ¹(ℤ / Nℤ)` arises as
the bottom row of an element of `SL(2, ℤ)`. -/
theorem sl2ToProjLine_surjective (N : ℕ) [NeZero N] : Function.Surjective (sl2ToProjLine N) := by
  intro x; refine Quotient.inductionOn x fun p ↦ ?_
  obtain ⟨c', d', hc', hd', hcop⟩ := exists_coprime_int_lift p
  obtain ⟨b', a', hbez⟩ := hcop
  let g : SL(2, ℤ) := ⟨!![a', -b'; c', d'], by rw [Matrix.det_fin_two]; simp; linarith⟩
  refine ⟨g, ?_⟩
  rw [sl2ToProjLine, baseProjPoint, projLineActRight_mk]; congr 1
  ext <;> simp [ProjLinePair.actRight, ProjLinePair.base, g, hc', hd']

/-- Right-coset equivalence relation `Γ₀(N) · g₁ = Γ₀(N) · g₂` on `SL(2, ℤ)`. -/
@[expose] def gamma0RightCosetSetoid (N : ℕ) : Setoid SL(2, ℤ) where
  r g₁ g₂ := g₁ * g₂⁻¹ ∈ CongruenceSubgroup.Gamma0 N
  iseqv :=
    ⟨fun g ↦ by rw [mul_inv_cancel]; exact (CongruenceSubgroup.Gamma0 N).one_mem,
     fun h ↦ by simpa [_root_.mul_inv_rev, inv_inv] using (CongruenceSubgroup.Gamma0 N).inv_mem h,
     fun h₁ h₂ ↦ by simpa [mul_assoc] using (CongruenceSubgroup.Gamma0 N).mul_mem h₁ h₂⟩

/-- **Canonical right-coset bijection `Γ₀(N) \ SL(2, ℤ) ≃ ℙ¹(ℤ / Nℤ)`** for every `N ≥ 1`. -/
@[expose] noncomputable def gamma0RightCosetEquivProjLine (N : ℕ) [NeZero N] :
    Quotient (gamma0RightCosetSetoid N) ≃ ProjLineZMod N :=
  Equiv.ofBijective
    (Quotient.lift (sl2ToProjLine N) fun g₁ g₂ h ↦ (sl2ToProjLine_eq_iff N g₁ g₂).mpr h)
    ⟨fun x y h ↦ Quotient.inductionOn₂ x y
        (fun g₁ g₂ h' ↦ Quotient.sound ((sl2ToProjLine_eq_iff N g₁ g₂).mp h')) h,
     fun z ↦ by obtain ⟨g, rfl⟩ := sl2ToProjLine_surjective N z; exact ⟨Quotient.mk _ g, rfl⟩⟩

/-- Canonical affine point `[(1 : k)] ∈ ℙ¹(ℤ / Nℤ)` for `k ∈ ℤ / Nℤ`. -/
@[expose] def projLineAffine {N : ℕ} (k : ZMod N) : ProjLineZMod N :=
  projLineMk ⟨1, k, isCoprime_one_left⟩

/-- Equivalence `Option (ZMod p) ≃ ProjLineZMod p` for prime `p`. -/
@[expose] noncomputable def projLineZModPrimeEquiv (p : ℕ) [Fact p.Prime] :
    Option (ZMod p) ≃ ProjLineZMod p :=
  Equiv.ofBijective
    (fun o ↦ match o with | Option.none => baseProjPoint p | Option.some k => projLineAffine k)
    ⟨by
      rintro (⟨⟩ | k₁) (⟨⟩ | k₂) h
      · rfl
      · exfalso; rcases Quotient.exact h with ⟨u, hc, _⟩
        simp only [ProjLinePair.base, mul_zero] at hc; exact zero_ne_one hc
      · exfalso; rcases Quotient.exact h with ⟨u, hc, _⟩
        simp only [ProjLinePair.base, mul_one] at hc; exact u.ne_zero hc
      · congr 1; rcases Quotient.exact h with ⟨u, hc, hd⟩
        simp only [mul_one] at hc; simpa [hc] using hd,
     by
      intro x; refine Quotient.inductionOn x fun q ↦ ?_
      by_cases hc : q.c = 0
      · have hd : q.d ≠ 0 := fun hd0 ↦ by
          obtain ⟨u, v, huv⟩ := q.unimodular; simp [hc, hd0] at huv
        exact ⟨Option.none, Quotient.sound
          ⟨Units.mk0 q.d hd, by simp [ProjLinePair.base, hc], by simp [ProjLinePair.base]⟩⟩
      · exact ⟨Option.some (q.c⁻¹ * q.d), Quotient.sound
          ⟨Units.mk0 q.c hc, by simp, by simp [← mul_assoc, mul_inv_cancel₀ hc]⟩⟩⟩

/-- For every prime `p`, `ProjLineZMod p` is finite of cardinality `p + 1`. -/
noncomputable instance instFintypeProjLineZModPrime (p : ℕ) [Fact p.Prime] :
    Fintype (ProjLineZMod p) :=
  Fintype.ofEquiv (Option (ZMod p)) (projLineZModPrimeEquiv p)

theorem card_projLineZMod_prime (p : ℕ) [Fact p.Prime] :
    Fintype.card (ProjLineZMod p) = p + 1 := by
  rw [Fintype.card_congr (projLineZModPrimeEquiv p).symm, Fintype.card_option, ZMod.card]

/-- `S` acts as an involution on `ProjLineZMod N`: `(x · S) · S = x`. -/
theorem projLineActRight_matS_sq {N : ℕ} (x : ProjLineZMod N) :
    projLineActRight (projLineActRight x matS) matS = x := by
  rw [← projLineActRight_mul, ← sq, matS_sq, projLineActRight_neg, projLineActRight_one]

/-- `U` acts with order dividing `3` on `ProjLineZMod N`: `((x · U) · U) · U = x`. -/
theorem projLineActRight_matU_cube {N : ℕ} (x : ProjLineZMod N) :
    projLineActRight (projLineActRight (projLineActRight x matU) matU) matU = x := by
  rw [← projLineActRight_mul, ← projLineActRight_mul, ← sq, ← pow_succ', matU_cube,
    projLineActRight_one]

/-- Subgroup of `ModularSymbol` generated by all `Γ`-coboundaries `g • x - x` (`g ∈ Γ`). -/
@[expose] noncomputable def gammaRelSubgroup (Γ : Subgroup SL(2, ℤ)) : AddSubgroup ModularSymbol :=
  AddSubgroup.closure { y | ∃ g ∈ Γ, ∃ x : ModularSymbol, y = g • x - x }
/-- Level-`Γ` modular symbol coinvariant group `𝓜₂(Γ) = ModularSymbol ⧸ ⟨g • x - x | g ∈ Γ⟩`. -/
abbrev ModularSymbolQuot (Γ : Subgroup SL(2, ℤ)) : Type := ModularSymbol ⧸ gammaRelSubgroup Γ
/-- Canonical quotient projection `ModularSymbol →+ ModularSymbolQuot Γ`. -/
@[expose] noncomputable def toModularSymbolQuot (Γ : Subgroup SL(2, ℤ)) :
    ModularSymbol →+ ModularSymbolQuot Γ := QuotientAddGroup.mk' (gammaRelSubgroup Γ)
/-- Level-`Γ` modular symbol `{α, β}_Γ`. -/
@[expose] noncomputable def modSymQuot (Γ : Subgroup SL(2, ℤ)) (α β : Cusp) :
    ModularSymbolQuot Γ := toModularSymbolQuot Γ (modSym α β)
/-- `Γ`-invariance in `ModularSymbolQuot Γ`: `[g • x]_Γ = [x]_Γ` for every `g ∈ Γ`. -/
theorem toModularSymbolQuot_smul (Γ : Subgroup SL(2, ℤ)) {g : SL(2, ℤ)} (hg : g ∈ Γ)
    (x : ModularSymbol) : toModularSymbolQuot Γ (g • x) = toModularSymbolQuot Γ x := by
  apply sub_eq_zero.mp
  rw [← map_sub, toModularSymbolQuot, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨g, hg, x, rfl⟩
theorem modSymQuot_smul (Γ : Subgroup SL(2, ℤ)) {g : SL(2, ℤ)} (hg : g ∈ Γ) (α β : Cusp) :
    modSymQuot Γ (sl2CuspAct g α) (sl2CuspAct g β) = modSymQuot Γ α β := by
  simpa [modSymQuot] using toModularSymbolQuot_smul Γ hg (modSym α β)
/-- Universal property of `ModularSymbolQuot Γ`: any `Γ`-invariant additive homomorphism out of
`ModularSymbol` descends uniquely to `ModularSymbolQuot Γ`. -/
@[expose] noncomputable def ModularSymbolQuot.lift {Γ : Subgroup SL(2, ℤ)} {A : Type*}
    [AddCommGroup A] (φ : ModularSymbol →+ A) (hΓ : ∀ g ∈ Γ, ∀ x, φ (g • x) = φ x) :
    ModularSymbolQuot Γ →+ A :=
  QuotientAddGroup.lift (gammaRelSubgroup Γ) φ (by
    rw [gammaRelSubgroup, AddSubgroup.closure_le]
    rintro y ⟨g, hg, x, rfl⟩; simp [AddMonoidHom.mem_ker, hΓ g hg x])
@[simp] theorem ModularSymbolQuot.lift_toModularSymbolQuot {Γ : Subgroup SL(2, ℤ)} {A : Type*}
    [AddCommGroup A] (φ : ModularSymbol →+ A) (hΓ : ∀ g ∈ Γ, ∀ x, φ (g • x) = φ x)
    (x : ModularSymbol) : ModularSymbolQuot.lift φ hΓ (toModularSymbolQuot Γ x) = φ x := rfl
@[simp] theorem ModularSymbolQuot.lift_modSymQuot {Γ : Subgroup SL(2, ℤ)} {A : Type*}
    [AddCommGroup A] (φ : ModularSymbol →+ A) (hΓ : ∀ g ∈ Γ, ∀ x, φ (g • x) = φ x)
    (α β : Cusp) : ModularSymbolQuot.lift φ hΓ (modSymQuot Γ α β) = φ (modSym α β) := rfl
/-- Extensionality for homomorphisms out of `ModularSymbolQuot Γ`. -/
theorem ModularSymbolQuot.hom_ext {Γ : Subgroup SL(2, ℤ)} {A : Type*} [AddCommGroup A]
    {φ ψ : ModularSymbolQuot Γ →+ A}
    (h : ∀ α β, φ (modSymQuot Γ α β) = ψ (modSymQuot Γ α β)) : φ = ψ :=
  AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun y ↦
    congrArg (fun f : ModularSymbol →+ A ↦ f y)
      (ModularSymbol.hom_ext (φ := φ.comp (toModularSymbolQuot Γ))
        (ψ := ψ.comp (toModularSymbolQuot Γ)) h)

/-- **Manin symbol map `ℙ¹(ℤ / Nℤ) → 𝓜₂(Γ₀(N))`**: maps a right coset `[c : d] = sl2ToProjLine N g`
to the class `[g • {0, ∞}]_{Γ₀(N)}`. -/
@[expose] noncomputable def maninSymbol (N : ℕ) [NeZero N] (x : ProjLineZMod N) :
    ModularSymbolQuot (CongruenceSubgroup.Gamma0 N) :=
  toModularSymbolQuot (CongruenceSubgroup.Gamma0 N)
    (unimodularSymbol (Classical.choose (sl2ToProjLine_surjective N x)))

theorem maninSymbol_sl2ToProjLine (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    maninSymbol N (sl2ToProjLine N g) =
      toModularSymbolQuot (CongruenceSubgroup.Gamma0 N) (unimodularSymbol g) := by
  set g₀ := Classical.choose (sl2ToProjLine_surjective N (sl2ToProjLine N g))
  have hmem : g₀ * g⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
    (sl2ToProjLine_eq_iff N g₀ g).mp
      (Classical.choose_spec (sl2ToProjLine_surjective N (sl2ToProjLine N g)))
  have hEq : g₀ = (g₀ * g⁻¹) * g := by group
  change toModularSymbolQuot _ (unimodularSymbol g₀) = _
  rw [hEq, unimodularSymbol_mul, toModularSymbolQuot_smul _ hmem]

/-- **Manin two-term relation on `ℙ¹(ℤ / Nℤ)`**:
`maninSymbol N x + maninSymbol N (x · S) = 0`. -/
theorem maninSymbol_two_term (N : ℕ) [NeZero N] (x : ProjLineZMod N) :
    maninSymbol N x + maninSymbol N (projLineActRight x matS) = 0 := by
  obtain ⟨g, rfl⟩ := sl2ToProjLine_surjective N x
  rw [← sl2ToProjLine_mul, maninSymbol_sl2ToProjLine, maninSymbol_sl2ToProjLine, ← map_add,
    manin_two_term, map_zero]

/-- **Manin three-term relation on `ℙ¹(ℤ / Nℤ)`**:
`maninSymbol N x + maninSymbol N (x · U) + maninSymbol N (x · U ^ 2) = 0`. -/
theorem maninSymbol_three_term (N : ℕ) [NeZero N] (x : ProjLineZMod N) :
    maninSymbol N x + maninSymbol N (projLineActRight x matU) +
      maninSymbol N (projLineActRight x (matU ^ 2)) = 0 := by
  obtain ⟨g, rfl⟩ := sl2ToProjLine_surjective N x
  rw [← sl2ToProjLine_mul, ← sl2ToProjLine_mul, maninSymbol_sl2ToProjLine,
    maninSymbol_sl2ToProjLine, maninSymbol_sl2ToProjLine, ← map_add, ← map_add,
    manin_three_term, map_zero]

/-- **Manin generation of `𝓜₂(Γ₀(N))`**: the images of `maninSymbol N : ℙ¹(ℤ / Nℤ) → 𝓜₂(Γ₀(N))`
generate the entire level-`N` modular symbol group. -/
theorem maninSymbol_span_eq_top (N : ℕ) [NeZero N] :
    AddSubgroup.closure (Set.range (maninSymbol N)) = ⊤ := by
  rw [eq_top_iff]; intro y _
  refine QuotientAddGroup.induction_on y fun x ↦ ?_
  change toModularSymbolQuot (CongruenceSubgroup.Gamma0 N) x ∈
    AddSubgroup.closure (Set.range (maninSymbol N))
  have hx : x ∈ unimodularSpan := by rw [unimodularSpan_eq_top]; trivial
  refine AddSubgroup.closure_induction (k := Set.range unimodularSymbol)
    (fun z hz ↦ ?_) (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact AddSubgroup.add_mem _ hu hv)
    (fun _ _ hu ↦ by rw [map_neg]; exact AddSubgroup.neg_mem _ hu) hx
  rcases hz with ⟨g, rfl⟩
  rw [← maninSymbol_sl2ToProjLine N g]
  exact AddSubgroup.subset_closure ⟨sl2ToProjLine N g, rfl⟩

end ProjLineAndManinSymbols

/-! ### 6. Closed 0-Binder Concrete Realizations and Sharp Counterexamples -/

section ConcreteRealizations

private theorem euclidCF_step_not_dvd {a : ℤ} {b : ℕ} (hb : 0 < b) (hnd : ¬ ((b : ℤ) ∣ a))
    (q : ℤ) (r : ℕ) (hq : a / (b : ℤ) = q) (hr : (a % (b : ℤ)).toNat = r) :
    euclidCF a b = q :: euclidCF (b : ℤ) r := by rw [euclidCF_of_not_dvd hb hnd, hq, hr]

private theorem unimodularSymbol_mk_eq {a b c d : ℤ} (h : (!![a, b; c, d] : Matrix _ _ ℤ).det = 1) :
    unimodularSymbol ⟨!![a, b; c, d], h⟩ = modSym (cuspOfPair b d) (cuspOfPair a c) :=
  unimodularSymbol_eq ⟨!![a, b; c, d], h⟩

/-- **Concrete realization 1**: explicit Euclidean continued fraction `[0, 2, 3]` and 3-term
`SL(2, ℤ)` unimodular decomposition of `{3 / 7, ∞}`. -/
theorem cf_unimodular_decomp_three_sevenths :
    euclidCF 3 7 = [0, 2, 3] ∧
      modSym ((3 / 7 : ℚ) : Cusp) ∞ =
        unimodularSymbol ⟨!![1, 0; 0, 1], by decide⟩ +
        unimodularSymbol ⟨!![0, -1; 1, -2], by decide⟩ +
        unimodularSymbol ⟨!![1, 3; 2, 7], by decide⟩ := by
  have hcf : euclidCF 3 7 = [0, 2, 3] := by
    rw [euclidCF_step_not_dvd (by decide) (by decide) 0 3 (by decide) (by decide),
      euclidCF_step_not_dvd (by decide) (by decide) 2 1 (by decide) (by decide),
      euclidCF_of_dvd (by decide) (by decide)]; decide
  refine ⟨hcf, ?_⟩
  simp only [unimodularSymbol_mk_eq, cuspOfPair, ↓reduceIte, Int.cast_zero, Int.cast_one,
    Int.cast_neg, Int.cast_ofNat, div_one, neg_div_neg_eq, show (1 : ℤ) ≠ 0 by decide,
    show (-2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 0 by decide, show (7 : ℤ) ≠ 0 by decide]
  have t1 := modSym_chasles ((3 / 7 : ℚ) : Cusp) ((1 / 2 : ℚ) : Cusp) ((0 : ℚ) : Cusp)
  have t2 := modSym_chasles ((3 / 7 : ℚ) : Cusp) ((0 : ℚ) : Cusp) ∞
  rw [← t2, ← t1]; abel

/-- **Concrete realization 2**: explicit Euclidean continued fraction `[0, 2, 1, 1, 2]` and 5-term
`SL(2, ℤ)` unimodular decomposition of `{5 / 13, ∞}`. -/
theorem cf_unimodular_decomp_five_thirteenths :
    euclidCF 5 13 = [0, 2, 1, 1, 2] ∧
      modSym ((5 / 13 : ℚ) : Cusp) ∞ =
        unimodularSymbol ⟨!![1, 0; 0, 1], by decide⟩ +
        unimodularSymbol ⟨!![0, -1; 1, -2], by decide⟩ +
        unimodularSymbol ⟨!![1, 1; 2, 3], by decide⟩ +
        unimodularSymbol ⟨!![1, -2; 3, -5], by decide⟩ +
        unimodularSymbol ⟨!![2, 5; 5, 13], by decide⟩ := by
  have hcf : euclidCF 5 13 = [0, 2, 1, 1, 2] := by
    rw [euclidCF_step_not_dvd (by decide) (by decide) 0 5 (by decide) (by decide),
      euclidCF_step_not_dvd (by decide) (by decide) 2 3 (by decide) (by decide),
      euclidCF_step_not_dvd (by decide) (by decide) 1 2 (by decide) (by decide),
      euclidCF_step_not_dvd (by decide) (by decide) 1 1 (by decide) (by decide),
      euclidCF_of_dvd (by decide) (by decide)]; decide
  refine ⟨hcf, ?_⟩
  simp only [unimodularSymbol_mk_eq, cuspOfPair, ↓reduceIte, Int.cast_zero, Int.cast_one,
    Int.cast_neg, Int.cast_ofNat, div_one, neg_div_neg_eq, show (1 : ℤ) ≠ 0 by decide,
    show (-2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 0 by decide,
    show (-5 : ℤ) ≠ 0 by decide, show (5 : ℤ) ≠ 0 by decide, show (13 : ℤ) ≠ 0 by decide]
  have t1 := modSym_chasles ((5 / 13 : ℚ) : Cusp) ((2 / 5 : ℚ) : Cusp) ((1 / 3 : ℚ) : Cusp)
  have t2 := modSym_chasles ((5 / 13 : ℚ) : Cusp) ((1 / 3 : ℚ) : Cusp) ((1 / 2 : ℚ) : Cusp)
  have t3 := modSym_chasles ((5 / 13 : ℚ) : Cusp) ((1 / 2 : ℚ) : Cusp) ((0 : ℚ) : Cusp)
  have t4 := modSym_chasles ((5 / 13 : ℚ) : Cusp) ((0 : ℚ) : Cusp) ∞
  rw [← t4, ← t3, ← t2, ← t1]; abel

/-- **Concrete realization 3**: explicit Euclidean continued fraction `[0, 2, 1, 1, 1, 2]` and
6-term `SL(2, ℤ)` unimodular decomposition of the Fibonacci ratio `{8 / 21, ∞}`. -/
theorem cf_unimodular_decomp_eight_twentyfirsts :
    euclidCF 8 21 = [0, 2, 1, 1, 1, 2] ∧
      modSym ((8 / 21 : ℚ) : Cusp) ∞ =
        unimodularSymbol ⟨!![1, 0; 0, 1], by decide⟩ +
        unimodularSymbol ⟨!![0, -1; 1, -2], by decide⟩ +
        unimodularSymbol ⟨!![1, 1; 2, 3], by decide⟩ +
        unimodularSymbol ⟨!![1, -2; 3, -5], by decide⟩ +
        unimodularSymbol ⟨!![2, 3; 5, 8], by decide⟩ +
        unimodularSymbol ⟨!![3, -8; 8, -21], by decide⟩ := by
  have hcf : euclidCF 8 21 = [0, 2, 1, 1, 1, 2] := by
    rw [euclidCF_step_not_dvd (by decide) (by decide) 0 8 (by decide) (by decide),
      euclidCF_step_not_dvd (by decide) (by decide) 2 5 (by decide) (by decide),
      euclidCF_step_not_dvd (by decide) (by decide) 1 3 (by decide) (by decide),
      euclidCF_step_not_dvd (by decide) (by decide) 1 2 (by decide) (by decide),
      euclidCF_step_not_dvd (by decide) (by decide) 1 1 (by decide) (by decide),
      euclidCF_of_dvd (by decide) (by decide)]; decide
  refine ⟨hcf, ?_⟩
  simp only [unimodularSymbol_mk_eq, cuspOfPair, ↓reduceIte, Int.cast_zero, Int.cast_one,
    Int.cast_neg, Int.cast_ofNat, div_one, neg_div_neg_eq, show (1 : ℤ) ≠ 0 by decide,
    show (-2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 0 by decide,
    show (-5 : ℤ) ≠ 0 by decide, show (5 : ℤ) ≠ 0 by decide, show (8 : ℤ) ≠ 0 by decide,
    show (-21 : ℤ) ≠ 0 by decide]
  have t1 := modSym_chasles ((8 / 21 : ℚ) : Cusp) ((3 / 8 : ℚ) : Cusp) ((2 / 5 : ℚ) : Cusp)
  have t2 := modSym_chasles ((8 / 21 : ℚ) : Cusp) ((2 / 5 : ℚ) : Cusp) ((1 / 3 : ℚ) : Cusp)
  have t3 := modSym_chasles ((8 / 21 : ℚ) : Cusp) ((1 / 3 : ℚ) : Cusp) ((1 / 2 : ℚ) : Cusp)
  have t4 := modSym_chasles ((8 / 21 : ℚ) : Cusp) ((1 / 2 : ℚ) : Cusp) ((0 : ℚ) : Cusp)
  have t5 := modSym_chasles ((8 / 21 : ℚ) : Cusp) ((0 : ℚ) : Cusp) ∞
  rw [← t5, ← t4, ← t3, ← t2, ← t1]; abel

private theorem projLineActRight_affine_eq {N : ℕ} {k l u v : ZMod N} {g : SL(2, ℤ)}
    (huv : u * v = 1) (hc : u * ((g 0 0 : ZMod N) + k * (g 1 0 : ZMod N)) = 1)
    (hd : u * ((g 0 1 : ZMod N) + k * (g 1 1 : ZMod N)) = l) :
    projLineActRight (projLineAffine k) g = projLineAffine l :=
  Quotient.sound ⟨Units.mkOfMulEqOne u v huv, by simpa [ProjLinePair.actRight] using hc,
    by simpa [ProjLinePair.actRight] using hd⟩

/-- **Concrete realization 4**: explicit cardinality `|ℙ¹(ℤ / 7ℤ)| = 8` and explicit Manin `S`
and `U` torsion orbits and symbol relations on `ℙ¹(ℤ / 7ℤ)`. -/
theorem manin_torsion_projLine_zmod7 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    Fintype.card (ProjLineZMod 7) = 8 ∧
      projLineActRight (projLineAffine (2 : ZMod 7)) matS = projLineAffine (3 : ZMod 7) ∧
      projLineActRight (projLineAffine (3 : ZMod 7)) matS = projLineAffine (2 : ZMod 7) ∧
      projLineActRight (baseProjPoint 7) matU = projLineAffine (-1 : ZMod 7) ∧
      projLineActRight (projLineAffine (-1 : ZMod 7)) matU = projLineAffine (0 : ZMod 7) ∧
      projLineActRight (projLineAffine (0 : ZMod 7)) matU = baseProjPoint 7 ∧
      maninSymbol 7 (projLineAffine (2 : ZMod 7)) +
        maninSymbol 7 (projLineAffine (3 : ZMod 7)) = 0 ∧
      maninSymbol 7 (baseProjPoint 7) + maninSymbol 7 (projLineAffine (-1 : ZMod 7)) +
        maninSymbol 7 (projLineAffine (0 : ZMod 7)) = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hS23 : projLineActRight (projLineAffine (2 : ZMod 7)) matS =
      projLineAffine (3 : ZMod 7) :=
    projLineActRight_affine_eq (u := (4 : ZMod 7)) (v := 2) rfl rfl rfl
  have hS32 : projLineActRight (projLineAffine (3 : ZMod 7)) matS =
      projLineAffine (2 : ZMod 7) := by rw [← hS23, projLineActRight_matS_sq]
  have hU1 : projLineActRight (baseProjPoint 7) matU = projLineAffine (-1 : ZMod 7) :=
    Quotient.sound ⟨1, by simp [ProjLinePair.actRight, ProjLinePair.base],
      by simp [ProjLinePair.actRight, ProjLinePair.base]⟩
  have hU2 : projLineActRight (projLineAffine (-1 : ZMod 7)) matU =
      projLineAffine (0 : ZMod 7) :=
    projLineActRight_affine_eq (u := (-1 : ZMod 7)) (v := -1) (by ring)
      (by simp [coe_matU]) (by simp [coe_matU])
  have hU3 : projLineActRight (projLineAffine (0 : ZMod 7)) matU = baseProjPoint 7 := by
    rw [← hU2, ← hU1, projLineActRight_matU_cube]
  have hU2_sq : projLineActRight (baseProjPoint 7) (matU ^ 2) = projLineAffine (0 : ZMod 7) := by
    rw [sq, projLineActRight_mul, hU1, hU2]
  refine ⟨card_projLineZMod_prime 7, hS23, hS32, hU1, hU2, hU3, ?_, ?_⟩
  · rw [← hS23]; exact maninSymbol_two_term 7 (projLineAffine (2 : ZMod 7))
  · rw [← hU1, ← hU2_sq]; exact maninSymbol_three_term 7 (baseProjPoint 7)

/-- **Concrete realization 5**: explicit cardinality `|ℙ¹(ℤ / 11ℤ)| = 12` and explicit Manin `S`
and `U` torsion orbits and symbol relations on `ℙ¹(ℤ / 11ℤ)`. -/
theorem manin_torsion_projLine_zmod11 :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    Fintype.card (ProjLineZMod 11) = 12 ∧
      projLineActRight (projLineAffine (2 : ZMod 11)) matS = projLineAffine (5 : ZMod 11) ∧
      projLineActRight (projLineAffine (5 : ZMod 11)) matS = projLineAffine (2 : ZMod 11) ∧
      projLineActRight (projLineAffine (3 : ZMod 11)) matU = projLineAffine (6 : ZMod 11) ∧
      projLineActRight (projLineAffine (6 : ZMod 11)) matU = projLineAffine (8 : ZMod 11) ∧
      projLineActRight (projLineAffine (8 : ZMod 11)) matU = projLineAffine (3 : ZMod 11) ∧
      maninSymbol 11 (projLineAffine (2 : ZMod 11)) +
        maninSymbol 11 (projLineAffine (5 : ZMod 11)) = 0 ∧
      maninSymbol 11 (projLineAffine (3 : ZMod 11)) +
        maninSymbol 11 (projLineAffine (6 : ZMod 11)) +
        maninSymbol 11 (projLineAffine (8 : ZMod 11)) = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hS25 : projLineActRight (projLineAffine (2 : ZMod 11)) matS =
      projLineAffine (5 : ZMod 11) :=
    projLineActRight_affine_eq (u := (6 : ZMod 11)) (v := 2) rfl rfl rfl
  have hS52 : projLineActRight (projLineAffine (5 : ZMod 11)) matS =
      projLineAffine (2 : ZMod 11) := by rw [← hS25, projLineActRight_matS_sq]
  have hU36 : projLineActRight (projLineAffine (3 : ZMod 11)) matU =
      projLineAffine (6 : ZMod 11) :=
    projLineActRight_affine_eq (u := (4 : ZMod 11)) (v := 3) rfl rfl rfl
  have hU68 : projLineActRight (projLineAffine (6 : ZMod 11)) matU =
      projLineAffine (8 : ZMod 11) :=
    projLineActRight_affine_eq (u := (2 : ZMod 11)) (v := 6) rfl rfl rfl
  have hU83 : projLineActRight (projLineAffine (8 : ZMod 11)) matU =
      projLineAffine (3 : ZMod 11) := by rw [← hU68, ← hU36, projLineActRight_matU_cube]
  have hU3_sq : projLineActRight (projLineAffine (3 : ZMod 11)) (matU ^ 2) =
      projLineAffine (8 : ZMod 11) := by rw [sq, projLineActRight_mul, hU36, hU68]
  refine ⟨card_projLineZMod_prime 11, hS25, hS52, hU36, hU68, hU83, ?_, ?_⟩
  · rw [← hS25]; exact maninSymbol_two_term 11 (projLineAffine (2 : ZMod 11))
  · rw [← hU36, ← hU3_sq]; exact maninSymbol_three_term 11 (projLineAffine (3 : ZMod 11))

/-- **Sharp counterexample 1 (non-unimodular determinant fails `SL(2, ℤ)` step)**:
`!![2, 0; 0, 1]` and `!![1, 3; 2, 8]` both have determinant `2 ≠ 1`, so neither lies in
`SL(2, ℤ)` nor can occur as an `SL(2, ℤ)` unimodular convergent step. -/
theorem non_unimodular_det_two_not_SL2Z :
    (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 2 ∧
      (¬ ∃ g : SL(2, ℤ), (g : Matrix (Fin 2) (Fin 2) ℤ) = !![2, 0; 0, 1]) ∧
      (!![1, 3; 2, 8] : Matrix (Fin 2) (Fin 2) ℤ).det = 2 ∧
      (¬ ∃ g : SL(2, ℤ), (g : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 3; 2, 8]) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rintro ⟨g, hg⟩
    have hd := congrArg Matrix.det hg; rw [g.prop] at hd; norm_num [Matrix.det_fin_two] at hd
  · rintro ⟨g, hg⟩
    have hd := congrArg Matrix.det hg; rw [g.prop] at hd; norm_num [Matrix.det_fin_two] at hd

/-- **Sharp counterexample 2 (omitting the three-term Chasles relation)**: in the
antisymmetry-only quotient `ModularSymbolNoChasles`, the Chasles defect
`[0, 1] + [1, ∞] - [0, ∞]` is strictly nonzero, whereas it vanishes in `ModularSymbol`. -/
theorem omitting_chasles_nonzero_class :
    modSymNoChasles ((0 : ℚ) : Cusp) ((1 : ℚ) : Cusp) +
        modSymNoChasles ((1 : ℚ) : Cusp) ∞ -
        modSymNoChasles ((0 : ℚ) : Cusp) ∞ ≠ 0 ∧
      modSym ((0 : ℚ) : Cusp) ((1 : ℚ) : Cusp) +
        modSym ((1 : ℚ) : Cusp) ∞ -
        modSym ((0 : ℚ) : Cusp) ∞ = 0 := by
  refine ⟨?_, by rw [modSym_chasles, sub_self]⟩
  let f : Cusp × Cusp → ℤ := fun p ↦
    if cuspBeq p.1 ((0 : ℚ) : Cusp) && cuspBeq p.2 ((1 : ℚ) : Cusp) then 1
    else if cuspBeq p.1 ((1 : ℚ) : Cusp) && cuspBeq p.2 ((0 : ℚ) : Cusp) then -1 else 0
  let φ : ModularSymbolNoChasles →+ ℤ :=
    QuotientAddGroup.lift (AddSubgroup.closure antisymmRelSet) (FreeAbelianGroup.lift f) (by
      rw [AddSubgroup.closure_le]
      rintro x ⟨α, β, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of]
      dsimp only [f]
      have hne : ∀ c : Cusp, ¬ (cuspBeq c ((0 : ℚ) : Cusp) = true ∧
          cuspBeq c ((1 : ℚ) : Cusp) = true) := fun c ⟨h0, h1⟩ ↦ by
        have h01 : ((0 : ℚ) : Cusp) = ((1 : ℚ) : Cusp) :=
          ((cuspBeq_eq_true_iff _ _).mp h0).symm.trans ((cuspBeq_eq_true_iff _ _).mp h1)
        norm_num at h01
      cases h1 : cuspBeq α ((0 : ℚ) : Cusp) <;> cases h2 : cuspBeq β ((1 : ℚ) : Cusp) <;>
        cases h3 : cuspBeq α ((1 : ℚ) : Cusp) <;> cases h4 : cuspBeq β ((0 : ℚ) : Cusp) <;>
        simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, add_zero,
          add_neg_cancel, neg_add_cancel]
      exact (hne α ⟨h1, h3⟩).elim)
  intro h0
  have hev := congrArg φ h0
  simp only [map_sub, map_add, map_zero, φ, modSymNoChasles, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of, f, cuspBeq] at hev
  norm_num at hev

/-- **Sharp counterexample 3 (endpoint reversal negates nonzero symbols)**: reversing `{0, ∞}`
yields `{∞, 0} = -{0, ∞}` (with `{0, ∞} ≠ 0` and `{∞, 0} ≠ {0, ∞}`), and likewise reversing
`{0, 1}` yields `{1, 0} = -{0, 1}` (with `{0, 1} ≠ 0` and `{1, 0} ≠ {0, 1}`). -/
theorem reversing_endpoints_negates_nonzero :
    modSym ∞ ((0 : ℚ) : Cusp) = -modSym ((0 : ℚ) : Cusp) ∞ ∧
      modSym ((0 : ℚ) : Cusp) ∞ ≠ 0 ∧
      modSym ∞ ((0 : ℚ) : Cusp) ≠ modSym ((0 : ℚ) : Cusp) ∞ ∧
      modSym ((1 : ℚ) : Cusp) ((0 : ℚ) : Cusp) = -modSym ((0 : ℚ) : Cusp) ((1 : ℚ) : Cusp) ∧
      modSym ((0 : ℚ) : Cusp) ((1 : ℚ) : Cusp) ≠ 0 ∧
      modSym ((1 : ℚ) : Cusp) ((0 : ℚ) : Cusp) ≠
        modSym ((0 : ℚ) : Cusp) ((1 : ℚ) : Cusp) := by
  have hne : ((0 : ℚ) : Cusp) ≠ ∞ := coe_ne_infty 0
  have hne01 : ((0 : ℚ) : Cusp) ≠ ((1 : ℚ) : Cusp) := by norm_num
  exact ⟨modSym_swap _ _, modSym_ne_zero_of_ne hne, modSym_swap_ne_of_ne hne,
    modSym_swap _ _, modSym_ne_zero_of_ne hne01, modSym_swap_ne_of_ne hne01⟩

end ConcreteRealizations

end PaperLib.NumberTheory.Automorphic.ModularSymbolManin
