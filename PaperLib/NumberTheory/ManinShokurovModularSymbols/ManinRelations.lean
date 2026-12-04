/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Boundary
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Manin

/-!
# Manin Symbols, Unimodular Presentation, and Continued-Fraction Reduction

This module develops the finite Manin-symbol presentation of the modular symbol module
`TauCeti.ModularSymbols R Γ w` (`M_k(Γ; R)` with `k = w + 2`) for any subgroup
`Γ ≤ SL(2, ℤ)` and any commutative ring `R`, proving Manin's exact 2-term (`σ`) and
3-term (`τ`) kernel characterization and constructing explicit continued-fraction
unimodular chains decomposing any symbol `{0, a / c} ⊗ P` into Manin symbols.

## Main definitions

* `ModularForm.ModularSymbols.homogeneousSubmoduleZeroEquiv`: the `R`-linear
  equivalence `Sym⁰(R²) ≃ₗ[R] R` for weight `k = 2` (`w = 0`).
* `ModularForm.ModularSymbols.unimodularChain` and
  `ModularForm.ModularSymbols.unimodularChainFromZero`: recursive continued-fraction
  unimodular matrix chains connecting `∞` and `0` to any rational cusp `q : ℚ`.
* `ModularForm.ModularSymbols.maninSigmaBase`, `ModularForm.ModularSymbols.maninTauBase`,
  `ModularForm.ModularSymbols.UnimodularPresentation`: the universal `SL(2, ℤ)`-module
  modulo the 2-term and 3-term relations, isomorphic to `Div⁰(ℙ¹(ℚ))`.
* `ModularForm.ModularSymbols.ManinPreSpace`,
  `ModularForm.ModularSymbols.maninKernelSubmodule`,
  `ModularForm.ModularSymbols.ManinSymbolQuotient`: the `Γ`-coinvariants of
  `R[SL(2, ℤ)] ⊗_R Sym^w(R²)` and their quotient by the exact 2-term and 3-term relations.
* `ModularForm.ModularSymbols.maninSurjection` and
  `ModularForm.ModularSymbols.maninQuotientEquiv`: the Manin symbol surjection and the
  canonical isomorphism `ManinSymbolQuotient R Γ w ≃ₗ[R] ModularSymbols R Γ w`.
* `ModularForm.ModularSymbols.RightCosetSpace`,
  `ModularForm.ModularSymbols.ProjectiveLineZMod`,
  `ModularForm.ModularSymbols.gamma0RightCosetEquiv`: right cosets `Γ \ SL(2, ℤ)` and
  Manin's identification `Γ₀(N) \ SL(2, ℤ) ≃ ℙ¹(ℤ/Nℤ)`.

## References

* Y. I. Manin, *Parabolic points and zeta functions of modular curves*,
  Izv. Akad. Nauk SSSR Ser. Mat. **36** (1972), 19–66, §1.
* W. Stein, *Modular Forms: A Computational Approach*, GSM 79, AMS, 2007, Ch. 3 & §8.2.
-/

public noncomputable section

open MonoidAlgebra MulOpposite MvPolynomial Representation TensorProduct
open Matrix Matrix.SpecialLinearGroup ModularGroup OnePoint CongruenceSubgroup
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups MonoidAlgebra

namespace ModularForm.ModularSymbols

section WeightTwoBinaryForms

variable (R : Type*) [CommRing R]

private lemma mvPolynomial_eq_C_of_isHomogeneous_zero {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous 0) : p = MvPolynomial.C (eval 0 p) := by
  ext d
  by_cases hd : d = 0
  · subst hd
    simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  · have hdeg : Finsupp.degree d ≠ 0 := by
      intro h0
      apply hd
      ext i
      have hsum : ∑ j : Fin 2, d j = 0 := by
        rw [← Finsupp.sum_fintype d (fun _ n ↦ n) (fun _ ↦ rfl)]
        exact h0
      exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    rw [hp.coeff_eq_zero hdeg, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd)]

/-- At weight `k = 2` (`w = 0`), degree-`0` binary forms identify canonically with `R`. -/
def homogeneousSubmoduleZeroEquiv : homogeneousSubmodule (Fin 2) R 0 ≃ₗ[R] R where
  toFun P := eval 0 (P : MvPolynomial (Fin 2) R)
  map_add' P Q := by simp
  map_smul' r P := by simp
  invFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  left_inv P := by
    ext1
    have hp := (MvPolynomial.mem_homogeneousSubmodule 0 (P : MvPolynomial (Fin 2) R)).mp P.2
    exact (mvPolynomial_eq_C_of_isHomogeneous_zero R hp).symm
  right_inv r := by simp

/-- Evaluates `homogeneousSubmoduleZeroEquiv` at the constant term `eval 0 P`. -/
@[simp]
theorem homogeneousSubmoduleZeroEquiv_apply (P : homogeneousSubmodule (Fin 2) R 0) :
    homogeneousSubmoduleZeroEquiv R P = eval 0 (P : MvPolynomial (Fin 2) R) := by
  rw [homogeneousSubmoduleZeroEquiv]; rfl

/-- Embeds `r : R` into `Sym⁰(R²)` via `(homogeneousSubmoduleZeroEquiv R).symm` as `C r`. -/
@[simp]
theorem homogeneousSubmoduleZeroEquiv_symm_apply (r : R) :
    ((homogeneousSubmoduleZeroEquiv R).symm r : MvPolynomial (Fin 2) R) = MvPolynomial.C r := by
  rw [homogeneousSubmoduleZeroEquiv]; rfl

/-- The right matrix action on degree-`0` binary forms `Sym⁰(R²)` is trivial. -/
@[scoped simp]
theorem binaryFormRep_zero_eq_one (M : Matrix (Fin 2) (Fin 2) ℤ) :
    binaryFormRep R 0 (op M) = 1 := by
  refine LinearMap.ext fun P ↦ Subtype.ext ?_
  have hp := (MvPolynomial.mem_homogeneousSubmodule 0 (P : MvPolynomial (Fin 2) R)).mp P.2
  have hcoe : (P : MvPolynomial (Fin 2) R) =
      MvPolynomial.C (eval 0 (P : MvPolynomial (Fin 2) R)) :=
    mvPolynomial_eq_C_of_isHomogeneous_zero R hp
  rw [one_apply_eq_self, coe_binaryFormRep_apply, hcoe]
  simp

/-- The `SL(2, ℤ)`-representation `binaryFormSLRep R 0` on `Sym⁰(R²)` is trivial. -/
@[scoped simp]
theorem binaryFormSLRep_zero_eq_one (g : SL(2, ℤ)) :
    binaryFormSLRep R 0 g = 1 := by
  refine LinearMap.ext fun P ↦ ?_
  rw [binaryFormSLRep_apply, binaryFormRep_zero_eq_one]

end WeightTwoBinaryForms

section ContinuedFractionChains

/-- Strong-induction measure for Euclidean/continued-fraction reduction of rationals:
strictly decreasing positive denominator under `q ↦ -1 / (q - ⌊q⌋)` when `q.den ≠ 1`. -/
private lemma den_inv_sub_floor_lt {q : ℚ} (hq : q.den ≠ 1) :
    (-1 / (q - (⌊q⌋ : ℚ))).den < q.den := by
  have hpos : (0 : ℚ) < q - (⌊q⌋ : ℚ) := by
    refine lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le q)) ?_
    intro heq
    have hqeq : ((⌊q⌋ : ℤ) : ℚ) = q := (sub_eq_zero.mp heq.symm).symm
    have : q.den = 1 := by rw [← hqeq, Rat.den_intCast]
    exact hq this
  have hlt1 : q - (⌊q⌋ : ℚ) < 1 := by
    linarith [Int.lt_floor_add_one q]
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  set r : ℤ := q.num - ⌊q⌋ * (q.den : ℤ)
  have hsub : q - (⌊q⌋ : ℚ) = (r : ℚ) / (q.den : ℚ) := by
    calc
      q - (⌊q⌋ : ℚ) = (q.num : ℚ) / (q.den : ℚ) - (⌊q⌋ : ℚ) := by
        rw [Rat.num_div_den]
      _ = (r : ℚ) / (q.den : ℚ) := by
        simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        field_simp
  have hrpos : 0 < r := by
    have h0 : (0 : ℚ) < (r : ℚ) / (q.den : ℚ) := hsub ▸ hpos
    have hqdpos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
    have hmul : 0 < (r : ℚ) := (div_pos_iff_of_pos_right hqdpos).mp h0
    exact_mod_cast hmul
  have hrlt : r < (q.den : ℤ) := by
    have h1 : (r : ℚ) / (q.den : ℚ) < 1 := hsub ▸ hlt1
    have hqdpos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
    exact_mod_cast (div_lt_one hqdpos).mp h1
  have hr0 : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hrpos.ne'
  have hinv : (-1 / (q - (⌊q⌋ : ℚ))) = Rat.divInt (-(q.den : ℤ)) r := by
    rw [Rat.divInt_eq_div, hsub]
    push_cast
    field_simp
  rw [hinv]
  have hden : ((Rat.divInt (-(q.den : ℤ)) r).den : ℤ) ∣ r := Rat.den_dvd (-(q.den : ℤ)) r
  have hdle : ((Rat.divInt (-(q.den : ℤ)) r).den : ℤ) ≤ r := Int.le_of_dvd hrpos hden
  omega

/-- Explicit unimodular matrix chain from `q : ℚ` to `∞` obtained by iterated continued-fraction
(Euclidean floor-inversion) reduction. Each element `g` moves along `[g • ∞] - [g • 0]`,
telescoping to `[q] - [∞]`. -/
def unimodularChain (q : ℚ) : List SL(2, ℤ) :=
  if _hq : q.den = 1 then
    [T ^ ⌊q⌋ * S]
  else
    let g0 : SL(2, ℤ) := T ^ ⌊q⌋ * S
    (unimodularChain (-1 / (q - (⌊q⌋ : ℚ)))).map (g0 * ·) ++ [g0]
termination_by q.den
decreasing_by
  exact den_inv_sub_floor_lt _hq

/-- Explicit unimodular matrix chain decomposing `{0, q}` (from `0` to `q`) into Manin symbols. -/
def unimodularChainFromZero (q : ℚ) : List SL(2, ℤ) :=
  [S] ++ (unimodularChain q).reverse.map (· * S)

/-- Unfolds `unimodularChain q` when `q` is an integer (`q.den = 1`). -/
lemma unimodularChain_of_den_eq_one {q : ℚ} (hq : q.den = 1) :
    unimodularChain q = [T ^ ⌊q⌋ * S] := by
  rw [unimodularChain, dite_eq_left hq]

/-- Unfolds `unimodularChain q` recursively when `q.den ≠ 1`. -/
lemma unimodularChain_of_den_ne_one {q : ℚ} (hq : q.den ≠ 1) :
    unimodularChain q =
      (unimodularChain (-1 / (q - (⌊q⌋ : ℚ)))).map ((T ^ ⌊q⌋ * S) * ·) ++
        [T ^ ⌊q⌋ * S] := by
  conv_lhs => rw [unimodularChain, dite_eq_right hq]

/-- Action of `T ^ m` on a finite cusp `x : K`. -/
lemma mapGL_T_zpow_smul_coe {K : Type*} [Field K] [DecidableEq K] (m : ℤ) (x : K) :
    mapGL K (T ^ m) • (x : OnePoint K) = ((x + m : K) : OnePoint K) := by
  have hM : ((mapGL K (T ^ m) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![1, (m : K); 0, 1] := by
    rw [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [OnePoint.smul_some_eq_ite, hM]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]
  rw [ite_eq_right one_ne_zero]; simp only [div_one]

/-- `T ^ m` fixes the cusp `∞`. -/
lemma mapGL_T_zpow_smul_infty {K : Type*} [Field K] [DecidableEq K] (m : ℤ) :
    mapGL K (T ^ m) • (∞ : OnePoint K) = ∞ := by
  have hM : ((mapGL K (T ^ m) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![1, (m : K); 0, 1] := by
    rw [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [OnePoint.smul_infty_eq_ite, hM]; simp

/-- Action of `S` on a nonzero finite cusp `x : K` is `-x⁻¹`. -/
lemma mapGL_S_smul_coe {K : Type*} [Field K] [DecidableEq K] {x : K} (hx : x ≠ 0) :
    mapGL K S • (x : OnePoint K) = ((-x⁻¹ : K) : OnePoint K) := by
  have hM : ((mapGL K S : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] := by
    rw [mapGL_coe_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp [coe_S]
  rw [OnePoint.smul_some_eq_ite, hM]; simp [hx, neg_div]

/-- `IsCuspChain a b L` holds when the oriented unimodular edges `g • ∞ → g • 0` for `g ∈ L`
form a contiguous path in `ℙ¹(ℚ)` from `a` to `b`. -/
def IsCuspChain (a b : OnePoint ℚ) : List SL(2, ℤ) → Prop
  | [] => a = b
  | g :: gs => mapGL ℚ g • ∞ = a ∧ IsCuspChain (mapGL ℚ g • (0 : ℚ)) b gs

/-- An empty list is a cusp chain from `a` to `b` iff `a = b`. -/
@[simp] lemma isCuspChain_nil {a b : OnePoint ℚ} : IsCuspChain a b [] ↔ a = b := Iff.rfl

/-- Cons characterization of `IsCuspChain a b (g :: gs)`. -/
@[simp] lemma isCuspChain_cons {a b : OnePoint ℚ} {g : SL(2, ℤ)} {gs : List SL(2, ℤ)} :
    IsCuspChain a b (g :: gs) ↔
      mapGL ℚ g • ∞ = a ∧ IsCuspChain (mapGL ℚ g • (0 : ℚ)) b gs := Iff.rfl

/-- Concatenating contiguous cusp chains `a ↝ b` and `b ↝ c` yields a chain `a ↝ c`. -/
lemma isCuspChain_append {a b c : OnePoint ℚ} {L₁ L₂ : List SL(2, ℤ)}
    (h₁ : IsCuspChain a b L₁) (h₂ : IsCuspChain b c L₂) :
    IsCuspChain a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => rw [isCuspChain_nil] at h₁; subst h₁; exact h₂
  | cons g gs ih => rcases h₁ with ⟨hg, hgs⟩; exact ⟨hg, ih hgs⟩

/-- Left multiplication by `g₀ ∈ SL(2, ℤ)` preserves contiguity of a cusp chain. -/
lemma IsCuspChain.map_mul_left {a b : OnePoint ℚ} {L : List SL(2, ℤ)}
    (h : IsCuspChain a b L) (g₀ : SL(2, ℤ)) :
    IsCuspChain (mapGL ℚ g₀ • a) (mapGL ℚ g₀ • b) (L.map (g₀ * ·)) := by
  induction L generalizing a with
  | nil => rw [isCuspChain_nil] at h; subst h; simp
  | cons g gs ih =>
    rcases h with ⟨hg, hgs⟩
    refine ⟨by rw [map_mul, mul_smul, hg], ?_⟩
    have ih' := ih hgs; rwa [← mul_smul, ← map_mul] at ih'

/-- Reversing a cusp chain and right-multiplying each term by `S` reverses endpoints. -/
lemma IsCuspChain.reverse_map_mul_S {a b : OnePoint ℚ} {L : List SL(2, ℤ)}
    (h : IsCuspChain a b L) :
    IsCuspChain b a (L.reverse.map (· * S)) := by
  induction L generalizing a with
  | nil => rw [isCuspChain_nil] at h; subst h; simp
  | cons g gs ih =>
    rcases h with ⟨hg, hgs⟩
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    refine isCuspChain_append (ih hgs) ?_
    rw [isCuspChain_cons, isCuspChain_nil, map_mul, mul_smul, mapGL_S_smul_infty,
      mul_smul, mapGL_S_smul_zero]
    exact ⟨rfl, hg⟩

/-- The sum of Manin symbols along any contiguous cusp chain from `a` to `b` telescopes to
`symbol Γ a b P`. -/
lemma IsCuspChain.sum_maninSymbol {R : Type*} [CommRing R] (Γ : Subgroup SL(2, ℤ))
    {w : ℕ} {a b : OnePoint ℚ} {L : List SL(2, ℤ)} (h : IsCuspChain a b L)
    (P : homogeneousSubmodule (Fin 2) R w) :
    (L.map fun g ↦ maninSymbol Γ g P).sum = symbol Γ a b P := by
  induction L generalizing a with
  | nil => rw [isCuspChain_nil] at h; subst h; simp
  | cons g gs ih =>
    rcases h with ⟨hg, hgs⟩
    rw [List.map_cons, List.sum_cons, ih hgs, maninSymbol_apply, hg,
      ← LinearMap.add_apply, symbol_add_symbol]

private lemma isCuspChain_unimodularChain_aux (n : ℕ) (q : ℚ) (hn : q.den = n) :
    IsCuspChain (q : OnePoint ℚ) ∞ (unimodularChain q) := by
  induction n using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    subst hn
    by_cases hq : q.den = 1
    · have hqint : (⌊q⌋ : ℚ) = q := by
        have hk : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp hq
        rw [← hk, Int.floor_intCast]
      rw [unimodularChain_of_den_eq_one hq, isCuspChain_cons, isCuspChain_nil]
      refine ⟨?_, ?_⟩
      · rw [map_mul, mul_smul, mapGL_S_smul_infty, mapGL_T_zpow_smul_coe, zero_add, hqint]
      · rw [map_mul, mul_smul, mapGL_S_smul_zero, mapGL_T_zpow_smul_infty]
    · have hlt : (-1 / (q - (⌊q⌋ : ℚ))).den < q.den := den_inv_sub_floor_lt hq
      have hsub_ne : q - (⌊q⌋ : ℚ) ≠ 0 := by
        intro hzero
        have hqeq : ((⌊q⌋ : ℤ) : ℚ) = q := (sub_eq_zero.mp hzero).symm
        exact hq (by rw [← hqeq, Rat.den_intCast])
      let g0 : SL(2, ℤ) := T ^ ⌊q⌋ * S
      let q' : ℚ := -1 / (q - (⌊q⌋ : ℚ))
      have hrec := (ih q'.den hlt q' rfl).map_mul_left g0
      have hq'smul : mapGL ℚ g0 • (q' : OnePoint ℚ) = (q : OnePoint ℚ) := by
        have hq'ne : q' ≠ 0 := div_ne_zero (by norm_num) hsub_ne
        rw [map_mul, mul_smul, mapGL_S_smul_coe hq'ne, mapGL_T_zpow_smul_coe]
        congr 1; simp only [q', neg_div, inv_neg, neg_neg, one_div, inv_inv]; ring
      have hinf : mapGL ℚ g0 • (∞ : OnePoint ℚ) = ((⌊q⌋ : ℚ) : OnePoint ℚ) := by
        rw [map_mul, mul_smul, mapGL_S_smul_infty, mapGL_T_zpow_smul_coe, zero_add]
      have hzero : mapGL ℚ g0 • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
        rw [map_mul, mul_smul, mapGL_S_smul_zero, mapGL_T_zpow_smul_infty]
      rw [hq'smul, hinf] at hrec; rw [unimodularChain_of_den_ne_one hq]
      refine isCuspChain_append hrec ?_
      rw [isCuspChain_cons, isCuspChain_nil]; exact ⟨hinf, hzero⟩

/-- `unimodularChain q` forms a contiguous cusp chain from `q` to `∞`. -/
theorem isCuspChain_unimodularChain (q : ℚ) :
    IsCuspChain (q : OnePoint ℚ) ∞ (unimodularChain q) :=
  isCuspChain_unimodularChain_aux q.den q rfl

/-- `unimodularChainFromZero q` forms a contiguous cusp chain from `0` to `q`. -/
theorem isCuspChain_unimodularChainFromZero (q : ℚ) :
    IsCuspChain ((0 : ℚ) : OnePoint ℚ) (q : OnePoint ℚ) (unimodularChainFromZero q) := by
  rw [unimodularChainFromZero]
  refine isCuspChain_append ?_ (isCuspChain_unimodularChain q).reverse_map_mul_S
  rw [isCuspChain_cons, isCuspChain_nil]
  exact ⟨mapGL_S_smul_infty, mapGL_S_smul_zero⟩

/-- The Manin symbols along `unimodularChain q` sum to `symbol Γ q ∞ P`. -/
theorem sum_maninSymbol_unimodularChain {R : Type*} [CommRing R] (Γ : Subgroup SL(2, ℤ))
    {w : ℕ} (q : ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    ((unimodularChain q).map fun g ↦ maninSymbol Γ g P).sum =
      symbol Γ (q : OnePoint ℚ) ∞ P :=
  (isCuspChain_unimodularChain q).sum_maninSymbol Γ P

/-- The Manin symbols along `unimodularChainFromZero q` sum to `symbol Γ 0 q P`. -/
theorem sum_maninSymbol_unimodularChainFromZero {R : Type*} [CommRing R]
    (Γ : Subgroup SL(2, ℤ)) {w : ℕ} (q : ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    ((unimodularChainFromZero q).map fun g ↦ maninSymbol Γ g P).sum =
      symbol Γ ((0 : ℚ) : OnePoint ℚ) (q : OnePoint ℚ) P :=
  (isCuspChain_unimodularChainFromZero q).sum_maninSymbol Γ P

/-- Scalar boundary evaluation of the `unimodularChainFromZero q` sum equals
`evalCusp R w 0 P - evalCusp R w q P` for even `w`. -/
theorem boundaryEval_sum_unimodularChainFromZero {R : Type*} [CommRing R]
    (Γ : Subgroup SL(2, ℤ)) {w : ℕ} (hw : Even w) (q : ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    boundaryEval Γ hw ((unimodularChainFromZero q).map fun g ↦ maninSymbol Γ g P).sum =
      evalCusp R w ((0 : ℚ) : OnePoint ℚ) P - evalCusp R w (q : OnePoint ℚ) P := by
  rw [sum_maninSymbol_unimodularChainFromZero, boundaryEval_symbol]

end ContinuedFractionChains

section UniversalManinPresentation

variable (R : Type*) [CommRing R]

/-- The 2-term relation element `[g] + [g S]` in `R[SL(2, ℤ)]`. -/
def maninSigmaBase (g : SL(2, ℤ)) : R[SL(2, ℤ)] :=
  MonoidAlgebra.single g (1 : R) + MonoidAlgebra.single (g * S) 1

/-- The 3-term relation element `[g] + [g T S] + [g (T S)^2]` in `R[SL(2, ℤ)]`. -/
def maninTauBase (g : SL(2, ℤ)) : R[SL(2, ℤ)] :=
  MonoidAlgebra.single g (1 : R) + MonoidAlgebra.single (g * (T * S)) 1 +
    MonoidAlgebra.single (g * (T * S) ^ 2) 1

/-- The `R`-submodule of `R[SL(2, ℤ)]` generated by all 2-term (`σ`) and 3-term (`τ`)
Manin relations. -/
def maninRelSubmoduleBase : Submodule R R[SL(2, ℤ)] :=
  Submodule.span R (Set.range (maninSigmaBase R) ∪ Set.range (maninTauBase R))

/-- The universal unimodular `SL(2, ℤ)`-module `R[SL(2, ℤ)] / ⟨σ, τ⟩`. -/
abbrev UnimodularPresentation : Type _ :=
  R[SL(2, ℤ)] ⧸ maninRelSubmoduleBase R

private lemma leftRegular_maninSigmaBase (h g : SL(2, ℤ)) :
    leftRegular R SL(2, ℤ) h (maninSigmaBase R g) = maninSigmaBase R (h * g) := by
  simp only [maninSigmaBase, map_add, leftRegular, Representation.ofMulAction_single,
    smul_eq_mul, mul_assoc]

private lemma leftRegular_maninTauBase (h g : SL(2, ℤ)) :
    leftRegular R SL(2, ℤ) h (maninTauBase R g) = maninTauBase R (h * g) := by
  simp only [maninTauBase, map_add, leftRegular, Representation.ofMulAction_single,
    smul_eq_mul, mul_assoc]

private lemma maninRelSubmoduleBase_le_comap (h : SL(2, ℤ)) :
    maninRelSubmoduleBase R ≤
      (maninRelSubmoduleBase R).comap (leftRegular R SL(2, ℤ) h) := by
  rw [maninRelSubmoduleBase, Submodule.span_le]
  rintro x (⟨g, rfl⟩ | ⟨g, rfl⟩)
  · rw [SetLike.mem_coe, Submodule.mem_comap, leftRegular_maninSigmaBase]
    exact Submodule.subset_span (Or.inl ⟨h * g, rfl⟩)
  · rw [SetLike.mem_coe, Submodule.mem_comap, leftRegular_maninTauBase]
    exact Submodule.subset_span (Or.inr ⟨h * g, rfl⟩)

/-- The canonical left `SL(2, ℤ)`-representation on `UnimodularPresentation R`. -/
def unimodularRep : Representation R SL(2, ℤ) (UnimodularPresentation R) :=
  (leftRegular R SL(2, ℤ)).quotient (maninRelSubmoduleBase R) (maninRelSubmoduleBase_le_comap R)

/-- The image of `g : SL(2, ℤ)` in `UnimodularPresentation R`. -/
def unimodularGen (g : SL(2, ℤ)) : UnimodularPresentation R :=
  Submodule.Quotient.mk (MonoidAlgebra.single g (1 : R))

/-- Action of `h ∈ SL(2, ℤ)` on the generator `unimodularGen R g`. -/
@[simp]
theorem unimodularRep_unimodularGen (h g : SL(2, ℤ)) :
    unimodularRep R h (unimodularGen R g) = unimodularGen R (h * g) := by
  rw [unimodularRep, unimodularGen, unimodularGen, Representation.quotient]
  change Submodule.Quotient.mk (leftRegular R SL(2, ℤ) h (MonoidAlgebra.single g (1 : R))) = _
  rw [leftRegular, Representation.ofMulAction_single, smul_eq_mul]

/-- The 2-term Manin relation `[g * S] = -[g]` in `UnimodularPresentation R`. -/
theorem unimodularGen_mul_S (g : SL(2, ℤ)) :
    unimodularGen R (g * S) = -unimodularGen R g := by
  have hmem : maninSigmaBase R g ∈ maninRelSubmoduleBase R :=
    Submodule.subset_span (Or.inl ⟨g, rfl⟩)
  have hq : (Submodule.Quotient.mk (maninSigmaBase R g) : UnimodularPresentation R) = 0 :=
    (Submodule.Quotient.mk_eq_zero (maninRelSubmoduleBase R)).mpr hmem
  rw [maninSigmaBase, Submodule.Quotient.mk_add] at hq
  exact eq_neg_of_add_eq_zero_right hq

/-- `-I` acts trivially on generators `[g]` of `UnimodularPresentation R`. -/
theorem unimodularGen_neg (g : SL(2, ℤ)) :
    unimodularGen R (-g) = unimodularGen R g := by
  have hmul : g * S * S = -g := by
    rw [mul_assoc, ModularGroup.S_mul_S_eq, mul_neg_one]
  rw [← hmul, unimodularGen_mul_S, unimodularGen_mul_S, neg_neg]

/-- `-h` acts identically to `h` on `UnimodularPresentation R`. -/
@[simp]
theorem unimodularRep_neg (h : SL(2, ℤ)) :
    unimodularRep R (-h) = unimodularRep R h := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction m using MonoidAlgebra.induction_on with
    | of g =>
      change unimodularRep R (-h) (unimodularGen R g) = unimodularRep R h (unimodularGen R g)
      rw [unimodularRep_unimodularGen, unimodularRep_unimodularGen, neg_mul, unimodularGen_neg]
    | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
    | smul r a ha =>
      rw [Submodule.Quotient.mk_smul, LinearMap.map_smul, LinearMap.map_smul, ha]

/-- The 3-term Manin relation `[g] + [g (T * S)] + [g (T * S)^2] = 0` in
`UnimodularPresentation R`. -/
theorem unimodularGen_three_term (g : SL(2, ℤ)) :
    unimodularGen R g + unimodularGen R (g * (T * S)) +
      unimodularGen R (g * (T * S) ^ 2) = 0 := by
  have hmem : maninTauBase R g ∈ maninRelSubmoduleBase R :=
    Submodule.subset_span (Or.inr ⟨g, rfl⟩)
  have hq : (Submodule.Quotient.mk (maninTauBase R g) : UnimodularPresentation R) = 0 :=
    (Submodule.Quotient.mk_eq_zero (maninRelSubmoduleBase R)).mpr hmem
  simpa only [maninTauBase, Submodule.Quotient.mk_add, unimodularGen] using hq

private lemma T_inv_mul_S_mul_T_inv_mul_S :
    T⁻¹ * S * T⁻¹ * S = -(S * T) := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    ModularGroup.coe_T_inv, ModularGroup.coe_S, ModularGroup.coe_T]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private lemma T_inv_mul_T_mul_S_sq :
    T⁻¹ * (T * S) ^ 2 = S * T * S := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, sq, ModularGroup.coe_T_inv,
    ModularGroup.coe_S, ModularGroup.coe_T]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private lemma unimodularGen_S_mul_T_add_T_inv_mul_S :
    unimodularGen R (S * T) + unimodularGen R (T⁻¹ * S) = unimodularGen R S := by
  have h3 := unimodularGen_three_term R T⁻¹
  have h12 : T⁻¹ * (T * S) = S := by simp
  rw [h12, T_inv_mul_T_mul_S_sq] at h3
  have hs1 : unimodularGen R T⁻¹ = -unimodularGen R (T⁻¹ * S) := by
    rw [unimodularGen_mul_S, neg_neg]
  have hs2 : unimodularGen R (S * T * S) = -unimodularGen R (S * T) :=
    unimodularGen_mul_S R (S * T)
  rw [hs1, hs2] at h3
  have heq : unimodularGen R (S * T) + unimodularGen R (T⁻¹ * S) - unimodularGen R S = 0 := by
    calc unimodularGen R (S * T) + unimodularGen R (T⁻¹ * S) - unimodularGen R S
        = -(-unimodularGen R (T⁻¹ * S) + unimodularGen R S + -unimodularGen R (S * T)) := by
          abel
      _ = 0 := by rw [h3, neg_zero]
  exact sub_eq_zero.mp heq

private def cuspToUnimodular (α : OnePoint ℚ) : UnimodularPresentation R :=
  match α with
  | ∞ => 0
  | (q : ℚ) => ((unimodularChain q).map (unimodularGen R)).sum

private lemma cuspToUnimodular_infty : cuspToUnimodular R ∞ = 0 := rfl

private lemma cuspToUnimodular_coe (q : ℚ) :
    cuspToUnimodular R (q : OnePoint ℚ) =
      ((unimodularChain q).map (unimodularGen R)).sum := rfl

private lemma unimodularChain_add_one_aux (n : ℕ) (q : ℚ) (hn : q.den = n) :
    unimodularChain (q + 1) = (unimodularChain q).map (T * ·) := by
  induction n using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    subst hn
    have hfloor : ⌊q + 1⌋ = ⌊q⌋ + 1 := by simp [Int.floor_add_one]
    have hden : (q + 1).den = q.den := by simp
    by_cases hq : q.den = 1
    · have hq1 : (q + 1).den = 1 := hden ▸ hq
      rw [unimodularChain_of_den_eq_one hq, unimodularChain_of_den_eq_one hq1,
        List.map_singleton, hfloor, add_comm ⌊q⌋ 1, _root_.zpow_one_add, mul_assoc]
    · have hq1 : (q + 1).den ≠ 1 := hden ▸ hq
      have hsub : (q + 1) - ((⌊q + 1⌋ : ℤ) : ℚ) = q - ((⌊q⌋ : ℤ) : ℚ) := by
        rw [hfloor]; push_cast; ring
      rw [unimodularChain_of_den_ne_one hq, unimodularChain_of_den_ne_one hq1, hsub, hfloor,
        add_comm ⌊q⌋ 1, _root_.zpow_one_add, mul_assoc, List.map_append, List.map_singleton,
        List.map_map]
      congr 1
      refine List.map_congr_left fun g _ ↦ ?_
      simp [mul_assoc]

private lemma mapGL_neg_one_smul (α : OnePoint ℚ) :
    mapGL ℚ (-1 : SL(2, ℤ)) • α = α := by
  cases α with
  | infty => simp [OnePoint.smul_infty_eq_ite]
  | coe q => rw [OnePoint.smul_some_eq_ite, mapGL_coe_matrix]; simp

private lemma cuspToUnimodular_T_smul (α : OnePoint ℚ) :
    cuspToUnimodular R (mapGL ℚ T • α) = unimodularRep R T (cuspToUnimodular R α) := by
  cases α with
  | infty => rw [mapGL_T_smul_infty, cuspToUnimodular_infty, map_zero]
  | coe q =>
    rw [mapGL_T_smul_coe, cuspToUnimodular_coe, cuspToUnimodular_coe,
      unimodularChain_add_one_aux q.den q rfl, List.map_map, map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun g _ ↦ ?_
    simp [Function.comp_apply, unimodularRep_unimodularGen]

private lemma cuspToUnimodular_T_inv_smul (α : OnePoint ℚ) :
    cuspToUnimodular R (mapGL ℚ T⁻¹ • α) = unimodularRep R T⁻¹ (cuspToUnimodular R α) := by
  have h := cuspToUnimodular_T_smul R (mapGL ℚ T⁻¹ • α)
  rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h
  have h2 := congrArg (unimodularRep R T⁻¹) h
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h2
  exact h2.symm

private lemma cuspToUnimodular_S_smul_of_unit (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1) :
    cuspToUnimodular R (q : OnePoint ℚ) =
      unimodularRep R S (cuspToUnimodular R (mapGL ℚ S • (q : OnePoint ℚ))) +
        unimodularGen R S := by
  have hden : q.den ≠ 1 := by
    intro h1; have hk : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp h1
    rw [← hk] at hq0 hq1
    have h0' : (0 : ℤ) < q.num := by exact_mod_cast hq0
    have h1' : q.num < 1 := by exact_mod_cast hq1
    omega
  have hfloor : ⌊q⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hq0.le, hq1⟩
  rw [cuspToUnimodular_coe, unimodularChain_of_den_ne_one hden, hfloor, zpow_zero, one_mul,
    Int.cast_zero, sub_zero, mapGL_S_smul_coe hq0.ne', neg_div, one_div]
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    List.map_map, cuspToUnimodular_coe, map_list_sum]
  congr 1; congr 1; refine List.map_congr_left fun g _ ↦ ?_
  simp [Function.comp_apply, unimodularRep_unimodularGen]

private lemma cuspToUnimodular_S_smul_symm {α : OnePoint ℚ}
    (h : cuspToUnimodular R (mapGL ℚ S • α) - unimodularRep R S (cuspToUnimodular R α) =
      unimodularGen R S) :
    cuspToUnimodular R α - unimodularRep R S (cuspToUnimodular R (mapGL ℚ S • α)) =
      unimodularGen R S := by
  have h2 := congrArg (unimodularRep R S) h
  rw [map_sub, ← mul_apply_eq_comp, ← map_mul, ModularGroup.S_mul_S_eq,
    unimodularRep_neg, map_one, one_apply_eq_self, unimodularRep_unimodularGen,
    ModularGroup.S_mul_S_eq, unimodularGen_neg] at h2
  have hs1 : unimodularGen R S = -unimodularGen R 1 := by simpa using unimodularGen_mul_S R 1
  have heq : cuspToUnimodular R α -
      unimodularRep R S (cuspToUnimodular R (mapGL ℚ S • α)) = -unimodularGen R 1 := by
    calc cuspToUnimodular R α - unimodularRep R S (cuspToUnimodular R (mapGL ℚ S • α))
        = -(unimodularRep R S (cuspToUnimodular R (mapGL ℚ S • α)) -
            cuspToUnimodular R α) := by abel
      _ = -unimodularGen R 1 := by rw [h2]
  rw [heq, hs1]

private lemma cuspToUnimodular_S_smul_zero :
    cuspToUnimodular R (mapGL ℚ S • ((0 : ℚ) : OnePoint ℚ)) -
      unimodularRep R S (cuspToUnimodular R ((0 : ℚ) : OnePoint ℚ)) =
        unimodularGen R S := by
  have h0den : (0 : ℚ).den = 1 := rfl
  rw [mapGL_S_smul_zero, cuspToUnimodular_infty, zero_sub, cuspToUnimodular_coe,
    unimodularChain_of_den_eq_one h0den, Int.floor_zero, zpow_zero, one_mul,
    List.map_singleton, List.sum_singleton, unimodularRep_unimodularGen,
    ModularGroup.S_mul_S_eq, unimodularGen_neg]
  have h1S := unimodularGen_mul_S R 1; rw [one_mul] at h1S; rw [← h1S]

private lemma cuspToUnimodular_S_smul_nonneg_aux (n : ℕ) (q : ℚ) (hq0 : 0 ≤ q)
    (hn : ⌊q⌋ = (n : ℤ)) :
    cuspToUnimodular R (mapGL ℚ S • (q : OnePoint ℚ)) -
      unimodularRep R S (cuspToUnimodular R (q : OnePoint ℚ)) =
        unimodularGen R S := by
  induction n using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    rcases n with _ | m
    · have hq1 : q < 1 := by
        have := Int.lt_floor_add_one q
        rw [hn] at this; norm_num at this; exact this
      rcases eq_or_lt_of_le hq0 with rfl | hqpos
      · exact cuspToUnimodular_S_smul_zero R
      · have hunit := cuspToUnimodular_S_smul_of_unit R q hqpos hq1
        have hS : mapGL ℚ S • (mapGL ℚ S • (q : OnePoint ℚ)) = (q : OnePoint ℚ) := by
          rw [← mul_smul, ← map_mul, ModularGroup.S_mul_S_eq, mapGL_neg_one_smul]
        have hrev : cuspToUnimodular R (mapGL ℚ S • (mapGL ℚ S • (q : OnePoint ℚ))) -
            unimodularRep R S (cuspToUnimodular R (mapGL ℚ S • (q : OnePoint ℚ))) =
            unimodularGen R S := by rw [hS]; exact sub_eq_of_eq_add' hunit
        simpa [hS] using cuspToUnimodular_S_smul_symm R hrev
    · set y : ℚ := q - 1
      have hy_ge0 : 0 ≤ y := by
        have := Int.floor_le q
        have : (1 : ℚ) ≤ (⌊q⌋ : ℚ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ ⌊q⌋)
        linarith
      rcases eq_or_lt_of_le hy_ge0 with hy0 | hypos
      · have hqone : q = 1 := by linarith
        subst hqone
        have h1den : (1 : ℚ).den = 1 := rfl
        have hm1den : (-1 : ℚ).den = 1 := rfl
        rw [mapGL_S_smul_coe one_ne_zero, inv_one, cuspToUnimodular_coe,
          cuspToUnimodular_coe, unimodularChain_of_den_eq_one hm1den,
          unimodularChain_of_den_eq_one h1den]
        have hf1 : ⌊(1 : ℚ)⌋ = 1 := Int.floor_one
        have hfm1 : ⌊(-1 : ℚ)⌋ = -1 := by norm_num
        rw [hf1, hfm1, zpow_one, _root_.zpow_neg_one]
        simp only [List.map_singleton, List.sum_singleton, unimodularRep_unimodularGen]
        rw [← mul_assoc S T S, unimodularGen_mul_S R (S * T), sub_neg_eq_add, add_comm]
        exact unimodularGen_S_mul_T_add_T_inv_mul_S R
      · have hy_floor : ⌊y⌋ = (m : ℤ) := by
          have : y + 1 = q := by ring
          have hf := Int.floor_add_one y; rw [this, hn] at hf; omega
        have hPy := ih m (Nat.lt_succ_self m) y hy_ge0 hy_floor
        have hqy : (q : OnePoint ℚ) = mapGL ℚ T • (y : OnePoint ℚ) := by
          rw [mapGL_T_smul_coe]; congr 1; ring
        have hTinv : ∀ x : ℚ,
            mapGL ℚ T⁻¹ • (x : OnePoint ℚ) = ((x - 1 : ℚ) : OnePoint ℚ) := fun x ↦ by
          rw [← _root_.zpow_neg_one, mapGL_T_zpow_smul_coe]; simp [sub_eq_add_neg]
        set z : ℚ := y / (y + 1)
        have hz0 : 0 < z := div_pos hypos (by linarith)
        have hz1 : z < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hq_eq : y + 1 = q := by ring
        have hS_q : mapGL ℚ S • (q : OnePoint ℚ) = mapGL ℚ T⁻¹ • (z : OnePoint ℚ) := by
          rw [mapGL_S_smul_coe (by linarith : q ≠ 0), hTinv]
          congr 1; simp only [z, ← hq_eq]; field_simp; ring
        have hS_z : mapGL ℚ S • (z : OnePoint ℚ) =
            mapGL ℚ T⁻¹ • (mapGL ℚ S • (y : OnePoint ℚ)) := by
          rw [mapGL_S_smul_coe hz0.ne', mapGL_S_smul_coe hypos.ne', hTinv]
          congr 1; simp only [z]; field_simp; ring
        have hunit_z := cuspToUnimodular_S_smul_of_unit R z hz0 hz1
        have hSy_eq : cuspToUnimodular R (mapGL ℚ S • (y : OnePoint ℚ)) =
            unimodularRep R S (cuspToUnimodular R (y : OnePoint ℚ)) + unimodularGen R S :=
          (eq_add_of_sub_eq hPy).trans (add_comm _ _)
        have hLHS : cuspToUnimodular R (mapGL ℚ S • (q : OnePoint ℚ)) =
            unimodularRep R (T⁻¹ * S * T⁻¹ * S) (cuspToUnimodular R (y : OnePoint ℚ)) +
              unimodularGen R (T⁻¹ * S * T⁻¹ * S) + unimodularGen R (T⁻¹ * S) := by
          rw [hS_q, cuspToUnimodular_T_inv_smul, hunit_z, hS_z, cuspToUnimodular_T_inv_smul,
            hSy_eq]
          simp only [map_add, map_mul, mul_apply_eq_comp, unimodularRep_unimodularGen, mul_assoc]
        rw [T_inv_mul_S_mul_T_inv_mul_S, unimodularRep_neg, unimodularGen_neg] at hLHS
        have hRHS : unimodularRep R S (cuspToUnimodular R (q : OnePoint ℚ)) =
            unimodularRep R (S * T) (cuspToUnimodular R (y : OnePoint ℚ)) := by
          rw [hqy, cuspToUnimodular_T_smul, ← mul_apply_eq_comp, ← map_mul]
        rw [hLHS, hRHS, add_assoc, unimodularGen_S_mul_T_add_T_inv_mul_S]; abel

private lemma cuspToUnimodular_S_smul (α : OnePoint ℚ) :
    cuspToUnimodular R (mapGL ℚ S • α) -
      unimodularRep R S (cuspToUnimodular R α) = unimodularGen R S := by
  cases α with
  | infty =>
    have h0den : (0 : ℚ).den = 1 := rfl
    rw [mapGL_S_smul_infty, cuspToUnimodular_infty, map_zero, sub_zero,
      cuspToUnimodular_coe, unimodularChain_of_den_eq_one h0den, Int.floor_zero, zpow_zero,
      one_mul, List.map_singleton, List.sum_singleton]
  | coe q =>
    by_cases hq0 : 0 ≤ q
    · exact cuspToUnimodular_S_smul_nonneg_aux R ⌊q⌋.toNat q hq0
        (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq0)).symm
    · have hqneg : q < 0 := lt_of_not_ge hq0
      have hpos : 0 ≤ -q⁻¹ := by have := inv_neg''.mpr hqneg; linarith
      have hstep := cuspToUnimodular_S_smul_nonneg_aux R ⌊-q⁻¹⌋.toNat (-q⁻¹) hpos
        (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hpos)).symm
      have hSq : mapGL ℚ S • (q : OnePoint ℚ) = ((-q⁻¹ : ℚ) : OnePoint ℚ) :=
        mapGL_S_smul_coe hqneg.ne
      have hSS : mapGL ℚ S • (mapGL ℚ S • (q : OnePoint ℚ)) = (q : OnePoint ℚ) := by
        rw [← mul_smul, ← map_mul, ModularGroup.S_mul_S_eq, mapGL_neg_one_smul]
      rw [← hSq] at hstep
      simpa [hSS] using cuspToUnimodular_S_smul_symm R hstep

private lemma cuspToUnimodular_sub_eq_unimodularGen (g : SL(2, ℤ)) :
    cuspToUnimodular R (mapGL ℚ g • ∞) -
      cuspToUnimodular R (mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ)) =
        unimodularGen R g := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := { h : SL(2, ℤ) | ∀ x : SL(2, ℤ),
        cuspToUnimodular R (mapGL ℚ (h * x) • ∞) -
          cuspToUnimodular R (mapGL ℚ (h * x) • ((0 : ℚ) : OnePoint ℚ)) =
        unimodularRep R h (cuspToUnimodular R (mapGL ℚ x • ∞) -
          cuspToUnimodular R (mapGL ℚ x • ((0 : ℚ) : OnePoint ℚ))) }
      mul_mem' := by
        intro a b ha hb x
        rw [mul_assoc, ha (b * x), hb x, ← mul_apply_eq_comp, ← map_mul]
      one_mem' := by intro x; simp
      inv_mem' := by
        intro a ha x
        have h1 := ha (a⁻¹ * x)
        rw [← mul_assoc, mul_inv_cancel, one_mul] at h1
        have h2 := congrArg (unimodularRep R a⁻¹) h1
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h2
        exact h2.symm }
  have hS : S ∈ H := fun x ↦ by
    simp only [map_mul, mul_smul]
    have ha := eq_add_of_sub_eq (cuspToUnimodular_S_smul R (mapGL ℚ x • ∞))
    have hb := eq_add_of_sub_eq (cuspToUnimodular_S_smul R (mapGL ℚ x • ((0 : ℚ) : OnePoint ℚ)))
    rw [ha, hb, map_sub]; abel
  have hT : T ∈ H := fun x ↦ by
    simp only [map_mul, mul_smul, cuspToUnimodular_T_smul, map_sub]
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro γ (rfl | rfl) <;> [exact hS; exact hT]
  have h1 := (htop ▸ Subgroup.mem_top g : g ∈ H) 1
  rw [mul_one, map_one, one_smul, one_smul, cuspToUnimodular_infty, zero_sub] at h1
  have hf0 : cuspToUnimodular R ((0 : ℚ) : OnePoint ℚ) = unimodularGen R S := by
    have h0den : (0 : ℚ).den = 1 := rfl
    rw [cuspToUnimodular_coe, unimodularChain_of_den_eq_one h0den, Int.floor_zero, zpow_zero,
      one_mul, List.map_singleton, List.sum_singleton]
  have hnegS : -unimodularGen R S = unimodularGen R 1 := by
    have h := unimodularGen_mul_S R 1; rw [one_mul] at h; rw [h, neg_neg]
  rw [h1, hf0, hnegS, unimodularRep_unimodularGen, mul_one]

private def unimodularBaseAtom : degreeZero R :=
  ⟨MonoidAlgebra.single ∞ (1 : R) - MonoidAlgebra.single ((0 : ℚ) : OnePoint ℚ) 1,
    single_sub_single_mem_degreeZero ∞ ((0 : ℚ) : OnePoint ℚ)⟩

private def unimodularToDegreeZeroBase : R[SL(2, ℤ)] →ₗ[R] degreeZero R :=
  (Finsupp.linearCombination R fun g ↦ degreeZeroRep R g (unimodularBaseAtom R)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma unimodularToDegreeZeroBase_single (g : SL(2, ℤ)) :
    unimodularToDegreeZeroBase R (MonoidAlgebra.single g (1 : R)) =
      degreeZeroRep R g (unimodularBaseAtom R) := by
  simp [unimodularToDegreeZeroBase, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single]

private lemma coe_degreeZeroRep_unimodularBaseAtom (g : SL(2, ℤ)) :
    (degreeZeroRep R g (unimodularBaseAtom R) : R[OnePoint ℚ]) =
      MonoidAlgebra.single (mapGL ℚ g • ∞) (1 : R) -
        MonoidAlgebra.single (mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ)) 1 := by
  rw [coe_degreeZeroRep_apply, unimodularBaseAtom, map_sub, divisorRep_single, divisorRep_single]

private lemma unimodularToDegreeZeroBase_maninSigma (g : SL(2, ℤ)) :
    unimodularToDegreeZeroBase R (maninSigmaBase R g) = 0 := by
  rw [maninSigmaBase, map_add, unimodularToDegreeZeroBase_single,
    unimodularToDegreeZeroBase_single]
  ext1
  rw [Submodule.coe_add, Submodule.coe_zero, coe_degreeZeroRep_unimodularBaseAtom,
    coe_degreeZeroRep_unimodularBaseAtom]
  simp only [map_mul, mul_smul, mapGL_S_smul_infty, mapGL_S_smul_zero]
  abel

private lemma unimodularToDegreeZeroBase_maninTau (g : SL(2, ℤ)) :
    unimodularToDegreeZeroBase R (maninTauBase R g) = 0 := by
  rw [maninTauBase, map_add, map_add, unimodularToDegreeZeroBase_single,
    unimodularToDegreeZeroBase_single, unimodularToDegreeZeroBase_single]
  ext1
  rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_zero,
    coe_degreeZeroRep_unimodularBaseAtom, coe_degreeZeroRep_unimodularBaseAtom,
    coe_degreeZeroRep_unimodularBaseAtom, map_mul (mapGL ℚ) g (T * S), mul_smul, mul_smul,
    map_mul (mapGL ℚ) T S, mapGL_T_mul_S_smul_infty, mapGL_T_mul_S_smul_zero,
    map_mul (mapGL ℚ) g ((T * S) ^ 2), mul_smul, mul_smul, map_pow, map_mul (mapGL ℚ) T S,
    mapGL_T_mul_S_sq_smul_infty, mapGL_T_mul_S_sq_smul_zero]
  abel

private lemma unimodularRel_le_ker :
    maninRelSubmoduleBase R ≤ LinearMap.ker (unimodularToDegreeZeroBase R) := by
  rw [maninRelSubmoduleBase, Submodule.span_le]
  rintro x (⟨g, rfl⟩ | ⟨g, rfl⟩)
  · exact unimodularToDegreeZeroBase_maninSigma R g
  · exact unimodularToDegreeZeroBase_maninTau R g

private lemma unimodularRep_induction {P : UnimodularPresentation R → Prop}
    (hgen : ∀ g : SL(2, ℤ), P (unimodularGen R g))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x))
    (x : UnimodularPresentation R) : P x := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction m using MonoidAlgebra.induction_on with
    | of g => exact hgen g
    | add a b ha hb => rw [Submodule.Quotient.mk_add]; exact hadd _ _ ha hb
    | smul r a ha => rw [Submodule.Quotient.mk_smul]; exact hsmul r _ ha

/-- Canonical `SL(2, ℤ)`-equivariant isomorphism `UnimodularPresentation R ≃ₗ[R] degreeZero R`
(`R[SL(2, ℤ)] / ⟨σ, τ⟩ ≃ Div⁰(ℙ¹(ℚ))`). -/
def unimodularPresentationEquiv : UnimodularPresentation R ≃ₗ[R] degreeZero R :=
  let toFun : UnimodularPresentation R →ₗ[R] degreeZero R :=
    Submodule.liftQ (maninRelSubmoduleBase R) (unimodularToDegreeZeroBase R)
      (unimodularRel_le_ker R)
  let invFun : degreeZero R →ₗ[R] UnimodularPresentation R :=
    (Finsupp.linearCombination R (cuspToUnimodular R)).comp
      ((MonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp (degreeZero R).subtype)
  have hleft_gen : ∀ g : SL(2, ℤ), invFun (toFun (unimodularGen R g)) = unimodularGen R g := by
    intro g
    have hto : toFun (unimodularGen R g) = degreeZeroRep R g (unimodularBaseAtom R) := by
      rw [unimodularGen]
      exact (Submodule.liftQ_apply _ _ _).trans (unimodularToDegreeZeroBase_single R g)
    rw [hto]
    simp only [invFun, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap, coe_degreeZeroRep_apply, unimodularBaseAtom, map_sub,
      divisorRep_single, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single, one_smul]
    exact cuspToUnimodular_sub_eq_unimodularGen R g
  { toFun := toFun
    invFun := invFun
    map_add' := toFun.map_add
    map_smul' := toFun.map_smul
    left_inv := fun x ↦ by
      induction x using unimodularRep_induction R with
      | hgen g => exact hleft_gen g
      | hadd a b ha hb => simp [ha, hb]
      | hsmul r a ha => simp [ha]
    right_inv := fun D ↦ by
      have hmem : D ∈ Submodule.span R (Set.range fun g : SL(2, ℤ) ↦
          degreeZeroRep R g (unimodularBaseAtom R)) := by
        dsimp only [unimodularBaseAtom]; rw [span_degreeZeroRep_eq_top]; trivial
      induction hmem using Submodule.span_induction with
      | mem _ hg =>
        rcases hg with ⟨g, rfl⟩
        dsimp only
        have hto : toFun (unimodularGen R g) = degreeZeroRep R g (unimodularBaseAtom R) := by
          rw [unimodularGen]
          exact (Submodule.liftQ_apply _ _ _).trans (unimodularToDegreeZeroBase_single R g)
        rw [← hto, hleft_gen]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx => simp [hx] }

/-- Evaluates `unimodularPresentationEquiv` on the generator `unimodularGen R g`. -/
@[simp]
theorem unimodularPresentationEquiv_unimodularGen (g : SL(2, ℤ)) :
    unimodularPresentationEquiv R (unimodularGen R g) =
      degreeZeroRep R g ⟨_, single_sub_single_mem_degreeZero ∞ ((0 : ℚ) : OnePoint ℚ)⟩ := by
  rw [unimodularPresentationEquiv]
  change (maninRelSubmoduleBase R).liftQ (unimodularToDegreeZeroBase R) (unimodularRel_le_ker R)
    (Submodule.Quotient.mk (MonoidAlgebra.single g (1 : R))) = _
  rw [Submodule.liftQ_apply, unimodularToDegreeZeroBase_single]
  rfl

/-- `SL(2, ℤ)`-equivariance of `unimodularPresentationEquiv`. -/
theorem unimodularPresentationEquiv_equivariant (h : SL(2, ℤ))
    (x : UnimodularPresentation R) :
    unimodularPresentationEquiv R (unimodularRep R h x) =
      degreeZeroRep R h (unimodularPresentationEquiv R x) := by
  induction x using unimodularRep_induction R with
  | hgen g =>
    rw [unimodularRep_unimodularGen, unimodularPresentationEquiv_unimodularGen,
      unimodularPresentationEquiv_unimodularGen, map_mul, mul_apply_eq_comp]
  | hadd a b ha hb => simp [ha, hb]
  | hsmul r a ha => simp [ha]

end UniversalManinPresentation

section ManinPresentation

variable (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ)

/-- The `Γ`-coinvariants of `R[SL(2, ℤ)] ⊗_R Sym^w(R²)` before imposing the 2-term and
3-term Manin relations. -/
abbrev ManinPreSpace : Type _ :=
  Representation.Coinvariants
    (((leftRegular R SL(2, ℤ)).tprod (binaryFormSLRep R w)).comp Γ.subtype)

variable {R w}

/-- The generator `[g] ⊗ P` in `ManinPreSpace R Γ w`. -/
def maninPreSymbol (g : SL(2, ℤ)) :
    homogeneousSubmodule (Fin 2) R w →ₗ[R] ManinPreSpace R Γ w where
  toFun P := Coinvariants.mk _ (MonoidAlgebra.single g (1 : R) ⊗ₜ[R] P)
  map_add' P Q := by rw [tmul_add, map_add]
  map_smul' r P := by rw [tmul_smul, LinearMap.map_smul, RingHom.id_apply]

/-- Evaluates `maninPreSymbol Γ g P` as the coinvariant class `[g] ⊗ P`. -/
@[simp]
theorem maninPreSymbol_apply (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) R w) :
    maninPreSymbol Γ g P = Coinvariants.mk _ (MonoidAlgebra.single g (1 : R) ⊗ₜ[R] P) := by
  rw [maninPreSymbol]; rfl

/-- Left `Γ`-equivariance of `maninPreSymbol`: `[h * g] ⊗ P = [g] ⊗ (P ∣ h)` for `h ∈ Γ`. -/
theorem maninPreSymbol_mul_of_mem {h : SL(2, ℤ)} (hh : h ∈ Γ) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) R w) :
    maninPreSymbol Γ (h * g) P =
      maninPreSymbol Γ g (binaryFormRep R w (op (h : Matrix (Fin 2) (Fin 2) ℤ)) P) := by
  rw [maninPreSymbol_apply, maninPreSymbol_apply]
  have hact := Coinvariants.mk_self_apply
    (((leftRegular R SL(2, ℤ)).tprod (binaryFormSLRep R w)).comp Γ.subtype)
    ⟨h⁻¹, Γ.inv_mem hh⟩ (MonoidAlgebra.single (h * g) (1 : R) ⊗ₜ[R] P)
  rw [← hact, MonoidHom.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
    Representation.ofMulAction_single, smul_eq_mul, Subgroup.coe_subtype, Subgroup.coe_mk,
    inv_mul_cancel_left, binaryFormSLRep_apply, inv_inv]

/-- The 2-term Manin relation `[g] ⊗ P + [g S] ⊗ P` in `ManinPreSpace R Γ w`. -/
def maninSigma (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) R w) : ManinPreSpace R Γ w :=
  maninPreSymbol Γ g P + maninPreSymbol Γ (g * S) P

/-- The 3-term Manin relation `[g] ⊗ P + [g T S] ⊗ P + [g (T S)^2] ⊗ P` in `ManinPreSpace`. -/
def maninTau (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) R w) : ManinPreSpace R Γ w :=
  maninPreSymbol Γ g P + maninPreSymbol Γ (g * (T * S)) P +
    maninPreSymbol Γ (g * (T * S) ^ 2) P

variable (R w)

/-- The `R`-submodule of `ManinPreSpace R Γ w` generated by all 2-term and 3-term relations. -/
def maninKernelSubmodule : Submodule R (ManinPreSpace R Γ w) :=
  Submodule.span R
    ((Set.range fun x : SL(2, ℤ) × homogeneousSubmodule (Fin 2) R w ↦
        maninSigma Γ x.1 x.2) ∪
      (Set.range fun x : SL(2, ℤ) × homogeneousSubmodule (Fin 2) R w ↦
        maninTau Γ x.1 x.2))

/-- The Manin symbol quotient `(R[SL(2, ℤ)] ⊗_R Sym^w(R²))_Γ / ⟨σ, τ⟩`. -/
abbrev ManinSymbolQuotient : Type _ :=
  ManinPreSpace R Γ w ⧸ maninKernelSubmodule R Γ w

private lemma maninPreSpace_induction {P : ManinPreSpace R Γ w → Prop}
    (hgen : ∀ g : SL(2, ℤ), ∀ Q : homogeneousSubmodule (Fin 2) R w, P (maninPreSymbol Γ g Q))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x))
    (x : ManinPreSpace R Γ w) : P x := by
  induction x using Coinvariants.induction_on with
  | h v =>
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
    | tmul m Q =>
      induction m using MonoidAlgebra.induction_on with
      | of g => simpa [maninPreSymbol_apply, MonoidAlgebra.of_apply] using hgen g Q
      | add a b ha hb => rw [add_tmul, map_add]; exact hadd _ _ ha hb
      | smul r a ha =>
        rw [smul_tmul, tmul_smul, LinearMap.map_smul]; exact hsmul r _ ha

private def preToSymbolIntertwiner :
    Representation.IntertwiningMap
      (((leftRegular R SL(2, ℤ)).tprod (binaryFormSLRep R w)).comp Γ.subtype)
      ((symbolRep R w).comp Γ.subtype) where
  toLinearMap :=
    TensorProduct.map
      ((unimodularPresentationEquiv R).toLinearMap.comp (maninRelSubmoduleBase R).mkQ)
      LinearMap.id
  isIntertwining' γ := by
    refine TensorProduct.ext' fun m P ↦ ?_
    induction m using MonoidAlgebra.induction_on with
    | of g =>
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Representation.tprod_apply,
        TensorProduct.map_tmul, LinearMap.id_coe, id_eq, symbolRep_tmul, Submodule.mkQ_apply,
        MonoidAlgebra.of_apply, leftRegular, Representation.ofMulAction_single, smul_eq_mul]
      change unimodularPresentationEquiv R (unimodularGen R ((γ : SL(2, ℤ)) * g)) ⊗ₜ[R] _ =
        degreeZeroRep R γ (unimodularPresentationEquiv R (unimodularGen R g)) ⊗ₜ[R] _
      rw [← unimodularRep_unimodularGen, unimodularPresentationEquiv_equivariant]
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | smul r a ha =>
      rw [smul_tmul, tmul_smul, LinearMap.map_smul, LinearMap.map_smul, ha]

/-- The canonical surjective `R`-linear map `ManinPreSpace R Γ w →ₗ[R] ModularSymbols R Γ w`
sending `[g] ⊗ P` to `maninSymbol Γ g P`. -/
def maninSurjection : ManinPreSpace R Γ w →ₗ[R] ModularSymbols R Γ w :=
  Coinvariants.map _ _ (preToSymbolIntertwiner R Γ w)

/-- Evaluates `maninSurjection` on `[g] ⊗ P` as `maninSymbol Γ g P`. -/
theorem maninSurjection_maninPreSymbol (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) R w) :
    maninSurjection R Γ w (maninPreSymbol Γ g P) = maninSymbol Γ g P := by
  rw [maninSurjection, maninPreSymbol_apply, Coinvariants.map_mk, maninSymbol_eq_mk]
  change Coinvariants.mk ((symbolRep R w).comp Γ.subtype)
    ((unimodularPresentationEquiv R) (unimodularGen R g) ⊗ₜ[R] P) = _
  rw [unimodularPresentationEquiv_unimodularGen]

/-- `maninSurjection R Γ w` is surjective onto `ModularSymbols R Γ w`. -/
theorem maninSurjection_surjective : Function.Surjective (maninSurjection R Γ w) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_maninSymbol_eq_top (R := R) (Γ := Γ) (w := w),
    Submodule.span_le]
  rintro x ⟨⟨g, P⟩, rfl⟩
  exact ⟨maninPreSymbol Γ g P, maninSurjection_maninPreSymbol R Γ w g P⟩

private lemma maninKernelSubmodule_le_ker :
    maninKernelSubmodule R Γ w ≤ LinearMap.ker (maninSurjection R Γ w) := by
  rw [maninKernelSubmodule, Submodule.span_le]
  rintro x (⟨⟨g, P⟩, rfl⟩ | ⟨⟨g, P⟩, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    change maninSurjection R Γ w (maninPreSymbol Γ g P + maninPreSymbol Γ (g * S) P) = 0
    rw [map_add, maninSurjection_maninPreSymbol, maninSurjection_maninPreSymbol,
      ← LinearMap.add_apply, maninSymbol_mul_S, add_neg_cancel, LinearMap.zero_apply]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    change maninSurjection R Γ w (maninPreSymbol Γ g P + maninPreSymbol Γ (g * (T * S)) P +
      maninPreSymbol Γ (g * (T * S) ^ 2) P) = 0
    rw [map_add, map_add, maninSurjection_maninPreSymbol, maninSurjection_maninPreSymbol,
      maninSurjection_maninPreSymbol, ← LinearMap.add_apply, ← LinearMap.add_apply,
      maninSymbol_add_mul_T_mul_S_add_mul_T_mul_S_sq, LinearMap.zero_apply]

private def baseBilinearToQuot :
    R[SL(2, ℤ)] →ₗ[R] homogeneousSubmodule (Fin 2) R w →ₗ[R] ManinSymbolQuotient R Γ w :=
  LinearMap.mk₂ R
    (fun m P ↦ (maninKernelSubmodule R Γ w).mkQ (Coinvariants.mk _ (m ⊗ₜ[R] P)))
    (fun m₁ m₂ P ↦ by rw [add_tmul, map_add, map_add])
    (fun r m P ↦ by rw [smul_tmul, tmul_smul, LinearMap.map_smul, LinearMap.map_smul])
    (fun m P₁ P₂ ↦ by rw [tmul_add, map_add, map_add])
    (fun r m P ↦ by rw [tmul_smul, LinearMap.map_smul, LinearMap.map_smul])

private def unimodularBilinearToQuot :
    UnimodularPresentation R →ₗ[R]
      homogeneousSubmodule (Fin 2) R w →ₗ[R] ManinSymbolQuotient R Γ w where
  toFun x :=
    Submodule.liftQ (maninRelSubmoduleBase R) (baseBilinearToQuot R Γ w) (by
      rw [maninRelSubmoduleBase, Submodule.span_le]
      rintro y (⟨g, rfl⟩ | ⟨g, rfl⟩)
      · ext P
        change (maninKernelSubmodule R Γ w).mkQ
          (Coinvariants.mk _ (maninSigmaBase R g ⊗ₜ[R] P)) = 0
        rw [maninSigmaBase, add_tmul, map_add, map_add]
        exact (Submodule.Quotient.mk_eq_zero (maninKernelSubmodule R Γ w)).mpr
          (Submodule.subset_span (Or.inl ⟨⟨g, P⟩, rfl⟩))
      · ext P
        change (maninKernelSubmodule R Γ w).mkQ
          (Coinvariants.mk _ (maninTauBase R g ⊗ₜ[R] P)) = 0
        rw [maninTauBase, add_tmul, add_tmul, map_add, map_add, map_add, map_add]
        exact (Submodule.Quotient.mk_eq_zero (maninKernelSubmodule R Γ w)).mpr
          (Submodule.subset_span (Or.inr ⟨⟨g, P⟩, rfl⟩))) x
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := LinearMap.map_smul _ _ _

private def symbolLiftToQuot : ModularSymbols R Γ w →ₗ[R] ManinSymbolQuotient R Γ w :=
  Coinvariants.lift ((symbolRep R w).comp Γ.subtype)
    ((TensorProduct.lift (unimodularBilinearToQuot R Γ w)).comp
      (TensorProduct.map (unimodularPresentationEquiv R).symm.toLinearMap LinearMap.id))
    (by
      intro γ
      refine TensorProduct.ext' fun D P ↦ ?_
      rcases (unimodularPresentationEquiv R).surjective D with ⟨x, rfl⟩
      induction x using unimodularRep_induction R with
      | hgen g =>
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply, symbolRep_tmul,
          TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_toLinearMap,
          ← unimodularPresentationEquiv_equivariant, LinearEquiv.symm_apply_apply,
          TensorProduct.lift.tmul, unimodularBilinearToQuot, LinearMap.coe_mk, AddHom.coe_mk,
          unimodularRep_unimodularGen]
        rw [unimodularGen, unimodularGen, Submodule.liftQ_apply, Submodule.liftQ_apply,
          baseBilinearToQuot, LinearMap.mk₂_apply, LinearMap.mk₂_apply]
        congr 1
        have hact := Coinvariants.mk_self_apply
          (((leftRegular R SL(2, ℤ)).tprod (binaryFormSLRep R w)).comp Γ.subtype)
          γ (MonoidAlgebra.single g (1 : R) ⊗ₜ[R] P)
        simp only [MonoidHom.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
          Representation.ofMulAction_single, smul_eq_mul] at hact
        exact hact
      | hadd a b ha hb =>
        rw [map_add (unimodularPresentationEquiv R), add_tmul, map_add, map_add, ha, hb]
      | hsmul r a ha =>
        rw [map_smul (unimodularPresentationEquiv R), smul_tmul, tmul_smul,
          LinearMap.map_smul, LinearMap.map_smul, ha])

/-- Canonical isomorphism `ManinSymbolQuotient R Γ w ≃ₗ[R] ModularSymbols R Γ w`, establishing
Manin's presentation by 2-term (`σ`) and 3-term (`τ`) relations. -/
def maninQuotientEquiv : ManinSymbolQuotient R Γ w ≃ₗ[R] ModularSymbols R Γ w :=
  let toFun : ManinSymbolQuotient R Γ w →ₗ[R] ModularSymbols R Γ w :=
    Submodule.liftQ (maninKernelSubmodule R Γ w) (maninSurjection R Γ w)
      (maninKernelSubmodule_le_ker R Γ w)
  let invFun : ModularSymbols R Γ w →ₗ[R] ManinSymbolQuotient R Γ w :=
    symbolLiftToQuot R Γ w
  have hgen : ∀ g Q, invFun (toFun ((maninKernelSubmodule R Γ w).mkQ
      (maninPreSymbol Γ g Q))) =
      (maninKernelSubmodule R Γ w).mkQ (maninPreSymbol Γ g Q) := by
    intro g Q
    change invFun ((maninKernelSubmodule R Γ w).liftQ (maninSurjection R Γ w)
      (maninKernelSubmodule_le_ker R Γ w)
        (Submodule.Quotient.mk (maninPreSymbol Γ g Q))) = _
    rw [Submodule.liftQ_apply, maninSurjection_maninPreSymbol, maninSymbol_eq_mk]
    simp only [invFun, symbolLiftToQuot, Coinvariants.lift_mk, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_toLinearMap]
    change TensorProduct.lift (unimodularBilinearToQuot R Γ w)
      ((unimodularPresentationEquiv R).symm
        (degreeZeroRep R g ⟨_, single_sub_single_mem_degreeZero ∞ ((0 : ℚ) : OnePoint ℚ)⟩) ⊗ₜ[R]
        Q) = _
    rw [← unimodularPresentationEquiv_unimodularGen R g, LinearEquiv.symm_apply_apply]
    rfl
  { toFun := toFun
    invFun := invFun
    map_add' := toFun.map_add
    map_smul' := toFun.map_smul
    left_inv := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H y =>
        induction y using maninPreSpace_induction R Γ w with
        | hgen g Q => exact hgen g Q
        | hadd a b ha hb => simp [ha, hb]
        | hsmul r a ha => simp [ha]
    right_inv := fun y ↦ by
      have hmem : y ∈ Submodule.span R
          (Set.range fun x : SL(2, ℤ) × homogeneousSubmodule (Fin 2) R w ↦
            maninSymbol Γ x.1 x.2) := by
        rw [span_maninSymbol_eq_top]
        trivial
      induction hmem using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨⟨g, Q⟩, rfl⟩
        dsimp only
        rw [← maninSurjection_maninPreSymbol R Γ w g Q]
        change toFun (invFun (toFun ((maninKernelSubmodule R Γ w).mkQ
          (maninPreSymbol Γ g Q)))) =
          toFun ((maninKernelSubmodule R Γ w).mkQ (maninPreSymbol Γ g Q))
        rw [hgen]
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul r a _ ha => simp [ha] }

/-- `maninQuotientEquiv` maps the quotient class of `[g] ⊗ P` to `maninSymbol Γ g P`. -/
theorem maninQuotientEquiv_mk_maninPreSymbol (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) R w) :
    maninQuotientEquiv R Γ w ((maninKernelSubmodule R Γ w).mkQ (maninPreSymbol Γ g P)) =
      maninSymbol Γ g P := by
  rw [maninQuotientEquiv]
  exact maninSurjection_maninPreSymbol R Γ w g P

/-- The kernel of `maninSurjection` equals `maninKernelSubmodule R Γ w`. -/
theorem ker_maninSurjection :
    LinearMap.ker (maninSurjection R Γ w) = maninKernelSubmodule R Γ w := by
  apply le_antisymm _ (maninKernelSubmodule_le_ker R Γ w)
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hq : maninQuotientEquiv R Γ w ((maninKernelSubmodule R Γ w).mkQ x) = 0 := by
    simpa [maninQuotientEquiv] using hx
  have hmk0 : (maninKernelSubmodule R Γ w).mkQ x = 0 :=
    (maninQuotientEquiv R Γ w).injective (by simpa using hq)
  exact (Submodule.Quotient.mk_eq_zero (maninKernelSubmodule R Γ w)).mp hmk0

end ManinPresentation

section RightCosetsAndProjectiveLine

/-- The right coset space `Γ \ SL(2, ℤ)`. -/
abbrev RightCosetSpace (Γ : Subgroup SL(2, ℤ)) : Type :=
  Quotient (QuotientGroup.rightRel Γ)

/-- Canonical bijection `Γ \ SL(2, ℤ) ≃ SL(2, ℤ) / Γ` given by inversion `g ↦ g⁻¹`. -/
def rightCosetEquivQuotient (Γ : Subgroup SL(2, ℤ)) : RightCosetSpace Γ ≃ SL(2, ℤ) ⧸ Γ where
  toFun := Quotient.lift (fun g : SL(2, ℤ) ↦ (QuotientGroup.mk g⁻¹ : SL(2, ℤ) ⧸ Γ))
    fun a b h ↦ by
      change (QuotientGroup.rightRel Γ) a b at h
      rw [QuotientGroup.rightRel_apply] at h; apply QuotientGroup.eq.mpr
      simpa using Γ.inv_mem h
  invFun := Quotient.lift (fun g : SL(2, ℤ) ↦ Quotient.mk (QuotientGroup.rightRel Γ) g⁻¹)
    fun a b h ↦ Quotient.sound <| by
      change (QuotientGroup.rightRel Γ) a⁻¹ b⁻¹
      rw [QuotientGroup.rightRel_apply, inv_inv]
      simpa using Γ.inv_mem (QuotientGroup.leftRel_apply.mp h)
  left_inv q := Quotient.inductionOn q fun g ↦ by simp
  right_inv q := QuotientGroup.induction_on q fun g ↦ by simp

/-- Cardinality of `RightCosetSpace Γ` equals `Γ.index`. -/
theorem natCard_rightCosetSpace (Γ : Subgroup SL(2, ℤ)) :
    Nat.card (RightCosetSpace Γ) = Γ.index :=
  Nat.card_congr (rightCosetEquivQuotient Γ)

/-- The equivalence relation on coprime pairs `(c, d) ∈ (ZMod N) × (ZMod N)` modulo
simultaneous scaling by `(ZMod N)ˣ`. -/
def projectiveLineSetoid (N : ℕ) :
    Setoid { p : ZMod N × ZMod N // IsCoprime p.1 p.2 } where
  r p q := ∃ u : (ZMod N)ˣ, (u : ZMod N) * p.1.1 = q.1.1 ∧ (u : ZMod N) * p.1.2 = q.1.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, one_mul _, one_mul _⟩
      symm := by
        rintro p q ⟨u, h1, h2⟩
        refine ⟨u⁻¹, ?_, ?_⟩
        · rw [← h1, ← mul_assoc, Units.inv_mul, one_mul]
        · rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]
      trans := by
        rintro p q r ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩
        refine ⟨v * u, ?_, ?_⟩
        · rw [Units.val_mul, mul_assoc, hu1, hv1]
        · rw [Units.val_mul, mul_assoc, hu2, hv2] }

/-- The projective line `ℙ¹(ℤ / Nℤ)` as coprime pairs modulo `(ZMod N)ˣ`. -/
abbrev ProjectiveLineZMod (N : ℕ) : Type :=
  Quotient (projectiveLineSetoid N)

/-- Finiteness of `ProjectiveLineZMod N` for nonzero `N`. -/
instance instFiniteProjectiveLineZMod (N : ℕ) [NeZero N] : Finite (ProjectiveLineZMod N) :=
  Finite.of_surjective (Quotient.mk (projectiveLineSetoid N)) Quotient.mk_surjective

/-- Equivalence in `ProjectiveLineZMod N` holds iff the cross product `q.1 * p.2 = q.2 * p.1`
vanishes in `ZMod N`. -/
@[simp]
theorem projectiveLineRel_iff_cross {N : ℕ}
    (p q : { p : ZMod N × ZMod N // IsCoprime p.1 p.2 }) :
    projectiveLineSetoid N p q ↔ q.1.1 * p.1.2 = q.1.2 * p.1.1 := by
  constructor
  · rintro ⟨u, h1, h2⟩; rw [← h1, ← h2]; ring
  · intro hcross
    rcases p with ⟨⟨c₁, d₁⟩, a₁, b₁, hab₁⟩
    rcases q with ⟨⟨c₂, d₂⟩, a₂, b₂, hab₂⟩
    dsimp only at hcross
    set u : ZMod N := a₁ * c₂ + b₁ * d₂
    set v : ZMod N := a₂ * c₁ + b₂ * d₁
    have huc₁ : u * c₁ = c₂ := by simp only [u]; linear_combination c₂ * hab₁ - b₁ * hcross
    have hud₁ : u * d₁ = d₂ := by simp only [u]; linear_combination d₂ * hab₁ + a₁ * hcross
    have hvc₂ : v * c₂ = c₁ := by simp only [v]; linear_combination c₁ * hab₂ + b₂ * hcross
    have hvd₂ : v * d₂ = d₁ := by simp only [v]; linear_combination d₁ * hab₂ - a₂ * hcross
    have huv : u * v = 1 := by
      simp only [u]; linear_combination (a₁ * hvc₂) + (b₁ * hvd₂) + hab₁
    exact ⟨⟨u, v, huv, mul_comm u v ▸ huv⟩, huc₁, hud₁⟩

/-- The bottom row `(g 1 0 mod N, g 1 1 mod N)` of any `g ∈ SL(2, ℤ)` is coprime in `ZMod N`. -/
theorem bottomRow_isCoprime (N : ℕ) (g : SL(2, ℤ)) :
    IsCoprime ((g 1 0 : ℤ) : ZMod N) ((g 1 1 : ℤ) : ZMod N) := by
  refine ⟨((-g 0 1 : ℤ) : ZMod N), ((g 0 0 : ℤ) : ZMod N), ?_⟩
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hcast : (((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod N)) = (1 : ZMod N) := by
    rw [hdet]; simp
  push_cast at hcast ⊢
  linear_combination hcast

private lemma mul_inv_mem_Gamma0_iff_zmod (N : ℕ) (g₁ g₂ : SL(2, ℤ)) :
    g₂ * g₁⁻¹ ∈ Gamma0 N ↔
      ((g₂ 1 0 : ℤ) : ZMod N) * ((g₁ 1 1 : ℤ) : ZMod N) =
        ((g₂ 1 1 : ℤ) : ZMod N) * ((g₁ 1 0 : ℤ) : ZMod N) := by
  rw [mem_Gamma0_iff_dvd]
  have h10 : (g₂ * g₁⁻¹ : SL(2, ℤ)) 1 0 = g₂ 1 0 * g₁ 1 1 - g₂ 1 1 * g₁ 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp; ring
  rw [h10, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

private noncomputable def liftBottomRowMat (N : ℕ)
    (p : { p : ZMod N × ZMod N // IsCoprime p.1 p.2 }) : SL(2, ZMod N) :=
  let a := Classical.choose p.2
  let b := Classical.choose (Classical.choose_spec p.2)
  let hab : a * p.1.1 + b * p.1.2 = 1 := Classical.choose_spec (Classical.choose_spec p.2)
  ⟨!![b, -a; p.1.1, p.1.2], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination hab⟩

private noncomputable def liftBottomRowSL (N : ℕ)
    (p : { p : ZMod N × ZMod N // IsCoprime p.1 p.2 }) : SL(2, ℤ) :=
  Classical.choose (exists_mem_Gamma_map_intCast_zmod_eq
    (d := N) (d' := 1) (Nat.coprime_one_right N) (liftBottomRowMat N p))

private lemma liftBottomRowSL_apply_one (N : ℕ)
    (p : { p : ZMod N × ZMod N // IsCoprime p.1 p.2 }) :
    ((liftBottomRowSL N p 1 0 : ℤ) : ZMod N) = p.1.1 ∧
      ((liftBottomRowSL N p 1 1 : ℤ) : ZMod N) = p.1.2 := by
  have hspec := (Classical.choose_spec (exists_mem_Gamma_map_intCast_zmod_eq
    (d := N) (d' := 1) (Nat.coprime_one_right N) (liftBottomRowMat N p))).2
  exact ⟨by
    simpa [liftBottomRowSL, liftBottomRowMat] using
      congrArg (fun M : SL(2, ZMod N) ↦ M 1 0) hspec, by
    simpa [liftBottomRowSL, liftBottomRowMat] using
      congrArg (fun M : SL(2, ZMod N) ↦ M 1 1) hspec⟩

/-- Manin's canonical bijection `Γ₀(N) \ SL(2, ℤ) ≃ ℙ¹(ℤ / Nℤ)` mapping the right coset
`Γ₀(N) g` to the bottom row `(c : d) ∈ ℙ¹(ℤ / Nℤ)`. -/
def gamma0RightCosetEquiv (N : ℕ) : RightCosetSpace (Gamma0 N) ≃ ProjectiveLineZMod N where
  toFun := Quotient.lift
    (fun g : SL(2, ℤ) ↦ Quotient.mk (projectiveLineSetoid N)
      ⟨(((g 1 0 : ℤ) : ZMod N), ((g 1 1 : ℤ) : ZMod N)), bottomRow_isCoprime N g⟩)
    fun g₁ g₂ h ↦ Quotient.sound <| by
      change projectiveLineSetoid N _ _; rw [projectiveLineRel_iff_cross]
      change (QuotientGroup.rightRel (Gamma0 N)) g₁ g₂ at h
      exact (mul_inv_mem_Gamma0_iff_zmod N g₁ g₂).mp ((QuotientGroup.rightRel_apply).mp h)
  invFun := Quotient.lift
    (fun p ↦ Quotient.mk (QuotientGroup.rightRel (Gamma0 N)) (liftBottomRowSL N p))
    fun p q h ↦ Quotient.sound <| by
      change projectiveLineSetoid N p q at h; rw [projectiveLineRel_iff_cross] at h
      change (QuotientGroup.rightRel (Gamma0 N)) _ _; rw [QuotientGroup.rightRel_apply]
      have hp := liftBottomRowSL_apply_one N p; have hq := liftBottomRowSL_apply_one N q
      exact (mul_inv_mem_Gamma0_iff_zmod N _ _).mpr (by rw [hp.1, hp.2, hq.1, hq.2]; exact h)
  left_inv q := Quotient.inductionOn q fun g ↦ Quotient.sound <| by
    change (QuotientGroup.rightRel (Gamma0 N)) _ _
    rw [QuotientGroup.rightRel_apply, mul_inv_mem_Gamma0_iff_zmod]
    have hp := liftBottomRowSL_apply_one N
      ⟨(((g 1 0 : ℤ) : ZMod N), ((g 1 1 : ℤ) : ZMod N)), bottomRow_isCoprime N g⟩
    rw [hp.1, hp.2]; ring
  right_inv q := Quotient.inductionOn q fun p ↦ Quotient.sound <| by
    change projectiveLineSetoid N _ _; rw [projectiveLineRel_iff_cross]; dsimp only
    have hp := liftBottomRowSL_apply_one N p; rw [hp.1, hp.2]; ring

/-- Evaluates `gamma0RightCosetEquiv` on the right coset of `g ∈ SL(2, ℤ)`. -/
@[simp]
theorem gamma0RightCosetEquiv_mk (N : ℕ) (g : SL(2, ℤ)) :
    gamma0RightCosetEquiv N (Quotient.mk (QuotientGroup.rightRel (Gamma0 N)) g) =
      Quotient.mk (projectiveLineSetoid N)
        ⟨(((g 1 0 : ℤ) : ZMod N), ((g 1 1 : ℤ) : ZMod N)), bottomRow_isCoprime N g⟩ := by
  rw [gamma0RightCosetEquiv]; rfl

/-- For prime `p`, `ℙ¹(ℤ / pℤ)` has cardinality `p + 1`. -/
theorem natCard_projectiveLineZMod_prime {p : ℕ} [Fact p.Prime] :
    Nat.card (ProjectiveLineZMod p) = p + 1 := by
  rw [← Nat.card_congr (gamma0RightCosetEquiv p), natCard_rightCosetSpace,
    Gamma0_prime_index p Fact.out]

private noncomputable def preZeroForward (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    ManinPreSpace R Γ 0 →ₗ[R] (RightCosetSpace Γ →₀ R) :=
  Coinvariants.lift (((leftRegular R SL(2, ℤ)).tprod (binaryFormSLRep R 0)).comp Γ.subtype)
    ((TensorProduct.rid R (RightCosetSpace Γ →₀ R)).toLinearMap.comp
      (TensorProduct.map
        ((Finsupp.lmapDomain R R (Quotient.mk (QuotientGroup.rightRel Γ))).comp
          (MonoidAlgebra.coeffLinearEquiv R).toLinearMap)
        (homogeneousSubmoduleZeroEquiv R).toLinearMap))
    (by
      intro γ
      refine TensorProduct.ext' fun m P ↦ ?_
      induction m using MonoidAlgebra.induction_on with
      | of g =>
        have hq : Quotient.mk (QuotientGroup.rightRel Γ) ((γ : SL(2, ℤ)) * g) =
            Quotient.mk (QuotientGroup.rightRel Γ) g := by
          apply Quotient.sound
          change (QuotientGroup.rightRel Γ) ((γ : SL(2, ℤ)) * g) g
          rw [QuotientGroup.rightRel_apply]
          simp [Γ.inv_mem γ.2]
        change (TensorProduct.rid R (RightCosetSpace Γ →₀ R))
            (TensorProduct.map _ _
              (leftRegular R SL(2, ℤ) (γ : SL(2, ℤ)) (MonoidAlgebra.single g (1 : R)) ⊗ₜ[R]
                binaryFormSLRep R 0 (γ : SL(2, ℤ)) P)) =
          (TensorProduct.rid R (RightCosetSpace Γ →₀ R))
            (TensorProduct.map _ _ (MonoidAlgebra.single g (1 : R) ⊗ₜ[R] P))
        rw [leftRegular, Representation.ofMulAction_single, smul_eq_mul,
          binaryFormSLRep_zero_eq_one, one_apply_eq_self]
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hq]
      | add a b ha hb => rw [add_tmul, map_add, map_add, ha, hb]
      | smul r a ha =>
        rw [smul_tmul, tmul_smul, LinearMap.map_smul, LinearMap.map_smul, ha])

private lemma preZeroForward_maninPreSymbol {R : Type*} [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) R 0) :
    preZeroForward R Γ (maninPreSymbol Γ g P) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel Γ) g)
        (homogeneousSubmoduleZeroEquiv R P) := by
  simp only [preZeroForward, maninPreSymbol_apply, Coinvariants.lift_mk, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    TensorProduct.rid_tmul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- At weight `k = 2` (`w = 0`), `ManinPreSpace R Γ 0` identifies canonically with the free
`R`-module `R[Γ \ SL(2, ℤ)]` on the right cosets. -/
def maninPreSpaceZeroEquiv (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    ManinPreSpace R Γ 0 ≃ₗ[R] (RightCosetSpace Γ →₀ R) :=
  let toFun := preZeroForward R Γ
  let invFun : (RightCosetSpace Γ →₀ R) →ₗ[R] ManinPreSpace R Γ 0 :=
    Finsupp.linearCombination R fun q ↦
      maninPreSymbol Γ q.out ((homogeneousSubmoduleZeroEquiv R).symm 1)
  { toFun := toFun
    invFun := invFun
    map_add' := toFun.map_add
    map_smul' := toFun.map_smul
    left_inv := fun x ↦ by
      induction x using maninPreSpace_induction R Γ 0 with
      | hadd a b ha hb => simp [ha, hb]
      | hsmul r a ha => simp [ha]
      | hgen g P =>
        have hP : P = (homogeneousSubmoduleZeroEquiv R P) •
            (homogeneousSubmoduleZeroEquiv R).symm 1 := by
          apply (homogeneousSubmoduleZeroEquiv R).injective; simp
        change invFun (preZeroForward R Γ (maninPreSymbol Γ g P)) = maninPreSymbol Γ g P
        rw [preZeroForward_maninPreSymbol]
        simp only [invFun, Finsupp.linearCombination_single]
        set q := Quotient.mk (QuotientGroup.rightRel Γ) g
        have hout : q.out * g⁻¹ ∈ Γ :=
          (QuotientGroup.rightRel_apply).mp (Quotient.exact (Quotient.out_eq q).symm)
        have hmul : q.out = (⟨q.out * g⁻¹, hout⟩ : Γ).1 * g := by simp [mul_assoc]
        rw [hmul, maninPreSymbol_mul_of_mem _ hout, binaryFormRep_zero_eq_one,
          one_apply_eq_self, ← LinearMap.map_smul, ← hP]
    right_inv := fun f ↦ by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single q r =>
        simp only [invFun, Finsupp.linearCombination_single, LinearMap.map_smul]
        change r • preZeroForward R Γ _ = _
        rw [preZeroForward_maninPreSymbol, Quotient.out_eq,
          (homogeneousSubmoduleZeroEquiv R).apply_symm_apply, Finsupp.smul_single, smul_eq_mul,
          mul_one] }

/-- Evaluation of `maninPreSpaceZeroEquiv` on a generator `[g] ⊗ P`. -/
theorem maninPreSpaceZeroEquiv_maninPreSymbol {R : Type*} [CommRing R]
    (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) R 0) :
    maninPreSpaceZeroEquiv R Γ (maninPreSymbol Γ g P) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel Γ) g)
        (homogeneousSubmoduleZeroEquiv R P) := by
  rw [maninPreSpaceZeroEquiv]
  exact preZeroForward_maninPreSymbol Γ g P

end RightCosetsAndProjectiveLine

section ConcreteWitnesses

/-- At level `N = 1` (`Γ₀(1) = SL(2, ℤ)`) and weight `k = 2` (`w = 0`), every Manin symbol
vanishes by the 2-term and 3-term relations (`3 - 2 = 1`), so `M₂(SL(2, ℤ); R) = 0`. -/
theorem modularSymbols_gamma0_one_subsingleton (R : Type*) [CommRing R] :
    Subsingleton (ModularSymbols R (Gamma0 1) 0) := by
  refine ⟨fun x y ↦ ?_⟩
  have hzero : ∀ z : ModularSymbols R (Gamma0 1) 0, z = 0 := by
    intro z
    have hmem : z ∈ Submodule.span R (Set.range fun x : SL(2, ℤ) ×
        homogeneousSubmodule (Fin 2) R 0 ↦ maninSymbol (Gamma0 1) x.1 x.2) := by
      rw [span_maninSymbol_eq_top]; trivial
    induction hmem using Submodule.span_induction with
    | mem _ hz =>
      rcases hz with ⟨⟨g, P⟩, rfl⟩
      have htop : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 1 := fun γ ↦ by rw [Gamma0_one_top]; trivial
      have hEq (γ : SL(2, ℤ)) : maninSymbol (Gamma0 1) γ P = maninSymbol (Gamma0 1) 1 P := by
        rw [← mul_one γ, maninSymbol_mul_of_mem (Γ := Gamma0 1) (htop γ) 1 P,
          binaryFormRep_zero_eq_one, one_apply_eq_self]
      have h2 := LinearMap.congr_fun
        (maninSymbol_mul_S (R := R) (Γ := Gamma0 1) (w := 0) 1) P
      simp only [LinearMap.neg_apply, one_mul] at h2; rw [hEq S] at h2
      have h2sum : maninSymbol (Gamma0 1) (1 : SL(2, ℤ)) P +
          maninSymbol (Gamma0 1) (1 : SL(2, ℤ)) P = 0 := eq_neg_iff_add_eq_zero.mp h2
      have h3 := LinearMap.congr_fun
        (maninSymbol_add_mul_T_mul_S_add_mul_T_mul_S_sq (R := R) (Γ := Gamma0 1) (w := 0) 1) P
      simp only [LinearMap.add_apply, LinearMap.zero_apply, one_mul] at h3
      rw [hEq (T * S), hEq ((T * S) ^ 2), h2sum, zero_add] at h3; dsimp only; rwa [hEq g]
    | zero => rfl
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | smul r a _ ha => rw [ha, smul_zero]
  rw [hzero x, hzero y]

/-- Concrete Manin-symbol chain decomposition and non-zero boundary evaluation witness for
`{0, 5 / 7}` in weight `k = 4` (`w = 2`) over `ℤ`, demonstrating nontriviality of `M₄(Γ; ℤ)`. -/
theorem witness_five_sevenths_nontrivial (Γ : Subgroup SL(2, ℤ)) :
    let P : homogeneousSubmodule (Fin 2) ℤ 2 :=
      ⟨MvPolynomial.X 0 ^ 2, MvPolynomial.isHomogeneous_X_pow (R := ℤ) 0 2⟩
    ((unimodularChainFromZero (5 / 7 : ℚ)).map fun g ↦ maninSymbol Γ g P).sum =
        symbol Γ ((0 : ℚ) : OnePoint ℚ) ((5 / 7 : ℚ) : OnePoint ℚ) P ∧
      boundaryEval Γ (by decide)
          ((unimodularChainFromZero (5 / 7 : ℚ)).map fun g ↦ maninSymbol Γ g P).sum =
        -25 ∧
      symbol Γ ((0 : ℚ) : OnePoint ℚ) ((5 / 7 : ℚ) : OnePoint ℚ) P ≠ 0 := by
  intro P
  have hsum := sum_maninSymbol_unimodularChainFromZero (R := ℤ) Γ (5 / 7 : ℚ) P
  have hbd : boundaryEval Γ (by decide)
      ((unimodularChainFromZero (5 / 7 : ℚ)).map fun g ↦ maninSymbol Γ g P).sum = -25 := by
    rw [boundaryEval_sum_unimodularChainFromZero, evalCusp_coe, evalCusp_coe]
    have hq57 : (5 / 7 : ℚ).num = 5 := by norm_num
    simp [P, hq57]
  refine ⟨hsum, hbd, fun hz ↦ ?_⟩; rw [hsum, hz, map_zero] at hbd; omega

/-- Concrete Manin-symbol chain decomposition and non-zero boundary evaluation witness for
`{0, 3 / 11}` in weight `k = 4` (`w = 2`) over `ℤ`. -/
theorem witness_three_elevenths_nontrivial (Γ : Subgroup SL(2, ℤ)) :
    let P : homogeneousSubmodule (Fin 2) ℤ 2 :=
      ⟨MvPolynomial.X 0 ^ 2, MvPolynomial.isHomogeneous_X_pow (R := ℤ) 0 2⟩
    ((unimodularChainFromZero (3 / 11 : ℚ)).map fun g ↦ maninSymbol Γ g P).sum =
        symbol Γ ((0 : ℚ) : OnePoint ℚ) ((3 / 11 : ℚ) : OnePoint ℚ) P ∧
      boundaryEval Γ (by decide)
          ((unimodularChainFromZero (3 / 11 : ℚ)).map fun g ↦ maninSymbol Γ g P).sum =
        -9 ∧
      symbol Γ ((0 : ℚ) : OnePoint ℚ) ((3 / 11 : ℚ) : OnePoint ℚ) P ≠ 0 := by
  intro P
  have hsum := sum_maninSymbol_unimodularChainFromZero (R := ℤ) Γ (3 / 11 : ℚ) P
  have hbd : boundaryEval Γ (by decide)
      ((unimodularChainFromZero (3 / 11 : ℚ)).map fun g ↦ maninSymbol Γ g P).sum = -9 := by
    rw [boundaryEval_sum_unimodularChainFromZero, evalCusp_coe, evalCusp_coe]
    have hq311 : (3 / 11 : ℚ).num = 3 := by norm_num
    simp [P, hq311]
  refine ⟨hsum, hbd, fun hz ↦ ?_⟩; rw [hsum, hz, map_zero] at hbd; omega

/-- Concrete non-degeneracy witness for `Γ₀(11)` cosets and `ℙ¹(ℤ / 11ℤ)` of cardinality `12`. -/
theorem witness_projectiveLineZMod_eleven_card :
    Nat.card (RightCosetSpace (Gamma0 11)) = 12 ∧
      Nat.card (ProjectiveLineZMod 11) = 12 := by
  rw [natCard_rightCosetSpace, @natCard_projectiveLineZMod_prime 11 ⟨by decide⟩,
    Gamma0_prime_index 11 (by decide)]
  exact ⟨rfl, rfl⟩

end ConcreteWitnesses

end ModularForm.ModularSymbols
