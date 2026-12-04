/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Global Dirichlet Isobaric Realization and Finite-Excision Rankin–Selberg Rigidity

Unconditional global arithmetic `GL_1(ℚ)` realization of Langlands isobaric sums via Dirichlet
characters `DirichletCharacter ℂ N`, finite-`S`-excised local and global Rankin–Selberg Euler
products, asymptotic pole-order calculus at `s = 1`, global isobaric rigidity, and hypothesis
sharpness counterexamples (H. Jacquet and J. A. Shalika, *On Euler products and the classification
of automorphic representations I & II*, Amer. J. Math. **103**, 1981, 499–558 and 777–815,
together with S. Gelbart and F. Shahidi, *Analytic Properties of Automorphic L-Functions*, Academic
Press, 1988, Chapter I). Every declaration is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Local Dirichlet and Rankin–Selberg Euler factors (`dirichletLocalDenom`, `dirichletLocalEuler`,
  `dirichletIsobaricLocalDenom`, `dirichletIsobaricLocalEuler`)**: contragredient conjugation
  `ψ⁻¹ a = starRingEnd ℂ (ψ a)`, character orthogonality `χ * ψ⁻¹ = 1 ↔ χ = ψ`, ramified-prime
  trivialization, block-sum multiplicativity across `List.append`, and strict non-vanishing plus
  holomorphy across `0 < s.re` (including `s = 1`).
* **Finite-`S` excision factors and global `S`-excised `L`-functions (`dirichletExcisionFactor`,
  `dirichletExcisedLFunction`, `dirichletIsobaricLFunction`)**: entirety and non-vanishing on
  `0 < s.re` of every finite prime-excision polynomial `∏ p ∈ S with Nat.Prime p, (1 - η p * p⁻ˢ)`,
  convergent partial Euler-product representation outside `S` on `1 < s.re`, and non-vanishing on
  `1 ≤ s.re` away from `(η, s) = (1, 1)`.
* **Asymptotic pole order at `s = 1` and cuspidal dichotomy (`HasRankinPoleOrderAtOne`,
  `dirichletTrivExcisedResidue`, `dirichletIsobaricMultiplicity`)**: product additivity, uniqueness
  of asymptotic pole order along `𝓝[≠] 1`, invariance under finite prime excision, simple pole of
  order `1` when `χ = ψ`, and holomorphic non-vanishing (pole order `0`) when `χ ≠ ψ` via Mathlib's
  Dirichlet non-vanishing theorem `L(1, η) ≠ 0`.
* **Unconditional global Dirichlet isobaric rigidity (`dirichletIsobaric_rigidity_perm`,
  `dirichletIsobaric_rigidity_multiset`)**: exact characterization `HasRankinPoleOrderAtOne
  (dirichletIsobaricLFunction L ψ S) m ↔ m = dirichletIsobaricMultiplicity L ψ` independent of `S`,
  global permutation/multiset uniqueness under twist-dependent finite bad sets `S₁ ψ`, `S₂ ψ`,
  strong multiplicity one, and common-summand cancellation.
* **Concrete arithmetic witnesses (`N = 1, 3, 4, 5`) and sharpness counterexamples**: explicit
  quadratic characters mod `3`, `4`, and `5` with multi-summand pole-order witnesses under bad set
  `{2, 3, 5}`, failure of rigidity under infinite prime excision (`dirichletDistinguishingPrimeSet`
  on `dirichletChiFour`), and spurious local simple pole at `s = 1` at the Jacquet–Shalika boundary
  `|α_p| = |β_p| = p^(1/2)` (`dirichletBoundarySatake`).

## Main declarations

- `AutomorphicForm.dirichletLocalDenom`, `AutomorphicForm.dirichletLocalEuler`,
  `AutomorphicForm.dirichletIsobaricLocalDenom`, `AutomorphicForm.dirichletIsobaricLocalEuler`
- `AutomorphicForm.dirichletExcisionFactor`, `AutomorphicForm.dirichletExcisedLFunction`,
  `AutomorphicForm.dirichletIsobaricLFunction`,
  `AutomorphicForm.dirichletExcisionFactor_one_ne_zero`,
  `AutomorphicForm.dirichletExcisedLFunction_eulerProduct_hasProd`
- `AutomorphicForm.HasRankinPoleOrderAtOne`, `AutomorphicForm.HasRankinPoleOrderAtOne.unique`,
  `AutomorphicForm.hasRankinPoleOrderAtOne_dirichletExcisedLFunction_iff`,
  `AutomorphicForm.hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff`,
  `AutomorphicForm.dirichletIsobaric_rigidity_perm`,
  `AutomorphicForm.dirichletIsobaric_rigidity_multiset`
- `AutomorphicForm.dirichletQuadCharModThree`, `AutomorphicForm.dirichletChiFour`,
  `AutomorphicForm.dirichletQuadCharModFive`,
  `AutomorphicForm.exists_nontrivial_dirichletChar_infinite_excision_sharpness`,
  `AutomorphicForm.dirichletBoundarySatake`,
  `AutomorphicForm.hasRankinPoleOrderAtOne_satakeRankOneLocalEuler_boundary`
-/

@[expose] public section

open Complex Filter Finset
open scoped Topology

namespace AutomorphicForm

/-! ### 1. Local Dirichlet and Rankin–Selberg Euler Factors on `Re(s) > 0` -/

section LocalDirichletEuler

variable {N : ℕ}

/-- Local Euler polynomial denominator `1 - η(p) p^(-s)` of a Dirichlet character `η` at `p`. -/
noncomputable def dirichletLocalDenom (η : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) : ℂ :=
  1 - η p * (p : ℂ) ^ (-s)

/-- Unfolding formula for `AutomorphicForm.dirichletLocalDenom`. -/
lemma dirichletLocalDenom_def (η : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletLocalDenom η p s = 1 - η p * (p : ℂ) ^ (-s) := rfl

/-- Local Euler factor `(1 - η(p) p^(-s))⁻¹` of a Dirichlet character `η` modulo `N` at `p`. -/
noncomputable def dirichletLocalEuler (η : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) : ℂ :=
  (dirichletLocalDenom η p s)⁻¹

/-- Unfolding formula for `AutomorphicForm.dirichletLocalEuler`. -/
lemma dirichletLocalEuler_def (η : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletLocalEuler η p s = (dirichletLocalDenom η p s)⁻¹ := rfl

/-- Local Rankin–Selberg denominator `∏_{χ ∈ L} (1 - (χ * ψ⁻¹)(p) p^(-s))` of an isobaric list. -/
noncomputable def dirichletIsobaricLocalDenom
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) : ℂ :=
  (L.map fun χ ↦ dirichletLocalDenom (χ * ψ⁻¹) p s).prod

/-- Unfolding formula for `AutomorphicForm.dirichletIsobaricLocalDenom`. -/
lemma dirichletIsobaricLocalDenom_def
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalDenom L ψ p s =
      (L.map fun χ ↦ dirichletLocalDenom (χ * ψ⁻¹) p s).prod := rfl

/-- Local Rankin–Selberg Euler factor `∏_{χ ∈ L} (1 - (χ * ψ⁻¹)(p) p^(-s))⁻¹` of an isobaric list.
-/
noncomputable def dirichletIsobaricLocalEuler
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) : ℂ :=
  (L.map fun χ ↦ dirichletLocalEuler (χ * ψ⁻¹) p s).prod

/-- Unfolding formula for `AutomorphicForm.dirichletIsobaricLocalEuler`. -/
lemma dirichletIsobaricLocalEuler_def
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalEuler L ψ p s =
      (L.map fun χ ↦ dirichletLocalEuler (χ * ψ⁻¹) p s).prod := rfl

/-- Pointwise Hermitian unitarity of the contragredient of a complex Dirichlet character:
`ψ⁻¹ a = conj (ψ a)` for all `a : ZMod N`. -/
theorem dirichletInv_apply_eq_conj (ψ : DirichletCharacter ℂ N) (a : ZMod N) :
    ψ⁻¹ a = starRingEnd ℂ (ψ a) := by
  by_cases ha : IsUnit a
  · rw [MulChar.inv_apply_eq_inv']
    have hnorm : ‖ψ a‖ = 1 := ha.unit_spec ▸ DirichletCharacter.unit_norm_eq_one ψ ha.unit
    have hmul : ψ a * starRingEnd ℂ (ψ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    exact inv_eq_of_mul_eq_one_right hmul
  · rw [MulChar.map_nonunit ψ⁻¹ ha, MulChar.map_nonunit ψ ha, map_zero]

/-- Character group orthogonality at fixed modulus `N`: `χ * ψ⁻¹ = 1` iff `χ = ψ`. -/
theorem dirichletMul_inv_eq_one_iff (χ ψ : DirichletCharacter ℂ N) :
    χ * ψ⁻¹ = 1 ↔ χ = ψ := mul_inv_eq_one

/-- Evaluation of `AutomorphicForm.dirichletLocalDenom` at `s = 1`. -/
@[simp] theorem dirichletLocalDenom_one (η : DirichletCharacter ℂ N) (p : ℕ) :
    dirichletLocalDenom η p 1 = 1 - η p * (p : ℂ)⁻¹ := by
  rw [dirichletLocalDenom, cpow_neg_one]

/-- Evaluation of `AutomorphicForm.dirichletLocalEuler` at `s = 1`. -/
@[simp] theorem dirichletLocalEuler_one (η : DirichletCharacter ℂ N) (p : ℕ) :
    dirichletLocalEuler η p 1 = (1 - η p * (p : ℂ)⁻¹)⁻¹ := by
  rw [dirichletLocalEuler, dirichletLocalDenom_one]

/-- At any ramified prime `p ∣ N`, `dirichletLocalDenom η p s = 1`. -/
theorem dirichletLocalDenom_of_dvd (η : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ N) (s : ℂ) :
    dirichletLocalDenom η p s = 1 := by
  have hnu : ¬ IsUnit (p : ZMod N) := (ZMod.isUnit_prime_iff_not_dvd hp).not.mpr (not_not.mpr hdvd)
  rw [dirichletLocalDenom, MulChar.map_nonunit η hnu, zero_mul, sub_zero]

/-- At any ramified prime `p ∣ N`, `dirichletLocalEuler η p s = 1`. -/
theorem dirichletLocalEuler_of_dvd (η : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ N) (s : ℂ) :
    dirichletLocalEuler η p s = 1 := by
  rw [dirichletLocalEuler, dirichletLocalDenom_of_dvd η hp hdvd s, inv_one]

/-- Empty isobaric list normalization for `dirichletIsobaricLocalDenom`. -/
@[simp] theorem dirichletIsobaricLocalDenom_nil (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalDenom [] ψ p s = 1 := rfl

/-- Cons step for `dirichletIsobaricLocalDenom`. -/
@[simp] theorem dirichletIsobaricLocalDenom_cons (χ : DirichletCharacter ℂ N)
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalDenom (χ :: L) ψ p s =
      dirichletLocalDenom (χ * ψ⁻¹) p s * dirichletIsobaricLocalDenom L ψ p s := List.prod_cons

/-- Singleton normalization for `dirichletIsobaricLocalDenom`. -/
theorem dirichletIsobaricLocalDenom_singleton
    (χ ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalDenom [χ] ψ p s = dirichletLocalDenom (χ * ψ⁻¹) p s := by
  simp [dirichletIsobaricLocalDenom]

/-- Block-sum multiplicativity of `dirichletIsobaricLocalDenom` under `List.append`. -/
@[simp] theorem dirichletIsobaricLocalDenom_append (L₁ L₂ : List (DirichletCharacter ℂ N))
    (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalDenom (L₁ ++ L₂) ψ p s =
      dirichletIsobaricLocalDenom L₁ ψ p s * dirichletIsobaricLocalDenom L₂ ψ p s := by
  simp [dirichletIsobaricLocalDenom, List.prod_append]

/-- Permutation invariance of `dirichletIsobaricLocalDenom`. -/
theorem dirichletIsobaricLocalDenom_perm {L₁ L₂ : List (DirichletCharacter ℂ N)}
    (h : L₁.Perm L₂) (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalDenom L₁ ψ p s = dirichletIsobaricLocalDenom L₂ ψ p s := (h.map _).prod_eq

/-- Empty isobaric list normalization for `dirichletIsobaricLocalEuler`. -/
@[simp] theorem dirichletIsobaricLocalEuler_nil (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalEuler [] ψ p s = 1 := rfl

/-- Cons step for `dirichletIsobaricLocalEuler`. -/
@[simp] theorem dirichletIsobaricLocalEuler_cons (χ : DirichletCharacter ℂ N)
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalEuler (χ :: L) ψ p s =
      dirichletLocalEuler (χ * ψ⁻¹) p s * dirichletIsobaricLocalEuler L ψ p s := List.prod_cons

/-- Singleton normalization for `dirichletIsobaricLocalEuler`. -/
theorem dirichletIsobaricLocalEuler_singleton
    (χ ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalEuler [χ] ψ p s = dirichletLocalEuler (χ * ψ⁻¹) p s := by
  simp [dirichletIsobaricLocalEuler]

/-- Block-sum multiplicativity of `dirichletIsobaricLocalEuler` under `List.append`. -/
@[simp] theorem dirichletIsobaricLocalEuler_append (L₁ L₂ : List (DirichletCharacter ℂ N))
    (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalEuler (L₁ ++ L₂) ψ p s =
      dirichletIsobaricLocalEuler L₁ ψ p s * dirichletIsobaricLocalEuler L₂ ψ p s := by
  simp [dirichletIsobaricLocalEuler, List.prod_append]

/-- Permutation invariance of `dirichletIsobaricLocalEuler`. -/
theorem dirichletIsobaricLocalEuler_perm {L₁ L₂ : List (DirichletCharacter ℂ N)}
    (h : L₁.Perm L₂) (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalEuler L₁ ψ p s = dirichletIsobaricLocalEuler L₂ ψ p s := (h.map _).prod_eq

/-- Inverse relation between `dirichletIsobaricLocalEuler` and `dirichletIsobaricLocalDenom`. -/
theorem dirichletIsobaricLocalEuler_eq_inv_denom (L : List (DirichletCharacter ℂ N))
    (ψ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    dirichletIsobaricLocalEuler L ψ p s = (dirichletIsobaricLocalDenom L ψ p s)⁻¹ := by
  induction L with
  | nil => simp
  | cons χ L ih =>
    rw [dirichletIsobaricLocalEuler_cons, dirichletIsobaricLocalDenom_cons, ih,
      dirichletLocalEuler_def, mul_inv]

/-- Strict sub-unity modulus bound `‖η p * p^(-s)‖ < 1` at every prime `p` on `0 < s.re`. -/
theorem norm_dirichletChar_mul_cpow_neg_lt_one (η : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖η p * (p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
  rw [hcpow]
  have hle : ‖η p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
    mul_le_mul_of_nonneg_right (η.norm_le_one p) (Real.rpow_nonneg hp_pos.le _)
  rw [one_mul] at hle
  exact lt_of_le_of_lt hle (Real.rpow_lt_one_of_one_lt_of_neg hp_gt (neg_lt_zero.mpr hs))

/-- Quantitative bound at `s = 1`: `‖η p * p⁻¹‖ ≤ 1 / 2` for every prime `p ≥ 2`. -/
theorem norm_dirichletChar_mul_inv_le_half (η : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    ‖η p * (p : ℂ)⁻¹‖ ≤ 1 / 2 := by
  rw [norm_mul, norm_inv, norm_natCast]
  have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two
    (Nat.ofNat_le_cast.mpr hp.two_le)
  have hmul : ‖η p‖ * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (η.norm_le_one p) (inv_nonneg.mpr (Nat.cast_nonneg p))
  linarith

/-- Non-vanishing of `dirichletLocalDenom η p s` at every prime `p` on `0 < s.re`. -/
theorem dirichletLocalDenom_ne_zero_of_re_pos (η : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    dirichletLocalDenom η p s ≠ 0 := by
  rw [dirichletLocalDenom, sub_ne_zero]
  intro heq
  have hnorm : ‖η p * (p : ℂ) ^ (-s)‖ = 1 := heq ▸ norm_one
  exact (norm_dirichletChar_mul_cpow_neg_lt_one η hp hs).ne hnorm

/-- Non-vanishing of `dirichletLocalEuler η p s` at every prime `p` on `0 < s.re`. -/
theorem dirichletLocalEuler_ne_zero_of_re_pos (η : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    dirichletLocalEuler η p s ≠ 0 :=
  inv_ne_zero (dirichletLocalDenom_ne_zero_of_re_pos η hp hs)

/-- Non-vanishing of `dirichletLocalDenom η p 1` at every prime `p`. -/
theorem dirichletLocalDenom_one_ne_zero (η : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    dirichletLocalDenom η p 1 ≠ 0 :=
  dirichletLocalDenom_ne_zero_of_re_pos η hp (by simp)

/-- Non-vanishing of `dirichletLocalEuler η p 1` at every prime `p`. -/
theorem dirichletLocalEuler_one_ne_zero (η : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    dirichletLocalEuler η p 1 ≠ 0 :=
  inv_ne_zero (dirichletLocalDenom_one_ne_zero η hp)

/-- Entirety of the local Euler denominator `s ↦ dirichletLocalDenom η p s` for `p ≠ 0`. -/
theorem differentiable_dirichletLocalDenom (η : DirichletCharacter ℂ N) {p : ℕ} (hp : p ≠ 0) :
    Differentiable ℂ (dirichletLocalDenom η p) :=
  (differentiable_const (1 : ℂ)).sub ((differentiable_const (η p)).mul
    (differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp))))

/-- Complex differentiability of `dirichletLocalEuler η p` at every `s` with `0 < s.re`. -/
theorem differentiableAt_dirichletLocalEuler_of_re_pos (η : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (dirichletLocalEuler η p) s :=
  (differentiable_dirichletLocalDenom η hp.ne_zero s).inv
    (dirichletLocalDenom_ne_zero_of_re_pos η hp hs)

/-- Non-vanishing of the twisted isobaric local denominator on `0 < s.re`. -/
theorem dirichletIsobaricLocalDenom_ne_zero_of_re_pos (L : List (DirichletCharacter ℂ N))
    (ψ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    dirichletIsobaricLocalDenom L ψ p s ≠ 0 := by
  induction L with
  | nil => simp
  | cons χ L ih =>
    rw [dirichletIsobaricLocalDenom_cons]
    exact mul_ne_zero (dirichletLocalDenom_ne_zero_of_re_pos (χ * ψ⁻¹) hp hs) ih

/-- Non-vanishing of the twisted isobaric local Euler factor on `0 < s.re`. -/
theorem dirichletIsobaricLocalEuler_ne_zero_of_re_pos (L : List (DirichletCharacter ℂ N))
    (ψ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    dirichletIsobaricLocalEuler L ψ p s ≠ 0 :=
  dirichletIsobaricLocalEuler_eq_inv_denom L ψ p s ▸
    inv_ne_zero (dirichletIsobaricLocalDenom_ne_zero_of_re_pos L ψ hp hs)

/-- Holomorphy of the twisted isobaric local Euler factor at every `s` with `0 < s.re`. -/
theorem differentiableAt_dirichletIsobaricLocalEuler_of_re_pos
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (dirichletIsobaricLocalEuler L ψ p) s := by
  induction L with
  | nil => exact differentiableAt_const (1 : ℂ)
  | cons χ L ih =>
    have hfun : dirichletIsobaricLocalEuler (χ :: L) ψ p =
        fun z ↦ dirichletLocalEuler (χ * ψ⁻¹) p z * dirichletIsobaricLocalEuler L ψ p z := by
      ext z
      exact dirichletIsobaricLocalEuler_cons χ L ψ p z
    rw [hfun]
    exact (differentiableAt_dirichletLocalEuler_of_re_pos (χ * ψ⁻¹) hp hs).mul ih

end LocalDirichletEuler

/-! ### 2. Finite-Excision Global `L`-Functions and Euler Products -/

section FiniteExcisionGlobalLFunction

/-- Finite-`S` local modification polynomial `∏ p ∈ S with Nat.Prime p, (1 - η(p) p^(-s))`. -/
noncomputable def dirichletExcisionFactor {N : ℕ} (η : DirichletCharacter ℂ N)
    (S : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ S with Nat.Prime p, dirichletLocalDenom η p s

/-- Unfolding formula for `AutomorphicForm.dirichletExcisionFactor`. -/
lemma dirichletExcisionFactor_def {N : ℕ} (η : DirichletCharacter ℂ N)
    (S : Finset ℕ) (s : ℂ) :
    dirichletExcisionFactor η S s = ∏ p ∈ S with Nat.Prime p, dirichletLocalDenom η p s := rfl

/-- Global `S`-excised Dirichlet `L`-function `L^S(s, η) = L(s, η) * P_S(s, η)`. -/
noncomputable def dirichletExcisedLFunction {N : ℕ} [NeZero N]
    (η : DirichletCharacter ℂ N) (S : Finset ℕ) (s : ℂ) : ℂ :=
  η.LFunction s * dirichletExcisionFactor η S s

/-- Unfolding formula for `AutomorphicForm.dirichletExcisedLFunction`. -/
lemma dirichletExcisedLFunction_def {N : ℕ} [NeZero N]
    (η : DirichletCharacter ℂ N) (S : Finset ℕ) (s : ℂ) :
    dirichletExcisedLFunction η S s = η.LFunction s * dirichletExcisionFactor η S s := rfl

/-- Global `S`-excised Rankin–Selberg `L`-function `∏_{χ ∈ L} L^S(s, χ * ψ⁻¹)`. -/
noncomputable def dirichletIsobaricLFunction {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N)
    (S : Finset ℕ) (s : ℂ) : ℂ :=
  (L.map fun χ ↦ dirichletExcisedLFunction (χ * ψ⁻¹) S s).prod

/-- Unfolding formula for `AutomorphicForm.dirichletIsobaricLFunction`. -/
lemma dirichletIsobaricLFunction_def {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N)
    (S : Finset ℕ) (s : ℂ) :
    dirichletIsobaricLFunction L ψ S s =
      (L.map fun χ ↦ dirichletExcisedLFunction (χ * ψ⁻¹) S s).prod := rfl

/-- Empty excision normalization `P_∅(s, η) = 1`. -/
@[simp] theorem dirichletExcisionFactor_empty {N : ℕ} (η : DirichletCharacter ℂ N) (s : ℂ) :
    dirichletExcisionFactor η ∅ s = 1 := by simp [dirichletExcisionFactor]

/-- Singleton prime excision `P_{p}(s, η) = 1 - η(p) p^(-s)`. -/
theorem dirichletExcisionFactor_singleton_of_prime {N : ℕ} (η : DirichletCharacter ℂ N)
    {p : ℕ} (hp : p.Prime) (s : ℂ) :
    dirichletExcisionFactor η {p} s = dirichletLocalDenom η p s := by
  rw [dirichletExcisionFactor, Finset.filter_singleton]
  simp [hp]

/-- Composite or non-prime elements in `S` contribute `1` to `dirichletExcisionFactor`. -/
theorem dirichletExcisionFactor_singleton_of_not_prime {N : ℕ} (η : DirichletCharacter ℂ N)
    {n : ℕ} (hn : ¬ n.Prime) (s : ℂ) :
    dirichletExcisionFactor η {n} s = 1 := by
  rw [dirichletExcisionFactor, Finset.filter_singleton]
  simp [hn]

/-- Multiplicativity of `dirichletExcisionFactor` across disjoint finite sets `S₁`, `S₂`. -/
theorem dirichletExcisionFactor_union_of_disjoint {N : ℕ} (η : DirichletCharacter ℂ N)
    {S₁ S₂ : Finset ℕ} (hd : Disjoint S₁ S₂) (s : ℂ) :
    dirichletExcisionFactor η (S₁ ∪ S₂) s =
      dirichletExcisionFactor η S₁ s * dirichletExcisionFactor η S₂ s := by
  rw [dirichletExcisionFactor, filter_union]
  exact prod_union (hd.mono (filter_subset _ _) (filter_subset _ _))

/-- Evaluation of `dirichletExcisionFactor` at `s = 1`. -/
@[simp] theorem dirichletExcisionFactor_one {N : ℕ} (η : DirichletCharacter ℂ N) (S : Finset ℕ) :
    dirichletExcisionFactor η S 1 = ∏ p ∈ S with Nat.Prime p, (1 - η p * (p : ℂ)⁻¹) := by
  simp [dirichletExcisionFactor]

/-- Entirety of the finite-`S` local modification factor `dirichletExcisionFactor η S`. -/
theorem differentiable_dirichletExcisionFactor {N : ℕ} (η : DirichletCharacter ℂ N)
    (S : Finset ℕ) : Differentiable ℂ (dirichletExcisionFactor η S) := by
  intro s
  unfold dirichletExcisionFactor
  exact DifferentiableAt.fun_finsetProd fun p hp ↦
    differentiable_dirichletLocalDenom η (Finset.mem_filter.mp hp).2.ne_zero s

/-- Continuity of `dirichletExcisionFactor η S` on `ℂ`. -/
theorem continuous_dirichletExcisionFactor {N : ℕ} (η : DirichletCharacter ℂ N) (S : Finset ℕ) :
    Continuous (dirichletExcisionFactor η S) :=
  (differentiable_dirichletExcisionFactor η S).continuous

/-- Strict non-vanishing of `dirichletExcisionFactor η S s` on `0 < s.re` for every finite `S`. -/
theorem dirichletExcisionFactor_ne_zero_of_re_pos {N : ℕ} (η : DirichletCharacter ℂ N)
    (S : Finset ℕ) {s : ℂ} (hs : 0 < s.re) :
    dirichletExcisionFactor η S s ≠ 0 := by
  rw [dirichletExcisionFactor, Finset.prod_ne_zero_iff]
  exact fun p hp ↦ dirichletLocalDenom_ne_zero_of_re_pos η (Finset.mem_filter.mp hp).2 hs

/-- Strict non-vanishing of the finite-`S` excision factor at `s = 1`. -/
theorem dirichletExcisionFactor_one_ne_zero {N : ℕ} (η : DirichletCharacter ℂ N) (S : Finset ℕ) :
    dirichletExcisionFactor η S 1 ≠ 0 :=
  dirichletExcisionFactor_ne_zero_of_re_pos η S (by simp)

/-- Unexcised (`S = ∅`) specialization `dirichletExcisedLFunction η ∅ s = η.LFunction s`. -/
@[simp] theorem dirichletExcisedLFunction_empty {N : ℕ} [NeZero N]
    (η : DirichletCharacter ℂ N) (s : ℂ) :
    dirichletExcisedLFunction η ∅ s = η.LFunction s := by simp [dirichletExcisedLFunction]

/-- Level-`1` unexcised specialization `dirichletExcisedLFunction χ ∅ = riemannZeta`. -/
@[simp] theorem dirichletExcisedLFunction_modOne_empty (χ : DirichletCharacter ℂ 1) :
    dirichletExcisedLFunction χ ∅ = riemannZeta := by
  ext s
  simp

/-- Holomorphy of `dirichletExcisedLFunction η S` away from `(η, s) = (1, 1)`. -/
theorem differentiableAt_dirichletExcisedLFunction {N : ℕ} [NeZero N]
    (η : DirichletCharacter ℂ N) (S : Finset ℕ) (s : ℂ) (hs : s ≠ 1 ∨ η ≠ 1) :
    DifferentiableAt ℂ (dirichletExcisedLFunction η S) s :=
  (η.differentiableAt_LFunction s hs).mul (differentiable_dirichletExcisionFactor η S s)

/-- Entirety of `dirichletExcisedLFunction η S` for every non-trivial character `η ≠ 1`. -/
theorem differentiable_dirichletExcisedLFunction_of_ne_one {N : ℕ} [NeZero N]
    {η : DirichletCharacter ℂ N} (hη : η ≠ 1) (S : Finset ℕ) :
    Differentiable ℂ (dirichletExcisedLFunction η S) :=
  fun s ↦ differentiableAt_dirichletExcisedLFunction η S s (Or.inr hη)

/-- Non-vanishing of `dirichletExcisedLFunction η S s` across `1 ≤ s.re` when `η ≠ 1 ∨ s ≠ 1`. -/
theorem dirichletExcisedLFunction_ne_zero_of_one_le_re {N : ℕ} [NeZero N]
    (η : DirichletCharacter ℂ N) (S : Finset ℕ) {s : ℂ}
    (hηs : η ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) :
    dirichletExcisedLFunction η S s ≠ 0 :=
  mul_ne_zero (η.LFunction_ne_zero_of_one_le_re hηs hs)
    (dirichletExcisionFactor_ne_zero_of_re_pos η S (lt_of_lt_of_le zero_lt_one hs))

/-- Convergent partial Euler-product representation (`HasProd`) of `dirichletExcisedLFunction η S s`
over primes `p ∉ S` on `1 < s.re`. -/
theorem dirichletExcisedLFunction_eulerProduct_hasProd {N : ℕ} [NeZero N]
    (η : DirichletCharacter ℂ N) (S : Finset ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
      if (p : ℕ) ∈ S then (1 : ℂ) else dirichletLocalEuler η p s)
      (dirichletExcisedLFunction η S s) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [dirichletExcisedLFunction_empty, η.LFunction_eq_LSeries hs]
    simpa [dirichletLocalEuler, dirichletLocalDenom] using η.LSeries_eulerProduct_hasProd hs
  | @insert a S ha ih =>
    by_cases hpa : a.Prime
    · let q : Nat.Primes := ⟨a, hpa⟩
      have hprod := ih.mul (hasProd_ite_eq q (dirichletLocalDenom η a s))
      have hex : dirichletExcisedLFunction η (insert a S) s =
          dirichletExcisedLFunction η S s * dirichletLocalDenom η a s := by
        rw [dirichletExcisedLFunction, dirichletExcisedLFunction, dirichletExcisionFactor,
          dirichletExcisionFactor, filter_insert]
        simp only [hpa, ↓reduceIte]
        rw [prod_insert]
        · ring
        · simpa [mem_filter] using fun hmem _ ↦ ha hmem
      rw [hex]
      have hfg : (fun p : Nat.Primes ↦
          (if (p : ℕ) ∈ S then (1 : ℂ) else dirichletLocalEuler η p s) *
            if p = q then dirichletLocalDenom η a s else 1) =
          (fun p : Nat.Primes ↦
            if (p : ℕ) ∈ insert a S then (1 : ℂ) else dirichletLocalEuler η p s) := by
        funext p
        by_cases hpq : p = q
        · subst hpq
          have hqa : (q : ℕ) = a := rfl
          rw [hqa]
          simp only [↓reduceIte, ha, mem_insert_self]
          rw [dirichletLocalEuler]
          exact inv_mul_cancel₀
            (dirichletLocalDenom_ne_zero_of_re_pos η hpa (zero_lt_one.trans hs))
        · have hpval : (p : ℕ) ≠ a := fun hv ↦ hpq (Subtype.ext hv)
          simp [hpq, hpval]
      rwa [← hfg]
    · have hex : dirichletExcisedLFunction η (insert a S) s = dirichletExcisedLFunction η S s := by
        rw [dirichletExcisedLFunction, dirichletExcisedLFunction, dirichletExcisionFactor,
          dirichletExcisionFactor, filter_insert]
        simp only [hpa, ↓reduceIte]
      rw [hex]
      have hfg : (fun p : Nat.Primes ↦
          if (p : ℕ) ∈ S then (1 : ℂ) else dirichletLocalEuler η p s) =
          (fun p : Nat.Primes ↦
            if (p : ℕ) ∈ insert a S then (1 : ℂ) else dirichletLocalEuler η p s) := by
        funext p
        have hpval : (p : ℕ) ≠ a := fun hv ↦ hpa (hv ▸ p.prop)
        simp [hpval]
      rwa [← hfg]

/-- Infinite-product (`tprod`) formula for `dirichletExcisedLFunction η S s` on `1 < s.re`. -/
theorem dirichletExcisedLFunction_eulerProduct_tprod {N : ℕ} [NeZero N]
    (η : DirichletCharacter ℂ N) (S : Finset ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, if (p : ℕ) ∈ S then (1 : ℂ) else dirichletLocalEuler η p s) =
      dirichletExcisedLFunction η S s :=
  (dirichletExcisedLFunction_eulerProduct_hasProd η S hs).tprod_eq

/-- Empty isobaric list normalization `L^S(s, [] × ψ⁻¹) = 1`. -/
@[simp] theorem dirichletIsobaricLFunction_nil {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ N) (S : Finset ℕ) (s : ℂ) :
    dirichletIsobaricLFunction [] ψ S s = 1 := rfl

/-- Cons step for `dirichletIsobaricLFunction`. -/
@[simp] theorem dirichletIsobaricLFunction_cons {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (L : List (DirichletCharacter ℂ N))
    (ψ : DirichletCharacter ℂ N) (S : Finset ℕ) (s : ℂ) :
    dirichletIsobaricLFunction (χ :: L) ψ S s =
      dirichletExcisedLFunction (χ * ψ⁻¹) S s * dirichletIsobaricLFunction L ψ S s :=
  List.prod_cons

/-- Singleton normalization `L^S(s, [χ] × ψ⁻¹) = L^S(s, χ * ψ⁻¹)`. -/
theorem dirichletIsobaricLFunction_singleton {N : ℕ} [NeZero N]
    (χ ψ : DirichletCharacter ℂ N) (S : Finset ℕ) (s : ℂ) :
    dirichletIsobaricLFunction [χ] ψ S s = dirichletExcisedLFunction (χ * ψ⁻¹) S s := by
  simp [dirichletIsobaricLFunction]

/-- Multiplicativity of `dirichletIsobaricLFunction` across `List.append`. -/
@[simp] theorem dirichletIsobaricLFunction_append {N : ℕ} [NeZero N]
    (L₁ L₂ : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N)
    (S : Finset ℕ) (s : ℂ) :
    dirichletIsobaricLFunction (L₁ ++ L₂) ψ S s =
      dirichletIsobaricLFunction L₁ ψ S s * dirichletIsobaricLFunction L₂ ψ S s := by
  simp [dirichletIsobaricLFunction, List.prod_append]

/-- Permutation invariance of `dirichletIsobaricLFunction`. -/
theorem dirichletIsobaricLFunction_perm {N : ℕ} [NeZero N]
    {L₁ L₂ : List (DirichletCharacter ℂ N)} (h : L₁.Perm L₂)
    (ψ : DirichletCharacter ℂ N) (S : Finset ℕ) (s : ℂ) :
    dirichletIsobaricLFunction L₁ ψ S s = dirichletIsobaricLFunction L₂ ψ S s :=
  (h.map _).prod_eq

end FiniteExcisionGlobalLFunction

/-! ### 3. Asymptotic Pole Order at `s = 1` and Unconditional Cuspidal Dichotomy -/

section PoleOrderAndDichotomy

/-- A complex function `F : ℂ → ℂ` has asymptotic pole order `m : ℕ` at `s = 1` if
`(s - 1)^m * F(s)` converges to a finite non-zero complex limit `c ≠ 0` along `𝓝[≠] 1`. -/
def HasRankinPoleOrderAtOne (F : ℂ → ℂ) (m : ℕ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℂ ↦ (s - 1) ^ m * F s) (𝓝[≠] 1) (𝓝 c)

/-- Unfolding formula for `AutomorphicForm.HasRankinPoleOrderAtOne`. -/
lemma hasRankinPoleOrderAtOne_def (F : ℂ → ℂ) (m : ℕ) :
    HasRankinPoleOrderAtOne F m =
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℂ ↦ (s - 1) ^ m * F s) (𝓝[≠] 1) (𝓝 c) := rfl

/-- Logical equivalence characterization of `AutomorphicForm.HasRankinPoleOrderAtOne`. -/
theorem hasRankinPoleOrderAtOne_iff {F : ℂ → ℂ} {m : ℕ} :
    HasRankinPoleOrderAtOne F m ↔
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℂ ↦ (s - 1) ^ m * F s) (𝓝[≠] 1) (𝓝 c) := Iff.rfl

/-- Explicit residue `(∏_{p ∣ N} (1 - p⁻¹)) * P_S(1, 1_N)` of `L^S(s, 1_N)` at `s = 1`. -/
noncomputable def dirichletTrivExcisedResidue (N : ℕ) (S : Finset ℕ) : ℂ :=
  (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) *
    dirichletExcisionFactor (1 : DirichletCharacter ℂ N) S 1

/-- Unfolding formula for `AutomorphicForm.dirichletTrivExcisedResidue`. -/
lemma dirichletTrivExcisedResidue_def (N : ℕ) (S : Finset ℕ) :
    dirichletTrivExcisedResidue N S =
      (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) *
        dirichletExcisionFactor (1 : DirichletCharacter ℂ N) S 1 := rfl

/-- Occurrence multiplicity of a Dirichlet character `ψ` inside a formal isobaric list `L`. -/
noncomputable def dirichletIsobaricMultiplicity {N : ℕ}
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) : ℕ := by
  classical
  exact L.count ψ

/-- Pole order `0` at `s = 1` means `F(s)` tends to a finite non-zero limit along `𝓝[≠] 1`. -/
@[simp] theorem hasRankinPoleOrderAtOne_zero_iff {F : ℂ → ℂ} :
    HasRankinPoleOrderAtOne F 0 ↔ ∃ c : ℂ, c ≠ 0 ∧ Tendsto F (𝓝[≠] 1) (𝓝 c) := by
  simp [HasRankinPoleOrderAtOne]

/-- Simple pole (order `1`) characterization at `s = 1`. -/
theorem hasRankinPoleOrderAtOne_one_iff {F : ℂ → ℂ} :
    HasRankinPoleOrderAtOne F 1 ↔
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℂ ↦ (s - 1) * F s) (𝓝[≠] 1) (𝓝 c) := by
  simp [HasRankinPoleOrderAtOne]

/-- Any non-zero constant function `c ≠ 0` has asymptotic pole order `0` at `s = 1`. -/
theorem hasRankinPoleOrderAtOne_const {c : ℂ} (hc : c ≠ 0) :
    HasRankinPoleOrderAtOne (fun _ ↦ c) 0 :=
  hasRankinPoleOrderAtOne_zero_iff.mpr ⟨c, hc, tendsto_const_nhds⟩

/-- Congruence of `HasRankinPoleOrderAtOne` under eventual equality on `𝓝[≠] 1`. -/
theorem HasRankinPoleOrderAtOne.congr_nhdsWithin {F G : ℂ → ℂ} {m : ℕ}
    (hF : HasRankinPoleOrderAtOne F m) (hFG : F =ᶠ[𝓝[≠] 1] G) :
    HasRankinPoleOrderAtOne G m := by
  rcases hF with ⟨c, hc, ht⟩
  refine ⟨c, hc, ht.congr' ?_⟩
  filter_upwards [hFG] with s hs
  rw [hs]

/-- Additivity of asymptotic pole orders at `s = 1` under pointwise multiplication. -/
theorem HasRankinPoleOrderAtOne.mul {F G : ℂ → ℂ} {m n : ℕ}
    (hF : HasRankinPoleOrderAtOne F m) (hG : HasRankinPoleOrderAtOne G n) :
    HasRankinPoleOrderAtOne (fun s ↦ F s * G s) (m + n) := by
  rcases hF with ⟨c₁, hc₁, ht₁⟩
  rcases hG with ⟨c₂, hc₂, ht₂⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, (ht₁.mul ht₂).congr fun s ↦ ?_⟩
  rw [pow_add]
  ring

private lemma nhdsWithin_compl_one_neBot_complex : (𝓝[≠] (1 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hreal : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℂ) + ((n : ℂ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, inv_eq_zero]
  exact_mod_cast Nat.succ_ne_zero n

/-- Uniqueness of the asymptotic pole order `m : ℕ` at `s = 1`. -/
theorem HasRankinPoleOrderAtOne.unique {F : ℂ → ℂ} {m₁ m₂ : ℕ}
    (h₁ : HasRankinPoleOrderAtOne F m₁) (h₂ : HasRankinPoleOrderAtOne F m₂) :
    m₁ = m₂ := by
  have hne : (𝓝[≠] (1 : ℂ)).NeBot := nhdsWithin_compl_one_neBot_complex
  have aux : ∀ {a b : ℕ}, a < b → HasRankinPoleOrderAtOne F a →
      HasRankinPoleOrderAtOne F b → False := by
    intro a b hab ⟨c₁, _, ht₁⟩ ⟨c₂, hc₂, ht₂⟩
    have hd : b - a ≠ 0 := Nat.sub_ne_zero_of_lt hab
    have hcont : Continuous (fun s : ℂ ↦ (s - 1) ^ (b - a)) :=
      (continuous_id.sub continuous_const).pow (b - a)
    have hval : ((1 : ℂ) - 1) ^ (b - a) = 0 := by rw [sub_self, zero_pow hd]
    have hpow0 : Tendsto (fun s : ℂ ↦ (s - 1) ^ (b - a)) (𝓝[≠] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hval ▸ hcont.tendsto 1)
    have hmul0 : Tendsto (fun s : ℂ ↦ (s - 1) ^ b * F s) (𝓝[≠] 1) (𝓝 0) := by
      have hp := hpow0.mul ht₁
      rw [zero_mul] at hp
      exact hp.congr fun s ↦ by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hab.le]
    exact hc₂ (tendsto_nhds_unique ht₂ hmul0)
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact False.elim (aux hlt h₁ h₂)
  · rfl
  · exact False.elim (aux hgt h₂ h₁)

/-- Multiplying by a factor `G` continuous and non-vanishing at `s = 1` preserves
`HasRankinPoleOrderAtOne` for every `m : ℕ`. -/
theorem hasRankinPoleOrderAtOne_mul_iff_of_continuousAt_ne_zero
    {F G : ℂ → ℂ} (hG_cont : ContinuousAt G 1) (hG_ne : G 1 ≠ 0) (m : ℕ) :
    HasRankinPoleOrderAtOne (fun s ↦ F s * G s) m ↔ HasRankinPoleOrderAtOne F m := by
  have hG_pole : HasRankinPoleOrderAtOne G 0 :=
    hasRankinPoleOrderAtOne_zero_iff.mpr
      ⟨G 1, hG_ne, tendsto_nhdsWithin_of_tendsto_nhds hG_cont.tendsto⟩
  constructor
  · intro hFG
    have hG_inv : HasRankinPoleOrderAtOne (fun s ↦ (G s)⁻¹) 0 :=
      hasRankinPoleOrderAtOne_zero_iff.mpr
        ⟨(G 1)⁻¹, inv_ne_zero hG_ne,
          tendsto_nhdsWithin_of_tendsto_nhds (hG_cont.inv₀ hG_ne).tendsto⟩
    have hcomb : HasRankinPoleOrderAtOne (fun s ↦ (F s * G s) * (G s)⁻¹) m := by
      simpa only [add_zero] using hFG.mul hG_inv
    refine hcomb.congr_nhdsWithin ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hG_cont.eventually_ne hG_ne)]
      with s hs
    rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]
  · intro hF
    simpa only [add_zero] using hF.mul hG_pole

/-- Finite-prime excision invariance: `dirichletExcisedLFunction η S` and `η.LFunction` have
identical asymptotic pole orders at `s = 1` for every finite set `S : Finset ℕ`. -/
theorem hasRankinPoleOrderAtOne_dirichletExcisedLFunction_iff {N : ℕ} [NeZero N]
    (η : DirichletCharacter ℂ N) (S : Finset ℕ) (m : ℕ) :
    HasRankinPoleOrderAtOne (dirichletExcisedLFunction η S) m ↔
      HasRankinPoleOrderAtOne η.LFunction m :=
  hasRankinPoleOrderAtOne_mul_iff_of_continuousAt_ne_zero
    (continuous_dirichletExcisionFactor η S).continuousAt
    (dirichletExcisionFactor_one_ne_zero η S) m

/-- Strict non-vanishing of `dirichletTrivExcisedResidue N S`. -/
theorem dirichletTrivExcisedResidue_ne_zero (N : ℕ) (S : Finset ℕ) :
    dirichletTrivExcisedResidue N S ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
    (dirichletExcisionFactor_one_ne_zero 1 S)
  rw [sub_ne_zero, ne_comm, ne_eq, inv_eq_one]
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_one

/-- Explicit non-zero residue limit of `(s - 1) * dirichletExcisedLFunction 1 S s` at `s = 1`. -/
theorem tendsto_sub_one_mul_dirichletExcisedLFunction_triv {N : ℕ} [NeZero N] (S : Finset ℕ) :
    Tendsto (fun s : ℂ ↦ (s - 1) * dirichletExcisedLFunction (1 : DirichletCharacter ℂ N) S s)
      (𝓝[≠] 1) (𝓝 (dirichletTrivExcisedResidue N S)) := by
  have hex : Tendsto (dirichletExcisionFactor (1 : DirichletCharacter ℂ N) S) (𝓝[≠] 1)
      (𝓝 (dirichletExcisionFactor (1 : DirichletCharacter ℂ N) S 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_dirichletExcisionFactor (1 : DirichletCharacter ℂ N) S).tendsto 1)
  refine ((DirichletCharacter.LFunctionTrivChar_residue_one (N := N)).mul hex).congr fun s ↦ ?_
  rw [dirichletExcisedLFunction, DirichletCharacter.LFunctionTrivChar, mul_assoc]

/-- When `χ = ψ`, `(s - 1) * dirichletExcisedLFunction (χ * ψ⁻¹) S s` tends to
`dirichletTrivExcisedResidue N S ≠ 0` at `s = 1`. -/
theorem tendsto_sub_one_mul_dirichletExcisedLFunction_eq {N : ℕ} [NeZero N]
    {χ ψ : DirichletCharacter ℂ N} (h : χ = ψ) (S : Finset ℕ) :
    Tendsto (fun s : ℂ ↦ (s - 1) * dirichletExcisedLFunction (χ * ψ⁻¹) S s)
      (𝓝[≠] 1) (𝓝 (dirichletTrivExcisedResidue N S)) := by
  subst h
  rw [mul_inv_cancel]
  exact tendsto_sub_one_mul_dirichletExcisedLFunction_triv S

/-- Simple pole of order `1` at `s = 1` for the `S`-excised trivial-character `L`-function. -/
theorem hasRankinPoleOrderAtOne_dirichletExcisedLFunction_triv {N : ℕ} [NeZero N]
    (S : Finset ℕ) :
    HasRankinPoleOrderAtOne (dirichletExcisedLFunction (1 : DirichletCharacter ℂ N) S) 1 :=
  hasRankinPoleOrderAtOne_one_iff.mpr
    ⟨dirichletTrivExcisedResidue N S, dirichletTrivExcisedResidue_ne_zero N S,
      tendsto_sub_one_mul_dirichletExcisedLFunction_triv S⟩

/-- Self-twist simple pole: `dirichletExcisedLFunction (χ * χ⁻¹) S` has pole order `1` at `s = 1`.
-/
theorem hasRankinPoleOrderAtOne_dirichletExcisedLFunction_self {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (S : Finset ℕ) :
    HasRankinPoleOrderAtOne (dirichletExcisedLFunction (χ * χ⁻¹) S) 1 := by
  rw [mul_inv_cancel]
  exact hasRankinPoleOrderAtOne_dirichletExcisedLFunction_triv S

/-- Non-vanishing at `s = 1` of `dirichletExcisedLFunction η S` for any non-trivial `η ≠ 1`. -/
theorem dirichletExcisedLFunction_one_ne_zero_of_ne_one {N : ℕ} [NeZero N]
    {η : DirichletCharacter ℂ N} (hη : η ≠ 1) (S : Finset ℕ) :
    dirichletExcisedLFunction η S 1 ≠ 0 :=
  mul_ne_zero (DirichletCharacter.LFunction_apply_one_ne_zero hη)
    (dirichletExcisionFactor_one_ne_zero η S)

/-- Non-vanishing at `s = 1` of `dirichletExcisedLFunction (χ * ψ⁻¹) S` whenever `χ ≠ ψ`. -/
theorem dirichletExcisedLFunction_one_ne_zero_of_ne {N : ℕ} [NeZero N]
    {χ ψ : DirichletCharacter ℂ N} (h : χ ≠ ψ) (S : Finset ℕ) :
    dirichletExcisedLFunction (χ * ψ⁻¹) S 1 ≠ 0 :=
  dirichletExcisedLFunction_one_ne_zero_of_ne_one (mul_inv_eq_one.not.mpr h) S

/-- Vanishing residue `(s - 1) * L^S(s, χ * ψ⁻¹) → 0` at `s = 1` whenever `χ ≠ ψ`. -/
theorem tendsto_sub_one_mul_dirichletExcisedLFunction_zero_of_ne {N : ℕ} [NeZero N]
    {χ ψ : DirichletCharacter ℂ N} (h : χ ≠ ψ) (S : Finset ℕ) :
    Tendsto (fun s : ℂ ↦ (s - 1) * dirichletExcisedLFunction (χ * ψ⁻¹) S s)
      (𝓝[≠] 1) (𝓝 0) := by
  have hη : χ * ψ⁻¹ ≠ 1 := mul_inv_eq_one.not.mpr h
  have hcont : Continuous (fun s : ℂ ↦ (s - 1) * dirichletExcisedLFunction (χ * ψ⁻¹) S s) :=
    (continuous_id.sub continuous_const).mul
      (differentiable_dirichletExcisedLFunction_of_ne_one hη S).continuous
  have hval : ((1 : ℂ) - 1) * dirichletExcisedLFunction (χ * ψ⁻¹) S 1 = 0 := by
    rw [sub_self, zero_mul]
  exact tendsto_nhdsWithin_of_tendsto_nhds (hval ▸ hcont.tendsto 1)

/-- Asymptotic pole order `0` at `s = 1` of `dirichletExcisedLFunction η S` for `η ≠ 1`. -/
theorem hasRankinPoleOrderAtOne_dirichletExcisedLFunction_of_ne_one {N : ℕ} [NeZero N]
    {η : DirichletCharacter ℂ N} (hη : η ≠ 1) (S : Finset ℕ) :
    HasRankinPoleOrderAtOne (dirichletExcisedLFunction η S) 0 :=
  hasRankinPoleOrderAtOne_zero_iff.mpr
    ⟨dirichletExcisedLFunction η S 1, dirichletExcisedLFunction_one_ne_zero_of_ne_one hη S,
      tendsto_nhdsWithin_of_tendsto_nhds
        ((differentiable_dirichletExcisedLFunction_of_ne_one hη S).continuous.tendsto 1)⟩

/-- Asymptotic pole order `0` at `s = 1` of `dirichletExcisedLFunction (χ * ψ⁻¹) S` for `χ ≠ ψ`. -/
theorem hasRankinPoleOrderAtOne_dirichletExcisedLFunction_of_ne {N : ℕ} [NeZero N]
    {χ ψ : DirichletCharacter ℂ N} (h : χ ≠ ψ) (S : Finset ℕ) :
    HasRankinPoleOrderAtOne (dirichletExcisedLFunction (χ * ψ⁻¹) S) 0 :=
  hasRankinPoleOrderAtOne_dirichletExcisedLFunction_of_ne_one (mul_inv_eq_one.not.mpr h) S

end PoleOrderAndDichotomy

/-! ### 4. Global Isobaric Pole-Order Theorem and Unconditional Isobaric Rigidity -/

section GlobalIsobaricRigidity

/-- Empty list multiplicity `dirichletIsobaricMultiplicity [] ψ = 0`. -/
@[simp] theorem dirichletIsobaricMultiplicity_nil {N : ℕ} (ψ : DirichletCharacter ℂ N) :
    dirichletIsobaricMultiplicity [] ψ = 0 := by
  classical
  simp [dirichletIsobaricMultiplicity]

/-- Matching head increments `dirichletIsobaricMultiplicity` by `1`. -/
@[simp] theorem dirichletIsobaricMultiplicity_cons_self {N : ℕ} (ψ : DirichletCharacter ℂ N)
    (L : List (DirichletCharacter ℂ N)) :
    dirichletIsobaricMultiplicity (ψ :: L) ψ = dirichletIsobaricMultiplicity L ψ + 1 := by
  classical
  simp [dirichletIsobaricMultiplicity]

/-- Non-matching head `χ ≠ ψ` leaves `dirichletIsobaricMultiplicity` unchanged. -/
theorem dirichletIsobaricMultiplicity_cons_of_ne {N : ℕ} {χ ψ : DirichletCharacter ℂ N}
    (h : χ ≠ ψ) (L : List (DirichletCharacter ℂ N)) :
    dirichletIsobaricMultiplicity (χ :: L) ψ = dirichletIsobaricMultiplicity L ψ := by
  classical
  simpa [dirichletIsobaricMultiplicity] using List.count_cons_of_ne h

/-- Matching singleton multiplicity equals `1`. -/
theorem dirichletIsobaricMultiplicity_singleton_self {N : ℕ} (ψ : DirichletCharacter ℂ N) :
    dirichletIsobaricMultiplicity [ψ] ψ = 1 := by simp

/-- Non-matching singleton multiplicity equals `0`. -/
theorem dirichletIsobaricMultiplicity_singleton_of_ne {N : ℕ} {χ ψ : DirichletCharacter ℂ N}
    (h : χ ≠ ψ) : dirichletIsobaricMultiplicity [χ] ψ = 0 := by
  rw [dirichletIsobaricMultiplicity_cons_of_ne h, dirichletIsobaricMultiplicity_nil]

/-- Additivity of `dirichletIsobaricMultiplicity` across `List.append`. -/
@[simp] theorem dirichletIsobaricMultiplicity_append {N : ℕ}
    (L₁ L₂ : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) :
    dirichletIsobaricMultiplicity (L₁ ++ L₂) ψ =
      dirichletIsobaricMultiplicity L₁ ψ + dirichletIsobaricMultiplicity L₂ ψ := by
  classical
  simp [dirichletIsobaricMultiplicity, List.count_append]

/-- Permutation invariance of `dirichletIsobaricMultiplicity`. -/
theorem dirichletIsobaricMultiplicity_perm {N : ℕ} {L₁ L₂ : List (DirichletCharacter ℂ N)}
    (h : L₁.Perm L₂) (ψ : DirichletCharacter ℂ N) :
    dirichletIsobaricMultiplicity L₁ ψ = dirichletIsobaricMultiplicity L₂ ψ := by
  classical
  simpa [dirichletIsobaricMultiplicity] using h.count_eq ψ

/-- Compatibility of `dirichletIsobaricMultiplicity` with `List.count` under `DecidableEq`. -/
theorem dirichletIsobaricMultiplicity_eq_count {N : ℕ} [DecidableEq (DirichletCharacter ℂ N)]
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) :
    dirichletIsobaricMultiplicity L ψ = L.count ψ := by
  induction L with
  | nil => simp
  | cons χ L ih =>
    by_cases h : χ = ψ
    · subst h
      rw [dirichletIsobaricMultiplicity_cons_self, List.count_cons_self, ih]
    · rw [dirichletIsobaricMultiplicity_cons_of_ne h, List.count_cons_of_ne h, ih]

/-- `dirichletIsobaricLFunction L ψ S` has asymptotic pole order
`dirichletIsobaricMultiplicity L ψ` at `s = 1`. -/
theorem hasRankinPoleOrderAtOne_dirichletIsobaricLFunction {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (S : Finset ℕ) :
    HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L ψ S)
      (dirichletIsobaricMultiplicity L ψ) := by
  induction L with
  | nil =>
    rw [dirichletIsobaricMultiplicity_nil]
    exact hasRankinPoleOrderAtOne_const one_ne_zero
  | cons χ L ih =>
    have hfun : dirichletIsobaricLFunction (χ :: L) ψ S =
        fun s ↦ dirichletExcisedLFunction (χ * ψ⁻¹) S s * dirichletIsobaricLFunction L ψ S s := by
      ext s
      exact dirichletIsobaricLFunction_cons χ L ψ S s
    rw [hfun]
    by_cases h : χ = ψ
    · subst h
      rw [dirichletIsobaricMultiplicity_cons_self, add_comm]
      exact (hasRankinPoleOrderAtOne_dirichletExcisedLFunction_self χ S).mul ih
    · rw [dirichletIsobaricMultiplicity_cons_of_ne h]
      simpa only [zero_add] using
        (hasRankinPoleOrderAtOne_dirichletExcisedLFunction_of_ne h S).mul ih

/-- **Exact Global Isobaric Pole-Order Characterization**: `(s - 1)^m * L^S(s, L × ψ⁻¹)` converges
to a finite non-zero complex limit at `s = 1` iff `m = dirichletIsobaricMultiplicity L ψ`,
independently of the finite excised prime set `S`. -/
theorem hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N)
    (S : Finset ℕ) (m : ℕ) :
    HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L ψ S) m ↔
      m = dirichletIsobaricMultiplicity L ψ :=
  ⟨fun hm ↦ hm.unique (hasRankinPoleOrderAtOne_dirichletIsobaricLFunction L ψ S),
    fun hm ↦ hm ▸ hasRankinPoleOrderAtOne_dirichletIsobaricLFunction L ψ S⟩

/-- `List.count` formulation of `hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff`. -/
theorem hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff_count {N : ℕ} [NeZero N]
    [DecidableEq (DirichletCharacter ℂ N)]
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N)
    (S : Finset ℕ) (m : ℕ) :
    HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L ψ S) m ↔ m = L.count ψ := by
  rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff,
    dirichletIsobaricMultiplicity_eq_count]

/-- Complete independence of global isobaric pole orders at `s = 1` from the finite set `S`. -/
theorem hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_excision_indep {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N)
    (S₁ S₂ : Finset ℕ) (m : ℕ) :
    HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L ψ S₁) m ↔
      HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L ψ S₂) m := by
  rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff,
    hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff]

/-- **Unconditional Global Dirichlet Isobaric Rigidity (`List.Perm` form)**: two formal isobaric
sums `L₁, L₂` of Dirichlet characters modulo `N` have the same `S_i(ψ)`-excised Rankin–Selberg
asymptotic pole order at `s = 1` against every twist `ψ` if and only if `L₁.Perm L₂`. -/
theorem dirichletIsobaric_rigidity_perm {N : ℕ} [NeZero N]
    {L₁ L₂ : List (DirichletCharacter ℂ N)}
    (S₁ S₂ : DirichletCharacter ℂ N → Finset ℕ) :
    (∀ (ψ : DirichletCharacter ℂ N) (m : ℕ),
      HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L₁ ψ (S₁ ψ)) m ↔
        HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L₂ ψ (S₂ ψ)) m) ↔
      L₁.Perm L₂ := by
  classical
  rw [List.perm_iff_count]
  constructor
  · intro h ψ
    have hiff := h ψ (L₁.count ψ)
    rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff_count,
      hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff_count] at hiff
    exact hiff.mp rfl
  · intro hcount ψ m
    rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff_count,
      hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff_count, hcount ψ]

/-- **Unconditional Global Dirichlet Isobaric Rigidity (`Multiset` form)**: matching
`S_i(ψ)`-excised Rankin–Selberg pole orders at `s = 1` across all twists `ψ` holds if and only if
`(L₁ : Multiset _) = (L₂ : Multiset _)`. -/
theorem dirichletIsobaric_rigidity_multiset {N : ℕ} [NeZero N]
    {L₁ L₂ : List (DirichletCharacter ℂ N)}
    (S₁ S₂ : DirichletCharacter ℂ N → Finset ℕ) :
    (∀ (ψ : DirichletCharacter ℂ N) (m : ℕ),
      HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L₁ ψ (S₁ ψ)) m ↔
        HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L₂ ψ (S₂ ψ)) m) ↔
      (L₁ : Multiset (DirichletCharacter ℂ N)) = (L₂ : Multiset (DirichletCharacter ℂ N)) := by
  rw [Multiset.coe_eq_coe]
  exact dirichletIsobaric_rigidity_perm S₁ S₂

/-- **Strong Multiplicity One (`r = t = 1`)** for global `S`-excised Dirichlet `L`-functions. -/
theorem dirichletIsobaric_strong_multiplicity_one {N : ℕ} [NeZero N]
    {χ₁ χ₂ : DirichletCharacter ℂ N}
    (S₁ S₂ : DirichletCharacter ℂ N → Finset ℕ) :
    (∀ (ψ : DirichletCharacter ℂ N) (m : ℕ),
      HasRankinPoleOrderAtOne (dirichletIsobaricLFunction [χ₁] ψ (S₁ ψ)) m ↔
        HasRankinPoleOrderAtOne (dirichletIsobaricLFunction [χ₂] ψ (S₂ ψ)) m) ↔
      χ₁ = χ₂ := by
  rw [dirichletIsobaric_rigidity_perm, List.perm_singleton]
  simp

/-- **Left Common-Summand Cancellation** for global `S`-excised Dirichlet isobaric sums. -/
theorem dirichletIsobaric_append_cancel_left_iff_perm {N : ℕ} [NeZero N]
    (M : List (DirichletCharacter ℂ N)) {L₁ L₂ : List (DirichletCharacter ℂ N)}
    (S₁ S₂ : DirichletCharacter ℂ N → Finset ℕ) :
    (∀ (ψ : DirichletCharacter ℂ N) (m : ℕ),
      HasRankinPoleOrderAtOne (dirichletIsobaricLFunction (M ++ L₁) ψ (S₁ ψ)) m ↔
        HasRankinPoleOrderAtOne (dirichletIsobaricLFunction (M ++ L₂) ψ (S₂ ψ)) m) ↔
      L₁.Perm L₂ := by
  rw [dirichletIsobaric_rigidity_perm]
  exact List.perm_append_left_iff M

/-- **Right Common-Summand Cancellation** for global `S`-excised Dirichlet isobaric sums. -/
theorem dirichletIsobaric_append_cancel_right_iff_perm {N : ℕ} [NeZero N]
    {L₁ L₂ : List (DirichletCharacter ℂ N)} (M : List (DirichletCharacter ℂ N))
    (S₁ S₂ : DirichletCharacter ℂ N → Finset ℕ) :
    (∀ (ψ : DirichletCharacter ℂ N) (m : ℕ),
      HasRankinPoleOrderAtOne (dirichletIsobaricLFunction (L₁ ++ M) ψ (S₁ ψ)) m ↔
        HasRankinPoleOrderAtOne (dirichletIsobaricLFunction (L₂ ++ M) ψ (S₂ ψ)) m) ↔
      L₁.Perm L₂ := by
  rw [dirichletIsobaric_rigidity_perm]
  exact List.perm_append_right_iff M

end GlobalIsobaricRigidity

/-! ### 5. Concrete Moduli Witnesses (`N = 1, 3, 4, 5`) -/

section ConcreteWitnesses

/-- Integer-valued nontrivial quadratic multiplicative character modulo `3` (`1 ↦ 1`, `2 ↦ -1`). -/
@[simps] def quadCharZModThree : MulChar (ZMod 3) ℤ where
  toFun a := match a with | 0 => 0 | 1 => 1 | 2 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- Complex-valued nontrivial quadratic Dirichlet character modulo `3`. -/
noncomputable def dirichletQuadCharModThree : DirichletCharacter ℂ 3 :=
  quadCharZModThree.ringHomComp (Int.castRingHom ℂ)

/-- `dirichletQuadCharModThree` is nontrivial (`dirichletQuadCharModThree ≠ 1`). -/
theorem dirichletQuadCharModThree_ne_one : dirichletQuadCharModThree ≠ 1 := by
  intro h
  have hval : dirichletQuadCharModThree 2 = (1 : DirichletCharacter ℂ 3) 2 :=
    congrFun (congrArg DFunLike.coe h) 2
  have hu : IsUnit (2 : ZMod 3) := by decide
  rw [dirichletQuadCharModThree, MulChar.ringHomComp_apply, MulChar.one_apply hu] at hval
  have htwo : quadCharZModThree 2 = -1 := rfl
  rw [htwo] at hval
  norm_num at hval

/-- `dirichletQuadCharModThree` has order `2` in `DirichletCharacter ℂ 3`. -/
@[simp] theorem dirichletQuadCharModThree_sq : dirichletQuadCharModThree ^ 2 = 1 := by
  have hq : quadCharZModThree.IsQuadratic := by
    unfold MulChar.IsQuadratic
    decide
  exact (hq.comp (Int.castRingHom ℂ)).sq_eq_one

/-- Complex-valued nontrivial quadratic Dirichlet character `χ₄` modulo `4`. -/
noncomputable def dirichletChiFour : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- `dirichletChiFour` is nontrivial (`dirichletChiFour ≠ 1`). -/
theorem dirichletChiFour_ne_one : dirichletChiFour ≠ 1 := by
  intro h
  have hval : dirichletChiFour 3 = (1 : DirichletCharacter ℂ 4) 3 :=
    congrFun (congrArg DFunLike.coe h) 3
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [dirichletChiFour, MulChar.ringHomComp_apply, MulChar.one_apply hu] at hval
  have hthree : ZMod.χ₄ 3 = -1 := rfl
  rw [hthree] at hval
  norm_num at hval

/-- `dirichletChiFour` has order `2` in `DirichletCharacter ℂ 4`. -/
@[simp] theorem dirichletChiFour_sq : dirichletChiFour ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one

/-- On `n ≡ 1 (mod 4)`, `dirichletChiFour n = 1`. -/
theorem dirichletChiFour_apply_of_mod_four_eq_one {n : ℕ} (hn : n % 4 = 1) :
    dirichletChiFour n = 1 := by
  rw [dirichletChiFour, MulChar.ringHomComp_apply, ZMod.χ₄_nat_one_mod_four hn]
  simp

/-- On `n ≡ 3 (mod 4)`, `dirichletChiFour n = -1`. -/
theorem dirichletChiFour_apply_of_mod_four_eq_three {n : ℕ} (hn : n % 4 = 3) :
    dirichletChiFour n = -1 := by
  rw [dirichletChiFour, MulChar.ringHomComp_apply, ZMod.χ₄_nat_three_mod_four hn]
  simp

/-- On even `n`, `dirichletChiFour n = 0`. -/
theorem dirichletChiFour_apply_of_even {n : ℕ} (hn : n % 2 = 0) :
    dirichletChiFour n = 0 := by
  rw [dirichletChiFour, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]
  simp [hn]

/-- Integer-valued nontrivial quadratic Legendre character modulo `5` (`1, 4 ↦ 1`, `2, 3 ↦ -1`). -/
@[simps] def quadCharZModFive : MulChar (ZMod 5) ℤ where
  toFun a := match a with | 0 => 0 | 1 | 4 => 1 | 2 | 3 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- Complex-valued nontrivial quadratic Dirichlet character modulo `5`. -/
noncomputable def dirichletQuadCharModFive : DirichletCharacter ℂ 5 :=
  quadCharZModFive.ringHomComp (Int.castRingHom ℂ)

/-- `dirichletQuadCharModFive` is nontrivial (`dirichletQuadCharModFive ≠ 1`). -/
theorem dirichletQuadCharModFive_ne_one : dirichletQuadCharModFive ≠ 1 := by
  intro h
  have hval : dirichletQuadCharModFive 2 = (1 : DirichletCharacter ℂ 5) 2 :=
    congrFun (congrArg DFunLike.coe h) 2
  have hu : IsUnit (2 : ZMod 5) := by decide
  rw [dirichletQuadCharModFive, MulChar.ringHomComp_apply, MulChar.one_apply hu] at hval
  have htwo : quadCharZModFive 2 = -1 := rfl
  rw [htwo] at hval
  norm_num at hval

/-- `dirichletQuadCharModFive` has order `2` in `DirichletCharacter ℂ 5`. -/
@[simp] theorem dirichletQuadCharModFive_sq : dirichletQuadCharModFive ^ 2 = 1 := by
  have hq : quadCharZModFive.IsQuadratic := by
    unfold MulChar.IsQuadratic
    decide
  exact (hq.comp (Int.castRingHom ℂ)).sq_eq_one

/-- Sample non-empty finite bad-prime excision set `{2, 3, 5}`. -/
def dirichletSampleBadPrimes : Finset ℕ := {2, 3, 5}

/-- Two-summand multiplicity-free Dirichlet isobaric list `[1, χ₃]` modulo `3`. -/
noncomputable def dirichletModThreePairList : List (DirichletCharacter ℂ 3) :=
  [1, dirichletQuadCharModThree]

/-- Two-summand multiplicity-free Dirichlet isobaric list `[1, χ₄]` modulo `4`. -/
noncomputable def dirichletModFourPairList : List (DirichletCharacter ℂ 4) :=
  [1, dirichletChiFour]

/-- Three-summand Dirichlet isobaric list `[χ₄, 1, χ₄]` modulo `4` with multiplicity `2` on `χ₄`. -/
noncomputable def dirichletModFourTripleList : List (DirichletCharacter ℂ 4) :=
  [dirichletChiFour, 1, dirichletChiFour]

/-- Three-summand Dirichlet isobaric list `[1, χ₅, 1]` modulo `5` with multiplicity `2` on `1`. -/
noncomputable def dirichletModFiveTripleList : List (DirichletCharacter ℂ 5) :=
  [1, dirichletQuadCharModFive, 1]

/-- Concrete `N = 1` witness: `[1]` with excised set `{2, 3, 5}` has pole order `1` at `s = 1`. -/
theorem hasRankinPoleOrderAtOne_modOne_witness :
    HasRankinPoleOrderAtOne
      (dirichletIsobaricLFunction [(1 : DirichletCharacter ℂ 1)] 1 dirichletSampleBadPrimes) 1 := by
  rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff]
  simp

/-- Concrete `N = 3` witness: `dirichletModThreePairList` has `{2, 3, 5}`-excised pole order `1`
against both `1` and `dirichletQuadCharModThree`. -/
theorem hasRankinPoleOrderAtOne_modThreePairList_witness :
    HasRankinPoleOrderAtOne
        (dirichletIsobaricLFunction dirichletModThreePairList 1 dirichletSampleBadPrimes) 1 ∧
      HasRankinPoleOrderAtOne
        (dirichletIsobaricLFunction dirichletModThreePairList dirichletQuadCharModThree
          dirichletSampleBadPrimes) 1 := by
  have h1ne : (1 : DirichletCharacter ℂ 3) ≠ dirichletQuadCharModThree :=
    dirichletQuadCharModThree_ne_one.symm
  refine ⟨?_, ?_⟩
  · rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff, dirichletModThreePairList,
      dirichletIsobaricMultiplicity_cons_self,
      dirichletIsobaricMultiplicity_singleton_of_ne dirichletQuadCharModThree_ne_one]
  · rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff, dirichletModThreePairList,
      dirichletIsobaricMultiplicity_cons_of_ne h1ne, dirichletIsobaricMultiplicity_singleton_self]

/-- Concrete `N = 4` two-summand witness: `dirichletModFourPairList` has `{2, 3, 5}`-excised pole
order `1` against both `1` and `dirichletChiFour`. -/
theorem hasRankinPoleOrderAtOne_modFourPairList_witness :
    HasRankinPoleOrderAtOne
        (dirichletIsobaricLFunction dirichletModFourPairList 1 dirichletSampleBadPrimes) 1 ∧
      HasRankinPoleOrderAtOne
        (dirichletIsobaricLFunction dirichletModFourPairList dirichletChiFour
          dirichletSampleBadPrimes) 1 := by
  have h1ne : (1 : DirichletCharacter ℂ 4) ≠ dirichletChiFour := dirichletChiFour_ne_one.symm
  refine ⟨?_, ?_⟩
  · rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff, dirichletModFourPairList,
      dirichletIsobaricMultiplicity_cons_self,
      dirichletIsobaricMultiplicity_singleton_of_ne dirichletChiFour_ne_one]
  · rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff, dirichletModFourPairList,
      dirichletIsobaricMultiplicity_cons_of_ne h1ne, dirichletIsobaricMultiplicity_singleton_self]

/-- Concrete `N = 4` three-summand witness: `dirichletModFourTripleList` has `{2, 3, 5}`-excised
pole order `2` against `dirichletChiFour` and `1` against `1`. -/
theorem hasRankinPoleOrderAtOne_modFourTripleList_witness :
    HasRankinPoleOrderAtOne
        (dirichletIsobaricLFunction dirichletModFourTripleList dirichletChiFour
          dirichletSampleBadPrimes) 2 ∧
      HasRankinPoleOrderAtOne
        (dirichletIsobaricLFunction dirichletModFourTripleList 1 dirichletSampleBadPrimes) 1 := by
  have h1ne : (1 : DirichletCharacter ℂ 4) ≠ dirichletChiFour := dirichletChiFour_ne_one.symm
  refine ⟨?_, ?_⟩
  · rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff, dirichletModFourTripleList,
      dirichletIsobaricMultiplicity_cons_self, dirichletIsobaricMultiplicity_cons_of_ne h1ne,
      dirichletIsobaricMultiplicity_singleton_self]
  · rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff, dirichletModFourTripleList,
      dirichletIsobaricMultiplicity_cons_of_ne dirichletChiFour_ne_one,
      dirichletIsobaricMultiplicity_cons_self,
      dirichletIsobaricMultiplicity_singleton_of_ne dirichletChiFour_ne_one]

/-- Concrete `N = 5` three-summand witness: `dirichletModFiveTripleList` has `{2, 3, 5}`-excised
pole order `2` against `1` and `1` against `dirichletQuadCharModFive`. -/
theorem hasRankinPoleOrderAtOne_modFiveTripleList_witness :
    HasRankinPoleOrderAtOne
        (dirichletIsobaricLFunction dirichletModFiveTripleList 1 dirichletSampleBadPrimes) 2 ∧
      HasRankinPoleOrderAtOne
        (dirichletIsobaricLFunction dirichletModFiveTripleList dirichletQuadCharModFive
          dirichletSampleBadPrimes) 1 := by
  have h1ne : (1 : DirichletCharacter ℂ 5) ≠ dirichletQuadCharModFive :=
    dirichletQuadCharModFive_ne_one.symm
  refine ⟨?_, ?_⟩
  · rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff, dirichletModFiveTripleList,
      dirichletIsobaricMultiplicity_cons_self,
      dirichletIsobaricMultiplicity_cons_of_ne dirichletQuadCharModFive_ne_one,
      dirichletIsobaricMultiplicity_singleton_self]
  · rw [hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_iff, dirichletModFiveTripleList,
      dirichletIsobaricMultiplicity_cons_of_ne h1ne, dirichletIsobaricMultiplicity_cons_self,
      dirichletIsobaricMultiplicity_singleton_of_ne h1ne]

end ConcreteWitnesses

/-! ### 6. Hypothesis-Sharpness Counterexamples (Infinite Excision & Boundary Satake Pole) -/

section SharpnessCounterexamples

/-- Set of primes `{p | p.Prime ∧ χ p ≠ 1}` on which a Dirichlet character `χ` differs from `1`. -/
def dirichletDistinguishingPrimeSet {N : ℕ} (χ : DirichletCharacter ℂ N) : Set ℕ :=
  {p : ℕ | p.Prime ∧ χ p ≠ 1}

/-- Unfolding formula for `AutomorphicForm.dirichletDistinguishingPrimeSet`. -/
lemma dirichletDistinguishingPrimeSet_def {N : ℕ} (χ : DirichletCharacter ℂ N) :
    dirichletDistinguishingPrimeSet χ = {p : ℕ | p.Prime ∧ χ p ≠ 1} := rfl

/-- Outside `dirichletDistinguishingPrimeSet χ`, the local Euler factor of `χ` at any prime `p`
is identical to `(1 - p^(-s))⁻¹` and to the local Euler factor of the trivial character `1`. -/
theorem dirichletLocalEuler_eq_triv_of_not_mem_distinguishing {N : ℕ}
    (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ dirichletDistinguishingPrimeSet χ) (s : ℂ) :
    dirichletLocalEuler χ p s = (1 - (p : ℂ) ^ (-s))⁻¹ ∧
      dirichletLocalEuler χ p s = dirichletLocalEuler (1 : DirichletCharacter ℂ N) p s := by
  have hχp : χ p = 1 := by
    by_contra hne
    exact hpS ⟨hp, hne⟩
  have hu : IsUnit (p : ZMod N) := (MulChar.apply_ne_zero_iff (χ := χ)).mp (hχp ▸ one_ne_zero)
  have h1p : (1 : DirichletCharacter ℂ N) p = 1 := MulChar.one_apply hu
  exact ⟨by simp [dirichletLocalEuler, dirichletLocalDenom, hχp],
    by simp [dirichletLocalEuler, dirichletLocalDenom, hχp, h1p]⟩

/-- Outside `dirichletDistinguishingPrimeSet χ`, all twisted local Rankin–Selberg factors of `[χ]`
and `[1]` agree identically against every twist `ψ`. -/
theorem dirichletIsobaricLocalEuler_eq_triv_of_not_mem_distinguishing {N : ℕ}
    (χ ψ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ dirichletDistinguishingPrimeSet χ) (s : ℂ) :
    dirichletIsobaricLocalEuler [χ] ψ p s =
      dirichletIsobaricLocalEuler [(1 : DirichletCharacter ℂ N)] ψ p s := by
  have hχp : χ p = 1 := by
    by_contra hne
    exact hpS ⟨hp, hne⟩
  have hu : IsUnit (p : ZMod N) := (MulChar.apply_ne_zero_iff (χ := χ)).mp (hχp ▸ one_ne_zero)
  have h1p : (1 : DirichletCharacter ℂ N) p = 1 := MulChar.one_apply hu
  simp [dirichletIsobaricLocalEuler, dirichletLocalEuler, dirichletLocalDenom,
    MulChar.mul_apply, hχp, h1p]

/-- At every prime `p ≡ 1 (mod 4)`, the local Euler factors of `dirichletChiFour` and `1` coincide
with `(1 - p^(-s))⁻¹`. -/
theorem dirichletLocalEuler_dirichletChiFour_eq_triv_of_mod_four_eq_one
    {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) (s : ℂ) :
    dirichletLocalEuler dirichletChiFour p s = (1 - (p : ℂ) ^ (-s))⁻¹ ∧
      dirichletLocalEuler dirichletChiFour p s =
        dirichletLocalEuler (1 : DirichletCharacter ℂ 4) p s :=
  dirichletLocalEuler_eq_triv_of_not_mem_distinguishing dirichletChiFour hp
    (fun h ↦ h.2 (dirichletChiFour_apply_of_mod_four_eq_one hmod)) s

/-- Concrete primes `p = 2, 3, 7, 11` belong to `dirichletDistinguishingPrimeSet dirichletChiFour`,
with `χ₄(3) = χ₄(7) = χ₄(11) = -1`. -/
theorem mem_dirichletDistinguishingPrimeSet_dirichletChiFour_concrete :
    2 ∈ dirichletDistinguishingPrimeSet dirichletChiFour ∧
      3 ∈ dirichletDistinguishingPrimeSet dirichletChiFour ∧
      7 ∈ dirichletDistinguishingPrimeSet dirichletChiFour ∧
      11 ∈ dirichletDistinguishingPrimeSet dirichletChiFour ∧
      dirichletChiFour 3 = -1 ∧ dirichletChiFour 7 = -1 ∧ dirichletChiFour 11 = -1 := by
  have h2 : dirichletChiFour 2 = 0 := dirichletChiFour_apply_of_even (by decide)
  have h3 : dirichletChiFour 3 = -1 := dirichletChiFour_apply_of_mod_four_eq_three (by decide)
  have h7 : dirichletChiFour 7 = -1 := dirichletChiFour_apply_of_mod_four_eq_three (by decide)
  have h11 : dirichletChiFour 11 = -1 := dirichletChiFour_apply_of_mod_four_eq_three (by decide)
  have hnem1 : (-1 : ℂ) ≠ 1 := by norm_num
  exact ⟨⟨Nat.prime_two, h2 ▸ zero_ne_one⟩, ⟨Nat.prime_three, h3 ▸ hnem1⟩,
    ⟨by decide, h7 ▸ hnem1⟩, ⟨by decide, h11 ▸ hnem1⟩, h3, h7, h11⟩

/-- `dirichletDistinguishingPrimeSet dirichletChiFour` is infinite (containing all primes
`p ≡ 3 (mod 4)`). -/
theorem infinite_dirichletDistinguishingPrimeSet_dirichletChiFour :
    (dirichletDistinguishingPrimeSet dirichletChiFour).Infinite := by
  have hinf : {p : ℕ | p.Prime ∧ p ≡ 3 [MOD 4]}.Infinite :=
    Nat.infinite_setOfPred_prime_and_modEq (by decide : 4 ≠ 0) (by decide : Nat.Coprime 3 4)
  refine hinf.mono ?_
  rintro p ⟨hp1, hp2⟩
  refine ⟨hp1, ?_⟩
  rw [dirichletChiFour_apply_of_mod_four_eq_three hp2]
  norm_num

/-- `[dirichletChiFour]` is NOT a permutation of `[1]` in `List (DirichletCharacter ℂ 4)`. -/
theorem not_perm_dirichletChiFour_singleton_one :
    ¬ ([dirichletChiFour] : List (DirichletCharacter ℂ 4)).Perm [1] := by
  simp [dirichletChiFour_ne_one]

/-- **Sharpness Counterexample 1 (Infinite Prime Excision Breaks Rigidity)**: there exists a
nontrivial character `χ : DirichletCharacter ℂ 4` (`[χ]` not a permutation of `[1]`) and an
infinite set of primes `S_inf` containing `3, 7, 11` outside which every local Euler factor and
twisted local Rankin–Selberg factor of `χ` coincides identically with that of `1`. -/
theorem exists_nontrivial_dirichletChar_infinite_excision_sharpness :
    ∃ (χ : DirichletCharacter ℂ 4) (S_inf : Set ℕ),
      χ ≠ 1 ∧
      ¬ ([χ] : List (DirichletCharacter ℂ 4)).Perm [1] ∧
      S_inf.Infinite ∧
      (3 ∈ S_inf ∧ 7 ∈ S_inf ∧ 11 ∈ S_inf) ∧
      ∀ p : ℕ, p.Prime → p ∉ S_inf → ∀ (ψ : DirichletCharacter ℂ 4) (s : ℂ),
        dirichletLocalEuler χ p s = dirichletLocalEuler (1 : DirichletCharacter ℂ 4) p s ∧
          dirichletIsobaricLocalEuler [χ] ψ p s = dirichletIsobaricLocalEuler [1] ψ p s := by
  have hc := mem_dirichletDistinguishingPrimeSet_dirichletChiFour_concrete
  exact ⟨dirichletChiFour, dirichletDistinguishingPrimeSet dirichletChiFour,
    dirichletChiFour_ne_one, not_perm_dirichletChiFour_singleton_one,
    infinite_dirichletDistinguishingPrimeSet_dirichletChiFour, ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1⟩,
    fun _ hp hpS ψ s ↦
      ⟨(dirichletLocalEuler_eq_triv_of_not_mem_distinguishing dirichletChiFour hp hpS s).2,
        dirichletIsobaricLocalEuler_eq_triv_of_not_mem_distinguishing
          dirichletChiFour ψ hp hpS s⟩⟩

/-- Rank-`1` Satake local Rankin–Selberg denominator `1 - α * β * p^(-s)` at place `p`. -/
noncomputable def satakeRankOneLocalDenom (α β : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  1 - α * β * (p : ℂ) ^ (-s)

/-- Unfolding formula for `AutomorphicForm.satakeRankOneLocalDenom`. -/
lemma satakeRankOneLocalDenom_def (α β : ℂ) (p : ℕ) (s : ℂ) :
    satakeRankOneLocalDenom α β p s = 1 - α * β * (p : ℂ) ^ (-s) := rfl

/-- Rank-`1` Satake local Rankin–Selberg Euler factor `(1 - α * β * p^(-s))⁻¹` at place `p`. -/
noncomputable def satakeRankOneLocalEuler (α β : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  (satakeRankOneLocalDenom α β p s)⁻¹

/-- Unfolding formula for `AutomorphicForm.satakeRankOneLocalEuler`. -/
lemma satakeRankOneLocalEuler_def (α β : ℂ) (p : ℕ) (s : ℂ) :
    satakeRankOneLocalEuler α β p s = (satakeRankOneLocalDenom α β p s)⁻¹ := rfl

/-- Compatibility of `satakeRankOneLocalDenom` with `dirichletLocalDenom (χ * ψ⁻¹)`. -/
@[simp] theorem satakeRankOneLocalDenom_dirichlet_eq {N : ℕ} (χ ψ : DirichletCharacter ℂ N)
    (p : ℕ) (s : ℂ) :
    satakeRankOneLocalDenom (χ p) (ψ⁻¹ p) p s = dirichletLocalDenom (χ * ψ⁻¹) p s := rfl

/-- Under `‖α‖ < √p` and `‖β‖ < √p` at prime `p`, `satakeRankOneLocalDenom α β p 1 ≠ 0`. -/
theorem satakeRankOneLocalDenom_one_ne_zero_of_lt_sqrt {α β : ℂ} {p : ℕ} (hp : p.Prime)
    (hα : ‖α‖ < Real.sqrt p) (hβ : ‖β‖ < Real.sqrt p) :
    satakeRankOneLocalDenom α β p 1 ≠ 0 := by
  rw [satakeRankOneLocalDenom, cpow_neg_one, sub_ne_zero]
  intro heq
  have hnorm : ‖α * β * (p : ℂ)⁻¹‖ = 1 := heq ▸ norm_one
  rw [norm_mul, norm_mul, norm_inv, norm_natCast] at hnorm
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hmul : ‖α‖ * ‖β‖ < Real.sqrt p * Real.sqrt p :=
    mul_lt_mul'' hα hβ (norm_nonneg α) (norm_nonneg β)
  rw [Real.mul_self_sqrt hp_pos.le] at hmul
  exact ((div_eq_mul_inv (‖α‖ * ‖β‖) (p : ℝ)) ▸ (div_lt_one hp_pos).mpr hmul).ne hnorm

/-- Boundary Satake parameter `α_p = √p ∈ ℂ` reaching `|α_p| = p^(1/2)`. -/
noncomputable def dirichletBoundarySatake (p : ℕ) : ℂ := (Real.sqrt p : ℂ)

/-- Unfolding formula for `AutomorphicForm.dirichletBoundarySatake`. -/
lemma dirichletBoundarySatake_def (p : ℕ) : dirichletBoundarySatake p = (Real.sqrt p : ℂ) := rfl

/-- Exact boundary norm `‖dirichletBoundarySatake p‖ = √p`. -/
@[simp] theorem norm_dirichletBoundarySatake (p : ℕ) :
    ‖dirichletBoundarySatake p‖ = Real.sqrt p := by
  rw [dirichletBoundarySatake, Complex.norm_of_nonneg (Real.sqrt_nonneg p)]

/-- Product identity `dirichletBoundarySatake p * dirichletBoundarySatake p = p`. -/
@[simp] theorem mul_self_dirichletBoundarySatake (p : ℕ) :
    dirichletBoundarySatake p * dirichletBoundarySatake p = (p : ℂ) := by
  rw [dirichletBoundarySatake, ← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), ofReal_natCast]

/-- For `p ≠ 0`, the boundary local denominator evaluates to `1 - p^(1 - s)`. -/
theorem satakeRankOneLocalDenom_boundary_eq {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    satakeRankOneLocalDenom (dirichletBoundarySatake p) (dirichletBoundarySatake p) p s =
      1 - (p : ℂ) ^ (1 - s) := by
  have hpow : (p : ℂ) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, cpow_add _ _ (Nat.cast_ne_zero.mpr hp), cpow_one]
  rw [satakeRankOneLocalDenom, mul_self_dirichletBoundarySatake, hpow]

/-- **Sharpness Counterexample 2a**: at `α_p = β_p = √p`, the local denominator vanishes at `s = 1`.
-/
theorem satakeRankOneLocalDenom_boundary_at_one_eq_zero {p : ℕ} (hp : p ≠ 0) :
    satakeRankOneLocalDenom (dirichletBoundarySatake p) (dirichletBoundarySatake p) p 1 = 0 := by
  rw [satakeRankOneLocalDenom_boundary_eq hp 1, sub_self, cpow_zero, sub_self]

/-- **Sharpness Counterexample 2b**: for every prime `p ≥ 2`, relaxing `|α_p| < p^(1/2)` to
`α_p = β_p = √p` causes the single local Euler factor `(1 - α_p β_p p^(-s))⁻¹` to acquire a
genuine simple pole of asymptotic order `1` at `s = 1` (with non-zero residue `(log p)⁻¹`). -/
theorem hasRankinPoleOrderAtOne_satakeRankOneLocalEuler_boundary {p : ℕ} (hp : p.Prime) :
    HasRankinPoleOrderAtOne
      (satakeRankOneLocalEuler (dirichletBoundarySatake p) (dirichletBoundarySatake p) p) 1 := by
  rw [hasRankinPoleOrderAtOne_one_iff]
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlog_ne : Complex.log (p : ℂ) ≠ 0 := by
    rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg p), ofReal_ne_zero]
    exact (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)).ne'
  refine ⟨(Complex.log (p : ℂ))⁻¹, inv_ne_zero hlog_ne, ?_⟩
  have hsub : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 1 :=
    (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
  have hdenom : HasDerivAt (fun s : ℂ ↦ 1 - (p : ℂ) ^ ((1 : ℂ) - s))
      (Complex.log (p : ℂ)) 1 := by
    have hd := (hsub.const_cpow (Or.inl hp_c)).const_sub (1 : ℂ)
    simpa only [sub_self, cpow_zero, one_mul, mul_neg, mul_one, neg_neg] using hd
  refine ((hasDerivAt_iff_tendsto_slope.mp hdenom).inv₀ hlog_ne).congr fun s ↦ ?_
  rw [slope_def_field, sub_self, cpow_zero, sub_self, sub_zero, satakeRankOneLocalEuler,
    satakeRankOneLocalDenom_boundary_eq hp.ne_zero s, inv_div, div_eq_mul_inv]

/-- Concrete prime `p = 2` boundary Satake pole witness at `s = 1`. -/
theorem hasRankinPoleOrderAtOne_satakeRankOneLocalEuler_boundary_two :
    HasRankinPoleOrderAtOne
      (satakeRankOneLocalEuler (dirichletBoundarySatake 2) (dirichletBoundarySatake 2) 2) 1 :=
  hasRankinPoleOrderAtOne_satakeRankOneLocalEuler_boundary Nat.prime_two

end SharpnessCounterexamples

end AutomorphicForm
