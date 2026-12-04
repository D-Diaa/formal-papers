/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.ChebyshevFirstShift
public import PaperLib.Algebra.Polynomial.ChebyshevSecondShift
public import PaperLib.Geometry.Complex.Hyperkahler.Topology
public import PaperLib.LinearAlgebra.IntegralLattice.HyperbolicSublattice
public import PaperLib.LinearAlgebra.IntegralLattice.ScaleOneNorm
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyper-Kähler Topological, Characteristic, and Riemann-Roch Invariants

Lattice-theoretic, characteristic-class, and polynomial invariants of compact hyper-Kähler
manifolds:
(1) the Beauville-Fujiki lattice predicate, Fujiki constant uniqueness, and isotropic cup-product
relation;
(2) the Huybrechts-Riemann-Roch polynomial predicate `IsHyperkahlerHRR`, degree, and uniqueness;
(3) Nieper-Wißkirchen characteristic classes, $Q_{RR,X}$ polynomial and involution symmetry,
`IsHyperkahlerCharacteristic`, Verbitsky's `H^4` submodule, and Jiang's $\mathrm{tp}_{2k}$
classes.

## Main declarations
- §1: `integralH2ToRat`, `IsBeauvilleFujikiLattice`, `IsFujikiConstant`, `fujikiConst_unique`,
  `fujiki_cupProd_isotropic`.
- §2: `IsHyperkahlerHRR`, `hrrPoly_natDegree_eq`, `hrrPoly_unique`.
- §3: `nieperWisskirchenQuotient`, `verbitskyH4Submodule`, `toddTotalSum`, `toddEvenOfCh`,
  `toddHalfEvenOfCh`, `qrrEvalOfCh`, `qrrPolyOfCh`, `qrrPolyOfCh_comp_neg_X_sub_four`,
  `IsHyperkahlerCharacteristic`, `jiangTpClass`, `jiangInvariantC`.
-/

public section
noncomputable section

open Module Polynomial TauCeti TensorProduct
open scoped ContDiff DirectSum Manifold TauCeti.ComplexManifold

namespace ComplexManifold

/-! ### 1. Beauville-Fujiki lattice and Fujiki constant -/

section BeauvilleFujiki

/-- Rationalization map $H^2(X; \mathbb{Z}) \to \mathbb{Q} \otimes_{\mathbb{Z}}
H^2(X; \mathbb{Z})$. -/
def integralH2ToRat (X : Type) [TopologicalSpace X] :
    (TopCat.of X).integralCohomology 2 →ₗ[ℤ] ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2 :=
  TensorProduct.mk ℤ ℚ _ 1

/-- Definitional formula for `integralH2ToRat`. -/
theorem integralH2ToRat_def (X : Type) [TopologicalSpace X] :
    integralH2ToRat X = TensorProduct.mk ℤ ℚ _ 1 := (rfl)

/-- Evaluating `integralH2ToRat` on an integral cohomology class gives the pure tensor `1 ⊗ₜ α`. -/
@[simp] theorem integralH2ToRat_apply (X : Type) [TopologicalSpace X]
    (α : (TopCat.of X).integralCohomology 2) : integralH2ToRat X α = 1 ⊗ₜ[ℤ] α := (rfl)

/-- Predicate asserting that an integral lattice `L` in $\mathbb{Q} \otimes_{\mathbb{Z}}
H^2(X; \mathbb{Z})$ is a Beauville-Fujiki lattice of signature $(3, 0, b_2(X) - 3)$ and scale
$1$. -/
@[expose] def IsBeauvilleFujikiLattice (X : Type) [TopologicalSpace X]
    (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)) : Prop :=
  L.carrier = LinearMap.range (integralH2ToRat X) ∧
    Function.Injective (integralH2ToRat X) ∧
    L.scaleIdeal = ⊤ ∧
    L.IsNondegenerate ∧
    L.signature = (3, 0, bettiNumber ℚ X 2 - 3) ∧
    3 ≤ bettiNumber ℚ X 2

/-- Definitional formula for `IsBeauvilleFujikiLattice`. -/
theorem isBeauvilleFujikiLattice_def (X : Type) [TopologicalSpace X]
    (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)) :
    IsBeauvilleFujikiLattice X L =
      (L.carrier = LinearMap.range (integralH2ToRat X) ∧
        Function.Injective (integralH2ToRat X) ∧
        L.scaleIdeal = ⊤ ∧
        L.IsNondegenerate ∧
        L.signature = (3, 0, bettiNumber ℚ X 2 - 3) ∧
        3 ≤ bettiNumber ℚ X 2) := (rfl)

/-- Unfolding characterization of `IsBeauvilleFujikiLattice`. -/
@[simp, grind =] theorem isBeauvilleFujikiLattice_iff {X : Type} [TopologicalSpace X]
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)} :
    IsBeauvilleFujikiLattice X L ↔
      L.carrier = LinearMap.range (integralH2ToRat X) ∧
        Function.Injective (integralH2ToRat X) ∧
        L.scaleIdeal = ⊤ ∧
        L.IsNondegenerate ∧
        L.signature = (3, 0, bettiNumber ℚ X 2 - 3) ∧
        3 ≤ bettiNumber ℚ X 2 := Iff.rfl

/-- Canonical `ℤ`-linear equivalence between $H^2(X; \mathbb{Z})$ and a Beauville-Fujiki
lattice `L`. -/
def IsBeauvilleFujikiLattice.equivIntegralCohomology {X : Type} [TopologicalSpace X]
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) : (TopCat.of X).integralCohomology 2 ≃ₗ[ℤ] L :=
  (LinearEquiv.ofInjective (integralH2ToRat X) hL.2.1).trans
    (LinearEquiv.ofEq _ L.carrier hL.1.symm)

/-- Underlying ambient vector of `hL.equivIntegralCohomology α`. -/
@[simp] theorem IsBeauvilleFujikiLattice.coe_equivIntegralCohomology {X : Type}
    [TopologicalSpace X] {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) (α : (TopCat.of X).integralCohomology 2) :
    ((hL.equivIntegralCohomology α : L) : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) =
      integralH2ToRat X α := (rfl)

/-- Integral pairing via `equivIntegralCohomology` casts to the rational lattice form. -/
theorem IsBeauvilleFujikiLattice.integralForm_equiv {X : Type} [TopologicalSpace X]
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) (α β : (TopCat.of X).integralCohomology 2) :
    (L.integralForm (hL.equivIntegralCohomology α) (hL.equivIntegralCohomology β) : ℚ) =
      L.form (integralH2ToRat X α) (integralH2ToRat X β) := by
  rw [L.integralForm_cast, hL.coe_equivIntegralCohomology, hL.coe_equivIntegralCohomology]

/-- Integral norm via `equivIntegralCohomology` casts to the rational lattice norm. -/
theorem IsBeauvilleFujikiLattice.integralNorm_equiv {X : Type} [TopologicalSpace X]
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) (α : (TopCat.of X).integralCohomology 2) :
    (L.integralNorm (hL.equivIntegralCohomology α) : ℚ) = L.norm (integralH2ToRat X α) := by
  rw [L.integralNorm_cast, hL.coe_equivIntegralCohomology]

/-- A Beauville-Fujiki lattice has an integral $H^2$-class of strictly positive norm. -/
theorem IsBeauvilleFujikiLattice.exists_pos_integralNorm {X : Type} [TopologicalSpace X]
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) :
    ∃ α : (TopCat.of X).integralCohomology 2,
      0 < L.integralNorm (hL.equivIntegralCohomology α) := by
  have hsig : L.sigPos = 3 := by
    have h := congrArg Prod.fst hL.2.2.2.2.1
    simpa [IntegralLattice.signature] using h
  have hnot : ¬ L.IsNegSemidef := by
    rw [L.isNegSemidef_iff_sigPos_eq_zero, hsig]; decide
  rw [L.isNegSemidef_iff] at hnot
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot
  obtain ⟨s, hs0, hs⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
    Submodule.IsFullLattice.span_eq_top v
  let x : L := ⟨s • v, hs⟩
  have hx : 0 < (L.integralNorm x : ℚ) := by
    rw [L.integralNorm_cast, L.norm_apply]
    change 0 < L.form (s • v) (s • v)
    simp only [← Int.cast_smul_eq_zsmul ℚ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hsq : (s : ℚ) ≠ 0 := by exact_mod_cast hs0
    calc 0 < (s : ℚ) ^ 2 * L.form v v := mul_pos (sq_pos_of_ne_zero hsq) hv
      _ = (s : ℚ) * ((s : ℚ) * L.form v v) := by ring
  refine ⟨hL.equivIntegralCohomology.symm x, ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact_mod_cast hx

section FujikiConstant
variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- Predicate asserting that `cX : ℚ` is the Fujiki constant of `(X, L)`: `0 < cX` and
$\int_X \alpha^d = c_X \, q(\alpha)^n$ for every integral $H^2$-class $\alpha$. -/
@[expose] def IsFujikiConstant (hE : 0 < finrank ℂ E)
    (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)) (cX : ℚ) : Prop :=
  0 < cX ∧ ∀ (α : (TopCat.of X).integralCohomology 2) (x : L),
    (x : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) = integralH2ToRat X α →
    (integralH2TopPow E X hE α : ℚ) = cX * (L.integralNorm x : ℚ) ^ (hyperkahlerHalfDim E)

/-- Definitional formula for `IsFujikiConstant`. -/
theorem isFujikiConstant_def (hE : 0 < finrank ℂ E)
    (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)) (cX : ℚ) :
    IsFujikiConstant E X hE L cX =
      (0 < cX ∧ ∀ (α : (TopCat.of X).integralCohomology 2) (x : L),
        (x : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) = integralH2ToRat X α →
        (integralH2TopPow E X hE α : ℚ) =
          cX * (L.integralNorm x : ℚ) ^ (hyperkahlerHalfDim E)) := (rfl)

/-- Unfolding characterization of `IsFujikiConstant`. -/
@[simp, grind =] theorem isFujikiConstant_iff {hE : 0 < finrank ℂ E}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)} {cX : ℚ} :
    IsFujikiConstant E X hE L cX ↔
      0 < cX ∧ ∀ (α : (TopCat.of X).integralCohomology 2) (x : L),
        (x : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) = integralH2ToRat X α →
        (integralH2TopPow E X hE α : ℚ) =
          cX * (L.integralNorm x : ℚ) ^ (hyperkahlerHalfDim E) := Iff.rfl

variable {E X}

/-- Evaluating the Fujiki relation through `equivIntegralCohomology`. -/
theorem IsFujikiConstant.eval_equiv {hE : 0 < finrank ℂ E}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)} {cX : ℚ}
    (hc : IsFujikiConstant E X hE L cX) (hL : IsBeauvilleFujikiLattice X L)
    (α : (TopCat.of X).integralCohomology 2) :
    (integralH2TopPow E X hE α : ℚ) =
      cX * (L.integralNorm (hL.equivIntegralCohomology α) : ℚ) ^ (hyperkahlerHalfDim E) :=
  hc.2 α (hL.equivIntegralCohomology α) (hL.coe_equivIntegralCohomology α)

/-- Uniqueness of the Fujiki constant on a Beauville-Fujiki lattice. -/
theorem fujikiConst_unique {hE : 0 < finrank ℂ E}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)} {c₁ c₂ : ℚ}
    (hL : IsBeauvilleFujikiLattice X L) (hc₁ : IsFujikiConstant E X hE L c₁)
    (hc₂ : IsFujikiConstant E X hE L c₂) : c₁ = c₂ := by
  obtain ⟨α, hα⟩ := hL.exists_pos_integralNorm
  have h1 := hc₁.eval_equiv hL α
  have h2 := hc₂.eval_equiv hL α
  have hpow : ((L.integralNorm (hL.equivIntegralCohomology α) : ℚ) ^ hyperkahlerHalfDim E) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr hα.ne')
  exact mul_right_cancel₀ hpow (h1.symm.trans h2)

end FujikiConstant

/-- Odd double factorial identity $(2n - 1)!! = \frac{(2n)!}{2^n n!}$ for $n \ge 1$. -/
theorem doubleFactorial_two_mul_sub_one_eq (n : ℕ) (hn : 1 ≤ n) :
    ((2 * n - 1).doubleFactorial : ℚ) = ((2 * n).factorial : ℚ) / (2 ^ n * (n.factorial : ℚ)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.doubleFactorial]
  | succ k hk ih =>
    have hk1 : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
    rw [hk1, Nat.doubleFactorial_add_two, show (2 * k - 1 + 2 : ℕ) = 2 * k + 1 by omega]
    have hfac2 : ((2 * (k + 1)).factorial : ℚ) =
        (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * ((2 * k).factorial : ℚ) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac1 : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    push_cast
    rw [ih, hfac2, hfac1, pow_succ]
    have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp

private theorem integralH2CupProd_congr {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [T2Space X] [CompactSpace X] (hE : 0 < finrank ℂ E)
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : a₁ + b₁ = finrank ℂ E) (h₂ : a₂ + b₂ = finrank ℂ E)
    (ℓ m : (TopCat.of X).integralCohomology 2) :
    integralH2CupProd E X hE h₁ ℓ m = integralH2CupProd E X hE h₂ ℓ m := by
  subst ha hb; rfl

/-- Fujiki cup-product relation for an isotropic class $\ell$ ($q(\ell) = 0$):
$c_X \, (\ell, m)^n = \frac{(2n - 1)!!}{n!} \int_X \ell^n \smile m^n$. -/
theorem fujiki_cupProd_isotropic {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [T2Space X] [CompactSpace X] (h : IsCompactHyperkahler E X)
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ}
    (hc : IsFujikiConstant E X h.finrank_pos L cX)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hL.equivIntegralCohomology ℓ) = 0) :
    cX * (L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m) : ℚ) ^
        (hyperkahlerHalfDim E) =
      ((integralH2CupProd E X h.finrank_pos
          (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = finrank ℂ E by
            have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m : ℚ) /
        ((hyperkahlerHalfDim E).factorial : ℚ)) *
          ((2 * hyperkahlerHalfDim E - 1).doubleFactorial : ℚ) := by
  set n := hyperkahlerHalfDim E
  have hn : 0 < n := hyperkahlerHalfDim_pos h
  have h2n : 2 * n = finrank ℂ E := two_mul_hyperkahlerHalfDim_eq_finrank h
  have hnn : n + n = finrank ℂ E := by omega
  let ℓL := hL.equivIntegralCohomology ℓ
  let mL := hL.equivIntegralCohomology m
  let b : ℚ := L.integralForm ℓL mL
  let q₀ : ℚ := L.integralNorm mL
  let PL : ℚ[X] := Polynomial.C cX * (Polynomial.C (2 * b) * Polynomial.X + Polynomial.C q₀) ^ n
  let cupJ : Fin (finrank ℂ E + 1) → ℚ := fun j ↦
    ((finrank ℂ E).choose j : ℚ) *
      (integralH2CupProd E X h.finrank_pos (show (j : ℕ) + (finrank ℂ E - j) = finrank ℂ E by
        have := j.isLt; omega) ℓ m : ℚ)
  let PR : ℚ[X] := ∑ j : Fin (finrank ℂ E + 1), Polynomial.C (cupJ j) * Polynomial.X ^ (j : ℕ)
  have hev : ∀ t : ℤ, PL.eval (t : ℚ) = PR.eval (t : ℚ) := fun t ↦ by
    have hnorm : (L.integralNorm (hL.equivIntegralCohomology (t • ℓ + m)) : ℚ) =
        2 * b * (t : ℚ) + q₀ := by
      have heq : hL.equivIntegralCohomology (t • ℓ + m) = t • ℓL + mL := by simp [ℓL, mL]
      rw [heq, L.integralNorm_add, L.integralNorm_zsmul, hℓ, mul_zero, zero_add]
      simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat]
      simp only [b, q₀]; ring
    have hLHS : PL.eval (t : ℚ) = (integralH2TopPow E X h.finrank_pos (t • ℓ + m) : ℚ) := by
      rw [hc.eval_equiv hL (t • ℓ + m), hnorm]
      simp only [PL, n, eval_mul, eval_C, eval_pow, eval_add, eval_X]
    have hRHS : PR.eval (t : ℚ) = (integralH2TopPow E X h.finrank_pos (t • ℓ + m) : ℚ) := by
      rw [integralH2TopPow_zsmul_add E X h.finrank_pos t ℓ m]
      simp only [PR, cupJ, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast, Int.cast_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hLHS.trans hRHS.symm
  have hinf : ((Int.cast : ℤ → ℚ) '' (Set.univ : Set ℤ)).Infinite :=
    Set.infinite_univ.image Int.cast_injective.injOn
  have hP : PL = PR := Polynomial.eq_of_infinite_eval_eq PL PR
    (hinf.mono fun _ hx ↦ by obtain ⟨t, _, rfl⟩ := hx; exact hev t)
  have hcoeffL : PL.coeff n = cX * (2 * b) ^ n := by
    change (Polynomial.C cX *
        (Polynomial.C (2 * b) * Polynomial.X + Polynomial.C q₀) ^ n).coeff n = _
    rw [coeff_C_mul, add_pow, finsetSum_coeff, Finset.sum_eq_single n]
    · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
        mul_pow, ← C_pow, coeff_C_mul_X_pow]
      simp
    · intro k hk hkn
      rw [Finset.mem_range] at hk
      have hterm : (Polynomial.C (2 * b) * Polynomial.X) ^ k * Polynomial.C q₀ ^ (n - k) *
          ((n.choose k : ℕ) : ℚ[X]) =
          Polynomial.C ((2 * b) ^ k * q₀ ^ (n - k) * (n.choose k : ℚ)) * Polynomial.X ^ k := by
        rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
        simp only [C_mul, C_pow]
        ring
      rw [hterm, coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkn
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem
  have hcoeffR : PR.coeff n = cupJ ⟨n, by omega⟩ := by
    let jn : Fin (finrank ℂ E + 1) := ⟨n, by omega⟩
    change (∑ j : Fin (finrank ℂ E + 1), Polynomial.C (cupJ j) * Polynomial.X ^ (j : ℕ)).coeff n =
      _
    rw [finsetSum_coeff, Finset.sum_eq_single jn]
    · simp [jn]
    · intro j _ hjn
      have hne : (j : ℕ) ≠ n := fun hval ↦ hjn (Fin.ext hval)
      simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ jn) hmem
  have hcoeff := congrArg (·.coeff n) hP
  rw [hcoeffL, hcoeffR] at hcoeff
  dsimp only [cupJ] at hcoeff
  have hcup_id : integralH2CupProd E X h.finrank_pos
      (show (⟨n, by omega⟩ : Fin (finrank ℂ E + 1)).1 +
        (finrank ℂ E - (⟨n, by omega⟩ : Fin (finrank ℂ E + 1)).1) = finrank ℂ E by omega) ℓ m =
      integralH2CupProd E X h.finrank_pos hnn ℓ m :=
    integralH2CupProd_congr h.finrank_pos rfl (by simp; omega) _ _ ℓ m
  rw [hcup_id] at hcoeff
  have hchoose : ((finrank ℂ E).choose n : ℚ) =
      ((2 * n).factorial : ℚ) / ((n.factorial : ℚ) * (n.factorial : ℚ)) := by
    have hm : (finrank ℂ E).choose n * n.factorial * n.factorial = (2 * n).factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at hch
      conv_lhs => rw [h2n.symm]
      exact hch
    have hnat : ((finrank ℂ E).choose n : ℚ) * (n.factorial : ℚ) * (n.factorial : ℚ) =
        ((2 * n).factorial : ℚ) := by exact_mod_cast hm
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp at hnat ⊢; linarith
  rw [hchoose, mul_pow] at hcoeff
  rw [doubleFactorial_two_mul_sub_one_eq n hn]
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2p : (2 : ℚ) ^ n ≠ 0 := by positivity
  calc cX * b ^ n = (cX * (2 ^ n * b ^ n)) / 2 ^ n := by field_simp
    _ = (((2 * n).factorial : ℚ) / ((n.factorial : ℚ) * (n.factorial : ℚ)) *
          (integralH2CupProd E X h.finrank_pos hnn ℓ m : ℚ)) / 2 ^ n := by
        rw [hcoeff]
    _ = ((integralH2CupProd E X h.finrank_pos hnn ℓ m : ℚ) / (n.factorial : ℚ)) *
          (((2 * n).factorial : ℚ) / (2 ^ n * (n.factorial : ℚ))) := by field_simp

end BeauvilleFujiki

/-! ### 2. Huybrechts-Riemann-Roch polynomial predicate -/

section HRRPolynomial

section HRRDef
variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]

/-- Predicate characterizing the Huybrechts-Riemann-Roch polynomial $P_{RR} \in \mathbb{Q}[T]$
of degree $\le n$, leading coefficient $c_X / (2n)!$, constant term $n + 1$, and integer values
on all Beauville-Fujiki norms $q(\alpha)$ of integral classes. -/
@[expose] def IsHyperkahlerHRR (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
    (cX : ℚ) (P : ℚ[X]) : Prop :=
  P.natDegree ≤ hyperkahlerHalfDim E ∧
    P.coeff (hyperkahlerHalfDim E) = cX / ((2 * hyperkahlerHalfDim E).factorial : ℚ) ∧
    P.eval 0 = (hyperkahlerHalfDim E : ℚ) + 1 ∧
    ∀ (α : (TopCat.of X).integralCohomology 2) (x : L),
      (x : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) = integralH2ToRat X α →
      ∃ k : ℤ, P.eval (L.integralNorm x : ℚ) = (k : ℚ)

/-- Definitional formula for `IsHyperkahlerHRR`. -/
theorem isHyperkahlerHRR_def (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
    (cX : ℚ) (P : ℚ[X]) :
    IsHyperkahlerHRR E X L cX P =
      (P.natDegree ≤ hyperkahlerHalfDim E ∧
        P.coeff (hyperkahlerHalfDim E) = cX / ((2 * hyperkahlerHalfDim E).factorial : ℚ) ∧
        P.eval 0 = (hyperkahlerHalfDim E : ℚ) + 1 ∧
        ∀ (α : (TopCat.of X).integralCohomology 2) (x : L),
          (x : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) = integralH2ToRat X α →
          ∃ k : ℤ, P.eval (L.integralNorm x : ℚ) = (k : ℚ)) := (rfl)

/-- Unfolding characterization of `IsHyperkahlerHRR`. -/
@[simp, grind =] theorem isHyperkahlerHRR_iff
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P : ℚ[X]} :
    IsHyperkahlerHRR E X L cX P ↔
      P.natDegree ≤ hyperkahlerHalfDim E ∧
        P.coeff (hyperkahlerHalfDim E) = cX / ((2 * hyperkahlerHalfDim E).factorial : ℚ) ∧
        P.eval 0 = (hyperkahlerHalfDim E : ℚ) + 1 ∧
        ∀ (α : (TopCat.of X).integralCohomology 2) (x : L),
          (x : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) = integralH2ToRat X α →
          ∃ k : ℤ, P.eval (L.integralNorm x : ℚ) = (k : ℚ) := Iff.rfl
end HRRDef

/-- When `0 < cX`, any HRR polynomial has exact degree `hyperkahlerHalfDim E`. -/
theorem hrrPoly_natDegree_eq {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P : ℚ[X]} (hc : 0 < cX) (hP : IsHyperkahlerHRR E X L cX P) :
    P.natDegree = hyperkahlerHalfDim E := by
  refine le_antisymm hP.1 (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [hP.2.1]
  exact div_ne_zero hc.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Two rational polynomials agreeing on all integral norms of a Beauville-Fujiki lattice are
equal. -/
theorem hrrPoly_unique {X : Type} [TopologicalSpace X]
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {P₁ P₂ : ℚ[X]}
    (hagree : ∀ x : L, P₁.eval (L.integralNorm x : ℚ) = P₂.eval (L.integralNorm x : ℚ)) :
    P₁ = P₂ := by
  obtain ⟨α, hα⟩ := hL.exists_pos_integralNorm
  let x₀ := hL.equivIntegralCohomology α
  let f : ℕ → ℚ := fun k ↦ (L.integralNorm ((k : ℤ) • x₀) : ℚ)
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have h1 : (k₁ : ℚ) ^ 2 * (L.integralNorm x₀ : ℚ) = (k₂ : ℚ) ^ 2 * (L.integralNorm x₀ : ℚ) := by
      simpa only [f, L.integralNorm_zsmul, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hk
    have hsq : (k₁ : ℚ) ^ 2 = (k₂ : ℚ) ^ 2 :=
      mul_right_cancel₀ (Int.cast_ne_zero.mpr hα.ne') h1
    have hnat : k₁ ^ 2 = k₂ ^ 2 := by exact_mod_cast hsq
    nlinarith [Nat.zero_le k₁, Nat.zero_le k₂]
  have hset : (f '' Set.univ).Infinite := Set.infinite_univ.image hf_inj.injOn
  refine Polynomial.eq_of_infinite_eval_eq P₁ P₂ (hset.mono fun _ hx ↦ ?_)
  obtain ⟨k, _, rfl⟩ := hx
  exact hagree ((k : ℤ) • x₀)

end HRRPolynomial

/-! ### 3. Nieper-Wißkirchen characteristic classes, Q_RR, and Jiang classes -/

section CharacteristicInvariants

section DeRhamGradedHelpers

private theorem listProd_ofFn_eq_prod {M : Type*} [CommMonoid M] {m : ℕ} (f : Fin m → M) :
    (List.ofFn f).prod = ∏ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private theorem pow_sum_eq_listProd {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ k ∈ s, f k) ^ m = ∑ g : Fin m → s, (List.ofFn fun i ↦ f (g i).1).prod := by
  classical
  induction m with
  | zero =>
    rw [pow_zero]
    symm
    refine Finset.sum_eq_single (Fin.elim0) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro g _ hg
    exfalso; apply hg; ext i; exact i.elim0
  | succ m ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_coe_sort s]
    rw [← Fintype.sum_prod_type']
    let e : s × (Fin m → s) ≃ (Fin (m + 1) → s) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun g ↦ (g 0, Fin.tail g)
        left_inv := fun ⟨x, f⟩ ↦ Prod.ext (by simp) (by simp)
        right_inv := fun g ↦ Fin.cons_self_tail g }
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    change f p.1.1 * (List.ofFn fun i : Fin m ↦ f (p.2 i).1).prod =
      (List.ofFn fun i : Fin (m + 1) ↦ f (e p i).1).prod
    rw [List.ofFn_succ, List.prod_cons]
    simp [e]

private theorem listProd_tmul {A B : Type*} [Semiring A] [Semiring B] [Algebra ℝ A] [Algebra ℝ B]
    (l : List (A × B)) :
    (l.map fun p ↦ p.1 ⊗ₜ[ℝ] p.2).prod =
      (l.map Prod.fst).prod ⊗ₜ[ℝ] (l.map Prod.snd).prod := by
  induction l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons a l ih => simp [ih, Algebra.TensorProduct.tmul_mul_tmul]

private theorem directSum_of_cast {A : ℕ → Type*} [∀ k, AddCommMonoid (A k)]
    {a b : ℕ} (hab : a = b) (x : A a) :
    DirectSum.of A a x = DirectSum.of A b (hab ▸ x) := by
  cases hab; rfl

private theorem pow_directSum_of_eq {A : ℕ → Type*} [∀ k, AddCommMonoid (A k)]
    [DirectSum.GSemiring A] {d : ℕ} (a : A d) (m : ℕ) :
    ∃ y : A (m * d), (DirectSum.of A d a) ^ m = DirectSum.of A (m * d) y := by
  induction m with
  | zero =>
    have h0 : (0 : ℕ) = 0 * d := (zero_mul d).symm
    exact ⟨h0 ▸ GradedMonoid.GOne.one, by rw [pow_zero, ← directSum_of_cast h0]; rfl⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    have hm : m * d + d = (m + 1) * d := by ring
    exact ⟨hm ▸ GradedMonoid.GMul.mul y a, by
      rw [pow_succ, hy, DirectSum.of_mul_of, directSum_of_cast hm]⟩

private theorem listProd_directSum_of_eq {A : ℕ → Type*} [∀ k, AddCommMonoid (A k)]
    [DirectSum.GSemiring A] (l : List (Σ d : ℕ, A d)) :
    ∃ y : A (l.map Sigma.fst).sum,
      (l.map fun p ↦ DirectSum.of A p.1 p.2).prod = DirectSum.of A (l.map Sigma.fst).sum y := by
  induction l with
  | nil => exact ⟨GradedMonoid.GOne.one, rfl⟩
  | cons a l ih =>
    obtain ⟨y, hy⟩ := ih
    simp only [List.map_cons, List.prod_cons, hy, DirectSum.of_mul_of]
    exact ⟨GradedMonoid.GMul.mul a.2 y, rfl⟩

end DeRhamGradedHelpers

section QuotientsAndTodd
section ManifoldGeneral
variable (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Verbitsky's submodule $\mathrm{Sym}^2 H^2(X; \mathbb{R}) \subseteq H^4_{\mathrm{dR}}(X;
\mathbb{R})$ generated by wedge products of degree-$2$ classes. -/
def verbitskyH4Submodule : Submodule ℝ (deRhamCohomology 𝓘(ℝ, E) X 4) :=
  Submodule.span ℝ {η | ∃ α β : deRhamCohomology 𝓘(ℝ, E) X 2,
    η = deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2 α β}

/-- Definitional formula for `verbitskyH4Submodule`. -/
theorem verbitskyH4Submodule_def :
    verbitskyH4Submodule E X = Submodule.span ℝ {η | ∃ α β : deRhamCohomology 𝓘(ℝ, E) X 2,
      η = deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2 α β} := (rfl)

/-- Any wedge product of two degree-$2$ de Rham classes belongs to `verbitskyH4Submodule`. -/
theorem wedge_mem_verbitskyH4Submodule (α β : deRhamCohomology 𝓘(ℝ, E) X 2) :
    deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2 α β ∈ verbitskyH4Submodule E X :=
  Submodule.subset_span ⟨α, β, rfl⟩

/-- Logarithmic Todd generator $\sum_{k=1}^n \frac{-B_{2k}}{2k} \mathrm{ch}_{2k}$ in the graded
de Rham algebra. -/
def toddTotalSum (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    deRhamAlgebra 𝓘(ℝ, E) X :=
  ∑ k ∈ Finset.Icc 1 n, (-(bernoulli (2 * k) : ℝ) / (2 * k : ℝ)) • DirectSum.of _ (4 * k) (chEven k)

/-- Definitional formula for `toddTotalSum`. -/
theorem toddTotalSum_def (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    toddTotalSum E X n chEven = ∑ k ∈ Finset.Icc 1 n,
      (-(bernoulli (2 * k) : ℝ) / (2 * k : ℝ)) • DirectSum.of _ (4 * k) (chEven k) := (rfl)

/-- The degree-$4m$ Todd class $\mathrm{td}_{2m}(X)$ constructed from even Chern character
components. -/
def toddEvenOfCh (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) (m : ℕ) :
    deRhamCohomology 𝓘(ℝ, E) X (4 * m) :=
  DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * m)
    (truncatedExp (2 * n) (toddTotalSum E X n chEven))

/-- Definitional formula for `toddEvenOfCh`. -/
theorem toddEvenOfCh_def (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    (m : ℕ) : toddEvenOfCh E X n chEven m =
      DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * m)
        (truncatedExp (2 * n) (toddTotalSum E X n chEven)) := (rfl)

/-- The degree-$4m$ square-root Todd class $\mathrm{td}_{2m}^{1/2}(X)$ constructed from even
Chern character components. -/
def toddHalfEvenOfCh (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) (m : ℕ) :
    deRhamCohomology 𝓘(ℝ, E) X (4 * m) :=
  DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * m)
    (truncatedExp (2 * n) ((1 / 2 : ℝ) • toddTotalSum E X n chEven))

/-- Definitional formula for `toddHalfEvenOfCh`. -/
theorem toddHalfEvenOfCh_def (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    (m : ℕ) : toddHalfEvenOfCh E X n chEven m =
      DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * m)
        (truncatedExp (2 * n) ((1 / 2 : ℝ) • toddTotalSum E X n chEven)) := (rfl)

private theorem component_toddScaled_pow (n : ℕ)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) (s : ℝ) {d p : ℕ}
    (hd : d < 4 * p) :
    DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) d
      ((s • toddTotalSum E X n chEven) ^ p) = 0 := by
  rw [toddTotalSum_def, Finset.smul_sum, pow_sum_eq_listProd, map_sum]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  let l : List (Σ m : ℕ, deRhamCohomology 𝓘(ℝ, E) X m) :=
    List.ofFn fun i : Fin p ↦
      ⟨4 * (g i).1, (s * (-(bernoulli (2 * (g i).1) : ℝ) / (2 * (g i).1 : ℝ))) • chEven (g i).1⟩
  have hl : (List.ofFn fun i : Fin p ↦ s • ((-(bernoulli (2 * (g i).1) : ℝ) /
      (2 * (g i).1 : ℝ)) • DirectSum.of _ (4 * (g i).1) (chEven (g i).1))).prod =
      (l.map fun q ↦ DirectSum.of _ q.1 q.2).prod := by
    congr 1; simp only [l, List.map_ofFn, Function.comp_def, DirectSum.of_smul, smul_smul]
  rw [hl]
  obtain ⟨y, hy⟩ := listProd_directSum_of_eq l
  rw [hy, ← DirectSum.lof_eq_of ℝ, DirectSum.component.of]
  have hsum : (l.map Sigma.fst).sum = ∑ i : Fin p, 4 * (g i).1 := by
    simp [l, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  have hge : 4 * p ≤ (l.map Sigma.fst).sum := by
    rw [hsum]
    calc 4 * p = ∑ _i : Fin p, 4 := by simp [mul_comm]
      _ ≤ ∑ i : Fin p, 4 * (g i).1 := Finset.sum_le_sum fun i _ ↦ by
        have := (Finset.mem_Icc.mp (g i).2).1; omega
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- The degree-$0$ component of `toddEvenOfCh` is the unit class. -/
@[simp] theorem toddEvenOfCh_zero (n : ℕ)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    toddEvenOfCh E X n chEven 0 = deRhamCohomology.const 𝓘(ℝ, E) X 1 := by
  rw [toddEvenOfCh_def, truncatedExp_def, Finset.sum_range_succ', map_add,
    map_sum, Finset.sum_eq_zero fun p hp ↦ ?_, zero_add]
  · rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]
    change DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * 0)
        (DirectSum.of _ (4 * 0) (deRhamCohomology.const 𝓘(ℝ, E) X 1)) = _
    simp [← DirectSum.lof_eq_of ℝ, DirectSum.component.lof_self]
  · rw [map_smul]
    have h := component_toddScaled_pow E X n chEven 1 (d := 4 * 0) (p := p + 1) (by omega)
    rw [one_smul] at h
    rw [h, smul_zero]

/-- The degree-$0$ component of `toddHalfEvenOfCh` is the unit class. -/
@[simp] theorem toddHalfEvenOfCh_zero (n : ℕ)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    toddHalfEvenOfCh E X n chEven 0 = deRhamCohomology.const 𝓘(ℝ, E) X 1 := by
  rw [toddHalfEvenOfCh_def, truncatedExp_def, Finset.sum_range_succ', map_add,
    map_sum, Finset.sum_eq_zero fun p hp ↦ ?_, zero_add]
  · rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]
    change DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * 0)
        (DirectSum.of _ (4 * 0) (deRhamCohomology.const 𝓘(ℝ, E) X 1)) = _
    simp [← DirectSum.lof_eq_of ℝ, DirectSum.component.lof_self]
  · rw [map_smul, component_toddScaled_pow E X n chEven (1 / 2) (by omega), smul_zero]

/-- For $n \ge 1$ and $\mathrm{ch}_2 = -c_2$, the degree-$4$ square-root Todd class is
$\frac{1}{24} c_2$. -/
theorem toddHalfEvenOfCh_one {n : ℕ} (hn : 1 ≤ n)
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)}
    {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4} (hc₂ : chEven 1 = -c₂) :
    toddHalfEvenOfCh E X n chEven 1 = (1 / 24 : ℝ) • c₂ := by
  rw [toddHalfEvenOfCh_def, truncatedExp_def, map_sum]
  have h2n : 2 ≤ 2 * n + 1 := by omega
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, map_smul,
      toddTotalSum_def, map_sum]
    rw [Finset.sum_eq_single 1]
    · simp only [Nat.mul_one, Nat.cast_one, hc₂, ← DirectSum.lof_eq_of ℝ,
        DirectSum.component.lof_self, smul_neg, bernoulli_two]
      norm_num [smul_smul, smul_neg]
    · intro k hk hk1
      rw [Finset.mem_Icc] at hk
      rw [← DirectSum.lof_eq_of ℝ, DirectSum.component.of,
        dite_eq_right_iff.mpr (fun h ↦ absurd (by omega : k = 1) hk1), smul_zero]
    · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) hmem
  · intro p hp hp1
    rw [Finset.mem_range] at hp
    rcases p with _ | _ | p
    · rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]
      change DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * 1)
        (DirectSum.of _ 0 (deRhamCohomology.const 𝓘(ℝ, E) X 1)) = 0
      rw [← DirectSum.lof_eq_of ℝ, DirectSum.component.of]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    · exact absurd rfl hp1
    · rw [map_smul, component_toddScaled_pow E X n chEven (1 / 2) (by omega), smul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr h2n) hmem

end ManifoldGeneral

variable (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- The Nieper-Wißkirchen quadratic quotient $\lambda(\alpha)$ relative to a degree-$4$ class
`c₂`. -/
def nieperWisskirchenQuotient (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
    (α : deRhamCohomology 𝓘(ℝ, E) X 2) : ℝ :=
  let num := 24 * (hyperkahlerHalfDim E : ℝ) *
    deRhamAlgebraTopIntegral E X (truncatedExp (2 * finrank ℂ E) (DirectSum.of _ 2 α))
  let den := deRhamAlgebraTopIntegral E X
    (DirectSum.of _ 4 c₂ * truncatedExp (2 * finrank ℂ E) (DirectSum.of _ 2 α))
  if den ≠ 0 then num / den else 0

/-- Definitional formula for `nieperWisskirchenQuotient`. -/
theorem nieperWisskirchenQuotient_def (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
    (α : deRhamCohomology 𝓘(ℝ, E) X 2) :
    nieperWisskirchenQuotient E X c₂ α =
      let num := 24 * (hyperkahlerHalfDim E : ℝ) *
        deRhamAlgebraTopIntegral E X (truncatedExp (2 * finrank ℂ E) (DirectSum.of _ 2 α))
      let den := deRhamAlgebraTopIntegral E X
        (DirectSum.of _ 4 c₂ * truncatedExp (2 * finrank ℂ E) (DirectSum.of _ 2 α))
      if den ≠ 0 then num / den else 0 := (rfl)

/-- Pointwise evaluation of the Nieper-Wißkirchen polynomial $Q_{RR}$ at `r : ℝ`. -/
def qrrEvalOfCh (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) (r : ℝ) : ℝ :=
  deRhamAlgebraTopIntegral E X
    (truncatedExp (2 * n)
      (∑ k ∈ Finset.Icc 1 n,
        ((-(bernoulli (2 * k) : ℝ) / (2 * k : ℝ)) * (chebyshevFirstShift ℝ k).eval r) •
          DirectSum.of _ (4 * k) (chEven k)))

/-- Definitional formula for `qrrEvalOfCh`. -/
theorem qrrEvalOfCh_def (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    (r : ℝ) : qrrEvalOfCh E X n chEven r = deRhamAlgebraTopIntegral E X (truncatedExp (2 * n)
      (∑ k ∈ Finset.Icc 1 n,
        ((-(bernoulli (2 * k) : ℝ) / (2 * k : ℝ)) * (chebyshevFirstShift ℝ k).eval r) •
          DirectSum.of _ (4 * k) (chEven k))) := (rfl)

private def qrrSumTensor (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    ℝ[X] ⊗[ℝ] deRhamAlgebra 𝓘(ℝ, E) X :=
  ∑ k ∈ Finset.Icc 1 n,
    (chebyshevFirstShift ℝ k) ⊗ₜ[ℝ]
      ((-(bernoulli (2 * k) : ℝ) / (2 * k : ℝ)) • DirectSum.of _ (4 * k) (chEven k))

private def qrrProj : (ℝ[X] ⊗[ℝ] deRhamAlgebra 𝓘(ℝ, E) X) →ₗ[ℝ] ℝ[X] :=
  TensorProduct.lift
    { toFun := fun P ↦ (deRhamAlgebraTopIntegral E X).smulRight P
      map_add' := fun P Q ↦ LinearMap.ext fun _ ↦ smul_add _ P Q
      map_smul' := fun r P ↦ LinearMap.ext fun _ ↦ smul_comm _ r P }

@[simp] private theorem qrrProj_tmul (P : ℝ[X]) (a : deRhamAlgebra 𝓘(ℝ, E) X) :
    qrrProj E X (P ⊗ₜ[ℝ] a) = (deRhamAlgebraTopIntegral E X a) • P := by
  rw [qrrProj, TensorProduct.lift.tmul]; rfl

/-- The real Nieper-Wißkirchen polynomial $Q_{RR, X}(T) \in \mathbb{R}[T]$ constructed from
even Chern character components and shifted Chebyshev polynomials. -/
def qrrPolyOfCh (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) : ℝ[X] :=
  qrrProj E X (truncatedExp (2 * n) (qrrSumTensor E X n chEven))

private theorem qrrPolyOfCh_eq_proj (n : ℕ)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    qrrPolyOfCh E X n chEven =
      qrrProj E X (truncatedExp (2 * n) (qrrSumTensor E X n chEven)) := (rfl)

/-- Definitional formula for `qrrPolyOfCh`. -/
theorem qrrPolyOfCh_def (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    qrrPolyOfCh E X n chEven =
      TensorProduct.lift
        { toFun := fun P ↦ (deRhamAlgebraTopIntegral E X).smulRight P
          map_add' := fun P Q ↦ LinearMap.ext fun _ ↦ smul_add _ P Q
          map_smul' := fun r P ↦ LinearMap.ext fun _ ↦ smul_comm _ r P }
        (truncatedExp (2 * n) (∑ k ∈ Finset.Icc 1 n, (chebyshevFirstShift ℝ k) ⊗ₜ[ℝ]
          ((-(bernoulli (2 * k) : ℝ) / (2 * k : ℝ)) •
            DirectSum.of _ (4 * k) (chEven k)))) := (rfl)

/-- Evaluating `qrrPolyOfCh` at `r : ℝ` recovers `qrrEvalOfCh`. -/
theorem qrrPolyOfCh_eval (n : ℕ) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    (r : ℝ) : (qrrPolyOfCh E X n chEven).eval r = qrrEvalOfCh E X n chEven r := by
  let evAlg : (ℝ[X] ⊗[ℝ] deRhamAlgebra 𝓘(ℝ, E) X) →ₐ[ℝ] deRhamAlgebra 𝓘(ℝ, E) X :=
    Algebra.TensorProduct.lift
      ((Algebra.ofId ℝ (deRhamAlgebra 𝓘(ℝ, E) X)).comp (Polynomial.aeval r))
      (AlgHom.id ℝ (deRhamAlgebra 𝓘(ℝ, E) X))
      (fun P a ↦ by simpa [Commute, SemiconjBy, AlgHom.coe_comp, Function.comp_apply,
        Polynomial.coe_aeval_eq_eval, AlgHom.id_apply] using Algebra.commutes (P.eval r) a)
  have hev_tmul : ∀ (P : ℝ[X]) (a : deRhamAlgebra 𝓘(ℝ, E) X),
      evAlg (P ⊗ₜ[ℝ] a) = (P.eval r) • a := fun P a ↦ by
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp, Function.comp_apply,
      Polynomial.coe_aeval_eq_eval, AlgHom.id_apply]
    change algebraMap ℝ (deRhamAlgebra 𝓘(ℝ, E) X) (P.eval r) * a = P.eval r • a
    rw [← Algebra.smul_def]
  have hevProj : ∀ t : ℝ[X] ⊗[ℝ] deRhamAlgebra 𝓘(ℝ, E) X,
      (qrrProj E X t).eval r = deRhamAlgebraTopIntegral E X (evAlg t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul P a => rw [qrrProj_tmul, eval_smul, smul_eq_mul, hev_tmul, map_smul, smul_eq_mul,
        mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [qrrPolyOfCh_eq_proj, hevProj, qrrEvalOfCh_def]
  congr 1
  simp only [truncatedExp_def, map_sum, map_smul, map_pow]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg ((m.factorial : ℝ)⁻¹ • · ^ m) ?_
  simp only [qrrSumTensor, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hev_tmul, smul_smul, mul_comm]

/-- Involution symmetry $Q_{RR}(-T - 4) = (-1)^n Q_{RR}(T)$ when $\dim_{\mathbb{C}} X = 2n$. -/
theorem qrrPolyOfCh_comp_neg_X_sub_four {n : ℕ} (hn : finrank ℂ E = 2 * n)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    (qrrPolyOfCh E X n chEven).comp (-Polynomial.X - 4) =
      (-1 : ℝ) ^ n • qrrPolyOfCh E X n chEven := by
  let compLin : ℝ[X] →ₗ[ℝ] ℝ[X] :=
    (Polynomial.aeval (-Polynomial.X - 4 : ℝ[X]) : ℝ[X] →ₐ[ℝ] ℝ[X]).toLinearMap
  have hcomp_eq : ∀ P : ℝ[X], P.comp (-Polynomial.X - 4) = compLin P := fun P ↦ by
    change P.comp (-Polynomial.X - 4) = Polynomial.aeval (-Polynomial.X - 4) P
    rw [Polynomial.aeval_def, Polynomial.algebraMap_eq, Polynomial.comp]
  rw [hcomp_eq, qrrPolyOfCh_eq_proj, truncatedExp_def, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_smul, smul_comm]
  congr 1
  rw [qrrSumTensor, pow_sum_eq_listProd, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  let pairs : List (ℝ[X] × deRhamAlgebra 𝓘(ℝ, E) X) :=
    List.ofFn fun i : Fin m ↦ (chebyshevFirstShift ℝ (g i).1,
      (-(bernoulli (2 * (g i).1) : ℝ) / (2 * (g i).1 : ℝ)) •
        DirectSum.of _ (4 * (g i).1) (chEven (g i).1))
  have hprod : (List.ofFn fun i : Fin m ↦ (chebyshevFirstShift ℝ (g i).1) ⊗ₜ[ℝ]
      ((-(bernoulli (2 * (g i).1) : ℝ) / (2 * (g i).1 : ℝ)) •
        DirectSum.of _ (4 * (g i).1) (chEven (g i).1))).prod =
      (∏ i : Fin m, chebyshevFirstShift ℝ (g i).1) ⊗ₜ[ℝ]
        (List.ofFn fun i : Fin m ↦ (-(bernoulli (2 * (g i).1) : ℝ) / (2 * (g i).1 : ℝ)) •
          DirectSum.of _ (4 * (g i).1) (chEven (g i).1)).prod := by
    have hp := listProd_tmul pairs
    simp only [pairs, List.map_ofFn, Function.comp_def] at hp
    rw [hp, listProd_ofFn_eq_prod]
  rw [hprod, qrrProj_tmul]
  let l : List (Σ d : ℕ, deRhamCohomology 𝓘(ℝ, E) X d) :=
    List.ofFn fun i : Fin m ↦
      ⟨4 * (g i).1, (-(bernoulli (2 * (g i).1) : ℝ) / (2 * (g i).1 : ℝ)) • chEven (g i).1⟩
  have hl : (List.ofFn fun i : Fin m ↦ (-(bernoulli (2 * (g i).1) : ℝ) / (2 * (g i).1 : ℝ)) •
      DirectSum.of _ (4 * (g i).1) (chEven (g i).1)).prod =
      (l.map fun q ↦ DirectSum.of _ q.1 q.2).prod := by
    congr 1; simp only [l, List.map_ofFn, Function.comp_def, DirectSum.of_smul]
  rw [hl]
  obtain ⟨y, hy⟩ := listProd_directSum_of_eq l
  rw [hy]
  have hdeg : (l.map Sigma.fst).sum = ∑ i : Fin m, 4 * (g i).1 := by
    simp [l, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  by_cases hsum : (∑ i : Fin m, (g i).1) = n
  · have hsum4 : (l.map Sigma.fst).sum = 2 * finrank ℂ E := by
      rw [hdeg, ← Finset.mul_sum, hsum, hn]; ring
    rw [deRhamAlgebraTopIntegral_of_top E X hsum4, map_smul, smul_comm]
    congr 1
    rw [← hcomp_eq, chebyshevFirstShift_prod_comp_neg_X_sub_four, hsum]
  · have hne : (l.map Sigma.fst).sum ≠ 2 * finrank ℂ E := by
      rw [hdeg, ← Finset.mul_sum, hn]; omega
    rw [deRhamAlgebraTopIntegral_of_ne E X hne, zero_smul, map_zero, smul_zero]

end QuotientsAndTodd

section CharacteristicBundle

/-- Complete characteristic-class compatibility package for a compact hyper-Kähler manifold
`(X, L, cX, P_RR, c₂, chEven, mX, A_X, Q_RR)`, bundling the Beauville-Fujiki lattice, Fujiki
constant, HRR polynomial, Nieper-Wißkirchen characteristic classes, `Q_RR = P_RR(m_X T)`,
quadratic form laws on `nieperWisskirchenQuotient`, and HRR integral relations. -/
structure IsHyperkahlerCharacteristic (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [T2Space X] [CompactSpace X] (h : IsCompactHyperkahler E X)
    (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
    (cX : ℚ) (P_RR : ℚ[X])
    (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    (mX A_X : ℚ) (Q_RR : ℚ[X]) : Prop where
  /-- Beauville-Fujiki lattice compatibility on $H^2(X; \mathbb{Z})$. -/
  isBeauvilleFujikiLattice : IsBeauvilleFujikiLattice X L
  /-- Fujiki constant relation $\int_X \alpha^{2n} = c_X \, q(\alpha)^n$ for `cX`. -/
  isFujikiConstant : IsFujikiConstant E X h.finrank_pos L cX
  /-- Huybrechts-Riemann-Roch polynomial property for `P_RR`. -/
  isHyperkahlerHRR : IsHyperkahlerHRR E X L cX P_RR
  /-- Degree-$0$ normalization $\mathrm{ch}_0 = 2n$. -/
  chEven_zero : chEven 0 = deRhamCohomology.const 𝓘(ℝ, E) X (2 * hyperkahlerHalfDim E : ℝ)
  /-- Degree-$4$ Chern character relation $\mathrm{ch}_2 = -c_2$. -/
  chEven_one : chEven 1 = -c₂
  /-- Pure $(2k, 2k)$ Hodge type of $\mathrm{ch}_{2k}$ for $k \ge 1$. -/
  chEven_hodgeType :
    ∀ k : ℕ, 1 ≤ k → IsRealDeRhamHodgeType E X (2 * k) (2 * k)
      ((show 4 * k = 2 * k + 2 * k by omega) ▸ chEven k)
  /-- Rationality of top-degree products of $\mathrm{ch}_{2k}$ classes. -/
  chEven_integral_topProd :
    ∀ (r : ℕ) (f : Fin r → ℕ), (∑ i, f i = hyperkahlerHalfDim E) →
      ∃ q : ℚ, deRhamAlgebraTopIntegral E X
        (List.ofFn fun i : Fin r ↦ DirectSum.of _ (4 * f i) (chEven (f i))).prod = (q : ℝ)
  /-- Positivity $0 < m_X$ of the Nieper-Wißkirchen rescaling constant. -/
  mX_pos : 0 < mX
  /-- Positivity $0 < A_X$ of the leading Nieper-Wißkirchen coefficient. -/
  aX_pos : 0 < A_X
  /-- Square-root Todd normalization $A_X = \int_X \mathrm{td}_{2n}^{1/2}$. -/
  aX_eq_integral_toddHalf :
    (A_X : ℝ) = deRhamAlgebraTopIntegral E X (DirectSum.of _ (4 * hyperkahlerHalfDim E)
      (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven (hyperkahlerHalfDim E)))
  /-- Fujiki-Nieper-Wißkirchen relation $c_X = (2n)! A_X / m_X^n$. -/
  cX_eq :
    cX = ((2 * hyperkahlerHalfDim E).factorial : ℚ) * A_X / mX ^ (hyperkahlerHalfDim E)
  /-- Polynomial rescaling identity $Q_{RR}(T) = P_{RR}(m_X T)$. -/
  qRR_eq_comp : Q_RR = P_RR.comp (Polynomial.C mX * Polynomial.X)
  /-- Identification of $Q_{RR}$ over $\mathbb{R}$ with `qrrPolyOfCh`. -/
  qRR_map_real_eq : Q_RR.map (algebraMap ℚ ℝ) = qrrPolyOfCh E X (hyperkahlerHalfDim E) chEven
  /-- Quadratic scaling $\lambda(r \alpha) = r^2 \lambda(\alpha)$. -/
  lam_smul :
    ∀ (r : ℝ) (α : deRhamCohomology 𝓘(ℝ, E) X 2),
      nieperWisskirchenQuotient E X c₂ (r • α) = r ^ 2 * nieperWisskirchenQuotient E X c₂ α
  /-- Parallelogram identity for `nieperWisskirchenQuotient`. -/
  lam_parallelogram :
    ∀ u v : deRhamCohomology 𝓘(ℝ, E) X 2,
      nieperWisskirchenQuotient E X c₂ (u + v) + nieperWisskirchenQuotient E X c₂ (u - v) =
        2 * (nieperWisskirchenQuotient E X c₂ u + nieperWisskirchenQuotient E X c₂ v)
  /-- Polarized scalar-homogeneity law for `nieperWisskirchenQuotient`. -/
  lam_polarized_smul_add :
    ∀ (a : ℝ) (u v : deRhamCohomology 𝓘(ℝ, E) X 2),
      nieperWisskirchenQuotient E X c₂ (a • u + v) -
        nieperWisskirchenQuotient E X c₂ (a • u) - nieperWisskirchenQuotient E X c₂ v =
        a * (nieperWisskirchenQuotient E X c₂ (u + v) -
          nieperWisskirchenQuotient E X c₂ u - nieperWisskirchenQuotient E X c₂ v)
  /-- Vanishing of the trilinear defect of `nieperWisskirchenQuotient`. -/
  lam_trilinear_zero :
    ∀ u v w : deRhamCohomology 𝓘(ℝ, E) X 2,
      nieperWisskirchenQuotient E X c₂ (u + v + w) - nieperWisskirchenQuotient E X c₂ (u + v) -
        nieperWisskirchenQuotient E X c₂ (u + w) - nieperWisskirchenQuotient E X c₂ (v + w) +
        nieperWisskirchenQuotient E X c₂ u + nieperWisskirchenQuotient E X c₂ v +
        nieperWisskirchenQuotient E X c₂ w = 0
  /-- Nieper-Wißkirchen power identity
  $\frac{1}{(2n)!} \int_X \alpha^{2n} = A_X \lambda(\alpha)^n$. -/
  topPow_eq_aX_mul_lam_pow :
    ∀ α : deRhamCohomology 𝓘(ℝ, E) X 2,
      ((2 * hyperkahlerHalfDim E).factorial : ℝ)⁻¹ *
        deRhamAlgebraTopIntegral E X ((DirectSum.of _ 2 α) ^ (2 * hyperkahlerHalfDim E)) =
        (A_X : ℝ) * (nieperWisskirchenQuotient E X c₂ α) ^ (hyperkahlerHalfDim E)
  /-- Hirzebruch-Riemann-Roch relation
  $Q_{RR}(\lambda(\alpha)) = \int_X \mathrm{td}(X) \exp(\alpha)$. -/
  qRR_eval_lam :
    ∀ α : deRhamCohomology 𝓘(ℝ, E) X 2,
      (Q_RR.map (algebraMap ℚ ℝ)).eval (nieperWisskirchenQuotient E X c₂ α) =
        deRhamAlgebraTopIntegral E X
          ((∑ m ∈ Finset.range (hyperkahlerHalfDim E + 1),
            DirectSum.of _ (4 * m) (toddEvenOfCh E X (hyperkahlerHalfDim E) chEven m)) *
            truncatedExp (2 * finrank ℂ E) (DirectSum.of _ 2 α))

/-- Definitional formula for `IsHyperkahlerCharacteristic`. -/
theorem isHyperkahlerCharacteristic_def {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [T2Space X] [CompactSpace X] (h : IsCompactHyperkahler E X)
    (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
    (cX : ℚ) (P_RR : ℚ[X]) (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) (mX A_X : ℚ) (Q_RR : ℚ[X]) :
    IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR =
      (IsBeauvilleFujikiLattice X L ∧ IsFujikiConstant E X h.finrank_pos L cX ∧
      IsHyperkahlerHRR E X L cX P_RR ∧
      chEven 0 = deRhamCohomology.const 𝓘(ℝ, E) X (2 * hyperkahlerHalfDim E : ℝ) ∧
      chEven 1 = -c₂ ∧
      (∀ k : ℕ, 1 ≤ k → IsRealDeRhamHodgeType E X (2 * k) (2 * k)
        ((show 4 * k = 2 * k + 2 * k by omega) ▸ chEven k)) ∧
      (∀ (r : ℕ) (f : Fin r → ℕ), (∑ i, f i = hyperkahlerHalfDim E) →
        ∃ q : ℚ, deRhamAlgebraTopIntegral E X
          (List.ofFn fun i : Fin r ↦ DirectSum.of _ (4 * f i) (chEven (f i))).prod = (q : ℝ)) ∧
      0 < mX ∧ 0 < A_X ∧
      (A_X : ℝ) = deRhamAlgebraTopIntegral E X (DirectSum.of _ (4 * hyperkahlerHalfDim E)
        (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven (hyperkahlerHalfDim E))) ∧
      cX = ((2 * hyperkahlerHalfDim E).factorial : ℚ) * A_X / mX ^ (hyperkahlerHalfDim E) ∧
      Q_RR = P_RR.comp (Polynomial.C mX * Polynomial.X) ∧
      Q_RR.map (algebraMap ℚ ℝ) = qrrPolyOfCh E X (hyperkahlerHalfDim E) chEven ∧
      (∀ (r : ℝ) (α : deRhamCohomology 𝓘(ℝ, E) X 2),
        nieperWisskirchenQuotient E X c₂ (r • α) = r ^ 2 * nieperWisskirchenQuotient E X c₂ α) ∧
      (∀ u v : deRhamCohomology 𝓘(ℝ, E) X 2,
        nieperWisskirchenQuotient E X c₂ (u + v) + nieperWisskirchenQuotient E X c₂ (u - v) =
          2 * (nieperWisskirchenQuotient E X c₂ u + nieperWisskirchenQuotient E X c₂ v)) ∧
      (∀ (a : ℝ) (u v : deRhamCohomology 𝓘(ℝ, E) X 2),
        nieperWisskirchenQuotient E X c₂ (a • u + v) -
          nieperWisskirchenQuotient E X c₂ (a • u) - nieperWisskirchenQuotient E X c₂ v =
          a * (nieperWisskirchenQuotient E X c₂ (u + v) -
            nieperWisskirchenQuotient E X c₂ u - nieperWisskirchenQuotient E X c₂ v)) ∧
      (∀ u v w : deRhamCohomology 𝓘(ℝ, E) X 2,
        nieperWisskirchenQuotient E X c₂ (u + v + w) - nieperWisskirchenQuotient E X c₂ (u + v) -
          nieperWisskirchenQuotient E X c₂ (u + w) - nieperWisskirchenQuotient E X c₂ (v + w) +
          nieperWisskirchenQuotient E X c₂ u + nieperWisskirchenQuotient E X c₂ v +
          nieperWisskirchenQuotient E X c₂ w = 0) ∧
      (∀ α : deRhamCohomology 𝓘(ℝ, E) X 2,
        (((2 * hyperkahlerHalfDim E).factorial : ℝ)⁻¹ *
          deRhamAlgebraTopIntegral E X ((DirectSum.of _ 2 α) ^ (2 * hyperkahlerHalfDim E)) =
            (A_X : ℝ) * (nieperWisskirchenQuotient E X c₂ α) ^ (hyperkahlerHalfDim E)) ∧
        (Q_RR.map (algebraMap ℚ ℝ)).eval (nieperWisskirchenQuotient E X c₂ α) =
          deRhamAlgebraTopIntegral E X
            ((∑ m ∈ Finset.range (hyperkahlerHalfDim E + 1),
              DirectSum.of _ (4 * m) (toddEvenOfCh E X (hyperkahlerHalfDim E) chEven m)) *
              truncatedExp (2 * finrank ℂ E) (DirectSum.of _ 2 α)))) :=
  propext
    ⟨fun hc ↦ ⟨hc.isBeauvilleFujikiLattice, hc.isFujikiConstant, hc.isHyperkahlerHRR,
      hc.chEven_zero, hc.chEven_one, hc.chEven_hodgeType, hc.chEven_integral_topProd,
      hc.mX_pos, hc.aX_pos, hc.aX_eq_integral_toddHalf, hc.cX_eq, hc.qRR_eq_comp,
      hc.qRR_map_real_eq, hc.lam_smul, hc.lam_parallelogram, hc.lam_polarized_smul_add,
      hc.lam_trilinear_zero, fun α ↦ ⟨hc.topPow_eq_aX_mul_lam_pow α, hc.qRR_eval_lam α⟩⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        fun α ↦ (h18 α).1, fun α ↦ (h18 α).2⟩⟩

section QRRPolyProperties
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
  {h : IsCompactHyperkahler E X}
  {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
  {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
  {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}

/-- Constant term $Q_{RR}(0) = n + 1$. -/
theorem qrrPoly_eval_zero (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR) :
    Q_RR.eval 0 = (hyperkahlerHalfDim E : ℚ) + 1 := by
  rw [hc.qRR_eq_comp, eval_comp, eval_mul, eval_C, eval_X, mul_zero]
  exact hc.isHyperkahlerHRR.2.2.1

/-- Leading coefficient of $Q_{RR}$ in degree $n$ equals $A_X$. -/
theorem qrrPoly_leadingCoeff
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR) :
    Q_RR.coeff (hyperkahlerHalfDim E) = A_X := by
  set n := hyperkahlerHalfDim E
  have hmX : mX ≠ 0 := hc.mX_pos.ne'
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcX_eq := hc.cX_eq
  have hQ_eq := hc.qRR_eq_comp
  have hP_deg : P_RR.natDegree ≤ n := hc.isHyperkahlerHRR.1
  have hP_coeff : P_RR.coeff n = cX / ((2 * n).factorial : ℚ) := hc.isHyperkahlerHRR.2.1
  rw [hQ_eq]
  conv_lhs =>
    rw [as_sum_range_C_mul_X_pow' P_RR (lt_of_le_of_lt hP_deg (Nat.lt_succ_self n)), sum_comp]
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · have hterm : ((Polynomial.C (P_RR.coeff n) * Polynomial.X ^ n).comp
        (Polynomial.C mX * Polynomial.X)).coeff n = P_RR.coeff n * mX ^ n := by
      simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow]
      simp
    rw [hterm, hP_coeff, hcX_eq]
    change ((((2 * n).factorial : ℚ) * A_X / mX ^ n) / ((2 * n).factorial : ℚ)) * mX ^ n = A_X
    field_simp
  · intro i hi hni
    rw [Finset.mem_range] at hi
    simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hni
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem

/-- Exact `natDegree` of $Q_{RR}$ equals `hyperkahlerHalfDim E`. -/
theorem qrrPoly_natDegree_eq
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR) :
    Q_RR.natDegree = hyperkahlerHalfDim E := by
  set n := hyperkahlerHalfDim E
  have hQ_le : Q_RR.natDegree ≤ n := by
    rw [hc.qRR_eq_comp]
    refine natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C mX * Polynomial.X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hc.isHyperkahlerHRR.1)
  refine le_antisymm hQ_le (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [qrrPoly_leadingCoeff hc]
  exact hc.aX_pos.ne'

end QRRPolyProperties
end CharacteristicBundle

section JiangClasses
section JiangClassDefs
variable (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Jiang's degree-$4k$ characteristic class $\mathrm{tp}_{2k}(X, \sigma)$ in
$H^{4k}_{\mathrm{dR}}(X; \mathbb{R})$. -/
def jiangTpClass (n : ℕ) (tdHalfEven : (m : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * m))
    (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) (lamSigma : ℝ) (k : ℕ) :
    deRhamCohomology 𝓘(ℝ, E) X (4 * k) :=
  DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * k)
    (∑ i ∈ Finset.range (k + 1),
      (((n - 2 * k + 1).factorial : ℝ) /
        ((-lamSigma) ^ (k - i) * ((k - i).factorial : ℝ) *
          ((n - k - i + 1).factorial : ℝ))) •
        (DirectSum.of _ (4 * i) (tdHalfEven i) *
          (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ)) ^ (k - i)))

/-- Definitional formula for `jiangTpClass`. -/
theorem jiangTpClass_def (n : ℕ) (tdHalfEven : (m : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * m))
    (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) (lamSigma : ℝ) (k : ℕ) :
    jiangTpClass E X n tdHalfEven σ hσ lamSigma k =
      DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * k)
        (∑ i ∈ Finset.range (k + 1),
          (((n - 2 * k + 1).factorial : ℝ) /
            ((-lamSigma) ^ (k - i) * ((k - i).factorial : ℝ) *
              ((n - k - i + 1).factorial : ℝ))) •
            (DirectSum.of _ (4 * i) (tdHalfEven i) *
              (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ)) ^ (k - i))) := (rfl)

/-- Lifting `jiangTpClass` back into the graded de Rham algebra equals its defining sum. -/
theorem of_jiangTpClass (n : ℕ) (tdHalfEven : (m : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * m))
    (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) (lamSigma : ℝ) (k : ℕ) :
    DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) (4 * k)
        (jiangTpClass E X n tdHalfEven σ hσ lamSigma k) =
      ∑ i ∈ Finset.range (k + 1),
        (((n - 2 * k + 1).factorial : ℝ) /
          ((-lamSigma) ^ (k - i) * ((k - i).factorial : ℝ) *
            ((n - k - i + 1).factorial : ℝ))) •
          (DirectSum.of _ (4 * i) (tdHalfEven i) *
            (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ)) ^ (k - i)) := by
  rw [jiangTpClass_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  obtain ⟨y, hy⟩ := pow_directSum_of_eq (symplecticWedgeConjClass σ hσ) (k - i)
  have hdeg : 4 * i + (k - i) * 4 = 4 * k := by omega
  rw [hy, DirectSum.of_mul_of, directSum_of_cast hdeg, map_smul, DirectSum.of_smul]
  simp_rw [← DirectSum.lof_eq_of ℝ]
  rw [DirectSum.component.lof_self]

end JiangClassDefs

variable (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- Jiang's nonnegative topological invariant
$C_k(X) = \lambda(\sigma)^{-(n - 2k)} \int_X \mathrm{tp}_{2k}(X, \sigma)^2 (\sigma \wedge
\bar{\sigma})^{n - 2k}$. -/
def jiangInvariantC (n : ℕ) (tdHalfEven : (m : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * m))
    (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) (lamSigma : ℝ) (k : ℕ) : ℝ :=
  deRhamAlgebraTopIntegral E X
    ((DirectSum.of _ (4 * k) (jiangTpClass E X n tdHalfEven σ hσ lamSigma k)) ^ 2 *
      (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ)) ^ (n - 2 * k)) /
    lamSigma ^ (n - 2 * k)

/-- Definitional formula for `jiangInvariantC`. -/
theorem jiangInvariantC_def (n : ℕ) (tdHalfEven : (m : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * m))
    (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) (lamSigma : ℝ) (k : ℕ) :
    jiangInvariantC E X n tdHalfEven σ hσ lamSigma k =
      deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ (4 * k) (jiangTpClass E X n tdHalfEven σ hσ lamSigma k)) ^ 2 *
          (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ)) ^ (n - 2 * k)) /
        lamSigma ^ (n - 2 * k) := (rfl)

end JiangClasses

end CharacteristicInvariants

end ComplexManifold
