module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Order

import Mathlib.Tactic.LinearCombination

/-!
# Formal Foliation Germs, GSV Decompositions, and the Branch GSV Index

This module develops the ring-theoretic foundations of formal plane curve germs and holomorphic
foliation germs on `(𝕂², 0)` (`MvPowerSeries (Fin 2) 𝕂`) under standard Lean axioms. Given a
formal `1`-form `ω = P dX₀ + Q dX₁` and a formal curve `f ∈ 𝕂⟦X₀, X₁⟧`, the dual derivation
`v_ℱ(f) = P ∂₁ f - Q ∂₀ f` detects tangency (`f ∣ v_ℱ(f)`), while a
Gómez-Mont--Seade--Verjovsky (GSV) decomposition `g ω = h df + f η` expresses the local
tangency quotient along a branch `γ : Fin 2 → PowerSeries 𝕂`. Over an integral domain, the
resulting integer-valued branch GSV index `GSV(ℱ, f, γ)` is independent of the choice of GSV
decomposition and equals `ord_t h(γ) - ord_t g(γ)`.

## Main definitions

* `PowerSeries.intOrder`: integer-valued `t`-adic order mapping `0 ↦ 0` and nonzero `φ ↦ ord_t(φ)`.
* `MvPowerSeries.FoliationGerm`: formal `1`-form foliation germ `ℱ = (P, Q)` representing
  `ω = P dX₀ + Q dX₁` on `(𝕂², 0)`.
* `MvPowerSeries.hamiltonianFoliation`: exact Hamiltonian foliation `𝒢_f = (∂₀ f, ∂₁ f)` of `f`.
* `MvPowerSeries.FoliationGerm.foliationDeriv`, `MvPowerSeries.FoliationGerm.toDerivation`: dual
  derivation `v_ℱ(f) = P ∂₁ f - Q ∂₀ f` and its bundled `𝕂`-derivation.
* `MvPowerSeries.FoliationGerm.IsInvariantCurve`: `ℱ`-invariance predicate `f ∣ v_ℱ(f)`.
* `MvPowerSeries.FoliationGerm.relativeTjurinaIdeal`: relative Tjurina ideal `⟨P, Q, f⟩`.
* `MvPowerSeries.FoliationGerm.IsGSVDecomposition`: GSV decomposition `(g, h, A, B)` satisfying
  `g P = h ∂₀ f + f A` and `g Q = h ∂₁ f + f B`.
* `MvPowerSeries.FoliationGerm.branchGSVIndex`: integer-valued branch GSV index
  `GSV(ℱ, f, γ) ∈ ℤ` along a formal branch parametrization `γ`.

## Main results

* `PowerSeries.intOrder_mul`, `PowerSeries.intOrder_sub_eq_of_mul_eq`: additivity and ratio-order
  invariance of `intOrder` over semirings without zero divisors.
* `MvPowerSeries.FoliationGerm.instNontrivial`: nontriviality of `FoliationGerm 𝕂` over nontrivial
  commutative rings.
* `MvPowerSeries.FoliationGerm.foliationDeriv_mul`,
  `MvPowerSeries.FoliationGerm.IsInvariantCurve.mul`,
  `MvPowerSeries.FoliationGerm.isInvariantCurve_hamiltonianFoliation`: Leibniz rule, multiplicative
  closure of invariant curves, and self-invariance of Hamiltonian foliations.
* `MvPowerSeries.FoliationGerm.isGSVDecomposition_pderiv_one`,
  `MvPowerSeries.FoliationGerm.isGSVDecomposition_pderiv_zero`,
  `MvPowerSeries.FoliationGerm.IsGSVDecomposition.mul_foliationDeriv`,
  `MvPowerSeries.FoliationGerm.IsGSVDecomposition.span_eq`,
  `MvPowerSeries.FoliationGerm.IsGSVDecomposition.relativeTjurinaIdeal_eq_of_one`: canonical GSV
  decompositions, syzygy identity, and ideal identities.
* `MvPowerSeries.hasSubst_of_branchParam`,
  `MvPowerSeries.FoliationGerm.branchGSVIndex_hamiltonianFoliation`,
  `MvPowerSeries.FoliationGerm.IsGSVDecomposition.branchGSVIndex_eq_intOrder_sub`: branch
  substitution criterion, Hamiltonian vanishing, and GSV decomposition independence over domains.

## Notation

* `ω = P dX₀ + Q dX₁` is represented by `ℱ : MvPowerSeries.FoliationGerm 𝕂` with fields `ℱ.P`,
  `ℱ.Q`.
* `∂₀ f` and `∂₁ f` denote `MvPowerSeries.pderiv 0 f` and `MvPowerSeries.pderiv 1 f`.
* `v_ℱ(f)` denotes `ℱ.foliationDeriv f`, and `GSV(ℱ, f, γ)` denotes `ℱ.branchGSVIndex f γ`.

## Implementation notes

* `PowerSeries.intOrder` totalizes `0 ↦ 0` to stay in `ℤ`; all additivity and difference theorems
  carry explicit nonzero guards (`φ ≠ 0`, `g(γ) ≠ 0`, `h(γ) ≠ 0`, `Q(γ) ≠ 0`).
* Every definition ships an untagged `_def` lemma alongside `@[simp, grind =]` characterization
  lemmas to support clean cross-module rewriting without unfolding.

## References

* X. Gómez-Mont, J. Seade, and A. Verjovsky, *The index of a holomorphic flow with an isolated
  singularity*, Math. Ann. 291 (1991), 737--751.
* M. Brunella, *Some remarks on indices of holomorphic vector fields*, Publ. Mat. 41 (1997),
  527--544.
* T. Suwa, *Indices of Vector Fields and Residues of Singular Holomorphic Foliations*, Hermann,
  Paris, 1998.
* E. Casas-Alvero, *Singularities of Plane Curves*, London Math. Soc. Lecture Note Ser. 276,
  Cambridge Univ. Press, 2000.
-/

@[expose] public section

namespace PowerSeries

section IntOrder

variable {𝕂 : Type*} [Semiring 𝕂]

/-- Integer-valued formal `t`-adic order of `φ ∈ 𝕂⟦X⟧`, mapping `0` (`ord_t(0) = ∞`) to `0 ∈ ℤ`
and every nonzero series `φ` to `(φ.order.toNat : ℤ)`. Order-difference theorems require explicit
nonzero guards `φ ≠ 0`. -/
noncomputable def intOrder (φ : PowerSeries 𝕂) : ℤ :=
  let := Classical.decEq (PowerSeries 𝕂)
  if φ = 0 then 0 else (φ.order.toNat : ℤ)

/-- Definitional unfolding of `PowerSeries.intOrder`. -/
theorem intOrder_def (φ : PowerSeries 𝕂) :
    φ.intOrder =
      (let := Classical.decEq (PowerSeries 𝕂); if φ = 0 then 0 else (φ.order.toNat : ℤ)) :=
  rfl

/-- The integer-valued `t`-adic order of the zero power series is `0`. -/
@[simp, grind =]
theorem intOrder_zero : (0 : PowerSeries 𝕂).intOrder = 0 := by
  classical
  simp [intOrder]

/-- For any nonzero `φ ∈ 𝕂⟦X⟧`, `φ.intOrder` equals `(φ.order.toNat : ℤ)`. -/
@[simp, grind =]
theorem intOrder_of_ne_zero {φ : PowerSeries 𝕂} (hφ : φ ≠ 0) :
    φ.intOrder = (φ.order.toNat : ℤ) := by
  classical
  simp [intOrder, hφ]

/-- Every formal power series has nonnegative `intOrder`. -/
theorem intOrder_nonneg (φ : PowerSeries 𝕂) : 0 ≤ φ.intOrder := by
  classical
  by_cases hφ : φ = 0
  · simp [hφ]
  · rw [intOrder_of_ne_zero hφ]
    exact Int.natCast_nonneg _

/-- Over a nontrivial semiring `𝕂`, the integer-valued `t`-adic order of `1` is `0`. -/
theorem intOrder_one [Nontrivial 𝕂] : (1 : PowerSeries 𝕂).intOrder = 0 := by
  rw [intOrder_of_ne_zero one_ne_zero, order_one, ENat.toNat_zero, Nat.cast_zero]

/-- Over a nontrivial semiring `𝕂`, the integer-valued `t`-adic order of `X` is `1`. -/
theorem intOrder_X [Nontrivial 𝕂] : (PowerSeries.X : PowerSeries 𝕂).intOrder = 1 := by
  rw [intOrder_of_ne_zero PowerSeries.X_ne_zero, order_X, ENat.toNat_one, Nat.cast_one]

/-- Over a nontrivial semiring `𝕂`, the integer-valued `t`-adic order of `X ^ n` is `n`. -/
@[simp]
theorem intOrder_X_pow [Nontrivial 𝕂] (n : ℕ) :
    ((PowerSeries.X : PowerSeries 𝕂) ^ n).intOrder = n := by
  have hne : (PowerSeries.X : PowerSeries 𝕂) ^ n ≠ 0 := fun h ↦ by
    have := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_X_pow_self, map_zero] at this
    exact one_ne_zero this
  rw [intOrder_of_ne_zero hne, order_X_pow, ENat.toNat_natCast]

/-- Over a semiring without zero divisors, `intOrder` is additive on nonzero power series. -/
theorem intOrder_mul [NoZeroDivisors 𝕂] {φ ψ : PowerSeries 𝕂} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    (φ * ψ).intOrder = φ.intOrder + ψ.intOrder := by
  have hmul : φ * ψ ≠ 0 := mul_ne_zero hφ hψ
  rw [intOrder_of_ne_zero hmul, intOrder_of_ne_zero hφ, intOrder_of_ne_zero hψ, order_mul,
    ENat.toNat_add (order_eq_top.not.mpr hφ) (order_eq_top.not.mpr hψ), Nat.cast_add]

/-- Over a semiring without zero divisors, if `g * a = h * b` with all four series nonzero, then
`a.intOrder - b.intOrder = h.intOrder - g.intOrder`. -/
theorem intOrder_sub_eq_of_mul_eq [NoZeroDivisors 𝕂] {g a h b : PowerSeries 𝕂}
    (hg : g ≠ 0) (ha : a ≠ 0) (hh : h ≠ 0) (hb : b ≠ 0) (heq : g * a = h * b) :
    a.intOrder - b.intOrder = h.intOrder - g.intOrder := by
  have hord := congrArg intOrder heq
  rw [intOrder_mul hg ha, intOrder_mul hh hb] at hord
  linarith

end IntOrder

end PowerSeries

namespace MvPowerSeries

/-! ### 1. Formal foliation germs, invariant curves, and GSV decompositions -/

/-- A formal foliation germ `ℱ = (P, Q)` on `(𝕂², 0)`, representing the formal `1`-form
`ω = P dX₀ + Q dX₁` with coefficients in `𝕂⟦X₀, X₁⟧`. -/
@[ext]
structure FoliationGerm (𝕂 : Type*) [CommRing 𝕂] where
  /-- Coefficient `P ∈ 𝕂⟦X₀, X₁⟧` of `dX₀`. -/
  P : MvPowerSeries (Fin 2) 𝕂
  /-- Coefficient `Q ∈ 𝕂⟦X₀, X₁⟧` of `dX₁`. -/
  Q : MvPowerSeries (Fin 2) 𝕂

section CommRing

variable {𝕂 : Type*} [CommRing 𝕂]

/-- The Hamiltonian foliation germ `𝒢_f = (∂₀ f, ∂₁ f)` of `f ∈ 𝕂⟦X₀, X₁⟧`, representing
`df = (∂₀ f) dX₀ + (∂₁ f) dX₁`. -/
noncomputable def hamiltonianFoliation (f : MvPowerSeries (Fin 2) 𝕂) : FoliationGerm 𝕂 :=
  ⟨pderiv 0 f, pderiv 1 f⟩

/-- Definitional unfolding of `hamiltonianFoliation f` as `⟨∂₀ f, ∂₁ f⟩`. -/
theorem hamiltonianFoliation_def (f : MvPowerSeries (Fin 2) 𝕂) :
    hamiltonianFoliation f = ⟨pderiv 0 f, pderiv 1 f⟩ :=
  rfl

/-- The `dX₀`-coefficient of the Hamiltonian foliation `hamiltonianFoliation f` is `∂₀ f`. -/
@[simp, grind =]
theorem hamiltonianFoliation_P (f : MvPowerSeries (Fin 2) 𝕂) :
    (hamiltonianFoliation f).P = pderiv 0 f :=
  rfl

/-- The `dX₁`-coefficient of the Hamiltonian foliation `hamiltonianFoliation f` is `∂₁ f`. -/
@[simp, grind =]
theorem hamiltonianFoliation_Q (f : MvPowerSeries (Fin 2) 𝕂) :
    (hamiltonianFoliation f).Q = pderiv 1 f :=
  rfl

namespace FoliationGerm

/-- Over any nontrivial commutative ring `𝕂`, the type `FoliationGerm 𝕂` of formal foliation
germs is nontrivial, witnessed by `⟨0, 0⟩ ≠ ⟨1, 0⟩`. -/
instance instNontrivial [Nontrivial 𝕂] : Nontrivial (FoliationGerm 𝕂) :=
  ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h ↦ zero_ne_one (congrArg FoliationGerm.P h)⟩

/-- The dual derivation `v_ℱ(f) = P ∂₁ f - Q ∂₀ f` of a foliation germ `ℱ = (P, Q)`. -/
noncomputable def foliationDeriv (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    MvPowerSeries (Fin 2) 𝕂 :=
  ℱ.P * pderiv 1 f - ℱ.Q * pderiv 0 f

/-- Definitional unfolding of the dual derivation `v_ℱ(f) = P ∂₁ f - Q ∂₀ f`. -/
theorem foliationDeriv_def (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.foliationDeriv f = ℱ.P * pderiv 1 f - ℱ.Q * pderiv 0 f :=
  rfl

/-- The dual derivation `ℱ.foliationDeriv` vanishes on `0`. -/
@[simp]
theorem foliationDeriv_zero (ℱ : FoliationGerm 𝕂) : ℱ.foliationDeriv 0 = 0 := by
  simp [foliationDeriv]

/-- The dual derivation `ℱ.foliationDeriv` vanishes on constant power series `C c`. -/
@[simp]
theorem foliationDeriv_C (ℱ : FoliationGerm 𝕂) (c : 𝕂) : ℱ.foliationDeriv (C c) = 0 := by
  simp [foliationDeriv]

/-- The dual derivation `ℱ.foliationDeriv` is additive. -/
@[simp]
theorem foliationDeriv_add (ℱ : FoliationGerm 𝕂) (f g : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.foliationDeriv (f + g) = ℱ.foliationDeriv f + ℱ.foliationDeriv g := by
  simp only [foliationDeriv, map_add]
  ring

/-- Leibniz product rule for the dual derivation `ℱ.foliationDeriv`. -/
theorem foliationDeriv_mul (ℱ : FoliationGerm 𝕂) (f g : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.foliationDeriv (f * g) = f * ℱ.foliationDeriv g + g * ℱ.foliationDeriv f := by
  simp only [foliationDeriv, Derivation.leibniz, smul_eq_mul]
  ring

/-- Bundled `𝕂`-derivation corresponding to `FoliationGerm.foliationDeriv`. -/
noncomputable def toDerivation (ℱ : FoliationGerm 𝕂) :
    Derivation 𝕂 (MvPowerSeries (Fin 2) 𝕂) (MvPowerSeries (Fin 2) 𝕂) :=
  ℱ.P • pderiv 1 - ℱ.Q • pderiv 0

/-- Evaluating the bundled derivation `ℱ.toDerivation` at `f` yields `ℱ.foliationDeriv f`. -/
@[simp, grind =]
theorem toDerivation_apply (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.toDerivation f = ℱ.foliationDeriv f := by
  simp [toDerivation, foliationDeriv, smul_eq_mul]

/-- The Hamiltonian dual derivation of `f` annihilates `f`. -/
@[simp]
theorem foliationDeriv_hamiltonianFoliation_self (f : MvPowerSeries (Fin 2) 𝕂) :
    (hamiltonianFoliation f).foliationDeriv f = 0 := by
  rw [foliationDeriv, hamiltonianFoliation_P, hamiltonianFoliation_Q]
  ring

/-- A power series `f ∈ 𝕂⟦X₀, X₁⟧` is `ℱ`-invariant if `f ∣ v_ℱ(f)` (`ω ∧ df = f η`). -/
def IsInvariantCurve (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) : Prop :=
  f ∣ ℱ.foliationDeriv f

/-- Definitional unfolding of `ℱ.IsInvariantCurve f`. -/
theorem isInvariantCurve_def (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.IsInvariantCurve f = (f ∣ ℱ.foliationDeriv f) :=
  rfl

/-- A formal power series `f` is `ℱ`-invariant iff `f` divides `ℱ.foliationDeriv f`. -/
@[simp, grind =]
theorem isInvariantCurve_iff {ℱ : FoliationGerm 𝕂} {f : MvPowerSeries (Fin 2) 𝕂} :
    ℱ.IsInvariantCurve f ↔ f ∣ ℱ.foliationDeriv f :=
  Iff.rfl

/-- The zero series is trivially `ℱ`-invariant. -/
theorem isInvariantCurve_zero (ℱ : FoliationGerm 𝕂) : ℱ.IsInvariantCurve 0 := by
  simp

/-- The unit series `1` is trivially `ℱ`-invariant. -/
theorem isInvariantCurve_one (ℱ : FoliationGerm 𝕂) : ℱ.IsInvariantCurve 1 :=
  ⟨ℱ.foliationDeriv 1, (one_mul _).symm⟩

/-- Every formal curve `f` is invariant under its own Hamiltonian foliation `𝒢_f`. -/
theorem isInvariantCurve_hamiltonianFoliation (f : MvPowerSeries (Fin 2) 𝕂) :
    (hamiltonianFoliation f).IsInvariantCurve f := by
  rw [isInvariantCurve_iff, foliationDeriv_hamiltonianFoliation_self]
  exact dvd_zero f

/-- If `f` and `g` are `ℱ`-invariant, then so is their product `f * g`. -/
theorem IsInvariantCurve.mul {ℱ : FoliationGerm 𝕂} {f g : MvPowerSeries (Fin 2) 𝕂}
    (hf : ℱ.IsInvariantCurve f) (hg : ℱ.IsInvariantCurve g) :
    ℱ.IsInvariantCurve (f * g) := by
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cg, hcg⟩ := hg
  refine ⟨cf + cg, ?_⟩
  rw [foliationDeriv_mul, hcf, hcg]
  ring

/-- The relative Tjurina ideal `I_τ(ℱ, f) = ⟨P, Q, f⟩ ⊆ 𝕂⟦X₀, X₁⟧`. -/
noncomputable def relativeTjurinaIdeal (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    Ideal (MvPowerSeries (Fin 2) 𝕂) :=
  Ideal.span {ℱ.P, ℱ.Q, f}

/-- Definitional unfolding of the relative Tjurina ideal `⟨P, Q, f⟩`. -/
theorem relativeTjurinaIdeal_def (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.relativeTjurinaIdeal f = Ideal.span {ℱ.P, ℱ.Q, f} :=
  rfl

/-- The coefficient `ℱ.P` belongs to the relative Tjurina ideal `ℱ.relativeTjurinaIdeal f`. -/
@[simp]
theorem P_mem_relativeTjurinaIdeal (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.P ∈ ℱ.relativeTjurinaIdeal f :=
  Ideal.subset_span (by simp)

/-- The coefficient `ℱ.Q` belongs to the relative Tjurina ideal `ℱ.relativeTjurinaIdeal f`. -/
@[simp]
theorem Q_mem_relativeTjurinaIdeal (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.Q ∈ ℱ.relativeTjurinaIdeal f :=
  Ideal.subset_span (by simp)

/-- The defining series `f` belongs to the relative Tjurina ideal `ℱ.relativeTjurinaIdeal f`. -/
@[simp]
theorem self_mem_relativeTjurinaIdeal (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    f ∈ ℱ.relativeTjurinaIdeal f :=
  Ideal.subset_span (by simp)

/-- A quadruple `(g, h, A, B)` in `𝕂⟦X₀, X₁⟧` is a GSV decomposition of `ℱ = (P, Q)` along `f`
if `g P = h ∂₀ f + f A` and `g Q = h ∂₁ f + f B`. -/
def IsGSVDecomposition (ℱ : FoliationGerm 𝕂) (f g h A B : MvPowerSeries (Fin 2) 𝕂) : Prop :=
  g * ℱ.P = h * pderiv 0 f + f * A ∧ g * ℱ.Q = h * pderiv 1 f + f * B

/-- Definitional unfolding of `ℱ.IsGSVDecomposition f g h A B`. -/
theorem isGSVDecomposition_def (ℱ : FoliationGerm 𝕂) (f g h A B : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.IsGSVDecomposition f g h A B =
      (g * ℱ.P = h * pderiv 0 f + f * A ∧ g * ℱ.Q = h * pderiv 1 f + f * B) :=
  rfl

/-- Characterization of a GSV decomposition `(g, h, A, B)` of `ℱ` along `f` by the two equations
`g * ℱ.P = h * ∂₀ f + f * A` and `g * ℱ.Q = h * ∂₁ f + f * B`. -/
@[grind =]
theorem isGSVDecomposition_iff {ℱ : FoliationGerm 𝕂} {f g h A B : MvPowerSeries (Fin 2) 𝕂} :
    ℱ.IsGSVDecomposition f g h A B ↔
      g * ℱ.P = h * pderiv 0 f + f * A ∧ g * ℱ.Q = h * pderiv 1 f + f * B :=
  Iff.rfl

/-- Canonical GSV decomposition `(∂₁ f, Q, c, 0)` of an `ℱ`-invariant curve `f` satisfying
`v_ℱ(f) = f * c`. -/
theorem isGSVDecomposition_pderiv_one {ℱ : FoliationGerm 𝕂} {f c : MvPowerSeries (Fin 2) 𝕂}
    (hc : ℱ.foliationDeriv f = f * c) :
    ℱ.IsGSVDecomposition f (pderiv 1 f) ℱ.Q c 0 := by
  rw [isGSVDecomposition_iff]
  rw [foliationDeriv_def] at hc
  refine ⟨by linear_combination hc, by ring⟩

/-- Canonical GSV decomposition `(∂₀ f, P, 0, -c)` of an `ℱ`-invariant curve `f` satisfying
`v_ℱ(f) = f * c`. -/
theorem isGSVDecomposition_pderiv_zero {ℱ : FoliationGerm 𝕂} {f c : MvPowerSeries (Fin 2) 𝕂}
    (hc : ℱ.foliationDeriv f = f * c) :
    ℱ.IsGSVDecomposition f (pderiv 0 f) ℱ.P 0 (-c) := by
  rw [isGSVDecomposition_iff]
  rw [foliationDeriv_def] at hc
  refine ⟨by ring, by linear_combination -hc⟩

/-- The Hamiltonian foliation `𝒢_f` admits the unit-multiplier GSV decomposition `(1, 1, 0, 0)`. -/
theorem isGSVDecomposition_hamiltonianFoliation (f : MvPowerSeries (Fin 2) 𝕂) :
    (hamiltonianFoliation f).IsGSVDecomposition f 1 1 0 0 := by
  simp [isGSVDecomposition_iff]

/-- Any GSV decomposition `(g, h, A, B)` satisfies the syzygy identity
`g * v_ℱ(f) = f * (A * ∂₁ f - B * ∂₀ f)`. -/
theorem IsGSVDecomposition.mul_foliationDeriv {ℱ : FoliationGerm 𝕂}
    {f g h A B : MvPowerSeries (Fin 2) 𝕂} (hGSV : ℱ.IsGSVDecomposition f g h A B) :
    g * ℱ.foliationDeriv f = f * (A * pderiv 1 f - B * pderiv 0 f) := by
  obtain ⟨hP, hQ⟩ := hGSV
  rw [foliationDeriv_def]
  linear_combination pderiv 1 f * hP - pderiv 0 f * hQ

/-- Any GSV decomposition `(g, h, A, B)` satisfies the ideal identity
`⟨f, g P, g Q⟩ = ⟨f, h ∂₀ f, h ∂₁ f⟩`. -/
theorem IsGSVDecomposition.span_eq {ℱ : FoliationGerm 𝕂}
    {f g h A B : MvPowerSeries (Fin 2) 𝕂} (hGSV : ℱ.IsGSVDecomposition f g h A B) :
    Ideal.span {f, g * ℱ.P, g * ℱ.Q} = Ideal.span {f, h * pderiv 0 f, h * pderiv 1 f} := by
  obtain ⟨hP, hQ⟩ := hGSV
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro x (rfl | rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · rw [hP]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right A _ (Ideal.subset_span (by simp)))
    · rw [hQ]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right B _ (Ideal.subset_span (by simp)))
  · rintro x (rfl | rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have hh0 : h * pderiv 0 f = g * ℱ.P - f * A := by linear_combination -hP
      rw [hh0]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right A _ (Ideal.subset_span (by simp)))
    · have hh1 : h * pderiv 1 f = g * ℱ.Q - f * B := by linear_combination -hQ
      rw [hh1]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right B _ (Ideal.subset_span (by simp)))

/-- For a unit-multiplier GSV decomposition with `g = 1`, the relative Tjurina ideal `⟨P, Q, f⟩`
equals `⟨f, h ∂₀ f, h ∂₁ f⟩`. -/
theorem IsGSVDecomposition.relativeTjurinaIdeal_eq_of_one {ℱ : FoliationGerm 𝕂}
    {f h A B : MvPowerSeries (Fin 2) 𝕂} (hGSV : ℱ.IsGSVDecomposition f 1 h A B) :
    ℱ.relativeTjurinaIdeal f = Ideal.span {f, h * pderiv 0 f, h * pderiv 1 f} := by
  have hset : ({ℱ.P, ℱ.Q, f} : Set (MvPowerSeries (Fin 2) 𝕂)) = {f, 1 * ℱ.P, 1 * ℱ.Q} := by
    ext x
    simp [one_mul, or_comm, or_left_comm]
  rw [relativeTjurinaIdeal_def, hset]
  exact hGSV.span_eq

/-! ### 2. Formal branch pullback, branch GSV index, and GSV decomposition independence -/

/-- A formal branch parametrization `γ : Fin 2 → PowerSeries 𝕂` with `γ₀(0) = γ₁(0) = 0` satisfies
`MvPowerSeries.HasSubst γ`. -/
theorem _root_.MvPowerSeries.hasSubst_of_branchParam {γ : Fin 2 → PowerSeries 𝕂}
    (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0) :
    HasSubst γ :=
  hasSubst_of_constantCoeff_zero fun i ↦ by
    rw [← PowerSeries.constantCoeff_eq]
    exact hγ i

/-- The branch GSV index `GSV(ℱ, f, γ) ∈ ℤ` along `γ = (γ₀, γ₁) ∈ 𝕂⟦t⟧²`, equal to
`ord_t Q(γ) - ord_t (∂₁ f)(γ)` when `γ₀ ≠ 0` and `ord_t P(γ) - ord_t (∂₀ f)(γ)` when `γ₀ = 0`. -/
noncomputable def branchGSVIndex (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂)
    (γ : Fin 2 → PowerSeries 𝕂) : ℤ :=
  let := Classical.decEq (PowerSeries 𝕂)
  if γ 0 ≠ 0 then
    PowerSeries.intOrder (subst γ ℱ.Q) - PowerSeries.intOrder (subst γ (pderiv 1 f))
  else
    PowerSeries.intOrder (subst γ ℱ.P) - PowerSeries.intOrder (subst γ (pderiv 0 f))

/-- Definitional unfolding of the branch GSV index `ℱ.branchGSVIndex f γ`. -/
theorem branchGSVIndex_def (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂)
    (γ : Fin 2 → PowerSeries 𝕂) :
    ℱ.branchGSVIndex f γ =
      (let := Classical.decEq (PowerSeries 𝕂)
       if γ 0 ≠ 0 then
         PowerSeries.intOrder (subst γ ℱ.Q) - PowerSeries.intOrder (subst γ (pderiv 1 f))
       else
         PowerSeries.intOrder (subst γ ℱ.P) - PowerSeries.intOrder (subst γ (pderiv 0 f))) :=
  rfl

/-- When `γ 0 ≠ 0`, the branch GSV index equals `ord_t Q(γ) - ord_t (∂₁ f)(γ)`. -/
@[simp, grind =]
theorem branchGSVIndex_of_ne_zero (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂)
    {γ : Fin 2 → PowerSeries 𝕂} (hγ0 : γ 0 ≠ 0) :
    ℱ.branchGSVIndex f γ =
      PowerSeries.intOrder (subst γ ℱ.Q) - PowerSeries.intOrder (subst γ (pderiv 1 f)) := by
  classical
  simp [branchGSVIndex, hγ0]

/-- When `γ 0 = 0`, the branch GSV index equals `ord_t P(γ) - ord_t (∂₀ f)(γ)`. -/
@[simp, grind =]
theorem branchGSVIndex_of_eq_zero (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂)
    {γ : Fin 2 → PowerSeries 𝕂} (hγ0 : γ 0 = 0) :
    ℱ.branchGSVIndex f γ =
      PowerSeries.intOrder (subst γ ℱ.P) - PowerSeries.intOrder (subst γ (pderiv 0 f)) := by
  classical
  simp [branchGSVIndex, hγ0]

/-- The branch GSV index of the Hamiltonian foliation `hamiltonianFoliation f` along any
parametrization `γ` is `0`. -/
@[simp]
theorem branchGSVIndex_hamiltonianFoliation (f : MvPowerSeries (Fin 2) 𝕂)
    (γ : Fin 2 → PowerSeries 𝕂) :
    (hamiltonianFoliation f).branchGSVIndex f γ = 0 := by
  classical
  by_cases hγ0 : γ 0 = 0
  · rw [branchGSVIndex_of_eq_zero _ f hγ0, hamiltonianFoliation_P, sub_self]
  · rw [branchGSVIndex_of_ne_zero _ f hγ0, hamiltonianFoliation_Q, sub_self]

/-- **GSV decomposition independence along a branch**: over an integral domain `𝕂`, if `γ` has
zero constant coefficients, `f(γ) = 0`, `γ₀ ≠ 0`, and `Q(γ)`, `g(γ)`, `h(γ)` are nonzero, then any
GSV decomposition `(g, h, A, B)` satisfies `GSV(ℱ, f, γ) = ord_t h(γ) - ord_t g(γ)`. -/
theorem IsGSVDecomposition.branchGSVIndex_eq_intOrder_sub [IsDomain 𝕂]
    {ℱ : FoliationGerm 𝕂} {f g h A B : MvPowerSeries (Fin 2) 𝕂}
    (hGSV : ℱ.IsGSVDecomposition f g h A B)
    {γ : Fin 2 → PowerSeries 𝕂} (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0)
    (hfγ : subst γ f = 0) (hγ0 : γ 0 ≠ 0)
    (hQγ : subst γ ℱ.Q ≠ 0) (hgγ : subst γ g ≠ 0) (hhγ : subst γ h ≠ 0) :
    ℱ.branchGSVIndex f γ =
      PowerSeries.intOrder (subst γ h) - PowerSeries.intOrder (subst γ g) := by
  have hsub : HasSubst γ := hasSubst_of_branchParam hγ
  have hQeq : subst γ g * subst γ ℱ.Q =
      subst γ h * subst γ (pderiv 1 f) := by
    have h1 := congrArg (subst γ) hGSV.2
    rw [subst_mul hsub, subst_add hsub, subst_mul hsub, subst_mul hsub, hfγ, zero_mul,
      add_zero] at h1
    exact h1
  have hp1_ne : subst γ (pderiv 1 f) ≠ 0 := fun hp0 ↦ by
    rw [hp0, mul_zero] at hQeq
    exact mul_ne_zero hgγ hQγ hQeq
  rw [branchGSVIndex_of_ne_zero ℱ f hγ0]
  exact PowerSeries.intOrder_sub_eq_of_mul_eq hgγ hQγ hhγ hp1_ne hQeq

end FoliationGerm

end CommRing

end MvPowerSeries
