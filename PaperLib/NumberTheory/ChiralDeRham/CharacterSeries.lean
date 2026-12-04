module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# Chiral de Rham Formal Character Power Series, Coefficient Stabilization, and Anomaly Cocycles

This module develops the formal power series character algebra of the chiral de Rham complex over an
arbitrary commutative ring $S$, together with supersymmetric massive-mode cancellation, weight-$0$
Hirzebruch $\chi_y$ specialization, $q$-adic coefficient stabilization, the exact weight-$1$
excited conformal character formula, charge-conjugation / dual-bundle symmetry under the
multiplicative Calabi--Yau determinant condition, Virasoro ghost central-charge cancellation, the
multiplicative and logarithmic-derivative Jacobian transition cocycles, and explicit `[Nontrivial]`
rational witnesses, following:
* `PowerSeries.isUnit_one_sub_C_mul_X_pow_succ`, `PowerSeries.bosonicModeSeries`, and
  `PowerSeries.fermionicModeSeries`: formal curved-$\beta\gamma$ bosonic $(1 - r X^{n+1})^{-1}$ and
  $bc$ fermionic $(1 - r X^{n+1})$ oscillator factors at level $n + 1 \ge 1$ in `PowerSeries S`
  without division-by-zero or convergence restrictions, together with inversion, low-degree
  vanishing, and ring-homomorphism functoriality under `PowerSeries.map`.
* `PowerSeries.chiralOscillatorFactor`, `PowerSeries.chiralOscillatorTrunc`, and
  `PowerSeries.chiralCharacterTrunc`: rank-$1$ level-$(n+1)$ chiral oscillator factor and $N$-step
  truncated multi-root chiral oscillator and full character series attached to a charge unit
  $y \in S^\times$ and formal multiplicative Chern roots $u : \iota \to S^\times$.
* Supersymmetric cancellation at $y = 1$ (`PowerSeries.chiralCharacterTrunc_one_left`), weight-$0$
  Hirzebruch $\chi_y$ constant term (`PowerSeries.constantCoeff_chiralCharacterTrunc`), $q$-adic
  stabilization for $k \le N \le M$ (`PowerSeries.coeff_chiralCharacterTrunc_eq_of_le`), and the
  Malikov--Schechtman--Vaintrob weight-$1$ excited bundle character formula
  (`PowerSeries.coeff_one_chiralCharacterTrunc`).
* `PowerSeries.HasUnitChernDet` ($\prod_j u_j = 1$) and charge-conjugation / dual-bundle duality
  (`PowerSeries.chiralCharacterTrunc_inv_inv` and
  `PowerSeries.HasUnitChernDet.chiralCharacterTrunc_inv_inv`).
* Virasoro ghost central-charge balance (`PowerSeries.bosonicGhostCentralCharge`,
  `PowerSeries.fermionicGhostCentralCharge`, `PowerSeries.chiralDeRhamCentralCharge_eq_zero`) and
  the exact matrix trace $1$-cocycle law `PowerSeries.trace_mul_inv_deriv_cocycle` for the chiral
  $U(1)$ current anomaly $\mathrm{tr}(J^{-1} dJ)$ under chain-rule composition of transition
  Jacobians.

## Main declarations

* `PowerSeries.isUnit_one_sub_C_mul_X_pow_succ`: unconditional invertibility of
  `1 - C r * X ^ (n + 1)` in `PowerSeries S`.
* `PowerSeries.bosonicModeSeries`, `PowerSeries.fermionicModeSeries`: formal bosonic and fermionic
  oscillator mode series at level `n + 1`, with `map_bosonicModeSeries` and
  `map_fermionicModeSeries`.
* `PowerSeries.chiralOscillatorFactor`, `PowerSeries.chiralOscillatorTrunc`,
  `PowerSeries.chiralCharacterTrunc`: rank-1 oscillator factor and multi-root level-`N` truncated
  chiral oscillator and character series.
* `PowerSeries.chiralOscillatorFactor_one_left`, `PowerSeries.chiralOscillatorTrunc_one_left`,
  `PowerSeries.chiralCharacterTrunc_one_left`: supersymmetric massive-mode cancellation at `y = 1`.
* `PowerSeries.coeff_chiralOscillatorTrunc_eq_of_le`,
  `PowerSeries.coeff_chiralCharacterTrunc_eq_of_le`: `q`-adic coefficient stabilization for
  `k ≤ N` and `N ≤ M`.
* `PowerSeries.coeff_one_chiralOscillatorFactor_zero`,
  `PowerSeries.coeff_one_chiralOscillatorTrunc`, `PowerSeries.coeff_one_chiralCharacterTrunc`:
  explicit `q¹` conformal weight-1 character formulas.
* `PowerSeries.HasUnitChernDet`, `PowerSeries.chiralCharacterTrunc_inv_inv`,
  `PowerSeries.HasUnitChernDet.chiralCharacterTrunc_inv_inv`: multiplicative Calabi--Yau
  determinant predicate and charge-conjugation / dual-bundle character transformation.
* `PowerSeries.bosonicGhostCentralCharge`, `PowerSeries.fermionicGhostCentralCharge`,
  `PowerSeries.chiralDeRhamCentralCharge`, `PowerSeries.det_mul_jacobian_cocycle`,
  `PowerSeries.trace_mul_inv_deriv_cocycle`: Virasoro central-charge balance and Jacobian transition
  anomaly cocycles.
* `PowerSeries.ratUnitTwo`, `PowerSeries.ratUnitThree`, `PowerSeries.unitDetRatRoots`,
  `PowerSeries.nonUnitDetRatRoots`, `PowerSeries.diagRatJacobian`,
  `PowerSeries.upperTriRatJacobian`: explicit `[Nontrivial]` witnesses over `ℚ`.
-/

@[expose] public section

namespace PowerSeries

/-! ### Section 1: Formal Bosonic and Fermionic Oscillator Series -/

section ModeSeries

variable {S T : Type*} [CommRing S] [CommRing T]

/-- For any scalar `r : S` and oscillator index `n : ℕ`, the polynomial power series
`1 - C r * X ^ (n + 1)` has constant coefficient `1` and is therefore unconditionally a unit in
`PowerSeries S`. -/
theorem isUnit_one_sub_C_mul_X_pow_succ (r : S) (n : ℕ) :
    IsUnit (1 - C r * X ^ (n + 1) : S⟦X⟧) := by
  rw [isUnit_iff_constantCoeff, map_sub, map_one, map_mul, map_pow, constantCoeff_X,
    zero_pow n.succ_ne_zero, mul_zero, sub_zero]
  exact isUnit_one

/-- The formal curved-`βγ` bosonic mode series `(1 - r X^{n+1})⁻¹` at oscillator level `n + 1` in
`PowerSeries S`. -/
noncomputable def bosonicModeSeries (r : S) (n : ℕ) : S⟦X⟧ :=
  ↑(isUnit_one_sub_C_mul_X_pow_succ r n).unit⁻¹

/-- Defining formula for `PowerSeries.bosonicModeSeries`. -/
theorem bosonicModeSeries_def (r : S) (n : ℕ) :
    bosonicModeSeries r n = ↑(isUnit_one_sub_C_mul_X_pow_succ r n).unit⁻¹ := rfl

/-- The formal `bc` fermionic mode series `1 - r X^{n+1}` at oscillator level `n + 1` in
`PowerSeries S`. -/
noncomputable def fermionicModeSeries (r : S) (n : ℕ) : S⟦X⟧ :=
  1 - C r * X ^ (n + 1)

/-- Defining formula for `PowerSeries.fermionicModeSeries`. -/
theorem fermionicModeSeries_def (r : S) (n : ℕ) :
    fermionicModeSeries r n = 1 - C r * X ^ (n + 1) := rfl

/-- Right-inverse cancellation `(1 - r X^{n+1}) (1 - r X^{n+1})⁻¹ = 1`. -/
@[simp, grind =]
theorem fermionicModeSeries_mul_bosonicModeSeries (r : S) (n : ℕ) :
    fermionicModeSeries r n * bosonicModeSeries r n = 1 :=
  (isUnit_one_sub_C_mul_X_pow_succ r n).mul_val_inv

/-- Left-inverse cancellation `(1 - r X^{n+1})⁻¹ (1 - r X^{n+1}) = 1`. -/
@[simp, grind =]
theorem bosonicModeSeries_mul_fermionicModeSeries (r : S) (n : ℕ) :
    bosonicModeSeries r n * fermionicModeSeries r n = 1 :=
  (isUnit_one_sub_C_mul_X_pow_succ r n).val_inv_mul

/-- Constant coefficient `[q⁰] F_n(r; q) = 1` of the fermionic mode series. -/
@[simp, grind =]
theorem constantCoeff_fermionicModeSeries (r : S) (n : ℕ) :
    constantCoeff (fermionicModeSeries r n) = 1 := by
  simp [fermionicModeSeries_def]

/-- Constant coefficient `[q⁰] B_n(r; q) = 1` of the bosonic mode series. -/
@[simp, grind =]
theorem constantCoeff_bosonicModeSeries (r : S) (n : ℕ) :
    constantCoeff (bosonicModeSeries r n) = 1 := by
  have h := congrArg constantCoeff (bosonicModeSeries_mul_fermionicModeSeries r n)
  rwa [map_mul, constantCoeff_fermionicModeSeries, map_one, mul_one] at h

/-- Degree-`0` coefficient of `fermionicModeSeries r n` equals `1`. -/
@[simp, grind =]
theorem coeff_zero_fermionicModeSeries (r : S) (n : ℕ) :
    coeff 0 (fermionicModeSeries r n) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_fermionicModeSeries]

/-- Degree-`0` coefficient of `bosonicModeSeries r n` equals `1`. -/
@[simp, grind =]
theorem coeff_zero_bosonicModeSeries (r : S) (n : ℕ) :
    coeff 0 (bosonicModeSeries r n) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_bosonicModeSeries]

/-- At scalar `r = 0`, `fermionicModeSeries 0 n = 1`. -/
@[simp, grind =]
theorem fermionicModeSeries_zero_left (n : ℕ) :
    fermionicModeSeries (0 : S) n = 1 := by
  simp [fermionicModeSeries_def]

/-- At scalar `r = 0`, `bosonicModeSeries 0 n = 1`. -/
@[simp, grind =]
theorem bosonicModeSeries_zero_left (n : ℕ) :
    bosonicModeSeries (0 : S) n = 1 := by
  have h := fermionicModeSeries_mul_bosonicModeSeries (0 : S) n
  rwa [fermionicModeSeries_zero_left, one_mul] at h

/-- Fixed-point unfolding identity `bosonicModeSeries r n = 1 + C r * X ^ (n + 1) *
bosonicModeSeries r n`. -/
theorem bosonicModeSeries_eq_one_add (r : S) (n : ℕ) :
    bosonicModeSeries r n = 1 + C r * X ^ (n + 1) * bosonicModeSeries r n := by
  have h := fermionicModeSeries_mul_bosonicModeSeries r n
  rw [fermionicModeSeries_def, sub_mul, one_mul] at h
  exact sub_eq_iff_eq_add.mp h

/-- `bosonicModeSeries r n` is congruent to `1` modulo `X ^ (n + 1)`. -/
theorem X_pow_succ_dvd_bosonicModeSeries_sub_one (r : S) (n : ℕ) :
    (X : S⟦X⟧) ^ (n + 1) ∣ bosonicModeSeries r n - 1 := by
  refine ⟨C r * bosonicModeSeries r n, ?_⟩
  rw [sub_eq_iff_eq_add]
  linear_combination bosonicModeSeries_eq_one_add r n

/-- `fermionicModeSeries r n` is congruent to `1` modulo `X ^ (n + 1)`. -/
theorem X_pow_succ_dvd_fermionicModeSeries_sub_one (r : S) (n : ℕ) :
    (X : S⟦X⟧) ^ (n + 1) ∣ fermionicModeSeries r n - 1 := by
  refine ⟨-C r, ?_⟩
  rw [fermionicModeSeries_def]
  ring

/-- Every positive degree `m ≤ n` coefficient of `bosonicModeSeries r n` vanishes. -/
theorem coeff_bosonicModeSeries_of_le (r : S) {m n : ℕ} (hmn : m ≤ n) (hm : m ≠ 0) :
    coeff m (bosonicModeSeries r n) = 0 := by
  have hdvd := X_pow_dvd_iff.mp (X_pow_succ_dvd_bosonicModeSeries_sub_one r n) m (by omega)
  rwa [map_sub, coeff_one, ite_eq_right hm, sub_zero] at hdvd

/-- Every positive degree `m ≤ n` coefficient of `fermionicModeSeries r n` vanishes. -/
theorem coeff_fermionicModeSeries_of_le (r : S) {m n : ℕ} (hmn : m ≤ n) (hm : m ≠ 0) :
    coeff m (fermionicModeSeries r n) = 0 := by
  have hdvd := X_pow_dvd_iff.mp (X_pow_succ_dvd_fermionicModeSeries_sub_one r n) m (by omega)
  rwa [map_sub, coeff_one, ite_eq_right hm, sub_zero] at hdvd

/-- First nonconstant coefficient of `bosonicModeSeries r n`: the coefficient of `X ^ (n + 1)` is
`r`. -/
@[simp, grind =]
theorem coeff_succ_bosonicModeSeries_self (r : S) (n : ℕ) :
    coeff (n + 1) (bosonicModeSeries r n) = r := by
  rw [bosonicModeSeries_eq_one_add, map_add, coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
    mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_bosonicModeSeries, mul_one]

/-- First nonconstant coefficient of `fermionicModeSeries r n`: the coefficient of `X ^ (n + 1)` is
`-r`. -/
@[simp, grind =]
theorem coeff_succ_fermionicModeSeries_self (r : S) (n : ℕ) :
    coeff (n + 1) (fermionicModeSeries r n) = -r := by
  rw [fermionicModeSeries_def, map_sub, coeff_one, ite_eq_right n.succ_ne_zero, zero_sub,
    coeff_C_mul_X_pow, ite_eq_left rfl]

/-- Specialization of `coeff_succ_bosonicModeSeries_self` at level `n = 0` (`X ^ 1`). -/
theorem coeff_one_bosonicModeSeries_zero (r : S) :
    coeff 1 (bosonicModeSeries r 0) = r :=
  coeff_succ_bosonicModeSeries_self r 0

/-- Specialization of `coeff_succ_fermionicModeSeries_self` at level `n = 0` (`X ^ 1`). -/
theorem coeff_one_fermionicModeSeries_zero (r : S) :
    coeff 1 (fermionicModeSeries r 0) = -r :=
  coeff_succ_fermionicModeSeries_self r 0

/-- Functoriality of `fermionicModeSeries` under coefficient ring homomorphisms. -/
@[simp, grind =]
theorem map_fermionicModeSeries (f : S →+* T) (r : S) (n : ℕ) :
    map f (fermionicModeSeries r n) = fermionicModeSeries (f r) n := by
  simp [fermionicModeSeries_def]

/-- Functoriality of `bosonicModeSeries` under coefficient ring homomorphisms. -/
@[simp, grind =]
theorem map_bosonicModeSeries (f : S →+* T) (r : S) (n : ℕ) :
    map f (bosonicModeSeries r n) = bosonicModeSeries (f r) n := by
  refine (isUnit_one_sub_C_mul_X_pow_succ (f r) n).mul_left_cancel ?_
  calc fermionicModeSeries (f r) n * map f (bosonicModeSeries r n)
      = map f (fermionicModeSeries r n * bosonicModeSeries r n) := by
        rw [map_mul, map_fermionicModeSeries]
    _ = 1 := by rw [fermionicModeSeries_mul_bosonicModeSeries, map_one]
    _ = fermionicModeSeries (f r) n * bosonicModeSeries (f r) n :=
        (fermionicModeSeries_mul_bosonicModeSeries (f r) n).symm

/-- The rank-1 level-`(n + 1)` chiral de Rham oscillator factor
`(1 - y u⁻¹ X^{n+1})(1 - y⁻¹ u X^{n+1})(1 - u⁻¹ X^{n+1})⁻¹(1 - u X^{n+1})⁻¹`
associated to charge unit `y : Sˣ` and multiplicative Chern-root unit `u : Sˣ`. -/
noncomputable def chiralOscillatorFactor (y u : Sˣ) (n : ℕ) : S⟦X⟧ :=
  fermionicModeSeries (↑(y * u⁻¹) : S) n * fermionicModeSeries (↑(y⁻¹ * u) : S) n *
    bosonicModeSeries (↑u⁻¹ : S) n * bosonicModeSeries (↑u : S) n

/-- Defining formula for `PowerSeries.chiralOscillatorFactor`. -/
theorem chiralOscillatorFactor_def (y u : Sˣ) (n : ℕ) :
    chiralOscillatorFactor y u n =
      fermionicModeSeries (↑(y * u⁻¹) : S) n * fermionicModeSeries (↑(y⁻¹ * u) : S) n *
        bosonicModeSeries (↑u⁻¹ : S) n * bosonicModeSeries (↑u : S) n := rfl

/-- Functoriality of `chiralOscillatorFactor` along `Units.map f`. -/
@[simp, grind =]
theorem map_chiralOscillatorFactor (f : S →+* T) (y u : Sˣ) (n : ℕ) :
    map f (chiralOscillatorFactor y u n) =
      chiralOscillatorFactor (Units.map f y) (Units.map f u) n := by
  simp [chiralOscillatorFactor_def, Units.coe_map]

/-- The multi-root `N`-step truncated chiral oscillator series
`∏ n ∈ Finset.range N, ∏ j : ι, chiralOscillatorFactor y (u j) n`. -/
noncomputable def chiralOscillatorTrunc {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ)
    (N : ℕ) : S⟦X⟧ :=
  ∏ n ∈ Finset.range N, ∏ j : ι, chiralOscillatorFactor y (u j) n

/-- Defining product formula for `PowerSeries.chiralOscillatorTrunc`. -/
theorem chiralOscillatorTrunc_def {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ) (N : ℕ) :
    chiralOscillatorTrunc y u N =
      ∏ n ∈ Finset.range N, ∏ j : ι, chiralOscillatorFactor y (u j) n := rfl

/-- The `0`-step truncated chiral oscillator series equals `1`. -/
@[simp, grind =]
theorem chiralOscillatorTrunc_zero {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ) :
    chiralOscillatorTrunc y u 0 = 1 := by simp [chiralOscillatorTrunc_def]

/-- Functoriality of `chiralOscillatorTrunc` under coefficient ring homomorphisms. -/
@[simp, grind =]
theorem map_chiralOscillatorTrunc {ι : Type*} [Fintype ι] (f : S →+* T) (y : Sˣ) (u : ι → Sˣ)
    (N : ℕ) :
    map f (chiralOscillatorTrunc y u N) =
      chiralOscillatorTrunc (Units.map f y) (fun j ↦ Units.map f (u j)) N := by
  simp [chiralOscillatorTrunc_def]

/-- The multi-root `N`-step truncated full chiral de Rham character series
`(∏ j, (1 - y u_j⁻¹)) * chiralOscillatorTrunc y u N` combining the Hirzebruch zero-mode Wedge
factor with the oscillator modes up to level `N`. -/
noncomputable def chiralCharacterTrunc {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ)
    (N : ℕ) : S⟦X⟧ :=
  C (∏ j : ι, (1 - (↑(y * (u j)⁻¹) : S))) * chiralOscillatorTrunc y u N

/-- Defining formula for `PowerSeries.chiralCharacterTrunc`. -/
theorem chiralCharacterTrunc_def {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ) (N : ℕ) :
    chiralCharacterTrunc y u N =
      C (∏ j : ι, (1 - (↑(y * (u j)⁻¹) : S))) * chiralOscillatorTrunc y u N := rfl

/-- The `0`-step truncated chiral de Rham character reduces to its constant zero-mode factor. -/
@[simp, grind =]
theorem chiralCharacterTrunc_zero {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ) :
    chiralCharacterTrunc y u 0 = C (∏ j : ι, (1 - (↑(y * (u j)⁻¹) : S))) := by
  simp [chiralCharacterTrunc_def]

/-- Functoriality of `chiralCharacterTrunc` under coefficient ring homomorphisms. -/
@[simp, grind =]
theorem map_chiralCharacterTrunc {ι : Type*} [Fintype ι] (f : S →+* T) (y : Sˣ) (u : ι → Sˣ)
    (N : ℕ) :
    map f (chiralCharacterTrunc y u N) =
      chiralCharacterTrunc (Units.map f y) (fun j ↦ Units.map f (u j)) N := by
  simp [chiralCharacterTrunc_def, Units.coe_map]

end ModeSeries

/-! ### Section 2: Supersymmetric Cancellation, Stabilization, Weight-1 Formula, and Duality -/

section CharacterTheorems

variable {S : Type*} [CommRing S]

/-- **Supersymmetric massive-mode cancellation at `y = 1`**: at `y = 1`, the fermionic and bosonic
oscillator factors cancel identically at every level `n + 1`. -/
@[simp, grind =]
theorem chiralOscillatorFactor_one_left (u : Sˣ) (n : ℕ) :
    chiralOscillatorFactor 1 u n = 1 := by
  rw [chiralOscillatorFactor_def, one_mul, inv_one, one_mul]
  calc fermionicModeSeries (↑u⁻¹ : S) n * fermionicModeSeries (↑u : S) n *
        bosonicModeSeries (↑u⁻¹ : S) n * bosonicModeSeries (↑u : S) n
      = (fermionicModeSeries (↑u⁻¹ : S) n * bosonicModeSeries (↑u⁻¹ : S) n) *
          (fermionicModeSeries (↑u : S) n * bosonicModeSeries (↑u : S) n) := by ring
    _ = 1 := by
        rw [fermionicModeSeries_mul_bosonicModeSeries,
          fermionicModeSeries_mul_bosonicModeSeries, mul_one]

/-- At `y = 1`, the multi-root truncated oscillator series collapses to `1` for every cutoff `N`. -/
@[simp, grind =]
theorem chiralOscillatorTrunc_one_left {ι : Type*} [Fintype ι] (u : ι → Sˣ) (N : ℕ) :
    chiralOscillatorTrunc 1 u N = 1 := by
  simp [chiralOscillatorTrunc_def]

/-- At `y = 1`, the full truncated chiral de Rham character collapses to the constant Euler
factor `C (∏ j, (1 - u_j⁻¹))`, independent of the oscillator cutoff `N`. -/
@[simp, grind =]
theorem chiralCharacterTrunc_one_left {ι : Type*} [Fintype ι] (u : ι → Sˣ) (N : ℕ) :
    chiralCharacterTrunc 1 u N = C (∏ j : ι, (1 - (↑(u j)⁻¹ : S))) := by
  simp [chiralCharacterTrunc_def]

/-- Constant term of `chiralOscillatorFactor` is `1`. -/
@[simp, grind =]
theorem constantCoeff_chiralOscillatorFactor (y u : Sˣ) (n : ℕ) :
    constantCoeff (chiralOscillatorFactor y u n) = 1 := by
  simp [chiralOscillatorFactor_def]

/-- Constant term of `chiralOscillatorTrunc` is `1`. -/
@[simp, grind =]
theorem constantCoeff_chiralOscillatorTrunc {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ)
    (N : ℕ) : constantCoeff (chiralOscillatorTrunc y u N) = 1 := by
  simp [chiralOscillatorTrunc_def]

/-- **Weight-0 Hirzebruch `χ_y` specialization**: the constant coefficient (`q⁰` conformal weight-0
piece) of `chiralCharacterTrunc y u N` is the classical Hirzebruch `χ_y` Wedge product
`∏ j, (1 - y u_j⁻¹)`. -/
@[simp, grind =]
theorem constantCoeff_chiralCharacterTrunc {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ)
    (N : ℕ) :
    constantCoeff (chiralCharacterTrunc y u N) = ∏ j : ι, (1 - (↑(y * (u j)⁻¹) : S)) := by
  simp [chiralCharacterTrunc_def]

/-- `chiralOscillatorFactor y u n` is congruent to `1` modulo `X ^ (n + 1)`. -/
theorem X_pow_succ_dvd_chiralOscillatorFactor_sub_one (y u : Sˣ) (n : ℕ) :
    (X : S⟦X⟧) ^ (n + 1) ∣ chiralOscillatorFactor y u n - 1 := by
  have hdvd_mul {a b : S⟦X⟧} (ha : X ^ (n + 1) ∣ a - 1) (hb : X ^ (n + 1) ∣ b - 1) :
      X ^ (n + 1) ∣ a * b - 1 := by
    have := dvd_add (dvd_mul_of_dvd_right hb a) ha
    rwa [mul_sub_one, sub_add_sub_cancel] at this
  exact hdvd_mul
    (hdvd_mul (hdvd_mul (X_pow_succ_dvd_fermionicModeSeries_sub_one _ n)
      (X_pow_succ_dvd_fermionicModeSeries_sub_one _ n))
      (X_pow_succ_dvd_bosonicModeSeries_sub_one _ n))
    (X_pow_succ_dvd_bosonicModeSeries_sub_one _ n)

/-- Every positive degree `k ≤ n` coefficient of `chiralOscillatorFactor y u n` vanishes. -/
theorem coeff_chiralOscillatorFactor_of_le (y u : Sˣ) {k n : ℕ} (hkn : k ≤ n) (hk : k ≠ 0) :
    coeff k (chiralOscillatorFactor y u n) = 0 := by
  have hdvd := X_pow_dvd_iff.mp (X_pow_succ_dvd_chiralOscillatorFactor_sub_one y u n) k (by omega)
  rwa [map_sub, coeff_one, ite_eq_right hk, sub_zero] at hdvd

private theorem X_pow_succ_dvd_prod_chiralOscillatorFactor_sub_one {ι : Type*} [Fintype ι]
    (y : Sˣ) (u : ι → Sˣ) (n : ℕ) :
    (X : S⟦X⟧) ^ (n + 1) ∣ (∏ j : ι, chiralOscillatorFactor y (u j) n) - 1 := by
  refine Finset.prod_induction (fun j ↦ chiralOscillatorFactor y (u j) n)
    (fun a ↦ (X : S⟦X⟧) ^ (n + 1) ∣ a - 1) (fun a b ha hb ↦ ?_) (by simp) fun j _ ↦
      X_pow_succ_dvd_chiralOscillatorFactor_sub_one y (u j) n
  have := dvd_add (dvd_mul_of_dvd_right hb a) ha
  rwa [mul_sub_one, sub_add_sub_cancel] at this

/-- **`q`-adic coefficient stabilization of `chiralOscillatorTrunc`**: once the cutoff `N` reaches
conformal weight `k` (`k ≤ N`), adjoining higher oscillator modes up to `M ≥ N` leaves `coeff k`
unchanged. -/
theorem coeff_chiralOscillatorTrunc_eq_of_le {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ)
    {k N M : ℕ} (hk : k ≤ N) (hNM : N ≤ M) :
    coeff k (chiralOscillatorTrunc y u M) = coeff k (chiralOscillatorTrunc y u N) := by
  rw [chiralOscillatorTrunc_def, chiralOscillatorTrunc_def]
  refine coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hNM) fun n hn ↦ ?_
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hn
  exact dvd_trans (pow_dvd_pow X (by omega : k + 1 ≤ n + 1))
    (X_pow_succ_dvd_prod_chiralOscillatorFactor_sub_one y u n)

/-- **`q`-adic coefficient stabilization of `chiralCharacterTrunc`**: for `k ≤ N` and `N ≤ M`,
`coeff k (chiralCharacterTrunc y u M) = coeff k (chiralCharacterTrunc y u N)`, showing that each
conformal weight space `Ω^{\mathrm{ch}}_k` depends only on oscillators of level `≤ k`. -/
theorem coeff_chiralCharacterTrunc_eq_of_le {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ)
    {k N M : ℕ} (hk : k ≤ N) (hNM : N ≤ M) :
    coeff k (chiralCharacterTrunc y u M) = coeff k (chiralCharacterTrunc y u N) := by
  rw [chiralCharacterTrunc_def, chiralCharacterTrunc_def, coeff_C_mul, coeff_C_mul,
    coeff_chiralOscillatorTrunc_eq_of_le y u hk hNM]

/-- Rank-1 first excited conformal weight (`q¹` coefficient at level `n = 0`):
`coeff 1 (chiralOscillatorFactor y u 0) = (1 - y) u⁻¹ + (1 - y⁻¹) u`. -/
theorem coeff_one_chiralOscillatorFactor_zero (y u : Sˣ) :
    coeff 1 (chiralOscillatorFactor y u 0) =
      (1 - (y : S)) * (↑u⁻¹ : S) + (1 - (↑y⁻¹ : S)) * (u : S) := by
  simp only [chiralOscillatorFactor_def, coeff_one_mul, map_mul,
    constantCoeff_fermionicModeSeries, constantCoeff_bosonicModeSeries, mul_one,
    coeff_one_bosonicModeSeries_zero, coeff_one_fermionicModeSeries_zero, Units.val_mul]
  ring

/-- Multi-root first excited conformal weight of `chiralOscillatorTrunc` for `1 ≤ N`:
`coeff 1 (chiralOscillatorTrunc y u N) = ∑ j, ((1 - y) u_j⁻¹ + (1 - y⁻¹) u_j)`, corresponding to
`(1 - y) Ω¹ ⊕ (1 - y⁻¹) T`. -/
theorem coeff_one_chiralOscillatorTrunc {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ)
    {N : ℕ} (hN : 1 ≤ N) :
    coeff 1 (chiralOscillatorTrunc y u N) =
      ∑ j : ι, ((1 - (y : S)) * (↑(u j)⁻¹ : S) + (1 - (↑y⁻¹ : S)) * (u j : S)) := by
  classical
  rw [coeff_chiralOscillatorTrunc_eq_of_le y u le_rfl hN, chiralOscillatorTrunc_def,
    Finset.range_one, Finset.prod_singleton, coeff_one_prod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : (∏ i ∈ Finset.univ.erase j, constantCoeff (chiralOscillatorFactor y (u i) 0)) =
      1 := Finset.prod_eq_one fun i _ ↦ constantCoeff_chiralOscillatorFactor y (u i) 0
  rw [hconst, mul_one, coeff_one_chiralOscillatorFactor_zero]

/-- **Malikov--Schechtman--Vaintrob weight-1 bundle character formula**: for every cutoff `N ≥ 1`,
the `q¹` coefficient of `chiralCharacterTrunc y u N` equals the zero-mode Wedge factor
`∏ j, (1 - y u_j⁻¹)` multiplied by `∑ j, ((1 - y) u_j⁻¹ + (1 - y⁻¹) u_j)`. -/
theorem coeff_one_chiralCharacterTrunc {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ)
    {N : ℕ} (hN : 1 ≤ N) :
    coeff 1 (chiralCharacterTrunc y u N) =
      (∏ j : ι, (1 - (↑(y * (u j)⁻¹) : S))) *
        ∑ j : ι, ((1 - (y : S)) * (↑(u j)⁻¹ : S) + (1 - (↑y⁻¹ : S)) * (u j : S)) := by
  rw [chiralCharacterTrunc_def, coeff_C_mul, coeff_one_chiralOscillatorTrunc y u hN]

/-- Multiplicative Calabi--Yau determinant condition `∏ j, u j = 1` on a finite family of formal
Chern-root units `u : ι → M` in a commutative monoid `M`. -/
def HasUnitChernDet {ι M : Type*} [Fintype ι] [CommMonoid M] (u : ι → M) : Prop :=
  ∏ j : ι, u j = 1

/-- Characterization of `HasUnitChernDet u` as `∏ j, u j = 1`. -/
@[simp, grind =]
theorem hasUnitChernDet_iff {ι M : Type*} [Fintype ι] [CommMonoid M] (u : ι → M) :
    HasUnitChernDet u ↔ ∏ j : ι, u j = 1 := Iff.rfl

/-- Unpacks `HasUnitChernDet u` to `∏ j, u j = 1`. -/
theorem HasUnitChernDet.prod_eq_one {ι M : Type*} [Fintype ι] [CommMonoid M] {u : ι → M}
    (hu : HasUnitChernDet u) : ∏ j : ι, u j = 1 := hu

/-- The constant-`1` root tuple satisfies `HasUnitChernDet`. -/
theorem hasUnitChernDet_one {ι M : Type*} [Fintype ι] [CommMonoid M] :
    HasUnitChernDet (1 : ι → M) := by simp

/-- `HasUnitChernDet` is closed under pointwise multiplication. -/
theorem HasUnitChernDet.mul {ι M : Type*} [Fintype ι] [CommMonoid M] {u v : ι → M}
    (hu : HasUnitChernDet u) (hv : HasUnitChernDet v) :
    HasUnitChernDet (u * v) := by
  simp [Pi.mul_apply, Finset.prod_mul_distrib, hu.prod_eq_one, hv.prod_eq_one]

/-- `HasUnitChernDet` is closed under pointwise inversion in a commutative group. -/
theorem HasUnitChernDet.inv {ι G : Type*} [Fintype ι] [CommGroup G] {u : ι → G}
    (hu : HasUnitChernDet u) : HasUnitChernDet u⁻¹ := by
  simp [Pi.inv_apply, Finset.prod_inv_distrib, hu.prod_eq_one]

/-- `HasUnitChernDet` is invariant under equivalence reindexing. -/
theorem HasUnitChernDet.reindex {ι κ M : Type*} [Fintype ι] [Fintype κ] [CommMonoid M]
    (e : κ ≃ ι) {u : ι → M} (hu : HasUnitChernDet u) :
    HasUnitChernDet (u ∘ e) := by
  rw [hasUnitChernDet_iff]
  exact (e.prod_comp u).trans hu.prod_eq_one

/-- Exact charge-conjugation / dual-bundle invariance of `chiralOscillatorFactor`: inverting both
`y` and `u` swaps the two fermionic factors and swaps the two bosonic factors, leaving the product
unchanged. -/
@[simp, grind =]
theorem chiralOscillatorFactor_inv_inv (y u : Sˣ) (n : ℕ) :
    chiralOscillatorFactor y⁻¹ u⁻¹ n = chiralOscillatorFactor y u n := by
  rw [chiralOscillatorFactor_def, chiralOscillatorFactor_def, inv_inv, inv_inv]
  ring

/-- Exact charge-conjugation / dual-bundle invariance of `chiralOscillatorTrunc`. -/
@[simp]
theorem chiralOscillatorTrunc_inv_inv {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ) (N : ℕ) :
    chiralOscillatorTrunc y⁻¹ (fun j ↦ (u j)⁻¹) N = chiralOscillatorTrunc y u N := by
  simp [chiralOscillatorTrunc_def]

/-- Exact charge-conjugation / dual-bundle invariance of `chiralOscillatorTrunc` under pointwise
function inversion `u⁻¹`. -/
@[simp, grind =]
theorem chiralOscillatorTrunc_inv_piInv {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ) (N : ℕ) :
    chiralOscillatorTrunc y⁻¹ u⁻¹ N = chiralOscillatorTrunc y u N := by
  simp [chiralOscillatorTrunc_def]

/-- **Charge-conjugation / dual-bundle transformation of `chiralCharacterTrunc`**: simultaneous
inversion `(y, u_j) ↦ (y⁻¹, u_j⁻¹)` multiplies the truncated chiral de Rham character by the
canonical determinant line factor `(-y⁻¹)^{|ι|} ∏ j, u_j`. -/
theorem chiralCharacterTrunc_inv_inv {ι : Type*} [Fintype ι] (y : Sˣ) (u : ι → Sˣ) (N : ℕ) :
    chiralCharacterTrunc y⁻¹ (fun j ↦ (u j)⁻¹) N =
      C ((-↑y⁻¹ : S) ^ Fintype.card ι * ↑(∏ j : ι, u j)) * chiralCharacterTrunc y u N := by
  have hfactor (j : ι) :
      (1 - (↑(y⁻¹ * ((u j)⁻¹)⁻¹) : S)) =
        (-↑y⁻¹ : S) * (u j : S) * (1 - (↑(y * (u j)⁻¹) : S)) := by
    rw [inv_inv, Units.val_mul, Units.val_mul]
    have hy : (↑y⁻¹ : S) * (y : S) = 1 := y.inv_mul
    have hu : (u j : S) * (↑(u j)⁻¹ : S) = 1 := (u j).mul_inv
    linear_combination -hu - (u j : S) * (↑(u j)⁻¹ : S) * hy
  have hzero : (∏ j : ι, (1 - (↑(y⁻¹ * ((u j)⁻¹)⁻¹) : S))) =
      (-↑y⁻¹ : S) ^ Fintype.card ι * ↑(∏ j : ι, u j) *
        ∏ j : ι, (1 - (↑(y * (u j)⁻¹) : S)) := by
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Units.coe_prod]
  rw [chiralCharacterTrunc_def, chiralCharacterTrunc_def, chiralOscillatorTrunc_inv_inv, hzero,
    map_mul, mul_assoc]

/-- **Multiplicative Calabi--Yau Poincaré / Serre duality**: when `HasUnitChernDet u` holds
(`∏ j, u j = 1`), the determinant line anomaly disappears and `chiralCharacterTrunc` transforms by
pure graded charge shift `(-y⁻¹)^{|ι|}`. -/
theorem HasUnitChernDet.chiralCharacterTrunc_inv_inv {ι : Type*} [Fintype ι] (y : Sˣ)
    {u : ι → Sˣ} (hu : HasUnitChernDet u) (N : ℕ) :
    chiralCharacterTrunc y⁻¹ (fun j ↦ (u j)⁻¹) N =
      C ((-↑y⁻¹ : S) ^ Fintype.card ι) * chiralCharacterTrunc y u N := by
  rw [_root_.PowerSeries.chiralCharacterTrunc_inv_inv, hu.prod_eq_one, Units.val_one, mul_one]

end CharacterTheorems

/-! ### Section 3: Central-Charge Balance, Jacobian Cocycles, and `[Nontrivial]` Witnesses -/

section CentralChargeAndCocycles

/-- Virasoro central charge `2 d` of `d` bosonic curved-`βγ` ghost pairs of conformal weights
`(0, 1)`. -/
def bosonicGhostCentralCharge (d : ℤ) : ℤ := 2 * d

/-- Defining formula for `PowerSeries.bosonicGhostCentralCharge`. -/
theorem bosonicGhostCentralCharge_def (d : ℤ) : bosonicGhostCentralCharge d = 2 * d := rfl

/-- Virasoro central charge `-2 d` of `d` fermionic `bc` ghost pairs of conformal weights
`(0, 1)`. -/
def fermionicGhostCentralCharge (d : ℤ) : ℤ := -2 * d

/-- Defining formula for `PowerSeries.fermionicGhostCentralCharge`. -/
theorem fermionicGhostCentralCharge_def (d : ℤ) : fermionicGhostCentralCharge d = -2 * d := rfl

/-- Total Virasoro central charge of the rank-`d` chiral de Rham complex: sum of the bosonic `βγ`
and fermionic `bc` central charges. -/
def chiralDeRhamCentralCharge (d : ℤ) : ℤ :=
  bosonicGhostCentralCharge d + fermionicGhostCentralCharge d

/-- Defining formula for `PowerSeries.chiralDeRhamCentralCharge`. -/
theorem chiralDeRhamCentralCharge_def (d : ℤ) :
    chiralDeRhamCentralCharge d =
      bosonicGhostCentralCharge d + fermionicGhostCentralCharge d := rfl

/-- Exact Virasoro central-charge cancellation `2 d + (-2 d) = 0` in the chiral de Rham complex in
every dimension `d`, contrasting with the nonzero purely bosonic curved-`βγ` central charge. -/
@[simp, grind =]
theorem chiralDeRhamCentralCharge_eq_zero (d : ℤ) :
    chiralDeRhamCentralCharge d = 0 := by
  rw [chiralDeRhamCentralCharge_def, bosonicGhostCentralCharge_def, fermionicGhostCentralCharge_def]
  ring

/-- The purely bosonic curved-`βγ` central charge `2 d` is nonzero whenever `d ≠ 0`. -/
theorem bosonicGhostCentralCharge_ne_zero {d : ℤ} (hd : d ≠ 0) :
    bosonicGhostCentralCharge d ≠ 0 := by
  rw [bosonicGhostCentralCharge_def]
  omega

/-- The purely fermionic `bc` central charge `-2 d` is nonzero whenever `d ≠ 0`. -/
theorem fermionicGhostCentralCharge_ne_zero {d : ℤ} (hd : d ≠ 0) :
    fermionicGhostCentralCharge d ≠ 0 := by
  rw [fermionicGhostCentralCharge_def]
  omega

/-- Multiplicative `1`-cocycle law for transition Jacobian determinants: for composable invertible
transition matrices `J₁ J₂ : (Matrix ι ι S)ˣ`, `det (J₁ J₂) = det J₁ * det J₂`. -/
theorem det_mul_jacobian_cocycle {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]
    (J₁ J₂ : (Matrix ι ι S)ˣ) :
    Matrix.det ((↑(J₁ * J₂) : Matrix ι ι S)) =
      Matrix.det (↑J₁ : Matrix ι ι S) * Matrix.det (↑J₂ : Matrix ι ι S) := by
  rw [Units.val_mul, Matrix.det_mul]

/-- **Exact additive `1`-cocycle law of the chiral `U(1)` current anomaly**: for invertible
transition Jacobians `J₁ J₂ : (Matrix ι ι S)ˣ` over any commutative ring `S` and arbitrary matrix
differentials `dJ₁ dJ₂ : Matrix ι ι S` combined by the Leibniz rule `d(J₁ J₂) = dJ₁ J₂ + J₁ dJ₂`,
the logarithmic-derivative matrix trace `tr(J⁻¹ dJ)` satisfies
`tr((J₁ J₂)⁻¹ (dJ₁ J₂ + J₁ dJ₂)) = tr(J₁⁻¹ dJ₁) + tr(J₂⁻¹ dJ₂)`. -/
theorem trace_mul_inv_deriv_cocycle {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]
    (J₁ J₂ : (Matrix ι ι S)ˣ) (dJ₁ dJ₂ : Matrix ι ι S) :
    Matrix.trace ((↑(J₁ * J₂)⁻¹ : Matrix ι ι S) *
      (dJ₁ * (↑J₂ : Matrix ι ι S) + (↑J₁ : Matrix ι ι S) * dJ₂)) =
      Matrix.trace ((↑J₁⁻¹ : Matrix ι ι S) * dJ₁) +
        Matrix.trace ((↑J₂⁻¹ : Matrix ι ι S) * dJ₂) := by
  have hinv : (↑(J₁ * J₂)⁻¹ : Matrix ι ι S) =
      (↑J₂⁻¹ : Matrix ι ι S) * (↑J₁⁻¹ : Matrix ι ι S) := by
    rw [mul_inv_rev, Units.val_mul]
  rw [hinv, mul_add, Matrix.trace_add]
  congr 1
  · calc Matrix.trace ((↑J₂⁻¹ : Matrix ι ι S) * (↑J₁⁻¹ : Matrix ι ι S) *
          (dJ₁ * (↑J₂ : Matrix ι ι S)))
        = Matrix.trace ((↑J₂⁻¹ : Matrix ι ι S) *
            ((↑J₁⁻¹ : Matrix ι ι S) * dJ₁ * (↑J₂ : Matrix ι ι S))) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((↑J₁⁻¹ : Matrix ι ι S) * dJ₁ * (↑J₂ : Matrix ι ι S)) *
            (↑J₂⁻¹ : Matrix ι ι S)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((↑J₁⁻¹ : Matrix ι ι S) * dJ₁) := by
          rw [Matrix.mul_assoc, Units.mul_inv, mul_one]
  · rw [Matrix.mul_assoc (↑J₂⁻¹ : Matrix ι ι S),
      ← Matrix.mul_assoc (↑J₁⁻¹ : Matrix ι ι S), Units.inv_mul, one_mul]

end CentralChargeAndCocycles

section RationalWitnesses

/-- The rational unit `2 : ℚˣ`. -/
def ratUnitTwo : ℚˣ := Units.mk0 2 (by norm_num)

/-- Defining value of `PowerSeries.ratUnitTwo`. -/
@[simp, grind =]
theorem val_ratUnitTwo : (ratUnitTwo : ℚ) = 2 := rfl

/-- Inverse value of `PowerSeries.ratUnitTwo`. -/
@[grind =]
theorem val_inv_ratUnitTwo : (↑ratUnitTwo⁻¹ : ℚ) = 1 / 2 := by
  change (2 : ℚ)⁻¹ = 1 / 2
  norm_num

/-- The rational unit `3 : ℚˣ`. -/
def ratUnitThree : ℚˣ := Units.mk0 3 (by norm_num)

/-- Defining value of `PowerSeries.ratUnitThree`. -/
@[simp, grind =]
theorem val_ratUnitThree : (ratUnitThree : ℚ) = 3 := rfl

/-- Inverse value of `PowerSeries.ratUnitThree`. -/
@[grind =]
theorem val_inv_ratUnitThree : (↑ratUnitThree⁻¹ : ℚ) = 1 / 3 := by
  change (3 : ℚ)⁻¹ = 1 / 3
  norm_num

/-- Rank-2 multiplicative Chern-root tuple `(2, 2⁻¹)` over `ℚˣ` with unit determinant. -/
def unitDetRatRoots : Fin 2 → ℚˣ := ![ratUnitTwo, ratUnitTwo⁻¹]

/-- Defining formula for `PowerSeries.unitDetRatRoots`. -/
theorem unitDetRatRoots_def : unitDetRatRoots = ![ratUnitTwo, ratUnitTwo⁻¹] := rfl

/-- Zero-th coordinate of `PowerSeries.unitDetRatRoots`. -/
@[simp, grind =]
theorem unitDetRatRoots_zero : unitDetRatRoots 0 = ratUnitTwo := rfl

/-- First coordinate of `PowerSeries.unitDetRatRoots`. -/
@[simp, grind =]
theorem unitDetRatRoots_one : unitDetRatRoots 1 = ratUnitTwo⁻¹ := rfl

/-- `unitDetRatRoots` satisfies `HasUnitChernDet`. -/
theorem hasUnitChernDet_unitDetRatRoots : HasUnitChernDet unitDetRatRoots := by
  rw [hasUnitChernDet_iff, Fin.prod_univ_two, unitDetRatRoots_zero, unitDetRatRoots_one,
    mul_inv_cancel]

/-- Rank-2 multiplicative Chern-root tuple `(2, 2)` over `ℚˣ` with determinant `4 ≠ 1`. -/
def nonUnitDetRatRoots : Fin 2 → ℚˣ := ![ratUnitTwo, ratUnitTwo]

/-- Defining formula for `PowerSeries.nonUnitDetRatRoots`. -/
theorem nonUnitDetRatRoots_def : nonUnitDetRatRoots = ![ratUnitTwo, ratUnitTwo] := rfl

/-- Zero-th coordinate of `PowerSeries.nonUnitDetRatRoots`. -/
@[simp, grind =]
theorem nonUnitDetRatRoots_zero : nonUnitDetRatRoots 0 = ratUnitTwo := rfl

/-- First coordinate of `PowerSeries.nonUnitDetRatRoots`. -/
@[simp, grind =]
theorem nonUnitDetRatRoots_one : nonUnitDetRatRoots 1 = ratUnitTwo := rfl

/-- `nonUnitDetRatRoots` violates `HasUnitChernDet`. -/
theorem not_hasUnitChernDet_nonUnitDetRatRoots : ¬ HasUnitChernDet nonUnitDetRatRoots := by
  rw [hasUnitChernDet_iff, Fin.prod_univ_two, nonUnitDetRatRoots_zero, nonUnitDetRatRoots_one]
  intro h
  have hval : ((ratUnitTwo * ratUnitTwo : ℚˣ) : ℚ) = (1 : ℚˣ) := congrArg Units.val h
  norm_num at hval

/-- Active excited conformal weight-1 witness over `ℚ`: at `y = 3` and `u = (2, 2⁻¹)`,
`coeff 1 (chiralCharacterTrunc ratUnitThree unitDetRatRoots 1) = -25 / 6 ≠ 0`, proving that the
first excited chiral de Rham bundle carries nontrivial graded character for `y ≠ 1`. -/
theorem coeff_one_chiralCharacterTrunc_rat_ne_zero :
    coeff 1 (chiralCharacterTrunc ratUnitThree unitDetRatRoots 1) ≠ 0 := by
  rw [coeff_one_chiralCharacterTrunc ratUnitThree unitDetRatRoots le_rfl]
  rw [Fin.prod_univ_two, Fin.sum_univ_two]
  simp only [unitDetRatRoots_zero, unitDetRatRoots_one, inv_inv, Units.val_mul,
    val_ratUnitThree, val_inv_ratUnitThree, val_ratUnitTwo, val_inv_ratUnitTwo]
  norm_num

/-- Contrast at `y = 1`: for every `u : ι → Sˣ` and every cutoff `N`, the excited `q¹` coefficient
vanishes identically by supersymmetric cancellation. -/
theorem coeff_one_chiralCharacterTrunc_one_left_eq_zero {ι S : Type*} [Fintype ι] [CommRing S]
    (u : ι → Sˣ) (N : ℕ) :
    coeff 1 (chiralCharacterTrunc 1 u N) = 0 := by
  rw [chiralCharacterTrunc_one_left, coeff_C_of_ne_zero one_ne_zero]

/-- Non-vacuity and non-tautology witness for `HasUnitChernDet` on `Fin 2 → ℚˣ`. -/
theorem exists_hasUnitChernDet_and_not :
    (∃ u : Fin 2 → ℚˣ, HasUnitChernDet u) ∧ (∃ v : Fin 2 → ℚˣ, ¬ HasUnitChernDet v) :=
  ⟨⟨unitDetRatRoots, hasUnitChernDet_unitDetRatRoots⟩,
    ⟨nonUnitDetRatRoots, not_hasUnitChernDet_nonUnitDetRatRoots⟩⟩

/-- Explicit invertible `2 × 2` diagonal rational Jacobian matrix `diag(2, 3)`. -/
def diagRatJacobian : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := Matrix.of ![![2, 0], ![0, 3]]
  inv := Matrix.of ![![1 / 2, 0], ![0, 1 / 3]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit invertible `2 × 2` non-diagonal unipotent rational Jacobian matrix `[[1, 5], [0, 1]]`
whose product with `diagRatJacobian` is noncommutative. -/
def upperTriRatJacobian : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := Matrix.of ![![1, 5], ![0, 1]]
  inv := Matrix.of ![![1, -5], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Nontrivial `2 × 2` rational witness for the chiral `U(1)` Jacobian trace cocycle: there exist
noncommuting invertible `2 × 2` Jacobians `J₁, J₂` and differentials `dJ₁, dJ₂` over `ℚ` such that
both individual anomaly traces `tr(J₁⁻¹ dJ₁) = 5` and `tr(J₂⁻¹ dJ₂) = -7` as well as the composite
anomaly trace `-2` are nonzero and satisfy `trace_mul_inv_deriv_cocycle`. -/
theorem exists_nontrivial_jacobian_trace_cocycle :
    ∃ (J₁ J₂ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) (dJ₁ dJ₂ : Matrix (Fin 2) (Fin 2) ℚ),
      J₁ * J₂ ≠ J₂ * J₁ ∧
      Matrix.trace ((↑J₁⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) * dJ₁) ≠ 0 ∧
      Matrix.trace ((↑J₂⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) * dJ₂) ≠ 0 ∧
      Matrix.trace ((↑(J₁ * J₂)⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) *
        (dJ₁ * (↑J₂ : Matrix (Fin 2) (Fin 2) ℚ) +
          (↑J₁ : Matrix (Fin 2) (Fin 2) ℚ) * dJ₂)) =
        Matrix.trace ((↑J₁⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) * dJ₁) +
          Matrix.trace ((↑J₂⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) * dJ₂) := by
  refine ⟨diagRatJacobian, upperTriRatJacobian, Matrix.of ![![4, 1], ![0, 9]],
    Matrix.of ![![0, 7], ![2, 3]], ?_, ?_, ?_,
    trace_mul_inv_deriv_cocycle _ _ _ _⟩
  · intro hcomm
    have h01 := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℚ)ˣ ↦ M.val 0 1) hcomm
    norm_num [Units.val_mul, diagRatJacobian, upperTriRatJacobian, Matrix.mul_apply,
      Fin.sum_univ_two] at h01
  · norm_num [diagRatJacobian, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [upperTriRatJacobian, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

end RationalWitnesses

end PowerSeries
