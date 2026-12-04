module

public import PaperLib.NumberTheory.ModularForms.KatzThetaUnitRootSplit.GaussManinKodaira
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series

import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Atkin `U_p`, Frobenius `V_p`, `p`-Depletion, and Mahler Interpolation of Iterated `θ`

This module develops the formal `q`-expansion theory of Katz's `θ`-derivation `θ = q d/dq`,
the Atkin `U_p` and Frobenius `V_p` operators, `p`-depletion `f^{[p]} = (1 - V_p U_p) f`,
invertibility of `θ` on `ker(U_p)` over `ℤ_[p]`, and continuous `p`-adic interpolation of
`θ^s` via Mahler expansions and the Teichmüller splitting of `ℤ_[p]ˣ`.

## Main definitions

* `PaperLib.PadicModularTheta.atkinU`: Atkin operator `U_p : R⟦X⟧ →ₗ[R] R⟦X⟧`,
  `(U_p f)_n = f_{p n}`.
* `PaperLib.PadicModularTheta.frobV`: Frobenius operator `V_p : R⟦X⟧ →ₐ[R] R⟦X⟧` sending
  `q ↦ q^p`.
* `PaperLib.PadicModularTheta.pDepletion`: `p`-depletion `f^{[p]} = f - V_p (U_p f)`.
* `PaperLib.PadicModularTheta.thetaDerivInv`: `p`-adic inverse `θ⁻¹` on `p`-depleted series over
  `ℤ_[p]`.
* `PaperLib.PadicModularTheta.thetaDerivKerEquiv`: `ℤ_[p]`-linear automorphism of `ker(U_p)`
  induced by `θ`.
* `PaperLib.PadicModularTheta.principalUnitPow`: continuous `p`-adic power map `s ↦ u^s` on `ℤ_[p]`
  for a principal unit `u ∈ 1 + p ℤ_[p]`, defined via `PadicInt.mahlerSeries`.
* `PaperLib.PadicModularTheta.teichmullerRep`: Teichmüller representative `ω : ℤ_[p]ˣ →* ℤ_[p]ˣ`.
* `PaperLib.PadicModularTheta.padicWeightChar`: continuous character `ℤ_[p]ˣ →* ℤ_[p]ˣ` attached
  to a `p`-adic weight `(s, i) ∈ ℤ_[p] × ZMod (p - 1)`.
* `PaperLib.PadicModularTheta.thetaTwist`, `PaperLib.PadicModularTheta.thetaInterp`,
  `PaperLib.PadicModularTheta.thetaUnitInterp`: character twists and continuous `p`-adic
  interpolation of iterated `θ` on `p`-depleted formal power series.

## Main results

* `PaperLib.PadicModularTheta.atkinU_thetaDeriv`, `PaperLib.PadicModularTheta.thetaDeriv_frobV`,
  `PaperLib.PadicModularTheta.atkinU_thetaDeriv_iterate`,
  `PaperLib.PadicModularTheta.thetaDeriv_iterate_frobV`: commutation identities
  `U_p ∘ θ^k = p^k θ^k ∘ U_p` and `θ^k ∘ V_p = p^k V_p ∘ θ^k`.
* `PaperLib.PadicModularTheta.thetaDeriv_pow_pred_sub_dvd_p`,
  `PaperLib.PadicModularTheta.thetaDeriv_pow_totient_sub_dvd_pow`: Fermat and Euler congruences
  `θ^{φ(p^m)} f ≡ f [MOD p^m]` on `ker(U_p)`.
* `PaperLib.PadicModularTheta.principalUnitPow_congr_mod_pow`,
  `PaperLib.PadicModularTheta.thetaInterp_congr_mod_pow`: `p`-adic continuity and congruence
  `θ^{s₁, i} f ≡ θ^{s₂, i} f [MOD p^{m + 1}]` whenever `s₁ ≡ s₂ [MOD p^m]`.
* `PaperLib.PadicModularTheta.thetaInterp_nat`, `PaperLib.PadicModularTheta.thetaInterp_neg_one`,
  `PaperLib.PadicModularTheta.thetaInterp_add`,
  `PaperLib.PadicModularTheta.continuous_coeff_thetaInterp`: interpolation of `θ^k` at `k ∈ ℕ`, of
  `θ⁻¹` at `(-1, -1)`, additivity in the weight, and coefficientwise continuity.
* Non-degenerate witnesses on the `p`-depleted geometric series `depletedGeomSeries` and the
  `p`-depleted weight-4 Eisenstein series `depletedEisensteinFourSeries`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, LNM 350, Springer (1973).
* N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297, Ch. II.
* J.-P. Serre, *Formes modulaires et fonctions zêta p-adiques*, LNM 350, Springer (1973).
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, LNM 1304, Springer (1988).
-/

public section

namespace PaperLib.PadicModularTheta

open scoped PowerSeries
open Filter Topology

universe u v

/-! ### Part 1: Atkin `U_p`, Frobenius `V_p`, and Commutation with `θ` -/

section AtkinFrob

variable (R : Type u) [CommRing R]

/-- The Atkin `U_p` operator on formal power series `R⟦X⟧`, given on coefficients by
`(U_p f)_n = f_{p n}`. -/
noncomputable def atkinU (p : ℕ) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun f := PowerSeries.mk fun n => f.coeff (p * n)
  map_add' f g := by
    ext n
    simp [PowerSeries.coeff_mk, map_add]
  map_smul' r f := by
    ext n
    simp [PowerSeries.coeff_mk]

/-- Coefficient formula for the Atkin `U_p` operator. -/
@[simp]
theorem coeff_atkinU (p n : ℕ) (f : R⟦X⟧) :
    (atkinU R p f).coeff n = f.coeff (p * n) := by
  unfold atkinU
  simp [PowerSeries.coeff_mk]

/-- `atkinU` is compatible with coefficient ring homomorphisms `PowerSeries.map φ`. -/
theorem map_atkinU {S : Type v} [CommRing S] (φ : R →+* S) (p : ℕ) (f : R⟦X⟧) :
    PowerSeries.map φ (atkinU R p f) = atkinU S p (PowerSeries.map φ f) := by
  ext n
  simp [PowerSeries.coeff_map]

/-- The Frobenius operator `V_p : R⟦X⟧ →ₐ[R] R⟦X⟧` substituting `X ↦ X^p`. -/
noncomputable def frobV (p : ℕ) (hp : p ≠ 0) : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  PowerSeries.expand p hp

/-- Defining identity of `frobV`. -/
theorem frobV_def (p : ℕ) (hp : p ≠ 0) :
    frobV R p hp = PowerSeries.expand p hp := by
  unfold frobV
  rfl

/-- Coefficient of `V_p f` at any index `n`. -/
theorem coeff_frobV (p : ℕ) (hp : p ≠ 0) (n : ℕ) (f : R⟦X⟧) :
    (frobV R p hp f).coeff n = if p ∣ n then f.coeff (n / p) else 0 := by
  rw [frobV_def]
  exact PowerSeries.coeff_expand p hp f

/-- Coefficient of `V_p f` at multiples of `p`. -/
@[simp]
theorem coeff_frobV_mul (p : ℕ) (hp : p ≠ 0) (n : ℕ) (f : R⟦X⟧) :
    (frobV R p hp f).coeff (p * n) = f.coeff n := by
  rw [frobV_def]
  exact PowerSeries.coeff_expand_mul p hp f n

/-- Coefficient of `V_p f` vanishes at indices not divisible by `p`. -/
theorem coeff_frobV_of_not_dvd (p : ℕ) (hp : p ≠ 0) {n : ℕ} (hn : ¬ p ∣ n) (f : R⟦X⟧) :
    (frobV R p hp f).coeff n = 0 := by
  rw [frobV_def]
  exact PowerSeries.coeff_expand_of_not_dvd p hp f hn

/-- `frobV` is compatible with coefficient ring homomorphisms `PowerSeries.map φ`. -/
theorem map_frobV {S : Type v} [CommRing S] (φ : R →+* S) (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (frobV R p hp f) = frobV S p hp (PowerSeries.map φ f) := by
  rw [frobV_def, frobV_def]
  exact PowerSeries.map_expand p hp φ f

/-- Left-inverse identity `U_p (V_p f) = f`. -/
@[simp]
theorem atkinU_frobV (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    atkinU R p (frobV R p hp f) = f := by
  ext n
  simp

/-- Projection formula `U_p (V_p f * g) = f * U_p g`. -/
theorem atkinU_frobV_mul (p : ℕ) (hp : p ≠ 0) (f g : R⟦X⟧) :
    atkinU R p (frobV R p hp f * g) = f * atkinU R p g := by
  ext n
  rw [coeff_atkinU, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hfilt : ∑ ij ∈ Finset.antidiagonal (p * n), (frobV R p hp f).coeff ij.1 * g.coeff ij.2 =
      ∑ ij ∈ (Finset.antidiagonal (p * n)).filter (fun ij => p ∣ ij.1),
        (frobV R p hp f).coeff ij.1 * g.coeff ij.2 := by
    symm
    refine Finset.sum_filter_of_ne ?_
    intro ij _ hne
    by_contra hndvd
    exact hne (by rw [coeff_frobV_of_not_dvd R p hp hndvd, zero_mul])
  rw [hfilt]
  refine (Finset.sum_nbij' (fun ab : ℕ × ℕ => (p * ab.1, p * ab.2))
    (fun ij : ℕ × ℕ => (ij.1 / p, ij.2 / p)) ?_ ?_ ?_ ?_ ?_).symm
  · intro ab hab
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    rw [Finset.mem_antidiagonal] at hab
    exact ⟨by rw [← mul_add, hab], dvd_mul_right p ab.1⟩
  · intro ij hij
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
    rcases hij with ⟨hsum, ⟨a, ha⟩⟩
    have h2 : p ∣ ij.2 := by
      have ha_le : a ≤ n := by
        have : p * a ≤ p * n := by omega
        exact Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero hp)
      refine ⟨n - a, ?_⟩
      have hsub : p * (n - a) = p * n - p * a := Nat.mul_sub p n a
      omega
    rcases h2 with ⟨b, hb⟩
    rw [Finset.mem_antidiagonal]
    have hab : p * (a + b) = p * n := by
      rw [mul_add, ← ha, ← hb]
      exact hsum
    have hab' : a + b = n := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) hab
    rw [ha, hb, Nat.mul_div_cancel_left a (Nat.pos_of_ne_zero hp),
      Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero hp), hab']
  · intro ab _
    ext <;> simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
  · intro ij hij
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
    rcases hij with ⟨hsum, h1⟩
    have h2 : p ∣ ij.2 := by
      rcases h1 with ⟨a, ha⟩
      have ha_le : a ≤ n := by
        have : p * a ≤ p * n := by omega
        exact Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero hp)
      refine ⟨n - a, ?_⟩
      have hsub : p * (n - a) = p * n - p * a := Nat.mul_sub p n a
      omega
    ext
    · exact Nat.mul_div_cancel' h1
    · exact Nat.mul_div_cancel' h2
  · intro ab _
    simp [coeff_frobV_mul, coeff_atkinU]

/-- Coefficient formula for the `k`-th iterate `θ^k` of `thetaDeriv`. -/
@[simp]
theorem coeff_thetaDeriv_iterate (k n : ℕ) (f : R⟦X⟧) :
    ((thetaDeriv R)^[k] f).coeff n = (n : R) ^ k * f.coeff n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_thetaDeriv, ih, pow_succ', mul_assoc]

/-- Commutation relation `U_p (θ f) = p • θ (U_p f)`. -/
theorem atkinU_thetaDeriv (p : ℕ) (f : R⟦X⟧) :
    atkinU R p (thetaDeriv R f) = (p : R) • thetaDeriv R (atkinU R p f) := by
  ext n
  simp only [coeff_atkinU, coeff_thetaDeriv, PowerSeries.coeff_smul, smul_eq_mul]
  push_cast
  ring

/-- Commutation relation `θ (V_p f) = p • V_p (θ f)`. -/
theorem thetaDeriv_frobV (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    thetaDeriv R (frobV R p hp f) = (p : R) • frobV R p hp (thetaDeriv R f) := by
  ext n
  simp only [coeff_thetaDeriv, coeff_frobV, PowerSeries.coeff_smul, smul_eq_mul]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp)]
    push_cast
    ring
  · ring

/-- Iterated commutation relation `U_p (θ^k f) = p^k • θ^k (U_p f)`. -/
theorem atkinU_thetaDeriv_iterate (p k : ℕ) (f : R⟦X⟧) :
    atkinU R p ((thetaDeriv R)^[k] f) = (p : R) ^ k • (thetaDeriv R)^[k] (atkinU R p f) := by
  ext n
  simp only [coeff_atkinU, coeff_thetaDeriv_iterate, PowerSeries.coeff_smul, smul_eq_mul]
  rw [Nat.cast_mul, mul_pow, mul_assoc]

/-- Iterated commutation relation `θ^k (V_p f) = p^k • V_p (θ^k f)`. -/
theorem thetaDeriv_iterate_frobV (p : ℕ) (hp : p ≠ 0) (k : ℕ) (f : R⟦X⟧) :
    (thetaDeriv R)^[k] (frobV R p hp f) = (p : R) ^ k • frobV R p hp ((thetaDeriv R)^[k] f) := by
  ext n
  simp only [coeff_thetaDeriv_iterate, coeff_frobV, PowerSeries.coeff_smul, smul_eq_mul]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp), Nat.cast_mul, mul_pow, mul_assoc]
  · ring

end AtkinFrob

/-! ### Part 2: `p`-Depletion, `ker(U_p)`, and Invertibility of `θ` on `ker(U_p)` -/

section PDepletion

variable (R : Type u) [CommRing R]

/-- The `p`-depletion operator `f^{[p]} = (1 - V_p U_p) f` on formal power series `R⟦X⟧`. -/
noncomputable def pDepletion (p : ℕ) (hp : p ≠ 0) : R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  LinearMap.id - (frobV R p hp).toLinearMap.comp (atkinU R p)

/-- Explicit formula `pDepletion R p hp f = f - V_p (U_p f)`. -/
theorem pDepletion_apply (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    pDepletion R p hp f = f - frobV R p hp (atkinU R p f) := by
  unfold pDepletion
  rfl

/-- Coefficient formula for `p`-depletion: zeros out coefficients at multiples of `p`. -/
@[simp]
theorem coeff_pDepletion (p : ℕ) (hp : p ≠ 0) (n : ℕ) (f : R⟦X⟧) :
    (pDepletion R p hp f).coeff n = if p ∣ n then 0 else f.coeff n := by
  rw [pDepletion_apply, map_sub, coeff_frobV]
  split_ifs with h
  · rw [coeff_atkinU, Nat.mul_div_cancel' h, sub_self]
  · rw [sub_zero]

/-- `U_p` annihilates every `p`-depleted series. -/
@[simp]
theorem atkinU_pDepletion (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    atkinU R p (pDepletion R p hp f) = 0 := by
  rw [pDepletion_apply, map_sub, atkinU_frobV, sub_self]

/-- `p`-depletion is an idempotent projection. -/
@[simp]
theorem pDepletion_idempotent (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    pDepletion R p hp (pDepletion R p hp f) = pDepletion R p hp f := by
  rw [pDepletion_apply, atkinU_pDepletion, map_zero, sub_zero]

/-- A series equals its `p`-depletion if and only if it lies in `ker(U_p)`. -/
theorem pDepletion_eq_self_iff (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    pDepletion R p hp f = f ↔ atkinU R p f = 0 := by
  constructor
  · intro h
    rw [← h, atkinU_pDepletion]
  · intro h
    rw [pDepletion_apply, h, map_zero, sub_zero]

/-- `θ` commutes with `p`-depletion. -/
theorem thetaDeriv_pDepletion (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    thetaDeriv R (pDepletion R p hp f) = pDepletion R p hp (thetaDeriv R f) := by
  ext n
  simp only [coeff_thetaDeriv, coeff_pDepletion]
  split_ifs <;> ring

/-- Every iterate `θ^k` commutes with `p`-depletion. -/
theorem thetaDeriv_iterate_pDepletion (p : ℕ) (hp : p ≠ 0) (k : ℕ) (f : R⟦X⟧) :
    (thetaDeriv R)^[k] (pDepletion R p hp f) = pDepletion R p hp ((thetaDeriv R)^[k] f) := by
  ext n
  simp only [coeff_thetaDeriv_iterate, coeff_pDepletion]
  split_ifs <;> ring

end PDepletion

section PadicThetaInv

variable (p : ℕ) [Fact p.Prime]

private theorem norm_natCast_eq_one_of_not_dvd {n : ℕ} (hn : ¬ p ∣ n) :
    ‖(n : ℤ_[p])‖ = 1 := by
  have h1 : ¬ (p : ℤ_[p]) ∣ (n : ℤ_[p]) := by
    intro h
    apply hn
    have h0 : PadicInt.toZMod (n : ℤ_[p]) = 0 :=
      (PadicInt.toZMod_eq_zero_iff_dvd (n : ℤ_[p])).mpr h
    rw [map_natCast] at h0
    exact (ZMod.natCast_eq_zero_iff n p).mp h0
  have hnotlt : ¬ ‖(n : ℤ_[p])‖ < 1 := fun hlt => h1 ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnotlt)

private theorem isUnit_natCast_of_not_dvd {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit (n : ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr (norm_natCast_eq_one_of_not_dvd p hn)

/-- The canonical unit `(n : ℤ_[p])ˣ` for a natural number `n` not divisible by `p`. -/
noncomputable def padicNatUnit {n : ℕ} (hn : ¬ p ∣ n) : ℤ_[p]ˣ :=
  (isUnit_natCast_of_not_dvd p hn).unit

/-- Coercion of `padicNatUnit p hn` back to `ℤ_[p]` is `(n : ℤ_[p])`. -/
@[simp]
theorem coe_padicNatUnit {n : ℕ} (hn : ¬ p ∣ n) :
    ((padicNatUnit p hn : ℤ_[p]ˣ) : ℤ_[p]) = (n : ℤ_[p]) := by
  unfold padicNatUnit
  exact IsUnit.unit_spec (isUnit_natCast_of_not_dvd p hn)

/-- The inverse of `padicNatUnit p hn` coerces to `(n : ℤ_[p]).inv`. -/
@[simp]
theorem coe_inv_padicNatUnit {n : ℕ} (hn : ¬ p ∣ n) :
    (((padicNatUnit p hn)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (n : ℤ_[p]).inv := by
  have hmul : (n : ℤ_[p]) * (n : ℤ_[p]).inv = 1 :=
    PadicInt.mul_inv (norm_natCast_eq_one_of_not_dvd p hn)
  have hmul' : (n : ℤ_[p]) * (((padicNatUnit p hn)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← coe_padicNatUnit p hn, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact mul_left_cancel₀ (isUnit_natCast_of_not_dvd p hn).ne_zero (hmul'.trans hmul.symm)

/-- The `p`-adic inverse operator `θ⁻¹ : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p]⟦X⟧` dividing the `n`-th
coefficient by `n` when `p ∤ n` and annihilating coefficients at multiples of `p`. -/
noncomputable def thetaDerivInv : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p]⟦X⟧ where
  toFun f := PowerSeries.mk fun n => if p ∣ n then 0 else (n : ℤ_[p]).inv * f.coeff n
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> ring
  map_smul' r f := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Coefficient formula for `thetaDerivInv`. -/
@[simp]
theorem coeff_thetaDerivInv (n : ℕ) (f : ℤ_[p]⟦X⟧) :
    (thetaDerivInv p f).coeff n = if p ∣ n then 0 else (n : ℤ_[p]).inv * f.coeff n := by
  unfold thetaDerivInv
  simp [PowerSeries.coeff_mk]

/-- `U_p` annihilates the image of `thetaDerivInv`. -/
@[simp]
theorem atkinU_thetaDerivInv (f : ℤ_[p]⟦X⟧) :
    atkinU ℤ_[p] p (thetaDerivInv p f) = 0 := by
  ext n
  simp

/-- `θ (θ⁻¹ f) = f^{[p]}` on all formal power series over `ℤ_[p]`. -/
theorem thetaDeriv_thetaDerivInv (f : ℤ_[p]⟦X⟧) :
    thetaDeriv ℤ_[p] (thetaDerivInv p f) =
      pDepletion ℤ_[p] p (Fact.out : p.Prime).ne_zero f := by
  ext n
  simp only [coeff_thetaDeriv, coeff_thetaDerivInv, coeff_pDepletion]
  split_ifs with h
  · simp
  · rw [← mul_assoc, PadicInt.mul_inv (norm_natCast_eq_one_of_not_dvd p h), one_mul]

/-- `θ⁻¹ (θ f) = f^{[p]}` on all formal power series over `ℤ_[p]`. -/
theorem thetaDerivInv_thetaDeriv (f : ℤ_[p]⟦X⟧) :
    thetaDerivInv p (thetaDeriv ℤ_[p] f) =
      pDepletion ℤ_[p] p (Fact.out : p.Prime).ne_zero f := by
  ext n
  simp only [coeff_thetaDerivInv, coeff_thetaDeriv, coeff_pDepletion]
  split_ifs with h
  · rfl
  · rw [← mul_assoc, mul_comm (n : ℤ_[p]).inv (n : ℤ_[p]),
      PadicInt.mul_inv (norm_natCast_eq_one_of_not_dvd p h), one_mul]

/-- `θ` restricts to a `ℤ_[p]`-linear automorphism of `ker(U_p)` with inverse `θ⁻¹`. -/
noncomputable def thetaDerivKerEquiv :
    LinearMap.ker (atkinU ℤ_[p] p) ≃ₗ[ℤ_[p]] LinearMap.ker (atkinU ℤ_[p] p) where
  toFun f :=
    ⟨thetaDeriv ℤ_[p] f.1, by
      rw [LinearMap.mem_ker, atkinU_thetaDeriv, LinearMap.mem_ker.mp f.2, map_zero, smul_zero]⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add (thetaDeriv ℤ_[p]) f.1 g.1
  map_smul' r f := by
    apply Subtype.ext
    exact (thetaDeriv ℤ_[p]).toLinearMap.map_smul r f.1
  invFun f :=
    ⟨thetaDerivInv p f.1, by
      rw [LinearMap.mem_ker]
      exact atkinU_thetaDerivInv p f.1⟩
  left_inv f := by
    apply Subtype.ext
    change thetaDerivInv p (thetaDeriv ℤ_[p] f.1) = f.1
    rw [thetaDerivInv_thetaDeriv,
      (pDepletion_eq_self_iff ℤ_[p] p (Fact.out : p.Prime).ne_zero f.1).mpr
        (LinearMap.mem_ker.mp f.2)]
  right_inv f := by
    apply Subtype.ext
    change thetaDeriv ℤ_[p] (thetaDerivInv p f.1) = f.1
    rw [thetaDeriv_thetaDerivInv,
      (pDepletion_eq_self_iff ℤ_[p] p (Fact.out : p.Prime).ne_zero f.1).mpr
        (LinearMap.mem_ker.mp f.2)]

/-- Action of `thetaDerivKerEquiv` on the underlying power series. -/
@[simp]
theorem thetaDerivKerEquiv_apply (f : LinearMap.ker (atkinU ℤ_[p] p)) :
    (thetaDerivKerEquiv p f : ℤ_[p]⟦X⟧) = thetaDeriv ℤ_[p] (f : ℤ_[p]⟦X⟧) := by
  unfold thetaDerivKerEquiv
  rfl

/-- Action of `(thetaDerivKerEquiv p).symm` on the underlying power series. -/
@[simp]
theorem thetaDerivKerEquiv_symm_apply (f : LinearMap.ker (atkinU ℤ_[p] p)) :
    ((thetaDerivKerEquiv p).symm f : ℤ_[p]⟦X⟧) = thetaDerivInv p (f : ℤ_[p]⟦X⟧) := by
  unfold thetaDerivKerEquiv
  rfl

private theorem powerSeries_C_dvd_iff {R : Type u} [CommRing R] (c : R) (f : R⟦X⟧) :
    PowerSeries.C c ∣ f ↔ ∀ n : ℕ, c ∣ f.coeff n := by
  constructor
  · rintro ⟨g, rfl⟩ n
    rw [PowerSeries.coeff_C_mul]
    exact dvd_mul_right c (g.coeff n)
  · intro h
    choose g hg using h
    refine ⟨PowerSeries.mk g, ?_⟩
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hg n]

private theorem padicInt_pow_dvd_nat_pow_totient_sub_one (m n : ℕ) (hn : ¬ p ∣ n) :
    (p : ℤ_[p]) ^ m ∣ (n : ℤ_[p]) ^ Nat.totient (p ^ m) - 1 := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime n (p ^ m) := (hp.coprime_iff_not_dvd.mpr hn).symm.pow_right m
  have hmod : n ^ Nat.totient (p ^ m) ≡ 1 [MOD p ^ m] := Nat.ModEq.pow_totient hcop
  have hz : PadicInt.toZModPow m ((n : ℤ_[p]) ^ Nat.totient (p ^ m) - 1) = 0 := by
    rw [map_sub, map_pow, map_natCast, map_one, ← Nat.cast_pow, sub_eq_zero]
    simpa [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  exact (PadicInt.toZModPow_eq_zero_iff_dvd m _).mp hz

/-- Euler congruence on `ker(U_p)`: for every `m : ℕ` (in particular every `m ≥ 1`) and every
`f ∈ ker(U_p)`, `θ^{φ(p^m)} f ≡ f [MOD p^m]`. -/
theorem thetaDeriv_pow_totient_sub_dvd_pow (m : ℕ) {f : ℤ_[p]⟦X⟧}
    (hf : f ∈ LinearMap.ker (atkinU ℤ_[p] p)) :
    PowerSeries.C ((p : ℤ_[p]) ^ m) ∣
      (thetaDeriv ℤ_[p])^[Nat.totient (p ^ m)] f - f := by
  rw [powerSeries_C_dvd_iff]
  intro n
  rw [map_sub, coeff_thetaDeriv_iterate]
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h
    have hfk : f.coeff (p * k) = 0 := by
      have := congr_arg (PowerSeries.coeff k) (LinearMap.mem_ker.mp hf)
      simpa using this
    rw [hfk, mul_zero, sub_zero]
    exact dvd_zero _
  · have hsub : (n : ℤ_[p]) ^ Nat.totient (p ^ m) * f.coeff n - f.coeff n =
        ((n : ℤ_[p]) ^ Nat.totient (p ^ m) - 1) * f.coeff n := by ring
    rw [hsub]
    exact dvd_mul_of_dvd_left (padicInt_pow_dvd_nat_pow_totient_sub_one p m n h) _

/-- Fermat congruence on `ker(U_p)`: `θ^{p - 1} f ≡ f [MOD p]` for all `f ∈ ker(U_p)`. -/
theorem thetaDeriv_pow_pred_sub_dvd_p {f : ℤ_[p]⟦X⟧}
    (hf : f ∈ LinearMap.ker (atkinU ℤ_[p] p)) :
    PowerSeries.C (p : ℤ_[p]) ∣ (thetaDeriv ℤ_[p])^[p - 1] f - f := by
  have hp : p.Prime := Fact.out
  have h := thetaDeriv_pow_totient_sub_dvd_pow p 1 hf
  simpa [pow_one, Nat.totient_prime hp] using h

end PadicThetaInv

/-! ### Part 3: Principal-Unit Powers, Teichmüller Splitting, and `ℤ_[p]ˣ`-Interpolation -/

section MahlerInterpolation

variable {p : ℕ} [Fact p.Prime]

private theorem padicInt_eq_of_eq_on_nat {f g : ℤ_[p] → ℤ_[p]}
    (hf : Continuous f) (hg : Continuous g)
    (hnat : ∀ n : ℕ, f (n : ℤ_[p]) = g (n : ℤ_[p])) (s : ℤ_[p]) : f s = g s := by
  have h1 : Tendsto (fun N => f ((s.appr N : ℕ) : ℤ_[p])) atTop (𝓝 (f s)) :=
    (hf.tendsto s).comp (PadicInt.tendsto_appr s)
  have h2 : Tendsto (fun N => g ((s.appr N : ℕ) : ℤ_[p])) atTop (𝓝 (g s)) :=
    (hg.tendsto s).comp (PadicInt.tendsto_appr s)
  have heq : (fun N => f ((s.appr N : ℕ) : ℤ_[p])) = fun N => g ((s.appr N : ℕ) : ℤ_[p]) := by
    funext N
    exact hnat (s.appr N)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private theorem padicInt_dvd_pow_iff_norm_le (k : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ k ∣ x ↔ ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

private theorem padicInt_pow_prime_sub_pow_prime_dvd {x y : ℤ_[p]} {k : ℕ}
    (hk : 1 ≤ k) (hxy : (p : ℤ_[p]) ^ k ∣ x - y) :
    (p : ℤ_[p]) ^ (k + 1) ∣ x ^ p - y ^ p := by
  have h1 : (p : ℤ_[p]) ∣ x - y := dvd_trans (dvd_pow_self _ (by omega)) hxy
  have hsum_eq : x ^ p - y ^ p = (x - y) * ∑ j ∈ Finset.range p, x ^ j * y ^ (p - 1 - j) := by
    have h := (geom_sum₂_mul x y p).symm
    rw [mul_comm] at h
    exact h
  have hmod : PadicInt.toZMod (∑ j ∈ Finset.range p, x ^ j * y ^ (p - 1 - j)) = 0 := by
    have hxmod : PadicInt.toZMod x = PadicInt.toZMod y := by
      have h0 := (PadicInt.toZMod_eq_zero_iff_dvd (x - y)).mpr h1
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range p,
        PadicInt.toZMod (x ^ j * y ^ (p - 1 - j)) = (PadicInt.toZMod y) ^ (p - 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [map_mul, map_pow, map_pow, hxmod, ← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  have hdvd_sum : (p : ℤ_[p]) ∣ ∑ j ∈ Finset.range p, x ^ j * y ^ (p - 1 - j) :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mp hmod
  rw [hsum_eq, pow_succ]
  exact mul_dvd_mul hxy hdvd_sum

private theorem padicInt_pow_p_pow_sub_one_dvd {u : ℤ_[p]} (hu : (p : ℤ_[p]) ∣ u - 1) (m : ℕ) :
    (p : ℤ_[p]) ^ (m + 1) ∣ u ^ (p ^ m) - 1 := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    have h := padicInt_pow_prime_sub_pow_prime_dvd (k := m + 1) (by omega) ih
    simpa [pow_succ, pow_mul, one_pow] using h

private theorem tendsto_pow_sub_one_nhds_zero {u : ℤ_[p]} (hu : ‖u - 1‖ < 1) :
    Tendsto (fun j : ℕ => (u - 1) ^ j) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hu

/-- Continuous `p`-adic exponentiation `s ↦ u^s` on `ℤ_[p]` for a principal unit `u`
(`‖u - 1‖ < 1`), defined via its Mahler expansion `∑' j, choose(s, j) (u - 1)^j`. -/
noncomputable def principalUnitPow (u : ℤ_[p]) (_hu : ‖u - 1‖ < 1) : C(ℤ_[p], ℤ_[p]) :=
  PadicInt.mahlerSeries (fun j => (u - 1) ^ j)

/-- Defining equation of `principalUnitPow`. -/
theorem principalUnitPow_def (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) :
    principalUnitPow u hu = PadicInt.mahlerSeries (fun j => (u - 1) ^ j) := by
  unfold principalUnitPow
  rfl

/-- Mahler series expansion of `principalUnitPow`. -/
theorem principalUnitPow_eq_tsum (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) (s : ℤ_[p]) :
    principalUnitPow u hu s = ∑' j : ℕ, mahler j s * (u - 1) ^ j := by
  rw [principalUnitPow_def]
  simpa [smul_eq_mul] using
    PadicInt.mahlerSeries_apply (tendsto_pow_sub_one_nhds_zero hu) s

/-- On natural numbers `n : ℕ`, `principalUnitPow u hu n = u ^ n`. -/
@[simp]
theorem principalUnitPow_nat (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) (n : ℕ) :
    principalUnitPow u hu (n : ℤ_[p]) = u ^ n := by
  rw [principalUnitPow_def,
    PadicInt.mahlerSeries_apply_nat (tendsto_pow_sub_one_nhds_zero hu) le_rfl]
  have hbin := add_pow (u - 1) 1 n
  simp only [sub_add_cancel, one_pow, mul_one] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, mul_comm]

/-- At `s = 0`, `principalUnitPow u hu 0 = 1`. -/
@[simp]
theorem principalUnitPow_zero (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) :
    principalUnitPow u hu 0 = 1 := by
  simpa using principalUnitPow_nat u hu 0

/-- Additivity `u^{s + t} = u^s * u^t` for `principalUnitPow`. -/
theorem principalUnitPow_add (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) (s t : ℤ_[p]) :
    principalUnitPow u hu (s + t) =
      principalUnitPow u hu s * principalUnitPow u hu t := by
  have hnat_left : ∀ (m : ℕ) (t : ℤ_[p]),
      principalUnitPow u hu ((m : ℤ_[p]) + t) =
        principalUnitPow u hu (m : ℤ_[p]) * principalUnitPow u hu t := by
    intro m
    refine padicInt_eq_of_eq_on_nat
      ((principalUnitPow u hu).continuous.comp (continuous_const.add continuous_id))
      (continuous_const.mul (principalUnitPow u hu).continuous) ?_
    intro n
    rw [← Nat.cast_add, principalUnitPow_nat, principalUnitPow_nat, principalUnitPow_nat, pow_add]
  refine padicInt_eq_of_eq_on_nat
    ((principalUnitPow u hu).continuous.comp (continuous_id.add continuous_const))
    ((principalUnitPow u hu).continuous.mul continuous_const) ?_ s
  intro m
  exact hnat_left m t

/-- Multiplicative inverse property `u^{-s} * u^s = 1` for `principalUnitPow`. -/
theorem principalUnitPow_neg (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) (s : ℤ_[p]) :
    principalUnitPow u hu (-s) * principalUnitPow u hu s = 1 := by
  rw [← principalUnitPow_add, neg_add_cancel, principalUnitPow_zero]

/-- Scaling exponent by a natural number: `u^{k s} = (u^k)^s`. -/
theorem principalUnitPow_mul_nat (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) (k : ℕ)
    (huk : ‖u ^ k - 1‖ < 1) (s : ℤ_[p]) :
    principalUnitPow u hu ((k : ℤ_[p]) * s) = principalUnitPow (u ^ k) huk s := by
  refine padicInt_eq_of_eq_on_nat
    ((principalUnitPow u hu).continuous.comp (continuous_const.mul continuous_id))
    (principalUnitPow (u ^ k) huk).continuous ?_ s
  intro n
  change principalUnitPow u hu ((k : ℤ_[p]) * (n : ℤ_[p])) =
    principalUnitPow (u ^ k) huk (n : ℤ_[p])
  rw [← Nat.cast_mul, principalUnitPow_nat, principalUnitPow_nat, pow_mul]

/-- Multiplicativity in the base: `(u * v)^s = u^s * v^s`. -/
theorem principalUnitPow_mul_base {u v : ℤ_[p]} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1)
    (huv : ‖u * v - 1‖ < 1) (s : ℤ_[p]) :
    principalUnitPow (u * v) huv s =
      principalUnitPow u hu s * principalUnitPow v hv s := by
  refine padicInt_eq_of_eq_on_nat
    (principalUnitPow (u * v) huv).continuous
    ((principalUnitPow u hu).continuous.mul (principalUnitPow v hv).continuous) ?_ s
  intro n
  change principalUnitPow (u * v) huv (n : ℤ_[p]) =
    principalUnitPow u hu (n : ℤ_[p]) * principalUnitPow v hv (n : ℤ_[p])
  rw [principalUnitPow_nat, principalUnitPow_nat, principalUnitPow_nat, mul_pow]

/-- If `p^k ∣ u - 1`, then `p^k ∣ u^s - 1` for every `s : ℤ_[p]`. -/
theorem principalUnitPow_sub_one_dvd {u : ℤ_[p]} (hu : ‖u - 1‖ < 1) {k : ℕ}
    (hk : (p : ℤ_[p]) ^ k ∣ u - 1) (s : ℤ_[p]) :
    (p : ℤ_[p]) ^ k ∣ principalUnitPow u hu s - 1 := by
  rw [padicInt_dvd_pow_iff_norm_le]
  have htend : Tendsto (fun N => ‖principalUnitPow u hu ((s.appr N : ℕ) : ℤ_[p]) - 1‖)
      atTop (𝓝 ‖principalUnitPow u hu s - 1‖) := by
    have hc : Continuous fun t : ℤ_[p] => ‖principalUnitPow u hu t - 1‖ :=
      ((principalUnitPow u hu).continuous.sub continuous_const).norm
    exact (hc.tendsto s).comp (PadicInt.tendsto_appr s)
  refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
  rw [principalUnitPow_nat, ← padicInt_dvd_pow_iff_norm_le]
  have hgeom : u ^ s.appr N - 1 = (u - 1) * ∑ j ∈ Finset.range (s.appr N), u ^ j := by
    have h := (geom_sum_mul u (s.appr N)).symm
    rw [mul_comm] at h
    exact h
  rw [hgeom]
  exact dvd_mul_of_dvd_left hk _

/-- Congruence modulus for `principalUnitPow`: if `p^m ∣ s₁ - s₂`, then
`p^{m + 1} ∣ u^{s₁} - u^{s₂}`. -/
theorem principalUnitPow_congr_mod_pow (u : ℤ_[p]) (hu : ‖u - 1‖ < 1)
    {m : ℕ} {s₁ s₂ : ℤ_[p]} (hs : (p : ℤ_[p]) ^ m ∣ s₁ - s₂) :
    (p : ℤ_[p]) ^ (m + 1) ∣ principalUnitPow u hu s₁ - principalUnitPow u hu s₂ := by
  obtain ⟨t, ht⟩ := hs
  have hs1 : s₁ = s₂ + (p : ℤ_[p]) ^ m * t := by
    calc s₁ = s₂ + (s₁ - s₂) := by ring
      _ = s₂ + (p : ℤ_[p]) ^ m * t := by rw [ht]
  have hp_dvd : (p : ℤ_[p]) ∣ u - 1 := (PadicInt.norm_lt_one_iff_dvd _).mp hu
  have hup_dvd : (p : ℤ_[p]) ^ (m + 1) ∣ u ^ (p ^ m) - 1 :=
    padicInt_pow_p_pow_sub_one_dvd hp_dvd m
  have hup_lt : ‖u ^ (p ^ m) - 1‖ < 1 := by
    have hle := (padicInt_dvd_pow_iff_norm_le (m + 1) _).mp hup_dvd
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hpow_lt : (p : ℝ) ^ (-(↑(m + 1) : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (Nat.succ_ne_zero m))
    exact lt_of_le_of_lt hle hpow_lt
  rw [hs1, principalUnitPow_add]
  have hfactor : principalUnitPow u hu s₂ * principalUnitPow u hu ((p : ℤ_[p]) ^ m * t) -
      principalUnitPow u hu s₂ =
      principalUnitPow u hu s₂ * (principalUnitPow u hu (((p ^ m : ℕ) : ℤ_[p]) * t) - 1) := by
    push_cast
    ring
  rw [hfactor, principalUnitPow_mul_nat u hu (p ^ m) hup_lt t]
  exact dvd_mul_of_dvd_right (principalUnitPow_sub_one_dvd hup_lt hup_dvd t) _

/-! #### Teichmüller Splitting on `ℤ_[p]ˣ` -/

private theorem padicInt_pow_prime_sub_self_dvd (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ^ p - x := by
  rw [← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_pow, ZMod.pow_card, sub_self]

private theorem padicInt_pow_p_iter_cauchy (u : ℤ_[p]) :
    CauchySeq (fun k : ℕ => u ^ (p ^ k)) := by
  have hstep : ∀ k : ℕ, (p : ℤ_[p]) ^ (k + 1) ∣ u ^ (p ^ (k + 1)) - u ^ (p ^ k) := by
    intro k
    induction k with
    | zero =>
      simpa using padicInt_pow_prime_sub_self_dvd u
    | succ k ih =>
      have h := padicInt_pow_prime_sub_pow_prime_dvd (k := k + 1) (by omega) ih
      simpa [pow_succ, pow_mul] using h
  refine cauchySeq_of_le_geometric (p : ℝ)⁻¹ 1 ?_ ?_
  · have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact inv_lt_one_of_one_lt₀ hp1
  · intro k
    rw [dist_eq_norm, norm_sub_rev, one_mul]
    have hle := (padicInt_dvd_pow_iff_norm_le (k + 1) _).mp (hstep k)
    have hpow : (p : ℝ) ^ (-(↑(k + 1) : ℤ)) ≤ ((p : ℝ)⁻¹) ^ k := by
      rw [zpow_neg, zpow_natCast, inv_pow, pow_succ]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
      have hpos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
      exact inv_anti₀ hpos (le_mul_of_one_le_right hpos.le hp1)
    exact hle.trans hpow

private noncomputable def teichmullerVal (u : ℤ_[p]) : ℤ_[p] :=
  limUnder atTop (fun k : ℕ => u ^ (p ^ k))

private theorem tendsto_teichmullerVal (u : ℤ_[p]) :
    Tendsto (fun k : ℕ => u ^ (p ^ k)) atTop (𝓝 (teichmullerVal u)) :=
  (padicInt_pow_p_iter_cauchy u).tendsto_limUnder

private theorem teichmullerVal_mul (u v : ℤ_[p]) :
    teichmullerVal (u * v) = teichmullerVal u * teichmullerVal v := by
  have h1 : Tendsto (fun k : ℕ => (u * v) ^ (p ^ k)) atTop (𝓝 (teichmullerVal (u * v))) :=
    tendsto_teichmullerVal (u * v)
  have h2 : Tendsto (fun k : ℕ => u ^ (p ^ k) * v ^ (p ^ k)) atTop
      (𝓝 (teichmullerVal u * teichmullerVal v)) :=
    (tendsto_teichmullerVal u).mul (tendsto_teichmullerVal v)
  have heq : (fun k : ℕ => (u * v) ^ (p ^ k)) = fun k : ℕ => u ^ (p ^ k) * v ^ (p ^ k) := by
    funext k
    exact mul_pow u v (p ^ k)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private theorem teichmullerVal_one : teichmullerVal (p := p) (1 : ℤ_[p]) = 1 := by
  have h1 := tendsto_teichmullerVal (p := p) (1 : ℤ_[p])
  simp only [one_pow] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private theorem teichmullerVal_pow_prime (u : ℤ_[p]) :
    (teichmullerVal u) ^ p = teichmullerVal u := by
  have h1 : Tendsto (fun k : ℕ => (u ^ (p ^ k)) ^ p) atTop (𝓝 ((teichmullerVal u) ^ p)) :=
    ((continuous_pow p).tendsto _).comp (tendsto_teichmullerVal u)
  have h2 : Tendsto (fun k : ℕ => u ^ (p ^ (k + 1))) atTop (𝓝 (teichmullerVal u)) :=
    (tendsto_teichmullerVal u).comp (tendsto_add_atTop_nat 1)
  have heq : (fun k : ℕ => (u ^ (p ^ k)) ^ p) = fun k : ℕ => u ^ (p ^ (k + 1)) := by
    funext k
    rw [← pow_mul, ← pow_succ]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private theorem norm_teichmullerVal_sub_le (u : ℤ_[p]) :
    ‖teichmullerVal u - u‖ ≤ (p : ℝ)⁻¹ := by
  have hstep : ∀ k : ℕ, (p : ℤ_[p]) ∣ u ^ (p ^ k) - u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (p : ℤ_[p]) ∣ u ^ (p ^ (k + 1)) - u ^ (p ^ k) := by
        rw [pow_succ, pow_mul]
        exact padicInt_pow_prime_sub_self_dvd (u ^ (p ^ k))
      have hsum : (u ^ (p ^ (k + 1)) - u ^ (p ^ k)) + (u ^ (p ^ k) - u) =
          u ^ (p ^ (k + 1)) - u := by ring
      rw [← hsum]
      exact dvd_add h1 ih
  have htend : Tendsto (fun k : ℕ => ‖u ^ (p ^ k) - u‖) atTop (𝓝 ‖teichmullerVal u - u‖) :=
    ((tendsto_teichmullerVal u).sub tendsto_const_nhds).norm
  refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
  have hle := (padicInt_dvd_pow_iff_norm_le 1 _).mp (by simpa [pow_one] using hstep k)
  simpa using hle

private theorem norm_teichmullerVal_eq_one (u : ℤ_[p]ˣ) :
    ‖teichmullerVal (u : ℤ_[p])‖ = 1 := by
  have hu1 : ‖(u : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
  have hlt : ‖teichmullerVal (u : ℤ_[p]) - (u : ℤ_[p])‖ < ‖(u : ℤ_[p])‖ := by
    rw [hu1]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact (norm_teichmullerVal_sub_le (u : ℤ_[p])).trans_lt (inv_lt_one_of_one_lt₀ hp1)
  have heq : teichmullerVal (u : ℤ_[p]) =
      (teichmullerVal (u : ℤ_[p]) - (u : ℤ_[p])) + (u : ℤ_[p]) := by ring
  rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, hu1]

/-- Lift of `principalUnitPow` to a unit in `ℤ_[p]ˣ`. -/
noncomputable def principalUnitPowUnit (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) (s : ℤ_[p]) : ℤ_[p]ˣ where
  val := principalUnitPow u hu s
  inv := principalUnitPow u hu (-s)
  val_inv := by rw [mul_comm]; exact principalUnitPow_neg u hu s
  inv_val := principalUnitPow_neg u hu s

/-- Coercion of `principalUnitPowUnit` to `ℤ_[p]`. -/
@[simp]
theorem coe_principalUnitPowUnit (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) (s : ℤ_[p]) :
    (principalUnitPowUnit u hu s : ℤ_[p]) = principalUnitPow u hu s := by
  unfold principalUnitPowUnit
  rfl

end MahlerInterpolation

section TeichmullerAndInterp

variable (p : ℕ) [Fact p.Prime]

/-- The Teichmüller representative homomorphism `ω : ℤ_[p]ˣ →* ℤ_[p]ˣ`, defined by
`ω(u) = lim_{k → ∞} u^{p^k}`. -/
noncomputable def teichmullerRep : ℤ_[p]ˣ →* ℤ_[p]ˣ where
  toFun u := (PadicInt.isUnit_iff.mpr (norm_teichmullerVal_eq_one u)).unit
  map_one' := by
    apply Units.ext
    exact teichmullerVal_one (p := p)
  map_mul' u v := by
    apply Units.ext
    exact teichmullerVal_mul (u : ℤ_[p]) (v : ℤ_[p])

/-- Coercion of `teichmullerRep p u` to `ℤ_[p]` is the limit `lim_{k → ∞} u^{p^k}`. -/
theorem tendsto_teichmullerRep (u : ℤ_[p]ˣ) :
    Tendsto (fun k : ℕ => (u : ℤ_[p]) ^ (p ^ k)) atTop
      (𝓝 ((teichmullerRep p u : ℤ_[p]ˣ) : ℤ_[p])) :=
  tendsto_teichmullerVal (u : ℤ_[p])

/-- Every Teichmüller representative is a `(p - 1)`-st root of unity in `ℤ_[p]ˣ`. -/
@[simp]
theorem teichmullerRep_pow_pred (u : ℤ_[p]ˣ) :
    (teichmullerRep p u) ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have hmul : (teichmullerRep p u) ^ (p - 1) * teichmullerRep p u = 1 * teichmullerRep p u := by
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact teichmullerVal_pow_prime (u : ℤ_[p])
  exact mul_right_cancel hmul

/-- The Teichmüller representative is congruent to `u` modulo `p`: `‖ω(u) - u‖ < 1`. -/
theorem norm_teichmullerRep_sub_lt_one (u : ℤ_[p]ˣ) :
    ‖((teichmullerRep p u : ℤ_[p]ˣ) : ℤ_[p]) - (u : ℤ_[p])‖ < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (norm_teichmullerVal_sub_le (u : ℤ_[p])).trans_lt (inv_lt_one_of_one_lt₀ hp1)

/-- The principal-unit component `⟨u⟩ = u * ω(u)⁻¹` lies in `1 + p ℤ_[p]`, i.e.,
`‖⟨u⟩ - 1‖ < 1`. -/
theorem norm_principalPart_sub_one_lt_one (u : ℤ_[p]ˣ) :
    ‖((u * (teichmullerRep p u)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ < 1 := by
  have hrew : ((u * (teichmullerRep p u)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
      ((u : ℤ_[p]) - ((teichmullerRep p u : ℤ_[p]ˣ) : ℤ_[p])) *
        (((teichmullerRep p u)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [sub_mul, Units.val_mul, Units.mul_inv]
  rw [hrew, norm_mul, PadicInt.isUnit_iff.mp (teichmullerRep p u)⁻¹.isUnit, mul_one,
    norm_sub_rev]
  exact norm_teichmullerRep_sub_lt_one p u

private theorem teichmullerRep_pow_mod (u : ℤ_[p]ˣ) (a : ℕ) :
    (teichmullerRep p u) ^ (a % (p - 1)) = (teichmullerRep p u) ^ a := by
  have hdiv : a = (p - 1) * (a / (p - 1)) + a % (p - 1) := (Nat.div_add_mod a (p - 1)).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, teichmullerRep_pow_pred, one_pow, one_mul]

/-- The `p`-adic weight character `χ_{s, i} : ℤ_[p]ˣ →* ℤ_[p]ˣ` sending
`u ↦ ω(u)^i * ⟨u⟩^s` for `(s, i) ∈ ℤ_[p] × ZMod (p - 1)`. -/
noncomputable def padicWeightChar (s : ℤ_[p]) (i : ZMod (p - 1)) :
    ℤ_[p]ˣ →* ℤ_[p]ˣ where
  toFun u :=
    (teichmullerRep p u) ^ i.val *
      principalUnitPowUnit ((u * (teichmullerRep p u)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
        (norm_principalPart_sub_one_lt_one p u) s
  map_one' := by
    apply Units.ext
    simp only [map_one, one_pow, inv_one, mul_one, Units.val_one, coe_principalUnitPowUnit,
      one_mul]
    refine padicInt_eq_of_eq_on_nat (principalUnitPow (1 : ℤ_[p]) _).continuous continuous_const
      ?_ s
    intro n
    rw [principalUnitPow_nat, one_pow]
  map_mul' u v := by
    apply Units.ext
    set pu := ((u * (teichmullerRep p u)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    set pv := ((v * (teichmullerRep p v)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    set puv := ((u * v * (teichmullerRep p (u * v))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    have hprinc : puv = pu * pv := by
      dsimp only [puv, pu, pv]
      rw [← Units.val_mul]
      congr 1
      rw [map_mul, mul_inv, mul_assoc, mul_left_comm v, ← mul_assoc]
    have hpow := principalUnitPow_mul_base
      (norm_principalPart_sub_one_lt_one p u)
      (norm_principalPart_sub_one_lt_one p v)
      (by rw [← hprinc]; exact norm_principalPart_sub_one_lt_one p (u * v)) s
    change (((teichmullerRep p (u * v)) ^ i.val : ℤ_[p]ˣ) : ℤ_[p]) *
        principalUnitPow puv (norm_principalPart_sub_one_lt_one p (u * v)) s =
      ((((teichmullerRep p u) ^ i.val : ℤ_[p]ˣ) : ℤ_[p]) *
          principalUnitPow pu (norm_principalPart_sub_one_lt_one p u) s) *
      ((((teichmullerRep p v) ^ i.val : ℤ_[p]ˣ) : ℤ_[p]) *
          principalUnitPow pv (norm_principalPart_sub_one_lt_one p v) s)
    rw [show principalUnitPow puv (norm_principalPart_sub_one_lt_one p (u * v)) s =
        principalUnitPow pu (norm_principalPart_sub_one_lt_one p u) s *
        principalUnitPow pv (norm_principalPart_sub_one_lt_one p v) s by
      simpa only [hprinc] using hpow]
    rw [map_mul, mul_pow, Units.val_mul]
    ring

/-- Explicit formula for `padicWeightChar` coerced to `ℤ_[p]`. -/
theorem coe_padicWeightChar (s : ℤ_[p]) (i : ZMod (p - 1)) (u : ℤ_[p]ˣ) :
    (padicWeightChar p s i u : ℤ_[p]) =
      (((teichmullerRep p u) ^ i.val : ℤ_[p]ˣ) : ℤ_[p]) *
        principalUnitPow ((u * (teichmullerRep p u)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
          (norm_principalPart_sub_one_lt_one p u) s := by
  unfold padicWeightChar
  simp

/-- At `(0, 0)`, `padicWeightChar` is the trivial character. -/
@[simp]
theorem padicWeightChar_zero (u : ℤ_[p]ˣ) :
    padicWeightChar p 0 0 u = 1 := by
  apply Units.ext
  rw [coe_padicWeightChar, ZMod.val_zero, pow_zero, Units.val_one, one_mul, principalUnitPow_zero]

/-- Additivity of `padicWeightChar` in the weight `(s, i)`. -/
theorem padicWeightChar_add (s₁ s₂ : ℤ_[p]) (i₁ i₂ : ZMod (p - 1))
    (u : ℤ_[p]ˣ) :
    padicWeightChar p (s₁ + s₂) (i₁ + i₂) u =
      padicWeightChar p s₁ i₁ u * padicWeightChar p s₂ i₂ u := by
  have hp : p.Prime := Fact.out
  have hne : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  apply Units.ext
  rw [Units.val_mul, coe_padicWeightChar, coe_padicWeightChar, coe_padicWeightChar,
    principalUnitPow_add]
  have hteich : (teichmullerRep p u) ^ (i₁ + i₂).val =
      (teichmullerRep p u) ^ i₁.val * (teichmullerRep p u) ^ i₂.val := by
    rw [ZMod.val_add, teichmullerRep_pow_mod, pow_add]
  rw [hteich, Units.val_mul]
  ring

/-- At a classical weight `(k, k mod (p - 1))`, `padicWeightChar` is `u ↦ u^k`. -/
@[simp]
theorem padicWeightChar_nat (k : ℕ) (u : ℤ_[p]ˣ) :
    padicWeightChar p (k : ℤ_[p]) (k : ZMod (p - 1)) u = u ^ k := by
  have hp : p.Prime := Fact.out
  have hne : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  apply Units.ext
  rw [coe_padicWeightChar, ZMod.val_natCast, teichmullerRep_pow_mod, principalUnitPow_nat]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_comm (teichmullerRep p u),
    mul_assoc, inv_mul_cancel, mul_one]

/-- At `(-1, -1)`, `padicWeightChar` is inversion `u ↦ u⁻¹`. -/
@[simp]
theorem padicWeightChar_neg_one (u : ℤ_[p]ˣ) :
    padicWeightChar p (-1) (-1) u = u⁻¹ := by
  have h1 : padicWeightChar p (-1) (-1) u * padicWeightChar p 1 1 u = 1 := by
    rw [← padicWeightChar_add, neg_add_cancel, neg_add_cancel, padicWeightChar_zero]
  have h2 : padicWeightChar p 1 1 u = u := by
    simpa using padicWeightChar_nat p 1 u
  rw [h2] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-! #### Character Twists and Continuous `θ^s`-Interpolation on `ℤ_[p]⟦X⟧` -/

/-- Character twist of a formal power series over `ℤ_[p]`: multiplies the `n`-th coefficient
by `χ(n)` for `p ∤ n` and sets coefficients at multiples of `p` to `0`. -/
noncomputable def thetaTwist (χ : ℤ_[p]ˣ → ℤ_[p]) :
    ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p]⟦X⟧ where
  toFun f := PowerSeries.mk fun n => if h : p ∣ n then 0 else χ (padicNatUnit p h) * f.coeff n
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> ring
  map_smul' r f := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Coefficient formula for `thetaTwist`. -/
@[simp]
theorem coeff_thetaTwist (χ : ℤ_[p]ˣ → ℤ_[p]) (n : ℕ) (f : ℤ_[p]⟦X⟧) :
    (thetaTwist p χ f).coeff n =
      if h : p ∣ n then 0 else χ (padicNatUnit p h) * f.coeff n := by
  unfold thetaTwist
  simp [PowerSeries.coeff_mk]

/-- Continuous `p`-adic interpolation `θ^{s, i}` of iterated `θ` at weight
`(s, i) ∈ ℤ_[p] × ZMod (p - 1)`. -/
noncomputable def thetaInterp (s : ℤ_[p]) (i : ZMod (p - 1)) :
    ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  thetaTwist p fun u => (padicWeightChar p s i u : ℤ_[p])

/-- Defining equation of `thetaInterp`. -/
theorem thetaInterp_def (s : ℤ_[p]) (i : ZMod (p - 1)) :
    thetaInterp p s i = thetaTwist p fun u => (padicWeightChar p s i u : ℤ_[p]) := by
  unfold thetaInterp
  rfl

/-- Coefficient formula for `thetaInterp`. -/
@[simp]
theorem coeff_thetaInterp (s : ℤ_[p]) (i : ZMod (p - 1)) (n : ℕ)
    (f : ℤ_[p]⟦X⟧) :
    (thetaInterp p s i f).coeff n =
      if h : p ∣ n then 0 else (padicWeightChar p s i (padicNatUnit p h) : ℤ_[p]) * f.coeff n := by
  rw [thetaInterp_def, coeff_thetaTwist]

/-- Restriction of `thetaInterp` to unit `p`-adic exponents `s ∈ ℤ_[p]ˣ`. -/
noncomputable def thetaUnitInterp (s : ℤ_[p]ˣ) (i : ZMod (p - 1)) :
    ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  thetaInterp p (s : ℤ_[p]) i

/-- Defining equation of `thetaUnitInterp`. -/
theorem thetaUnitInterp_def (s : ℤ_[p]ˣ) (i : ZMod (p - 1)) :
    thetaUnitInterp p s i = thetaInterp p (s : ℤ_[p]) i := by
  unfold thetaUnitInterp
  rfl

/-- `thetaInterp` always lands in `ker(U_p)`. -/
@[simp]
theorem atkinU_thetaInterp (s : ℤ_[p]) (i : ZMod (p - 1)) (f : ℤ_[p]⟦X⟧) :
    atkinU ℤ_[p] p (thetaInterp p s i f) = 0 := by
  ext n
  simp

/-- At `(0, 0)`, `thetaInterp` equals `p`-depletion. -/
theorem thetaInterp_zero (f : ℤ_[p]⟦X⟧) :
    thetaInterp p 0 0 f = pDepletion ℤ_[p] p (Fact.out : p.Prime).ne_zero f := by
  ext n
  simp

/-- At a classical weight `(k, k mod (p - 1))`, `thetaInterp` agrees with `θ^k ∘ pDepletion`. -/
theorem thetaInterp_nat (k : ℕ) (f : ℤ_[p]⟦X⟧) :
    thetaInterp p (k : ℤ_[p]) (k : ZMod (p - 1)) f =
      (thetaDeriv ℤ_[p])^[k] (pDepletion ℤ_[p] p (Fact.out : p.Prime).ne_zero f) := by
  ext n
  simp only [coeff_thetaInterp, coeff_thetaDeriv_iterate, coeff_pDepletion]
  split_ifs with h
  · ring
  · rw [padicWeightChar_nat, Units.val_pow_eq_pow_val, coe_padicNatUnit]

/-- At `(-1, -1)`, `thetaInterp` agrees with `θ⁻¹`. -/
theorem thetaInterp_neg_one (f : ℤ_[p]⟦X⟧) :
    thetaInterp p (-1) (-1) f = thetaDerivInv p f := by
  ext n
  simp only [coeff_thetaInterp, coeff_thetaDerivInv]
  split_ifs with h
  · rfl
  · rw [padicWeightChar_neg_one, coe_inv_padicNatUnit]

/-- Semigroup law `θ^{s₁ + s₂, i₁ + i₂} = θ^{s₁, i₁} ∘ θ^{s₂, i₂}`. -/
theorem thetaInterp_add (s₁ s₂ : ℤ_[p]) (i₁ i₂ : ZMod (p - 1))
    (f : ℤ_[p]⟦X⟧) :
    thetaInterp p (s₁ + s₂) (i₁ + i₂) f = thetaInterp p s₁ i₁ (thetaInterp p s₂ i₂ f) := by
  ext n
  simp only [coeff_thetaInterp]
  split_ifs with h
  · rfl
  · rw [padicWeightChar_add, Units.val_mul, mul_assoc]

/-- Coefficientwise continuity of `s ↦ (θ^{s, i} f)_n` on `ℤ_[p]`. -/
theorem continuous_coeff_thetaInterp (i : ZMod (p - 1))
    (f : ℤ_[p]⟦X⟧) (n : ℕ) :
    Continuous fun s : ℤ_[p] => (thetaInterp p s i f).coeff n := by
  by_cases h : p ∣ n
  · have heq : (fun s : ℤ_[p] => (thetaInterp p s i f).coeff n) = fun _ => 0 := by
      ext s
      simp [h]
    rw [heq]
    exact continuous_const
  · have heq : (fun s : ℤ_[p] => (thetaInterp p s i f).coeff n) = fun s =>
        (((teichmullerRep p (padicNatUnit p h)) ^ i.val : ℤ_[p]ˣ) : ℤ_[p]) *
          principalUnitPow
            (((padicNatUnit p h * (teichmullerRep p (padicNatUnit p h))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
            (norm_principalPart_sub_one_lt_one p (padicNatUnit p h)) s * f.coeff n := by
      ext s
      simp [h, coe_padicWeightChar]
    rw [heq]
    exact (continuous_const.mul (principalUnitPow _ _).continuous).mul continuous_const

/-- Coefficientwise continuity of `s ↦ (θ^{s, i} f)_n` on `ℤ_[p]ˣ`. -/
theorem continuous_coeff_thetaUnitInterp (i : ZMod (p - 1))
    (f : ℤ_[p]⟦X⟧) (n : ℕ) :
    Continuous fun s : ℤ_[p]ˣ => (thetaUnitInterp p s i f).coeff n := by
  have heq : (fun s : ℤ_[p]ˣ => (thetaUnitInterp p s i f).coeff n) =
      (fun s : ℤ_[p] => (thetaInterp p s i f).coeff n) ∘ (fun s : ℤ_[p]ˣ => (s : ℤ_[p])) := by
    ext s
    rw [thetaUnitInterp_def]
    rfl
  rw [heq]
  exact (continuous_coeff_thetaInterp p i f n).comp Units.continuous_val

/-- Mahler series formula for the `n`-th coefficient (`p ∤ n`) of `θ^{s, i} f`. -/
theorem coeff_thetaInterp_mahler (s : ℤ_[p]) (i : ZMod (p - 1))
    (f : ℤ_[p]⟦X⟧) {n : ℕ} (hn : ¬ p ∣ n) :
    (thetaInterp p s i f).coeff n =
      (((teichmullerRep p (padicNatUnit p hn)) ^ i.val : ℤ_[p]ˣ) : ℤ_[p]) *
        (∑' j : ℕ, mahler j s *
          (((padicNatUnit p hn * (teichmullerRep p (padicNatUnit p hn))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) -
            1) ^ j) *
        f.coeff n := by
  simp only [coeff_thetaInterp, hn, ↓reduceDIte, coe_padicWeightChar, principalUnitPow_eq_tsum]

/-- Congruence in the `p`-adic weight: if `p^m ∣ s₁ - s₂`, then
`p^{m + 1} ∣ θ^{s₁, i} f - θ^{s₂, i} f` in `ℤ_[p]⟦X⟧`. -/
theorem thetaInterp_congr_mod_pow (i : ZMod (p - 1)) (f : ℤ_[p]⟦X⟧)
    {m : ℕ} {s₁ s₂ : ℤ_[p]} (hs : (p : ℤ_[p]) ^ m ∣ s₁ - s₂) :
    PowerSeries.C ((p : ℤ_[p]) ^ (m + 1)) ∣
      thetaInterp p s₁ i f - thetaInterp p s₂ i f := by
  rw [powerSeries_C_dvd_iff]
  intro n
  rw [map_sub, coeff_thetaInterp, coeff_thetaInterp]
  by_cases h : p ∣ n
  · simp [h]
  · simp only [h, ↓reduceDIte, coe_padicWeightChar]
    set u := padicNatUnit p h
    set ω := (((teichmullerRep p u) ^ i.val : ℤ_[p]ˣ) : ℤ_[p])
    set v := ((u * (teichmullerRep p u)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    have hv := norm_principalPart_sub_one_lt_one p u
    have hrew : ω * principalUnitPow v hv s₁ * f.coeff n -
        ω * principalUnitPow v hv s₂ * f.coeff n =
        (ω * f.coeff n) * (principalUnitPow v hv s₁ - principalUnitPow v hv s₂) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_right (principalUnitPow_congr_mod_pow v hv hs) _

end TeichmullerAndInterp

/-! ### Part 4: Non-Degenerate Witnesses -/

section Witnesses

variable (p : ℕ) [Fact p.Prime]

/-- The `p`-depleted geometric series `∑_{p ∤ n} q^n ∈ ℤ_[p]⟦X⟧`. -/
noncomputable def depletedGeomSeries : ℤ_[p]⟦X⟧ :=
  pDepletion ℤ_[p] p (Fact.out : p.Prime).ne_zero (PowerSeries.mk fun n => if n = 0 then 0 else 1)

/-- Coefficient formula for `depletedGeomSeries`. -/
@[simp]
theorem coeff_depletedGeomSeries (n : ℕ) :
    (depletedGeomSeries p).coeff n = if p ∣ n then 0 else 1 := by
  unfold depletedGeomSeries
  rw [coeff_pDepletion, PowerSeries.coeff_mk]
  by_cases h : p ∣ n
  · simp [h]
  · have hn0 : n ≠ 0 := fun h0 => h (h0 ▸ dvd_zero p)
    simp [h, hn0]

/-- The `p`-depleted geometric series is nonzero. -/
theorem depletedGeomSeries_ne_zero : depletedGeomSeries p ≠ 0 := by
  intro h
  have h1 := congr_arg (PowerSeries.coeff 1) h
  have hp1 : ¬ p ∣ 1 := (Fact.out : p.Prime).not_dvd_one
  simp [hp1] at h1

/-- `U_p` annihilates `depletedGeomSeries`. -/
@[simp]
theorem atkinU_depletedGeomSeries : atkinU ℤ_[p] p (depletedGeomSeries p) = 0 := by
  unfold depletedGeomSeries
  exact atkinU_pDepletion ℤ_[p] p (Fact.out : p.Prime).ne_zero _

/-- Fermat congruence `θ^{p - 1} f_0 ≡ f_0 [MOD p]` on `depletedGeomSeries`. -/
theorem thetaDeriv_pow_pred_depletedGeomSeries_congr :
    PowerSeries.C (p : ℤ_[p]) ∣
      (thetaDeriv ℤ_[p])^[p - 1] (depletedGeomSeries p) - depletedGeomSeries p :=
  thetaDeriv_pow_pred_sub_dvd_p p (LinearMap.mem_ker.mpr (atkinU_depletedGeomSeries p))

/-- Nontriviality of the Fermat congruence: for `p ≥ 3`, `θ^{p - 1} f_0 ≠ f_0`. -/
theorem thetaDeriv_pow_pred_depletedGeomSeries_ne (hp3 : 3 ≤ p) :
    (thetaDeriv ℤ_[p])^[p - 1] (depletedGeomSeries p) ≠ depletedGeomSeries p := by
  intro heq
  have h2 := congr_arg (PowerSeries.coeff 2) heq
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simp only [coeff_thetaDeriv_iterate, coeff_depletedGeomSeries, hp2, ↓reduceIte, mul_one] at h2
  have hcast : (((2 ^ (p - 1) : ℕ) : ℤ_[p])) = ((1 : ℕ) : ℤ_[p]) := by
    simpa using h2
  have hnat : 2 ^ (p - 1) = 1 := Nat.cast_injective hcast
  have hge : 2 ^ 2 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Right-inverse witness `θ (θ⁻¹ f_0) = f_0` on `depletedGeomSeries`. -/
theorem thetaDeriv_thetaDerivInv_depletedGeomSeries :
    thetaDeriv ℤ_[p] (thetaDerivInv p (depletedGeomSeries p)) = depletedGeomSeries p := by
  rw [thetaDeriv_thetaDerivInv]
  exact (pDepletion_eq_self_iff ℤ_[p] p (Fact.out : p.Prime).ne_zero _).mpr
    (atkinU_depletedGeomSeries p)

/-- Left-inverse witness `θ⁻¹ (θ f_0) = f_0` on `depletedGeomSeries`. -/
theorem thetaDerivInv_thetaDeriv_depletedGeomSeries :
    thetaDerivInv p (thetaDeriv ℤ_[p] (depletedGeomSeries p)) = depletedGeomSeries p := by
  rw [thetaDerivInv_thetaDeriv]
  exact (pDepletion_eq_self_iff ℤ_[p] p (Fact.out : p.Prime).ne_zero _).mpr
    (atkinU_depletedGeomSeries p)

/-- Interpolation witness at `(-1, -1)` on `depletedGeomSeries`. -/
theorem thetaInterp_neg_one_depletedGeomSeries :
    thetaInterp p (-1) (-1) (depletedGeomSeries p) = thetaDerivInv p (depletedGeomSeries p) :=
  thetaInterp_neg_one p (depletedGeomSeries p)

/-- The `p`-depleted weight-4 Eisenstein series `E_4^{[p]} = (1 + 240 ∑_{n ≥ 1} σ_3(n) q^n)^{[p]}`
in `ℤ_[p]⟦X⟧`. -/
noncomputable def depletedEisensteinFourSeries : ℤ_[p]⟦X⟧ :=
  pDepletion ℤ_[p] p (Fact.out : p.Prime).ne_zero
    (1 + 240 * TauCeti.divisorSumSeries (R := ℤ_[p]) 3)

/-- `U_p` annihilates `depletedEisensteinFourSeries`. -/
@[simp]
theorem depletedEisensteinFourSeries_atkinU :
    atkinU ℤ_[p] p (depletedEisensteinFourSeries p) = 0 := by
  unfold depletedEisensteinFourSeries
  exact atkinU_pDepletion ℤ_[p] p (Fact.out : p.Prime).ne_zero _

/-- The `p`-depleted weight-4 Eisenstein series is nonzero (its `q^1`-coefficient is `240`). -/
theorem depletedEisensteinFourSeries_ne_zero :
    depletedEisensteinFourSeries p ≠ 0 := by
  intro h
  have h1 := congr_arg (PowerSeries.coeff 1) h
  have hp1 : ¬ p ∣ 1 := (Fact.out : p.Prime).not_dvd_one
  have h240 : (240 : ℤ_[p]) = 0 := by
    unfold depletedEisensteinFourSeries at h1
    rw [coeff_pDepletion, ite_eq_right_iff.mpr fun h' => absurd h' hp1, map_add,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h' => absurd h' one_ne_zero,
      zero_add, show (240 : ℤ_[p]⟦X⟧) = PowerSeries.C (240 : ℤ_[p]) from rfl,
      PowerSeries.coeff_C_mul, TauCeti.coeff_divisorSumSeries] at h1
    simp at h1
  have hnat : ((240 : ℕ) : ℤ_[p]) = ((0 : ℕ) : ℤ_[p]) := by simp [h240]
  exact absurd (Nat.cast_injective hnat) (by decide)

end Witnesses

end PaperLib.PadicModularTheta
