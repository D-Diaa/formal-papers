/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Ohta's Ordinary p-Adic Eichler-Shimura Splitting in Iwasawa Towers

For an odd prime $p \ge 5$ and tame level $N \ge 1$, Masami Ohta's ordinary $p$-adic etale
cohomology theory across the $\Gamma_1(N p^r)$-tower (J. Reine Angew. Math. 463 (1995), 49-98,
Theorem 4.3.1, Compos. Math. 115 (1999), 241-301, and Math. Ann. 318 (2000), 557-583, Theorem
1.5.5) cuts out a canonical short exact sequence $0 \to M_{\mathrm{sub}}(r) \to H_{\mathrm{ord}}(r)
\to S_{\mathrm{ord}}(r) \to 0$ over $\mathbb{Z}_p$, $\mathbb{Z}/p^r\mathbb{Z}$, and
$\Lambda = \mathbb{Z}_p[\![X]\!]$. Local inertia $I_{\mathbb{Q}_p}$ acts via $\chi_{\mathrm{cyc}}$
on $M_{\mathrm{sub}}(r)$ and trivially on $S_{\mathrm{ord}}(r)$, while $\mathrm{Frob}_p$ acts via
$p \varepsilon(p) U_p^{-1}$ on $M_{\mathrm{sub}}(r)$ and $U_p = u$ on $S_{\mathrm{ord}}(r)$.
Invertibility of $u - p \varepsilon(p) u^{-1}$ yields existence and uniqueness of a Hecke-linear,
$G_{\mathbb{Q}_p}$-equivariant splitting compatible across all $p^r$-tower layers.
-/

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.OhtaEichlerSplit

/-! ### 1. Local Ordinary Hecke Polynomial, Hensel Unit Root, and Contraction -/

/-- Scoped primality fact for $p = 5$ used in concrete $5$-adic ground realizations. -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scoped primality fact for $p = 7$ used in concrete $7$-adic ground realizations. -/
scoped instance instPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Every positive natural number strictly below a prime $p$ casts to a unit in $\mathbb{Z}_p$. -/
theorem isUnit_natCast_of_lt (p n : ℕ) [Fact (Nat.Prime p)] (hn0 : n ≠ 0) (hnp : n < p) :
    IsUnit (n : ℤ_[p]) := by
  have hne : (n : ℤ_[p]).zmodRepr ≠ 0 := (PadicInt.zmodRepr_natCast_of_lt hnp).symm ▸ hn0
  have hn1 := (PadicInt.norm_natCast_zmodRepr_eq_one_iff_ne (n : ℤ_[p])).mpr hne
  exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_zmodRepr_eq_one_iff.mp hn1)

private theorem norm_prime_mul_lt (p : ℕ) [Fact (Nat.Prime p)] (z : ℤ_[p]) :
    ‖(p : ℤ_[p]) * z‖ < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  rw [norm_mul, PadicInt.norm_p]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one z))
    (inv_lt_one_of_one_lt₀ hp1)

private theorem isUnit_sub_prime_mul (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) (z : ℤ_[p]) :
    IsUnit (u.val - (p : ℤ_[p]) * z) := by
  have hu : ‖u.val‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
  have hz : ‖-((p : ℤ_[p]) * z)‖ < 1 := (norm_neg _).trans_lt (norm_prime_mul_lt p z)
  rw [sub_eq_add_neg, PadicInt.isUnit_iff, PadicInt.norm_add_eq_max_of_ne (by linarith), hu,
    max_eq_left (le_of_lt hz)]

private theorem isUnit_add_prime_mul (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) (z : ℤ_[p]) :
    IsUnit (u.val + (p : ℤ_[p]) * z) := by
  rw [show u.val + (p : ℤ_[p]) * z = u.val - (p : ℤ_[p]) * (-z) by ring]
  exact isUnit_sub_prime_mul p u (-z)

/-- Local weight-$2$ Hecke polynomial $X^2 - a X + p \varepsilon$ over $\mathbb{Z}_p$. -/
noncomputable def heckePoly (p : ℕ) [Fact (Nat.Prime p)] (a ε : ℤ_[p]) : Polynomial ℤ_[p] :=
  Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C ((p : ℤ_[p]) * ε)

/-- Slope-one Frobenius eigenvalue $p \varepsilon u^{-1} \in p \mathbb{Z}_p$ attached to $u$. -/
noncomputable def slopeEig (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) (ε : ℤ_[p]) : ℤ_[p] :=
  (p : ℤ_[p]) * ε * u.inv

/-- Ordinary Hecke trace coefficient $a_p = u + p \varepsilon u^{-1} \in \mathbb{Z}_p^\times$. -/
noncomputable def traceCoeff (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) (ε : ℤ_[p]) : ℤ_[p] :=
  u.val + slopeEig p u ε

/-- Ordinary Frobenius-Hecke eigenvalue gap $u - p \varepsilon u^{-1} \in \mathbb{Z}_p^\times$. -/
noncomputable def eigGap (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) (ε : ℤ_[p]) : ℤ_[p] :=
  u.val - slopeEig p u ε

/-- Fixed-point Hensel-Newton update $x \mapsto a - p \varepsilon x^{-1}$ on units. -/
noncomputable def newtonStep (p : ℕ) [Fact (Nat.Prime p)] (a ε : ℤ_[p]) (x : ℤ_[p]ˣ) : ℤ_[p] :=
  a - (p : ℤ_[p]) * ε * x.inv

/-- Evaluation of the local Hecke polynomial $X^2 - a X + p \varepsilon$ at $x \in \mathbb{Z}_p$. -/
@[scoped simp] theorem heckePoly_aeval (p : ℕ) [Fact (Nat.Prime p)] (a ε x : ℤ_[p]) :
    Polynomial.aeval x (heckePoly p a ε) = x ^ 2 - a * x + (p : ℤ_[p]) * ε := by simp [heckePoly]

/-- Evaluation of the formal derivative of $X^2 - a X + p \varepsilon$ at $x \in \mathbb{Z}_p$. -/
theorem heckePoly_derivative_aeval (p : ℕ) [Fact (Nat.Prime p)] (a ε x : ℤ_[p]) :
    Polynomial.aeval x (Polynomial.derivative (heckePoly p a ε)) = 2 * x - a := by
  simp [heckePoly, sq, Polynomial.derivative_mul]
  ring

/-- Vieta factorization of $X^2 - (u + p \varepsilon u^{-1}) X + p \varepsilon$. -/
theorem heckePoly_factor_unitRoot (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) (ε : ℤ_[p]) :
    (Polynomial.X - Polynomial.C u.val) * (Polynomial.X - Polynomial.C (slopeEig p u ε)) =
      heckePoly p (traceCoeff p u ε) ε := by
  have hprod : u.val * slopeEig p u ε = (p : ℤ_[p]) * ε := by
    dsimp only [slopeEig]
    linear_combination (p : ℤ_[p]) * ε * u.val_inv
  rw [heckePoly, traceCoeff, map_add, ← hprod, map_mul]
  ring

/-- The slope-one Frobenius eigenvalue satisfies $\lVert p \varepsilon u^{-1} \rVert_p < 1$. -/
theorem norm_slopeEig_lt_one (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) (ε : ℤ_[p]) :
    ‖slopeEig p u ε‖ < 1 := by
  rw [show slopeEig p u ε = (p : ℤ_[p]) * (ε * u.inv) by simp [slopeEig, mul_assoc]]
  exact norm_prime_mul_lt p (ε * u.inv)

/-- For every unit root $u \in \mathbb{Z}_p^\times$, $u - p \varepsilon u^{-1}$ is a unit. -/
theorem isUnit_eigGap (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) (ε : ℤ_[p]) :
    IsUnit (eigGap p u ε) ∧ u.val - (p : ℤ_[p]) * ε * u.inv = eigGap p u ε := by
  refine ⟨?_, rfl⟩
  rw [show eigGap p u ε = u.val - (p : ℤ_[p]) * (ε * u.inv) by simp [eigGap, slopeEig, mul_assoc]]
  exact isUnit_sub_prime_mul p u (ε * u.inv)

/-- Cross-branch Sylvester invertibility: $u_j - p \varepsilon_i u_i^{-1} \in \mathbb{Z}_p^\times$
for any two unit roots $u_j, u_i \in \mathbb{Z}_p^\times$. -/
theorem isUnit_cross_eigGap (p : ℕ) [Fact (Nat.Prime p)] (uj ui : ℤ_[p]ˣ) (εi : ℤ_[p]) :
    IsUnit (uj.val - slopeEig p ui εi) := by
  rw [show uj.val - slopeEig p ui εi = uj.val - (p : ℤ_[p]) * (εi * ui.inv) by
    simp [slopeEig, mul_assoc]]
  exact isUnit_sub_prime_mul p uj (εi * ui.inv)

/-- The ordinary trace $a_p = u + p \varepsilon u^{-1}$ is a unit congruent to $u \bmod p$. -/
theorem isUnit_traceCoeff_and_mod (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) (ε : ℤ_[p]) :
    IsUnit (traceCoeff p u ε) ∧
      PadicInt.toZMod (traceCoeff p u ε) = PadicInt.toZMod u.val := by
  refine ⟨?_, ?_⟩
  · rw [show traceCoeff p u ε = u.val + (p : ℤ_[p]) * (ε * u.inv) by
      simp [traceCoeff, slopeEig, mul_assoc]]
    exact isUnit_add_prime_mul p u (ε * u.inv)
  · have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by rw [map_natCast, ZMod.natCast_self]
    simp [traceCoeff, slopeEig, map_add, map_mul, hp0]

/-- Hensel lifting for $X^2 - a X + p \varepsilon$: for $a \in \mathbb{Z}_p^\times$, there is a
unique root $u \in \mathbb{Z}_p$ with $\lVert u - a \rVert < 1$. -/
theorem existsUnique_ord_unitRoot (p : ℕ) [Fact (Nat.Prime p)] (a ε : ℤ_[p]) (ha : IsUnit a) :
    ∃! u : ℤ_[p], Polynomial.aeval u (heckePoly p a ε) = 0 ∧ ‖u - a‖ < 1 := by
  have hval : (heckePoly p a ε).aeval a = (p : ℤ_[p]) * ε := by
    rw [heckePoly_aeval]
    ring
  have hder : (heckePoly p a ε).derivative.aeval a = a := by
    rw [heckePoly_derivative_aeval]
    ring
  have hanorm : ‖a‖ = 1 := PadicInt.isUnit_iff.mp ha
  have hbound : ‖(heckePoly p a ε).aeval a‖ < ‖(heckePoly p a ε).derivative.aeval a‖ ^ 2 := by
    rw [hval, hder, hanorm, one_pow]
    exact norm_prime_mul_lt p ε
  obtain ⟨u, hu0, hult, _, huniq⟩ := hensels_lemma hbound
  rw [hder, hanorm] at hult
  refine ⟨u, ⟨hu0, hult⟩, fun u' hu' ↦ huniq u' hu'.1 ?_⟩
  rw [hder, hanorm]
  exact hu'.2

/-- Arithmetic properties of the ordinary unit root $u$: unit norm, residue $a \bmod p$, Vieta
product $u(a - u) = p \varepsilon$, and invertible derivative $2 u - a \in \mathbb{Z}_p^\times$. -/
theorem ord_unitRoot_properties (p : ℕ) [Fact (Nat.Prime p)] (a ε u : ℤ_[p])
    (ha : IsUnit a) (hroot : Polynomial.aeval u (heckePoly p a ε) = 0) (hclose : ‖u - a‖ < 1) :
    IsUnit u ∧ PadicInt.toZMod u = PadicInt.toZMod a ∧
      u * (a - u) = (p : ℤ_[p]) * ε ∧ IsUnit (2 * u - a) := by
  have hanorm : ‖a‖ = 1 := PadicInt.isUnit_iff.mp ha
  have hunorm : ‖u‖ = 1 := by
    rw [show u = (u - a) + a by ring, PadicInt.norm_add_eq_max_of_ne (by linarith), hanorm,
      max_eq_right (le_of_lt hclose)]
  have hmod : PadicInt.toZMod u = PadicInt.toZMod a := by
    have hnu : ¬ IsUnit (u - a) := by
      rw [PadicInt.isUnit_iff]
      linarith
    have hmem := (IsLocalRing.mem_maximalIdeal (u - a)).mpr (mem_nonunits_iff.mpr hnu)
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
    exact hmem
  have hvieta : u * (a - u) = (p : ℤ_[p]) * ε := by
    rw [heckePoly_aeval] at hroot
    linear_combination -hroot
  have h2lt : ‖(2 : ℤ_[p]) * (u - a)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one 2)) hclose
  have hgap : IsUnit (2 * u - a) := by
    rw [PadicInt.isUnit_iff, show 2 * u - a = 2 * (u - a) + a by ring,
      PadicInt.norm_add_eq_max_of_ne (by linarith), hanorm, max_eq_right (le_of_lt h2lt)]
  exact ⟨PadicInt.isUnit_iff.mpr hunorm, hmod, hvieta, hgap⟩

/-- The fixed-point update $x \mapsto a_p - p \varepsilon x^{-1}$ contracts $p$-adic distance to
the ordinary unit root $u$ by at least $p^{-1}$ per step. -/
theorem newtonStep_contraction (p : ℕ) [Fact (Nat.Prime p)] (u x : ℤ_[p]ˣ) (ε : ℤ_[p]) :
    (p : ℤ_[p]) * ε * u.inv * x.inv * (x.val - u.val) =
        newtonStep p (traceCoeff p u ε) ε x - u.val ∧
      ‖newtonStep p (traceCoeff p u ε) ε x - u.val‖ ≤ (p : ℝ)⁻¹ * ‖x.val - u.val‖ := by
  have hid : (p : ℤ_[p]) * ε * u.inv * x.inv * (x.val - u.val) =
      newtonStep p (traceCoeff p u ε) ε x - u.val := by
    dsimp only [newtonStep, traceCoeff, slopeEig]
    linear_combination (p : ℤ_[p]) * ε * u.inv * x.inv_val - (p : ℤ_[p]) * ε * x.inv * u.inv_val
  refine ⟨hid, ?_⟩
  rw [← hid, show (p : ℤ_[p]) * ε * u.inv * x.inv * (x.val - u.val) =
    (p : ℤ_[p]) * (ε * u.inv * x.inv) * (x.val - u.val) by ring, norm_mul, norm_mul,
    PadicInt.norm_p]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one _))
    (norm_nonneg _)

/-- For every odd prime $p \ge 5$, the integers $2$ and $3$ define distinct tame units in
$\mathbb{Z}_p^\times$ whose cyclotomic inertia difference $1 - 3 = -2$ is also a unit. -/
theorem tame_units_of_five_le (p : ℕ) [Fact (Nat.Prime p)] (hp : 5 ≤ p) :
    IsUnit (2 : ℤ_[p]) ∧ IsUnit (3 : ℤ_[p]) ∧
      IsUnit (1 - (3 : ℤ_[p])) ∧ (2 : ZMod p) ≠ (3 : ZMod p) := by
  have h2 : IsUnit (2 : ℤ_[p]) := isUnit_natCast_of_lt p 2 (by omega) (by omega)
  have h3 : IsUnit (3 : ℤ_[p]) := isUnit_natCast_of_lt p 3 (by omega) (by omega)
  have h13 : IsUnit (1 - (3 : ℤ_[p])) := by
    rw [show (1 : ℤ_[p]) - 3 = -(2 : ℤ_[p]) by norm_num]
    exact h2.neg
  refine ⟨h2, h3, h13, fun heq ↦ ?_⟩
  have h10 : (1 : ZMod p) = 0 := by linear_combination -heq
  exact one_ne_zero h10

/-! ### 2. Hida Formal Power Series Iwasawa Algebra and Sylvester Invertibility -/

/-- For $u \in \mathbb{Z}_p^\times$, $u + X$ is a unit in Hida's algebra $\mathbb{Z}_p[\![X]\!]$. -/
theorem isUnit_const_add_X (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) :
    IsUnit (PowerSeries.C u.val + PowerSeries.X : PowerSeries ℤ_[p]) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [u.isUnit]

/-- Formal $\Lambda$-adic Hecke polynomial $Y^2 - A Y + p E$ over $\mathbb{Z}_p[\![X]\!]$. -/
noncomputable def towerHeckePoly (p : ℕ) [Fact (Nat.Prime p)]
    (A E : PowerSeries ℤ_[p]) : Polynomial (PowerSeries ℤ_[p]) :=
  Polynomial.X ^ 2 - Polynomial.C A * Polynomial.X + Polynomial.C (PowerSeries.C (p : ℤ_[p]) * E)

/-- Formal $\Lambda$-adic slope-one Frobenius series $p E U^{-1} \in \mathbb{Z}_p[\![X]\!]$. -/
noncomputable def towerSlopeEig (p : ℕ) [Fact (Nat.Prime p)]
    (U : (PowerSeries ℤ_[p])ˣ) (E : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  PowerSeries.C (p : ℤ_[p]) * E * U.inv

/-- Formal $\Lambda$-adic Frobenius eigenvalue gap $U - p E U^{-1} \in \mathbb{Z}_p[\![X]\!]$. -/
noncomputable def towerEigGap (p : ℕ) [Fact (Nat.Prime p)]
    (U : (PowerSeries ℤ_[p])ˣ) (E : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  U.val - towerSlopeEig p U E

/-- Vieta factorization of the $\Lambda$-adic Hecke polynomial over $\mathbb{Z}_p[\![X]\!]$. -/
theorem towerHeckePoly_factor (p : ℕ) [Fact (Nat.Prime p)]
    (U : (PowerSeries ℤ_[p])ˣ) (E : PowerSeries ℤ_[p]) :
    (Polynomial.X - Polynomial.C U.val) * (Polynomial.X - Polynomial.C (towerSlopeEig p U E)) =
      towerHeckePoly p (U.val + towerSlopeEig p U E) E := by
  have hprod : U.val * towerSlopeEig p U E = PowerSeries.C (p : ℤ_[p]) * E := by
    calc
      U.val * (PowerSeries.C (p : ℤ_[p]) * E * U.inv)
        = PowerSeries.C (p : ℤ_[p]) * E * (U.val * U.inv) := by ring
      _ = PowerSeries.C (p : ℤ_[p]) * E := by rw [U.val_inv, mul_one]
  rw [towerHeckePoly, map_add, ← hprod, map_mul]
  ring

/-- Augmentation identity evaluating the constant coefficient of $U - p E U^{-1}$. -/
theorem constantCoeff_towerEigGap (p : ℕ) [Fact (Nat.Prime p)]
    (U : (PowerSeries ℤ_[p])ˣ) (E : PowerSeries ℤ_[p]) :
    PowerSeries.constantCoeff U.val -
        (p : ℤ_[p]) * PowerSeries.constantCoeff E * PowerSeries.constantCoeff U.inv =
      PowerSeries.constantCoeff (towerEigGap p U E) := by
  simp [towerEigGap, towerSlopeEig]

/-- Cross-branch $\Lambda$-adic Sylvester invertibility: $U_j - p E_i U_i^{-1}$ is a unit in
$\mathbb{Z}_p[\![X]\!]$ for any $U_j, U_i \in \mathbb{Z}_p[\![X]\!]^\times$. -/
theorem isUnit_tower_cross_gap (p : ℕ) [Fact (Nat.Prime p)]
    (Uj Ui : (PowerSeries ℤ_[p])ˣ) (Ei : PowerSeries ℤ_[p]) :
    IsUnit (Uj.val - towerSlopeEig p Ui Ei) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  obtain ⟨u0, hu0⟩ := PowerSeries.isUnit_iff_constantCoeff.mp Uj.isUnit
  rw [show PowerSeries.constantCoeff (Uj.val - towerSlopeEig p Ui Ei) =
    u0.val - (p : ℤ_[p]) * (PowerSeries.constantCoeff Ei * PowerSeries.constantCoeff Ui.inv) by
    simp [towerSlopeEig, ← hu0, mul_assoc]]
  exact isUnit_sub_prime_mul p u0 _

/-- The $\Lambda$-adic Frobenius gap $U - p E U^{-1}$ is a unit in $\mathbb{Z}_p[\![X]\!]$ and
uniquely solves every $\Lambda$-linear Sylvester equation $(U - p E U^{-1}) F = G$. -/
theorem isUnit_towerEigGap_and_solve (p : ℕ) [Fact (Nat.Prime p)]
    (U : (PowerSeries ℤ_[p])ˣ) (E G : PowerSeries ℤ_[p]) :
    IsUnit (towerEigGap p U E) ∧ ∃! F : PowerSeries ℤ_[p], towerEigGap p U E * F = G := by
  have hunit : IsUnit (towerEigGap p U E) := isUnit_tower_cross_gap p U U E
  refine ⟨hunit, ?_⟩
  obtain ⟨gUnit, hg⟩ := hunit
  refine ⟨gUnit.inv * G, ?_, fun F hF ↦ ?_⟩
  · change towerEigGap p U E * (gUnit.inv * G) = G
    rw [← hg, ← mul_assoc, gUnit.val_inv, one_mul]
  · calc
      F = gUnit.inv * (towerEigGap p U E * F) := by rw [← hg, ← mul_assoc, gUnit.inv_val, one_mul]
      _ = gUnit.inv * G := by rw [hF]

/-! ### 3. Block Upper-Triangular Frobenius and Local Inertia Action on Hida Modules -/

/-- Pure-data rank-$d$ ordinary Hida eigenmodule specification over a commutative ring $R$. -/
structure OrdEigenModule (R : Type*) [CommRing R] (d : ℕ) where
  /-- Unit-root Frobenius-Hecke eigenvalues $u_i \in R^\times$ on $S_{\mathrm{ord}}$. -/
  unitEig : Fin d → Rˣ
  /-- Nebentypus values $\varepsilon_i \in R$ across the $d$ ordinary eigenbranches. -/
  nebentypus : Fin d → R
  /-- Prime uniformizer scalar $p \in R$ ($p$ in $\mathbb{Z}_p$, $\mathbb{Z}/p^r$, or $\Lambda$). -/
  primeElt : R
  /-- Local inertia cyclotomic character values $\chi_i \in R^\times$ on $M_{\mathrm{sub}}$. -/
  cycChar : Fin d → Rˣ
  /-- Off-diagonal $d \times d$ Frobenius 1-cocycle matrix $C_{\mathrm{Frob}}$. -/
  frobCocycle : Matrix (Fin d) (Fin d) R
  /-- Off-diagonal $d \times d$ local inertia 1-cocycle matrix $B_{\mathrm{iner}}$. -/
  inerCocycle : Matrix (Fin d) (Fin d) R

/-- Componentwise extensionality for ordinary Hida eigenmodules. -/
@[scoped ext] theorem ordEigenModule_ext {R : Type*} [CommRing R] {d : ℕ}
    {M₁ M₂ : OrdEigenModule R d} (hu : M₁.unitEig = M₂.unitEig)
    (hn : M₁.nebentypus = M₂.nebentypus) (hp : M₁.primeElt = M₂.primeElt)
    (hc : M₁.cycChar = M₂.cycChar) (hf : M₁.frobCocycle = M₂.frobCocycle)
    (hi : M₁.inerCocycle = M₂.inerCocycle) : M₁ = M₂ := by
  cases M₁
  cases M₂
  congr

/-- Diagonal $d \times d$ slope-one Frobenius matrix on $M_{\mathrm{sub}}$. -/
def subSlopeMat {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.diagonal fun i ↦ M.primeElt * M.nebentypus i * (M.unitEig i).inv

/-- Diagonal $d \times d$ unit-root Frobenius-$U_p$ matrix on $S_{\mathrm{ord}}$. -/
def quotUnitMat {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    Matrix (Fin d) (Fin d) R := Matrix.diagonal fun i ↦ (M.unitEig i).val

/-- Diagonal $d \times d$ local inertia matrix on $M_{\mathrm{sub}}$. -/
def subInerMat {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    Matrix (Fin d) (Fin d) R := Matrix.diagonal fun i ↦ (M.cycChar i).val

/-- Block upper-triangular $2d \times 2d$ Frobenius-$U_p$ matrix. -/
def frobBlockMat {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R :=
  Matrix.fromBlocks (subSlopeMat M) M.frobCocycle 0 (quotUnitMat M)

/-- Block upper-triangular $2d \times 2d$ local inertia matrix. -/
def inerBlockMat {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R :=
  Matrix.fromBlocks (subInerMat M) M.inerCocycle 0 1

/-- Linear Frobenius operator on $M_{\mathrm{sub}} = (\mathrm{Fin}\, d \to R)$. -/
def subFrobOp {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    (Fin d → R) →ₗ[R] (Fin d → R) := Matrix.toLin' (subSlopeMat M)

/-- Linear unit-root Frobenius-$U_p$ operator on $S_{\mathrm{ord}} = (\mathrm{Fin}\, d \to R)$. -/
def quotFrobOp {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    (Fin d → R) →ₗ[R] (Fin d → R) := Matrix.toLin' (quotUnitMat M)

/-- Linear local inertia operator on $M_{\mathrm{sub}} = (\mathrm{Fin}\, d \to R)$. -/
def subInerOp {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    (Fin d → R) →ₗ[R] (Fin d → R) := Matrix.toLin' (subInerMat M)

/-- Block upper-triangular $R$-linear Frobenius-$U_p$ endomorphism on $H_{\mathrm{ord}}$. -/
def frobOp {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    ((Fin d → R) × (Fin d → R)) →ₗ[R] ((Fin d → R) × (Fin d → R)) :=
  LinearMap.prod
    ((subFrobOp M).comp (LinearMap.fst R (Fin d → R) (Fin d → R)) +
      (Matrix.toLin' M.frobCocycle).comp (LinearMap.snd R (Fin d → R) (Fin d → R)))
    ((quotFrobOp M).comp (LinearMap.snd R (Fin d → R) (Fin d → R)))

/-- Block upper-triangular $R$-linear local inertia endomorphism on $H_{\mathrm{ord}}$. -/
def inerOp {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    ((Fin d → R) × (Fin d → R)) →ₗ[R] ((Fin d → R) × (Fin d → R)) :=
  LinearMap.prod
    ((subInerOp M).comp (LinearMap.fst R (Fin d → R) (Fin d → R)) +
      (Matrix.toLin' M.inerCocycle).comp (LinearMap.snd R (Fin d → R) (Fin d → R)))
    (LinearMap.snd R (Fin d → R) (Fin d → R))

/-- Galois 1-cocycle compatibility between Frobenius and local inertia cocycle matrices. -/
def CocycleCompat {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) : Prop :=
  ∀ i j : Fin d, (1 - (M.cycChar i).val) * M.frobCocycle i j =
    ((M.unitEig j).val - M.primeElt * M.nebentypus i * (M.unitEig i).inv) * M.inerCocycle i j

/-- Evaluation of the Frobenius extension operator on $(x, y) \in H_{\mathrm{ord}}$. -/
@[scoped simp] theorem frobOp_apply {R : Type*} [CommRing R] {d : ℕ}
    (M : OrdEigenModule R d) (x y : Fin d → R) :
    frobOp M (x, y) =
      (Matrix.mulVec (subSlopeMat M) x + Matrix.mulVec M.frobCocycle y,
        Matrix.mulVec (quotUnitMat M) y) := rfl

/-- Evaluation of the local inertia extension operator on $(x, y) \in H_{\mathrm{ord}}$. -/
@[scoped simp] theorem inerOp_apply {R : Type*} [CommRing R] {d : ℕ}
    (M : OrdEigenModule R d) (x y : Fin d → R) :
    inerOp M (x, y) = (Matrix.mulVec (subInerMat M) x + Matrix.mulVec M.inerCocycle y, y) := rfl

/-- Block $2d \times 2d$ matrix multiplication matches the linear operators on product pairs. -/
theorem blockMat_mulVec_sumElim {R : Type*} [CommRing R] {d : ℕ}
    (M : OrdEigenModule R d) (x y : Fin d → R) :
    Sum.elim ((frobOp M (x, y)).1) ((frobOp M (x, y)).2) =
        Matrix.mulVec (frobBlockMat M) (Sum.elim x y) ∧
      Sum.elim ((inerOp M (x, y)).1) ((inerOp M (x, y)).2) =
        Matrix.mulVec (inerBlockMat M) (Sum.elim x y) :=
  ⟨by simp [frobBlockMat, Matrix.fromBlocks_mulVec, subSlopeMat, quotUnitMat],
    by simp [inerBlockMat, Matrix.fromBlocks_mulVec, subInerMat]⟩

private theorem mulVec_single_one {R : Type*} [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (i j : Fin d) : Matrix.mulVec A (Pi.single j 1) i = A i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Equivariance of the subobject injection and quotient projection for Frobenius and inertia. -/
theorem extension_maps_equivariant {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    (frobOp M).comp (LinearMap.inl R (Fin d → R) (Fin d → R)) =
        (LinearMap.inl R (Fin d → R) (Fin d → R)).comp (subFrobOp M) ∧
      (LinearMap.snd R (Fin d → R) (Fin d → R)).comp (frobOp M) =
        (quotFrobOp M).comp (LinearMap.snd R (Fin d → R) (Fin d → R)) ∧
      (inerOp M).comp (LinearMap.inl R (Fin d → R) (Fin d → R)) =
        (LinearMap.inl R (Fin d → R) (Fin d → R)).comp (subInerOp M) ∧
      (LinearMap.snd R (Fin d → R) (Fin d → R)).comp (inerOp M) =
        LinearMap.snd R (Fin d → R) (Fin d → R) :=
  ⟨LinearMap.ext fun _ ↦ by simp [subFrobOp], LinearMap.ext fun ⟨_, _⟩ ↦ by simp [quotFrobOp],
    LinearMap.ext fun _ ↦ by simp [subInerOp], LinearMap.ext fun ⟨_, _⟩ ↦ rfl⟩

/-- Local inertia and Frobenius commute on $H_{\mathrm{ord}}$ iff Galois 1-cocycle compatibility
holds. -/
theorem inerOp_comm_frobOp_iff {R : Type*} [CommRing R] {d : ℕ} (M : OrdEigenModule R d) :
    (inerOp M).comp (frobOp M) = (frobOp M).comp (inerOp M) ↔ CocycleCompat M := by
  have hdiag_comm : subInerMat M * subSlopeMat M = subSlopeMat M * subInerMat M := by
    simp [subInerMat, subSlopeMat, Matrix.diagonal_mul_diagonal, mul_comm]
  constructor
  · intro hcomm i j
    have happ := congrArg (fun f ↦ (f (0, Pi.single j 1)).1 i) hcomm
    simp only [LinearMap.comp_apply, frobOp_apply, inerOp_apply, Matrix.mulVec_zero, zero_add,
      Pi.add_apply, Matrix.mulVec_mulVec] at happ
    rw [mulVec_single_one, mulVec_single_one, mulVec_single_one, mulVec_single_one] at happ
    simp only [subInerMat, quotUnitMat, subSlopeMat, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at happ
    linear_combination -happ
  · intro hcompat
    refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (funext fun i ↦ ?_) rfl
    simp only [LinearMap.comp_apply, frobOp_apply, inerOp_apply, Matrix.mulVec_add,
      Pi.add_apply, Matrix.mulVec_mulVec, hdiag_comm]
    have hmat : subInerMat M * M.frobCocycle + M.inerCocycle * quotUnitMat M =
        subSlopeMat M * M.inerCocycle + M.frobCocycle := Matrix.ext fun r c ↦ by
      simp only [Matrix.add_apply, subInerMat, quotUnitMat, subSlopeMat, Matrix.diagonal_mul,
        Matrix.mul_diagonal]
      linear_combination -(hcompat r c)
    have hvec := congrArg (fun A ↦ Matrix.mulVec A y i) hmat
    simp only [Matrix.add_mulVec, Pi.add_apply] at hvec
    linear_combination hvec

/-! ### 4. Ohta's Ordinary Eichler-Shimura Splitting and Unique Idempotent Projector -/

/-- Pure-data Ohta splitting structure for an $R$-linear extension $0 \to M \to H \to S \to 0$. -/
structure OhtaSplitting (R M H S : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H]
    [AddCommGroup S] [Module R S] where
  /-- Injection $\iota : M \to_R H$ of the twisted ordinary subobject. -/
  subMap : M →ₗ[R] H
  /-- Quotient map $\pi : H \to_R S$ onto the unramified ordinary cusp-form module. -/
  quotMap : H →ₗ[R] S
  /-- Canonical $G_{\mathbb{Q}_p}$-equivariant, Hecke-linear splitting section $s : S \to_R H$. -/
  sectionMap : S →ₗ[R] H
  /-- Canonical $G_{\mathbb{Q}_p}$-equivariant retraction $r : H \to_R M$ onto the subobject. -/
  subRetract : H →ₗ[R] M
  /-- Unit-root idempotent projector $e_{\mathrm{unit}} = s \circ \pi : H \to_R H$. -/
  ordProj : H →ₗ[R] H
  /-- Canonical $G_{\mathbb{Q}_p}$-equivariant decomposition $H \simeq_R M \times S$. -/
  decompEquiv : H ≃ₗ[R] M × S

/-- Componentwise extensionality for Ohta splittings. -/
@[scoped ext] theorem ohtaSplitting_ext {R M H S : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H] [AddCommGroup S] [Module R S]
    {sp₁ sp₂ : OhtaSplitting R M H S} (h1 : sp₁.subMap = sp₂.subMap)
    (h2 : sp₁.quotMap = sp₂.quotMap) (h3 : sp₁.sectionMap = sp₂.sectionMap)
    (h4 : sp₁.subRetract = sp₂.subRetract) (h5 : sp₁.ordProj = sp₂.ordProj)
    (h6 : sp₁.decompEquiv = sp₂.decompEquiv) : sp₁ = sp₂ := by
  cases sp₁
  cases sp₂
  congr

/-- Predicate asserting that $0 \to M \xrightarrow{\iota} H \xrightarrow{\pi} S \to 0$ is exact. -/
def ShortExactSeq {R M H S : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H] [AddCommGroup S] [Module R S]
    (subMap : M →ₗ[R] H) (quotMap : H →ₗ[R] S) : Prop :=
  Function.Injective subMap ∧ Function.Surjective quotMap ∧ Function.Exact subMap quotMap

/-- Predicate asserting that $s : S \to_R H$ is a Frobenius- and inertia-equivariant section. -/
def EquivSection {R H S : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup S] [Module R S]
    (quotMap : H →ₗ[R] S) (frobH : H →ₗ[R] H) (frobS : S →ₗ[R] S)
    (inerH : H →ₗ[R] H) (sec : S →ₗ[R] H) : Prop :=
  quotMap.comp sec = LinearMap.id ∧ frobH.comp sec = sec.comp frobS ∧ inerH.comp sec = sec

/-- Predicate asserting that $P : H \to_R H$ is a Frobenius-commuting ordinary projector. -/
def OrdProjector {R M H S : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H] [AddCommGroup S] [Module R S]
    (subMap : M →ₗ[R] H) (quotMap : H →ₗ[R] S) (frobH : H →ₗ[R] H) (proj : H →ₗ[R] H) : Prop :=
  proj.comp proj = proj ∧ proj.comp subMap = 0 ∧
    quotMap.comp proj = quotMap ∧ proj.comp frobH = frobH.comp proj

/-- Canonical unit-root submodule $\mathrm{im}(s) \subseteq H_{\mathrm{ord}}$ of a splitting. -/
def unitSubmod {R M H S : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H] [AddCommGroup S] [Module R S]
    (sp : OhtaSplitting R M H S) : Submodule R H := LinearMap.range sp.sectionMap

/-- Constructs the Ohta splitting on $(\mathrm{Fin}\, d \to R)^2$ from a Sylvester matrix $K$. -/
def buildSplitting {R : Type*} [CommRing R] (d : ℕ) (K : Matrix (Fin d) (Fin d) R) :
    OhtaSplitting R (Fin d → R) ((Fin d → R) × (Fin d → R)) (Fin d → R) where
  subMap := LinearMap.inl R (Fin d → R) (Fin d → R)
  quotMap := LinearMap.snd R (Fin d → R) (Fin d → R)
  sectionMap := LinearMap.prod (Matrix.toLin' K) LinearMap.id
  subRetract := LinearMap.fst R (Fin d → R) (Fin d → R) -
    (Matrix.toLin' K).comp (LinearMap.snd R (Fin d → R) (Fin d → R))
  ordProj := (LinearMap.prod (Matrix.toLin' K) LinearMap.id).comp
    (LinearMap.snd R (Fin d → R) (Fin d → R))
  decompEquiv :=
    { toFun := fun z ↦ (z.1 - Matrix.mulVec K z.2, z.2)
      invFun := fun w ↦ (w.1 + Matrix.mulVec K w.2, w.2)
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ by
        simp [Matrix.mulVec_add]
        ring) rfl
      map_smul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ by
        simp [Matrix.mulVec_smul]
        ring) rfl
      left_inv := fun _ ↦ Prod.ext (by simp) rfl
      right_inv := fun _ ↦ Prod.ext (by simp) rfl }

/-- Evaluation of the canonical section of a matrix-built splitting on $y \in S_{\mathrm{ord}}$. -/
@[scoped simp] theorem buildSplitting_section_apply {R : Type*} [CommRing R] (d : ℕ)
    (K : Matrix (Fin d) (Fin d) R) (y : Fin d → R) :
    (buildSplitting d K).sectionMap y = (Matrix.mulVec K y, y) := rfl

/-- Evaluation of the unit-root projector of a matrix-built splitting on $(x, y)$. -/
@[scoped simp] theorem buildSplitting_ordProj_apply {R : Type*} [CommRing R] (d : ℕ)
    (K : Matrix (Fin d) (Fin d) R) (x y : Fin d → R) :
    (buildSplitting d K).ordProj (x, y) = (Matrix.mulVec K y, y) := rfl

/-- Evaluation of the product decomposition equivalence of a matrix-built splitting. -/
@[scoped simp] theorem buildSplitting_decomp_apply {R : Type*} [CommRing R] (d : ℕ)
    (K : Matrix (Fin d) (Fin d) R) (x y : Fin d → R) :
    (buildSplitting d K).decompEquiv (x, y) = (x - Matrix.mulVec K y, y) := rfl

/-- Algebraic exactness, section-retraction identities, and internal direct-sum complementation
$\ker(\pi) \oplus \mathrm{im}(s) = H_{\mathrm{ord}}$ for any matrix-built splitting. -/
theorem buildSplitting_exact_and_compl {R : Type*} [CommRing R] (d : ℕ)
    (K : Matrix (Fin d) (Fin d) R) :
    ShortExactSeq (buildSplitting d K).subMap (buildSplitting d K).quotMap ∧
      (buildSplitting d K).quotMap.comp (buildSplitting d K).sectionMap = LinearMap.id ∧
      (buildSplitting d K).subRetract.comp (buildSplitting d K).subMap = LinearMap.id ∧
      IsCompl (LinearMap.ker (buildSplitting d K).quotMap) (unitSubmod (buildSplitting d K)) := by
  refine ⟨⟨LinearMap.inl_injective, LinearMap.snd_surjective, fun ⟨x, y⟩ ↦ ?_⟩,
    LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ by simp [buildSplitting],
    ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩⟩
  · simp [buildSplitting, eq_comm]
  · ext ⟨x, y⟩
    simp only [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_ker, unitSubmod,
      LinearMap.mem_range, buildSplitting]
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rintro ⟨rfl, ⟨w, hw⟩⟩
      have hw1 : Matrix.mulVec K w = x := congrArg Prod.fst hw
      have hw2 : w = 0 := congrArg Prod.snd hw
      subst hw2
      simp at hw1
      exact Prod.ext hw1.symm rfl
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      exact ⟨rfl, ⟨0, by simp⟩⟩
  · ext ⟨x, y⟩
    simp only [Submodule.mem_top, iff_true]
    exact Submodule.mem_sup.mpr ⟨(x - Matrix.mulVec K y, 0), by simp [buildSplitting],
      (Matrix.mulVec K y, y), ⟨y, rfl⟩, Prod.ext (by simp) (by simp)⟩

/-- A section $s(y) = (K y, y)$ is Frobenius-equivariant iff $K$ solves the Sylvester equation
$K D_U - D_W K = C_{\mathrm{Frob}}$. -/
theorem sylvester_iff_frob_section {R : Type*} [CommRing R] {d : ℕ}
    (M : OrdEigenModule R d) (K : Matrix (Fin d) (Fin d) R) :
    (frobOp M).comp (buildSplitting d K).sectionMap =
        (buildSplitting d K).sectionMap.comp (quotFrobOp M) ↔
      K * quotUnitMat M - subSlopeMat M * K = M.frobCocycle := by
  constructor
  · intro heq
    refine Matrix.ext fun i j ↦ ?_
    have happ := congrArg (fun f ↦ (f (Pi.single j 1)).1 i) heq
    simp only [LinearMap.comp_apply, buildSplitting_section_apply, frobOp_apply, quotFrobOp,
      Matrix.toLin'_apply, Pi.add_apply, Matrix.mulVec_mulVec] at happ
    rw [mulVec_single_one, mulVec_single_one, mulVec_single_one] at happ
    rw [Matrix.sub_apply]
    linear_combination -happ
  · intro hsylv
    have hrew := sub_eq_iff_eq_add.mp hsylv
    refine LinearMap.ext fun y ↦ Prod.ext (funext fun i ↦ ?_) rfl
    simp only [LinearMap.comp_apply, buildSplitting_section_apply, frobOp_apply, quotFrobOp,
      Matrix.toLin'_apply, Matrix.mulVec_mulVec, hrew, Matrix.add_mulVec, Pi.add_apply]
    ring

/-- Ohta's conceptual uniqueness principle: a unique Frobenius-equivariant splitting section is
automatically fixed by every Frobenius-commuting inertia operator trivial on the quotient. -/
theorem iner_equivariant_of_unique_frob_section {R H S : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup S] [Module R S]
    (quotMap : H →ₗ[R] S) (frobH : H →ₗ[R] H) (frobS : S →ₗ[R] S)
    (inerH : H →ₗ[R] H) (sec : S →ₗ[R] H)
    (hsec : quotMap.comp sec = LinearMap.id) (hfrob : frobH.comp sec = sec.comp frobS)
    (huniq : ∀ sec' : S →ₗ[R] H,
      quotMap.comp sec' = LinearMap.id → frobH.comp sec' = sec'.comp frobS → sec' = sec)
    (hiner_quot : quotMap.comp inerH = quotMap) (hcomm : inerH.comp frobH = frobH.comp inerH) :
    inerH.comp sec = sec := by
  apply huniq (inerH.comp sec)
  · refine LinearMap.ext fun y ↦ ?_
    have hq := LinearMap.congr_fun hiner_quot (sec y)
    have hs := LinearMap.congr_fun hsec y
    simp only [LinearMap.comp_apply] at hq hs ⊢
    rw [hq, hs]
  · refine LinearMap.ext fun y ↦ ?_
    have hc := LinearMap.congr_fun hcomm (sec y)
    have hf := LinearMap.congr_fun hfrob y
    simp only [LinearMap.comp_apply] at hc hf ⊢
    rw [← hc, hf]

/-- Canonical Ohta ordinary Eichler-Shimura splitting over $\mathbb{Z}_p$. -/
noncomputable def padicSplitting (p d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule ℤ_[p] d) :
    OhtaSplitting ℤ_[p] (Fin d → ℤ_[p]) ((Fin d → ℤ_[p]) × (Fin d → ℤ_[p])) (Fin d → ℤ_[p]) :=
  buildSplitting d (Matrix.of fun i j ↦
    (isUnit_cross_eigGap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)).unit.inv *
      M.frobCocycle i j)

/-- Truncated geometric inverse of $u_j - p \varepsilon_i u_i^{-1}$ modulo $p^r$. -/
def modSylvInv (p r : ℕ) (uj ui : (ZMod (p ^ r))ˣ) (εi : ZMod (p ^ r)) : ZMod (p ^ r) :=
  uj.inv * ∑ k ∈ Finset.range r, (uj.inv * ((p : ZMod (p ^ r)) * εi * ui.inv)) ^ k

/-- Canonical Ohta splitting at finite tower level $p^r$ over $\mathbb{Z}/p^r\mathbb{Z}$. -/
def modSplitting (p r d : ℕ) (M : OrdEigenModule (ZMod (p ^ r)) d) :
    OhtaSplitting (ZMod (p ^ r)) (Fin d → ZMod (p ^ r))
      ((Fin d → ZMod (p ^ r)) × (Fin d → ZMod (p ^ r))) (Fin d → ZMod (p ^ r)) :=
  buildSplitting d (Matrix.of fun i j ↦
    modSylvInv p r (M.unitEig j) (M.unitEig i) (M.nebentypus i) * M.frobCocycle i j)

/-- Canonical $\Lambda$-adic Ohta splitting over $\mathbb{Z}_p[\![X]\!]$. -/
noncomputable def towerSplitting (p d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule (PowerSeries ℤ_[p]) d) :
    OhtaSplitting (PowerSeries ℤ_[p]) (Fin d → PowerSeries ℤ_[p])
      ((Fin d → PowerSeries ℤ_[p]) × (Fin d → PowerSeries ℤ_[p]))
      (Fin d → PowerSeries ℤ_[p]) :=
  buildSplitting d (Matrix.of fun i j ↦
    (isUnit_tower_cross_gap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)).unit.inv *
      M.frobCocycle i j)

private theorem one_sub_mul_geom_sum {R : Type*} [CommRing R] (z : R) :
    ∀ r : ℕ, (1 - z) * ∑ k ∈ Finset.range r, z ^ k = 1 - z ^ r
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum z r, pow_succ]
    ring

/-- The truncated geometric sum of length $r$ inverts $u_j - p \varepsilon_i u_i^{-1}$ in
$\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem modSylvInv_mul_cancel (p r : ℕ) (uj ui : (ZMod (p ^ r))ˣ) (εi : ZMod (p ^ r)) :
    (uj.val - (p : ZMod (p ^ r)) * εi * ui.inv) * modSylvInv p r uj ui εi = 1 ∧
      IsUnit (uj.val - (p : ZMod (p ^ r)) * εi * ui.inv) := by
  let w : ZMod (p ^ r) := (p : ZMod (p ^ r)) * εi * ui.inv
  have hp0 : (p : ZMod (p ^ r)) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnil : (uj.inv * w) ^ r = 0 := by
    rw [show uj.inv * w = (p : ZMod (p ^ r)) * (uj.inv * εi * ui.inv) by
      simp [w, mul_assoc, mul_comm, mul_left_comm], mul_pow, hp0, zero_mul]
  have hsub : uj.val - w = uj.val * (1 - uj.inv * w) := by
    rw [mul_sub, mul_one, ← mul_assoc, uj.val_inv, one_mul]
  have hgeom : (1 - uj.inv * w) * ∑ k ∈ Finset.range r, (uj.inv * w) ^ k = 1 := by
    rw [one_sub_mul_geom_sum, hnil, sub_zero]
  have hmul : (uj.val - w) * modSylvInv p r uj ui εi = 1 := by
    calc
      (uj.val - w) * (uj.inv * ∑ k ∈ Finset.range r, (uj.inv * w) ^ k)
        = (uj.val * uj.inv) * ((1 - uj.inv * w) * ∑ k ∈ Finset.range r, (uj.inv * w) ^ k) := by
          rw [hsub]
          ring
      _ = 1 := by rw [uj.val_inv, hgeom, one_mul]
  exact ⟨hmul, IsUnit.of_mul_eq_one _ hmul⟩

private theorem existsUnique_ohta_of_inv {R : Type*} [CommRing R] {d : ℕ}
    (M : OrdEigenModule R d) (invf : Fin d → Fin d → R) (K : Matrix (Fin d) (Fin d) R)
    (hK : K = Matrix.of fun i j ↦ invf i j * M.frobCocycle i j)
    (hinv : ∀ i j : Fin d,
      ((M.unitEig j).val - M.primeElt * M.nebentypus i * (M.unitEig i).inv) * invf i j = 1)
    (hcompat : CocycleCompat M) :
    EquivSection (buildSplitting d K).quotMap (frobOp M) (quotFrobOp M) (inerOp M)
        (buildSplitting d K).sectionMap ∧
      ∀ sec' : (Fin d → R) →ₗ[R] ((Fin d → R) × (Fin d → R)),
        (buildSplitting d K).quotMap.comp sec' = LinearMap.id →
        (frobOp M).comp sec' = sec'.comp (quotFrobOp M) →
        sec' = (buildSplitting d K).sectionMap := by
  have hsylv : K * quotUnitMat M - subSlopeMat M * K = M.frobCocycle := Matrix.ext fun i j ↦ by
    simp only [hK, Matrix.sub_apply, quotUnitMat, subSlopeMat, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.of_apply]
    calc
      invf i j * M.frobCocycle i j * (M.unitEig j).val -
          M.primeElt * M.nebentypus i * (M.unitEig i).inv * (invf i j * M.frobCocycle i j)
        = (((M.unitEig j).val - M.primeElt * M.nebentypus i * (M.unitEig i).inv) * invf i j) *
            M.frobCocycle i j := by ring
      _ = M.frobCocycle i j := by rw [hinv i j, one_mul]
  have hfrob := (sylvester_iff_frob_section M K).mpr hsylv
  have hquot := (buildSplitting_exact_and_compl d K).2.1
  have huniq : ∀ sec' : (Fin d → R) →ₗ[R] ((Fin d → R) × (Fin d → R)),
      (buildSplitting d K).quotMap.comp sec' = LinearMap.id →
      (frobOp M).comp sec' = sec'.comp (quotFrobOp M) →
      sec' = (buildSplitting d K).sectionMap := by
    intro sec' hq' hf'
    let L : (Fin d → R) →ₗ[R] (Fin d → R) := (LinearMap.fst R (Fin d → R) (Fin d → R)).comp sec'
    let K' : Matrix (Fin d) (Fin d) R := LinearMap.toMatrix' L
    have hsec'_eq : sec' = (buildSplitting d K').sectionMap := by
      refine LinearMap.ext fun y ↦ Prod.ext ?_ (congrArg (fun f ↦ f y) hq')
      have hL : (sec' y).1 = L y := rfl
      rw [hL, buildSplitting_section_apply, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rw [hsec'_eq] at hf' ⊢
    have hsylv' := (sylvester_iff_frob_section M K').mp hf'
    have hKK' : K' = K := Matrix.ext fun i j ↦ sub_eq_zero.mp (by
      have hij := congrArg (fun A ↦ A i j) (hsylv'.trans hsylv.symm)
      simp only [Matrix.sub_apply, quotUnitMat, subSlopeMat, Matrix.mul_diagonal,
        Matrix.diagonal_mul] at hij
      have hdiff : ((M.unitEig j).val - M.primeElt * M.nebentypus i * (M.unitEig i).inv) *
          (K' i j - K i j) = 0 := by linear_combination hij
      calc
        K' i j - K i j
          = (((M.unitEig j).val - M.primeElt * M.nebentypus i * (M.unitEig i).inv) * invf i j) *
              (K' i j - K i j) := by rw [hinv i j, one_mul]
        _ = invf i j * (((M.unitEig j).val - M.primeElt * M.nebentypus i * (M.unitEig i).inv) *
              (K' i j - K i j)) := by ring
        _ = 0 := by rw [hdiff, mul_zero])
    rw [hKK']
  exact ⟨⟨hquot, hfrob, iner_equivariant_of_unique_frob_section _ (frobOp M) (quotFrobOp M)
    (inerOp M) _ hquot hfrob huniq (extension_maps_equivariant M).2.2.2
    ((inerOp_comm_frobOp_iff M).mpr hcompat)⟩, huniq⟩

/-- Ohta's ordinary $p$-adic Eichler-Shimura splitting theorem over $\mathbb{Z}_p$: existence and
uniqueness of the Hecke-linear, $G_{\mathbb{Q}_p}$-equivariant splitting section. -/
theorem existsUnique_padic_ohta_section (p d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule ℤ_[p] d) (hp : M.primeElt = (p : ℤ_[p])) (hcompat : CocycleCompat M) :
    EquivSection (padicSplitting p d M).quotMap (frobOp M) (quotFrobOp M) (inerOp M)
        (padicSplitting p d M).sectionMap ∧
      ∀ sec' : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] ((Fin d → ℤ_[p]) × (Fin d → ℤ_[p])),
        (padicSplitting p d M).quotMap.comp sec' = LinearMap.id →
        (frobOp M).comp sec' = sec'.comp (quotFrobOp M) →
        sec' = (padicSplitting p d M).sectionMap := by
  refine existsUnique_ohta_of_inv M
    (fun i j ↦ (isUnit_cross_eigGap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)).unit.inv)
    _ rfl (fun i j ↦ ?_) hcompat
  rw [hp]
  set uij := (isUnit_cross_eigGap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)).unit
  change ((M.unitEig j).val - slopeEig p (M.unitEig i) (M.nebentypus i)) * uij.inv = 1
  rw [← IsUnit.unit_spec (isUnit_cross_eigGap p (M.unitEig j) (M.unitEig i) (M.nebentypus i))]
  exact uij.val_inv

/-- Existence and uniqueness of the Frobenius-commuting idempotent ordinary projector over
$\mathbb{Z}_p$, together with automatic local inertia commutation. -/
theorem existsUnique_padic_ord_projector (p d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule ℤ_[p] d) (hp : M.primeElt = (p : ℤ_[p])) (hcompat : CocycleCompat M) :
    OrdProjector (padicSplitting p d M).subMap (padicSplitting p d M).quotMap
        (frobOp M) (padicSplitting p d M).ordProj ∧
      (padicSplitting p d M).ordProj.comp (inerOp M) =
        (inerOp M).comp (padicSplitting p d M).ordProj ∧
      ∀ P : ((Fin d → ℤ_[p]) × (Fin d → ℤ_[p])) →ₗ[ℤ_[p]] ((Fin d → ℤ_[p]) × (Fin d → ℤ_[p])),
        OrdProjector (padicSplitting p d M).subMap (padicSplitting p d M).quotMap (frobOp M) P →
        P = (padicSplitting p d M).ordProj := by
  obtain ⟨⟨hquot, hfrob, hiner⟩, huniq⟩ := existsUnique_padic_ohta_section p d M hp hcompat
  let sp := padicSplitting p d M
  have hproj_def : sp.ordProj = sp.sectionMap.comp sp.quotMap := rfl
  have hidem : sp.ordProj.comp sp.ordProj = sp.ordProj := LinearMap.ext fun z ↦ by
    have hq := LinearMap.congr_fun hquot (sp.quotMap z)
    simp only [hproj_def, LinearMap.comp_apply, LinearMap.id_apply] at hq ⊢
    rw [hq]
  have hsub0 : sp.ordProj.comp sp.subMap = 0 :=
    LinearMap.ext fun _ ↦ by simp [sp, padicSplitting, buildSplitting]
  have hqproj : sp.quotMap.comp sp.ordProj = sp.quotMap :=
    LinearMap.ext fun z ↦ LinearMap.congr_fun hquot (sp.quotMap z)
  have hq_frob : sp.quotMap.comp (frobOp M) = (quotFrobOp M).comp sp.quotMap :=
    (extension_maps_equivariant M).2.1
  have hcomm_frob : sp.ordProj.comp (frobOp M) = (frobOp M).comp sp.ordProj :=
    LinearMap.ext fun z ↦ by
      have h1 := LinearMap.congr_fun hq_frob z
      have h2 := LinearMap.congr_fun hfrob (sp.quotMap z)
      simp only [hproj_def, LinearMap.comp_apply] at h1 h2 ⊢
      rw [h1, ← h2]
  have hq_iner : sp.quotMap.comp (inerOp M) = sp.quotMap := (extension_maps_equivariant M).2.2.2
  have hcomm_iner : sp.ordProj.comp (inerOp M) = (inerOp M).comp sp.ordProj :=
    LinearMap.ext fun z ↦ by
      have h1 := LinearMap.congr_fun hq_iner z
      have h2 := LinearMap.congr_fun hiner (sp.quotMap z)
      simp only [hproj_def, LinearMap.comp_apply] at h1 h2 ⊢
      rw [h1, h2]
  refine ⟨⟨hidem, hsub0, hqproj, hcomm_frob⟩, hcomm_iner, fun P ⟨_, hPsub, hPquot, hPfrob⟩ ↦ ?_⟩
  let secP := P.comp (LinearMap.inr ℤ_[p] (Fin d → ℤ_[p]) (Fin d → ℤ_[p]))
  have hP_decomp : P = secP.comp sp.quotMap := LinearMap.ext fun ⟨x, y⟩ ↦ by
    have hsplit : ((x, y) : (Fin d → ℤ_[p]) × (Fin d → ℤ_[p])) =
        sp.subMap x + LinearMap.inr ℤ_[p] _ _ y :=
      Prod.ext (by simp [sp, padicSplitting, buildSplitting])
        (by simp [sp, padicSplitting, buildSplitting])
    calc
      P (x, y) = (P.comp sp.subMap) x + secP y := by
        conv_lhs => rw [hsplit]
        simp [secP, map_add]
      _ = (secP.comp sp.quotMap) (x, y) := by
        rw [hPsub]
        simp [sp, padicSplitting, buildSplitting]
  have hsecP_q : sp.quotMap.comp secP = LinearMap.id :=
    LinearMap.ext fun y ↦ LinearMap.congr_fun hPquot (0, y)
  have hsecP_frob : (frobOp M).comp secP = secP.comp (quotFrobOp M) := LinearMap.ext fun y ↦ by
    have h1 := LinearMap.congr_fun hPfrob.symm (0, y)
    simp only [LinearMap.comp_apply] at h1
    have hrhs : P (frobOp M (0, y)) = secP (quotFrobOp M y) := by
      rw [hP_decomp]
      rfl
    change (frobOp M) (P (0, y)) = secP (quotFrobOp M y)
    rw [← hrhs]
    exact h1
  rw [hP_decomp, huniq secP hsecP_q hsecP_frob, ← hproj_def]

/-- Full $G_{\mathbb{Q}_p}$-equivariance of Ohta's product equivalence
$H_{\mathrm{ord}} \simeq_{\mathbb{Z}_p} M_{\mathrm{sub}} \times S_{\mathrm{ord}}$. -/
theorem padicSplitting_decomp_equivariant (p d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule ℤ_[p] d) (hp : M.primeElt = (p : ℤ_[p]))
    (hcompat : CocycleCompat M) (z : (Fin d → ℤ_[p]) × (Fin d → ℤ_[p])) :
    (padicSplitting p d M).decompEquiv (frobOp M z) =
        (subFrobOp M ((padicSplitting p d M).decompEquiv z).1,
          quotFrobOp M ((padicSplitting p d M).decompEquiv z).2) ∧
      (padicSplitting p d M).decompEquiv (inerOp M z) =
        (subInerOp M ((padicSplitting p d M).decompEquiv z).1,
          ((padicSplitting p d M).decompEquiv z).2) := by
  obtain ⟨⟨_, hfrob, hiner⟩, _⟩ := existsUnique_padic_ohta_section p d M hp hcompat
  rcases z with ⟨x, y⟩
  let K : Matrix (Fin d) (Fin d) ℤ_[p] := Matrix.of fun i j ↦
    (isUnit_cross_eigGap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)).unit.inv *
      M.frobCocycle i j
  have hpadic : padicSplitting p d M = buildSplitting d K := rfl
  rw [hpadic] at hfrob hiner ⊢
  have hsylv := (sylvester_iff_frob_section M K).mp hfrob
  have hiner_mat : K - subInerMat M * K = M.inerCocycle := Matrix.ext fun i j ↦ by
    have hij := congrArg (fun f ↦ (f (Pi.single j 1)).1 i) hiner
    simp only [LinearMap.comp_apply, buildSplitting_section_apply, inerOp_apply, Pi.add_apply,
      Matrix.mulVec_mulVec] at hij
    rw [mulVec_single_one, mulVec_single_one, mulVec_single_one] at hij
    rw [Matrix.sub_apply, ← hij]
    ring
  constructor
  · rw [frobOp_apply, buildSplitting_decomp_apply, buildSplitting_decomp_apply]
    refine Prod.ext (funext fun i ↦ ?_) rfl
    rw [← hsylv]
    simp only [subFrobOp, Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
    ring
  · rw [inerOp_apply, buildSplitting_decomp_apply, buildSplitting_decomp_apply]
    refine Prod.ext (funext fun i ↦ ?_) rfl
    rw [← hiner_mat]
    simp only [subInerOp, Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
    ring

/-- Ohta's $\Lambda$-adic Eichler-Shimura splitting theorem over $\mathbb{Z}_p[\![X]\!]$. -/
theorem existsUnique_tower_ohta_section (p d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule (PowerSeries ℤ_[p]) d)
    (hp : M.primeElt = PowerSeries.C (p : ℤ_[p])) (hcompat : CocycleCompat M) :
    EquivSection (towerSplitting p d M).quotMap (frobOp M) (quotFrobOp M) (inerOp M)
        (towerSplitting p d M).sectionMap ∧
      ∀ sec' : (Fin d → PowerSeries ℤ_[p]) →ₗ[PowerSeries ℤ_[p]]
          ((Fin d → PowerSeries ℤ_[p]) × (Fin d → PowerSeries ℤ_[p])),
        (towerSplitting p d M).quotMap.comp sec' = LinearMap.id →
        (frobOp M).comp sec' = sec'.comp (quotFrobOp M) →
        sec' = (towerSplitting p d M).sectionMap := by
  refine existsUnique_ohta_of_inv M
    (fun i j ↦ (isUnit_tower_cross_gap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)).unit.inv)
    _ rfl (fun i j ↦ ?_) hcompat
  rw [hp]
  set uij := (isUnit_tower_cross_gap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)).unit
  change ((M.unitEig j).val - towerSlopeEig p (M.unitEig i) (M.nebentypus i)) * uij.inv = 1
  rw [← IsUnit.unit_spec (isUnit_tower_cross_gap p (M.unitEig j) (M.unitEig i) (M.nebentypus i))]
  exact uij.val_inv

/-- Finite $p^r$-level Ohta Eichler-Shimura splitting theorem over $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem existsUnique_mod_ohta_section (p r d : ℕ)
    (M : OrdEigenModule (ZMod (p ^ r)) d)
    (hp : M.primeElt = (p : ZMod (p ^ r))) (hcompat : CocycleCompat M) :
    EquivSection (modSplitting p r d M).quotMap (frobOp M) (quotFrobOp M) (inerOp M)
        (modSplitting p r d M).sectionMap ∧
      ∀ sec' : (Fin d → ZMod (p ^ r)) →ₗ[ZMod (p ^ r)]
          ((Fin d → ZMod (p ^ r)) × (Fin d → ZMod (p ^ r))),
        (modSplitting p r d M).quotMap.comp sec' = LinearMap.id →
        (frobOp M).comp sec' = sec'.comp (quotFrobOp M) →
        sec' = (modSplitting p r d M).sectionMap := by
  refine existsUnique_ohta_of_inv M
    (fun i j ↦ modSylvInv p r (M.unitEig j) (M.unitEig i) (M.nebentypus i))
    _ rfl (fun i j ↦ ?_) hcompat
  rw [hp]
  exact (modSylvInv_mul_cancel p r (M.unitEig j) (M.unitEig i) (M.nebentypus i)).1

/-! ### 5. Projective p^r-Level Tower Compatibility and Augmentation Specialization -/

/-- Functorial pushforward of an ordinary Hida eigenmodule along a ring homomorphism $\varphi$. -/
def mapEigenMod {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) (M : OrdEigenModule R d) : OrdEigenModule S d where
  unitEig := fun i ↦ Units.map φ.toMonoidHom (M.unitEig i)
  nebentypus := fun i ↦ φ (M.nebentypus i)
  primeElt := φ M.primeElt
  cycChar := fun i ↦ Units.map φ.toMonoidHom (M.cycChar i)
  frobCocycle := Matrix.of fun i j ↦ φ (M.frobCocycle i j)
  inerCocycle := Matrix.of fun i j ↦ φ (M.inerCocycle i j)

/-- Additive group homomorphism pushing rank-$d$ vectors forward along $\varphi : R \to+* S$. -/
def mapVec {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ) :
    (Fin d → R) →+ (Fin d → S) where
  toFun := fun v i ↦ φ (v i)
  map_zero' := funext fun _ ↦ map_zero φ
  map_add' := fun v w ↦ funext fun i ↦ map_add φ (v i) (w i)

/-- Additive group homomorphism pushing extension pairs in $H_{\mathrm{ord}}$ along $\varphi$. -/
def mapExt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ) :
    ((Fin d → R) × (Fin d → R)) →+ ((Fin d → S) × (Fin d → S)) where
  toFun := fun z ↦ (mapVec φ d z.1, mapVec φ d z.2)
  map_zero' := by simp
  map_add' := fun _ _ ↦ by simp

/-- Modulo-$p^r$ reduction of an ordinary Hida eigenmodule over $\mathbb{Z}_p$. -/
noncomputable def reduceModPow (p r d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule ℤ_[p] d) : OrdEigenModule (ZMod (p ^ r)) d :=
  mapEigenMod (PadicInt.toZModPow r) M

/-- Level-lowering transition on ordinary Hida eigenmodules for $r_1 \le r_2$. -/
def castTowerMod (p r₁ r₂ d : ℕ) (hr : r₁ ≤ r₂)
    (M : OrdEigenModule (ZMod (p ^ r₂)) d) : OrdEigenModule (ZMod (p ^ r₁)) d :=
  mapEigenMod (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) M

/-- Augmentation specialization of a $\Lambda$-adic Hida eigenmodule at $X = 0$. -/
noncomputable def augTowerMod (p d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule (PowerSeries ℤ_[p]) d) : OrdEigenModule ℤ_[p] d :=
  mapEigenMod (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p]) M

private theorem right_inv_unique {R : Type*} [CommRing R] (a b₁ b₂ : R)
    (h1 : a * b₁ = 1) (h2 : a * b₂ = 1) : b₁ = b₂ := by
  linear_combination b₂ * h1 - b₁ * h2

private theorem mapExt_comm_build {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) (K₁ : Matrix (Fin d) (Fin d) R) (K₂ : Matrix (Fin d) (Fin d) S)
    (hK : Matrix.of (fun i j ↦ φ (K₁ i j)) = K₂) (y : Fin d → R)
    (z : (Fin d → R) × (Fin d → R)) :
    mapExt φ d ((buildSplitting d K₁).sectionMap y) =
        (buildSplitting d K₂).sectionMap (mapVec φ d y) ∧
      mapExt φ d ((buildSplitting d K₁).ordProj z) =
        (buildSplitting d K₂).ordProj (mapExt φ d z) ∧
      mapExt φ d ((buildSplitting d K₁).decompEquiv z) =
        (buildSplitting d K₂).decompEquiv (mapExt φ d z) := by
  have hvec : ∀ w : Fin d → R, ∀ i : Fin d,
      φ (Matrix.mulVec K₁ w i) = Matrix.mulVec K₂ (mapVec φ d w) i := fun w i ↦ by
    rw [← hK]
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul, mapVec]
  refine ⟨Prod.ext (funext fun i ↦ hvec y i) rfl, Prod.ext (funext fun i ↦ hvec z.2 i) rfl, ?_⟩
  rcases z with ⟨zx, zy⟩
  refine Prod.ext (funext fun i ↦ ?_) rfl
  change φ (zx i - Matrix.mulVec K₁ zy i) = φ (zx i) - Matrix.mulVec K₂ (mapVec φ d zy) i
  rw [map_sub, hvec zy i]

/-- Functoriality of ordinary eigenmodule pushforward under identity and composition. -/
theorem mapEigenMod_id_and_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {d : ℕ}
    (φ : R →+* S) (ψ : S →+* T) (M : OrdEigenModule R d) :
    M = mapEigenMod (RingHom.id R) M ∧
      mapEigenMod (ψ.comp φ) M = mapEigenMod ψ (mapEigenMod φ M) :=
  ⟨ordEigenModule_ext (funext fun _ ↦ Units.ext rfl) rfl rfl (funext fun _ ↦ Units.ext rfl)
      (Matrix.ext fun _ _ ↦ rfl) (Matrix.ext fun _ _ ↦ rfl),
    ordEigenModule_ext (funext fun _ ↦ Units.ext rfl) rfl rfl (funext fun _ ↦ Units.ext rfl)
      (Matrix.ext fun _ _ ↦ rfl) (Matrix.ext fun _ _ ↦ rfl)⟩

/-- Transitive projective-system compatibility of modulo-$p^r$ reduction and tower transition
maps across all levels $r_1 \le r_2$. -/
theorem reduce_castTower_compat (p r₁ r₂ d : ℕ) [Fact (Nat.Prime p)]
    (hr : r₁ ≤ r₂) (M : OrdEigenModule ℤ_[p] d) :
    castTowerMod p r₁ r₂ d hr (reduceModPow p r₂ d M) = reduceModPow p r₁ d M ∧
      (mapExt (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) d).comp
        (mapExt (PadicInt.toZModPow r₂) d) = mapExt (PadicInt.toZModPow r₁) d := by
  have heval : ∀ x : ℤ_[p],
      ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁)) (PadicInt.toZModPow r₂ x) =
        PadicInt.toZModPow r₁ x :=
    RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow r₁ r₂ hr)
  exact ⟨ordEigenModule_ext
      (funext fun i ↦ Units.ext (heval (M.unitEig i).val))
      (funext fun i ↦ heval (M.nebentypus i)) (heval M.primeElt)
      (funext fun i ↦ Units.ext (heval (M.cycChar i).val))
      (Matrix.ext fun i j ↦ heval (M.frobCocycle i j))
      (Matrix.ext fun i j ↦ heval (M.inerCocycle i j)),
    AddMonoidHom.ext fun z ↦
      Prod.ext (funext fun i ↦ heval (z.1 i)) (funext fun i ↦ heval (z.2 i))⟩

/-- Modulo-$p^r$ reduction commutes with Ohta's canonical splitting section, ordinary projector,
and product decomposition. -/
theorem modPow_comm_ohta_splitting (p r d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule ℤ_[p] d) (y : Fin d → ℤ_[p]) (z : (Fin d → ℤ_[p]) × (Fin d → ℤ_[p])) :
    mapExt (PadicInt.toZModPow r) d ((padicSplitting p d M).sectionMap y) =
        (modSplitting p r d (reduceModPow p r d M)).sectionMap (mapVec (PadicInt.toZModPow r) d y) ∧
      mapExt (PadicInt.toZModPow r) d ((padicSplitting p d M).ordProj z) =
        (modSplitting p r d (reduceModPow p r d M)).ordProj (mapExt (PadicInt.toZModPow r) d z) ∧
      mapExt (PadicInt.toZModPow r) d ((padicSplitting p d M).decompEquiv z) =
        (modSplitting p r d (reduceModPow p r d M)).decompEquiv
          (mapExt (PadicInt.toZModPow r) d z) := by
  let φ : ℤ_[p] →+* ZMod (p ^ r) := PadicInt.toZModPow r
  refine mapExt_comm_build φ _ _ (Matrix.ext fun i j ↦ ?_) y z
  simp only [Matrix.of_apply, map_mul, reduceModPow, mapEigenMod]
  dsimp only [φ]
  congr 1
  set uij := (isUnit_cross_eigGap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)).unit
  have h1 : φ uij.val * φ uij.inv = 1 := by rw [← map_mul, uij.val_inv, map_one]
  have hval_mod : φ uij.val = (Units.map φ.toMonoidHom (M.unitEig j)).val -
      (p : ZMod (p ^ r)) * φ (M.nebentypus i) * (Units.map φ.toMonoidHom (M.unitEig i)).inv := by
    rw [IsUnit.unit_spec (isUnit_cross_eigGap p (M.unitEig j) (M.unitEig i) (M.nebentypus i))]
    simp [φ, slopeEig]
  rw [hval_mod] at h1
  exact right_inv_unique _ _ _ h1
    (modSylvInv_mul_cancel p r (Units.map φ.toMonoidHom (M.unitEig j))
      (Units.map φ.toMonoidHom (M.unitEig i)) (φ (M.nebentypus i))).1

/-- Projective $p^r$-tower compatibility: for all $r_1 \le r_2$, canonical residue transition
commutes with Ohta's splitting section, ordinary projector, and product decomposition. -/
theorem towerCast_comm_ohta_splitting (p r₁ r₂ d : ℕ) (hr : r₁ ≤ r₂)
    (M : OrdEigenModule (ZMod (p ^ r₂)) d) (y : Fin d → ZMod (p ^ r₂))
    (z : (Fin d → ZMod (p ^ r₂)) × (Fin d → ZMod (p ^ r₂))) :
    mapExt (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) d
        ((modSplitting p r₂ d M).sectionMap y) = (modSplitting p r₁ d
          (castTowerMod p r₁ r₂ d hr M)).sectionMap
            (mapVec (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) d y) ∧
      mapExt (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) d
        ((modSplitting p r₂ d M).ordProj z) = (modSplitting p r₁ d
          (castTowerMod p r₁ r₂ d hr M)).ordProj
            (mapExt (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) d z) ∧
      mapExt (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) d
        ((modSplitting p r₂ d M).decompEquiv z) = (modSplitting p r₁ d
          (castTowerMod p r₁ r₂ d hr M)).decompEquiv
            (mapExt (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))) d z) := by
  let φ : ZMod (p ^ r₂) →+* ZMod (p ^ r₁) := ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ r₁))
  refine mapExt_comm_build φ _ _ (Matrix.ext fun i j ↦ ?_) y z
  simp only [Matrix.of_apply, map_mul, castTowerMod, mapEigenMod]
  dsimp only [φ]
  congr 1
  have hm := congrArg φ (modSylvInv_mul_cancel p r₂ (M.unitEig j) (M.unitEig i) (M.nebentypus i)).1
  simp only [map_mul, map_sub, map_natCast, map_one] at hm
  exact right_inv_unique _ _ _ hm (modSylvInv_mul_cancel p r₁
    (Units.map φ.toMonoidHom (M.unitEig j)) (Units.map φ.toMonoidHom (M.unitEig i))
    (φ (M.nebentypus i))).1

/-- Constant-coefficient augmentation at $X = 0$ commutes with Hida's $\Lambda$-adic Ohta
splitting section, ordinary projector, and product decomposition. -/
theorem aug_comm_tower_ohta_splitting (p d : ℕ) [Fact (Nat.Prime p)]
    (M : OrdEigenModule (PowerSeries ℤ_[p]) d) (y : Fin d → PowerSeries ℤ_[p])
    (z : (Fin d → PowerSeries ℤ_[p]) × (Fin d → PowerSeries ℤ_[p])) :
    mapExt (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p]) d
        ((towerSplitting p d M).sectionMap y) = (padicSplitting p d
          (augTowerMod p d M)).sectionMap
            (mapVec (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p]) d y) ∧
      mapExt (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p]) d
        ((towerSplitting p d M).ordProj z) = (padicSplitting p d
          (augTowerMod p d M)).ordProj
            (mapExt (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p]) d z) ∧
      mapExt (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p]) d
        ((towerSplitting p d M).decompEquiv z) = (padicSplitting p d
          (augTowerMod p d M)).decompEquiv
            (mapExt (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p]) d z) := by
  let φ : PowerSeries ℤ_[p] →+* ℤ_[p] := PowerSeries.constantCoeff
  refine mapExt_comm_build φ _ _ (Matrix.ext fun i j ↦ ?_) y z
  simp only [Matrix.of_apply, map_mul, augTowerMod, mapEigenMod]
  dsimp only [φ]
  congr 1
  set uT := (isUnit_tower_cross_gap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)).unit
  set uP := (isUnit_cross_eigGap p (Units.map φ.toMonoidHom (M.unitEig j))
    (Units.map φ.toMonoidHom (M.unitEig i)) (φ (M.nebentypus i))).unit
  have hT : φ uT.val * φ uT.inv = 1 := by rw [← map_mul, uT.val_inv, map_one]
  have hTval : φ uT.val = uP.val := by
    rw [IsUnit.unit_spec (isUnit_tower_cross_gap p (M.unitEig j) (M.unitEig i) (M.nebentypus i)),
      IsUnit.unit_spec (isUnit_cross_eigGap p (Units.map φ.toMonoidHom (M.unitEig j))
        (Units.map φ.toMonoidHom (M.unitEig i)) (φ (M.nebentypus i)))]
    simp [φ, towerSlopeEig, slopeEig]
  rw [hTval] at hT
  exact right_inv_unique uP.val (φ uT.inv) uP.inv hT uP.val_inv

end PaperLib.NumberTheory.EulerSystems.OhtaEichlerSplit
