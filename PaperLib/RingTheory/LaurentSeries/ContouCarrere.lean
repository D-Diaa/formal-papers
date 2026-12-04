/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.LaurentSeries.TameSymbol

import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Rational Nilpotent Exponentials, Polar Logarithms, and the Full Contou-Carrère Symbol

Over commutative `ℚ`-algebras and commutative `ℚ`-algebras with connected prime spectrum, this
module develops the polar formal logarithm `PaperLib.LaurentSeries.polarLog` on
`LaurentSeries.negNilpotentUnits R`, the nilpotent residue pairing
`PaperLib.LaurentSeries.contouCarrereTheta`, and the four-factor Birkhoff Contou-Carrère symbol
`PaperLib.LaurentSeries.contouCarrereSymbol` (built with `TauCeti.nilpotentExpUnit`), together
with all algebraic, functorial, specialization, and formal coordinate-invariance properties:

1. **Polar formal logarithm (`[CommRing R] [Algebra ℚ R]`)**: `PaperLib.LaurentSeries.polarLog`
   on `LaurentSeries.negNilpotentUnits R` with cutoff-independent finite series expansion,
   membership in `LaurentSeries.polarSubmodule R R`, coefficientwise and global nilpotency,
   `derivative_polarLog` (`D(polarLog u) = dlog u`), homomorphism law
   `polarLog (u * v) = polarLog u + polarLog v`, and exact inverse identity
   `TauCeti.nilpotentExpUnit (isNilpotent_polarLog u) = u`.
2. **Full Contou-Carrère symbol (`[CommRing R] [Algebra ℚ R] [ConnectedSpace (PrimeSpectrum R)]`)**:
   `PaperLib.LaurentSeries.contouCarrereTheta` and `PaperLib.LaurentSeries.contouCarrereSymbol`,
   satisfying bimultiplicativity, skew-symmetry, diagonal law `⟨f, f⟩_CC = (-1)^{ν(f)}`,
   alternating law `⟨f, -f⟩_CC = 1`, functoriality along ring homomorphisms of connected
   `ℚ`-algebras, reduction to `LaurentSeries.laurentTameSymbol` over characteristic-zero fields,
   exact specialization to `LaurentSeries.dualContouCarrere` on `DualNumber K`, formal
   coordinate-change invariance under `TauCeti.FormalCoordinate.laurentSubstAlgEquiv`, and a
   private `[Nontrivial]` pure-polar verification on `(DualNumber ℚ)⸨X⸩ˣ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LaurentSeries.polarLog`: polar formal logarithm on `LaurentSeries.negNilpotentUnits R`
  over any commutative `ℚ`-algebra `R`.
* `PaperLib.LaurentSeries.contouCarrereTheta`: nilpotent residue exponent
  `[X⁻¹](log(f_-) * dlog(g_+) - log(g_-) * dlog(f_+)) ∈ R` of two Laurent units over a connected
  commutative `ℚ`-algebra.
* `PaperLib.LaurentSeries.contouCarrereSymbol`: four-factor Birkhoff Contou-Carrère symbol
  `⟨f, g⟩_CC ∈ Rˣ`.

## Main results

* `PaperLib.LaurentSeries.polarLog_eq_sum`, `PaperLib.LaurentSeries.polarLog_mem_polarSubmodule`,
  `PaperLib.LaurentSeries.isNilpotent_coeff_polarLog`,
  `PaperLib.LaurentSeries.isNilpotent_polarLog`, `PaperLib.LaurentSeries.polarLog_mul`,
  `PaperLib.LaurentSeries.nilpotentExpUnit_polarLog`,
  `PaperLib.LaurentSeries.derivative_polarLog`: series expansion, polar nilpotency, logarithmic
  homomorphism, exponential inverse, and logarithmic derivative laws for `polarLog`.
* `PaperLib.LaurentSeries.isNilpotent_contouCarrereTheta`,
  `PaperLib.LaurentSeries.contouCarrereSymbol_mul_left`,
  `PaperLib.LaurentSeries.contouCarrereSymbol_mul_right`,
  `PaperLib.LaurentSeries.contouCarrereSymbol_symm`,
  `PaperLib.LaurentSeries.contouCarrereSymbol_self`,
  `PaperLib.LaurentSeries.contouCarrereSymbol_neg_self`: bimultiplicativity, skew-symmetry,
  diagonal, and alternating identities for `contouCarrereSymbol`.
* `PaperLib.LaurentSeries.contouCarrereSymbol_map`,
  `PaperLib.LaurentSeries.contouCarrereSymbol_eq_laurentTameSymbol`,
  `PaperLib.LaurentSeries.contouCarrereSymbol_dualNumberPerturbUnit`,
  `PaperLib.LaurentSeries.contouCarrereSymbol_laurentSubstAlgEquiv`: base-change functoriality,
  tame-symbol field specialization, dual-number specialization, and formal coordinate-change
  invariance.

## References

* [P. Deligne, *Le symbole modéré*][deligne_1991_symbole_modere] (1991), Publications
  Mathématiques de l'IHÉS 73, pp. 147–181, doi:10.1007/BF02699258.
* [J.-P. Serre, *Corps locaux*][serre1968] (1968), 2nd ed., Publications de l'Université de
  Nancago, Vol. No. VIII, Hermann, Paris, Ch. XIV, §3, MR354618.
* [C. A. Weibel, *The K-book: an introduction to algebraic K-theory*][Weibel2013] (2013),
  Graduate Studies in Mathematics 145, American Mathematical Society, Ch. III, §6,
  ISBN 978-0-8218-9132-2.

## Tags

laurent series, contou-carrere symbol, tame symbol, polar logarithm, birkhoff factorization,
formal coordinate invariance
-/

public section

open HahnSeries _root_.LaurentSeries
open scoped LaurentSeries PowerSeries

namespace PaperLib.LaurentSeries

section PolarLog

private theorem ratModule_laurentSeries_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    (HahnSeries.instModule : Module ℚ R⸨X⸩) = Algebra.toModule :=
  Module.ext' _ _ fun q f ↦ (TauCeti.laurentSeries_algebraMap_mul_eq_smul q f).symm

private theorem isNilpotent_sub_one_of_negNilpotentUnits {R : Type*} [CommRing R]
    (u : negNilpotentUnits R) : IsNilpotent (((u : R⸨X⸩ˣ) : R⸨X⸩) - 1) := by
  obtain ⟨hnonneg, hnil⟩ := mem_negNilpotentUnits_iff.mp u.2
  refine isNilpotent_of_forall_nonneg_coeff_eq_zero hnonneg fun m hm ↦ ?_
  have hc : (((u : R⸨X⸩ˣ) : R⸨X⸩) - 1).coeff m = ((u : R⸨X⸩ˣ) : R⸨X⸩).coeff m := by simp [hm.ne]
  exact hc ▸ hnil m hm

private theorem pow_succ_mem_polarSubmodule {R : Type*} [CommRing R] {W : R⸨X⸩}
    (hW : W ∈ polarSubmodule R R) (n : ℕ) : W ^ (n + 1) ∈ polarSubmodule R R := by
  induction n with
  | zero => simpa using hW
  | succ n ih => rw [_root_.pow_succ]; exact mul_mem_polarSubmodule ih hW

private theorem isNilpotent_coeff_pow_succ {R : Type*} [CommRing R] {W : R⸨X⸩}
    (hW : ∀ m : ℤ, IsNilpotent (W.coeff m)) (s : ℕ) (n : ℤ) :
    IsNilpotent ((W ^ (s + 1)).coeff n) := by
  induction s generalizing n with
  | zero => simpa using hW n
  | succ s ih =>
    rw [_root_.pow_succ, coeff_mul]
    exact isNilpotent_sum fun ij _ ↦ (Commute.all _ _).isNilpotent_mul_right (ih ij.1)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal logarithm `log(u) = ∑_{k=1}^{M-1} ((-1)^(k-1) / k) • (u - 1)^k ∈ R⸨X⸩_-` of a polar
nilpotent unit `u : negNilpotentUnits R` over a commutative `ℚ`-algebra `R`. -/
noncomputable def polarLog (u : negNilpotentUnits R) : R⸨X⸩ :=
  @IsNilpotent.log R⸨X⸩ _ Algebra.toModule ((u : R⸨X⸩ˣ) : R⸨X⸩)

/-- Cutoff-independent finite series expansion of `polarLog u` whenever
`(((u : R⸨X⸩ˣ) : R⸨X⸩) - 1) ^ M = 0`. -/
theorem polarLog_eq_sum (u : negNilpotentUnits R) {M : ℕ}
    (hM : (((u : R⸨X⸩ˣ) : R⸨X⸩) - 1) ^ M = 0) :
    polarLog u =
      ∑ k ∈ Finset.Ico 1 M, ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) • (((u : R⸨X⸩ˣ) : R⸨X⸩) - 1) ^ k := by
  rcases M with _ | M
  · simp only [_root_.pow_zero] at hM
    have : Subsingleton R⸨X⸩ := subsingleton_of_zero_eq_one hM.symm
    exact Subsingleton.elim _ _
  · rw [polarLog, @IsNilpotent.log_eq_sum R⸨X⸩ _ Algebra.toModule _ _ hM,
      ← ratModule_laurentSeries_eq R, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, div_zero, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : (-1 : ℚ) ^ (k + 1) = (-1 : ℚ) ^ (k - 1) := by
      rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num
    rw [hpow]

/-- Explicit finite sum formula for `PaperLib.LaurentSeries.polarLog` up to
`nilpotencyClass (u - 1)`. -/
theorem polarLog_def (u : negNilpotentUnits R) :
    polarLog u =
      ∑ k ∈ Finset.Ico 1 (nilpotencyClass (((u : R⸨X⸩ˣ) : R⸨X⸩) - 1)),
        ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) • (((u : R⸨X⸩ˣ) : R⸨X⸩) - 1) ^ k :=
  polarLog_eq_sum u (pow_nilpotencyClass (isNilpotent_sub_one_of_negNilpotentUnits u))

/-- For every `u : negNilpotentUnits R`, `polarLog u` belongs to the polar submodule `R⸨X⸩_-`. -/
theorem polarLog_mem_polarSubmodule (u : negNilpotentUnits R) :
    polarLog u ∈ polarSubmodule R R := by
  have hp_mem : (((u : R⸨X⸩ˣ) : R⸨X⸩) - 1) ∈ polarSubmodule R R :=
    (mem_negNilpotentUnits_iff.mp u.2).1
  obtain ⟨M, hM⟩ := isNilpotent_sub_one_of_negNilpotentUnits u
  rw [polarLog_eq_sum u hM]
  refine Submodule.sum_mem (polarSubmodule R R) fun k hk ↦ ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Ico.mp hk).1; omega⟩
  rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  exact (polarSubmodule R R).smul_mem _ (pow_succ_mem_polarSubmodule hp_mem j)

/-- Every coefficient of `polarLog u` is nilpotent in `R`. -/
theorem isNilpotent_coeff_polarLog (u : negNilpotentUnits R) (n : ℤ) :
    IsNilpotent ((polarLog u).coeff n) := by
  obtain ⟨hnonneg, hnil⟩ := mem_negNilpotentUnits_iff.mp u.2
  have hsub_nil (m : ℤ) : IsNilpotent ((((u : R⸨X⸩ˣ) : R⸨X⸩) - 1).coeff m) := by
    by_cases hm : 0 ≤ m
    · rw [hnonneg m hm]; exact IsNilpotent.zero
    · have hc : (((u : R⸨X⸩ˣ) : R⸨X⸩) - 1).coeff m = ((u : R⸨X⸩ˣ) : R⸨X⸩).coeff m := by
        simp [show m ≠ 0 by omega]
      exact hc ▸ hnil m (not_le.mp hm)
  by_cases hn : 0 ≤ n
  · rw [coeff_eq_zero_of_mem_polarCutoffSubmodule (polarLog_mem_polarSubmodule u) hn]
    exact IsNilpotent.zero
  · obtain ⟨M, hM⟩ := isNilpotent_sub_one_of_negNilpotentUnits u
    rw [polarLog_eq_sum u hM, coeff_sum]
    refine isNilpotent_sum fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Ico.mp hk).1; omega⟩
    rw [HahnSeries.coeff_smul]
    exact (isNilpotent_coeff_pow_succ hsub_nil j n).smul _

/-- `polarLog u` is nilpotent in `R⸨X⸩`. -/
theorem isNilpotent_polarLog (u : negNilpotentUnits R) : IsNilpotent (polarLog u) :=
  @IsNilpotent.isNilpotent_log R⸨X⸩ _ Algebra.toModule _
    (isNilpotent_sub_one_of_negNilpotentUnits u)

/-- `polarLog` sends `1` to `0`. -/
@[simp, grind =]
theorem polarLog_one : polarLog (1 : negNilpotentUnits R) = 0 :=
  @IsNilpotent.log_one R⸨X⸩ _ Algebra.toModule

/-- Logarithmic homomorphism law `polarLog (u * v) = polarLog u + polarLog v` on
`negNilpotentUnits R`. -/
theorem polarLog_mul (u v : negNilpotentUnits R) :
    polarLog (u * v) = polarLog u + polarLog v :=
  IsNilpotent.log_mul_of_commute (Commute.all _ _)
    (isNilpotent_sub_one_of_negNilpotentUnits u)
    (isNilpotent_sub_one_of_negNilpotentUnits v)

/-- The polar formal logarithm sends inverses in `negNilpotentUnits R` to negatives. -/
@[simp, grind =]
theorem polarLog_inv (u : negNilpotentUnits R) :
    polarLog u⁻¹ = -polarLog u :=
  eq_neg_of_add_eq_zero_left (by rw [← polarLog_mul, inv_mul_cancel, polarLog_one])

/-- Exponentiating `polarLog u` via `TauCeti.nilpotentExpUnit` recovers `(u : R⸨X⸩ˣ)`. -/
@[simp, grind =]
theorem nilpotentExpUnit_polarLog (u : negNilpotentUnits R) :
    TauCeti.nilpotentExpUnit (isNilpotent_polarLog u) = (u : R⸨X⸩ˣ) :=
  Units.nilpotentExpUnit_log (u : R⸨X⸩ˣ) (isNilpotent_sub_one_of_negNilpotentUnits u)

/-- Formal differentiation carries `polarLog u` to `dlog u`: `D(log u) = dlog u`. -/
theorem derivative_polarLog (u : negNilpotentUnits R) :
    derivative R (polarLog u) = dlog (u : R⸨X⸩ˣ) := by
  rw [← dlog_nilpotentExpUnit (isNilpotent_polarLog u), nilpotentExpUnit_polarLog]

end PolarLog

/-! ### Full Contou-Carrère Symbol and Algebraic Identities -/

section ContouCarrereSymbol

variable {R : Type*} [CommRing R] [Algebra ℚ R] [ConnectedSpace (PrimeSpectrum R)]

/-- Nilpotent residue exponent
`θ(f, g) = [X⁻¹](log(f_-) * dlog(g_+) - log(g_-) * dlog(f_+)) ∈ R` of two Laurent units
`f, g : R⸨X⸩ˣ` over a connected commutative `ℚ`-algebra `R`. -/
noncomputable def contouCarrereTheta (f g : R⸨X⸩ˣ) : R :=
  (polarLog (birkhoffNeg f) * dlog (birkhoffPos g : R⸨X⸩ˣ) -
    polarLog (birkhoffNeg g) * dlog (birkhoffPos f : R⸨X⸩ˣ)).coeff (-1)

/-- Explicit formula for `PaperLib.LaurentSeries.contouCarrereTheta`. -/
theorem contouCarrereTheta_def (f g : R⸨X⸩ˣ) :
    contouCarrereTheta f g =
      (polarLog (birkhoffNeg f) * dlog (birkhoffPos g : R⸨X⸩ˣ) -
        polarLog (birkhoffNeg g) * dlog (birkhoffPos f : R⸨X⸩ˣ)).coeff (-1) := by rfl

/-- For any `f, g : R⸨X⸩ˣ`, `contouCarrereTheta f g` is nilpotent in `R`. -/
theorem isNilpotent_contouCarrereTheta (f g : R⸨X⸩ˣ) :
    IsNilpotent (contouCarrereTheta f g) := by
  have hterm (u : negNilpotentUnits R) (v : posPrincipalUnits R) :
      IsNilpotent ((polarLog u * dlog (v : R⸨X⸩ˣ)).coeff (-1)) := by
    rw [coeff_mul]
    exact isNilpotent_sum fun ij _ ↦
      (Commute.all _ _).isNilpotent_mul_right (isNilpotent_coeff_polarLog u ij.1)
  rw [contouCarrereTheta_def, coeff_sub]
  exact (Commute.all _ _).isNilpotent_sub (hterm _ _) (hterm _ _)

/-- **Full Contou-Carrère symbol**
`⟨f, g⟩_CC = (-1)^(ν(f) ν(g)) * c_f^{ν(g)} * c_g^{-ν(f)} * exp(θ(f, g)) ∈ Rˣ` over a commutative
`ℚ`-algebra `R` with connected prime spectrum. -/
noncomputable def contouCarrereSymbol (f g : R⸨X⸩ˣ) : Rˣ :=
  (-1 : Rˣ) ^ (windingNumber f * windingNumber g) *
    birkhoffConst f ^ windingNumber g *
    birkhoffConst g ^ (-windingNumber f) *
    TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f g)

/-- Explicit Birkhoff formula for `PaperLib.LaurentSeries.contouCarrereSymbol`. -/
theorem contouCarrereSymbol_def (f g : R⸨X⸩ˣ) :
    contouCarrereSymbol f g =
      (-1 : Rˣ) ^ (windingNumber f * windingNumber g) *
        birkhoffConst f ^ windingNumber g *
        birkhoffConst g ^ (-windingNumber f) *
        TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f g) := by rfl

private theorem contouCarrereTheta_mul_left (f₁ f₂ g : R⸨X⸩ˣ) :
    contouCarrereTheta (f₁ * f₂) g =
      contouCarrereTheta f₁ g + contouCarrereTheta f₂ g := by
  rw [contouCarrereTheta_def, contouCarrereTheta_def, contouCarrereTheta_def,
    map_mul, map_mul, Subgroup.coe_mul, polarLog_mul, dlog_mul, add_mul, mul_add, ← coeff_add]
  congr 1; ring

private theorem contouCarrereTheta_mul_right (f g₁ g₂ : R⸨X⸩ˣ) :
    contouCarrereTheta f (g₁ * g₂) =
      contouCarrereTheta f g₁ + contouCarrereTheta f g₂ := by
  rw [contouCarrereTheta_def, contouCarrereTheta_def, contouCarrereTheta_def,
    map_mul, map_mul, Subgroup.coe_mul, polarLog_mul, dlog_mul, add_mul, mul_add, ← coeff_add]
  congr 1; ring

private theorem contouCarrereTheta_symm (f g : R⸨X⸩ˣ) :
    contouCarrereTheta g f = -contouCarrereTheta f g := by
  rw [contouCarrereTheta_def, contouCarrereTheta_def, ← coeff_neg, neg_sub]

/-- Left multiplicativity of `contouCarrereSymbol`:
`⟨f₁ * f₂, g⟩_CC = ⟨f₁, g⟩_CC * ⟨f₂, g⟩_CC`. -/
theorem contouCarrereSymbol_mul_left (f₁ f₂ g : R⸨X⸩ˣ) :
    contouCarrereSymbol (f₁ * f₂) g =
      contouCarrereSymbol f₁ g * contouCarrereSymbol f₂ g := by
  have hexp : TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta (f₁ * f₂) g) =
      TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f₁ g) *
        TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f₂ g) :=
    (TauCeti.nilpotentExpUnit_congr (contouCarrereTheta_mul_left f₁ f₂ g) _
      ((Commute.all _ _).isNilpotent_add (isNilpotent_contouCarrereTheta f₁ g)
        (isNilpotent_contouCarrereTheta f₂ g))).trans
      (TauCeti.nilpotentExpUnit_add _ _)
  rw [contouCarrereSymbol_def, contouCarrereSymbol_def, contouCarrereSymbol_def,
    windingNumber_mul, map_mul, add_mul, zpow_add, mul_zpow, neg_add, zpow_add, hexp]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Right multiplicativity of `contouCarrereSymbol`:
`⟨f, g₁ * g₂⟩_CC = ⟨f, g₁⟩_CC * ⟨f, g₂⟩_CC`. -/
theorem contouCarrereSymbol_mul_right (f g₁ g₂ : R⸨X⸩ˣ) :
    contouCarrereSymbol f (g₁ * g₂) =
      contouCarrereSymbol f g₁ * contouCarrereSymbol f g₂ := by
  have hexp : TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f (g₁ * g₂)) =
      TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f g₁) *
        TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f g₂) :=
    (TauCeti.nilpotentExpUnit_congr (contouCarrereTheta_mul_right f g₁ g₂) _
      ((Commute.all _ _).isNilpotent_add (isNilpotent_contouCarrereTheta f g₁)
        (isNilpotent_contouCarrereTheta f g₂))).trans
      (TauCeti.nilpotentExpUnit_add _ _)
  rw [contouCarrereSymbol_def, contouCarrereSymbol_def, contouCarrereSymbol_def,
    windingNumber_mul, map_mul, mul_add, zpow_add, zpow_add, mul_zpow, hexp]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Left identity law `⟨1, g⟩_CC = 1`. -/
@[simp, grind =]
theorem contouCarrereSymbol_one_left (g : R⸨X⸩ˣ) :
    contouCarrereSymbol 1 g = 1 :=
  (MonoidHom.mk' (fun f ↦ contouCarrereSymbol f g)
    (fun f₁ f₂ ↦ contouCarrereSymbol_mul_left f₁ f₂ g)).map_one

/-- Right identity law `⟨f, 1⟩_CC = 1`. -/
@[simp, grind =]
theorem contouCarrereSymbol_one_right (f : R⸨X⸩ˣ) :
    contouCarrereSymbol f 1 = 1 :=
  (MonoidHom.mk' (fun g ↦ contouCarrereSymbol f g)
    (fun g₁ g₂ ↦ contouCarrereSymbol_mul_right f g₁ g₂)).map_one

/-- Left inversion law `⟨f⁻¹, g⟩_CC = ⟨f, g⟩_CC⁻¹`. -/
@[simp, grind =]
theorem contouCarrereSymbol_inv_left (f g : R⸨X⸩ˣ) :
    contouCarrereSymbol f⁻¹ g = (contouCarrereSymbol f g)⁻¹ :=
  (MonoidHom.mk' (fun x ↦ contouCarrereSymbol x g)
    (fun f₁ f₂ ↦ contouCarrereSymbol_mul_left f₁ f₂ g)).map_inv f

/-- Right inversion law `⟨f, g⁻¹⟩_CC = ⟨f, g⟩_CC⁻¹`. -/
@[simp, grind =]
theorem contouCarrereSymbol_inv_right (f g : R⸨X⸩ˣ) :
    contouCarrereSymbol f g⁻¹ = (contouCarrereSymbol f g)⁻¹ :=
  (MonoidHom.mk' (fun y ↦ contouCarrereSymbol f y)
    (fun g₁ g₂ ↦ contouCarrereSymbol_mul_right f g₁ g₂)).map_inv g

/-- Skew-symmetry of `contouCarrereSymbol`: `⟨g, f⟩_CC = ⟨f, g⟩_CC⁻¹`. -/
theorem contouCarrereSymbol_symm (f g : R⸨X⸩ˣ) :
    contouCarrereSymbol g f = (contouCarrereSymbol f g)⁻¹ := by
  have hexp : TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta g f) =
      (TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f g))⁻¹ :=
    (TauCeti.nilpotentExpUnit_congr (contouCarrereTheta_symm f g) _
      (isNilpotent_contouCarrereTheta f g).neg).trans (TauCeti.nilpotentExpUnit_neg _)
  have hsign : (-1 : Rˣ) ^ (windingNumber g * windingNumber f) =
      ((-1 : Rˣ) ^ (windingNumber f * windingNumber g))⁻¹ := by
    have hinv : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) := Units.ext (by simp)
    rw [mul_comm, ← inv_zpow, hinv]
  have hc2 : birkhoffConst g ^ windingNumber f = (birkhoffConst g ^ (-windingNumber f))⁻¹ := by
    rw [zpow_neg, inv_inv]
  rw [contouCarrereSymbol_def, contouCarrereSymbol_def, hsign, hexp,
    zpow_neg (birkhoffConst f) (windingNumber g), hc2]
  simp only [mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Diagonal law `⟨f, f⟩_CC = (-1)^{ν(f)}` for `contouCarrereSymbol`. -/
theorem contouCarrereSymbol_self (f : R⸨X⸩ˣ) :
    contouCarrereSymbol f f = (-1 : Rˣ) ^ windingNumber f := by
  have hexp : TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f f) = 1 :=
    (TauCeti.nilpotentExpUnit_congr (by simp [contouCarrereTheta_def]) _ IsNilpotent.zero).trans
      TauCeti.nilpotentExpUnit_zero
  set n := windingNumber f
  have hcancel : birkhoffConst f ^ n * birkhoffConst f ^ (-n) = 1 :=
    (zpow_add _ _ _).symm.trans (by rw [add_neg_cancel, zpow_zero])
  obtain ⟨m, hm⟩ : ∃ m : ℤ, n * n - n = 2 * m := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (2 * k - 1), by rw [hk]; ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [hk]; ring⟩
  have hpar : (-1 : Rˣ) ^ (n * n) = (-1 : Rˣ) ^ n := by
    have h2 : (-1 : Rˣ) ^ (2 * m) = 1 := by
      rw [zpow_mul, show (-1 : Rˣ) ^ (2 : ℤ) = 1 from Units.ext (by simp), one_zpow]
    calc (-1 : Rˣ) ^ (n * n) = (-1 : Rˣ) ^ (2 * m + n) := by rw [← hm]; ring_nf
      _ = (-1 : Rˣ) ^ (2 * m) * (-1 : Rˣ) ^ n := zpow_add _ _ _
      _ = (-1 : Rˣ) ^ n := by rw [h2, one_mul]
  rw [contouCarrereSymbol_def, hexp, mul_one, mul_assoc, hcancel, mul_one, hpar]

/-- Alternating anti-diagonal law `⟨f, -f⟩_CC = 1` for `contouCarrereSymbol`. -/
@[simp, grind =]
theorem contouCarrereSymbol_neg_self (f : R⸨X⸩ˣ) :
    contouCarrereSymbol f (-f) = 1 := by
  have hneg : (-f : R⸨X⸩ˣ) = constUnit (-1 : Rˣ) * f := Units.ext (by simp)
  have hexp0 :
      TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f (constUnit (-1 : Rˣ))) = 1 :=
    (TauCeti.nilpotentExpUnit_congr (by simp [contouCarrereTheta_def]) _
      IsNilpotent.zero).trans TauCeti.nilpotentExpUnit_zero
  have hfm1 : contouCarrereSymbol f (constUnit (-1 : Rˣ)) = (-1 : Rˣ) ^ windingNumber f := by
    have hinv : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) := Units.ext (by simp)
    rw [contouCarrereSymbol_def, windingNumber_constUnit, birkhoffConst_constUnit,
      mul_zero, zpow_zero, zpow_zero, one_mul, one_mul, hexp0, mul_one,
      zpow_neg, ← inv_zpow, hinv]
  rw [hneg, contouCarrereSymbol_mul_right, hfm1, contouCarrereSymbol_self, ← zpow_add,
    ← two_mul, zpow_mul, show (-1 : Rˣ) ^ (2 : ℤ) = 1 from Units.ext (by simp), one_zpow]

end ContouCarrereSymbol

private theorem coeff_neg_one_integralProj_mul_dlog_posPrincipalUnits {R : Type*} [CommRing R]
    (h : R⸨X⸩) (u : posPrincipalUnits R) :
    (integralProj R h * dlog (u : R⸨X⸩ˣ)).coeff (-1) = 0 := by
  obtain ⟨p1, -, hp1⟩ := mem_posPrincipalUnits_iff_exists_powerSeries.mp u.2
  obtain ⟨p2, -, hp2⟩ := mem_posPrincipalUnits_iff_exists_powerSeries.mp (inv_mem u.2)
  rw [← coe_toPowerSeriesLinearMap_eq_integralProj, dlog_def, ← hp1, ← hp2,
    ← PowerSeries.coe_derivative, ← PowerSeries.coe_mul, ← PowerSeries.coe_mul,
    PowerSeries.coeff_coe]
  simp

private theorem coeff_neg_one_mul_dlog_negNilpotentUnits_of_mem_polarSubmodule
    {R : Type*} [CommRing R] [Algebra ℚ R] {h : R⸨X⸩} (hh : h ∈ polarSubmodule R R)
    (v : negNilpotentUnits R) :
    (h * dlog (v : R⸨X⸩ˣ)).coeff (-1) = 0 := by
  rw [← derivative_polarLog]
  exact coeff_eq_zero_of_mem_polarCutoffSubmodule (mul_mem_polarCutoffSubmodule_neg_one hh
    fun n hn ↦ by
      rw [coeff_derivative, coeff_eq_zero_of_mem_polarCutoffSubmodule
        (polarLog_mem_polarSubmodule v) (by omega), smul_zero]) le_rfl

/-! ### Base-Change Functoriality and Specializations -/

section FunctorialityAndSpecializations

private theorem mapRingHom_polarLog {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (ρ : R →+* S) (u : negNilpotentUnits R) (uS : negNilpotentUnits S)
    (huS : (uS : S⸨X⸩ˣ) = Units.map (HahnSeries.mapRingHom ρ).toMonoidHom (u : R⸨X⸩ˣ)) :
    HahnSeries.mapRingHom ρ (polarLog u) = polarLog uS := by
  obtain ⟨M, hM⟩ := isNilpotent_sub_one_of_negNilpotentUnits u
  have hsub : ((uS : S⸨X⸩ˣ) : S⸨X⸩) - 1 =
      HahnSeries.mapRingHom ρ (((u : R⸨X⸩ˣ) : R⸨X⸩) - 1) := by
    rw [huS, map_sub, map_one]; rfl
  have hMS : (((uS : S⸨X⸩ˣ) : S⸨X⸩) - 1) ^ M = 0 := by rw [hsub, ← map_pow, hM, map_zero]
  rw [polarLog_eq_sum u hM, polarLog_eq_sum uS hMS, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ HahnSeries.ext (funext fun n ↦ ?_)
  rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
    Algebra.smul_def, Algebra.smul_def, RingHom.map_mul, RingHom.map_rat_algebraMap, hsub,
    ← map_pow, HahnSeries.coeff_mapRingHom]

/-- **Base-change functoriality of `contouCarrereSymbol`** along any ring homomorphism `ρ : R →+* S`
between commutative `ℚ`-algebras with connected prime spectra. -/
theorem contouCarrereSymbol_map {R S : Type*} [CommRing R] [Algebra ℚ R]
    [ConnectedSpace (PrimeSpectrum R)] [CommRing S] [Algebra ℚ S]
    [ConnectedSpace (PrimeSpectrum S)] (ρ : R →+* S) (f g : R⸨X⸩ˣ) :
    contouCarrereSymbol
      (Units.map (HahnSeries.mapRingHom ρ).toMonoidHom f)
      (Units.map (HahnSeries.mapRingHom ρ).toMonoidHom g) =
      Units.map ρ.toMonoidHom (contouCarrereSymbol f g) := by
  obtain ⟨hf_neg, hf_wn, hf_c, hf_pos⟩ := birkhoff_mapRingHom ρ f
  obtain ⟨hg_neg, hg_wn, hg_c, hg_pos⟩ := birkhoff_mapRingHom ρ g
  set fS := Units.map (HahnSeries.mapRingHom ρ).toMonoidHom f
  set gS := Units.map (HahnSeries.mapRingHom ρ).toMonoidHom g
  have htheta : contouCarrereTheta fS gS = ρ (contouCarrereTheta f g) := by
    rw [contouCarrereTheta_def, contouCarrereTheta_def,
      ← HahnSeries.coeff_mapRingHom (f := ρ), map_sub, map_mul, map_mul,
      mapRingHom_polarLog ρ (birkhoffNeg f) (birkhoffNeg fS) hf_neg,
      mapRingHom_polarLog ρ (birkhoffNeg g) (birkhoffNeg gS) hg_neg,
      mapRingHom_dlog, mapRingHom_dlog, ← hg_pos, ← hf_pos]
  have hexp : TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta fS gS) =
      Units.map ρ.toMonoidHom (TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f g)) :=
    (TauCeti.nilpotentExpUnit_congr htheta _ _).trans (TauCeti.nilpotentExpUnit_map ρ _).symm
  have hneg1 : Units.map ρ.toMonoidHom (-1 : Rˣ) = (-1 : Sˣ) := Units.ext (by simp)
  rw [contouCarrereSymbol_def, contouCarrereSymbol_def, hf_wn, hg_wn, hf_c, hg_c, hexp,
    map_mul, map_mul, map_mul, map_zpow, map_zpow, map_zpow, hneg1]

/-- **Field specialization**: over any characteristic-zero field `K`, `contouCarrereSymbol`
reduces identically to `laurentTameSymbol`. -/
@[simp, grind =]
theorem contouCarrereSymbol_eq_laurentTameSymbol {K : Type*} [Field K] [CharZero K]
    (f g : K⸨X⸩ˣ) :
    contouCarrereSymbol f g = laurentTameSymbol f g := by
  have hexp : TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta f g) = 1 :=
    (TauCeti.nilpotentExpUnit_congr (by
      rw [contouCarrereTheta_def, Subsingleton.elim (birkhoffNeg f) 1,
        Subsingleton.elim (birkhoffNeg g) 1, polarLog_one, zero_mul, zero_mul, sub_self,
        coeff_zero]) _ IsNilpotent.zero).trans TauCeti.nilpotentExpUnit_zero
  rw [contouCarrereSymbol_def, laurentTameSymbol_def, windingNumber_eq_order,
    windingNumber_eq_order, birkhoffConst_eq_leadingCoeffUnit,
    birkhoffConst_eq_leadingCoeffUnit, hexp, mul_one]

/-- **Dual-number specialization**: over `DualNumber K` for any characteristic-zero field `K`,
evaluating `contouCarrereSymbol` on `dualNumberPerturbUnit h` (`1 + ε h`) and the scalar lift of
`u : K⸨X⸩ˣ` recovers `dualContouCarrere h u` (`1 + ε [X⁻¹](h * dlog u)`) for *every* `h` and `u`. -/
theorem contouCarrereSymbol_dualNumberPerturbUnit {K : Type*} [Field K] [CharZero K]
    (h : K⸨X⸩) (u : K⸨X⸩ˣ) :
    contouCarrereSymbol (dualNumberPerturbUnit h)
      (Units.map (HahnSeries.mapRingHom (algebraMap K (DualNumber K))).toMonoidHom u) =
      dualContouCarrere h u := by
  set ι : K →+* DualNumber K := algebraMap K (DualNumber K)
  set uD := Units.map (HahnSeries.mapRingHom ι).toMonoidHom u
  obtain ⟨hu_neg, hu_wn, _, hu_pos⟩ := birkhoff_mapRingHom ι u
  have hu_neg_one : birkhoffNeg uD = 1 :=
    Subtype.ext <| by
      rw [hu_neg, Subsingleton.elim (birkhoffNeg u) 1, OneMemClass.coe_one, map_one,
        OneMemClass.coe_one]
  let hD : (DualNumber K)⸨X⸩ := HahnSeries.mapRingHom ι h
  let pNeg : (DualNumber K)⸨X⸩ := (DualNumber.eps : DualNumber K) • polarProj (DualNumber K) hD
  have hpNeg_sq : pNeg ^ 2 = 0 := by
    dsimp only [pNeg]
    rw [sq, ← HahnSeries.C_mul_eq_smul]
    calc (HahnSeries.C (DualNumber.eps : DualNumber K) * polarProj (DualNumber K) hD) *
          (HahnSeries.C (DualNumber.eps : DualNumber K) * polarProj (DualNumber K) hD)
        = (HahnSeries.C (DualNumber.eps : DualNumber K) *
            HahnSeries.C (DualNumber.eps : DualNumber K)) *
            (polarProj (DualNumber K) hD * polarProj (DualNumber K) hD) := by ring
      _ = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero, zero_mul]
  have hlog_f : polarLog (birkhoffNeg (dualNumberPerturbUnit h)) = pNeg := by
    have hsub : (((birkhoffNeg (dualNumberPerturbUnit h) : negNilpotentUnits (DualNumber K)) :
        (DualNumber K)⸨X⸩ˣ) : (DualNumber K)⸨X⸩) - 1 = pNeg := by
      rw [val_birkhoffNeg_dualNumberPerturbUnit]
      dsimp only [pNeg, hD, ι]; ring
    rw [polarLog_eq_sum _ (M := 2) (by rw [hsub]; exact hpNeg_sq),
      show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton, hsub]
    simp
  have hpolar_hD : polarProj (DualNumber K) hD = HahnSeries.mapRingHom ι (polarProj K h) := by
    refine HahnSeries.ext (funext fun n ↦ ?_)
    rw [coeff_polarProj, HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom, coeff_polarProj]
    split_ifs <;> simp
  have htheta : contouCarrereTheta (dualNumberPerturbUnit h) uD =
      DualNumber.eps * ι ((polarProj K h * dlog (birkhoffPos u : K⸨X⸩ˣ)).coeff (-1)) := by
    rw [contouCarrereTheta_def, hlog_f, hu_neg_one, polarLog_one, zero_mul, sub_zero,
      hu_pos, ← mapRingHom_dlog]
    dsimp only [pNeg]
    rw [← HahnSeries.C_mul_eq_smul, hpolar_hD, mul_assoc, ← map_mul,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_mapRingHom]
  have hexp_val :
      (TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta (dualNumberPerturbUnit h) uD) :
      DualNumber K) =
      1 + DualNumber.eps * ι ((polarProj K h * dlog (birkhoffPos u : K⸨X⸩ˣ)).coeff (-1)) := by
    rw [TauCeti.nilpotentExpUnit_eq_sum _ (M := 2)
        (by rw [htheta, mul_pow, DualNumber.eps_pow_two, zero_mul]),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [htheta]
  have hc_pow : ((birkhoffConst (dualNumberPerturbUnit h) ^ windingNumber u :
      (DualNumber K)ˣ) : DualNumber K) =
      1 + DualNumber.eps * ι (windingNumber u • h.coeff 0) := by
    have hu_eq : birkhoffConst (dualNumberPerturbUnit h) =
        dualContouCarrere (single 0 (h.coeff 0)) (singleUnit K 1) := Units.ext <| by
      rw [val_birkhoffConst_dualNumberPerturbUnit, dualContouCarrere_singleUnit_one,
        coeff_single_same]
    let hom : Multiplicative ℤ →* (DualNumber K)ˣ :=
      MonoidHom.mk' (fun m ↦ dualContouCarrere (single 0 (Multiplicative.toAdd m • h.coeff 0))
        (singleUnit K 1)) fun x y ↦ by
          rw [toAdd_mul, add_zsmul, single_add, dualContouCarrere_add_left]
    have hz := hom.map_zpow (Multiplicative.ofAdd 1) (windingNumber u)
    have h1 : hom (Multiplicative.ofAdd 1) = birkhoffConst (dualNumberPerturbUnit h) := by
      simp [hu_eq, hom]
    rw [← ofAdd_zsmul, zsmul_one, h1] at hz
    rw [← hz]; simp [hom, ι]
  have hdlog_split : (h * dlog u).coeff (-1) =
      windingNumber u • h.coeff 0 + (polarProj K h * dlog (birkhoffPos u : K⸨X⸩ˣ)).coeff (-1) := by
    have hu_fac := birkhoff_factorization u
    rw [Subsingleton.elim (birkhoffNeg u) 1, OneMemClass.coe_one, one_mul] at hu_fac
    conv_lhs => rw [← hu_fac]
    rw [dlog_mul, dlog_mul, dlog_singleUnit, dlog_constUnit, add_zero, mul_add, coeff_add]
    congr 1
    · rw [mul_comm h, coeff_single_mul, sub_neg_eq_add, neg_add_cancel, zsmul_eq_mul, mul_comm]
    · conv_lhs => rw [← polarProj_add_integralProj_apply K h]
      rw [add_mul, coeff_add, coeff_neg_one_integralProj_mul_dlog_posPrincipalUnits, add_zero]
  ext1
  rw [contouCarrereSymbol_def, windingNumber_dualNumberPerturbUnit, hu_wn, zero_mul, neg_zero,
    zpow_zero, zpow_zero, one_mul, mul_one, Units.val_mul, hc_pow, hexp_val,
    val_dualContouCarrere, hdlog_split]
  exact one_add_eps_mul_one_add_eps _ _

end FunctorialityAndSpecializations

/-! ### Formal Coordinate-Change Invariance of the Contou-Carrère Symbol -/

section FormalCoordinateInvariance

private theorem isNilpotent_of_mem_ideal {S : Type*} [CommRing S] {I : Ideal S} {N : ℕ}
    (hIN : I ^ N = ⊥) {W : S⸨X⸩} (hW : ∀ m : ℤ, W.coeff m ∈ I) : IsNilpotent W := by
  have hpow (s : ℕ) : ∀ m : ℤ, (W ^ s).coeff m ∈ I ^ s := by
    induction s with
    | zero =>
      intro m; rw [_root_.pow_zero, _root_.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ s ih =>
      intro m; rw [_root_.pow_succ, _root_.pow_succ, coeff_mul]
      exact Submodule.sum_mem _ fun ij _ ↦ Ideal.mul_mem_mul (ih ij.1) (hW ij.2)
  exact ⟨N, HahnSeries.ext (funext fun m ↦ by
    rw [coeff_zero]; exact Ideal.mem_bot.mp (hIN ▸ hpow N m))⟩

private theorem nilpotentExp_sub_one_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R] {W : R⸨X⸩}
    (hW : IsNilpotent W) {M : ℕ} (hM : W ^ M = 0) :
    ((TauCeti.nilpotentExpUnit hW : R⸨X⸩ˣ) : R⸨X⸩) - 1 =
      ∑ m ∈ Finset.range M, algebraMap ℚ R⸨X⸩ (Nat.factorial (m + 1) : ℚ)⁻¹ * W ^ (m + 1) := by
  have hM1 : W ^ (M + 1) = 0 := pow_eq_zero_of_le (by omega) hM
  rw [@TauCeti.nilpotentExpUnit_eq_sum R⸨X⸩ _ _ _ hW _ hM1, Finset.sum_range_succ']
  have h0 : @HSMul.hSMul ℚ R⸨X⸩ R⸨X⸩ (@instHSMul ℚ R⸨X⸩ Algebra.toSMul)
      (Nat.factorial 0 : ℚ)⁻¹ (W ^ 0) = 1 := by simp [Algebra.smul_def]
  rw [h0, add_sub_cancel_right]; rfl

private theorem nilpotentExp_mem_negNilpotentUnits {R : Type*} [CommRing R] [Algebra ℚ R]
    {W : R⸨X⸩} (hW : IsNilpotent W) (hW_polar : W ∈ polarSubmodule R R)
    (hW_nil : ∀ m : ℤ, IsNilpotent (W.coeff m)) :
    TauCeti.nilpotentExpUnit hW ∈ negNilpotentUnits R := by
  rw [mem_negNilpotentUnits_iff]
  have ⟨M, hM⟩ := hW
  have hexp_sub := nilpotentExp_sub_one_eq_sum hW hM
  have hsub_polar : ((TauCeti.nilpotentExpUnit hW : R⸨X⸩ˣ) : R⸨X⸩) - 1 ∈ polarSubmodule R R := by
    rw [hexp_sub]; refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul]
    exact (polarSubmodule R R).smul_mem _ (pow_succ_mem_polarSubmodule hW_polar m)
  refine ⟨fun n hn ↦ coeff_eq_zero_of_mem_polarCutoffSubmodule hsub_polar hn, fun n hn ↦ ?_⟩
  have hc : ((TauCeti.nilpotentExpUnit hW : R⸨X⸩ˣ) : R⸨X⸩).coeff n =
      (((TauCeti.nilpotentExpUnit hW : R⸨X⸩ˣ) : R⸨X⸩) - 1).coeff n := by simp [hn.ne]
  rw [hc, hexp_sub, coeff_sum]
  refine isNilpotent_sum fun m _ ↦ ?_
  rw [TauCeti.laurentSeries_algebraMap_mul_eq_smul, HahnSeries.coeff_smul]
  exact (isNilpotent_coeff_pow_succ hW_nil m n).smul _

private theorem polarLog_nilpotentExpUnit {R : Type*} [CommRing R] [Algebra ℚ R]
    {W : R⸨X⸩} (hW : IsNilpotent W) (hW_polar : W ∈ polarSubmodule R R)
    (hW_nil : ∀ m : ℤ, IsNilpotent (W.coeff m)) :
    polarLog ⟨TauCeti.nilpotentExpUnit hW,
      nilpotentExp_mem_negNilpotentUnits hW hW_polar hW_nil⟩ = W := by
  have hcoe : ((((⟨TauCeti.nilpotentExpUnit hW,
      nilpotentExp_mem_negNilpotentUnits hW hW_polar hW_nil⟩ :
      negNilpotentUnits R) : R⸨X⸩ˣ) : R⸨X⸩)) =
      @IsNilpotent.exp R⸨X⸩ _ Algebra.toModule W :=
    @TauCeti.coe_nilpotentExpUnit R⸨X⸩ _ _ _ hW
  rw [polarLog, hcoe]
  exact IsNilpotent.log_exp hW

private theorem nilpotentExp_mem_posPrincipalUnits {R : Type*} [CommRing R] [Algebra ℚ R]
    {W : R⸨X⸩} (hW : IsNilpotent W) (hW_pos : ∀ n ≤ 0, W.coeff n = 0) :
    TauCeti.nilpotentExpUnit hW ∈ posPrincipalUnits R := by
  rw [mem_posPrincipalUnits_iff]
  have hW_mem : W ∈ TauCeti.LaurentSeries.lattice R R 1 :=
    TauCeti.LaurentSeries.mem_lattice_iff.mpr fun n hn ↦ hW_pos n (by omega)
  have hpow_mem (m : ℕ) : W ^ (m + 1) ∈ TauCeti.LaurentSeries.lattice R R 1 := by
    induction m with
    | zero => simpa using hW_mem
    | succ m ih =>
      rw [_root_.pow_succ]
      have hmul := TauCeti.LaurentSeries.mul_mem_lattice ih hW_mem
      exact TauCeti.LaurentSeries.mem_lattice_iff.mpr fun n hn ↦
        TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hmul (by omega)
  have ⟨M, hM⟩ := hW
  have hexp : ((TauCeti.nilpotentExpUnit hW : R⸨X⸩ˣ) : R⸨X⸩) =
      (∑ m ∈ Finset.range M,
        algebraMap ℚ R⸨X⸩ (Nat.factorial (m + 1) : ℚ)⁻¹ * W ^ (m + 1)) + 1 :=
    eq_add_of_sub_eq (nilpotentExp_sub_one_eq_sum hW hM)
  have hsum_mem :
      (∑ m ∈ Finset.range M, algebraMap ℚ R⸨X⸩ (Nat.factorial (m + 1) : ℚ)⁻¹ * W ^ (m + 1)) ∈
        TauCeti.LaurentSeries.lattice R R 1 := by
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul]
    exact (TauCeti.LaurentSeries.lattice R R 1).smul_mem _ (hpow_mem m)
  refine ⟨fun n hn ↦ ?_, ?_⟩ <;>
    rw [hexp, coeff_add,
      TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hsum_mem (by omega), zero_add] <;>
    [simp [hn.ne]; simp]

private theorem constUnit_nilpotentExpUnit {R : Type*} [CommRing R] [Algebra ℚ R] {c : R}
    (hc : IsNilpotent c) (hc0 : IsNilpotent (single (0 : ℤ) c : R⸨X⸩)) :
    constUnit (TauCeti.nilpotentExpUnit hc) = TauCeti.nilpotentExpUnit hc0 := by
  have hsingle : (single (0 : ℤ) c : R⸨X⸩) = algebraMap R R⸨X⸩ c := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply]
  rw [constUnit_eq_map_algebraMap, TauCeti.nilpotentExpUnit_map]
  exact TauCeti.nilpotentExpUnit_congr hsingle.symm _ _
section ConnectedRatCoord
variable {R : Type*} [CommRing R] [Algebra ℚ R] [ConnectedSpace (PrimeSpectrum R)]

private theorem contouCarrereSymbol_singleUnit_constUnit_pos
    (a b : ℤ) (c₁ c₂ : Rˣ) (v₁ v₂ : posPrincipalUnits R) :
    contouCarrereSymbol
      (singleUnit R a * constUnit c₁ * (v₁ : R⸨X⸩ˣ))
      (singleUnit R b * constUnit c₂ * (v₂ : R⸨X⸩ˣ)) =
      (-1 : Rˣ) ^ (a * b) * c₁ ^ b * c₂ ^ (-a) := by
  have hexp : TauCeti.nilpotentExpUnit (isNilpotent_contouCarrereTheta
      (singleUnit R a * constUnit c₁ * (v₁ : R⸨X⸩ˣ))
      (singleUnit R b * constUnit c₂ * (v₂ : R⸨X⸩ˣ))) = 1 :=
    (TauCeti.nilpotentExpUnit_congr (by simp [contouCarrereTheta_def]) _
      IsNilpotent.zero).trans TauCeti.nilpotentExpUnit_zero
  simp [contouCarrereSymbol_def, hexp]

private theorem contouCarrereSymbol_negNilpotentUnits_left (u : negNilpotentUnits R)
    (g : R⸨X⸩ˣ) :
    ∃ hres : IsNilpotent ((polarLog u * dlog g).coeff (-1)),
      contouCarrereSymbol (u : R⸨X⸩ˣ) g = TauCeti.nilpotentExpUnit hres := by
  have hres : IsNilpotent ((polarLog u * dlog g).coeff (-1)) := by
    rw [coeff_mul]
    exact isNilpotent_sum fun ij _ ↦
      (Commute.all _ _).isNilpotent_mul_right (isNilpotent_coeff_polarLog u ij.1)
  refine ⟨hres, ?_⟩
  have htheta : contouCarrereTheta (u : R⸨X⸩ˣ) g = (polarLog u * dlog g).coeff (-1) := by
    rw [contouCarrereTheta_def, birkhoffNeg_coe_negNilpotentUnits,
      birkhoffPos_coe_negNilpotentUnits, OneMemClass.coe_one, dlog_one, mul_zero, sub_zero]
    conv_rhs => rw [← birkhoff_factorization g]
    rw [dlog_mul, dlog_mul, dlog_mul, dlog_constUnit, add_zero, dlog_singleUnit,
      mul_add, mul_add, coeff_add, coeff_add]
    have h1 := coeff_neg_one_mul_dlog_negNilpotentUnits_of_mem_polarSubmodule
      (polarLog_mem_polarSubmodule u) (birkhoffNeg g)
    have h2 : (polarLog u * single (-1) (windingNumber g : R)).coeff (-1) = 0 := by
      rw [mul_comm, coeff_single_mul, sub_neg_eq_add, neg_add_cancel,
        coeff_eq_zero_of_mem_polarCutoffSubmodule (polarLog_mem_polarSubmodule u) le_rfl, mul_zero]
    rw [h1, h2, add_zero, zero_add]
  rw [contouCarrereSymbol_def, windingNumber_coe_negNilpotentUnits, zero_mul, neg_zero,
    zpow_zero, zpow_zero, birkhoffConst_coe_negNilpotentUnits, one_zpow, one_mul, one_mul, one_mul]
  exact TauCeti.nilpotentExpUnit_congr htheta _ hres

private theorem contouCarrereSymbol_laurentSubst_negNilpotentUnits_left
    (φ : TauCeti.FormalCoordinate R) (u : negNilpotentUnits R) (g : R⸨X⸩ˣ) :
    contouCarrereSymbol
      (Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom (u : R⸨X⸩ˣ))
      (Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom g) =
      contouCarrereSymbol (u : R⸨X⸩ˣ) g := by
  classical
  -- Step 1: Bound all coefficients of `W = σ_φ(log_-(u))` inside a nilpotent finitely generated
  -- ideal `I ≤ nilradical R`, and split `W = W_- + w_0 + W_+` into polar, constant, and positive
  -- nilpotent parts.
  let L : R⸨X⸩ := polarLog u
  have hL_polar : L ∈ polarSubmodule R R := polarLog_mem_polarSubmodule u
  have hL_sum : L = ∑ m ∈ Finset.Ico L.order 0, single m (L.coeff m) :=
    eq_sum_Ico_of_forall_ge_coeff_eq_zero fun _ hm ↦
      coeff_eq_zero_of_mem_polarCutoffSubmodule hL_polar hm
  let S : Finset R := (Finset.Ico L.order 0).image fun m ↦ L.coeff m
  let I : Ideal R := Ideal.span (S : Set R)
  have hI_nil : I ≤ nilradical R := Ideal.span_le.mpr fun x hx ↦ by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact mem_nilradical.mpr (isNilpotent_coeff_polarLog u m)
  obtain ⟨N, hIN⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical ⟨S, rfl⟩).mpr hI_nil
  have hIN_bot : I ^ N = ⊥ := by rwa [Ideal.zero_eq_bot] at hIN
  let W : R⸨X⸩ := φ.laurentSubstAlgEquiv L
  have hW_mem_I (n : ℤ) : W.coeff n ∈ I := by
    dsimp only [W]; rw [hL_sum, map_sum, coeff_sum]
    refine Submodule.sum_mem I fun m hm ↦ ?_
    rw [TauCeti.FormalCoordinate.laurentSubstAlgEquiv_single, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (Ideal.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨m, hm, rfl⟩)))
  let W_neg : R⸨X⸩ := polarProj R W
  let w_0 : R := W.coeff 0
  let W_pos : R⸨X⸩ := tailCutoffProj R 1 W
  have hW_split : W = W_neg + single 0 w_0 + W_pos :=
    (polarProj_add_single_zero_add_tailCutoffProj_one R W).symm
  have hW_nil : IsNilpotent W := isNilpotent_of_mem_ideal hIN_bot hW_mem_I
  have hWneg_nil : IsNilpotent W_neg := isNilpotent_of_mem_ideal hIN_bot fun n ↦ by
    dsimp only [W_neg]; rw [coeff_polarProj]; split_ifs <;> [exact hW_mem_I n; exact I.zero_mem]
  have hw0_nil : IsNilpotent w_0 := mem_nilradical.mp (hI_nil (hW_mem_I 0))
  have hW0_nil : IsNilpotent (single (0 : ℤ) w_0 : R⸨X⸩) := by
    obtain ⟨k, hk⟩ := hw0_nil; exact ⟨k, by rw [single_pow, smul_zero, hk, single_eq_zero]⟩
  have hWpos_nil : IsNilpotent W_pos := isNilpotent_of_mem_ideal hIN_bot fun n ↦ by
    dsimp only [W_pos]; rw [coeff_tailCutoffProj]
    split_ifs <;> [exact hW_mem_I n; exact I.zero_mem]
  have hWneg_polar : W_neg ∈ polarSubmodule R R := polarCutoffProj_mem_polarCutoffSubmodule R 0 W
  have hWneg_coeff_nil (n : ℤ) : IsNilpotent (W_neg.coeff n) := by
    dsimp only [W_neg]; rw [coeff_polarProj]
    split_ifs <;> [exact mem_nilradical.mp (hI_nil (hW_mem_I n)); exact IsNilpotent.zero]
  -- Step 2: Identify the Birkhoff factors of `σ_φ(u) = exp(W_-) * exp(w_0) * exp(W_+)`.
  let uNegW : negNilpotentUnits R :=
    ⟨TauCeti.nilpotentExpUnit hWneg_nil,
      nilpotentExp_mem_negNilpotentUnits hWneg_nil hWneg_polar hWneg_coeff_nil⟩
  let uPosW : posPrincipalUnits R :=
    ⟨TauCeti.nilpotentExpUnit hWpos_nil, nilpotentExp_mem_posPrincipalUnits hWpos_nil fun n hn ↦ by
      dsimp only [W_pos]; rw [coeff_tailCutoffProj, ite_eq_right (by omega)]⟩
  let σu := Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom (u : R⸨X⸩ˣ)
  let σg := Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom g
  have hfac_σu :
      birkhoffDecompMulEquiv R (uNegW, 1, TauCeti.nilpotentExpUnit hw0_nil, uPosW) = σu := by
    have hσu_exp : σu = TauCeti.nilpotentExpUnit hW_nil := by
      have hmap := TauCeti.nilpotentExpUnit_map φ.laurentSubstAlgEquiv.toRingEquiv.toRingHom
        (isNilpotent_polarLog u)
      rw [nilpotentExpUnit_polarLog u] at hmap
      exact hmap.trans (TauCeti.nilpotentExpUnit_congr rfl _ _)
    rw [birkhoffDecompMulEquiv_apply, toAdd_one, singleUnit_zero, mul_one, hσu_exp,
      constUnit_nilpotentExpUnit hw0_nil hW0_nil]
    dsimp only [uNegW, uPosW]
    rw [← TauCeti.nilpotentExpUnit_add, ← TauCeti.nilpotentExpUnit_add]
    exact TauCeti.nilpotentExpUnit_congr hW_split.symm _ _
  have hsymm := (birkhoffDecompMulEquiv R).symm_apply_apply
    (uNegW, 1, TauCeti.nilpotentExpUnit hw0_nil, uPosW)
  rw [hfac_σu, birkhoffDecompMulEquiv_symm_apply] at hsymm
  have hb_neg : birkhoffNeg σu = uNegW := congrArg Prod.fst hsymm
  have hb_wn : windingNumber σu = 0 := by
    simpa [windingNumberHom_apply] using congrArg (fun x ↦ Multiplicative.toAdd x.2.1) hsymm
  have hb_c : birkhoffConst σu = TauCeti.nilpotentExpUnit hw0_nil :=
    congrArg (fun x ↦ x.2.2.1) hsymm
  have hb_pos : birkhoffPos σu = uPosW := congrArg (fun x ↦ x.2.2.2) hsymm
  -- Step 3: Integrate by parts to match `ν(σ_φ g) • w_0 + θ(σ_φ u, σ_φ g)` with
  -- `[X⁻¹](W * dlog(σ_φ g))` and apply residue invariance of `1`-forms.
  have hibp : (polarLog (birkhoffNeg σg) * derivative R W_pos).coeff (-1) =
      -(W_pos * dlog (birkhoffNeg σg : R⸨X⸩ˣ)).coeff (-1) := by
    have hd : (derivative R (polarLog (birkhoffNeg σg) * W_pos)).coeff (-1) = 0 :=
      coeff_neg_one_derivative _
    rw [derivative_mul, coeff_add, derivative_polarLog, mul_comm _ W_pos] at hd
    linear_combination hd
  have hsum_exp :
      windingNumber σg • w_0 + contouCarrereTheta σu σg = (W * dlog σg).coeff (-1) := by
    rw [contouCarrereTheta_def, hb_neg, hb_pos,
      polarLog_nilpotentExpUnit hWneg_nil hWneg_polar hWneg_coeff_nil,
      dlog_nilpotentExpUnit hWpos_nil, coeff_sub, hibp, sub_neg_eq_add]
    conv_rhs => rw [hW_split, ← birkhoff_factorization σg]
    rw [dlog_mul, dlog_mul, dlog_mul, dlog_constUnit, add_zero, dlog_singleUnit]
    have hA1 := coeff_neg_one_mul_dlog_negNilpotentUnits_of_mem_polarSubmodule
      hWneg_polar (birkhoffNeg σg)
    have hA2 : (W_neg * single (-1) (windingNumber σg : R)).coeff (-1) = 0 := by
      rw [mul_comm, coeff_single_mul, sub_neg_eq_add, neg_add_cancel,
        coeff_eq_zero_of_mem_polarCutoffSubmodule hWneg_polar le_rfl, mul_zero]
    have hB1 : (single 0 w_0 * dlog (birkhoffNeg σg : R⸨X⸩ˣ)).coeff (-1) = 0 := by
      rw [coeff_single_mul, sub_zero, coeff_neg_one_dlog_coe_negNilpotentUnits, mul_zero]
    have hB2 : (single 0 w_0 * single (-1) (windingNumber σg : R)).coeff (-1) =
        windingNumber σg • w_0 := by
      rw [coeff_single_mul, sub_zero, coeff_single_same, zsmul_eq_mul, mul_comm]
    have hB3 : (single 0 w_0 * dlog (birkhoffPos σg : R⸨X⸩ˣ)).coeff (-1) = 0 := by
      rw [coeff_single_mul, sub_zero, coeff_neg_one_dlog_coe_posPrincipalUnits, mul_zero]
    have hC2 : (W_pos * single (-1) (windingNumber σg : R)).coeff (-1) = 0 := by
      dsimp only [W_pos]
      rw [mul_comm, coeff_single_mul, sub_neg_eq_add, neg_add_cancel,
        coeff_tailCutoffProj_of_lt (by omega), mul_zero]
    have hC3 : (W_pos * dlog (birkhoffPos σg : R⸨X⸩ˣ)).coeff (-1) = 0 := by
      have hWp_int : integralProj R W_pos = W_pos :=
        tailCutoffProj_eq_self_of_mem R (TauCeti.LaurentSeries.mem_lattice_iff.mpr fun n hn ↦ by
          dsimp only [W_pos]; rw [coeff_tailCutoffProj, ite_eq_right (by omega)])
      rw [← hWp_int]
      exact coeff_neg_one_integralProj_mul_dlog_posPrincipalUnits W_pos (birkhoffPos σg)
    simp only [add_mul, mul_add, coeff_add, hA1, hA2, hB1, hB2, hB3, hC2, hC3, add_zero, zero_add]
    abel
  have hres_inv : (W * dlog σg).coeff (-1) = (L * dlog g).coeff (-1) := by
    dsimp only [W, σg]
    rw [TauCeti.FormalCoordinate.dlog_map_laurentSubstAlgEquiv, ← mul_assoc, ← map_mul,
      TauCeti.FormalCoordinate.coeff_neg_one_laurentSubstAlgEquiv_mul_derivative]
  have hc_zpow : TauCeti.nilpotentExpUnit hw0_nil ^ windingNumber σg =
      TauCeti.nilpotentExpUnit (hw0_nil.smul (windingNumber σg)) :=
    TauCeti.nilpotentExpUnit_zpow hw0_nil (windingNumber σg)
  obtain ⟨hres, hrhs⟩ := contouCarrereSymbol_negNilpotentUnits_left u g
  change contouCarrereSymbol σu σg = contouCarrereSymbol (u : R⸨X⸩ˣ) g
  rw [hrhs, contouCarrereSymbol_def, hb_wn, hb_c, zero_mul, neg_zero, zpow_zero, zpow_zero,
    one_mul, mul_one, hc_zpow, ← TauCeti.nilpotentExpUnit_add]
  exact TauCeti.nilpotentExpUnit_congr (hsum_exp.trans hres_inv) _ hres

/-- **Formal coordinate-change invariance of `contouCarrereSymbol`** over any commutative
`ℚ`-algebra `R` with connected prime spectrum. -/
theorem contouCarrereSymbol_laurentSubstAlgEquiv (φ : TauCeti.FormalCoordinate R)
    (f g : R⸨X⸩ˣ) :
    contouCarrereSymbol
      (Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom f)
      (Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom g) =
      contouCarrereSymbol f g := by
  let σ : R⸨X⸩ →* R⸨X⸩ := φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom
  set ft : R⸨X⸩ˣ := singleUnit R (windingNumber f) * constUnit (birkhoffConst f) *
    (birkhoffPos f : R⸨X⸩ˣ)
  set gt : R⸨X⸩ˣ := singleUnit R (windingNumber g) * constUnit (birkhoffConst g) *
    (birkhoffPos g : R⸨X⸩ˣ)
  have hf_eq : f = (birkhoffNeg f : R⸨X⸩ˣ) * ft := by
    simpa only [ft, mul_assoc] using (birkhoff_factorization f).symm
  have hg_eq : g = (birkhoffNeg g : R⸨X⸩ˣ) * gt := by
    simpa only [gt, mul_assoc] using (birkhoff_factorization g).symm
  -- Step 1: Invariance on the tame factors `ft` and `gt` via cancellation of `φ.linearCoeff`.
  have htame : contouCarrereSymbol (Units.map σ ft) (Units.map σ gt) =
      contouCarrereSymbol ft gt := by
    obtain ⟨uφ, huφ⟩ := exists_posPrincipalUnit_laurentSubst_singleUnit_one φ
    have hmap_t (n : ℤ) (c : Rˣ) (v : posPrincipalUnits R) :
        ∃ w : posPrincipalUnits R,
          Units.map σ (singleUnit R n * constUnit c * (v : R⸨X⸩ˣ)) =
            singleUnit R n * constUnit (φ.linearCoeff ^ n * c) * (w : R⸨X⸩ˣ) := by
      let vσ : posPrincipalUnits R := ⟨Units.map σ (v : R⸨X⸩ˣ),
        map_laurentSubst_mem_posPrincipalUnits φ v⟩
      refine ⟨uφ ^ n * vσ, ?_⟩
      have h1 : Units.map σ (singleUnit R n) =
          singleUnit R n * constUnit (φ.linearCoeff ^ n) *
            ((uφ ^ n : posPrincipalUnits R) : R⸨X⸩ˣ) := by
        rw [show singleUnit R n = singleUnit R 1 ^ n by simp, map_zpow, huφ,
          mul_zpow, mul_zpow, singleUnit_zpow, mul_one, ← map_zpow, Subgroup.coe_zpow]
      rw [map_mul, map_mul, h1, units_map_laurentSubst_constUnit, map_mul, Subgroup.coe_mul]
      dsimp only [vσ]; ac_rfl
    obtain ⟨wf, hwf⟩ := hmap_t (windingNumber f) (birkhoffConst f) (birkhoffPos f)
    obtain ⟨wg, hwg⟩ := hmap_t (windingNumber g) (birkhoffConst g) (birkhoffPos g)
    rw [hwf, hwg, contouCarrereSymbol_singleUnit_constUnit_pos,
      contouCarrereSymbol_singleUnit_constUnit_pos, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
    set p := windingNumber f; set q := windingNumber g
    have hcancel : φ.linearCoeff ^ (p * q) * φ.linearCoeff ^ (q * -p) = 1 := by
      rw [← zpow_add, show p * q + q * -p = 0 by ring, zpow_zero]
    calc (-1 : Rˣ) ^ (p * q) * (φ.linearCoeff ^ (p * q) * birkhoffConst f ^ q) *
          (φ.linearCoeff ^ (q * -p) * birkhoffConst g ^ (-p))
        = (-1 : Rˣ) ^ (p * q) * birkhoffConst f ^ q * birkhoffConst g ^ (-p) *
            (φ.linearCoeff ^ (p * q) * φ.linearCoeff ^ (q * -p)) := by ac_rfl
      _ = (-1 : Rˣ) ^ (p * q) * birkhoffConst f ^ q * birkhoffConst g ^ (-p) := by
            rw [hcancel, mul_one]
  -- Step 2: Factor out `birkhoffNeg f` on the left and `birkhoffNeg g` on the right via
  -- bimultiplicativity, skew-symmetry, and
  -- `contouCarrereSymbol_laurentSubst_negNilpotentUnits_left`.
  have hstep1 : contouCarrereSymbol (Units.map σ f) (Units.map σ g) =
      contouCarrereSymbol (birkhoffNeg f : R⸨X⸩ˣ) g *
        contouCarrereSymbol (Units.map σ ft) (Units.map σ g) := by
    have hlhs : Units.map σ f = Units.map σ (birkhoffNeg f : R⸨X⸩ˣ) * Units.map σ ft := by
      conv_lhs => rw [hf_eq]
      exact map_mul (Units.map σ) (birkhoffNeg f : R⸨X⸩ˣ) ft
    rw [hlhs, contouCarrereSymbol_mul_left,
      contouCarrereSymbol_laurentSubst_negNilpotentUnits_left φ (birkhoffNeg f) g]
  have hrhs1 : contouCarrereSymbol f g =
      contouCarrereSymbol (birkhoffNeg f : R⸨X⸩ˣ) g * contouCarrereSymbol ft g := by
    conv_lhs => rw [hf_eq]
    exact contouCarrereSymbol_mul_left (birkhoffNeg f : R⸨X⸩ˣ) ft g
  rw [hstep1, hrhs1]; congr 1
  have hstep2 : contouCarrereSymbol (Units.map σ ft) (Units.map σ g) =
      contouCarrereSymbol (Units.map σ ft) (Units.map σ (birkhoffNeg g : R⸨X⸩ˣ)) *
        contouCarrereSymbol (Units.map σ ft) (Units.map σ gt) := by
    have hlhs : Units.map σ g = Units.map σ (birkhoffNeg g : R⸨X⸩ˣ) * Units.map σ gt := by
      conv_lhs => rw [hg_eq]
      exact map_mul (Units.map σ) (birkhoffNeg g : R⸨X⸩ˣ) gt
    rw [hlhs, contouCarrereSymbol_mul_right]
  have hrhs2 : contouCarrereSymbol ft g =
      contouCarrereSymbol ft (birkhoffNeg g : R⸨X⸩ˣ) * contouCarrereSymbol ft gt := by
    conv_lhs => rw [hg_eq]
    exact contouCarrereSymbol_mul_right ft (birkhoffNeg g : R⸨X⸩ˣ) gt
  rw [hstep2, hrhs2, htame]; congr 1
  rw [contouCarrereSymbol_symm (Units.map σ (birkhoffNeg g : R⸨X⸩ˣ)) (Units.map σ ft),
    contouCarrereSymbol_laurentSubst_negNilpotentUnits_left φ (birkhoffNeg g) ft,
    ← contouCarrereSymbol_symm (birkhoffNeg g : R⸨X⸩ˣ) ft]

end ConnectedRatCoord

end FormalCoordinateInvariance

/-! ### Non-Vacuity Verification Over `DualNumber ℚ` -/

/-- Concrete `[Nontrivial]` verification on `(DualNumber ℚ)⸨X⸩ˣ` where both units have winding
number `0` and constant Birkhoff factor `1` (so the tame part is `1`), yet the full
Contou-Carrère symbol evaluates to `1 + ε ≠ 1` in `(DualNumber ℚ)ˣ`. -/
private theorem contouCarrereSymbol_dualNumber_rat_pure_polar_witness :
    let f : (DualNumber ℚ)⸨X⸩ˣ := dualNumberPerturbUnit (single (-1 : ℤ) (1 : ℚ))
    let u0 : ℚ⟦X⟧ := 1 + PowerSeries.X
    let hu0 : PowerSeries.constantCoeff u0 = 1 := by simp [u0]
    let g : (DualNumber ℚ)⸨X⸩ˣ :=
      Units.map (HahnSeries.mapRingHom (algebraMap ℚ (DualNumber ℚ))).toMonoidHom
        (mkPosPrincipalUnit u0 hu0 : ℚ⸨X⸩ˣ)
    windingNumber f = 0 ∧ windingNumber g = 0 ∧
      birkhoffConst f = 1 ∧ birkhoffConst g = 1 ∧
      (contouCarrereSymbol f g : DualNumber ℚ) = 1 + DualNumber.eps ∧
      contouCarrereSymbol f g ≠ 1 := by
  intro f u0 hu0 g
  obtain ⟨_, hg_wn, hg_c, _⟩ := birkhoff_mapRingHom (algebraMap ℚ (DualNumber ℚ))
    (mkPosPrincipalUnit u0 hu0 : ℚ⸨X⸩ˣ)
  have hf_c1 : birkhoffConst f = 1 := by
    ext1
    rw [val_birkhoffConst_dualNumberPerturbUnit, coeff_single_of_ne (by omega : (0 : ℤ) ≠ -1),
      map_zero, mul_zero, add_zero, Units.val_one]
  have hg_c1 : birkhoffConst g = 1 := by
    rw [hg_c, birkhoffConst_coe_posPrincipalUnits, map_one]
  have hval : (contouCarrereSymbol f g : DualNumber ℚ) = 1 + DualNumber.eps := by
    dsimp only [f, g]
    rw [contouCarrereSymbol_dualNumberPerturbUnit, val_dualContouCarrere, coeff_single_mul,
      sub_neg_eq_add, neg_add_cancel, one_mul]
    have hdlog0 : (dlog (mkPosPrincipalUnit u0 hu0 : ℚ⸨X⸩ˣ)).coeff 0 = 1 := by
      let uInv := (mkPosPrincipalUnit u0 hu0)⁻¹
      obtain ⟨w, hw0, hw⟩ := mem_posPrincipalUnits_iff_exists_powerSeries.mp uInv.2
      rw [dlog_def, val_mkPosPrincipalUnit, ← Subgroup.coe_inv]
      change (derivative ℚ (u0 : ℚ⸨X⸩) * ((uInv : ℚ⸨X⸩ˣ) : ℚ⸨X⸩)).coeff 0 = 1
      rw [← hw, ← PowerSeries.coe_derivative, ← PowerSeries.coe_mul,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_coe_powerSeries,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hw0, mul_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [u0]
    rw [hdlog0, map_one, mul_one]
  refine ⟨windingNumber_dualNumberPerturbUnit _, ?_, hf_c1, hg_c1, hval, fun h1 ↦ ?_⟩
  · rw [hg_wn, windingNumber_coe_posPrincipalUnits]
  · have hsnd := congrArg (fun z : (DualNumber ℚ)ˣ ↦ (z : DualNumber ℚ).snd) h1
    rw [hval] at hsnd; simp at hsnd

end PaperLib.LaurentSeries
