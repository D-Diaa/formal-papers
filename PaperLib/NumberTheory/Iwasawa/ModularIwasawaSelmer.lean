/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.BirchModularSymbol
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.HeckeEulerPoly
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.HorizontalNormSystem
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.RohrlichCyclotomic

/-!
# Horizontal Modular Norm Relations, Rohrlich Nonvanishing, and Kato Zeta Nontriviality

This headline module synthesizes K. Kato's modular Euler system norm relations (Astérisque 295,
2004, §§13–14) and D. E. Rohrlich's cyclotomic nonvanishing theorem (Invent. Math. 75, 1984,
409–423; see also K. Rubin, *Euler Systems*, 2000, Ch. II; G. Shimura, 1976/1977):

1. **Unified horizontal $\ell$-Euler-system norm compatibility**: `eulerFactorElem` for `(f, j)`
   equals `aeval (geomFrobElem ℂ m ℓ _) (twistedHeckePoly f j ℓ)`, giving horizontal norm
   relations for prime and squarefree level steps matching analytic $L$-series Euler depletion.
2. **Vertical $U_p$-stabilization into $\mathcal{O}\llbracket X \rrbracket$**: composing
   `PStabilizedTower.toLevelLimit` and `cyclotomicTowerToLevelLimit` with
   `(TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm`, sending `padicCanonicalStabilizedTower p`
   to `1 + X`.
3. **Rohrlich's effective generic cyclotomic nonvanishing theorem**: combining Weierstrass root
   finiteness (`≤ λ(L_p)`) with Rohrlich's Galois-orbit bound proves nonvanishing for every
   primitive twist of conductor `p^n` (`p ≥ 3`, `n ≥ 2`) once `λ(L_p) * d < p^(n - 2) * (p - 1)`.
4. **Nontriviality of Kato's Iwasawa zeta element and concrete producers**: nonvanishing of a
   single twist implies `L_p ≠ 0`, `z_Iw ≠ 0`, `O⟦X⟧ · z_Iw ≠ ⊥`, torsion-freeness of `z_Iw`,
   and torsionness of `O⟦X⟧ / (L_p)`, instantiated on Ramanujan's `Δ` and `ℚ(ζ₃)` with sharpness.
-/

public section

open UpperHalfPlane hiding I
open Complex CongruenceSubgroup Filter HeckeRing.GL2 IsLocalRing Matrix.SpecialLinearGroup
open ModularForm Polynomial PowerSeries Topology
open scoped MatrixGroups ModularForm Polynomial PowerSeries ZMod

namespace PaperLib.NumberTheory.Iwasawa

/-! ### 1. Unified Horizontal Norm Compatibility via Hecke Polynomials (Kato 2004, §13) -/

section HorizontalHeckeSynthesis

/-- Contragredient Dirichlet character evaluation `ModulusTower ℂ m →ₐ[ℂ] ℂ` sending
`[u] ↦ χ(u⁻¹)` so geometric Frobenius `[ℓ]⁻¹` maps to `χ(ℓ)` (`def:modular-iwasawa-char-eval`). -/
@[expose] noncomputable def modularIwasawaCharEvalHom {m : ℕ} (χ : DirichletCharacter ℂ m) :
    KatoSelmer.ModulusTower ℂ m →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (ZMod m)ˣ
    ((Units.coeHom ℂ).comp (χ.toUnitHom.comp (MulEquiv.inv (ZMod m)ˣ).toMonoidHom))

/-- Evaluation of `modularIwasawaCharEvalHom χ` on `single u c`
(`def:modular-iwasawa-char-eval`). -/
@[simp]
theorem modularIwasawa_charEvalHom_single {m : ℕ} (χ : DirichletCharacter ℂ m)
    (u : (ZMod m)ˣ) (c : ℂ) :
    modularIwasawaCharEvalHom χ (MonoidAlgebra.single u c) = c * χ (↑u⁻¹ : ZMod m) := by
  simp [modularIwasawaCharEvalHom, MonoidAlgebra.lift_single]

/-- `modularIwasawaCharEvalHom χ` sends `geomFrobElem ℂ m ℓ hcop` to `χ ℓ`
(`def:modular-iwasawa-char-eval`). -/
@[simp]
theorem modularIwasawa_charEvalHom_geomFrobElem {m ℓ : ℕ} (χ : DirichletCharacter ℂ m)
    (hcop : Nat.Coprime ℓ m) :
    modularIwasawaCharEvalHom χ (KatoSelmer.geomFrobElem ℂ m ℓ hcop) = χ ℓ := by
  have hg : KatoSelmer.geomFrobElem ℂ m ℓ hcop =
      MonoidAlgebra.single (ZMod.unitOfCoprime ℓ hcop)⁻¹ (1 : ℂ) := rfl
  rw [hg, modularIwasawa_charEvalHom_single, inv_inv, one_mul, ZMod.coe_unitOfCoprime]

/-- `modularIwasawaCharEvalHom χ` sends `arithFrobElem ℂ m ℓ hcop` to `χ⁻¹ ℓ`
(`def:modular-iwasawa-char-eval`). -/
theorem modularIwasawa_charEvalHom_arithFrobElem {m ℓ : ℕ} (χ : DirichletCharacter ℂ m)
    (hcop : Nat.Coprime ℓ m) :
    modularIwasawaCharEvalHom χ (KatoSelmer.arithFrobElem ℂ m ℓ hcop) = χ⁻¹ ℓ := by
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime ℓ hcop
  have ha : KatoSelmer.arithFrobElem ℂ m ℓ hcop = MonoidAlgebra.single u (1 : ℂ) := rfl
  rw [ha, modularIwasawa_charEvalHom_single, one_mul]
  have h1 : χ (↑u : ZMod m) * χ (↑u⁻¹ : ZMod m) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have h2 : χ (↑u : ZMod m) * χ⁻¹ (↑u : ZMod m) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
  have heq : χ (↑u⁻¹ : ZMod m) = χ⁻¹ (↑u : ZMod m) :=
    (χ.toUnitHom u).isUnit.mul_left_cancel (h1.trans h2.symm)
  rwa [ZMod.coe_unitOfCoprime] at heq

/-- Corestriction `corGroupRingHom ℂ h` intertwines `modularIwasawaCharEvalHom` with
`DirichletCharacter.changeLevel h χ` (`def:modular-iwasawa-char-eval`). -/
theorem modularIwasawa_charEvalHom_corGroupRingHom {m m' : ℕ} (h : m ∣ m')
    (χ : DirichletCharacter ℂ m) (x : KatoSelmer.ModulusTower ℂ m') :
    modularIwasawaCharEvalHom χ (KatoSelmer.corGroupRingHom ℂ h x) =
      modularIwasawaCharEvalHom (DirichletCharacter.changeLevel h χ) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz, ← map_add]
  | single u c =>
      rw [KatoSelmer.corGroupRingHom_single, modularIwasawa_charEvalHom_single,
        modularIwasawa_charEvalHom_single]
      congr 1
      have hmap : KatoSelmer.corUnitsHom h u = ZMod.unitsMap h u := rfl
      rw [hmap, ← map_inv, ← MulChar.coe_toUnitHom, ← MulChar.coe_toUnitHom]
      simp [DirichletCharacter.changeLevel]

section EigenformNorms

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Exact Hecke–Frobenius Euler-factor bridge** (`prop:modular-iwasawa-hecke-frob-bridge`):
for `0 < ℓ` coprime to `m`, `eulerFactorElem` equals `aeval (geomFrobElem) (twistedHeckePoly)`. -/
theorem modularIwasawa_eulerFactorElem_eq_aeval_twistedHeckePoly (f : HeckeRing.GL2.Eigenform N k)
    (j m : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (hcop : Nat.Coprime ℓ m) :
    KatoSelmer.eulerFactorElem (KatoSelmer.eigenformHeckeCoeff f (j : ℤ))
        (KatoSelmer.eigenformNebentypusCoeff f (j : ℤ)) m ℓ hcop =
      Polynomial.aeval (KatoSelmer.geomFrobElem ℂ m ℓ hcop)
        (KatoSelmer.twistedHeckePoly f j ℓ) := by
  let ℓp : ℕ+ := ⟨ℓ, hℓ⟩
  let u : KatoSelmer.ModulusTower ℂ m := KatoSelmer.geomFrobElem ℂ m ℓ hcop
  have hlhs : KatoSelmer.eulerFactorElem (KatoSelmer.eigenformHeckeCoeff f (j : ℤ))
      (KatoSelmer.eigenformNebentypusCoeff f (j : ℤ)) m ℓ hcop =
    1 - KatoSelmer.eigenformHeckeCoeff f (j : ℤ) ℓ • u +
      KatoSelmer.eigenformNebentypusCoeff f (j : ℤ) ℓ • u ^ 2 := rfl
  have hrhs : KatoSelmer.twistedHeckePoly f j ℓ =
      (KatoSelmer.heckeEulerPoly f ℓ).comp
        (Polynomial.C (((ℓ : ℂ) ^ j)⁻¹) * Polynomial.X) := rfl
  have hb : KatoSelmer.eigenformNebentypusCoeff f (j : ℤ) ℓ =
      (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ *
        (ℓ : ℂ) ^ (k - 1 - 2 * (j : ℤ)) := rfl
  have ha : KatoSelmer.eigenformHeckeCoeff f (j : ℤ) ℓ =
      f.eigenvalue ℓp * (ℓ : ℂ) ^ (-(j : ℤ)) :=
    KatoSelmer.eigenformHeckeCoeff_pnat f (j : ℤ) ℓp
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hz1 : (ℓ : ℂ) ^ (-(j : ℤ)) = ((ℓ : ℂ) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hz2 : (ℓ : ℂ) ^ (k - 1 - 2 * (j : ℤ)) =
      (ℓ : ℂ) ^ (k - 1) * (((ℓ : ℂ) ^ j)⁻¹) ^ 2 := by
    rw [sub_eq_add_neg (k - 1) (2 * (j : ℤ)), zpow_add₀ hℓ0]
    congr 1
    have hexp : -(2 * (j : ℤ)) = -((2 * j : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_neg, zpow_natCast]
    ring
  have hpoly : KatoSelmer.heckeEulerPoly f ℓ =
      1 - Polynomial.C (f.eigenvalue ℓp) * Polynomial.X +
        Polynomial.C ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ *
          (ℓ : ℂ) ^ (k - 1)) * Polynomial.X ^ 2 :=
    KatoSelmer.heckeEulerPoly_of_pos f hℓ
  rw [hlhs, hrhs, hpoly, ha, hb, hz1, hz2]
  simp only [Polynomial.aeval_comp, map_add, map_sub, map_one, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
  ring

/-- Prime specialization of `modularIwasawa_eulerFactorElem_eq_aeval_twistedHeckePoly`
(`prop:modular-iwasawa-hecke-frob-bridge`). -/
theorem modularIwasawa_eulerFactorElem_prime_eq_aeval (f : HeckeRing.GL2.Eigenform N k)
    (j m : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ m) :
    KatoSelmer.eulerFactorElem (KatoSelmer.eigenformHeckeCoeff f (j : ℤ))
        (KatoSelmer.eigenformNebentypusCoeff f (j : ℤ)) m ℓ hcop =
      Polynomial.aeval (KatoSelmer.geomFrobElem ℂ m ℓ hcop)
        (KatoSelmer.twistedHeckePoly f j ℓ) :=
  modularIwasawa_eulerFactorElem_eq_aeval_twistedHeckePoly f j m hℓ.pos hcop

/-- Multi-prime product bridge (`prop:modular-iwasawa-hecke-frob-bridge`). -/
theorem modularIwasawa_eulerFactorProd_eq_prod_aeval_twistedHeckePoly
    (f : HeckeRing.GL2.Eigenform N k) (j m r : ℕ) (hcop : Nat.Coprime r m) :
    KatoSelmer.eulerFactorProd (KatoSelmer.eigenformHeckeCoeff f (j : ℤ))
        (KatoSelmer.eigenformNebentypusCoeff f (j : ℤ)) m r hcop =
      ∏ ℓ ∈ r.primeFactors.attach,
        Polynomial.aeval
          (KatoSelmer.geomFrobElem ℂ m ℓ.1
            (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors ℓ.2)))
          (KatoSelmer.twistedHeckePoly f j ℓ.1) := by
  have hprod : KatoSelmer.eulerFactorProd (KatoSelmer.eigenformHeckeCoeff f (j : ℤ))
      (KatoSelmer.eigenformNebentypusCoeff f (j : ℤ)) m r hcop =
    ∏ ℓ ∈ r.primeFactors.attach,
      KatoSelmer.eulerFactorElem (KatoSelmer.eigenformHeckeCoeff f (j : ℤ))
        (KatoSelmer.eigenformNebentypusCoeff f (j : ℤ)) m ℓ.1
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors ℓ.2)) := rfl
  rw [hprod]
  exact Finset.prod_congr rfl fun ℓ _ ↦ modularIwasawa_eulerFactorElem_prime_eq_aeval f j m
    (Nat.prime_of_mem_primeFactors ℓ.2)
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors ℓ.2))

/-- `modularIwasawaCharEvalHom` maps `aeval (geomFrobElem) (twistedHeckePoly f j ℓ)` to
`(twistedHeckePoly f j ℓ).eval (χ ℓ)` (`prop:modular-iwasawa-hecke-frob-bridge`). -/
@[simp]
theorem modularIwasawa_charEvalHom_aeval_twistedHeckePoly {m ℓ : ℕ}
    (f : HeckeRing.GL2.Eigenform N k) (j : ℕ) (χ : DirichletCharacter ℂ m)
    (hcop : Nat.Coprime ℓ m) :
    modularIwasawaCharEvalHom χ
        (Polynomial.aeval (KatoSelmer.geomFrobElem ℂ m ℓ hcop)
          (KatoSelmer.twistedHeckePoly f j ℓ)) =
      (KatoSelmer.twistedHeckePoly f j ℓ).eval (χ ℓ) := by
  rw [← Polynomial.aeval_algHom_apply, modularIwasawa_charEvalHom_geomFrobElem,
    Polynomial.coe_aeval_eq_eval]

/-- **Unified Modular Horizontal Prime Norm Theorem** (`thm:modular-iwasawa-horizontal-norm`):
for `ℓ ∤ m * N`, corestriction from `m * ℓ` to `m` acts by `P_ℓ(f, ℓ^{-j} Frob_ℓ⁻¹)`. -/
theorem modularIwasawa_horizontal_hecke_norm_prime (f : HeckeRing.GL2.Eigenform N k) (j : ℕ)
    {H : ℕ → Type*} [∀ m, AddCommGroup (H m)] [∀ m, Module ℂ (H m)]
    [∀ m, Module (KatoSelmer.ModulusTower ℂ m) (H m)]
    [∀ m, IsScalarTower ℂ (KatoSelmer.ModulusTower ℂ m) (H m)]
    (E : KatoSelmer.HorizontalEulerTower ℂ H)
    (ha : E.a = KatoSelmer.eigenformHeckeCoeff f (j : ℤ))
    (hb : E.b = KatoSelmer.eigenformNebentypusCoeff f (j : ℤ))
    (hbad : E.badLevel = N) {m ℓ : ℕ} (hℓ : ℓ.Prime) (hnotdvd : ¬ ℓ ∣ m * N) :
    have hcop_m : Nat.Coprime ℓ m :=
      (Nat.coprime_mul_iff_right.mp (hℓ.coprime_iff_not_dvd.mpr hnotdvd)).1
    E.cor (dvd_mul_right m ℓ) (E.z (m * ℓ)) =
      Polynomial.aeval (KatoSelmer.geomFrobElem ℂ m ℓ hcop_m)
        (KatoSelmer.twistedHeckePoly f j ℓ) • E.z m := by
  intro hcop_m
  have hcop : Nat.Coprime ℓ (m * E.badLevel) := by
    rw [hbad]
    exact hℓ.coprime_iff_not_dvd.mpr hnotdvd
  rw [E.norm_prime hℓ hcop]
  congr 1
  rw [ha, hb]
  exact modularIwasawa_eulerFactorElem_prime_eq_aeval f j m hℓ hcop_m

/-- **Unified Modular Horizontal Squarefree Norm Theorem**
(`thm:modular-iwasawa-horizontal-norm`). -/
theorem modularIwasawa_horizontal_hecke_norm_squarefree (f : HeckeRing.GL2.Eigenform N k) (j : ℕ)
    {H : ℕ → Type*} [∀ m, AddCommGroup (H m)] [∀ m, Module ℂ (H m)]
    [∀ m, Module (KatoSelmer.ModulusTower ℂ m) (H m)]
    [∀ m, IsScalarTower ℂ (KatoSelmer.ModulusTower ℂ m) (H m)]
    (E : KatoSelmer.HorizontalEulerTower ℂ H)
    (ha : E.a = KatoSelmer.eigenformHeckeCoeff f (j : ℤ))
    (hb : E.b = KatoSelmer.eigenformNebentypusCoeff f (j : ℤ))
    (hbad : E.badLevel = N) (m r : ℕ) (hr : Squarefree r) (hcop : Nat.Coprime r (m * N)) :
    E.cor (dvd_mul_right m r) (E.z (m * r)) =
      (∏ ℓ ∈ r.primeFactors.attach,
        Polynomial.aeval
          (KatoSelmer.geomFrobElem ℂ m ℓ.1
            ((Nat.coprime_mul_iff_right.mp hcop).1.coprime_dvd_left
              (Nat.dvd_of_mem_primeFactors ℓ.2)))
          (KatoSelmer.twistedHeckePoly f j ℓ.1)) • E.z m := by
  have hcopE : Nat.Coprime r (m * E.badLevel) := by rwa [hbad]
  rw [KatoSelmer.horizontalNorm_squarefree_cor E m r hr hcopE]
  congr 1
  rw [ha, hb]
  exact modularIwasawa_eulerFactorProd_eq_prod_aeval_twistedHeckePoly f j m r
    (Nat.coprime_mul_iff_right.mp hcop).1

/-- Prime Hecke-polynomial norm relation on `eigenformStickelbergerClass`
(`thm:modular-iwasawa-horizontal-norm`). -/
theorem modularIwasawa_stickelberger_hecke_norm_prime (f : HeckeRing.GL2.Eigenform N k) (j : ℕ)
    {m ℓ : ℕ} (hℓ : ℓ.Prime) (hnotdvd : ¬ ℓ ∣ m * N) :
    have hcop_m : Nat.Coprime ℓ m :=
      (Nat.coprime_mul_iff_right.mp (hℓ.coprime_iff_not_dvd.mpr hnotdvd)).1
    KatoSelmer.corGroupRingHom ℂ (dvd_mul_right m ℓ)
        (KatoSelmer.eigenformStickelbergerClass f (j : ℤ) (m * ℓ)) =
      Polynomial.aeval (KatoSelmer.geomFrobElem ℂ m ℓ hcop_m)
        (KatoSelmer.twistedHeckePoly f j ℓ) •
        KatoSelmer.eigenformStickelbergerClass f (j : ℤ) m :=
  modularIwasawa_horizontal_hecke_norm_prime f j
    (KatoSelmer.eigenformHorizontalTower f (j : ℤ)) rfl rfl rfl hℓ hnotdvd

/-- Squarefree Hecke-polynomial norm relation on `eigenformStickelbergerClass`
(`thm:modular-iwasawa-horizontal-norm`). -/
theorem modularIwasawa_stickelberger_hecke_norm_squarefree (f : HeckeRing.GL2.Eigenform N k)
    (j m r : ℕ) (hr : Squarefree r) (hcop : Nat.Coprime r (m * N)) :
    KatoSelmer.corGroupRingHom ℂ (dvd_mul_right m r)
        (KatoSelmer.eigenformStickelbergerClass f (j : ℤ) (m * r)) =
      (∏ ℓ ∈ r.primeFactors.attach,
        Polynomial.aeval
          (KatoSelmer.geomFrobElem ℂ m ℓ.1
            ((Nat.coprime_mul_iff_right.mp hcop).1.coprime_dvd_left
              (Nat.dvd_of_mem_primeFactors ℓ.2)))
          (KatoSelmer.twistedHeckePoly f j ℓ.1)) •
        KatoSelmer.eigenformStickelbergerClass f (j : ℤ) m :=
  modularIwasawa_horizontal_hecke_norm_squarefree f j
    (KatoSelmer.eigenformHorizontalTower f (j : ℤ)) rfl rfl rfl m r hr hcop

/-- **Character-by-Character Horizontal Norm and Analytic $L$-Depletion Compatibility**
(`thm:modular-iwasawa-horizontal-norm`). -/
theorem modularIwasawa_horizontal_depletion_compatibility {d m ℓ : ℕ}
    (f : HeckeRing.GL2.Eigenform N k) (j : ℕ) (hℓ : ℓ.Prime) (hnotdvd : ¬ ℓ ∣ m * N)
    (χ_m : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ d)
    (hj : ((k : ℝ) + 1) / 2 < (j : ℝ)) :
    modularIwasawaCharEvalHom (DirichletCharacter.changeLevel (dvd_mul_right m ℓ) χ_m)
        (KatoSelmer.eigenformStickelbergerClass f (j : ℤ) (m * ℓ)) =
      (KatoSelmer.twistedHeckePoly f j ℓ).eval (χ_m ℓ) *
        modularIwasawaCharEvalHom χ_m
          (KatoSelmer.eigenformStickelbergerClass f (j : ℤ) m) ∧
      KatoSelmer.imprimitiveTwistedLSeries f (m * ℓ) χ (j : ℂ) =
        (KatoSelmer.twistedHeckePoly f j ℓ).eval (χ ℓ) *
          KatoSelmer.imprimitiveTwistedLSeries f m χ (j : ℂ) := by
  refine ⟨?_, KatoSelmer.imprimitiveTwistedLSeries_mul_prime_natCast f j hℓ hnotdvd χ hj⟩
  rw [← modularIwasawa_charEvalHom_corGroupRingHom (dvd_mul_right m ℓ) χ_m]
  have hnorm := modularIwasawa_stickelberger_hecke_norm_prime f j hℓ hnotdvd
  rw [hnorm, smul_eq_mul, map_mul, modularIwasawa_charEvalHom_aeval_twistedHeckePoly]

end EigenformNorms

end HorizontalHeckeSynthesis

/-! ### 2. Vertical $U_p$-Stabilization and Transport into $\mathcal{O}\llbracket X \rrbracket$ -/

section VerticalCoordinateBridge

section GeneralLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsLocalRing O]
  [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- Formal power series in `O⟦X⟧` attached to a `PStabilizedTower` on `O[ℤ/pⁿℤ]`, via
`(TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm` (`def:modular-iwasawa-pstabilized-series`). -/
@[expose] noncomputable def modularIwasawaPStabilizedSeries (hp : (p : O) ∈ maximalIdeal O)
    (S : KatoSelmer.PStabilizedTower O
      (fun n ↦ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))))
    (hcor : ∀ n : ℕ,
      S.cor n = (TauCeti.Iwasawa.levelTransition p O n.le_succ).toLinearMap) : O⟦X⟧ :=
  (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm (S.toLevelLimit hcor)

/-- Formal power series in `O⟦X⟧` attached to a `corGroupRingHom`-compatible cyclotomic tower
(`def:modular-iwasawa-pstabilized-series`). -/
@[expose] noncomputable def modularIwasawaCyclotomicTowerSeries (hp : (p : O) ∈ maximalIdeal O)
    (z : ∀ n : ℕ, KatoSelmer.ModulusTower O (p ^ (TauCeti.padicUnitsDepth p + n)))
    (hcompat : ∀ n : ℕ,
      KatoSelmer.corGroupRingHom O
        (pow_dvd_pow p (Nat.add_le_add_left n.le_succ (TauCeti.padicUnitsDepth p)))
        (z (n + 1)) = z n) : O⟦X⟧ :=
  (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm
    (KatoSelmer.cyclotomicTowerToLevelLimit p O z hcompat)

/-- `levelCoordinate hp n` projects `modularIwasawaPStabilizedSeries hp S hcor` onto
`S.stabilized n` (`thm:modular-iwasawa-coordinate-transport`). -/
@[simp]
theorem modularIwasawa_levelCoordinate_pStabilizedSeries (hp : (p : O) ∈ maximalIdeal O)
    (S : KatoSelmer.PStabilizedTower O
      (fun n ↦ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))))
    (hcor : ∀ n : ℕ,
      S.cor n = (TauCeti.Iwasawa.levelTransition p O n.le_succ).toLinearMap) (n : ℕ) :
    TauCeti.Iwasawa.levelCoordinate hp n (modularIwasawaPStabilizedSeries hp S hcor) =
      S.stabilized n := by
  rw [modularIwasawaPStabilizedSeries,
    TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm,
    KatoSelmer.PStabilizedTower.coe_toLevelLimit]

/-- Uniqueness characterization of `modularIwasawaPStabilizedSeries` via `levelCoordinate`
(`thm:modular-iwasawa-coordinate-transport`). -/
theorem modularIwasawa_pStabilizedSeries_unique (hp : (p : O) ∈ maximalIdeal O)
    (S : KatoSelmer.PStabilizedTower O
      (fun n ↦ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))))
    (hcor : ∀ n : ℕ,
      S.cor n = (TauCeti.Iwasawa.levelTransition p O n.le_succ).toLinearMap) (F : O⟦X⟧) :
    F = modularIwasawaPStabilizedSeries hp S hcor ↔
      ∀ n : ℕ, TauCeti.Iwasawa.levelCoordinate hp n F = S.stabilized n := by
  constructor
  · rintro rfl n
    exact modularIwasawa_levelCoordinate_pStabilizedSeries hp S hcor n
  · intro hall
    apply (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).injective
    ext n
    rw [modularIwasawaPStabilizedSeries, AlgEquiv.apply_symm_apply,
      TauCeti.Iwasawa.coe_iwasawaCoordinateEquiv_apply, TauCeti.Iwasawa.iwasawaCoordinate_apply,
      KatoSelmer.PStabilizedTower.coe_toLevelLimit, hall n]

/-- `modularIwasawaPStabilizedSeries hp S hcor` vanishes iff all `S.stabilized n` vanish
(`thm:modular-iwasawa-coordinate-transport`). -/
theorem modularIwasawa_pStabilizedSeries_eq_zero_iff (hp : (p : O) ∈ maximalIdeal O)
    (S : KatoSelmer.PStabilizedTower O
      (fun n ↦ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))))
    (hcor : ∀ n : ℕ,
      S.cor n = (TauCeti.Iwasawa.levelTransition p O n.le_succ).toLinearMap) :
    modularIwasawaPStabilizedSeries hp S hcor = 0 ↔ ∀ n : ℕ, S.stabilized n = 0 := by
  constructor
  · intro h0 n
    rw [← modularIwasawa_levelCoordinate_pStabilizedSeries hp S hcor n, h0, map_zero]
  · intro hall
    symm
    rw [modularIwasawa_pStabilizedSeries_unique]
    intro n
    rw [map_zero, hall n]

/-- A single nonzero layer `S.stabilized n ≠ 0` forces `modularIwasawaPStabilizedSeries ≠ 0`
(`thm:modular-iwasawa-coordinate-transport`). -/
theorem modularIwasawa_pStabilizedSeries_ne_zero_of_exists (hp : (p : O) ∈ maximalIdeal O)
    (S : KatoSelmer.PStabilizedTower O
      (fun n ↦ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))))
    (hcor : ∀ n : ℕ,
      S.cor n = (TauCeti.Iwasawa.levelTransition p O n.le_succ).toLinearMap)
    (hne : ∃ n : ℕ, S.stabilized n ≠ 0) :
    modularIwasawaPStabilizedSeries hp S hcor ≠ 0 := by
  obtain ⟨n, hn⟩ := hne
  exact fun h0 ↦ hn ((modularIwasawa_pStabilizedSeries_eq_zero_iff hp S hcor).mp h0 n)

/-- Augmentation formula relating `constantCoeff` to `S.stabilized 0`
(`thm:modular-iwasawa-coordinate-transport`). -/
theorem modularIwasawa_constantCoeff_pStabilizedSeries (hp : (p : O) ∈ maximalIdeal O)
    (S : KatoSelmer.PStabilizedTower O
      (fun n ↦ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))))
    (hcor : ∀ n : ℕ,
      S.cor n = (TauCeti.Iwasawa.levelTransition p O n.le_succ).toLinearMap) :
    MonoidAlgebra.single (1 : Multiplicative (ZMod (p ^ 0)))
        (PowerSeries.constantCoeff (modularIwasawaPStabilizedSeries hp S hcor)) =
      S.stabilized 0 := by
  rw [← TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff hp,
    modularIwasawa_levelCoordinate_pStabilizedSeries]

/-- `levelCoordinate hp n` projects `modularIwasawaCyclotomicTowerSeries` onto
`cyclotomicGammaAlgHom p O n (z n)` (`thm:modular-iwasawa-coordinate-transport`). -/
@[simp]
theorem modularIwasawa_levelCoordinate_cyclotomicTowerSeries (hp : (p : O) ∈ maximalIdeal O)
    (z : ∀ n : ℕ, KatoSelmer.ModulusTower O (p ^ (TauCeti.padicUnitsDepth p + n)))
    (hcompat : ∀ n : ℕ,
      KatoSelmer.corGroupRingHom O
        (pow_dvd_pow p (Nat.add_le_add_left n.le_succ (TauCeti.padicUnitsDepth p)))
        (z (n + 1)) = z n) (n : ℕ) :
    TauCeti.Iwasawa.levelCoordinate hp n (modularIwasawaCyclotomicTowerSeries hp z hcompat) =
      KatoSelmer.cyclotomicGammaAlgHom p O n (z n) := by
  rw [modularIwasawaCyclotomicTowerSeries,
    TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm]
  rfl

end GeneralLocalRing

/-- Over `ℤ_[p]`, `modularIwasawaPStabilizedSeries` maps `padicCanonicalStabilizedTower p` to the
unit series `1 + X ∈ ℤ_[p]⟦X⟧` (`thm:modular-iwasawa-coordinate-transport`). -/
theorem modularIwasawa_padicCanonicalSeries_eq_one_add_X (p : ℕ) [Fact p.Prime] :
    modularIwasawaPStabilizedSeries
        ((mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p)))
        (KatoSelmer.padicCanonicalStabilizedTower p)
        (show ∀ n : ℕ,
          (KatoSelmer.padicCanonicalStabilizedTower p).cor n =
            (TauCeti.Iwasawa.levelTransition p ℤ_[p] n.le_succ).toLinearMap from
          fun _ ↦ rfl) =
      (1 + PowerSeries.X : ℤ_[p]⟦X⟧) := by
  symm
  rw [modularIwasawa_pStabilizedSeries_unique]
  intro n
  have h1 := TauCeti.Iwasawa.levelCoordinate_one_add_X_pow
    ((mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))) n 1
  rw [pow_one, Nat.cast_one] at h1
  have hdef : KatoSelmer.padicCanonicalStabilizedTower p =
      KatoSelmer.padicOrdinaryStabilizedTower p (KatoSelmer.padicOneAddPUnit p) (p : ℤ_[p])
        (KatoSelmer.padicGeneratorLevelLimit p ℤ_[p]) := rfl
  rw [h1, hdef, KatoSelmer.padicOrdinaryStabilizedTower_stabilized_eq]
  rfl

end VerticalCoordinateBridge

/-! ### 3. Rohrlich's Generic Cyclotomic Nonvanishing Theorem (Rohrlich 1984, Main Theorem) -/

section RohrlichIwasawaSynthesis

/-- **Cyclotomic $p$-adic $L$-interpolation structure** (`def:rohrlich-iwasawa-interpolation`):
pairs a Galois-equivariant `ShimuraModularSymbol` over `[K_f : ℚ] = d ≥ 1` with `series ∈ O⟦X⟧`
and levelwise injective evaluation points in `maximalIdeal O`, with zero nonvanishing hypotheses. -/
structure RohrlichIwasawaInterpolation (O : Type*) [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (p : ℕ) where
  /-- Underlying Galois-equivariant Shimura modular symbol over `K_f ⊆ ℚ̄`. -/
  symbol : KatoSelmer.ShimuraModularSymbol
  /-- Interpolating Iwasawa power series `L_p ∈ O⟦X⟧`. -/
  series : O⟦X⟧
  /-- Cyclotomic specialization point `x_χ ∈ O` attached to `χ` at level `p^n`. -/
  evalPoint : ∀ n : ℕ, DirichletCharacter (AlgebraicClosure ℚ) (p ^ n) → O
  /-- Every cyclotomic specialization point lies in `maximalIdeal O`. -/
  evalPoint_mem : ∀ (n : ℕ) (χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)),
    evalPoint n χ ∈ maximalIdeal O
  /-- Distinct primitive characters at level `p^n` map to distinct points of `maximalIdeal O`. -/
  evalPoint_injOn : ∀ n : ℕ,
    Set.InjOn (evalPoint n)
      (↑(KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
        Set (DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)))
  /-- Vanishing of `symbol.algSymbol χ` on primitive characters coincides with vanishing of `series`
  at `evalPoint n χ`. -/
  vanishing_iff : ∀ (n : ℕ) (χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)),
    χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n →
      (symbol.algSymbol χ = 0 ↔
        KatoSelmer.rohrlichMaximalEval (evalPoint n χ) (evalPoint_mem n χ) series = 0)

private lemma vanishingPrimitiveChars_card_le_lambda
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Lp : O⟦X⟧} (hLp : Lp ≠ 0)
    (S : KatoSelmer.ShimuraModularSymbol) (p n : ℕ)
    (evalPt : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n) → O)
    (hmem : ∀ χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
      evalPt χ ∈ maximalIdeal O)
    (hinj : Set.InjOn evalPt
      (↑(KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
        Set (DirichletCharacter (AlgebraicClosure ℚ) (p ^ n))))
    (hzero_imp : ∀ (χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n))
      (hχ : χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n),
      S.algSymbol χ = 0 → KatoSelmer.rohrlichMaximalEval (evalPt χ) (hmem χ hχ) Lp = 0) :
    (KatoSelmer.vanishingPrimitiveChars S p n).card ≤ Lp.lambdaInvariant := by
  classical
  obtain ⟨hfin, hle, _⟩ := KatoSelmer.iwasawaPowerSeries_finite_zeros hLp
  let V := KatoSelmer.vanishingPrimitiveChars S p n
  have hsub_prim : (↑V : Set (DirichletCharacter (AlgebraicClosure ℚ) (p ^ n))) ⊆
      (↑(KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n) : Set _) :=
    fun _ hχ ↦ (KatoSelmer.mem_vanishingPrimitiveChars_iff.mp hχ).1
  have himg_sub : (↑(V.image evalPt) : Set O) ⊆
      {x : O | ∃ hx : x ∈ maximalIdeal O, KatoSelmer.rohrlichMaximalEval x hx Lp = 0} := by
    intro x hx
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hprim, hzero⟩ := KatoSelmer.mem_vanishingPrimitiveChars_iff.mp hχ
    exact ⟨hmem χ hprim, hzero_imp χ hprim hzero⟩
  calc
    V.card = (V.image evalPt).card := (Finset.card_image_of_injOn (hinj.mono hsub_prim)).symm
    _ = (↑(V.image evalPt) : Set O).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {x : O | ∃ hx : x ∈ maximalIdeal O,
          KatoSelmer.rohrlichMaximalEval x hx Lp = 0}.ncard := Set.ncard_le_ncard himg_sub hfin
    _ ≤ Lp.lambdaInvariant := hle

/-- When `I.series ≠ 0`, `(vanishingPrimitiveChars I.symbol p n).card ≤ I.series.lambdaInvariant`
(`def:rohrlich-iwasawa-interpolation`). -/
theorem modularIwasawa_interpolation_vanishing_card_le_lambda
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {p : ℕ}
    (I : RohrlichIwasawaInterpolation O p) (hLp : I.series ≠ 0) (n : ℕ) :
    (KatoSelmer.vanishingPrimitiveChars I.symbol p n).card ≤ I.series.lambdaInvariant :=
  vanishingPrimitiveChars_card_le_lambda hLp I.symbol p n (I.evalPoint n)
    (fun χ _ ↦ I.evalPoint_mem n χ) (I.evalPoint_injOn n)
    (fun χ hχ h0 ↦ (I.vanishing_iff n χ hχ).mp h0)

/-- Nonvanishing at a single primitive character forces `I.series ≠ 0`
(`def:rohrlich-iwasawa-interpolation`). -/
theorem modularIwasawa_interpolation_series_ne_zero_of_twist
    {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    {p n₀ : ℕ} (I : RohrlichIwasawaInterpolation O p)
    {χ₀ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n₀)}
    (hχ₀ : χ₀ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n₀)
    (hne : I.symbol.algSymbol χ₀ ≠ 0) :
    I.series ≠ 0 := by
  intro hzero
  apply hne
  rw [I.vanishing_iff n₀ χ₀ hχ₀, hzero, map_zero]

section CompleteDVR

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- **Rohrlich's Effective Generic Cyclotomic Nonvanishing Theorem**
(`thm:modular-iwasawa-rohrlich-generic-nonvanishing`): whenever `Lp ≠ 0` and
`Lp.lambdaInvariant * S.heckeDegree < p ^ (n - 2) * (p - 1)` (`p ≥ 3` prime, `n ≥ 2`), every
primitive character `χ` of conductor `p^n` satisfies `S.algSymbol χ ≠ 0`. -/
theorem modularIwasawa_rohrlich_generic_nonvanishing_above_lambda {Lp : O⟦X⟧} (hLp : Lp ≠ 0)
    (S : KatoSelmer.ShimuraModularSymbol) {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n)
    (evalPt : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n) → O)
    (hmem : ∀ χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
      evalPt χ ∈ maximalIdeal O)
    (hinj : Set.InjOn evalPt
      (↑(KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
        Set (DirichletCharacter (AlgebraicClosure ℚ) (p ^ n))))
    (hzero_imp : ∀ (χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n))
      (hχ : χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n),
      S.algSymbol χ = 0 → KatoSelmer.rohrlichMaximalEval (evalPt χ) (hmem χ hχ) Lp = 0)
    (hthresh : Lp.lambdaInvariant * S.heckeDegree < p ^ (n - 2) * (p - 1))
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)}
    (hχ : χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
    S.algSymbol χ ≠ 0 :=
  KatoSelmer.rohrlichOrbit_algSymbol_ne_zero_of_bound S hp hp3 hn
    (vanishingPrimitiveChars_card_le_lambda hLp S p n evalPt hmem hinj hzero_imp) hthresh hχ

/-- Single-twist-triggered generic nonvanishing on `I : RohrlichIwasawaInterpolation O p`
(`thm:modular-iwasawa-rohrlich-generic-nonvanishing`). -/
theorem modularIwasawa_rohrlich_interpolation_nonvanishing_above_lambda {p n₀ n : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n) (I : RohrlichIwasawaInterpolation O p)
    {χ₀ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n₀)}
    (hχ₀ : χ₀ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n₀)
    (hne₀ : I.symbol.algSymbol χ₀ ≠ 0)
    (hthresh : I.series.lambdaInvariant * I.symbol.heckeDegree < p ^ (n - 2) * (p - 1))
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)}
    (hχ : χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
    I.series ≠ 0 ∧ I.symbol.algSymbol χ ≠ 0 := by
  have hLp : I.series ≠ 0 := modularIwasawa_interpolation_series_ne_zero_of_twist I hχ₀ hne₀
  exact ⟨hLp, modularIwasawa_rohrlich_generic_nonvanishing_above_lambda hLp I.symbol hp hp3 hn
    (I.evalPoint n) (fun ψ _ ↦ I.evalPoint_mem n ψ) (I.evalPoint_injOn n)
    (fun ψ hψ h0 ↦ (I.vanishing_iff n ψ hψ).mp h0) hthresh hχ⟩

/-- **Analytic Modular $L$-Value Form of Rohrlich's Generic Nonvanishing Theorem**
(`thm:modular-iwasawa-rohrlich-generic-nonvanishing`). -/
theorem modularIwasawa_rohrlich_twistedL_ne_zero_above_lambda
    {N p n : ℕ} [NeZero N] (hp : p.Prime) [NeZero (p ^ n)] (hp3 : 3 ≤ p) (hn : 2 ≤ n)
    {k : ℤ} (hk : 0 < k) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (I : RohrlichIwasawaInterpolation O p) (hLp : I.series ≠ 0)
    (ι : AlgebraicClosure ℚ →+* ℂ) {j : ℕ} (hj : 1 ≤ j)
    (hbridge : ∀ (m : ℕ) [NeZero m] (ψ : DirichletCharacter (AlgebraicClosure ℚ) m),
      ψ.IsPrimitive →
        KatoSelmer.algebraicTwistedLValue I.symbol.omegaPlus I.symbol.omegaMinus f
          (ψ.ringHomComp ι) j = ι (I.symbol.algSymbol ψ))
    (hthresh : I.series.lambdaInvariant * I.symbol.heckeDegree < p ^ (n - 2) * (p - 1))
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)}
    (hχ : χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
    ModularForm.L hk (KatoSelmer.twistedCuspForm f (χ.ringHomComp ι)) (j : ℂ) ≠ 0 := by
  have hB := modularIwasawa_interpolation_vanishing_card_le_lambda I hLp n
  have hχC_prim : DirichletCharacter.IsPrimitive (χ.ringHomComp ι) := by
    rw [← KatoSelmer.mem_primitivePrimePowerChars_iff_isPrimitive hp (by omega),
      KatoSelmer.mem_primitivePrimePowerChars_iff]
    have hχ_nf := KatoSelmer.mem_primitivePrimePowerChars_iff.mp hχ
    have hd : p ^ (n - 1) ∣ p ^ n := pow_dvd_pow p (Nat.sub_le n 1)
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd] at hχ_nf ⊢
    intro hker
    apply hχ_nf
    intro u hu
    have hcomp := hker hu
    rw [MonoidHom.mem_ker] at hcomp ⊢
    ext
    apply ι.injective
    rw [Units.val_one, map_one]
    have hval : ((χ.ringHomComp ι).toUnitHom u : ℂ) = 1 := by rw [hcomp, Units.val_one]
    simpa only [MulChar.coe_toUnitHom, MulChar.ringHomComp_apply] using hval
  exact KatoSelmer.rohrlichOrbit_twistedL_ne_zero_of_bound hk f I.symbol ι hj hbridge
    hp hp3 hn hB hthresh hχ hχC_prim

/-- **Tower-Wide Finiteness of Vanishing Primitive Cyclotomic Twists**
(`thm:modular-iwasawa-rohrlich-generic-nonvanishing`). -/
theorem modularIwasawa_rohrlich_all_but_finitely_many_twists_ne_zero {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (I : RohrlichIwasawaInterpolation O p) (hLp : I.series ≠ 0) :
    (∀ n ≥ I.series.lambdaInvariant * I.symbol.heckeDegree + 2,
      ∀ χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
        I.symbol.algSymbol χ ≠ 0) ∧
    Set.Finite
      {q : Σ n : ℕ, DirichletCharacter (AlgebraicClosure ℚ) (p ^ n) |
        2 ≤ q.1 ∧ q.2 ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p q.1 ∧
          I.symbol.algSymbol q.2 = 0} := by
  set N₁ := I.series.lambdaInvariant * I.symbol.heckeDegree + 2
  have habove : ∀ n ≥ N₁, ∀ χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
      I.symbol.algSymbol χ ≠ 0 := by
    intro n hn χ hχ
    have hpow : n - 2 < p ^ (n - 2) := Nat.lt_pow_self (by omega : 1 < p)
    have hthresh : I.series.lambdaInvariant * I.symbol.heckeDegree < p ^ (n - 2) * (p - 1) := by
      calc
        I.series.lambdaInvariant * I.symbol.heckeDegree ≤ n - 2 := by omega
        _ < p ^ (n - 2) := hpow
        _ = p ^ (n - 2) * 1 := (mul_one _).symm
        _ ≤ p ^ (n - 2) * (p - 1) := Nat.mul_le_mul_left _ (by omega)
    exact modularIwasawa_rohrlich_generic_nonvanishing_above_lambda hLp I.symbol hp hp3 (by omega)
      (I.evalPoint n) (fun ψ _ ↦ I.evalPoint_mem n ψ) (I.evalPoint_injOn n)
      (fun ψ hψ h0 ↦ (I.vanishing_iff n ψ hψ).mp h0) hthresh hχ
  refine ⟨habove, ?_⟩
  classical
  let Bfin : Finset (Σ n : ℕ, DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)) :=
    (Finset.range N₁).sigma fun n ↦ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n
  refine Bfin.finite_toSet.subset ?_
  rintro ⟨n, χ⟩ ⟨_, hprim, hzero⟩
  have hlt : n < N₁ := by
    by_contra hge
    exact habove n (Nat.le_of_not_lt hge) χ hprim hzero
  exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, hprim⟩

end CompleteDVR

/-- **Unconditional Outer Critical Nonvanishing Synthesis**
(`thm:modular-iwasawa-analytic-rohrlich-synthesis`): for any even-weight newform `f`, character
`ψ`, and `1 ≤ j ≤ k - 1`, `j ≠ k / 2`, both `L(f ⊗_prim ψ, j)` and `criticalTwistPeriod` are
nonzero. -/
theorem modularIwasawa_outerCritical_primitiveTwist_ne_zero
    {N M : ℕ} [NeZero N] [NeZero M] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (ψ : DirichletCharacter ℂ M)
    (hk : (0 : ℤ) < (k : ℤ)) (hk_even : Even k)
    (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (hne : j ≠ k / 2) :
    ModularForm.L hk (f.primitiveTwist ψ).toCuspForm (j : ℂ) ≠ 0 ∧
      KatoSelmer.criticalTwistPeriod (f.primitiveTwist ψ).toCuspForm
        (1 : DirichletCharacter ℂ 1) j ≠ 0 := by
  have hL := KatoSelmer.rohrlichOuterCritical_primitiveTwist_ne_zero f ψ hk hk_even j hj1 hjk hne
  refine ⟨hL, ?_⟩
  let g := (f.primitiveTwist ψ).toCuspForm
  have hfun : (fun τ : ℍ ↦ KatoSelmer.twistedCuspForm g (1 : DirichletCharacter ℂ 1) τ *
      (τ : ℂ) ^ (j - 1)) = fun τ : ℍ ↦ g τ * (τ : ℂ) ^ (j - 1) := by
    ext τ
    congr 1
    rw [KatoSelmer.coe_twistedCuspForm_apply, Finset.univ_unique, Finset.sum_singleton,
      ZMod.dft_def]
    dsimp only
    rw [Finset.univ_unique, Finset.sum_singleton]
    have hd0 : ∀ x : ZMod 1, x = 0 := fun x ↦ Subsingleton.elim x 0
    simp [hd0, AddChar.map_zero_eq_one, MulChar.one_apply (isUnit_of_subsingleton _)]
  rw [KatoSelmer.criticalTwistPeriod_def, hfun, TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L hk]
  have hj_nat : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  have hj_cast : ((j - 1 : ℕ) + 1 : ℂ) = (j : ℂ) := by exact_mod_cast hj_nat
  rw [hj_nat, hj_cast, ← hj_cast, ← Complex.Gamma_nat_eq_factorial, hj_cast,
    ← KatoSelmer.criticalGammaFactor_def]
  exact mul_ne_zero (KatoSelmer.birchModular_criticalGammaFactor_ne_zero hj1) hL

/-- **Unconditional Cyclotomic Primitive-Twist Averaging Synthesis**
(`thm:modular-iwasawa-analytic-rohrlich-synthesis`). -/
theorem modularIwasawa_cyclotomicAverage_primitiveTwist_synthesis
    {N p : ℕ} [NeZero N] (hp : p.Prime) {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Eigenform N k) (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (s : ℂ) (hs : (k : ℝ) / 2 + 1 < s.re) :
    Tendsto
        (fun n : ℕ ↦
          KatoSelmer.cyclotomicCharacterAverage p n
            (KatoSelmer.rohrlichDeplete p (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m)) s)
        atTop (𝓝 1) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ χ : DirichletCharacter ℂ (p ^ n),
        have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
        χ.IsPrimitive ∧
          KatoSelmer.imprimitiveTwistedLSeries f 1 χ s ≠ 0 ∧
          KatoSelmer.twistedModularL hk f χ s ≠ 0 := by
  have hs_half : ((k : ℝ) + 1) / 2 < s.re := by linarith
  refine ⟨KatoSelmer.rohrlichCyclotomic_eigenform_average_tendsto_one hp.two_le f h₁ s hs_half,
    ?_⟩
  obtain ⟨N₀, hN₀⟩ :=
    KatoSelmer.rohrlichCyclotomic_exists_eigenform_primitiveTwist_ne_zero hp f h₁ s hs_half
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  obtain ⟨χ, hprim, hL_ne⟩ := hN₀ n hn
  have himp_eq : KatoSelmer.imprimitiveTwistedLSeries f 1 χ s =
      LSeries (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m * χ m) s := by
    rw [KatoSelmer.imprimitiveTwistedLSeries_one]
    congr 1
    ext m
    exact mul_comm _ _
  have himp_ne : KatoSelmer.imprimitiveTwistedLSeries f 1 χ s ≠ 0 := by rwa [himp_eq]
  have hmod_ne : KatoSelmer.twistedModularL hk f χ s ≠ 0 := by
    rwa [KatoSelmer.twistedModularL_eq_imprimitiveTwistedLSeries_one hk f χ hs]
  exact ⟨χ, hprim, himp_ne, hmod_ne⟩

end RohrlichIwasawaSynthesis

/-! ### 4. Nontriviality of Kato's Iwasawa Zeta Element (Kato 2004, §14) -/

section KatoZetaNontriviality

/-- **Coleman-projected Kato Iwasawa zeta bridge** (`def:kato-modular-zeta-bridge`): links
`zetaElem : H1_Iw` to `interp : RohrlichIwasawaInterpolation O p` via `colProj` sending
`zetaElem ↦ interp.series`. -/
structure KatoModularZetaBridge (O : Type*) [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O]
    (H1_Iw : Type*) [AddCommGroup H1_Iw] [Module O⟦X⟧ H1_Iw] (p : ℕ) where
  /-- Kato's Iwasawa zeta element `z_Iw ∈ H¹_Iw(ℚ, T_f)`. -/
  zetaElem : H1_Iw
  /-- Coleman `O⟦X⟧`-linear projection into `O⟦X⟧`. -/
  colProj : H1_Iw →ₗ[O⟦X⟧] O⟦X⟧
  /-- Underlying cyclotomic $p$-adic $L$-interpolation structure. -/
  interp : RohrlichIwasawaInterpolation O p
  /-- Coleman compatibility `colProj zetaElem = interp.series`. -/
  colProj_zetaElem : colProj zetaElem = interp.series

private lemma zeta_span_and_injective_of_colProj_ne_zero
    {O : Type*} [CommRing O] [IsDomain O]
    {H1_Iw : Type*} [AddCommGroup H1_Iw] [Module O⟦X⟧ H1_Iw]
    (colProj : H1_Iw →ₗ[O⟦X⟧] O⟦X⟧) (z_Iw : H1_Iw) (hLp : colProj z_Iw ≠ 0) :
    z_Iw ≠ 0 ∧ Submodule.span O⟦X⟧ ({z_Iw} : Set H1_Iw) ≠ ⊥ ∧
      Function.Injective (LinearMap.toSpanSingleton O⟦X⟧ H1_Iw z_Iw) := by
  have hz : z_Iw ≠ 0 := fun hz0 ↦ hLp (by rw [hz0, map_zero])
  have hspan : Submodule.span O⟦X⟧ ({z_Iw} : Set H1_Iw) ≠ ⊥ := by
    intro hbot
    have hmem : z_Iw ∈ Submodule.span O⟦X⟧ ({z_Iw} : Set H1_Iw) :=
      Submodule.mem_span_singleton_self z_Iw
    rw [hbot, Submodule.mem_bot] at hmem
    exact hz hmem
  have hinj : Function.Injective (LinearMap.toSpanSingleton O⟦X⟧ H1_Iw z_Iw) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmul : a * colProj z_Iw = 0 := by
      simpa only [LinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul, map_zero] using
        congrArg colProj ha
    exact (mul_eq_zero.mp hmul).resolve_right hLp
  exact ⟨hz, hspan, hinj⟩

section DVRZeta

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {H1_Iw : Type*} [AddCommGroup H1_Iw] [Module O⟦X⟧ H1_Iw]

/-- **Nontriviality and $\mathcal{O}\llbracket X \rrbracket$-Torsion-Freeness of Kato's Iwasawa Zeta
Element** (`thm:modular-iwasawa-zeta-nontriviality`). -/
theorem modularIwasawa_zetaElement_ne_zero (colProj : H1_Iw →ₗ[O⟦X⟧] O⟦X⟧) (z_Iw : H1_Iw)
    {x₀ : O} (hx₀ : x₀ ∈ maximalIdeal O)
    (hne : KatoSelmer.rohrlichMaximalEval x₀ hx₀ (colProj z_Iw) ≠ 0) :
    colProj z_Iw ≠ 0 ∧ z_Iw ≠ 0 ∧ Submodule.span O⟦X⟧ ({z_Iw} : Set H1_Iw) ≠ ⊥ ∧
      Function.Injective (LinearMap.toSpanSingleton O⟦X⟧ H1_Iw z_Iw) ∧
      Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {colProj z_Iw}) := by
  have hLp : colProj z_Iw ≠ 0 :=
    (KatoSelmer.rohrlichCyclotomic_zetaElement_ne_zero_of_maximalEval
      (colProj z_Iw) hx₀ hne).1
  obtain ⟨hz, hspan, hinj⟩ := zeta_span_and_injective_of_colProj_ne_zero colProj z_Iw hLp
  exact ⟨hLp, hz, hspan, hinj,
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self (colProj z_Iw))
      (mem_nonZeroDivisors_of_ne_zero hLp)⟩

/-- **Unconditional Rohrlich–Kato Eigenform Zeta Nontriviality**
(`thm:modular-iwasawa-zeta-nontriviality`). -/
theorem modularIwasawa_zetaElement_ne_zero_of_eigenform
    {S : Type*} [CommRing S] [IsDomain S] [Algebra O S] [NoZeroSMulDivisors O S]
    {N p : ℕ} [NeZero N] (hp : p.Prime) {k : ℤ} (f : HeckeRing.GL2.Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (s : ℂ) (hs : ((k : ℝ) + 1) / 2 < s.re)
    (colProj : H1_Iw →ₗ[O⟦X⟧] O⟦X⟧) (z_Iw : H1_Iw) (ι : S →+* ℂ) (N_int : ℕ)
    (hinterp : ∀ n ≥ N_int, ∀ χ : DirichletCharacter ℂ (p ^ n), χ.IsPrimitive →
      ∃ (φ : O⟦X⟧ →ₐ[O] S) (c : ℂ), c ≠ 0 ∧
        ι (φ (colProj z_Iw)) =
          c * LSeries (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m * χ m) s) :
    colProj z_Iw ≠ 0 ∧ z_Iw ≠ 0 ∧ Submodule.span O⟦X⟧ ({z_Iw} : Set H1_Iw) ≠ ⊥ ∧
      Function.Injective (LinearMap.toSpanSingleton O⟦X⟧ H1_Iw z_Iw) := by
  have hLp : colProj z_Iw ≠ 0 :=
    (KatoSelmer.rohrlichCyclotomic_iwasawaSeries_nontrivial_of_eigenform_interpolation
      hp f h₁ s hs (colProj z_Iw) ι N_int hinterp).1
  obtain ⟨hz, hspan, hinj⟩ := zeta_span_and_injective_of_colProj_ne_zero colProj z_Iw hLp
  exact ⟨hLp, hz, hspan, hinj⟩

/-- **Combined Kato Zeta Nontriviality and Generic Cyclotomic Nonvanishing**
(`thm:modular-iwasawa-zeta-nontriviality`). -/
theorem modularIwasawa_zetaBridge_nontrivial_and_generic_nonvanishing
    {p n₀ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (B : KatoModularZetaBridge O H1_Iw p)
    {χ₀ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n₀)}
    (hχ₀ : χ₀ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n₀)
    (hne₀ : B.interp.symbol.algSymbol χ₀ ≠ 0) :
    B.interp.series ≠ 0 ∧ B.zetaElem ≠ 0 ∧
      Submodule.span O⟦X⟧ ({B.zetaElem} : Set H1_Iw) ≠ ⊥ ∧
      Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {B.interp.series}) ∧
      ∀ n : ℕ, 2 ≤ n →
        B.interp.series.lambdaInvariant * B.interp.symbol.heckeDegree < p ^ (n - 2) * (p - 1) →
        ∀ χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
          B.interp.symbol.algSymbol χ ≠ 0 := by
  have hev_ne : KatoSelmer.rohrlichMaximalEval (B.interp.evalPoint n₀ χ₀)
      (B.interp.evalPoint_mem n₀ χ₀) (B.colProj B.zetaElem) ≠ 0 := by
    rw [B.colProj_zetaElem]
    exact mt (B.interp.vanishing_iff n₀ χ₀ hχ₀).mpr hne₀
  obtain ⟨hcol, hz, hspan, _, htor⟩ :=
    modularIwasawa_zetaElement_ne_zero B.colProj B.zetaElem
      (B.interp.evalPoint_mem n₀ χ₀) hev_ne
  rw [B.colProj_zetaElem] at hcol htor
  refine ⟨hcol, hz, hspan, htor, fun n hn hthresh χ hχ ↦ ?_⟩
  exact (modularIwasawa_rohrlich_interpolation_nonvanishing_above_lambda
    hp hp3 hn B.interp hχ₀ hne₀ hthresh hχ).2

end DVRZeta

end KatoZetaNontriviality

/-! ### 5. Unconditional Concrete Producers & Sharpness Counterexamples -/

section ConcreteProducersAndSharpness

/-- Canonical injective assignment `(n, χ) ↦ p ^ (pair(n, index(χ)) + 2) ∈ maximalIdeal ℤ_[p]`
(`ex:modular-iwasawa-concrete-producers`). -/
@[expose] noncomputable def modularIwasawaPadicCharEvalPoint (p : ℕ) [Fact p.Prime] (n : ℕ)
    (χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)) : ℤ_[p] := by
  classical
  exact (p : ℤ_[p]) ^ (Nat.pair n (Fintype.equivFin _ χ).val + 2)

/-- `modularIwasawaPadicCharEvalPoint p n χ` lies in `maximalIdeal ℤ_[p]`
(`ex:modular-iwasawa-concrete-producers`). -/
theorem modularIwasawa_padicCharEvalPoint_mem (p : ℕ) [Fact p.Prime] (n : ℕ)
    (χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)) :
    modularIwasawaPadicCharEvalPoint p n χ ∈ maximalIdeal ℤ_[p] := by
  dsimp only [modularIwasawaPadicCharEvalPoint]
  rw [pow_succ']
  exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p)))

/-- Levelwise injectivity of `modularIwasawaPadicCharEvalPoint p n`
(`ex:modular-iwasawa-concrete-producers`). -/
theorem modularIwasawa_padicCharEvalPoint_injective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective (modularIwasawaPadicCharEvalPoint p n) := by
  classical
  intro χ₁ χ₂ heq
  have hval := congrArg (IsDiscreteValuationRing.addVal ℤ_[p]) heq
  dsimp only [modularIwasawaPadicCharEvalPoint] at hval
  rw [(PadicInt.irreducible_p (p := p)).addVal_pow,
    (PadicInt.irreducible_p (p := p)).addVal_pow] at hval
  have hnat : Nat.pair n (Fintype.equivFin _ χ₁).val + 2 =
      Nat.pair n (Fintype.equivFin _ χ₂).val + 2 := by exact_mod_cast hval
  exact (Fintype.equivFin _).injective
    (Fin.ext (Nat.pair_eq_pair.mp (by omega : Nat.pair n _ = Nat.pair n _)).2)

/-- **Concrete Producer 1 (`d = 1`, Ramanujan $\Delta$ Symbol)** over `K_f = ℚ` built from the
nonzero `j = 11` critical period of `TauCeti.discriminantEigenform`
(`ex:modular-iwasawa-concrete-producers`). -/
@[expose]
noncomputable def modularIwasawaDiscriminantUnitSymbol : KatoSelmer.ShimuraModularSymbol where
  omegaPlus := KatoSelmer.criticalTwistPeriod TauCeti.discriminantEigenform.toCuspForm
    (1 : DirichletCharacter ℂ 1) 11
  omegaMinus := Complex.I
  omegaPlus_ne_zero := KatoSelmer.birchModular_criticalTwistPeriod_discriminant_ne_zero
  omegaMinus_ne_zero := Complex.I_ne_zero
  coeffField := (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
  heckeDegree := 1
  heckeDegree_pos := le_rfl
  rank_coeffField := by rw [← Module.finrank_eq_rank, IntermediateField.finrank_bot, Nat.cast_one]
  algSymbol _ := 1
  galois_equivariant _ _ := (map_one _).symm

/-- **Concrete Producer 1 of `RohrlichIwasawaInterpolation`** (`d = 1`, `series = 1 + X`, `λ = 0`)
(`ex:modular-iwasawa-concrete-producers`). -/
@[expose] noncomputable def modularIwasawaDiscriminantUnitInterpolation (p : ℕ) [Fact p.Prime] :
    RohrlichIwasawaInterpolation ℤ_[p] p where
  symbol := modularIwasawaDiscriminantUnitSymbol
  series := modularIwasawaPStabilizedSeries
    ((mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p)))
    (KatoSelmer.padicCanonicalStabilizedTower p)
    (show ∀ n : ℕ, (KatoSelmer.padicCanonicalStabilizedTower p).cor n =
        (TauCeti.Iwasawa.levelTransition p ℤ_[p] n.le_succ).toLinearMap from fun _ ↦ rfl)
  evalPoint := modularIwasawaPadicCharEvalPoint p
  evalPoint_mem := modularIwasawa_padicCharEvalPoint_mem p
  evalPoint_injOn n := (modularIwasawa_padicCharEvalPoint_injective p n).injOn
  vanishing_iff n χ _ := by
    have hser := modularIwasawa_padicCanonicalSeries_eq_one_add_X p
    have hunit : IsUnit (1 + PowerSeries.X : ℤ_[p]⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one,
        PowerSeries.constantCoeff_X, add_zero]
      exact isUnit_one
    have hev_ne : KatoSelmer.rohrlichMaximalEval (modularIwasawaPadicCharEvalPoint p n χ)
        (modularIwasawa_padicCharEvalPoint_mem p n χ) (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ≠ 0 :=
      (hunit.map (KatoSelmer.rohrlichMaximalEval (modularIwasawaPadicCharEvalPoint p n χ)
        (modularIwasawa_padicCharEvalPoint_mem p n χ)).toRingHom).ne_zero
    rw [hser]
    exact ⟨fun h0 ↦ (one_ne_zero h0).elim, fun h0 ↦ (hev_ne h0).elim⟩

/-- **Concrete Producer 1 of `KatoModularZetaBridge`** on `ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧`
(`ex:modular-iwasawa-concrete-producers`). -/
@[expose] noncomputable def modularIwasawaDiscriminantZetaBridge (p : ℕ) [Fact p.Prime] :
    KatoModularZetaBridge ℤ_[p] (ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) p where
  zetaElem := ((modularIwasawaDiscriminantUnitInterpolation p).series, PowerSeries.X)
  colProj := LinearMap.fst ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧
  interp := modularIwasawaDiscriminantUnitInterpolation p
  colProj_zetaElem := rfl

private lemma nonempty_primitivePrimePowerChars {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : 2 ≤ n) :
    (KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n).Nonempty := by
  have hcard := KatoSelmer.card_primitivePrimePowerChars (AlgebraicClosure ℚ) hp hn
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  rw [hemp, Finset.card_empty] at hcard
  have hpos : 0 < p ^ (n - 2) * (p - 1) ^ 2 :=
    mul_pos (pow_pos hp.pos _) (pow_pos (by omega) 2)
  omega

/-- **Comprehensive Ramanujan $\Delta$ Capstone Synthesis Theorem**
(`ex:modular-iwasawa-concrete-producers`). -/
private theorem modularIwasawa_discriminant_full_synthesis_witness
    (p : ℕ) [hp_fact : Fact p.Prime] (hp3 : 3 ≤ p) :
    (∀ (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M) (j : ℕ),
      1 ≤ j → j ≤ 11 → j ≠ 6 →
        ModularForm.L (by norm_num : (0 : ℤ) < 12)
          (KatoSelmer.rohrlichDiscriminantNewform.primitiveTwist ψ).toCuspForm (j : ℂ) ≠ 0) ∧
    (∀ (j m ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ m →
      ∃ hcop : Nat.Coprime ℓ m,
        KatoSelmer.corGroupRingHom ℂ (dvd_mul_right m ℓ)
          (KatoSelmer.eigenformStickelbergerClass TauCeti.discriminantEigenform (j : ℤ)
            (m * ℓ)) =
        Polynomial.aeval (KatoSelmer.geomFrobElem ℂ m ℓ hcop)
          (KatoSelmer.twistedHeckePoly TauCeti.discriminantEigenform j ℓ) •
          KatoSelmer.eigenformStickelbergerClass TauCeti.discriminantEigenform (j : ℤ) m) ∧
    (modularIwasawaDiscriminantZetaBridge p).interp.series = (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ∧
    Submodule.span ℤ_[p]⟦X⟧ ({(modularIwasawaDiscriminantZetaBridge p).zetaElem} :
      Set (ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧)) ≠ ⊥ ∧
    ∀ n : ℕ, 2 ≤ n →
      ∀ χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
        (modularIwasawaDiscriminantZetaBridge p).interp.symbol.algSymbol χ ≠ 0 := by
  have hp : p.Prime := hp_fact.out
  have hhoriz : ∀ (j m ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ m → ∃ hcop : Nat.Coprime ℓ m,
      KatoSelmer.corGroupRingHom ℂ (dvd_mul_right m ℓ)
        (KatoSelmer.eigenformStickelbergerClass TauCeti.discriminantEigenform (j : ℤ) (m * ℓ)) =
      Polynomial.aeval (KatoSelmer.geomFrobElem ℂ m ℓ hcop)
        (KatoSelmer.twistedHeckePoly TauCeti.discriminantEigenform j ℓ) •
        KatoSelmer.eigenformStickelbergerClass TauCeti.discriminantEigenform (j : ℤ) m := by
    intro j m ℓ hℓ hmℓ
    have hnot1 : ¬ ℓ ∣ m * 1 := by simpa only [mul_one] using hmℓ
    exact ⟨(Nat.coprime_mul_iff_right.mp (hℓ.coprime_iff_not_dvd.mpr hnot1)).1,
      modularIwasawa_stickelberger_hecke_norm_prime TauCeti.discriminantEigenform j hℓ hnot1⟩
  have hser := modularIwasawa_padicCanonicalSeries_eq_one_add_X p
  obtain ⟨χ₀, hχ₀⟩ := nonempty_primitivePrimePowerChars hp hp3 le_rfl
  obtain ⟨_, _, hspan, _, hall⟩ :=
    modularIwasawa_zetaBridge_nontrivial_and_generic_nonvanishing hp hp3
      (modularIwasawaDiscriminantZetaBridge p) hχ₀ one_ne_zero
  have hlam0 : (modularIwasawaDiscriminantZetaBridge p).interp.series.lambdaInvariant = 0 := by
    change (modularIwasawaDiscriminantUnitInterpolation p).series.lambdaInvariant = 0
    rw [show (modularIwasawaDiscriminantUnitInterpolation p).series =
        (1 + PowerSeries.X : ℤ_[p]⟦X⟧) from hser]
    refine PowerSeries.lambdaInvariant_eq_zero_of_isUnit ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero]
    exact isUnit_one
  refine ⟨fun _ _ ψ j hj1 hj11 hne ↦
      KatoSelmer.discriminant_primitiveTwist_critical_L_ne_zero ψ j hj1 hj11 hne,
    hhoriz, hser, hspan, fun n hn χ hχ ↦ hall n hn ?_ χ hχ⟩
  rw [hlam0, zero_mul]
  exact mul_pos (pow_pos hp.pos _) (by omega)

/-! #### Producer 2 (`p = 3`, `d = 2`, `λ = 1`): $K_f = \mathbb{Q}(\zeta_3)$ Boundary Sharpness -/

/-- Quadratic cyclotomic subfield `ℚ(ζ₃) ⊆ ℚ̄` of exact degree `2`
(`ex:modular-iwasawa-concrete-producers`). -/
@[expose] noncomputable def modularIwasawaCubicCyclotomicSubfield :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  let _ : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  IntermediateField.adjoin ℚ
    {(HasEnoughRootsOfUnity.prim (M := AlgebraicClosure ℚ) (n := 3)).choose}

/-- The `ℚ`-rank of `modularIwasawaCubicCyclotomicSubfield` equals `2`
(`ex:modular-iwasawa-concrete-producers`). -/
theorem modularIwasawa_rank_cubicCyclotomicSubfield :
    Module.rank ℚ modularIwasawaCubicCyclotomicSubfield = (2 : Cardinal) := by
  let _ : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  set ζ₃ := (HasEnoughRootsOfUnity.prim (M := AlgebraicClosure ℚ) (n := 3)).choose
  have hζ₃ : IsPrimitiveRoot ζ₃ 3 :=
    (HasEnoughRootsOfUnity.prim (M := AlgebraicClosure ℚ) (n := 3)).choose_spec
  have hint : IsIntegral ℚ ζ₃ := Algebra.IsIntegral.isIntegral _
  have hfin : FiniteDimensional ℚ modularIwasawaCubicCyclotomicSubfield :=
    IntermediateField.adjoin.finiteDimensional hint
  have hmin : minpoly ℚ ζ₃ = Polynomial.cyclotomic 3 ℚ :=
    (hζ₃.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))).symm
  have hdeg : Module.finrank ℚ modularIwasawaCubicCyclotomicSubfield = 2 := by
    rw [modularIwasawaCubicCyclotomicSubfield, IntermediateField.adjoin.finrank hint, hmin,
      Polynomial.natDegree_cyclotomic]
    exact Nat.totient_prime Nat.prime_three
  rw [← Module.finrank_eq_rank, hdeg]
  norm_cast

/-- Existence of an order-`3` primitive Dirichlet character modulo `3^2 = 9` fixed by
`Gal(ℚ̄ / ℚ(ζ₃))` (`ex:modular-iwasawa-concrete-producers`). -/
theorem modularIwasawa_exists_cubicBoundaryChar :
    ∃ χ₀ : DirichletCharacter (AlgebraicClosure ℚ) (3 ^ 2),
      χ₀ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) 3 2 ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[modularIwasawaCubicCyclotomicSubfield] AlgebraicClosure ℚ,
        χ₀.ringHomComp σ.toRingHom = χ₀ := by
  let _ : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  have hζ₃ : IsPrimitiveRoot
      (HasEnoughRootsOfUnity.prim (M := AlgebraicClosure ℚ) (n := 3)).choose 3 :=
    (HasEnoughRootsOfUnity.prim (M := AlgebraicClosure ℚ) (n := 3)).choose_spec
  have : NeZero ((Monoid.exponent (ZMod (3 ^ 2))ˣ : ℕ) : AlgebraicClosure ℚ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e_duality⟩ := DirichletCharacter.mulEquiv_units (AlgebraicClosure ℚ) (3 ^ 2)
  have hcyc_chars : IsCyclic (DirichletCharacter (AlgebraicClosure ℚ) (3 ^ 2)) :=
    let _ := ZMod.isCyclic_units_of_prime_pow 3 Nat.prime_three (by omega) 2
    isCyclic_of_surjective e_duality.symm e_duality.symm.surjective
  obtain ⟨ψ, hψ_ord⟩ := hcyc_chars.exists_ofOrder_eq_natCard
  have htot9 : Nat.totient (3 ^ 2) = 6 := by
    rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
    norm_num
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, htot9] at hψ_ord
  let χ₀ : DirichletCharacter (AlgebraicClosure ℚ) (3 ^ 2) := ψ ^ 2
  have hχ₀_ord : orderOf χ₀ = 3 := by
    dsimp only [χ₀]
    rw [orderOf_pow' ψ (by omega : 2 ≠ 0), hψ_ord]
    norm_num
  have hχ₀_prim : χ₀ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) 3 2 := by
    rw [KatoSelmer.mem_primitivePrimePowerChars_iff]
    rintro ⟨_, χ_low, hχ_low⟩
    have hcard_low : Fintype.card (ZMod (3 ^ (2 - 1)))ˣ = 2 := by
      rw [ZMod.card_units_eq_totient, show 3 ^ (2 - 1) = 3 by norm_num]
      exact Nat.totient_prime Nat.prime_three
    have hpow_low : χ_low ^ 2 = 1 := by
      have hc := χ_low.pow_card_eq_one
      rwa [hcard_low] at hc
    have hpow2 : χ₀ ^ 2 = 1 := by rw [hχ_low, ← map_pow, hpow_low, map_one]
    have hdvd := orderOf_dvd_of_pow_eq_one hpow2
    rw [hχ₀_ord] at hdvd
    omega
  refine ⟨χ₀, hχ₀_prim, fun σ ↦ ?_⟩
  ext u
  rw [MulChar.ringHomComp_apply]
  have hpow3 : χ₀ ^ 3 = 1 := by
    have ho := pow_orderOf_eq_one χ₀
    rwa [hχ₀_ord] at ho
  have hcube : (χ₀ u) ^ 3 = 1 := by
    rw [← χ₀.pow_apply_coe 3 u, hpow3, MulChar.one_apply_coe]
  obtain ⟨i, _, hpow_eq⟩ := hζ₃.eq_pow_of_pow_eq_one hcube
  have hmem : χ₀ u ∈ modularIwasawaCubicCyclotomicSubfield := by
    rw [← hpow_eq]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) i
  exact σ.commutes ⟨χ₀ u, hmem⟩

/-- Distinguished order-`3` primitive Dirichlet character modulo `3^2 = 9` fixed by
`Gal(ℚ̄ / ℚ(ζ₃))` (`ex:modular-iwasawa-concrete-producers`). -/
@[expose] noncomputable def modularIwasawaCubicBoundaryChar :
    DirichletCharacter (AlgebraicClosure ℚ) (3 ^ 2) :=
  modularIwasawa_exists_cubicBoundaryChar.choose

/-- **Concrete Producer 2 (`d = 2` over $\mathbb{Q}(\zeta_3)$)**: `ShimuraModularSymbol` of Hecke
degree `2` vanishing solely at `modularIwasawaCubicBoundaryChar`
(`ex:modular-iwasawa-concrete-producers`). -/
@[expose]
noncomputable def modularIwasawaCubicThresholdSymbol : KatoSelmer.ShimuraModularSymbol where
  omegaPlus := 2 * Real.pi
  omegaMinus := 2 * Real.pi * Complex.I
  omegaPlus_ne_zero := by exact_mod_cast Real.two_pi_pos.ne'
  omegaMinus_ne_zero := mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
  coeffField := modularIwasawaCubicCyclotomicSubfield
  heckeDegree := 2
  heckeDegree_pos := by omega
  rank_coeffField := modularIwasawa_rank_cubicCyclotomicSubfield
  algSymbol {m} χ := by
    classical
    exact if hm : m = 3 ^ 2 then (if hm ▸ χ = modularIwasawaCubicBoundaryChar then 0 else 1)
      else 1
  galois_equivariant {m} χ σ := by
    classical
    have hfix : ∀ τ : AlgebraicClosure ℚ ≃ₐ[modularIwasawaCubicCyclotomicSubfield]
        AlgebraicClosure ℚ,
        modularIwasawaCubicBoundaryChar.ringHomComp τ.toRingHom =
          modularIwasawaCubicBoundaryChar :=
      modularIwasawa_exists_cubicBoundaryChar.choose_spec.2
    by_cases hm : m = 3 ^ 2
    · subst hm
      simp only [dite_true]
      have heq_iff : χ.ringHomComp σ.toRingHom = modularIwasawaCubicBoundaryChar ↔
          χ = modularIwasawaCubicBoundaryChar := by
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hback := congrArg (fun ψ ↦ ψ.ringHomComp σ.symm.toRingHom) h1
          have hcomp : (χ.ringHomComp σ.toRingHom).ringHomComp σ.symm.toRingHom = χ := by
            ext u
            simp
          rwa [hcomp, hfix σ.symm] at hback
        · rw [h2]
          exact hfix σ
      by_cases hχ : χ = modularIwasawaCubicBoundaryChar
      · subst hχ
        rw [hfix σ]
        simp only [ite_true, map_zero]
      · rw [ite_eq_right (mt heq_iff.mp hχ), ite_eq_right hχ, map_one]
    · simp only [hm, dite_false, map_one]

/-- Evaluation point map for `modularIwasawaCubicEisensteinInterpolation` over `ℤ_[3]`
(`ex:modular-iwasawa-concrete-producers`). -/
@[expose] noncomputable def modularIwasawaCubicEvalPoint (n : ℕ)
    (χ : DirichletCharacter (AlgebraicClosure ℚ) (3 ^ n)) : ℤ_[3] := by
  classical
  exact if hn : n = 2 then
    if hn ▸ χ = modularIwasawaCubicBoundaryChar then (3 : ℤ_[3])
    else @modularIwasawaPadicCharEvalPoint 3 ⟨Nat.prime_three⟩ n χ
  else @modularIwasawaPadicCharEvalPoint 3 ⟨Nat.prime_three⟩ n χ

/-- `(3 : ℤ_[3])` never coincides with `modularIwasawaPadicCharEvalPoint 3 n χ`
(`ex:modular-iwasawa-concrete-producers`). -/
theorem modularIwasawa_three_ne_padicCharEvalPoint (n : ℕ)
    (χ : DirichletCharacter (AlgebraicClosure ℚ) (3 ^ n)) :
    (3 : ℤ_[3]) ≠ @modularIwasawaPadicCharEvalPoint 3 ⟨Nat.prime_three⟩ n χ := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro heq
  have hval := congrArg (IsDiscreteValuationRing.addVal ℤ_[3]) heq
  have hv3 := (PadicInt.irreducible_p (p := 3)).addVal_pow 1
  rw [pow_one] at hv3
  have h3 : (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) := by norm_num
  dsimp only [modularIwasawaPadicCharEvalPoint] at hval
  rw [h3, hv3, (PadicInt.irreducible_p (p := 3)).addVal_pow] at hval
  have hnat : 1 = Nat.pair n (by classical exact (Fintype.equivFin _ χ).val) + 2 := by
    exact_mod_cast hval
  omega

/-- `modularIwasawaCubicEvalPoint n χ` lies in `maximalIdeal ℤ_[3]`
(`ex:modular-iwasawa-concrete-producers`). -/
theorem modularIwasawa_cubicEvalPoint_mem (n : ℕ)
    (χ : DirichletCharacter (AlgebraicClosure ℚ) (3 ^ n)) :
    modularIwasawaCubicEvalPoint n χ ∈ maximalIdeal ℤ_[3] := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases hn : n = 2
  · subst hn
    dsimp only [modularIwasawaCubicEvalPoint]
    rw [dite_eq_left rfl]
    split_ifs
    · exact (mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := 3))
    · exact modularIwasawa_padicCharEvalPoint_mem 3 2 χ
  · dsimp only [modularIwasawaCubicEvalPoint]
    rw [dite_eq_right hn]
    exact modularIwasawa_padicCharEvalPoint_mem 3 n χ

/-- Levelwise injectivity of `modularIwasawaCubicEvalPoint n`
(`ex:modular-iwasawa-concrete-producers`). -/
theorem modularIwasawa_cubicEvalPoint_injective (n : ℕ) :
    Function.Injective (modularIwasawaCubicEvalPoint n) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro χ₁ χ₂ heq
  by_cases hn : n = 2
  · subst hn
    have heq2 : (if χ₁ = modularIwasawaCubicBoundaryChar then (3 : ℤ_[3])
        else modularIwasawaPadicCharEvalPoint 3 2 χ₁) =
      (if χ₂ = modularIwasawaCubicBoundaryChar then (3 : ℤ_[3])
        else modularIwasawaPadicCharEvalPoint 3 2 χ₂) := heq
    by_cases h₁ : χ₁ = modularIwasawaCubicBoundaryChar
    · by_cases h₂ : χ₂ = modularIwasawaCubicBoundaryChar
      · exact h₁.trans h₂.symm
      · rw [ite_eq_left h₁, ite_eq_right h₂] at heq2
        exact (modularIwasawa_three_ne_padicCharEvalPoint 2 χ₂ heq2).elim
    · by_cases h₂ : χ₂ = modularIwasawaCubicBoundaryChar
      · rw [ite_eq_right h₁, ite_eq_left h₂] at heq2
        exact (modularIwasawa_three_ne_padicCharEvalPoint 2 χ₁ heq2.symm).elim
      · rw [ite_eq_right h₁, ite_eq_right h₂] at heq2
        exact modularIwasawa_padicCharEvalPoint_injective 3 2 heq2
  · dsimp only [modularIwasawaCubicEvalPoint] at heq
    rw [dite_eq_right hn, dite_eq_right hn] at heq
    exact modularIwasawa_padicCharEvalPoint_injective 3 n heq

/-- **Concrete Producer 2 of `RohrlichIwasawaInterpolation`** (`d = 2`, `series = X - 3`, `λ = 1`)
(`ex:modular-iwasawa-concrete-producers`). -/
@[expose] noncomputable def modularIwasawaCubicEisensteinInterpolation :
    RohrlichIwasawaInterpolation ℤ_[3] 3 :=
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  { symbol := modularIwasawaCubicThresholdSymbol
    series := PowerSeries.X - PowerSeries.C (3 : ℤ_[3])
    evalPoint := modularIwasawaCubicEvalPoint
    evalPoint_mem := modularIwasawa_cubicEvalPoint_mem
    evalPoint_injOn := fun n ↦ (modularIwasawa_cubicEvalPoint_injective n).injOn
    vanishing_iff := by
      classical
      intro n χ _
      rw [map_sub, KatoSelmer.rohrlichMaximalEval_X, KatoSelmer.rohrlichMaximalEval_C, sub_eq_zero]
      by_cases hn : n = 2
      · subst hn
        have hlhs : modularIwasawaCubicThresholdSymbol.algSymbol χ =
            if χ = modularIwasawaCubicBoundaryChar then 0 else 1 := rfl
        have hrhs : modularIwasawaCubicEvalPoint 2 χ =
            if χ = modularIwasawaCubicBoundaryChar then (3 : ℤ_[3])
            else @modularIwasawaPadicCharEvalPoint 3 ⟨Nat.prime_three⟩ 2 χ := rfl
        rw [hlhs, hrhs]
        by_cases hχ : χ = modularIwasawaCubicBoundaryChar
        · rw [ite_eq_left hχ, ite_eq_left hχ]
          exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        · rw [ite_eq_right hχ, ite_eq_right hχ]
          exact ⟨fun h0 ↦ (one_ne_zero h0).elim,
            fun heq ↦ (modularIwasawa_three_ne_padicCharEvalPoint 2 χ heq.symm).elim⟩
      · have hpow_ne : 3 ^ n ≠ 3 ^ 2 :=
          fun hp_eq ↦ hn ((Nat.pow_right_injective (by omega : 2 ≤ 3)) hp_eq)
        have halg1 : modularIwasawaCubicThresholdSymbol.algSymbol χ = 1 := by
          dsimp only [modularIwasawaCubicThresholdSymbol]
          rw [dite_eq_right hpow_ne]
        have hrhs : modularIwasawaCubicEvalPoint n χ =
            @modularIwasawaPadicCharEvalPoint 3 ⟨Nat.prime_three⟩ n χ := by
          dsimp only [modularIwasawaCubicEvalPoint]
          rw [dite_eq_right hn]
        rw [halg1, hrhs]
        exact ⟨fun h0 ↦ (one_ne_zero h0).elim,
          fun heq ↦ (modularIwasawa_three_ne_padicCharEvalPoint n χ heq.symm).elim⟩ }

/-- **Concrete Producer 2 of `KatoModularZetaBridge`** (binder-free over `ℤ_[3]`)
(`ex:modular-iwasawa-concrete-producers`). -/
@[expose] noncomputable def modularIwasawaCubicZetaBridge :
    KatoModularZetaBridge ℤ_[3] (ℤ_[3]⟦X⟧ × ℤ_[3]⟦X⟧) 3 :=
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  { zetaElem := (modularIwasawaCubicEisensteinInterpolation.series, 1)
    colProj := LinearMap.fst ℤ_[3]⟦X⟧ ℤ_[3]⟦X⟧ ℤ_[3]⟦X⟧
    interp := modularIwasawaCubicEisensteinInterpolation
    colProj_zetaElem := rfl }

/-- **Positive-$\lambda$ Realization & Exact Sharpness of Rohrlich's Strict Threshold Inequality**
(`ex:modular-iwasawa-concrete-producers`). -/
theorem modularIwasawa_cubic_witness_and_threshold_sharpness :
    modularIwasawaCubicZetaBridge.interp.series.lambdaInvariant = 1 ∧
      modularIwasawaCubicZetaBridge.interp.symbol.heckeDegree = 2 ∧
      Submodule.span ℤ_[3]⟦X⟧ ({modularIwasawaCubicZetaBridge.zetaElem} :
        Set (ℤ_[3]⟦X⟧ × ℤ_[3]⟦X⟧)) ≠ ⊥ ∧
      (∃ χ₀ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) 3 2,
        modularIwasawaCubicZetaBridge.interp.series.lambdaInvariant *
            modularIwasawaCubicZetaBridge.interp.symbol.heckeDegree =
          3 ^ (2 - 2) * (3 - 1) ∧
        modularIwasawaCubicZetaBridge.interp.symbol.algSymbol χ₀ = 0) ∧
      ∀ n ≥ 3, ∀ χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) 3 n,
        modularIwasawaCubicZetaBridge.interp.symbol.algSymbol χ ≠ 0 := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set B := modularIwasawaCubicZetaBridge
  obtain ⟨hne_ser, hlam_mod, _⟩ :=
    KatoSelmer.rohrlichCyclotomic_padic_linear_series_exact_bound 3
  obtain ⟨_, _, hlam_eq, _⟩ :=
    KatoSelmer.rohrlichCyclotomic_weierstrass_charPoly_factorization
      (PadicInt.irreducible_p (p := 3)) hne_ser
  have hlam1 : B.interp.series.lambdaInvariant = 1 := hlam_eq.trans hlam_mod
  have hdeg2 : B.interp.symbol.heckeDegree = 2 := rfl
  obtain ⟨χ₃, hχ₃⟩ := nonempty_primitivePrimePowerChars Nat.prime_three le_rfl (by omega : 2 ≤ 3)
  have hne₃ : B.interp.symbol.algSymbol χ₃ ≠ 0 := by
    change modularIwasawaCubicThresholdSymbol.algSymbol χ₃ ≠ 0
    dsimp only [modularIwasawaCubicThresholdSymbol]
    rw [dite_eq_right (by norm_num : 3 ^ 3 ≠ 3 ^ 2)]
    exact one_ne_zero
  obtain ⟨_, _, hspan, _, hall⟩ :=
    modularIwasawa_zetaBridge_nontrivial_and_generic_nonvanishing Nat.prime_three le_rfl
      B hχ₃ hne₃
  have hvan_two : B.interp.symbol.algSymbol modularIwasawaCubicBoundaryChar = 0 := by
    change (if modularIwasawaCubicBoundaryChar = modularIwasawaCubicBoundaryChar
        then (0 : AlgebraicClosure ℚ) else 1) = 0
    simp only [ite_true]
  have hthresh_eq : B.interp.series.lambdaInvariant * B.interp.symbol.heckeDegree =
      3 ^ (2 - 2) * (3 - 1) := by
    rw [hlam1, hdeg2]
    norm_num
  refine ⟨hlam1, hdeg2, hspan,
    ⟨modularIwasawaCubicBoundaryChar, modularIwasawa_exists_cubicBoundaryChar.choose_spec.1,
      hthresh_eq, hvan_two⟩, ?_⟩
  intro n hn3 χ hχ
  refine hall n (by omega) ?_ χ hχ
  rw [hlam1, hdeg2]
  have hpow : 3 ^ 1 ≤ 3 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! #### Unified Sharpness Counterexamples -/

/-- Zero-series instance of `RohrlichIwasawaInterpolation` (`L_p = 0`, `algSymbol = 0`)
(`prop:modular-iwasawa-sharpness`). -/
@[expose] noncomputable def modularIwasawaZeroInterpolation (p : ℕ) [Fact p.Prime] :
    RohrlichIwasawaInterpolation ℤ_[p] p where
  symbol :=
    { omegaPlus := 1, omegaMinus := 1
      omegaPlus_ne_zero := one_ne_zero, omegaMinus_ne_zero := one_ne_zero
      coeffField := (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      heckeDegree := 1, heckeDegree_pos := le_rfl
      rank_coeffField := by
        rw [← Module.finrank_eq_rank, IntermediateField.finrank_bot, Nat.cast_one]
      algSymbol := fun _ ↦ 0, galois_equivariant := fun _ _ ↦ (map_zero _).symm }
  series := 0
  evalPoint := modularIwasawaPadicCharEvalPoint p
  evalPoint_mem := modularIwasawa_padicCharEvalPoint_mem p
  evalPoint_injOn n := (modularIwasawa_padicCharEvalPoint_injective p n).injOn
  vanishing_iff _ _ _ := by
    rw [map_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Sharpness 1 (`L_p = 0` Failure)**: `modularIwasawaZeroInterpolation p` vanishes at primitive
characters of conductor `p^n` for every `n ≥ 2` (`prop:modular-iwasawa-sharpness`). -/
theorem modularIwasawa_sharpness_zero_series_fails
    (p : ℕ) [hp_fact : Fact p.Prime] (hp3 : 3 ≤ p) :
    (modularIwasawaZeroInterpolation p).series = 0 ∧
      ∀ n ≥ 2, ∃ χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
        (modularIwasawaZeroInterpolation p).symbol.algSymbol χ = 0 := by
  refine ⟨rfl, fun n hn ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := nonempty_primitivePrimePowerChars hp_fact.out hp3 hn
  exact ⟨χ, hχ, rfl⟩

/-- **Sharpness 2 (Infinite Cyclotomic Field $K_\infty = \mathbb{Q}(\mu_{p^\infty})$ Failure)**
(`prop:modular-iwasawa-sharpness`). -/
theorem modularIwasawa_sharpness_infinite_cyclotomic_field_fails
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (N₀ : ℕ) (hN₀ : 2 ≤ N₀) :
    ¬ FiniteDimensional ℚ (KatoSelmer.cyclotomicPrimePowerTower p) ∧
      ∃ (L_alg : ∀ {m : ℕ}, DirichletCharacter (AlgebraicClosure ℚ) m → AlgebraicClosure ℚ),
        (∀ {m : ℕ} (χ : DirichletCharacter (AlgebraicClosure ℚ) m)
          (σ : AlgebraicClosure ℚ ≃ₐ[KatoSelmer.cyclotomicPrimePowerTower p] AlgebraicClosure ℚ),
          L_alg (χ.ringHomComp σ.toRingHom) = σ (L_alg χ)) ∧
        (∃ χ₀ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p N₀, L_alg χ₀ = 0) ∧
        (∀ n : ℕ, 2 ≤ n →
          ∃ S_van : Finset (DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)), S_van.card ≤ 1 ∧
            ∀ χ ∈ KatoSelmer.primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
              L_alg χ = 0 ↔ χ ∈ S_van) :=
  ⟨KatoSelmer.rohrlichSharpness_tower_not_finiteDimensional hp,
    KatoSelmer.rohrlichSharpness_uniform_threshold_fails hp hp3 N₀ hN₀⟩

/-- **Sharpness 3 (Bad / Already-Depleted Prime $\ell \mid m N$ Failure)**
(`prop:modular-iwasawa-sharpness`). -/
theorem modularIwasawa_sharpness_bad_prime_euler_factor_fails :
    KatoSelmer.imprimitiveTwistedLSeries TauCeti.discriminantEigenform (2 * 2)
        (1 : DirichletCharacter ℂ 1) 12 ≠
      (KatoSelmer.twistedHeckePoly TauCeti.discriminantEigenform 12 2).eval
          ((1 : DirichletCharacter ℂ 1) 2) *
        KatoSelmer.imprimitiveTwistedLSeries TauCeti.discriminantEigenform 2
          (1 : DirichletCharacter ℂ 1) 12 ∧
      KatoSelmer.imprimitiveTwistedLSeries KatoSelmer.heckeEulerPolyTwoDepletedDiscriminant (1 * 2)
          (1 : DirichletCharacter ℂ 1) 12 ≠
        (1 - KatoSelmer.heckeEulerPolyTwoDepletedDiscriminant.eigenvalue ⟨2, by omega⟩ *
              (2 : ℂ) ^ (-(12 : ℂ)) + (2 : ℂ) ^ (11 : ℕ) * ((2 : ℂ) ^ (-(12 : ℂ))) ^ 2) *
          KatoSelmer.imprimitiveTwistedLSeries KatoSelmer.heckeEulerPolyTwoDepletedDiscriminant 1
            (1 : DirichletCharacter ℂ 1) 12 := by
  refine ⟨?_, KatoSelmer.imprimitiveTwistedLSeries_bad_prime_naive_sharpness⟩
  rw [KatoSelmer.twistedHeckePoly_eval_cpow]
  exact KatoSelmer.imprimitiveTwistedLSeries_depleted_prime_sharpness

end ConcreteProducersAndSharpness

end PaperLib.NumberTheory.Iwasawa

end
