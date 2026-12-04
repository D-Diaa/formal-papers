/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoHeckeCutout
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.DualIsogenySpan
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.GaussDivisorReduction
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCorrBridge
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeCorr

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation

/-!
# Prime-to-Level Hecke Reduction and Good-Reduction Frobenius Power Bridge

This module bridges the faithful characteristic-zero Hecke correspondence action on
`CuspForm (Γ₁(M)) 2` (from `RationalHeckeCorr`) into `GaussDivisorReduction`, `DualIsogenySpan`,
`CastelnuovoHeckeCutout`, and `ModularCorrBridge`:

1. **Prime-to-level Hecke reduction** (`primeToLevelHeckeAlgebraInt`,
   `primeToLevelHeckeAlgebraIntLiftOfFaithful`, `primeToLevelHeckeAlgebraIntHomOfFaithful`,
   `modCurve_degenerate_frobenius_power_of_primeToLevel_spans`): eliminates any dependence on
   bad-prime $U_q$ operators ($q \mid M$) by lifting the prime-to-$M$ integral Hecke algebra
   $\mathbb{T}_{\mathbb{Z}}^{(M)}(M, 2)$ along any faithful characteristic-$0$ correspondence
   representation.
2. **Good-reduction bridge via `DualIsogenySpan`**
   (`modCurve_degenerate_frobenius_power_of_span_reduction`,
   `modCurve_degenerate_frobenius_power_of_good_reduction`,
   `modCurve_degenerate_frobenius_power_of_direct_reduction`): combines `ratCorrToCuspFormEnd`,
   `GaussDivisorReduction.redCorrRingHom`, Rosati positivity,
   `DualIsogenySpan.exists_heckeSpan_mod_prime`, and the Eichler–Shimura congruence to produce an
   explicit characteristic-$0$ Hecke correspondence `ξ₀ ∈ ratHeckeCorrSubring M h5` with positive
   integer eigenvalue on `oldspaceEigenform f hNM` whose reduction `E₁_mod` satisfies both the
   Frobenius power identity `E₁_mod * frobCorr^s = ℓ^(s/2) • E₁_mod` and the relative Verschiebung
   power identity `corrZeroToEnd E₁_mod * relVerschiebungEnd^s = ℓ^(s/2) • corrZeroToEnd E₁_mod`.
3. **Coleman–Edixhoven `CorrZero` output bridge**
   (`modCurve_coleman_corrZero_frobenius_power_of_good_reduction`): transports the relative
   Verschiebung power identity directly into the `ColemanEdixhovenSemisimplicity.CorrZero`
   Frobenius power identity consumed by
   `FormalTubeLifting.coleman_edixhoven_weight_two_of_laurent_kaehler`.

All results are proved under standard Lean axioms.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of
  the Mathematical Society of Japan **11**, Princeton University Press (1971), Ch. 7.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 12–13.
* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the $U_p$-operator on modular
  forms*, Math. Ann. **310** (1998), 119–127.
-/

public noncomputable section

open AlgebraicGeometry CongruenceSubgroup HeckeRing.GL2 Matrix.SpecialLinearGroup
open ModularForm ModularGroup TauCeti UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoHeckeCutout
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
open PaperLib.GaloisRepresentation.ModularNewform.DualIsogenySpan
open PaperLib.GaloisRepresentation.ModularNewform.GaussDivisorReduction
open PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
open PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeCorr
open PaperLib.GaloisRepresentation.ModularNewform.SimCurveBase
open PaperLib.GaloisRepresentation.ModularNewform.SimCurveField
open PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
open scoped MatrixGroups ModularForm TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeBridge

/-! ### 1. Prime-to-Level Integral Hecke Algebra and Faithful Reduction -/

section PrimeToLevelHecke

/-- The integral prime-to-`M` Hecke algebra `𝕋_ℤ^{(M)}(M, 2)` on `CuspForm (Γ₁(M)) 2`, generated
over `ℤ` by `T_q` for all primes `q ∤ M` and all diamond operators `⟨u⟩`. -/
def primeToLevelHeckeAlgebraInt (M : ℕ) [NeZero M] :
    Subalgebra ℤ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) :=
  Algebra.adjoin ℤ
    ({T | ∃ (q : ℕ) (hq : q.Prime), ¬ q ∣ M ∧ T = @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩} ∪
      {D | ∃ u : (ZMod M)ˣ, D = diamondOpCusp 2 u})

theorem heckeTCuspNat_mem_primeToLevelHeckeAlgebraInt (M : ℕ) [NeZero M] {q : ℕ} (hq : q.Prime)
    (hqM : ¬ q ∣ M) :
    @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩ ∈ primeToLevelHeckeAlgebraInt M :=
  Algebra.subset_adjoin (Or.inl ⟨q, hq, hqM, rfl⟩)

theorem diamondOpCusp_mem_primeToLevelHeckeAlgebraInt (M : ℕ) [NeZero M] (u : (ZMod M)ˣ) :
    diamondOpCusp 2 u ∈ primeToLevelHeckeAlgebraInt M :=
  Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)

theorem primeToLevelEllHeckeAlgebraInt_le_primeToLevel (M ℓ : ℕ) [NeZero M] :
    primeToLevelEllHeckeAlgebraInt M ℓ ≤ primeToLevelHeckeAlgebraInt M := by
  refine Algebra.adjoin_le ?_
  rintro T (⟨⟨q, hq, hqMℓ⟩, rfl⟩ | ⟨u, rfl⟩)
  · exact heckeTCuspNat_mem_primeToLevelHeckeAlgebraInt M hq
      (fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ))
  · exact diamondOpCusp_mem_primeToLevelHeckeAlgebraInt M u

theorem primeToLevelHeckeAlgebraInt_le_range {M : ℕ} [NeZero M] {R₀ : Type*} [Ring R₀]
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2))
    (T₀ : ∀ (q : ℕ), q.Prime → ¬ q ∣ M → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ M),
      act (T₀ q hq hqM) = @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp 2 u) :
    primeToLevelHeckeAlgebraInt M ≤ act.toIntAlgHom.range := by
  rw [primeToLevelHeckeAlgebraInt, Algebra.adjoin_le_iff]
  rintro T (⟨q, hq, hqM, rfl⟩ | ⟨u, rfl⟩)
  · exact ⟨T₀ q hq hqM, hT q hq hqM⟩
  · exact ⟨D₀ u, hD u⟩

/-- Canonical injective lift `primeToLevelHeckeAlgebraInt M →+* R₀` along an injective
representation `act : R₀ →+* End_ℂ(S₂(Γ₁(M)))` matching all prime-to-`M` Hecke and diamond
generators. -/
def primeToLevelHeckeAlgebraIntLiftOfFaithful {M : ℕ} [NeZero M] {R₀ : Type*} [Ring R₀]
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ∀ (q : ℕ), q.Prime → ¬ q ∣ M → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ M),
      act (T₀ q hq hqM) = @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp 2 u) :
    primeToLevelHeckeAlgebraInt M →+* R₀ :=
  let hle := primeToLevelHeckeAlgebraInt_le_range act T₀ D₀ hT hD
  let e : R₀ ≃+* act.range :=
    RingEquiv.ofBijective act.rangeRestrict
      ⟨fun _ _ h ↦ hact_inj (congrArg Subtype.val h), act.rangeRestrict_surjective⟩
  let inc : primeToLevelHeckeAlgebraInt M →+* act.range :=
    { toFun := fun x ↦ ⟨x.1, hle x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  e.symm.toRingHom.comp inc

@[simp]
theorem act_primeToLevelHeckeAlgebraIntLiftOfFaithful {M : ℕ} [NeZero M] {R₀ : Type*} [Ring R₀]
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ∀ (q : ℕ), q.Prime → ¬ q ∣ M → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ M),
      act (T₀ q hq hqM) = @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp 2 u)
    (x : primeToLevelHeckeAlgebraInt M) :
    act (primeToLevelHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT hD x) = x.1 := by
  let hle := primeToLevelHeckeAlgebraInt_le_range act T₀ D₀ hT hD
  let e : R₀ ≃+* act.range :=
    RingEquiv.ofBijective act.rangeRestrict
      ⟨fun _ _ h ↦ hact_inj (congrArg Subtype.val h), act.rangeRestrict_surjective⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x.1, hle x.2⟩)

/-- Prime-to-level Hecke reduction homomorphism `primeToLevelHeckeAlgebraInt M →+* R` from a
faithful characteristic-`0` lift. -/
def primeToLevelHeckeAlgebraIntHomOfFaithful {M : ℕ} [NeZero M] {R₀ R : Type*} [Ring R₀] [Ring R]
    (red : R₀ →+* R)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ∀ (q : ℕ), q.Prime → ¬ q ∣ M → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ M),
      act (T₀ q hq hqM) = @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp 2 u) :
    primeToLevelHeckeAlgebraInt M →+* R :=
  red.comp (primeToLevelHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT hD)

/-- Restriction of `primeToLevelHeckeAlgebraInt M →+* R` to `primeToLevelEllHeckeAlgebraInt M ℓ`. -/
def restrictPrimeToLevelHeckeHom {M ℓ : ℕ} [NeZero M] {R : Type*} [Ring R]
    (redM : primeToLevelHeckeAlgebraInt M →+* R) :
    primeToLevelEllHeckeAlgebraInt M ℓ →+* R :=
  redM.comp
    { toFun := fun x ↦ ⟨x.1, primeToLevelEllHeckeAlgebraInt_le_primeToLevel M ℓ x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

theorem primeToLevelHeckeAlgebraIntHomOfFaithful_hecke {M : ℕ} [NeZero M] {R₀ R : Type*}
    [Ring R₀] [Ring R] (red : R₀ →+* R)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ∀ (q : ℕ), q.Prime → ¬ q ∣ M → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ M),
      act (T₀ q hq hqM) = @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp 2 u)
    {q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) :
    primeToLevelHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT hD
        ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelHeckeAlgebraInt M hq hqM⟩ =
      red (T₀ q hq hqM) := by
  rw [primeToLevelHeckeAlgebraIntHomOfFaithful, RingHom.comp_apply]
  congr 1
  exact hact_inj ((act_primeToLevelHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT hD _).trans
    (hT q hq hqM).symm)

theorem primeToLevelHeckeAlgebraIntHomOfFaithful_diamond {M : ℕ} [NeZero M] {R₀ R : Type*}
    [Ring R₀] [Ring R] (red : R₀ →+* R)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ∀ (q : ℕ), q.Prime → ¬ q ∣ M → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ M),
      act (T₀ q hq hqM) = @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp 2 u) (u : (ZMod M)ˣ) :
    primeToLevelHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT hD
        ⟨diamondOpCusp 2 u, diamondOpCusp_mem_primeToLevelHeckeAlgebraInt M u⟩ =
      red (D₀ u) := by
  rw [primeToLevelHeckeAlgebraIntHomOfFaithful, RingHom.comp_apply]
  congr 1
  exact hact_inj ((act_primeToLevelHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT hD _).trans
    (hD u).symm)

private theorem castelnuovo_frobenius_scalarization_primeToLevel {N M ℓ : ℕ}
    [NeZero N] [NeZero M] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (f : Newform N 2) (hNM : N ∣ M)
    (e_f A_ℓ : primeToLevelEllHeckeAlgebraRat M ℓ)
    (he_idem : e_f * e_f = e_f)
    (he_fix : e_f.1 (oldspaceEigenform f hNM) = oldspaceEigenform f hNM)
    (hcut : e_f.1 * @heckeTCuspNat M _ 2 ℓ ⟨hℓ.ne_zero⟩ = e_f.1 * A_ℓ.1)
    (hdisc : e_f * (A_ℓ ^ 2 - 4 * diamondEllRat M ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM) *
      (ℓ : primeToLevelEllHeckeAlgebraRat M ℓ)) = 0)
    {R : Type*} [Ring R] [StarRing R] (d' : R →+ ℤ)
    (hd'_pos : ∀ ξ : R, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    (redM : primeToLevelHeckeAlgebraInt M →+* R)
    (Frob_ℓ : R)
    (hfrob_norm : star Frob_ℓ * Frob_ℓ = (ℓ : R) ∧ Frob_ℓ * star Frob_ℓ = (ℓ : R))
    (hstar_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ),
      star (restrictPrimeToLevelHeckeHom redM ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩) =
      restrictPrimeToLevelHeckeHom redM ⟨diamondOpCusp 2
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
          fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ _⟩ *
      restrictPrimeToLevelHeckeHom redM ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩)
    (hstar_diamond : ∀ u : (ZMod M)ˣ,
      star (restrictPrimeToLevelHeckeHom redM ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⟩) =
      restrictPrimeToLevelHeckeHom redM ⟨diamondOpCusp 2 u⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⁻¹⟩)
    (hcomm_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ),
      restrictPrimeToLevelHeckeHom redM ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩ * Frob_ℓ =
      Frob_ℓ * restrictPrimeToLevelHeckeHom redM ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩)
    (hcomm_diamond : ∀ u : (ZMod M)ˣ,
      restrictPrimeToLevelHeckeHom redM ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⟩ * Frob_ℓ =
      Frob_ℓ * restrictPrimeToLevelHeckeHom redM ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⟩)
    (hes : Frob_ℓ ^ 2 -
      redM ⟨@heckeTCuspNat M _ 2 ℓ ⟨hℓ.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelHeckeAlgebraInt M hℓ hℓM⟩ * Frob_ℓ +
      restrictPrimeToLevelHeckeHom redM
        (diamondEllInt M ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM)) * (ℓ : R) = 0) :
    let red := restrictPrimeToLevelHeckeHom (ℓ := ℓ) redM
    let s := totientExponent M
    ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ),
      0 < N₁ ∧
      E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM ∧
      red E₁ * Frob_ℓ ^ s = (ℓ ^ (s / 2) : ℕ) • red E₁ ∧
      red E₁ * Frob_ℓ = Frob_ℓ * red E₁ := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓM_cop : Nat.Coprime ℓ M := hℓ.coprime_iff_not_dvd.mpr hℓM
  let red := restrictPrimeToLevelHeckeHom (ℓ := ℓ) redM
  let e_tilde := liftHeckeRat red e_f
  let A_tilde := liftHeckeRat red A_ℓ
  let F_rat : R ⊗[ℤ] ℚ := Frob_ℓ ⊗ₜ[ℤ] 1
  let T_ell_R : R := redM ⟨heckeTCuspNat 2 ℓ,
    heckeTCuspNat_mem_primeToLevelHeckeAlgebraInt M hℓ hℓM⟩
  let T_ell_rat : R ⊗[ℤ] ℚ := T_ell_R ⊗ₜ[ℤ] 1
  let d_ell_R : R := red (diamondEllInt M ℓ hℓM_cop)
  let d_ell_rat : R ⊗[ℤ] ℚ := d_ell_R ⊗ₜ[ℤ] 1
  obtain ⟨_, _, hinj_R, _, _, hpos_rat⟩ := castelnuovo_positivity_int_and_rat d' hd'_pos
  have hred_comm_Frob : ∀ T : primeToLevelEllHeckeAlgebraInt M ℓ,
      red T * Frob_ℓ = Frob_ℓ * red T := fun ⟨T, hT⟩ ↦ by
    induction hT using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨⟨q, hq, hqMℓ⟩, rfl⟩ | ⟨u, rfl⟩
      · exact hcomm_hecke q hq hqMℓ
      · exact hcomm_diamond u
    | algebraMap z =>
      have hz : red ⟨algebraMap ℤ _ z, (primeToLevelEllHeckeAlgebraInt M ℓ).algebraMap_mem z⟩ =
          (z : R) := map_intCast red z
      rw [hz, (Int.cast_commute z Frob_ℓ).eq]
    | add x y hx hy ihx ihy =>
      change red (⟨x, hx⟩ + ⟨y, hy⟩) * Frob_ℓ = Frob_ℓ * red (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [red.map_add, add_mul, mul_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      change red (⟨x, hx⟩ * ⟨y, hy⟩) * Frob_ℓ = Frob_ℓ * red (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [red.map_mul, mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]
  have hstar_mem_range : ∀ T : primeToLevelEllHeckeAlgebraInt M ℓ,
      ∃ S : primeToLevelEllHeckeAlgebraInt M ℓ, star (red T) = red S := fun ⟨T, hT⟩ ↦ by
    induction hT using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨⟨q, hq, hqMℓ⟩, rfl⟩ | ⟨u, rfl⟩
      · refine ⟨⟨diamondOpCusp 2 (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
            fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))⁻¹,
            diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ _⟩ *
          ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
            heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩, ?_⟩
        rw [red.map_mul]; exact hstar_hecke q hq hqMℓ
      · exact ⟨⟨diamondOpCusp 2 u⁻¹, diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⁻¹⟩,
          hstar_diamond u⟩
    | algebraMap z =>
      refine ⟨⟨algebraMap ℤ _ z, (primeToLevelEllHeckeAlgebraInt M ℓ).algebraMap_mem z⟩, ?_⟩
      change star (red (z : primeToLevelEllHeckeAlgebraInt M ℓ)) =
        red (z : primeToLevelEllHeckeAlgebraInt M ℓ)
      rw [map_intCast, star_intCast]
    | add x y hx hy ihx ihy =>
      obtain ⟨Sx, hSx⟩ := ihx; obtain ⟨Sy, hSy⟩ := ihy
      refine ⟨Sx + Sy, ?_⟩
      change star (red (⟨x, hx⟩ + ⟨y, hy⟩)) = red (Sx + Sy)
      rw [red.map_add, red.map_add, star_add, hSx, hSy]
    | mul x y hx hy ihx ihy =>
      obtain ⟨Sx, hSx⟩ := ihx; obtain ⟨Sy, hSy⟩ := ihy
      refine ⟨Sy * Sx, ?_⟩
      change star (red (⟨x, hx⟩ * ⟨y, hy⟩)) = red (Sy * Sx)
      rw [red.map_mul, red.map_mul, star_mul, hSx, hSy]
  have hred_comm_starFrob : ∀ T : primeToLevelEllHeckeAlgebraInt M ℓ,
      red T * star Frob_ℓ = star Frob_ℓ * red T := fun T ↦ by
    obtain ⟨S, hS⟩ := hstar_mem_range T
    have h1 := congrArg star (hred_comm_Frob S)
    rw [star_mul, star_mul, ← hS, star_star] at h1
    exact h1.symm
  let genSet : Set (R ⊗[ℤ] ℚ) :=
    {x | ∃ T : primeToLevelEllHeckeAlgebraInt M ℓ, x = red T ⊗ₜ[ℤ] (1 : ℚ)} ∪
      {F_rat, star Frob_ℓ ⊗ₜ[ℤ] (1 : ℚ)}
  let 𝒜 : Subalgebra ℚ (R ⊗[ℤ] ℚ) := Algebra.adjoin ℚ genSet
  have htc (a b : R) (h : a * b = b * a) :
      (a ⊗ₜ[ℤ] (1 : ℚ)) * (b ⊗ₜ[ℤ] (1 : ℚ)) = (b ⊗ₜ[ℤ] (1 : ℚ)) * (a ⊗ₜ[ℤ] (1 : ℚ)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h]
  have h𝒜_comm : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a * b = b * a := by
    intro a ha b hb
    refine Algebra.adjoin_induction (fun g₁ hg₁ ↦ ?_)
      (fun q ↦ Algebra.commutes q b)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [add_mul, mul_add, ih₁, ih₂])
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]) ha
    refine Algebra.adjoin_induction (fun g₂ hg₂ ↦ ?_)
      (fun q ↦ (Algebra.commutes q g₁).symm)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_add, add_mul, ih₁, ih₂])
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]) hb
    rcases hg₁ with ⟨Ta, rfl⟩ | rfl | rfl <;> rcases hg₂ with ⟨Tb, rfl⟩ | rfl | rfl
    · exact htc _ _ (by rw [← red.map_mul, ← red.map_mul,
        mul_comm_primeToLevelEllHeckeAlgebraInt Ta Tb])
    · exact htc _ _ (hred_comm_Frob Ta)
    · exact htc _ _ (hred_comm_starFrob Ta)
    · exact (htc _ _ (hred_comm_Frob Tb)).symm
    · rfl
    · exact htc _ _ (hfrob_norm.2.trans hfrob_norm.1.symm)
    · exact (htc _ _ (hred_comm_starFrob Tb)).symm
    · exact htc _ _ (hfrob_norm.1.trans hfrob_norm.2.symm)
    · rfl
  have h𝒜_star : ∀ a ∈ 𝒜, star a ∈ 𝒜 := fun a ha ↦ by
    induction ha using Algebra.adjoin_induction with
    | mem s hs =>
      rcases hs with ⟨T, rfl⟩ | rfl | rfl
      · obtain ⟨S, hS⟩ := hstar_mem_range T
        rw [TensorProduct.star_tmul, star_trivial (1 : ℚ), hS]
        exact Algebra.subset_adjoin (Or.inl ⟨S, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
      · rw [TensorProduct.star_tmul, star_star, star_trivial (1 : ℚ)]
        exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
    | algebraMap q =>
      rw [Algebra.algebraMap_eq_smul_one, CastelnuovoCorrespondence.star_rat_smul, star_one]
      exact 𝒜.smul_mem 𝒜.one_mem q
    | add _ _ _ _ ihx ihy => rw [star_add]; exact 𝒜.add_mem ihx ihy
    | mul _ _ _ _ ihx ihy => rw [star_mul]; exact 𝒜.mul_mem ihy ihx
  have hlift_mem : ∀ X : primeToLevelEllHeckeAlgebraRat M ℓ, liftHeckeRat red X ∈ 𝒜 := fun X ↦ by
    obtain ⟨D, T, _, _, hX_eq⟩ := liftHeckeRat_eq_tmul red X
    rw [hX_eq, show red T ⊗ₜ[ℤ] (D : ℚ)⁻¹ = ((D : ℚ)⁻¹) • (red T ⊗ₜ[ℤ] (1 : ℚ)) by
      rw [rat_smul_tmul_int, mul_one]]
    exact 𝒜.smul_mem (Algebra.subset_adjoin (Or.inl ⟨T, rfl⟩)) _
  have hcut_rat : e_tilde * T_ell_rat = e_tilde * A_tilde := by
    obtain ⟨De, Te, hDe, he_eq, he_tilde_eq⟩ := liftHeckeRat_eq_tmul red e_f
    obtain ⟨DA, TA, hDA, hA_eq, hA_tilde_eq⟩ := liftHeckeRat_eq_tmul red A_ℓ
    have _ : (De : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDe.ne'
    have _ : (DA : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDA.ne'
    have hint_end : (DA : ℕ) • (Te.1 * heckeTCuspNat 2 ℓ) = Te.1 * TA.1 := by
      have hlhs : ((De : ℚ)⁻¹) • (Te.1 * heckeTCuspNat 2 ℓ) =
          ((De : ℚ)⁻¹ * (DA : ℚ)⁻¹) • (Te.1 * TA.1) := by
        have h := hcut
        rw [he_eq, hA_eq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
          mul_comm (DA : ℚ)⁻¹ (De : ℚ)⁻¹] at h
        exact h
      have hq := congrArg (fun z : Module.End ℂ _ ↦ ((De : ℚ) * (DA : ℚ)) • z) hlhs
      rw [smul_smul, smul_smul, show ((De : ℚ) * DA) * (De : ℚ)⁻¹ = DA by field_simp,
        show ((De : ℚ) * DA) * ((De : ℚ)⁻¹ * (DA : ℚ)⁻¹) = 1 by field_simp, one_smul] at hq
      rwa [Nat.cast_smul_eq_nsmul] at hq
    let TeM : primeToLevelHeckeAlgebraInt M :=
      ⟨Te.1, primeToLevelEllHeckeAlgebraInt_le_primeToLevel M ℓ Te.2⟩
    let TAM : primeToLevelHeckeAlgebraInt M :=
      ⟨TA.1, primeToLevelEllHeckeAlgebraInt_le_primeToLevel M ℓ TA.2⟩
    let TℓM : primeToLevelHeckeAlgebraInt M :=
      ⟨heckeTCuspNat 2 ℓ, heckeTCuspNat_mem_primeToLevelHeckeAlgebraInt M hℓ hℓM⟩
    have hR_eq : (DA : ℤ) • (red Te * T_ell_R) = red Te * red TA := by
      have hsub : (DA : primeToLevelHeckeAlgebraInt M) * (TeM * TℓM) = TeM * TAM := by
        apply Subtype.ext
        change (DA : Module.End ℂ _) * (Te.1 * heckeTCuspNat 2 ℓ) = Te.1 * TA.1
        rw [← nsmul_eq_mul]
        exact hint_end
      have h1 := congrArg redM hsub
      rw [redM.map_mul, redM.map_mul, redM.map_mul, map_natCast, ← nsmul_eq_mul,
        ← natCast_zsmul] at h1
      exact h1
    change e_tilde = _ at he_tilde_eq
    change A_tilde = _ at hA_tilde_eq
    rw [he_tilde_eq, hA_tilde_eq, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hDA_tmul : (red Te * T_ell_R) ⊗ₜ[ℤ] (De : ℚ)⁻¹ =
        ((DA : ℤ) • (red Te * T_ell_R)) ⊗ₜ[ℤ] ((De : ℚ)⁻¹ * (DA : ℚ)⁻¹) := by
      rw [TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast]; congr 1; field_simp
    rw [hDA_tmul, hR_eq]
  have hes_rat : F_rat ^ 2 - T_ell_rat * F_rat + (ℓ : ℚ) • d_ell_rat = 0 := by
    have h0 : (Frob_ℓ ^ 2 - T_ell_R * Frob_ℓ + d_ell_R * (ℓ : R)) ⊗ₜ[ℤ] (1 : ℚ) = 0 := by
      rw [hes, TensorProduct.zero_tmul]
    have hpow2 : F_rat ^ 2 = (Frob_ℓ ^ 2) ⊗ₜ[ℤ] (1 : ℚ) := by
      rw [sq, sq, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hmulT : T_ell_rat * F_rat = (T_ell_R * Frob_ℓ) ⊗ₜ[ℤ] (1 : ℚ) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hmuld : (ℓ : ℚ) • d_ell_rat = (d_ell_R * (ℓ : R)) ⊗ₜ[ℤ] (1 : ℚ) := by
      have hcomm_ℓ : d_ell_R * (ℓ : R) = (ℓ : ℤ) • d_ell_R := by
        rw [(Nat.cast_commute ℓ d_ell_R).eq.symm, zsmul_eq_mul, Int.cast_natCast]
      rw [hcomm_ℓ, TensorProduct.smul_tmul, rat_smul_tmul_int, zsmul_eq_mul, Int.cast_natCast]
    rwa [TensorProduct.add_tmul, TensorProduct.sub_tmul, ← hpow2, ← hmulT, ← hmuld] at h0
  have he_idem_rat : e_tilde * e_tilde = e_tilde := by
    change liftHeckeRat red e_f * liftHeckeRat red e_f = liftHeckeRat red e_f
    rw [← map_mul (liftHeckeRat red), he_idem]
  have hd_ell_lift : liftHeckeRat red (diamondEllRat M ℓ hℓM_cop) = d_ell_rat :=
    liftHeckeRat_int red (diamondEllInt M ℓ hℓM_cop)
  have hdisc_rat : e_tilde * (A_tilde ^ 2 - (4 * (ℓ : ℚ)) • d_ell_rat) = 0 := by
    have h0 := congrArg (liftHeckeRat red).toRingHom hdisc
    rw [map_zero, map_mul, map_sub, map_pow, map_mul, map_mul, map_natCast,
      show (liftHeckeRat red).toRingHom (4 : primeToLevelEllHeckeAlgebraRat M ℓ) = 4 from
        map_ofNat _ 4] at h0
    change e_tilde * (A_tilde ^ 2 - 4 * liftHeckeRat red (diamondEllRat M ℓ hℓM_cop) *
      (ℓ : R ⊗[ℤ] ℚ)) = 0 at h0
    rw [hd_ell_lift] at h0
    have h4ℓ : (4 : R ⊗[ℤ] ℚ) * d_ell_rat * (ℓ : R ⊗[ℤ] ℚ) = (4 * (ℓ : ℚ)) • d_ell_rat := by
      have h4 : (4 : R ⊗[ℤ] ℚ) = (4 : ℚ) • (1 : R ⊗[ℤ] ℚ) := by
        rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
      have hL : (ℓ : R ⊗[ℤ] ℚ) = (ℓ : ℚ) • (1 : R ⊗[ℤ] ℚ) := by
        rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
      rw [h4, hL, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, mul_comm (ℓ : ℚ) 4]
    rwa [h4ℓ] at h0
  obtain ⟨_, heven_s, _, hd_rat_pow⟩ := totientExponent_spec M ℓ hℓM_cop
  let s := totientExponent M
  have hd_tilde_pow : d_ell_rat ^ (s / 2) = 1 := by
    rw [← hd_ell_lift, ← map_pow (liftHeckeRat red), hd_rat_pow, map_one]
  obtain ⟨_, _, hs_pow⟩ := frobenius_scalarization_of_comm_starSubalgebra
    (extendTraceRat d') hpos_rat 𝒜 h𝒜_comm h𝒜_star ℓ s heven_s e_tilde A_tilde F_rat T_ell_rat
    d_ell_rat (hlift_mem e_f) (hlift_mem A_ℓ) (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
    (Algebra.subset_adjoin (Or.inl ⟨diamondEllInt M ℓ hℓM_cop, rfl⟩)) he_idem_rat hcut_rat hes_rat
    hdisc_rat hd_tilde_pow
  obtain ⟨N₁, E₁, hN₁_pos, he_val, he_tilde_E₁⟩ := liftHeckeRat_eq_tmul red e_f
  have hN₁0 : (N₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁_pos.ne'
  have hE₁_fM : E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM := by
    have hE₁_eq : E₁.1 = (N₁ : ℂ) • e_f.1 := by
      rw [show E₁.1 = (N₁ : ℚ) • e_f.1 by rw [he_val, smul_smul, mul_inv_cancel₀ hN₁0, one_smul],
        Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hE₁_eq, LinearMap.smul_apply, he_fix]
  have hF_rat_pow : ∀ m : ℕ, F_rat ^ m = (Frob_ℓ ^ m) ⊗ₜ[ℤ] (1 : ℚ) := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ m ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
  have hE₁_frob : red E₁ * Frob_ℓ ^ s = (ℓ ^ (s / 2) : ℕ) • red E₁ := by
    have hscale := congrArg (fun z : R ⊗[ℤ] ℚ ↦ (N₁ : ℚ) • z) hs_pow
    change e_tilde = _ at he_tilde_E₁
    rw [he_tilde_E₁, hF_rat_pow s, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      rat_smul_tmul_int, mul_inv_cancel₀ hN₁0, smul_smul, rat_smul_tmul_int,
      mul_right_comm (N₁ : ℚ) ((ℓ : ℚ) ^ (s / 2)) (N₁ : ℚ)⁻¹,
      mul_inv_cancel₀ hN₁0, one_mul, ← Nat.cast_pow] at hscale
    have hnsmul_tmul : ((ℓ ^ (s / 2) : ℕ) • red E₁) ⊗ₜ[ℤ] (1 : ℚ) =
        red E₁ ⊗ₜ[ℤ] ((ℓ ^ (s / 2) : ℕ) : ℚ) := by
      rw [← natCast_zsmul, TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, mul_one]
    exact hinj_R (hscale.trans hnsmul_tmul.symm)
  exact ⟨N₁, E₁, hN₁_pos, hE₁_fM, hE₁_frob, hred_comm_Frob E₁⟩

/-- Predicate stating that the `StarRing` involution on `CorrZero hF hex` reverses every geometric
span correspondence `mkSpanCorr hF hex hE ι₁ ι₂`. -/
@[expose] def RosatiSpanInvolution {k F : Type} [Field k] [PerfectField k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [StarRing (CorrZero hF hex)] :
    Prop :=
  ∀ {E : Type} [Field E] [Algebra (AlgebraicClosure k) E]
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (ι₁ ι₂ : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E],
    star (mkSpanCorr hF hex hE ι₁ ι₂) = mkSpanCorr hF hex hE ι₂ ι₁

private theorem star_frobCorr_eq_verschiebungCorr {M ℓ : ℕ} [NeZero M] [Fact ℓ.Prime]
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    [StarRing (CorrZero hF hex)] (hstar_span : RosatiSpanInvolution hF hex) :
    star (frobCorr hF hex) = verschiebungCorr hF hex := by
  let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
    (GeomFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ) hF hex)
  exact hstar_span (isFunctionField_geomFunctionField hF hex)
    (geomRelFrobeniusAlgHom hF hex) (AlgHom.id _ _)

private theorem star_modCurveDiamondCorr {M ℓ : ℕ} [NeZero M] [Fact ℓ.Prime] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    [StarRing (CorrZero hF hex)] (hstar_span : RosatiSpanInvolution hF hex)
    (u : (ZMod M)ˣ) :
    star (modCurveDiamondCorr M ℓ h4 hF hex u) = modCurveDiamondCorr M ℓ h4 hF hex u⁻¹ := by
  let _ := finiteDimensional_algEquiv_fieldRange
    (geomBaseChangeAut hF hex (modCurveDiamondAut M ℓ h4 u))
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
    (GeomFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ) hF hex)
  exact (hstar_span (isFunctionField_geomFunctionField hF hex)
    (geomBaseChangeAut hF hex (modCurveDiamondAut M ℓ h4 u)).toAlgHom (AlgHom.id _ _)).trans
    (modCurveDiamondCorr_transpose_eq_inv M ℓ h4 hF hex u)

/-- Predicate stating that there exists a modulo-`ℓ` correspondence span `(E, ι₁, ι₂)` with a
dual-isogeny involution `w : E ≃ₐ[ZMod ℓ] E` intertwining `ι₁`, `ι₂`, and `modCurveDiamondAut u`
whose correspondence `baseChangeSpanCorr hF hex hE hexE ι₂ ι₁` satisfies `P`. -/
@[expose] def HasDualIsogenySpan {M ℓ : ℕ} [NeZero M] [Fact ℓ.Prime] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (u : (ZMod M)ˣ) (P : CorrZero hF hex → Prop) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod ℓ) E)
    (hE : IsFunctionField (ZMod ℓ) E) (hexE : IsIntegrallyClosedIn (ZMod ℓ) E)
    (ι₁ ι₂ : ModCurveFunctionField M ℓ →ₐ[ZMod ℓ] E)
    (_ : FiniteDimensional ι₁.fieldRange E) (_ : FiniteDimensional ι₂.fieldRange E)
    (w : E ≃ₐ[ZMod ℓ] E),
    w.toAlgHom.comp ι₁ = ι₂ ∧
    w.toAlgHom.comp ι₂ = ι₁.comp (modCurveDiamondAut M ℓ h4 u).toAlgHom ∧
    P (baseChangeSpanCorr hF hex hE hexE ι₂ ι₁)

/-- **Prime-to-Level Degenerate Frobenius Power Identity**: variant of
`CastelnuovoHeckeCutout.modCurve_degenerate_frobenius_power_of_hecke_spans_unconditional`
requiring characteristic-`0` Hecke generators `T₀ q` ONLY for primes `q ∤ auxLevel N ℓ` (avoiding
bad-prime `U_q` operators). -/
theorem modCurve_degenerate_frobenius_power_of_primeToLevel_spans {N ℓ : ℕ} [NeZero N]
    [hℓ : Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2).coprime_dvd_right
          (auxLevel_spec N ℓ hℓ.out hℓN).2.1)) : ℂ) * (ℓ : ℂ))
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)] (hstar_span : RosatiSpanInvolution hF hex)
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    {R₀ : Type*} [Ring R₀]
    (red : R₀ →+* CorrZero hF hex)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 (auxLevel N ℓ)).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ∀ (q : ℕ), q.Prime → ¬ q ∣ auxLevel N ℓ → R₀) (D₀ : (ZMod (auxLevel N ℓ))ˣ → R₀)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ auxLevel N ℓ),
      act (T₀ q hq hqM) = @heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod (auxLevel N ℓ))ˣ, act (D₀ u) = diamondOpCusp 2 u)
    (hD_red : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      red (D₀ u) = modCurveDiamondCorr (auxLevel N ℓ) ℓ
        (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega) hF hex u)
    (hT_spans : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      HasDualIsogenySpan (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega) hF hex
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
          fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))
        (fun ζ ↦ red (T₀ q hq (fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ))) = ζ))
    (hes : frobCorr hF hex ^ 2 -
      red (T₀ ℓ hℓ.out (auxLevel_spec N ℓ hℓ.out hℓN).2.2) * frobCorr hF hex +
      modCurveDiamondCorr (auxLevel N ℓ) ℓ
        (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega) hF hex
        (ZMod.unitOfCoprime ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) *
        (ℓ : CorrZero hF hex) = 0) :
    let M := auxLevel N ℓ
    let hNM := (auxLevel_spec N ℓ hℓ.out hℓN).2.1
    let s := totientExponent M
    let redM := primeToLevelHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act
    5 ≤ M ∧ 4 ≤ s ∧ Even s ∧ IsAffine (ModCurveBase M ℓ) ∧
      ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ),
        0 < N₁ ∧
        E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM ∧
        restrictPrimeToLevelHeckeHom redM E₁ * frobCorr hF hex ^ s =
          (ℓ ^ (s / 2) : ℕ) • restrictPrimeToLevelHeckeHom redM E₁ ∧
        restrictPrimeToLevelHeckeHom redM E₁ * frobCorr hF hex =
          frobCorr hF hex * restrictPrimeToLevelHeckeHom redM E₁ := by
  obtain ⟨h5, hNM, hℓM⟩ := auxLevel_spec N ℓ hℓ.out hℓN
  have h4 : 4 ≤ auxLevel N ℓ := by omega
  obtain ⟨haff, _⟩ := isAffine_and_smooth_modCurveBase (auxLevel N ℓ) ℓ h4 hℓM
  obtain ⟨h4s, hevens, _, _⟩ :=
    totientExponent_spec (auxLevel N ℓ) ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)
  obtain ⟨e_f, A_ℓ, he_idem, he_fix, _, hcut, hdisc_imp⟩ :=
    exists_idempotent_and_heckeEll_cutout_unconditional hℓ.out hℓM f hNM
  have hdisc := hdisc_imp hdeg
  let redM := primeToLevelHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act
  have hredT (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ) :
      restrictPrimeToLevelHeckeHom (ℓ := ℓ) redM
        ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ =
        red (T₀ q hq (fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ))) :=
    primeToLevelHeckeAlgebraIntHomOfFaithful_hecke red act hact_inj T₀ D₀ hT_act hD_act hq _
  have hredD (u : (ZMod (auxLevel N ℓ))ˣ) :
      restrictPrimeToLevelHeckeHom (ℓ := ℓ) redM
        ⟨diamondOpCusp 2 u,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ =
        modCurveDiamondCorr (auxLevel N ℓ) ℓ h4 hF hex u :=
    (primeToLevelHeckeAlgebraIntHomOfFaithful_diamond red act hact_inj T₀ D₀ hT_act hD_act u).trans
      (hD_red u)
  obtain ⟨N₁, E₁, hN₁, hE₁_f, hE₁_frob, hE₁_comm⟩ :=
    castelnuovo_frobenius_scalarization_primeToLevel hℓ.out hℓM f hNM e_f A_ℓ he_idem he_fix
      hcut hdisc d' hd'_pos redM (frobCorr hF hex)
      (by
        rw [star_frobCorr_eq_verschiebungCorr hF hex hstar_span]
        exact verschiebungCorr_mul_frobCorr hF hex)
      (fun q hq hqMℓ ↦ by
        obtain ⟨E, _, _, hE, hexE, ι₁, ι₂, _, _, w, hw₁, hw₂, hTq⟩ := hT_spans q hq hqMℓ
        rw [hredT q hq hqMℓ, hredD _, hTq]
        let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hE hexE ι₁
        let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hE hexE ι₂
        have hstar_q : star (baseChangeSpanCorr hF hex hE hexE ι₂ ι₁) =
            baseChangeSpanCorr hF hex hE hexE ι₁ ι₂ :=
          hstar_span (isFunctionField_geomFunctionField hE hexE)
            (geomBaseChangeAlgHom hF hex hE hexE ι₂) (geomBaseChangeAlgHom hF hex hE hexE ι₁)
        rw [hstar_q,
          (baseChangeSpanCorr_transpose_of_dual_involution hF hex hE hexE ι₁ ι₂ w _ hw₁ hw₂).2]
        change autCorr hF hex _ * _ = autCorr hF hex _ * _
        rw [modCurveDiamondAut_inv])
      (fun u ↦ by rw [hredD u, hredD u⁻¹]; exact star_modCurveDiamondCorr h4 hF hex hstar_span u)
      (fun q hq hqMℓ ↦ by
        obtain ⟨E, _, _, hE, hexE, ι₁, ι₂, _, _, _, _, _, hTq⟩ := hT_spans q hq hqMℓ
        rw [hredT q hq hqMℓ, hTq]
        exact baseChangeSpanCorr_comm_frobCorr hF hex hE hexE ι₂ ι₁)
      (fun u ↦ by
        rw [hredD u]
        exact modCurveDiamondCorr_comm_frobCorr (auxLevel N ℓ) ℓ h4 hF hex u)
      (by
        rw [primeToLevelHeckeAlgebraIntHomOfFaithful_hecke red act hact_inj T₀ D₀ hT_act hD_act
            hℓ.out hℓM,
          show restrictPrimeToLevelHeckeHom redM
              (diamondEllInt (auxLevel N ℓ) ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) =
            modCurveDiamondCorr (auxLevel N ℓ) ℓ h4 hF hex
              (ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) from hredD _]
        exact hes)
  exact ⟨h5, h4s, hevens, haff, N₁, E₁, hN₁, hE₁_f, hE₁_frob, hE₁_comm⟩

end PrimeToLevelHecke

/-! ### 2. Good-Reduction Bridge to `GaussDivisorReduction` and `DualIsogenySpan` -/

section GoodReductionBridge

private theorem eichler_shimura_eq_frob_add_diamond_verschiebung {M ℓ : ℕ} [NeZero M]
    [hℓ : Fact ℓ.Prime] (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    [StarRing (CorrZero hF hex)]
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    (T_ℓ_red : CorrZero hF hex)
    (hes : frobCorr hF hex ^ 2 - T_ℓ_red * frobCorr hF hex +
      modCurveDiamondCorr M ℓ h4 hF hex
        (ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) *
        (ℓ : CorrZero hF hex) = 0) :
    T_ℓ_red = frobCorr hF hex +
      modCurveDiamondCorr M ℓ h4 hF hex
        (ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) *
        verschiebungCorr hF hex := by
  let F_op := frobCorr hF hex
  let V_op := verschiebungCorr hF hex
  let d_ℓ := modCurveDiamondCorr M ℓ h4 hF hex
    (ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM))
  obtain ⟨_, hFV⟩ := verschiebungCorr_mul_frobCorr hF hex
  obtain ⟨_, _, hinj_R, _, _, _⟩ := castelnuovo_positivity_int_and_rat d' hd'_pos
  have hmul := congrArg (· * V_op) hes
  rw [zero_mul, add_mul, sub_mul, sq, mul_assoc F_op F_op V_op, mul_assoc T_ℓ_red F_op V_op,
    hFV, mul_assoc d_ℓ (ℓ : CorrZero hF hex) V_op, (Nat.cast_commute ℓ V_op).eq,
    ← mul_assoc d_ℓ V_op (ℓ : CorrZero hF hex), ← sub_mul, ← add_mul] at hmul
  have htmul0 : ((F_op - T_ℓ_red + d_ℓ * V_op) ⊗ₜ[ℤ] (1 : ℚ) : CorrZero hF hex ⊗[ℤ] ℚ) = 0 := by
    have h1 : (((ℓ : ℤ) • (F_op - T_ℓ_red + d_ℓ * V_op)) ⊗ₜ[ℤ] (1 : ℚ) :
        CorrZero hF hex ⊗[ℤ] ℚ) = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, (Nat.cast_commute ℓ _).eq, hmul,
        TensorProduct.zero_tmul]
    rw [TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, mul_one] at h1
    have hℓq : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
    have hcancel := congrArg (fun z : CorrZero hF hex ⊗[ℤ] ℚ ↦ (ℓ : ℚ)⁻¹ • z) h1
    have h0q : (ℓ : ℚ)⁻¹ • (0 : CorrZero hF hex ⊗[ℤ] ℚ) = 0 := by
      rw [Algebra.smul_def, mul_zero]
    rw [rat_smul_tmul_int, inv_mul_cancel₀ hℓq, h0q] at hcancel
    exact hcancel
  have h0 : F_op - T_ℓ_red + d_ℓ * V_op = 0 :=
    hinj_R (htmul0.trans (TensorProduct.zero_tmul _ _).symm)
  have hsub : T_ℓ_red - (F_op + d_ℓ * V_op) = -(F_op - T_ℓ_red + d_ℓ * V_op) := by abel
  rw [h0, neg_zero] at hsub
  exact sub_eq_zero.mp hsub

private theorem compat_mul {k₀ F₀ k F : Type} [Field k₀] [PerfectField k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [PerfectField k] [Field F] [Algebra k F]
    {hF₀ : IsFunctionField k₀ F₀} {hex₀ : IsIntegrallyClosedIn k₀ F₀}
    {hF : IsFunctionField k F} {hex : IsIntegrallyClosedIn k F}
    (redPic : GeomPicZero hF₀ hex₀ →+ GeomPicZero hF hex)
    {ξ₁ ξ₂ : CorrZero hF₀ hex₀} {ζ₁ ζ₂ : CorrZero hF hex}
    (h₁ : ∀ x, redPic (corrZeroToEnd hF₀ hex₀ ξ₁ x) = corrZeroToEnd hF hex ζ₁ (redPic x))
    (h₂ : ∀ x, redPic (corrZeroToEnd hF₀ hex₀ ξ₂ x) = corrZeroToEnd hF hex ζ₂ (redPic x)) :
    ∀ x, redPic (corrZeroToEnd hF₀ hex₀ (ξ₁ * ξ₂) x) =
      corrZeroToEnd hF hex (ζ₁ * ζ₂) (redPic x) := fun x ↦ by
  rw [(corrZeroToEnd hF₀ hex₀).map_mul, (corrZeroToEnd hF hex).map_mul]
  exact (h₁ (corrZeroToEnd hF₀ hex₀ ξ₂ x)).trans (congrArg (corrZeroToEnd hF hex ζ₁) (h₂ x))

private def compatibleLeftSubring {k₀ F₀ k F : Type} [Field k₀] [PerfectField k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [PerfectField k] [Field F] [Algebra k F]
    {hF₀ : IsFunctionField k₀ F₀} {hex₀ : IsIntegrallyClosedIn k₀ F₀}
    {hF : IsFunctionField k F} {hex : IsIntegrallyClosedIn k F}
    (redPic : GeomPicZero hF₀ hex₀ →+ GeomPicZero hF hex) : Subring (CorrZero hF₀ hex₀) where
  carrier := { ξ | ∃ ζ : CorrZero hF hex,
    ∀ x, redPic (corrZeroToEnd hF₀ hex₀ ξ x) = corrZeroToEnd hF hex ζ (redPic x) }
  mul_mem' {a b} := fun ⟨ζa, hζa⟩ ⟨ζb, hζb⟩ ↦ ⟨ζa * ζb, compat_mul redPic hζa hζb⟩
  one_mem' := ⟨1, fun x ↦ by
    rw [(corrZeroToEnd hF₀ hex₀).map_one, (corrZeroToEnd hF hex).map_one]; rfl⟩
  add_mem' {a b} := fun ⟨ζa, hζa⟩ ⟨ζb, hζb⟩ ↦ ⟨ζa + ζb, fun x ↦ by
    rw [(corrZeroToEnd hF₀ hex₀).map_add, (corrZeroToEnd hF hex).map_add]
    exact (redPic.map_add _ _).trans (congrArg₂ (· + ·) (hζa x) (hζb x))⟩
  zero_mem' := ⟨0, fun x ↦ by
    rw [(corrZeroToEnd hF₀ hex₀).map_zero, (corrZeroToEnd hF hex).map_zero]
    exact redPic.map_zero⟩
  neg_mem' {a} := fun ⟨ζa, hζa⟩ ↦ ⟨-ζa, fun x ↦ by
    have h1 : (corrZeroToEnd hF₀ hex₀ (-a)) x = -((corrZeroToEnd hF₀ hex₀ a) x) :=
      eq_neg_of_add_eq_zero_left (by
        change (corrZeroToEnd hF₀ hex₀ (-a) + corrZeroToEnd hF₀ hex₀ a) x = 0
        rw [← map_add, neg_add_cancel, map_zero]; rfl)
    have h2 : (corrZeroToEnd hF hex (-ζa)) (redPic x) = -((corrZeroToEnd hF hex ζa) (redPic x)) :=
      eq_neg_of_add_eq_zero_left (by
        change (corrZeroToEnd hF hex (-ζa) + corrZeroToEnd hF hex ζa) (redPic x) = 0
        rw [← map_add, neg_add_cancel, map_zero]; rfl)
    rw [h1, h2, redPic.map_neg, hζa x]⟩

private theorem mem_compatibleLeftSubring_iff {k₀ F₀ k F : Type} [Field k₀] [PerfectField k₀]
    [Field F₀] [Algebra k₀ F₀] [Field k] [PerfectField k] [Field F] [Algebra k F]
    {hF₀ : IsFunctionField k₀ F₀} {hex₀ : IsIntegrallyClosedIn k₀ F₀}
    {hF : IsFunctionField k F} {hex : IsIntegrallyClosedIn k F}
    (redPic : GeomPicZero hF₀ hex₀ →+ GeomPicZero hF hex) (ξ : CorrZero hF₀ hex₀) :
    ξ ∈ compatibleLeftSubring redPic ↔
      ∃ ζ : CorrZero hF hex,
        ∀ x, redPic (corrZeroToEnd hF₀ hex₀ ξ x) = corrZeroToEnd hF hex ζ (redPic x) :=
  Iff.rfl

private theorem compat_ratHeckeCorrSubring {M : ℕ} (h5 : 5 ≤ M) [NeZero M]
    {k F : Type} [Field k] [PerfectField k] [Field F] [Algebra k F]
    {hF : IsFunctionField k F} {hex : IsIntegrallyClosedIn k F} :
    let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
    ∀ (redPic : GeomPicZero (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5) →+ GeomPicZero hF hex),
      (∀ (q : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ M), ∃ ζ : CorrZero hF hex,
        ∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
            (isIntegrallyClosedIn_y1RatFunctionField h5)
            (ratHeckeCorr M h5 q hq (hq.coprime_iff_not_dvd.mpr hqM)) x) =
          corrZeroToEnd hF hex ζ (redPic x)) →
      (∀ u : (ZMod M)ˣ, ∃ ζ : CorrZero hF hex,
        ∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
            (isIntegrallyClosedIn_y1RatFunctionField h5) (ratDiamondCorr M h5 u) x) =
          corrZeroToEnd hF hex ζ (redPic x)) →
      ∀ ξ ∈ ratHeckeCorrSubring M h5, ∃ ζ : CorrZero hF hex,
        ∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
            (isIntegrallyClosedIn_y1RatFunctionField h5) ξ x) =
          corrZeroToEnd hF hex ζ (redPic x) := by
  intro _ redPic hgenT hgenD ξ hξ
  have hle : ratHeckeCorrSubring M h5 ≤ compatibleLeftSubring redPic :=
    ratHeckeCorrSubring_le M h5
      (fun q hq hqM ↦ (mem_compatibleLeftSubring_iff redPic _).mpr (hgenT q hq hqM))
      (fun u ↦ (mem_compatibleLeftSubring_iff redPic _).mpr (hgenD u))
  exact (mem_compatibleLeftSubring_iff redPic ξ).mp (hle hξ)

private theorem verschiebung_pow_of_star_frob_pow {M ℓ : ℕ} [NeZero M] [Fact ℓ.Prime]
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    [StarRing (CorrZero hF hex)] (hstar_span : RosatiSpanInvolution hF hex)
    (ξ : CorrZero hF hex) (s : ℕ)
    (hstar_frob : star ξ * frobCorr hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • star ξ)
    (hstar_comm : star ξ * frobCorr hF hex = frobCorr hF hex * star ξ) :
    ξ * verschiebungCorr hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • ξ := by
  have h1 := congrArg star ((Commute.pow_right hstar_comm s).symm.trans hstar_frob)
  rw [star_mul, star_star, star_pow, star_frobCorr_eq_verschiebungCorr hF hex hstar_span,
    star_nsmul, star_star] at h1
  exact h1

private theorem corrZeroToEnd_relVerschiebungEnd_pow {ℓ : ℕ} [Fact ℓ.Prime] {F : Type}
    [Field F] [Algebra (ZMod ℓ) F] (hF : IsFunctionField (ZMod ℓ) F)
    (hex : IsIntegrallyClosedIn (ZMod ℓ) F) (ξ : CorrZero hF hex) (s : ℕ)
    (hV : ξ * verschiebungCorr hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • ξ) :
    corrZeroToEnd hF hex ξ * relVerschiebungEnd hF hex ^ s =
      (ℓ ^ (s / 2) : ℕ) • corrZeroToEnd hF hex ξ := by
  have h := congrArg (corrZeroToEnd hF hex) hV
  rw [map_mul, map_pow, corrZeroToEnd_verschiebungCorr_eq_relVerschiebungEnd hF hex,
    map_nsmul] at h
  exact h

private theorem star_diamond_inv_mul_T_ell_eq {M ℓ : ℕ} [NeZero M] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    [StarRing (CorrZero hF hex)] (hstar_span : RosatiSpanInvolution hF hex)
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    (T_ℓ_red : CorrZero hF hex)
    (hes : frobCorr hF hex ^ 2 - T_ℓ_red * frobCorr hF hex +
      modCurveDiamondCorr M ℓ h4 hF hex
        (ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) *
        (ℓ : CorrZero hF hex) = 0) :
    let u_ℓ := ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)
    star (modCurveDiamondCorr M ℓ h4 hF hex u_ℓ⁻¹ * T_ℓ_red) = T_ℓ_red := by
  intro u_ℓ
  have hstar_F := star_frobCorr_eq_verschiebungCorr hF hex hstar_span
  have hstar_V : star (verschiebungCorr hF hex) = frobCorr hF hex := by rw [← hstar_F, star_star]
  have hTℓ_eq_FV := eichler_shimura_eq_frob_add_diamond_verschiebung h4 hℓM hF hex d' hd'_pos
    T_ℓ_red hes
  have hd_comm_V : modCurveDiamondCorr M ℓ h4 hF hex u_ℓ * verschiebungCorr hF hex =
      verschiebungCorr hF hex * modCurveDiamondCorr M ℓ h4 hF hex u_ℓ := by
    have h1 := congrArg star (modCurveDiamondCorr_comm_frobCorr M ℓ h4 hF hex u_ℓ⁻¹)
    rw [star_mul, star_mul, hstar_F, star_modCurveDiamondCorr h4 hF hex hstar_span, inv_inv] at h1
    exact h1.symm
  rw [hTℓ_eq_FV, mul_add, ← mul_assoc, ← modCurveDiamondCorr_mul, inv_mul_cancel,
    modCurveDiamondCorr_one, one_mul, star_add, star_mul, hstar_F, hstar_V,
    star_modCurveDiamondCorr h4 hF hex hstar_span, inv_inv, ← hd_comm_V, add_comm]

/-- Compatibility predicate for the Eichler–Shimura congruence of a characteristic-`0` Hecke
correspondence `T_ℓ₀` reducing to some `T_ℓ_red : CorrZero hF hex` satisfying
`F^2 - T_ℓ_red * F + ⟨ℓ⟩ * ℓ = 0`. -/
@[expose] def EichlerShimuraReduction {M ℓ : ℕ} [NeZero M] [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ M)
    (hℓM : ¬ ℓ ∣ M) [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (redPic :
      let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
      GeomPicZero (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5) →+ GeomPicZero hF hex)
    (T_ℓ₀ :
      let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
      CorrZero (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5)) : Prop :=
  let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
  ∃ T_ℓ_red : CorrZero hF hex,
    (∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5) T_ℓ₀ x) =
      corrZeroToEnd hF hex T_ℓ_red (redPic x)) ∧
    frobCorr hF hex ^ 2 - T_ℓ_red * frobCorr hF hex +
      modCurveDiamondCorr M ℓ (by omega) hF hex
        (ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) *
        (ℓ : CorrZero hF hex) = 0

private theorem isUnit_mod_of_not_dvd {M ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M) :
    IsUnit (M : ZMod ℓ) :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ hℓM ((ZMod.natCast_eq_zero_iff M ℓ).mp h0)

private theorem isUnit_prime_mod_of_not_dvd_mul {M ℓ q : ℕ} [hℓ : Fact ℓ.Prime] (hq : q.Prime)
    (hqMℓ : ¬ q ∣ M * ℓ) : IsUnit (q : ZMod ℓ) :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hℓq : ℓ ∣ q := (ZMod.natCast_eq_zero_iff q ℓ).mp h0
    have heq : ℓ = q := (hq.eq_one_or_self_of_dvd ℓ hℓq).resolve_left hℓ.out.ne_one
    exact hqMℓ (heq ▸ dvd_mul_left ℓ M)

/-- Simultaneous-level fiber integrality predicate modulo `ℓ` for all primes `q ∤ M * ℓ`:
`yOneSimCoordRing (ZMod ℓ) M q` is an integral domain with exact constant field `ZMod ℓ` in its
fraction field. -/
@[expose] def SimCurveFiberData (M ℓ : ℕ) [NeZero M] : Prop :=
  ∀ (q : ℕ) (hq : q.Prime), ¬ q ∣ M * ℓ →
    let _ : NeZero q := ⟨hq.ne_zero⟩
    ∃ _ : IsDomain (yOneSimCoordRing (ZMod ℓ) M q),
      IsIntegrallyClosedIn (ZMod ℓ) (yOneSimFuncField (ZMod ℓ) M q)

/-- Compatibility predicate stating that `redPic` intertwines a family of characteristic-`0` Hecke
correspondences `T₀ q` (`q ∤ M * ℓ`) with the modulo-`ℓ` `DualIsogenySpan` correspondences
`baseChangeSpanCorr hF hex ... (heckeSecondMap ...) (heckeFirstMap ...)`. -/
@[expose] def DualIsogenySpanCompat {M ℓ : ℕ} [NeZero M] [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ M)
    (hℓM : ¬ ℓ ∣ M) [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hsim : SimCurveFiberData M ℓ)
    (redPic :
      let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
      GeomPicZero (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5) →+ GeomPicZero hF hex)
    (T₀ :
      let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
      ∀ (q : ℕ), q.Prime → Nat.Coprime q M →
        CorrZero (isFunctionField_y1RatFunctionField h5)
          (isIntegrallyClosedIn_y1RatFunctionField h5)) : Prop :=
  let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
  ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ),
    let _ : NeZero q := ⟨hq.ne_zero⟩
    let _ : IsDomain (yOneSimCoordRing (ZMod ℓ) M q) := (hsim q hq hqMℓ).choose
    let hqM : ¬ q ∣ M := fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)
    let hMℓ : IsUnit (M : ZMod ℓ) :=
      isUnit_iff_ne_zero.mpr fun h0 ↦ hℓM ((ZMod.natCast_eq_zero_iff M ℓ).mp h0)
    let hqℓ : IsUnit (q : ZMod ℓ) := isUnit_iff_ne_zero.mpr fun h0 ↦
      hqMℓ (((hq.eq_one_or_self_of_dvd ℓ ((ZMod.natCast_eq_zero_iff q ℓ).mp h0)).resolve_left
        hℓ.out.ne_one) ▸ dvd_mul_left ℓ M)
    let _ := finiteDimensional_heckeFirstMap (ZMod ℓ) M q (by omega) hMℓ hqℓ
    let _ := finiteDimensional_heckeSecondMap (ZMod ℓ) M q (by omega) hq hqM hMℓ hqℓ hF
    ∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5)
        (T₀ q hq (hq.coprime_iff_not_dvd.mpr hqM)) x) =
      corrZeroToEnd hF hex
        (baseChangeSpanCorr hF hex
          (isFunctionField_yOneHeckeField (ZMod ℓ) M q (by omega) hMℓ hqℓ hF)
          (isIntegrallyClosedIn_yOneHeckeField (ZMod ℓ) M q (by omega) hqℓ
            (hsim q hq hqMℓ).choose_spec)
          (heckeSecondMap (ZMod ℓ) M q (by omega) hq hqM hMℓ hqℓ hF)
          (heckeFirstMap (ZMod ℓ) M q (by omega) hMℓ hqℓ))
        (redPic x)

/-- Output package of the good-reduction degenerate Frobenius power bridge: an integral
prime-to-`Mℓ` Hecke operator `E₁` lifted to `ξ₀ ∈ ratHeckeCorrSubring M h5` and reduced to
`E₁_mod : CorrZero hF hex` satisfying both the Frobenius and relative Verschiebung power
identities at `s = totientExponent M`. -/
@[expose] def DegenerateHeckeCutout {N M ℓ : ℕ} [NeZero N] [NeZero M] [Fact ℓ.Prime]
    (h5 : 5 ≤ M) (f : Newform N 2) (hNM : N ∣ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (redPic :
      let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
      GeomPicZero (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5) →+ GeomPicZero hF hex) : Prop :=
  let s := totientExponent M
  let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
  5 ≤ M ∧ 4 ≤ s ∧ Even s ∧ IsAffine (ModCurveBase M ℓ) ∧
    ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ)
      (ξ₀ : ratHeckeCorrSubring M h5) (E₁_mod : CorrZero hF hex),
      0 < N₁ ∧
      E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM ∧
      ratCorrToCuspFormEnd M h5 ξ₀ = E₁.1 ∧
      (∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
          (isIntegrallyClosedIn_y1RatFunctionField h5) ξ₀.1 x) =
        corrZeroToEnd hF hex E₁_mod (redPic x)) ∧
      E₁_mod * frobCorr hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • E₁_mod ∧
      corrZeroToEnd hF hex E₁_mod * relVerschiebungEnd hF hex ^ s =
        (ℓ ^ (s / 2) : ℕ) • corrZeroToEnd hF hex E₁_mod

private theorem exists_of_hasDualIsogenySpan {M ℓ : ℕ} [NeZero M] [Fact ℓ.Prime] {h4 : 4 ≤ M}
    [IsDomain (ModCurveCoordRing M ℓ)]
    {hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ)}
    {hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ)}
    {u : (ZMod M)ˣ} {P : CorrZero hF hex → Prop} (h : HasDualIsogenySpan h4 hF hex u P) :
    ∃ ζ : CorrZero hF hex, P ζ := by
  obtain ⟨_, _, _, hE, hexE, ι₁, ι₂, _, _, _, _, _, hP⟩ := h
  exact ⟨baseChangeSpanCorr hF hex hE hexE ι₂ ι₁, hP⟩

private theorem span_reduction_lift {M ℓ : ℕ} [NeZero M] [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ M)
    (hℓM : ¬ ℓ ∣ M) [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ)) :
    let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
    ∀ (redPic : GeomPicZero (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5) →+ GeomPicZero hF hex),
      (∀ (u : (ZMod M)ˣ) (x),
        redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
            (isIntegrallyClosedIn_y1RatFunctionField h5) (ratDiamondCorrPic M h5 u) x) =
          corrZeroToEnd hF hex (modCurveDiamondCorr M ℓ (by omega) hF hex u) (redPic x)) →
      (∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ),
        HasDualIsogenySpan (by omega) hF hex
          (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
            fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))
          (fun ζ ↦ ∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
              (isIntegrallyClosedIn_y1RatFunctionField h5)
              (ratHeckeCorrPic M h5 q hq (hq.coprime_iff_not_dvd.mpr
                fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ))) x) =
            corrZeroToEnd hF hex ζ (redPic x))) →
      EichlerShimuraReduction h5 hℓM hF hex redPic
        (ratHeckeCorrPic M h5 ℓ hℓ.out (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) →
      ∀ ξ ∈ ratHeckeCorrSubring M h5, ∃ ζ : CorrZero hF hex,
        ∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
            (isIntegrallyClosedIn_y1RatFunctionField h5) ξ x) =
          corrZeroToEnd hF hex ζ (redPic x) := by
  intro _ redPic hD_compat hT_compat hTℓ_compat
  have h4 : 4 ≤ M := by omega
  let hF₀ := isFunctionField_y1RatFunctionField h5
  let hex₀ := isIntegrallyClosedIn_y1RatFunctionField h5
  obtain ⟨T_ℓ_red, hTℓ_red_compat, _⟩ := hTℓ_compat
  have hD_direct (u : (ZMod M)ˣ) :
      ∀ x, redPic (corrZeroToEnd hF₀ hex₀ (ratDiamondCorr M h5 u) x) =
        corrZeroToEnd hF hex (modCurveDiamondCorr M ℓ h4 hF hex u⁻¹) (redPic x) := fun x ↦
    (congrArg (fun ξ ↦ redPic (corrZeroToEnd hF₀ hex₀ ξ x))
      (ratDiamondCorr_eq_pic_inv M h5 u)).trans (hD_compat u⁻¹ x)
  refine compat_ratHeckeCorrSubring h5 redPic (fun q hq hqM ↦ ?_)
    (fun u ↦ ⟨modCurveDiamondCorr M ℓ h4 hF hex u⁻¹, hD_direct u⟩)
  have hcop : Nat.Coprime q M := hq.coprime_iff_not_dvd.mpr hqM
  have hmul_eq := ratHeckeCorr_eq_diamond_mul_ratHeckeCorrPic M h5 q hq hcop
  by_cases hqℓ : q = ℓ
  · rcases hqℓ with rfl
    refine ⟨modCurveDiamondCorr M q h4 hF hex (ZMod.unitOfCoprime q hcop)⁻¹ * T_ℓ_red, fun x ↦
      (congrArg (fun ξ ↦ redPic (corrZeroToEnd hF₀ hex₀ ξ x)) hmul_eq).trans
        (compat_mul redPic (hD_direct (ZMod.unitOfCoprime q hcop)) hTℓ_red_compat x)⟩
  · have hqMℓ : ¬ q ∣ M * ℓ := fun hdiv ↦ by
      rcases hq.dvd_mul.mp hdiv with h1 | h2
      · exact hqM h1
      · exact hqℓ ((hℓ.out.eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one)
    exact (exists_of_hasDualIsogenySpan (hT_compat q hq hqMℓ)).elim fun ζ_q hTq ↦
      ⟨modCurveDiamondCorr M ℓ h4 hF hex (ZMod.unitOfCoprime q hcop)⁻¹ * ζ_q, fun x ↦
        (congrArg (fun ξ ↦ redPic (corrZeroToEnd hF₀ hex₀ ξ x)) hmul_eq).trans
          (compat_mul redPic (hD_direct (ZMod.unitOfCoprime q hcop)) hTq x)⟩

/-- **General Span Good-Reduction Bridge**: combines `ratCorrToCuspFormEnd`,
`GaussDivisorReduction.redCorrRingHom`, Rosati positivity, modulo-`ℓ` Hecke spans with dual-isogeny
involutions, and the Eichler–Shimura congruence under functorial Picard-side reduction
(`ratDiamondCorrPic u ↦ modCurveDiamondCorr u`, `ratHeckeCorrPic q ↦ baseChangeSpanCorr ι₂ ι₁`,
`ratHeckeCorrPic ℓ ↦ T_ℓ_red`). -/
theorem modCurve_degenerate_frobenius_power_of_span_reduction {N ℓ : ℕ} [NeZero N]
    [hℓ : Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2).coprime_dvd_right
          (auxLevel_spec N ℓ hℓ.out hℓN).2.1)) : ℂ) * (ℓ : ℂ))
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)] (hstar_span : RosatiSpanInvolution hF hex)
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ)) :
    let M := auxLevel N ℓ
    let h5 := (auxLevel_spec N ℓ hℓ.out hℓN).1
    let hNM := (auxLevel_spec N ℓ hℓ.out hℓN).2.1
    let hℓM := (auxLevel_spec N ℓ hℓ.out hℓN).2.2
    let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
    ∀ (redPic : GeomPicZero (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5) →+ GeomPicZero hF hex),
      Function.Surjective redPic →
      (∀ (u : (ZMod M)ˣ) (x),
        redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
            (isIntegrallyClosedIn_y1RatFunctionField h5) (ratDiamondCorrPic M h5 u) x) =
          corrZeroToEnd hF hex (modCurveDiamondCorr M ℓ (by omega) hF hex u) (redPic x)) →
      (∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ),
        HasDualIsogenySpan (by omega) hF hex
          (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
            fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))
          (fun ζ ↦ ∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
              (isIntegrallyClosedIn_y1RatFunctionField h5)
              (ratHeckeCorrPic M h5 q hq (hq.coprime_iff_not_dvd.mpr
                fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ))) x) =
            corrZeroToEnd hF hex ζ (redPic x))) →
      EichlerShimuraReduction h5 hℓM hF hex redPic
        (ratHeckeCorrPic M h5 ℓ hℓ.out (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) →
      DegenerateHeckeCutout h5 f hNM hF hex redPic := by
  intro M h5 hNM hℓM _ redPic hsurj hD_compat hT_compat hTℓ_compat
  have h4 : 4 ≤ M := by omega
  let s := totientExponent M
  let hF₀ := isFunctionField_y1RatFunctionField h5
  let hex₀ := isIntegrallyClosedIn_y1RatFunctionField h5
  have hlift := span_reduction_lift h5 hℓM hF hex redPic hD_compat hT_compat hTℓ_compat
  obtain ⟨T_ℓ_red, hTℓ_red_compat, hes_ℓ⟩ := hTℓ_compat
  have hD_direct (u : (ZMod M)ˣ) :
      ∀ x, redPic (corrZeroToEnd hF₀ hex₀ (ratDiamondCorr M h5 u) x) =
        corrZeroToEnd hF hex (modCurveDiamondCorr M ℓ h4 hF hex u⁻¹) (redPic x) := fun x ↦
    (congrArg (fun ξ ↦ redPic (corrZeroToEnd hF₀ hex₀ ξ x))
      (ratDiamondCorr_eq_pic_inv M h5 u)).trans (hD_compat u⁻¹ x)
  let red : ratHeckeCorrSubring M h5 →+* CorrZero hF hex :=
    redCorrRingHom hF₀ hex₀ hF hex redPic hsurj (ratHeckeCorrSubring M h5) hlift
  let redStar : ratHeckeCorrSubring M h5 →+* CorrZero hF hex :=
    { toFun := fun ξ ↦ star (red ξ)
      map_one' := by rw [map_one, star_one]
      map_mul' := fun x y ↦ by rw [ratHeckeCorrSubring_comm M h5 x y, map_mul, star_mul]
      map_zero' := by rw [map_zero, star_zero]
      map_add' := fun x y ↦ by rw [map_add, star_add] }
  let D₀ : (ZMod M)ˣ → ratHeckeCorrSubring M h5 := fun u ↦
    ⟨ratDiamondCorr M h5 u, ratDiamondCorr_mem_ratHeckeCorrSubring M h5 u⟩
  let T₀ : ∀ (q : ℕ), q.Prime → ¬ q ∣ M → ratHeckeCorrSubring M h5 := fun q hq hqM ↦
    ⟨ratHeckeCorr M h5 q hq (hq.coprime_iff_not_dvd.mpr hqM),
      ratHeckeCorr_mem_ratHeckeCorrSubring M h5 hq (hq.coprime_iff_not_dvd.mpr hqM)⟩
  have hred_D (u : (ZMod M)ˣ) : red (D₀ u) = modCurveDiamondCorr M ℓ h4 hF hex u⁻¹ :=
    redCorrRingHom_eq_of_compat hF₀ hex₀ hF hex redPic hsurj _ hlift (D₀ u) _ (hD_direct u)
  have hredStar_D (u : (ZMod M)ˣ) : redStar (D₀ u) = modCurveDiamondCorr M ℓ h4 hF hex u := by
    change star (red (D₀ u)) = _
    rw [hred_D u, star_modCurveDiamondCorr h4 hF hex hstar_span, inv_inv]
  have hredStar_T_spans : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ),
      HasDualIsogenySpan h4 hF hex
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
          fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))
        (fun ζ ↦ redStar (T₀ q hq (fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ))) = ζ) := by
    intro q hq hqMℓ
    have hqM : ¬ q ∣ M := fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)
    have hcop : Nat.Coprime q M := hq.coprime_iff_not_dvd.mpr hqM
    let u_q := ZMod.unitOfCoprime q hcop
    obtain ⟨E, _, _, hE, hexE, ι₁, ι₂, _, _, w, hw₁, hw₂, hTq_compat⟩ := hT_compat q hq hqMℓ
    refine ⟨E, inferInstance, inferInstance, hE, hexE, ι₁, ι₂, inferInstance, inferInstance,
      w, hw₁, hw₂, ?_⟩
    let Tpic : ratHeckeCorrSubring M h5 :=
      ⟨ratHeckeCorrPic M h5 q hq hcop, ratHeckeCorrPic_mem_ratHeckeCorrSubring M h5 hq hcop⟩
    have hred_Tpic : red Tpic = baseChangeSpanCorr hF hex hE hexE ι₂ ι₁ :=
      redCorrRingHom_eq_of_compat hF₀ hex₀ hF hex redPic hsurj _ hlift Tpic _ hTq_compat
    have hT0_eq : T₀ q hq hqM = D₀ u_q * Tpic :=
      Subtype.ext (ratHeckeCorr_eq_diamond_mul_ratHeckeCorrPic M h5 q hq hcop)
    have hcomm_dT : modCurveDiamondCorr M ℓ h4 hF hex u_q⁻¹ *
        baseChangeSpanCorr hF hex hE hexE ι₂ ι₁ =
        baseChangeSpanCorr hF hex hE hexE ι₂ ι₁ * modCurveDiamondCorr M ℓ h4 hF hex u_q⁻¹ := by
      rw [← hred_D u_q, ← hred_Tpic, ← red.map_mul, ← red.map_mul, ratHeckeCorrSubring_comm]
    let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hE hexE ι₁
    let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hE hexE ι₂
    have hstar_span_q : star (baseChangeSpanCorr hF hex hE hexE ι₂ ι₁) =
        baseChangeSpanCorr hF hex hE hexE ι₁ ι₂ :=
      hstar_span (isFunctionField_geomFunctionField hE hexE)
        (geomBaseChangeAlgHom hF hex hE hexE ι₂) (geomBaseChangeAlgHom hF hex hE hexE ι₁)
    change star (red (T₀ q hq hqM)) = baseChangeSpanCorr hF hex hE hexE ι₂ ι₁
    rw [hT0_eq, red.map_mul, hred_D u_q, hred_Tpic, hcomm_dT, star_mul,
      star_modCurveDiamondCorr h4 hF hex hstar_span, inv_inv, hstar_span_q]
    exact (baseChangeSpanCorr_transpose_of_dual_involution hF hex hE hexE ι₁ ι₂ w
      (modCurveDiamondAut M ℓ h4 u_q) hw₁ hw₂).1.symm
  have hredStar_Tℓ : redStar (T₀ ℓ hℓ.out hℓM) = T_ℓ_red := by
    let u_ℓ := ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)
    let Tpic_ℓ : ratHeckeCorrSubring M h5 :=
      ⟨ratHeckeCorrPic M h5 ℓ hℓ.out (hℓ.out.coprime_iff_not_dvd.mpr hℓM),
        ratHeckeCorrPic_mem_ratHeckeCorrSubring M h5 hℓ.out (hℓ.out.coprime_iff_not_dvd.mpr hℓM)⟩
    have hred_Tpic_ℓ : red Tpic_ℓ = T_ℓ_red :=
      redCorrRingHom_eq_of_compat hF₀ hex₀ hF hex redPic hsurj _ hlift Tpic_ℓ _ hTℓ_red_compat
    have hT0_ℓ_eq : T₀ ℓ hℓ.out hℓM = D₀ u_ℓ * Tpic_ℓ :=
      Subtype.ext (ratHeckeCorr_eq_diamond_mul_ratHeckeCorrPic M h5 ℓ hℓ.out _)
    change star (red (T₀ ℓ hℓ.out hℓM)) = T_ℓ_red
    rw [hT0_ℓ_eq, red.map_mul, hred_D u_ℓ, hred_Tpic_ℓ]
    exact star_diamond_inv_mul_T_ell_eq h4 hℓM hF hex hstar_span d' hd'_pos T_ℓ_red hes_ℓ
  have hes_star : frobCorr hF hex ^ 2 -
      redStar (T₀ ℓ hℓ.out hℓM) * frobCorr hF hex +
      modCurveDiamondCorr M ℓ h4 hF hex
        (ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) *
        (ℓ : CorrZero hF hex) = 0 := by
    rw [hredStar_Tℓ]; exact hes_ℓ
  obtain ⟨h5', h4s, hevens, haff, N₁, E₁, hN₁, hE₁_f, hE₁_star_frob, hE₁_star_comm⟩ :=
    modCurve_degenerate_frobenius_power_of_primeToLevel_spans hℓN f hdeg hF hex hstar_span d'
      hd'_pos redStar (ratCorrToCuspFormEnd M h5) (ratCorrToCuspFormEnd_injective M h5) T₀ D₀
      (fun q hq hqM ↦ ratCorrToCuspFormEnd_ratHeckeCorr M h5 hq (hq.coprime_iff_not_dvd.mpr hqM))
      (fun u ↦ ratCorrToCuspFormEnd_ratDiamondCorr M h5 u)
      hredStar_D hredStar_T_spans hes_star
  let ξ₀ : ratHeckeCorrSubring M h5 :=
    primeToLevelHeckeAlgebraIntLiftOfFaithful (ratCorrToCuspFormEnd M h5)
      (ratCorrToCuspFormEnd_injective M h5) T₀ D₀
      (fun q hq hqM ↦ ratCorrToCuspFormEnd_ratHeckeCorr M h5 hq (hq.coprime_iff_not_dvd.mpr hqM))
      (fun u ↦ ratCorrToCuspFormEnd_ratDiamondCorr M h5 u)
      ⟨E₁.1, primeToLevelEllHeckeAlgebraInt_le_primeToLevel M ℓ E₁.2⟩
  let E₁_mod : CorrZero hF hex := red ξ₀
  have hξ₀_act : ratCorrToCuspFormEnd M h5 ξ₀ = E₁.1 :=
    act_primeToLevelHeckeAlgebraIntLiftOfFaithful (ratCorrToCuspFormEnd M h5)
      (ratCorrToCuspFormEnd_injective M h5) T₀ D₀ _ _ _
  have hξ₀_compat : ∀ x, redPic (corrZeroToEnd hF₀ hex₀ ξ₀.1 x) =
      corrZeroToEnd hF hex E₁_mod (redPic x) :=
    redCorrRingHom_spec hF₀ hex₀ hF hex redPic hsurj _ hlift ξ₀
  have hE₁_V : E₁_mod * verschiebungCorr hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • E₁_mod :=
    verschiebung_pow_of_star_frob_pow hF hex hstar_span E₁_mod s hE₁_star_frob hE₁_star_comm
  obtain ⟨hVF, hFV⟩ := verschiebungCorr_mul_frobCorr hF hex
  have hE₁_F : E₁_mod * frobCorr hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • E₁_mod :=
    verschiebung_pow_of_frob_pow_of_castelnuovo_pos d' hd'_pos hℓ.out hevens
      (verschiebungCorr hF hex) (frobCorr hF hex) E₁_mod hFV hVF hE₁_V
  have hE₁_relV : corrZeroToEnd hF hex E₁_mod * relVerschiebungEnd hF hex ^ s =
      (ℓ ^ (s / 2) : ℕ) • corrZeroToEnd hF hex E₁_mod :=
    corrZeroToEnd_relVerschiebungEnd_pow hF hex E₁_mod s hE₁_V
  exact ⟨h5', h4s, hevens, haff, N₁, E₁, ξ₀, E₁_mod, hN₁, hE₁_f, hξ₀_act, hξ₀_compat, hE₁_F,
    hE₁_relV⟩

/-- **Flagship Good-Reduction Bridge (`DualIsogenySpan` Specialization)**: instantiates
`modCurve_degenerate_frobenius_power_of_span_reduction` directly with
`DualIsogenySpan.heckeFirstMap`, `DualIsogenySpan.heckeSecondMap`, and
`DualIsogenySpan.dualIsogenyAut` modulo `ℓ` given `IsDomain (yOneSimCoordRing (ZMod ℓ) M q)` and
`IsIntegrallyClosedIn (ZMod ℓ) (yOneSimFuncField (ZMod ℓ) M q)` for all primes `q ∤ M * ℓ`. -/
theorem modCurve_degenerate_frobenius_power_of_good_reduction {N ℓ : ℕ} [NeZero N]
    [hℓ : Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2).coprime_dvd_right
          (auxLevel_spec N ℓ hℓ.out hℓN).2.1)) : ℂ) * (ℓ : ℂ))
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)] (hstar_span : RosatiSpanInvolution hF hex)
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ)) :
    let M := auxLevel N ℓ
    let hspec := auxLevel_spec N ℓ hℓ.out hℓN
    let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing hspec.1
    ∀ (hsim : SimCurveFiberData M ℓ)
      (redPic : GeomPicZero (isFunctionField_y1RatFunctionField hspec.1)
        (isIntegrallyClosedIn_y1RatFunctionField hspec.1) →+ GeomPicZero hF hex),
      Function.Surjective redPic →
      (∀ (u : (ZMod M)ˣ) (x),
        redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField hspec.1)
            (isIntegrallyClosedIn_y1RatFunctionField hspec.1) (ratDiamondCorrPic M hspec.1 u) x) =
          corrZeroToEnd hF hex (modCurveDiamondCorr M ℓ (by omega) hF hex u) (redPic x)) →
      DualIsogenySpanCompat hspec.1 hspec.2.2 hF hex hsim redPic
        (fun q hq hcop ↦ ratHeckeCorrPic M hspec.1 q hq hcop) →
      EichlerShimuraReduction hspec.1 hspec.2.2 hF hex redPic
        (ratHeckeCorrPic M hspec.1 ℓ hℓ.out (hℓ.out.coprime_iff_not_dvd.mpr hspec.2.2)) →
      DegenerateHeckeCutout hspec.1 f hspec.2.1 hF hex redPic := by
  intro M hspec _ hsim redPic hsurj hD_compat hT_compat hTℓ_compat
  refine modCurve_degenerate_frobenius_power_of_span_reduction hℓN f hdeg hF hex hstar_span d'
    hd'_pos redPic hsurj hD_compat ?_ hTℓ_compat
  intro q hq hqMℓ
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : IsDomain (yOneSimCoordRing (ZMod ℓ) M q) := (hsim q hq hqMℓ).choose
  have h4 : 4 ≤ M := by have := hspec.1; omega
  have hqM : ¬ q ∣ M := fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)
  have hMℓ : IsUnit (M : ZMod ℓ) := isUnit_mod_of_not_dvd hspec.2.2
  have hqℓ : IsUnit (q : ZMod ℓ) := isUnit_prime_mod_of_not_dvd_mul hq hqMℓ
  refine ⟨yOneHeckeField (ZMod ℓ) M q h4 hqℓ, inferInstance, inferInstance,
    isFunctionField_yOneHeckeField (ZMod ℓ) M q h4 hMℓ hqℓ hF,
    isIntegrallyClosedIn_yOneHeckeField (ZMod ℓ) M q h4 hqℓ (hsim q hq hqMℓ).choose_spec,
    heckeFirstMap (ZMod ℓ) M q h4 hMℓ hqℓ,
    heckeSecondMap (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF,
    finiteDimensional_heckeFirstMap (ZMod ℓ) M q h4 hMℓ hqℓ,
    finiteDimensional_heckeSecondMap (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF,
    dualIsogenyAut (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF,
    dualIsogenyAut_comp_first (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF,
    ?_, hT_compat q hq hqMℓ⟩
  rw [dualIsogenyAut_comp_second (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF, yOneDiamondAlgAut_zmod_eq]

/-- **Direct-Orientation Good-Reduction Bridge**: variant of
`modCurve_degenerate_frobenius_power_of_good_reduction` when `redPic` directly intertwines
`ratDiamondCorr u ↦ modCurveDiamondCorr u`, `ratHeckeCorr q ↦ baseChangeSpanCorr ι₂ ι₁`, and
`ratHeckeCorr ℓ ↦ T_ℓ_red`. -/
theorem modCurve_degenerate_frobenius_power_of_direct_reduction {N ℓ : ℕ} [NeZero N]
    [hℓ : Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2).coprime_dvd_right
          (auxLevel_spec N ℓ hℓ.out hℓN).2.1)) : ℂ) * (ℓ : ℂ))
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)] (hstar_span : RosatiSpanInvolution hF hex)
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ)) :
    let M := auxLevel N ℓ
    let h5 := (auxLevel_spec N ℓ hℓ.out hℓN).1
    let hNM := (auxLevel_spec N ℓ hℓ.out hℓN).2.1
    let hℓM := (auxLevel_spec N ℓ hℓ.out hℓN).2.2
    let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
    ∀ (hsim : SimCurveFiberData M ℓ)
      (redPic : GeomPicZero (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5) →+ GeomPicZero hF hex),
      Function.Surjective redPic →
      (∀ (u : (ZMod M)ˣ) (x),
        redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
            (isIntegrallyClosedIn_y1RatFunctionField h5) (ratDiamondCorr M h5 u) x) =
          corrZeroToEnd hF hex (modCurveDiamondCorr M ℓ (by omega) hF hex u) (redPic x)) →
      DualIsogenySpanCompat h5 hℓM hF hex hsim redPic
        (fun q hq hcop ↦ ratHeckeCorr M h5 q hq hcop) →
      EichlerShimuraReduction h5 hℓM hF hex redPic
        (ratHeckeCorr M h5 ℓ hℓ.out (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) →
      DegenerateHeckeCutout h5 f hNM hF hex redPic := by
  intro M h5 hNM hℓM _ hsim redPic hsurj hD_compat hT_compat hTℓ_compat
  have h4 : 4 ≤ M := by omega
  let s := totientExponent M
  let hF₀ := isFunctionField_y1RatFunctionField h5
  let hex₀ := isIntegrallyClosedIn_y1RatFunctionField h5
  obtain ⟨T_ℓ_red, hTℓ_red_compat, hes_ℓ⟩ := hTℓ_compat
  have hMℓ : IsUnit (M : ZMod ℓ) := isUnit_mod_of_not_dvd hℓM
  have hlift : ∀ ξ ∈ ratHeckeCorrSubring M h5, ∃ ζ : CorrZero hF hex,
      ∀ x, redPic (corrZeroToEnd hF₀ hex₀ ξ x) = corrZeroToEnd hF hex ζ (redPic x) := by
    refine compat_ratHeckeCorrSubring h5 redPic (fun q hq hqM ↦ ?_)
      (fun u ↦ ⟨modCurveDiamondCorr M ℓ h4 hF hex u, hD_compat u⟩)
    by_cases hqℓ : q = ℓ
    · subst hqℓ; exact ⟨T_ℓ_red, hTℓ_red_compat⟩
    · have hqMℓ : ¬ q ∣ M * ℓ := fun hdiv ↦ by
        rcases hq.dvd_mul.mp hdiv with h1 | h2
        · exact hqM h1
        · exact hqℓ ((hℓ.out.eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one)
      let _ : NeZero q := ⟨hq.ne_zero⟩
      let _ : IsDomain (yOneSimCoordRing (ZMod ℓ) M q) := (hsim q hq hqMℓ).choose
      have hqℓu : IsUnit (q : ZMod ℓ) := isUnit_prime_mod_of_not_dvd_mul hq hqMℓ
      let _ := finiteDimensional_heckeFirstMap (ZMod ℓ) M q h4 hMℓ hqℓu
      let _ := finiteDimensional_heckeSecondMap (ZMod ℓ) M q h4 hq hqM hMℓ hqℓu hF
      exact ⟨baseChangeSpanCorr hF hex
          (isFunctionField_yOneHeckeField (ZMod ℓ) M q h4 hMℓ hqℓu hF)
          (isIntegrallyClosedIn_yOneHeckeField (ZMod ℓ) M q h4 hqℓu
            (hsim q hq hqMℓ).choose_spec)
          (heckeSecondMap (ZMod ℓ) M q h4 hq hqM hMℓ hqℓu hF)
          (heckeFirstMap (ZMod ℓ) M q h4 hMℓ hqℓu),
        hT_compat q hq hqMℓ⟩
  let red : ratHeckeCorrSubring M h5 →+* CorrZero hF hex :=
    redCorrRingHom hF₀ hex₀ hF hex redPic hsurj (ratHeckeCorrSubring M h5) hlift
  let D₀ : (ZMod M)ˣ → ratHeckeCorrSubring M h5 := fun u ↦
    ⟨ratDiamondCorr M h5 u, ratDiamondCorr_mem_ratHeckeCorrSubring M h5 u⟩
  let T₀ : ∀ (q : ℕ), q.Prime → ¬ q ∣ M → ratHeckeCorrSubring M h5 := fun q hq hqM ↦
    ⟨ratHeckeCorr M h5 q hq (hq.coprime_iff_not_dvd.mpr hqM),
      ratHeckeCorr_mem_ratHeckeCorrSubring M h5 hq (hq.coprime_iff_not_dvd.mpr hqM)⟩
  have hred_D (u : (ZMod M)ˣ) : red (D₀ u) = modCurveDiamondCorr M ℓ h4 hF hex u :=
    redCorrRingHom_eq_of_compat hF₀ hex₀ hF hex redPic hsurj _ hlift (D₀ u) _ (hD_compat u)
  have hred_Tℓ : red (T₀ ℓ hℓ.out hℓM) = T_ℓ_red :=
    redCorrRingHom_eq_of_compat hF₀ hex₀ hF hex redPic hsurj _ hlift (T₀ ℓ hℓ.out hℓM) _
      hTℓ_red_compat
  have hred_T_spans : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ),
      HasDualIsogenySpan h4 hF hex
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
          fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))
        (fun ζ ↦ red (T₀ q hq (fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ))) = ζ) := by
    intro q hq hqMℓ
    let _ : NeZero q := ⟨hq.ne_zero⟩
    let _ : IsDomain (yOneSimCoordRing (ZMod ℓ) M q) := (hsim q hq hqMℓ).choose
    have hqM : ¬ q ∣ M := fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)
    have hqℓu : IsUnit (q : ZMod ℓ) := isUnit_prime_mod_of_not_dvd_mul hq hqMℓ
    let _ := finiteDimensional_heckeFirstMap (ZMod ℓ) M q h4 hMℓ hqℓu
    let _ := finiteDimensional_heckeSecondMap (ZMod ℓ) M q h4 hq hqM hMℓ hqℓu hF
    refine ⟨yOneHeckeField (ZMod ℓ) M q h4 hqℓu, inferInstance, inferInstance,
      isFunctionField_yOneHeckeField (ZMod ℓ) M q h4 hMℓ hqℓu hF,
      isIntegrallyClosedIn_yOneHeckeField (ZMod ℓ) M q h4 hqℓu
        (hsim q hq hqMℓ).choose_spec,
      heckeFirstMap (ZMod ℓ) M q h4 hMℓ hqℓu,
      heckeSecondMap (ZMod ℓ) M q h4 hq hqM hMℓ hqℓu hF,
      inferInstance, inferInstance,
      dualIsogenyAut (ZMod ℓ) M q h4 hq hqM hMℓ hqℓu hF,
      dualIsogenyAut_comp_first (ZMod ℓ) M q h4 hq hqM hMℓ hqℓu hF,
      ?_, ?_⟩
    · rw [dualIsogenyAut_comp_second (ZMod ℓ) M q h4 hq hqM hMℓ hqℓu hF, yOneDiamondAlgAut_zmod_eq]
    · exact redCorrRingHom_eq_of_compat hF₀ hex₀ hF hex redPic hsurj _ hlift (T₀ q hq hqM) _
        (hT_compat q hq hqMℓ)
  have hes_red : frobCorr hF hex ^ 2 -
      red (T₀ ℓ hℓ.out hℓM) * frobCorr hF hex +
      modCurveDiamondCorr M ℓ h4 hF hex
        (ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)) *
        (ℓ : CorrZero hF hex) = 0 := by
    rw [hred_Tℓ]; exact hes_ℓ
  obtain ⟨h5', h4s, hevens, haff, N₁, E₁, hN₁, hE₁_f, hE₁_frob, _⟩ :=
    modCurve_degenerate_frobenius_power_of_primeToLevel_spans hℓN f hdeg hF hex hstar_span d'
      hd'_pos red (ratCorrToCuspFormEnd M h5) (ratCorrToCuspFormEnd_injective M h5) T₀ D₀
      (fun q hq hqM ↦ ratCorrToCuspFormEnd_ratHeckeCorr M h5 hq (hq.coprime_iff_not_dvd.mpr hqM))
      (fun u ↦ ratCorrToCuspFormEnd_ratDiamondCorr M h5 u)
      hred_D hred_T_spans hes_red
  let ξ₀ : ratHeckeCorrSubring M h5 :=
    primeToLevelHeckeAlgebraIntLiftOfFaithful (ratCorrToCuspFormEnd M h5)
      (ratCorrToCuspFormEnd_injective M h5) T₀ D₀
      (fun q hq hqM ↦ ratCorrToCuspFormEnd_ratHeckeCorr M h5 hq (hq.coprime_iff_not_dvd.mpr hqM))
      (fun u ↦ ratCorrToCuspFormEnd_ratDiamondCorr M h5 u)
      ⟨E₁.1, primeToLevelEllHeckeAlgebraInt_le_primeToLevel M ℓ E₁.2⟩
  let E₁_mod : CorrZero hF hex := red ξ₀
  have hξ₀_act : ratCorrToCuspFormEnd M h5 ξ₀ = E₁.1 :=
    act_primeToLevelHeckeAlgebraIntLiftOfFaithful (ratCorrToCuspFormEnd M h5)
      (ratCorrToCuspFormEnd_injective M h5) T₀ D₀ _ _ _
  have hξ₀_compat : ∀ x, redPic (corrZeroToEnd hF₀ hex₀ ξ₀.1 x) =
      corrZeroToEnd hF hex E₁_mod (redPic x) :=
    redCorrRingHom_spec hF₀ hex₀ hF hex redPic hsurj _ hlift ξ₀
  obtain ⟨hVF, hFV⟩ := verschiebungCorr_mul_frobCorr hF hex
  have hE₁_V : E₁_mod * verschiebungCorr hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • E₁_mod :=
    verschiebung_pow_of_frob_pow_of_castelnuovo_pos d' hd'_pos hℓ.out hevens
      (frobCorr hF hex) (verschiebungCorr hF hex) E₁_mod hVF hFV hE₁_frob
  have hE₁_relV : corrZeroToEnd hF hex E₁_mod * relVerschiebungEnd hF hex ^ s =
      (ℓ ^ (s / 2) : ℕ) • corrZeroToEnd hF hex E₁_mod :=
    corrZeroToEnd_relVerschiebungEnd_pow hF hex E₁_mod s hE₁_V
  exact ⟨h5', h4s, hevens, haff, N₁, E₁, ξ₀, E₁_mod, hN₁, hE₁_f, hξ₀_act, hξ₀_compat, hE₁_frob,
    hE₁_relV⟩

private theorem coleman_corrZero_of_degenerateHeckeCutout {N M ℓ : ℕ} [NeZero N] [NeZero M]
    [Fact ℓ.Prime] {h5 : 5 ≤ M} {f : Newform N 2} {hNM : N ∣ M}
    [IsDomain (ModCurveCoordRing M ℓ)]
    {hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ)}
    {hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ)}
    {K₀ : Type} [Field K₀] [PerfectField K₀] [IsAlgClosed K₀] [Algebra (ZMod ℓ) K₀]
    [IsDomain (K₀ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ)]
    (eK₀ : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K₀)
    {Q_inf : Place K₀ (FractionRing (K₀ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ))}
    (hinf : ∀ g : FractionRing (K₀ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ),
      g ∈ Q_inf.integers ↔
        coeffFrobeniusEquiv ℓ (ModCurveFunctionField M ℓ) K₀ g ∈ Q_inf.integers)
    {redPic :
      let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
      GeomPicZero (isFunctionField_y1RatFunctionField h5)
        (isIntegrallyClosedIn_y1RatFunctionField h5) →+ GeomPicZero hF hex}
    (hcut : DegenerateHeckeCutout h5 f hNM hF hex redPic) :
    let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing h5
    ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ)
      (ξ₀ : ratHeckeCorrSubring M h5) (E₁_mod : CorrZero hF hex),
      0 < N₁ ∧
      E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM ∧
      ratCorrToCuspFormEnd M h5 ξ₀ = E₁.1 ∧
      (∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField h5)
          (isIntegrallyClosedIn_y1RatFunctionField h5) ξ₀.1 x) =
        corrZeroToEnd hF hex E₁_mod (redPic x)) ∧
      geomEndToColemanCorrZero hF hex eK₀ (corrZeroToEnd hF hex E₁_mod) *
          frobeniusCorr ℓ (ModCurveFunctionField M ℓ) ^ (4 * Nat.totient M) =
        (ℓ ^ (4 * Nat.totient M / 2)) •
          geomEndToColemanCorrZero hF hex eK₀ (corrZeroToEnd hF hex E₁_mod) := by
  intro _
  exact hcut.2.2.2.2.elim fun N₁ h2 ↦ h2.elim fun E₁ h3 ↦ h3.elim fun ξ₀ h4 ↦
    h4.elim fun E₁_mod h5' ↦
      ⟨N₁, E₁, ξ₀, E₁_mod, h5'.1, h5'.2.1, h5'.2.2.1, h5'.2.2.2.1,
        geomEndToColemanCorrZero_frobenius_rel_of_verschiebung hF hex eK₀ hinf
          (corrZeroToEnd hF hex E₁_mod) (4 * Nat.totient M) h5'.2.2.2.2.2⟩

/-- **Coleman–Edixhoven `CorrZero` Output Bridge**: transports
`modCurve_degenerate_frobenius_power_of_good_reduction` directly into the
`ColemanEdixhovenSemisimplicity.CorrZero` Frobenius power identity consumed by
`FormalTubeLifting.coleman_edixhoven_weight_two_of_laurent_kaehler`. -/
theorem modCurve_coleman_corrZero_frobenius_power_of_good_reduction {N ℓ : ℕ} [NeZero N]
    [hℓ : Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2).coprime_dvd_right
          (auxLevel_spec N ℓ hℓ.out hℓN).2.1)) : ℂ) * (ℓ : ℂ))
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)] (hstar_span : RosatiSpanInvolution hF hex)
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    {K₀ : Type} [Field K₀] [PerfectField K₀] [IsAlgClosed K₀] [Algebra (ZMod ℓ) K₀]
    [IsDomain (K₀ ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ)]
    (eK₀ : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K₀)
    {Q_inf : Place K₀ (FractionRing (K₀ ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))}
    (hinf : ∀ g : FractionRing (K₀ ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ),
      g ∈ Q_inf.integers ↔
        coeffFrobeniusEquiv ℓ (ModCurveFunctionField (auxLevel N ℓ) ℓ) K₀ g ∈ Q_inf.integers) :
    let M := auxLevel N ℓ
    let hspec := auxLevel_spec N ℓ hℓ.out hℓN
    let _ : IsDomain (Y1RatCoordRing M) := isDomain_y1RatCoordRing hspec.1
    ∀ (hsim : SimCurveFiberData M ℓ)
      (redPic : GeomPicZero (isFunctionField_y1RatFunctionField hspec.1)
        (isIntegrallyClosedIn_y1RatFunctionField hspec.1) →+ GeomPicZero hF hex),
      Function.Surjective redPic →
      (∀ (u : (ZMod M)ˣ) (x),
        redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField hspec.1)
            (isIntegrallyClosedIn_y1RatFunctionField hspec.1) (ratDiamondCorrPic M hspec.1 u) x) =
          corrZeroToEnd hF hex (modCurveDiamondCorr M ℓ (by omega) hF hex u) (redPic x)) →
      DualIsogenySpanCompat hspec.1 hspec.2.2 hF hex hsim redPic
        (fun q hq hcop ↦ ratHeckeCorrPic M hspec.1 q hq hcop) →
      EichlerShimuraReduction hspec.1 hspec.2.2 hF hex redPic
        (ratHeckeCorrPic M hspec.1 ℓ hℓ.out (hℓ.out.coprime_iff_not_dvd.mpr hspec.2.2)) →
      ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ)
        (ξ₀ : ratHeckeCorrSubring M hspec.1) (E₁_mod : CorrZero hF hex),
        0 < N₁ ∧
        E₁.1 (oldspaceEigenform f hspec.2.1) = (N₁ : ℂ) • oldspaceEigenform f hspec.2.1 ∧
        ratCorrToCuspFormEnd M hspec.1 ξ₀ = E₁.1 ∧
        (∀ x, redPic (corrZeroToEnd (isFunctionField_y1RatFunctionField hspec.1)
            (isIntegrallyClosedIn_y1RatFunctionField hspec.1) ξ₀.1 x) =
          corrZeroToEnd hF hex E₁_mod (redPic x)) ∧
        geomEndToColemanCorrZero hF hex eK₀ (corrZeroToEnd hF hex E₁_mod) *
            frobeniusCorr ℓ (ModCurveFunctionField (auxLevel N ℓ) ℓ) ^
              (4 * Nat.totient (auxLevel N ℓ)) =
          (ℓ ^ (4 * Nat.totient (auxLevel N ℓ) / 2)) •
            geomEndToColemanCorrZero hF hex eK₀ (corrZeroToEnd hF hex E₁_mod) := by
  intro M hspec _ hsim redPic hsurj hD_compat hT_compat hTℓ_compat
  exact coleman_corrZero_of_degenerateHeckeCutout eK₀ hinf
    (modCurve_degenerate_frobenius_power_of_good_reduction hℓN f hdeg hF hex hstar_span d' hd'_pos
      hsim redPic hsurj hD_compat hT_compat hTℓ_compat)

end GoodReductionBridge

end PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeBridge
