/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Langlands.SatakeIsomorphismGLn.SphericalHeckeIwahori
public import PaperLib.RepresentationTheory.Langlands.SatakeParameter

import PaperLib.NumberTheory.Langlands.SatakeIsomorphismGLn.SatakeWeylInvariance
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Spherical Satake Isomorphism for $\mathrm{GL}_n(F)$ and Tamagawa's Unramified Euler Factor

Over a nonarchimedean local field `F`, we construct the canonical spherical Satake isomorphism
`PaperLib.NumberTheory.Langlands.satakeTransformWeylInvariantLaurentIso` identifying
`SphericalHeckeGLn F n ℂ` with `HeckeCosetModule.wInvariantSubalgebra`, evaluate `satakeOrbitalMap`
explicitly on Tamagawa's degree-`k` integral Hecke operator `tamagawaHeckeOp F n π k`, prove
Tamagawa's rational generating series and unramified degree-`n` Euler factor identities against
`HeckeCosetModule.satakeParameterInvLPoly`, and verify concrete `ℚ_[2]` non-vacuity examples for
`n = 2`.

All constructions and results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.Langlands.satakeTransformWeylInvariantLaurentIso`: canonical `ℂ`-algebra
  isomorphism `SphericalHeckeGLn F n ℂ ≃ₐ[ℂ] wInvariantSubalgebra`.
* `PaperLib.NumberTheory.Langlands.stdBasisCoweight`: standard basis coweights `e_i` in
  `Multiplicative (Fin n → ℤ)`.
* `PaperLib.NumberTheory.Langlands.tamagawaDominantFinset`: finite set of nonnegative dominant
  coweights of degree `k` for `GL_n`.
* `PaperLib.NumberTheory.Langlands.tamagawaHeckeOp`: Tamagawa's degree-`k` integral Hecke
  operator `T_{n,k} ∈ SphericalHeckeGLn F n ℂ`.
* `PaperLib.NumberTheory.Langlands.twistSatakeParam`: determinant-modulus twist of a `GL_n(F)`
  Satake parameter.

## Main results

* `PaperLib.NumberTheory.Langlands.coe_satakeTransformWeylInvariantLaurentIso_apply`,
  `PaperLib.NumberTheory.Langlands.coe_satakeTransformWeylInvariantLaurentIso_symm_apply`,
  `PaperLib.NumberTheory.Langlands.satakeTransformWeylInvariantLaurentIso_one`,
  `PaperLib.NumberTheory.Langlands.satakeTransformWeylInvariantLaurentIso_mul`: evaluation,
  inversion, unitality, and multiplicativity of the spherical Satake isomorphism.
* `PaperLib.NumberTheory.Langlands.toAdd_stdBasisCoweight`,
  `PaperLib.NumberTheory.Langlands.stdBasisCoweight_smul`,
  `PaperLib.NumberTheory.Langlands.smul_stdBasisCoweight`,
  `PaperLib.NumberTheory.Langlands.prod_stdBasisCoweight_zpow`: coordinate, Weyl-equivariance, and
  basis decomposition identities for `stdBasisCoweight`.
* `PaperLib.NumberTheory.Langlands.mem_tamagawaDominantFinset_iff`,
  `PaperLib.NumberTheory.Langlands.nonneg_of_mem_tamagawaDominantFinset`,
  `PaperLib.NumberTheory.Langlands.sum_toAdd_of_mem_tamagawaDominantFinset`,
  `PaperLib.NumberTheory.Langlands.tamagawaDominantFinset_zero`,
  `PaperLib.NumberTheory.Langlands.tamagawaHeckeOp_def`,
  `PaperLib.NumberTheory.Langlands.tamagawaHeckeOp_zero`: API for `tamagawaDominantFinset` and
  `tamagawaHeckeOp`.
* `PaperLib.NumberTheory.Langlands.satakeOrbitalMap_tamagawaHeckeOp_coeff`: Tamagawa's orbital
  Satake coefficient formula for `satakeOrbitalMap F n (tamagawaHeckeOp F n π k)`.
* `PaperLib.NumberTheory.Langlands.satakeParameterInvLPoly_twistSatakeParam_mk`,
  `PaperLib.NumberTheory.Langlands.satakeParameter_unramifiedEulerFactor`,
  `PaperLib.NumberTheory.Langlands.satakeParameter_unramifiedEulerFactor_unnormalized`,
  `PaperLib.NumberTheory.Langlands.satakeParameter_unramifiedEulerFactor_char_unnormalized`:
  Tamagawa's rational generating series and unramified Euler factor identities in `PowerSeries ℂ`.

## References

* T. Tamagawa, *On the $\zeta$-functions of a division algebra*, Annals of Mathematics (2) **77**
  (1963), no. 2, 387–405, §§1–2.
* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publications Mathématiques de l'IHÉS **18** (1963), 5–69, §5.
* [G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*][shimura1971]
  (1971), Publications of the Mathematical Society of Japan 11, Iwanami Shoten / Princeton
  University Press, Chapter 3 (§§3.2–3.3, Theorem 3.21), MR314766.
* P. Cartier, *Representations of $p$-adic groups: a survey*, Automorphic Forms, Representations
  and $L$-Functions, Proc. Sympos. Pure Math. 33, Part 1, Amer. Math. Soc. (1979), 111–155, §4.

## Tags

Satake isomorphism, spherical Hecke algebra, Tamagawa Hecke operator, Euler factor, local field
-/

public section

open Matrix Polynomial ValuativeRel IsNonarchimedeanLocalField
open NumberTheory.HyperbolaSatakeProth
open scoped HeckeCosetModule

namespace PaperLib.NumberTheory.Langlands

section SphericalSatakeIsomorphism

/-- Canonical `ℂ`-algebra isomorphism identifying `SphericalHeckeGLn F n ℂ` with the
`S_n`-invariant Laurent polynomial subalgebra
`HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ))`. -/
noncomputable def satakeTransformWeylInvariantLaurentIso (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    SphericalHeckeGLn F n ℂ ≃ₐ[ℂ]
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) :=
  let π : Fˣ := (TauCeti.exists_isUniformizer (K := F)).choose
  have hπ := (TauCeti.exists_isUniformizer (K := F)).choose_spec
  let : PartialOrder (HeckeCosetModule.dominantCoweightSet n) :=
    HeckeCosetModule.dominancePartialOrder n
  HeckeCosetModule.satakeAlgEquiv (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
    (Matrix.GeneralLinearGroup.integralSubgroup_le_ker_coweightHom (F := F) n)
    (modularHalfChar F n)
    (fun f ↦ by
      rw [← satakeOrbitalMap_def F n]
      exact satakeOrbitalMap_mem_wInvariantSubalgebra F n f)
    (Matrix.GeneralLinearGroup.cartanBasis n ℂ hπ)
    (HeckeCosetModule.existsUnique_perm_smul_eq_of_dominantSet n)
    (HeckeCosetModule.finite_dominantCoweightSet_le (n := n))
    (fun lam ↦ by
      rw [← satakeOrbitalMap_def F n]
      exact (satakeOrbitalMap_upperTriangular_dominant F n hπ lam).2)
    (fun lam μ hμ ↦ by
      rw [← satakeOrbitalMap_def F n] at hμ
      exact HeckeCosetModule.dominancePartialOrder_le_iff.mpr
        ((satakeOrbitalMap_upperTriangular_dominant F n hπ lam).1 μ hμ))

/-- The underlying `MonoidAlgebra ℂ` element of `satakeTransformWeylInvariantLaurentIso F n f`
equals `satakeOrbitalMap F n f`. -/
@[simp]
theorem coe_satakeTransformWeylInvariantLaurentIso_apply (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (f : SphericalHeckeGLn F n ℂ) :
    ((satakeTransformWeylInvariantLaurentIso F n f :
        HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
          (Multiplicative (Fin n → ℤ))) :
      MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) = satakeOrbitalMap F n f := by
  dsimp [satakeTransformWeylInvariantLaurentIso]
  rw [HeckeCosetModule.coe_satakeAlgEquiv_apply, ← satakeOrbitalMap_def F n]

/-- Applying `satakeOrbitalMap F n` to `(satakeTransformWeylInvariantLaurentIso F n).symm p`
recovers the underlying `MonoidAlgebra` element of `p`. -/
@[simp]
theorem coe_satakeTransformWeylInvariantLaurentIso_symm_apply (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ))) :
    satakeOrbitalMap F n ((satakeTransformWeylInvariantLaurentIso F n).symm p) =
      (p : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) := by
  rw [← coe_satakeTransformWeylInvariantLaurentIso_apply, AlgEquiv.apply_symm_apply]

/-- Unitality of `satakeTransformWeylInvariantLaurentIso`. -/
theorem satakeTransformWeylInvariantLaurentIso_one (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    satakeTransformWeylInvariantLaurentIso F n 1 = 1 := map_one _

/-- Multiplicativity of `satakeTransformWeylInvariantLaurentIso`. -/
theorem satakeTransformWeylInvariantLaurentIso_mul (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (f₁ f₂ : SphericalHeckeGLn F n ℂ) :
    satakeTransformWeylInvariantLaurentIso F n (f₁ * f₂) =
      satakeTransformWeylInvariantLaurentIso F n f₁ *
        satakeTransformWeylInvariantLaurentIso F n f₂ := map_mul _ f₁ f₂

end SphericalSatakeIsomorphism

section StandardCoweightsAndTamagawaOp

/-- The `i`-th standard basis coweight `e_i` in `Multiplicative (Fin n → ℤ)`. -/
def stdBasisCoweight (n : ℕ) (i : Fin n) : Multiplicative (Fin n → ℤ) :=
  Multiplicative.ofAdd (Pi.single i (1 : ℤ))

/-- Additive coordinates of `stdBasisCoweight n i`. -/
@[simp]
theorem toAdd_stdBasisCoweight (n : ℕ) (i : Fin n) :
    Multiplicative.toAdd (stdBasisCoweight n i) = Pi.single i (1 : ℤ) := by
  rw [stdBasisCoweight, toAdd_ofAdd]

/-- `Equiv.Perm (Fin n)`-equivariance of `stdBasisCoweight`: `e_{w • i} = w • e_i`. -/
theorem stdBasisCoweight_smul (n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    stdBasisCoweight n (w • i) = w • stdBasisCoweight n i := by
  apply Multiplicative.toAdd.injective; ext j
  rw [HeckeCosetModule.perm_smul_multiplicative_apply, toAdd_stdBasisCoweight,
    toAdd_stdBasisCoweight, Pi.single_apply, Pi.single_apply]
  by_cases hj : j = w i
  · subst hj; simp [Equiv.Perm.smul_def]
  · simp [Equiv.Perm.smul_def, hj, show w.symm j ≠ i from fun h ↦ hj (w.symm_apply_eq.mp h)]

/-- Forward form `w • e_i = e_{w i}` of `Equiv.Perm (Fin n)`-equivariance. -/
theorem smul_stdBasisCoweight (n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    w • stdBasisCoweight n i = stdBasisCoweight n (w i) := (stdBasisCoweight_smul n w i).symm

/-- Decomposition of any coweight `ν : Multiplicative (Fin n → ℤ)` along `stdBasisCoweight n`. -/
theorem prod_stdBasisCoweight_zpow (n : ℕ) (ν : Multiplicative (Fin n → ℤ)) :
    (∏ i : Fin n, stdBasisCoweight n i ^ Multiplicative.toAdd ν i) = ν := by
  apply Multiplicative.toAdd.injective; ext j; simp [toAdd_prod, Pi.single_apply]

private lemma finite_tamagawaDominant (n k : ℕ) :
    { lam : HeckeCosetModule.DominantCoweight n |
      (∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam.val i) ∧
        ∑ i : Fin n, Multiplicative.toAdd lam.val i = (k : ℤ) }.Finite :=
  Set.Finite.of_finite_image ((Set.Finite.pi fun _ ↦ Set.finite_Icc (0 : ℤ) k).subset
    fun _ ⟨lam, ⟨hnn, hsum⟩, h⟩ ↦ h ▸ fun i _ ↦ ⟨hnn i, by
      rw [← hsum]; exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)⟩)
    fun _ _ _ _ hab ↦ HeckeCosetModule.DominantCoweight.ext (Multiplicative.toAdd.injective hab)

/-- Finite set of nonnegative dominant coweights of degree `k` for `GL_n`. -/
noncomputable def tamagawaDominantFinset (n k : ℕ) :
    Finset (HeckeCosetModule.DominantCoweight n) := (finite_tamagawaDominant n k).toFinset

/-- Membership characterization for `tamagawaDominantFinset`. -/
theorem mem_tamagawaDominantFinset_iff {n k : ℕ} {lam : HeckeCosetModule.DominantCoweight n} :
    lam ∈ tamagawaDominantFinset n k ↔
      (∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam.val i) ∧
        ∑ i : Fin n, Multiplicative.toAdd lam.val i = (k : ℤ) :=
  Set.Finite.mem_toFinset (finite_tamagawaDominant n k)

/-- Every coordinate of a dominant coweight in `tamagawaDominantFinset n k` is nonnegative. -/
theorem nonneg_of_mem_tamagawaDominantFinset {n k : ℕ}
    {lam : HeckeCosetModule.DominantCoweight n} (hlam : lam ∈ tamagawaDominantFinset n k)
    (i : Fin n) : 0 ≤ Multiplicative.toAdd lam.val i :=
  (mem_tamagawaDominantFinset_iff.mp hlam).1 i

/-- The coordinates of any dominant coweight in `tamagawaDominantFinset n k` sum to `k`. -/
theorem sum_toAdd_of_mem_tamagawaDominantFinset {n k : ℕ}
    {lam : HeckeCosetModule.DominantCoweight n} (hlam : lam ∈ tamagawaDominantFinset n k) :
    ∑ i : Fin n, Multiplicative.toAdd lam.val i = (k : ℤ) :=
  (mem_tamagawaDominantFinset_iff.mp hlam).2

/-- At degree `k = 0`, `tamagawaDominantFinset n 0` is the singleton `{1}`. -/
@[simp]
theorem tamagawaDominantFinset_zero (n : ℕ) :
    tamagawaDominantFinset n 0 = {(⟨1, fun _ _ _ ↦ le_rfl⟩ :
      HeckeCosetModule.DominantCoweight n)} := by
  ext lam; rw [mem_tamagawaDominantFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ HeckeCosetModule.DominantCoweight.ext <|
    Multiplicative.toAdd.injective <| funext fun i ↦
      show Multiplicative.toAdd lam.val i = 0 from le_antisymm
        (by simpa [hsum] using Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i))
        (hnn i), fun h ↦ h ▸ ⟨fun _ ↦ le_rfl, by simp⟩⟩

/-- Tamagawa's degree-`k` integral Hecke operator `T_{n, k} ∈ SphericalHeckeGLn F n ℂ`. -/
noncomputable def tamagawaHeckeOp (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) (π : Fˣ) (k : ℕ) :
    SphericalHeckeGLn F n ℂ :=
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]
  ∑ lam ∈ tamagawaDominantFinset n k, HeckeCosetModule.single ℂ
    (HeckeCoset.mk K₀ K₀ ⟨Matrix.GeneralLinearGroup.cartanDiag π lam.val, Submonoid.mem_top _⟩) 1

/-- Definitional unfolding of `tamagawaHeckeOp`. -/
theorem tamagawaHeckeOp_def (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) (π : Fˣ) (k : ℕ) :
    tamagawaHeckeOp F n π k =
      let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]
      ∑ lam ∈ tamagawaDominantFinset n k, HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₀ K₀
          ⟨Matrix.GeneralLinearGroup.cartanDiag π lam.val, Submonoid.mem_top _⟩) 1 := by
  rw [tamagawaHeckeOp]

/-- At degree `k = 0`, `tamagawaHeckeOp F n π 0` is the identity element `1`. -/
@[simp]
theorem tamagawaHeckeOp_zero (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) (π : Fˣ) :
    tamagawaHeckeOp F n π 0 = 1 := by
  classical
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]
  rw [tamagawaHeckeOp_def, tamagawaDominantFinset_zero, Finset.sum_singleton]
  rw [show HeckeCoset.mk K₀ K₀
      ⟨Matrix.GeneralLinearGroup.cartanDiag π 1, Submonoid.mem_top _⟩ = 1 from by
    rw [Matrix.GeneralLinearGroup.cartanDiag_one]; rfl, HeckeCosetModule.one_def]

end StandardCoweightsAndTamagawaOp

section TamagawaOrbitalCount

open Matrix.GeneralLinearGroup (cartanDiag integralSubgroup integralMatrixSubring
  exists_cartan_decomp cartan_eq_iff coe_cartanDiag)
open TauCeti (upperUnitriangularGroup normalizedValuation)

private lemma natCard_quot_uniformizer_pow_mul_mem_integer {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) :
    Nat.card { xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup //
      (π : F) ^ k * xbar.out ∈ 𝒪[F] } = Nat.card 𝓀[F] ^ k := by
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  have hpc (z : F) : (π : F) ^ k * ((π : F) ^ (-(k : ℤ)) * z) = z := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero, one_mul]
  have hpc' (z : F) : (π : F) ^ (-(k : ℤ)) * ((π : F) ^ k * z) = z := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero, one_mul]
  let e : (𝒪[F] ⧸ 𝓂[F] ^ k) ≃
      { xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup // (π : F) ^ k * xbar.out ∈ 𝒪[F] } :=
    Equiv.ofBijective
      (fun q ↦ ⟨QuotientAddGroup.mk ((π : F) ^ (-(k : ℤ)) * (q.out : F)), by
        have h1 := (𝒪[F]).mul_mem ((𝒪[F]).pow_mem (hϖ_eq ▸ ϖ.2) k) (by
          simpa [neg_add_eq_sub] using QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq'
            (QuotientAddGroup.mk (s := (𝒪[F] : Subring F).toAddSubgroup)
              ((π : F) ^ (-(k : ℤ)) * (q.out : F)))).symm :
            (QuotientAddGroup.mk (s := (𝒪[F] : Subring F).toAddSubgroup)
              ((π : F) ^ (-(k : ℤ)) * (q.out : F))).out -
              (π : F) ^ (-(k : ℤ)) * (q.out : F) ∈ 𝒪[F])
        rw [mul_sub, hpc] at h1
        simpa using (𝒪[F]).add_mem h1 q.out.2⟩)
      ⟨-- Step 1: Injectivity via congruence mod `𝓂[F] ^ k`.
       fun q₁ q₂ hEq ↦ by
        let z : 𝒪[F] := ⟨(π : F) ^ (-(k : ℤ)) * ((q₂.out : F) - (q₁.out : F)), by
          simpa [neg_add_eq_sub, mul_sub] using QuotientAddGroup.eq.mp (congrArg Subtype.val hEq)⟩
        have hsmod : q₁.out ≡ q₂.out [SMOD 𝓂[F] ^ k] :=
          (Irreducible.smodEq_maximalIdeal_pow_iff_dvd hϖ_irr).mpr ⟨-z, Subtype.ext <| by
            change ((q₁.out : F) - (q₂.out : F)) = (ϖ : F) ^ k * (-z : 𝒪[F])
            rw [hϖ_eq]; change _ = (π : F) ^ k * -((π : F) ^ (-(k : ℤ)) * _)
            rw [mul_neg, hpc, neg_sub]⟩
        simpa [SModEq] using hsmod,
       -- Step 2: Surjectivity by multiplying by `π ^ k` and reducing mod `𝓂[F] ^ k`.
       fun ⟨xbar, hx⟩ ↦ by
        let y : 𝒪[F] := ⟨(π : F) ^ k * xbar.out, hx⟩
        refine ⟨Ideal.Quotient.mk (𝓂[F] ^ k) y, Subtype.ext ?_⟩
        obtain ⟨z, hz⟩ := (Irreducible.smodEq_maximalIdeal_pow_iff_dvd hϖ_irr).mp (by
          change Ideal.Quotient.mk (𝓂[F] ^ k) (Ideal.Quotient.mk (𝓂[F] ^ k) y).out =
            Ideal.Quotient.mk (𝓂[F] ^ k) y
          rw [Ideal.Quotient.mk_out] :
          (Ideal.Quotient.mk (𝓂[F] ^ k) y).out ≡ y [SMOD 𝓂[F] ^ k])
        dsimp only
        conv_rhs => rw [← QuotientAddGroup.out_eq' xbar]
        apply QuotientAddGroup.eq.mpr
        have hdiff : -((π : F) ^ (-(k : ℤ)) * ((Ideal.Quotient.mk (𝓂[F] ^ k) y).out : F)) +
            xbar.out = (-z : 𝒪[F]) := by
          calc _ = -((π : F) ^ (-(k : ℤ)) * (((Ideal.Quotient.mk (𝓂[F] ^ k) y).out : F) -
              (y : F))) := by dsimp [y]; rw [mul_sub, hpc']; ring
            _ = (-z : 𝒪[F]) := by
              rw [show ((Ideal.Quotient.mk (𝓂[F] ^ k) y).out : F) - (y : F) = (π : F) ^ k * (z : F)
                by simpa [hϖ_eq] using congrArg Subtype.val hz, hpc']
              rfl
        change _ ∈ (𝒪[F] : Subring F).toAddSubgroup
        rw [hdiff]; exact (-z).2⟩
  rw [← Nat.card_congr e, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

private def blockMat {F : Type*} {m : ℕ} (w : Fin m → F) (M : Matrix (Fin m) (Fin m) F)
    [One F] [Zero F] : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun a b ↦ Fin.cases (Fin.cases 1 w b) (fun a' ↦ Fin.cases 0 (M a') b) a

private lemma blockMat_mul {F : Type*} [Field F] {m : ℕ} (u v : Fin m → F)
    (A B : Matrix (Fin m) (Fin m) F) :
    blockMat u A * blockMat v B = blockMat (fun j ↦ v j + ∑ k, u k * B k j) (A * B) := by
  ext a b; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  induction a using Fin.cases with
  | zero => induction b using Fin.cases <;> simp [blockMat]
  | succ a' => induction b using Fin.cases <;> simp [blockMat, Matrix.mul_apply]

private lemma blockMat_zero_one {F : Type*} [Field F] {m : ℕ} :
    blockMat (F := F) (0 : Fin m → F) 1 = 1 := by
  ext a b; induction a using Fin.cases with
  | zero => induction b using Fin.cases <;>
    simp [blockMat, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  | succ a' => induction b using Fin.cases <;>
    simp [blockMat, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj]

private lemma blockMat_isUpperUnitriangular {F : Type*} [Field F] {m : ℕ} (w : Fin m → F)
    {M : Matrix (Fin m) (Fin m) F} (hM : M.IsUpperUnitriangular) :
    (blockMat w M).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def] at hM ⊢; refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · induction a using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ a' => induction b using Fin.cases with
      | zero => simp [blockMat]
      | succ b' => exact hM.1 (Fin.succ_lt_succ_iff.mp hab)
  · induction a using Fin.cases with
    | zero => rfl
    | succ a' => exact hM.2 a'

private lemma blockMat_one_mul {F : Type*} [Field F] {m : ℕ} (u v : Fin m → F) :
    blockMat u (1 : Matrix (Fin m) (Fin m) F) * blockMat v 1 = blockMat (u + v) 1 := by
  rw [blockMat_mul, mul_one]; congr 1; ext j
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp), Matrix.one_apply_eq,
    mul_one, add_comm]; rfl

private lemma blockMat_zero_mul {F : Type*} [Field F] {m : ℕ} (v : Fin m → F)
    (A B : Matrix (Fin m) (Fin m) F) : blockMat 0 A * blockMat v B = blockMat v (A * B) := by
  rw [blockMat_mul]; congr 1; ext j; simp

private def rowUnip {F : Type*} [Field F] {m : ℕ} (w : Fin m → F) :
    upperUnitriangularGroup (Fin (m + 1)) F :=
  ⟨⟨blockMat w 1, blockMat (-w) 1, by rw [blockMat_one_mul, add_neg_cancel, blockMat_zero_one],
    by rw [blockMat_one_mul, neg_add_cancel, blockMat_zero_one]⟩,
    TauCeti.UpperUnitriangularGroup.mem_iff.mpr
      (blockMat_isUpperUnitriangular w isUpperUnitriangular_one)⟩

private lemma rowUnip_add {F : Type*} [Field F] {m : ℕ} (u v : Fin m → F) :
    rowUnip (F := F) (u + v) = rowUnip u * rowUnip v :=
  Subtype.ext <| Units.ext (blockMat_one_mul u v).symm

private lemma rowUnip_inv {F : Type*} [Field F] {m : ℕ} (w : Fin m → F) :
    (rowUnip (F := F) w)⁻¹ = rowUnip (-w) := by
  symm; rw [eq_inv_iff_mul_eq_one, ← rowUnip_add, neg_add_cancel]
  exact Subtype.ext <| Units.ext blockMat_zero_one

private lemma inv_rowUnip_mul_rowUnip {F : Type*} [Field F] {m : ℕ} (u v : Fin m → F) :
    (rowUnip (F := F) u)⁻¹ * rowUnip v = rowUnip (v - u) := by
  rw [rowUnip_inv, ← rowUnip_add, neg_add_eq_sub]

private lemma rowUnip_mem_integral_iff {F : Type*} [Field F] [ValuativeRel F] {m : ℕ}
    (w : Fin m → F) :
    rowUnip (F := F) w ∈ upperUnitriangularIntegral F (m + 1) ↔ ∀ j : Fin m, w j ∈ 𝒪[F] := by
  rw [mem_upperUnitriangularIntegral_iff]
  refine ⟨fun h j ↦ h 0 j.succ (Fin.succ_pos j), fun hw a b hab ↦ ?_⟩
  change blockMat w 1 a b ∈ 𝒪[F]; induction a using Fin.cases with
  | zero => induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b' => exact hw b'
  | succ a' => induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b' =>
      simp only [blockMat, Matrix.of_apply, Fin.cases_succ, Matrix.one_apply]
      split_ifs <;> [exact one_mem _; exact zero_mem _]

private def tailEmbed {F : Type*} [Field F] {m : ℕ} :
    upperUnitriangularGroup (Fin m) F →* upperUnitriangularGroup (Fin (m + 1)) F where
  toFun u := ⟨⟨blockMat 0 (u.1 : Matrix (Fin m) (Fin m) F),
      blockMat 0 (↑u.1⁻¹ : Matrix (Fin m) (Fin m) F),
      by rw [blockMat_zero_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, blockMat_zero_one],
      by rw [blockMat_zero_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, blockMat_zero_one]⟩,
    TauCeti.UpperUnitriangularGroup.mem_iff.mpr <| blockMat_isUpperUnitriangular 0 <|
      TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2⟩
  map_one' := Subtype.ext <| Units.ext blockMat_zero_one
  map_mul' A B := Subtype.ext <| Units.ext <| by
    change blockMat 0 ((A * B).1 : Matrix (Fin m) (Fin m) F) =
      blockMat 0 (A.1 : Matrix (Fin m) (Fin m) F) * blockMat 0 (B.1 : Matrix (Fin m) (Fin m) F)
    rw [blockMat_zero_mul, Subgroup.coe_mul, Units.val_mul]

private def tailProjMat {F : Type*} {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun a' b' ↦ M a'.succ b'.succ

private lemma tailProjMat_mul {F : Type*} [Field F] {m : ℕ}
    (A B : upperUnitriangularGroup (Fin (m + 1)) F) :
    tailProjMat (((A * B).1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      tailProjMat (A.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        tailProjMat (B.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
  ext a' b'; simp only [tailProjMat, Matrix.of_apply, Matrix.mul_apply]
  have hA0 : (A.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a'.succ 0 = 0 :=
    (TauCeti.UpperUnitriangularGroup.isUpperTriangular A) (Fin.succ_pos a')
  change ((A.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
    (B.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) a'.succ b'.succ = _
  rw [Matrix.mul_apply, Fin.sum_univ_succ, hA0, zero_mul, zero_add]

private def tailProj {F : Type*} [Field F] {m : ℕ} :
    upperUnitriangularGroup (Fin (m + 1)) F →* upperUnitriangularGroup (Fin m) F where
  toFun u := ⟨⟨tailProjMat (u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F),
      tailProjMat (((u⁻¹).1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F),
      by rw [← tailProjMat_mul u u⁻¹, mul_inv_cancel]; ext a' b'
         simp [tailProjMat, Matrix.one_apply, Fin.succ_inj],
      by rw [← tailProjMat_mul u⁻¹ u, inv_mul_cancel]; ext a' b'
         simp [tailProjMat, Matrix.one_apply, Fin.succ_inj]⟩, by
      have hu := u.2; rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
        at hu ⊢
      exact ⟨fun a' b' h ↦ hu.1 (Fin.succ_lt_succ_iff.mpr h), fun a' ↦ hu.2 a'.succ⟩⟩
  map_one' := Subtype.ext <| Units.ext <| by
    ext a' b'; simp [tailProjMat, Matrix.one_apply, Fin.succ_inj]
  map_mul' A B := Subtype.ext <| Units.ext (tailProjMat_mul A B)

private lemma tailProj_tailEmbed {F : Type*} [Field F] {m : ℕ}
    (u : upperUnitriangularGroup (Fin m) F) : tailProj (tailEmbed u) = u :=
  Subtype.ext <| Units.ext <| by ext a' b'; rfl

private lemma eq_rowUnip_of_tailProj_eq_one {F : Type*} [Field F] {m : ℕ}
    {d : upperUnitriangularGroup (Fin (m + 1)) F} (hd : tailProj d = 1) :
    d = rowUnip (fun j : Fin m ↦ (d.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) 0 j.succ) := by
  apply Subtype.ext; apply Units.ext; ext a b
  have hd_entry (a' b' : Fin m) : (d.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a'.succ b'.succ =
      if a' = b' then 1 else 0 := by
    simpa [tailProj, tailProjMat, Matrix.one_apply] using congrFun (congrFun (congrArg
      (fun x : upperUnitriangularGroup (Fin m) F ↦ (x.1 : Matrix (Fin m) (Fin m) F)) hd) a') b'
  induction a using Fin.cases with
  | zero => induction b using Fin.cases with
    | zero => exact (TauCeti.UpperUnitriangularGroup.apply_diag d 0).trans rfl
    | succ b' => rfl
  | succ a' => induction b using Fin.cases with
    | zero => exact (TauCeti.UpperUnitriangularGroup.isUpperTriangular d) (Fin.succ_pos a')
    | succ b' => exact (hd_entry a' b').trans rfl

private lemma tailEmbed_mul_rowUnip_entries {F : Type*} [Field F] {m : ℕ}
    (u : upperUnitriangularGroup (Fin m) F) (w : Fin m → F) :
    (∀ j : Fin m, ((tailEmbed u * rowUnip w).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) 0 j.succ =
        w j) ∧
      (∀ i' j' : Fin m,
        ((tailEmbed u * rowUnip w).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i'.succ j'.succ =
          (u.1 : Matrix (Fin m) (Fin m) F) i' j') := by
  have hmul : (((tailEmbed u * rowUnip w).1 : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) = blockMat w (u.1 : Matrix (Fin m) (Fin m) F) := by
    rw [Subgroup.coe_mul, Units.val_mul]
    exact (blockMat_zero_mul w (u.1 : Matrix (Fin m) (Fin m) F) 1).trans (by rw [mul_one])
  exact ⟨fun j ↦ by rw [hmul]; simp [blockMat], fun i' j' ↦ by rw [hmul]; simp [blockMat]⟩

private noncomputable def unipQuotTailEquiv (F : Type*) [Field F] [ValuativeRel F] (m : ℕ) :
    (Fin m → F ⧸ (𝒪[F] : Subring F).toAddSubgroup) ×
      (upperUnitriangularGroup (Fin m) F ⧸ upperUnitriangularIntegral F m) ≃
      upperUnitriangularGroup (Fin (m + 1)) F ⧸ upperUnitriangularIntegral F (m + 1) :=
  Equiv.ofBijective
    (fun p ↦ QuotientGroup.mk (tailEmbed p.2.out * rowUnip (fun j ↦ (p.1 j).out)))
    ⟨-- Step 1: Injectivity by projecting the `m × m` tail block and reducing the first row.
     by
      rintro ⟨w₁, q₁⟩ ⟨w₂, q₂⟩ hEq; have hmem := QuotientGroup.eq.mp hEq
      have htr (w : Fin m → F) : tailProj (rowUnip (F := F) w) = 1 := Subtype.ext <| Units.ext <|
        by ext a' b'; simp [tailProj, tailProjMat, rowUnip, blockMat, Matrix.one_apply]
      have hproj : q₁.out⁻¹ * q₂.out ∈ upperUnitriangularIntegral F m := by
        have hk : tailProj ((tailEmbed q₁.out * rowUnip (fun j ↦ (w₁ j).out))⁻¹ *
            (tailEmbed q₂.out * rowUnip (fun j ↦ (w₂ j).out))) ∈
            upperUnitriangularIntegral F m :=
          mem_upperUnitriangularIntegral_iff.mpr fun i' j' hij ↦
            (mem_upperUnitriangularIntegral_iff.mp hmem) i'.succ j'.succ
              (Fin.succ_lt_succ_iff.mpr hij)
        simpa [map_mul, map_inv, tailProj_tailEmbed, htr, mul_one] using hk
      have hq : q₁ = q₂ := by
        simpa [QuotientGroup.out_eq'] using (QuotientGroup.eq
          (s := upperUnitriangularIntegral F m) (a := q₁.out) (b := q₂.out)).mpr hproj
      subst hq
      have hmul : (tailEmbed q₁.out * rowUnip (fun j ↦ (w₁ j).out))⁻¹ *
          (tailEmbed q₁.out * rowUnip (fun j ↦ (w₂ j).out)) =
          rowUnip (fun j ↦ (w₂ j).out - (w₁ j).out) := by
        rw [show (tailEmbed q₁.out * rowUnip (fun j ↦ (w₁ j).out))⁻¹ *
              (tailEmbed q₁.out * rowUnip (fun j ↦ (w₂ j).out)) =
            (rowUnip (fun j ↦ (w₁ j).out))⁻¹ * rowUnip (fun j ↦ (w₂ j).out) by group,
          inv_rowUnip_mul_rowUnip]; rfl
      rw [hmul, rowUnip_mem_integral_iff] at hmem; ext j
      · simpa [QuotientAddGroup.out_eq'] using (QuotientAddGroup.eq
          (s := (𝒪[F] : Subring F).toAddSubgroup) (a := (w₁ j).out) (b := (w₂ j).out)).mpr
          (by simpa [neg_add_eq_sub] using hmem j)
      · rfl,
     -- Step 2: Surjectivity by lifting the `m × m` tail coset and factoring out `rowUnip`.
     fun q ↦ by
      let u := q.out
      let q' := QuotientGroup.mk (s := upperUnitriangularIntegral F m) (tailProj u)
      let k' := (tailProj u)⁻¹ * q'.out
      let v := u * tailEmbed k'
      have hk' : k' ∈ upperUnitriangularIntegral F m :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' q').symm
      have hk'_int : tailEmbed k' ∈ upperUnitriangularIntegral F (m + 1) := by
        rw [mem_upperUnitriangularIntegral_iff]; intro a b hab; induction a using Fin.cases with
        | zero => induction b using Fin.cases with
          | zero => exact absurd hab (lt_irrefl _)
          | succ b' => simp [tailEmbed, blockMat, zero_mem]
        | succ a' => induction b using Fin.cases with
          | zero => exact absurd hab (Fin.not_lt_zero _)
          | succ b' =>
            exact (mem_upperUnitriangularIntegral_iff.mp hk') a' b' (Fin.succ_lt_succ_iff.mp hab)
      have hv_eq : QuotientGroup.mk (s := upperUnitriangularIntegral F (m + 1)) v = q := by
        rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr (by
          change v⁻¹ * u ∈ upperUnitriangularIntegral F (m + 1)
          rw [show v⁻¹ * u = (tailEmbed k')⁻¹ by simp [v]]
          exact (upperUnitriangularIntegral F (m + 1)).inv_mem hk'_int)
      let d := (tailEmbed q'.out)⁻¹ * v
      have hd_eq := eq_rowUnip_of_tailProj_eq_one (d := d) (by
        have hv' : tailProj v = q'.out := by simp [v, k', tailProj_tailEmbed]
        rw [show d = (tailEmbed q'.out)⁻¹ * v from rfl, map_mul, map_inv, tailProj_tailEmbed, hv',
          inv_mul_cancel])
      let w : Fin m → F ⧸ (𝒪[F] : Subring F).toAddSubgroup :=
        fun j ↦ QuotientAddGroup.mk ((d.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) 0 j.succ)
      refine ⟨(w, q'), ?_⟩; rw [← hv_eq]; apply QuotientGroup.eq.mpr
      have hdiff : (tailEmbed q'.out * rowUnip (fun j ↦ (w j).out))⁻¹ * v =
          rowUnip (fun j ↦ (d.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) 0 j.succ - (w j).out) := by
        rw [show (tailEmbed q'.out * rowUnip (fun j ↦ (w j).out))⁻¹ * v =
              (rowUnip (fun j ↦ (w j).out))⁻¹ * d by simp [d]; group]
        conv_lhs => rw [hd_eq]
        rw [inv_rowUnip_mul_rowUnip]; rfl
      rw [hdiff, rowUnip_mem_integral_iff]; intro j
      have hq'' : -((w j).out) + (d.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) 0 j.succ ∈
          (𝒪[F] : Subring F).toAddSubgroup := QuotientAddGroup.eq.mp (by
        change QuotientAddGroup.mk ((w j).out) =
          QuotientAddGroup.mk ((d.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) 0 j.succ)
        exact QuotientAddGroup.out_eq' (w j))
      simpa [neg_add_eq_sub] using hq''⟩

private lemma mul_mem_integral_entries {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {A B : GL (Fin n) F} (hA : ∀ r c : Fin n, (A : Matrix (Fin n) (Fin n) F) r c ∈ 𝒪[F])
    (hB : ∀ r c : Fin n, (B : Matrix (Fin n) (Fin n) F) r c ∈ 𝒪[F]) (r c : Fin n) :
    ((A * B : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) r c ∈ 𝒪[F] := by
  rw [Units.val_mul]
  exact (Matrix.GeneralLinearGroup.mem_integralMatrixSubring_iff.mp
    ((integralMatrixSubring F n).mul_mem
      (Matrix.GeneralLinearGroup.mem_integralMatrixSubring_iff.mpr hA)
      (Matrix.GeneralLinearGroup.mem_integralMatrixSubring_iff.mpr hB))) r c

private lemma cartanDiag_mul_unip_mem_integral_iff_right {F : Type*} [Field F] [ValuativeRel F]
    {n : ℕ} (π : Fˣ) (ν : Multiplicative (Fin n → ℤ))
    {u₁ u₂ : upperUnitriangularGroup (Fin n) F}
    (hmk : QuotientGroup.mk (s := upperUnitriangularIntegral F n) u₁ = QuotientGroup.mk u₂) :
    (∀ a b : Fin n, ((cartanDiag π ν * (u₁ : GL (Fin n) F) : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) a b ∈ 𝒪[F]) ↔
      (∀ a b : Fin n, ((cartanDiag π ν * (u₂ : GL (Fin n) F) : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) a b ∈ 𝒪[F]) := by
  have hkK := mem_upperUnitriangularIntegral_iff_mem_integralSubgroup.mp (QuotientGroup.eq.mp hmk)
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · rw [show (cartanDiag π ν * (u₂ : GL (Fin n) F) : GL (Fin n) F) = (cartanDiag π ν *
        (u₁ : GL (Fin n) F)) * ((u₁⁻¹ * u₂ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) by
      change _ = _ * ((u₁ : GL (Fin n) F)⁻¹ * (u₂ : GL (Fin n) F)); group]
    exact mul_mem_integral_entries h hkK.1 a b
  · rw [show (cartanDiag π ν * (u₁ : GL (Fin n) F) : GL (Fin n) F) = (cartanDiag π ν *
        (u₂ : GL (Fin n) F)) * (((u₁⁻¹ * u₂ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F))⁻¹
      by change _ = _ * ((u₁ : GL (Fin n) F)⁻¹ * (u₂ : GL (Fin n) F))⁻¹; group]
    exact mul_mem_integral_entries h hkK.2 a b

private lemma natCard_integral_cartanDiag_unip {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    (hν : ∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i) :
    Nat.card { ubar : upperUnitriangularGroup (Fin n) F ⧸ upperUnitriangularIntegral F n //
      ∀ a b : Fin n, ((cartanDiag π ν * (ubar.out : GL (Fin n) F) : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) a b ∈ 𝒪[F] } =
      Nat.card 𝓀[F] ^ (∑ i : Fin n, (n - 1 - i.1) * (Multiplicative.toAdd ν i).toNat) := by
  induction n with
  | zero =>
    -- Base case `n = 0`: the quotient is a singleton.
    have : Subsingleton (upperUnitriangularGroup (Fin 0) F ⧸ upperUnitriangularIntegral F 0) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ by rw [Subsingleton.elim x y]⟩
    have : Unique { ubar : upperUnitriangularGroup (Fin 0) F ⧸ upperUnitriangularIntegral F 0 //
      ∀ a b : Fin 0, ((cartanDiag π ν * (ubar.out : GL (Fin 0) F) : GL (Fin 0) F) :
        Matrix (Fin 0) (Fin 0) F) a b ∈ 𝒪[F] } :=
      ⟨⟨1, fun a _ ↦ a.elim0⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    simp
  | succ m ih =>
    -- Inductive step: factor `U_{m+1}(F) / U_{m+1}(𝒪[F])` via `unipQuotTailEquiv`.
    let ν' : Multiplicative (Fin m → ℤ) :=
      Multiplicative.ofAdd fun j : Fin m ↦ Multiplicative.toAdd ν j.succ
    have hν' : ∀ j : Fin m, 0 ≤ Multiplicative.toAdd ν' j := fun j ↦ hν j.succ
    let P_pair (p : (Fin m → F ⧸ (𝒪[F] : Subring F).toAddSubgroup) ×
        (upperUnitriangularGroup (Fin m) F ⧸ upperUnitriangularIntegral F m)) : Prop :=
      (∀ j : Fin m, (π : F) ^ (Multiplicative.toAdd ν 0).toNat * (p.1 j).out ∈ 𝒪[F]) ∧
        ∀ a' b' : Fin m, ((cartanDiag π ν' * (p.2.out : GL (Fin m) F) : GL (Fin m) F) :
          Matrix (Fin m) (Fin m) F) a' b' ∈ 𝒪[F]
    let e₁ := Equiv.subtypeEquiv (unipQuotTailEquiv F m).symm
      (p := fun ubar ↦ ∀ a b : Fin (m + 1), ((cartanDiag π ν *
        (ubar.out : GL (Fin (m + 1)) F) : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b ∈ 𝒪[F])
      (q := P_pair) fun ubar ↦ by
      let p := (unipQuotTailEquiv F m).symm ubar
      let rep := tailEmbed p.2.out * rowUnip (fun j ↦ (p.1 j).out)
      have hmk : QuotientGroup.mk (s := upperUnitriangularIntegral F (m + 1)) ubar.out =
          QuotientGroup.mk rep := by
        rw [QuotientGroup.out_eq', ← (unipQuotTailEquiv F m).apply_symm_apply ubar]; rfl
      rw [cartanDiag_mul_unip_mem_integral_iff_right π ν hmk]
      have hmat (a b : Fin (m + 1)) : ((cartanDiag π ν * (rep : GL (Fin (m + 1)) F) :
          GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b =
          (π : F) ^ Multiplicative.toAdd ν a * (rep.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b
        := by rw [Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul]
      have he := tailEmbed_mul_rowUnip_entries p.2.out (fun j ↦ (p.1 j).out)
      refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun a' b' ↦ ?_⟩, fun ⟨hw, hq'⟩ a b ↦ ?_⟩
      · have h0j := h 0 j.succ; rw [hmat, he.1 j] at h0j
        rwa [← zpow_natCast, Int.toNat_of_nonneg (hν 0)]
      · have hab := h a'.succ b'.succ; rw [hmat, he.2 a' b'] at hab
        simpa [Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul, ν'] using hab
      · rw [hmat]; induction a using Fin.cases with
        | zero => induction b using Fin.cases with
          | zero =>
            rw [TauCeti.UpperUnitriangularGroup.apply_diag rep 0, mul_one]
            exact (uniformizer_zpow_mem_integer_iff hπ _).mpr (hν 0)
          | succ b' => rw [he.1 b', ← Int.toNat_of_nonneg (hν 0), zpow_natCast]; exact hw b'
        | succ a' => induction b using Fin.cases with
          | zero =>
            have h0 : (rep.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a'.succ 0 = 0 :=
              (TauCeti.UpperUnitriangularGroup.isUpperTriangular rep) (Fin.succ_pos a')
            rw [h0, mul_zero]; exact zero_mem _
          | succ b' =>
            rw [he.2 a' b']
            simpa [Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul, ν'] using hq' a' b'
    let e₂ : { p // P_pair p } ≃
        (Fin m → { xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup //
          (π : F) ^ (Multiplicative.toAdd ν 0).toNat * xbar.out ∈ 𝒪[F] }) ×
        { q' : upperUnitriangularGroup (Fin m) F ⧸ upperUnitriangularIntegral F m //
          ∀ a' b' : Fin m, ((cartanDiag π ν' * (q'.out : GL (Fin m) F) : GL (Fin m) F) :
            Matrix (Fin m) (Fin m) F) a' b' ∈ 𝒪[F] } :=
      { toFun p := (fun j ↦ ⟨p.1.1 j, p.2.1 j⟩, ⟨p.1.2, p.2.2⟩)
        invFun t := ⟨(fun j ↦ (t.1 j).1, t.2.1), fun j ↦ (t.1 j).2, t.2.2⟩
        left_inv _ := rfl, right_inv _ := rfl }
    rw [Nat.card_congr (e₁.trans e₂), Nat.card_prod, Nat.card_fun,
      show Nat.card (Fin m) = m by rw [Nat.card_eq_fintype_card, Fintype.card_fin],
      natCard_quot_uniformizer_pow_mul_mem_integer hπ (Multiplicative.toAdd ν 0).toNat, ih ν' hν',
      ← pow_mul, ← pow_add]
    congr 1; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, add_tsub_cancel_right, Fin.val_succ, ν', toAdd_ofAdd]
    congr 1; exacts [mul_comm _ _, Finset.sum_congr rfl fun j _ ↦ by
      have hj : j.1 < m := j.isLt; rw [show m - 1 - j.1 = m - (j.1 + 1) by omega]]

private lemma mem_tamagawa_doubleCoset_iff {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) (g : GL (Fin n) F) :
    (∃ lam ∈ tamagawaDominantFinset n k, g ∈ DoubleCoset.doubleCoset
        (cartanDiag π lam.val : GL (Fin n) F) (integralSubgroup (Fin n) 𝒪[F])
        (integralSubgroup (Fin n) 𝒪[F])) ↔
      (∀ r c : Fin n, (g : Matrix (Fin n) (Fin n) F) r c ∈ 𝒪[F]) ∧
        (normalizedValuation F (Matrix.GeneralLinearGroup.det g)).toAdd = (k : ℤ) := by
  constructor
  · rintro ⟨lam, hlam, hg⟩; rw [mem_tamagawaDominantFinset_iff] at hlam
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    have hD (r c : Fin n) : ((cartanDiag π lam.val : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) r c ∈ 𝒪[F] := by
      rw [coe_cartanDiag, Matrix.diagonal_apply]; split_ifs with hrc
      · subst hrc; exact (uniformizer_zpow_mem_integer_iff hπ _).mpr (hlam.1 r)
      · exact zero_mem _
    refine ⟨fun r c ↦ mul_mem_integral_entries (mul_mem_integral_entries hk₁.1 hD) hk₂.1 r c, ?_⟩
    rw [MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul,
      normalizedValuation_det_mem_integral hk₁, normalizedValuation_det_mem_integral hk₂,
      one_mul, mul_one, det_cartanDiag, toAdd_normalizedValuation_uniformizer_zpow hπ, hlam.2]
  · rintro ⟨hg_int, hg_det⟩
    obtain ⟨lam, hlam⟩ := exists_cartan_decomp hπ g
    obtain ⟨k₁, hk₁, k₂, hk₂, hgeq⟩ := DoubleCoset.mem_doubleCoset.mp hlam
    have hlam_nn (i : Fin n) : 0 ≤ Multiplicative.toAdd lam.val i := by
      have hmem : ((cartanDiag π lam.val : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i ∈ 𝒪[F] :=
        by rw [show cartanDiag π lam.val = k₁⁻¹ * g * k₂⁻¹ by rw [hgeq]; group]
           exact mul_mem_integral_entries (mul_mem_integral_entries hk₁.2 hg_int) hk₂.2 i i
      rw [coe_cartanDiag, Matrix.diagonal_apply_eq] at hmem
      exact (uniformizer_zpow_mem_integer_iff hπ _).mp hmem
    have hsum : ∑ i : Fin n, Multiplicative.toAdd lam.val i = (k : ℤ) := by
      have hdet_eq : (normalizedValuation F (Matrix.GeneralLinearGroup.det g)).toAdd =
          (normalizedValuation F (Matrix.GeneralLinearGroup.det (cartanDiag π lam.val))).toAdd := by
        congr 1; rw [hgeq, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul,
          MonoidHom.map_mul, normalizedValuation_det_mem_integral hk₁,
          normalizedValuation_det_mem_integral hk₂, one_mul, mul_one]
      rw [det_cartanDiag, toAdd_normalizedValuation_uniformizer_zpow hπ] at hdet_eq
      exact hdet_eq.symm.trans hg_det
    exact ⟨lam, mem_tamagawaDominantFinset_iff.mpr ⟨hlam_nn, hsum⟩, hlam⟩

/-- **Tamagawa's Orbital Satake Coefficient Formula**: for all `n, k : ℕ` and any coweight `ν`,
the `ν`-coefficient of `satakeOrbitalMap F n (tamagawaHeckeOp F n π k)` is
`(sqrtResCardUnit F : ℂ) ^ (((n : ℤ) - 1) * (k : ℤ))` when `∀ i, 0 ≤ toAdd ν i` and
`∑ i, toAdd ν i = k`, and `0` otherwise. -/
theorem satakeOrbitalMap_tamagawaHeckeOp_coeff (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) (ν : Multiplicative (Fin n → ℤ)) :
    (satakeOrbitalMap F n (tamagawaHeckeOp F n π k)).coeff ν =
      if (∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i) ∧
          (∑ i : Fin n, Multiplicative.toAdd ν i = (k : ℤ))
      then (sqrtResCardUnit F : ℂ) ^ (((n : ℤ) - 1) * (k : ℤ)) else 0 := by
  classical
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  let Un := upperUnitriangularGroup (Fin n) F ⧸ upperUnitriangularIntegral F n
  -- Step 1: Expand `satakeOrbitalMap` as `modularHalfChar` times the summed orbital counts.
  have hsum_sat : (satakeOrbitalMap F n (tamagawaHeckeOp F n π k)).coeff ν =
      (modularHalfChar F n ν : ℂ) * ((∑ lam ∈ tamagawaDominantFinset n k,
        unipotentOrbitalCount F n π (cartanDiag π lam.val) ν : ℕ) : ℂ) := by
    rw [tamagawaHeckeOp_def, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun lam _ ↦ satakeOrbitalMap_coeff_eq_unipotentOrbitalSum F n hπ _ ν
  -- Step 2: Characterize membership of `π^ν u` in the union of `tamagawaDominantFinset n k`.
  let P (lam : HeckeCosetModule.DominantCoweight n) (ubar : Un) : Prop :=
    (cartanDiag π ν : GL (Fin n) F) * (ubar.out : GL (Fin n) F) ∈
      DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F) K₀ K₀
  have hex_iff (ubar : Un) : (∃ lam ∈ tamagawaDominantFinset n k, P lam ubar) ↔
      (∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i) ∧
        (∑ i : Fin n, Multiplicative.toAdd ν i = (k : ℤ)) ∧
        (∀ r c : Fin n, ((cartanDiag π ν * (ubar.out : GL (Fin n) F) : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) r c ∈ 𝒪[F]) := by
    dsimp [P]; rw [mem_tamagawa_doubleCoset_iff hπ k]
    have hdet : (normalizedValuation F (Matrix.GeneralLinearGroup.det
        (cartanDiag π ν * (ubar.out : GL (Fin n) F)))).toAdd =
        ∑ i : Fin n, Multiplicative.toAdd ν i := by
      rw [MonoidHom.map_mul, det_upperUnitriangular, mul_one, det_cartanDiag,
        toAdd_normalizedValuation_uniformizer_zpow hπ]
    refine ⟨fun ⟨hint, hdet_k⟩ ↦ ⟨fun i ↦ ?_, hdet ▸ hdet_k, hint⟩,
      fun ⟨_, hsum, hint⟩ ↦ ⟨hint, hdet ▸ hsum⟩⟩
    have hii := hint i i; rw [Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul,
      TauCeti.UpperUnitriangularGroup.apply_diag ubar.out i, mul_one] at hii
    exact (uniformizer_zpow_mem_integer_iff hπ _).mp hii
  -- Step 3: Collapse the disjoint Cartan sum to `natCard_integral_cartanDiag_unip`.
  have hcount : (∑ lam ∈ tamagawaDominantFinset n k,
        unipotentOrbitalCount F n π (cartanDiag π lam.val) ν) =
      if (∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i) ∧
          (∑ i : Fin n, Multiplicative.toAdd ν i = (k : ℤ))
      then Nat.card 𝓀[F] ^ (∑ i : Fin n, (n - 1 - i.1) * (Multiplicative.toAdd ν i).toNat)
      else 0 := by
    simp_rw [unipotentOrbitalCount_def]; split_ifs with hcond
    · have : ∀ lam, Finite { ubar : Un // P lam ubar } := fun lam ↦
        (unipotentCoset_finite π (cartanDiag π lam.val) ν).to_subtype
      let E := { ubar : Un // ∃ lam ∈ tamagawaDominantFinset n k, P lam ubar }
      have heq_sig : (Σ lam : tamagawaDominantFinset n k, { ubar : Un // P lam.1 ubar }) ≃ E :=
        { toFun p := ⟨p.2.1, p.1.1, p.1.2, p.2.2⟩
          invFun q := ⟨⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩,
            ⟨q.1, (Classical.choose_spec q.2).2⟩⟩
          left_inv := by
            rintro ⟨q, ⟨u, hu⟩⟩
            have hq : ∃ lam' ∈ tamagawaDominantFinset n k, P lam' u := ⟨q.1, q.2, hu⟩
            have hfst : (⟨Classical.choose hq, (Classical.choose_spec hq).1⟩ :
                tamagawaDominantFinset n k) = q := Subtype.ext <|
              (cartan_eq_iff hπ (μ := _) (lam := q.1)).mp
                ((DoubleCoset.doubleCoset_eq_of_mem (Classical.choose_spec hq).2).symm.trans
                  (DoubleCoset.doubleCoset_eq_of_mem hu))
            exact Sigma.ext hfst (by subst hfst; exact heq_of_eq (Subtype.ext rfl))
          right_inv _ := Subtype.ext rfl }
      change (∑ lam ∈ tamagawaDominantFinset n k, Nat.card { ubar : Un // P lam ubar }) = _
      rw [← Finset.sum_coe_sort (tamagawaDominantFinset n k), ← Nat.card_sigma,
        Nat.card_congr heq_sig, Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _)
          (q := fun ubar : Un ↦ ∀ r c : Fin n, ((cartanDiag π ν *
            (ubar.out : GL (Fin n) F) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) r c ∈ 𝒪[F])
          fun ubar ↦ by rw [hex_iff]; exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hcond.1, hcond.2, h⟩⟩),
        natCard_integral_cartanDiag_unip hπ ν hcond.1]
    · refine Finset.sum_eq_zero fun lam hlam ↦ ?_
      have : IsEmpty { ubar : Un // P lam ubar } := ⟨fun ubar ↦
        have h1 := (hex_iff ubar.1).mp ⟨lam, hlam, ubar.2⟩; hcond ⟨h1.1, h1.2.1⟩⟩
      exact Nat.card_of_isEmpty
  -- Step 4: Combine exponents of `sqrtResCardUnit F` from `modularHalfChar` and `Nat.card 𝓀[F]`.
  rw [hsum_sat, hcount]; split_ifs with hcond
  · rcases n with _ | m
    · simp [show (k : ℤ) = 0 by simpa using hcond.2.symm, modularHalfChar_apply]
    · rw [modularHalfChar_apply, Units.val_zpow_eq_zpow_val, Nat.cast_pow,
        ← sqrtResCardUnit_sq F, ← pow_mul, ← _root_.zpow_natCast,
        ← _root_.zpow_add₀ (sqrtResCardUnit F).ne_zero]
      congr 2
      have hsum_nat : ((2 * ∑ i : Fin (m + 1),
          (m + 1 - 1 - i.1) * (Multiplicative.toAdd ν i).toNat : ℕ) : ℤ) =
          ∑ i : Fin (m + 1),
            (2 * (((m + 1 : ℕ) : ℤ) - 1 - (i : ℤ))) * Multiplicative.toAdd ν i := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.1 ≤ m := Nat.le_of_lt_succ i.isLt
        rw [Int.toNat_of_nonneg (hcond.1 i),
          show ((m - i.1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 - (i : ℤ) by omega]
        push_cast; ring
      rw [hsum_nat, ← Finset.sum_add_distrib, show (∑ i : Fin (m + 1),
          ((2 * (i : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) * Multiplicative.toAdd ν i +
            (2 * (((m + 1 : ℕ) : ℤ) - 1 - (i : ℤ))) * Multiplicative.toAdd ν i)) =
          ∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℤ) - 1) * Multiplicative.toAdd ν i from
        Finset.sum_congr rfl fun i _ ↦ by ring, ← Finset.mul_sum, hcond.2]
  · rw [Nat.cast_zero, mul_zero]

end TamagawaOrbitalCount

section UnramifiedEulerFactor

open HeckeCosetModule (SatakeParameter wInvariantSubalgebra sphericalSatakeCharHom
  satakeParameterInvLPoly satakeInvLPoly wOrbitChar wOrbitAlgHom satakeCharHom
  perm_smul_multiplicative_apply)

private def natVecFinset (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.image (fun f : Fin n → Fin (k + 1) ↦ fun i ↦ (f i).1) Finset.univ).filter
    fun f ↦ ∑ i : Fin n, f i = k

private lemma mem_natVecFinset_iff {n k : ℕ} {f : Fin n → ℕ} :
    f ∈ natVecFinset n k ↔ ∑ i : Fin n, f i = k := by
  rw [natVecFinset, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨⟨fun i ↦ ⟨f i, Nat.lt_succ_of_le (by
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))⟩,
    Finset.mem_univ _, rfl⟩, hsum⟩⟩

private lemma coe_eulerPoly_powerSeries {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → R) :
    ((∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X) : R[X]) : PowerSeries R) =
      ∏ i : Fin n, (1 - PowerSeries.C (α i) * PowerSeries.X) := by
  change Polynomial.coeToPowerSeries.ringHom
    (∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

private lemma powerSeries_geom_mul_one_sub {R : Type*} [CommRing R] (a : R) :
    PowerSeries.mk (fun j ↦ a ^ j) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one R)
  simpa [PowerSeries.rescale_mk, PowerSeries.rescale_X] using h

private lemma powerSeries_completeSymm_mul_eulerPoly {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (α : Fin n → R),
      PowerSeries.mk (fun k ↦ ∑ a ∈ natVecFinset n k, ∏ i : Fin n, α i ^ a i) *
        (∏ i : Fin n, (1 - PowerSeries.C (α i) * PowerSeries.X)) = 1
  | 0, α => by
    have hmk : PowerSeries.mk (fun k ↦ ∑ a ∈ natVecFinset 0 k, ∏ i : Fin 0, α i ^ a i) = 1 := by
      ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]; rcases k with _ | k'
      · have h0 : natVecFinset 0 0 = {![]} := by
          ext a; rw [mem_natVecFinset_iff, Finset.mem_singleton]
          exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ ↦ rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h0, Finset.sum_singleton]; simp
      · have hk : natVecFinset 0 (k' + 1) = ∅ := by ext a; rw [mem_natVecFinset_iff]; simp
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k')), hk, Finset.sum_empty]
    rw [hmk, Fin.prod_univ_zero, mul_one]
  | m + 1, α => by
    let α' : Fin m → R := fun i ↦ α i.succ
    -- Step 1: Factor the complete homogeneous series into the `0`-th geometric factor and rank `m`.
    have hsplit : PowerSeries.mk
        (fun k ↦ ∑ a ∈ natVecFinset (m + 1) k, ∏ i : Fin (m + 1), α i ^ a i) =
        PowerSeries.mk (fun j ↦ α 0 ^ j) *
          PowerSeries.mk (fun r ↦ ∑ b ∈ natVecFinset m r, ∏ i : Fin m, α' i ^ b i) := by
      ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]; simp only [PowerSeries.coeff_mk]
      rw [show (∑ p ∈ Finset.antidiagonal k,
          α 0 ^ p.1 * ∑ b ∈ natVecFinset m p.2, ∏ i : Fin m, α' i ^ b i) =
          ∑ x ∈ (Finset.antidiagonal k).sigma (fun p ↦ natVecFinset m p.2),
            α 0 ^ x.1.1 * ∏ i : Fin m, α' i ^ x.2 i by
        rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _]
      refine (Finset.sum_bij (fun x _ ↦ Fin.cases x.1.1 x.2) ?_ ?_ ?_ ?_).symm
      · intro x hx; rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_natVecFinset_iff] at hx
        rw [mem_natVecFinset_iff, Fin.sum_univ_succ]; simpa [hx.2] using hx.1
      · rintro ⟨p₁, b₁⟩ hx₁ ⟨p₂, b₂⟩ hx₂ hEq
        have h0 : p₁.1 = p₂.1 := by simpa using congrFun hEq 0
        have hb : b₁ = b₂ := funext fun i ↦ by simpa using congrFun hEq i.succ
        have hm₁ := mem_natVecFinset_iff.mp (Finset.mem_sigma.mp hx₁).2
        have hm₂ := mem_natVecFinset_iff.mp (Finset.mem_sigma.mp hx₂).2
        have hp : p₁ = p₂ := Prod.ext h0 (by rw [← hm₁, ← hm₂, hb])
        subst hp hb; rfl
      · intro a ha; rw [mem_natVecFinset_iff, Fin.sum_univ_succ] at ha
        exact ⟨⟨(a 0, ∑ i : Fin m, a i.succ), fun i ↦ a i.succ⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr ha, mem_natVecFinset_iff.mpr rfl⟩,
          funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩
      · intro x _; rw [Fin.prod_univ_succ]; rfl
    -- Step 2: Cancel the `0`-th factor via `powerSeries_geom_mul_one_sub` and apply IH.
    rw [hsplit, Fin.prod_univ_succ, mul_assoc, mul_left_comm (PowerSeries.mk _),
      ← mul_assoc (PowerSeries.mk fun j ↦ α 0 ^ j), powerSeries_geom_mul_one_sub (α 0), one_mul]
    exact powerSeries_completeSymm_mul_eulerPoly α'

private lemma sphericalSatakeCharHom_tamagawaHeckeOp (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    sphericalSatakeCharHom (satakeTransformWeylInvariantLaurentIso F n) (SatakeParameter.mk χ)
        (tamagawaHeckeOp F n π k) =
      (sqrtResCardUnit F : ℂ) ^ (((n : ℤ) - 1) * (k : ℤ)) *
        ∑ a ∈ natVecFinset n k, ∏ i : Fin n, (χ (stdBasisCoweight n i) : ℂ) ^ a i := by
  classical
  rw [HeckeCosetModule.sphericalSatakeCharHom_apply, HeckeCosetModule.satakeCharHom_mk,
    HeckeCosetModule.wOrbitAlgHom_apply, coe_satakeTransformWeylInvariantLaurentIso_apply,
    MonoidAlgebra.lift_apply]
  let f : (Fin n → ℕ) → Multiplicative (Fin n → ℤ) := fun a ↦ Multiplicative.ofAdd fun i ↦ (a i : ℤ)
  have hinj : Function.Injective f := fun a₁ a₂ h ↦
    funext fun i ↦ Int.ofNat.inj (congrFun (congrArg Multiplicative.toAdd h) i)
  have hsupp : (satakeOrbitalMap F n (tamagawaHeckeOp F n π k)).coeff.support ⊆
      (natVecFinset n k).image f := by
    intro ν hν; rw [Finsupp.mem_support_iff] at hν
    change (satakeOrbitalMap F n (tamagawaHeckeOp F n π k)).coeff ν ≠ 0 at hν
    rw [satakeOrbitalMap_tamagawaHeckeOp_coeff F n hπ k ν] at hν
    have hcond : (∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i) ∧
        ∑ i : Fin n, Multiplicative.toAdd ν i = (k : ℤ) :=
      by_contra fun h ↦ hν (ite_eq_right_iff.mpr fun hc ↦ absurd hc h)
    refine Finset.mem_image.mpr ⟨fun i ↦ (Multiplicative.toAdd ν i).toNat,
      mem_natVecFinset_iff.mpr (Int.ofNat.inj <| by
        simpa using (Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hcond.1 i)).trans hcond.2),
      Multiplicative.toAdd.injective <| funext fun i ↦ Int.toNat_of_nonneg (hcond.1 i)⟩
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp),
    Finset.sum_image (g := f) (fun _ _ _ _ h ↦ hinj h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [mem_natVecFinset_iff] at ha
  have hcond : (∀ i : Fin n, 0 ≤ (a i : ℤ)) ∧ ∑ i : Fin n, (a i : ℤ) = (k : ℤ) :=
    ⟨fun _ ↦ Int.natCast_nonneg _, by exact_mod_cast ha⟩
  change (satakeOrbitalMap F n (tamagawaHeckeOp F n π k)).coeff (f a) •
    (((Units.coeHom ℂ).comp χ) (f a)) = _
  rw [satakeOrbitalMap_tamagawaHeckeOp_coeff F n hπ k, show Multiplicative.toAdd (f a) =
    fun i ↦ (a i : ℤ) from rfl, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), smul_eq_mul,
    MonoidHom.comp_apply, Units.coeHom_apply]
  congr 1
  rw [show f a = ∏ i : Fin n, stdBasisCoweight n i ^ a i from
    Multiplicative.toAdd.injective <| funext fun j ↦ by simp [f, toAdd_prod, Pi.single_apply],
    map_prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, Units.val_pow_eq_pow_val]

private noncomputable def detScaleChar (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : Multiplicative (Fin n → ℤ) →* ℂˣ where
  toFun ν := (sqrtResCardUnit F) ^ (((n : ℤ) - 1) * ∑ i : Fin n, Multiplicative.toAdd ν i)
  map_one' := by simp
  map_mul' _ _ := by
    simp only [toAdd_mul, Pi.add_apply, Finset.sum_add_distrib, mul_add, _root_.zpow_add]

private lemma wOrbitChar_detScaleChar (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    wOrbitChar w (detScaleChar F n) = detScaleChar F n := by
  refine MonoidHom.ext fun ν ↦ Units.ext ?_; rw [HeckeCosetModule.wOrbitChar_apply]
  change ((detScaleChar F n (w⁻¹ • ν) : ℂˣ) : ℂ) = ((detScaleChar F n ν : ℂˣ) : ℂ)
  simp only [detScaleChar, MonoidHom.coe_mk, OneHom.coe_mk, perm_smul_multiplicative_apply, inv_inv]
  rw [Equiv.sum_comp w]

/-- Twist of a `GL_n(F)` Satake parameter `χ ↦ χ · q^{(n-1)/2 · ∑ ν_i}` matching the unnormalized
Tamagawa Euler factor `∏_i (1 - q^{(n-1)/2} α_i X)`. -/
noncomputable def twistSatakeParam (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ)
    (s : SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ) :
    SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ :=
  SatakeParameter.mk (W := Equiv.Perm (Fin n))
    (Classical.choose (SatakeParameter.surjective_mk s) * detScaleChar F n)

/-- Evaluation of `twistSatakeParam` on `SatakeParameter.mk χ` at the `L`-polynomial level. -/
@[simp]
theorem satakeParameterInvLPoly_twistSatakeParam_mk (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    satakeParameterInvLPoly (W := Equiv.Perm (Fin n)) (μ := stdBasisCoweight n)
        (stdBasisCoweight_smul n)
        (twistSatakeParam F n (SatakeParameter.mk (W := Equiv.Perm (Fin n)) χ)) =
      ∏ i : Fin n, (1 - Polynomial.C (((sqrtResCardUnit F : ℂ) ^ ((n : ℤ) - 1)) *
        (χ (stdBasisCoweight n i) : ℂ)) * Polynomial.X) := by
  obtain ⟨w, hw⟩ := SatakeParameter.mk_eq_mk_iff.mp
    (Classical.choose_spec (SatakeParameter.surjective_mk
      (SatakeParameter.mk (W := Equiv.Perm (Fin n)) χ)))
  have htw : twistSatakeParam F n (SatakeParameter.mk (W := Equiv.Perm (Fin n)) χ) =
      SatakeParameter.mk (W := Equiv.Perm (Fin n)) (χ * detScaleChar F n) := by
    rw [twistSatakeParam, SatakeParameter.mk_eq_mk_iff]; refine ⟨w, MonoidHom.ext fun ν ↦ ?_⟩
    have h1 := DFunLike.congr_fun hw ν
    have h2 := DFunLike.congr_fun (wOrbitChar_detScaleChar F n w) ν
    simp only [HeckeCosetModule.wOrbitChar_apply, MonoidHom.mul_apply] at h1 h2 ⊢; rw [h1, h2]
  rw [htw, HeckeCosetModule.satakeParameterInvLPoly_mk, HeckeCosetModule.satakeInvLPoly_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsum : (∑ x : Fin n, Pi.single i (1 : ℤ) x) = 1 := by simp
  simp only [MonoidHom.mul_apply, detScaleChar, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_stdBasisCoweight, hsum, mul_one, Units.val_mul, Units.val_zpow_eq_zpow_val]
  rw [mul_comm (χ (stdBasisCoweight n i) : ℂ)]

/-- **Tamagawa Rational Generating Series & Unramified Degree-`n` Euler Factor**: the normalized
Tamagawa Hecke generating series multiplied by `satakeParameterInvLPoly` equals `1` in
`PowerSeries ℂ`. -/
theorem satakeParameter_unramifiedEulerFactor (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    (s : SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ) :
    let L_inv : PowerSeries ℂ :=
      ((satakeParameterInvLPoly (W := Equiv.Perm (Fin n)) (μ := stdBasisCoweight n)
        (stdBasisCoweight_smul n) s : ℂ[X]) : PowerSeries ℂ)
    PowerSeries.mk (fun k : ℕ ↦ ((sqrtResCardUnit F : ℂ) ^ (-(((n : ℤ) - 1) * (k : ℤ)))) *
        sphericalSatakeCharHom (satakeTransformWeylInvariantLaurentIso F n) s
          (tamagawaHeckeOp F n π k)) * L_inv = 1 := by
  induction s using SatakeParameter.ind with
  | h χ =>
    intro L_inv
    rw [show (fun k : ℕ ↦ ((sqrtResCardUnit F : ℂ) ^ (-(((n : ℤ) - 1) * (k : ℤ)))) *
        sphericalSatakeCharHom (satakeTransformWeylInvariantLaurentIso F n)
          (SatakeParameter.mk χ) (tamagawaHeckeOp F n π k)) =
        fun k : ℕ ↦ ∑ a ∈ natVecFinset n k, ∏ i : Fin n, (χ (stdBasisCoweight n i) : ℂ) ^ a i
      from funext fun k ↦ by
        rw [sphericalSatakeCharHom_tamagawaHeckeOp F n hπ k χ, ← mul_assoc,
          ← _root_.zpow_add₀ (sqrtResCardUnit F).ne_zero, neg_add_cancel, zpow_zero, one_mul]]
    dsimp [L_inv]; rw [HeckeCosetModule.satakeParameterInvLPoly_mk,
      HeckeCosetModule.satakeInvLPoly_def, coe_eulerPoly_powerSeries]
    exact powerSeries_completeSymm_mul_eulerPoly fun i ↦ (χ (stdBasisCoweight n i) : ℂ)

/-- **Unnormalized Tamagawa Generating Series & Shifted Euler Factor**: multiplying
`∑_{k ≥ 0} s(T_{n,k}) X^k` by the inverse `L`-polynomial of `twistSatakeParam F n s` equals
`1` in `PowerSeries ℂ`. -/
theorem satakeParameter_unramifiedEulerFactor_unnormalized (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    (s : SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ) :
    PowerSeries.mk (fun k : ℕ ↦
      sphericalSatakeCharHom (satakeTransformWeylInvariantLaurentIso F n) s
        (tamagawaHeckeOp F n π k)) *
      ((satakeParameterInvLPoly (W := Equiv.Perm (Fin n)) (μ := stdBasisCoweight n)
        (stdBasisCoweight_smul n) (twistSatakeParam F n s) : ℂ[X]) : PowerSeries ℂ) = 1 := by
  induction s using SatakeParameter.ind with
  | h χ =>
    rw [show (fun k : ℕ ↦ sphericalSatakeCharHom (satakeTransformWeylInvariantLaurentIso F n)
        (SatakeParameter.mk χ) (tamagawaHeckeOp F n π k)) =
        fun k : ℕ ↦ ∑ a ∈ natVecFinset n k, ∏ i : Fin n,
          (((sqrtResCardUnit F : ℂ) ^ ((n : ℤ) - 1)) * (χ (stdBasisCoweight n i) : ℂ)) ^ a i
      from funext fun k ↦ by
        rw [sphericalSatakeCharHom_tamagawaHeckeOp F n hπ k χ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [mem_natVecFinset_iff] at ha
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ha,
          ← _root_.zpow_natCast, ← _root_.zpow_mul],
      satakeParameterInvLPoly_twistSatakeParam_mk, coe_eulerPoly_powerSeries]
    exact powerSeries_completeSymm_mul_eulerPoly
      fun i ↦ ((sqrtResCardUnit F : ℂ) ^ ((n : ℤ) - 1)) * (χ (stdBasisCoweight n i) : ℂ)

/-- Explicit character-level unnormalized Tamagawa Euler factor:
`(∑_{k ≥ 0} χ(S(T_{n,k})) X^k) * ∏ i, (1 - q^{(n-1)/2} α_i X) = 1`. -/
theorem satakeParameter_unramifiedEulerFactor_char_unnormalized (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    PowerSeries.mk (fun k : ℕ ↦
      sphericalSatakeCharHom (satakeTransformWeylInvariantLaurentIso F n)
        (SatakeParameter.mk (W := Equiv.Perm (Fin n)) χ) (tamagawaHeckeOp F n π k)) *
      ((∏ i : Fin n, (1 - Polynomial.C (((sqrtResCardUnit F : ℂ) ^ ((n : ℤ) - 1)) *
        (χ (stdBasisCoweight n i) : ℂ)) * Polynomial.X) : ℂ[X]) : PowerSeries ℂ) = 1 := by
  simpa [satakeParameterInvLPoly_twistSatakeParam_mk] using
    satakeParameter_unramifiedEulerFactor_unnormalized F n hπ
      (SatakeParameter.mk (W := Equiv.Perm (Fin n)) χ)

end UnramifiedEulerFactor

section PadicWitnesses

open HeckeCosetModule (SatakeParameter wInvariantSubalgebra sphericalSatakeCharHom
  satakeParameterInvLPoly)

private lemma padic_two_tamagawaHeckeOp_one_eq :
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    ((satakeTransformWeylInvariantLaurentIso ℚ_[2] 2 (tamagawaHeckeOp ℚ_[2] 2 π₂ 1) :
        wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ (Multiplicative (Fin 2 → ℤ))) :
      MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) =
      (sqrtResCardUnit ℚ_[2] : ℂ) •
        (MonoidAlgebra.single (stdBasisCoweight 2 0) 1 +
          MonoidAlgebra.single (stdBasisCoweight 2 1) 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  have hne01 : stdBasisCoweight 2 0 ≠ stdBasisCoweight 2 1 := fun h ↦ by
    have h0 := congrFun (congrArg Multiplicative.toAdd h) 0; simp at h0
  change ((satakeTransformWeylInvariantLaurentIso ℚ_[2] 2 (tamagawaHeckeOp ℚ_[2] 2 π₂ 1) :
      wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ (Multiplicative (Fin 2 → ℤ))) :
    MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) = _
  rw [coe_satakeTransformWeylInvariantLaurentIso_apply]; ext ν
  rw [satakeOrbitalMap_tamagawaHeckeOp_coeff ℚ_[2] 2 hπ₂ 1 ν, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply, Nat.cast_one]
  have hiff : ((∀ i : Fin 2, 0 ≤ Multiplicative.toAdd ν i) ∧
        ∑ i : Fin 2, Multiplicative.toAdd ν i = (1 : ℤ)) ↔
      (ν = stdBasisCoweight 2 0 ∨ ν = stdBasisCoweight 2 1) := by
    rw [Fin.sum_univ_two]; refine ⟨fun ⟨hnn, hsum⟩ ↦ ?_, fun h ↦ ?_⟩
    · have h0 := hnn 0; have h1 := hnn 1
      rcases (by omega : (Multiplicative.toAdd ν 0 = 1 ∧ Multiplicative.toAdd ν 1 = 0) ∨
          (Multiplicative.toAdd ν 0 = 0 ∧ Multiplicative.toAdd ν 1 = 1)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha, hb]
      · right; apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha, hb]
    · rcases h with rfl | rfl <;> exact ⟨fun i ↦ by fin_cases i <;> simp, by simp⟩
  by_cases h0 : stdBasisCoweight 2 0 = ν <;> by_cases h1 : stdBasisCoweight 2 1 = ν
  · exact absurd (h0.trans h1.symm) hne01
  · subst h0; simp [hne01.symm]
  · subst h1; simp [h0]
  · have hnot : ¬ ((∀ i : Fin 2, 0 ≤ Multiplicative.toAdd ν i) ∧
        ∑ i : Fin 2, Multiplicative.toAdd ν i = (1 : ℤ)) := fun h ↦
      (hiff.mp h).elim (fun e ↦ h0 e.symm) (fun e ↦ h1 e.symm)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), add_zero, mul_zero]

-- Concrete `ℚ_[2]` non-vacuity check for `n = 2`: `satakeTransformWeylInvariantLaurentIso ℚ_[2] 2`
-- maps `tamagawaHeckeOp ℚ_[2] 2 π₂ 1` to `√2 · (X_0 + X_1)`.
example :
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    ((satakeTransformWeylInvariantLaurentIso ℚ_[2] 2 (tamagawaHeckeOp ℚ_[2] 2 π₂ 1) :
        wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ (Multiplicative (Fin 2 → ℤ))) :
      MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) =
      (sqrtResCardUnit ℚ_[2] : ℂ) •
        (MonoidAlgebra.single (stdBasisCoweight 2 0) 1 +
          MonoidAlgebra.single (stdBasisCoweight 2 1) 1) ∧
      (sqrtResCardUnit ℚ_[2] : ℂ) ^ 2 = 2 ∧
      satakeTransformWeylInvariantLaurentIso ℚ_[2] 2 (tamagawaHeckeOp ℚ_[2] 2 π₂ 1) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne01 : stdBasisCoweight 2 0 ≠ stdBasisCoweight 2 1 := fun h ↦ by
    have h0 := congrFun (congrArg Multiplicative.toAdd h) 0; simp at h0
  refine ⟨padic_two_tamagawaHeckeOp_one_eq,
    by rw [sqrtResCardUnit_sq, Padic.natCard_residueField]; norm_num, fun hzero ↦ ?_⟩
  have hcoeff := congrArg (fun p : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ)) ↦
    p.coeff (stdBasisCoweight 2 0))
    (padic_two_tamagawaHeckeOp_one_eq.symm.trans (congrArg Subtype.val hzero))
  simp [hne01] at hcoeff

-- Concrete `ℚ_[2]` Euler-factor non-vacuity check for `n = 2` with Satake parameter `(2, 3)` and
-- degree-`2` inverse Euler polynomial `(1 - 2 X)(1 - 3 X)`.
example :
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    ∃ s : SatakeParameter (Equiv.Perm (Fin 2)) (Multiplicative (Fin 2 → ℤ)) ℂ,
      satakeParameterInvLPoly (W := Equiv.Perm (Fin 2)) (μ := stdBasisCoweight 2)
          (stdBasisCoweight_smul 2) s =
        (1 - Polynomial.C (2 : ℂ) * Polynomial.X) * (1 - Polynomial.C (3 : ℂ) * Polynomial.X) ∧
      (satakeParameterInvLPoly (W := Equiv.Perm (Fin 2)) (μ := stdBasisCoweight 2)
          (stdBasisCoweight_smul 2) s).natDegree = 2 ∧
      sphericalSatakeCharHom (satakeTransformWeylInvariantLaurentIso ℚ_[2] 2) s
          (tamagawaHeckeOp ℚ_[2] 2 π₂ 1) = 5 * (sqrtResCardUnit ℚ_[2] : ℂ) ∧
      PowerSeries.mk (fun k : ℕ ↦ ((sqrtResCardUnit ℚ_[2] : ℂ) ^ (-(((2 : ℤ) - 1) * (k : ℤ)))) *
          sphericalSatakeCharHom (satakeTransformWeylInvariantLaurentIso ℚ_[2] 2) s
            (tamagawaHeckeOp ℚ_[2] 2 π₂ k)) *
        (((1 - Polynomial.C (2 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (3 : ℂ) * Polynomial.X) : ℂ[X]) : PowerSeries ℂ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let u2 : ℂˣ := Units.mk0 2 (by norm_num)
  let u3 : ℂˣ := Units.mk0 3 (by norm_num)
  let χ : Multiplicative (Fin 2 → ℤ) →* ℂˣ :=
    { toFun ν := u2 ^ (Multiplicative.toAdd ν 0) * u3 ^ (Multiplicative.toAdd ν 1)
      map_one' := by simp
      map_mul' _ _ := by
        simp only [toAdd_mul, Pi.add_apply, _root_.zpow_add]; rw [mul_mul_mul_comm] }
  let s := SatakeParameter.mk (W := Equiv.Perm (Fin 2)) χ
  have hpoly : satakeParameterInvLPoly (W := Equiv.Perm (Fin 2)) (μ := stdBasisCoweight 2)
      (stdBasisCoweight_smul 2) s =
      (1 - Polynomial.C (2 : ℂ) * Polynomial.X) * (1 - Polynomial.C (3 : ℂ) * Polynomial.X) := by
    rw [HeckeCosetModule.satakeParameterInvLPoly_mk, HeckeCosetModule.satakeInvLPoly_def,
      Fin.prod_univ_two]
    simp [χ, u2, u3]
  refine ⟨s, hpoly, by rw [hpoly]; compute_degree!, ?_, ?_⟩
  · rw [HeckeCosetModule.sphericalSatakeCharHom_apply, HeckeCosetModule.satakeCharHom_mk,
      HeckeCosetModule.wOrbitAlgHom_apply, padic_two_tamagawaHeckeOp_one_eq,
      map_smul, map_add, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
    simp only [MonoidHom.comp_apply, Units.coeHom_apply, χ, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_stdBasisCoweight, Pi.single_eq_same, Fin.isValue, ne_eq, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, not_false_eq_true, Pi.single_eq_of_ne, zpow_one, zpow_zero, mul_one,
      one_mul, Fin.zero_eq_one_iff, u2, u3, Units.val_mk0, smul_eq_mul]
    ring
  · have heuler := satakeParameter_unramifiedEulerFactor ℚ_[2] 2 hπ₂ s; rwa [hpoly] at heuler

end PadicWitnesses

end PaperLib.NumberTheory.Langlands
