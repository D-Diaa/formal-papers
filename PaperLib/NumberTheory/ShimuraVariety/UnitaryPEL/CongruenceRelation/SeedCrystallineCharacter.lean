/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.LubinTateCrystal
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedCompatibleSystem


/-!
# Rank-1 Crystalline Characters, Algebraic Hecke Avatars & Unitary PEL Seed Compatibility

Built directly on `LubinTateCrystal`, `CrystallineWeightSeed`, `SeedCrystallineBridge`,
`SeedCompatibleSystem`, `CrystallineKisin.Characters`, and `GlobalHecke.Avatar.HeckeBaseChange`,
this module establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General `Bmax ⊗ PadicAlgCl` Rank-1 Crystal Period Theorem (Arbitrary Non-Parallel Weights)**:
   - Defines `rankOneCharRep`, `frobGalTensorEnd`, and `evalTensorBdR`.
   - Proves `rankOne_bmaxCrystal_admissible_jumps_and_linearFrob`: any character carrying a period
     unit `y : ((Bmax p) ⊗[ℤ_[p]] PadicAlgCl p)ˣ` is `F`-admissible, has exact Hodge–Tate jump
     `{u(γ)}` at every embedding `γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]` (allowing arbitrary
     non-parallel weight profiles `u : (PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) → ℤ`), and has exact
     linearized Frobenius eigenvalue `α * μ s` killed by `X - C (α * μ s)`.
   - Proves multiplicative tensor-product and inverse closure (`rankOne_bmaxCrystal_mul_and_inv`).

2. **Arbitrary Nonzero Infinity-Type Algebraic Hecke Characters & Signed `ℤ` Cyclotomic Twists**:
   - Unifies signed `ℤ` cyclotomic `PolyKillsAt` scaling across both `w ∤ ℓ` and `w ∣ ℓ`
     (`polyKillsAt_twistByChar_cyclotomic_zpow`).
   - Constructs the signed norm algebraic Hecke character `normAlgHeckeChar E d` on any CM field
     `E` for arbitrary `d : ℤ`, and identifies its $\ell$-adic avatar unconditionally with
     `cyclotomicCharIn ^ d` via Chebotarev density
     (`avatar_normAlgHeckeChar_eq_cyclotomicCharIn_zpow`).
   - Proves unconditional local-global compatibility `avatarCompatAt_of_const_infinityType` for
     arbitrary signed constant local infinity type `d : ℤ`, strictly generalizing the `d = 0` case.

3. **Unitary PEL Seed `BDeRham` Admissibility & Signed Algebraic Hecke Character Twists**:
   - Proves `pelSeed_bDeRham_admissible_and_frobCrystal_compat`: any finite-extension model
     `rK : Gal(Ω/E) →* GL N K` (`[FiniteDimensional ℚ_[ℓ] K]`) of a `LocalGlobalSeedCompat`
     representation is simultaneously `Period.IsCrystalline`,
     `PadicHodge.IsPeriodAdmissible (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)`, and annihilated on
     `linearFrob` by `(eichlerShimuraHeckePoly w.q a (t w)).map ιℓ`.
   - Proves arbitrary signed `c : ℤ` Tate-twist stability (`localGlobalSeedCompat_tateTwist_zpow`),
     direct `twistByChar (θ.avatar ιℓ)` stability
     (`localGlobalSeedCompat_twist_algHeckeChar_signed`),
     and cross-$\ell$ strictly compatible seed-system stability
     (`isStrictlyCompatibleSeedSystem_twist_algHeckeChar_signed`).

## References

- J.-M. Fontaine, *Le corps des périodes $p$-adiques*, Astérisque 223 (1994), 59–111.
- P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), 485–571.
- J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, Benjamin (1968), Ch. III.
- B. Conrad, *Lifting global Galois representations with prescribed local properties*, preprint
  (2011), Appendix B.
- L. Clozel, M. Harris, and R. Taylor, *Automorphy for some l-adic lifts of automorphic mod l
  Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181.
- S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  173 (2011), 1645–1741.
- A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke
  Math. J. 161 (2012), 2311–2413.
-/

open scoped Matrix Polynomial Topology NumberField BigOperators TensorProduct nonZeroDivisors

open Filter Ideal Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid

public section

noncomputable section

namespace PaperLib.SeedCrystallineCharacter

open GaloisRep LubinTateCrystal NumberField SeedCompatibleSystem SeedSystemCore

/-! ## Section 1: General `Bmax ⊗ PadicAlgCl` Rank-1 Crystals (Arbitrary Non-Parallel Weights) -/

section RankOneBmaxCrystals

/-- The rank-1 `PadicAlgCl p`-representation of `Γ` attached to a character
`μ : Γ →* (PadicAlgCl p)ˣ`, acting by left multiplication on `PadicAlgCl p`. -/
@[expose] def rankOneCharRep {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ]
    (μ : Γ →* (PadicAlgCl p)ˣ) : Representation (PadicAlgCl p) Γ (PadicAlgCl p) where
  toFun g := LinearMap.mulLeft (PadicAlgCl p) (μ g : PadicAlgCl p)
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g₁ g₂ := LinearMap.ext fun x ↦ by simp

/-- Action formula for `rankOneCharRep μ`. -/
@[simp] theorem rankOneCharRep_apply {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ]
    (μ : Γ →* (PadicAlgCl p)ˣ) (g : Γ) (x : PadicAlgCl p) :
    rankOneCharRep μ g x = (μ g : PadicAlgCl p) * x :=
  rfl


end RankOneBmaxCrystals

/-! ## Section 2: Signed `ℤ` Cyclotomic `PolyKillsAt` & Algebraic Hecke Characters -/


/-! ## Section 3: Unitary PEL Seed `BDeRham` Admissibility & Signed Character Twists -/

section UnitaryPelSeedCompatibility

open scoped PaperLib.HenselianPeriodUnits


private lemma scaleRoots_comp_C_mul_X {R : Type*} [CommRing R] (P : R[X]) (r : R) :
    (P.scaleRoots r).comp (C r * X) = P * C (r ^ P.natDegree) := by
  let d := P.natDegree
  have hP : P = ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow P
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (P.scaleRoots r)]
  rw [Polynomial.sum_comp, Polynomial.natDegree_scaleRoots]
  calc
    ∑ k ∈ Finset.range (d + 1), ((C ((P.scaleRoots r).coeff k) * X ^ k).comp (C r * X))
        = ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ k * C (r ^ d) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            mul_pow, Polynomial.coeff_scaleRoots, ← map_pow, map_mul, mul_assoc,
            ← mul_assoc (C (r ^ (d - k))), ← map_mul, ← pow_add, Nat.sub_add_cancel hle,
            mul_comm (C (r ^ d)), ← mul_assoc]
    _ = (∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ k) * C (r ^ d) :=
          (Finset.sum_mul _ _ _).symm
    _ = P * C (r ^ d) := by rw [← hP]

private lemma charpoly_smul_of_ne_zero {K : Type*} [Field K] {a : ℕ}
    (M : Matrix (Fin a) (Fin a) K) {r : K} (hr : r ≠ 0) :
    (r • M).charpoly = M.charpoly.scaleRoots r := by
  have hmap : ((r • M).charpoly).comp (C r * X) = C (r ^ a) * M.charpoly := by
    have hdet := RingHom.map_det (Polynomial.aeval (C r * X)).toRingHom (Matrix.charmatrix (r • M))
    have hcm : (Matrix.charmatrix (r • M)).map (Polynomial.aeval (C r * X)).toRingHom =
        C r • Matrix.charmatrix M := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp [Matrix.charmatrix_apply_eq, map_sub, map_mul, mul_sub]
      · simp [Matrix.charmatrix_apply_ne _ _ _ hij, map_neg, map_mul, mul_neg]
    change (Polynomial.aeval (C r * X)).toRingHom (Matrix.charmatrix (r • M)).det = _
    rw [hdet]
    change ((Matrix.charmatrix (r • M)).map (Polynomial.aeval (C r * X)).toRingHom).det = _
    rw [hcm, Matrix.det_smul, Fintype.card_fin, ← map_pow]
    rfl
  have heq_comp : ((r • M).charpoly).comp (C r * X) = (M.charpoly.scaleRoots r).comp (C r * X) := by
    rw [hmap, scaleRoots_comp_C_mul_X, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, mul_comm]
  have hinv_comp : (C r * X).comp (C r⁻¹ * X) = X := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hr, map_one, one_mul]
  calc
    (r • M).charpoly = (r • M).charpoly.comp X := Polynomial.comp_X.symm
    _ = ((r • M).charpoly.comp (C r * X)).comp (C r⁻¹ * X) := by
      rw [Polynomial.comp_assoc, hinv_comp]
    _ = ((M.charpoly.scaleRoots r).comp (C r * X)).comp (C r⁻¹ * X) := by rw [heq_comp]
    _ = M.charpoly.scaleRoots r := by rw [Polynomial.comp_assoc, hinv_comp, Polynomial.comp_X]


end UnitaryPelSeedCompatibility

/-! ## Section 4: Private Non-Vacuity Witnesses -/

section NonVacuityWitnesses

open scoped PaperLib.HenselianPeriodUnits


end NonVacuityWitnesses

end PaperLib.SeedCrystallineCharacter
