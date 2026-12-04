/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.SatakeWeylInvariance
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.MinusculeDoubleCosets
public import Mathlib.RingTheory.FiniteType

import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# The Satake Isomorphism, Commutativity, and Finite Type for `GL_n(F)`

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, uniformizer `π`, and residue
field cardinality `q = Nat.card 𝓀[F]`, this module assembles the full Satake isomorphism for both
the combinatorial spherical Hecke algebra and the Haar-convolution spherical Hecke algebra of
`GL_n(F)`:

* **Satake algebra isomorphisms and commutativity**:
  `glHeckeSatakeAlgEquiv` and `sphericalHeckeConvSatakeAlgEquiv` identify
  `𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ` and
  `SphericalHeckeConv F n` with the Weyl-invariant Laurent polynomial subalgebra
  `HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ))`,
  compatible with `haarSatakeTransform`
  (`coe_sphericalHeckeConvSatakeAlgEquiv_eq_haarSatakeTransform`) and yielding commutativity
  (`heckeRing_gl_mul_comm`, `sphericalHeckeConv_mul_comm`).
* **Unconditional triangularity and minuscule formulas**:
  `satakeTransform_cartanBasis_expansion` and `sphericalHeckeConvSatake_cartan_expansion` give
  unconditional dominance-order triangularity; `satakeTransform_minusculeHecke_eq_orbitSum`,
  `satakeTransform_minusculeHecke_eq_esymm`, and `sphericalHeckeConvSatake_minuscule_eq_esymm`
  evaluate the minuscule Hecke operators `T_k` unconditionally.
* **Symmetric Laurent localization and finite generation**:
  `detLaurentElem`, `detLaurentElemInv`, `detLaurentElem_pow_mul_mem_range_symmPolyToWInvariant`,
  and `wInvariantSubalgebra_eq_adjoin_esymm_detInv` express `R[ℤ^n]^{S_n}` as the localization
  `R[e_1, ..., e_n][e_n^{-1}]`, establishing `Algebra.FiniteType` for `wInvariantSubalgebra`,
  the combinatorial spherical Hecke algebra (`finiteType_glHeckeRing`), and `SphericalHeckeConv`
  (`finiteType_sphericalHeckeConv`).
* **Universal `GL_3(ℚ_[p])` formulas**: `gl3_padic_satake_formulas` establishes
  unconditional minuscule evaluations, Haar-Satake compatibility, commutativity, and finite
  generation over `ℚ_[p]` for every prime `p`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* B. Gross, *On the Satake isomorphism*, Galois Representations in Arithmetic Algebraic Geometry,
  LMS Lecture Notes 254 (1998), 223–237.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup (integralSubgroup exists_iwasawa_upper coweightHom
  integralSubgroup_le_ker_coweightHom cartanDiag cartanBasis minusculeHeckeElem)
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Satake Isomorphism and Commutativity for `GL_n(F)` -/

section SatakeIsomorphism

/-- **Combinatorial Satake isomorphism for `GL_n(F)`**: for every `n : ℕ`, the combinatorial
Satake transform induces a `ℂ`-algebra isomorphism from
`𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ` onto
`HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ))`. -/
noncomputable def glHeckeSatakeAlgEquiv (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ ≃ₐ[ℂ]
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) :=
  let π : Fˣ := (TauCeti.exists_isUniformizer (K := F)).choose
  have hπ : TauCeti.IsUniformizer (K := F) π :=
    (TauCeti.exists_isUniformizer (K := F)).choose_spec
  let : PartialOrder (HeckeCosetModule.dominantCoweightSet n) :=
    HeckeCosetModule.dominancePartialOrder n
  HeckeCosetModule.satakeAlgEquiv (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
    (glSatakeTransform_mem_wInvariantSubalgebra (F := F) (n := n))
    (cartanBasis (F := F) n ℂ hπ)
    (HeckeCosetModule.existsUnique_perm_smul_eq_of_dominantSet n)
    (HeckeCosetModule.finite_dominantCoweightSet_le (n := n))
    (Matrix.GeneralLinearGroup.isUnit_satakeTransform_coeff_self (F := F) (R := ℂ)
      (fun _ hm ↦ Ne.isUnit (Nat.cast_ne_zero.mpr hm.ne')) hπ (modularHalfChar F n))
    (Matrix.GeneralLinearGroup.satakeTransform_coeff_mem_le (F := F) (R := ℂ) hπ
      (modularHalfChar F n))

/-- Coercion of `glHeckeSatakeAlgEquiv` to `MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))`. -/
@[simp, grind =]
theorem coe_glHeckeSatakeAlgEquiv_apply {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (f : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    ((glHeckeSatakeAlgEquiv F n f :
        HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
          (Multiplicative (Fin n → ℤ))) : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) =
      HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n) f := by
  dsimp only [glHeckeSatakeAlgEquiv]
  rw [HeckeCosetModule.coe_satakeAlgEquiv_apply]

/-- **Haar-convolution Satake isomorphism for `GL_n(F)`**: for every `n : ℕ`, composing
`(sphericalHeckeConvAlgEquiv F n).symm` with `glHeckeSatakeAlgEquiv F n` gives a `ℂ`-algebra
isomorphism `SphericalHeckeConv F n ≃ₐ[ℂ] wInvariantSubalgebra`. -/
noncomputable def sphericalHeckeConvSatakeAlgEquiv (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    SphericalHeckeConv F n ≃ₐ[ℂ]
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) :=
  (sphericalHeckeConvAlgEquiv F n).symm.trans (glHeckeSatakeAlgEquiv F n)

/-- Coercion of `sphericalHeckeConvSatakeAlgEquiv` to `MonoidAlgebra ℂ`. -/
@[simp, grind =]
theorem coe_sphericalHeckeConvSatakeAlgEquiv_apply {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (f : SphericalHeckeConv F n) :
    ((sphericalHeckeConvSatakeAlgEquiv F n f :
        HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
          (Multiplicative (Fin n → ℤ))) : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) =
      HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        ((sphericalHeckeConvAlgEquiv F n).symm f) := by
  dsimp only [sphericalHeckeConvSatakeAlgEquiv, AlgEquiv.trans_apply]
  rw [coe_glHeckeSatakeAlgEquiv_apply]

/-- Across `MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))`, `sphericalHeckeConvSatakeAlgEquiv`
agrees with `haarSatakeTransform hπ` for every uniformizer `π`. -/
theorem coe_sphericalHeckeConvSatakeAlgEquiv_eq_haarSatakeTransform {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (f : SphericalHeckeConv F n) :
    (sphericalHeckeConvSatakeAlgEquiv F n f : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) =
      haarSatakeTransform hπ f := by
  rw [coe_sphericalHeckeConvSatakeAlgEquiv_apply, haarSatakeTransform_eq_satakeTransform hπ f]

/-- **Commutativity of the combinatorial spherical Hecke algebra** of `GL_n(F)`. -/
theorem heckeRing_gl_mul_comm {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    (f₁ f₂ : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    f₁ * f₂ = f₂ * f₁ :=
  (glHeckeSatakeAlgEquiv F n).injective (by rw [map_mul, map_mul, mul_comm])

/-- **Commutativity of the Haar-convolution spherical Hecke algebra** `SphericalHeckeConv F n`. -/
theorem sphericalHeckeConv_mul_comm {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (f₁ f₂ : SphericalHeckeConv F n) :
    f₁ * f₂ = f₂ * f₁ :=
  (sphericalHeckeConvSatakeAlgEquiv F n).injective (by rw [map_mul, map_mul, mul_comm])

end SatakeIsomorphism

/-! ### 2. Unconditional Dominance Triangularity and Minuscule Formulas -/

section TriangularityAndMinuscule

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Unconditional dominance-order triangularity expansion** of `satakeTransform` on
`[K₀ π^λ K₀]` in the `S_n`-orbit-sum basis, with leading coefficient `(√q)^{⟨2ρ, λ⟩}`. -/
theorem satakeTransform_cartanBasis_expansion {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight n) :
    let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
    let Tlam : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ :=
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
          ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1
    S Tlam =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (twoRhoPairing lam.val)) •
        (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ lam.val :
          MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) +
      ∑ μ ∈ ((HeckeCosetModule.finite_dominantCoweight_le lam).subset
          (show {μ : HeckeCosetModule.DominantCoweight n | μ < lam} ⊆ _ from by
            intro μ h; rw [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h)).toFinset,
        ((S Tlam).coeff μ.val) •
          (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ μ.val :
            MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) :=
  satakeTransform_cartanBasis_expansion_of_wInvariant hπ lam
    (glSatakeTransform_mem_wInvariantSubalgebra _)

/-- **Unconditional dominance-order triangularity expansion** of
`sphericalHeckeConvSatakeAlgEquiv` on the Cartan double-coset indicator `1_{K₀ π^λ K₀}`. -/
theorem sphericalHeckeConvSatake_cartan_expansion {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight n) :
    let flam := SphericalHeckeConv.doubleCosetIndicator F n
      (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩)
    let p : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ)) :=
      sphericalHeckeConvSatakeAlgEquiv F n flam
    p =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (twoRhoPairing lam.val)) •
        (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ lam.val :
          MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) +
      ∑ μ ∈ ((HeckeCosetModule.finite_dominantCoweight_le lam).subset
          (show {μ : HeckeCosetModule.DominantCoweight n | μ < lam} ⊆ _ from by
            intro μ h; rw [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h)).toFinset,
        (p.coeff μ.val) •
          (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ μ.val :
            MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) := by
  dsimp only
  rw [coe_sphericalHeckeConvSatakeAlgEquiv_eq_haarSatakeTransform hπ,
    haarSatakeTransform_doubleCosetIndicator]
  exact satakeTransform_cartanBasis_expansion hπ lam

/-- **Unconditional orbit-sum formula for minuscule Hecke operators**: for `k ≤ n`,
`satakeTransform` maps `T_k = [K₀ π^{ω_k} K₀]` to `(√q)^{k(n - k)} · orbitSum ω_k`. -/
theorem satakeTransform_minusculeHecke_eq_orbitSum {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (minusculeHeckeElem F ℂ (n := n) π k) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (k * (n - k))) •
        (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ
          (minusculeDominantCoweight n k).val :
          MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) :=
  satakeTransform_minusculeHecke_of_wInvariant hπ hk
    (glSatakeTransform_mem_wInvariantSubalgebra _)

/-- **Unconditional elementary-symmetric formula for minuscule Hecke operators**: for `k ≤ n`,
`satakeTransform` maps `T_k` to `(√q)^{k(n - k)} · e_k(X)`. -/
theorem satakeTransform_minusculeHecke_eq_esymm {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (minusculeHeckeElem F ℂ (n := n) π k) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (k * (n - k))) •
        laurentOfMvPoly n ℂ (MvPolynomial.esymm (Fin n) ℂ k) :=
  satakeTransform_minusculeHecke_eq_esymm_of_wInvariant hπ hk
    (glSatakeTransform_mem_wInvariantSubalgebra _)

/-- **Unconditional Haar-convolution minuscule formula**: for `k ≤ n`,
`sphericalHeckeConvSatakeAlgEquiv` maps `1_{K₀ π^{ω_k} K₀}` to `(√q)^{k(n - k)} · e_k(X)`. -/
theorem sphericalHeckeConvSatake_minuscule_eq_esymm {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n) :
    (sphericalHeckeConvSatakeAlgEquiv F n
        (SphericalHeckeConv.doubleCosetIndicator F n (minusculeDoubleCoset π k)) :
        MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (k * (n - k))) •
        laurentOfMvPoly n ℂ (MvPolynomial.esymm (Fin n) ℂ k) := by
  rw [coe_sphericalHeckeConvSatakeAlgEquiv_eq_haarSatakeTransform hπ,
    haarSatakeTransform_doubleCosetIndicator,
    ← minusculeHeckeElem_eq_single_minusculeDoubleCoset n ℂ π hk,
    satakeTransform_minusculeHecke_eq_esymm hπ hk]

end TriangularityAndMinuscule

/-! ### 3. Symmetric Laurent Localization and Finite Generation -/

section SymmetricLaurentLocalization

private lemma perm_smul_minuscule_top {n : ℕ} (w : Equiv.Perm (Fin n)) :
    w • (minusculeDominantCoweight n n).val = (minusculeDominantCoweight n n).val := by
  apply Multiplicative.toAdd.injective; ext i
  rw [HeckeCosetModule.perm_smul_multiplicative_apply, minusculeDominantCoweight_apply,
    minusculeDominantCoweight_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (w⁻¹ i).isLt h),
    ite_eq_left_iff.mpr (fun h ↦ absurd i.isLt h)]

private lemma minuscule_top_pow_mul {n : ℕ} (k : ℕ) (ν : Multiplicative (Fin n → ℤ)) :
    (minusculeDominantCoweight n n).val ^ k * ν =
      Multiplicative.ofAdd fun i ↦ (k : ℤ) + Multiplicative.toAdd ν i := by
  apply Multiplicative.toAdd.injective; ext i
  simp only [minusculeDominantCoweight_val, Matrix.GeneralLinearGroup.minusculeCoweight_self,
    toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply,
    _root_.mul_one]

/-- The determinant monomial `e_n = X_0 ⋯ X_{n-1} = MonoidAlgebra.single ω_n 1` in
`HeckeCosetModule.wInvariantSubalgebra`. -/
noncomputable def detLaurentElem (n : ℕ) (R : Type*) [CommSemiring R] :
    HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ)) :=
  ⟨MonoidAlgebra.single (minusculeDominantCoweight n n).val (1 : R), by
    rw [HeckeCosetModule.mem_wInvariantSubalgebra_iff]; intro w ν
    have hiff : (minusculeDominantCoweight n n).val = w • ν ↔
        (minusculeDominantCoweight n n).val = ν :=
      ⟨fun h ↦ by rw [← inv_smul_smul w ν, ← h, perm_smul_minuscule_top],
       fun h ↦ by rw [← h, perm_smul_minuscule_top]⟩
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, hiff]⟩

/-- Underlying `MonoidAlgebra` element of `detLaurentElem n R`. -/
@[simp, grind =]
theorem coe_detLaurentElem (n : ℕ) (R : Type*) [CommSemiring R] :
    (detLaurentElem n R : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) =
      MonoidAlgebra.single (minusculeDominantCoweight n n).val (1 : R) := by
  dsimp only [detLaurentElem]

/-- The inverse determinant monomial `e_n^{-1} = MonoidAlgebra.single ω_n^{-1} 1` in
`HeckeCosetModule.wInvariantSubalgebra`. -/
noncomputable def detLaurentElemInv (n : ℕ) (R : Type*) [CommSemiring R] :
    HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ)) :=
  ⟨MonoidAlgebra.single (minusculeDominantCoweight n n).val⁻¹ (1 : R), by
    rw [HeckeCosetModule.mem_wInvariantSubalgebra_iff]; intro w ν
    have hiff : (minusculeDominantCoweight n n).val⁻¹ = w • ν ↔
        (minusculeDominantCoweight n n).val⁻¹ = ν :=
      ⟨fun h ↦ by rw [← inv_smul_smul w ν, ← h, smul_inv', perm_smul_minuscule_top],
       fun h ↦ by rw [← h, smul_inv', perm_smul_minuscule_top]⟩
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, hiff]⟩

/-- Underlying `MonoidAlgebra` element of `detLaurentElemInv n R`. -/
@[simp, grind =]
theorem coe_detLaurentElemInv (n : ℕ) (R : Type*) [CommSemiring R] :
    (detLaurentElemInv n R : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) =
      MonoidAlgebra.single (minusculeDominantCoweight n n).val⁻¹ (1 : R) := by
  dsimp only [detLaurentElemInv]

/-- `detLaurentElem n R` and `detLaurentElemInv n R` are multiplicative inverses. -/
@[simp]
theorem detLaurentElem_mul_inv (n : ℕ) (R : Type*) [CommSemiring R] :
    detLaurentElem n R * detLaurentElemInv n R = 1 := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_detLaurentElem, coe_detLaurentElemInv,
    MonoidAlgebra.single_mul_single,
    mul_inv_cancel, _root_.mul_one]
  rfl

/-- `symmPolyToWInvariant` maps the top elementary symmetric polynomial `e_n` to
`detLaurentElem n R`. -/
theorem symmPolyToWInvariant_esymm_top (n : ℕ) (R : Type*) [CommSemiring R] :
    symmPolyToWInvariant n R
        ⟨MvPolynomial.esymm (Fin n) R n, MvPolynomial.esymm_isSymmetric _ _ n⟩ =
      detLaurentElem n R := by
  apply Subtype.ext
  rw [coe_symmPolyToWInvariant_apply, coe_detLaurentElem,
    ← single_minusculeCoweight_top_eq_laurent_esymm]

/-- Every symmetric Laurent polynomial `p ∈ R[ℤ^n]^{S_n}` becomes a genuine symmetric polynomial in
`(symmPolyToWInvariant n R).range` after multiplying by a power of `detLaurentElem n R`. -/
theorem detLaurentElem_pow_mul_mem_range_symmPolyToWInvariant {n : ℕ} {R : Type*} [CommSemiring R]
    (p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ))) :
    ∃ k : ℕ, detLaurentElem n R ^ k * p ∈ (symmPolyToWInvariant n R).range := by
  let k : ℕ := p.1.coeff.support.sup fun ν : Multiplicative (Fin n → ℤ) ↦
    Finset.univ.sup fun i : Fin n ↦ (-Multiplicative.toAdd ν i).toNat
  refine ⟨k, ?_⟩
  let q := detLaurentElem n R ^ k * p
  have hq_eq : q.1 = ∑ ν ∈ p.1.coeff.support,
      MonoidAlgebra.single ((minusculeDominantCoweight n n).val ^ k * ν) (p.1.coeff ν) := by
    have hdet_pow : (detLaurentElem n R ^ k : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) =
        MonoidAlgebra.single ((minusculeDominantCoweight n n).val ^ k) (1 : R) := by
      simp only [coe_detLaurentElem, MonoidAlgebra.single_pow, one_pow]
    change (detLaurentElem n R ^ k : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) * p.1 = _
    rw [hdet_pow]
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single p.1, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, _root_.one_mul]
  let m (ν : Multiplicative (Fin n → ℤ)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ (k + Multiplicative.toAdd ν i).toNat
  let Q : MvPolynomial (Fin n) R :=
    ∑ ν ∈ p.1.coeff.support, MvPolynomial.monomial (m ν) (p.1.coeff ν)
  have hQ_eq : laurentOfMvPoly n R Q = q.1 := by
    rw [hq_eq, map_sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [laurentOfMvPoly_monomial, minuscule_top_pow_mul]
    congr 1; apply Multiplicative.toAdd.injective; ext i
    have hle1 : (-Multiplicative.toAdd ν i).toNat ≤
        Finset.univ.sup fun j : Fin n ↦ (-Multiplicative.toAdd ν j).toNat :=
      Finset.le_sup (f := fun j : Fin n ↦ (-Multiplicative.toAdd ν j).toNat) (Finset.mem_univ i)
    have hle : (-Multiplicative.toAdd ν i).toNat ≤ k :=
      hle1.trans (Finset.le_sup (f := fun μ : Multiplicative (Fin n → ℤ) ↦
        Finset.univ.sup fun j : Fin n ↦ (-Multiplicative.toAdd μ j).toNat) hν)
    have hnn : 0 ≤ (k : ℤ) + Multiplicative.toAdd ν i := by omega
    change ((m ν i : ℕ) : ℤ) = (k : ℤ) + Multiplicative.toAdd ν i
    change (((k + Multiplicative.toAdd ν i).toNat : ℕ) : ℤ) = (k : ℤ) + Multiplicative.toAdd ν i
    exact Int.toNat_of_nonneg hnn
  have hQ_symm : Q ∈ MvPolynomial.symmetricSubalgebra (Fin n) R := by
    rw [MvPolynomial.mem_symmetricSubalgebra]; intro w
    apply laurentOfMvPoly_injective n R
    rw [← laurentOfMvPoly_rename, hQ_eq,
      HeckeCosetModule.mem_wInvariantSubalgebra_domCongr.mp q.2 w]
  exact ⟨⟨Q, hQ_symm⟩, Subtype.ext (by
    change (symmPolyToWInvariant n R ⟨Q, hQ_symm⟩ :
      MonoidAlgebra R (Multiplicative (Fin n → ℤ))) = q.1
    rw [coe_symmPolyToWInvariant_apply, hQ_eq])⟩

/-- **Finite-generator presentation of `R[ℤ^n]^{S_n}`**: over any commutative ring `R`,
`HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ))`
is generated as an `R`-algebra by `e_1, ..., e_n` together with `e_n^{-1}`. -/
theorem wInvariantSubalgebra_eq_adjoin_esymm_detInv (n : ℕ) (R : Type*) [CommRing R] :
    Algebra.adjoin R (insert (detLaurentElemInv n R) (Set.range fun i : Fin n ↦
      symmPolyToWInvariant n R
        ⟨MvPolynomial.esymm (Fin n) R (i.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩)) = ⊤ := by
  let S : Set (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ))) :=
    insert (detLaurentElemInv n R) (Set.range fun i : Fin n ↦
      symmPolyToWInvariant n R
        ⟨MvPolynomial.esymm (Fin n) R (i.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩)
  let A := Algebra.adjoin R S
  let E := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  have hpoly (P : MvPolynomial (Fin n) R) : symmPolyToWInvariant n R (E P) ∈ A := by
    induction P using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.C_eq_algebraMap, E.commutes r, AlgHom.commutes]
      exact A.algebraMap_mem r
    | add P₁ P₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact A.add_mem h₁ h₂
    | mul_X P i hP =>
      rw [map_mul, map_mul]
      refine A.mul_mem hP (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, ?_⟩))
      have hEi : E (MvPolynomial.X i) =
          ⟨MvPolynomial.esymm (Fin n) R (i.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ :=
        Subtype.ext (by simp [E, MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply])
      rw [hEi]
  refine eq_top_iff.mpr fun p _ ↦ ?_
  obtain ⟨k, q, hq⟩ := detLaurentElem_pow_mul_mem_range_symmPolyToWInvariant p
  change symmPolyToWInvariant n R q = detLaurentElem n R ^ k * p at hq
  have hp_eq : p = detLaurentElemInv n R ^ k * symmPolyToWInvariant n R q := by
    calc p = (detLaurentElemInv n R * detLaurentElem n R) ^ k * p := by
          rw [mul_comm (detLaurentElemInv n R), detLaurentElem_mul_inv, one_pow, _root_.one_mul]
      _ = detLaurentElemInv n R ^ k * (detLaurentElem n R ^ k * p) := by rw [mul_pow, mul_assoc]
      _ = detLaurentElemInv n R ^ k * symmPolyToWInvariant n R q := by rw [← hq]
  rw [hp_eq]
  refine A.mul_mem (A.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) k) ?_
  simpa only [AlgEquiv.apply_symm_apply] using hpoly (E.symm q)

/-- Over any commutative ring `R`, `HeckeCosetModule.wInvariantSubalgebra` for `Equiv.Perm (Fin n)`
is a finitely generated `R`-algebra. -/
theorem finiteType_wInvariantSubalgebra (n : ℕ) (R : Type*) [CommRing R] :
    Algebra.FiniteType R (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ))) := by
  let S : Set (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ))) :=
    insert (detLaurentElemInv n R) (Set.range fun i : Fin n ↦
      symmPolyToWInvariant n R
        ⟨MvPolynomial.esymm (Fin n) R (i.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩)
  have hft : Algebra.FiniteType R (Algebra.adjoin R S) :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  exact hft.equiv
    ((Subalgebra.equivOfEq _ _ (wInvariantSubalgebra_eq_adjoin_esymm_detInv n R)).trans
      Subalgebra.topEquiv)

/-- **Finite generation of the combinatorial spherical Hecke algebra**:
`𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ` is of finite type over
`ℂ`. -/
theorem finiteType_glHeckeRing (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    Algebra.FiniteType ℂ
      (𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :=
  (finiteType_wInvariantSubalgebra n ℂ).equiv (glHeckeSatakeAlgEquiv F n).symm

/-- **Finite generation of the Haar-convolution spherical Hecke algebra**:
`SphericalHeckeConv F n` is of finite type over `ℂ`. -/
theorem finiteType_sphericalHeckeConv (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    Algebra.FiniteType ℂ (SphericalHeckeConv F n) :=
  (finiteType_wInvariantSubalgebra n ℂ).equiv (sphericalHeckeConvSatakeAlgEquiv F n).symm

end SymmetricLaurentLocalization

/-! ### 4. Universal `GL_3(ℚ_[p])` Satake Isomorphism Formulas -/

section PadicWitness

/-- **Universal `GL_3(ℚ_[p])` Satake isomorphism formulas**: for every prime `p`, verifies the
unconditional minuscule Satake formulas `S(T_1) = p · e_1(X)`, `S(T_2) = p · e_2(X)`,
`S(T_3) = e_3(X)`, compatibility of `glHeckeSatakeAlgEquiv` and `sphericalHeckeConvSatakeAlgEquiv`
with `haarSatakeTransform`, commutativity `T_1 * T_2 = T_2 * T_1`, and `Algebra.FiniteType ℂ` of
the spherical Hecke algebra. -/
theorem gl3_padic_satake_formulas (p : ℕ) [Fact p.Prime] :
    let π_p : ℚ_[p]ˣ :=
      Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let hπ_p : TauCeti.IsUniformizer (K := ℚ_[p]) π_p :=
      TauCeti.Padic.isUniformizer_natCast_self p
    let T₁ := minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1
    let T₂ := minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2
    let T₃ := minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3
    let f₁ := SphericalHeckeConv.doubleCosetIndicator ℚ_[p] 3 (minusculeDoubleCoset π_p 1)
    let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
    S T₁ = (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) ∧
      S T₂ = (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 2) ∧
      S T₃ = laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 3) ∧
      S T₁ ≠ 0 ∧
      ((glHeckeSatakeAlgEquiv ℚ_[p] 3 T₁ :
          HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 3)) ℂ
            (Multiplicative (Fin 3 → ℤ))) : MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ))) =
        S T₁ ∧
      (sphericalHeckeConvSatakeAlgEquiv ℚ_[p] 3 f₁ :
          MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ))) =
        haarSatakeTransform hπ_p f₁ ∧
      (sphericalHeckeConvSatakeAlgEquiv ℚ_[p] 3 f₁ :
          MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ))) =
        (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) ∧
      T₁ * T₂ = T₂ * T₁ ∧
      Algebra.FiniteType ℂ
        (𝕋 (⊤ : Submonoid (GL (Fin 3) ℚ_[p])) (integralSubgroup (Fin 3) 𝒪[ℚ_[p]]) ℂ) := by
  dsimp only
  let π_p : ℚ_[p]ˣ :=
    Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hπ_p : TauCeti.IsUniformizer (K := ℚ_[p]) π_p := TauCeti.Padic.isUniformizer_natCast_self p
  have hsqrt2 : (Real.sqrt (Nat.card 𝓀[ℚ_[p]] : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    have h := sqrt_natCard_residueField_pow_two_mul (F := ℚ_[p]) 1
    rw [mul_one, pow_one] at h
    exact h.trans (by rw [_root_.Padic.natCard_residueField p])
  have hT1 : HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) =
      (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) := by
    have h := satakeTransform_minusculeHecke_eq_esymm (F := ℚ_[p]) (n := 3) (k := 1) hπ_p
      (by decide)
    rwa [show 1 * (3 - 1) = 2 by decide, hsqrt2] at h
  have hT2 : HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2) =
      (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 2) := by
    have h := satakeTransform_minusculeHecke_eq_esymm (F := ℚ_[p]) (n := 3) (k := 2) hπ_p
      (by decide)
    rwa [show 2 * (3 - 2) = 2 by decide, hsqrt2] at h
  have hT3 : HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3) =
      laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 3) := by
    have h := satakeTransform_minusculeHecke_eq_esymm (F := ℚ_[p]) (n := 3) (k := 3) hπ_p
      (by decide)
    rwa [show 3 * (3 - 3) = 0 by decide, pow_zero, one_smul] at h
  have hne : HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ)) ↦
      x.coeff (minusculeDominantCoweight 3 1).val) h0
    rw [hT1, laurentOfMvPoly_esymm_eq_orbitSum ℂ (by decide), MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, HeckeCosetModule.coeff_orbitSum_self, mul_one,
      MonoidAlgebra.coeff_zero] at hc
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hc
  let T₁ := minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1
  let T₂ := minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2
  let f₁ := SphericalHeckeConv.doubleCosetIndicator ℚ_[p] 3 (minusculeDoubleCoset π_p 1)
  have hf1 : (sphericalHeckeConvSatakeAlgEquiv ℚ_[p] 3 f₁ :
      MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ))) =
      (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) := by
    rw [coe_sphericalHeckeConvSatakeAlgEquiv_eq_haarSatakeTransform hπ_p,
      haarSatakeTransform_doubleCosetIndicator,
      ← minusculeHeckeElem_eq_single_minusculeDoubleCoset 3 ℂ π_p (by decide)]
    exact hT1
  exact ⟨hT1, hT2, hT3, hne, coe_glHeckeSatakeAlgEquiv_apply T₁,
    coe_sphericalHeckeConvSatakeAlgEquiv_eq_haarSatakeTransform hπ_p f₁, hf1,
    heckeRing_gl_mul_comm T₁ T₂, finiteType_glHeckeRing ℚ_[p] 3⟩

end PadicWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
