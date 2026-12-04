/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.SatakeTransformIsomorphism
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.UnramifiedPrincipalSeries
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.SmoothHeckeAlgebra
public import PaperLib.RepresentationTheory.Langlands.SatakeParameter
public import PaperLib.RepresentationTheory.SmoothAdmissible.HeckeAlgebra.SphericalEquivalence
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Data.Sym.Basic

/-!
# Satake Orbit Parameterization and Unramified Representation Classification for `GL_n(F)`

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, this module establishes the
Langlands--Satake orbit parameterization for `GL_n(F)` across the combinatorial Hecke algebra
`𝕋 (⊤ : Submonoid (GL (Fin n) F)) K₀ ℂ`, the spherical Haar-convolution algebra
`SphericalHeckeConv F n`, smooth irreducible unramified `GL_n(F)`-representations, simple modules
over `Unitization ℂ (SmoothHeckeConv F n)`, and `unramifiedPrincipalSeries`:

* **Orbit rigidity and algebraic-closure surjectivity**:
  `wOrbitAlgHom_eq_iff_exists_wOrbitChar` and `exists_wOrbitAlgHom_eq_of_isAlgClosed`.
* **Satake parameter bijections**: `glHeckeAlgHomEquiv`, `sphericalHeckeConvAlgHomEquiv`,
  `satakeParameterToHeckeAlgHom`, `satakeParameterToHeckeAlgHom_apply`,
  `satakeParameterToConvAlgHom`, and `satakeParameterToConvAlgHom_def`.
* **Unramified irreducible `GL_n(F)`-representations**:
  `finrank_invariants_eq_one_of_isSmooth_isIrreducible`, `sphericalHeckeCharOfRep`,
  `smul_eq_sphericalHeckeCharOfRep`, `satakeParameterOfSphericalRep`,
  `satakeParameterOfSphericalRep_def`, `satakeParameterToHeckeAlgHom_satakeParameterOfSphericalRep`,
  `smul_eq_satakeParameterOfSphericalRep`, `exists_smooth_irreducible_of_satakeParameter`, and
  `equiv_of_satakeParameter_eq`.
* **Unitized smooth Hecke corner correspondence**: `satakeParameterToUnitizationSimple`,
  `satakeChar_of_unitizationSimpleQuotient`, and
  `nonempty_linearEquiv_unitization_iff_satakeParameter_eq`.
* **Principal series compatibility**:
  `unramifiedPrincipalSeries_realizes_satakeParameter` and
  `unramifiedPrincipalSeries_invariants_equiv_iff`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* J. Bernstein and A. V. Zelevinsky, *Induced representations of reductive $\mathfrak{p}$-adic
  groups I*, Ann. Sci. Éc. Norm. Supér. (4) 10 (1977), 441–472.
* A. V. Zelevinsky, *Induced representations of reductive $\mathfrak{p}$-adic groups II: On
  irreducible representations of $\mathrm{GL}(n)$*, Ann. Sci. Éc. Norm. Supér. (4) 13 (1980),
  165–210.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup (integralSubgroup exists_iwasawa_upper coweightHom
  integralSubgroup_le_ker_coweightHom integralOpenSubgroup integralOpenSubgroup_toSubgroup)
open Multiplicative (toAdd ofAdd)
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

universe u

/-! ### 1. Symmetric Laurent Orbit Rigidity and Algebraic-Closure Surjectivity -/

section OrbitClassification

private noncomputable def basisCoweight {n : ℕ} (i : Fin n) : Multiplicative (Fin n → ℤ) :=
  ofAdd (Pi.single i (1 : ℤ))

private lemma perm_smul_basisCoweight {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    w • basisCoweight i = basisCoweight (w i) := by
  apply toAdd.injective; ext j
  rw [HeckeCosetModule.perm_smul_multiplicative_apply]
  simp only [basisCoweight, toAdd_ofAdd, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

private lemma char_eq_of_eq_basisCoweight {n : ℕ} {S : Type*} [CommMonoid S]
    {χ₁ χ₂ : Multiplicative (Fin n → ℤ) →* Sˣ}
    (h : ∀ i : Fin n, χ₁ (basisCoweight i) = χ₂ (basisCoweight i)) : χ₁ = χ₂ := by
  refine MonoidHom.ext fun ν ↦ ?_
  have hdecomp : ν = ∏ i : Fin n, basisCoweight i ^ (toAdd ν i) := by
    apply toAdd.injective; ext j; simp [basisCoweight, toAdd_prod, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [map_prod, map_zpow]
  exact Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ (toAdd ν i)) (h i)

private lemma wOrbitAlgHom_laurentOfMvPoly {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (χ : Multiplicative (Fin n → ℤ) →* Sˣ) (Q : MvPolynomial (Fin n) R) :
    MonoidAlgebra.lift R S (Multiplicative (Fin n → ℤ)) ((Units.coeHom S).comp χ)
        (laurentOfMvPoly n R Q) =
      MvPolynomial.aeval (fun i : Fin n ↦ ((χ (basisCoweight i) : Sˣ) : S)) Q := by
  have h := AlgHom.ext_iff.mp (MvPolynomial.algHom_ext (R := R) (σ := Fin n)
    (f := (MonoidAlgebra.lift R S (Multiplicative (Fin n → ℤ))
      ((Units.coeHom S).comp χ)).comp (laurentOfMvPoly n R))
    (g := MvPolynomial.aeval fun i : Fin n ↦ ((χ (basisCoweight i) : Sˣ) : S)) fun i ↦ by
      rw [AlgHom.comp_apply, laurentOfMvPoly_X, MvPolynomial.aeval_X,
        MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply, one_smul]; rfl) Q
  simpa using h

private lemma wOrbitAlgHom_symmPolyToWInvariant_esymm {n : ℕ} {R S : Type*} [CommSemiring R]
    [CommRing S] [Algebra R S] (χ : Multiplicative (Fin n → ℤ) →* Sˣ) (j : ℕ) :
    HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ
        (symmPolyToWInvariant n R
          ⟨MvPolynomial.esymm (Fin n) R j, MvPolynomial.esymm_isSymmetric _ _ j⟩) =
      ((Finset.univ : Finset (Fin n)).val.map fun i ↦ ((χ (basisCoweight i) : Sˣ) : S)).esymm
        j := by
  rw [HeckeCosetModule.wOrbitAlgHom_apply, coe_symmPolyToWInvariant_apply,
    wOrbitAlgHom_laurentOfMvPoly, MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- **Weyl-orbit uniqueness of Satake parameters**: over an integral domain `S` with `Algebra R S`,
two characters `χ₁, χ₂ : Multiplicative (Fin n → ℤ) →* Sˣ` induce the same homomorphism on
`wInvariantSubalgebra (Equiv.Perm (Fin n)) R _` iff they lie in the same `S_n`-orbit. -/
theorem wOrbitAlgHom_eq_iff_exists_wOrbitChar {n : ℕ} {R S : Type*} [CommSemiring R] [CommRing S]
    [IsDomain S] [Algebra R S] (χ₁ χ₂ : Multiplicative (Fin n → ℤ) →* Sˣ) :
    HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ₁ =
        HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ₂ ↔
      ∃ w : Equiv.Perm (Fin n), HeckeCosetModule.wOrbitChar w χ₁ = χ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ by rw [← hw, HeckeCosetModule.wOrbitAlgHom_wOrbitChar]⟩
  let a₁ : Fin n → S := fun i ↦ ((χ₁ (basisCoweight i) : Sˣ) : S)
  let a₂ : Fin n → S := fun i ↦ ((χ₂ (basisCoweight i) : Sˣ) : S)
  let s₁ : Multiset S := (Finset.univ : Finset (Fin n)).val.map a₁
  let s₂ : Multiset S := (Finset.univ : Finset (Fin n)).val.map a₂
  have hesymm (j : ℕ) : s₁.esymm j = s₂.esymm j :=
    (wOrbitAlgHom_symmPolyToWInvariant_esymm (R := R) χ₁ j).symm.trans
      ((AlgHom.congr_fun h _).trans (wOrbitAlgHom_symmPolyToWInvariant_esymm (R := R) χ₂ j))
  have hprod_eq : (s₁.map fun t ↦ Polynomial.X - Polynomial.C t).prod =
      (s₂.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm,
      show Multiset.card s₁ = n by simp [s₁], show Multiset.card s₂ = n by simp [s₂]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hesymm j]
  have hs_eq : s₁ = s₂ := by
    have hr := congrArg Polynomial.roots hprod_eq
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hr
  have hsym_eq : Sym.ofFn a₁ = Sym.ofFn a₂ := by
    apply Sym.ext
    have hcoe (a : Fin n → S) :
        (Sym.ofFn a : Multiset S) = (Finset.univ : Finset (Fin n)).val.map a := by
      rw [Sym.coe_ofFn, Fin.univ_def, Multiset.map_coe, List.ofFn_eq_map]
    rw [hcoe a₁, hcoe a₂]; exact hs_eq
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym_eq
  refine ⟨σ⁻¹, char_eq_of_eq_basisCoweight fun i ↦ Units.ext ?_⟩
  rw [HeckeCosetModule.wOrbitChar_apply, inv_inv, perm_smul_basisCoweight]
  exact congrFun hσ i

/-- **Surjectivity of Satake parameterization over an algebraically closed field**: every
`θ : wInvariantSubalgebra (Equiv.Perm (Fin n)) R _ →ₐ[R] S` has the form `wOrbitAlgHom R χ`. -/
theorem exists_wOrbitAlgHom_eq_of_isAlgClosed {n : ℕ} {R S : Type*} [CommRing R] [Field S]
    [IsAlgClosed S] [Algebra R S]
    (θ : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ)) →ₐ[R] S) :
    ∃ χ : Multiplicative (Fin n → ℤ) →* Sˣ,
      HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ = θ := by
  let c (j : ℕ) : S := θ (symmPolyToWInvariant n R
    ⟨MvPolynomial.esymm (Fin n) R j, MvPolynomial.esymm_isSymmetric _ _ j⟩)
  have hc0 : c 0 = 1 := by
    have hes0 : symmPolyToWInvariant n R
        ⟨MvPolynomial.esymm (Fin n) R 0, MvPolynomial.esymm_isSymmetric _ _ 0⟩ = 1 := by
      apply Subtype.ext; rw [coe_symmPolyToWInvariant_apply]
      change laurentOfMvPoly n R (MvPolynomial.esymm (Fin n) R 0) = 1
      rw [MvPolynomial.esymm_zero, map_one]
    dsimp only [c]; rw [hes0, map_one]
  let P : Polynomial S := ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : S) ^ j * c j) * Polynomial.X ^ (n - j)
  have hP_coeff (k : ℕ) :
      P.coeff k = if k ≤ n then (-1 : S) ^ (n - k) * c (n - k) else 0 := by
    dsimp only [P]; rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single (n - k)
        (fun j hj hne ↦ ite_eq_right_iff.mpr fun _ ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
        ite_eq_left (by omega : k = n - (n - k))]
    · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun _ ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
  have hP_deg_le : P.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [hP_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hk))]
  have hP_coeff_n : P.coeff n = 1 := by
    rw [hP_coeff, ite_eq_left le_rfl, Nat.sub_self, pow_zero, _root_.one_mul, hc0]
  have hP_monic : P.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hP_deg_le hP_coeff_n
  have hP_deg : P.natDegree = n := le_antisymm hP_deg_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff_n]; exact one_ne_zero))
  have hcn_ne : c n ≠ 0 := left_ne_zero_of_mul_eq_one (by
    dsimp only [c]; rw [symmPolyToWInvariant_esymm_top, ← map_mul, detLaurentElem_mul_inv, map_one])
  have hP_eval0 : P.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP_coeff, ite_eq_left (Nat.zero_le n), Nat.sub_zero]
    exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) hcn_ne
  obtain ⟨a, ha_sym⟩ := Sym.ofFn_surjective
    (⟨P.roots, IsAlgClosed.card_roots_eq_natDegree.trans hP_deg⟩ : Sym S n)
  have ha_roots : (Finset.univ : Finset (Fin n)).val.map a = P.roots := by
    simpa [Sym.coe_ofFn, Fin.univ_def, Multiset.map_coe, List.ofFn_eq_map] using
      congrArg (fun s : Sym S n ↦ (s : Multiset S)) ha_sym
  have ha_ne (i : Fin n) : a i ≠ 0 := fun h0 ↦ hP_eval0 <| Polynomial.isRoot_of_mem_roots
    (h0 ▸ ha_roots ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  let χ : Multiplicative (Fin n → ℤ) →* Sˣ :=
    { toFun ν := ∏ i : Fin n, (Units.mk0 (a i) (ha_ne i)) ^ toAdd ν i
      map_one' := by simp
      map_mul' _ _ := by
        simp only [toAdd_mul, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib] }
  have hχ_basis (i : Fin n) : ((χ (basisCoweight i) : Sˣ) : S) = a i := by
    change ((∏ j : Fin n, (Units.mk0 (a j) (ha_ne j)) ^ toAdd (basisCoweight i) j : Sˣ) : S) =
      a i
    simp [basisCoweight, Pi.single_apply]
  have hgen (i : Fin n) :
      HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ (symmPolyToWInvariant n R
        ⟨MvPolynomial.esymm (Fin n) R ((i : ℕ) + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩) =
        θ (symmPolyToWInvariant n R ⟨MvPolynomial.esymm (Fin n) R ((i : ℕ) + 1),
          MvPolynomial.esymm_isSymmetric _ _ _⟩) := by
    rw [wOrbitAlgHom_symmPolyToWInvariant_esymm,
      show ((Finset.univ : Finset (Fin n)).val.map fun j ↦ ((χ (basisCoweight j) : Sˣ) : S)) =
        P.roots from (congrArg (Multiset.map · _) (funext hχ_basis)).trans ha_roots]
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P)
      (k := n - ((i : ℕ) + 1)) (by omega)
    rw [hP_deg, hP_monic.leadingCoeff, _root_.one_mul,
      show n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 by omega, hP_coeff, ite_eq_left (Nat.sub_le n _),
      show n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 by omega] at hvieta
    exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hvieta).symm
  have hsymm_eq :
      (HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ).comp
          (symmPolyToWInvariant n R) = θ.comp (symmPolyToWInvariant n R) := by
    let E := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
    have hpoly :
        ((HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ).comp
          (symmPolyToWInvariant n R)).comp E.toAlgHom =
        (θ.comp (symmPolyToWInvariant n R)).comp E.toAlgHom := by
      apply MvPolynomial.algHom_ext; intro i
      have hE : E (MvPolynomial.X i) = ⟨MvPolynomial.esymm (Fin n) R ((i : ℕ) + 1),
          MvPolynomial.esymm_isSymmetric _ _ _⟩ := by
        simpa [E] using (congrArg E (MvPolynomial.esymmAlgEquiv_symm_apply R
          (Fintype.card_fin n) i)).symm
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE]; exact hgen i
    ext p; simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
      AlgHom.congr_fun hpoly (E.symm p)
  have hdet_eq : HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ
      (detLaurentElem n R) = θ (detLaurentElem n R) := by
    rw [← symmPolyToWInvariant_esymm_top]; exact AlgHom.congr_fun hsymm_eq _
  have hdetInv_eq : HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ
      (detLaurentElemInv n R) = θ (detLaurentElemInv n R) := by
    let f := HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ
    have h1 : f (detLaurentElem n R) * f (detLaurentElemInv n R) = 1 := by
      rw [← map_mul, detLaurentElem_mul_inv, map_one]
    have h2 : θ (detLaurentElem n R) * θ (detLaurentElemInv n R) = 1 := by
      rw [← map_mul, detLaurentElem_mul_inv, map_one]
    change f (detLaurentElem n R) = θ (detLaurentElem n R) at hdet_eq; rw [hdet_eq] at h1
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)
  refine ⟨χ, AlgHom.ext fun p ↦ ?_⟩
  obtain ⟨k, q, hq⟩ := detLaurentElem_pow_mul_mem_range_symmPolyToWInvariant p
  change symmPolyToWInvariant n R q = detLaurentElem n R ^ k * p at hq
  have hp_eq : p = detLaurentElemInv n R ^ k * symmPolyToWInvariant n R q := by
    rw [hq, ← mul_assoc, ← mul_pow, mul_comm (detLaurentElemInv n R), detLaurentElem_mul_inv,
      one_pow, _root_.one_mul]
  rw [hp_eq, map_mul, map_mul, map_pow, map_pow, hdetInv_eq]
  exact congrArg (θ (detLaurentElemInv n R) ^ k * ·) (AlgHom.congr_fun hsymm_eq q)

end OrbitClassification

/-! ### 2. Bijections Between Satake Parameters and Spherical Hecke Characters -/

section CharacterBijections

/-- Equivalence between `ℂ`-algebra homomorphisms on `ℂ[ℤ^n]^{S_n}` and on `𝕋 ⊤ K₀ ℂ`. -/
noncomputable def glHeckeAlgHomEquiv (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (S : Type*) [Semiring S] [Algebra ℂ S] :
    (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) →ₐ[ℂ] S) ≃
      (𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₐ[ℂ] S) :=
  HeckeCosetModule.satakeAlgHomEquiv S (glHeckeSatakeAlgEquiv F n)

/-- Forward evaluation of `glHeckeAlgHomEquiv`. -/
@[simp, grind =]
theorem glHeckeAlgHomEquiv_apply {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {S : Type*} [Semiring S] [Algebra ℂ S]
    (θ : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ)) →ₐ[ℂ] S)
    (f : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    glHeckeAlgHomEquiv F n S θ f = θ (glHeckeSatakeAlgEquiv F n f) := by
  dsimp only [glHeckeAlgHomEquiv]; rw [HeckeCosetModule.satakeAlgHomEquiv_apply]

/-- Inverse evaluation of `glHeckeAlgHomEquiv`. -/
@[simp, grind =]
theorem glHeckeAlgHomEquiv_symm_apply {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {S : Type*} [Semiring S] [Algebra ℂ S]
    (η : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₐ[ℂ] S)
    (p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ))) :
    (glHeckeAlgHomEquiv F n S).symm η p = η ((glHeckeSatakeAlgEquiv F n).symm p) := by
  dsimp only [glHeckeAlgHomEquiv]; rw [HeckeCosetModule.satakeAlgHomEquiv_symm_apply]

/-- Equivalence between `ℂ`-algebra homomorphisms on `ℂ[ℤ^n]^{S_n}` and on `SphericalHeckeConv`.
-/
noncomputable def sphericalHeckeConvAlgHomEquiv (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (S : Type*) [Semiring S]
    [Algebra ℂ S] :
    (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) →ₐ[ℂ] S) ≃
      (SphericalHeckeConv F n →ₐ[ℂ] S) where
  toFun θ := θ.comp (sphericalHeckeConvSatakeAlgEquiv F n).toAlgHom
  invFun η := η.comp (sphericalHeckeConvSatakeAlgEquiv F n).symm.toAlgHom
  left_inv θ := by ext p; simp
  right_inv η := by ext f; simp

/-- Forward evaluation of `sphericalHeckeConvAlgHomEquiv`. -/
@[simp, grind =]
theorem sphericalHeckeConvAlgHomEquiv_apply {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {S : Type*} [Semiring S]
    [Algebra ℂ S] (θ : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ)) →ₐ[ℂ] S) (f : SphericalHeckeConv F n) :
    sphericalHeckeConvAlgHomEquiv F n S θ f = θ (sphericalHeckeConvSatakeAlgEquiv F n f) := by
  dsimp only [sphericalHeckeConvAlgHomEquiv]; rfl

/-- Inverse evaluation of `sphericalHeckeConvAlgHomEquiv`. -/
@[simp, grind =]
theorem sphericalHeckeConvAlgHomEquiv_symm_apply {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {S : Type*} [Semiring S]
    [Algebra ℂ S] (η : SphericalHeckeConv F n →ₐ[ℂ] S)
    (p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ))) :
    (sphericalHeckeConvAlgHomEquiv F n S).symm η p =
      η ((sphericalHeckeConvSatakeAlgEquiv F n).symm p) := by
  dsimp only [sphericalHeckeConvAlgHomEquiv]; rfl

/-- **Langlands--Satake parameter bijection for `𝕋 ⊤ K₀ ℂ`**:
`SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ ≃ (𝕋 ⊤ K₀ ℂ →ₐ[ℂ] ℂ)`. -/
noncomputable def satakeParameterToHeckeAlgHom (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    HeckeCosetModule.SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ ≃
      (𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₐ[ℂ] ℂ) :=
  Equiv.ofBijective (HeckeCosetModule.sphericalSatakeCharHom (glHeckeSatakeAlgEquiv F n))
    ⟨HeckeCosetModule.sphericalSatakeCharHom_injective (glHeckeSatakeAlgEquiv F n), fun η ↦ by
      obtain ⟨χ, hχ⟩ := exists_wOrbitAlgHom_eq_of_isAlgClosed ((glHeckeAlgHomEquiv F n ℂ).symm η)
      refine ⟨HeckeCosetModule.SatakeParameter.mk χ, ?_⟩
      rw [HeckeCosetModule.sphericalSatakeCharHom_mk]
      ext f; simpa [glHeckeAlgHomEquiv_symm_apply] using
        AlgHom.congr_fun hχ (glHeckeSatakeAlgEquiv F n f)⟩

/-- Pointwise evaluation of `satakeParameterToHeckeAlgHom`. -/
@[simp, grind =]
theorem satakeParameterToHeckeAlgHom_apply {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (s : HeckeCosetModule.SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ)
    (f : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    satakeParameterToHeckeAlgHom F n s f =
      HeckeCosetModule.satakeCharHom ℂ s (glHeckeSatakeAlgEquiv F n f) := by
  dsimp only [satakeParameterToHeckeAlgHom, Equiv.ofBijective_apply]
  exact HeckeCosetModule.sphericalSatakeCharHom_apply (glHeckeSatakeAlgEquiv F n) s f

/-- Evaluation of `satakeParameterToHeckeAlgHom` on `SatakeParameter.mk χ`. -/
@[simp, grind =]
theorem satakeParameterToHeckeAlgHom_mk (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    satakeParameterToHeckeAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ) =
      (HeckeCosetModule.wOrbitAlgHom ℂ (W := Equiv.Perm (Fin n)) χ).comp
        (glHeckeSatakeAlgEquiv F n).toAlgHom := by
  dsimp only [satakeParameterToHeckeAlgHom, Equiv.ofBijective_apply]
  exact HeckeCosetModule.sphericalSatakeCharHom_mk (glHeckeSatakeAlgEquiv F n) χ

/-- **Langlands--Satake parameter bijection for `SphericalHeckeConv F n`**:
`SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ ≃ (SphericalHeckeConv →ₐ ℂ)`.
-/
noncomputable def satakeParameterToConvAlgHom (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    HeckeCosetModule.SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ ≃
      (SphericalHeckeConv F n →ₐ[ℂ] ℂ) :=
  (satakeParameterToHeckeAlgHom F n).trans
    ((glHeckeAlgHomEquiv F n ℂ).symm.trans (sphericalHeckeConvAlgHomEquiv F n ℂ))

/-- Definitional unfolding of `satakeParameterToConvAlgHom`. -/
theorem satakeParameterToConvAlgHom_def (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    satakeParameterToConvAlgHom F n =
      (satakeParameterToHeckeAlgHom F n).trans
        ((glHeckeAlgHomEquiv F n ℂ).symm.trans (sphericalHeckeConvAlgHomEquiv F n ℂ)) := by
  dsimp only [satakeParameterToConvAlgHom]

/-- Evaluation of `satakeParameterToConvAlgHom` on `SatakeParameter.mk χ`. -/
@[simp, grind =]
theorem satakeParameterToConvAlgHom_mk (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    satakeParameterToConvAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ) =
      (HeckeCosetModule.wOrbitAlgHom ℂ (W := Equiv.Perm (Fin n)) χ).comp
        (sphericalHeckeConvSatakeAlgEquiv F n).toAlgHom := by
  ext f; simp [satakeParameterToConvAlgHom_def]

end CharacterBijections

/-! ### 3. Unramified Irreducible `GL_n(F)`-Representations -/

section UnramifiedRepresentations

private noncomputable def finrankOneEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (hfin : Module.finrank ℂ W = 1) (w₀ : W) (hw₀ : w₀ ≠ 0) : ℂ ≃ₗ[ℂ] W :=
  LinearEquiv.ofBijective
    { toFun := (· • w₀), map_add' _ _ := add_smul _ _ w₀,
      map_smul' _ _ := (smul_smul _ _ w₀).symm }
    ⟨fun c₁ c₂ (h : c₁ • w₀ = c₂ • w₀) ↦
      sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hw₀),
     fun w ↦ (finrank_eq_one_iff_of_ne_zero' w₀ hw₀).mp hfin w⟩

private lemma finrank_invariants_eq_one_aux {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    (K : Subgroup (GL (Fin n) F)) (hK : (integralOpenSubgroup F n).toSubgroup = K)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F)) K K]
    [IsMulCommutative (𝕋 (⊤ : Submonoid (GL (Fin n) F)) K ℂ)]
    (hft : Algebra.FiniteType ℂ (𝕋 (⊤ : Submonoid (GL (Fin n) F)) K ℂ))
    [Nontrivial (Representation.invariants (ρ.comp K.subtype))] :
    Module.finrank ℂ (Representation.invariants (ρ.comp K.subtype)) = 1 := by
  cases hK; let _ := hft
  exact (Representation.finrank_invariants_eq_one_iff_nontrivial_of_hecke_mul_comm hρ
    (integralOpenSubgroup F n) (isCompact_integralOpenSubgroup F n)).mpr ‹_›

/-- **Multiplicity one for unramified irreducible `GL_n(F)`-representations**:
if `(ρ, V)` is smooth irreducible with nontrivial `K₀`-invariants, then `dim_ℂ(V^{K₀}) = 1`. -/
theorem finrank_invariants_eq_one_of_isSmooth_isIrreducible {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    [Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))] :
    Module.finrank ℂ
      (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)) = 1 :=
  let _ : IsMulCommutative
      (𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :=
    ⟨⟨heckeRing_gl_mul_comm⟩⟩
  finrank_invariants_eq_one_aux hρ (integralSubgroup (Fin n) 𝒪[F])
    (integralOpenSubgroup_toSubgroup (F := F) n) (finiteType_glHeckeRing F n)

private lemma existsUnique_eigen_of_finrank_eq_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    [Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))]
    (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    ∃! c : ℂ,
      ∀ v : Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype),
        h • v = c • v := by
  have hfin := finrank_invariants_eq_one_of_isSmooth_isIrreducible hρ
  obtain ⟨v₀, hv₀⟩ := exists_ne
    (0 : Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v₀ hv₀).mp hfin (h • v₀)
  refine ⟨c, fun v ↦ ?_, fun c' hc' ↦ sub_eq_zero.mp ((smul_eq_zero.mp
    (by rw [sub_smul, ← hc' v₀, ← hc, sub_self])).resolve_right hv₀)⟩
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v₀ hv₀).mp hfin v
  rw [smul_comm h a v₀, ← hc, smul_comm c a v₀]

/-- The canonical spherical Hecke eigencharacter `𝕋 ⊤ K₀ ℂ →ₐ[ℂ] ℂ` attached to an unramified
smooth irreducible `GL_n(F)`-representation `(ρ, V)`. -/
noncomputable def sphericalHeckeCharOfRep {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) F) V)
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    [Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))] :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₐ[ℂ] ℂ where
  toFun h := (existsUnique_eigen_of_finrank_eq_one hρ h).choose
  map_one' := ((existsUnique_eigen_of_finrank_eq_one hρ 1).choose_spec.2 1 fun _ ↦ by
    rw [one_smul, one_smul]).symm
  map_mul' h₁ h₂ := ((existsUnique_eigen_of_finrank_eq_one hρ (h₁ * h₂)).choose_spec.2
    ((existsUnique_eigen_of_finrank_eq_one hρ h₁).choose *
      (existsUnique_eigen_of_finrank_eq_one hρ h₂).choose) fun v ↦ by
    rw [mul_smul, (existsUnique_eigen_of_finrank_eq_one hρ h₂).choose_spec.1 v, smul_comm h₁,
      (existsUnique_eigen_of_finrank_eq_one hρ h₁).choose_spec.1 v, ← mul_smul, mul_comm]).symm
  map_zero' := ((existsUnique_eigen_of_finrank_eq_one hρ 0).choose_spec.2 0 fun _ ↦ by
    rw [zero_smul, zero_smul]).symm
  map_add' h₁ h₂ := ((existsUnique_eigen_of_finrank_eq_one hρ (h₁ + h₂)).choose_spec.2
    ((existsUnique_eigen_of_finrank_eq_one hρ h₁).choose +
      (existsUnique_eigen_of_finrank_eq_one hρ h₂).choose) fun v ↦ by
    rw [add_smul, (existsUnique_eigen_of_finrank_eq_one hρ h₁).choose_spec.1 v,
      (existsUnique_eigen_of_finrank_eq_one hρ h₂).choose_spec.1 v, add_smul]).symm
  commutes' c := ((existsUnique_eigen_of_finrank_eq_one hρ (algebraMap ℂ _ c)).choose_spec.2 c
    fun _ ↦ by rw [algebraMap_smul]).symm

/-- Every `K₀`-invariant vector in `(ρ, V)` is a Hecke eigenvector with eigenvalue
`sphericalHeckeCharOfRep ρ hρ`. -/
theorem smul_eq_sphericalHeckeCharOfRep {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) F) V)
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    [Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))]
    (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)
    (v : Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)) :
    h • v = sphericalHeckeCharOfRep ρ hρ h • v :=
  (existsUnique_eigen_of_finrank_eq_one hρ h).choose_spec.1 v

/-- The unique Langlands--Satake parameter attached to an unramified smooth irreducible
`GL_n(F)`-representation `(ρ, V)`. -/
noncomputable def satakeParameterOfSphericalRep {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) F) V)
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    [Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))] :
    HeckeCosetModule.SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ :=
  (satakeParameterToHeckeAlgHom F n).symm (sphericalHeckeCharOfRep ρ hρ)

/-- Definitional unfolding of `satakeParameterOfSphericalRep`. -/
theorem satakeParameterOfSphericalRep_def {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) F) V)
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    [Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))] :
    satakeParameterOfSphericalRep ρ hρ =
      (satakeParameterToHeckeAlgHom F n).symm (sphericalHeckeCharOfRep ρ hρ) := by
  dsimp only [satakeParameterOfSphericalRep]

/-- Applying `satakeParameterToHeckeAlgHom` to `satakeParameterOfSphericalRep ρ hρ` recovers
`sphericalHeckeCharOfRep ρ hρ`. -/
@[simp, grind =]
theorem satakeParameterToHeckeAlgHom_satakeParameterOfSphericalRep {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) F) V)
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    [Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))] :
    satakeParameterToHeckeAlgHom F n (satakeParameterOfSphericalRep ρ hρ) =
      sphericalHeckeCharOfRep ρ hρ := by
  rw [satakeParameterOfSphericalRep_def, Equiv.apply_symm_apply]

/-- Every `K₀`-invariant vector in `(ρ, V)` is a Hecke eigenvector with eigenvalue
`satakeParameterOfSphericalRep ρ hρ`. -/
theorem smul_eq_satakeParameterOfSphericalRep {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) F) V)
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    [Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))]
    (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)
    (v : Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)) :
    h • v = (satakeParameterToHeckeAlgHom F n (satakeParameterOfSphericalRep ρ hρ) h) • v := by
  rw [satakeParameterToHeckeAlgHom_satakeParameterOfSphericalRep]
  exact smul_eq_sphericalHeckeCharOfRep ρ hρ h v

private lemma isMaximal_ker_algHom {A : Type*} [Ring A] [Algebra ℂ A] (η : A →ₐ[ℂ] ℂ) :
    (RingHom.ker η.toRingHom).IsMaximal := by
  rw [Ideal.isMaximal_def]
  refine ⟨fun htop ↦ one_ne_zero (α := ℂ) ((map_one η).symm.trans
    (htop.symm ▸ Submodule.mem_top : (1 : A) ∈ RingHom.ker η.toRingHom)), fun I hI ↦ ?_⟩
  obtain ⟨b, hbI, hbker⟩ := IsConcreteLE.exists_of_lt hI
  have hne : η b ≠ 0 := hbker
  have hmem : 1 - algebraMap ℂ A (η b)⁻¹ * b ∈ RingHom.ker η.toRingHom := by
    rw [RingHom.mem_ker]; change η (1 - algebraMap ℂ A (η b)⁻¹ * b) = 0
    rw [map_sub, map_one, map_mul, η.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      inv_mul_cancel₀ hne, sub_self]
  rw [Ideal.eq_top_iff_one, ← sub_add_cancel 1 (algebraMap ℂ A (η b)⁻¹ * b)]
  exact I.add_mem (hI.le hmem) (I.mul_mem_left _ hbI)

private noncomputable def quotientHeckeEquiv {A : Type*} [Ring A] [Algebra ℂ A] (η : A →ₐ[ℂ] ℂ) :
    (A ⧸ RingHom.ker η.toRingHom) ≃ₗ[ℂ] ℂ :=
  { ((RingHom.ker η.toRingHom).restrictScalars ℂ).liftQ (η.toLinearMap : A →ₗ[ℂ] ℂ)
      fun _ hx ↦ hx with
    invFun z := Submodule.Quotient.mk (algebraMap ℂ A z)
    left_inv x := by
      induction x using Submodule.Quotient.induction_on with | _ a =>
      change Submodule.Quotient.mk (algebraMap ℂ A (η a)) = Submodule.Quotient.mk a
      rw [Submodule.Quotient.eq]; change η (algebraMap ℂ A (η a) - a) = 0
      rw [map_sub, η.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    right_inv := η.commutes }

private lemma exists_smooth_irreducible_of_char_aux {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K₀ : OpenSubgroup G) (hK₀ : IsCompact (K₀ : Set G)) (K : Subgroup G)
    (hK : K₀.toSubgroup = K) [IsHeckeTriple (⊤ : Submonoid G) K K]
    [IsMulCommutative (𝕋 (⊤ : Submonoid G) K ℂ)]
    (hft : Algebra.FiniteType ℂ (𝕋 (⊤ : Submonoid G) K ℂ))
    (η : 𝕋 (⊤ : Submonoid G) K ℂ →ₐ[ℂ] ℂ) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ G V),
      ρ.IsSmooth ∧ ρ.IsIrreducible ∧ Nontrivial (Representation.invariants (ρ.comp K.subtype)) ∧
      Module.finrank ℂ (Representation.invariants (ρ.comp K.subtype)) = 1 ∧
      (∀ (h : 𝕋 (⊤ : Submonoid G) K ℂ) (v : Representation.invariants (ρ.comp K.subtype)),
        h • v = η h • v) ∧
      ∀ {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {ρ' : Representation ℂ G V'},
        ρ'.IsSmooth → [ρ'.IsIrreducible] →
        [Nontrivial (Representation.invariants (ρ'.comp K.subtype))] →
        (∀ (h : 𝕋 (⊤ : Submonoid G) K ℂ) (v : Representation.invariants (ρ'.comp K.subtype)),
          h • v = η h • v) → Nonempty (ρ.Equiv ρ') := by
  cases hK; let _ := hft
  let A := 𝕋 (⊤ : Submonoid G) (K₀ : Subgroup G) ℂ
  let 𝔪 : Ideal A := RingHom.ker η.toRingHom
  have h𝔪 : 𝔪.IsMaximal := isMaximal_ker_algHom η
  have hS_simple : IsSimpleModule A (A ⧸ 𝔪) := isSimpleModule_iff_isCoatom.mpr h𝔪.out
  have hnt_quot : Nontrivial (A ⧸ 𝔪) :=
    ⟨⟨Submodule.Quotient.mk 1, 0, fun h0 ↦ one_ne_zero (α := ℂ)
      ((map_one η).symm.trans ((Submodule.Quotient.mk_eq_zero _).mp h0))⟩⟩
  obtain ⟨V, instA, instM, ρ, hρ_sm, hρ_irr, ⟨φ⟩, huniq⟩ :=
    Representation.exists_smooth_irreducible_invariants_heckeLinearEquiv (k := ℂ) K₀ hK₀ (A ⧸ 𝔪)
  have hnt_V : Nontrivial (Representation.invariants (ρ.comp (K₀ : Subgroup G).subtype)) :=
    φ.toEquiv.nontrivial
  have hfin_V : Module.finrank ℂ (Representation.invariants (ρ.comp (K₀ : Subgroup G).subtype)) =
      1 :=
    (Representation.finrank_invariants_eq_one_iff_nontrivial_of_hecke_mul_comm hρ_sm K₀ hK₀).mpr
      hnt_V
  have hsmul_quot (h : A) (q : A ⧸ 𝔪) : h • q = η h • q := by
    induction q using Submodule.Quotient.induction_on with | _ c =>
    change Submodule.Quotient.mk (h * c) = η h • Submodule.Quotient.mk c
    rw [← algebraMap_smul A (η h), ← Submodule.Quotient.mk_smul, smul_eq_mul,
      Submodule.Quotient.eq]
    change η (h * c - algebraMap ℂ A (η h) * c) = 0
    rw [map_sub, map_mul, map_mul, η.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hsmul_V (h : A) (v : Representation.invariants (ρ.comp (K₀ : Subgroup G).subtype)) :
      h • v = η h • v := by
    apply φ.injective
    rw [φ.map_smul, hsmul_quot, ← algebraMap_smul A (η h), ← algebraMap_smul A (η h) v, φ.map_smul]
  refine ⟨V, instA, instM, ρ, hρ_sm, hρ_irr, hnt_V, hfin_V, hsmul_V, ?_⟩
  intro V' _ _ ρ' hρ'_sm hρ'_irr hnt_V' hsmul_V'
  have hfin_V' : Module.finrank ℂ (Representation.invariants (ρ'.comp (K₀ : Subgroup G).subtype)) =
      1 :=
    (Representation.finrank_invariants_eq_one_iff_nontrivial_of_hecke_mul_comm hρ'_sm K₀ hK₀).mpr
      hnt_V'
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Representation.invariants (ρ'.comp (K₀ : Subgroup G).subtype))
  let eQ := quotientHeckeEquiv η
  let eC := finrankOneEquiv hfin_V' v₀ hv₀
  let ψ : Representation.invariants (ρ'.comp (K₀ : Subgroup G).subtype) ≃ₗ[A] (A ⧸ 𝔪) :=
    { (eC.symm.trans eQ.symm) with
      map_smul' h v := by
        change eQ.symm (eC.symm (h • v)) = h • eQ.symm (eC.symm v)
        rw [hsmul_V' h v, hsmul_quot h, eC.symm.map_smul, eQ.symm.map_smul] }
  exact huniq hρ'_sm ⟨ψ⟩

/-- **Realization and uniqueness of unramified irreducible `GL_n(F)`-representations**: every
Satake parameter `s` is realized by a smooth irreducible `GL_n(F)`-representation `(ρ, V)` with
`dim_ℂ(V^{K₀}) = 1` and eigenvalue character `satakeParameterToHeckeAlgHom F n s`, unique up to
`GL_n(F)`-equivalence. -/
theorem exists_smooth_irreducible_of_satakeParameter {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (s : HeckeCosetModule.SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ (GL (Fin n) F) V),
      ρ.IsSmooth ∧ ρ.IsIrreducible ∧
      Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)) ∧
      Module.finrank ℂ
        (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)) = 1 ∧
      (∀ (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)
          (v : Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)),
        h • v = (satakeParameterToHeckeAlgHom F n s h) • v) ∧
      ∀ {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {ρ' : Representation ℂ (GL (Fin n) F) V'},
        ρ'.IsSmooth → [ρ'.IsIrreducible] →
        [Nontrivial (Representation.invariants (ρ'.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))] →
        (∀ (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)
          (v : Representation.invariants (ρ'.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)),
          h • v = (satakeParameterToHeckeAlgHom F n s h) • v) →
        Nonempty (ρ.Equiv ρ') :=
  let _ : IsMulCommutative
      (𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :=
    ⟨⟨heckeRing_gl_mul_comm⟩⟩
  exists_smooth_irreducible_of_char_aux (integralOpenSubgroup F n)
    (isCompact_integralOpenSubgroup F n) (integralSubgroup (Fin n) 𝒪[F])
    (integralOpenSubgroup_toSubgroup (F := F) n) (finiteType_glHeckeRing F n)
    (satakeParameterToHeckeAlgHom F n s)

private lemma equiv_of_heckeChar_eq_aux {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K₀ : OpenSubgroup G) (hK₀ : IsCompact (K₀ : Set G)) (K : Subgroup G)
    (hK : K₀.toSubgroup = K) {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) [ρ₁.IsIrreducible] [ρ₂.IsIrreducible]
    [IsHeckeTriple (⊤ : Submonoid G) K K]
      [Nontrivial (Representation.invariants (ρ₁.comp K.subtype))]
    (φ : Representation.invariants (ρ₁.comp K.subtype) ≃ₗ[𝕋 (⊤ : Submonoid G) K ℂ]
      Representation.invariants (ρ₂.comp K.subtype)) : Nonempty (ρ₁.Equiv ρ₂) := by
  cases hK; exact Representation.equiv_of_invariants_heckeLinearEquiv hρ₁ hρ₂ K₀ hK₀ φ

/-- **Classification of unramified irreducible `GL_n(F)`-representations**: two smooth irreducible
representations with nontrivial `K₀`-invariants are `GL_n(F)`-equivalent iff their Satake
parameters agree. -/
theorem equiv_of_satakeParameter_eq {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ (GL (Fin n) F) V₁} {ρ₂ : Representation ℂ (GL (Fin n) F) V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) [ρ₁.IsIrreducible] [ρ₂.IsIrreducible]
    [Nontrivial (Representation.invariants (ρ₁.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))]
    [Nontrivial (Representation.invariants (ρ₂.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))] :
    Nonempty (ρ₁.Equiv ρ₂) ↔
      satakeParameterOfSphericalRep ρ₁ hρ₁ = satakeParameterOfSphericalRep ρ₂ hρ₂ := by
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun heq ↦ ?_⟩
  · rw [satakeParameterOfSphericalRep_def, satakeParameterOfSphericalRep_def]
    refine congrArg (satakeParameterToHeckeAlgHom F n).symm (AlgHom.ext fun h ↦ ?_)
    let φ := e.invariantsHeckeLinearEquiv (K := K₀)
    obtain ⟨v₁, hv₁⟩ := exists_ne (0 : Representation.invariants (ρ₁.comp K₀.subtype))
    have hv₂ : φ v₁ ≠ 0 := fun h0 ↦ hv₁ (φ.injective (h0.trans (map_zero φ).symm))
    have hact : (sphericalHeckeCharOfRep ρ₁ hρ₁ h - sphericalHeckeCharOfRep ρ₂ hρ₂ h) • φ v₁ =
        0 := by
      rw [sub_smul, ← smul_eq_sphericalHeckeCharOfRep ρ₂ hρ₂ h (φ v₁), ← φ.map_smul,
        smul_eq_sphericalHeckeCharOfRep ρ₁ hρ₁ h v₁, ← algebraMap_smul (𝕋 ⊤ K₀ ℂ) _ v₁,
        φ.map_smul, algebraMap_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hact).resolve_right hv₂)
  · have hchar : sphericalHeckeCharOfRep ρ₁ hρ₁ = sphericalHeckeCharOfRep ρ₂ hρ₂ := by
      simpa using congrArg (satakeParameterToHeckeAlgHom F n) heq
    obtain ⟨v₁, hv₁⟩ := exists_ne (0 : Representation.invariants (ρ₁.comp K₀.subtype))
    obtain ⟨v₂, hv₂⟩ := exists_ne (0 : Representation.invariants (ρ₂.comp K₀.subtype))
    let e₁ := finrankOneEquiv (finrank_invariants_eq_one_of_isSmooth_isIrreducible hρ₁) v₁ hv₁
    let e₂ := finrankOneEquiv (finrank_invariants_eq_one_of_isSmooth_isIrreducible hρ₂) v₂ hv₂
    let ψ : Representation.invariants (ρ₁.comp K₀.subtype) ≃ₗ[𝕋 ⊤ K₀ ℂ]
        Representation.invariants (ρ₂.comp K₀.subtype) :=
      { (e₁.symm.trans e₂) with
        map_smul' h v := by
          change e₂ (e₁.symm (h • v)) = h • e₂ (e₁.symm v)
          rw [smul_eq_sphericalHeckeCharOfRep ρ₁ hρ₁ h v,
            smul_eq_sphericalHeckeCharOfRep ρ₂ hρ₂ h (e₂ (e₁.symm v)), hchar,
            e₁.symm.map_smul, e₂.map_smul] }
    exact equiv_of_heckeChar_eq_aux (integralOpenSubgroup F n) (isCompact_integralOpenSubgroup F n)
      K₀ (integralOpenSubgroup_toSubgroup (F := F) n) hρ₁ hρ₂ ψ

end UnramifiedRepresentations

/-! ### 4. Simple `Unitization ℂ (SmoothHeckeConv F n)`-Module Corner Correspondence -/

section UnitizationCorner

/-- Every Satake parameter `s` defines a simple left `Unitization ℂ (SmoothHeckeConv F n)`-module
via `he.sphericalSimpleQuotient (RingHom.ker ω)`. -/
theorem satakeParameterToUnitizationSimple (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (s : HeckeCosetModule.SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ) :
    IsSimpleModule (Unitization ℂ (SmoothHeckeConv F n))
      ((isIdempotentElem_sphericalIdempotent (F := F) (n := n)).sphericalSimpleQuotient
        (RingHom.ker ((satakeParameterToHeckeAlgHom F n s).comp
          (sphericalCornerAlgEquiv F n).toAlgHom))) :=
  IsIdempotentElem.isSimpleModule_sphericalSimpleQuotient _

/-- Over `Unitization ℂ (SmoothHeckeConv F n)`, the Satake parameter recovered from
`he.sphericalSimpleQuotient (RingHom.ker ω)` equals `s`. -/
theorem satakeChar_of_unitizationSimpleQuotient (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (s : HeckeCosetModule.SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ) :
    let he := isIdempotentElem_sphericalIdempotent (F := F) (n := n)
    let _ : Algebra.FiniteType ℂ he.Corner :=
      (finiteType_glHeckeRing F n).equiv (sphericalCornerAlgEquiv F n).symm
    let hcomm : ∀ a b : he.Corner, a * b = b * a := fun a b ↦
      (sphericalCornerAlgEquiv F n).injective (by rw [map_mul, map_mul, heckeRing_gl_mul_comm])
    let ω := (satakeParameterToHeckeAlgHom F n s).comp (sphericalCornerAlgEquiv F n).toAlgHom
    (satakeParameterToHeckeAlgHom F n).symm
      ((IsIdempotentElem.sphericalChar ℂ he hcomm
        (he.sphericalSimpleQuotient (RingHom.ker ω))).comp
        (sphericalCornerAlgEquiv F n).symm.toAlgHom) = s := by
  extract_lets he _ hcomm ω
  rw [IsIdempotentElem.sphericalChar_sphericalSimpleQuotient_ker ℂ he hcomm ω]
  have hcomp : ω.comp (sphericalCornerAlgEquiv F n).symm.toAlgHom =
      satakeParameterToHeckeAlgHom F n s := by
    ext h; simp only [ω, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rw [hcomp, Equiv.symm_apply_apply]

/-- Two simple left `Unitization ℂ (SmoothHeckeConv F n)`-modules with nontrivial
`1_{K₀}`-subspaces are isomorphic if and only if their Satake parameters agree. -/
theorem nonempty_linearEquiv_unitization_iff_satakeParameter_eq {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [Module (Unitization ℂ (SmoothHeckeConv F n)) V₁]
    [IsScalarTower ℂ (Unitization ℂ (SmoothHeckeConv F n)) V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    [Module (Unitization ℂ (SmoothHeckeConv F n)) V₂]
    [IsScalarTower ℂ (Unitization ℂ (SmoothHeckeConv F n)) V₂]
    [IsSimpleModule (Unitization ℂ (SmoothHeckeConv F n)) V₁]
    [IsSimpleModule (Unitization ℂ (SmoothHeckeConv F n)) V₂]
    [Nontrivial (IsIdempotentElem.sphericalSubmodule ℂ (sphericalIdempotent F n) V₁)]
    [Nontrivial (IsIdempotentElem.sphericalSubmodule ℂ (sphericalIdempotent F n) V₂)] :
    let he := isIdempotentElem_sphericalIdempotent (F := F) (n := n)
    let _ : Algebra.FiniteType ℂ he.Corner :=
      (finiteType_glHeckeRing F n).equiv (sphericalCornerAlgEquiv F n).symm
    let hcomm : ∀ a b : he.Corner, a * b = b * a := fun a b ↦
      (sphericalCornerAlgEquiv F n).injective (by rw [map_mul, map_mul, heckeRing_gl_mul_comm])
    Nonempty (V₁ ≃ₗ[Unitization ℂ (SmoothHeckeConv F n)] V₂) ↔
      (satakeParameterToHeckeAlgHom F n).symm
          ((IsIdempotentElem.sphericalChar ℂ he hcomm V₁).comp
            (sphericalCornerAlgEquiv F n).symm.toAlgHom) =
        (satakeParameterToHeckeAlgHom F n).symm
          ((IsIdempotentElem.sphericalChar ℂ he hcomm V₂).comp
            (sphericalCornerAlgEquiv F n).symm.toAlgHom) := by
  extract_lets he _ hcomm
  rw [IsIdempotentElem.nonempty_linearEquiv_iff_sphericalChar_eq ℂ (he := he) hcomm]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hcomp := congrArg (fun θ ↦ θ.comp (sphericalCornerAlgEquiv F n).toAlgHom)
    ((satakeParameterToHeckeAlgHom F n).symm.injective h)
  ext b; simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
    AlgHom.congr_fun hcomp b

end UnitizationCorner

/-! ### 5. Compatibility with `UnramifiedPrincipalSeries` and `GL_3(ℚ_[2])` Witness -/

section PrincipalSeriesCompatibility

/-- The normalized spherical vector `sphericalSection F χ` in `unramifiedPrincipalSeries F χ`
realizes the Satake parameter `SatakeParameter.mk χ`. -/
theorem unramifiedPrincipalSeries_realizes_satakeParameter {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    h • sphericalSection F χ =
      (satakeParameterToHeckeAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ) h) •
        sphericalSection F χ := by
  rw [unramifiedPrincipalSeries_hecke_eigenvalue, satakeParameterToHeckeAlgHom_mk,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← unramifiedSatakeEval_wInvariantSubalgebra,
    coe_glHeckeSatakeAlgEquiv_apply]

/-- The `K₀`-invariant Hecke modules of `unramifiedPrincipalSeries F χ₁` and `χ₂` are isomorphic
iff `χ₁` and `χ₂` define the same `SatakeParameter` (i.e. lie in the same `S_n`-orbit). -/
theorem unramifiedPrincipalSeries_invariants_equiv_iff {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (χ₁ χ₂ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    Nonempty (Representation.invariants ((unramifiedPrincipalSeries F χ₁).comp
        (integralSubgroup (Fin n) 𝒪[F]).subtype) ≃ₗ[𝕋 (⊤ : Submonoid (GL (Fin n) F))
        (integralSubgroup (Fin n) 𝒪[F]) ℂ]
      Representation.invariants ((unramifiedPrincipalSeries F χ₂).comp
        (integralSubgroup (Fin n) 𝒪[F]).subtype)) ↔
      HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin n)) χ₁ =
        HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin n)) χ₂ := by
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hmk ↦ ?_⟩
  · apply (satakeParameterToHeckeAlgHom F n).injective; ext h
    have hact : ∀ w : Representation.invariants ((unramifiedPrincipalSeries F χ₂).comp K₀.subtype),
        h • w = (satakeParameterToHeckeAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ₂) h) • w :=
      fun w ↦ by rw [eq_eval_one_smul_sphericalSection w, smul_comm h,
        unramifiedPrincipalSeries_realizes_satakeParameter, smul_comm _ (w.1.1 1)]
    have hne : φ (sphericalSection F χ₁) ≠ 0 := fun h0 ↦
      sphericalSection_ne_zero F χ₁ (φ.injective (h0.trans (map_zero φ).symm))
    have hsub : (satakeParameterToHeckeAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ₁) h -
        satakeParameterToHeckeAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ₂) h) •
          φ (sphericalSection F χ₁) = 0 := by
      rw [sub_smul, ← hact (φ (sphericalSection F χ₁)), ← φ.map_smul,
        unramifiedPrincipalSeries_realizes_satakeParameter,
        ← algebraMap_smul (𝕋 ⊤ K₀ ℂ) _ (sphericalSection F χ₁), φ.map_smul, algebraMap_smul,
        sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
  · have heq : satakeParameterToHeckeAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ₁) =
        satakeParameterToHeckeAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ₂) :=
      congrArg (satakeParameterToHeckeAlgHom F n) hmk
    refine ⟨{
      toFun v := (v.1.1 1) • sphericalSection F χ₂
      invFun w := (w.1.1 1) • sphericalSection F χ₁
      map_add' _ _ := by simp only [Submodule.coe_add, Pi.add_apply, add_smul]
      map_smul' h v := by
        have h1 : (h • v).1.1 1 =
            satakeParameterToHeckeAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ₁) h *
              v.1.1 1 := by
          conv_lhs => rw [eq_eval_one_smul_sphericalSection v, smul_comm h,
            unramifiedPrincipalSeries_realizes_satakeParameter]
          simp [coe_sphericalSection_apply, sphericalSectionFun_one, mul_comm]
        change ((h • v).1.1 1) • sphericalSection F χ₂ = h • ((v.1.1 1) • sphericalSection F χ₂)
        rw [h1, heq, smul_comm h, unramifiedPrincipalSeries_realizes_satakeParameter, mul_comm,
          ← smul_smul]
      left_inv v := by simpa [coe_sphericalSection_apply, sphericalSectionFun_one] using
        (eq_eval_one_smul_sphericalSection v).symm
      right_inv w := by simpa [coe_sphericalSection_apply, sphericalSectionFun_one] using
        (eq_eval_one_smul_sphericalSection w).symm }⟩

end PrincipalSeriesCompatibility

section PadicWitness

private lemma padic_witness_swap_orbit (α₁ α₂ : Fin 3 → ℂˣ)
    (h0 : (α₁ 0 : ℂ) = (α₂ 1 : ℂ)) (h1 : (α₁ 1 : ℂ) = (α₂ 0 : ℂ))
    (h2 : (α₁ 2 : ℂ) = (α₂ 2 : ℂ)) :
    HeckeCosetModule.wOrbitChar (Equiv.swap (0 : Fin 3) 1) (unramifiedTorusChar α₁) =
      unramifiedTorusChar α₂ := by
  refine MonoidHom.ext fun ν ↦ Units.ext ?_
  rw [HeckeCosetModule.wOrbitChar_apply]
  simp only [unramifiedTorusChar_apply, HeckeCosetModule.perm_smul_multiplicative_apply,
    Equiv.Perm.inv_def, Equiv.symm_swap, Fin.prod_univ_three, Fin.isValue]
  have hsw0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hsw1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simp only [hsw0, hsw1, hsw2, h0, h1, h2]; ring

private lemma padic_witness_eval_T1 (π₂ : ℚ_[2]ˣ) (hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂)
    (α : Fin 3 → ℂˣ) :
    satakeParameterToHeckeAlgHom ℚ_[2] 3
        (HeckeCosetModule.SatakeParameter.mk (unramifiedTorusChar α))
        (Matrix.GeneralLinearGroup.minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1) =
      2 * ((α 0 : ℂ) + (α 1 : ℂ) + (α 2 : ℂ)) := by
  have hT₁ := satakeTransform_minusculeHecke_eq_esymm (F := ℚ_[2]) (n := 3) (k := 1) hπ₂
    (by decide)
  have hsq : (Real.sqrt (Nat.card 𝓀[ℚ_[2]] : ℝ) : ℂ) ^ (1 * (3 - 1)) = 2 := by
    rw [show 1 * (3 - 1) = 2 * 1 by decide, sqrt_natCard_residueField_pow_two_mul,
      _root_.Padic.natCard_residueField, pow_one]; norm_num
  rw [hsq] at hT₁
  rw [satakeParameterToHeckeAlgHom_mk, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ← unramifiedSatakeEval_wInvariantSubalgebra, coe_glHeckeSatakeAlgEquiv_apply, hT₁, map_smul,
    smul_eq_mul, unramifiedSatakeEval_def, wOrbitAlgHom_laurentOfMvPoly, MvPolynomial.esymm_one,
    map_sum, Fin.sum_univ_three]
  simp only [MvPolynomial.aeval_X, basisCoweight, unramifiedTorusChar_ofAdd_single, zpow_one]

/-- **Concrete `GL_3(ℚ_[2])` Satake orbit parameterization witness**: verifies `S_3`-orbit
identification, eigenvalue separation on `T_1`, unramified irreducible realization, and
compatibility with `unramifiedPrincipalSeries`. -/
private theorem exists_satakeOrbitParameterization_padic_witness :
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let α₁ : Fin 3 → ℂˣ := ![1, Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
    let α₂ : Fin 3 → ℂˣ := ![Units.mk0 2 (by norm_num), 1, Units.mk0 3 (by norm_num)]
    let α₃ : Fin 3 → ℂˣ := ![1, 1, Units.mk0 5 (by norm_num)]
    let χ₁ := unramifiedTorusChar α₁; let χ₂ := unramifiedTorusChar α₂
    let χ₃ := unramifiedTorusChar α₃
    let T₁ := Matrix.GeneralLinearGroup.minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1
    χ₁ ≠ χ₂ ∧
      HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) χ₁ =
        HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) χ₂ ∧
      satakeParameterToHeckeAlgHom ℚ_[2] 3 (HeckeCosetModule.SatakeParameter.mk χ₁) T₁ = 12 ∧
      satakeParameterToHeckeAlgHom ℚ_[2] 3 (HeckeCosetModule.SatakeParameter.mk χ₃) T₁ = 14 ∧
      HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) χ₁ ≠
        HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) χ₃ ∧
      (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
          (ρ : Representation ℂ (GL (Fin 3) ℚ_[2]) V),
        ρ.IsSmooth ∧ ρ.IsIrreducible ∧
        Nontrivial
          (Representation.invariants (ρ.comp (integralSubgroup (Fin 3) 𝒪[ℚ_[2]]).subtype)) ∧
        Module.finrank ℂ
          (Representation.invariants (ρ.comp (integralSubgroup (Fin 3) 𝒪[ℚ_[2]]).subtype)) = 1 ∧
        ∀ (h : 𝕋 (⊤ : Submonoid (GL (Fin 3) ℚ_[2])) (integralSubgroup (Fin 3) 𝒪[ℚ_[2]]) ℂ)
          (v : Representation.invariants (ρ.comp (integralSubgroup (Fin 3) 𝒪[ℚ_[2]]).subtype)),
          h • v = (satakeParameterToHeckeAlgHom ℚ_[2] 3
            (HeckeCosetModule.SatakeParameter.mk χ₁) h) • v) ∧
      T₁ • sphericalSection ℚ_[2] χ₁ = (12 : ℂ) • sphericalSection ℚ_[2] χ₁ := by
  extract_lets π₂ α₁ α₂ α₃ χ₁ χ₂ χ₃ T₁
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  have hχ_ne : χ₁ ≠ χ₂ := fun h ↦ by
    have h0 := congrArg (fun χ : Multiplicative (Fin 3 → ℤ) →* ℂˣ ↦
      (χ (ofAdd (Pi.single 0 (1 : ℤ))) : ℂ)) h
    simp only [χ₁, χ₂, unramifiedTorusChar_ofAdd_single, zpow_one] at h0; norm_num [α₁, α₂] at h0
  have hmk_eq : HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) χ₁ =
      HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) χ₂ :=
    HeckeCosetModule.SatakeParameter.mk_eq_mk_iff.mpr ⟨Equiv.swap 0 1,
      padic_witness_swap_orbit α₁ α₂
        (by norm_num [α₁, α₂]) (by norm_num [α₁, α₂]) (by norm_num [α₁, α₂])⟩
  have hev₁ : satakeParameterToHeckeAlgHom ℚ_[2] 3 (HeckeCosetModule.SatakeParameter.mk χ₁) T₁ =
      12 := by rw [padic_witness_eval_T1 π₂ hπ₂ α₁]; norm_num [α₁]
  have hev₃ : satakeParameterToHeckeAlgHom ℚ_[2] 3 (HeckeCosetModule.SatakeParameter.mk χ₃) T₁ =
      14 := by rw [padic_witness_eval_T1 π₂ hπ₂ α₃]; norm_num [α₃]
  have hmk_ne : HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) χ₁ ≠
      HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) χ₃ := fun h ↦ by
    have he := congrArg (fun s ↦ satakeParameterToHeckeAlgHom ℚ_[2] 3 s T₁) h
    rw [hev₁, hev₃] at he; norm_num at he
  obtain ⟨V, instA, instM, ρ, hρ_sm, hρ_irr, hnt_V, hfin_V, hsmul_V, -⟩ :=
    exists_smooth_irreducible_of_satakeParameter.{0, 0} (F := ℚ_[2]) (n := 3)
      (HeckeCosetModule.SatakeParameter.mk χ₁)
  have hps : T₁ • sphericalSection ℚ_[2] χ₁ = (12 : ℂ) • sphericalSection ℚ_[2] χ₁ := by
    rw [unramifiedPrincipalSeries_realizes_satakeParameter, hev₁]
  exact ⟨hχ_ne, hmk_eq, hev₁, hev₃, hmk_ne,
    ⟨V, instA, instM, ρ, hρ_sm, hρ_irr, hnt_V, hfin_V, hsmul_V⟩, hps⟩

end PadicWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
