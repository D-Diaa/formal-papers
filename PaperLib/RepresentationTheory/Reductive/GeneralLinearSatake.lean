module

public import PaperLib.RepresentationTheory.Reductive.SatakeInvariance
public import Mathlib.NumberTheory.Padics.LocalField

import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Data.Sym.Basic
import TauCeti.NumberTheory.LocalField.Padic

/-!
# The Satake Isomorphism and Character Parameterization for $\mathrm{GL}_n(F)$

Building on `SatakeInvariance`, we assemble the canonical Satake isomorphism for $\mathrm{GL}_n(F)$
over any nonarchimedean local field `F`:

* `Matrix.GeneralLinearGroup.glSatakeAlgEquiv`: the `ℂ`-algebra equivalence
  `𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ ≃ₐ[ℂ]`
  `wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ))` for all `n : ℕ`.
* `Matrix.GeneralLinearGroup.glSatakeAlgHomEquiv`: the induced bijection on `ℂ`-algebra
  characters.
* `HeckeCosetModule.wOrbitAlgHom_eq_iff_exists_wOrbitChar` and
  `HeckeCosetModule.exists_wOrbitAlgHom_eq_of_isAlgClosed`: complete classification of
  `R`-algebra homomorphisms `R[X_*(T)]^{S_n} →ₐ[R] S` into an algebraically closed field `S`
  via Satake parameters `Multiplicative (Fin n → ℤ) →* Sˣ` up to `Equiv.Perm (Fin n)`-conjugacy.
* `Matrix.GeneralLinearGroup.glSatakeAlgEquiv_one_witness` and
  `Matrix.GeneralLinearGroup.glSatakeAlgEquiv_two_witness`: explicit non-trivial Satake
  evaluations over `ℚ_[2]` in ranks `1` and `2`.

## Main declarations

* `Matrix.GeneralLinearGroup.glSatakeAlgEquiv`,
  `Matrix.GeneralLinearGroup.coe_glSatakeAlgEquiv_apply`
* `Matrix.GeneralLinearGroup.glSatakeAlgHomEquiv`,
  `Matrix.GeneralLinearGroup.glSatakeAlgHomEquiv_apply`,
  `Matrix.GeneralLinearGroup.glSatakeAlgHomEquiv_symm_apply`
* `HeckeCosetModule.wOrbitAlgHom_eq_iff_exists_wOrbitChar`,
  `HeckeCosetModule.exists_wOrbitAlgHom_eq_of_isAlgClosed`
* `Matrix.GeneralLinearGroup.glSatakeAlgEquiv_one_witness`,
  `Matrix.GeneralLinearGroup.glSatakeAlgEquiv_two_witness`
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open scoped Pointwise HeckeCosetModule

namespace Matrix.GeneralLinearGroup

section SatakeIsomorphism

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Satake isomorphism for `GL_n(F)`**: for every `n : ℕ`, the Satake transform induces a
`ℂ`-algebra isomorphism from the spherical Hecke algebra
`𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ` onto the `S_n`-invariant
Laurent polynomial subalgebra
`wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ))`. -/
noncomputable def glSatakeAlgEquiv (n : ℕ) :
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
    (satakeTransform_mem_wInvariantSubalgebra (F := F) n)
    (cartanBasis (F := F) n ℂ hπ)
    (HeckeCosetModule.existsUnique_perm_smul_eq_of_dominantSet n)
    (HeckeCosetModule.finite_dominantCoweightSet_le (n := n))
    (isUnit_satakeTransform_coeff_self (F := F) (R := ℂ)
      (fun _ hm ↦ Ne.isUnit (Nat.cast_ne_zero.mpr hm.ne')) hπ (modularHalfChar F n))
    (satakeTransform_coeff_mem_le (F := F) (R := ℂ) hπ (modularHalfChar F n))

/-- Coercion of `Matrix.GeneralLinearGroup.glSatakeAlgEquiv` to `MonoidAlgebra ℂ`. -/
@[simp, grind =]
theorem coe_glSatakeAlgEquiv_apply {n : ℕ}
    (f : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    ((glSatakeAlgEquiv F n f : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ))) : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) =
      HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n) f := by
  dsimp [glSatakeAlgEquiv]; rw [HeckeCosetModule.coe_satakeAlgEquiv_apply]

/-- Canonical equivalence between `ℂ`-algebra homomorphisms on the `S_n`-invariant Laurent
polynomial algebra and `ℂ`-algebra homomorphisms on the spherical Hecke algebra of `GL_n(F)`. -/
noncomputable def glSatakeAlgHomEquiv (n : ℕ) (S : Type*) [Semiring S] [Algebra ℂ S] :
    (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) →ₐ[ℂ] S) ≃
      (𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₐ[ℂ] S) :=
  HeckeCosetModule.satakeAlgHomEquiv S (glSatakeAlgEquiv F n)

/-- Forward evaluation of `Matrix.GeneralLinearGroup.glSatakeAlgHomEquiv`. -/
@[simp, grind =]
theorem glSatakeAlgHomEquiv_apply {n : ℕ} {S : Type*} [Semiring S] [Algebra ℂ S]
    (θ : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ)) →ₐ[ℂ] S)
    (f : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    glSatakeAlgHomEquiv F n S θ f = θ (glSatakeAlgEquiv F n f) := by
  dsimp [glSatakeAlgHomEquiv]; rw [HeckeCosetModule.satakeAlgHomEquiv_apply]

/-- Inverse evaluation of `Matrix.GeneralLinearGroup.glSatakeAlgHomEquiv`. -/
@[simp, grind =]
theorem glSatakeAlgHomEquiv_symm_apply {n : ℕ} {S : Type*} [Semiring S] [Algebra ℂ S]
    (η : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₐ[ℂ] S)
    (p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ))) :
    (glSatakeAlgHomEquiv F n S).symm η p = η ((glSatakeAlgEquiv F n).symm p) := by
  dsimp [glSatakeAlgHomEquiv]; rw [HeckeCosetModule.satakeAlgHomEquiv_symm_apply]

end SatakeIsomorphism

end Matrix.GeneralLinearGroup

namespace HeckeCosetModule

section SymmetricLaurent

private noncomputable def basisVec {n : ℕ} (i : Fin n) : Multiplicative (Fin n → ℤ) :=
  Multiplicative.ofAdd (Pi.single i (1 : ℤ))

private noncomputable def detVec (n : ℕ) : Multiplicative (Fin n → ℤ) :=
  Multiplicative.ofAdd fun _ ↦ (1 : ℤ)

private lemma perm_smul_basisVec {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    w • basisVec i = basisVec (w i) := by
  apply Multiplicative.toAdd.injective; ext j
  rw [perm_smul_multiplicative_apply]
  simp only [basisVec, toAdd_ofAdd, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

private lemma perm_smul_detVec {n : ℕ} (w : Equiv.Perm (Fin n)) : w • detVec n = detVec n := by
  apply Multiplicative.toAdd.injective; ext j
  simp [detVec, perm_smul_multiplicative_apply]

private lemma prod_basisVec_pow {n : ℕ} (d : Fin n → ℕ) :
    (∏ i : Fin n, basisVec i ^ d i) = Multiplicative.ofAdd fun i ↦ (d i : ℤ) := by
  apply Multiplicative.toAdd.injective; ext j
  simp [basisVec, toAdd_prod, Pi.single_apply]

private lemma prod_basisVec_eq_detVec (n : ℕ) : (∏ i : Fin n, basisVec i) = detVec n := by
  simpa [detVec] using prod_basisVec_pow (fun _ : Fin n ↦ 1)

private lemma mul_detVec_pow {n : ℕ} (k : ℕ) (ν : Multiplicative (Fin n → ℤ)) :
    detVec n ^ k * ν = Multiplicative.ofAdd fun i ↦ (k : ℤ) + Multiplicative.toAdd ν i := by
  apply Multiplicative.toAdd.injective; ext i
  simp [detVec]

private lemma char_eq_of_eq_basisVec {n : ℕ} {S : Type*} [CommMonoid S]
    {χ₁ χ₂ : Multiplicative (Fin n → ℤ) →* Sˣ}
    (h : ∀ i : Fin n, χ₁ (basisVec i) = χ₂ (basisVec i)) : χ₁ = χ₂ := by
  refine MonoidHom.ext fun ν ↦ ?_
  have hdecomp : ν = ∏ i : Fin n, basisVec i ^ (Multiplicative.toAdd ν i) := by
    apply Multiplicative.toAdd.injective; ext j
    simp [basisVec, toAdd_prod, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [map_prod, map_zpow]
  exact Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ (Multiplicative.toAdd ν i)) (h i)

private noncomputable def laurentOfPoly (n : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin n) R →ₐ[R] MonoidAlgebra R (Multiplicative (Fin n → ℤ)) :=
  MvPolynomial.aeval fun i : Fin n ↦ MonoidAlgebra.single (basisVec i) (1 : R)

private lemma laurentOfPoly_monomial {n : ℕ} {R : Type*} [CommSemiring R]
    (d : Fin n →₀ ℕ) (r : R) :
    laurentOfPoly n R (MvPolynomial.monomial d r) =
      MonoidAlgebra.single (Multiplicative.ofAdd fun i ↦ (d i : ℤ)) r := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    Finsupp.prod, map_prod]
  simp_rw [map_pow, laurentOfPoly, MvPolynomial.aeval_X, MonoidAlgebra.single_pow, one_pow]
  have hprod : (∏ i ∈ d.support, basisVec i ^ d i) =
      Multiplicative.ofAdd fun i ↦ (d i : ℤ) := by
    rw [← prod_basisVec_pow d]
    refine Finset.prod_subset (f := fun i : Fin n ↦ basisVec i ^ d i)
      (Finset.subset_univ d.support) fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [MonoidAlgebra.prod_single, hprod, Finset.prod_const_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, _root_.one_mul, MonoidAlgebra.smul_single',
    _root_.mul_one]

private lemma laurentOfPoly_coeff {n : ℕ} {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    (laurentOfPoly n R Q).coeff (Multiplicative.ofAdd fun i ↦ (d i : ℤ)) = Q.coeff d := by
  have hinj : Function.Injective (fun e : Fin n →₀ ℕ ↦
      Multiplicative.ofAdd fun i ↦ (e i : ℤ)) := fun e₁ e₂ he ↦ by
    ext i; exact Int.ofNat.inj (congrFun (congrArg Multiplicative.toAdd he) i)
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [laurentOfPoly_monomial, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hcongr : (∑ d' ∈ Q.support,
      if (Multiplicative.ofAdd fun i ↦ (d' i : ℤ)) =
          (Multiplicative.ofAdd fun i ↦ (d i : ℤ)) then Q.coeff d' else 0) =
      ∑ d' ∈ Q.support, if d' = d then Q.coeff d' else 0 :=
    Finset.sum_congr rfl fun d' _ ↦ if_congr hinj.eq_iff rfl rfl
  rw [hcongr, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

private lemma laurentOfPoly_injective (n : ℕ) (R : Type*) [CommSemiring R] :
    Function.Injective (laurentOfPoly n R) := fun P Q hPQ ↦ by
  ext d
  rw [← laurentOfPoly_coeff P d, ← laurentOfPoly_coeff Q d, hPQ]

private lemma laurentOfPoly_rename {n : ℕ} {R : Type*} [CommSemiring R]
    (w : Equiv.Perm (Fin n)) (Q : MvPolynomial (Fin n) R) :
    MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ)) w)
        (laurentOfPoly n R Q) =
      laurentOfPoly n R (MvPolynomial.rename w Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.rename_X, laurentOfPoly,
      MvPolynomial.aeval_X]
    simp [perm_smul_basisVec]

private noncomputable def symmToWInv (n : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial.symmetricSubalgebra (Fin n) R →ₐ[R]
      wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)) where
  toFun p := ⟨laurentOfPoly n R p.1, by
    rw [mem_wInvariantSubalgebra_domCongr]; intro w
    rw [laurentOfPoly_rename, (MvPolynomial.mem_symmetricSubalgebra p.1).mp p.2 w]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext ((laurentOfPoly n R).commutes r)

private lemma coe_symmToWInv_apply (n : ℕ) (R : Type*) [CommSemiring R]
    (p : MvPolynomial.symmetricSubalgebra (Fin n) R) :
    (symmToWInv n R p : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) = laurentOfPoly n R p.1 :=
  rfl

private noncomputable def detElem (n : ℕ) (R : Type*) [CommSemiring R] :
    wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)) :=
  ⟨MonoidAlgebra.single (detVec n) (1 : R), by
    rw [mem_wInvariantSubalgebra_iff]; intro w ν
    have hiff : detVec n = w • ν ↔ detVec n = ν :=
      ⟨fun h ↦ by rw [← inv_smul_smul w ν, ← h, perm_smul_detVec],
       fun h ↦ by rw [← h, perm_smul_detVec]⟩
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, hiff]⟩

private noncomputable def detElemInv (n : ℕ) (R : Type*) [CommSemiring R] :
    wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)) :=
  ⟨MonoidAlgebra.single (detVec n)⁻¹ (1 : R), by
    rw [mem_wInvariantSubalgebra_iff]; intro w ν
    have hiff : (detVec n)⁻¹ = w • ν ↔ (detVec n)⁻¹ = ν :=
      ⟨fun h ↦ by rw [← inv_smul_smul w ν, ← h, smul_inv', perm_smul_detVec],
       fun h ↦ by rw [← h, smul_inv', perm_smul_detVec]⟩
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, hiff]⟩

private lemma detElem_mul_detElemInv (n : ℕ) (R : Type*) [CommSemiring R] :
    detElem n R * detElemInv n R = 1 := by
  apply Subtype.ext
  change MonoidAlgebra.single (detVec n) (1 : R) * MonoidAlgebra.single (detVec n)⁻¹ (1 : R) = 1
  rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, _root_.mul_one]; rfl

private lemma symmToWInv_esymm_last (n : ℕ) (R : Type*) [CommSemiring R] :
    symmToWInv n R ⟨MvPolynomial.esymm (Fin n) R n, MvPolynomial.esymm_isSymmetric _ _ n⟩ =
      detElem n R := by
  apply Subtype.ext; rw [coe_symmToWInv_apply]
  change laurentOfPoly n R (MvPolynomial.esymm (Fin n) R n) = MonoidAlgebra.single (detVec n) 1
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.mem_singleton, Finset.subset_univ, true_and]
    exact ⟨fun h ↦ Finset.eq_univ_of_card s (h.trans (Finset.card_fin n).symm),
      fun h ↦ h ▸ Finset.card_fin n⟩
  rw [MvPolynomial.esymm, hpow, Finset.sum_singleton, map_prod]
  simp only [laurentOfPoly, MvPolynomial.aeval_X]
  rw [MonoidAlgebra.prod_single, prod_basisVec_eq_detVec, Finset.prod_const_one]

private lemma detElem_pow_mul_mem_range_symmToWInv {n : ℕ} {R : Type*} [CommSemiring R]
    (p : wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ))) :
    ∃ k : ℕ, detElem n R ^ k * p ∈ (symmToWInv n R).range := by
  let k : ℕ := p.1.coeff.support.sup fun (ν : Multiplicative (Fin n → ℤ)) ↦
    Finset.univ.sup fun i ↦ (-Multiplicative.toAdd ν i).toNat
  refine ⟨k, ?_⟩
  let q : wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)) :=
    detElem n R ^ k * p
  have hq_eq : q.1 = ∑ ν ∈ p.1.coeff.support,
      MonoidAlgebra.single (detVec n ^ k * ν) (p.1.coeff ν) := by
    have hdet_pow : (detElem n R ^ k : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) =
        MonoidAlgebra.single (detVec n ^ k) (1 : R) := by
      change (MonoidAlgebra.single (detVec n) (1 : R)) ^ k = _
      rw [MonoidAlgebra.single_pow, one_pow]
    change (detElem n R ^ k : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) * p.1 = _
    rw [hdet_pow]
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single p.1, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change MonoidAlgebra.single (detVec n ^ k) (1 : R) * MonoidAlgebra.single ν (p.1.coeff ν) = _
    rw [MonoidAlgebra.single_mul_single, _root_.one_mul]
  let m (ν : Multiplicative (Fin n → ℤ)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ (k + Multiplicative.toAdd ν i).toNat
  let Q : MvPolynomial (Fin n) R :=
    ∑ ν ∈ p.1.coeff.support, MvPolynomial.monomial (m ν) (p.1.coeff ν)
  have hQ_eq : laurentOfPoly n R Q = q.1 := by
    rw [hq_eq, map_sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [laurentOfPoly_monomial, mul_detVec_pow]
    congr 1; apply Multiplicative.toAdd.injective; ext i
    have hle1 : (-Multiplicative.toAdd ν i).toNat ≤
        Finset.univ.sup fun j : Fin n ↦ (-Multiplicative.toAdd ν j).toNat :=
      Finset.le_sup (f := fun j : Fin n ↦ (-Multiplicative.toAdd ν j).toNat) (Finset.mem_univ i)
    have hle : (-Multiplicative.toAdd ν i).toNat ≤ k :=
      hle1.trans (Finset.le_sup (f := fun (μ : Multiplicative (Fin n → ℤ)) ↦
        Finset.univ.sup fun j ↦ (-Multiplicative.toAdd μ j).toNat) hν)
    have hnn : 0 ≤ (k : ℤ) + Multiplicative.toAdd ν i := by omega
    change ((m ν i : ℕ) : ℤ) = (k : ℤ) + Multiplicative.toAdd ν i
    change (((k + Multiplicative.toAdd ν i).toNat : ℕ) : ℤ) = (k : ℤ) + Multiplicative.toAdd ν i
    exact Int.toNat_of_nonneg hnn
  have hQ_symm : Q ∈ MvPolynomial.symmetricSubalgebra (Fin n) R := by
    rw [MvPolynomial.mem_symmetricSubalgebra]; intro w
    apply laurentOfPoly_injective n R
    rw [← laurentOfPoly_rename, hQ_eq, mem_wInvariantSubalgebra_domCongr.mp q.2 w]
  exact ⟨⟨Q, hQ_symm⟩, Subtype.ext hQ_eq⟩

private lemma wOrbitAlgHom_laurentOfPoly {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (χ : Multiplicative (Fin n → ℤ) →* Sˣ) (Q : MvPolynomial (Fin n) R) :
    MonoidAlgebra.lift R S (Multiplicative (Fin n → ℤ)) ((Units.coeHom S).comp χ)
        (laurentOfPoly n R Q) =
      MvPolynomial.aeval (fun i : Fin n ↦ ((χ (basisVec i) : Sˣ) : S)) Q := by
  have h := AlgHom.ext_iff.mp (MvPolynomial.algHom_ext (R := R) (σ := Fin n)
    (f := (MonoidAlgebra.lift R S (Multiplicative (Fin n → ℤ))
      ((Units.coeHom S).comp χ)).comp (laurentOfPoly n R))
    (g := MvPolynomial.aeval fun i : Fin n ↦ ((χ (basisVec i) : Sˣ) : S)) fun i ↦ by
      rw [AlgHom.comp_apply, laurentOfPoly, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply, one_smul]) Q
  simpa using h

private lemma wOrbitAlgHom_symmToWInv_esymm {n : ℕ} {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] (χ : Multiplicative (Fin n → ℤ) →* Sˣ) (j : ℕ) :
    wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ
        (symmToWInv n R ⟨MvPolynomial.esymm (Fin n) R j, MvPolynomial.esymm_isSymmetric _ _ j⟩) =
      ((Finset.univ : Finset (Fin n)).val.map fun i ↦ ((χ (basisVec i) : Sˣ) : S)).esymm j := by
  rw [wOrbitAlgHom_apply, coe_symmToWInv_apply, wOrbitAlgHom_laurentOfPoly,
    MvPolynomial.aeval_esymm_eq_multiset_esymm]

end SymmetricLaurent

section OrbitClassification

/-- **Weyl-orbit uniqueness of Satake parameters**: over any integral domain `S` with an
`R`-algebra structure, two `S`-valued unramified characters
`χ₁, χ₂ : Multiplicative (Fin n → ℤ) →* Sˣ` induce the same `R`-algebra homomorphism
`wInvariantSubalgebra (Equiv.Perm (Fin n)) R _ →ₐ[R] S` if and only if they lie in the same
`Equiv.Perm (Fin n)`-orbit. -/
theorem wOrbitAlgHom_eq_iff_exists_wOrbitChar {n : ℕ} {R S : Type*} [CommSemiring R] [CommRing S]
    [IsDomain S] [Algebra R S] (χ₁ χ₂ : Multiplicative (Fin n → ℤ) →* Sˣ) :
    wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ₁ = wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ₂ ↔
      ∃ w : Equiv.Perm (Fin n), wOrbitChar w χ₁ = χ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · let a₁ : Fin n → S := fun i ↦ ((χ₁ (basisVec i) : Sˣ) : S)
    let a₂ : Fin n → S := fun i ↦ ((χ₂ (basisVec i) : Sˣ) : S)
    let s₁ : Multiset S := (Finset.univ : Finset (Fin n)).val.map a₁
    let s₂ : Multiset S := (Finset.univ : Finset (Fin n)).val.map a₂
    have hesymm (j : ℕ) : s₁.esymm j = s₂.esymm j := by
      have h1 := wOrbitAlgHom_symmToWInv_esymm (R := R) χ₁ j
      have h2 := wOrbitAlgHom_symmToWInv_esymm (R := R) χ₂ j
      exact h1.symm.trans ((AlgHom.congr_fun h _).trans h2)
    have hcard₁ : Multiset.card s₁ = n := by simp [s₁]
    have hcard₂ : Multiset.card s₂ = n := by simp [s₂]
    have hprod_eq : (s₁.map fun t ↦ Polynomial.X - Polynomial.C t).prod =
        (s₂.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcard₁, hcard₂]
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
    refine ⟨σ⁻¹, char_eq_of_eq_basisVec fun i ↦ Units.ext ?_⟩
    rw [wOrbitChar_apply, inv_inv, perm_smul_basisVec]
    exact congrFun hσ i
  · rw [← hw, wOrbitAlgHom_wOrbitChar]

/-- **Surjectivity of Satake parameterization over an algebraically closed field**: every
`R`-algebra homomorphism `θ : wInvariantSubalgebra (Equiv.Perm (Fin n)) R _ →ₐ[R] S`
into an algebraically closed field `S` has the form `wOrbitAlgHom R χ` for some
`χ : Multiplicative (Fin n → ℤ) →* Sˣ`. -/
theorem exists_wOrbitAlgHom_eq_of_isAlgClosed {n : ℕ} {R S : Type*} [CommRing R] [Field S]
    [IsAlgClosed S] [Algebra R S]
    (θ : wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)) →ₐ[R] S) :
    ∃ χ : Multiplicative (Fin n → ℤ) →* Sˣ,
      wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ = θ := by
  let c (j : ℕ) : S := θ (symmToWInv n R
    ⟨MvPolynomial.esymm (Fin n) R j, MvPolynomial.esymm_isSymmetric _ _ j⟩)
  have hc0 : c 0 = 1 := by
    have hes0 : symmToWInv n R
        ⟨MvPolynomial.esymm (Fin n) R 0, MvPolynomial.esymm_isSymmetric _ _ 0⟩ = 1 := by
      apply Subtype.ext; rw [coe_symmToWInv_apply]
      change laurentOfPoly n R (MvPolynomial.esymm (Fin n) R 0) = 1
      rw [MvPolynomial.esymm_zero, map_one]
    dsimp only [c]; rw [hes0, map_one]
  let P : Polynomial S := ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : S) ^ j * c j) * Polynomial.X ^ (n - j)
  have hP_coeff (k : ℕ) :
      P.coeff k = if k ≤ n then (-1 : S) ^ (n - k) * c (n - k) else 0 := by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · have hj : n - k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (n - k) (fun j hj' hne ↦ by
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
        exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : j = n - k) hne)
        (fun h ↦ absurd hj h), ite_eq_left (by omega : k = n - (n - k))]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : k ≤ n) hk
  have hP_deg_le : P.natDegree ≤ n :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hP_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)]
  have hP_coeff_n : P.coeff n = 1 := by
    rw [hP_coeff, ite_eq_left le_rfl, Nat.sub_self, pow_zero, _root_.one_mul, hc0]
  have hP_monic : P.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hP_deg_le hP_coeff_n
  have hP_deg : P.natDegree = n :=
    le_antisymm hP_deg_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff_n]; exact one_ne_zero))
  have hcn_ne : c n ≠ 0 := by
    have hmul : c n * θ (detElemInv n R) = 1 := by
      dsimp only [c]; rw [symmToWInv_esymm_last, ← map_mul, detElem_mul_detElemInv, map_one]
    exact left_ne_zero_of_mul_eq_one hmul
  have hP_eval0 : P.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP_coeff, ite_eq_left (Nat.zero_le n), Nat.sub_zero]
    exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) hcn_ne
  have hP_card : P.roots.card = n := IsAlgClosed.card_roots_eq_natDegree.trans hP_deg
  obtain ⟨a, ha_sym⟩ := Sym.ofFn_surjective (⟨P.roots, hP_card⟩ : Sym S n)
  have ha_roots : (Finset.univ : Finset (Fin n)).val.map a = P.roots := by
    have hcoe := congrArg (fun s : Sym S n ↦ (s : Multiset S)) ha_sym
    simpa [Sym.coe_ofFn, Fin.univ_def, Multiset.map_coe, List.ofFn_eq_map] using hcoe
  have ha_ne (i : Fin n) : a i ≠ 0 := fun h0 ↦ hP_eval0 <| by
    have hmem : (0 : S) ∈ P.roots := h0 ▸ ha_roots ▸ Multiset.mem_map.mpr
      ⟨i, Finset.mem_univ i, rfl⟩
    exact (Polynomial.isRoot_of_mem_roots hmem)
  let χ : Multiplicative (Fin n → ℤ) →* Sˣ :=
    { toFun ν := ∏ i : Fin n, (Units.mk0 (a i) (ha_ne i)) ^ Multiplicative.toAdd ν i
      map_one' := by simp
      map_mul' ν₁ ν₂ := by
        simp only [toAdd_mul, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib] }
  have hχ_basis (i : Fin n) : ((χ (basisVec i) : Sˣ) : S) = a i := by
    change ((∏ j : Fin n, (Units.mk0 (a j) (ha_ne j)) ^
        Multiplicative.toAdd (basisVec i) j : Sˣ) : S) = a i
    simp [basisVec, Pi.single_apply]
  have hgen (i : Fin n) :
      wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ
          (symmToWInv n R ⟨MvPolynomial.esymm (Fin n) R ((i : ℕ) + 1),
            MvPolynomial.esymm_isSymmetric _ _ _⟩) =
        θ (symmToWInv n R ⟨MvPolynomial.esymm (Fin n) R ((i : ℕ) + 1),
          MvPolynomial.esymm_isSymmetric _ _ _⟩) := by
    rw [wOrbitAlgHom_symmToWInv_esymm]
    have hmap_a : ((Finset.univ : Finset (Fin n)).val.map fun j ↦
        ((χ (basisVec j) : Sˣ) : S)) = P.roots := by
      rw [← ha_roots]; exact congrArg (Multiset.map · _) (funext hχ_basis)
    rw [hmap_a]
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P)
      (k := n - ((i : ℕ) + 1)) (by omega)
    rw [hP_deg, hP_monic.leadingCoeff, _root_.one_mul,
      show n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 by omega, hP_coeff, ite_eq_left (Nat.sub_le n _),
      show n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 by omega] at hvieta
    have hneg_cancel : (-1 : S) ^ ((i : ℕ) + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_left_cancel₀ hneg_cancel hvieta).symm
  have hsymm_eq :
      (wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ).comp (symmToWInv n R) =
        θ.comp (symmToWInv n R) := by
    let E := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
    have hpoly : ((wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ).comp (symmToWInv n R)).comp
        E.toAlgHom = (θ.comp (symmToWInv n R)).comp E.toAlgHom := by
      apply MvPolynomial.algHom_ext; intro i
      have hE : E (MvPolynomial.X i) = ⟨MvPolynomial.esymm (Fin n) R ((i : ℕ) + 1),
          MvPolynomial.esymm_isSymmetric _ _ _⟩ := by
        simpa [E] using (congrArg E (MvPolynomial.esymmAlgEquiv_symm_apply R
          (Fintype.card_fin n) i)).symm
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE]
      exact hgen i
    ext p
    have hp := AlgHom.congr_fun hpoly (E.symm p)
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using hp
  have hdet_eq : wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ (detElem n R) = θ (detElem n R) := by
    rw [← symmToWInv_esymm_last]; exact AlgHom.congr_fun hsymm_eq _
  have hdetInv_eq :
      wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ (detElemInv n R) = θ (detElemInv n R) := by
    have h1 : wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ (detElem n R) *
        wOrbitAlgHom R (W := Equiv.Perm (Fin n)) χ (detElemInv n R) = 1 := by
      rw [← map_mul, detElem_mul_detElemInv, map_one]
    have h2 : θ (detElem n R) * θ (detElemInv n R) = 1 := by
      rw [← map_mul, detElem_mul_detElemInv, map_one]
    rw [hdet_eq] at h1
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)
  refine ⟨χ, AlgHom.ext fun p ↦ ?_⟩
  obtain ⟨k, q, hq⟩ := detElem_pow_mul_mem_range_symmToWInv p
  change (symmToWInv n R) q = detElem n R ^ k * p at hq
  have hp_eq : p = detElemInv n R ^ k * symmToWInv n R q := by
    calc p = (detElemInv n R * detElem n R) ^ k * p := by
          rw [mul_comm (detElemInv n R), detElem_mul_detElemInv, one_pow, _root_.one_mul]
      _ = detElemInv n R ^ k * (detElem n R ^ k * p) := by rw [mul_pow, _root_.mul_assoc]
      _ = detElemInv n R ^ k * symmToWInv n R q := by rw [hq]
  rw [hp_eq, map_mul, map_mul, map_pow, map_pow, hdetInv_eq]
  exact congrArg (θ (detElemInv n R) ^ k * ·) (AlgHom.congr_fun hsymm_eq q)

end OrbitClassification

end HeckeCosetModule

namespace Matrix.GeneralLinearGroup

section PadicWitnesses

/-- **Rank-1 `2`-adic Satake witness**: in `GL_1(ℚ_[2])`, `glSatakeAlgEquiv` maps the
uniformizer Cartan basis element `[K₀ · 2 · K₀]` to `MonoidAlgebra.single (ofAdd ![1]) 1 ≠ 0`. -/
theorem glSatakeAlgEquiv_one_witness :
    ∃ (lam : HeckeCosetModule.dominantCoweightSet 1)
      (hπ : TauCeti.IsUniformizer (K := ℚ_[2])
        (Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero))),
      lam.1 = Multiplicative.ofAdd ![1] ∧
      (glSatakeAlgEquiv ℚ_[2] 1 (cartanBasis 1 ℂ hπ lam) :
        MonoidAlgebra ℂ (Multiplicative (Fin 1 → ℤ))) =
        MonoidAlgebra.single (Multiplicative.ofAdd ![1]) (1 : ℂ) ∧
      glSatakeAlgEquiv ℚ_[2] 1 (cartanBasis 1 ℂ hπ lam) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  obtain ⟨lam₁, ⟨w₁, hw₁⟩, -⟩ :=
    HeckeCosetModule.existsUnique_perm_smul_eq_of_dominantSet 1 (Multiplicative.ofAdd ![1])
  have hlam₁ : lam₁.1 = Multiplicative.ofAdd ![1] := by
    rwa [Subsingleton.elim w₁ 1, one_smul] at hw₁
  refine ⟨lam₁, hπ₂, hlam₁, ?_, ?_⟩
  · let K₀ := integralSubgroup (Fin 1) 𝒪[ℚ_[2]]
    let D := cartanDoubleCoset (F := ℚ_[2]) π₂ lam₁
    let g : GL (Fin 1) ℚ_[2] := D.rep
    have hmul_comm (a b : GL (Fin 1) ℚ_[2]) : a * b = b * a :=
      Units.ext (Matrix.ext fun i j ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]
        simp [Matrix.mul_apply, mul_comm])
    have hsub : Subsingleton (DoubleCoset.DecompQuotient K₀ K₀ g) := by
      refine ⟨fun a b ↦ ?_⟩
      induction a using QuotientGroup.induction_on with
      | H x =>
        induction b using QuotientGroup.induction_on with
        | H y =>
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
            ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
          change g⁻¹ * ((x : GL (Fin 1) ℚ_[2])⁻¹ * (y : GL (Fin 1) ℚ_[2])) * g ∈ K₀
          rw [hmul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
          exact K₀.mul_mem (K₀.inv_mem x.2) y.2
    let w0 := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 1) (coweightHom ℚ_[2] 1)
      (HeckeCoset.mk ⊥ K₀ ⟨((QuotientGroup.mk 1 :
        DoubleCoset.DecompQuotient K₀ K₀ g).out : GL (Fin 1) ℚ_[2]) * g, Submonoid.mem_top _⟩)
    have hS_eq : ((glSatakeAlgEquiv ℚ_[2] 1 (cartanBasis 1 ℂ hπ₂ lam₁) :
        HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 1)) ℂ
          (Multiplicative (Fin 1 → ℤ))) :
        MonoidAlgebra ℂ (Multiplicative (Fin 1 → ℤ))) =
        MonoidAlgebra.single w0 (modularHalfChar ℚ_[2] 1 w0 : ℂ) := by
      rw [coe_glSatakeAlgEquiv_apply, cartanBasis_apply]
      change HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 1)
          (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 1) (modularHalfChar ℚ_[2] 1)
          (HeckeCosetModule.single ℂ D 1) = _
      conv_lhs => rw [← HeckeCoset.mk_rep D]
      rw [HeckeCosetModule.satakeTransform_single, one_smul,
        Fintype.sum_subsingleton _ (QuotientGroup.mk 1)]
    have hunit := isUnit_satakeTransform_coeff_self (F := ℚ_[2]) (R := ℂ)
      (fun _ hm ↦ Ne.isUnit (Nat.cast_ne_zero.mpr hm.ne')) hπ₂ (modularHalfChar ℚ_[2] 1) lam₁
    rw [← coe_glSatakeAlgEquiv_apply, hS_eq, MonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hunit
    have hw0 : w0 = lam₁.1 := by
      by_contra hne
      rw [ite_eq_right hne] at hunit
      exact not_isUnit_zero hunit
    rw [hS_eq, hw0, hlam₁, modularHalfChar_apply]
    have h0 : ∀ x : Fin 1, ¬ (0 : Fin 1) < x := fun x ↦ by rw [Fin.eq_zero x]; exact lt_irrefl 0
    have hf : Finset.univ.filter ((0 : Fin 1) < ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ↦ h0 x
    rw [Fin.sum_univ_one, hf, Finset.sum_empty, neg_zero, zpow_zero]
  · intro heq
    have hcoeff := congrArg (fun p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 1)) ℂ
        (Multiplicative (Fin 1 → ℤ)) ↦
      (p : MonoidAlgebra ℂ (Multiplicative (Fin 1 → ℤ))).coeff lam₁.1) heq
    rw [coe_glSatakeAlgEquiv_apply] at hcoeff
    have hzero : (HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 1)
        (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 1) (modularHalfChar ℚ_[2] 1)
        (cartanBasis 1 ℂ hπ₂ lam₁)).coeff lam₁.1 = 0 := by
      simpa [π₂] using hcoeff
    have hunit := isUnit_satakeTransform_coeff_self (F := ℚ_[2]) (R := ℂ)
      (fun _ hm ↦ Ne.isUnit (Nat.cast_ne_zero.mpr hm.ne')) hπ₂ (modularHalfChar ℚ_[2] 1) lam₁
    exact hunit.ne_zero hzero

/-- **Rank-2 `2`-adic Satake witness**: in `GL_2(ℚ_[2])`, `glSatakeAlgEquiv` sends the Cartan
basis element `T_{(1, 0)} = [K₀ · diag(2, 1) · K₀]` to
`√2 · (e^{(1, 0)} + e^{(0, 1)}) = √2 · orbitSum (Perm (Fin 2)) ℂ (1, 0)`. -/
theorem glSatakeAlgEquiv_two_witness :
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    let K₀ := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]
    let T₁₀ : 𝕋 (⊤ : Submonoid (GL (Fin 2) ℚ_[2])) K₀ ℂ :=
      HeckeCosetModule.single ℂ (HeckeCoset.mk K₀ K₀
        ⟨cartanDiag π₂ (Multiplicative.ofAdd (![1, 0] : Fin 2 → ℤ)), Submonoid.mem_top _⟩) 1
    ((glSatakeAlgEquiv ℚ_[2] 2 T₁₀ :
        HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ
          (Multiplicative (Fin 2 → ℤ))) :
        MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) =
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ
          (Multiplicative.ofAdd (![1, 0] : Fin 2 → ℤ)) :
          MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) ∧
    glSatakeAlgEquiv ℚ_[2] 2 T₁₀ ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let K₀ := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]
  let ν₀ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd (![1, 0] : Fin 2 → ℤ)
  let ν₁ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd (![0, 1] : Fin 2 → ℤ)
  let T₁₀ : 𝕋 (⊤ : Submonoid (GL (Fin 2) ℚ_[2])) K₀ ℂ :=
    HeckeCosetModule.single ℂ (HeckeCoset.mk K₀ K₀ ⟨cartanDiag π₂ ν₀, Submonoid.mem_top _⟩) 1
  have hS_eq : ((glSatakeAlgEquiv ℚ_[2] 2 T₁₀ :
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative (Fin 2 → ℤ))) :
      MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) =
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ ν₀ :
          MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
    have hne_sq : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
    have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
    ext ν
    rw [coe_glSatakeAlgEquiv_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : ν = ν₀
    · subst h0
      rw [HeckeCosetModule.coeff_orbitSum_self, mul_one]
      have hcard : ((HeckeCoset.smulOrbit K₀ ⟨cartanDiag π₂ ν₀, Submonoid.mem_top _⟩ 1).filter
          fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2)
            (coweightHom ℚ_[2] 2) z = ν₀).card = Nat.card 𝓀[ℚ_[2]] ^ 1 := by
        simpa [K₀, ν₀] using gl2_iwasawa_coset_card_eq hπ₂ 1 1 le_rfl
      rw [satakeTransform_single_coeff_eq, hcard, modularHalfChar_apply,
        Fin.sum_univ_two, hf0, hf1, Padic.natCard_residueField]
      simp only [ν₀, Finset.sum_singleton, Finset.sum_empty, add_zero, toAdd_ofAdd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        pow_one, sub_zero, Nat.cast_ofNat]
      calc (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ (-1 : ℤ)
          = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
              rw [← hsq]; simp
        _ = ((Real.sqrt 2 : ℝ) : ℂ) := by field_simp [hne_sq]
    · by_cases h1 : ν = ν₁
      · subst h1
        have hex : ∃ w : Equiv.Perm (Fin 2), w • ν₀ = ν₁ := ⟨Equiv.swap 0 1, by
          apply Multiplicative.toAdd.injective; ext i
          fin_cases i <;> simp [HeckeCosetModule.perm_smul_multiplicative_apply, ν₀, ν₁]⟩
        rw [HeckeCosetModule.coeff_orbitSum_of_exists hex, mul_one]
        have hcard : ((HeckeCoset.smulOrbit K₀ ⟨cartanDiag π₂ ν₀, Submonoid.mem_top _⟩ 1).filter
            fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2)
              (coweightHom ℚ_[2] 2) z = ν₁).card = 1 := by
          simpa [K₀, ν₀, ν₁] using gl2_iwasawa_coset_card_eq hπ₂ 1 0 (Nat.zero_le 1)
        rw [satakeTransform_single_coeff_eq, hcard, modularHalfChar_apply,
          Fin.sum_univ_two, hf0, hf1]
        simp [ν₁]
      · have hnot : ¬ ∃ w : Equiv.Perm (Fin 2), w • ν₀ = ν := by
          rintro ⟨w, hw⟩
          have fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
            rcases x with ⟨k, hk⟩
            rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hw01 : w 0 = 0 ∨ w 0 = 1 := fin2_cases (w 0)
          have hw10 : w 1 = 0 ∨ w 1 = 1 := fin2_cases (w 1)
          have hw_cases : w = 1 ∨ w = Equiv.swap 0 1 := by
            rcases hw01 with h0' | h1'
            · left; apply Equiv.ext; intro i; fin_cases i
              · exact h0'
              · have hne : w 1 ≠ w 0 := w.injective.ne (by decide)
                rcases hw10 with h10 | h11 <;> simp_all
            · right; apply Equiv.ext; intro i; fin_cases i
              · simpa using h1'
              · have hne : w 1 ≠ w 0 := w.injective.ne (by decide)
                rcases hw10 with h10 | h11 <;> simp_all
          rcases hw_cases with rfl | rfl
          · exact h0 (by simpa using hw.symm)
          · exact h1 (hw.symm.trans (by
              apply Multiplicative.toAdd.injective; ext i
              fin_cases i <;> simp [HeckeCosetModule.perm_smul_multiplicative_apply, ν₀, ν₁]))
        rw [HeckeCosetModule.coeff_orbitSum_of_not_exists hnot, mul_zero]
        by_contra hne_coeff
        rw [satakeTransform_single_coeff_eq, mul_eq_zero] at hne_coeff
        push Not at hne_coeff
        have hcard_pos : 0 < (Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight
            (exists_iwasawa_upper ℚ_[2] 2) (coweightHom ℚ_[2] 2) z = ν)
            (HeckeCoset.smulOrbit K₀ ⟨cartanDiag π₂ ν₀, Submonoid.mem_top _⟩ 1)).card :=
          Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hne_coeff.1)
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
        rw [Finset.mem_filter] at hz
        have hz1 := hz.1
        rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff,
          Submonoid.coe_one, inv_one, one_mul] at hz1
        obtain ⟨b, hb, k, hk, hzk⟩ := exists_iwasawa_upper ℚ_[2] 2 (z.rep : GL (Fin 2) ℚ_[2])
        have hν_eq : coweightHom ℚ_[2] 2 ⟨b, hb⟩ = ν :=
          (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper ℚ_[2] 2)
            (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 2) hb hk hzk).symm.trans
            ((congrArg _ (HeckeCoset.mk_rep z)).trans hz.2)
        have hb_mem : b ∈ DoubleCoset.doubleCoset (cartanDiag π₂ ν₀ : GL (Fin 2) ℚ_[2]) K₀ K₀ := by
          obtain ⟨k₁, hk₁, k₂, hk₂, hz_eq⟩ := DoubleCoset.mem_doubleCoset.mp hz1
          exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * k⁻¹, K₀.mul_mem hk₂ (K₀.inv_mem hk),
            by rw [show b = z.rep * k⁻¹ by rw [hzk]; group, hz_eq]; group⟩
        obtain ⟨k₁, hk₁, k₂, hk₂, hb_eq⟩ := DoubleCoset.mem_doubleCoset.mp hb_mem
        have hπ_int : (π₂ : ℚ_[2]) ∈ 𝒪[ℚ_[2]] := by
          rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
            (TauCeti.isUniformizer_def π₂).mp hπ₂, toAdd_ofAdd]; omega
        have hdiag_int (i j : Fin 2) : ((cartanDiag π₂ ν₀ : GL (Fin 2) ℚ_[2]) :
            Matrix (Fin 2) (Fin 2) ℚ_[2]) i j ∈ 𝒪[ℚ_[2]] := by
          rw [coe_cartanDiag, Matrix.diagonal_apply]; split_ifs with hij
          · subst hij; fin_cases i <;> [simpa [ν₀] using hπ_int; simp [ν₀, one_mem]]
          · exact zero_mem _
        have hb_int (i j : Fin 2) : (b : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j ∈ 𝒪[ℚ_[2]] := by
          rw [hb_eq]; simp only [Units.val_mul, Matrix.mul_apply]
          exact sum_mem fun r _ ↦ mul_mem (sum_mem fun s _ ↦ mul_mem (hk₁.1 i s) (hdiag_int s r))
            (hk₂.1 r j)
        have hν_nonneg (i : Fin 2) : 0 ≤ Multiplicative.toAdd ν i := by
          have hii := hb_int i i
          rw [← TauCeti.UpperTriangularGroup.diag_apply_val ⟨b, hb⟩ i,
            TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
            ← coweightHom_apply ⟨b, hb⟩ i, hν_eq] at hii
          exact hii
        have hval_det_k (x : GL (Fin 2) ℚ_[2]) (hx : x ∈ K₀) :
            TauCeti.normalizedValuation ℚ_[2] (det x) = 1 := by
          let x0 : GL (Fin 2) 𝒪[ℚ_[2]] := (equivIntegralSubgroup (Fin 2) 𝒪[ℚ_[2]]).symm ⟨x, hx⟩
          have hdet_x : (det x : ℚ_[2]ˣ) =
              Units.map (algebraMap 𝒪[ℚ_[2]] ℚ_[2]).toMonoidHom (det x0) := by
            apply Units.ext
            have hx0 : (x : Matrix (Fin 2) (Fin 2) ℚ_[2]) =
                (x0 : Matrix (Fin 2) (Fin 2) 𝒪[ℚ_[2]]).map (algebraMap 𝒪[ℚ_[2]] ℚ_[2]) := by
              ext i j
              exact (equivIntegralSubgroup_symm_apply_val (n := Fin 2) (O := 𝒪[ℚ_[2]])
                ⟨x, hx⟩ i j).symm
            change (x : Matrix (Fin 2) (Fin 2) ℚ_[2]).det = ((det x0 : 𝒪[ℚ_[2]]) : ℚ_[2])
            rw [hx0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
          rw [hdet_x, TauCeti.normalizedValuation_eq_one_iff]
          exact (Valuation.Integers.isUnit_iff_valuation_eq_one
            (Valuation.integer.integers (valuation ℚ_[2]))).mp (det x0).isUnit
        have hdet_b : Multiplicative.toAdd ν 0 + Multiplicative.toAdd ν 1 = 1 := by
          have hdet_u : det b = ∏ i : Fin 2, TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩ i :=
            Units.ext (by
              change (b : Matrix (Fin 2) (Fin 2) ℚ_[2]).det = _
              rw [Matrix.det_of_isUpperTriangular
                (TauCeti.UpperTriangularGroup.isUpperTriangular ⟨b, hb⟩), Fin.prod_univ_two]
              simp [TauCeti.UpperTriangularGroup.diag_apply_val])
          have hdet_c : det (cartanDiag π₂ ν₀ : GL (Fin 2) ℚ_[2]) = π₂ := Units.ext (by
            change (cartanDiag π₂ ν₀ : Matrix (Fin 2) (Fin 2) ℚ_[2]).det = (π₂ : ℚ_[2])
            rw [coe_cartanDiag, Matrix.det_diagonal, Fin.prod_univ_two]
            simp [ν₀])
          have hv : TauCeti.normalizedValuation ℚ_[2] (det b) = Multiplicative.ofAdd (1 : ℤ) := by
            rw [hb_eq, map_mul, map_mul, map_mul, map_mul, hval_det_k k₁ hk₁, hval_det_k k₂ hk₂,
              one_mul, mul_one, hdet_c, (TauCeti.isUniformizer_def π₂).mp hπ₂]
          have hv2 : Multiplicative.toAdd (TauCeti.normalizedValuation ℚ_[2] (det b)) =
              Multiplicative.toAdd ν 0 + Multiplicative.toAdd ν 1 := by
            rw [hdet_u, Fin.prod_univ_two, map_mul, toAdd_mul, ← coweightHom_apply ⟨b, hb⟩ 0,
              ← coweightHom_apply ⟨b, hb⟩ 1, hν_eq]
          rw [← hv2, hv, toAdd_ofAdd]
        have h00 := hν_nonneg 0
        have h01 := hν_nonneg 1
        have hor : (Multiplicative.toAdd ν 0 = 1 ∧ Multiplicative.toAdd ν 1 = 0) ∨
            (Multiplicative.toAdd ν 0 = 0 ∧ Multiplicative.toAdd ν 1 = 1) := by omega
        rcases hor with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · exact h0 (Multiplicative.toAdd.injective (funext fun i ↦ by
            fin_cases i <;> simp [ν₀, ha, hb']))
        · exact h1 (Multiplicative.toAdd.injective (funext fun i ↦ by
            fin_cases i <;> simp [ν₁, ha, hb']))
  refine ⟨hS_eq, fun heq ↦ ?_⟩
  have hcoeff := congrArg (fun p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ
      (Multiplicative (Fin 2 → ℤ)) ↦
    (p : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))).coeff ν₀) heq
  change ((glSatakeAlgEquiv ℚ_[2] 2 T₁₀ :
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative (Fin 2 → ℤ))) :
      MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))).coeff ν₀ =
    ((0 : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative (Fin 2 → ℤ))) :
      MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))).coeff ν₀ at hcoeff
  rw [hS_eq, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    HeckeCosetModule.coeff_orbitSum_self, mul_one, ZeroMemClass.coe_zero,
    MonoidAlgebra.coeff_zero] at hcoeff
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne' hcoeff

end PadicWitnesses

end Matrix.GeneralLinearGroup
