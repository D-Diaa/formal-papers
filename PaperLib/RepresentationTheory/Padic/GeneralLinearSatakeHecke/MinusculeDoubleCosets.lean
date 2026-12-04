/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.SphericalMinusculeHecke
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.IwasawaFiberCounts
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.Group
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Minuscule Double Cosets and Explicit Satake Transforms for `GL_n(F)`

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, uniformizer `π`, and
residue field cardinality `q = Nat.card 𝓀[F]`, this module develops the symmetric-Laurent
embedding, integrality and minuscule dominance rigidity, conditional dominance-order
triangularity, and unconditional minuscule Satake coefficient and top-element formulas for
`T_k = [K₀ π^{ω_k} K₀]` (`0 ≤ k ≤ n`):

* **Symmetric-Laurent polynomial embedding**: `laurentOfMvPoly` embeds `MvPolynomial (Fin n) R`
  into `MonoidAlgebra R (Multiplicative (Fin n → ℤ))` (`X i ↦ e^{e_i}`), restricts to
  `symmPolyToWInvariant` on `MvPolynomial.symmetricSubalgebra`, and sends `esymm (Fin n) R k`
  (`k ≤ n`) to
  `HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) R (minusculeDominantCoweight n k).val`
  (`laurentOfMvPoly_esymm_eq_orbitSum`).
* **Integrality and minuscule dominance rigidity**:
  `iwasawaWeight_nonneg_of_mem_integralMatrixSubring` shows that every left coset in the orbit
  of an integral matrix `g ∈ M_n(𝒪[F]) ∩ GL_n(F)` has non-negative Iwasawa weight coordinates;
  `eq_minusculeCoweight_of_le_of_nonneg` shows that `ω_k` is minimal among non-negative dominant
  coweights `μ ≤ ω_k`; and `iwasawaWeight_mem_orbit_minuscule` proves that every Iwasawa weight
  occurring in `(K₀ π^{ω_k} K₀) / K₀` has coordinates in `{0, 1}` summing to `k`, hence lies
  in the `S_n`-orbit of `ω_k`.
* **Dominance-order triangularity and minuscule Satake formulas**:
  `satakeTransform_cartanBasis_expansion_of_wInvariant` expands `satakeTransform` on `[K₀ π^λ K₀]`
  in the orbit-sum basis assuming `S_n`-invariance, with leading coefficient `(√q)^{⟨2ρ, λ⟩}`;
  unconditionally, `satakeTransform_minusculeHecke_coeff_self` computes the `ω_k`-coefficient
  `(√q)^{k(n-k)}` and `satakeTransform_minusculeHecke_coeff_eq_zero_of_notMem_orbit` shows all
  coefficients outside `S_n • ω_k` vanish; assuming `S_n`-invariance,
  `satakeTransform_minusculeHecke_of_wInvariant` and
  `satakeTransform_minusculeHecke_eq_esymm_of_wInvariant` identify `S(T_k)` with
  `(√q)^{k(n-k)} · e_k(X)`. For `k = n`,
  `Matrix.GeneralLinearGroup.isUnit_minusculeHeckeElem_top` and
  `satakeTransform_minusculeHecke_top` provide invertibility and `S(T_n) = e_n(X)`
  unconditionally.
* **Non-vacuity sanity check**: verified privately over `GL_3(ℚ_[p])`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* B. Gross, *On the Satake isomorphism*, Galois Representations in Arithmetic Algebraic Geometry,
  LMS Lecture Notes 254 (1998), 223–237.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Symmetric-Laurent Polynomial Embedding -/

section SymmetricLaurentEmbedding

private noncomputable def basisCoweight {n : ℕ} (i : Fin n) : Multiplicative (Fin n → ℤ) :=
  Multiplicative.ofAdd (Pi.single i (1 : ℤ))

private lemma perm_smul_basisCoweight {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    w • basisCoweight i = basisCoweight (w i) := by
  apply Multiplicative.toAdd.injective; ext j
  rw [HeckeCosetModule.perm_smul_multiplicative_apply]
  simp only [basisCoweight, toAdd_ofAdd, Pi.single_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_eq]

private lemma prod_basisCoweight_pow {n : ℕ} (d : Fin n → ℕ) :
    (∏ i : Fin n, basisCoweight i ^ d i) = Multiplicative.ofAdd fun i ↦ (d i : ℤ) := by
  apply Multiplicative.toAdd.injective; ext j
  simp [basisCoweight, toAdd_prod, Pi.single_apply]

/-- Algebra embedding `R[X_0, ..., X_{n-1}] →ₐ[R] R[Multiplicative (Fin n → ℤ)]` sending
each variable `X i` to the basis monomial `e^{e_i}`. -/
noncomputable def laurentOfMvPoly (n : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin n) R →ₐ[R] MonoidAlgebra R (Multiplicative (Fin n → ℤ)) :=
  MvPolynomial.aeval fun i : Fin n ↦
    MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (1 : R)

/-- Definitional unfolding of `laurentOfMvPoly`. -/
theorem laurentOfMvPoly_def (n : ℕ) (R : Type*) [CommSemiring R] :
    laurentOfMvPoly n R =
      MvPolynomial.aeval fun i : Fin n ↦
        MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (1 : R) := by
  dsimp only [laurentOfMvPoly]

/-- Evaluation of `laurentOfMvPoly` on the variable `MvPolynomial.X i`. -/
@[simp, grind =]
theorem laurentOfMvPoly_X (n : ℕ) (R : Type*) [CommSemiring R] (i : Fin n) :
    laurentOfMvPoly n R (MvPolynomial.X i) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (1 : R) := by
  rw [laurentOfMvPoly_def, MvPolynomial.aeval_X]

/-- Evaluation of `laurentOfMvPoly` on a single monomial `MvPolynomial.monomial d r`. -/
@[simp, grind =]
theorem laurentOfMvPoly_monomial {n : ℕ} {R : Type*} [CommSemiring R]
    (d : Fin n →₀ ℕ) (r : R) :
    laurentOfMvPoly n R (MvPolynomial.monomial d r) =
      MonoidAlgebra.single (Multiplicative.ofAdd fun i ↦ (d i : ℤ)) r := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    Finsupp.prod, map_prod]
  simp_rw [map_pow, laurentOfMvPoly_X, MonoidAlgebra.single_pow, one_pow]
  have hprod : (∏ i ∈ d.support, basisCoweight i ^ d i) =
      Multiplicative.ofAdd fun i ↦ (d i : ℤ) := by
    rw [← prod_basisCoweight_pow d]
    refine Finset.prod_subset (f := fun i : Fin n ↦ basisCoweight i ^ d i)
      (Finset.subset_univ d.support) fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  change algebraMap R _ r *
      ∏ x ∈ d.support, MonoidAlgebra.single (basisCoweight x ^ d x) (1 : R) = _
  rw [MonoidAlgebra.prod_single, hprod, Finset.prod_const_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, _root_.one_mul, MonoidAlgebra.smul_single',
    _root_.mul_one]

/-- Coefficient preservation for `laurentOfMvPoly` at non-negative exponent tuples. -/
@[simp]
theorem laurentOfMvPoly_coeff {n : ℕ} {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    (laurentOfMvPoly n R Q).coeff (Multiplicative.ofAdd fun i ↦ (d i : ℤ)) = Q.coeff d := by
  have hinj : Function.Injective (fun e : Fin n →₀ ℕ ↦
      Multiplicative.ofAdd fun i ↦ (e i : ℤ)) := fun e₁ e₂ he ↦ by
    ext i; exact Int.ofNat.inj (congrFun (congrArg Multiplicative.toAdd he) i)
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [laurentOfMvPoly_monomial, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hcongr : (∑ d' ∈ Q.support,
      if (Multiplicative.ofAdd fun i ↦ (d' i : ℤ)) =
          (Multiplicative.ofAdd fun i ↦ (d i : ℤ)) then Q.coeff d' else 0) =
      ∑ d' ∈ Q.support, if d' = d then Q.coeff d' else 0 :=
    Finset.sum_congr rfl fun d' _ ↦ if_congr hinj.eq_iff rfl rfl
  rw [hcongr, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

/-- Injectivity of `laurentOfMvPoly`. -/
theorem laurentOfMvPoly_injective (n : ℕ) (R : Type*) [CommSemiring R] :
    Function.Injective (laurentOfMvPoly n R) := fun P Q hPQ ↦ by
  ext d
  rw [← laurentOfMvPoly_coeff P d, ← laurentOfMvPoly_coeff Q d, hPQ]

/-- Equivariance of `laurentOfMvPoly` under the symmetric-group action `Equiv.Perm (Fin n)`. -/
@[simp, grind =]
theorem laurentOfMvPoly_rename {n : ℕ} {R : Type*} [CommSemiring R]
    (w : Equiv.Perm (Fin n)) (Q : MvPolynomial (Fin n) R) :
    MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ)) w)
        (laurentOfMvPoly n R Q) =
      laurentOfMvPoly n R (MvPolynomial.rename w Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, map_mul, MvPolynomial.rename_X, laurentOfMvPoly_X,
      laurentOfMvPoly_X]
    simp only [MonoidAlgebra.domCongr_single, MulDistribMulAction.toMulEquiv_apply]
    have hsm : w • (Multiplicative.ofAdd (Pi.single i (1 : ℤ)) : Multiplicative (Fin n → ℤ)) =
        Multiplicative.ofAdd (Pi.single (w i) (1 : ℤ) : Fin n → ℤ) := by
      have h := perm_smul_basisCoweight w i
      dsimp only [basisCoweight] at h
      exact h
    rw [hsm]

/-- Restriction of `laurentOfMvPoly` from symmetric polynomials `MvPolynomial.symmetricSubalgebra`
to the `S_n`-invariant Laurent algebra `HeckeCosetModule.wInvariantSubalgebra`. -/
noncomputable def symmPolyToWInvariant (n : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial.symmetricSubalgebra (Fin n) R →ₐ[R]
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
        (Multiplicative (Fin n → ℤ)) where
  toFun p := ⟨laurentOfMvPoly n R p.1, by
    rw [HeckeCosetModule.mem_wInvariantSubalgebra_domCongr]; intro w
    rw [laurentOfMvPoly_rename, (MvPolynomial.mem_symmetricSubalgebra p.1).mp p.2 w]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext ((laurentOfMvPoly n R).commutes r)

/-- Definitional unfolding of `symmPolyToWInvariant` composed with subtype inclusions. -/
theorem symmPolyToWInvariant_def (n : ℕ) (R : Type*) [CommSemiring R] :
    (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
        (Multiplicative (Fin n → ℤ))).val.comp (symmPolyToWInvariant n R) =
      (laurentOfMvPoly n R).comp (MvPolynomial.symmetricSubalgebra (Fin n) R).val := by
  ext p
  rfl

/-- Underlying `MonoidAlgebra` element of `symmPolyToWInvariant n R p`. -/
@[simp, grind =]
theorem coe_symmPolyToWInvariant_apply (n : ℕ) (R : Type*) [CommSemiring R]
    (p : MvPolynomial.symmetricSubalgebra (Fin n) R) :
    (symmPolyToWInvariant n R p : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) =
      laurentOfMvPoly n R p.1 := by
  dsimp only [symmPolyToWInvariant]; rfl

/-- Injectivity of `symmPolyToWInvariant`. -/
theorem symmPolyToWInvariant_injective (n : ℕ) (R : Type*) [CommSemiring R] :
    Function.Injective (symmPolyToWInvariant n R) := fun _ _ h ↦
  Subtype.ext (laurentOfMvPoly_injective n R (congrArg Subtype.val h))

private noncomputable def subsetCoweight {n : ℕ} (s : Finset (Fin n)) :
    Multiplicative (Fin n → ℤ) :=
  Multiplicative.ofAdd fun i ↦ if i ∈ s then (1 : ℤ) else 0

private lemma subsetCoweight_injective {n : ℕ} :
    Function.Injective (subsetCoweight (n := n)) := fun s t h ↦ by
  ext i
  have hi := congrFun (congrArg Multiplicative.toAdd h) i
  simp only [subsetCoweight, toAdd_ofAdd] at hi
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

private lemma perm_smul_subsetCoweight {n : ℕ} (w : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    w • subsetCoweight s = subsetCoweight (s.map w.toEmbedding) := by
  apply Multiplicative.toAdd.injective; ext i
  rw [HeckeCosetModule.perm_smul_multiplicative_apply]
  simp only [subsetCoweight, toAdd_ofAdd, Finset.mem_map, Equiv.coe_toEmbedding]
  have hiff : w⁻¹ i ∈ s ↔ ∃ a ∈ s, w a = i :=
    ⟨fun h ↦ ⟨w⁻¹ i, h, Equiv.apply_symm_apply w i⟩,
     fun ⟨a, ha, hwa⟩ ↦ by rwa [← hwa, Equiv.Perm.inv_def, Equiv.symm_apply_apply w a]⟩
  simp only [hiff]

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k := by
  rw [show (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) =
      (Finset.range k).attach.image fun x ↦
        ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩ from Finset.ext fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸ ha⟩,
    Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private lemma minusculeDominantCoweight_eq_subsetCoweight (n k : ℕ) :
    (minusculeDominantCoweight n k).val =
      subsetCoweight (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) := by
  apply Multiplicative.toAdd.injective; ext i
  simp [subsetCoweight]

private lemma exists_perm_smul_minuscule_of_card_eq {n k : ℕ} (hk : k ≤ n)
    {t : Finset (Fin n)} (ht : t.card = k) :
    ∃ w : Equiv.Perm (Fin n),
      w • (minusculeDominantCoweight n k).val = subsetCoweight t := by
  classical
  let s₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k
  have hs₀_card : s₀.card = k := card_filter_lt_eq hk
  have hcard_eq : Fintype.card s₀ = Fintype.card t := by
    simpa [Fintype.card_coe] using hs₀_card.trans ht.symm
  have hcard_compl :
      Fintype.card {i : Fin n // ¬ i ∈ s₀} = Fintype.card {i : Fin n // ¬ i ∈ t} := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ s₀)
    have h2 := Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ t)
    have h1' : Fintype.card {i : Fin n // i ∈ s₀} = s₀.card := Fintype.card_coe s₀
    have h2' : Fintype.card {i : Fin n // i ∈ t} = t.card := Fintype.card_coe t
    omega
  let e₁ : s₀ ≃ t := Fintype.equivOfCardEq hcard_eq
  let e₂ : {i : Fin n // ¬ i ∈ s₀} ≃ {i : Fin n // ¬ i ∈ t} :=
    Fintype.equivOfCardEq hcard_compl
  let w : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s₀)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ t)))
  refine ⟨w, ?_⟩
  rw [minusculeDominantCoweight_eq_subsetCoweight, perm_smul_subsetCoweight]
  congr 1; ext i
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hs₀_inl : (Equiv.sumCompl (· ∈ s₀)).symm a = Sum.inl ⟨a, ha⟩ :=
      (Equiv.symm_apply_eq (Equiv.sumCompl (· ∈ s₀))).mpr
        (Equiv.sumCompl_apply_inl (p := (· ∈ s₀)) ⟨a, ha⟩).symm
    have hw : w a = (e₁ ⟨a, ha⟩ : Fin n) := by
      change (Equiv.sumCompl (· ∈ t))
        ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ s₀)).symm a)) = _
      rw [hs₀_inl, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rw [hw]; exact (e₁ ⟨a, ha⟩).2
  · intro hi
    refine ⟨w⁻¹ i, ?_, Equiv.apply_symm_apply w i⟩
    have ht_inl : (Equiv.sumCompl (· ∈ t)).symm i = Sum.inl ⟨i, hi⟩ :=
      (Equiv.symm_apply_eq (Equiv.sumCompl (· ∈ t))).mpr
        (Equiv.sumCompl_apply_inl (p := (· ∈ t)) ⟨i, hi⟩).symm
    have hwi : w⁻¹ i = (e₁.symm ⟨i, hi⟩ : Fin n) := by
      change (Equiv.sumCompl (· ∈ s₀))
        ((Equiv.sumCongr e₁ e₂).symm ((Equiv.sumCompl (· ∈ t)).symm i)) = _
      rw [ht_inl, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
    rw [hwi]; exact (e₁.symm ⟨i, hi⟩).2

/-- For `k ≤ n`, `laurentOfMvPoly` sends the `k`-th elementary symmetric polynomial
`MvPolynomial.esymm (Fin n) R k` to the `S_n`-orbit sum of the minuscule coweight `ω_k`. -/
theorem laurentOfMvPoly_esymm_eq_orbitSum {n k : ℕ} (R : Type*) [CommSemiring R] (hk : k ≤ n) :
    laurentOfMvPoly n R (MvPolynomial.esymm (Fin n) R k) =
      (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) R (minusculeDominantCoweight n k).val :
        MonoidAlgebra R (Multiplicative (Fin n → ℤ))) := by
  classical
  let s₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k
  have hs₀_card : s₀.card = k := card_filter_lt_eq hk
  have hω_eq : (minusculeDominantCoweight n k).val = subsetCoweight s₀ :=
    minusculeDominantCoweight_eq_subsetCoweight n k
  rw [MvPolynomial.esymm_eq_sum_monomial, map_sum]
  have hsum_eq : (∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      laurentOfMvPoly n R (MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) (1 : R))) =
      ∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        MonoidAlgebra.single (subsetCoweight t) (1 : R) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [laurentOfMvPoly_monomial]
    congr 1; apply Multiplicative.toAdd.injective; ext i
    simp only [subsetCoweight, toAdd_ofAdd, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_ite_eq']
  rw [hsum_eq]
  ext ν
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : (∃ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      subsetCoweight t = ν) ↔
      ∃ w : Equiv.Perm (Fin n), w • (minusculeDominantCoweight n k).val = ν := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact exists_perm_smul_minuscule_of_card_eq hk (Finset.mem_powersetCard.mp ht).2
    · rintro ⟨w, rfl⟩
      refine ⟨s₀.map w.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_map, hs₀_card]
      · rw [hω_eq, perm_smul_subsetCoweight]
  by_cases hex : ∃ w : Equiv.Perm (Fin n), w • (minusculeDominantCoweight n k).val = ν
  · rw [HeckeCosetModule.coeff_orbitSum_of_exists hex]
    obtain ⟨t, ht, hteq⟩ := hiff.mpr hex
    rw [Finset.sum_eq_single t]
    · simp [hteq]
    · intro u _ hne
      simp [show subsetCoweight u ≠
        ν from fun h ↦ hne (subsetCoweight_injective (h.trans hteq.symm))]
    · intro hnot; exact absurd ht hnot
  · rw [HeckeCosetModule.coeff_orbitSum_of_not_exists hex]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hne : subsetCoweight t ≠ ν := fun h ↦ hex (hiff.mp ⟨t, ht, h⟩)
    simp [hne]

/-- For `k ≤ n`, `symmPolyToWInvariant` maps the elementary symmetric polynomial
`MvPolynomial.esymm (Fin n) R k` to `HeckeCosetModule.orbitSum` of
`minusculeDominantCoweight n k`. -/
@[simp, grind =]
theorem symmPolyToWInvariant_esymm {n k : ℕ} (R : Type*) [CommSemiring R] (hk : k ≤ n) :
    symmPolyToWInvariant n R
        ⟨MvPolynomial.esymm (Fin n) R k, MvPolynomial.esymm_isSymmetric _ _ k⟩ =
      HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) R
        (minusculeDominantCoweight n k).val :=
  Subtype.ext (laurentOfMvPoly_esymm_eq_orbitSum R hk)

end SymmetricLaurentEmbedding

/-! ### 2. Integrality and Minuscule Dominance Rigidity -/

section IntegralityAndRigidity

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Every left coset `z ∈ (K₀ g K₀) / K₀` of an integral invertible matrix
`g ∈ integralMatrixSubring F n` has non-negative Iwasawa coweight coordinates. -/
theorem iwasawaWeight_nonneg_of_mem_integralMatrixSubring {n : ℕ} {g : GL (Fin n) F}
    (hg : (g : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n)
    {z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F])}
    (hz : z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F])
      ⟨g, Submonoid.mem_top _⟩ 1) :
    ∀ i : Fin n,
      0 ≤ Multiplicative.toAdd
        (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z) i := by
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one,
    one_mul] at hz
  obtain ⟨k₁, hk₁, k₂, hk₂, hrep_eq⟩ := DoubleCoset.mem_doubleCoset.mp hz
  obtain ⟨b, hb, k, hk, hbk⟩ := exists_iwasawa_upper F n (z.rep : GL (Fin n) F)
  have hw_eq : HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z =
      coweightHom F n ⟨b, hb⟩ := by
    conv_lhs => rw [← HeckeCoset.mk_rep z]
    exact HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) hb hk hbk
  have hb_gl : b = k₁ * g * (k₂ * k⁻¹) := by
    have h1 : b = (z.rep : GL (Fin n) F) * k⁻¹ := by rw [hbk]; group
    rw [h1, hrep_eq]; group
  have hk2_mem : k₂ * k⁻¹ ∈ K₀ := K₀.mul_mem hk₂ (K₀.inv_mem hk)
  have hb_int : (b : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n := by
    rw [hb_gl, Units.val_mul, Units.val_mul]
    exact (integralMatrixSubring F n).mul_mem
      ((integralMatrixSubring F n).mul_mem (mem_integralMatrixSubring_iff.mpr hk₁.1) hg)
      (mem_integralMatrixSubring_iff.mpr hk2_mem.1)
  intro i
  rw [hw_eq, coweightHom_apply, ← TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
    TauCeti.UpperTriangularGroup.diag_apply_val ⟨b, hb⟩ i]
  exact mem_integralMatrixSubring_iff.mp hb_int i i

/-- **Minuscule dominance rigidity**: for `k ≤ n`, the minuscule coweight `ω_k` is the unique
non-negative dominant coweight `μ` satisfying `μ ≤ ω_k` in dominance order. -/
theorem eq_minusculeCoweight_of_le_of_nonneg {n k : ℕ} (hk : k ≤ n)
    (μ : HeckeCosetModule.DominantCoweight n) (hμ_le : μ ≤ minusculeDominantCoweight n k)
    (hμ_nn : ∀ i : Fin n, 0 ≤ Multiplicative.toAdd μ.val i) :
    μ = minusculeDominantCoweight n k := by
  rw [HeckeCosetModule.dominantCoweight_le_iff] at hμ_le
  have hsum : ∑ i : Fin n, Multiplicative.toAdd μ.val i = (k : ℤ) :=
    hμ_le.1.trans (sum_minusculeDominantCoweight hk)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact HeckeCosetModule.DominantCoweight.ext
      (Multiplicative.toAdd.injective (funext fun i ↦ i.elim0))
  · have : NeZero n := ⟨hn.ne'⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), Multiplicative.toAdd μ.val i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hμ_nn i).mp (by simpa using hsum)
      apply HeckeCosetModule.DominantCoweight.ext; apply Multiplicative.toAdd.injective; ext i
      simp [hzero i (Finset.mem_univ i)]
    · have h0_le : Multiplicative.toAdd μ.val 0 ≤ 1 := by
        have hpre := hμ_le.2 0
        have hIic : Finset.Iic (0 : Fin n) = {0} := Finset.ext fun x ↦ by
          simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, Fin.val_zero,
            Nat.le_zero]
        rw [hIic, Finset.sum_singleton, Finset.sum_singleton,
          minusculeDominantCoweight_apply] at hpre
        simpa [hk_pos] using hpre
      have hle_one (i : Fin n) : Multiplicative.toAdd μ.val i ≤ 1 :=
        le_trans (μ.antitone (Fin.zero_le i)) h0_le
      have hlt_eq_one (j : Fin n) (hj : (j : ℕ) < k) : Multiplicative.toAdd μ.val j = 1 := by
        by_contra hne
        have hj0 : Multiplicative.toAdd μ.val j = 0 := by
          have h1 := hμ_nn j; have h2 := hle_one j; omega
        have hge_zero (i : Fin n) (hji : j ≤ i) : Multiplicative.toAdd μ.val i = 0 := by
          have h1 := hμ_nn i; have h2 := μ.antitone hji; omega
        have hsplit : (∑ i : Fin n, Multiplicative.toAdd μ.val i) =
            (∑ i ∈ Finset.univ.filter (· < j), Multiplicative.toAdd μ.val i) +
              ∑ i ∈ Finset.univ.filter (j ≤ ·), Multiplicative.toAdd μ.val i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)]
          congr 2; ext x; simp [not_lt]
        have htail : (∑ i ∈ Finset.univ.filter (j ≤ ·), Multiplicative.toAdd μ.val i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ hge_zero i (Finset.mem_filter.mp hi).2
        have hhead : (∑ i ∈ Finset.univ.filter (· < j), Multiplicative.toAdd μ.val i) ≤
            (j : ℤ) := by
          calc (∑ i ∈ Finset.univ.filter (· < j), Multiplicative.toAdd μ.val i)
              ≤ ∑ _i ∈ Finset.univ.filter (· < j), (1 : ℤ) :=
                Finset.sum_le_sum fun i _ ↦ hle_one i
            _ = ((Finset.univ.filter (· < j)).card : ℤ) := by simp
            _ = (j : ℤ) := by
                have hset : Finset.univ.filter (· < j) = Finset.Iio j := by ext; simp
                rw [hset, Fin.card_Iio]
        rw [hsplit, htail, add_zero] at hsum
        omega
      have hge_sum :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)), Multiplicative.toAdd μ.val i =
            0 := by
        have hsplit : (∑ i : Fin n, Multiplicative.toAdd μ.val i) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
              Multiplicative.toAdd μ.val i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)),
              Multiplicative.toAdd μ.val i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < k)]
          congr 2; ext x; simp [not_lt]
        have hcard : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k :=
          card_filter_lt_eq hk
        have hhead : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
            Multiplicative.toAdd μ.val i) = (k : ℤ) := by
          rw [Finset.sum_congr rfl fun i hi ↦ hlt_eq_one i (Finset.mem_filter.mp hi).2,
            Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
        rw [hsplit, hhead] at hsum
        omega
      have hge_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hμ_nn i).mp hge_sum
      apply HeckeCosetModule.DominantCoweight.ext; apply Multiplicative.toAdd.injective; ext i
      rw [minusculeDominantCoweight_apply]
      split_ifs with hik
      · exact hlt_eq_one i hik
      · exact hge_zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hik⟩)

private lemma sum_coweightHom_eq_of_mem_cartanDoubleCoset {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {lam : HeckeCosetModule.DominantCoweight n}
    {b : TauCeti.upperTriangularGroup (Fin n) F}
    (hb_mem : (b : GL (Fin n) F) ∈ cartanDoubleCosetSet π lam) :
    ∑ i : Fin n, Multiplicative.toAdd (coweightHom F n b) i =
      ∑ i : Fin n, Multiplicative.toAdd lam.val i := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hbg⟩ := (mem_cartanDoubleCosetSet_iff π lam _).mp hb_mem
  have hdet_eq : TauCeti.normalizedValuation F (det (b : GL (Fin n) F)) =
      TauCeti.normalizedValuation F (det (cartanDiag π lam.val : GL (Fin n) F)) := by
    rw [hbg, map_mul, map_mul, map_mul, map_mul,
      normalizedValuation_det_integral_eq_one hk₁,
      normalizedValuation_det_integral_eq_one hk₂, one_mul, mul_one]
  have hdet_b : Multiplicative.toAdd (TauCeti.normalizedValuation F (det (b : GL (Fin n) F))) =
      ∑ i : Fin n, Multiplicative.toAdd (coweightHom F n b) i := by
    have hdet_u : det (b : GL (Fin n) F) = ∏ i : Fin n, TauCeti.UpperTriangularGroup.diag b i :=
      Units.ext (by
        simp only [Units.coe_prod]; change ((b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det = _
        rw [Matrix.det_of_isUpperTriangular (TauCeti.UpperTriangularGroup.isUpperTriangular b)]
        exact Finset.prod_congr rfl fun i _ ↦
          (TauCeti.UpperTriangularGroup.diag_apply_val b i).symm)
    rw [hdet_u, map_prod, toAdd_prod]
    exact Finset.sum_congr rfl fun i _ ↦ (coweightHom_apply b i).symm
  have hdet_lam : Multiplicative.toAdd
      (TauCeti.normalizedValuation F (det (cartanDiag π lam.val : GL (Fin n) F))) =
      ∑ i : Fin n, Multiplicative.toAdd lam.val i := by
    rw [normalizedValuation_det_cartanDiag hπ, toAdd_ofAdd]
  rw [← hdet_b, ← hdet_lam, hdet_eq]

/-- Every left coset `z ∈ (K₀ π^{ω_k} K₀) / K₀` has Iwasawa weight coordinates in `{0, 1}`
summing to `k`, and hence lies in the `S_n`-orbit of `minusculeDominantCoweight n k`. -/
theorem iwasawaWeight_mem_orbit_minuscule {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n)
    {z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F])}
    (hz : z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F])
      ⟨cartanDiag π (minusculeDominantCoweight n k).val, Submonoid.mem_top _⟩ 1) :
    let ν := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z
    (∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i ∧ Multiplicative.toAdd ν i ≤ 1) ∧
      (∑ i : Fin n, Multiplicative.toAdd ν i = (k : ℤ)) ∧
      ∃ w : Equiv.Perm (Fin n), w • (minusculeDominantCoweight n k).val = ν := by
  classical
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  let g : GL (Fin n) F := cartanDiag π (minusculeDominantCoweight n k).val
  have hg_int : (g : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n := by
    rw [cartanDiag_mem_integralMatrixSubring_iff hπ]
    intro i; simp only [minusculeDominantCoweight_apply]; split_ifs <;> norm_num
  have hnn : ∀ i : Fin n, 0 ≤ Multiplicative.toAdd
      (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z) i :=
    iwasawaWeight_nonneg_of_mem_integralMatrixSubring hg_int hz
  have hz_dc := hz
  rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one,
    one_mul] at hz_dc
  obtain ⟨k₁, hk₁, k₂, hk₂, hrep_eq⟩ := DoubleCoset.mem_doubleCoset.mp hz_dc
  obtain ⟨b, hb, k', hk', hbk⟩ := exists_iwasawa_upper F n (z.rep : GL (Fin n) F)
  have hw_eq : HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z =
      coweightHom F n ⟨b, hb⟩ := by
    conv_lhs => rw [← HeckeCoset.mk_rep z]
    exact HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) hb hk' hbk
  have hb_mem : b ∈ cartanDoubleCosetSet π (minusculeDominantCoweight n k) := by
    refine (mem_cartanDoubleCosetSet_iff π (minusculeDominantCoweight n k) b).mpr
      ⟨k₁, hk₁, k₂ * k'⁻¹, K₀.mul_mem hk₂ (K₀.inv_mem hk'), ?_⟩
    have hb_gl : b = (z.rep : GL (Fin n) F) * k'⁻¹ := by rw [hbk]; group
    rw [hb_gl, hrep_eq]; group
  have hsum : ∑ i : Fin n, Multiplicative.toAdd
      (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z) i =
      (k : ℤ) := by
    rw [hw_eq, sum_coweightHom_eq_of_mem_cartanDoubleCoset hπ hb_mem,
      sum_minusculeDominantCoweight hk]
  have hpi_ginv : ((π : F) • (↑g⁻¹ : Matrix (Fin n) (Fin n) F)) ∈ integralMatrixSubring F n := by
    rw [mem_integralMatrixSubring_iff]
    intro i j
    dsimp only [g]
    rw [Matrix.smul_apply, smul_eq_mul, cartanDiag_inv, coe_cartanDiag, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [toAdd_inv, Pi.neg_apply, minusculeDominantCoweight_apply]
      split_ifs
      · rw [_root_.zpow_neg_one, mul_inv_cancel₀ π.ne_zero]; exact one_mem _
      · rw [neg_zero, zpow_zero, mul_one]
        rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
          (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]
        exact zero_le_one
    · rw [mul_zero]; exact zero_mem _
  have hbinv_int : ((π : F) • (↑b⁻¹ : Matrix (Fin n) (Fin n) F)) ∈
      integralMatrixSubring F n := by
    obtain ⟨k₁', hk₁', k₂', hk₂', hb_eq⟩ :=
      (mem_cartanDoubleCosetSet_iff π (minusculeDominantCoweight n k) b).mp hb_mem
    have hbinv : (↑b⁻¹ : Matrix (Fin n) (Fin n) F) =
        (↑k₂'⁻¹ : Matrix (Fin n) (Fin n) F) * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) *
          (↑k₁'⁻¹ : Matrix (Fin n) (Fin n) F) := by
      have hgl : b⁻¹ = k₂'⁻¹ * g⁻¹ * k₁'⁻¹ := by rw [hb_eq]; dsimp only [g]; group
      rw [hgl, Units.val_mul, Units.val_mul]
    rw [hbinv, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
    exact (integralMatrixSubring F n).mul_mem
      ((integralMatrixSubring F n).mul_mem
        (mem_integralMatrixSubring_iff.mpr (K₀.inv_mem hk₂').1) hpi_ginv)
      (mem_integralMatrixSubring_iff.mpr (K₀.inv_mem hk₁').1)
  have hle_one : ∀ i : Fin n, Multiplicative.toAdd
      (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z) i ≤ 1 := by
    intro i
    have hii := mem_integralMatrixSubring_iff.mp hbinv_int i i
    change (π : F) * ((↑b⁻¹ : Matrix (Fin n) (Fin n) F) i i) ∈ 𝒪[F] at hii
    have hdiag_inv : ((↑b⁻¹ : Matrix (Fin n) (Fin n) F) i i) =
        ((TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩ i)⁻¹ : Fˣ) := by
      rw [← show ((⟨b, hb⟩⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) = b⁻¹ from
          rfl, ← TauCeti.UpperTriangularGroup.diag_apply_val ⟨b, hb⟩⁻¹ i, map_inv, Pi.inv_apply]
    rw [hdiag_inv, ← Units.val_mul, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      map_mul, map_inv, toAdd_mul, toAdd_inv, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd,
      ← coweightHom_apply ⟨b, hb⟩ i, ← hw_eq] at hii
    omega
  refine ⟨fun i ↦ ⟨hnn i, hle_one i⟩, hsum, ?_⟩
  let ν := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z
  let t : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Multiplicative.toAdd ν i = 1
  have hν_eq : ν = subsetCoweight t := by
    apply Multiplicative.toAdd.injective; ext i
    simp only [subsetCoweight, toAdd_ofAdd, t, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi
    · exact hi
    · have h1 := hnn i; have h2 := hle_one i; dsimp only [ν] at hi ⊢; omega
  have ht_card : t.card = k := by
    have hsum_t : ∑ i : Fin n, Multiplicative.toAdd ν i = (t.card : ℤ) := by
      have hcongr : (∑ i : Fin n, Multiplicative.toAdd ν i) =
          ∑ i : Fin n, if i ∈ t then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          have := congrFun (congrArg Multiplicative.toAdd hν_eq) i
          simpa [subsetCoweight] using this
      rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, mul_one]
    have hcard_z : (t.card : ℤ) = (k : ℤ) := hsum_t.symm.trans hsum
    exact Int.ofNat.inj hcard_z
  obtain ⟨w, hw⟩ := exists_perm_smul_minuscule_of_card_eq hk ht_card
  exact ⟨w, hw.trans hν_eq.symm⟩

end IntegralityAndRigidity

/-! ### 3. Dominance-Order Triangularity and Minuscule Satake Formulas -/

section MinusculeSatakeFormula

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Simplification `(√q)^{2m} = q^m` in `ℂ` for `q = Nat.card 𝓀[F]`. -/
theorem sqrt_natCard_residueField_pow_two_mul (m : ℕ) :
    (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (2 * m) = (Nat.card 𝓀[F] : ℂ) ^ m := by
  have hsq : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ 2 = (Nat.card 𝓀[F] : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [pow_mul, hsq]

private lemma satakeTransform_leading_coeff_eq {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight n) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (HeckeCosetModule.single ℂ
          (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
            ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1)).coeff lam.val =
      (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (twoRhoPairing lam.val) := by
  rw [satakeTransform_single_coeff_eq, card_iwasawa_fiber_cartanDoubleCoset_self hπ lam,
    modularHalfChar_apply, ← twoRhoPairing_eq_sum_lt]
  set m : ℕ := (twoRhoPairing lam.val).toNat
  have hm_eq : (m : ℤ) = twoRhoPairing lam.val :=
    Int.toNat_of_nonneg (twoRhoPairing_nonneg_of_dominant lam)
  have hne : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
  have hsq : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ 2 = (Nat.card 𝓀[F] : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [← hm_eq, Nat.cast_pow, ← hsq, ← pow_mul, ← zpow_natCast, ← zpow_add₀ hne]
  congr 1; omega

private noncomputable def revNegCoweight {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) :
    HeckeCosetModule.DominantCoweight n where
  val := Multiplicative.ofAdd fun i ↦ -Multiplicative.toAdd lam.val (Fin.rev i)
  antitone := fun i j hij ↦ by
    simp only [toAdd_ofAdd, neg_le_neg_iff]
    exact lam.antitone (Fin.rev_le_rev.mpr hij)

private lemma revNegCoweight_apply {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n)
    (i : Fin n) :
    Multiplicative.toAdd (revNegCoweight lam).val i =
      -Multiplicative.toAdd lam.val (Fin.rev i) := by
  dsimp only [revNegCoweight]; rw [toAdd_ofAdd]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma inv_mem_cartanDoubleCoset_revNeg {n : ℕ} (π : Fˣ)
    {lam : HeckeCosetModule.DominantCoweight n} {b : TauCeti.upperTriangularGroup (Fin n) F}
    (hb_mem : (b : GL (Fin n) F) ∈ cartanDoubleCosetSet π lam) :
    ((b⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) ∈
      cartanDoubleCosetSet π (revNegCoweight lam) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hbg⟩ := (mem_cartanDoubleCosetSet_iff π lam _).mp hb_mem
  let Wgl : GL (Fin n) F := TauCeti.permutationGL Fin.revPerm
  have hW_conj : (cartanDiag π lam.val)⁻¹ =
      Wgl * cartanDiag π (revNegCoweight lam).val * Wgl⁻¹ := by
    rw [cartanDiag_inv]
    rw [← coe_diagonalHom_coweight, TauCeti.UpperTriangularGroup.coe_diagonalHom,
      ← coe_diagonalHom_coweight, TauCeti.UpperTriangularGroup.coe_diagonalHom,
      TauCeti.permutationGL_mul_diagGL_mul_inv (k := F) Fin.revPerm]
    congr 1; ext i
    rw [revNegCoweight_apply, toAdd_inv, Pi.neg_apply,
      show Fin.revPerm⁻¹ i = Fin.rev i from by rw [Equiv.Perm.inv_def]; rfl, Fin.rev_rev]
  refine (mem_cartanDoubleCosetSet_iff π (revNegCoweight lam) _).mpr ⟨k₂⁻¹ * Wgl,
    (integralSubgroup (Fin n) 𝒪[F]).mul_mem ((integralSubgroup (Fin n) 𝒪[F]).inv_mem hk₂)
      (permutationGL_mem_integralSubgroup Fin.revPerm), Wgl⁻¹ * k₁⁻¹,
    (integralSubgroup (Fin n) 𝒪[F]).mul_mem
      ((integralSubgroup (Fin n) 𝒪[F]).inv_mem (permutationGL_mem_integralSubgroup Fin.revPerm))
      ((integralSubgroup (Fin n) 𝒪[F]).inv_mem hk₁), ?_⟩
  change (b : GL (Fin n) F)⁻¹ = _
  rw [hbg, _root_.mul_inv_rev, _root_.mul_inv_rev, hW_conj]; group

private lemma prefix_le_of_mem_cartanDoubleCoset {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {lam : HeckeCosetModule.DominantCoweight n}
    {b : TauCeti.upperTriangularGroup (Fin n) F}
    (hb_mem : (b : GL (Fin n) F) ∈ cartanDoubleCosetSet π lam) (r : Fin n) :
    ∑ i ≤ r, Multiplicative.toAdd (coweightHom F n b) i ≤
      ∑ i ≤ r, Multiplicative.toAdd lam.val i := by
  let lam_neg := revNegCoweight lam
  have hbinv_mem := inv_mem_cartanDoubleCoset_revNeg π hb_mem
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  let m : ℕ := Finset.univ.sup (fun i : Fin n ↦ (-Multiplicative.toAdd lam_neg.val i).toNat)
  have hm (i : Fin n) : 0 ≤ Multiplicative.toAdd lam_neg.val i + (m : ℤ) := by
    have := Finset.le_sup (f := fun i : Fin n ↦ (-Multiplicative.toAdd lam_neg.val i).toNat)
      (Finset.mem_univ i); omega
  obtain ⟨M, hM_map, hprefix⟩ := addVal_minor_bound_of_mem_cartanDoubleCoset hπ hbinv_mem hm
  let k : ℕ := r.1 + 1; have hk : k ≤ n := r.isLt
  let b_mat := (((b⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) :
    Matrix (Fin n) (Fin n) F)
  have hminor_sum : ∏ i : Fin k,
      ((TauCeti.UpperTriangularGroup.diag b⁻¹ (Fin.castLE hk i) : Fˣ) : F) =
      (b_mat.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
    have hup : (b_mat.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsUpperTriangular :=
      fun _ _ hij ↦ TauCeti.UpperTriangularGroup.isUpperTriangular b⁻¹ hij
    rw [Matrix.det_of_isUpperTriangular hup]
    exact Finset.prod_congr rfl fun i _ ↦
      TauCeti.UpperTriangularGroup.diag_apply_val b⁻¹ (Fin.castLE hk i)
  have hle_minor := (hprefix k hk).2 (Fin.castLE hk) (Fin.castLE hk)
  let x : Fˣ := (π ^ m) ^ k * ∏ i : Fin k, TauCeti.UpperTriangularGroup.diag b⁻¹ (Fin.castLE hk i)
  have hx_eq : (((M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det : 𝒪[F]) : F) = (x : F) := by
    rw [show (((M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det : 𝒪[F]) : F) =
      ((M.submatrix (Fin.castLE hk) (Fin.castLE hk)).map (algebraMap 𝒪[F] F)).det by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl,
      show (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).map (algebraMap 𝒪[F] F) =
        ((π : F) ^ m) • (b_mat.submatrix (Fin.castLE hk) (Fin.castLE hk)) by
        ext i j; exact congrArg (fun X : Matrix (Fin n) (Fin n) F ↦ X _ _) hM_map,
      Matrix.det_smul, Fintype.card_fin, ← hminor_sum]
    simp only [x, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod]
  rw [addVal_eq_toNat_normalizedValuation hπ hϖ_irr hϖ_eq _ x hx_eq,
    ← Nat.cast_sum, Nat.cast_le] at hle_minor
  have hx_nn : 0 ≤ Multiplicative.toAdd (TauCeti.normalizedValuation F x) := by
    rw [← TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, ← hx_eq]; exact Subtype.prop _
  have hx_add : Multiplicative.toAdd (TauCeti.normalizedValuation F x) =
      ∑ i : Fin k, (Multiplicative.toAdd (coweightHom F n b⁻¹) (Fin.castLE hk i) + (m : ℤ)) := by
    simp only [x, map_mul, map_pow, map_prod, toAdd_mul, toAdd_pow, toAdd_prod,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, nsmul_eq_mul, _root_.mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, add_comm]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ (coweightHom_apply b⁻¹ _).symm)
  have hle_int :
      (∑ i : Fin k, (Multiplicative.toAdd lam_neg.val (Fin.rev (Fin.castLE hk i)) + m)) ≤
      ∑ i : Fin k, (Multiplicative.toAdd (coweightHom F n b⁻¹) (Fin.castLE hk i) + (m : ℤ)) := by
    have hnat_l :
        (∑ i : Fin k, (Multiplicative.toAdd lam_neg.val (Fin.rev (Fin.castLE hk i)) + m)) =
        ((∑ i : Fin k,
          (Multiplicative.toAdd lam_neg.val (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ) : ℤ) := by
      push_cast; exact Finset.sum_congr rfl fun i _ ↦ (Int.toNat_of_nonneg (hm _)).symm
    rw [hnat_l, ← hx_add, ← Int.toNat_of_nonneg hx_nn]; exact Int.ofNat_le.mpr hle_minor
  have hneg_le : (∑ i : Fin k, (-Multiplicative.toAdd lam.val (Fin.castLE hk i))) ≤
      (∑ i : Fin k, (-Multiplicative.toAdd (coweightHom F n b) (Fin.castLE hk i))) := by
    simp_rw [show ∀ i : Fin k, Multiplicative.toAdd lam_neg.val (Fin.rev (Fin.castLE hk i)) =
        -Multiplicative.toAdd lam.val (Fin.castLE hk i) from fun i ↦ by
          simp only [lam_neg, revNegCoweight_apply, Fin.rev_rev],
      show ∀ i : Fin k, Multiplicative.toAdd (coweightHom F n b⁻¹) (Fin.castLE hk i) =
        -Multiplicative.toAdd (coweightHom F n b) (Fin.castLE hk i) from fun i ↦ by
          rw [map_inv, toAdd_inv, Pi.neg_apply], Finset.sum_add_distrib] at hle_int
    linarith
  let e : Fin k ≃ Finset.Iic r :=
    { toFun i := ⟨Fin.castLE hk i,
        Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp i.isLt))⟩
      invFun y := ⟨y.1.1, Nat.lt_succ_iff.mpr (Fin.le_def.mp (Finset.mem_Iic.mp y.2))⟩
      left_inv _ := by ext; rfl
      right_inv _ := by ext; rfl }
  have hsum_cast (f : Fin n → ℤ) : (∑ i : Fin k, f (Fin.castLE hk i)) = ∑ i ≤ r, f i := by
    rw [← Finset.sum_coe_sort (Finset.Iic r)]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp_rw [Finset.sum_neg_distrib] at hneg_le
  rw [hsum_cast (fun i ↦ Multiplicative.toAdd lam.val i),
    hsum_cast (fun i ↦ Multiplicative.toAdd (coweightHom F n b) i)] at hneg_le
  linarith

private lemma satakeTransform_cartanDiag_coeff_mem_le {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam μ : HeckeCosetModule.DominantCoweight n)
    (hcoeff : (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (HeckeCosetModule.single ℂ
          (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
            ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1)).coeff μ.val ≠ 0) :
    μ ≤ lam := by
  classical
  rw [satakeTransform_single_coeff_eq, mul_ne_zero_iff] at hcoeff
  have hcard_pos : 0 < ((HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F])
      ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1).filter fun z ↦
      HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z =
        μ.val).card :=
    Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hcoeff.1)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hz_orb, hz_wt⟩ := Finset.mem_filter.mp hz
  rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one,
    one_mul] at hz_orb
  obtain ⟨b, hb_mem, k, hk_mem, hbk⟩ := exists_iwasawa_upper F n (z.rep : GL (Fin n) F)
  have hb_eq : coweightHom F n ⟨b, hb_mem⟩ = μ.val := by
    have h1 := HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) hb_mem hk_mem hbk
    rw [HeckeCoset.mk_rep z, hz_wt] at h1
    exact h1.symm
  have hb_in : b ∈ cartanDoubleCosetSet π lam := by
    obtain ⟨k₁, hk₁, k₂, hk₂, hrep_eq⟩ := DoubleCoset.mem_doubleCoset.mp hz_orb
    refine (mem_cartanDoubleCosetSet_iff π lam b).mpr ⟨k₁, hk₁, k₂ * k⁻¹,
      (integralSubgroup (Fin n) 𝒪[F]).mul_mem hk₂ ((integralSubgroup (Fin n) 𝒪[F]).inv_mem hk_mem),
      ?_⟩
    have hb_gl : b = (z.rep : GL (Fin n) F) * k⁻¹ := by rw [hbk]; group
    rw [hb_gl, hrep_eq]; group
  rw [HeckeCosetModule.dominantCoweight_le_iff, ← hb_eq]
  exact ⟨sum_coweightHom_eq_of_mem_cartanDoubleCoset hπ hb_in,
    fun r ↦ prefix_le_of_mem_cartanDoubleCoset hπ hb_in r⟩

/-- **Conditional dominance-order triangularity expansion** of `satakeTransform` on `[K₀ π^λ K₀]`
in the `S_n`-orbit-sum basis, given `S_n`-invariance of the image, with exact leading coefficient
`(√q)^{⟨2ρ, λ⟩}`. -/
theorem satakeTransform_cartanBasis_expansion_of_wInvariant {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight n)
    (hinv : HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (HeckeCosetModule.single ℂ
          (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
            ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1) ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ))) :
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
            MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) := by
  classical
  dsimp only
  let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
  let Tlam : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ :=
    HeckeCosetModule.single ℂ
      (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1
  let domSet : Set (Multiplicative (Fin n → ℤ)) :=
    {ν | Antitone (Multiplicative.toAdd ν)}
  have horbit : ∀ ν : Multiplicative (Fin n → ℤ),
      ∃! lamS : domSet, ∃ w : Equiv.Perm (Fin n), w • (lamS : Multiplicative (Fin n → ℤ)) = ν := by
    intro ν
    obtain ⟨lam₀, hlam₀, huniq⟩ := HeckeCosetModule.existsUnique_perm_smul_eq_of_dominant n ν
    refine ⟨⟨lam₀.val, lam₀.antitone⟩, hlam₀, fun μS hμS ↦ ?_⟩
    exact Subtype.ext (congrArg HeckeCosetModule.DominantCoweight.val
      (huniq ⟨μS.1, μS.2⟩ hμS))
  let mBasis := HeckeCosetModule.orbitSumBasis (R := ℂ) horbit
  let p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ)) := ⟨S Tlam, hinv⟩
  have hp_repr : p = ∑ μS ∈ (mBasis.repr p).support,
      (mBasis.repr p μS) • HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ μS.1 := by
    conv_lhs => rw [← mBasis.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun μS _ ↦ by rw [HeckeCosetModule.orbitSumBasis_apply]
  have hfin_domSet :
      {μS : domSet | (⟨μS.1, μS.2⟩ : HeckeCosetModule.DominantCoweight n) ≤ lam}.Finite := by
    refine Set.Finite.of_finite_image
      (f := fun μS : domSet ↦ (⟨μS.1, μS.2⟩ : HeckeCosetModule.DominantCoweight n))
      ((HeckeCosetModule.finite_dominantCoweight_le lam).subset ?_)
      (fun a _ b _ hab ↦ Subtype.ext (congrArg HeckeCosetModule.DominantCoweight.val hab))
    rintro _ ⟨μS, hμS, rfl⟩; rw [Set.mem_ofPred_eq] at hμS ⊢; exact hμS
  have hsupp : (mBasis.repr p).support ⊆ hfin_domSet.toFinset := by
    intro μS hμS
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [Finsupp.mem_support_iff, HeckeCosetModule.orbitSumBasis_repr_apply] at hμS
    exact satakeTransform_cartanDiag_coeff_mem_le hπ lam ⟨μS.1, μS.2⟩ hμS
  have hp_fin : p = ∑ μS ∈ hfin_domSet.toFinset,
      (mBasis.repr p μS) • HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ μS.1 := by
    conv_lhs => rw [hp_repr]
    refine Finset.sum_subset hsupp fun μS _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
  have hp_coe : (p : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) =
      ∑ μS ∈ hfin_domSet.toFinset,
        ((S Tlam).coeff μS.1) •
          (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ μS.1 :
            MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) := by
    change ((HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ))).val p) = _
    conv_lhs => rw [hp_fin]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μS _ ↦ ?_
    rw [AlgHom.map_smul_of_tower, HeckeCosetModule.orbitSumBasis_repr_apply]; rfl
  have hsum_dom : (∑ μS ∈ hfin_domSet.toFinset,
      ((S Tlam).coeff μS.1) •
        (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ μS.1 :
          MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ)))) =
      ∑ μ ∈ (HeckeCosetModule.finite_dominantCoweight_le lam).toFinset,
        ((S Tlam).coeff μ.val) •
          (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ μ.val :
            MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) := by
    refine Finset.sum_bij (fun μS _ ↦ ⟨μS.1, μS.2⟩)
      (fun μS hμS ↦ by simpa [Set.Finite.mem_toFinset] using hμS)
      (fun a _ b _ h ↦ Subtype.ext (congrArg HeckeCosetModule.DominantCoweight.val h))
      (fun μ hμ ↦ ⟨⟨μ.val, μ.antitone⟩, by simpa [Set.Finite.mem_toFinset] using hμ, rfl⟩)
      (fun _ _ ↦ rfl)
  have hlam_mem : lam ∈ (HeckeCosetModule.finite_dominantCoweight_le lam).toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have herase_eq : (HeckeCosetModule.finite_dominantCoweight_le lam).toFinset.erase lam =
      ((HeckeCosetModule.finite_dominantCoweight_le lam).subset
        (show {μ : HeckeCosetModule.DominantCoweight n | μ < lam} ⊆ _ from by
          intro μ h; rw [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h)).toFinset := by
    ext μ
    simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, lt_iff_le_and_ne]
    exact ⟨fun ⟨hne, hle⟩ ↦ ⟨hle, hne⟩, fun ⟨hle, hne⟩ ↦ ⟨hne, hle⟩⟩
  change (p : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) = _
  rw [hp_coe, hsum_dom, ← Finset.add_sum_erase _ _ hlam_mem, herase_eq,
    satakeTransform_leading_coeff_eq hπ lam]

/-- **Unconditional leading coefficient** of `satakeTransform` on the `k`-th minuscule Hecke
operator `T_k`: at `ω_k = minusculeDominantCoweight n k`, the coefficient equals `(√q)^{k(n - k)}`
whenever `k ≤ n`. -/
theorem satakeTransform_minusculeHecke_coeff_self {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (minusculeHeckeElem F ℂ (n := n) π k)).coeff
        (minusculeDominantCoweight n k).val =
      (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (k * (n - k)) := by
  rw [minusculeHeckeElem_eq_single_minusculeDoubleCoset n ℂ π hk, minusculeDoubleCoset_def,
    satakeTransform_leading_coeff_eq hπ (minusculeDominantCoweight n k),
    twoRhoPairing_minusculeDominantCoweight hk, ← Int.ofNat_sub hk, ← Int.natCast_mul,
    zpow_natCast]

/-- **Unconditional orbit support** of `satakeTransform` on `T_k`: every coefficient outside
the `S_n`-orbit `Equiv.Perm (Fin n) • (minusculeDominantCoweight n k).val` vanishes for
`k ≤ n`. -/
theorem satakeTransform_minusculeHecke_coeff_eq_zero_of_notMem_orbit {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n)
    {ν : Multiplicative (Fin n → ℤ)}
    (hnot : ¬ ∃ w : Equiv.Perm (Fin n), w • (minusculeDominantCoweight n k).val = ν) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (minusculeHeckeElem F ℂ (n := n) π k)).coeff ν = 0 := by
  classical
  by_contra hc
  change _ ≠ 0 at hc
  rw [minusculeHeckeElem_eq_single_minusculeDoubleCoset n ℂ π hk, minusculeDoubleCoset_def,
    satakeTransform_single_coeff_eq, mul_ne_zero_iff] at hc
  have hcard_pos : 0 < ((HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F])
      ⟨cartanDiag π (minusculeDominantCoweight n k).val, Submonoid.mem_top _⟩ 1).filter
        fun z ↦
      HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν).card :=
    Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hc.1)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hz_orb, hz_wt⟩ := Finset.mem_filter.mp hz
  obtain ⟨_, _, w, hw⟩ := iwasawaWeight_mem_orbit_minuscule hπ hk hz_orb
  exact hnot ⟨w, hw.trans hz_wt⟩

/-- **Explicit Satake transform of the `k`-th minuscule Hecke operator** (conditional on
`S_n`-invariance): for `k ≤ n`, `satakeTransform` maps `T_k` to
`(√q)^{k(n - k)} · orbitSum ω_k`. -/
theorem satakeTransform_minusculeHecke_of_wInvariant {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n)
    (hinv : HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (minusculeHeckeElem F ℂ (n := n) π k) ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ))) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (minusculeHeckeElem F ℂ (n := n) π k) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (k * (n - k))) •
        (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ
          (minusculeDominantCoweight n k).val :
          MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) := by
  ext ν
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hex : ∃ w : Equiv.Perm (Fin n), w • (minusculeDominantCoweight n k).val = ν
  · obtain ⟨w, rfl⟩ := hex
    rw [HeckeCosetModule.mem_wInvariantSubalgebra_iff] at hinv
    rw [hinv w (minusculeDominantCoweight n k).val, satakeTransform_minusculeHecke_coeff_self hπ hk,
      HeckeCosetModule.coeff_orbitSum_of_exists ⟨w, rfl⟩, mul_one]
  · rw [satakeTransform_minusculeHecke_coeff_eq_zero_of_notMem_orbit hπ hk hex,
      HeckeCosetModule.coeff_orbitSum_of_not_exists hex, mul_zero]

/-- **Minuscule Satake formula in symmetric polynomials** (conditional on `S_n`-invariance):
for `k ≤ n`, `satakeTransform` sends `T_k` to
`(√q)^{k(n - k)} · laurentOfMvPoly n ℂ (MvPolynomial.esymm (Fin n) ℂ k)`. -/
theorem satakeTransform_minusculeHecke_eq_esymm_of_wInvariant {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n)
    (hinv : HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (minusculeHeckeElem F ℂ (n := n) π k) ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ))) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (minusculeHeckeElem F ℂ (n := n) π k) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (k * (n - k))) •
        laurentOfMvPoly n ℂ (MvPolynomial.esymm (Fin n) ℂ k) := by
  rw [satakeTransform_minusculeHecke_of_wInvariant hπ hk hinv,
    laurentOfMvPoly_esymm_eq_orbitSum ℂ hk]

/-- The `S_n`-orbit sum of the central coweight `ω_n = (1, ..., 1)` is the single monomial
`MonoidAlgebra.single (minusculeDominantCoweight n n).val 1`. -/
theorem orbitSum_minusculeCoweight_top (n : ℕ) (R : Type*) [CommSemiring R] :
    (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) R (minusculeDominantCoweight n n).val :
        MonoidAlgebra R (Multiplicative (Fin n → ℤ))) =
      MonoidAlgebra.single (minusculeDominantCoweight n n).val (1 : R) := by
  have hfix (w : Equiv.Perm (Fin n)) :
      w • (minusculeDominantCoweight n n).val = (minusculeDominantCoweight n n).val := by
    apply Multiplicative.toAdd.injective; ext i
    rw [HeckeCosetModule.perm_smul_multiplicative_apply, minusculeDominantCoweight_apply,
      minusculeDominantCoweight_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (w⁻¹ i).isLt h),
      ite_eq_left_iff.mpr (fun h ↦ absurd i.isLt h)]
  have hfin : (Set.finite_range fun w : Equiv.Perm (Fin n) ↦
      w • (minusculeDominantCoweight n n).val).toFinset =
        {(minusculeDominantCoweight n n).val} := by
    ext ν
    simp only [Set.Finite.mem_toFinset, Set.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨w, hw⟩ ↦ hw.symm.trans (hfix w), fun h ↦ ⟨1, by rw [one_smul, h]⟩⟩
  rw [HeckeCosetModule.coe_orbitSum_def, hfin, Finset.sum_singleton]

/-- Equality between the top minuscule monomial `e^{ω_n}` and the `n`-th elementary symmetric
polynomial `laurentOfMvPoly n R (MvPolynomial.esymm (Fin n) R n)`. -/
theorem single_minusculeCoweight_top_eq_laurent_esymm (n : ℕ) (R : Type*) [CommSemiring R] :
    MonoidAlgebra.single (minusculeDominantCoweight n n).val (1 : R) =
      laurentOfMvPoly n R (MvPolynomial.esymm (Fin n) R n) := by
  rw [laurentOfMvPoly_esymm_eq_orbitSum R le_rfl, orbitSum_minusculeCoweight_top]

/-- **Unconditional Satake transform of the top minuscule Hecke operator `T_n`**:
`satakeTransform` maps `T_n` to `MonoidAlgebra.single ω_n 1`, which equals
`laurentOfMvPoly n ℂ (MvPolynomial.esymm (Fin n) ℂ n)`. -/
theorem satakeTransform_minusculeHecke_top {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (minusculeHeckeElem F ℂ (n := n) π n) =
      MonoidAlgebra.single (minusculeDominantCoweight n n).val (1 : ℂ) := by
  ext ν
  by_cases hν : ν = (minusculeDominantCoweight n n).val
  · subst hν
    rw [satakeTransform_minusculeHecke_coeff_self hπ le_rfl, Nat.sub_self, mul_zero, pow_zero,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · have hnot : ¬ ∃ w : Equiv.Perm (Fin n),
        w • (minusculeDominantCoweight n n).val = ν := by
      rintro ⟨w, hw⟩
      have hfix :
          w • (minusculeDominantCoweight n n).val = (minusculeDominantCoweight n n).val := by
        apply Multiplicative.toAdd.injective; ext i
        rw [HeckeCosetModule.perm_smul_multiplicative_apply, minusculeDominantCoweight_apply,
          minusculeDominantCoweight_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (w⁻¹ i).isLt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd i.isLt h)]
      exact hν (hw.symm.trans hfix)
    rw [satakeTransform_minusculeHecke_coeff_eq_zero_of_notMem_orbit hπ le_rfl hnot,
      MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hν)]

end MinusculeSatakeFormula

/-! ### 4. Concrete `GL_3(ℚ_p)` Minuscule Witness -/

section GL3MinusculeWitness

/-- **Concrete `GL_3(ℚ_p)` minuscule witness**: for every prime `p`, over `ℚ_[p]` with
uniformizer `π_p = p`, verifies the unconditional leading coefficients at `ω_1, ω_2, ω_3`,
`S(T_3) = e_3(X)`, invertibility of `T_3`, non-vanishing of `S(T_1)`, the symmetric-orbit
identity `e_1(X) = orbitSum ω_1`, and the conditional `S(T_1) = p · e_1(X)`,
`S(T_2) = p · e_2(X)` formulas assuming `S_3`-invariance. -/
private theorem exists_gl3_minuscule_satake_witness (p : ℕ) [Fact p.Prime] :
    let π_p : ℚ_[p]ˣ :=
      Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
    (S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1)).coeff
        (minusculeDominantCoweight 3 1).val = (p : ℂ) ∧
      (S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2)).coeff
        (minusculeDominantCoweight 3 2).val = (p : ℂ) ∧
      (S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3)).coeff
        (minusculeDominantCoweight 3 3).val = 1 ∧
      S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3) =
        laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 3) ∧
      IsUnit (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3) ∧
      S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) ≠ 0 ∧
      laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) =
        (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 3)) ℂ
          (minusculeDominantCoweight 3 1).val :
          MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ))) ∧
      (S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) ∈
          HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 3)) ℂ
            (Multiplicative (Fin 3 → ℤ)) →
        S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) =
          (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1)) ∧
      (S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2) ∈
          HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 3)) ℂ
            (Multiplicative (Fin 3 → ℤ)) →
        S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2) =
          (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 2)) := by
  let π_p : ℚ_[p]ˣ :=
    Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hπ_p : TauCeti.IsUniformizer (K := ℚ_[p]) π_p := TauCeti.Padic.isUniformizer_natCast_self p
  have hsqrt2 : (Real.sqrt (Nat.card 𝓀[ℚ_[p]] : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    have h := sqrt_natCard_residueField_pow_two_mul (F := ℚ_[p]) 1
    rw [mul_one, pow_one, _root_.Padic.natCard_residueField p] at h
    rw [_root_.Padic.natCard_residueField p]
    exact h
  have hc1 : (HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1)).coeff
      (minusculeDominantCoweight 3 1).val = (p : ℂ) := by
    have h := satakeTransform_minusculeHecke_coeff_self (F := ℚ_[p]) (n := 3) (k := 1) hπ_p
      (by decide)
    rwa [show 1 * (3 - 1) = 2 by decide, hsqrt2] at h
  have hc2 : (HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2)).coeff
      (minusculeDominantCoweight 3 2).val = (p : ℂ) := by
    have h := satakeTransform_minusculeHecke_coeff_self (F := ℚ_[p]) (n := 3) (k := 2) hπ_p
      (by decide)
    rwa [show 2 * (3 - 2) = 2 by decide, hsqrt2] at h
  have hc3 : (HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3)).coeff
      (minusculeDominantCoweight 3 3).val = 1 := by
    have h := satakeTransform_minusculeHecke_coeff_self (F := ℚ_[p]) (n := 3) (k := 3) hπ_p
      (by decide)
    rwa [show 3 * (3 - 3) = 0 by decide, pow_zero] at h
  have hT3 : HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3) =
      laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 3) := by
    rw [satakeTransform_minusculeHecke_top hπ_p,
      single_minusculeCoweight_top_eq_laurent_esymm 3 ℂ]
  have hunit : IsUnit (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3) :=
    Matrix.GeneralLinearGroup.isUnit_minusculeHeckeElem_top ℚ_[p] ℂ (n := 3) π_p
  have hne : HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun x : MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ)) ↦
      x.coeff (minusculeDominantCoweight 3 1).val) h0
    rw [hc1, MonoidAlgebra.coeff_zero] at hcoeff
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hcoeff
  have he1 : laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) =
      (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 3)) ℂ
        (minusculeDominantCoweight 3 1).val :
        MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ))) :=
    laurentOfMvPoly_esymm_eq_orbitSum ℂ (by decide)
  have hT1 : HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 3)) ℂ
        (Multiplicative (Fin 3 → ℤ)) →
      HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
        (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
        (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) =
        (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) := fun hinv ↦ by
    have h := satakeTransform_minusculeHecke_eq_esymm_of_wInvariant (F := ℚ_[p]) (n := 3) (k := 1)
      hπ_p (by decide) hinv
    rwa [show 1 * (3 - 1) = 2 by decide, hsqrt2] at h
  have hT2 : HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2) ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 3)) ℂ
        (Multiplicative (Fin 3 → ℤ)) →
      HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
        (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
        (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2) =
        (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 2) := fun hinv ↦ by
    have h := satakeTransform_minusculeHecke_eq_esymm_of_wInvariant (F := ℚ_[p]) (n := 3) (k := 2)
      hπ_p (by decide) hinv
    rwa [show 2 * (3 - 2) = 2 by decide, hsqrt2] at h
  exact ⟨hc1, hc2, hc3, hT3, hunit, hne, he1, hT1, hT2⟩

end GL3MinusculeWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
