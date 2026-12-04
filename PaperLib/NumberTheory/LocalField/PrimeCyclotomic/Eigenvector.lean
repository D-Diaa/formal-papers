module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PaperLib.NumberTheory.LocalField.PrimeCyclotomic.Basic

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Galois Group, Teichmüller Lift, and the LGM Eigenvector Theorem for `ℚ_[p](ζ_p)`

For any prime `p`, let `K = PadicPrimeCyclotomic p := CyclotomicField p ℚ_[p]` with uniformizer
`κ = kappa p = ζ_p - 1` and fractional ideal powers `pPow p n`.

This file establishes:
1. The cyclotomic Galois isomorphism `galEquivUnitsZMod p : Gal(K / ℚ_[p]) ≃* (ZMod p)ˣ` and
   `galAut p u : Gal(K / ℚ_[p])`, together with triviality of the Galois action on the residue
   field `𝓀[K]` (`galois_acts_trivially_on_residueField`).
2. The Teichmüller lift `teichmuller p : (ZMod p)ˣ →* 𝒪[ℚ_[p]]ˣ` and the fundamental congruence
   `galAut p u (κ ^ n) - (teichmuller p u) ^ n * κ ^ n ∈ pPow p (n + 1)` for all `u : (ZMod p)ˣ`
   and `n : ℤ`.
3. The Leedham-Green–McKay (1984) Eigenvector Theorem: for any generator `r` of `(ZMod p)ˣ`,
   the Lagrange-projected eigenvectors `eigenvector p r hr n` satisfy
   `galAut p u (e_n) = (teichmuller p u) ^ n * e_n` for all `u : (ZMod p)ˣ`,
   `e_n - κ ^ n ∈ pPow p (n + 1)`, and `intVal p (e_n) = n`; the family
   `{e_{i + j} | 0 ≤ j < p - 1}` is both a `ℚ_[p]`-basis of `K` and an `𝒪[ℚ_[p]]`-basis of
   `pPow p i`; every eigenspace of `galAut p r` for eigenvalue `(teichmuller p r) ^ m`
   (`m : Fin (p - 1)`) is `1`-dimensional; every eigenvalue of `galAut p r` equals
   `(teichmuller p r) ^ m` for a unique `m : Fin (p - 1)`; and every nonzero eigenvector `v` has
   eigenvalue `(teichmuller p r) ^ (normalizedValuation K v).toAdd`.
4. Concrete `[Nontrivial]` witnesses at `p = 5`, including the non-eigenvector witness
   `1 + κ ∉ ⋃_μ eigenspace (galAut 5 r) μ`.

## Main declarations

* `TauCeti.PadicPrimeCyclotomic.galEquivUnitsZMod`, `TauCeti.PadicPrimeCyclotomic.galAut`,
  `TauCeti.PadicPrimeCyclotomic.galois_residueFieldEquiv_eq_refl`,
  `TauCeti.PadicPrimeCyclotomic.galois_acts_trivially_on_residueField`.
* `TauCeti.PadicPrimeCyclotomic.teichmuller`,
  `TauCeti.PadicPrimeCyclotomic.teichmuller_pow_pred_eq_one`,
  `TauCeti.PadicPrimeCyclotomic.teichmuller_sub_int_mem_maximalIdeal`,
  `TauCeti.PadicPrimeCyclotomic.galAut_kappa_sub_teichmuller_mul_kappa_mem_pPow`,
  `TauCeti.PadicPrimeCyclotomic.galAut_kappa_zpow_sub_teichmuller_zpow_mem_pPow`.
* `TauCeti.PadicPrimeCyclotomic.eigenvector`,
  `TauCeti.PadicPrimeCyclotomic.galAut_eigenvector`,
  `TauCeti.PadicPrimeCyclotomic.eigenvector_sub_kappa_zpow_mem_pPow`,
  `TauCeti.PadicPrimeCyclotomic.intVal_eigenvector`,
  `TauCeti.PadicPrimeCyclotomic.eigenvector_ne_zero`,
  `TauCeti.PadicPrimeCyclotomic.eigenvector_mem_pPow`,
  `TauCeti.PadicPrimeCyclotomic.eigenvector_notMem_pPow_succ`,
  `TauCeti.PadicPrimeCyclotomic.galAut_any_eigenvector`,
  `TauCeti.PadicPrimeCyclotomic.eigenvectorBasis`,
  `TauCeti.PadicPrimeCyclotomic.eigenvectorPPowBasis`,
  `TauCeti.PadicPrimeCyclotomic.eigenspace_eq_span_eigenvector`,
  `TauCeti.PadicPrimeCyclotomic.finrank_eigenspace_eq_one`,
  `TauCeti.PadicPrimeCyclotomic.existsUnique_eigenvalue_eq_teichmuller_pow`,
  `TauCeti.PadicPrimeCyclotomic.eigenvalue_eq_teichmuller_zpow_of_ne_zero`.
* `TauCeti.PadicPrimeCyclotomic.witness_finrank_five`,
  `TauCeti.PadicPrimeCyclotomic.witness_intVal_kappa_five`,
  `TauCeti.PadicPrimeCyclotomic.witness_not_eigenvector_one_add_kappa_five`.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing

namespace TauCeti
namespace PadicPrimeCyclotomic

/-! ### 1. Galois group, residue action, and Teichmüller lift -/

section GaloisAndTeichmuller

variable (p : ℕ) [hp : Fact p.Prime]

/-- Canonical Galois isomorphism `Gal(ℚ_[p](ζ_p) / ℚ_[p]) ≃* (ZMod p)ˣ`. -/
def galEquivUnitsZMod :
    (PadicPrimeCyclotomic p ≃ₐ[ℚ_[p]] PadicPrimeCyclotomic p) ≃* (ZMod p)ˣ :=
  IsCyclotomicExtension.autEquivPow (PadicPrimeCyclotomic p) (irreducible_cyclotomic p)

/-- The Galois automorphism `σ_u : K ≃ₐ[ℚ_[p]] K` sending `ζ_p ↦ ζ_p ^ u.val`. -/
def galAut (u : (ZMod p)ˣ) : PadicPrimeCyclotomic p ≃ₐ[ℚ_[p]] PadicPrimeCyclotomic p :=
  (galEquivUnitsZMod p).symm u

/-- Definition of `galAut`. -/
theorem galAut_def (u : (ZMod p)ˣ) : galAut p u = (galEquivUnitsZMod p).symm u := (rfl)

/-- Action of `galAut p u` on `zeta p`. -/
@[simp, grind =]
theorem galAut_zeta (u : (ZMod p)ˣ) :
    galAut p u (zeta p) = (zeta p) ^ (u : ZMod p).val := by
  rw [zeta_def, galAut_def, galEquivUnitsZMod]
  exact IsCyclotomicExtension.autEquivPow_symm_apply_zeta
    (PadicPrimeCyclotomic p) (irreducible_cyclotomic p) u

/-- `galAut` is multiplicative. -/
@[simp, grind =]
theorem galAut_mul (u v : (ZMod p)ˣ) : galAut p (u * v) = galAut p u * galAut p v :=
  map_mul (galEquivUnitsZMod p).symm u v

/-- `galAut p 1 = 1`. -/
@[simp, grind =]
theorem galAut_one : galAut p 1 = 1 :=
  map_one (galEquivUnitsZMod p).symm

/-- `galAut` respects natural powers. -/
@[simp, grind =]
theorem galAut_pow (u : (ZMod p)ˣ) (n : ℕ) : galAut p (u ^ n) = galAut p u ^ n :=
  map_pow (galEquivUnitsZMod p).symm u n

/-- `galAut` respects integer powers. -/
@[simp, grind =]
theorem galAut_zpow (u : (ZMod p)ˣ) (n : ℤ) : galAut p (u ^ n) = galAut p u ^ n :=
  map_zpow (galEquivUnitsZMod p).symm u n

/-- `galAut` is bijective. -/
theorem galAut_bijective : Function.Bijective (galAut p) :=
  (galEquivUnitsZMod p).symm.bijective

/-- Every Galois automorphism acts trivially on the residue field `𝓀[K]` (total ramification). -/
theorem galois_residueFieldEquiv_eq_refl
    (σ : PadicPrimeCyclotomic p ≃ₐ[ℚ_[p]] PadicPrimeCyclotomic p) :
    σ.residueFieldEquiv = AlgEquiv.refl := by
  ext x
  obtain ⟨y, rfl⟩ :=
    (isTotallyRamified_iff_surjective_algebraMap_residueField _ _).1 (isTotallyRamified p) x
  simp

/-- Every Galois automorphism fixes `𝒪[K] / 𝓂[K]`: `σ • c - c ∈ 𝓂[K]` for all `c : 𝒪[K]`. -/
theorem galois_acts_trivially_on_residueField
    (σ : PadicPrimeCyclotomic p ≃ₐ[ℚ_[p]] PadicPrimeCyclotomic p)
    (c : 𝒪[PadicPrimeCyclotomic p]) :
    σ • c - c ∈ 𝓂[PadicPrimeCyclotomic p] := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero,
    IsLocalRing.ResidueField.residue_smul, ← AlgEquiv.residueFieldEquiv_apply,
    galois_residueFieldEquiv_eq_refl p σ, AlgEquiv.coe_refl, id_eq]

/-- Ring isomorphism `𝓀[ℚ_[p]] ≃+* ZMod p`. -/
def padicResidueEquivZMod : 𝓀[ℚ_[p]] ≃+* ZMod p :=
  (IsLocalRing.ResidueField.mapEquiv (_root_.Padic.integerRingEquiv p)).trans PadicInt.residueField

/-- The Teichmüller lift `(ZMod p)ˣ →* 𝒪[ℚ_[p]]ˣ`. -/
def teichmuller : (ZMod p)ˣ →* 𝒪[ℚ_[p]]ˣ :=
  (TauCeti.teichmuller 𝒪[ℚ_[p]]).comp
    (Units.mapEquiv (padicResidueEquivZMod p).symm.toMulEquiv).toMonoidHom

/-- `teichmuller p` is a group homomorphism: multiplicativity. -/
@[simp, grind =]
theorem teichmuller_mul (u v : (ZMod p)ˣ) :
    teichmuller p (u * v) = teichmuller p u * teichmuller p v :=
  map_mul (teichmuller p) u v

/-- `teichmuller p 1 = 1`. -/
@[simp, grind =]
theorem teichmuller_one : teichmuller p 1 = 1 :=
  map_one (teichmuller p)

/-- `(teichmuller p u) ^ (p - 1) = 1`. -/
@[simp]
theorem teichmuller_pow_pred_eq_one (u : (ZMod p)ˣ) :
    (teichmuller p u) ^ (p - 1) = 1 := by
  have h := TauCeti.teichmuller_pow_card_sub_one 𝒪[ℚ_[p]]
    (Units.mapEquiv (padicResidueEquivZMod p).symm.toMulEquiv u)
  rwa [_root_.Padic.natCard_residueField p] at h

/-- `teichmuller p` is injective. -/
theorem teichmuller_injective : Function.Injective (teichmuller p) :=
  (TauCeti.teichmuller_injective 𝒪[ℚ_[p]]).comp
    (EquivLike.injective (Units.mapEquiv (padicResidueEquivZMod p).symm.toMulEquiv))

/-- The underlying `ℚ_[p]`-value of `teichmuller p u` is nonzero. -/
theorem coe_teichmuller_ne_zero (u : (ZMod p)ˣ) :
    ((teichmuller p u : 𝒪[ℚ_[p]]) : ℚ_[p]) ≠ 0 := by
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have hu : IsUnit ((teichmuller p u : 𝒪[ℚ_[p]]) : ℚ_[p]) :=
    (teichmuller p u).isUnit.map (Subring.subtype 𝒪[ℚ_[p]])
  exact hu.ne_zero

/-- Reduction of `teichmuller p u` in `ZMod p` recovers `u`. -/
theorem residue_teichmuller (u : (ZMod p)ˣ) :
    padicResidueEquivZMod p (IsLocalRing.residue 𝒪[ℚ_[p]] (teichmuller p u : 𝒪[ℚ_[p]])) =
      (u : ZMod p) := by
  change padicResidueEquivZMod p
      (IsLocalRing.residue 𝒪[ℚ_[p]]
        (TauCeti.teichmuller 𝒪[ℚ_[p]]
          (Units.mapEquiv (padicResidueEquivZMod p).symm.toMulEquiv u) : 𝒪[ℚ_[p]])) = (u : ZMod p)
  rw [TauCeti.residue_teichmuller]
  change padicResidueEquivZMod p ((padicResidueEquivZMod p).symm (u : ZMod p)) = (u : ZMod p)
  exact (padicResidueEquivZMod p).apply_symm_apply (u : ZMod p)

/-- In `𝒪[K]`, the Teichmüller lift `teichmuller p u` is congruent to `(u.val.val : 𝒪[K])`
modulo `𝓂[K]`. -/
theorem teichmuller_sub_int_mem_maximalIdeal (u : (ZMod p)ˣ) :
    algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] (teichmuller p u : 𝒪[ℚ_[p]]) -
        ((u : ZMod p).val : 𝒪[PadicPrimeCyclotomic p]) ∈
      𝓂[PadicPrimeCyclotomic p] := by
  have hbase : (teichmuller p u : 𝒪[ℚ_[p]]) - ((u : ZMod p).val : 𝒪[ℚ_[p]]) ∈ 𝓂[ℚ_[p]] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    apply (padicResidueEquivZMod p).injective
    rw [residue_teichmuller, map_natCast, map_natCast, ZMod.natCast_zmod_val]
  have hmap : algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p]
      ((teichmuller p u : 𝒪[ℚ_[p]]) - ((u : ZMod p).val : 𝒪[ℚ_[p]])) ∈
      𝓂[PadicPrimeCyclotomic p] := by
    have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
    have hmem := Ideal.mem_map_of_mem (algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p]) hbase
    exact map_maximalIdeal_le (algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p]) hmem
  simpa only [map_sub, map_natCast] using hmap

/-- Key congruence for `κ`: `galAut p u (κ) - teichmuller p u * κ ∈ pPow p 2`. -/
theorem galAut_kappa_sub_teichmuller_mul_kappa_mem_pPow (u : (ZMod p)ˣ) :
    galAut p u (kappa p : PadicPrimeCyclotomic p) -
        algebraMap ℚ_[p] (PadicPrimeCyclotomic p) ((teichmuller p u : 𝒪[ℚ_[p]]) : ℚ_[p]) *
          (kappa p : PadicPrimeCyclotomic p) ∈
      pPow p 2 := by
  set a : ℕ := (u : ZMod p).val
  have h1 : galAut p u (kappa p : PadicPrimeCyclotomic p) = (zeta p) ^ a - 1 := by
    rw [coe_kappa, map_sub, map_one, galAut_zeta]
  have h2 : (zeta p) ^ a - 1 =
      (kappa p : PadicPrimeCyclotomic p) * (∑ j ∈ Finset.range a, (zeta p) ^ j) := by
    rw [coe_kappa]
    exact (geom_sum_mul (zeta p) a).symm.trans (by ring)
  have hsum_sub :
      (∑ j ∈ Finset.range a, (integerZeta p) ^ j) - (a : 𝒪[PadicPrimeCyclotomic p]) ∈
        𝓂[PadicPrimeCyclotomic p] := by
    have hcard : (a : 𝒪[PadicPrimeCyclotomic p]) =
        ∑ _j ∈ Finset.range a, (1 : 𝒪[PadicPrimeCyclotomic p]) := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    rw [maximalIdeal_eq_span_kappa p, Ideal.mem_span_singleton, kappa_def]
    exact sub_one_dvd_pow_sub_one (integerZeta p) j
  have hdiff_int :
      (∑ j ∈ Finset.range a, (integerZeta p) ^ j) -
          algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] (teichmuller p u : 𝒪[ℚ_[p]]) ∈
        𝓂[PadicPrimeCyclotomic p] := by
    have heq :
        (∑ j ∈ Finset.range a, (integerZeta p) ^ j) -
            algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] (teichmuller p u : 𝒪[ℚ_[p]]) =
          ((∑ j ∈ Finset.range a, (integerZeta p) ^ j) - (a : 𝒪[PadicPrimeCyclotomic p])) -
            (algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] (teichmuller p u : 𝒪[ℚ_[p]]) -
              (a : 𝒪[PadicPrimeCyclotomic p])) := by ring
    rw [heq]
    exact Submodule.sub_mem _ hsum_sub (teichmuller_sub_int_mem_maximalIdeal p u)
  have hprod :
      kappa p * ((∑ j ∈ Finset.range a, (integerZeta p) ^ j) -
          algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] (teichmuller p u : 𝒪[ℚ_[p]])) ∈
        𝓂[PadicPrimeCyclotomic p] ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul
      (by rw [maximalIdeal_eq_span_kappa p]; exact Ideal.subset_span rfl) hdiff_int
  have hmem := (mem_pPow_natCast_iff_mem_maximalIdeal_pow p 2 _).mpr hprod
  convert hmem using 1
  rw [h1, h2]
  push_cast
  simp only [coe_integerZeta]
  ring

/-- Congruence for all integer powers of `κ`:
`galAut p u (κ ^ n) - (teichmuller p u) ^ n * κ ^ n ∈ pPow p (n + 1)`. -/
theorem galAut_kappa_zpow_sub_teichmuller_zpow_mem_pPow (u : (ZMod p)ˣ) (n : ℤ) :
    galAut p u ((kappa p : PadicPrimeCyclotomic p) ^ n) -
        algebraMap ℚ_[p] (PadicPrimeCyclotomic p) (((teichmuller p u : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ n) *
          (kappa p : PadicPrimeCyclotomic p) ^ n ∈
      pPow p (n + 1) := by
  set ωK : PadicPrimeCyclotomic p :=
    algebraMap ℚ_[p] (PadicPrimeCyclotomic p) ((teichmuller p u : 𝒪[ℚ_[p]]) : ℚ_[p])
  set κK : PadicPrimeCyclotomic p := (kappa p : PadicPrimeCyclotomic p)
  have hω0 : ωK ≠ 0 := (map_ne_zero _).mpr (coe_teichmuller_ne_zero p u)
  have hκ0 : κK ≠ 0 := coe_kappa_ne_zero p
  have hω_val : intVal p ωK = 0 := by
    have h1 := (_root_.Padic.toAdd_normalizedValuation_eq_valuation p
      (Units.mk0 ((teichmuller p u : 𝒪[ℚ_[p]]) : ℚ_[p]) (coe_teichmuller_ne_zero p u))).symm
    have hnv : TauCeti.normalizedValuation ℚ_[p]
        (Units.mk0 ((teichmuller p u : 𝒪[ℚ_[p]]) : ℚ_[p]) (coe_teichmuller_ne_zero p u)) = 1 :=
      (TauCeti.normalizedValuation_eq_one_iff _).mpr
        ((Valuation.Integers.isUnit_iff_valuation_eq_one
          (Valuation.integer.integers (valuation ℚ_[p]))).mp (teichmuller p u).isUnit)
    rw [Units.val_mk0, hnv, toAdd_one] at h1
    rw [intVal_algebraMap_ratPadic p (coe_teichmuller_ne_zero p u), h1, mul_zero]
    rfl
  set δ : PadicPrimeCyclotomic p := galAut p u κK / (ωK * κK) - 1
  have hδ_mem : δ ∈ pPow p 1 := by
    have hinv : (ωK * κK)⁻¹ ∈ pPow p (-1) := by
      have hωinv : intVal p ωK⁻¹ = 0 := by
        have h := intVal_mul p ωK ωK⁻¹
        rw [mul_inv_cancel₀ hω0, intVal_one, hω_val, zero_add] at h
        exact h.symm
      rw [mem_pPow_iff, show (ωK * κK)⁻¹ = ωK⁻¹ * κK ^ (-1 : ℤ) by rw [mul_inv, zpow_neg_one],
        intVal_mul, hωinv, zero_add, intVal_zpow p hκ0 (-1),
        normalizedValuation_irreducible (irreducible_kappa p), toAdd_ofAdd, mul_one]
    have hprod := mul_mem_pPow p (galAut_kappa_sub_teichmuller_mul_kappa_mem_pPow p u) hinv
    rw [show (2 : ℤ) + (-1 : ℤ) = 1 by norm_num] at hprod
    rwa [show δ = (galAut p u κK - ωK * κK) * (ωK * κK)⁻¹ by
      dsimp only [δ]; rw [sub_mul, div_eq_mul_inv, mul_inv_cancel₀ (mul_ne_zero hω0 hκ0)]]
  have hσ_eq : galAut p u κK = ωK * κK * (1 + δ) := by
    simp only [δ]; field_simp [hω0, hκ0]; ring
  have hδ_val : ((1 : ℤ) : WithTop ℤ) ≤ intVal p δ := (mem_pPow_iff p 1 δ).mp hδ_mem
  have hv1δ : intVal p (1 + δ) = 0 := by
    have hlt : intVal p (1 : PadicPrimeCyclotomic p) < intVal p δ := by
      rw [intVal_one]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hδ_val
    rw [intVal_add_eq_left_of_lt p hlt, intVal_one]
  have h1δ_unit : (1 + δ) ≠ 0 := fun h0 ↦ by
    rw [h0, intVal_zero] at hv1δ; exact WithTop.top_ne_coe hv1δ
  have h1δ_mem : 1 + δ ∈ 𝒪[PadicPrimeCyclotomic p] :=
    (mem_integerRing_iff_zero_le_intVal p _).mpr (by rw [hv1δ])
  have h1δ_inv_mem : (1 + δ)⁻¹ ∈ 𝒪[PadicPrimeCyclotomic p] := by
    have h := intVal_mul p (1 + δ) (1 + δ)⁻¹
    rw [mul_inv_cancel₀ h1δ_unit, intVal_one, hv1δ, zero_add] at h
    rw [mem_integerRing_iff_zero_le_intVal, ← h]
  have hzpow_sub : (1 + δ) ^ n - 1 ∈ pPow p 1 := by
    have hnat : ∀ k : ℕ, (1 + δ) ^ k - 1 ∈ pPow p 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show (1 + δ) ^ (k + 1) - 1 = (1 + δ) * ((1 + δ) ^ k - 1) + δ by ring]
        refine Submodule.add_mem _ ?_ hδ_mem
        simpa only [zero_add] using mul_mem_pPow p ((pPow_zero_mem_iff p _).mpr h1δ_mem) ih
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast]; exact hnat k
    · rw [zpow_neg, zpow_natCast,
        show ((1 + δ) ^ k)⁻¹ - 1 = -(((1 + δ)⁻¹) ^ k * ((1 + δ) ^ k - 1)) by
          rw [inv_pow]; field_simp [pow_ne_zero k h1δ_unit]; ring]
      refine Submodule.neg_mem _ ?_
      simpa only [zero_add] using
        mul_mem_pPow p ((pPow_zero_mem_iff p _).mpr (pow_mem h1δ_inv_mem k)) (hnat k)
  have hω_pow_mem : ωK ^ n ∈ 𝒪[PadicPrimeCyclotomic p] := by
    rw [mem_integerRing_iff_zero_le_intVal, intVal_zpow p hω0 n]
    rw [intVal_ne_zero p hω0] at hω_val
    rw [WithTop.coe_injective hω_val, mul_zero]; rfl
  rw [map_zpow₀ (algebraMap ℚ_[p] (PadicPrimeCyclotomic p)) _ n]
  change galAut p u (κK ^ n) - ωK ^ n * κK ^ n ∈ pPow p (n + 1)
  rw [show galAut p u (κK ^ n) - ωK ^ n * κK ^ n = ωK ^ n * (κK ^ n * ((1 + δ) ^ n - 1)) by
    rw [map_zpow₀, hσ_eq, mul_zpow, mul_zpow]; ring]
  simpa only [zero_add] using mul_mem_pPow p ((pPow_zero_mem_iff p _).mpr hω_pow_mem)
    (mul_mem_pPow p (kappa_zpow_mem_pPow p n) hzpow_sub)

private lemma pred_ne_zero_ratPadic : ((p - 1 : ℕ) : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hp.out.one_lt).ne'

/-- `(p - 1 : 𝒪[ℚ_[p]])` is a unit of `𝒪[ℚ_[p]]`. -/
theorem isUnit_pred_integerRing : IsUnit (((p - 1 : ℕ) : 𝒪[ℚ_[p]])) := by
  have hndvd : ¬ (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
    intro h
    have h' : p ∣ p - 1 := Int.natCast_dvd_natCast.mp h
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    have hle := Nat.le_of_dvd hpos h'
    omega
  simpa using _root_.Padic.isUnit_intCast_integerRing hndvd

/-- `galAut p r` has order `p - 1` when `r` generates `(ZMod p)ˣ`. -/
theorem orderOf_galAut_eq_pred {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) :
    orderOf (galAut p r) = p - 1 := by
  have hord_r : orderOf r = p - 1 := by
    rw [← Nat.card_zpowers, hr, Subgroup.card_top, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  rw [← hord_r, galAut_def, MulEquiv.orderOf_eq]

/-- `(galAut p u) ^ (p - 1) = 1` for every `u : (ZMod p)ˣ`. -/
theorem galAut_pow_pred_eq_one (u : (ZMod p)ˣ) : galAut p u ^ (p - 1) = 1 := by
  rw [← galAut_pow]
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  rw [← hcard, pow_card_eq_one, galAut_one]

end GaloisAndTeichmuller

/-! ### 2. LGM (1984) Eigenvector Theorem -/

section Eigenvectors

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Lagrange-projected LGM eigenvector `e_n ∈ K` associated to a generator `r` of `(ZMod p)ˣ`
and an integer `n : ℤ`. -/
def eigenvector (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (n : ℤ) :
    PadicPrimeCyclotomic p :=
  let _ := hr
  (((p - 1 : ℕ) : ℚ_[p])⁻¹) •
    ∑ j : Fin (p - 1),
      ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ (-(j.val : ℤ) * n)) •
        (galAut p r ^ j.val) ((kappa p : PadicPrimeCyclotomic p) ^ n))

/-- Defining formula of `eigenvector`. -/
theorem eigenvector_def (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (n : ℤ) :
    eigenvector p r hr n =
      (((p - 1 : ℕ) : ℚ_[p])⁻¹) •
        ∑ j : Fin (p - 1),
          ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ (-(j.val : ℤ) * n)) •
            (galAut p r ^ j.val) ((kappa p : PadicPrimeCyclotomic p) ^ n)) := (rfl)

private lemma coe_teichmuller_zpow (u : (ZMod p)ˣ) (k : ℤ) :
    ((teichmuller p u ^ k : 𝒪[ℚ_[p]]ˣ) : ℚ_[p]) =
      ((teichmuller p u : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ k := by
  have hm : Units.map (Subring.subtype 𝒪[ℚ_[p]] : 𝒪[ℚ_[p]] →* ℚ_[p]) (teichmuller p u ^ k) =
      Units.map (Subring.subtype 𝒪[ℚ_[p]] : 𝒪[ℚ_[p]] →* ℚ_[p]) (teichmuller p u) ^ k :=
    map_zpow _ _ k
  have hval := congrArg Units.val hm
  simpa only [Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_ofClass,
    Subring.coe_subtype] using hval

/-- The LGM eigenvector satisfies `σ (e_n) = ω ^ n * e_n` where `σ = galAut p r` and
`ω = teichmuller p r`. -/
theorem galAut_eigenvector (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (n : ℤ) :
    galAut p r (eigenvector p r hr n) =
      algebraMap ℚ_[p] (PadicPrimeCyclotomic p)
          (((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ n) *
        eigenvector p r hr n := by
  set σ := galAut p r
  set ω : ℚ_[p] := ((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p])
  set d : ℕ := p - 1
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hp.out.one_lt
  have hω0 : ω ≠ 0 := coe_teichmuller_ne_zero p r
  have hωd : ω ^ d = 1 := by
    have h := congrArg (fun u : 𝒪[ℚ_[p]]ˣ ↦ ((u : 𝒪[ℚ_[p]]) : ℚ_[p]))
      (teichmuller_pow_pred_eq_one p r)
    simpa only [ω, d, Units.val_pow_eq_pow_val, Subring.coe_pow, Units.val_one, Subring.coe_one]
      using h
  have hσd : σ ^ d = 1 := galAut_pow_pred_eq_one p r
  have hσ_smul : ∀ (a : ℚ_[p]) (x : PadicPrimeCyclotomic p), σ (a • x) = a • σ x := by
    intro a x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]
  rw [eigenvector_def, hσ_smul, map_sum, ← Algebra.smul_def, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  let f : Fin d → PadicPrimeCyclotomic p := fun j ↦
    (ω ^ (-(j.val : ℤ) * n)) • (σ ^ j.val) ((kappa p : PadicPrimeCyclotomic p) ^ n)
  let e : Fin d ≃ Fin d :=
    { toFun := fun j ↦ ⟨(j.val + 1) % d, Nat.mod_lt _ hd_pos⟩
      invFun := fun j ↦ ⟨(j.val + d - 1) % d, Nat.mod_lt _ hd_pos⟩
      left_inv := fun ⟨j, hj⟩ ↦ Fin.ext (by
        dsimp
        by_cases h1 : j + 1 < d
        · rw [Nat.mod_eq_of_lt h1, show j + 1 + d - 1 = j + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hj' : j + 1 = d := by omega
          rw [hj', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega)
      right_inv := fun ⟨j, hj⟩ ↦ Fin.ext (by
        dsimp
        by_cases h0 : j = 0
        · subst h0
          rw [zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
            Nat.sub_add_cancel hd_pos, Nat.mod_self]
        · rw [show j + d - 1 = (j - 1) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : j - 1 < d),
            Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.mod_eq_of_lt hj]) }
  have he_val : ∀ j : Fin d, (e j).val = (j.val + 1) % d := fun _ ↦ rfl
  have hshift : ∀ j : Fin d, σ (f j) = (ω ^ n) • f (e j) := by
    intro j
    dsimp only [f]
    rw [hσ_smul, smul_smul, ← AlgEquiv.mul_apply, ← pow_succ', he_val j]
    by_cases h1 : j.val + 1 < d
    · rw [Nat.mod_eq_of_lt h1]
      have hexp : ω ^ (-(j.val : ℤ) * n) = ω ^ n * ω ^ (-((j.val + 1 : ℕ) : ℤ) * n) := by
        rw [← zpow_add₀ hω0]
        congr 1
        push_cast
        ring
      rw [hexp]
    · have hj1 : j.val + 1 = d := by omega
      rw [hj1, Nat.mod_self, hσd, pow_zero, AlgEquiv.one_apply]
      have hωdn : ω ^ ((d : ℤ) * n) = 1 := by
        rw [zpow_mul, zpow_natCast, hωd, one_zpow]
      have hexp : -(j.val : ℤ) * n = n + (-(d : ℤ) * n) := by
        have hjd : (j.val : ℤ) + 1 = d := by exact_mod_cast hj1
        linear_combination -n * hjd
      have hcoef : ω ^ (-(j.val : ℤ) * n) = ω ^ n * ω ^ (-((0 : ℕ) : ℤ) * n) := by
        rw [hexp, zpow_add₀ hω0, neg_mul, zpow_neg, hωdn, inv_one, mul_one, Nat.cast_zero,
          neg_zero, zero_mul, zpow_zero, mul_one]
      rw [hcoef]
  calc ∑ j : Fin d, σ (f j)
      = ∑ j : Fin d, (ω ^ n) • f (e j) := Finset.sum_congr rfl fun j _ ↦ hshift j
    _ = ∑ j : Fin d, (ω ^ n) • f j :=
        Fintype.sum_equiv e (fun j ↦ (ω ^ n) • f (e j)) (fun j ↦ (ω ^ n) • f j) (fun _ ↦ rfl)

private lemma coe_algebraMap_integerRing_apply {q : ℕ} [Fact (Nat.Prime q)] (c : 𝒪[ℚ_[q]]) :
    ((algebraMap 𝒪[ℚ_[q]] 𝒪[PadicPrimeCyclotomic q] c :
        𝒪[PadicPrimeCyclotomic q]) : PadicPrimeCyclotomic q) =
      algebraMap ℚ_[q] (PadicPrimeCyclotomic q) (c : ℚ_[q]) :=
  (IsScalarTower.algebraMap_apply 𝒪[ℚ_[q]] 𝒪[PadicPrimeCyclotomic q]
    (PadicPrimeCyclotomic q) c).symm.trans
    (IsScalarTower.algebraMap_apply 𝒪[ℚ_[q]] ℚ_[q] (PadicPrimeCyclotomic q) c)

/-- `eigenvector p r hr n - κ ^ n ∈ pPow p (n + 1)`. -/
theorem eigenvector_sub_kappa_zpow_mem_pPow (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (n : ℤ) :
    eigenvector p r hr n - (kappa p : PadicPrimeCyclotomic p) ^ n ∈ pPow p (n + 1) := by
  set d : ℕ := p - 1
  have hd0 : (d : ℚ_[p]) ≠ 0 := pred_ne_zero_ratPadic p
  have hd_unit : IsUnit ((d : ℕ) : 𝒪[ℚ_[p]]) := isUnit_pred_integerRing p
  have hd_inv_mem : ((d : ℚ_[p])⁻¹) ∈ 𝒪[ℚ_[p]] := by
    have hmul : (((hd_unit.unit⁻¹ : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]) : ℚ_[p]) * (d : ℚ_[p]) = 1 := by
      have h1 := congrArg (fun x : 𝒪[ℚ_[p]] ↦ (x : ℚ_[p])) (Units.inv_mul hd_unit.unit)
      rw [Subring.coe_mul, Subring.coe_one, IsUnit.unit_spec, Subring.coe_natCast] at h1
      exact h1
    rw [← eq_inv_of_mul_eq_one_left hmul]
    exact ((hd_unit.unit⁻¹ : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]).2
  have hterm : ∀ j : Fin d,
      ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ (-(j.val : ℤ) * n)) •
          (galAut p r ^ j.val) ((kappa p : PadicPrimeCyclotomic p) ^ n)) -
        (kappa p : PadicPrimeCyclotomic p) ^ n ∈ pPow p (n + 1) := by
    intro j
    have hpow := galAut_kappa_zpow_sub_teichmuller_zpow_mem_pPow p (r ^ j.val) n
    rw [galAut_pow] at hpow
    set ω : ℚ_[p] := ((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p])
    have hω0 : ω ≠ 0 := coe_teichmuller_ne_zero p r
    have hω_pow_int : ω ^ (-(j.val : ℤ) * n) ∈ 𝒪[ℚ_[p]] := by
      rw [← coe_teichmuller_zpow p r (-(j.val : ℤ) * n)]
      exact ((teichmuller p r ^ (-(j.val : ℤ) * n) : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]).2
    have hscale : algebraMap ℚ_[p] (PadicPrimeCyclotomic p) (ω ^ (-(j.val : ℤ) * n)) ∈
        𝒪[PadicPrimeCyclotomic p] := by
      rw [← coe_algebraMap_integerRing_apply ⟨_, hω_pow_int⟩]
      exact (algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] ⟨_, hω_pow_int⟩).2
    have hmul := mul_mem_pPow p ((pPow_zero_mem_iff p _).mpr hscale) hpow
    rw [zero_add] at hmul
    convert hmul using 1
    rw [Algebra.smul_def, mul_sub, ← mul_assoc, ← map_mul]
    have hcoe_rj : (((teichmuller p (r ^ j.val) : 𝒪[ℚ_[p]]) : ℚ_[p])) = ω ^ j.val := by
      rw [map_pow, Units.val_pow_eq_pow_val, Subring.coe_pow]
    have hcancel : ω ^ (-(j.val : ℤ) * n) *
        ((((teichmuller p (r ^ j.val) : 𝒪[ℚ_[p]]) : ℚ_[p])) ^ n) = 1 := by
      rw [hcoe_rj, ← zpow_natCast ω j.val, ← zpow_mul, ← zpow_add₀ hω0]
      simp
    rw [hcancel, map_one, one_mul]
  have hsum_mem :
      (∑ j : Fin d,
          ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ (-(j.val : ℤ) * n)) •
              (galAut p r ^ j.val) ((kappa p : PadicPrimeCyclotomic p) ^ n) -
            (kappa p : PadicPrimeCyclotomic p) ^ n)) ∈
        pPow p (n + 1) :=
    Submodule.sum_mem _ fun j _ ↦ hterm j
  have hrewrite :
      eigenvector p r hr n - (kappa p : PadicPrimeCyclotomic p) ^ n =
        algebraMap ℚ_[p] (PadicPrimeCyclotomic p) ((d : ℚ_[p])⁻¹) *
          (∑ j : Fin d,
            ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ (-(j.val : ℤ) * n)) •
                (galAut p r ^ j.val) ((kappa p : PadicPrimeCyclotomic p) ^ n) -
              (kappa p : PadicPrimeCyclotomic p) ^ n)) := by
    rw [eigenvector_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Algebra.smul_def, smul_sub,
      ← map_natCast (algebraMap ℚ_[p] (PadicPrimeCyclotomic p)),
      ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  rw [hrewrite]
  have hd_scale : algebraMap ℚ_[p] (PadicPrimeCyclotomic p) ((d : ℚ_[p])⁻¹) ∈
      𝒪[PadicPrimeCyclotomic p] := by
    rw [← coe_algebraMap_integerRing_apply ⟨_, hd_inv_mem⟩]
    exact (algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] ⟨_, hd_inv_mem⟩).2
  have hmul := mul_mem_pPow p ((pPow_zero_mem_iff p _).mpr hd_scale) hsum_mem
  simpa only [zero_add] using hmul

/-- The LGM eigenvector `eigenvector p r hr n` has exact valuation `n`. -/
@[simp]
theorem intVal_eigenvector (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (n : ℤ) :
    intVal p (eigenvector p r hr n) = n := by
  have hκ : intVal p ((kappa p : PadicPrimeCyclotomic p) ^ n) = n := by
    rw [intVal_zpow p (coe_kappa_ne_zero p),
      normalizedValuation_irreducible (irreducible_kappa p), toAdd_ofAdd, mul_one]
  have hsub := (mem_pPow_iff p (n + 1) _).mp (eigenvector_sub_kappa_zpow_mem_pPow p r hr n)
  have hlt : intVal p ((kappa p : PadicPrimeCyclotomic p) ^ n) <
      intVal p (eigenvector p r hr n - (kappa p : PadicPrimeCyclotomic p) ^ n) := by
    rw [hκ]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_add_one n)) hsub
  have heq : eigenvector p r hr n =
      (kappa p : PadicPrimeCyclotomic p) ^ n +
        (eigenvector p r hr n - (kappa p : PadicPrimeCyclotomic p) ^ n) := by ring
  rw [heq, intVal_add_eq_left_of_lt p hlt, hκ]

/-- The LGM eigenvector `eigenvector p r hr n` is nonzero. -/
theorem eigenvector_ne_zero (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (n : ℤ) :
    eigenvector p r hr n ≠ 0 := by
  intro h
  have := intVal_eigenvector p r hr n
  rw [h, intVal_zero] at this
  exact WithTop.top_ne_coe this

/-- `eigenvector p r hr n ∈ pPow p n`. -/
theorem eigenvector_mem_pPow (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (n : ℤ) :
    eigenvector p r hr n ∈ pPow p n := by
  rw [mem_pPow_iff, intVal_eigenvector]

/-- `eigenvector p r hr n ∉ pPow p (n + 1)`. -/
theorem eigenvector_notMem_pPow_succ (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (n : ℤ) :
    eigenvector p r hr n ∉ pPow p (n + 1) := by
  rw [mem_pPow_iff, intVal_eigenvector, WithTop.coe_le_coe]
  omega

/-- Every Galois automorphism `galAut p u` acts on `eigenvector p r hr n` by
`(teichmuller p u) ^ n`. (Corollary `R2` of LGM 1984.) -/
theorem galAut_any_eigenvector (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (n : ℤ)
    (u : (ZMod p)ˣ) :
    galAut p u (eigenvector p r hr n) =
      algebraMap ℚ_[p] (PadicPrimeCyclotomic p)
          (((teichmuller p u : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ n) *
        eigenvector p r hr n := by
  have hu : u ∈ Subgroup.zpowers r := hr ▸ Subgroup.mem_top u
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  set σ := galAut p r
  set ω : ℚ_[p] := ((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p])
  have hω0 : ω ≠ 0 := coe_teichmuller_ne_zero p r
  have hσ_step : ∀ m : ℤ,
      (σ ^ m) (eigenvector p r hr n) =
        algebraMap ℚ_[p] (PadicPrimeCyclotomic p) (ω ^ (m * n)) * eigenvector p r hr n := by
    have hnat : ∀ t : ℕ,
        (σ ^ t) (eigenvector p r hr n) =
          algebraMap ℚ_[p] (PadicPrimeCyclotomic p) (ω ^ ((t : ℤ) * n)) *
            eigenvector p r hr n := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes,
          galAut_eigenvector, ← mul_assoc, ← map_mul, ← zpow_add₀ hω0]
        congr 2
        have hexp : (t : ℤ) * n + n = ((t + 1 : ℕ) : ℤ) * n := by push_cast; ring
        rw [hexp]
    intro m
    rcases Int.eq_nat_or_neg m with ⟨t, rfl | rfl⟩
    · rw [zpow_natCast]; exact hnat t
    · rw [zpow_neg, zpow_natCast]
      let τ : PadicPrimeCyclotomic p ≃ₐ[ℚ_[p]] PadicPrimeCyclotomic p := (σ ^ t)⁻¹
      have h := congrArg τ (hnat t)
      have hleft : τ ((σ ^ t) (eigenvector p r hr n)) = eigenvector p r hr n := by
        rw [← AlgEquiv.mul_apply, show τ * σ ^ t = 1 from inv_mul_cancel (σ ^ t),
          AlgEquiv.one_apply]
      rw [hleft, map_mul, AlgEquiv.commutes] at h
      have hinv := congrArg
        (fun x ↦ algebraMap ℚ_[p] (PadicPrimeCyclotomic p) (ω ^ (-(t : ℤ) * n)) * x) h.symm
      rw [← mul_assoc, ← map_mul, ← zpow_add₀ hω0, neg_mul, neg_add_cancel, zpow_zero,
        map_one, one_mul, ← neg_mul] at hinv
      exact hinv
  rw [galAut_zpow, hσ_step k]
  congr 2
  rw [map_zpow, coe_teichmuller_zpow p r k, ← zpow_mul]

/-- Shared valuation-separation lemma: for any nonzero `ℚ_[p]`-linear combination
`∑ j : Fin (p - 1), c j • e_{i + j}`, there is a unique index `j₀` of minimal valuation
`(p - 1) * v_p(c j₀) + (i + j₀)` and the whole sum has that exact valuation. -/
private lemma exists_min_intVal_sum_eigenvector
    (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (i : ℤ)
    (c : Fin (p - 1) → ℚ_[p]) (hne : ∃ j, c j ≠ 0) :
    ∃ j₀ : Fin (p - 1),
      c j₀ ≠ 0 ∧
      (∀ j : Fin (p - 1), c j ≠ 0 →
        ((p - 1 : ℕ) : ℤ) * (c j₀).valuation + (i + (j₀.val : ℤ)) ≤
          ((p - 1 : ℕ) : ℤ) * (c j).valuation + (i + (j.val : ℤ))) ∧
      intVal p (∑ j : Fin (p - 1), c j • eigenvector p r hr (i + (j.val : ℤ))) =
        ((((p - 1 : ℕ) : ℤ) * (c j₀).valuation + (i + (j₀.val : ℤ)) : ℤ) : WithTop ℤ) := by
  classical
  have hne_fin : (Finset.univ.filter fun j : Fin (p - 1) ↦ c j ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let valTerm : Fin (p - 1) → ℤ := fun j ↦ ((p - 1 : ℕ) : ℤ) * (c j).valuation + (i + (j.val : ℤ))
  have hterm_val : ∀ j : Fin (p - 1), c j ≠ 0 →
      intVal p (c j • eigenvector p r hr (i + (j.val : ℤ))) = (valTerm j : WithTop ℤ) := by
    intro j hj
    rw [Algebra.smul_def, intVal_mul, intVal_algebraMap_ratPadic p hj,
      intVal_eigenvector, ← WithTop.coe_add]
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter fun j : Fin (p - 1) ↦ c j ≠ 0) valTerm hne_fin
  have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hstrict : ∀ j : Fin (p - 1), j ≠ j₀ →
      ((valTerm j₀ + 1 : ℤ) : WithTop ℤ) ≤
        intVal p (c j • eigenvector p r hr (i + (j.val : ℤ))) := by
    intro j hj
    by_cases hcj : c j = 0
    · rw [hcj, zero_smul, intVal_zero]; exact le_top
    · rw [hterm_val j hcj, WithTop.coe_le_coe]
      have hle : valTerm j₀ ≤ valTerm j :=
        hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
      have hne_val : valTerm j₀ ≠ valTerm j := by
        intro heq
        have hmod : valTerm j₀ % ((p - 1 : ℕ) : ℤ) = valTerm j % ((p - 1 : ℕ) : ℤ) :=
          congrArg (· % ((p - 1 : ℕ) : ℤ)) heq
        have hrem : ∀ k : Fin (p - 1),
            valTerm k % ((p - 1 : ℕ) : ℤ) = (i + (k.val : ℤ)) % ((p - 1 : ℕ) : ℤ) := by
          intro k; dsimp only [valTerm]; rw [Int.mul_add_emod_self_left]
        rw [hrem j₀, hrem j] at hmod
        have hdiff : ((p - 1 : ℕ) : ℤ) ∣ ((j₀.val : ℤ) - (j.val : ℤ)) := by
          have hsub : ((i + (j₀.val : ℤ)) - (i + (j.val : ℤ))) % ((p - 1 : ℕ) : ℤ) = 0 := by
            rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
          rw [show (i + (j₀.val : ℤ)) - (i + (j.val : ℤ)) = (j₀.val : ℤ) - (j.val : ℤ) by ring]
            at hsub
          exact Int.dvd_of_emod_eq_zero hsub
        obtain ⟨q, hq⟩ := hdiff
        have hj0_lt : (j₀.val : ℤ) < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast j₀.isLt
        have hj_lt : (j.val : ℤ) < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast j.isLt
        have hq0 : q = 0 := by nlinarith
        exact hj (Fin.ext (by exact_mod_cast (show (j.val : ℤ) = (j₀.val : ℤ) by nlinarith)))
      omega
  have hge_rest : ∀ s : Finset (Fin (p - 1)), (∀ j ∈ s, j ≠ j₀) →
      ((valTerm j₀ + 1 : ℤ) : WithTop ℤ) ≤
        intVal p (∑ j ∈ s, c j • eigenvector p r hr (i + (j.val : ℤ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact (le_min (hstrict a (hs a (Finset.mem_insert_self a s)))
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))).trans (intVal_add_ge_min p _ _)
  have hrest_gt :
      (valTerm j₀ : WithTop ℤ) <
        intVal p (∑ j ∈ Finset.univ.erase j₀, c j • eigenvector p r hr (i + (j.val : ℤ))) :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_add_one _))
      (hge_rest (Finset.univ.erase j₀) fun j hj ↦ (Finset.mem_erase.mp hj).1)
  have hsplit :
      ∑ j : Fin (p - 1), c j • eigenvector p r hr (i + (j.val : ℤ)) =
        c j₀ • eigenvector p r hr (i + (j₀.val : ℤ)) +
          ∑ j ∈ Finset.univ.erase j₀, c j • eigenvector p r hr (i + (j.val : ℤ)) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)).symm
  refine ⟨j₀, hj₀_ne, fun j hj ↦ hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), ?_⟩
  rw [hsplit]
  have hlt : intVal p (c j₀ • eigenvector p r hr (i + (j₀.val : ℤ))) <
      intVal p (∑ j ∈ Finset.univ.erase j₀, c j • eigenvector p r hr (i + (j.val : ℤ))) := by
    rwa [hterm_val j₀ hj₀_ne]
  rw [intVal_add_eq_left_of_lt p hlt, hterm_val j₀ hj₀_ne]

/-- The LGM eigenvectors `{e_{i + j} | j : Fin (p - 1)}` are linearly independent over `ℚ_[p]`. -/
theorem linearIndependent_eigenvector (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (i : ℤ) :
    LinearIndependent ℚ_[p] (fun j : Fin (p - 1) ↦ eigenvector p r hr (i + (j.val : ℤ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨_, _, _, hval⟩ := exists_min_intVal_sum_eigenvector p r hr i c hne
  rw [hc, intVal_zero] at hval
  exact WithTop.top_ne_coe hval

/-- The `ℚ_[p]`-basis `{eigenvector p r hr (i + j) | j : Fin (p - 1)}` of
`PadicPrimeCyclotomic p`. -/
def eigenvectorBasis (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (i : ℤ) :
    Module.Basis (Fin (p - 1)) ℚ_[p] (PadicPrimeCyclotomic p) :=
  let _ : Nonempty (Fin (p - 1)) := ⟨⟨0, Nat.sub_pos_of_lt hp.out.one_lt⟩⟩
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_eigenvector p r hr i)
    (by rw [Fintype.card_fin, finrank_eq_pred p])

@[simp]
theorem eigenvectorBasis_apply (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (i : ℤ)
    (j : Fin (p - 1)) :
    eigenvectorBasis p r hr i j = eigenvector p r hr (i + (j.val : ℤ)) := by
  let _ : Nonempty (Fin (p - 1)) := ⟨⟨0, Nat.sub_pos_of_lt hp.out.one_lt⟩⟩
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_eigenvector p r hr i)
    (by rw [Fintype.card_fin, finrank_eq_pred p])) j

/-- Valuation criterion in the LGM eigenvector basis: an element `x` lies in `pPow p i` if and
only if every coordinate of `x` in `eigenvectorBasis p r hr i` lies in `𝒪[ℚ_[p]]`. -/
theorem mem_pPow_iff_eigenvectorBasis_repr_mem_integerRing
    (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (i : ℤ) (x : PadicPrimeCyclotomic p) :
    x ∈ pPow p i ↔
      ∀ j : Fin (p - 1), (eigenvectorBasis p r hr i).repr x j ∈ 𝒪[ℚ_[p]] := by
  set b := eigenvectorBasis p r hr i
  constructor
  · intro hx j
    by_contra hnot
    have hcj_ne : b.repr x j ≠ 0 := fun h0 ↦ hnot (h0.symm ▸ zero_mem _)
    obtain ⟨j₀, _, hj₀_min, hsum_val⟩ :=
      exists_min_intVal_sum_eigenvector p r hr i (fun k ↦ b.repr x k) ⟨j, hcj_ne⟩
    have hx_sum : ∑ k : Fin (p - 1), b.repr x k • eigenvector p r hr (i + (k.val : ℤ)) = x := by
      simpa only [b, eigenvectorBasis_apply] using b.sum_repr x
    rw [hx_sum] at hsum_val
    have hcj_neg : (b.repr x j).valuation < 0 := by
      have hmem := mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 (b.repr x j) hcj_ne)
      rw [_root_.Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0] at hmem
      have : ¬ 0 ≤ (b.repr x j).valuation := fun h ↦ hnot (hmem.mpr h)
      omega
    have hmin_le := hj₀_min j hcj_ne
    have hj_lt : (j.val : ℤ) < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast j.isLt
    have hvalj_lt : ((p - 1 : ℕ) : ℤ) * (b.repr x j).valuation + (i + (j.val : ℤ)) < i := by
      nlinarith
    have hle_i : i ≤ ((p - 1 : ℕ) : ℤ) * (b.repr x j₀).valuation + (i + (j₀.val : ℤ)) := by
      rw [mem_pPow_iff, hsum_val, WithTop.coe_le_coe] at hx
      exact hx
    omega
  · intro hcoord
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [eigenvectorBasis_apply, Algebra.smul_def]
    have hcj_int : algebraMap ℚ_[p] (PadicPrimeCyclotomic p) (b.repr x j) ∈
        𝒪[PadicPrimeCyclotomic p] := by
      rw [← coe_algebraMap_integerRing_apply ⟨b.repr x j, hcoord j⟩]
      exact (algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] ⟨b.repr x j, hcoord j⟩).2
    have he_mem : eigenvector p r hr (i + (j.val : ℤ)) ∈ pPow p i :=
      pPow_antitone p (by omega : i ≤ i + (j.val : ℤ)) (eigenvector_mem_pPow p r hr _)
    have hmul := mul_mem_pPow p ((pPow_zero_mem_iff p _).mpr hcj_int) he_mem
    simpa only [zero_add] using hmul

private lemma coe_smul_pPow_restrictScalars (i : ℤ) (a : 𝒪[ℚ_[p]])
    (x : (pPow p i).restrictScalars 𝒪[ℚ_[p]]) :
    ((a • x : (pPow p i).restrictScalars 𝒪[ℚ_[p]]) : PadicPrimeCyclotomic p) =
      (a : ℚ_[p]) • (x : PadicPrimeCyclotomic p) := by
  rw [SetLike.val_smul, Algebra.smul_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] (PadicPrimeCyclotomic p)]
  change ((algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] a : 𝒪[PadicPrimeCyclotomic p]) :
      PadicPrimeCyclotomic p) * (x : PadicPrimeCyclotomic p) = _
  rw [coe_algebraMap_integerRing_apply]

/-- The LGM eigenvectors `{eigenvector p r hr (i + j) | j : Fin (p - 1)}` form an
`𝒪[ℚ_[p]]`-basis of the fractional ideal `pPow p i`. -/
def eigenvectorPPowBasis (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (i : ℤ) :
    Module.Basis (Fin (p - 1)) 𝒪[ℚ_[p]] ((pPow p i).restrictScalars 𝒪[ℚ_[p]]) :=
  Module.Basis.mk
    (v := fun j : Fin (p - 1) ↦
      ⟨eigenvector p r hr (i + (j.val : ℤ)),
        pPow_antitone p (by omega : i ≤ i + (j.val : ℤ)) (eigenvector_mem_pPow p r hr _)⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : ∑ j : Fin (p - 1),
          (c j : ℚ_[p]) • eigenvector p r hr (i + (j.val : ℤ)) = 0 := by
        have h := congrArg Subtype.val hc
        simp only [Submodule.coe_sum, ZeroMemClass.coe_zero,
          coe_smul_pPow_restrictScalars] at h
        exact h
      have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_eigenvector p r hr i)
        (fun j ↦ (c j : ℚ_[p])) hval
      intro j
      exact Subtype.ext (hlin j))
    (fun ⟨x, hx⟩ _ ↦ by
      have hcoord := (mem_pPow_iff_eigenvectorBasis_repr_mem_integerRing p r hr i x).mp hx
      have hspan :
          (∑ j : Fin (p - 1),
              (⟨(eigenvectorBasis p r hr i).repr x j, hcoord j⟩ : 𝒪[ℚ_[p]]) •
                (⟨eigenvector p r hr (i + (j.val : ℤ)),
                  pPow_antitone p (by omega) (eigenvector_mem_pPow p r hr _)⟩ :
                    (pPow p i).restrictScalars 𝒪[ℚ_[p]])) = ⟨x, hx⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, coe_smul_pPow_restrictScalars]
        have hsum := (eigenvectorBasis p r hr i).sum_repr x
        simpa only [eigenvectorBasis_apply] using hsum
      rw [← hspan]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Set.mem_range_self j)

@[simp]
theorem coe_eigenvectorPPowBasis (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤) (i : ℤ)
    (j : Fin (p - 1)) :
    ((eigenvectorPPowBasis p r hr i j : (pPow p i).restrictScalars 𝒪[ℚ_[p]]) :
      PadicPrimeCyclotomic p) =
      eigenvector p r hr (i + (j.val : ℤ)) := by
  simp [eigenvectorPPowBasis]

/-- Distinct powers `ω ^ m` (`m : Fin (p - 1)`) of the Teichmüller lift of a generator `r` are
pairwise distinct in `ℚ_[p]`. -/
theorem teichmuller_pow_injective {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) :
    Function.Injective (fun m : Fin (p - 1) ↦
      (((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ m.val)) := by
  intro m₁ m₂ h
  have hunit : teichmuller p r ^ m₁.val = teichmuller p r ^ m₂.val := by
    apply Units.ext
    apply Subtype.ext
    simpa only [Units.val_pow_eq_pow_val, Subring.coe_pow] using h
  rw [← map_pow, ← map_pow] at hunit
  have hr_eq : r ^ m₁.val = r ^ m₂.val := teichmuller_injective p hunit
  have hord : orderOf r = p - 1 := by
    rw [← Nat.card_zpowers, hr, Subgroup.card_top, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  exact Fin.ext (pow_injOn_Iio_orderOf (hord.symm ▸ m₁.isLt) (hord.symm ▸ m₂.isLt) hr_eq)

private lemma galAut_eigenvectorBasis_zero (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤)
    (j : Fin (p - 1)) :
    (galAut p r).toLinearMap (eigenvectorBasis p r hr 0 j) =
      ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ j.val)) • eigenvectorBasis p r hr 0 j := by
  rw [eigenvectorBasis_apply, AlgEquiv.toLinearMap_apply, zero_add, galAut_eigenvector,
    zpow_natCast, Algebra.smul_def]

private lemma repr_galAut_eq (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤)
    (v : PadicPrimeCyclotomic p) (j : Fin (p - 1)) :
    (eigenvectorBasis p r hr 0).repr ((galAut p r).toLinearMap v) j =
      (((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ j.val) *
        (eigenvectorBasis p r hr 0).repr v j := by
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  set b := eigenvectorBasis p r hr 0
  have hlin : (b.repr ((galAut p r).toLinearMap v)) =
      ∑ k : Fin (p - 1),
        ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ k.val) * b.repr v k) •
          Finsupp.single k (1 : ℚ_[p]) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, galAut_eigenvectorBasis_zero p r hr k, smul_smul, map_smul,
      Module.Basis.repr_self, mul_comm]
  rw [hlin]
  change (Finsupp.applyAddHom j)
      (∑ k : Fin (p - 1),
        ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ k.val) * b.repr v k) •
          Finsupp.single k (1 : ℚ_[p])) = _
  rw [map_sum, Finset.sum_eq_single j]
  · simp [Finsupp.applyAddHom_apply]
  · intro k _ hkj
    rw [Finsupp.applyAddHom_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hkj.symm, smul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every eigenspace of `σ = galAut p r` (viewed as a `ℚ_[p]`-linear endomorphism of `K`) for
eigenvalue `ω ^ m` (`m : Fin (p - 1)`) is spanned by `eigenvector p r hr m`. -/
theorem eigenspace_eq_span_eigenvector (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤)
    (m : Fin (p - 1)) :
    Module.End.eigenspace (galAut p r).toLinearMap
        ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ m.val)) =
      Submodule.span ℚ_[p] {eigenvector p r hr (m.val : ℤ)} := by
  set ω : ℚ_[p] := ((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p])
  set b := eigenvectorBasis p r hr 0
  ext v
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hcoeff : ∀ j : Fin (p - 1), (ω ^ j.val) * b.repr v j = (ω ^ m.val) * b.repr v j := by
      intro j
      have hlin := congrArg (fun x ↦ b.repr x j) hv
      rw [repr_galAut_eq p r hr v j, map_smul, Finsupp.smul_apply, smul_eq_mul] at hlin
      exact hlin
    refine ⟨b.repr v m, ?_⟩
    conv_rhs => rw [← b.sum_repr v]
    rw [Finset.sum_eq_single m]
    · simp [b]
    · intro j _ hjm
      have hcj : b.repr v j = 0 := by
        have hc := hcoeff j
        have hne : ω ^ j.val - ω ^ m.val ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hjm (teichmuller_pow_injective p hr h)
        have hmul : (ω ^ j.val - ω ^ m.val) * b.repr v j = 0 := by linear_combination hc
        exact (mul_eq_zero.mp hmul).resolve_left hne
      rw [hcj, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  · rintro ⟨a, rfl⟩
    rw [AlgEquiv.toLinearMap_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes,
      galAut_eigenvector, zpow_natCast, Algebra.smul_def]
    ring

/-- Each eigenspace of `galAut p r` for eigenvalue `ω ^ m` (`m : Fin (p - 1)`) has `ℚ_[p]`-dimension
`1`. -/
theorem finrank_eigenspace_eq_one (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤)
    (m : Fin (p - 1)) :
    Module.finrank ℚ_[p]
        (Module.End.eigenspace (galAut p r).toLinearMap
          ((((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ m.val))) = 1 := by
  rw [eigenspace_eq_span_eigenvector p r hr m]
  exact finrank_span_singleton (eigenvector_ne_zero p r hr (m.val : ℤ))

/-- Every eigenvalue `μ : ℚ_[p]` of `galAut p r` equals `ω ^ m` for a unique `m : Fin (p - 1)`. -/
theorem existsUnique_eigenvalue_eq_teichmuller_pow (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤)
    {μ : ℚ_[p]} (hμ : Module.End.HasEigenvalue (galAut p r).toLinearMap μ) :
    ∃! m : Fin (p - 1), μ = (((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ m.val) := by
  rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  set b := eigenvectorBasis p r hr 0
  set ω : ℚ_[p] := ((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p])
  have hex : ∃ j : Fin (p - 1), b.repr v j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv_ne
    rw [← b.sum_repr v]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_smul]
  obtain ⟨m, hm⟩ := hex
  have hcoeff := congrArg (fun x ↦ b.repr x m) hv_mem
  rw [repr_galAut_eq p r hr v m, map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoeff
  have hμ_eq : μ = ω ^ m.val := mul_right_cancel₀ hm hcoeff.symm
  refine ⟨m, hμ_eq, fun m' hm' ↦ ?_⟩
  exact teichmuller_pow_injective p hr (hm'.symm.trans hμ_eq)

/-- For any nonzero eigenvector `v : K` of `galAut p r` with eigenvalue `μ : ℚ_[p]`,
`μ = (teichmuller p r) ^ (normalizedValuation K v).toAdd`. -/
theorem eigenvalue_eq_teichmuller_zpow_of_ne_zero (r : (ZMod p)ˣ) (hr : Subgroup.zpowers r = ⊤)
    {v : PadicPrimeCyclotomic p} (hv : v ≠ 0) {μ : ℚ_[p]}
    (heig : galAut p r v = μ • v) :
    μ = (((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p]) ^
      (TauCeti.normalizedValuation (PadicPrimeCyclotomic p) (Units.mk0 v hv)).toAdd) := by
  have hmem : v ∈ Module.End.eigenspace (galAut p r).toLinearMap μ :=
    Module.End.mem_eigenspace_iff.mpr heig
  have hhas : Module.End.HasEigenvalue (galAut p r).toLinearMap μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, hv⟩
  obtain ⟨m, rfl, -⟩ := existsUnique_eigenvalue_eq_teichmuller_pow p r hr hhas
  have hv_mem : v ∈ Submodule.span ℚ_[p] {eigenvector p r hr (m.val : ℤ)} := by
    rw [← eigenspace_eq_span_eigenvector p r hr m]
    exact hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv_mem
  have ha0 : a ≠ 0 := by
    intro h0; subst h0; simp at ha; exact hv ha.symm
  set ω : ℚ_[p] := ((teichmuller p r : 𝒪[ℚ_[p]]) : ℚ_[p])
  have hω0 : ω ≠ 0 := coe_teichmuller_ne_zero p r
  have hωd : ω ^ (p - 1) = 1 := by
    have h := congrArg (fun u : 𝒪[ℚ_[p]]ˣ ↦ ((u : 𝒪[ℚ_[p]]) : ℚ_[p]))
      (teichmuller_pow_pred_eq_one p r)
    simpa only [ω, Units.val_pow_eq_pow_val, Subring.coe_pow, Units.val_one, Subring.coe_one]
      using h
  have hval : (TauCeti.normalizedValuation (PadicPrimeCyclotomic p) (Units.mk0 v hv)).toAdd =
      ((p - 1 : ℕ) : ℤ) * a.valuation + (m.val : ℤ) := by
    have h1 : intVal p v = intVal p (a • eigenvector p r hr (m.val : ℤ)) :=
      congrArg (intVal p) ha.symm
    rw [intVal_ne_zero p hv, Algebra.smul_def, intVal_mul, intVal_algebraMap_ratPadic p ha0,
      intVal_eigenvector, ← WithTop.coe_add] at h1
    exact WithTop.coe_injective h1
  rw [hval, zpow_add₀ hω0, zpow_mul, zpow_natCast, hωd, one_zpow, one_mul, zpow_natCast]

end Eigenvectors

/-! ### 3. Concrete `[Nontrivial]` witnesses at `p = 5` -/

section Witnesses

/-- Local `Fact (Nat.Prime 5)` instance for concrete witnesses at `p = 5`. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete degree witness: `[ℚ_[5](ζ_5) : ℚ_[5]] = 4`. -/
theorem witness_finrank_five : Module.finrank ℚ_[5] (PadicPrimeCyclotomic 5) = 4 := by
  rw [finrank_eq_pred 5]

/-- Concrete valuation witness: `intVal 5 (kappa 5) = 1`. -/
theorem witness_intVal_kappa_five :
    intVal 5 (kappa 5 : PadicPrimeCyclotomic 5) = 1 :=
  intVal_coe_kappa 5

/-- Non-eigenvector witness at `p = 5`: for any generator `r` of `(ZMod 5)ˣ`, the element
`1 + κ ∈ ℚ_[5](ζ_5)` is not an eigenvector of `galAut 5 r`. -/
theorem witness_not_eigenvector_one_add_kappa_five (r : (ZMod 5)ˣ) (hr : Subgroup.zpowers r = ⊤) :
    ∀ μ : ℚ_[5],
      galAut 5 r (1 + (kappa 5 : PadicPrimeCyclotomic 5)) ≠
        μ • (1 + (kappa 5 : PadicPrimeCyclotomic 5)) := by
  intro μ heig
  have h1_lt : intVal 5 (1 : PadicPrimeCyclotomic 5) <
      intVal 5 (kappa 5 : PadicPrimeCyclotomic 5) := by
    rw [intVal_one, intVal_coe_kappa]
    exact WithTop.coe_lt_coe.mpr zero_lt_one
  have hv_val : intVal 5 (1 + (kappa 5 : PadicPrimeCyclotomic 5)) = 0 := by
    rw [intVal_add_eq_left_of_lt 5 h1_lt, intVal_one]
  have hv_ne : (1 : PadicPrimeCyclotomic 5) + (kappa 5 : PadicPrimeCyclotomic 5) ≠ 0 := by
    intro h0
    rw [h0, intVal_zero] at hv_val
    exact WithTop.top_ne_coe hv_val
  have hμ_eq := eigenvalue_eq_teichmuller_zpow_of_ne_zero 5 r hr hv_ne heig
  have hv_toAdd :
      (TauCeti.normalizedValuation (PadicPrimeCyclotomic 5) (Units.mk0 _ hv_ne)).toAdd = 0 := by
    rw [intVal_ne_zero 5 hv_ne] at hv_val
    exact WithTop.coe_injective hv_val
  rw [hv_toAdd, zpow_zero] at hμ_eq
  rw [hμ_eq, one_smul, map_add, map_one, add_right_inj] at heig
  have hζ_fix : galAut 5 r (zeta 5) = zeta 5 := by
    rw [coe_kappa, map_sub, map_one] at heig
    linear_combination heig
  rw [galAut_zeta] at hζ_fix
  have hpow1 : (zeta 5) ^ (r : ZMod 5).val = (zeta 5) ^ 1 := by
    rw [pow_one]; exact hζ_fix
  have hval : (r : ZMod 5).val = 1 :=
    (isPrimitiveRoot_zeta 5).pow_inj (ZMod.val_lt _) (by decide) hpow1
  have hr1 : r = 1 := by
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (r : ZMod 5), hval, Nat.cast_one]
    rfl
  have hord : orderOf r = 4 := by
    rw [← Nat.card_zpowers, hr, Subgroup.card_top, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    decide
  rw [hr1, orderOf_one] at hord
  exact absurd hord (by decide)

end Witnesses

end PadicPrimeCyclotomic
end TauCeti
