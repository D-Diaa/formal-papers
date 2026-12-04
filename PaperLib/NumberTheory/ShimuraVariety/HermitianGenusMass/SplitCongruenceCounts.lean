/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.InertCongruenceCounts

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Split Prime Norm-One Congruence Counts

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields, and let
$(V, H)$ be a Hermitian space over $(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`)
of positive rank $\dim_E V = n \ge 1$. Building on `InertCongruenceCounts`, following H. Braun
(*Ann. of Math.* (2) **42** (1941), 831–868), G. Shimura (*Euler Products and Eisenstein Series*,
CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes
Études Sci.* **93** (2001), 149–196), this module proves under standard Lean axioms (`0`
megatheorems):

1. **Split prime unit-norm coset count outside `T`**: proves `natCard_unitNormCosets_prime_of_split`
   (including dyadic split primes) via hyperbolic `k_𝔭 × k_𝔭` decomposition and hyperplane fibers.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  InertCongruenceCounts
open scoped Matrix NumberField Pointwise TensorProduct nonZeroDivisors AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual
  QuasiDualGenus InertCongruenceCounts

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SplitCongruenceCounts
/-! ### 1. Integral Pairing Helpers and Unramified Split Coset Count -/

section SplitCongruenceCounts

/-- Bijectivity of `𝓞_F / 𝔭 → 𝓞_E / P` when the relative inertia degree equals `1`. -/
theorem residue_algebraMap_bijective_of_inertiaDeg_eq_one
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver 𝔭.asIdeal]
    (hf1 : P.inertiaDeg (𝓞 F) = 1) :
    Function.Bijective (algebraMap (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ P)) := by
  let _ : Field (𝓞 F ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 E ⧸ P) := Ideal.Quotient.field P
  have hP_ne : P ≠ ⊥ := fun hbot ↦ by
    have h := (Ideal.liesOver_iff P 𝔭.asIdeal).mp inferInstance
    rw [hbot, Ideal.under_bot] at h
    exact 𝔭.ne_bot h
  have : Finite (𝓞 F ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have : Finite (𝓞 E ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP_ne
  let _ : Fintype (𝓞 F ⧸ 𝔭.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
  let _ : Fintype (𝓞 E ⧸ P) := Fintype.ofFinite (𝓞 E ⧸ P)
  have : FiniteDimensional (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ P) := Module.Finite.of_finite
  have hcard : Fintype.card (𝓞 E ⧸ P) = Fintype.card (𝓞 F ⧸ 𝔭.asIdeal) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := 𝓞 F ⧸ 𝔭.asIdeal) (V := 𝓞 E ⧸ P),
      ← Ideal.inertiaDeg_eq_of_isMaximal 𝔭.asIdeal P, hf1, pow_one]
  have hinj : Function.Injective (algebraMap (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ P)) := RingHom.injective _
  let eCard : (𝓞 E ⧸ P) ≃ (𝓞 F ⧸ 𝔭.asIdeal) := Fintype.equivOfCardEq hcard
  have hbij_comp : Function.Bijective (eCard ∘ algebraMap (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ P)) :=
    Finite.injective_iff_bijective.mp (eCard.injective.comp hinj)
  refine ⟨hinj, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hbij_comp.2 (eCard y)
  exact ⟨x, eCard.injective hx⟩

/-- **Split Prime Norm-One Coset Count Outside `T`** (including dyadic split primes): at any
split unramified prime `𝔭 ∉ T` of `𝓞 F` in `E / F`, the number of unit-norm congruence cosets in
`L' / (𝔭 𝓞_E · L')` equals `N(𝔭)^(2n - 1) * localCongruenceFactor hσ H T n 𝔭`. -/
theorem natCard_unitNormCosets_prime_of_split
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L')
    (hqsd : IsQuasiUnimodular H T L') {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hT : 𝔭 ∉ T) (hsplit : IsSplitPrime F E 𝔭) :
    ((Nat.card {c : ↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype //
        ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
      (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (2 * n - 1) * localCongruenceFactor hσ H T n 𝔭 := by
  classical
  have hint := ((isQuasiUnimodular_def H T L').mp hqsd).1
  obtain ⟨P₁, P₂, hP_ne, hfin_eq⟩ :=
    Finset.card_eq_two.mp ((isSplitPrime_def F E 𝔭).mp hsplit).2
  have hP₁_mem : P₁ ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) := by
    rw [hfin_eq]
    simp
  have hP₂_mem : P₂ ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) := by
    rw [hfin_eq]
    simp
  obtain ⟨hP₁_prime, hP₁_over⟩ :=
    (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mp hP₁_mem
  obtain ⟨hP₂_prime, hP₂_over⟩ :=
    (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mp hP₂_mem
  have hP₁_ne_bot : P₁ ≠ ⊥ := fun h0 ↦ by
    have h := (Ideal.liesOver_iff P₁ 𝔭.asIdeal).mp hP₁_over
    rw [h0, Ideal.under_bot] at h
    exact 𝔭.ne_bot h
  have hP₂_ne_bot : P₂ ≠ ⊥ := fun h0 ↦ by
    have h := (Ideal.liesOver_iff P₂ 𝔭.asIdeal).mp hP₂_over
    rw [h0, Ideal.under_bot] at h
    exact 𝔭.ne_bot h
  have _ : P₁.IsMaximal := hP₁_prime.isMaximal hP₁_ne_bot
  have _ : P₂.IsMaximal := hP₂_prime.isMaximal hP₂_ne_bot
  obtain ⟨he₁, hf₁⟩ := split_ramification_and_inertiaDeg hsplit P₁
  obtain ⟨he₂, hf₂⟩ := split_ramification_and_inertiaDeg hsplit P₂
  have hcop : IsCoprime P₁ P₂ := Ideal.isCoprime_iff_sup_eq.mpr <| by
    by_contra hnot
    have heq := (inferInstance : P₁.IsMaximal).eq_of_le hnot le_sup_left
    exact hP_ne (heq.trans ((inferInstance : P₂.IsMaximal).eq_of_le hnot le_sup_right).symm)
  have hmap_eq : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = P₁ ⊓ P₂ := by
    rw [map_asIdeal_eq_prod_primesOverFinset F E 𝔭, hfin_eq, Finset.prod_pair hP_ne,
      he₁, he₂, pow_one, pow_one, Ideal.mul_eq_inf_of_isCoprime hcop]
  let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hinv_O : ∀ z : 𝓞 E, σO (σO z) = z := fun z ↦
    FaithfulSMul.algebraMap_injective (𝓞 E) E (cmInvolutive_of_ne_one hσ _)
  have hσ_swap : P₁.comap σO.toRingHom = P₂ ∧ P₂.comap σO.toRingHom = P₁ := by
    have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois F E
    have : FiniteDimensional F E := Module.finite_of_finrank_pos
      (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
          omega)
    obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 F) F E (𝓞 E)
      (P₁ := P₁) (P₂ := P₂) ⟨hP₁_prime, hP₁_over⟩ ⟨hP₂_prime, hP₂_over⟩
    have hτ_ne : τ ≠ 1 := fun h1 ↦ hP_ne <| by
      rw [h1, map_one] at hτ
      exact (Ideal.comap_id P₁).symm.trans hτ
    have hcard_gal : Nat.card Gal(E/F) = 2 := by
      rw [IsGalois.card_aut_eq_finrank F E, Algebra.IsQuadraticExtension.finrank_eq_two F E]
    let _ : Fintype Gal(E/F) := Fintype.ofFinite Gal(E/F)
    have huniv : ({1, σ} : Finset Gal(E/F)) = Finset.univ :=
      Finset.eq_univ_of_card _ ((Finset.card_pair hσ.symm).trans
        (Nat.card_eq_fintype_card.symm.trans hcard_gal).symm)
    have hτ_eq : τ = σ := by
      have hm : τ ∈ ({1, σ} : Finset Gal(E/F)) := huniv ▸ Finset.mem_univ τ
      rcases Finset.mem_insert.mp hm with rfl | hmem
      · exact False.elim (hτ_ne rfl)
      · exact Finset.mem_singleton.mp hmem
    subst τ
    have hgal_eq : (galRestrict (𝓞 F) F E (𝓞 E) σ).toRingHom = σO.toRingHom :=
      RingHom.ext fun z ↦ FaithfulSMul.algebraMap_injective (𝓞 E) E
        (algebraMap_galRestrict_apply (𝓞 F) σ z)
    have h12 : P₁.comap σO.toRingHom = P₂ := hgal_eq ▸ hτ
    refine ⟨h12, ?_⟩
    ext z
    rw [Ideal.mem_comap, ← h12, Ideal.mem_comap]
    change σO (σO z) ∈ P₁ ↔ z ∈ P₁
    rw [hinv_O]
  let kp := 𝓞 F ⧸ 𝔭.asIdeal
  let _ : Field kp := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 E ⧸ P₁) := Ideal.Quotient.field P₁
  let _ : Field (𝓞 E ⧸ P₂) := Ideal.Quotient.field P₂
  have : Finite kp := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  let _ : Fintype kp := Fintype.ofFinite kp
  have _ : P₁.LiesOver 𝔭.asIdeal := hP₁_over
  have _ : P₂.LiesOver 𝔭.asIdeal := hP₂_over
  let e₁ : kp ≃+* (𝓞 E ⧸ P₁) :=
    RingEquiv.ofBijective (algebraMap kp (𝓞 E ⧸ P₁))
      (residue_algebraMap_bijective_of_inertiaDeg_eq_one 𝔭 P₁ hf₁)
  let e₂ : kp ≃+* (𝓞 E ⧸ P₂) :=
    RingEquiv.ofBijective (algebraMap kp (𝓞 E ⧸ P₂))
      (residue_algebraMap_bijective_of_inertiaDeg_eq_one 𝔭 P₂ hf₂)
  have he₁_mk : ∀ a : 𝓞 F, e₁ (Ideal.Quotient.mk 𝔭.asIdeal a) =
      Ideal.Quotient.mk P₁ (algebraMap (𝓞 F) (𝓞 E) a) := fun a ↦ by
    change algebraMap kp (𝓞 E ⧸ P₁) (Ideal.Quotient.mk 𝔭.asIdeal a) = _
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (𝓞 F) kp (𝓞 E ⧸ P₁), Ideal.Quotient.mk_algebraMap]
  have he₂_mk : ∀ a : 𝓞 F, e₂ (Ideal.Quotient.mk 𝔭.asIdeal a) =
      Ideal.Quotient.mk P₂ (algebraMap (𝓞 F) (𝓞 E) a) := fun a ↦ by
    change algebraMap kp (𝓞 E ⧸ P₂) (Ideal.Quotient.mk 𝔭.asIdeal a) = _
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (𝓞 F) kp (𝓞 E ⧸ P₂), Ideal.Quotient.mk_algebraMap]
  let φ : (𝓞 E ⧸ (P₁ ⊓ P₂)) ≃+* kp × kp :=
    (Ideal.quotientInfEquivQuotientProd P₁ P₂ hcop).trans (RingEquiv.prodCongr e₁.symm e₂.symm)
  have hφ_mk : ∀ z : 𝓞 E, φ (Ideal.Quotient.mk (P₁ ⊓ P₂) z) =
      (e₁.symm (Ideal.Quotient.mk P₁ z), e₂.symm (Ideal.Quotient.mk P₂ z)) := fun _ ↦ rfl
  have hφ_alg : ∀ a : 𝓞 F,
      φ (Ideal.Quotient.mk (P₁ ⊓ P₂) (algebraMap (𝓞 F) (𝓞 E) a)) =
        (Ideal.Quotient.mk 𝔭.asIdeal a, Ideal.Quotient.mk 𝔭.asIdeal a) := fun a ↦ by
    rw [hφ_mk, ← he₁_mk, ← he₂_mk, e₁.symm_apply_apply, e₂.symm_apply_apply]
  have hσ_alg : ∀ a : 𝓞 F, σO (algebraMap (𝓞 F) (𝓞 E) a) = algebraMap (𝓞 F) (𝓞 E) a :=
    fun a ↦ FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
      change σ (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) a)) = _
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
        IsScalarTower.algebraMap_apply (𝓞 F) F E, σ.commutes]
  have hφ_σ : ∀ z : 𝓞 E,
      φ (Ideal.Quotient.mk (P₁ ⊓ P₂) (σO z)) = (φ (Ideal.Quotient.mk (P₁ ⊓ P₂) z)).swap := by
    intro z
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (e₁.symm (Ideal.Quotient.mk P₁ z))
    obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (e₂.symm (Ideal.Quotient.mk P₂ z))
    have hz₁ : z - algebraMap (𝓞 F) (𝓞 E) a₁ ∈ P₁ := Ideal.Quotient.eq.mp <| by
      rw [← he₁_mk, ha₁, e₁.apply_symm_apply]
    have hz₂ : z - algebraMap (𝓞 F) (𝓞 E) a₂ ∈ P₂ := Ideal.Quotient.eq.mp <| by
      rw [← he₂_mk, ha₂, e₂.apply_symm_apply]
    have hσz₂ : σO z - algebraMap (𝓞 F) (𝓞 E) a₂ ∈ P₁ := by
      rw [← hσ_alg, ← map_sub]
      change z - algebraMap (𝓞 F) (𝓞 E) a₂ ∈ P₁.comap σO.toRingHom
      rwa [hσ_swap.1]
    have hσz₁ : σO z - algebraMap (𝓞 F) (𝓞 E) a₁ ∈ P₂ := by
      rw [← hσ_alg, ← map_sub]
      change z - algebraMap (𝓞 F) (𝓞 E) a₁ ∈ P₂.comap σO.toRingHom
      rwa [hσ_swap.2]
    rw [hφ_mk, hφ_mk, Prod.swap_prod_mk, ← ha₁, ← ha₂]
    refine Prod.ext (e₁.injective ?_) (e₂.injective ?_)
    · rw [e₁.apply_symm_apply, he₁_mk]
      exact Ideal.Quotient.eq.mpr hσz₂
    · rw [e₂.apply_symm_apply, he₂_mk]
      exact Ideal.Quotient.eq.mpr hσz₁
  -- Decompose `W = ↥L' ⧸ ((P₁ ⊓ P₂) • L')` via `(1, 0)` and `(0, 1)` over `kp × kp`
  let pI := (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype
  let pInf := ((P₁ ⊓ P₂) • L').comap L'.subtype
  have hp_eq : pI = pInf := by
    dsimp only [pI, pInf]
    rw [hmap_eq]
  let W := ↥L' ⧸ pInf
  let _ : Module (𝓞 E ⧸ (P₁ ⊓ P₂)) W := moduleQuotientIdealSmul (P₁ ⊓ P₂) L'
  let _ : Module (kp × kp) W := Module.compHom W φ.symm.toRingHom
  let diagHom : kp →+* kp × kp := RingHom.prod (RingHom.id kp) (RingHom.id kp)
  let _ : Module kp W := Module.compHom W diagHom
  let proj₁ : W →ₗ[kp] W :=
    { toFun := fun w ↦ ((1, 0) : kp × kp) • w
      map_add' := fun w₁ w₂ ↦ smul_add ((1, 0) : kp × kp) w₁ w₂
      map_smul' := fun c w ↦ by
        change ((1, 0) : kp × kp) • (diagHom c • w) = diagHom c • (((1, 0) : kp × kp) • w)
        rw [← mul_smul, ← mul_smul, mul_comm] }
  let proj₂ : W →ₗ[kp] W :=
    { toFun := fun w ↦ ((0, 1) : kp × kp) • w
      map_add' := fun w₁ w₂ ↦ smul_add ((0, 1) : kp × kp) w₁ w₂
      map_smul' := fun c w ↦ by
        change ((0, 1) : kp × kp) • (diagHom c • w) = diagHom c • (((0, 1) : kp × kp) • w)
        rw [← mul_smul, ← mul_smul, mul_comm] }
  let W₁ := LinearMap.range proj₁
  let W₂ := LinearMap.range proj₂
  have hw₁_act : ∀ w₁ : W₁, ((1, 0) : kp × kp) • w₁.1 = w₁.1 := by
    rintro ⟨_, w, rfl⟩
    change ((1, 0) : kp × kp) • (((1, 0) : kp × kp) • w) = ((1, 0) : kp × kp) • w
    rw [← mul_smul]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hw₂_act : ∀ w₂ : W₂, ((0, 1) : kp × kp) • w₂.1 = w₂.1 := by
    rintro ⟨_, w, rfl⟩
    change ((0, 1) : kp × kp) • (((0, 1) : kp × kp) • w) = ((0, 1) : kp × kp) • w
    rw [← mul_smul]
    congr 1
    exact Prod.ext (by simp) (by simp)
  let eSplit : (W₁ × W₂) ≃ₗ[kp] W :=
    { toFun := fun p ↦ p.1.1 + p.2.1
      invFun := fun w ↦ (⟨proj₁ w, LinearMap.mem_range_self proj₁ w⟩,
        ⟨proj₂ w, LinearMap.mem_range_self proj₂ w⟩)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add]
      left_inv := fun ⟨w₁, w₂⟩ ↦ by
        have h12 : proj₁ w₂.1 = 0 := by
          rw [← hw₂_act w₂]
          change ((1, 0) : kp × kp) • (((0, 1) : kp × kp) • w₂.1) = 0
          rw [← mul_smul, show ((1, 0) : kp × kp) * (0, 1) = 0 from Prod.ext (by simp) (by simp),
            zero_smul]
        have h21 : proj₂ w₁.1 = 0 := by
          rw [← hw₁_act w₁]
          change ((0, 1) : kp × kp) • (((1, 0) : kp × kp) • w₁.1) = 0
          rw [← mul_smul, show ((0, 1) : kp × kp) * (1, 0) = 0 from Prod.ext (by simp) (by simp),
            zero_smul]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change proj₁ (w₁.1 + w₂.1) = w₁.1
          rw [map_add, h12, add_zero]
          exact hw₁_act w₁
        · change proj₂ (w₁.1 + w₂.1) = w₂.1
          rw [map_add, h21, zero_add]
          exact hw₂_act w₂
      right_inv := fun w ↦ by
        change ((1, 0) : kp × kp) • w + ((0, 1) : kp × kp) • w = w
        rw [← add_smul, show ((1, 0) : kp × kp) + (0, 1) = 1 from Prod.ext (by simp) (by simp),
          one_smul] }
  -- Reduced sesquilinear pairing `hbar : W →+ W →+ kp × kp`
  have hbar_wd : ∀ x₁ x₂ y₁ y₂ : ↥L',
      (x₁ - x₂).1 ∈ (P₁ ⊓ P₂) • L' → (y₁ - y₂).1 ∈ (P₁ ⊓ P₂) • L' →
      Ideal.Quotient.mk (P₁ ⊓ P₂) (inertIntForm hint x₁ y₁) =
        Ideal.Quotient.mk (P₁ ⊓ P₂) (inertIntForm hint x₂ y₂) := by
    intro x₁ x₂ y₁ y₂ hx hy
    have hσ_inf : ∀ c ∈ P₁ ⊓ P₂, σO c ∈ P₁ ⊓ P₂ := fun c hc ↦ by
      refine ⟨?_, ?_⟩
      · change c ∈ P₁.comap σO.toRingHom
        rw [hσ_swap.1]
        exact hc.2
      · change c ∈ P₂.comap σO.toRingHom
        rw [hσ_swap.2]
        exact hc.1
    have h1 : inertIntForm hint (x₁ - x₂) y₁ ∈ P₁ ⊓ P₂ := by
      have hm := inertIntForm_mem_mul_of_mem_smul_left hint (K := ⊤) (y := y₁) hx
        (fun _ ↦ Submodule.mem_top)
      rwa [← Ideal.one_eq_top, mul_one] at hm
    have h2 : inertIntForm hint x₂ (y₁ - y₂) ∈ P₁ ⊓ P₂ := by
      have hm := inertIntForm_mem_mul_of_mem_smul_right hint (J := P₁ ⊓ P₂) (K := ⊤) (x := x₂)
        hσ_inf (fun _ ↦ Submodule.mem_top) hy
      rwa [← Ideal.one_eq_top, mul_one] at hm
    refine Ideal.Quotient.eq.mpr ?_
    have hrel : inertIntForm hint x₁ y₁ - inertIntForm hint x₂ y₂ =
        inertIntForm hint (x₁ - x₂) y₁ + inertIntForm hint x₂ (y₁ - y₂) := by
      have ha := inertIntForm_add_left hint (x₁ - x₂) x₂ y₁
      have hb := inertIntForm_add_right hint x₂ (y₁ - y₂) y₂
      rw [sub_add_cancel] at ha hb
      linear_combination ha + hb
    rw [hrel]
    exact (P₁ ⊓ P₂).add_mem h1 h2
  let hbar : W → W → kp × kp :=
    Quotient.lift₂ (fun x y : ↥L' ↦ φ (Ideal.Quotient.mk (P₁ ⊓ P₂) (inertIntForm hint x y)))
      fun x₁ y₁ x₂ y₂ h₁ h₂ ↦ by
        rw [hbar_wd x₁ x₂ y₁ y₂ ((Submodule.quotientRel_def pInf).mp h₁)
          ((Submodule.quotientRel_def pInf).mp h₂)]
  have hbar_add_l : ∀ u₁ u₂ v : W, hbar (u₁ + u₂) v = hbar u₁ v + hbar u₂ v := fun u₁ u₂ v ↦ by
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change φ (Ideal.Quotient.mk (P₁ ⊓ P₂) (inertIntForm hint (x₁ + x₂) y)) = _
    rw [inertIntForm_add_left, map_add, map_add]
    rfl
  have hbar_add_r : ∀ u v₁ v₂ : W, hbar u (v₁ + v₂) = hbar u v₁ + hbar u v₂ := fun u v₁ v₂ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ v₁
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ v₂
    change φ (Ideal.Quotient.mk (P₁ ⊓ P₂) (inertIntForm hint x (y₁ + y₂))) = _
    rw [inertIntForm_add_right, map_add, map_add]
    rfl
  have hbar_smul_l : ∀ (r : kp × kp) (u v : W), hbar (r • u) v = r * hbar u v := fun r u v ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (φ.symm r)
    have hru : r • Submodule.Quotient.mk (p := pInf) x = Submodule.Quotient.mk (c • x) := by
      change (φ.symm r) • Submodule.Quotient.mk (p := pInf) x = _
      rw [← hc]
      rfl
    rw [hru]
    change φ (Ideal.Quotient.mk (P₁ ⊓ P₂) (inertIntForm hint (c • x) y)) = _
    rw [inertIntForm_smul_left, map_mul, map_mul, hc, φ.apply_symm_apply]
    rfl
  have hbar_symm : ∀ u v : W, hbar v u = (hbar u v).swap := fun u v ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change φ (Ideal.Quotient.mk (P₁ ⊓ P₂) (inertIntForm hint y x)) = _
    rw [← inertIntForm_symm hint x y, hφ_σ]
    rfl
  have hbar_smul_r : ∀ (r : kp × kp) (u v : W), hbar u (r • v) = r.swap * hbar u v :=
    fun r u v ↦ by
      rw [← Prod.swap_swap (hbar u (r • v)), ← hbar_symm u (r • v), hbar_smul_l, hbar_symm u v]
      exact Prod.ext (by simp) (by simp)
  have hW₁_iso : ∀ w₁ u₁ : W₁, hbar w₁.1 u₁.1 = 0 := fun w₁ u₁ ↦ by
    rw [← hw₁_act w₁, ← hw₁_act u₁, hbar_smul_l, hbar_smul_r]
    exact Prod.ext (by simp) (by simp)
  have hW₂_iso : ∀ w₂ u₂ : W₂, hbar w₂.1 u₂.1 = 0 := fun w₂ u₂ ↦ by
    rw [← hw₂_act w₂, ← hw₂_act u₂, hbar_smul_l, hbar_smul_r]
    exact Prod.ext (by simp) (by simp)
  have hW₁₂_snd : ∀ (w₁ : W₁) (w₂ : W₂), (hbar w₁.1 w₂.1).2 = 0 := fun w₁ w₂ ↦ by
    rw [← hw₁_act w₁, hbar_smul_l]
    simp
  let B : W₁ →ₗ[kp] W₂ →ₗ[kp] kp :=
    { toFun := fun w₁ ↦
        { toFun := fun w₂ ↦ (hbar w₁.1 w₂.1).1
          map_add' := fun u v ↦ by simp [hbar_add_r]
          map_smul' := fun c w₂ ↦ by
            dsimp only [RingHom.id_apply, SetLike.val_smul]
            change (hbar w₁.1 (diagHom c • w₂.1)).1 = c * (hbar w₁.1 w₂.1).1
            rw [hbar_smul_r]
            simp [diagHom] }
      map_add' := fun u v ↦ LinearMap.ext fun w₂ ↦ by simp [hbar_add_l]
      map_smul' := fun c w₁ ↦ LinearMap.ext fun w₂ ↦ by
        dsimp only [RingHom.id_apply, SetLike.val_smul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, smul_eq_mul]
        change (hbar (diagHom c • w₁.1) w₂.1).1 = c * (hbar w₁.1 w₂.1).1
        rw [hbar_smul_l]
        simp [diagHom] }
  have hcardW : Nat.card W = (Ideal.absNorm 𝔭.asIdeal) ^ (2 * n) := by
    dsimp only [W, pInf]
    rw [← hmap_eq]
    exact natCard_quotient_prime_smul_eq 𝔭 hn hfull
  have hq1 : 1 < Ideal.absNorm 𝔭.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have : Finite W := Nat.finite_of_card_ne_zero (by rw [hcardW]
                                                    positivity)
  have : FiniteDimensional kp W := Module.Finite.of_finite
  have : Finite W₁ := Subtype.finite
  have : Finite W₂ := Subtype.finite
  have : FiniteDimensional kp W₁ := Module.Finite.of_finite
  have : FiniteDimensional kp W₂ := Module.Finite.of_finite
  have hdimW : Module.finrank kp W = 2 * n := by
    have hm := Module.natCard_eq_pow_finrank (K := kp) (V := W)
    rw [hcardW, ← Ideal.absNorm_eq_natCard 𝔭.asIdeal] at hm
    exact (Nat.pow_right_injective hq1 hm).symm
  have hrad_W : ∀ z : W, (∀ v : W, hbar z v = 0) → z = 0 := fun z hz ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hx : ∀ y : ↥L', inertIntForm hint x y ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal := by
      intro y
      rw [hmap_eq, ← Ideal.Quotient.eq_zero_iff_mem]
      exact φ.injective ((hz (Submodule.Quotient.mk y)).trans (map_zero φ).symm)
    have hmem := mem_prime_smul_of_forall_inertIntForm_mem hfull hqsd hT x hx
    rw [hmap_eq] at hmem
    exact (Submodule.Quotient.mk_eq_zero pInf).mpr hmem
  have hkerB : LinearMap.ker B = ⊥ := by
    rw [eq_bot_iff]
    intro w₁ hw₁
    rw [LinearMap.mem_ker] at hw₁
    refine (Submodule.mem_bot _).mpr (Subtype.ext (hrad_W w₁.1 fun v ↦ ?_))
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := eSplit.surjective v
    change hbar w₁.1 (u₁.1 + u₂.1) = 0
    rw [hbar_add_r, hW₁_iso, zero_add]
    exact Prod.ext (LinearMap.congr_fun hw₁ u₂) (hW₁₂_snd w₁ u₂)
  have hkerB_flip : LinearMap.ker B.flip = ⊥ := by
    rw [eq_bot_iff]
    intro w₂ hw₂
    rw [LinearMap.mem_ker] at hw₂
    refine (Submodule.mem_bot _).mpr (Subtype.ext (hrad_W w₂.1 fun v ↦ ?_))
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := eSplit.surjective v
    change hbar w₂.1 (u₁.1 + u₂.1) = 0
    rw [hbar_add_r, hW₂_iso, add_zero, hbar_symm u₁.1 w₂.1]
    exact Prod.ext (hW₁₂_snd u₁ w₂) (LinearMap.congr_fun hw₂ u₁)
  have hdim_sum : Module.finrank kp W₁ + Module.finrank kp W₂ = 2 * n := by
    rw [← Module.finrank_prod, LinearEquiv.finrank_eq eSplit, hdimW]
  have hle₁₂ : Module.finrank kp W₁ ≤ Module.finrank kp W₂ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B
    rw [hkerB, finrank_bot, add_zero] at hrn
    have hle := Submodule.finrank_le (LinearMap.range B)
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at hle
    omega
  have hle₂₁ : Module.finrank kp W₂ ≤ Module.finrank kp W₁ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.flip
    rw [hkerB_flip, finrank_bot, add_zero] at hrn
    have hle := Submodule.finrank_le (LinearMap.range B.flip)
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at hle
    omega
  have hdimW₁ : Module.finrank kp W₁ = n := by omega
  have hdimW₂ : Module.finrank kp W₂ = n := by omega
  -- Evaluate unit-norm predicate on `W₁ × W₂` via `B w₁ w₂ = 1`
  let eSub : (↥L' ⧸ pI) ≃ W :=
    (Submodule.Quotient.equiv pI pInf (LinearEquiv.refl (𝓞 E) ↥L') (by simp [hp_eq])).toEquiv
  let eTotal : (↥L' ⧸ pI) ≃ (W₁ × W₂) := eSub.trans eSplit.symm.toEquiv
  have hpred_pair : ∀ p : W₁ × W₂,
      (∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧
        H.quadFForm ((eTotal.symm p).out.1) = algebraMap (𝓞 F) F t) ↔ B p.1 p.2 = 1 := by
    intro ⟨w₁, w₂⟩
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (eSplit (w₁, w₂))
    have heTotal_symm : eTotal.symm (w₁, w₂) = Submodule.Quotient.mk (p := pI) x := by
      dsimp only [eTotal, Equiv.symm_trans_apply, LinearEquiv.symm_symm]
      change eSub.symm (eSplit (w₁, w₂)) = _
      rw [← hx]
      rfl
    rw [heTotal_symm, unitNormCoset_iff_inertIntQuad hσ hint 𝔭.asIdeal x]
    have hquad_pair : hbar (Submodule.Quotient.mk (p := pInf) x)
        (Submodule.Quotient.mk (p := pInf) x) =
        (Ideal.Quotient.mk 𝔭.asIdeal (inertIntQuad hσ hint x),
          Ideal.Quotient.mk 𝔭.asIdeal (inertIntQuad hσ hint x)) := by
      change φ (Ideal.Quotient.mk (P₁ ⊓ P₂) (inertIntForm hint x x)) = _
      rw [inertIntForm_self_eq_algebraMap_inertIntQuad hσ hint x, hφ_alg]
    rw [hx] at hquad_pair
    change hbar (w₁.1 + w₂.1) (w₁.1 + w₂.1) = _ at hquad_pair
    rw [hbar_add_l, hbar_add_r, hbar_add_r, hW₁_iso, hW₂_iso, zero_add, add_zero,
      hbar_symm w₁.1 w₂.1] at hquad_pair
    have hfst := congrArg Prod.fst hquad_pair
    simp only [Prod.fst_add, Prod.fst_swap, hW₁₂_snd w₁ w₂, add_zero] at hfst
    change B w₁ w₂ = Ideal.Quotient.mk 𝔭.asIdeal (inertIntQuad hσ hint x) at hfst
    rw [hfst, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔭.asIdeal), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
  have hbij : {c : ↥L' ⧸ pI //
      ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} ≃
      {p : W₁ × W₂ // B p.1 p.2 = 1} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨eTotal c, (hpred_pair (eTotal c)).mp
        (by
          have hsymm : eTotal.symm (eTotal c) = c := eTotal.symm_apply_apply c
          rwa [hsymm])⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨eTotal.symm p, (hpred_pair p).mpr hp⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eTotal.symm_apply_apply c)
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (eTotal.apply_symm_apply p) }
  -- Count `{p : W₁ × W₂ // B p.1 p.2 = 1}` by fibers over `w₁ ≠ 0`
  let _ : Fintype W₁ := Fintype.ofFinite W₁
  let _ : Fintype W₂ := Fintype.ofFinite W₂
  have hcardW₁ : Fintype.card W₁ = (Ideal.absNorm 𝔭.asIdeal) ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := kp) (V := W₁),
      hdimW₁, Ideal.absNorm_eq_natCard]
  have hfiber : ∀ w₁ : {w : W₁ // w ≠ 0},
      Nat.card {w₂ : W₂ // B w₁.1 w₂ = 1} = (Ideal.absNorm 𝔭.asIdeal) ^ (n - 1) := by
    rintro ⟨w₁, hw₁0⟩
    have hBw₁_ne : B w₁ ≠ 0 := fun h0 ↦
      hw₁0 ((Submodule.mem_bot _).mp (hkerB ▸ LinearMap.mem_ker.mpr h0))
    obtain ⟨w₂₀, hw₂₀⟩ : ∃ w₂₀ : W₂, B w₁ w₂₀ = 1 := by
      have hex : ∃ u : W₂, B w₁ u ≠ 0 := by
        by_contra! hall
        exact hBw₁_ne (LinearMap.ext hall)
      obtain ⟨u, hu⟩ := hex
      exact ⟨(B w₁ u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
    let eFib : {w₂ : W₂ // B w₁ w₂ = 1} ≃ ↥(LinearMap.ker (B w₁)) :=
      { toFun := fun ⟨w₂, hw₂⟩ ↦ ⟨w₂ - w₂₀, by
          rw [LinearMap.mem_ker, map_sub, hw₂, hw₂₀, sub_self]⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u + w₂₀, by
          rw [map_add, LinearMap.mem_ker.mp hu, zero_add, hw₂₀]⟩
        left_inv := fun ⟨w₂, _⟩ ↦ Subtype.ext (sub_add_cancel w₂ w₂₀)
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (add_sub_cancel_right u w₂₀) }
    have hsurj : LinearMap.range (B w₁) = ⊤ := by
      rw [eq_top_iff]
      intro c _
      exact ⟨c • w₂₀, by rw [map_smul, hw₂₀, smul_eq_mul, mul_one]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (B w₁)
    rw [hsurj, finrank_top, Module.finrank_self, hdimW₂] at hrn
    have hdim_ker : Module.finrank kp ↥(LinearMap.ker (B w₁)) = n - 1 := by omega
    rw [Nat.card_congr eFib, Module.natCard_eq_pow_finrank (K := kp), hdim_ker,
      Ideal.absNorm_eq_natCard]
  let eSigma : {p : W₁ × W₂ // B p.1 p.2 = 1} ≃
      Σ w₁ : {w : W₁ // w ≠ 0}, {w₂ : W₂ // B w₁.1 w₂ = 1} :=
    { toFun := fun ⟨⟨w₁, w₂⟩, h⟩ ↦
        ⟨⟨w₁, fun h0 ↦ one_ne_zero (h.symm.trans (by rw [h0, map_zero, LinearMap.zero_apply]))⟩,
          ⟨w₂, h⟩⟩
      invFun := fun s ↦ ⟨(s.1.1, s.2.1), s.2.2⟩
      left_inv := fun p ↦ by
        rcases p with ⟨⟨_, _⟩, _⟩
        rfl
      right_inv := fun s ↦ by
        rcases s with ⟨⟨_, _⟩, ⟨_, _⟩⟩
        rfl }
  have hcard_nz : Fintype.card {w : W₁ // w ≠ 0} = (Ideal.absNorm 𝔭.asIdeal) ^ n - 1 := by
    let _ : Unique {w : W₁ // w = 0} := ⟨⟨⟨0, rfl⟩⟩, fun ⟨_, hw⟩ ↦ Subtype.ext hw⟩
    rw [Fintype.card_subtype_compl (fun w : W₁ ↦ w = 0), hcardW₁, Fintype.card_unique]
  have hcard_tot : Nat.card {c : ↥L' ⧸ pI //
      ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} =
      ((Ideal.absNorm 𝔭.asIdeal) ^ n - 1) * (Ideal.absNorm 𝔭.asIdeal) ^ (n - 1) := by
    rw [Nat.card_congr hbij, Nat.card_congr eSigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hfiber, Finset.sum_const, Finset.card_univ, hcard_nz,
      smul_eq_mul]
  rw [hcard_tot, localCongruenceFactor_of_unramified hσ H n hT
    ((isSplitPrime_def F E 𝔭).mp hsplit).1, cmPrimeChar_of_split hsplit]
  have hqn_ge : 1 ≤ (Ideal.absNorm 𝔭.asIdeal) ^ n := Nat.one_le_pow n _ (by omega)
  have hq_pos : (Ideal.absNorm 𝔭.asIdeal : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : Ideal.absNorm 𝔭.asIdeal ≠ 0)
  have hqn : ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n) ≠ 0 := pow_ne_zero n hq_pos
  have hexp : 2 * n - 1 = n + (n - 1) := by omega
  push_cast [hqn_ge]
  rw [hexp, pow_add]
  field_simp [hqn]
  ring

end SplitCongruenceCounts

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SplitCongruenceCounts
