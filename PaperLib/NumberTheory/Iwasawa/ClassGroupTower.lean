/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Iwasawa.RamifiedTowerRank
public import PaperLib.NumberTheory.Iwasawa.TowerStabilization
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.UnramifiedTower
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Compositum
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.NumberTheory.RamificationInertia.SeparableDegree
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Iwasawa's Class-Group Tower Theorem and Abelian Cyclotomic Descent

This module proves Iwasawa's asymptotic class-number growth theorem along $\mathbb{Z}_p$-towers of
number fields (Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §13.3, Theorem 13.13),
the subexponential $p$-rank $\mu = 0$ criterion, universal Hilbert-compositum class-number
divisibility, and cyclotomic layer descent bridges across arbitrary universes.

## Main declarations

* `Iwasawa.isUnramifiedAway_prime_cyclotomicZpLayer`,
  `Iwasawa.isUnramifiedAtInfinitePlaces_cyclotomicZpLayer`: unramifiedness outside $p$ and at
  infinite places along the cyclotomic $\mathbb{Z}_p$-tower of any number field $K$.
* `Iwasawa.exists_layer_totallyRamified_primesAbove_prime`: ramification stabilization in any
  $\mathbb{Z}_p$-extension of a number field unramified outside $p$ and at infinite places.
* `Iwasawa.iwasawaClassModule`, `Iwasawa.fg_and_isTorsion_iwasawaClassModule`: the inverse-limit
  Iwasawa class module $X_{\mathrm{Iw}}(F)$ and quotients $X_{\mathrm{Iw}}(F) / \nu_{p, 0, m}(X) Y$.
* `Iwasawa.exists_padicValNat_classNumber_cyclotomicZpLayer_formula`,
  `Iwasawa.cyclotomic_mu_zero_of_subexponential_p_torsion`: Iwasawa's asymptotic formula
  $v_p(h(K_{n, p})) = \mu p^{n - e} + \lambda n + \nu$ and $\mu = 0$ under linear $p$-rank bounds.
* `Iwasawa.classNumber_dvd_mul_finrank`, `Iwasawa.nonempty_algHom_cyclotomicZpLayer_of_algHom`,
  `Iwasawa.cyclotomicZpLayerShiftEquiv`, `Iwasawa.cyclotomicZpLayerCyclotomicFieldEquiv`,
  `Iwasawa.ringEquivCyclotomicZpLayer`: class-number divisibility, functoriality,
  shifted-layer transitivity, cyclotomic layer identification, and `RingEquiv` invariance.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing NumberField
open PowerSeries TauCeti TauCeti.ClassFieldTheory
open scoped NumberField Topology Pointwise nonZeroDivisors Polynomial PowerSeries

open Iwasawa

namespace PaperLib.NumberTheory.Iwasawa

/-! ### 1. Cyclotomic $\mathbb{Z}_p$-Ramification and Tower Stabilization -/

section CyclotomicZpProperties

/-- Every finite layer `zpLayer p K Kinf n` of the cyclotomic $\mathbb{Z}_p$-tower of a number
field $K$ is unramified over $\mathcal{O}_K$ at every prime ideal not containing $p$. -/
theorem isUnramifiedAway_prime_cyclotomicZpLayer (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K]
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1)
    (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p K Kinf n)))
    (hpw : (p : 𝓞 (zpLayer p K Kinf n)) ∉ w.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  obtain ⟨mK, _, hfix_layer⟩ := exists_level_fixingSubgroup_map_zpLayer p hKinf
  let F := zpLayer p K Kinf n
  let ιF : F →ₐ[K] AlgebraicClosure K := Kinf.val.comp F.val
  let W : OpenSubgroup (ℤ_[p]ˣ) :=
    { toSubgroup := Subgroup.comap
        ((ContinuousMonoidHom.snd (ZMod (p ^ padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
          ((padicIntUnitsEquivZModUnitsProd p) :
            ℤ_[p]ˣ →ₜ* (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p])).toMonoidHom
        (padicIntLevel p (mK + n)).toSubgroup
      isOpen' := (padicIntLevel p (mK + n)).toOpenSubgroup.isOpen.preimage
        (((ContinuousMonoidHom.snd _ _).comp _).continuous) }
  have h1_nhds : (W : Set (ℤ_[p]ˣ)) ∈ 𝓝 (1 : ℤ_[p]ˣ) := W.isOpen'.mem_nhds W.one_mem
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at h1_nhds
  obtain ⟨Uprod, hUprod_nhds, hUprod_sub⟩ := h1_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hUprod_nhds
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  let m : ℕ := k + 1
  have hm : ∀ σ : Gal(AlgebraicClosure K/K),
      (∀ ζ : AlgebraicClosure K, ζ ^ p ^ m = 1 → σ ζ = ζ) →
        absCyclotomicZpChar p K (σ : Field.absoluteGaloisGroup K) ∈
          (padicIntLevel p (mK + n)).toSubgroup := by
    intro σ hσ
    let σ' : Field.absoluteGaloisGroup K := σ
    let u : ℤ_[p]ˣ := localCyclotomicCharacter p K σ'
    have htoZMod : (u : ℤ_[p]).toZModPow m = 1 := by
      dsimp only [u]
      rw [localCyclotomicCharacter_apply, cyclotomicCharacter.toZModPow]
      have htriv : modularCyclotomicCharacter (AlgebraicClosure K)
          (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) (p ^ m))
          σ'.toRingEquiv = 1 := by
        ext
        symm
        apply modularCyclotomicCharacter.unique
        intro t ht
        have : Fact (1 < p ^ m) := ⟨one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero k)⟩
        rw [Units.val_one, ZMod.val_one, pow_one]
        exact hσ (t : AlgebraicClosure K) ((mem_rootsOfUnity _ _).mp ht |> congrArg Units.val)
      rw [htriv, Units.val_one]
    have hmem_span : (u : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ m} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, htoZMod, sub_self]
    have hrel : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
        -((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u : ℤ_[p]) - 1) := by
      calc ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1
          = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) := by
              rw [Units.inv_mul]
        _ = -((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u : ℤ_[p]) - 1) := by ring
    have hmem_span_inv : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ m} :=
      hrel ▸ Ideal.mul_mem_left _ _ hmem_span
    have hlt_pow : (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-(k : ℤ)) :=
      zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega)
    have hdist1 : dist (u : ℤ_[p]) 1 < ε :=
      (((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr hmem_span).trans hlt_pow).trans_lt hk
    have hdist2 : dist (MulOpposite.op ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) 1 < ε := by
      change dist ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) 1 < ε
      exact (((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr hmem_span_inv).trans
        hlt_pow).trans_lt hk
    have hu_W : u ∈ (W : Set (ℤ_[p]ˣ)) :=
      hUprod_sub (hball (Metric.mem_ball.mpr (Prod.dist_eq.trans_lt (max_lt hdist1 hdist2))))
    change (padicIntUnitsEquivZModUnitsProd p u).2 ∈ (padicIntLevel p (mK + n)).toSubgroup at hu_W
    exact (absCyclotomicZpChar_apply p K σ').symm ▸ hu_W
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (p ^ m)
  let Em : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {ζ}
  have : FiniteDimensional K Em :=
    IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral (pow_pos hp.out.pos m)).tower_top)
  have : NumberField Em := NumberField.of_module_finite K Em
  have hF_le_Em : (F.map Kinf.val) ≤ Em := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup Em]
    refine fun x hx ↦ (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_
    have hσζ : σ ζ = ζ := hσ ⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩
    have hpow_fix : ∀ t : AlgebraicClosure K, t ^ p ^ m = 1 → σ t = t := fun t ht ↦ by
      have hne : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
      obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hne.out).eq_pow_of_mem_rootsOfUnity
        (rootsOfUnity.mkOfPowEq t ht).2
      rw [show t = ζ ^ i by simpa using congrArg Units.val hi.symm, map_pow, hσζ]
    exact (hfix_layer n σ).mpr (hm σ hpow_fix) ⟨x, hx⟩
  have hrange_eq : ιF.fieldRange = F.map Kinf.val := SetLike.ext fun _ ↦
    ⟨fun h ↦ Exists.elim h fun y hy ↦ ⟨y.1, y.2, hy⟩,
     fun h ↦ Exists.elim h fun y hy ↦ ⟨⟨y, hy.1⟩, hy.2⟩⟩
  let jFE : F →ₐ[K] Em :=
    (IntermediateField.inclusion (hrange_eq ▸ hF_le_Em)).comp ιF.equivFieldRange.toAlgHom
  let : Algebra F Em := jFE.toRingHom.toAlgebra
  have : IsScalarTower K F Em := IsScalarTower.of_algebraMap_eq fun r ↦ (jFE.commutes r).symm
  have hpm_not : ((p ^ m : ℕ) : 𝓞 K) ∉ w.asIdeal.under (𝓞 K) := by
    rw [Nat.cast_pow]
    intro hp_under
    exact hpw (by
      simpa [Ideal.mem_comap] using (w.asIdeal.comap_isPrime _).mem_of_pow_mem m hp_under)
  have hur_Em : Algebra.IsUnramifiedIn (𝓞 Em) (w.asIdeal.under (𝓞 K)) :=
    isUnramifiedIn_adjoin_of_pow_eq_one (pow_ne_zero m hp.out.ne_zero) hζ.pow_eq_one hpm_not
  obtain ⟨Q, hQprime, hQlies⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 Em)))
  have : Q.IsPrime := hQprime
  have : Q.LiesOver w.asIdeal := hQlies
  have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    hur_Em Q hQprime (Ideal.LiesOver.trans Q w.asIdeal (w.asIdeal.under (𝓞 K)))
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) w.asIdeal Q

/-- Every finite layer `zpLayer p K Kinf n` of the cyclotomic $\mathbb{Z}_p$-tower of a number
field $K$ is unramified over $K$ at every infinite place (including $p = 2$). -/
theorem isUnramifiedAtInfinitePlaces_cyclotomicZpLayer (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K]
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1)
    (n : ℕ) :
    IsUnramifiedAtInfinitePlaces K (zpLayer p K Kinf n) where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff]
    by_cases hv : (w.comap (algebraMap K (zpLayer p K Kinf n))).IsReal
    · left
      let F := zpLayer p K Kinf n
      let φ : F →+* ℂ := w.embedding
      have hφK_real : ComplexEmbedding.IsReal (φ.comp (algebraMap K F)) := by
        rwa [← InfinitePlace.isReal_mk_iff, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
      let ιF : F →ₐ[K] AlgebraicClosure K := Kinf.val.comp F.val
      let φRange : ιF.fieldRange →ₐ[ℚ] ℂ := (φ.comp ιF.equivFieldRange.symm.toRingHom).toRatAlgHom
      obtain ⟨_, halg_C⟩ : ∃ inst : Algebra ιF.fieldRange ℂ,
          @algebraMap ιF.fieldRange ℂ _ _ inst = φRange.toRingHom :=
        ⟨φRange.toRingHom.toAlgebra, rfl⟩
      have : IsScalarTower ℚ ιF.fieldRange ℂ :=
        IsScalarTower.of_algebraMap_eq fun q ↦
          (φRange.commutes q).symm.trans (RingHom.congr_fun halg_C (algebraMap ℚ _ q)).symm
      have : Algebra.IsAlgebraic ιF.fieldRange (AlgebraicClosure K) :=
        Algebra.IsAlgebraic.tower_top (K := K) ιF.fieldRange
      let ψ : AlgebraicClosure K →ₐ[ιF.fieldRange] ℂ := IsAlgClosed.lift
      let iInf : AlgebraicClosure K →+* ℂ := ψ.toRingHom
      have hiInf_F : ∀ y : F, iInf (ιF y) = φ y := fun y ↦ by
        change ψ (algebraMap ιF.fieldRange (AlgebraicClosure K) (ιF.equivFieldRange y)) = φ y
        rw [ψ.commutes, RingHom.congr_fun halg_C]
        exact congrArg φ (ιF.equivFieldRange.symm_apply_apply y)
      have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
        Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
      let mkHom : AlgebraicClosure K →ₐ[ℚ] algebraicClosure ℚ ℂ :=
        { toFun := fun x ↦
            ⟨iInf x, (Algebra.IsIntegral.isIntegral (R := ℚ) x).map iInf.toRatAlgHom⟩
          map_one' := Subtype.ext iInf.map_one
          map_mul' := fun x y ↦ Subtype.ext (iInf.map_mul x y)
          map_zero' := Subtype.ext iInf.map_zero
          map_add' := fun x y ↦ Subtype.ext (iInf.map_add x y)
          commutes' := fun q ↦ Subtype.ext (iInf.toRatAlgHom.commutes q) }
      have : IsAlgClosure ℚ (AlgebraicClosure K) :=
        { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
      let gInv : algebraicClosure ℚ ℂ →ₐ[ℚ] AlgebraicClosure K :=
        (IsAlgClosure.equiv ℚ (AlgebraicClosure K) (algebraicClosure ℚ ℂ)).symm.toAlgHom
      let eC : AlgebraicClosure K ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
        AlgEquiv.ofBijective mkHom (IsAlgClosure.isAlgebraic.algHom_bijective₂ mkHom gInv).1
      have hconj_mem (z : algebraicClosure ℚ ℂ) : starRingEnd ℂ z.1 ∈ algebraicClosure ℚ ℂ := by
        obtain ⟨P, hPmon, hP⟩ := z.2
        exact ⟨P, hPmon, by
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using
            congrArg (starRingEnd ℂ) hP⟩
      let conjSub : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
        { toFun := fun z ↦ ⟨starRingEnd ℂ z.1, hconj_mem z⟩
          invFun := fun z ↦ ⟨starRingEnd ℂ z.1, hconj_mem z⟩
          left_inv := fun z ↦ Subtype.ext (Complex.conj_conj z.1)
          right_inv := fun z ↦ Subtype.ext (Complex.conj_conj z.1)
          map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1)
          map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
          commutes' := fun _ ↦ Subtype.ext (by simp) }
      let c : Gal(AlgebraicClosure K/K) :=
        { (eC.trans (conjSub.trans eC.symm)).toRingEquiv with
          commutes' := fun r ↦ eC.injective (Subtype.ext (by
            change (eC (eC.symm (conjSub (eC (algebraMap K (AlgebraicClosure K) r)))) : ℂ) =
              iInf (algebraMap K (AlgebraicClosure K) r)
            rw [eC.apply_symm_apply]
            change starRingEnd ℂ (iInf (algebraMap K (AlgebraicClosure K) r)) = _
            rw [← ιF.commutes r, hiInf_F (algebraMap K F r)]
            exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hφK_real) r)) }
      let cAbs : Field.absoluteGaloisGroup K := c
      have hc_sq : cAbs * cAbs = 1 := AlgEquiv.ext fun x ↦ by
        change eC.symm (conjSub (eC (eC.symm (conjSub (eC x))))) = x
        rw [eC.apply_symm_apply, show conjSub (conjSub (eC x)) = eC x from
          Subtype.ext (Complex.conj_conj (eC x).1), eC.symm_apply_apply]
      have hc_char : absCyclotomicZpChar p K cAbs = 1 := by
        have hsq : absCyclotomicZpChar p K cAbs * absCyclotomicZpChar p K cAbs = 1 := by
          rw [← map_mul, hc_sq, map_one]
        have htwo : (2 : ℤ_[p]) * (absCyclotomicZpChar p K cAbs).toAdd = 0 := by
          rw [two_mul]
          simpa [toAdd_mul] using congrArg Multiplicative.toAdd hsq
        exact Multiplicative.toAdd.injective ((mul_eq_zero.mp htwo).resolve_left (by norm_num))
      have hc_mem : c ∈ Kinf.fixingSubgroup :=
        (hKinf c).mpr ((absCyclotomicZpChar_apply p K cAbs).symm.trans hc_char)
      rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
      ext y
      change starRingEnd ℂ (φ y) = φ y
      have hy_fix : c (ιF y) = ιF y := hc_mem ⟨ιF y, y.1.2⟩
      rw [← hiInf_F y, show iInf (ιF y) = (eC (ιF y) : ℂ) from rfl]
      calc starRingEnd ℂ (eC (ιF y) : ℂ)
          = (conjSub (eC (ιF y)) : ℂ) := rfl
        _ = (eC (eC.symm (conjSub (eC (ιF y)))) : ℂ) := by rw [eC.apply_symm_apply]
        _ = (eC (c (ιF y)) : ℂ) := rfl
        _ = (eC (ιF y) : ℂ) := by rw [hy_fix]
    · exact .inr (InfinitePlace.not_isReal_iff_isComplex.mp hv)

/-- **Ramification stabilization in $\mathbb{Z}_p$-extensions of number fields.** In any
$\mathbb{Z}_p$-extension $L / K$ of a number field $K$ unramified outside $p$ and at infinite
places, there exist a layer $e \in \mathbb{N}$ and a nonempty finite set $S$ of primes of
$F = \mathrm{zpLayer}\ p\ K\ L\ e$ above $p$ such that every layer $F_m$ over $F$ is unramified at
infinite places, totally ramified ($e = p^m$) above $S$, and unramified outside $S$. -/
theorem exists_layer_totallyRamified_primesAbove_prime (p : ℕ) [hp : Fact p.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L] [IsZpExtension p K L]
    (hunram : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p K L n))),
      (p : 𝓞 (zpLayer p K L n)) ∉ w.asIdeal → Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces K (zpLayer p K L n)) :
    ∃ (e : ℕ) (S : Finset (HeightOneSpectrum (𝓞 (zpLayer p K L e)))),
      S.Nonempty ∧ (∀ v ∈ S, (p : 𝓞 (zpLayer p K L e)) ∈ v.asIdeal) ∧
      (∀ m : ℕ, IsUnramifiedAtInfinitePlaces (zpLayer p K L e)
        (zpLayer p (zpLayer p K L e) L m)) ∧
      (∀ (m : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p (zpLayer p K L e) L m))),
        w.under (𝓞 (zpLayer p K L e)) ∈ S →
          w.asIdeal.ramificationIdx (𝓞 (zpLayer p K L e)) = p ^ m) ∧
      (∀ (m : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p (zpLayer p K L e) L m))),
        w.under (𝓞 (zpLayer p K L e)) ∉ S →
          Algebra.IsUnramifiedAt (𝓞 (zpLayer p K L e)) w.asIdeal) := by
  classical
  have hspan_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let PK : Finset (HeightOneSpectrum (𝓞 K)) := (Ideal.finite_factors hspan_ne_bot).toFinset
  have hmem_PK : ∀ P : HeightOneSpectrum (𝓞 K), P ∈ PK ↔ (p : 𝓞 K) ∈ P.asIdeal := fun P ↦ by
    rw [Set.Finite.mem_toFinset]
    change P.asIdeal ∣ Ideal.span {(p : 𝓞 K)} ↔ (p : 𝓞 K) ∈ P.asIdeal
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  let RamK (P : HeightOneSpectrum (𝓞 K)) : Prop :=
    ∃ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p K L n))),
      w.asIdeal.LiesOver P.asIdeal ∧ ¬ Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal
  have hex_ram : ∃ P ∈ PK, RamK P := by
    by_contra! hno
    refine not_forall_unramified_zpLayer p K L hinf fun n w ↦ ?_
    by_cases hpw : (p : 𝓞 (zpLayer p K L n)) ∈ w.asIdeal
    · let P : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
      have hpP : (p : 𝓞 K) ∈ P.asIdeal := Ideal.mem_comap.mpr (by simpa using hpw)
      by_contra hw_ram
      exact hno P ((hmem_PK P).mpr hpP) ⟨n, w, Ideal.LiesOver.mk rfl, hw_ram⟩
    · exact hunram n w hpw
  let onset (P : HeightOneSpectrum (𝓞 K)) : ℕ := if h : RamK P then h.choose else 0
  let e : ℕ := PK.sup onset
  let F := zpLayer p K L e
  have hram_at_e : ∀ P ∈ PK, RamK P →
      ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal.LiesOver P.asIdeal →
        ¬ Algebra.IsUnramifiedAt (𝓞 K) v.asIdeal := by
    intro P hP hram v hv_over hv_unram
    obtain ⟨w0, hw0_over, hw0_ram⟩ := hram.choose_spec
    have hn0_eq : hram.choose = onset P := by simp [onset, hram]
    have hle_field : zpLayer p K L hram.choose ≤ F :=
      (zpLayer_le_zpLayer_iff p K L).mpr (hn0_eq ▸ Finset.le_sup (f := onset) hP)
    let : Algebra (zpLayer p K L hram.choose) F :=
      (IntermediateField.inclusion hle_field).toRingHom.toAlgebra
    have : IsScalarTower K (zpLayer p K L hram.choose) F :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower (𝓞 K) (𝓞 (zpLayer p K L hram.choose)) (𝓞 F) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let u0 : Ideal (𝓞 (zpLayer p K L hram.choose)) := v.asIdeal.under _
    have : u0.LiesOver P.asIdeal := ⟨(v.asIdeal.over_def P.asIdeal).trans (by
      rw [Ideal.under_def, Ideal.under_def,
        IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 (zpLayer p K L hram.choose)) (𝓞 F),
        ← Ideal.comap_comap])⟩
    have : Module.Finite (𝓞 K) (𝓞 (zpLayer p K L hram.choose)) :=
      Module.Finite.of_restrictScalars_finite ℤ _ _
    have : IsGaloisGroup Gal(↥(zpLayer p K L hram.choose)/K) (𝓞 K)
        (𝓞 (zpLayer p K L hram.choose)) :=
      IsGaloisGroup.of_isIntegralClosure_tower Gal(↥(zpLayer p K L hram.choose)/K)
        ℤ ℚ K (zpLayer p K L hram.choose) (𝓞 K) (𝓞 (zpLayer p K L hram.choose))
    have : Algebra.IsUnramifiedAt (𝓞 K) v.asIdeal := hv_unram
    have : Algebra.IsUnramifiedAt (𝓞 K) u0 :=
      Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) u0 v.asIdeal
    have : w0.asIdeal.LiesOver P.asIdeal := hw0_over
    exact hw0_ram (Ideal.isUnramifiedAt_of_isUnramifiedAt_of_isGaloisGroup P.asIdeal u0 w0.asIdeal
      Gal(↥(zpLayer p K L hram.choose)/K))
  let Sset : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ∃ P ∈ PK, RamK P ∧ v.asIdeal.LiesOver P.asIdeal}
  have hSset_nonempty : Sset.Nonempty := by
    obtain ⟨P0, hP0_PK, hP0_ram⟩ := hex_ram
    obtain ⟨Q, hQ_prime, hQ_over⟩ := (inferInstance : Nonempty (P0.asIdeal.primesOver (𝓞 F)))
    exact ⟨⟨Q, hQ_prime, Ideal.ne_bot_of_liesOver_of_ne_bot P0.ne_bot Q⟩,
      P0, hP0_PK, hP0_ram, hQ_over⟩
  have hSset_sub_p : ∀ v ∈ Sset, (p : 𝓞 F) ∈ v.asIdeal := by
    rintro v ⟨P, hP_PK, _, hv_over⟩
    simpa using (Ideal.mem_of_liesOver v.asIdeal P.asIdeal (p : 𝓞 K)).mp ((hmem_PK P).mp hP_PK)
  have hSset_finite : Sset.Finite := by
    have hspanF : Ideal.span {(p : 𝓞 F)} ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    refine (Ideal.finite_factors hspanF).subset fun v hv ↦ ?_
    change v.asIdeal ∣ Ideal.span {(p : 𝓞 F)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hSset_sub_p v hv
  let S : Finset (HeightOneSpectrum (𝓞 F)) := hSset_finite.toFinset
  have hS_nonempty : S.Nonempty := hSset_finite.toFinset_nonempty.mpr hSset_nonempty
  have hS_sub_p : ∀ v ∈ S, (p : 𝓞 F) ∈ v.asIdeal := fun v hv ↦
    hSset_sub_p v (hSset_finite.mem_toFinset.mp hv)
  have hinf_shift : ∀ m : ℕ, IsUnramifiedAtInfinitePlaces F (zpLayer p F L m) := fun m ↦ by
    have : IsUnramifiedAtInfinitePlaces K (zpLayer p K L (e + m)) := hinf (e + m)
    have : IsUnramifiedAtInfinitePlaces K (zpLayer p F L m) :=
      (NumberField.isUnramifiedAtInfinitePlaces_iff_of_algEquiv
        (zpLayerShiftEquiv p K L e m)).mpr inferInstance
    exact IsUnramifiedAtInfinitePlaces.top K F (zpLayer p F L m)
  have htot : ∀ (m : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L m))),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ m := fun m w hvS ↦ by
    rcases hSset_finite.mem_toFinset.mp hvS with ⟨P, hP_PK, hP_ram, hv_over_P⟩
    exact (ramificationIdx_and_isUnramifiedAt_zpLayer_shift p e m w).1
      (hram_at_e P hP_PK hP_ram (w.under (𝓞 F)) hv_over_P)
  have hur : ∀ (m : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L m))),
      w.under (𝓞 F) ∉ S → Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := fun m w hv_not_S ↦ by
    refine (ramificationIdx_and_isUnramifiedAt_zpLayer_shift p e m w).2 fun u hu_over ↦ ?_
    by_cases hpu : (p : 𝓞 (zpLayer p K L (e + m))) ∈ u.asIdeal
    · let v : HeightOneSpectrum (𝓞 F) := w.under (𝓞 F)
      let P : HeightOneSpectrum (𝓞 K) := v.under (𝓞 K)
      let hle_e : F ≤ zpLayer p K L (e + m) :=
        (zpLayer_le_zpLayer_iff p K L).mpr (Nat.le_add_right e m)
      let : Algebra F (zpLayer p K L (e + m)) :=
        (IntermediateField.inclusion hle_e).toRingHom.toAlgebra
      have : IsScalarTower K F (zpLayer p K L (e + m)) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : u.asIdeal.LiesOver v.asIdeal := hu_over
      have hv_over_P : v.asIdeal.LiesOver P.asIdeal := Ideal.LiesOver.mk rfl
      have hu_over_P : u.asIdeal.LiesOver P.asIdeal :=
        Ideal.LiesOver.trans u.asIdeal v.asIdeal P.asIdeal
      have hpP : (p : 𝓞 K) ∈ P.asIdeal := by
        rw [u.asIdeal.over_def P.asIdeal]
        exact Ideal.mem_comap.mpr (by simpa using hpu)
      by_contra hu_ram
      exact hv_not_S (hSset_finite.mem_toFinset.mpr
        ⟨P, (hmem_PK P).mpr hpP, ⟨e + m, u, hu_over_P, hu_ram⟩, hv_over_P⟩)
    · exact hunram (e + m) u hpu
  exact ⟨e, S, hS_nonempty, hS_sub_p, hinf_shift, htot, hur⟩

end CyclotomicZpProperties

/-! ### 2. Inverse-Limit Iwasawa Class Module and Asymptotic Growth Theorem -/

section IwasawaClassModule

/-- The inverse-limit Iwasawa $p$-primary class module
$X_{\mathrm{Iw}}(F) = \varprojlim_m \mathrm{Cl}(\mathcal{O}_{F_m})[p^\infty]$ of a
$\mathbb{Z}_p$-extension $L / F$ along relative ideal-class norms, realized as the
$\mathbb{Z}_p\llbracket X \rrbracket$-submodule of norm-compatible sequences in
$\prod_{m \in \mathbb{N}} A_m$. -/
def iwasawaClassModule (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) :
    Submodule ℤ_[p]⟦X⟧ (∀ m : ℕ, zpLayerPClassGroup p F L κ m) where
  carrier := { x | ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n), zpLayerPClassNorm p F L κ hmn (x n) = x m }
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := fun hx hy _ _ hmn ↦ (map_add _ _ _).trans (congrArg₂ (· + ·) (hx hmn) (hy hmn))
  smul_mem' := fun r _ hx _ _ hmn ↦ (map_smul _ r _).trans (congrArg (r • ·) (hx hmn))

/-- Membership in `iwasawaClassModule` is compatibility along all relative $p$-class norms. -/
theorem mem_iwasawaClassModule_iff (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (x : ∀ m : ℕ, zpLayerPClassGroup p F L κ m) :
    x ∈ iwasawaClassModule p F L κ ↔
      ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n), zpLayerPClassNorm p F L κ hmn (x n) = x m := Iff.rfl

/-- Applying a relative $p$-class norm to a coordinate of an element of `iwasawaClassModule`
recovers the lower-layer coordinate. -/
@[simp]
theorem zpLayerPClassNorm_coe_iwasawaClassModule (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (x : iwasawaClassModule p F L κ)
    {m n : ℕ} (hmn : m ≤ n) :
    zpLayerPClassNorm p F L κ hmn (x.1 n) = x.1 m :=
  x.2 hmn

private def iwasawaClassProj (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    iwasawaClassModule p F L κ →ₗ[ℤ_[p]⟦X⟧] zpLayerPClassGroup p F L κ m :=
  (LinearMap.proj m).comp (iwasawaClassModule p F L κ).subtype

private lemma mem_iwasawaClassModule_of_succ (p : ℕ) [Fact p.Prime] (F L : Type*)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p])
    {u : ∀ m : ℕ, zpLayerPClassGroup p F L κ m}
    (hstep : ∀ k : ℕ, zpLayerPClassNorm p F L κ (Nat.le_succ k) (u (k + 1)) = u k) :
    u ∈ iwasawaClassModule p F L κ := by
  intro m n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact zpLayerPClassNorm_self p F L κ m (u m)
  | succ d ih =>
    have hcomp := zpLayerPClassNorm_comp p F L κ (Nat.le_add_right m d) (Nat.le_succ (m + d))
      (u (m + (d + 1)))
    exact hcomp.symm.trans ((congrArg _ (hstep (m + d))).trans (ih (Nat.le_add_right m d)))

private lemma dite_true_eq {α : Type*} [Zero α] {P : Prop} [Decidable P]
    (f : P → α) (hP : P) :
    (if h : P then f h else 0) = f hP := by
  split_ifs
  rfl

private lemma surjective_iwasawaClassProj (p : ℕ) [Fact p.Prime] (F L : Type*)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty) (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces F (zpLayer p F L n))
    (htot : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ n) (m : ℕ) :
    Function.Surjective (iwasawaClassProj p F L κ m) := fun a ↦ by
  let A := zpLayerPClassGroup p F L κ
  have : ∀ k, Finite (A k) := fun k ↦ finite_zpLayerPClassGroup p F L κ k
  let C (N : ℕ) : Set (∀ k : ℕ, A k) :=
    { u | u m = a ∧ ∀ k < N, zpLayerPClassNorm p F L κ (Nat.le_succ k) (u (k + 1)) = u k }
  have hanti : Antitone C := fun _ _ hle _ ⟨h1, h2⟩ ↦ ⟨h1, fun k hk ↦ h2 k (lt_of_lt_of_le hk hle)⟩
  have hne (N : ℕ) : (C N).Nonempty := by
    let M := max m N
    obtain ⟨bM, hbM⟩ := surjective_zpLayerPClassNorm p F L κ hS hinf htot (le_max_left m N) a
    refine ⟨fun k ↦ if h : k ≤ M then zpLayerPClassNorm p F L κ h bM else 0, ?_, ?_⟩
    · dsimp only
      rw [dite_true_eq _ (le_max_left m N)]
      exact hbM
    · intro k hk
      have hk1 : k + 1 ≤ M := Nat.succ_le_of_lt (lt_of_lt_of_le hk (le_max_right m N))
      dsimp only
      rw [dite_true_eq _ hk1, dite_true_eq _ (Nat.le_of_succ_le hk1), zpLayerPClassNorm_comp]
  have hdep (N : ℕ) : ∃ M : ℕ, ∀ u v : ∀ k, A k, (∀ k ≤ M, u k = v k) → (u ∈ C N ↔ v ∈ C N) :=
    ⟨max m N, fun u v huv ↦ and_congr (by rw [huv m (le_max_left m N)])
      (forall₂_congr fun k hk ↦ by
        have hk1 : k + 1 ≤ max m N := Nat.succ_le_of_lt (lt_of_lt_of_le hk (le_max_right m N))
        rw [huv (k + 1) hk1, huv k (Nat.le_of_succ_le hk1)])⟩
  obtain ⟨u, hu⟩ := exists_compat_of_antitone_finite hanti hne hdep
  have hum : u m = a := (Set.mem_iInter.mp hu 0).1
  have hstep (k : ℕ) : zpLayerPClassNorm p F L κ (Nat.le_succ k) (u (k + 1)) = u k :=
    (Set.mem_iInter.mp hu (k + 1)).2 k (Nat.lt_succ_self k)
  exact ⟨⟨u, mem_iwasawaClassModule_of_succ p F L κ hstep⟩, hum⟩

private lemma ker_iwasawaClassProj_eq_nuSeries_smul (p : ℕ) [Fact p.Prime] (F L : Type*)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty) (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces F (zpLayer p F L n))
    (hur : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∉ S → Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (htot : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ n) (m : ℕ) :
    LinearMap.ker (iwasawaClassProj p F L κ m) =
      nuSeries p ℤ_[p] 0 m • LinearMap.ker (iwasawaClassProj p F L κ 0) := by
  let A := zpLayerPClassGroup p F L κ
  let Y := LinearMap.ker (iwasawaClassProj p F L κ 0)
  apply le_antisymm
  · intro x hx
    have : ∀ k, Finite (A k) := fun k ↦ finite_zpLayerPClassGroup p F L κ k
    let C (N : ℕ) : Set (∀ k : ℕ, A k) :=
      { u | u 0 = 0 ∧ (∀ k < N, zpLayerPClassNorm p F L κ (Nat.le_succ k) (u (k + 1)) = u k) ∧
        ∀ k ≤ N, nuSeries p ℤ_[p] 0 m • u k = x.1 k }
    have hanti : Antitone C := fun _ _ hle _ ⟨h0, h1, h2⟩ ↦
      ⟨h0, fun k hk ↦ h1 k (lt_of_lt_of_le hk hle), fun k hk ↦ h2 k (hk.trans hle)⟩
    have hne (N : ℕ) : (C N).Nonempty := by
      let M := max m N
      have hmM : m ≤ M := le_max_left m N
      have hxM_ker : x.1 M ∈ LinearMap.ker (zpLayerPClassNorm p F L κ hmM) := by
        rw [LinearMap.mem_ker, x.2 hmM]
        exact hx
      rw [ker_zpLayerPClassNorm_eq_nuSeries_smul p F L κ hS hinf hur htot hmM,
        Submodule.mem_smul_pointwise_iff_exists] at hxM_ker
      obtain ⟨cM, hcM_ker, hcM_eq⟩ := hxM_ker
      refine ⟨fun k ↦ if h : k ≤ M then zpLayerPClassNorm p F L κ h cM else 0, ?_, ?_, ?_⟩
      · dsimp only
        rw [dite_true_eq _ (Nat.zero_le M)]
        exact hcM_ker
      · intro k hk
        have hk1 : k + 1 ≤ M := Nat.succ_le_of_lt (lt_of_lt_of_le hk (le_max_right m N))
        dsimp only
        rw [dite_true_eq _ hk1, dite_true_eq _ (Nat.le_of_succ_le hk1), zpLayerPClassNorm_comp]
      · intro k hk
        have hkM : k ≤ M := hk.trans (le_max_right m N)
        dsimp only
        rw [dite_true_eq _ hkM, ← map_smul, hcM_eq, x.2 hkM]
    have hdep (N : ℕ) : ∃ M : ℕ, ∀ u v : ∀ k, A k, (∀ k ≤ M, u k = v k) → (u ∈ C N ↔ v ∈ C N) :=
      ⟨N, fun u v huv ↦ and_congr (by rw [huv 0 (Nat.zero_le N)]) (and_congr
        (forall₂_congr fun k hk ↦ by
          rw [huv (k + 1) (Nat.succ_le_of_lt hk), huv k (Nat.le_of_lt hk)])
        (forall₂_congr fun k hk ↦ by rw [huv k hk]))⟩
    obtain ⟨u, hu⟩ := exists_compat_of_antitone_finite hanti hne hdep
    have hstep (k : ℕ) : zpLayerPClassNorm p F L κ (Nat.le_succ k) (u (k + 1)) = u k :=
      (Set.mem_iInter.mp hu (k + 1)).2.1 k (Nat.lt_succ_self k)
    let y : iwasawaClassModule p F L κ := ⟨u, mem_iwasawaClassModule_of_succ p F L κ hstep⟩
    have hyY : y ∈ Y := (Set.mem_iInter.mp hu 0).1
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨y, hyY, Subtype.ext (funext fun k ↦ ?_)⟩
    exact (Set.mem_iInter.mp hu k).2.2 k le_rfl
  · rintro _ hmem
    rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
    rcases hmem with ⟨y, hy, rfl⟩
    change nuSeries p ℤ_[p] 0 m • y.1 m = 0
    have hym : y.1 m ∈ LinearMap.ker (zpLayerPClassNorm p F L κ (Nat.zero_le m)) := by
      rw [LinearMap.mem_ker, y.2 (Nat.zero_le m)]
      exact hy
    have hsmul : nuSeries p ℤ_[p] 0 m • y.1 m ∈
        nuSeries p ℤ_[p] 0 m • LinearMap.ker (zpLayerPClassNorm p F L κ (Nat.zero_le m)) :=
      Submodule.smul_mem_pointwise_smul _ _ _ hym
    rw [← ker_zpLayerPClassNorm_eq_nuSeries_smul p F L κ hS hinf hur htot (le_rfl : m ≤ m),
      LinearMap.mem_ker, zpLayerPClassNorm_self] at hsmul
    exact hsmul

private def quotSMulTopKerEquiv (p : ℕ) [Fact p.Prime] (F L : Type*)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty) (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces F (zpLayer p F L n))
    (hur : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∉ S → Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (htot : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ n) (m : ℕ) :
    QuotSMulTop (nuSeries p ℤ_[p] 0 m) ↥(LinearMap.ker (iwasawaClassProj p F L κ 0)) ≃ₗ[ℤ_[p]⟦X⟧]
      LinearMap.ker (zpLayerPClassNorm p F L κ (Nat.zero_le m)) := by
  let Y := LinearMap.ker (iwasawaClassProj p F L κ 0)
  let fm : ↥Y →ₗ[ℤ_[p]⟦X⟧] LinearMap.ker (zpLayerPClassNorm p F L κ (Nat.zero_le m)) :=
    { toFun := fun y ↦ ⟨y.1.1 m, (y.1.2 (Nat.zero_le m)).trans y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective fm := fun ⟨a, ha⟩ ↦ by
    obtain ⟨x, hxm⟩ := surjective_iwasawaClassProj p F L κ hS hinf htot m a
    have hx0 : x ∈ Y := (x.2 (Nat.zero_le m)).symm.trans ((congrArg _ hxm).trans ha)
    exact ⟨⟨x, hx0⟩, Subtype.ext hxm⟩
  have hker : LinearMap.ker fm = nuSeries p ℤ_[p] 0 m • (⊤ : Submodule ℤ_[p]⟦X⟧ ↥Y) := by
    ext y
    rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.mem_smul_pointwise_iff_exists]
    change y.1 ∈ LinearMap.ker (iwasawaClassProj p F L κ m) ↔ _
    rw [ker_iwasawaClassProj_eq_nuSeries_smul p F L κ hS hinf hur htot m,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, hzY, hzy⟩ ↦ ⟨⟨z, hzY⟩, trivial, Subtype.ext hzy⟩,
      fun ⟨z, _, hzy⟩ ↦ ⟨z.1, z.2, congrArg Subtype.val hzy⟩⟩
  exact Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ fm.quotKerEquivOfSurjective hsurj

/-- **Finiteness, torsion, and finite-layer quotients of the Iwasawa class module** (Washington,
§13.3): when the ramified primes $S \neq \emptyset$ of $F$ are totally ramified in $L / F$ and all
other places are unramified, $X_{\mathrm{Iw}}(F)$ is a finitely generated torsion
$\mathbb{Z}_p\llbracket X \rrbracket$-module with $Y \le X_{\mathrm{Iw}}(F)$ satisfying
$X_{\mathrm{Iw}}(F) / Y \simeq A_0$ and $X_{\mathrm{Iw}}(F) / \nu_{p, 0, m}(X) Y \simeq A_m$. -/
theorem fg_and_isTorsion_iwasawaClassModule (p : ℕ) [Fact p.Prime] (F L : Type*)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty) (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces F (zpLayer p F L n))
    (hur : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∉ S → Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (htot : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ n) :
    Module.Finite ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ) ∧
    Module.IsTorsion ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ) ∧
    ∃ Y : Submodule ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ),
      Nonempty (((iwasawaClassModule p F L κ) ⧸ Y) ≃ₗ[ℤ_[p]⟦X⟧] zpLayerPClassGroup p F L κ 0) ∧
      ∀ m : ℕ, Nonempty
        (((iwasawaClassModule p F L κ) ⧸
            (nuSeries p ℤ_[p] 0 m • Y : Submodule ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ)))
          ≃ₗ[ℤ_[p]⟦X⟧] zpLayerPClassGroup p F L κ m) := by
  let A := zpLayerPClassGroup p F L κ
  obtain ⟨d, hspan_m⟩ := exists_fin_span_zpLayerPClassGroup_eq_top p F L κ hS hinf hur htot
  have hex_compat : ∃ g : Fin d → iwasawaClassModule p F L κ,
      ∀ m : ℕ, Submodule.span ℤ_[p]⟦X⟧ (Set.range fun i : Fin d ↦ (g i).1 m) = ⊤ := by
    have : ∀ m, Finite (A m) := fun m ↦ finite_zpLayerPClassGroup p F L κ m
    let C1 (N : ℕ) : Set (∀ m : ℕ, Fin d → A m) :=
      { u | (∀ m ≤ N, Submodule.span ℤ_[p]⟦X⟧ (Set.range (u m)) = ⊤) ∧
        ∀ m < N, ∀ i : Fin d, zpLayerPClassNorm p F L κ (Nat.le_succ m) (u (m + 1) i) = u m i }
    have hanti1 : Antitone C1 := fun _ _ hle _ ⟨h1, h2⟩ ↦
      ⟨fun m hm ↦ h1 m (hm.trans hle), fun m hm i ↦ h2 m (lt_of_lt_of_le hm hle) i⟩
    have hne1 (N : ℕ) : (C1 N).Nonempty := by
      obtain ⟨fN, hfN⟩ := hspan_m N
      refine ⟨fun m i ↦ if h : m ≤ N then zpLayerPClassNorm p F L κ h (fN i) else 0, ?_, ?_⟩
      · intro m hm
        have hfun : (fun i : Fin d ↦ if h : m ≤ N then zpLayerPClassNorm p F L κ h (fN i) else 0) =
            (zpLayerPClassNorm p F L κ hm) ∘ fN := funext fun i ↦ dite_true_eq _ hm
        dsimp only
        rw [hfun, Set.range_comp, ← LinearMap.map_span, hfN, Submodule.map_top,
          LinearMap.range_eq_top]
        exact surjective_zpLayerPClassNorm p F L κ hS hinf htot hm
      · intro m hm i
        have hm1 : m + 1 ≤ N := Nat.succ_le_of_lt hm
        dsimp only
        rw [dite_true_eq _ hm1, dite_true_eq _ (Nat.le_of_succ_le hm1), zpLayerPClassNorm_comp]
    have hdep1 (N : ℕ) : ∃ M : ℕ, ∀ u v : ∀ m, Fin d → A m,
        (∀ m ≤ M, u m = v m) → (u ∈ C1 N ↔ v ∈ C1 N) :=
      ⟨N, fun u v huv ↦ by
        dsimp only [C1]
        exact and_congr
          (forall₂_congr fun m hm ↦ by rw [huv m hm])
          (forall₂_congr fun m hm ↦ forall_congr' fun i ↦ by
            rw [huv (m + 1) (Nat.succ_le_of_lt hm), huv m (Nat.le_of_lt hm)])⟩
    obtain ⟨u, hu⟩ := exists_compat_of_antitone_finite hanti1 hne1 hdep1
    have hstep (i : Fin d) (m : ℕ) :
        zpLayerPClassNorm p F L κ (Nat.le_succ m) (u (m + 1) i) = u m i :=
      (Set.mem_iInter.mp hu (m + 1)).2 m (Nat.lt_succ_self m) i
    exact ⟨fun i ↦ ⟨fun m ↦ u m i, mem_iwasawaClassModule_of_succ p F L κ (hstep i)⟩,
      fun m ↦ (Set.mem_iInter.mp hu m).1 m le_rfl⟩
  obtain ⟨g_gen, hg_span⟩ := hex_compat
  have hfg : Module.Finite ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ) := by
    classical
    refine ⟨⟨Finset.univ.image g_gen, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    intro x _
    let C2 (N : ℕ) : Set (Fin d → ℕ → ℤ_[p]) :=
      { c | ∀ m ≤ N, (∑ i : Fin d, PowerSeries.mk (c i) • (g_gen i).1 m) = x.1 m }
    have hcl2 (N : ℕ) : IsClosed (C2 N) := by
      have heq : C2 N = ⋂ m, ⋂ (_ : m ≤ N),
          { c : Fin d → ℕ → ℤ_[p] |
            (∑ i : Fin d, PowerSeries.mk (c i) • (g_gen i).1 m) = x.1 m } :=
        Set.ext fun c ↦ by simp [C2]
      rw [heq]
      exact isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
        isClosed_sum_mk_smul_eq p F L κ m (fun i ↦ (g_gen i).1 m) (x.1 m)
    have hanti2 : Antitone C2 := fun _ _ hle _ hc m hm ↦ hc m (hm.trans hle)
    have hne2 (N : ℕ) : (C2 N).Nonempty := by
      have hxN : x.1 N ∈ Submodule.span ℤ_[p]⟦X⟧ (Set.range fun i : Fin d ↦ (g_gen i).1 N) :=
        (hg_span N) ▸ Submodule.mem_top
      obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]⟦X⟧).mp hxN
      refine ⟨fun i n ↦ PowerSeries.coeff n (f i), fun m hm ↦ ?_⟩
      have hmk (i : Fin d) : PowerSeries.mk (fun n ↦ PowerSeries.coeff n (f i)) = f i :=
        PowerSeries.ext fun n ↦ PowerSeries.coeff_mk n _
      simp only [hmk]
      rw [← x.2 hm, ← hf, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, (g_gen i).2 hm]
    obtain ⟨c, hc⟩ := nonempty_iInter_of_antitone_isClosed hcl2 hanti2 hne2
    refine (Submodule.mem_span_range_iff_exists_fun ℤ_[p]⟦X⟧).mpr ⟨fun i ↦ PowerSeries.mk (c i),
      Subtype.ext (funext fun m ↦ by simpa using (Set.mem_iInter.mp hc m) m le_rfl)⟩
  have : Module.Finite ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ) := hfg
  let Y : Submodule ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ) :=
    LinearMap.ker (iwasawaClassProj p F L κ 0)
  have : Module.Finite ℤ_[p]⟦X⟧ ↥Y := ⟨(Submodule.fg_top Y).mpr (IsNoetherian.noetherian Y)⟩
  have hfin_Y1 : Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 1) ↥Y) := by
    have : Finite (A 1) := finite_zpLayerPClassGroup p F L κ 1
    exact Finite.of_equiv _ (quotSMulTopKerEquiv p F L κ hS hinf hur htot 1).symm.toEquiv
  have hY_tors : Module.IsTorsion ℤ_[p]⟦X⟧ ↥Y :=
    isTorsion_of_finite_quotSMulTop_nuSeries_one p hfin_Y1
  have hX_tors : Module.IsTorsion ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ) := by
    have : Finite (A 0) := finite_zpLayerPClassGroup p F L κ 0
    let c0 : ℕ := Nat.card (A 0)
    have hc0_pos : 0 < c0 := Nat.card_pos
    have hc0_nzd : PowerSeries.C (c0 : ℤ_[p]) ∈ nonZeroDivisors ℤ_[p]⟦X⟧ :=
      mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ PowerSeries.C_injective).mpr
        (Nat.cast_ne_zero.mpr hc0_pos.ne'))
    intro x
    have hxY : PowerSeries.C (c0 : ℤ_[p]) • x ∈ Y := by
      change PowerSeries.C (c0 : ℤ_[p]) • x.1 0 = 0
      rw [map_natCast, Nat.cast_smul_eq_nsmul]
      exact card_nsmul_eq_zero'
    obtain ⟨a1, ha1⟩ := @hY_tors ⟨PowerSeries.C (c0 : ℤ_[p]) • x, hxY⟩
    refine ⟨a1 * ⟨PowerSeries.C (c0 : ℤ_[p]), hc0_nzd⟩, ?_⟩
    rw [mul_smul]
    exact congrArg Subtype.val ha1
  refine ⟨hfg, hX_tors, Y,
    ⟨(iwasawaClassProj p F L κ 0).quotKerEquivOfSurjective
      (surjective_iwasawaClassProj p F L κ hS hinf htot 0)⟩, fun m ↦ ?_⟩
  have hkerm := ker_iwasawaClassProj_eq_nuSeries_smul p F L κ hS hinf hur htot m
  exact ⟨Submodule.quotEquivOfEq _ _ hkerm.symm ≪≫ₗ
    (iwasawaClassProj p F L κ m).quotKerEquivOfSurjective
      (surjective_iwasawaClassProj p F L κ hS hinf htot m)⟩

private lemma exists_padicValNat_classNumber_zpLayer_and_mu_zero (p : ℕ) [hp : Fact p.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L] [IsZpExtension p K L]
    (hunram : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p K L n))),
      (p : 𝓞 (zpLayer p K L n)) ∉ w.asIdeal → Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces K (zpLayer p K L n)) :
    ∃ (e mu lam n₀ : ℕ) (nu : ℤ), e ≤ n₀ ∧
      (∀ n : ℕ, n₀ ≤ n →
        (padicValNat p (NumberField.classNumber (zpLayer p K L n)) : ℤ) =
          (mu : ℤ) * (p : ℤ) ^ (n - e) + (lam : ℤ) * (n : ℤ) + nu) ∧
      ((∃ C : ℕ, ∀ n : ℕ,
        padicValNat p (Nat.card {c : ClassGroup (𝓞 (zpLayer p K L n)) // c ^ p = 1}) ≤
          C * n + C) → mu = 0) := by
  obtain ⟨e, S, hS, _, hinf_F, htot_F, hur_F⟩ :=
    exists_layer_totallyRamified_primesAbove_prime p K L hunram hinf
  let F := zpLayer p K L e
  obtain ⟨κ⟩ := IsZpExtension.nonempty_galoisEquiv (p := p) (K := F) (L := L)
  obtain ⟨hfgX, hX_tors, _⟩ := fg_and_isTorsion_iwasawaClassModule p F L κ hS hinf_F hur_F htot_F
  have : Module.Finite ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ) := hfgX
  let Y : Submodule ℤ_[p]⟦X⟧ (iwasawaClassModule p F L κ) :=
    LinearMap.ker (iwasawaClassProj p F L κ 0)
  have : Module.Finite ℤ_[p]⟦X⟧ ↥Y := ⟨(Submodule.fg_top Y).mpr (IsNoetherian.noetherian Y)⟩
  have hY_tors : Module.IsTorsion ℤ_[p]⟦X⟧ ↥Y := fun y ↦ by
    obtain ⟨s, hs⟩ := @hX_tors y.1
    exact ⟨s, Subtype.ext hs⟩
  have hY_fin (m : ℕ) : Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 m) ↥Y) := by
    have : Finite (zpLayerPClassGroup p F L κ m) := finite_zpLayerPClassGroup p F L κ m
    exact Finite.of_equiv _ (quotSMulTopKerEquiv p F L κ hS hinf_F hur_F htot_F m).symm.toEquiv
  have hA_card (m : ℕ) : Nat.card (zpLayerPClassGroup p F L κ m) =
      Nat.card (zpLayerPClassGroup p F L κ 0) *
        Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 0 m) ↥Y) := by
    have : Finite (zpLayerPClassGroup p F L κ m) := finite_zpLayerPClassGroup p F L κ m
    let Nm0 := zpLayerPClassNorm p F L κ (Nat.zero_le m)
    have hsurj0 := surjective_zpLayerPClassNorm p F L κ hS hinf_F htot_F (Nat.zero_le m)
    have hlag := (AddSubgroup.index_mul_card (LinearMap.ker Nm0).toAddSubgroup).symm
    rw [AddSubgroup.index_eq_card] at hlag
    have heqQ : Nat.card (zpLayerPClassGroup p F L κ m ⧸ (LinearMap.ker Nm0).toAddSubgroup) =
        Nat.card (zpLayerPClassGroup p F L κ 0) :=
      Nat.card_congr (Nm0.quotKerEquivOfSurjective hsurj0).toEquiv
    have heqK : Nat.card ↥(LinearMap.ker Nm0).toAddSubgroup =
        Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 0 m) ↥Y) :=
      Nat.card_congr (quotSMulTopKerEquiv p F L κ hS hinf_F hur_F htot_F m).symm.toEquiv
    exact hlag.trans (congrArg₂ (· * ·) heqQ heqK)
  obtain ⟨⟨M0, hY_card_eq⟩, hmu_crit⟩ :=
    exists_natCard_quotSMulTop_nuSeries_zero_and_mu_zero p hY_tors hY_fin
  let mu : ℕ := TauCeti.Iwasawa.muInvariant ℤ_[p] ↥Y
  let lam : ℕ := TauCeti.Iwasawa.lambdaInvariant ℤ_[p] ↥Y
  let n0 : ℕ := e + M0
  let C_A0 : ℕ := Nat.card (zpLayerPClassGroup p F L κ 0)
  let C_YM0 : ℕ := Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 0 M0) ↥Y)
  have hCA0_pos : 0 < C_A0 :=
    @Nat.card_pos _ inferInstance (finite_zpLayerPClassGroup p F L κ 0)
  have hCYM0_pos : 0 < C_YM0 := @Nat.card_pos _ inferInstance (hY_fin M0)
  have hval_pow (k : ℕ) : padicValNat p (p ^ k) = k :=
    (@Nat.padicValNat_def p (p ^ k)).trans (@Nat.multiplicity_prime_pow p hp k)
  let nu : ℤ := (padicValNat p (C_A0 * C_YM0) : ℤ) -
    (mu : ℤ) * (p : ℤ) ^ M0 - (lam : ℤ) * (n0 : ℤ)
  refine ⟨e, mu, lam, n0, nu, Nat.le_add_right e M0, fun n hn ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · let m : ℕ := n - e
    have hm_ge : M0 ≤ m := by omega
    have hn_eq : e + m = n := Nat.add_sub_of_le ((Nat.le_add_right e M0).trans hn)
    have hcls : NumberField.classNumber (zpLayer p K L n) =
        NumberField.classNumber (zpLayer p F L m) := by
      rw [← hn_eq]
      exact (RingEquiv.classNumber_eq (zpLayerShiftEquiv p K L e m).toRingEquiv).symm
    have hcard_Am := hA_card m
    rw [natCard_zpLayerPClassGroup, hY_card_eq m hm_ge, ← mul_assoc] at hcard_Am
    have hval_p : padicValNat p (NumberField.classNumber (zpLayer p F L m)) =
        padicValNat p (C_A0 * C_YM0 * p ^ (mu * (p ^ m - p ^ M0) + lam * (m - M0))) := by
      rw [← hcard_Am]
      exact (hval_pow _).symm
    rw [hcls, hval_p, mul_comm (C_A0 * C_YM0), Nat.padicValNat_def,
      multiplicity_base_pow_mul hp.out.one_lt (Nat.mul_pos hCA0_pos hCYM0_pos).ne',
      ← Nat.padicValNat_def]
    have hp_le : p ^ M0 ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hm_ge
    have hm_sub : m - M0 = n - n0 := by omega
    rw [hm_sub]
    push_cast [hp_le, hn]
    dsimp only [nu, m]
    ring
  · by_contra hmu_ne
    obtain ⟨c1, _, hc1_bound⟩ := hmu_crit hmu_ne
    have hbound_m : ∀ m : ℕ, p ^ m - 1 ≤ c1 + C * (e + m) + C := by
      intro m
      have : Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 m) ↥Y) := hY_fin m
      let eK := quotSMulTopKerEquiv p F L κ hS hinf_F hur_F htot_F m
      let fK : QuotSMulTop (nuSeries p ℤ_[p] 0 m) ↥Y →+ zpLayerPClassGroup p F L κ m :=
        (LinearMap.ker _).subtype.toAddMonoidHom.comp eK.toLinearMap.toAddMonoidHom
      let eShiftC := (zpLayerShiftEquiv p K L e m).toRingEquiv.classGroupEquiv
      let ι_tors : {y : QuotSMulTop (nuSeries p ℤ_[p] 0 m) ↥Y // p • y = 0} →
          {c : ClassGroup (𝓞 (zpLayer p K L (e + m))) // c ^ p = 1} :=
        fun y ↦ ⟨eShiftC (Additive.toMul ((eK y.1).1).toClass).1, by
          rw [← map_pow]
          have hy0 : p • (eK y.1).1 = 0 :=
            (map_nsmul fK p y.1).symm.trans ((congrArg fK y.2).trans fK.map_zero')
          have htc : ((p • (eK y.1).1).toClass) = p • ((eK y.1).1).toClass := by
            let hhom : AddMonoidHom (zpLayerPClassGroup p F L κ m)
                (Additive (pPrimaryClassSubgroup p (zpLayer p F L m))) :=
              { toFun := zpLayerPClassGroup.toClass
                map_zero' := zpLayerPClassGroup.toClass_zero p F L κ m
                map_add' := zpLayerPClassGroup.toClass_add p F L κ m }
            exact map_nsmul hhom _ _
          have hpow1 : (Additive.toMul ((eK y.1).1).toClass).1 ^ p = 1 := by
            change ((Additive.toMul ((eK y.1).1).toClass) ^ p).1 = 1
            rw [← toMul_nsmul, ← htc, hy0, zpLayerPClassGroup.toClass_zero p F L κ m, toMul_zero,
              Subgroup.coe_one]
          rw [hpow1, map_one]⟩
      have hι_inj : Function.Injective ι_tors := fun y1 y2 h12 ↦
        Subtype.ext (eK.injective (Subtype.ext (zpLayerPClassGroup.ext
          (Additive.toMul.injective (Subtype.ext (eShiftC.injective (congrArg Subtype.val h12)))))))
      let Pn : Subgroup (ClassGroup (𝓞 (zpLayer p K L (e + m)))) :=
        { carrier := {c | c ^ p = 1}
          one_mem' := one_pow p
          mul_mem' := fun {a b} (ha : a ^ p = 1) (hb : b ^ p = 1) ↦ by
            change (a * b) ^ p = 1
            rw [mul_pow, ha, hb, one_mul]
          inv_mem' := fun {a} (ha : a ^ p = 1) ↦ by
            change a⁻¹ ^ p = 1
            rw [inv_pow, ha, inv_one] }
      have hPn_p : IsPGroup p Pn := fun c ↦
        ⟨1, Subtype.ext ((pow_one p).symm ▸ (c.2 : c.1 ^ p = 1))⟩
      obtain ⟨rk, hrk⟩ := IsPGroup.iff_card.mp hPn_p
      have hrk_val : rk = padicValNat p (Nat.card Pn) := by rw [hrk, hval_pow]
      have hPn_le : Nat.card {c : ClassGroup (𝓞 (zpLayer p K L (e + m))) // c ^ p = 1} ≤
          p ^ (C * (e + m) + C) := by
        change Nat.card Pn ≤ p ^ (C * (e + m) + C)
        rw [hrk, hrk_val]
        exact Nat.pow_le_pow_right hp.out.pos (hC (e + m))
      have hc1_pow : c1 ≤ p ^ c1 := (Nat.lt_pow_self hp.out.one_lt).le
      have htot_pow : p ^ (p ^ m - 1) ≤ p ^ (c1 + C * (e + m) + C) := by
        calc p ^ (p ^ m - 1)
            ≤ c1 * Nat.card {y : QuotSMulTop (nuSeries p ℤ_[p] 0 m) ↥Y // p • y = 0} :=
              hc1_bound m
          _ ≤ c1 * p ^ (C * (e + m) + C) :=
              Nat.mul_le_mul_left c1 ((Nat.card_le_card_of_injective ι_tors hι_inj).trans hPn_le)
          _ ≤ p ^ c1 * p ^ (C * (e + m) + C) := Nat.mul_le_mul_right _ hc1_pow
          _ = p ^ (c1 + C * (e + m) + C) := by rw [← pow_add, add_assoc]
      exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp htot_pow
    let B0 : ℕ := c1 + C * e + C
    let k0 : ℕ := C + B0 + 2
    let m_big : ℕ := k0 + k0 + k0
    have hk0 : k0 + 1 ≤ 2 ^ k0 := Nat.succ_le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
    have h2m : (k0 + 1) * (k0 + 1) * (k0 + 1) ≤ 2 ^ m_big := by
      dsimp only [m_big]
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul hk0 hk0) hk0
    have hpm : 2 ^ m_big ≤ p ^ m_big := Nat.pow_le_pow_left hp.out.two_le m_big
    have h3 : 3 * ((k0 + 1) * (k0 + 1)) ≤ (k0 + 1) * (k0 + 1) * (k0 + 1) :=
      (Nat.mul_le_mul_right ((k0 + 1) * (k0 + 1)) (by omega : 3 ≤ k0 + 1)).trans_eq
        (mul_assoc _ _ _).symm
    have hlin : c1 + C * (e + m_big) + C = B0 + C * m_big := by
      dsimp only [B0]
      ring
    have hineq1 : p ^ m_big ≤ B0 + C * m_big + 1 :=
      Nat.le_add_of_sub_le (hlin ▸ hbound_m m_big)
    have hm_def : m_big = 3 * k0 := by omega
    have hk0_ge : C + B0 + 2 ≤ k0 := le_rfl
    have hquad : B0 + C * m_big + 2 ≤ 3 * ((k0 + 1) * (k0 + 1)) := by
      rw [hm_def]
      nlinarith
    exact absurd (hquad.trans (h3.trans (h2m.trans (hpm.trans hineq1)))) (by omega)

/-- **Iwasawa's asymptotic class-number growth theorem** (Washington, Theorem 13.13): for every
number field $K$ and prime $p$, there exist $e \le n_0$ and $\mu, \lambda \in \mathbb{N}$,
$\nu \in \mathbb{Z}$ with $v_p(h(K_{n, p})) = \mu p^{n - e} + \lambda n + \nu$ for $n \ge n_0$. -/
theorem exists_padicValNat_classNumber_cyclotomicZpLayer_formula (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K]
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1) :
    ∃ (e mu lam n₀ : ℕ) (nu : ℤ), e ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (padicValNat p (NumberField.classNumber (zpLayer p K Kinf n)) : ℤ) =
        (mu : ℤ) * (p : ℤ) ^ (n - e) + (lam : ℤ) * (n : ℤ) + nu := by
  obtain ⟨e, mu, lam, n₀, nu, he, hform, _⟩ :=
    exists_padicValNat_classNumber_zpLayer_and_mu_zero p K Kinf
      (isUnramifiedAway_prime_cyclotomicZpLayer p hKinf)
      (isUnramifiedAtInfinitePlaces_cyclotomicZpLayer p hKinf)
  exact ⟨e, mu, lam, n₀, nu, he, hform⟩

/-- **Subexponential $p$-torsion rank implies $\mu = 0$**: if
$v_p(\lvert \mathrm{Cl}(\mathcal{O}_{K_{n, p}})[p] \rvert) \le C n + C$ for all $n \in \mathbb{N}$,
then $\mu = 0$ and $v_p(h(K_{n, p})) = \lambda n + \nu$ for all $n \ge n_0$. -/
theorem cyclotomic_mu_zero_of_subexponential_p_torsion (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K]
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1)
    {C : ℕ} (hC : ∀ n : ℕ,
      padicValNat p (Nat.card {c : ClassGroup (𝓞 (zpLayer p K Kinf n)) // c ^ p = 1}) ≤
        C * n + C) :
    ∃ (lam : ℕ) (nu : ℤ) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n →
      (padicValNat p (NumberField.classNumber (zpLayer p K Kinf n)) : ℤ) =
        (lam : ℤ) * (n : ℤ) + nu := by
  obtain ⟨_, mu, lam, n₀, nu, _, hform, hmu0⟩ :=
    exists_padicValNat_classNumber_zpLayer_and_mu_zero p K Kinf
      (isUnramifiedAway_prime_cyclotomicZpLayer p hKinf)
      (isUnramifiedAtInfinitePlaces_cyclotomicZpLayer p hKinf)
  have h0 : mu = 0 := hmu0 ⟨C, hC⟩
  exact ⟨lam, nu, n₀, fun n hn ↦ by simpa [h0] using hform n hn⟩

end IwasawaClassModule

/-! ### 3. Universal Class-Number Divisibility and Cyclotomic Layer Functoriality -/

section DescentAndFunctoriality

private lemma finrank_mul_finrank_of_field (F K A : Type*) [Field F] [Field K] [Field A]
    [Algebra F K] [Algebra K A] [Algebra F A] [IsScalarTower F K A] :
    Module.finrank F K * Module.finrank K A = Module.finrank F A :=
  Module.finrank_mul_finrank F K A

private lemma classNumber_dvd_mul_finrank_type_zero (F0 E0 : Type) [Field F0] [NumberField F0]
    [Field E0] [NumberField E0] [Algebra F0 E0] :
    NumberField.classNumber F0 ∣ NumberField.classNumber E0 * Module.finrank F0 E0 := by
  let H := hilbertClassField F0
  have : IsUnramifiedAtInfinitePlaces F0 H := isUnramifiedAtInfinitePlaces_hilbertClassField F0
  obtain ⟨M, _, _, _, _, hinfM, j, hj, _, hurM⟩ :=
    exists_unramified_abelian_compositum (E1 := F0) (E2 := E0) (L1 := H)
      (isUnramifiedAt_hilbertClassField F0)
  let : Algebra F0 M := ((algebraMap E0 M).comp (algebraMap F0 E0)).toAlgebra
  have : IsScalarTower F0 E0 M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra H M := j.toAlgebra
  have : IsScalarTower F0 H M := IsScalarTower.of_algebraMap_eq fun x ↦ (hj x).symm
  let ιM : M →ₐ[E0] SeparableClosure E0 := IsSepClosed.lift
  let HE0 := hilbertClassField E0
  have hle_HE0 : ιM.fieldRange ≤ HE0 :=
    (fieldRange_le_hilbertClassField_iff ιM).mpr ⟨hurM, hinfM⟩
  let : Algebra ιM.fieldRange HE0 :=
    (IntermediateField.inclusion hle_HE0).toRingHom.toAlgebra
  have : IsScalarTower E0 ιM.fieldRange HE0 :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hdvd_M_E0 : Module.finrank E0 M ∣ NumberField.classNumber E0 := by
    rw [ιM.equivFieldRange.toLinearEquiv.finrank_eq, ← finrank_hilbertClassField E0,
      ← finrank_mul_finrank_of_field E0 ιM.fieldRange HE0]
    exact dvd_mul_right _ _
  have hdvd_H_M : NumberField.classNumber F0 ∣ Module.finrank F0 M := by
    rw [← finrank_hilbertClassField F0, ← finrank_mul_finrank_of_field F0 H M]
    exact dvd_mul_right _ _
  rw [← finrank_mul_finrank_of_field F0 E0 M] at hdvd_H_M
  exact hdvd_H_M.trans (mul_comm (Module.finrank F0 E0) (Module.finrank E0 M) ▸
    Nat.mul_dvd_mul_right hdvd_M_E0 (Module.finrank F0 E0))

/-- **Universal class-number divisibility along finite extensions of number fields**: for any
finite extension $F' \to E'$ of number fields, $h(F') \mid h(E') \cdot [E' : F']$. -/
theorem classNumber_dvd_mul_finrank (F' E' : Type*) [Field F'] [NumberField F']
    [Field E'] [NumberField E'] [Algebra F' E'] :
    NumberField.classNumber F' ∣ NumberField.classNumber E' * Module.finrank F' E' := by
  have : Algebra.IsAlgebraic ℚ E' := inferInstance
  let jE : E' →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let jF : F' →ₐ[ℚ] AlgebraicClosure ℚ := jE.comp (IsScalarTower.toAlgHom ℚ F' E')
  have hle : jF.fieldRange ≤ jE.fieldRange := fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨algebraMap F' E' x, rfl⟩
  let F0 : Type := ↥jF.fieldRange
  let E0 : Type := ↥jE.fieldRange
  let : Algebra F0 E0 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let eF : F' ≃ₐ[ℚ] F0 := jF.equivFieldRange
  let eE : E' ≃ₐ[ℚ] E0 := jE.equivFieldRange
  have : FiniteDimensional ℚ F0 := Module.Finite.equiv eF.toLinearEquiv
  have : FiniteDimensional ℚ E0 := Module.Finite.equiv eE.toLinearEquiv
  have : NumberField F0 := ⟨⟩
  have : NumberField E0 := ⟨⟩
  have hcomp : (algebraMap F0 E0).comp eF.toRingEquiv.toRingHom =
      eE.toRingEquiv.toRingHom.comp (algebraMap F' E') := RingHom.ext fun _ ↦ rfl
  rw [RingEquiv.classNumber_eq eF.toRingEquiv, RingEquiv.classNumber_eq eE.toRingEquiv,
    Algebra.finrank_eq_of_equiv_equiv eF.toRingEquiv eE.toRingEquiv hcomp]
  exact classNumber_dvd_mul_finrank_type_zero F0 E0

/-- **Functoriality of cyclotomic $\mathbb{Z}_p$-layers along $\mathbb{Q}$-algebra homomorphisms**:
every $f : K \to E$ lifts at layer $n$ to $\varphi : K_{n, p} \to E_{n, p}$ with
$[E_{n, p} : K_{n, p}] = [E : K]$ and $h(K_{n, p}) \mid h(E_{n, p}) \cdot [E : K]$. -/
theorem nonempty_algHom_cyclotomicZpLayer_of_algHom (p : ℕ) [Fact p.Prime]
    {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] (f : K →ₐ[ℚ] E)
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1)
    {Einf : IntermediateField E (AlgebraicClosure E)} [IsZpExtension p E Einf]
    (hEinf : ∀ σ : Gal(AlgebraicClosure E/E),
      σ ∈ Einf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p E σ)).2 = 1)
    (n : ℕ) :
    ∃ φ : zpLayer p K Kinf n →ₐ[ℚ] zpLayer p E Einf n,
      (let _ : Algebra (zpLayer p K Kinf n) (zpLayer p E Einf n) := φ.toRingHom.toAlgebra
       Module.finrank (zpLayer p K Kinf n) (zpLayer p E Einf n) =
         (let _ : Algebra K E := f.toRingHom.toAlgebra
          Module.finrank K E)) ∧
      NumberField.classNumber (zpLayer p K Kinf n) ∣
        NumberField.classNumber (zpLayer p E Einf n) *
          (let _ : Algebra K E := f.toRingHom.toAlgebra
           Module.finrank K E) := by
  let : Algebra K E := f.toRingHom.toAlgebra
  have : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun q ↦ (f.commutes q).symm
  have : Algebra.IsAlgebraic K (AlgebraicClosure K) := inferInstance
  let jAlg : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := jAlg.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure E) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (jAlg.commutes k).symm
  obtain ⟨mK, hrangeK, hfixK⟩ := exists_level_fixingSubgroup_map_zpLayer p hKinf
  obtain ⟨mE, hrangeE, hfixE⟩ := exists_level_fixingSubgroup_map_zpLayer p hEinf
  have hchar_eq (g : Field.absoluteGaloisGroup E) :
      absCyclotomicZpChar p K (Field.absoluteGaloisGroup.mapOfAlgebra K E g) =
        absCyclotomicZpChar p E g := by
    rw [absCyclotomicZpChar_apply, absCyclotomicZpChar_apply,
      localCyclotomicCharacter_mapOfAlgebra p K E g]
  have hm_le : mK ≤ mE := (padicIntClosedLevel_le_iff p).mp fun x hx ↦ by
    obtain ⟨g, rfl⟩ := (SetLike.ext_iff.mp hrangeE x).mpr hx
    exact (SetLike.ext_iff.mp hrangeK _).mp
      (hchar_eq g ▸ ⟨Field.absoluteGaloisGroup.mapOfAlgebra K E g, rfl⟩)
  let Kn_map := (zpLayer p K Kinf n).map Kinf.val
  let En_map := (zpLayer p E Einf n).map Einf.val
  have hmap_in_En : ∀ x ∈ Kn_map, jAlg x ∈ En_map := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup En_map, IntermediateField.mem_fixedField_iff]
    intro g hg
    let gAbs : Field.absoluteGaloisGroup E := g
    have hg_le : absCyclotomicZpChar p E gAbs ∈ (padicIntLevel p (mK + n)).toSubgroup := by
      have hg_level := (hfixE n g).mp hg
      change absCyclotomicZpChar p E gAbs ∈ padicIntLevel p (mE + n) at hg_level
      change absCyclotomicZpChar p E gAbs ∈ padicIntLevel p (mK + n)
      rw [mem_padicIntLevel_iff] at hg_level ⊢
      exact (pow_dvd_pow (p : ℤ_[p]) (Nat.add_le_add_right hm_le n)).trans hg_level
    have hmap_fix : (Field.absoluteGaloisGroup.mapOfAlgebra K E gAbs : Gal(AlgebraicClosure K/K)) ∈
        Kn_map.fixingSubgroup :=
      (hfixK n _).mpr ((hchar_eq gAbs).symm ▸ hg_le)
    exact (absoluteGaloisGroup_mapOfAlgebra_commutes K E gAbs x).symm.trans
      (congrArg jAlg (hmap_fix ⟨x, hx⟩))
  let eKn : zpLayer p K Kinf n ≃ₐ[K] Kn_map := (zpLayer p K Kinf n).equivMap Kinf.val
  let eEn : zpLayer p E Einf n ≃ₐ[E] En_map := (zpLayer p E Einf n).equivMap Einf.val
  let mid : Kn_map →+* En_map :=
    { toFun := fun x ↦ ⟨jAlg x.1, hmap_in_En x.1 x.2⟩
      map_one' := Subtype.ext jAlg.map_one
      map_mul' := fun x y ↦ Subtype.ext (jAlg.map_mul x.1 y.1)
      map_zero' := Subtype.ext jAlg.map_zero
      map_add' := fun x y ↦ Subtype.ext (jAlg.map_add x.1 y.1) }
  let φ : zpLayer p K Kinf n →ₐ[ℚ] zpLayer p E Einf n :=
    (eEn.symm.toRingHom.comp (mid.comp eKn.toRingHom)).toRatAlgHom
  let : Algebra (zpLayer p K Kinf n) (zpLayer p E Einf n) := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ (zpLayer p K Kinf n) (zpLayer p E Einf n) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (φ.commutes q).symm
  have hdeg_eq : Module.finrank (zpLayer p K Kinf n) (zpLayer p E Einf n) =
      Module.finrank K E := by
    have h1 := finrank_mul_finrank_of_field ℚ (zpLayer p K Kinf n) (zpLayer p E Einf n)
    have h2 := finrank_mul_finrank_of_field ℚ E (zpLayer p E Einf n)
    have h3 := finrank_mul_finrank_of_field ℚ K (zpLayer p K Kinf n)
    have h4 := finrank_mul_finrank_of_field ℚ K E
    rw [finrank_zpLayer] at h2 h3
    refine Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := zpLayer p K Kinf n)) ?_
    calc Module.finrank ℚ (zpLayer p K Kinf n) *
          Module.finrank (zpLayer p K Kinf n) (zpLayer p E Einf n)
        = Module.finrank ℚ (zpLayer p E Einf n) := h1
      _ = (Module.finrank ℚ K * Module.finrank K E) * p ^ n := by rw [← h2, ← h4]
      _ = (Module.finrank ℚ K * p ^ n) * Module.finrank K E := by ring
      _ = Module.finrank ℚ (zpLayer p K Kinf n) * Module.finrank K E := by rw [h3]
  exact ⟨φ, hdeg_eq,
    hdeg_eq ▸ classNumber_dvd_mul_finrank (zpLayer p K Kinf n) (zpLayer p E Einf n)⟩

private lemma nonempty_cyclotomicZpLayer_shift_aux (p : ℕ) [Fact p.Prime]
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1)
    (r : ℕ) (hdeg_F : Module.finrank K F = p ^ r) (ιF : F →ₐ[K] AlgebraicClosure K)
    (hιF : ∀ y : F, ιF y ∈ (zpLayer p K Kinf r).map Kinf.val)
    (hsurj_F : ∀ x ∈ (zpLayer p K Kinf r).map Kinf.val, ∃ y : F, ιF y = x)
    {Finf : IntermediateField F (AlgebraicClosure F)} [IsZpExtension p F Finf]
    (hFinf : ∀ σ : Gal(AlgebraicClosure F/F),
      σ ∈ Finf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p F σ)).2 = 1)
    (n : ℕ) :
    Nonempty (zpLayer p F Finf n ≃ₐ[ℚ] zpLayer p K Kinf (r + n)) := by
  let : Algebra F (AlgebraicClosure K) := ιF.toRingHom.toAlgebra
  have : IsScalarTower ℚ F (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (ιF.toRatAlgHom.commutes q).symm
  have : IsScalarTower K F (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (ιF.commutes k).symm
  have : IsAlgClosure F (AlgebraicClosure K) :=
    { isAlgClosed := inferInstance, isAlgebraic := Algebra.IsAlgebraic.tower_top (K := K) F }
  let eAlg : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure F :=
    IsAlgClosure.equiv F (AlgebraicClosure K) (AlgebraicClosure F)
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure F) := eAlg.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure K) (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun y ↦ (eAlg.commutes y).symm
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun k ↦
      (IsScalarTower.algebraMap_apply K F (AlgebraicClosure F) k).trans
        ((eAlg.commutes (algebraMap K F k)).symm.trans
          (congrArg eAlg (IsScalarTower.algebraMap_apply K F (AlgebraicClosure K) k).symm))
  obtain ⟨mK, hrangeK, hfixK⟩ := exists_level_fixingSubgroup_map_zpLayer p hKinf
  obtain ⟨mF, hrangeF, hfixF⟩ := exists_level_fixingSubgroup_map_zpLayer p hFinf
  have hchar_eq (g : Field.absoluteGaloisGroup F) :
      absCyclotomicZpChar p K (Field.absoluteGaloisGroup.mapOfAlgebra K F g) =
        absCyclotomicZpChar p F g := by
    rw [absCyclotomicZpChar_apply, absCyclotomicZpChar_apply,
      localCyclotomicCharacter_mapOfAlgebra p K F g]
  have hmF_eq : mF = mK + r := by
    apply le_antisymm
    · rw [← padicIntClosedLevel_le_iff p]
      intro x hx
      have hsub : (padicIntClosedLevel p (mK + r)).toSubgroup ≤ (absCyclotomicZpChar p K).range :=
        hrangeK ▸ (padicIntClosedLevel_le_iff p).mpr (Nat.le_add_right mK r)
      obtain ⟨σ, rfl⟩ := hsub hx
      let σK : Gal(AlgebraicClosure K/K) := σ
      have hσ_fix : σK ∈ ((zpLayer p K Kinf r).map Kinf.val).fixingSubgroup :=
        (hfixK r σK).mpr ((mem_padicIntLevel_iff p (mK + r)).mpr
          ((mem_padicIntClosedLevel_iff p).mp hx))
      let σF : Field.absoluteGaloisGroup F :=
        { toRingEquiv := eAlg.symm.toRingEquiv.trans (σK.toRingEquiv.trans eAlg.toRingEquiv)
          commutes' := fun y ↦ by
            change eAlg (σK (eAlg.symm (algebraMap F (AlgebraicClosure F) y))) = _
            rw [← eAlg.commutes y, eAlg.symm_apply_apply]
            exact congrArg eAlg (hσ_fix ⟨ιF y, hιF y⟩) }
      have hmap_σ : Field.absoluteGaloisGroup.mapOfAlgebra K F σF = σ :=
        AlgEquiv.ext fun z ↦ eAlg.injective (by
          refine (absoluteGaloisGroup_mapOfAlgebra_commutes K F σF z).trans ?_
          change eAlg (σK (eAlg.symm (eAlg z))) = eAlg (σK z)
          rw [eAlg.symm_apply_apply])
      exact (SetLike.ext_iff.mp hrangeF _).mp (hmap_σ ▸ (hchar_eq σF).symm ▸ ⟨σF, rfl⟩)
    · rw [← padicIntClosedLevel_le_iff p]
      intro x hx
      obtain ⟨g, rfl⟩ := (SetLike.ext_iff.mp hrangeF x).mpr hx
      let gF : Gal(AlgebraicClosure F/F) := g
      let gK : Gal(AlgebraicClosure K/K) := Field.absoluteGaloisGroup.mapOfAlgebra K F g
      have hg_fix : gK ∈ ((zpLayer p K Kinf r).map Kinf.val).fixingSubgroup :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun z hz ↦ by
          obtain ⟨y, rfl⟩ := hsurj_F z hz
          apply eAlg.injective
          refine (absoluteGaloisGroup_mapOfAlgebra_commutes K F g (ιF y)).trans ?_
          exact (congrArg gF (eAlg.commutes y)).trans
            ((gF.commutes y).trans (eAlg.commutes y).symm)
      exact (mem_padicIntClosedLevel_iff p).mpr
        ((mem_padicIntLevel_iff p (mK + r)).mp (hchar_eq g ▸ (hfixK r gK).mp hg_fix))
  let Krn_map := (zpLayer p K Kinf (r + n)).map Kinf.val
  let Fn_map := (zpLayer p F Finf n).map Finf.val
  have hmap_in : ∀ x ∈ Krn_map, eAlg x ∈ Fn_map := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup Fn_map, IntermediateField.mem_fixedField_iff]
    intro g hg
    let gAbs : Field.absoluteGaloisGroup F := g
    have hg_lvl : absCyclotomicZpChar p F gAbs ∈ (padicIntLevel p (mK + (r + n))).toSubgroup :=
      ((congrArg (· + n) hmF_eq).trans (Nat.add_assoc mK r n)) ▸ (hfixF n g).mp hg
    have hmap_fix :
        (Field.absoluteGaloisGroup.mapOfAlgebra K F gAbs : Gal(AlgebraicClosure K/K)) ∈
          Krn_map.fixingSubgroup :=
      (hfixK (r + n) _).mpr ((hchar_eq gAbs).symm ▸ hg_lvl)
    exact (absoluteGaloisGroup_mapOfAlgebra_commutes K F gAbs x).symm.trans
      (congrArg eAlg (hmap_fix ⟨x, hx⟩))
  let eKrn : zpLayer p K Kinf (r + n) ≃ₐ[K] Krn_map :=
    (zpLayer p K Kinf (r + n)).equivMap Kinf.val
  let eFn : zpLayer p F Finf n ≃ₐ[F] Fn_map := (zpLayer p F Finf n).equivMap Finf.val
  let mid : Krn_map →+* Fn_map :=
    { toFun := fun x ↦ ⟨eAlg x.1, hmap_in x.1 x.2⟩
      map_one' := Subtype.ext eAlg.map_one
      map_mul' := fun x y ↦ Subtype.ext (eAlg.map_mul x.1 y.1)
      map_zero' := Subtype.ext eAlg.map_zero
      map_add' := fun x y ↦ Subtype.ext (eAlg.map_add x.1 y.1) }
  let ψ : zpLayer p K Kinf (r + n) →ₐ[ℚ] zpLayer p F Finf n :=
    (eFn.symm.toRingHom.comp (mid.comp eKrn.toRingHom)).toRatAlgHom
  have hdeg_eq : Module.finrank ℚ (zpLayer p K Kinf (r + n)) =
      Module.finrank ℚ (zpLayer p F Finf n) := by
    rw [← finrank_mul_finrank_of_field ℚ K (zpLayer p K Kinf (r + n)),
      ← finrank_mul_finrank_of_field ℚ F (zpLayer p F Finf n),
      ← finrank_mul_finrank_of_field ℚ K F,
      finrank_zpLayer, finrank_zpLayer, hdeg_F, mul_assoc, ← pow_add]
  have hsurj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ.toLinearMap) hdeg_eq).mp
      ψ.injective
  exact ⟨(AlgEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩).symm⟩

/-- **Shifted-layer transitivity for cyclotomic $\mathbb{Z}_p$-towers**: the $n$-th cyclotomic
$\mathbb{Z}_p$-layer of $K_{r, p}$ is $\mathbb{Q}$-algebra isomorphic to $K_{r + n, p}$. -/
def cyclotomicZpLayerShiftEquiv (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1) (r : ℕ)
    {Finf : IntermediateField (zpLayer p K Kinf r) (AlgebraicClosure (zpLayer p K Kinf r))}
    [IsZpExtension p (zpLayer p K Kinf r) Finf]
    (hFinf : ∀ σ : Gal(AlgebraicClosure (zpLayer p K Kinf r)/zpLayer p K Kinf r),
      σ ∈ Finf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p
          (localCyclotomicCharacter p (zpLayer p K Kinf r) σ)).2 = 1) (n : ℕ) :
    zpLayer p (zpLayer p K Kinf r) Finf n ≃ₐ[ℚ] zpLayer p K Kinf (r + n) :=
  (nonempty_cyclotomicZpLayer_shift_aux p hKinf r (finrank_zpLayer p K Kinf r)
    (Kinf.val.comp (zpLayer p K Kinf r).val) (fun y ↦ ⟨y.1, y.2, rfl⟩)
    (fun _ hx ↦ Exists.elim hx fun y hy ↦ ⟨⟨y, hy.1⟩, hy.2⟩) hFinf n).some

private lemma totient_mul_prime_pow_of_dvd {p m : ℕ} (_hp : p.Prime) (hpm : p ∣ m) (n : ℕ) :
    Nat.totient (m * p ^ n) = Nat.totient m * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (m * p ^ n) p,
      Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left hpm (p ^ n)), ih,
      mul_comm p, mul_assoc]

private lemma nonempty_cyclotomicZpLayer_cyclotomicField_aux (p : ℕ) [hp : Fact p.Prime]
    {d N0 : ℕ} (hd : d ≠ 0) (hpd : ¬ p ∣ d) (hN0 : N0 = d * (if p = 2 then 4 else p))
    {K : Type} [Field K] [NumberField K] [NeZero N0] [IsCyclotomicExtension {N0} ℚ K]
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1) (n : ℕ) :
    Nonempty (zpLayer p K Kinf n ≃ₐ[ℚ] CyclotomicField (N0 * p ^ n) ℚ) := by
  let q0 : ℕ := if p = 2 then 4 else p
  have hq0_pow : q0 = p ^ padicUnitsDepth p := by
    dsimp only [q0]
    split_ifs with h2
    · subst h2
      simp
    · rw [padicUnitsDepth_of_ne_two h2, pow_one]
  have hpq0 : p ∣ q0 := hq0_pow ▸ dvd_pow_self p (padicUnitsDepth_pos p).ne'
  have hq0_ne : q0 ≠ 0 := hq0_pow ▸ pow_ne_zero _ hp.out.ne_zero
  let Nn : ℕ := N0 * p ^ n
  have hNn_ne : Nn ≠ 0 := mul_ne_zero (NeZero.ne N0) (pow_ne_zero n hp.out.ne_zero)
  have _ : NeZero Nn := ⟨hNn_ne⟩
  let ζ0 : K := IsCyclotomicExtension.zeta N0 ℚ K
  have hζ0 : IsPrimitiveRoot ζ0 N0 := IsCyclotomicExtension.zeta_spec N0 ℚ K
  have hpn_pos : 0 < p ^ n := pow_pos hp.out.pos n
  have hdeg_poly : (Polynomial.X ^ p ^ n -
      Polynomial.C (algebraMap K (AlgebraicClosure K) ζ0)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hpn_pos]
    exact_mod_cast hpn_pos.ne'
  obtain ⟨η, hη_root⟩ := IsAlgClosed.exists_root _ hdeg_poly
  have hη_pow : η ^ p ^ n = algebraMap K (AlgebraicClosure K) ζ0 :=
    sub_eq_zero.mp (by simpa using hη_root)
  have hη_prim : IsPrimitiveRoot η Nn :=
    (show d * q0 * p ^ n = Nn by
      dsimp only [Nn, q0]
      rw [hN0]) ▸
      isPrimitiveRoot_of_pow_prime_pow hd hpq0 hq0_ne
        (hN0 ▸ hζ0.map_of_injective (algebraMap K (AlgebraicClosure K)).injective) hη_pow
  have hη_in_Kinf : η ∈ Kinf := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup Kinf, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    let σ' : Field.absoluteGaloisGroup K := σ
    have h2 : (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ')).2 = 1 :=
      (hKinf σ).mp hσ
    let u : ℤ_[p]ˣ := localCyclotomicCharacter p K σ'
    have h1 : (padicIntUnitsEquivZModUnitsProd p u).1 = 1 := by
      rw [padicIntUnitsEquivZModUnitsProd_apply_fst]
      apply Units.ext
      rw [PadicInt.coe_unitsToZModPow_apply, Units.val_one]
      dsimp only [u]
      rw [localCyclotomicCharacter_apply, cyclotomicCharacter.toZModPow]
      have htriv : modularCyclotomicCharacter (AlgebraicClosure K)
          (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K)
            (p ^ padicUnitsDepth p)) σ.toRingEquiv = 1 := by
        ext
        symm
        apply modularCyclotomicCharacter.unique
        intro t ht
        have : Fact (1 < p ^ padicUnitsDepth p) :=
          ⟨one_lt_pow₀ hp.out.one_lt (padicUnitsDepth_pos p).ne'⟩
        rw [Units.val_one, ZMod.val_one, pow_one]
        let ζq0 : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) (ζ0 ^ d)
        have hζq0_prim : IsPrimitiveRoot ζq0 (p ^ padicUnitsDepth p) := by
          have hpow_prim : IsPrimitiveRoot (ζ0 ^ d) q0 := by
            have hdiv := (hN0 ▸ hζ0).pow_of_dvd hd (dvd_mul_right d q0)
            rwa [Nat.mul_div_cancel_left q0 (Nat.pos_of_ne_zero hd)] at hdiv
          exact hq0_pow ▸ hpow_prim.map_of_injective (algebraMap K (AlgebraicClosure K)).injective
        have hne_q : NeZero (p ^ padicUnitsDepth p) := ⟨hq0_pow ▸ hq0_ne⟩
        obtain ⟨i, _, hi⟩ := (hζq0_prim.isUnit_unit hne_q.out).eq_pow_of_mem_rootsOfUnity ht
        rw [show (t : AlgebraicClosure K) = ζq0 ^ i by simpa using congrArg Units.val hi.symm,
          map_pow, show σ.toRingEquiv ζq0 = ζq0 from σ.commutes (ζ0 ^ d)]
      rw [htriv, Units.val_one]
    have hu_eq_one : u = 1 := (padicIntUnitsEquivZModUnitsProd p).injective
      ((Prod.ext h1 h2).trans (map_one _).symm)
    let kDepth : ℕ := padicUnitsDepth p + n
    let Q : ℕ := q0 * p ^ n
    have hq0_pn : Q = p ^ kDepth := (congrArg (· * p ^ n) hq0_pow).trans (pow_add p _ n).symm
    have hηd_pow : (η ^ d) ^ p ^ kDepth = 1 := by
      dsimp only [Nn] at hη_prim
      rw [← hq0_pn, ← pow_mul, show d * Q = N0 * p ^ n by rw [hN0, mul_assoc]]
      exact hη_prim.pow_eq_one
    have hσ_ηd : σ (η ^ d) = η ^ d := by
      have htoZMod : ((u : ℤ_[p]).toZModPow kDepth) = 1 := by
        rw [hu_eq_one, Units.val_one, map_one]
      dsimp only [u] at htoZMod
      rw [localCyclotomicCharacter_apply, cyclotomicCharacter.toZModPow] at htoZMod
      have hmod1 : modularCyclotomicCharacter (AlgebraicClosure K)
          (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) (p ^ kDepth))
          σ.toRingEquiv = 1 := Units.ext (htoZMod.trans Units.val_one.symm)
      have : Fact (1 < p ^ kDepth) :=
        ⟨one_lt_pow₀ hp.out.one_lt (Nat.add_pos_left (padicUnitsDepth_pos p) n).ne'⟩
      have : NeZero (p ^ kDepth) := ⟨pow_ne_zero kDepth hp.out.ne_zero⟩
      have hspec := modularCyclotomicCharacter.spec (AlgebraicClosure K)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) (p ^ kDepth))
        σ.toRingEquiv (rootsOfUnity.mkOfPowEq (η ^ d) hηd_pow).2
      rwa [hmod1, Units.val_one, ZMod.val_one, pow_one] at hspec
    have hσ_ηq : σ (η ^ Q) = η ^ Q := by
      dsimp only [Q]
      rw [mul_comm q0 (p ^ n), pow_mul, hη_pow, ← map_pow]
      exact σ.commutes (ζ0 ^ q0)
    have hcop : Nat.Coprime d Q := hq0_pn ▸ (hp.out.coprime_iff_not_dvd.mpr hpd).symm.pow_right _
    let ηu : (AlgebraicClosure K)ˣ := Units.mk0 η (hη_prim.ne_zero hNn_ne)
    let σu : (AlgebraicClosure K)ˣ ≃* (AlgebraicClosure K)ˣ :=
      Units.mapEquiv σ.toRingEquiv.toMulEquiv
    have hfix_d : σu (ηu ^ (d : ℤ)) = ηu ^ (d : ℤ) := Units.ext (by simpa [ηu, σu] using hσ_ηd)
    have hfix_q : σu (ηu ^ (Q : ℤ)) = ηu ^ (Q : ℤ) := Units.ext (by simpa [ηu, σu] using hσ_ηq)
    have hbez := Nat.gcd_eq_gcd_ab d Q
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hηu1 : ηu = (ηu ^ (d : ℤ)) ^ Nat.gcdA d Q * (ηu ^ (Q : ℤ)) ^ Nat.gcdB d Q := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]
    have hfix_u : σu ηu = ηu := by
      calc σu ηu
          = σu ((ηu ^ (d : ℤ)) ^ Nat.gcdA d Q * (ηu ^ (Q : ℤ)) ^ Nat.gcdB d Q) := congrArg σu hηu1
        _ = (σu (ηu ^ (d : ℤ))) ^ Nat.gcdA d Q * (σu (ηu ^ (Q : ℤ))) ^ Nat.gcdB d Q :=
              (map_mul σu _ _).trans (congrArg₂ (· * ·)
                (map_zpow σu (ηu ^ (d : ℤ)) _) (map_zpow σu (ηu ^ (Q : ℤ)) _))
        _ = ηu := by rw [hfix_d, hfix_q, ← hηu1]
    exact congrArg Units.val hfix_u
  let ηK : Kinf := ⟨η, hη_in_Kinf⟩
  let EK : IntermediateField K Kinf := IntermediateField.adjoin K {ηK}
  let Erat : IntermediateField ℚ (AlgebraicClosure K) := IntermediateField.adjoin ℚ {η}
  have _ : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  have _ : IsCyclotomicExtension {Nn} ℚ Erat :=
    hη_prim.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hEK_map_eq : (EK.map Kinf.val).restrictScalars ℚ = Erat := by
    apply le_antisymm
    · intro x hx
      change x ∈ EK.map Kinf.val at hx
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hx
      refine IntermediateField.adjoin_induction K (motive := fun y _ ↦ y ∈ Erat)
        (fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸
          IntermediateField.mem_adjoin_simple_self ℚ η)
        (fun k ↦ by
          have hle_alg : (⊤ : Subalgebra ℚ K) ≤
              Erat.toSubalgebra.comap (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)) := by
            rw [← IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ0, Algebra.adjoin_le_iff,
              Set.singleton_subset_iff]
            change IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K) ζ0 ∈ Erat
            rw [IsScalarTower.toAlgHom_apply, ← hη_pow]
            exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ η) (p ^ n)
          exact hle_alg Algebra.mem_top)
        (fun _ _ _ _ ha hb ↦ add_mem ha hb)
        (fun _ _ ha ↦ inv_mem ha)
        (fun _ _ _ _ ha hb ↦ mul_mem ha hb)
        hx
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨ηK, IntermediateField.mem_adjoin_simple_self K ηK, rfl⟩
  let eEK_Erat : EK ≃ₐ[ℚ] Erat :=
    ((EK.equivMap Kinf.val).restrictScalars ℚ).trans (IntermediateField.equivOfEq hEK_map_eq)
  have hEK_Q_deg : Module.finrank ℚ EK = Nat.totient N0 * p ^ n := by
    rw [eEK_Erat.toLinearEquiv.finrank_eq, IsCyclotomicExtension.Rat.finrank Nn Erat]
    exact totient_mul_prime_pow_of_dvd hp.out (hN0 ▸ dvd_mul_of_dvd_right hpq0 d) n
  have _ : FiniteDimensional ℚ EK := Module.finite_of_finrank_pos
    (hEK_Q_deg ▸ Nat.mul_pos (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N0))) hpn_pos)
  have _ : FiniteDimensional K EK := FiniteDimensional.right ℚ K EK
  have hEK_K_deg : Module.finrank K EK = p ^ n := by
    have hmul := finrank_mul_finrank_of_field ℚ K EK
    rw [IsCyclotomicExtension.Rat.finrank N0 K, hEK_Q_deg] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N0))) hmul
  have hEK_ne_top : EK ≠ ⊤ := (finiteDimensional_iff_ne_top p K Kinf EK).mp inferInstance
  obtain ⟨k, hk, _⟩ := (eq_top_or_existsUnique_eq_zpLayer p K Kinf EK).resolve_left hEK_ne_top
  have hk_eq : k = n := Nat.pow_right_injective hp.out.one_lt
    ((show Module.finrank K EK = p ^ k by rw [hk, finrank_zpLayer]).symm.trans hEK_K_deg)
  have hzp_eq : zpLayer p K Kinf n = EK := (hk.trans (congrArg (zpLayer p K Kinf) hk_eq)).symm
  let e1 : zpLayer p K Kinf n ≃ₐ[ℚ] EK := (IntermediateField.equivOfEq hzp_eq).restrictScalars ℚ
  have _ : IsCyclotomicExtension {Nn} ℚ (CyclotomicField Nn ℚ) :=
    CyclotomicField.isCyclotomicExtension Nn ℚ
  exact ⟨e1.trans
    (eEK_Erat.trans (IsCyclotomicExtension.algEquiv {Nn} ℚ Erat (CyclotomicField Nn ℚ)))⟩

/-- **Identification of the $n$-th cyclotomic $\mathbb{Z}_p$-layer of $\mathbb{Q}(\zeta_{d q_0})$.**
For $d \neq 0$ with $p \nmid d$ and $q_0 = \text{if } p = 2 \text{ then } 4 \text{ else } p$, the
$n$-th cyclotomic $\mathbb{Z}_p$-layer of $\mathbb{Q}(\zeta_{d q_0})$ is $\mathbb{Q}$-algebra
isomorphic to $\mathbb{Q}(\zeta_{d q_0 p^n})$. -/
def cyclotomicZpLayerCyclotomicFieldEquiv (p : ℕ) [hp : Fact p.Prime]
    {d : ℕ} (hd : d ≠ 0) (hpd : ¬ p ∣ d)
    {Kinf : IntermediateField (CyclotomicField (d * (if p = 2 then 4 else p)) ℚ)
      (AlgebraicClosure (CyclotomicField (d * (if p = 2 then 4 else p)) ℚ))}
    [IsZpExtension p (CyclotomicField (d * (if p = 2 then 4 else p)) ℚ) Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure (CyclotomicField (d * (if p = 2 then 4 else p)) ℚ)/
        CyclotomicField (d * (if p = 2 then 4 else p)) ℚ),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p
          (CyclotomicField (d * (if p = 2 then 4 else p)) ℚ) σ)).2 = 1) (n : ℕ) :
    zpLayer p (CyclotomicField (d * (if p = 2 then 4 else p)) ℚ) Kinf n ≃ₐ[ℚ]
      CyclotomicField (d * (if p = 2 then 4 else p) * p ^ n) ℚ := by
  have hq0_ne : (if p = 2 then 4 else p) ≠ 0 :=
    if h2 : p = 2 then by simp [h2] else by simp [h2, hp.out.ne_zero]
  have _ : NeZero (d * (if p = 2 then 4 else p)) := ⟨mul_ne_zero hd hq0_ne⟩
  have _ : IsCyclotomicExtension {d * (if p = 2 then 4 else p)} ℚ
      (CyclotomicField (d * (if p = 2 then 4 else p)) ℚ) :=
    CyclotomicField.isCyclotomicExtension _ ℚ
  exact (nonempty_cyclotomicZpLayer_cyclotomicField_aux p hd hpd rfl hKinf n).some

/-- **Universe-polymorphic `RingEquiv` invariance of cyclotomic $\mathbb{Z}_p$-layers.** Any ring
isomorphism $e : K \simeq+* K'$ of number fields induces $K_{n, p} \simeq+* K'_{n, p}$ at every
layer $n \in \mathbb{N}$ (preserving class numbers via `RingEquiv.classNumber_eq`). -/
def ringEquivCyclotomicZpLayer (p : ℕ) [Fact p.Prime]
    {K : Type*} {K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] (e : K ≃+* K')
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1)
    {K'inf : IntermediateField K' (AlgebraicClosure K')} [IsZpExtension p K' K'inf]
    (hK'inf : ∀ σ : Gal(AlgebraicClosure K'/K'),
      σ ∈ K'inf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K' σ)).2 = 1) (n : ℕ) :
    zpLayer p K Kinf n ≃+* zpLayer p K' K'inf n := by
  let eAlg : K ≃ₐ[ℚ] K' := { e with commutes' := fun q ↦ e.toRingHom.map_rat_algebraMap q }
  let φ : zpLayer p K Kinf n →ₐ[ℚ] zpLayer p K' K'inf n :=
    (nonempty_algHom_cyclotomicZpLayer_of_algHom p eAlg.toAlgHom hKinf hK'inf n).choose
  have hdeg_eq : Module.finrank ℚ (zpLayer p K Kinf n) =
      Module.finrank ℚ (zpLayer p K' K'inf n) := by
    rw [← finrank_mul_finrank_of_field ℚ K (zpLayer p K Kinf n),
      ← finrank_mul_finrank_of_field ℚ K' (zpLayer p K' K'inf n),
      finrank_zpLayer, finrank_zpLayer, eAlg.toLinearEquiv.finrank_eq]
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) hdeg_eq).mp
      φ.injective
  exact (AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩).toRingEquiv

end DescentAndFunctoriality

end PaperLib.NumberTheory.Iwasawa
