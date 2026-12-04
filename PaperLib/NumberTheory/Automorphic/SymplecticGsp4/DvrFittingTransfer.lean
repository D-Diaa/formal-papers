/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SpinorHeckeFree
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CyclotomicTorsionCongruence
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DVR Colengths, Polynomial Left-Multiplication Determinants, and Subdirect Hecke Transfer

Establishes discrete-valuation-ring colength formulas, Smith normal form determinant colength
identities, Kronecker polynomial left-multiplication determinant bounds, and Dedekind-to-DVR
subdirect congruence colength transfer for spinor Hecke algebras under standard Lean axioms.

## Main definitions

* `heckeAugIdeal`: augmentation kernel ideal $I_\lambda = \ker(\lambda \colon \mathbb{T} \to
  \mathcal{O})$.
* `hidaCongruenceIdeal`: Wiles--Hida congruence ideal $\eta_\lambda =
  \lambda(\mathrm{Ann}_{\mathbb{T}}(I_\lambda)) \subseteq \mathcal{O}$.
* `DvrSpinorHeckeCarrier`: local DVR factor carrier over $\mathcal{O}$ attached to a
  `SpinorPacketFamily`.
* `IsAdmissibleDvrSpinorHecke`, `IsSubdirectSpinorHecke`: injective subdirect DVR cuspidal
  embedding and Dedekind-DVR congruence compatibility predicates.

## Main results

* `hidaCongruenceIdeal_eq_map`, `hidaCongruenceIdeal_ne_bot_of_isReduced`: characterizes
  `hidaCongruenceIdeal lam` as the image under `lam` of `(heckeAugIdeal lam).annihilator` and
  proves its nonvanishing and finite colength over any DVR when `𝕋` is reduced and finite free.
* `module_length_le_of_algebra`, `dvr_length_quot_maximalIdeal`,
  `dvr_length_quot_maximalIdeal_pow`, `dvr_ideal_le_iff_length_quot_ge`: scalar-restriction
  length monotonicity and exact colength formulas over discrete valuation rings.
* `length_quot_span_det_leftMulMatrix_eq`: Smith normal form determinant colength formula
  equating $\mathrm{length}_{\mathcal{O}}(\mathcal{O} / (\det(m_s)))$ with
  $\mathrm{length}_{\mathcal{O}}(S / (s))$.
* `dedekind_to_localDvr_transfer`: local ramification colength bound and Dedekind prime-power
  transfer.
* `isSubdirectSpinorHecke_of_dvrFitting`: Wedderburn--Cayley--Hamilton DVR subdirect colength
  transfer converting `IsAdmissibleDvrSpinorHecke` into `IsSubdirectSpinorHecke`.

## References

* D. G. Northcott, *Finite Free Resolutions*, Cambridge University Press, 1976, Chapter 3.
* H. Hida, *Galois representations into $\mathrm{GL}_2(\mathbb{Z}_p\llbracket X\rrbracket)$
  attached to ordinary cusp forms*, *Invent. Math.* **85** (1986), 545–613.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapters I–II.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer

open CyclotomicTorsionCongruence IsDedekindDomain IsDiscreteValuationRing Matrix NumberField
open Polynomial SpinorHeckeFree
open scoped BigOperators NumberField

/-! ### 1. Augmentation Ideal, Hida Congruence Ideal, and Subdirect DVR Carriers -/

/-- Augmentation kernel ideal $I_\lambda = \ker(\lambda : \mathbb{T} \to \mathcal{O})$. -/
@[expose]
def heckeAugIdeal {𝒪 𝕋 : Type*} [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋] (lam : 𝕋 →ₐ[𝒪] 𝒪) :
    Ideal 𝕋 :=
  RingHom.ker lam.toRingHom

/-- Wiles--Hida congruence ideal $\eta_\lambda = \lambda(\mathrm{Ann}_{\mathbb{T}}(I_\lambda))
\subseteq \mathcal{O}$. -/
@[expose]
def hidaCongruenceIdeal {𝒪 𝕋 : Type*} [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
    (lam : 𝕋 →ₐ[𝒪] 𝒪) : Ideal 𝒪 :=
  Ideal.map lam.toRingHom (heckeAugIdeal lam).annihilator

/-- Characterization of `hidaCongruenceIdeal lam` as the image under `lam` of the annihilator of
`heckeAugIdeal lam`. -/
@[simp]
theorem hidaCongruenceIdeal_eq_map {𝒪 𝕋 : Type*} [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
    (lam : 𝕋 →ₐ[𝒪] 𝒪) :
    hidaCongruenceIdeal lam = Ideal.map lam.toRingHom (heckeAugIdeal lam).annihilator :=
  rfl

/-- Local ring factor carrier over `𝒪` attached to a `SpinorPacketFamily` for subdirect cuspidal
Hecke projections. -/
structure DvrSpinorHeckeCarrier.{u} (𝒪 : Type u) [CommRing 𝒪] (F : SpinorPacketFamily) where
  /-- Local discrete valuation ring $S_i$ receiving packet $i$. -/
  localDvr : Fin F.numPkts → Type u
  /-- Commutative ring structure on $S_i$. -/
  [commRingLocal : ∀ i, CommRing (localDvr i)]
  /-- Scalar `𝒪`-algebra structure on $S_i$. -/
  [algebraLocal : ∀ i, Algebra 𝒪 (localDvr i)]
  /-- Global height-one prime $\mathfrak{p}_i \mid \ell$ of $\mathcal{O}_{K_i}$. -/
  globalPrime : (i : Fin F.numPkts) → HeightOneSpectrum (𝓞 (F.coeffField i))
  /-- Ring homomorphism $\mathcal{O}_{K_i} \to S_i$ compatible with $\mathfrak{p}_i$. -/
  intToLocal : (i : Fin F.numPkts) → (𝓞 (F.coeffField i) →+* localDvr i)

attribute [instance] DvrSpinorHeckeCarrier.commRingLocal DvrSpinorHeckeCarrier.algebraLocal

/-- Admissible injective subdirect DVR embedding of the cuspidal quotient $\mathbb{T} /
\mathrm{Ann}_{\mathbb{T}}(I_\lambda)$ into $\prod_i S_i$. -/
@[expose]
def IsAdmissibleDvrSpinorHecke {𝒪 𝕋 : Type*} [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
    (ℓ : ℕ) (lam : 𝕋 →ₐ[𝒪] 𝒪) (F : SpinorPacketFamily) (D : DvrSpinorHeckeCarrier 𝒪 F) : Prop :=
  ∃ (hDom : ∀ i, IsDomain (D.localDvr i))
    (hDvr : ∀ i, IsDiscreteValuationRing (D.localDvr i))
    (_ : ∀ i, Module.Finite 𝒪 (D.localDvr i))
    (_ : ∀ i, Module.Free 𝒪 (D.localDvr i)),
    let _ := hDom
    let _ := hDvr
    (∀ i : Fin F.numPkts, FiniteDimensional ℚ (F.coeffField i)) ∧
    (∀ i : Fin F.numPkts, (ℓ : 𝓞 (F.coeffField i)) ∈ (D.globalPrime i).asIdeal) ∧
    (∀ i : Fin F.numPkts,
      Module.finrank 𝒪 (D.localDvr i) ≤ Module.finrank ℚ (F.coeffField i) ∧
      (D.globalPrime i).asIdeal =
        (IsLocalRing.maximalIdeal (D.localDvr i)).comap (D.intToLocal i)) ∧
    ∃ (ιCusp : (𝕋 ⧸ (heckeAugIdeal lam).annihilator) →ₐ[𝒪] ∀ i : Fin F.numPkts, D.localDvr i)
      (heckeOp : ℕ → 𝕋),
      Function.Injective ιCusp ∧
      (∀ (i : Fin F.numPkts) (q : ℕ),
        ιCusp (Ideal.Quotient.mk (heckeAugIdeal lam).annihilator (heckeOp q)) i =
          D.intToLocal i (F.spinorTrace i q)) ∧
      ∀ {q : ℕ}, q.Prime → ¬ (q ∣ 2 * F.pktLevel) →
        ∀ i : Fin F.numPkts,
          ∃ ζ₁ ζ₂ : (𝓞 (F.coeffField i))ˣ, IsOfFinOrder ζ₁ ∧ IsOfFinOrder ζ₂ ∧
            ιCusp (Ideal.Quotient.mk (heckeAugIdeal lam).annihilator
                (algebraMap 𝒪 𝕋 (lam (heckeOp q)))) i =
              D.intToLocal i
                (((q : 𝓞 (F.coeffField i)) ^ (2 * F.weightParam + 2) *
                    (ζ₁ : 𝓞 (F.coeffField i)) * (ζ₂ : 𝓞 (F.coeffField i)) +
                  (q : 𝓞 (F.coeffField i)) ^ (2 * F.weightParam + 1) *
                    (ζ₂ : 𝓞 (F.coeffField i)) +
                  (q : 𝓞 (F.coeffField i)) * (ζ₁ : 𝓞 (F.coeffField i)) + 1))

/-- Subdirect Dedekind-DVR congruence compatibility linking the cuspidal quotient of a finite free
$\mathcal{O}$-Hecke algebra $(\mathbb{T}, \lambda)$ to a `SpinorPacketFamily` at prime $\ell$,
requiring nonvanishing of `hidaCongruenceIdeal lam` and bounding its $\mathcal{O}$-colength in
`ℕ∞`. -/
@[expose]
def IsSubdirectSpinorHecke {𝒪 𝕋 : Type*} [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
    (ℓ rDvr : ℕ) (lam : 𝕋 →ₐ[𝒪] 𝒪) (F : SpinorPacketFamily) : Prop :=
  hidaCongruenceIdeal lam ≠ ⊥ ∧
  Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) < ⊤ ∧
  (∀ i : Fin F.numPkts, FiniteDimensional ℚ (F.coeffField i)) ∧
    ∃ (𝔭 : (i : Fin F.numPkts) → HeightOneSpectrum (𝓞 (F.coeffField i)))
      (m_exp : Fin F.numPkts → ℕ),
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ≤
        ((rDvr * ∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i) * m_exp i : ℕ) : ℕ∞) ∧
      ∀ i : Fin F.numPkts,
        ((ℓ : 𝓞 (F.coeffField i)) ∈ (𝔭 i).asIdeal) ∧
        ∀ {q : ℕ}, q.Prime → ¬ (q ∣ 2 * F.pktLevel) →
          ∃ ζ₁ ζ₂ : (𝓞 (F.coeffField i))ˣ, IsOfFinOrder ζ₁ ∧ IsOfFinOrder ζ₂ ∧
            spinorCongruenceElt F.weightParam (F.spinorTrace i) ζ₁ ζ₂ q ∈
              (𝔭 i).asIdeal ^ m_exp i

/-! ### 2. DVR Colengths and Scalar Restriction Monotonicity -/

/-- Scalar restriction along a commutative algebra map `R →+* S` never decreases
`Module.length`. -/
theorem module_length_le_of_algebra (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] :
    Module.length S M ≤ Module.length R M := by
  rw [← WithBot.coe_le_coe]
  dsimp only [Module.length]
  rw [WithBot.coe_unbot, WithBot.coe_unbot]
  refine Order.krullDim_le_of_strictMono
    (Submodule.restrictScalars R : Submodule S M → Submodule R M) fun N₁ N₂ hlt ↦ ?_
  refine lt_of_le_of_ne hlt.le fun heq ↦ hlt.ne ?_
  ext x
  exact SetLike.ext_iff.mp heq x

/-- Over a discrete valuation ring `O`, the residue field `O ⧸ maximalIdeal O` has length `1`. -/
theorem dvr_length_quot_maximalIdeal (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] :
    Module.length O (O ⧸ IsLocalRing.maximalIdeal O) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
  exact Ideal.IsMaximal.out

/-- Exact colength of `S ⧸ maximalIdeal S ^ k` over any base commutative ring `R` under `S`. -/
theorem dvr_length_quot_maximalIdeal_pow (R S : Type*) [CommRing R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra R S] (k : ℕ) :
    Module.length R (S ⧸ IsLocalRing.maximalIdeal S ^ k) =
      k * Module.length R (S ⧸ IsLocalRing.maximalIdeal S) := by
  set 𝔪 := IsLocalRing.maximalIdeal S
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Nat.cast_zero, zero_mul]
    have hsub : Subsingleton (S ⧸ (⊤ : Ideal S)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.length_eq_zero_iff.mpr hsub
  | succ k ih =>
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible S
    have hmax : 𝔪 = Ideal.span {ϖ} := (irreducible_iff_uniformizer ϖ).mp hϖ
    let mulUniformizer : S →ₗ[S] (S ⧸ (𝔪 ^ (k + 1))) :=
      (Ideal.Quotient.mkₐ S (𝔪 ^ (k + 1))).toLinearMap.comp (LinearMap.mulLeft S ϖ)
    have hker_le : 𝔪 ^ k ≤ LinearMap.ker mulUniformizer := by
      intro x hx
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk (𝔪 ^ (k + 1)) (ϖ * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
      have hϖ_mem : ϖ ∈ 𝔪 := by
        rw [hmax]
        exact Ideal.mem_span_singleton_self ϖ
      exact Ideal.mul_mem_mul hϖ_mem hx
    let fS : (S ⧸ (𝔪 ^ k)) →ₗ[S] (S ⧸ (𝔪 ^ (k + 1))) :=
      Submodule.liftQ (𝔪 ^ k) mulUniformizer hker_le
    have hpow_le : 𝔪 ^ (k + 1) ≤ 𝔪 := Ideal.pow_le_self (Nat.succ_ne_zero k)
    let gS : (S ⧸ (𝔪 ^ (k + 1))) →ₗ[S] (S ⧸ 𝔪) := Submodule.factor hpow_le
    have hf_inj : Function.Injective (fS.restrictScalars R) := by
      intro q₁ q₂ hfq
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      have hsub_mem : ϖ * (x₁ - x₂) ∈ 𝔪 ^ (k + 1) := by
        have hdiff : Ideal.Quotient.mk (𝔪 ^ (k + 1)) (ϖ * x₁) =
            Ideal.Quotient.mk (𝔪 ^ (k + 1)) (ϖ * x₂) := hfq
        rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem] at hdiff
        exact hdiff
      rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsub_mem
      obtain ⟨y, hy⟩ := hsub_mem
      have cancel_pi : x₁ - x₂ = ϖ ^ k * y := by
        apply mul_left_cancel₀ hϖ.ne_zero
        rw [hy, pow_succ']
        ring
      have hx_mem : x₁ - x₂ ∈ 𝔪 ^ k := by
        rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨y, cancel_pi⟩
      exact (Ideal.Quotient.eq).mpr hx_mem
    have hg_surj : Function.Surjective (gS.restrictScalars R) :=
      Submodule.factor_surjective hpow_le
    have hexact : Function.Exact (fS.restrictScalars R) (gS.restrictScalars R) := by
      intro q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      constructor
      · intro hgx
        have hx_mem : x ∈ 𝔪 := (Ideal.Quotient.eq_zero_iff_mem).mp hgx
        rw [hmax, Ideal.mem_span_singleton] at hx_mem
        obtain ⟨y, rfl⟩ := hx_mem
        exact ⟨Ideal.Quotient.mk (𝔪 ^ k) y, rfl⟩
      · rintro ⟨q₀, hq₀⟩
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q₀
        have heq_q : Ideal.Quotient.mk (𝔪 ^ (k + 1)) (ϖ * y) =
            Ideal.Quotient.mk (𝔪 ^ (k + 1)) x := hq₀
        change gS (Ideal.Quotient.mk (𝔪 ^ (k + 1)) x) = 0
        rw [← heq_q]
        change Ideal.Quotient.mk 𝔪 (ϖ * y) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, hmax, Ideal.mem_span_singleton]
        exact ⟨y, rfl⟩
    rw [Module.length_eq_add_of_exact (fS.restrictScalars R) (gS.restrictScalars R)
      hf_inj hg_surj hexact, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem dvr_length_quot_bot_eq_top (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] :
    Module.length O (O ⧸ (⊥ : Ideal O)) = ⊤ := by
  by_contra hne
  let k : ℕ := (Module.length O (O ⧸ (⊥ : Ideal O))).toNat + 1
  have hle : Module.length O (O ⧸ IsLocalRing.maximalIdeal O ^ k) ≤
      Module.length O (O ⧸ (⊥ : Ideal O)) :=
    Module.length_le_of_surjective (Submodule.factor bot_le) (Submodule.factor_surjective bot_le)
  rw [dvr_length_quot_maximalIdeal_pow O O k, dvr_length_quot_maximalIdeal O, mul_one,
    ← ENat.natCast_toNat hne, ENat.natCast_le_natCast] at hle
  omega

/-- Over a DVR `O`, `I ≤ J` holds iff `Module.length O (O ⧸ J) ≤ Module.length O (O ⧸ I)`. -/
theorem dvr_ideal_le_iff_length_quot_ge {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {I J : Ideal O} :
    I ≤ J ↔ Module.length O (O ⧸ J) ≤ Module.length O (O ⧸ I) := by
  refine ⟨fun hIJ ↦ Module.length_le_of_surjective (Submodule.factor hIJ)
    (Submodule.factor_surjective hIJ), fun hlen ↦ ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]
    exact bot_le
  · obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
    have hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
      (irreducible_iff_uniformizer ϖ).mp hϖ
    obtain ⟨a, ha⟩ := ideal_eq_span_pow_irreducible hI hϖ
    have ha_max : I = IsLocalRing.maximalIdeal O ^ a := by
      rw [ha, hmax, Ideal.span_singleton_pow]
    have hlenI : Module.length O (O ⧸ I) = (a : ℕ∞) := by
      rw [(Submodule.quotEquivOfEq I _ ha_max).length_eq, dvr_length_quot_maximalIdeal_pow O O a,
        dvr_length_quot_maximalIdeal O, mul_one]
    have hJ : J ≠ ⊥ := by
      intro hJ0
      rw [hJ0, dvr_length_quot_bot_eq_top O, hlenI] at hlen
      exact absurd hlen (not_le_of_gt (ENat.natCast_lt_top a))
    obtain ⟨b, hb⟩ := ideal_eq_span_pow_irreducible hJ hϖ
    have hb_max : J = IsLocalRing.maximalIdeal O ^ b := by
      rw [hb, hmax, Ideal.span_singleton_pow]
    have hlenJ : Module.length O (O ⧸ J) = (b : ℕ∞) := by
      rw [(Submodule.quotEquivOfEq J _ hb_max).length_eq, dvr_length_quot_maximalIdeal_pow O O b,
        dvr_length_quot_maximalIdeal O, mul_one]
    rw [hlenI, hlenJ, ENat.natCast_le_natCast] at hlen
    rw [ha_max, hb_max]
    exact Ideal.pow_le_pow_right hlen

private theorem dvr_length_quot_span_mul {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (x y : O) :
    Module.length O (O ⧸ Ideal.span {x * y}) =
      Module.length O (O ⧸ Ideal.span {x}) + Module.length O (O ⧸ Ideal.span {y}) := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, Ideal.span_singleton_eq_bot.mpr rfl, dvr_length_quot_bot_eq_top O, top_add]
  · by_cases hy : y = 0
    · rw [hy, mul_zero, Ideal.span_singleton_eq_bot.mpr rfl, dvr_length_quot_bot_eq_top O, add_top]
    · obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
      have hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
        (irreducible_iff_uniformizer ϖ).mp hϖ
      have hxI : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
      have hyI : Ideal.span {y} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hy
      obtain ⟨a, ha⟩ := ideal_eq_span_pow_irreducible hxI hϖ
      obtain ⟨b, hb⟩ := ideal_eq_span_pow_irreducible hyI hϖ
      have hxy_eq : Ideal.span {x * y} = IsLocalRing.maximalIdeal O ^ (a + b) := by
        rw [← Ideal.span_singleton_mul_span_singleton, ha, hb,
          Ideal.span_singleton_mul_span_singleton, ← pow_add, hmax, Ideal.span_singleton_pow]
      have hx_eq : Ideal.span {x} = IsLocalRing.maximalIdeal O ^ a := by
        rw [ha, hmax, Ideal.span_singleton_pow]
      have hy_eq : Ideal.span {y} = IsLocalRing.maximalIdeal O ^ b := by
        rw [hb, hmax, Ideal.span_singleton_pow]
      rw [(Submodule.quotEquivOfEq _ _ hxy_eq).length_eq,
        (Submodule.quotEquivOfEq _ _ hx_eq).length_eq,
        (Submodule.quotEquivOfEq _ _ hy_eq).length_eq,
        dvr_length_quot_maximalIdeal_pow O O (a + b),
        dvr_length_quot_maximalIdeal_pow O O a,
        dvr_length_quot_maximalIdeal_pow O O b,
        dvr_length_quot_maximalIdeal O, mul_one, mul_one, mul_one, Nat.cast_add]

private theorem dvr_length_quot_span_prod {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ι : Type*} (s : Finset ι) (f : ι → O) :
    Module.length O (O ⧸ Ideal.span {∏ i ∈ s, f i}) =
      ∑ i ∈ s, Module.length O (O ⧸ Ideal.span {f i}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Ideal.span_singleton_one]
    have hsub : Subsingleton (O ⧸ (⊤ : Ideal O)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.length_eq_zero_iff.mpr hsub
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, dvr_length_quot_span_mul, Finset.sum_insert ha, ih]

/-! ### 3. Smith Normal Form Determinant Colength Formula over a DVR -/

/-- For a nonzero element `s` of a domain `S` with finite `O`-basis `b` over a DVR `O`, the
`O`-colength of `Ideal.span {(Algebra.leftMulMatrix b s).det}` equals `Module.length O (S ⧸ (s))`.
-/
theorem length_quot_span_det_leftMulMatrix_eq {O S : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing S] [IsDomain S] [Algebra O S]
    {r : ℕ} (b : Module.Basis (Fin r) O S) {s : S} (hs : s ≠ 0) :
    Module.length O (O ⧸ Ideal.span {((Algebra.leftMulMatrix b) s).det}) =
      Module.length O (S ⧸ Ideal.span {s}) := by
  classical
  let N : Submodule O S := (Ideal.span {s}).restrictScalars O
  let mkO : S →ₗ[O] (S ⧸ Ideal.span {s}) := (Ideal.Quotient.mkₐ O (Ideal.span {s})).toLinearMap
  have hmk_surj : Function.Surjective mkO := Ideal.Quotient.mk_surjective
  have hker_mk : LinearMap.ker mkO = N := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  let eQuot : (S ⧸ N) ≃ₗ[O] (S ⧸ Ideal.span {s}) :=
    (Submodule.quotEquivOfEq N (LinearMap.ker mkO) hker_mk.symm).trans
      (LinearMap.quotKerEquivOfSurjective mkO hmk_surj)
  let mulS : S →ₗ[O] S := LinearMap.mulLeft O s
  have hmul_inj : Function.Injective mulS := mul_right_injective₀ hs
  have hrange : LinearMap.range mulS = N := by
    ext x
    simp only [LinearMap.mem_range, N, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩
  let eN : S ≃ₗ[O] N :=
    (LinearEquiv.ofInjective mulS hmul_inj).trans (LinearEquiv.ofEq _ _ hrange)
  let bN₀ : Module.Basis (Fin r) O N := b.map eN
  have hr : Module.finrank O N = Module.finrank O S := by
    rw [Module.finrank_eq_card_basis bN₀, Module.finrank_eq_card_basis b]
  set c := Submodule.smithNormalFormCoeffs b hr
  set bt := Submodule.smithNormalFormTopBasis b hr
  set bb := Submodule.smithNormalFormBotBasis b hr
  have hbb_def : ∀ a : Fin r, (bb a : S) = c a • bt a :=
    Submodule.smithNormalFormBotBasis_def b hr
  let bN₁ : Module.Basis (Fin r) O N := bt.map eN
  let U : Matrix (Fin r) (Fin r) O := bb.toMatrix bN₁
  have hmat : LinearMap.toMatrix bt bt mulS = Matrix.diagonal c * U := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_mul]
    have hval : mulS (bt j) = (bN₁ j : S) := rfl
    have hrepr : bN₁ j = ∑ a : Fin r, U a j • bb a :=
      (bb.sum_toMatrix_smul_self bN₁ j).symm
    have hcoe : (bN₁ j : S) = ∑ a : Fin r, (U a j * c a) • bt a := by
      have hsub := congrArg N.subtype hrepr
      rw [map_sum] at hsub
      refine hsub.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
      rw [map_smul N.subtype, Submodule.subtype_apply, hbb_def a, smul_smul]
    change bt.coord i (mulS (bt j)) = c i * U i j
    rw [hval, hcoe, map_sum]
    have hsum_coord :
        (∑ a : Fin r, bt.coord i ((U a j * c a) • bt a)) =
          ∑ a : Fin r, if a = i then U a j * c a else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
        Finsupp.single_apply]
      by_cases hai : a = i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hai h, mul_one,
          ite_eq_left_iff.mpr fun h ↦ absurd hai h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hai]
    rw [hsum_coord, Finset.sum_ite_eq' Finset.univ i]
    simp [mul_comm]
  have hdet_eq : ((Algebra.leftMulMatrix b) s).det = (∏ a : Fin r, c a) * U.det := by
    rw [← Algebra.toMatrix_lmul_eq b s, LinearMap.det_toMatrix b mulS,
      ← LinearMap.det_toMatrix bt mulS, hmat, Matrix.det_mul, Matrix.det_diagonal]
  have hassoc : Associated ((Algebra.leftMulMatrix b) s).det (∏ a : Fin r, c a) := by
    rw [hdet_eq]
    exact (associated_mul_unit_right _ _ (bb.isUnit_det bN₁)).symm
  have hspan_eq : Ideal.span {((Algebra.leftMulMatrix b) s).det} = Ideal.span {∏ a : Fin r, c a} :=
    Ideal.span_singleton_eq_span_singleton.mpr hassoc
  rw [(Submodule.quotEquivOfEq _ _ hspan_eq).length_eq, dvr_length_quot_span_prod,
    ← eQuot.length_eq, (Submodule.quotientEquivPiSpan N b hr).length_eq,
    Module.length_pi_of_fintype]

/-! ### 4. Polynomial Left-Multiplication Determinant and Kronecker--Cayley--Hamilton Bound -/

private theorem finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private def polyLeftMulFun {O S : Type*} [CommRing O] [CommRing S] [Algebra O S]
    {r : ℕ} (b : Module.Basis (Fin r) O S) (P : S[X]) : Matrix (Fin r) (Fin r) O[X] :=
  Matrix.of fun α β ↦
    ∑ n ∈ P.support, Polynomial.monomial n (((Algebra.leftMulMatrix b) (P.coeff n)) α β)

private theorem coeff_polyLeftMulFun {O S : Type*} [CommRing O] [CommRing S] [Algebra O S]
    {r : ℕ} (b : Module.Basis (Fin r) O S) (P : S[X]) (α β : Fin r) (k : ℕ) :
    (polyLeftMulFun b P α β).coeff k = ((Algebra.leftMulMatrix b) (P.coeff k)) α β := by
  simp only [polyLeftMulFun, Matrix.of_apply, finset_sum_coeff]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · exact Polynomial.coeff_monomial_same k _
    · intro n _ hnk
      exact Polynomial.coeff_monomial_of_ne _ hnk.symm
    · intro hnot
      exact absurd hk hnot
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hk, map_zero, Matrix.zero_apply]
    intro n hn
    have hnk : k ≠ n := fun heq ↦ hk (heq ▸ hn)
    exact Polynomial.coeff_monomial_of_ne _ hnk

private def polyLeftMulRingHom {O S : Type*} [CommRing O] [CommRing S] [Algebra O S]
    {r : ℕ} (b : Module.Basis (Fin r) O S) :
    S[X] →+* Matrix (Fin r) (Fin r) O[X] where
  toFun := polyLeftMulFun b
  map_zero' := by
    ext α β k
    rw [coeff_polyLeftMulFun, Polynomial.coeff_zero, map_zero, Matrix.zero_apply,
      Matrix.zero_apply, Polynomial.coeff_zero]
  map_one' := by
    ext α β k
    rw [coeff_polyLeftMulFun, ← Polynomial.C_1, Polynomial.coeff_C]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_one]
      by_cases hab : α = β
      · subst hab
        simp
      · simp [Matrix.one_apply_ne hab]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, map_zero, Matrix.zero_apply]
      by_cases hab : α = β
      · subst hab
        rw [Matrix.one_apply_eq, ← Polynomial.C_1, Polynomial.coeff_C,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      · simp [Matrix.one_apply_ne hab]
  map_add' P₁ P₂ := by
    ext α β k
    rw [coeff_polyLeftMulFun, Polynomial.coeff_add, map_add, Matrix.add_apply,
      Matrix.add_apply, Polynomial.coeff_add, coeff_polyLeftMulFun, coeff_polyLeftMulFun]
  map_mul' P₁ P₂ := by
    ext α β k
    rw [coeff_polyLeftMulFun, Matrix.mul_apply, finset_sum_coeff, Polynomial.coeff_mul, map_sum,
      Matrix.sum_apply]
    calc (∑ p ∈ Finset.antidiagonal k,
          ((Algebra.leftMulMatrix b) (P₁.coeff p.1 * P₂.coeff p.2)) α β)
        = ∑ p ∈ Finset.antidiagonal k, ∑ γ : Fin r,
            ((Algebra.leftMulMatrix b) (P₁.coeff p.1)) α γ *
              ((Algebra.leftMulMatrix b) (P₂.coeff p.2)) γ β := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_mul, Matrix.mul_apply]
      _ = ∑ γ : Fin r, ∑ p ∈ Finset.antidiagonal k,
            ((Algebra.leftMulMatrix b) (P₁.coeff p.1)) α γ *
              ((Algebra.leftMulMatrix b) (P₂.coeff p.2)) γ β := Finset.sum_comm
      _ = ∑ γ : Fin r, (polyLeftMulFun b P₁ α γ * polyLeftMulFun b P₂ γ β).coeff k := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Polynomial.coeff_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [coeff_polyLeftMulFun, coeff_polyLeftMulFun]

private theorem coeff_polyLeftMulRingHom {O S : Type*} [CommRing O] [CommRing S] [Algebra O S]
    {r : ℕ} (b : Module.Basis (Fin r) O S) (P : S[X]) (α β : Fin r) (k : ℕ) :
    ((polyLeftMulRingHom b P) α β).coeff k = ((Algebra.leftMulMatrix b) (P.coeff k)) α β :=
  coeff_polyLeftMulFun b P α β k

private theorem polyLeftMulRingHom_injective {O S : Type*} [CommRing O] [CommRing S] [Algebra O S]
    {r : ℕ} (b : Module.Basis (Fin r) O S) :
    Function.Injective (polyLeftMulRingHom b) := by
  intro P₁ P₂ heq
  ext k
  apply Algebra.leftMulMatrix_injective b
  ext α β
  have hmat := congrArg (fun M ↦ (M α β).coeff k) heq
  rwa [coeff_polyLeftMulRingHom, coeff_polyLeftMulRingHom] at hmat

private theorem polyLeftMulRingHom_C {O S : Type*} [CommRing O] [CommRing S] [Algebra O S]
    {r : ℕ} (b : Module.Basis (Fin r) O S) (s : S) :
    polyLeftMulRingHom b (Polynomial.C s) =
      (Polynomial.C : O →+* O[X]).mapMatrix ((Algebra.leftMulMatrix b) s) := by
  ext α β k
  rw [coeff_polyLeftMulRingHom, RingHom.mapMatrix_apply, Matrix.map_apply]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp [Polynomial.coeff_C, hk]

private theorem polyLeftMulRingHom_map_algebraMap {O S : Type*} [CommRing O] [CommRing S]
    [Algebra O S] {r : ℕ} (b : Module.Basis (Fin r) O S) (f : O[X]) :
    polyLeftMulRingHom b (f.map (algebraMap O S)) =
      algebraMap O[X] (Matrix (Fin r) (Fin r) O[X]) f := by
  ext α β k
  rw [coeff_polyLeftMulRingHom, Polynomial.coeff_map, AlgHom.commutes]
  by_cases hab : α = β
  · subst hab
    simp [Algebra.algebraMap_eq_smul_one]
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hab]

private theorem exists_isUnit_coeff_det_polyLeftMul {O S : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra O S]
    {r : ℕ} (b : Module.Basis (Fin r) O S) {Q : S[X]} {i₀ : ℕ} (hQ : IsUnit (Q.coeff i₀)) :
    ∃ d : ℕ, IsUnit (((polyLeftMulRingHom b Q).det).coeff d) := by
  classical
  by_contra! hno_unit
  set 𝔪O := IsLocalRing.maximalIdeal O
  set 𝔪S := IsLocalRing.maximalIdeal S
  have hmem_𝔪O : ∀ d : ℕ, (((polyLeftMulRingHom b Q).det).coeff d) ∈ 𝔪O := fun d ↦
    by_contra fun hnot ↦ hno_unit d (IsLocalRing.notMem_maximalIdeal.mp hnot)
  let _ : Field (O ⧸ 𝔪O) := Ideal.Quotient.field 𝔪O
  let πO : O →+* (O ⧸ 𝔪O) := Ideal.Quotient.mk 𝔪O
  let πOX : O[X] →+* (O ⧸ 𝔪O)[X] := Polynomial.mapRingHom πO
  let Mk : Matrix (Fin r) (Fin r) (O ⧸ 𝔪O)[X] := πOX.mapMatrix (polyLeftMulRingHom b Q)
  have hdet0 : Mk.det = 0 := by
    dsimp only [Mk]
    rw [← RingHom.map_det πOX]
    ext d
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hmem_𝔪O d)
  obtain ⟨v, hv0, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Mk)).mpr hdet0
  let w : Fin r → O[X] := fun α ↦
    ∑ n ∈ (v α).support, Polynomial.monomial n (Quotient.out ((v α).coeff n))
  have hw_map : ∀ α : Fin r, πOX (w α) = v α := fun α ↦ by
    ext d
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    simp only [w, finset_sum_coeff]
    by_cases hd : d ∈ (v α).support
    · rw [Finset.sum_eq_single d]
      · rw [Polynomial.coeff_monomial_same]
        exact Ideal.Quotient.mk_out ((v α).coeff d)
      · intro n _ hnd
        exact Polynomial.coeff_monomial_of_ne _ hnd.symm
      · intro hnot
        exact absurd hd hnot
    · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hd]
      intro n hn
      have hdn : d ≠ n := fun heq ↦ hd (heq ▸ hn)
      exact Polynomial.coeff_monomial_of_ne _ hdn
  obtain ⟨α₀, d₀, hvd₀⟩ : ∃ (α₀ : Fin r) (d₀ : ℕ), (v α₀).coeff d₀ ≠ 0 := by
    by_contra! hall0
    apply hv0
    ext α d
    exact hall0 α d
  have hwd₀_not : (w α₀).coeff d₀ ∉ 𝔪O := by
    intro hmem
    apply hvd₀
    rw [← hw_map α₀, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  let W : S[X] := ∑ β : Fin r, (w β).map (algebraMap O S) * Polynomial.C (b β)
  have hW_d : ∀ m : ℕ, W.coeff m = ∑ β : Fin r, ((w β).coeff m) • b β := fun m ↦ by
    simp only [W]
    rw [finset_sum_coeff]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def]
  have hW_coeff : ∀ (d : ℕ) (α : Fin r), b.repr (W.coeff d) α = (w α).coeff d := by
    intro d α
    change b.coord α (W.coeff d) = (w α).coeff d
    rw [hW_d d, map_sum, Finset.sum_eq_single α]
    · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
        Finsupp.single_eq_same, mul_one]
    · intro β _ hβα
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
        Finsupp.single_eq_of_ne hβα.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ α) hnot
  have hQW_repr : ∀ (d : ℕ) (α : Fin r),
      b.repr ((Q * W).coeff d) α = (((polyLeftMulRingHom b Q).mulVec w) α).coeff d := by
    intro d α
    rw [Polynomial.coeff_mul]
    have hexp : (∑ p ∈ Finset.antidiagonal d, Q.coeff p.1 * W.coeff p.2) =
        ∑ p ∈ Finset.antidiagonal d, ∑ β : Fin r, (w β).coeff p.2 • (Q.coeff p.1 * b β) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hW_d p.2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ mul_smul_comm _ _ _
    rw [hexp]
    change b.coord α _ = _
    rw [map_sum]
    have hterm : ∀ p : ℕ × ℕ,
        b.coord α (∑ β : Fin r, (w β).coeff p.2 • (Q.coeff p.1 * b β)) =
          ∑ β : Fin r, ((polyLeftMulRingHom b Q) α β).coeff p.1 * (w β).coeff p.2 := fun p ↦ by
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [map_smul, smul_eq_mul, coeff_polyLeftMulRingHom, mul_comm]
      congr 1
      rw [← Algebra.toMatrix_lmul_eq, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
        Module.Basis.coord_apply]
    simp only [hterm, Matrix.mulVec, dotProduct]
    rw [finset_sum_coeff, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Polynomial.coeff_mul]
  have hQW_𝔪O : ∀ (d : ℕ) (α : Fin r), b.repr ((Q * W).coeff d) α ∈ 𝔪O := by
    intro d α
    rw [hQW_repr, ← Ideal.Quotient.eq_zero_iff_mem]
    have hmap_mv : πO ((((polyLeftMulRingHom b Q).mulVec w) α).coeff d) =
        ((Mk.mulVec v) α).coeff d := by
      have heq_poly : πOX (((polyLeftMulRingHom b Q).mulVec w) α) = (Mk.mulVec v) α := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [hw_map β]
        rfl
      have hd_eq := congrArg (fun p ↦ p.coeff d) heq_poly
      rwa [Polynomial.coe_mapRingHom, Polynomial.coeff_map] at hd_eq
    rw [hmap_mv, hMv, Pi.zero_apply, Polynomial.coeff_zero]
  obtain ⟨ϖO, hϖO⟩ := exists_irreducible O
  have hmaxO : 𝔪O = Ideal.span {ϖO} := (irreducible_iff_uniformizer ϖO).mp hϖO
  obtain ⟨ϖS, hϖS⟩ := exists_irreducible S
  have hmaxS : 𝔪S = Ideal.span {ϖS} := (irreducible_iff_uniformizer ϖS).mp hϖS
  have hϖOS_ne : algebraMap O S ϖO ≠ 0 := by
    intro h0
    have h1 : (1 : S) ≠ 0 := one_ne_zero
    have hrepr1 : b.repr 1 ≠ 0 := fun hr0 ↦ h1 (b.repr.injective (hr0.trans (map_zero b.repr).symm))
    obtain ⟨α₁, hα₁⟩ : ∃ α₁ : Fin r, b.repr 1 α₁ ≠ 0 := by
      by_contra! hall
      exact hrepr1 (Finsupp.ext hall)
    have hsmul0 : ϖO • (1 : S) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact h0
    have hmul0 : ϖO * b.repr 1 α₁ = 0 := by
      have hc := congrArg (fun f ↦ f α₁) (congrArg b.repr hsmul0)
      simpa using hc
    exact (mul_ne_zero hϖO.ne_zero hα₁) hmul0
  have hspan_ne : Ideal.span {algebraMap O S ϖO} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp hϖOS_ne
  obtain ⟨e', he'⟩ := ideal_eq_span_pow_irreducible hspan_ne hϖS
  have hQW_pow : ∀ d : ℕ, (Q * W).coeff d ∈ Ideal.span {ϖS ^ e'} := by
    intro d
    rw [← he']
    have hrepr_sum : (Q * W).coeff d =
        ∑ α : Fin r, b.repr ((Q * W).coeff d) α • b α := (b.sum_repr _).symm
    rw [hrepr_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    have hm := hQW_𝔪O d α
    rw [hmaxO, Ideal.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    rw [hc, Algebra.smul_def, map_mul, mul_assoc]
    exact Ideal.mem_span_singleton.mpr ⟨algebraMap O S c * b α, rfl⟩
  have hW_not_pow : W.coeff d₀ ∉ Ideal.span {ϖS ^ e'} := by
    rw [← he', Ideal.mem_span_singleton]
    rintro ⟨y, hy⟩
    apply hwd₀_not
    rw [← hW_coeff d₀ α₀, hy, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
      hmaxO, Ideal.mem_span_singleton]
    exact ⟨b.repr y α₀, rfl⟩
  let _ : Field (S ⧸ 𝔪S) := Ideal.Quotient.field 𝔪S
  let πS : S →+* (S ⧸ 𝔪S) := Ideal.Quotient.mk 𝔪S
  have hall_pow : ∀ t : ℕ, t ≤ e' → ∀ d : ℕ, W.coeff d ∈ Ideal.span {ϖS ^ t} := by
    intro t
    induction t with
    | zero =>
      intro _ d
      rw [pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
    | succ t ih =>
      intro ht1 d
      have iht := ih (Nat.le_of_succ_le ht1)
      let u : ℕ → S := fun n ↦
        if hn : n ∈ W.support then (Ideal.mem_span_singleton.mp (iht n)).choose else 0
      have hu : ∀ n : ℕ, W.coeff n = ϖS ^ t * u n := fun n ↦ by
        by_cases hn : n ∈ W.support
        · have hu1 : u n = (Ideal.mem_span_singleton.mp (iht n)).choose :=
            dite_eq_left_iff.mpr fun hnot ↦ absurd hn hnot
          rw [hu1]
          exact (Ideal.mem_span_singleton.mp (iht n)).choose_spec
        · have hu0 : u n = 0 := dite_eq_right_iff.mpr fun hmem ↦ absurd hmem hn
          rw [hu0, mul_zero, Polynomial.notMem_support_iff.mp hn]
      let W₀ : S[X] := ∑ n ∈ W.support, Polynomial.monomial n (u n)
      have hW₀_coeff : ∀ n : ℕ, W₀.coeff n = u n := fun n ↦ by
        simp only [W₀, finset_sum_coeff]
        by_cases hn : n ∈ W.support
        · rw [Finset.sum_eq_single n]
          · exact Polynomial.coeff_monomial_same n (u n)
          · intro m _ hmn
            exact Polynomial.coeff_monomial_of_ne _ hmn.symm
          · intro hnot
            exact absurd hn hnot
        · rw [Finset.sum_eq_zero]
          · exact (dite_eq_right_iff.mpr fun hmem ↦ absurd hmem hn).symm
          · intro m hm
            have hnm : n ≠ m := fun heq ↦ hn (heq ▸ hm)
            exact Polynomial.coeff_monomial_of_ne _ hnm
      have hW_fac : W = Polynomial.C (ϖS ^ t) * W₀ := by
        ext n
        rw [Polynomial.coeff_C_mul, hW₀_coeff, hu]
      have hQW₀_mem : ∀ n : ℕ, (Q * W₀).coeff n ∈ 𝔪S := fun n ↦ by
        have hmul_eq : ϖS ^ t * (Q * W₀).coeff n = (Q * W).coeff n := by
          rw [hW_fac, ← mul_left_comm, Polynomial.coeff_C_mul]
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hQW_pow n)
        let krem : ℕ := e' - t - 1
        have hexp_eq : e' = t + (1 + krem) := by omega
        have hcancel : (Q * W₀).coeff n = ϖS * (ϖS ^ krem * z) := by
          apply mul_left_cancel₀ (pow_ne_zero t hϖS.ne_zero)
          rw [hmul_eq, hz, hexp_eq, pow_add, pow_add, pow_one]
          ring
        rw [hmaxS, Ideal.mem_span_singleton]
        exact ⟨ϖS ^ krem * z, hcancel⟩
      have hprod_bar : Q.map πS * W₀.map πS = 0 := by
        rw [← Polynomial.map_mul]
        ext n
        rw [Polynomial.coeff_map, Polynomial.coeff_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hQW₀_mem n)
      have hQ_bar_ne : Q.map πS ≠ 0 := by
        intro h0
        have hc0 : πS (Q.coeff i₀) = 0 := by
          have := congrArg (fun p ↦ p.coeff i₀) h0
          simpa using this
        have hmem_i₀ : Q.coeff i₀ ∈ 𝔪S := (Ideal.Quotient.eq_zero_iff_mem).mp hc0
        exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem 𝔪S hmem_i₀ hQ)
      have hW₀_bar0 : W₀.map πS = 0 := (mul_eq_zero.mp hprod_bar).resolve_left hQ_bar_ne
      have hu_mem : u d ∈ 𝔪S := by
        rw [← hW₀_coeff d, ← Ideal.Quotient.eq_zero_iff_mem]
        have := congrArg (fun p ↦ p.coeff d) hW₀_bar0
        simpa using this
      rw [hmaxS, Ideal.mem_span_singleton] at hu_mem
      obtain ⟨z, hz⟩ := hu_mem
      rw [Ideal.mem_span_singleton]
      refine ⟨z, ?_⟩
      rw [hu d, hz, pow_succ]
      ring
  exact hW_not_pow (hall_pow e' le_rfl d₀)

/-! ### 5. Dedekind-to-DVR Prime-Power Transfer and Subdirect Colength Theorem -/

/-- Over a finite free `ℤ_[ℓ]`-DVR `𝒪` and a finite free `𝒪`-DVR `S` receiving `𝓞 K` via `f` with
`𝔭 = (maximalIdeal S).comap f` and `(ℓ : 𝓞 K) ∈ 𝔭`, `Ideal.map f 𝔭` is a positive power
`maximalIdeal S ^ e` (`1 ≤ e`) satisfying `e * length_𝒪(S / 𝔪_S) ≤ finrank_{ℤ_ℓ}(𝒪) * finrank_𝒪(S)`
and transferring `f x ∈ 𝔪_S ^ k` to `x ∈ 𝔭 ^ m` whenever `∀ t < m, e * t < k`. -/
theorem dedekind_to_localDvr_transfer {𝒪 S K : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] [Module.Free ℤ_[ℓ] 𝒪]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra 𝒪 S] [Module.Finite 𝒪 S] [Module.Free 𝒪 S]
    [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (f : 𝓞 K →+* S)
    (hℓ𝔭 : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal)
    (hcomap : 𝔭.asIdeal = (IsLocalRing.maximalIdeal S).comap f) :
    ∃ e : ℕ, 1 ≤ e ∧
      Ideal.map f 𝔭.asIdeal = IsLocalRing.maximalIdeal S ^ e ∧
      (e : ℕ∞) * Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) ≤
        ((Module.finrank ℤ_[ℓ] 𝒪 * Module.finrank 𝒪 S : ℕ) : ℕ∞) ∧
      ∀ (k m : ℕ), (∀ t : ℕ, t < m → e * t < k) →
        ∀ x : 𝓞 K, f x ∈ IsLocalRing.maximalIdeal S ^ k → x ∈ 𝔭.asIdeal ^ m := by
  let _ : Algebra ℤ_[ℓ] S := RingHom.toAlgebra ((algebraMap 𝒪 S).comp (algebraMap ℤ_[ℓ] 𝒪))
  have _ : IsScalarTower ℤ_[ℓ] 𝒪 S := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Module.Free ℤ_[ℓ] S := Module.Free.trans (R := ℤ_[ℓ]) (S := 𝒪) (M := S)
  have _ : Module.Finite ℤ_[ℓ] S := Module.Finite.trans 𝒪 S
  have hrank_mul : Module.finrank ℤ_[ℓ] 𝒪 * Module.finrank 𝒪 S = Module.finrank ℤ_[ℓ] S :=
    Module.finrank_mul_finrank ℤ_[ℓ] 𝒪 S
  set d := Module.finrank ℤ_[ℓ] S
  let bZ : Module.Basis (Fin d) ℤ_[ℓ] S := Module.finBasis ℤ_[ℓ] S
  have hℓS_ne : (ℓ : S) ≠ 0 := by
    have hp_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := PadicInt.irreducible_p.ne_zero
    have hsmul : (ℓ : S) = (ℓ : ℤ_[ℓ]) • (1 : S) := by
      rw [Algebra.smul_def, mul_one, map_natCast]
    rw [hsmul]
    exact smul_ne_zero hp_ne one_ne_zero
  set 𝔪S := IsLocalRing.maximalIdeal S
  obtain ⟨ϖS, hϖS⟩ := exists_irreducible S
  have hmaxS : 𝔪S = Ideal.span {ϖS} := (irreducible_iff_uniformizer ϖS).mp hϖS
  have hℓ_mem_map : (ℓ : S) ∈ Ideal.map f 𝔭.asIdeal := by
    rw [← map_natCast f]
    exact Ideal.mem_map_of_mem f hℓ𝔭
  have hmap_ne_bot : Ideal.map f 𝔭.asIdeal ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hℓ_mem_map
    exact hℓS_ne hℓ_mem_map
  obtain ⟨e, he_span⟩ := ideal_eq_span_pow_irreducible hmap_ne_bot hϖS
  have he_max : Ideal.map f 𝔭.asIdeal = 𝔪S ^ e := by
    rw [he_span, hmaxS, Ideal.span_singleton_pow]
  have hmap_le_max : Ideal.map f 𝔭.asIdeal ≤ 𝔪S := by
    rw [hcomap]
    exact Ideal.map_comap_le
  have he_pos : 1 ≤ e := by
    by_contra he0
    have he_zero : e = 0 := by omega
    rw [he_zero, pow_zero, Ideal.one_eq_top] at he_max
    rw [he_max] at hmap_le_max
    exact (Ideal.IsPrime.ne_top inferInstance) (top_le_iff.mp hmap_le_max)
  have hspan_ℓ_le : Ideal.span {(ℓ : S)} ≤ 𝔪S ^ e := by
    rw [← he_max, Ideal.span_singleton_le_iff_mem]
    exact hℓ_mem_map
  have hlen_span_ℓ : Module.length ℤ_[ℓ] (S ⧸ Ideal.span {(ℓ : S)}) = (d : ℕ∞) := by
    let pIdeal : Ideal ℤ_[ℓ] := Ideal.span {(ℓ : ℤ_[ℓ])}
    have hp_max : IsLocalRing.maximalIdeal ℤ_[ℓ] = pIdeal :=
      (irreducible_iff_uniformizer (ℓ : ℤ_[ℓ])).mp PadicInt.irreducible_p
    let toPi : S →ₗ[ℤ_[ℓ]] (Fin d → (ℤ_[ℓ] ⧸ pIdeal)) :=
      { toFun := fun s j ↦ Ideal.Quotient.mk pIdeal (bZ.repr s j)
        map_add' := fun x y ↦ by
          ext j
          simp
        map_smul' := fun r x ↦ by
          ext j
          change Ideal.Quotient.mk pIdeal (bZ.repr (r • x) j) =
            Ideal.Quotient.mk pIdeal r * Ideal.Quotient.mk pIdeal (bZ.repr x j)
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] }
    have htoPi_surj : Function.Surjective toPi := by
      intro q
      let v : Fin d → ℤ_[ℓ] := fun j ↦ Quotient.out (q j)
      refine ⟨bZ.equivFun.symm v, ?_⟩
      ext j
      change Ideal.Quotient.mk pIdeal (bZ.repr (bZ.equivFun.symm v) j) = q j
      have hv_eq : bZ.repr (bZ.equivFun.symm v) j = v j := by
        change bZ.equivFun (bZ.equivFun.symm v) j = v j
        rw [LinearEquiv.apply_symm_apply]
      rw [hv_eq]
      exact Ideal.Quotient.mk_out (q j)
    have hker_toPi : LinearMap.ker toPi = (Ideal.span {(ℓ : S)}).restrictScalars ℤ_[ℓ] := by
      ext x
      simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
      constructor
      · intro hx0
        have hcoord : ∀ j : Fin d, bZ.repr x j ∈ pIdeal := fun j ↦ by
          have hj := congrFun hx0 j
          exact (Ideal.Quotient.eq_zero_iff_mem).mp hj
        let w : Fin d → ℤ_[ℓ] := fun j ↦ (Ideal.mem_span_singleton.mp (hcoord j)).choose
        have hw : ∀ j : Fin d, bZ.repr x j = (ℓ : ℤ_[ℓ]) * w j := fun j ↦
          (Ideal.mem_span_singleton.mp (hcoord j)).choose_spec
        refine ⟨bZ.equivFun.symm w, ?_⟩
        have hx_sum : x = ∑ j : Fin d, bZ.repr x j • bZ j := (bZ.sum_repr x).symm
        have hy_sum : bZ.equivFun.symm w = ∑ j : Fin d, w j • bZ j := by
          rw [Module.Basis.equivFun_symm_apply]
        rw [hx_sum, hy_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hw j, mul_smul, Algebra.smul_def, map_natCast]
      · rintro ⟨y, rfl⟩
        ext j
        change Ideal.Quotient.mk pIdeal (bZ.repr ((ℓ : S) * y) j) = 0
        have hsmul : (ℓ : S) * y = (ℓ : ℤ_[ℓ]) • y := by
          rw [Algebra.smul_def, map_natCast]
        rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton.mpr ⟨bZ.repr y j, rfl⟩
    let mkZ : S →ₗ[ℤ_[ℓ]] (S ⧸ Ideal.span {(ℓ : S)}) :=
      (Ideal.Quotient.mkₐ ℤ_[ℓ] (Ideal.span {(ℓ : S)})).toLinearMap
    have hker_mkZ : LinearMap.ker mkZ = (Ideal.span {(ℓ : S)}).restrictScalars ℤ_[ℓ] := by
      ext x
      exact Ideal.Quotient.eq_zero_iff_mem
    let eQuotZ : (S ⧸ Ideal.span {(ℓ : S)}) ≃ₗ[ℤ_[ℓ]] (Fin d → (ℤ_[ℓ] ⧸ pIdeal)) :=
      (LinearMap.quotKerEquivOfSurjective mkZ Ideal.Quotient.mk_surjective).symm.trans
        ((Submodule.quotEquivOfEq _ _ (hker_mkZ.trans hker_toPi.symm)).trans
          (LinearMap.quotKerEquivOfSurjective toPi htoPi_surj))
    have hlen_p : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ pIdeal) = 1 := by
      rw [← (Submodule.quotEquivOfEq _ _ hp_max).length_eq]
      exact dvr_length_quot_maximalIdeal ℤ_[ℓ]
    rw [eQuotZ.length_eq, Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hlen_p, nsmul_eq_mul, mul_one]
  have hlen_bound :
      (e : ℕ∞) * Module.length 𝒪 (S ⧸ 𝔪S) ≤
        ((Module.finrank ℤ_[ℓ] 𝒪 * Module.finrank 𝒪 S : ℕ) : ℕ∞) := by
    calc (e : ℕ∞) * Module.length 𝒪 (S ⧸ 𝔪S)
        ≤ (e : ℕ∞) * Module.length ℤ_[ℓ] (S ⧸ 𝔪S) :=
          mul_le_mul_right (module_length_le_of_algebra ℤ_[ℓ] 𝒪 (S ⧸ 𝔪S)) (e : ℕ∞)
      _ = Module.length ℤ_[ℓ] (S ⧸ 𝔪S ^ e) :=
          (dvr_length_quot_maximalIdeal_pow ℤ_[ℓ] S e).symm
      _ ≤ Module.length ℤ_[ℓ] (S ⧸ Ideal.span {(ℓ : S)}) :=
          Module.length_le_of_surjective
            ((Submodule.factor hspan_ℓ_le).restrictScalars ℤ_[ℓ])
            (Submodule.factor_surjective hspan_ℓ_le)
      _ = ((Module.finrank ℤ_[ℓ] 𝒪 * Module.finrank 𝒪 S : ℕ) : ℕ∞) := by
          rw [hlen_span_ℓ, hrank_mul]
  refine ⟨e, he_pos, he_max, hlen_bound, fun k m hlt x hfx ↦ ?_⟩
  have hind : ∀ t : ℕ, t ≤ m → x ∈ 𝔭.asIdeal ^ t := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ t ih =>
      intro ht1
      have hxt : x ∈ 𝔭.asIdeal ^ t := ih (Nat.le_of_succ_le ht1)
      have hspan_le : Ideal.span {x} ≤ 𝔭.asIdeal ^ t :=
        (Ideal.span_singleton_le_iff_mem _).mpr hxt
      obtain ⟨𝔞, h𝔞⟩ := Ideal.dvd_iff_le.mpr hspan_le
      have h𝔞_le : 𝔞 ≤ 𝔭.asIdeal := by
        by_contra hnot_le
        obtain ⟨a, ha𝔞, ha_not⟩ : ∃ a ∈ 𝔞, a ∉ 𝔭.asIdeal := by
          by_contra! hall
          exact hnot_le hall
        have hfa_not : f a ∉ 𝔪S := by
          rw [hcomap] at ha_not
          exact ha_not
        have hfa_unit : IsUnit (f a) := IsLocalRing.notMem_maximalIdeal.mp hfa_not
        have hmap_𝔞_top : Ideal.map f 𝔞 = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f ha𝔞) hfa_unit
        have hspan_fx : Ideal.span {f x} = 𝔪S ^ (e * t) := by
          calc Ideal.span {f x}
              = Ideal.map f (Ideal.span {x}) := by
                  rw [Ideal.map_span, Set.image_singleton]
            _ = Ideal.map f (𝔭.asIdeal ^ t * 𝔞) := by rw [h𝔞]
            _ = (Ideal.map f 𝔭.asIdeal) ^ t * Ideal.map f 𝔞 := by
                  rw [Ideal.map_mul, Ideal.map_pow]
            _ = 𝔪S ^ (e * t) := by
                  rw [he_max, hmap_𝔞_top, Ideal.mul_top, ← pow_mul]
        have hpow_le : 𝔪S ^ (e * t) ≤ 𝔪S ^ k := by
          rw [← hspan_fx, Ideal.span_singleton_le_iff_mem]
          exact hfx
        have hlen_ge := dvr_ideal_le_iff_length_quot_ge.mp hpow_le
        rw [dvr_length_quot_maximalIdeal_pow S S k,
          dvr_length_quot_maximalIdeal_pow S S (e * t),
          dvr_length_quot_maximalIdeal S, mul_one, mul_one,
          ENat.natCast_le_natCast] at hlen_ge
        have het_lt : e * t < k := hlt t ht1
        omega
      have hx_mem : x ∈ Ideal.span {x} := Ideal.mem_span_singleton_self x
      rw [h𝔞] at hx_mem
      exact Ideal.mul_mono_right h𝔞_le hx_mem
  exact hind m le_rfl

/-- Cayley--Hamilton nonvanishing and finite colength of `hidaCongruenceIdeal lam` for any reduced
finite free algebra `𝕋` over a discrete valuation ring `𝒪`. -/
theorem hidaCongruenceIdeal_ne_bot_of_isReduced {𝒪 𝕋 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module.Finite 𝒪 𝕋] [Module.Free 𝒪 𝕋]
    [IsReduced 𝕋] (lam : 𝕋 →ₐ[𝒪] 𝒪) :
    hidaCongruenceIdeal lam ≠ ⊥ ∧ Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) < ⊤ := by
  classical
  have hpoly_fac : ∀ (n : ℕ) (P : 𝒪[X]), P.natDegree ≤ n → P ≠ 0 →
      ∃ (k : ℕ) (Q : 𝒪[X]), Q.coeff 0 ≠ 0 ∧ P = Polynomial.X ^ k * Q := by
    intro n
    induction n with
    | zero =>
      refine fun P hdeg hP0 ↦ ⟨0, P, fun hc0 ↦ hP0 ?_, by rw [pow_zero, one_mul]⟩
      ext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact hc0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    | succ n ih =>
      intro P hdeg hP0
      by_cases hc0 : P.coeff 0 ≠ 0
      · exact ⟨0, P, hc0, by rw [pow_zero, one_mul]⟩
      · push Not at hc0
        let Q₀ : 𝒪[X] := ∑ m ∈ P.support, Polynomial.monomial (m - 1) (P.coeff m)
        have hXQ₀ : Polynomial.X * Q₀ = P := by
          ext (_ | s)
          · rw [Polynomial.coeff_X_mul_zero, hc0]
          · rw [Polynomial.coeff_X_mul]
            simp only [Q₀, finset_sum_coeff]
            by_cases hs : s + 1 ∈ P.support
            · rw [Finset.sum_eq_single (s + 1)]
              · exact Polynomial.coeff_monomial_same s _
              · intro m hm hne
                have hm0 : m ≠ 0 := fun h0 ↦ (Polynomial.mem_support_iff.mp hm) (h0 ▸ hc0)
                exact Polynomial.coeff_monomial_of_ne _ (show m - 1 ≠ s by omega).symm
              · exact fun hnot ↦ absurd hs hnot
            · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hs]
              intro m hm
              have hm0 : m ≠ 0 := fun h0 ↦ (Polynomial.mem_support_iff.mp hm) (h0 ▸ hc0)
              exact Polynomial.coeff_monomial_of_ne _
                (fun heq ↦ hs ((show m = s + 1 by omega) ▸ hm))
        have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hP0 (by rw [← hXQ₀, h0, mul_zero])
        have hQ₀_deg : Q₀.natDegree ≤ n :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ by
            rw [← Polynomial.coeff_X_mul Q₀ d, hXQ₀]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        obtain ⟨k, Q, hQ0, hQ_eq⟩ := ih Q₀ hQ₀_deg hQ₀_ne
        exact ⟨k + 1, Q, hQ0, by rw [← hXQ₀, hQ_eq, pow_succ', mul_assoc]⟩
  let b := Module.Free.chooseBasis 𝒪 𝕋
  have hkill_elt : ∀ u ∈ heckeAugIdeal lam, ∃ q : 𝕋, u * q = 0 ∧ lam q ≠ 0 := fun u hu ↦ by
    let Mu := Algebra.leftMulMatrix b u
    obtain ⟨k, Q, hQ0, hPQ⟩ :=
      hpoly_fac Mu.charpoly.natDegree Mu.charpoly le_rfl (Matrix.charpoly_monic Mu).ne_zero
    have haeval_P : Polynomial.aeval u Mu.charpoly = 0 := by
      apply Algebra.leftMulMatrix_injective b
      rw [map_zero, ← Polynomial.aeval_algHom_apply (Algebra.leftMulMatrix b) u Mu.charpoly]
      exact Matrix.aeval_self_charpoly Mu
    let q : 𝕋 := Polynomial.aeval u Q
    have huk_q : u ^ k * q = 0 := by
      have hXk : u ^ k = Polynomial.aeval u (Polynomial.X ^ k : 𝒪[X]) := by
        rw [map_pow, Polynomial.aeval_X]
      dsimp only [q]
      rw [hXk, ← map_mul, ← hPQ, haeval_P]
    have hpow_uq : (u * q) ^ (k + 1) = 0 := by
      have hexp : (u * q) ^ (k + 1) = u * (u ^ k * q) * q ^ k := by
        rw [mul_pow, pow_succ']
        ring
      rw [hexp, huk_q, mul_zero, zero_mul]
    have hlam_q : lam q = Q.coeff 0 := by
      dsimp only [q]
      have hlu : lam u = 0 := hu
      rw [← Polynomial.aeval_algHom_apply lam u Q, hlu, Polynomial.aeval_def,
        Polynomial.eval₂_at_zero]
      rfl
    exact ⟨q, eq_zero_of_pow_eq_zero hpow_uq, hlam_q ▸ hQ0⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian ((heckeAugIdeal lam).restrictScalars 𝒪)
  have hs_mem : ∀ x : s, x.1 ∈ heckeAugIdeal lam := fun x ↦ by
    have hmem : x.1 ∈ Submodule.span 𝒪 (s : Set 𝕋) := Submodule.subset_span x.2
    rwa [hs, Submodule.restrictScalars_mem] at hmem
  choose q_of hq_of using fun x : s ↦ hkill_elt x.1 (hs_mem x)
  let a₀ : 𝕋 := ∏ x : s, q_of x
  have ha₀_ann : a₀ ∈ (heckeAugIdeal lam).annihilator := by
    rw [Submodule.mem_annihilator]
    intro y hy
    have hy_span : y ∈ Submodule.span 𝒪 (s : Set 𝕋) := hs.symm ▸ hy
    rw [smul_eq_mul]
    refine Submodule.span_induction (fun z hz ↦ ?_) (mul_zero a₀)
      (fun u v _ _ hu hv ↦ by rw [mul_add, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [Algebra.smul_def, mul_left_comm, hu, mul_zero]) hy_span
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem q_of (Finset.mem_univ (⟨z, hz⟩ : s))
    have hmul_eq : a₀ * z = c * (z * q_of ⟨z, hz⟩) := by
      dsimp only [a₀]
      rw [hc]
      ring
    rw [hmul_eq, (hq_of ⟨z, hz⟩).1, mul_zero]
  have hlam_a₀_ne : lam a₀ ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ (hq_of x).2
  have hη_ne : hidaCongruenceIdeal lam ≠ ⊥ := by
    intro hbot
    have hmem : lam a₀ ∈ hidaCongruenceIdeal lam := Ideal.mem_map_of_mem lam.toRingHom ha₀_ann
    rw [hbot, Ideal.mem_bot] at hmem
    exact hlam_a₀_ne hmem
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨m, hm⟩ := ideal_eq_span_pow_irreducible hη_ne hϖ
  have hm_max : hidaCongruenceIdeal lam = IsLocalRing.maximalIdeal 𝒪 ^ m := by
    rw [hm, (irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow]
  refine ⟨hη_ne, ?_⟩
  rw [(Submodule.quotEquivOfEq _ _ hm_max).length_eq,
    dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 m, dvr_length_quot_maximalIdeal 𝒪, mul_one]
  exact ENat.natCast_lt_top m

/-- Wedderburn--Cayley--Hamilton DVR subdirect colength transfer converting
`IsAdmissibleDvrSpinorHecke` into `IsSubdirectSpinorHecke` at $\mathbb{Z}_\ell$-rank factor
`Module.finrank ℤ_[ℓ] 𝒪`. -/
theorem isSubdirectSpinorHecke_of_dvrFitting {𝒪 𝕋 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪]
    [Module.Free ℤ_[ℓ] 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module.Finite 𝒪 𝕋] [Module.Free 𝒪 𝕋]
    [IsReduced 𝕋] (lam : 𝕋 →ₐ[𝒪] 𝒪) (F : SpinorPacketFamily) (D : DvrSpinorHeckeCarrier 𝒪 F) :
    IsAdmissibleDvrSpinorHecke ℓ lam F D →
      IsSubdirectSpinorHecke ℓ (Module.finrank ℤ_[ℓ] 𝒪) lam F := by
  intro hadm
  obtain ⟨hη_ne, hη_lt⟩ := hidaCongruenceIdeal_ne_bot_of_isReduced lam
  rcases hadm with
    ⟨hDom_inst, hDvr_inst, hFin_inst, hFree_inst, hfd, hℓp, hDvr, ιCusp, heckeOp, hι_inj,
      hT_ev, hcong_ev⟩
  let _ := hDom_inst
  let _ := hDvr_inst
  let _ := hFin_inst
  let _ := hFree_inst
  classical
  let I : Ideal 𝕋 := heckeAugIdeal lam
  let J : Ideal 𝕋 := I.annihilator
  let Φ : 𝕋 →ₐ[𝒪] ∀ i : Fin F.numPkts, D.localDvr i := ιCusp.comp (Ideal.Quotient.mkₐ 𝒪 J)
  have hker_Φ : ∀ t : 𝕋, Φ t = 0 ↔ t ∈ J := fun t ↦ by
    change ιCusp (Ideal.Quotient.mk J t) = 0 ↔ t ∈ J
    rw [← map_zero ιCusp, hι_inj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let Φ_i : (i : Fin F.numPkts) → (𝕋 →ₐ[𝒪] D.localDvr i) :=
    fun i ↦ (Pi.evalAlgHom 𝒪 D.localDvr i).comp Φ
  let A : (i : Fin F.numPkts) → Ideal (D.localDvr i) := fun i ↦ Ideal.map (Φ_i i).toRingHom I
  have hlam_surj : Function.Surjective lam.toRingHom := fun r ↦ ⟨algebraMap 𝒪 𝕋 r, lam.commutes r⟩
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hη_ne
  rw [hidaCongruenceIdeal_eq_map] at hc₀_mem
  obtain ⟨a₀, ha₀_J, hlam_a₀⟩ :=
    (Ideal.mem_map_iff_of_surjective lam.toRingHom hlam_surj).mp hc₀_mem
  have hlam_a₀' : lam a₀ = c₀ := hlam_a₀
  have hA_ne : ∀ i : Fin F.numPkts, A i ≠ ⊥ := fun i hbot ↦ by
    let u₀ : 𝕋 := algebraMap 𝒪 𝕋 c₀ - a₀
    have hu₀_I : u₀ ∈ I := by
      change lam (algebraMap 𝒪 𝕋 c₀ - a₀) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hlam_a₀', sub_self]
    have hΦ_u₀ : Φ_i i u₀ = algebraMap 𝒪 (D.localDvr i) c₀ := by
      change Φ (algebraMap 𝒪 𝕋 c₀ - a₀) i = _
      rw [map_sub, Pi.sub_apply, (hker_Φ a₀).mpr ha₀_J, Pi.zero_apply, sub_zero]
      exact (Φ_i i).commutes c₀
    have hmem_bot : algebraMap 𝒪 (D.localDvr i) c₀ ∈ A i :=
      hΦ_u₀ ▸ Ideal.mem_map_of_mem (Φ_i i).toRingHom hu₀_I
    rw [hbot, Submodule.mem_bot] at hmem_bot
    have hsmul0 : c₀ • (1 : D.localDvr i) = 0 := by rwa [Algebra.smul_def, mul_one]
    exact smul_ne_zero hc₀_ne one_ne_zero hsmul0
  let ϖ : (i : Fin F.numPkts) → D.localDvr i := fun i ↦ (exists_irreducible (D.localDvr i)).choose
  have hϖ : ∀ i : Fin F.numPkts, Irreducible (ϖ i) :=
    fun i ↦ (exists_irreducible (D.localDvr i)).choose_spec
  have hmax_i : ∀ i : Fin F.numPkts, IsLocalRing.maximalIdeal (D.localDvr i) = Ideal.span {ϖ i} :=
    fun i ↦ (irreducible_iff_uniformizer (ϖ i)).mp (hϖ i)
  let k_exp : Fin F.numPkts → ℕ :=
    fun i ↦ (ideal_eq_span_pow_irreducible (hA_ne i) (hϖ i)).choose
  have hk_exp : ∀ i : Fin F.numPkts, A i = Ideal.span {ϖ i ^ k_exp i} :=
    fun i ↦ (ideal_eq_span_pow_irreducible (hA_ne i) (hϖ i)).choose_spec
  have hex_gen : ∀ i : Fin F.numPkts,
      ∃ u ∈ I, Ideal.span {Φ_i i u} = Ideal.span {ϖ i ^ k_exp i} := fun i ↦ by
    by_contra! hall_ne
    have hA_le_succ : A i ≤ Ideal.span {ϖ i ^ (k_exp i + 1)} := by
      rw [Ideal.map_le_iff_le_comap]
      intro u huI
      rw [Ideal.mem_comap]
      change Φ_i i u ∈ Ideal.span {ϖ i ^ (k_exp i + 1)}
      by_cases h0 : Φ_i i u = 0
      · exact h0 ▸ Submodule.zero_mem _
      · have hne_b : Ideal.span {Φ_i i u} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h0
        obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible hne_b (hϖ i)
        have hle_k : Ideal.span {ϖ i ^ n} ≤ Ideal.span {ϖ i ^ k_exp i} := by
          rw [← hn, ← hk_exp i, Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_map_of_mem (Φ_i i).toRingHom huI
        have hlen_le := dvr_ideal_le_iff_length_quot_ge.mp hle_k
        have h1 : Ideal.span {ϖ i ^ n} = IsLocalRing.maximalIdeal (D.localDvr i) ^ n := by
          rw [hmax_i i, Ideal.span_singleton_pow]
        have h2 : Ideal.span {ϖ i ^ k_exp i} =
            IsLocalRing.maximalIdeal (D.localDvr i) ^ k_exp i := by
          rw [hmax_i i, Ideal.span_singleton_pow]
        rw [(Submodule.quotEquivOfEq _ _ h1).length_eq,
          (Submodule.quotEquivOfEq _ _ h2).length_eq,
          dvr_length_quot_maximalIdeal_pow (D.localDvr i) (D.localDvr i) n,
          dvr_length_quot_maximalIdeal_pow (D.localDvr i) (D.localDvr i) (k_exp i),
          dvr_length_quot_maximalIdeal (D.localDvr i), mul_one, mul_one,
          ENat.natCast_le_natCast] at hlen_le
        have hne_nk : n ≠ k_exp i := fun hnk ↦ hall_ne u huI (hnk ▸ hn)
        have hpow_le : Ideal.span {ϖ i ^ n} ≤ Ideal.span {ϖ i ^ (k_exp i + 1)} :=
          Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (ϖ i) (by omega))
        exact hpow_le (hn ▸ Ideal.mem_span_singleton_self _)
    rw [hk_exp i] at hA_le_succ
    have hlen_bad := dvr_ideal_le_iff_length_quot_ge.mp hA_le_succ
    have h1 : Ideal.span {ϖ i ^ k_exp i} = IsLocalRing.maximalIdeal (D.localDvr i) ^ k_exp i := by
      rw [hmax_i i, Ideal.span_singleton_pow]
    have h2 : Ideal.span {ϖ i ^ (k_exp i + 1)} =
        IsLocalRing.maximalIdeal (D.localDvr i) ^ (k_exp i + 1) := by
      rw [hmax_i i, Ideal.span_singleton_pow]
    rw [(Submodule.quotEquivOfEq _ _ h1).length_eq,
      (Submodule.quotEquivOfEq _ _ h2).length_eq,
      dvr_length_quot_maximalIdeal_pow (D.localDvr i) (D.localDvr i) (k_exp i),
      dvr_length_quot_maximalIdeal_pow (D.localDvr i) (D.localDvr i) (k_exp i + 1),
      dvr_length_quot_maximalIdeal (D.localDvr i), mul_one, mul_one,
      ENat.natCast_le_natCast] at hlen_bad
    omega
  let u_gen : Fin F.numPkts → 𝕋 := fun i ↦ (hex_gen i).choose
  have hu_I : ∀ i : Fin F.numPkts, u_gen i ∈ I := fun i ↦ (hex_gen i).choose_spec.1
  have hu_span : ∀ i : Fin F.numPkts,
      Ideal.span {Φ_i i (u_gen i)} = Ideal.span {ϖ i ^ k_exp i} :=
    fun i ↦ (hex_gen i).choose_spec.2
  let U_poly : 𝕋[X] := ∑ j : Fin F.numPkts, Polynomial.C (u_gen j) * Polynomial.X ^ (j : ℕ)
  let b_loc : (i : Fin F.numPkts) →
      Module.Basis (Fin (Module.finrank 𝒪 (D.localDvr i))) 𝒪 (D.localDvr i) :=
    fun i ↦ Module.finBasis 𝒪 (D.localDvr i)
  have hQ_fac : ∀ i : Fin F.numPkts, ∃ Q : (D.localDvr i)[X], IsUnit (Q.coeff (i : ℕ)) ∧
      (Polynomial.mapRingHom (Φ_i i).toRingHom) U_poly =
        Polynomial.C (ϖ i ^ k_exp i) * Q := fun i ↦ by
    have hmem_ij : ∀ j : Fin F.numPkts, Φ_i i (u_gen j) ∈ Ideal.span {ϖ i ^ k_exp i} := fun j ↦ by
      rw [← hk_exp i]
      exact Ideal.mem_map_of_mem (Φ_i i).toRingHom (hu_I j)
    obtain ⟨u_unit, hu_unit⟩ := Ideal.span_singleton_eq_span_singleton.mp (hu_span i).symm
    let coeffQ : Fin F.numPkts → D.localDvr i := fun j ↦
      if j = i then (u_unit : D.localDvr i) else (Ideal.mem_span_singleton.mp (hmem_ij j)).choose
    have hcoeffQ : ∀ j : Fin F.numPkts, Φ_i i (u_gen j) = ϖ i ^ k_exp i * coeffQ j := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simpa [coeffQ] using hu_unit.symm
      · simp only [coeffQ, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        exact (Ideal.mem_span_singleton.mp (hmem_ij j)).choose_spec
    let Q : (D.localDvr i)[X] :=
      ∑ j : Fin F.numPkts, Polynomial.C (coeffQ j) * Polynomial.X ^ (j : ℕ)
    refine ⟨Q, ?_, ?_⟩
    · have hQi : Q.coeff (i : ℕ) = (u_unit : D.localDvr i) := by
        simp only [Q, finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp [coeffQ]
        · intro j _ hji
          simp [show ¬ ((i : ℕ) = (j : ℕ)) from fun h ↦ hji (Fin.ext h.symm)]
        · exact fun hnot ↦ absurd (Finset.mem_univ i) hnot
      exact hQi ▸ u_unit.isUnit
    · rw [Polynomial.coe_mapRingHom]
      simp only [U_poly, Q, Polynomial.map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        ← mul_assoc, ← Polynomial.C_mul, ← hcoeffQ j]
      rfl
  let Q_loc : (i : Fin F.numPkts) → (D.localDvr i)[X] := fun i ↦ (hQ_fac i).choose
  have hQ_unit : ∀ i : Fin F.numPkts, IsUnit ((Q_loc i).coeff (i : ℕ)) :=
    fun i ↦ (hQ_fac i).choose_spec.1
  have hQ_eq : ∀ i : Fin F.numPkts,
      (Polynomial.mapRingHom (Φ_i i).toRingHom) U_poly =
        Polynomial.C (ϖ i ^ k_exp i) * Q_loc i :=
    fun i ↦ (hQ_fac i).choose_spec.2
  let M_loc : (i : Fin F.numPkts) →
      Matrix (Fin (Module.finrank 𝒪 (D.localDvr i)))
        (Fin (Module.finrank 𝒪 (D.localDvr i))) 𝒪[X] :=
    fun i ↦ polyLeftMulRingHom (b_loc i) ((Polynomial.mapRingHom (Φ_i i).toRingHom) U_poly)
  let P_loc : Fin F.numPkts → (𝒪[X])[X] := fun i ↦ (M_loc i).charpoly
  have hkill_i : ∀ i : Fin F.numPkts,
      Polynomial.eval₂ (Polynomial.mapRingHom (algebraMap 𝒪 (D.localDvr i)))
        ((Polynomial.mapRingHom (Φ_i i).toRingHom) U_poly) (P_loc i) = 0 := fun i ↦ by
    apply polyLeftMulRingHom_injective (b_loc i)
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (polyLeftMulRingHom (b_loc i)).comp
        (Polynomial.mapRingHom (algebraMap 𝒪 (D.localDvr i))) = algebraMap 𝒪[X] _ :=
      RingHom.ext fun f ↦ polyLeftMulRingHom_map_algebraMap (b_loc i) f
    rw [hcomp]
    exact Matrix.aeval_self_charpoly (M_loc i)
  let P_tot : (𝒪[X])[X] := ∏ i : Fin F.numPkts, P_loc i
  let V_poly : 𝕋[X] := Polynomial.eval₂ (Polynomial.mapRingHom (algebraMap 𝒪 𝕋)) U_poly P_tot
  have hV_J : ∀ d : ℕ, V_poly.coeff d ∈ J := fun d ↦ by
    rw [← hker_Φ]
    ext i
    rw [Pi.zero_apply]
    have hcoeff_map : Φ (V_poly.coeff d) i = (V_poly.map (Φ_i i).toRingHom).coeff d :=
      (Polynomial.coeff_map (Φ_i i).toRingHom d).symm
    rw [hcoeff_map, ← Polynomial.coe_mapRingHom]
    have hmapV : (Polynomial.mapRingHom (Φ_i i).toRingHom) V_poly = 0 := by
      simp only [V_poly]
      rw [Polynomial.hom_eval₂]
      have hcomp_alg : (Polynomial.mapRingHom (Φ_i i).toRingHom).comp
          (Polynomial.mapRingHom (algebraMap 𝒪 𝕋)) =
            Polynomial.mapRingHom (algebraMap 𝒪 (D.localDvr i)) := by
        ext r
        · simp
        · simp
      rw [hcomp_alg]
      let evRing : (𝒪[X])[X] →+* (D.localDvr i)[X] :=
        Polynomial.eval₂RingHom (Polynomial.mapRingHom (algebraMap 𝒪 (D.localDvr i)))
          ((Polynomial.mapRingHom (Φ_i i).toRingHom) U_poly)
      change evRing P_tot = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hkill_i i)
    rw [hmapV, Polynomial.coeff_zero]
  have hlam_U0 : (Polynomial.mapRingHom lam.toRingHom) U_poly = 0 := by
    rw [Polynomial.coe_mapRingHom]
    simp only [U_poly, Polynomial.map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      show lam.toRingHom (u_gen j) = 0 from hu_I j, map_zero, zero_mul]
  have hlam_V : (Polynomial.mapRingHom lam.toRingHom) V_poly =
      ∏ i : Fin F.numPkts, (P_loc i).coeff 0 := by
    simp only [V_poly]
    rw [Polynomial.hom_eval₂, hlam_U0]
    have hcomp_id : (Polynomial.mapRingHom lam.toRingHom).comp
        (Polynomial.mapRingHom (algebraMap 𝒪 𝕋)) = RingHom.id 𝒪[X] := by
      ext r
      · simp
      · simp
    rw [hcomp_id]
    let ev0 : (𝒪[X])[X] →+* 𝒪[X] := Polynomial.eval₂RingHom (RingHom.id 𝒪[X]) 0
    change ev0 P_tot = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (Polynomial.coeff_zero_eq_eval_zero (P_loc i)).symm
  let D₀ : 𝒪 := ∏ i : Fin F.numPkts, ((Algebra.leftMulMatrix (b_loc i)) (ϖ i ^ k_exp i)).det
  let R_tot : 𝒪[X] := ∏ i : Fin F.numPkts, (polyLeftMulRingHom (b_loc i) (Q_loc i)).det
  let sign_tot : 𝒪 := ∏ i : Fin F.numPkts, (-1 : 𝒪) ^ Module.finrank 𝒪 (D.localDvr i)
  have hdet_fac : Polynomial.C sign_tot * (Polynomial.mapRingHom lam.toRingHom) V_poly =
      Polynomial.C D₀ * R_tot := by
    rw [hlam_V, show Polynomial.C sign_tot = _ from map_prod Polynomial.C _ _,
      show Polynomial.C D₀ = _ from map_prod Polynomial.C _ _,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsign_det := Matrix.det_eq_sign_charpoly_coeff (M_loc i)
    rw [Fintype.card_fin] at hsign_det
    have hC_neg : Polynomial.C ((-1 : 𝒪) ^ Module.finrank 𝒪 (D.localDvr i)) =
        (-1 : 𝒪[X]) ^ Module.finrank 𝒪 (D.localDvr i) := by rw [map_pow, map_neg, map_one]
    rw [hC_neg, ← hsign_det]
    dsimp only [M_loc]
    rw [hQ_eq i, map_mul, Matrix.det_mul, polyLeftMulRingHom_C, ← RingHom.map_det]
  have hR_unit : ∃ d : ℕ, IsUnit (R_tot.coeff d) := by
    set 𝔪O := IsLocalRing.maximalIdeal 𝒪
    let _ : Field (𝒪 ⧸ 𝔪O) := Ideal.Quotient.field 𝔪O
    let πO : 𝒪 →+* (𝒪 ⧸ 𝔪O) := Ideal.Quotient.mk 𝔪O
    have hfac_ne : ∀ i : Fin F.numPkts,
        ((polyLeftMulRingHom (b_loc i) (Q_loc i)).det).map πO ≠ 0 := fun i h0 ↦ by
      obtain ⟨d_i, hd_i⟩ := exists_isUnit_coeff_det_polyLeftMul (b_loc i) (hQ_unit i)
      have hc0 : πO (((polyLeftMulRingHom (b_loc i) (Q_loc i)).det).coeff d_i) = 0 := by
        simpa using congrArg (fun p ↦ p.coeff d_i) h0
      exact (Ideal.IsPrime.ne_top inferInstance)
        (Ideal.eq_top_of_isUnit_mem 𝔪O ((Ideal.Quotient.eq_zero_iff_mem).mp hc0) hd_i)
    have hR_map_ne : R_tot.map πO ≠ 0 := by
      change (Polynomial.mapRingHom πO) R_tot ≠ 0
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfac_ne i
    obtain ⟨d, hd_ne⟩ : ∃ d : ℕ, (R_tot.map πO).coeff d ≠ 0 := by
      by_contra! hall0
      apply hR_map_ne
      ext d
      rw [Polynomial.coeff_zero]
      exact hall0 d
    refine ⟨d, IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ hd_ne ?_⟩
    rw [Polynomial.coeff_map]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  obtain ⟨d_u, ⟨uR, huR⟩⟩ := hR_unit
  have hD₀_mem : D₀ ∈ hidaCongruenceIdeal lam := by
    have hcoeff_d := congrArg (fun p ↦ p.coeff d_u) hdet_fac
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, ← huR] at hcoeff_d
    change sign_tot * lam (V_poly.coeff d_u) = D₀ * (uR : 𝒪) at hcoeff_d
    have hlam_mem : lam (V_poly.coeff d_u) ∈ hidaCongruenceIdeal lam :=
      Ideal.mem_map_of_mem lam.toRingHom (hV_J d_u)
    have hD₀_eq : D₀ = (sign_tot * lam (V_poly.coeff d_u)) * (↑uR⁻¹ : 𝒪) := by
      calc D₀ = (D₀ * (uR : 𝒪)) * (↑uR⁻¹ : 𝒪) := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = (sign_tot * lam (V_poly.coeff d_u)) * (↑uR⁻¹ : 𝒪) := by rw [hcoeff_d]
    rw [hD₀_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hlam_mem)
  have hlen_η_le : Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ≤
      ∑ i : Fin F.numPkts,
        (k_exp i : ℕ∞) *
          Module.length 𝒪 (D.localDvr i ⧸ IsLocalRing.maximalIdeal (D.localDvr i)) := by
    calc Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam)
        ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {D₀}) :=
          dvr_ideal_le_iff_length_quot_ge.mp ((Ideal.span_singleton_le_iff_mem _).mpr hD₀_mem)
      _ = ∑ i : Fin F.numPkts,
            Module.length 𝒪
              (𝒪 ⧸ Ideal.span {((Algebra.leftMulMatrix (b_loc i)) (ϖ i ^ k_exp i)).det}) :=
          dvr_length_quot_span_prod _ _
      _ = ∑ i : Fin F.numPkts, Module.length 𝒪 (D.localDvr i ⧸ Ideal.span {ϖ i ^ k_exp i}) :=
          Finset.sum_congr rfl fun i _ ↦
            length_quot_span_det_leftMulMatrix_eq (b_loc i) (pow_ne_zero (k_exp i) (hϖ i).ne_zero)
      _ = ∑ i : Fin F.numPkts,
            (k_exp i : ℕ∞) *
              Module.length 𝒪 (D.localDvr i ⧸ IsLocalRing.maximalIdeal (D.localDvr i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpow_i : Ideal.span {ϖ i ^ k_exp i} =
              IsLocalRing.maximalIdeal (D.localDvr i) ^ k_exp i := by
            rw [hmax_i i, Ideal.span_singleton_pow]
          rw [((Submodule.quotEquivOfEq _ _ hpow_i).restrictScalars 𝒪).length_eq,
            dvr_length_quot_maximalIdeal_pow 𝒪 (D.localDvr i) (k_exp i)]
  have hded : ∀ i : Fin F.numPkts, ∃ e : ℕ, 1 ≤ e ∧
      (e : ℕ∞) * Module.length 𝒪 (D.localDvr i ⧸ IsLocalRing.maximalIdeal (D.localDvr i)) ≤
        ((Module.finrank ℤ_[ℓ] 𝒪 * Module.finrank 𝒪 (D.localDvr i) : ℕ) : ℕ∞) ∧
      ∀ (k m : ℕ), (∀ t : ℕ, t < m → e * t < k) → ∀ x : 𝓞 (F.coeffField i),
        D.intToLocal i x ∈ IsLocalRing.maximalIdeal (D.localDvr i) ^ k →
          x ∈ (D.globalPrime i).asIdeal ^ m := fun i ↦ by
    have _ : FiniteDimensional ℚ (F.coeffField i) := hfd i
    have _ : NumberField (F.coeffField i) := NumberField.mk
    obtain ⟨e, he1, _, hlen_e, htr⟩ :=
      dedekind_to_localDvr_transfer (𝒪 := 𝒪) (D.globalPrime i) (D.intToLocal i)
        (hℓp i) (hDvr i).2
    exact ⟨e, he1, hlen_e, htr⟩
  let e_ram : Fin F.numPkts → ℕ := fun i ↦ (hded i).choose
  have he_pos : ∀ i : Fin F.numPkts, 1 ≤ e_ram i := fun i ↦ (hded i).choose_spec.1
  have he_len : ∀ i : Fin F.numPkts,
      (e_ram i : ℕ∞) * Module.length 𝒪 (D.localDvr i ⧸ IsLocalRing.maximalIdeal (D.localDvr i)) ≤
        ((Module.finrank ℤ_[ℓ] 𝒪 * Module.finrank 𝒪 (D.localDvr i) : ℕ) : ℕ∞) :=
    fun i ↦ (hded i).choose_spec.2.1
  have he_tr : ∀ (i : Fin F.numPkts) (k m : ℕ), (∀ t : ℕ, t < m → e_ram i * t < k) →
      ∀ x : 𝓞 (F.coeffField i),
        D.intToLocal i x ∈ IsLocalRing.maximalIdeal (D.localDvr i) ^ k →
          x ∈ (D.globalPrime i).asIdeal ^ m := fun i ↦ (hded i).choose_spec.2.2
  let m_exp : Fin F.numPkts → ℕ := fun i ↦ (k_exp i + e_ram i - 1) / e_ram i
  have hk_le_em : ∀ i : Fin F.numPkts, k_exp i ≤ e_ram i * m_exp i := fun i ↦ by
    have hdiv := Nat.div_add_mod (k_exp i + e_ram i - 1) (e_ram i)
    have hmod := Nat.mod_lt (k_exp i + e_ram i - 1) (he_pos i)
    change k_exp i ≤ e_ram i * ((k_exp i + e_ram i - 1) / e_ram i)
    omega
  have hceil_lt : ∀ (i : Fin F.numPkts) (t : ℕ), t < m_exp i → e_ram i * t < k_exp i :=
    fun i t ht ↦ by
      have hpos : 0 < e_ram i := he_pos i
      have hdiv := Nat.div_add_mod (k_exp i + e_ram i - 1) (e_ram i)
      have hle_mul : e_ram i * (t + 1) ≤ e_ram i * m_exp i := Nat.mul_le_mul_left (e_ram i) ht
      have hmul_add : e_ram i * (t + 1) = e_ram i * t + e_ram i := by ring
      change e_ram i * t < k_exp i
      dsimp only [m_exp] at hle_mul
      omega
  have htot_enat : Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ≤
      ((Module.finrank ℤ_[ℓ] 𝒪 *
        ∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i) * m_exp i : ℕ) : ℕ∞) := by
    calc Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam)
        ≤ ∑ i : Fin F.numPkts,
            (k_exp i : ℕ∞) *
              Module.length 𝒪 (D.localDvr i ⧸ IsLocalRing.maximalIdeal (D.localDvr i)) := hlen_η_le
      _ ≤ ∑ i : Fin F.numPkts,
            ((Module.finrank ℤ_[ℓ] 𝒪 *
              Module.finrank ℚ (F.coeffField i) * m_exp i : ℕ) : ℕ∞) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hk_cast : (k_exp i : ℕ∞) ≤ (e_ram i : ℕ∞) * (m_exp i : ℕ∞) := by
            rw [← Nat.cast_mul, ENat.natCast_le_natCast]
            exact hk_le_em i
          calc (k_exp i : ℕ∞) *
                Module.length 𝒪 (D.localDvr i ⧸ IsLocalRing.maximalIdeal (D.localDvr i))
              ≤ ((e_ram i : ℕ∞) * (m_exp i : ℕ∞)) *
                  Module.length 𝒪 (D.localDvr i ⧸ IsLocalRing.maximalIdeal (D.localDvr i)) :=
                mul_le_mul_left hk_cast _
            _ = ((e_ram i : ℕ∞) *
                  Module.length 𝒪 (D.localDvr i ⧸ IsLocalRing.maximalIdeal (D.localDvr i))) *
                  (m_exp i : ℕ∞) := by ac_rfl
            _ ≤ ((Module.finrank ℤ_[ℓ] 𝒪 * Module.finrank 𝒪 (D.localDvr i) : ℕ) : ℕ∞) *
                  (m_exp i : ℕ∞) := mul_le_mul_left (he_len i) _
            _ ≤ ((Module.finrank ℤ_[ℓ] 𝒪 *
                  Module.finrank ℚ (F.coeffField i) * m_exp i : ℕ) : ℕ∞) := by
                rw [← Nat.cast_mul, ENat.natCast_le_natCast]
                exact Nat.mul_le_mul_right (m_exp i) (Nat.mul_le_mul_left _ (hDvr i).1)
      _ = ((Module.finrank ℤ_[ℓ] 𝒪 *
            ∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i) * m_exp i : ℕ) : ℕ∞) := by
          rw [← Nat.cast_sum, Finset.mul_sum]
          exact congrArg Nat.cast (Finset.sum_congr rfl fun i _ ↦ by ring)
  refine ⟨hη_ne, hη_lt, hfd, D.globalPrime, m_exp, htot_enat, fun i ↦ ⟨hℓp i, ?_⟩⟩
  intro q hq hqN
  obtain ⟨ζ₁, ζ₂, hfin₁, hfin₂, hcong_q⟩ := hcong_ev hq hqN i
  refine ⟨ζ₁, ζ₂, hfin₁, hfin₂, he_tr i (k_exp i) (m_exp i) (hceil_lt i) _ ?_⟩
  have hdiff_I : heckeOp q - algebraMap 𝒪 𝕋 (lam (heckeOp q)) ∈ I := by
    change lam (heckeOp q - algebraMap 𝒪 𝕋 (lam (heckeOp q))) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hΦ_diff : Φ_i i (heckeOp q - algebraMap 𝒪 𝕋 (lam (heckeOp q))) =
      D.intToLocal i (spinorCongruenceElt F.weightParam (F.spinorTrace i) ζ₁ ζ₂ q) := by
    change ιCusp (Ideal.Quotient.mk J (heckeOp q - algebraMap 𝒪 𝕋 (lam (heckeOp q)))) i = _
    rw [map_sub, map_sub, Pi.sub_apply, hT_ev i q, hcong_q, ← map_sub (D.intToLocal i)]
    rfl
  have hmem_A : D.intToLocal i (spinorCongruenceElt F.weightParam (F.spinorTrace i) ζ₁ ζ₂ q) ∈
      A i := hΦ_diff ▸ Ideal.mem_map_of_mem (Φ_i i).toRingHom hdiff_I
  have hA_max : A i = IsLocalRing.maximalIdeal (D.localDvr i) ^ k_exp i := by
    rw [hk_exp i, hmax_i i, Ideal.span_singleton_pow]
  rwa [hA_max] at hmem_A

end PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer

end
