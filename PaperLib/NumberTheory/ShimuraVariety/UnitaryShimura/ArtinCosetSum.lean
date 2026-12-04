/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LayerCakeSum
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserPsiBound
import PaperLib.NumberTheory.Sieve.BrunTitchmarshBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.UpperNumbering
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Artin Reciprocity Character-Coset Jet Decomposition on Abelian CM Extensions

Proves `IsArtinJetDecomposition` (`isArtinJetDecomposition_of_artinLift`) for `jetAvg -
  krLayerCakeSum` across
subgroups `H_sub ≤ cmInflatedSubgroup ιK` of finite-place unramified abelian CM extensions `E / ℚ`
realizing `IsArtinFrobeniusLift` (J. Neukirch, *Algebraic Number Theory*, 1999, Ch. VI,
§§5–7, and P. Colmez, *Ann. of Math.* (2) **138** (1993), §2, `\label{sec:p1b-arjd-main}`).
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuasiCanonicalModuli
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LayerCakeSum
open scoped AdicCompletionExtension BigOperators IsMulCommutative NumberField Pointwise Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ArtinCosetSum

/-! ### 0. Artin Reciprocity Character-Coset Decomposition Predicate -/

/-- Artin reciprocity character-coset decomposition of `jetAvg - krLayerCakeSum` modulo `cond`. -/
@[expose] def IsArtinJetDecomposition.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : Prop :=
  ∃ (cosetWeight : ZMod cond → (E ≃ₐ[ℚ] E) → ℝ) (ramifiedJetErr : ℝ),
    (∀ z : ZMod cond, ∑ τ ∈ cmSet ιK, cosetWeight z τ = 0) ∧
    (∀ (z : ZMod cond) (τ : E ≃ₐ[ℚ] E), |cosetWeight z τ| ≤ 2 / ((cmSet ιK).card : ℝ)) ∧
    |ramifiedJetErr| ≤ 4 * (K_ord : ℝ) * Real.log (((NumberField.discr E).natAbs + 2 : ℕ) : ℝ) ∧
    jetAvg ιK H_sub K_ord K_ord ν - krLayerCakeSum D hD ιK K_ord ν =
      ramifiedJetErr +
        ∑ τ ∈ cmSet ιK,
          ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
            ∑ p ∈ (Finset.range (K_ord / k + 1)).filter (fun p ↦ p.Prime ∧ Nat.Coprime p cond),
              ∑ i ∈ Finset.Icc 1 (K_ord / k),
                if p ^ i ≤ K_ord / k then
                  cosetWeight ((p : ZMod cond) ^ i) τ * Real.log (p : ℝ)
                else 0

/-! ### 1. Abelian Frobenius–Inertia Coset Rigidity and Artin Pullback Powers -/

/-- Finite set of Galois automorphisms in the inertia subgroup at some prime above `p`. -/
@[expose] noncomputable def inertiaFinset (E : Type*) [Field E] [NumberField E] (p : ℕ) :
    Finset (E ≃ₐ[ℚ] E) :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  @filter (E ≃ₐ[ℚ] E) (fun u ↦ ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
    RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)))
    (Classical.decPred _) (@univ (E ≃ₐ[ℚ] E) instFT)

/-- Definitional unfolding of `inertiaFinset`. -/
theorem inertiaFinset_def (E : Type*) [Field E] [NumberField E] (p : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    inertiaFinset E p = @filter (E ≃ₐ[ℚ] E) (fun u ↦ ∃ P : HeightOneSpectrum (𝓞 E),
      (p : 𝓞 E) ∈ P.asIdeal ∧
      RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)))
      (Classical.decPred _) (@univ (E ≃ₐ[ℚ] E) instFT) := rfl

/-- Membership characterization for `inertiaFinset`. -/
theorem mem_inertiaFinset_iff {E : Type*} [Field E] [NumberField E] {p : ℕ}
    {u : E ≃ₐ[ℚ] E} : u ∈ inertiaFinset E p ↔ ∃ P : HeightOneSpectrum (𝓞 E),
      (p : 𝓞 E) ∈ P.asIdeal ∧
      RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  rw [inertiaFinset_def, @mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@mem_univ _ instFT u, h⟩⟩

/-- Cardinality of `inertiaFinset E p` coincides with `primeInertiaOrder E p`. -/
@[simp]
theorem card_inertiaFinset_eq_primeInertiaOrder (E : Type*) [Field E] [NumberField E] (p : ℕ) :
    (inertiaFinset E p).card = primeInertiaOrder E p := by
  rw [primeInertiaOrder_def, ← Nat.card_congr
    ⟨fun x : {u // u ∈ inertiaFinset E p} ↦ ⟨x.1, mem_inertiaFinset_iff.mp x.2⟩,
      fun x ↦ ⟨x.1, mem_inertiaFinset_iff.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem exists_primeIdeal_above_natPrime (E : Type*) [Field E] [NumberField E] {p : ℕ}
    (hp : p.Prime) : ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal := by
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  obtain ⟨P, hP⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E) v
  have hmem : (p : 𝓞 ℚ) ∈ (P.under (𝓞 ℚ)).asIdeal := by
    rw [hP, Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hv]
  exact ⟨P, by simpa [HeightOneSpectrum.under, Ideal.mem_comap] using hmem⟩

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem liesOver_span_int_of_prime_mem {E : Type*} [Field E] {p : ℕ}
    (hp : p.Prime) (P : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal) :
    P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
  ⟨(PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible).eq_of_le
    (Ideal.comap_ne_top _ P.isPrime.ne_top)
    (by rwa [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, eq_intCast, Int.cast_natCast])⟩

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem liesOver_span_ratInt_of_prime_mem {E : Type*} [Field E] [NumberField E] {p : ℕ}
    (hp : p.Prime) (P : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal) :
    P.asIdeal.LiesOver (Ideal.span {(p : 𝓞 ℚ)}) :=
  ⟨by rw [P.asIdeal.under_ringOfIntegers_rat_eq_map,
      ← (liesOver_span_int_of_prime_mem hp P hpP).over, Ideal.map_span, Set.image_singleton,
      eq_intCast, Int.cast_natCast]⟩

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
private theorem mapAlgEquiv_mul_eq {E : Type*} [Field E] [NumberField E] (a b : E ≃ₐ[ℚ] E) :
    RingOfIntegers.mapAlgEquiv (a * b) =
      RingOfIntegers.mapAlgEquiv a * RingOfIntegers.mapAlgEquiv b :=
  AlgEquiv.ext fun _ ↦ Subtype.ext rfl

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
private theorem mapAlgEquiv_inv_eq {E : Type*} [Field E] [NumberField E] (a : E ≃ₐ[ℚ] E) :
    RingOfIntegers.mapAlgEquiv a⁻¹ = (RingOfIntegers.mapAlgEquiv a)⁻¹ :=
  AlgEquiv.ext fun _ ↦ Subtype.ext rfl

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
private theorem mapAlgEquiv_pow_eq {E : Type*} [Field E] [NumberField E] (a : E ≃ₐ[ℚ] E) :
    ∀ n : ℕ, RingOfIntegers.mapAlgEquiv (a ^ n) = (RingOfIntegers.mapAlgEquiv a) ^ n
  | 0 => AlgEquiv.ext fun _ ↦ Subtype.ext rfl
  | n + 1 => by rw [pow_succ, pow_succ, mapAlgEquiv_mul_eq, mapAlgEquiv_pow_eq a n]

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem mem_inertia_single_prime_iff {E : Type*} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime) (P₀ : HeightOneSpectrum (𝓞 E))
    (hpP₀ : (p : 𝓞 E) ∈ P₀.asIdeal) (w : E ≃ₐ[ℚ] E) :
    w ∈ inertiaFinset E p ↔
      RingOfIntegers.mapAlgEquiv w ∈ P₀.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
  rw [mem_inertiaFinset_iff]
  refine ⟨fun ⟨P, hpP, hwP⟩ ↦ ?_, fun hw₀ ↦ ⟨P₀, hpP₀, hw₀⟩⟩
  have _ := liesOver_span_ratInt_of_prime_mem hp P₀ hpP₀
  have _ := liesOver_span_ratInt_of_prime_mem hp P hpP
  obtain ⟨c, hc⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span {(p : 𝓞 ℚ)}) P₀.asIdeal P.asIdeal (E ≃ₐ[ℚ] E)
  have hsmul : c • P₀.asIdeal = (RingOfIntegers.mapAlgEquiv c) • P₀.asIdeal := Ideal.ext fun x ↦ by
    simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rw [show c⁻¹ • x = (RingOfIntegers.mapAlgEquiv c)⁻¹ • x from Subtype.ext rfl]
  rwa [← hc, hsmul, Ideal.mem_inertia_pointwise_smul_iff, ← mapAlgEquiv_inv_eq,
    ← mapAlgEquiv_mul_eq, ← mapAlgEquiv_mul_eq, mul_comm' c⁻¹ w, mul_assoc, inv_mul_cancel,
    mul_one] at hwP

/-- **Abelian Frobenius–Inertia Single-Coset Factorization** above a rational prime `p`. -/
theorem frobeniusCoset_iff_exists_inertia_mul {E : Type*} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime) (P₀ : HeightOneSpectrum (𝓞 E))
    (hpP₀ : (p : 𝓞 E) ∈ P₀.asIdeal) {frob₀ : E ≃ₐ[ℚ] E}
    (hfrob₀ : IsArithFrobAt ℤ frob₀ P₀.asIdeal) (i : ℕ) (σ : E ≃ₐ[ℚ] E) :
    isPrimePowFrobeniusCoset E p i σ ↔ ∃ w ∈ inertiaFinset E p, σ = w * frob₀ ^ i := by
  rw [isPrimePowFrobeniusCoset_def]
  refine ⟨?_, fun ⟨w, hw, hσ⟩ ↦ hσ ▸ ⟨P₀, frob₀, RingOfIntegers.mapAlgEquiv w, hpP₀, hfrob₀,
    (mem_inertia_single_prime_iff hp P₀ hpP₀ w).mp hw, mapAlgEquiv_mul_eq w (frob₀ ^ i)⟩⟩
  rintro ⟨P, frob, u, hpP, hfrob, huP, hσ_eq⟩
  have _ := liesOver_span_ratInt_of_prime_mem hp P₀ hpP₀
  have _ := liesOver_span_ratInt_of_prime_mem hp P hpP
  obtain ⟨c, hc⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span {(p : 𝓞 ℚ)}) P₀.asIdeal P.asIdeal (E ≃ₐ[ℚ] E)
  have hfrob₀_P : IsArithFrobAt ℤ frob₀ P.asIdeal := by
    have hconj := hfrob₀.conj c
    rwa [mul_comm' c frob₀, mul_assoc, mul_inv_cancel, mul_one, hc] at hconj
  have hpow_O : RingOfIntegers.mapAlgEquiv (frob ^ i * (frob₀ ^ i)⁻¹) ∈
      P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
    rw [show frob ^ i * (frob₀ ^ i)⁻¹ = (frob * frob₀⁻¹) ^ i by rw [mul_pow, inv_pow],
      mapAlgEquiv_pow_eq]
    exact Subgroup.pow_mem (P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)))
      (Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp (hfrob.mul_inv_mem_inertia hfrob₀_P) x) i
  rw [show u = RingOfIntegers.mapAlgEquiv (σ * (frob ^ i)⁻¹) by
    rw [mapAlgEquiv_mul_eq, mapAlgEquiv_inv_eq, hσ_eq, mul_inv_cancel_right]] at huP
  refine ⟨σ * (frob₀ ^ i)⁻¹, mem_inertiaFinset_iff.mpr ⟨P, hpP, ?_⟩,
    (inv_mul_cancel_right _ _).symm⟩
  rw [show σ * (frob₀ ^ i)⁻¹ = (σ * (frob ^ i)⁻¹) * (frob ^ i * (frob₀ ^ i)⁻¹) by
    rw [mul_assoc, inv_mul_cancel_left], mapAlgEquiv_mul_eq]
  exact Subgroup.mul_mem _ huP hpow_O

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem exists_base_frob (E : Type*) [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {p : ℕ} (hp : p.Prime) : ∃ (P₀ : HeightOneSpectrum (𝓞 E)) (frob₀ : E ≃ₐ[ℚ] E),
      (p : 𝓞 E) ∈ P₀.asIdeal ∧ IsArithFrobAt ℤ frob₀ P₀.asIdeal ∧
      isPrimePowFrobeniusCoset E p 1 frob₀ := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P₀, hpP₀⟩ := exists_primeIdeal_above_natPrime E hp
  have _ := liesOver_span_int_of_prime_mem hp P₀ hpP₀
  obtain ⟨frob₀, hfrob₀⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (p := p) P₀.asIdeal
  refine ⟨P₀, frob₀, hpP₀, hfrob₀,
    (frobeniusCoset_iff_exists_inertia_mul hp P₀ hpP₀ hfrob₀ 1 frob₀).mpr ⟨1,
      mem_inertiaFinset_iff.mpr ⟨P₀, hpP₀, Ideal.mem_inertia.mpr fun x ↦ ?_⟩,
      by rw [one_mul, pow_one]⟩⟩
  rw [show RingOfIntegers.mapAlgEquiv (1 : E ≃ₐ[ℚ] E) • x = x from Subtype.ext rfl, sub_self]
  exact P₀.asIdeal.zero_mem

/-- For every prime `p` and `i : ℕ`, `(frobOffCmSet ιK p i).card ≤ primeInertiaOrder E p`. -/
theorem card_frobOffCmSet_le_primeInertiaOrder.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {p : ℕ} (hp : p.Prime)
    (i : ℕ) : (frobOffCmSet ιK p i).card ≤ primeInertiaOrder E p := by
  classical
  obtain ⟨P₀, frob₀, hpP₀, hfrob₀, _⟩ := exists_base_frob E hp
  rw [← card_inertiaFinset_eq_primeInertiaOrder E p]
  refine (card_le_card (t := (inertiaFinset E p).image (fun w ↦ w * frob₀ ^ i)) fun σ hσ ↦
    ?_).trans card_image_le
  obtain ⟨w, hw, rfl⟩ := (frobeniusCoset_iff_exists_inertia_mul hp P₀ hpP₀ hfrob₀ i σ).mp
    ((@mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2.1
  exact mem_image.mpr ⟨w, hw, rfl⟩

/-- **Artin Pullback Prime-Power Coset Dichotomy** at primes `p` coprime to `cond`. -/
theorem artinPullback_frob_pow_mem_sub.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK) {cond : ℕ}
    {artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E)}
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (hfrob_pull : ∀ {q : ℕ} (_hq : q.Prime) (hc : Nat.Coprime q cond) (σ : E ≃ₐ[ℚ] E),
      isPrimePowFrobeniusCoset E q 1 σ → artinRep (ZMod.unitOfCoprime q hc) * σ⁻¹ ∈ H_sub)
    {p i : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p cond) (hi : 1 ≤ i) :
    (∀ σ : E ≃ₐ[ℚ] E, isPrimePowFrobeniusCoset E p i σ →
      artinRep ((ZMod.unitOfCoprime p hcop) ^ i) * σ⁻¹ ∈ H_sub) ∧
    (artinRep ((ZMod.unitOfCoprime p hcop) ^ i) ∈ cmInflatedSubgroup ιK →
      (frobOffCmSet ιK p i).card = 0) ∧
    (artinRep ((ZMod.unitOfCoprime p hcop) ^ i) ∉ cmInflatedSubgroup ιK →
      (frobOffCmSet ιK p i).card = primeInertiaOrder E p) := by
  classical
  obtain ⟨P₀, frob₀, hpP₀, hfrob₀, hcos1⟩ := exists_base_frob E hp
  set u_p : (ZMod cond)ˣ := ZMod.unitOfCoprime p hcop
  have hbase1 : artinRep u_p * frob₀⁻¹ ∈ H_sub := hfrob_pull hp hcop frob₀ hcos1
  have hinertia_le : ∀ w ∈ inertiaFinset E p, w ∈ H_sub := fun w hw ↦ by
    have hq := H_sub.mul_mem (H_sub.inv_mem (hfrob_pull hp hcop (w * frob₀)
      ((frobeniusCoset_iff_exists_inertia_mul hp P₀ hpP₀ hfrob₀ 1 (w * frob₀)).mpr
        ⟨w, hw, by rw [pow_one]⟩))) hbase1
    change ((w * frob₀)⁻¹⁻¹ * (artinRep u_p)⁻¹) * (artinRep u_p * frob₀⁻¹) ∈ H_sub at hq
    rwa [inv_inv, mul_assoc, ← mul_assoc (artinRep u_p)⁻¹, inv_mul_cancel, one_mul, mul_assoc,
      mul_inv_cancel, mul_one] at hq
  have hpow_pull : ∀ m : ℕ, 1 ≤ m → artinRep (u_p ^ m) * (frob₀ ^ m)⁻¹ ∈ H_sub := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simpa [pow_one] using hbase1
    | succ n _ ih =>
      have hcomb := H_sub.mul_mem (hmul (u_p ^ n) u_p) (H_sub.mul_mem ih hbase1)
      have hmid : ((artinRep u_p)⁻¹ * (artinRep (u_p ^ n))⁻¹) *
          (artinRep (u_p ^ n) * (frob₀ ^ n)⁻¹ * (artinRep u_p * frob₀⁻¹)) =
          (frob₀ ^ n)⁻¹ * frob₀⁻¹ := by
        rw [mul_assoc (artinRep u_p)⁻¹, ← mul_assoc (artinRep (u_p ^ n))⁻¹, inv_mul_cancel_left,
          mul_comm' (frob₀ ^ n)⁻¹ (artinRep u_p * frob₀⁻¹), ← mul_assoc (artinRep u_p)⁻¹,
          inv_mul_cancel_left, mul_comm' frob₀⁻¹ (frob₀ ^ n)⁻¹]
      rwa [show (artinRep (u_p ^ n * u_p) * (artinRep (u_p ^ n) * artinRep u_p)⁻¹) *
          ((artinRep (u_p ^ n) * (frob₀ ^ n)⁻¹) * (artinRep u_p * frob₀⁻¹)) =
          artinRep (u_p ^ (n + 1)) * (frob₀ ^ (n + 1))⁻¹ by
        rw [pow_succ, pow_succ, mul_inv_rev (frob₀ ^ n) frob₀, mul_inv_rev (artinRep (u_p ^ n)),
          mul_comm' frob₀⁻¹ (frob₀ ^ n)⁻¹, mul_assoc (artinRep (u_p ^ n * u_p)), hmid]] at hcomb
  have hall : ∀ σ : E ≃ₐ[ℚ] E, isPrimePowFrobeniusCoset E p i σ →
      artinRep (u_p ^ i) * σ⁻¹ ∈ H_sub := fun σ hcos ↦ by
    obtain ⟨w, hw, rfl⟩ := (frobeniusCoset_iff_exists_inertia_mul hp P₀ hpP₀ hfrob₀ i σ).mp hcos
    have hprod := H_sub.mul_mem (hpow_pull i hi) (H_sub.inv_mem (hinertia_le w hw))
    rwa [mul_assoc, ← mul_inv_rev] at hprod
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  refine ⟨hall, fun hmem ↦ card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ ?_),
    fun hmem ↦ ?_⟩
  · obtain ⟨hcos, hnot⟩ := ((@mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2
    have h1 := (cmInflatedSubgroup ιK).mul_mem
      ((cmInflatedSubgroup ιK).inv_mem (hH_sub (hall σ hcos))) hmem
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at h1
    exact hnot h1
  · rw [← card_inertiaFinset_eq_primeInertiaOrder E p, show frobOffCmSet ιK p i =
        (inertiaFinset E p).image (fun w ↦ w * frob₀ ^ i) by
      ext σ
      rw [show σ ∈ frobOffCmSet ιK p i ↔
          isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK by
        change σ ∈ @filter (E ≃ₐ[ℚ] E) _ (Classical.decPred _) (@univ (E ≃ₐ[ℚ] E) instFT) ↔ _
        rw [@mem_filter _ _ (Classical.decPred _)]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨@mem_univ _ instFT σ, h⟩⟩, mem_image]
      refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun ⟨w, hw, hσ⟩ ↦ ?_⟩
      · obtain ⟨w, hw, hσ⟩ := (frobeniusCoset_iff_exists_inertia_mul hp P₀ hpP₀ hfrob₀ i σ).mp hc
        exact ⟨w, hw, hσ.symm⟩
      · subst hσ
        have hcos := (frobeniusCoset_iff_exists_inertia_mul hp P₀ hpP₀ hfrob₀ i _).mpr ⟨w, hw, rfl⟩
        refine ⟨hcos, fun h_in ↦ hmem ?_⟩
        have h1 := (cmInflatedSubgroup ιK).mul_mem (hH_sub (hall _ hcos)) h_in
        rwa [inv_mul_cancel_right] at h1]
    exact card_image_of_injective _ (fun _ _ hab ↦ mul_right_cancel hab)

/-! ### 2. Zero-Mean Sorted Reflex Weights and Linear Realization Criterion -/

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) :=
  if hn : n = 0 then by simp [hn] else Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem ite_log_nat_nonneg (P : Prop) [Decidable P] (p : ℕ) :
    0 ≤ (if P then Real.log (p : ℝ) else 0) :=
  if h : P then (ite_eq_left h).symm ▸ log_nat_nonneg p else (ite_eq_right h).symm ▸ le_rfl

/-- Prime-power Chebyshev sum restricted to rational primes coprime to `cond` up to `M`. -/
@[expose] noncomputable def coprimeChebyshevSum (cond M : ℕ) : ℝ :=
  ∑ p ∈ (range (M + 1)).filter (fun p ↦ p.Prime ∧ Nat.Coprime p cond),
    ∑ i ∈ Icc 1 M, if p ^ i ≤ M then Real.log (p : ℝ) else 0

/-- Definitional unfolding of `coprimeChebyshevSum`. -/
theorem coprimeChebyshevSum_def (cond M : ℕ) :
    coprimeChebyshevSum cond M =
      ∑ p ∈ (range (M + 1)).filter (fun p ↦ p.Prime ∧ Nat.Coprime p cond),
        ∑ i ∈ Icc 1 M, if p ^ i ≤ M then Real.log (p : ℝ) else 0 := rfl

/-- Nonnegativity and domination of `coprimeChebyshevSum cond M` by `Chebyshev.psi M`. -/
theorem coprimeChebyshevSum_bounds (cond M : ℕ) :
    0 ≤ coprimeChebyshevSum cond M ∧ coprimeChebyshevSum cond M ≤ Chebyshev.psi (M : ℝ) := by
  rw [coprimeChebyshevSum_def]
  refine ⟨sum_nonneg fun p _ ↦ sum_nonneg fun _ _ ↦ ite_log_nat_nonneg _ p,
    (sum_le_sum_of_subset_of_nonneg
      (fun _ hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
      fun p _ _ ↦ sum_nonneg fun _ _ ↦ ite_log_nat_nonneg _ p).trans ?_⟩
  rw [Chebyshev.psi_eq_sum_mul_log_prime M, Nat.primesLE_eq_filter_range M]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card (t := Icc 1 (Nat.log p M))
    fun _ hi ↦ mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,
      Nat.le_log_of_pow_le (mem_filter.mp hp).2.one_lt (mem_filter.mp hi).2⟩).trans (by simp)))
    (log_nat_nonneg p)

/-- Layer-summed coprime Chebyshev functional attached to a reflex automorphism `τ`. -/
@[expose] noncomputable def coprimeLayerFunctional {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (_ιK : K →ₐ[ℚ] E) (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (τ : E ≃ₐ[ℚ] E) : ℝ :=
  ∑ k ∈ Icc (ν τ + 1) K_ord, coprimeChebyshevSum cond (K_ord / k)

/-- Definitional unfolding of `coprimeLayerFunctional`. -/
theorem coprimeLayerFunctional_def {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (τ : E ≃ₐ[ℚ] E) :
    coprimeLayerFunctional ιK cond K_ord ν τ =
      ∑ k ∈ Icc (ν τ + 1) K_ord, coprimeChebyshevSum cond (K_ord / k) := rfl

/-- Residue-independent zero-mean weight on `cmSet ιK` bounded in magnitude by `2 / |cmSet|`. -/
@[expose] def IsZeroMeanReflexWeight {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (w₀ : (E ≃ₐ[ℚ] E) → ℝ) : Prop :=
  (∑ τ ∈ cmSet ιK, w₀ τ = 0) ∧ (∀ τ : E ≃ₐ[ℚ] E, |w₀ τ| ≤ 2 / ((cmSet ιK).card : ℝ))

/-- The identically zero profile satisfies `IsZeroMeanReflexWeight`. -/
theorem isZeroMeanReflexWeight_zero {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) : IsZeroMeanReflexWeight ιK (fun _ ↦ 0) :=
  ⟨sum_const_zero, fun _ ↦ (abs_zero).trans_le (div_nonneg zero_le_two (Nat.cast_nonneg _))⟩

/-- **Linear Realization Criterion** for `IsArtinJetDecomposition` from `IsZeroMeanReflexWeight`. -/
theorem exists_artinJetDecomposition_of_zeroMean_bound.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ) (K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) {w₀ : (E ≃ₐ[ℚ] E) → ℝ} (hw₀ : IsZeroMeanReflexWeight ιK w₀)
    (hdom : |jetAvg ιK H_sub K_ord K_ord ν - krLayerCakeSum D hD ιK K_ord ν| ≤
      4 * (K_ord : ℝ) * Real.log (((NumberField.discr E).natAbs + 2 : ℕ) : ℝ) +
        ∑ τ ∈ cmSet ιK, w₀ τ * coprimeLayerFunctional ιK cond K_ord ν τ) :
    IsArtinJetDecomposition D hD ιK H_sub cond K_ord ν := by
  set Δ : ℝ := jetAvg ιK H_sub K_ord K_ord ν - krLayerCakeSum D hD ιK K_ord ν
  set B : ℝ := 4 * (K_ord : ℝ) * Real.log (((NumberField.discr E).natAbs + 2 : ℕ) : ℝ)
  set M₀ : ℝ := ∑ τ ∈ cmSet ιK, w₀ τ * coprimeLayerFunctional ιK cond K_ord ν τ
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (log_nat_nonneg _)
  by_cases hle : |Δ| ≤ B
  · exact ⟨fun _ _ ↦ 0, Δ, fun _ ↦ sum_const_zero,
      fun _ _ ↦ (abs_zero).trans_le (div_nonneg zero_le_two (Nat.cast_nonneg _)), hle, by
      simp only [zero_mul, ite_self, sum_const_zero, add_zero, Δ]⟩
  · push Not at hle
    have hM₀_pos : 0 < M₀ := by linarith
    let err : ℝ := if 0 ≤ Δ then B else -B
    let s : ℝ := (Δ - err) / M₀
    have herr_abs : |err| ≤ B := by
      dsimp only [err]
      split_ifs
      · exact (abs_of_nonneg hB_nn).le
      · exact (abs_neg B).trans_le (abs_of_nonneg hB_nn).le
    have hs_abs : |s| ≤ 1 := by
      rw [abs_div, abs_of_pos hM₀_pos, div_le_one hM₀_pos]
      dsimp only [err]
      split_ifs with hΔ
      · rw [abs_of_nonneg (by linarith [abs_of_nonneg hΔ])]
        linarith [abs_of_nonneg hΔ]
      · rw [sub_neg_eq_add, abs_of_nonpos (by linarith [abs_of_neg (not_le.mp hΔ)])]
        linarith [abs_of_neg (not_le.mp hΔ)]
    refine ⟨fun _ τ ↦ s * w₀ τ, err, fun _ ↦ by rw [← mul_sum, hw₀.1, mul_zero], fun _ τ ↦
      (abs_mul s (w₀ τ)).trans_le ((mul_le_mul hs_abs (hw₀.2 τ) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)), herr_abs, ?_⟩
    have heval : (∑ τ ∈ cmSet ιK, ∑ k ∈ Icc (ν τ + 1) K_ord,
        ∑ p ∈ (range (K_ord / k + 1)).filter (fun p ↦ p.Prime ∧ Nat.Coprime p cond),
          ∑ i ∈ Icc 1 (K_ord / k),
            if p ^ i ≤ K_ord / k then (s * w₀ τ) * Real.log (p : ℝ) else 0) = s * M₀ := by
      dsimp only [M₀]
      rw [mul_sum]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [← mul_assoc, coprimeLayerFunctional_def, mul_sum]
      refine sum_congr rfl fun _ _ ↦ ?_
      rw [coprimeChebyshevSum_def, mul_sum]
      refine sum_congr rfl fun _ _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [mul_ite, mul_zero]
    rw [heval, div_mul_cancel₀ _ hM₀_pos.ne']
    dsimp only [Δ]
    ring

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem fin_filter_lt_card {d m : ℕ} (hm : m ≤ d) :
    (univ.filter (fun r : Fin d ↦ r.1 < m)).card = m := by
  conv_rhs => rw [← Fintype.card_fin m]
  exact (card_bij (fun (j : Fin m) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin d))
    (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
    (fun r hr ↦ ⟨⟨r.1, (mem_filter.mp hr).2⟩, mem_univ _, rfl⟩)).symm

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem downward_closed_fin_eq_filter_lt {d : ℕ} (A : Finset (Fin d))
    (hdown : ∀ ⦃r s : Fin d⦄, r ∈ A → s ≤ r → s ∈ A) :
    A = univ.filter (fun r : Fin d ↦ r.1 < A.card) := by
  refine eq_of_subset_of_card_le (fun r hr ↦ mem_filter.mpr ⟨mem_univ r, ?_⟩)
    (by rw [fin_filter_lt_card (by simpa [Fintype.card_fin] using A.card_le_univ)])
  have hle_A := card_le_card (s := univ.filter (fun s : Fin d ↦ s.1 < r.1 + 1))
    fun s hs ↦ hdown hr (Fin.le_def.mpr (Nat.lt_succ_iff.mp (mem_filter.mp hs).2))
  rw [fin_filter_lt_card (Nat.succ_le_of_lt r.2)] at hle_A
  omega

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem sum_sorted_fin_weight_prefix {d m : ℕ} (hm : m ≤ d) :
    ∑ r ∈ univ.filter (fun r : Fin d ↦ r.1 < m),
      (if r.1 < d / 2 then 2 / (d : ℝ) else if d - d / 2 ≤ r.1 then -(2 / (d : ℝ)) else 0) =
      (2 / (d : ℝ)) * ((min m (d - m) : ℕ) : ℝ) := by
  set P_m := univ.filter (fun r : Fin d ↦ r.1 < m)
  have hpt : ∀ r : Fin d,
      (if r.1 < d / 2 then 2 / (d : ℝ) else if d - d / 2 ≤ r.1 then -(2 / (d : ℝ)) else 0) =
        (2 / (d : ℝ)) * ((if r.1 < d / 2 then 1 else 0) - (if d - d / 2 ≤ r.1 then 1 else 0)) :=
    fun r ↦ by
      by_cases h1 : r.1 < d / 2
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega)]
        ring
      · rw [ite_eq_right h1, ite_eq_right h1]
        split_ifs
        · ring
        · ring
  rw [sum_congr rfl (fun r _ ↦ hpt r), ← mul_sum, sum_sub_distrib, sum_boole, sum_boole]
  have hlo : (P_m.filter (fun r : Fin d ↦ r.1 < d / 2)).card = min m (d / 2) :=
    (congrArg card (ext fun r ↦ by simp only [P_m, mem_filter, mem_univ, true_and,
      lt_min_iff])).trans (fin_filter_lt_card (min_le_of_left_le hm))
  have hhi : (P_m.filter (fun r : Fin d ↦ d - d / 2 ≤ r.1)).card = m - min m (d - d / 2) := by
    set Q_m := univ.filter (fun r : Fin d ↦ r.1 < min m (d - d / 2))
    have hsdiff : P_m.filter (fun r : Fin d ↦ d - d / 2 ≤ r.1) = P_m \ Q_m := ext fun r ↦ by
      simp only [P_m, Q_m, mem_filter, mem_sdiff, mem_univ, true_and, lt_min_iff]
      omega
    have hadd := card_sdiff_add_card_eq_card (s := Q_m) (t := P_m) fun r hr ↦
      mem_filter.mpr ⟨mem_univ r, (lt_min_iff.mp (mem_filter.mp hr).2).1⟩
    rw [← hsdiff, fin_filter_lt_card (min_le_of_left_le hm), fin_filter_lt_card hm] at hadd
    omega
  rw [hlo, hhi, ← Nat.cast_sub (by omega : m - min m (d - d / 2) ≤ min m (d / 2)),
    show min m (d / 2) - (m - min m (d - d / 2)) = min m (d - m) by omega]

/-- **Cutoff-Sorted Zero-Mean Reflex Weight Construction**: ordering `cmSet ιK` nondecreasingly by
`ν` produces `IsZeroMeanReflexWeight ιK w₀` pairing to the symmetric envelope sum. -/
theorem exists_sorted_reflex_weight {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    ∃ w₀ : (E ≃ₐ[ℚ] E) → ℝ, IsZeroMeanReflexWeight ιK w₀ ∧
      ∑ τ ∈ cmSet ιK, w₀ τ * coprimeLayerFunctional ιK cond K_ord ν τ =
        ∑ k ∈ Icc 1 K_ord, (2 / ((cmSet ιK).card : ℝ)) *
          ((min ((cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)).card
            ((cmSet ιK).card - ((cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)).card) : ℕ) : ℝ) *
          coprimeChebyshevSum cond (K_ord / k) := by
  classical
  set d : ℕ := (cmSet ιK).card
  let e₀ : Fin d ≃ {x // x ∈ cmSet ιK} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (cmSet ιK))).symm
  let e : Fin d ≃ {x // x ∈ cmSet ιK} := (Tuple.sort (fun i ↦ ν (e₀ i).1)).trans e₀
  have hmono : Monotone (fun r : Fin d ↦ ν (e r).1) := Tuple.monotone_sort (fun i ↦ ν (e₀ i).1)
  let f_fin : Fin d → ℝ := fun r ↦
    if r.1 < d / 2 then 2 / (d : ℝ) else if d - d / 2 ≤ r.1 then -(2 / (d : ℝ)) else 0
  let w₀ : (E ≃ₐ[ℚ] E) → ℝ := fun τ ↦ if h : τ ∈ cmSet ιK then f_fin (e.symm ⟨τ, h⟩) else 0
  have hd_nn : 0 ≤ 2 / (d : ℝ) := div_nonneg zero_le_two (Nat.cast_nonneg _)
  have hw₀_sum : ∑ τ ∈ cmSet ιK, w₀ τ = 0 := by
    rw [← sum_attach (cmSet ιK), ← univ_eq_attach, Fintype.sum_equiv e.symm
      (fun x : {x // x ∈ cmSet ιK} ↦ w₀ x.1) f_fin (fun x ↦ dite_eq_left x.2)]
    have hall := sum_sorted_fin_weight_prefix (le_rfl : d ≤ d)
    rwa [filter_true_of_mem fun r _ ↦ r.2, Nat.sub_self, min_eq_right (Nat.zero_le d),
      Nat.cast_zero, mul_zero] at hall
  refine ⟨w₀, ⟨hw₀_sum, fun τ ↦ ?_⟩, ?_⟩
  · dsimp only [w₀, f_fin]
    split_ifs
    · exact (abs_of_nonneg hd_nn).le
    · exact (abs_neg _).trans_le (abs_of_nonneg hd_nn).le
    · exact (abs_zero).trans_le hd_nn
    · exact (abs_zero).trans_le hd_nn
  · rw [← sum_attach (cmSet ιK), ← univ_eq_attach, Fintype.sum_equiv e.symm
      (fun x : {x // x ∈ cmSet ιK} ↦ w₀ x.1 * coprimeLayerFunctional ιK cond K_ord ν x.1)
      (fun r ↦ f_fin r * coprimeLayerFunctional ιK cond K_ord ν (e r).1)
      (fun x ↦ by rw [show w₀ x.1 = f_fin (e.symm x) from dite_eq_left x.2, e.apply_symm_apply]),
      sum_congr rfl (fun r _ ↦ show f_fin r * coprimeLayerFunctional ιK cond K_ord ν (e r).1 =
        f_fin r * ∑ k ∈ Icc 1 K_ord,
          if ν (e r).1 + 1 ≤ k then coprimeChebyshevSum cond (K_ord / k) else 0 by
        rw [coprimeLayerFunctional_def, ← sum_filter]
        exact congrArg (f_fin r * ·) (sum_congr (ext fun k ↦ by
          simp only [mem_filter, mem_Icc]
          omega) fun _ _ ↦ rfl)),
      sum_congr rfl (fun _ _ ↦ mul_sum _ _ _), sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    set A_k := univ.filter (fun r : Fin d ↦ ν (e r).1 + 1 ≤ k)
    have hcard_eq : A_k.card = ((cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)).card :=
      card_bij (fun r _ ↦ (e r).1)
        (fun r hr ↦ mem_filter.mpr ⟨(e r).2, (mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
        (fun τ hτ ↦ ⟨e.symm ⟨τ, (mem_filter.mp hτ).1⟩, mem_filter.mpr ⟨mem_univ _, by
          simpa using (mem_filter.mp hτ).2⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩)
    rw [show (∑ r : Fin d,
          f_fin r * (if ν (e r).1 + 1 ≤ k then coprimeChebyshevSum cond (K_ord / k) else 0)) =
        (∑ r ∈ A_k, f_fin r) * coprimeChebyshevSum cond (K_ord / k) by
      rw [sum_mul, sum_filter]
      exact sum_congr rfl fun _ _ ↦ by rw [mul_ite, mul_zero],
      downward_closed_fin_eq_filter_lt A_k (fun _ s hr hsr ↦ mem_filter.mpr ⟨mem_univ s,
        le_trans (Nat.add_le_add_right (hmono hsr) 1) (mem_filter.mp hr).2⟩),
      sum_sorted_fin_weight_prefix (by simpa [Fintype.card_fin] using A_k.card_le_univ), hcard_eq]

/-! ### 3. Ramified-Prime Valuation Control, Conductor Power Divisibility, and Minkowski Growth -/

/-- Subgroup-averaged Serre–Tate jet valuation functional restricted to a prime subset `P_set`. -/
@[expose] noncomputable def jetAvgPrimeFilter.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (G_sub : Subgroup (E ≃ₐ[ℚ] E))
    (P_set : Finset ℕ) (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((subSet G_sub).card : ℝ)⁻¹ * ∑ u ∈ subSet G_sub, ∑ p ∈ P_set,
    (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
      ∑ i ∈ Icc 1 K_ord, ∑ σ ∈ frobOffCmSet ιK p i,
        (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)

/-- Definitional unfolding of `jetAvgPrimeFilter`. -/
theorem jetAvgPrimeFilter_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (G_sub : Subgroup (E ≃ₐ[ℚ] E))
    (P_set : Finset ℕ) (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    jetAvgPrimeFilter ιK G_sub P_set K_ord ν =
      ((subSet G_sub).card : ℝ)⁻¹ * ∑ u ∈ subSet G_sub, ∑ p ∈ P_set,
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          ∑ i ∈ Icc 1 K_ord, ∑ σ ∈ frobOffCmSet ιK p i,
            (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) := rfl

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem jetAvg_eq_ram_add_cop.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (G_sub : Subgroup (E ≃ₐ[ℚ] E))
    (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    jetAvg ιK G_sub K_ord K_ord ν =
      jetAvgPrimeFilter ιK G_sub
        (((range (K_ord + 1)).filter Nat.Prime).filter (fun p ↦ ¬ Nat.Coprime p cond)) K_ord ν +
      jetAvgPrimeFilter ιK G_sub
        (((range (K_ord + 1)).filter Nat.Prime).filter (fun p ↦ Nat.Coprime p cond)) K_ord ν := by
  rw [jetAvg_def, jetAvgPrimeFilter_def, jetAvgPrimeFilter_def, ← mul_add, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun _ _ ↦ ?_)
  rw [frobeniusValuationSum_def]
  exact (sum_filter_add_sum_filter_not _ (fun p ↦ Nat.Coprime p cond) _).symm.trans (add_comm _ _)

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem sum_inv_prime_pow_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ∑ i ∈ Icc 1 n, (1 / (p : ℝ)) ^ i ≤ 1 / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hgeom : ∀ m : ℕ,
      ((p : ℝ) - 1) * ∑ i ∈ Icc 1 m, (1 / (p : ℝ)) ^ i = 1 - (1 / (p : ℝ)) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ih, pow_succ']
      linear_combination (1 / (p : ℝ)) ^ k * (mul_one_div_cancel hp_pos.ne')
  rw [le_div_iff₀ (by linarith), mul_comm, hgeom n]
  linarith [show 0 ≤ (1 / (p : ℝ)) ^ n by positivity]

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem sum_log_primes_dvd_le {N : ℕ} (hN : 1 ≤ N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ N) : ∑ p ∈ S, Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  have hle_pf := sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2, by omega⟩)
    fun p _ _ ↦ log_nat_nonneg p
  rw [show ∑ p ∈ N.primeFactors, Real.log (p : ℝ) = Real.log ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) by
    rw [Nat.cast_prod, Real.log_prod fun p hp ↦
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]] at hle_pf
  exact hle_pf.trans (Real.log_le_log
    (Nat.cast_pos.mpr (prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos))
    (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)))

/-- **Ramified-Prime Jet Discrepancy Bound**: for `cond ∣ |discr E|`, the non-coprime prime share
of `jetAvg` differs from the `cmInflatedSubgroup` average by `≤ K_ord * (log 2 + log |discr E|)`. -/
theorem ramified_jetAvg_diff_abs_le.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) {cond : ℕ} (hcond_dvd : cond ∣ (NumberField.discr E).natAbs)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    let P_ram := ((range (K_ord + 1)).filter Nat.Prime).filter (fun p ↦ ¬ Nat.Coprime p cond)
    |jetAvgPrimeFilter ιK H_sub P_ram K_ord ν -
        jetAvgPrimeFilter ιK (cmInflatedSubgroup ιK) P_ram K_ord ν| ≤
      (K_ord : ℝ) * (Real.log 2 + Real.log ((NumberField.discr E).natAbs : ℝ)) := by
  intro P_ram
  set N := (NumberField.discr E).natAbs
  have hN_pos : 1 ≤ N := Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
  have hbound : ∀ G_sub : Subgroup (E ≃ₐ[ℚ] E), 0 ≤ jetAvgPrimeFilter ιK G_sub P_ram K_ord ν ∧
      jetAvgPrimeFilter ιK G_sub P_ram K_ord ν ≤ (K_ord : ℝ) * (Real.log 2 + Real.log (N : ℝ)) :=
    fun G_sub ↦ by
      rw [jetAvgPrimeFilter_def]
      have hc_pos : (0 : ℝ) < ((subSet G_sub).card : ℝ) := Nat.cast_pos.mpr (subSet_pos G_sub)
      refine ⟨mul_nonneg (inv_nonneg.mpr hc_pos.le) (sum_nonneg fun _ _ ↦ sum_nonneg fun p _ ↦
        mul_nonneg (mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg _)) (log_nat_nonneg p))
          (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)),
        (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ ?_) (inv_nonneg.mpr hc_pos.le)).trans_eq
          (by rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc_pos.ne'])⟩
      have hp_term : ∀ p ∈ P_ram, (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          (∑ i ∈ Icc 1 K_ord, ∑ σ ∈ frobOffCmSet ιK p i,
            (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)) ≤
          (K_ord : ℝ) * ((if p = 2 then Real.log 2 else 0) + Real.log (p : ℝ)) := fun p hp ↦ by
        have hp_pr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
        have he_pos : (0 : ℝ) < (primeInertiaOrder E p : ℝ) :=
          Nat.cast_pos.mpr (one_le_primeInertiaOrder E hp_pr)
        have hdiv_pow : ∑ i ∈ Icc 1 K_ord, ((K_ord / p ^ i : ℕ) : ℝ) ≤
            (K_ord : ℝ) / ((p : ℝ) - 1) := by
          refine ((sum_le_sum fun i _ ↦ ?_).trans ((mul_sum _ _ _).symm.trans_le
            (mul_le_mul_of_nonneg_left (sum_inv_prime_pow_le hp_pr.two_le K_ord)
              (Nat.cast_nonneg _)))).trans_eq (mul_one_div _ _)
          rw [one_div_pow, mul_one_div, le_div_iff₀ (pow_pos hp_pos i)]
          exact_mod_cast Nat.div_mul_le_self K_ord (p ^ i)
        have hi_le : (∑ i ∈ Icc 1 K_ord, ∑ σ ∈ frobOffCmSet ιK p i,
            (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)) ≤
            (primeInertiaOrder E p : ℝ) * ((K_ord : ℝ) / ((p : ℝ) - 1)) := by
          refine (sum_le_sum fun i _ ↦ (sum_le_sum fun _ _ ↦ Nat.cast_le.mpr (Nat.sub_le _ _)).trans
            ?_).trans ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hdiv_pow he_pos.le))
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (card_frobOffCmSet_le_primeInertiaOrder ιK hp_pr i))
            (Nat.cast_nonneg _)
        refine ((mul_le_mul_of_nonneg_left hi_le
          (mul_nonneg (div_nonneg zero_le_two he_pos.le) (log_nat_nonneg p))).trans_eq
            (by field_simp [he_pos.ne'] :
              (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
                ((primeInertiaOrder E p : ℝ) * ((K_ord : ℝ) / ((p : ℝ) - 1))) =
              2 * Real.log (p : ℝ) * ((K_ord : ℝ) / ((p : ℝ) - 1)))).trans ?_
        by_cases hp2 : p = 2
        · subst hp2
          norm_num
          exact le_of_eq (by ring)
        · rw [ite_eq_right hp2, zero_add, show 2 * Real.log (p : ℝ) * ((K_ord : ℝ) / ((p : ℝ) - 1))
            = ((K_ord : ℝ) * Real.log (p : ℝ)) * (2 / ((p : ℝ) - 1)) by ring]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast lt_of_le_of_ne hp_pr.two_le (Ne.symm hp2)
          exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg p))).trans_eq (mul_one _)
      refine ((sum_le_sum hp_term).trans_eq ((mul_sum _ _ _).symm.trans
        (congrArg ((K_ord : ℝ) * ·) sum_add_distrib))).trans
          (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _))
      · exact if h2 : 2 ∈ P_ram then by
          rw [← add_sum_erase _ _ h2, ite_eq_left rfl,
            sum_eq_zero fun x hx ↦ ite_eq_right (ne_of_mem_erase hx), add_zero]
        else (sum_eq_zero fun x hx ↦ ite_eq_right fun (h : x = 2) ↦ h2 (h ▸ hx)).trans_le
          (log_nat_nonneg 2)
      · refine sum_log_primes_dvd_le hN_pos P_ram fun p hp ↦ ?_
        have hp_pr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
        exact ⟨hp_pr, (by_contra fun hnd ↦ (mem_filter.mp hp).2
          (hp_pr.coprime_iff_not_dvd.mpr hnd)).trans hcond_dvd⟩
  exact abs_le.mpr ⟨by linarith [hbound H_sub, hbound (cmInflatedSubgroup ιK)],
    by linarith [hbound H_sub, hbound (cmInflatedSubgroup ιK)]⟩

/-- **Conductor Power Divisibility for Even-Degree Abelian Number Fields**: if `2 * d` equals
`Module.finrank ℚ L`, `(Ideal.absNorm (abelianConductor ℚ L).finitePart) ^ d ∣ |discr L|`. -/
theorem descended_conductor_pow_dvd_discr (L : Type) [Field L] [NumberField L]
    [IsAbelianGalois ℚ L] {d : ℕ} (hrank : 2 * d = Module.finrank ℚ L) :
    (Ideal.absNorm (TauCeti.ClassFieldTheory.abelianConductor ℚ L).finitePart) ^ d ∣
      (NumberField.discr L).natAbs := by
  classical
  set 𝔪 := TauCeti.ClassFieldTheory.abelianConductor ℚ L
  set J := TauCeti.relDiscr (𝓞 ℚ) (𝓞 L)
  suffices hdvd_ideal : 𝔪.finitePart ^ d ∣ J by
    have habsJ : Ideal.absNorm J = (NumberField.discr L).natAbs := by
      dsimp only [J]
      rw [TauCeti.relDiscr_def, Ideal.absNorm_relNorm,
        TauCeti.differentIdeal_ringOfIntegers_rat_eq_int,
        NumberField.absNorm_differentIdeal L (𝓞 L)]
    rw [← habsJ, ← map_pow Ideal.absNorm]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd_ideal)
  let 𝔪_d : TauCeti.GlobalNumberFields.Modulus ℚ :=
    ⟨𝔪.finitePart ^ d, pow_ne_zero d 𝔪.finitePart_ne_bot, 𝔪.infinitePart⟩
  let 𝔫 : TauCeti.GlobalNumberFields.Modulus ℚ :=
    ⟨J, TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ) (B := 𝓞 L), 𝔪.infinitePart⟩
  rw [Ideal.dvd_iff_le]
  refine fun y hy ↦ 𝔪_d.mem_finitePart_of_forall_mem_pow_exponent fun v _ ↦
    (Ideal.dvd_iff_le.mp ((𝔫.pow_dvd_finitePart_iff_le_exponent v).mpr ?_)) hy
  rw [show 𝔪_d.exponent v = d * 𝔪.exponent v by
    rw [TauCeti.GlobalNumberFields.Modulus.exponent_def,
      TauCeti.GlobalNumberFields.Modulus.exponent_def]
    change (Associates.mk v.asIdeal).count (Associates.mk (𝔪.finitePart ^ d)).factors = _
    rw [Associates.mk_pow, Associates.count_pow (by simpa using 𝔪.finitePart_ne_bot)
      v.associates_irreducible], 𝔫.exponent_eq_multiplicity v]
  rcases Nat.eq_zero_or_pos (𝔪.exponent v) with h0 | _
  · rw [h0, mul_zero]
    exact Nat.zero_le _
  · obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 L) v
    set v₀ := w.under (𝓞 ℚ)
    have _ := HeightOneSpectrum.isAbelianGalois_adicCompletion v₀ w
    let e_dec := HeightOneSpectrum.decompositionEquiv v₀ w
    let ι_dec : ((w.adicCompletion L) ≃ₐ[v₀.adicCompletion ℚ] (w.adicCompletion L)) →*
        (L ≃ₐ[ℚ] L) :=
      (MulAction.stabilizer (L ≃ₐ[ℚ] L) w.asIdeal).subtype.comp e_dec.symm.toMonoidHom
    have hι_inj : Function.Injective ι_dec :=
      (Subgroup.subtype_injective _).comp e_dec.symm.injective
    let _ : CommGroup (L ≃ₐ[ℚ] L) :=
      { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := mul_comm' }
    have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gal(L/ℚ)) := inferInstance
    have _ : Fintype (Gal(L/ℚ) →* ℂˣ) := Fintype.ofFinite (Gal(L/ℚ) →* ℂˣ)
    have hcard_gal : Nat.card (L ≃ₐ[ℚ] L) = 2 * d :=
      (IsGalois.card_aut_eq_finrank ℚ L).trans hrank.symm
    set exp_χ : (Gal(L/ℚ) →* ℂˣ) → ℕ := fun χ ↦
      (TauCeti.ClassFieldTheory.abelianConductor ℚ (IntermediateField.fixedField χ.ker)).exponent v₀
    rw [TauCeti.ClassFieldTheory.multiplicity_relDiscr_eq_finsum_exponent_abelianConductor ℂ v₀,
      finsum_eq_sum_of_fintype]
    have hstep_m : ∀ m ∈ range (𝔪.exponent v₀),
        d ≤ (univ.filter (fun χ : Gal(L/ℚ) →* ℂˣ ↦ m + 1 ≤ exp_χ χ)).card := fun m hm ↦ by
      have hm_lt : m < 𝔪.exponent v₀ := mem_range.mp hm
      rw [TauCeti.ClassFieldTheory.exponent_abelianConductor v₀ w] at hm_lt
      have hnot_le := not_le.mpr hm_lt
      rw [TauCeti.ClassFieldTheory.conductorExponent_le_iff_upperRamificationGroup_eq_bot]
        at hnot_le
      let H_glob : Subgroup (L ≃ₐ[ℚ] L) :=
        (TauCeti.LocalFieldsRamification.upperRamificationGroup (v₀.adicCompletion ℚ)
          (w.adicCompletion L) ⟨m, _root_.Nat.cast_mem_ramificationIndexDomain m⟩).map ι_dec
      have hH_ne_bot : H_glob ≠ ⊥ := fun hbot ↦ hnot_le <| eq_bot_iff.mpr fun g hg ↦
        Subgroup.mem_bot.mpr (hι_inj ((Subgroup.mem_bot.mp
          (hbot ▸ Subgroup.mem_map_of_mem ι_dec hg)).trans (map_one ι_dec).symm))
      have h2 : 2 ≤ Nat.card H_glob := Finite.one_lt_card_iff_nontrivial.mpr
        ((Subgroup.nontrivial_iff_ne_bot H_glob).mpr hH_ne_bot)
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H_glob
      rw [hcard_gal] at hmul
      have hquot_le : Nat.card ((L ≃ₐ[ℚ] L) ⧸ H_glob) ≤ d := by nlinarith
      have hchar_ge : d ≤ (univ.filter (fun χ : Gal(L/ℚ) →* ℂˣ ↦ ¬ H_glob ≤ χ.ker)).card := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          CommGroup.card_monoidHom_not_le_ker ℂ H_glob, hcard_gal]
        omega
      refine hchar_ge.trans (card_le_card fun χ hχ ↦ mem_filter.mpr ⟨mem_univ χ, ?_⟩)
      dsimp only [exp_χ]
      rw [TauCeti.ClassFieldTheory.exponent_abelianConductor_fixedField_ker v₀ w χ]
      by_contra hle
      exact (mem_filter.mp hχ).2 fun _ ⟨g, hg, heq⟩ ↦ heq ▸
        ((TauCeti.LocalFieldsRamification.artinConductorExponent_le_iff
          (v₀.adicCompletion ℚ) (w.adicCompletion L) (χ.comp ι_dec)).mp
          (Nat.lt_succ_iff.mp (not_le.mp hle))) hg
    calc d * 𝔪.exponent v₀
        = ∑ _m ∈ range (𝔪.exponent v₀), d := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
      _ ≤ ∑ m ∈ range (𝔪.exponent v₀),
            (univ.filter (fun χ : Gal(L/ℚ) →* ℂˣ ↦ m + 1 ≤ exp_χ χ)).card := sum_le_sum hstep_m
      _ = ∑ χ : Gal(L/ℚ) →* ℂˣ, ∑ m ∈ range (𝔪.exponent v₀),
            if m + 1 ≤ exp_χ χ then 1 else 0 := by
          rw [← sum_comm]
          exact sum_congr rfl fun _ _ ↦ card_filter _ _
      _ ≤ ∑ χ : Gal(L/ℚ) →* ℂˣ, exp_χ χ := sum_le_sum fun χ _ ↦ by
          rw [← card_filter]
          exact (card_le_card fun m hm ↦
            mem_range.mpr (Nat.lt_of_succ_le (mem_filter.mp hm).2)).trans_eq (card_range _)

/-- **Minkowski Exponential Lower Bound on Totally Complex CM Discriminants**: for `3 ≤ d` and
`2 * d ≤ Module.finrank ℚ E`, `982 * 9 ^ (d - 3) ≤ (NumberField.discr E).natAbs`. -/
theorem minkowski_cm_discr_lower_bound (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {d : ℕ} (hd3 : 3 ≤ d) (hrank : 2 * d ≤ Module.finrank ℚ E) :
    982 * 9 ^ (d - 3) ≤ (NumberField.discr E).natAbs := by
  have hpi_gt : (3141592 : ℝ) / 1000000 < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (2 * n) / ((4 / Real.pi) ^ n * (n.factorial : ℝ) ^ 2)
  have ha_step : ∀ n : ℕ, 1 ≤ n → 3 * a n ≤ a (n + 1) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 := one_add_mul_le_pow
      (by linarith [div_nonneg zero_le_one hn_pos.le] : (-2 : ℝ) ≤ 1 / (n : ℝ)) n
    have hbern : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by linarith [mul_one_div_cancel hn_pos.ne']
    have hpow2n : 4 * (n : ℝ) ^ (2 * n) ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * n) := by
      have hmul := mul_le_mul_of_nonneg_right
        (by nlinarith : (4 : ℝ) ≤ ((1 + 1 / (n : ℝ)) ^ n) ^ 2) (pow_nonneg hn_pos.le (2 * n))
      rwa [← pow_mul, mul_comm n 2, ← mul_pow, show (1 + 1 / (n : ℝ)) * (n : ℝ) = ((n + 1 : ℕ) : ℝ)
        by push_cast
           field_simp [hn_pos.ne']] at hmul
    dsimp only [a]
    have hden_pos1 : 0 < (4 / Real.pi) ^ n * (n.factorial : ℝ) ^ 2 := by positivity
    rw [show ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) /
        ((4 / Real.pi) ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2) =
        (Real.pi / 4) * (((n + 1 : ℕ) : ℝ) ^ (2 * n) /
          ((4 / Real.pi) ^ n * (n.factorial : ℝ) ^ 2)) by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_succ (4 / Real.pi) n,
        Nat.factorial_succ, Nat.cast_mul]
      field_simp [hpi_pos.ne', (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), hden_pos1.ne']]
    nlinarith [(mul_div_assoc 4 _ _).symm.trans_le (div_le_div_of_nonneg_right hpow2n hden_pos1.le),
      div_nonneg (pow_nonneg hn_pos.le (2 * n)) hden_pos1.le]
  have ha_six : (982 : ℝ) < a 6 := by
    dsimp only [a]
    rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num, Nat.cast_ofNat, div_pow,
      show (6 : ℝ) ^ (2 * 6) / (4 ^ 6 / Real.pi ^ 6 * 720 ^ 2) =
        ((6 : ℝ) ^ 12 / (4 ^ 6 * 720 ^ 2)) * Real.pi ^ 6 by field_simp [hpi_pos.ne']]
    nlinarith [pow_lt_pow_left₀ hpi_gt (by norm_num) (n := 6) (by norm_num)]
  have ha_pow : ∀ k : ℕ, (982 : ℝ) * (3 : ℝ) ^ k < a (6 + k) := fun k ↦ by
    induction k with
    | zero => simpa using ha_six
    | succ m ih =>
      rw [pow_succ, show 6 + (m + 1) = (6 + m) + 1 by omega]
      linarith [ha_step (6 + m) (by omega)]
  set N := Module.finrank ℚ E
  have h1 := ha_pow (N - 6)
  rw [show 6 + (N - 6) = N by omega] at h1
  have hpow_le : (9 : ℝ) ^ (d - 3) ≤ (3 : ℝ) ^ (N - 6) := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hm : a N ≤ |(NumberField.discr E : ℝ)| := by
    simpa [a] using NumberField.abs_discr_ge_of_isTotallyComplex E
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hm
  refine le_of_lt (Nat.cast_lt.mp (show (((982 * 9 ^ (d - 3) : ℕ) : ℝ)) < _ from ?_))
  push_cast
  nlinarith

/-! ### 4. Montgomery–Vaughan Sieve Domination and `isArtinJetDecomposition_of_artinLift` -/

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem psi_sub_theta_le_seventeen_sqrt (y : ℕ) :
    Chebyshev.psi (y : ℝ) - Chebyshev.theta (y : ℝ) ≤ 17 * Real.sqrt (y : ℝ) := by
  rcases le_or_gt y 1 with hy1 | _
  · have hyR : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
    rw [Chebyshev.psi_eq_zero_of_le_one hyR, Chebyshev.theta_eq_zero_of_le_one hyR, sub_self]
    positivity
  · have hy1R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
    have hlog4 : Real.log 4 ≤ 7 / 5 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    have hsub : ∀ k : ℕ, 2 ≤ k →
        Chebyshev.psi ((y : ℝ) ^ (k : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt (y : ℝ) := fun k hk ↦
      (Chebyshev.psi_mono (by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hy1R
          (one_div (2 : ℝ) ▸ inv_anti₀ (by norm_num) (by exact_mod_cast hk)))).trans
        (Chebyshev.psi_le_const_mul_self (Real.sqrt_nonneg (y : ℝ)))
    nlinarith [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (y : ℝ), hsub 2 le_rfl,
      hsub 3 (by norm_num), hsub 5 (by norm_num), Real.sqrt_nonneg (y : ℝ)]

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem sum_log_div_prime_pow_ge_two_le (M : ℕ) :
    ∑ p ∈ M.primesLE, ∑ i ∈ Icc 2 M, (1 / (p : ℝ)) ^ i * Real.log (p : ℝ) ≤ 4 := by
  have hterm_n : ∀ n : ℕ, 2 ≤ n → Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      4 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) := fun n hn ↦ by
    have hx2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set x : ℝ := (n : ℝ)
    set u := Real.sqrt (x - 1)
    set v := Real.sqrt x
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
    have hu2 : u ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
    have hv2 : v ^ 2 = x := Real.sq_sqrt (by linarith)
    have hlog : Real.log x ≤ 2 * (v - 1) := by
      conv_lhs => rw [← hv2, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos hv_pos]
    rw [div_le_iff₀ (by nlinarith : 0 < x * (x - 1)), show 4 * (1 / u - 1 / v) * (x * (x - 1)) =
      4 * (x * u - (x - 1) * v) by
        rw [show 4 * (1 / u - 1 / v) * (x * (x - 1)) =
          (4 * (v - u) * (x * (x - 1))) / (u * v) by field_simp [hu_pos.ne', hv_pos.ne'],
          div_eq_iff (mul_ne_zero hu_pos.ne' hv_pos.ne')]
        linear_combination -4 * x * v * hu2 + 4 * (x - 1) * u * hv2]
    refine le_of_mul_le_mul_right ?_ (add_pos hv_pos hu_pos)
    rw [show 4 * (x * u - (x - 1) * v) * (v + u) = 4 * (u * v) by
      linear_combination 4 * x * hu2 - 4 * (x - 1) * hv2]
    nlinarith [Real.le_sqrt_of_sq_le (by linarith : 1 ^ 2 ≤ x - 1),
      mul_le_mul_of_nonneg_right hlog (add_nonneg hv_pos.le hu_pos.le),
      mul_nonneg hu_pos.le (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith : x - 1 ≤ x)))]
  have htelesc : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Icc 2 N, 4 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) =
        4 * (1 - 1 / Real.sqrt (N : ℝ)) := fun N hN ↦ by
    induction N, hN using Nat.le_induction with
    | base =>
      rw [Icc_self, sum_singleton]
      norm_num
    | succ k _ ih =>
      rw [sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
      ring
  rcases lt_or_ge M 2 with hM2 | hM2
  · rw [eq_empty_iff_forall_notMem.mpr fun p hp ↦ absurd (Nat.two_le_of_mem_primesLE hp)
      (not_le_of_gt (lt_of_le_of_lt (Nat.le_of_mem_primesLE hp) hM2)), sum_empty]
    norm_num
  · have hp_le : ∀ p ∈ M.primesLE, ∑ i ∈ Icc 2 M, (1 / (p : ℝ)) ^ i * Real.log (p : ℝ) ≤
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := fun p hp ↦ by
      have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hsh : ∑ i ∈ Icc 2 M, (1 / (p : ℝ)) ^ i ≤
          (1 / (p : ℝ)) * ∑ j ∈ Icc 1 M, (1 / (p : ℝ)) ^ j :=
        (sum_le_sum_of_subset_of_nonneg (t := (Icc 1 M).image (· + 1)) (fun i hi ↦ by
          obtain ⟨_, _⟩ := mem_Icc.mp hi
          exact mem_image.mpr ⟨i - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          fun _ _ _ ↦ by positivity).trans_eq ((sum_image fun _ _ _ _ h ↦ by omega).trans
            ((sum_congr rfl fun j _ ↦ pow_succ' _ j).trans (mul_sum _ _ _).symm))
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hsh.trans
        (mul_le_mul_of_nonneg_left (sum_inv_prime_pow_le hp2 M) (by positivity)))
        (log_nat_nonneg p)).trans_eq (by field_simp [hp_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0)])
    refine ((sum_le_sum hp_le).trans ((sum_le_sum_of_subset_of_nonneg
      (fun p hp ↦ mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩)
      fun n hn _ ↦ by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
        exact div_nonneg (log_nat_nonneg n) (by nlinarith)).trans
      ((sum_le_sum fun n hn ↦ hterm_n n (mem_Icc.mp hn).1).trans_eq (htelesc M hM2)))).trans ?_
    linarith [show 0 ≤ 1 / Real.sqrt (M : ℝ) by positivity]

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem sum_Icc_ite_div_le {M a : ℕ} (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) :
    (∑ k ∈ Icc 1 M, if a ≤ M / k then c else 0) ≤ (M : ℝ) * (c / (a : ℝ)) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_div_assoc', le_div_iff₀ haR, mul_right_comm]
  have hcard : (((Icc 1 M).filter (fun k ↦ a ≤ M / k)).card : ℝ) ≤ ((M / a : ℕ) : ℝ) := by
    exact_mod_cast (card_le_card (t := Icc 1 (M / a)) fun k hk ↦ mem_Icc.mpr
      ⟨(mem_Icc.mp (mem_filter.mp hk).1).1, (Nat.le_div_iff_mul_le ha).mpr
        (Nat.mul_comm a k ▸ (Nat.le_div_iff_mul_le (mem_Icc.mp (mem_filter.mp hk).1).1).mp
          (mem_filter.mp hk).2)⟩).trans_eq (by simp)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcard haR.le).trans
    (by exact_mod_cast Nat.div_mul_le_self M a)) hc

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem harmonic_slice_sum_le {K_ord X₀ Y_cut : ℕ} (hX : 1 ≤ X₀) (hXY : X₀ ≤ Y_cut) :
    ∑ k ∈ (Icc 1 K_ord).filter (fun k ↦ X₀ < K_ord / k ∧ K_ord / k < Y_cut),
      ((K_ord / k : ℕ) : ℝ) ≤ (K_ord : ℝ) * (1 + Real.log ((Y_cut : ℝ) / (X₀ : ℝ))) := by
  have hX_pos : (0 : ℝ) < (X₀ : ℝ) := Nat.cast_pos.mpr hX
  have hY_pos : (0 : ℝ) < (Y_cut : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_yx_nn : 0 ≤ Real.log ((Y_cut : ℝ) / (X₀ : ℝ)) :=
    Real.log_nonneg ((one_le_div hX_pos).mpr (by exact_mod_cast hXY))
  rcases eq_or_ne K_ord 0 with rfl | hK_ne
  · simp
  set a : ℕ := K_ord / Y_cut + 1
  set b : ℕ := K_ord / (X₀ + 1)
  have ha1 : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have hsub : (Icc 1 K_ord).filter (fun k ↦ X₀ < K_ord / k ∧ K_ord / k < Y_cut) ⊆ Icc a b :=
    fun k hk ↦ by
      obtain ⟨hk_icc, hk_gt, hk_lt⟩ := mem_filter.mp hk
      have hmul1 : (X₀ + 1) * k ≤ K_ord := (Nat.le_div_iff_mul_le (mem_Icc.mp hk_icc).1).mp hk_gt
      refine mem_Icc.mpr ⟨by_contra fun hlt ↦ ?_,
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])⟩
      have hmul2 : k * Y_cut ≤ K_ord :=
        (Nat.le_div_iff_mul_le (by omega : 0 < Y_cut)).mp (Nat.lt_succ_iff.mp (not_le.mp hlt))
      exact not_le_of_gt hk_lt ((Nat.le_div_iff_mul_le (mem_Icc.mp hk_icc).1).mpr
        (by rwa [mul_comm]))
  rcases lt_or_ge b a with hba | hab
  · have hsub0 : (Icc 1 K_ord).filter (fun k ↦ X₀ < K_ord / k ∧ K_ord / k < Y_cut) ⊆ ∅ := by
      rwa [Icc_eq_empty (not_le.mpr hba)] at hsub
    rw [subset_empty.mp hsub0, sum_empty]
    positivity
  · have hharm : ∀ m : ℕ, ∑ k ∈ Icc a (a + m), (1 / (k : ℝ)) ≤
        1 + Real.log (((a + m : ℕ) : ℝ) / (a : ℝ)) := fun m ↦ by
      induction m with
      | zero =>
        rw [add_zero, Icc_self, sum_singleton, div_self (by positivity), Real.log_one, add_zero]
        exact (div_le_one (by positivity)).mpr (by exact_mod_cast ha1)
      | succ n ih =>
        change ∑ k ∈ Icc a ((a + n) + 1), (1 / (k : ℝ)) ≤
          1 + Real.log (((a + n + 1 : ℕ) : ℝ) / (a : ℝ))
        rw [sum_Icc_succ_top (le_trans (Nat.le_add_right a n) (Nat.le_succ _))]
        have hn_pos : (0 : ℝ) < ((a + n : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (le_trans ha1 (Nat.le_add_right a n))
        have hn1_pos : (0 : ℝ) < ((a + n + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        rw [Real.log_div hn_pos.ne' hn1_pos.ne', show ((a + n : ℕ) : ℝ) / ((a + n + 1 : ℕ) : ℝ) -
          1 = -(1 / ((a + n + 1 : ℕ) : ℝ)) by
            push_cast
            field_simp [hn1_pos.ne']
            ring] at h1
        rw [Real.log_div (by positivity) (by positivity)] at ih ⊢
        linarith
    have hb_le : (b : ℝ) ≤ (K_ord : ℝ) / (X₀ : ℝ) := (le_div_iff₀ hX_pos).mpr
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right X₀ 1))
        (Nat.cast_nonneg _)).trans (by exact_mod_cast Nat.div_mul_le_self K_ord (X₀ + 1)))
    have ha_gt : (K_ord : ℝ) / (Y_cut : ℝ) < (a : ℝ) := (div_lt_iff₀ hY_pos).mpr
      (by exact_mod_cast (show K_ord < a * Y_cut by
        dsimp only [a]
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add (by omega : 0 < Y_cut)))
    have hK_pos : (0 : ℝ) < (K_ord : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_le : ((a + (b - a) : ℕ) : ℝ) / (a : ℝ) ≤ (Y_cut : ℝ) / (X₀ : ℝ) := by
      rw [show a + (b - a) = b by omega]
      exact (div_le_div₀ (by positivity) hb_le (div_pos hK_pos hY_pos) ha_gt.le).trans_eq
        (by field_simp [hK_pos.ne', hX_pos.ne', hY_pos.ne'])
    refine ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
      ((sum_le_sum fun k hk ↦ ?_).trans_eq (by
        rw [← mul_sum, show a + (b - a) = b by omega] :
          ∑ k ∈ Icc a b, (K_ord : ℝ) * (1 / (k : ℝ)) =
            (K_ord : ℝ) * ∑ k ∈ Icc a (a + (b - a)), (1 / (k : ℝ))))).trans
      (mul_le_mul_of_nonneg_left ((hharm (b - a)).trans
        (add_le_add le_rfl (Real.log_le_log (by positivity) hdiv_le))) (Nat.cast_nonneg _))
    rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr (le_trans ha1 (mem_Icc.mp hk).1))]
    exact_mod_cast Nat.div_mul_le_self K_ord k

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem offCmCoset_prime_sum_le {cond₀ d y : ℕ} [NeZero cond₀] (hc3 : 3 ≤ cond₀)
    (hd : 1 ≤ d) (hy : cond₀ < y) {Q : Type*} [CommGroup Q] [Fintype Q]
    (hcardQ : Fintype.card Q = 2 * d) (π_Q : (ZMod cond₀)ˣ →* Q)
    (hsurj : Function.Surjective π_Q) (g₀ : Q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y ∧ ∃ hc : Nat.Coprime p cond₀,
      π_Q (ZMod.unitOfCoprime p hc) = g₀) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤
      (y : ℝ) * Real.log (y : ℝ) / ((d : ℝ) * Real.log ((y : ℝ) / (cond₀ : ℝ))) := by
  classical
  set U_g := univ.filter (fun u : (ZMod cond₀)ˣ ↦ π_Q u = g₀)
  obtain ⟨u₀, rfl⟩ := hsurj g₀
  have hker_card : U_g.card = Nat.card π_Q.ker := by
    rw [← Fintype.card_coe U_g, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun x : {u // u ∈ U_g} ↦ ⟨x.1 * u₀⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, (mem_filter.mp x.2).2, mul_inv_cancel]⟩,
      fun v ↦ ⟨v.1 * u₀, mem_filter.mpr ⟨mem_univ _, by
        rw [map_mul, MonoidHom.mem_ker.mp v.2, one_mul]⟩⟩,
      fun x ↦ Subtype.ext (inv_mul_cancel_right x.1 u₀),
      fun v ↦ Subtype.ext (mul_inv_cancel_right v.1 u₀)⟩
  have htot_eq : cond₀.totient = 2 * d * U_g.card := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup π_Q.ker
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π_Q hsurj).toEquiv,
      Nat.card_eq_fintype_card, hcardQ, ← hker_card] at hlag
  have hUg_pos : 1 ≤ U_g.card := card_pos.mpr ⟨u₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hy_gt_c : (cond₀ : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hlog_yc_pos : 0 < Real.log ((y : ℝ) / (cond₀ : ℝ)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr hy_gt_c)
  let fib (u : (ZMod cond₀)ˣ) : Finset ℕ := S.filter (fun p ↦ (p : ZMod cond₀) = (u : ZMod cond₀))
  have hS_bunion : S = U_g.biUnion fib := ext fun p ↦ by
    rw [mem_biUnion]
    refine ⟨fun hp ↦ ?_, fun ⟨_, _, hpf⟩ ↦ (mem_filter.mp hpf).1⟩
    obtain ⟨_, _, hc, hπp⟩ := hS p hp
    exact ⟨ZMod.unitOfCoprime p hc, mem_filter.mpr ⟨mem_univ _, hπp⟩,
      mem_filter.mpr ⟨hp, (ZMod.coe_unitOfCoprime p hc).symm⟩⟩
  have hfib_le : ∀ u ∈ U_g, (fib u).card ≤
      PaperLib.NumberTheory.Sieve.ProgressionSieve.primeCountProg cond₀ (u : ZMod cond₀).val (y : ℝ)
        := fun u _ ↦
    card_le_card fun p hp ↦ by
      obtain ⟨hpS, hmod⟩ := mem_filter.mp hp
      rw [Nat.floor_natCast]
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS p hpS).1.one_le, (hS p hpS).2.1⟩, (hS p hpS).1, ?_⟩
      rwa [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  calc ∑ p ∈ S, Real.log (p : ℝ)
      ≤ (S.card : ℝ) * Real.log (y : ℝ) := (sum_le_sum fun p hp ↦ Real.log_le_log
          (Nat.cast_pos.mpr (hS p hp).1.pos) (Nat.cast_le.mpr (hS p hp).2.1)).trans_eq
            (by rw [sum_const, nsmul_eq_mul])
    _ ≤ (∑ u ∈ U_g, ((fib u).card : ℝ)) * Real.log (y : ℝ) := by
          rw [← Nat.cast_sum, hS_bunion]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (log_nat_nonneg y)
    _ ≤ (∑ u ∈ U_g, 2 * (y : ℝ) / ((cond₀.totient : ℝ) * Real.log ((y : ℝ) / (cond₀ : ℝ)))) *
          Real.log (y : ℝ) := mul_le_mul_of_nonneg_right (sum_le_sum fun u hu ↦
            (Nat.cast_le.mpr (hfib_le u hu)).trans
              (PaperLib.NumberTheory.Sieve.ProgressionSieve.brunTitchmarsh_initial_bound
              (by omega) (u : ZMod cond₀).val hy_gt_c).2) (log_nat_nonneg y)
    _ = (y : ℝ) * Real.log (y : ℝ) / ((d : ℝ) * Real.log ((y : ℝ) / (cond₀ : ℝ))) := by
          set u_c : ℝ := (U_g.card : ℝ)
          have hu_ne : u_c ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have htotR : (cond₀.totient : ℝ) = 2 * (d : ℝ) * u_c := by
            rw [htot_eq]
            push_cast
            ring
          rw [sum_const, nsmul_eq_mul, htotR, mul_div_assoc', div_mul_eq_mul_div,
            div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd_ne) hu_ne)
              hlog_yc_pos.ne') (mul_ne_zero hd_ne hlog_yc_pos.ne')]
          ring

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem cm_discr_log_and_cut_bounds {d_desc N_E cond₀ : ℕ} (hd3 : 3 ≤ d_desc)
    (hc3 : 3 ≤ cond₀) (hmink : 982 * 9 ^ (d_desc - 3) ≤ N_E) (hpow_dvd : cond₀ ^ d_desc ∣ N_E) :
    let Y_cut := max 20000000 (N_E ^ 2)
    let X₀ := max 9 (cond₀ ^ 2)
    X₀ ≤ Y_cut ∧
    (∀ {y : ℕ}, Y_cut ≤ y → 2 * Real.log (N_E : ℝ) + 17 * (d_desc : ℝ) * Real.sqrt (y : ℝ) ≤
      (y : ℝ) * (1 / (2 * (d_desc : ℝ) - 1) - (19 / 20) / Real.log (y : ℝ))) ∧
    ((Real.log 2 + Real.log (N_E : ℝ)) + 8 * (((d_desc : ℝ) - 2) / (d_desc : ℝ)) +
      2 * (((d_desc : ℝ) - 2) / (d_desc : ℝ)) * (Real.log (X₀ : ℝ) + 7) +
      (1 / 2) * (1 + Real.log ((Y_cut : ℝ) / (X₀ : ℝ))) ≤
      4 * Real.log (((N_E + 2 : ℕ) : ℝ))) := by
  intro Y_cut X₀
  have h9p : 1 ≤ 9 ^ (d_desc - 3) := Nat.one_le_pow _ _ (by norm_num)
  have hNE_ge : 982 ≤ N_E := le_trans (by omega) hmink
  have hcd_le : cond₀ ^ d_desc ≤ N_E := Nat.le_of_dvd (by omega) hpow_dvd
  have hc_le : cond₀ ≤ N_E := (Nat.le_self_pow (by omega : d_desc ≠ 0) cond₀).trans hcd_le
  have hXY : X₀ ≤ Y_cut := max_le (le_trans (by norm_num) (le_max_left _ _))
    (le_trans (Nat.pow_le_pow_left hc_le 2) (le_max_right _ _))
  have hlog982 : (658 : ℝ) / 100 ≤ Real.log 982 := by
    have h1 := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 19 ≤ 982 ^ 2)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1
    linarith [Real.log_two_gt_d9]
  have hlog9_lo : (217 : ℝ) / 100 ≤ Real.log 9 := by
    have h1 := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 22 ≤ 9 ^ 7)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1
    linarith [Real.log_two_gt_d9]
  have hlog9_hi : Real.log 9 ≤ 5 / 2 := by
    have h1 := Real.log_le_log (by norm_num) (by norm_num : (9 : ℝ) ^ 2 ≤ 2 ^ 7)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1
    linarith [Real.log_two_lt_d9]
  set L : ℝ := Real.log (N_E : ℝ)
  have hL_lo : (658 : ℝ) / 100 + (217 / 100) * ((d_desc - 3 : ℕ) : ℝ) ≤ L := by
    have h1 := Real.log_le_log (by positivity)
      (by exact_mod_cast hmink : ((982 * 9 ^ (d_desc - 3) : ℕ) : ℝ) ≤ N_E)
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Nat.cast_ofNat, Nat.cast_ofNat] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (d_desc - 3)]
  have hd3R : (3 : ℝ) ≤ (d_desc : ℝ) := by exact_mod_cast hd3
  have hd_sub3 : ((d_desc - 3 : ℕ) : ℝ) = (d_desc : ℝ) - 3 := Nat.cast_sub hd3
  refine ⟨hXY, fun {y} hy ↦ ?_, ?_⟩
  · have hy_2e7 : 20000000 ≤ y := le_trans (le_max_left _ _) hy
    have hy_sq : N_E ^ 2 ≤ y := le_trans (le_max_right _ _) hy
    have h2L_logy : 2 * L ≤ Real.log (y : ℝ) := by
      have h1 := Real.log_le_log (by positivity)
        (by exact_mod_cast hy_sq : ((N_E ^ 2 : ℕ) : ℝ) ≤ y)
      rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
    have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (d_desc - 3)]
    have h2d1_pos : 0 < 2 * (d_desc : ℝ) - 1 := by linarith
    have hlog_part : (19 / 20 : ℝ) / Real.log (y : ℝ) ≤ (3 / 4) / (2 * (d_desc : ℝ) - 1) :=
      (div_le_div_iff₀ hlogy_pos h2d1_pos).mpr (by linarith)
    have hNE_sy : (N_E : ℝ) ≤ Real.sqrt (y : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hy_sq)
    have h2L_NE : 2 * L ≤ (N_E : ℝ) := by
      have hsqN : Real.sqrt (N_E : ℝ) ^ 2 = (N_E : ℝ) := Real.sq_sqrt (by positivity)
      have hlN : L ≤ 2 * (Real.sqrt (N_E : ℝ) - 1) := by
        dsimp only [L]
        conv_lhs => rw [← hsqN, Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < N_E))]
      nlinarith [sq_nonneg (Real.sqrt (N_E : ℝ) - 2)]
    have hpoly_sy : 4 * (17 * (d_desc : ℝ) + 1) * (2 * (d_desc : ℝ) - 1) ≤ Real.sqrt (y : ℝ) := by
      rcases eq_or_lt_of_le hd3 with rfl | hd4
      · norm_num
        exact Real.le_sqrt_of_sq_le
          (by exact_mod_cast (le_trans (by norm_num : 1040 ^ 2 ≤ 20000000) hy_2e7))
      · have hind : ∀ j : ℕ, 4 * (17 * ((4 + j : ℕ) : ℝ) + 1) * (2 * ((4 + j : ℕ) : ℝ) - 1) ≤
            982 * (9 : ℝ) ^ (j + 1) := fun j ↦ by
          induction j with
          | zero => norm_num
          | succ m ih =>
            push_cast [pow_succ] at ih ⊢
            nlinarith
        have hj := hind (d_desc - 4)
        rw [show 4 + (d_desc - 4) = d_desc by omega, show d_desc - 4 + 1 = d_desc - 3 by omega]
          at hj
        exact hj.trans ((by exact_mod_cast hmink : 982 * (9 : ℝ) ^ (d_desc - 3) ≤ N_E).trans hNE_sy)
    have hmul_sy : (17 * (d_desc : ℝ) + 1) * Real.sqrt (y : ℝ) ≤
        (y : ℝ) * ((1 / 4) / (2 * (d_desc : ℝ) - 1)) := by
      conv_rhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg y)]
      rw [mul_div_assoc', le_div_iff₀ h2d1_pos]
      nlinarith [Real.sqrt_nonneg (y : ℝ)]
    have hfrac_id : 1 / (2 * (d_desc : ℝ) - 1) - 3 / 4 / (2 * (d_desc : ℝ) - 1) =
        1 / 4 / (2 * (d_desc : ℝ) - 1) := by ring
    exact ((by linarith : 2 * L + 17 * (d_desc : ℝ) * Real.sqrt (y : ℝ) ≤
      (17 * (d_desc : ℝ) + 1) * Real.sqrt (y : ℝ)).trans hmul_sy).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg y))
  · have hlogX_hi : Real.log (X₀ : ℝ) ≤ (2 / 3 : ℝ) * L := by
      dsimp only [X₀]
      rcases max_choice 9 (cond₀ ^ 2) with hX | hX
      · rw [hX, Nat.cast_ofNat]
        linarith [Nat.cast_nonneg (α := ℝ) (d_desc - 3)]
      · rw [hX, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
        have h1 := Real.log_le_log (by positivity)
          (by exact_mod_cast hcd_le : ((cond₀ ^ d_desc : ℕ) : ℝ) ≤ N_E)
        rw [Nat.cast_pow, Real.log_pow] at h1
        nlinarith [log_nat_nonneg cond₀]
    have hlogY_hi : Real.log (Y_cut : ℝ) ≤ max (17 : ℝ) (2 * L) := by
      dsimp only [Y_cut]
      rcases max_choice 20000000 (N_E ^ 2) with hY | hY
      · rw [hY, Nat.cast_ofNat]
        have h73 := Real.log_le_log (by norm_num) (by norm_num : (20000000 : ℝ) ^ 3 ≤ 2 ^ 73)
        rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h73
        exact (by linarith [Real.log_two_lt_d9] : Real.log 20000000 ≤ 17).trans (le_max_left _ _)
      · rw [hY, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
        exact le_max_right _ _
    have hX9 : 9 ≤ X₀ := le_max_left _ _
    have hY2 : 20000000 ≤ Y_cut := le_max_left _ _
    rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
    have hd_pos : (0 : ℝ) < (d_desc : ℝ) := by positivity
    have hLN2 := Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_add_right N_E 2))
    suffices hmul_d : (d_desc : ℝ) * ((Real.log 2 + L) + 8 * (((d_desc : ℝ) - 2) / (d_desc : ℝ)) +
        2 * (((d_desc : ℝ) - 2) / (d_desc : ℝ)) * (Real.log (X₀ : ℝ) + 7) +
        (1 / 2) * (1 + (Real.log (Y_cut : ℝ) - Real.log (X₀ : ℝ)))) ≤ (d_desc : ℝ) * (4 * L) from
      (le_of_mul_le_mul_left hmul_d hd_pos).trans (by linarith)
    rw [show (d_desc : ℝ) * ((Real.log 2 + L) + 8 * (((d_desc : ℝ) - 2) / (d_desc : ℝ)) +
        2 * (((d_desc : ℝ) - 2) / (d_desc : ℝ)) * (Real.log (X₀ : ℝ) + 7) +
        (1 / 2) * (1 + (Real.log (Y_cut : ℝ) - Real.log (X₀ : ℝ)))) =
        (d_desc : ℝ) * (Real.log 2 + L) + 22 * ((d_desc : ℝ) - 2) +
          ((3 * (d_desc : ℝ) - 8) / 2) * Real.log (X₀ : ℝ) +
          (1 / 2) * (d_desc : ℝ) * (1 + Real.log (Y_cut : ℝ)) by
      field_simp [hd_pos.ne']
      ring]
    have hx_part : ((3 * (d_desc : ℝ) - 8) / 2) * Real.log (X₀ : ℝ) ≤
        ((3 * (d_desc : ℝ) - 8) / 3) * L :=
      (mul_le_mul_of_nonneg_left hlogX_hi (by linarith)).trans_eq (by ring)
    have hlog2_lt := Real.log_two_lt_d9
    rcases max_choice (17 : ℝ) (2 * L) with hYm | hYm
    · rw [hYm] at hlogY_hi
      nlinarith [sq_nonneg ((d_desc : ℝ) - 4)]
    · rw [hYm] at hlogY_hi
      nlinarith [sq_nonneg ((d_desc : ℝ) - 4)]

/-- Auxiliary internal helper theorem for Artin reciprocity coset jet bounds. -/
theorem offCm_prime_sum_le_coprimeChebyshevSum {cond y : ℕ} {off_pi : ℕ → ℕ → Bool} :
    (∑ p ∈ (range (y + 1)).filter (fun p ↦ p.Prime ∧ p.Coprime cond),
      ∑ i ∈ Icc 1 y, if p ^ i ≤ y ∧ off_pi p i = true then Real.log (p : ℝ) else 0) ≤
      coprimeChebyshevSum cond y := by
  rw [coprimeChebyshevSum_def]
  exact sum_le_sum fun p _ ↦ sum_le_sum fun i _ ↦ if h : p ^ i ≤ y ∧ off_pi p i = true then
    by rw [ite_eq_left h, ite_eq_left h.1] else (ite_eq_right h).trans_le (ite_log_nat_nonneg _ p)

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ArtinCosetSum
