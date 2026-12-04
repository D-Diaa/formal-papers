module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Non-Monic Hensel Lifting and Integral Local Permanence over Henselian Local Rings

This module develops univariate non-monic Hensel root lifting with subideal congruence
sharpening, arbitrary integral local permanence, idempotent locality characterizations for
integral algebras, and integral closure permanence over Henselian local rings.

## Main declarations

* `Polynomial.isUnit_eval_derivative_of_isUnit_quotientMk`,
  `Polynomial.isUnit_quotientMk_eval_derivative`, `Polynomial.eq_of_isRoot_of_sub_mem`,
  `Polynomial.sub_mem_of_isRoot_of_sub_mem`, `Polynomial.existsUnique_isRoot_sub_mem`,
  `Polynomial.existsUnique_isRoot_sub_mem_of_le`,
  `TauCeti.HenselianLocalRing.existsUnique_isRoot_residue_eq`.
* `TauCeti.HenselianLocalRing.radical_map_maximalIdeal_of_isIntegral`,
  `TauCeti.HenselianLocalRing.of_isIntegral`,
  `TauCeti.HenselianLocalRing.isLocalRing_tfae_of_isIntegral`,
  `TauCeti.HenselianLocalRing.isLocalRing_iff_connectedSpace_of_isIntegral`,
  `TauCeti.HenselianLocalRing.isLocalRing_iff_forall_isIdempotentElem_of_isIntegral`,
  `TauCeti.HenselianLocalRing.isLocalRing_iff_forall_quotient_isIdempotentElem_of_isIntegral`,
  `TauCeti.HenselianLocalRing.isLocalRing_of_isIntegral_of_isDomain`,
  `TauCeti.HenselianLocalRing.of_isIntegral_of_isDomain`,
  `TauCeti.HenselianLocalRing.isLocalRing_integralClosure`,
  `TauCeti.HenselianLocalRing.henselianLocalRing_integralClosure`,
  `TauCeti.HenselianLocalRing.isFractionRing_integralClosure_of_isAlgebraic`,
  `TauCeti.HenselianLocalRing.henselianLocalRing_integralClosure_of_isAlgebraic`.
-/

public section

open Polynomial IsLocalRing

/-! ### Unique Non-Monic Hensel Lifting and Subideal Congruence Sharpening -/

namespace Polynomial

section NonMonicHensel

variable {R : Type*} [CommRing R] {I J : Ideal R} [HenselianRing R I]

/-- Over a Henselian pair `(R, I)`, a unit derivative coset in `R ⧸ I` lifts to a unit in `R`. -/
theorem isUnit_eval_derivative_of_isUnit_quotientMk (f : R[X]) {a₀ : R}
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    IsUnit (f.derivative.eval a₀) := by
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
  exact isUnit_of_map_unit (Ideal.Quotient.mk I) _ hu

/-- Over a Henselian pair `(R, I)`, a unit derivative coset in `R ⧸ I` maps to a unit in `R ⧸ J` for
any ideal `J` of `R` (in particular for `J ≤ I`). -/
theorem isUnit_quotientMk_eval_derivative (J : Ideal R) (f : R[X]) {a₀ : R}
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    IsUnit (Ideal.Quotient.mk J (f.derivative.eval a₀)) :=
  (f.isUnit_eval_derivative_of_isUnit_quotientMk hu).map (Ideal.Quotient.mk J)

/-- Uniqueness of simple roots in Hensel's lemma without monicity over a Henselian pair `(R, I)`. -/
theorem eq_of_isRoot_of_sub_mem {f : R[X]} {a₀ a b : R}
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)))
    (ha : f.IsRoot a) (hb : f.IsRoot b) (ha₀ : a - a₀ ∈ I) (hb₀ : b - a₀ ∈ I) : a = b := by
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a (b - a)
  rw [show a + (b - a) = b by ring, hb.eq_zero, ha.eq_zero, add_zero] at hc
  have hfac : (c * (b - a) + f.derivative.eval a) * (b - a) = 0 := by linear_combination hc
  have hunit : IsUnit (c * (b - a) + f.derivative.eval a) := by
    have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
    apply isUnit_of_map_unit (Ideal.Quotient.mk I)
    have hdiff : b - a ∈ I := by
      simpa [sub_sub_sub_cancel_right] using I.sub_mem hb₀ ha₀
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hdiff, mul_zero, zero_add,
      ← eval_map_apply, Ideal.Quotient.eq.mpr ha₀, eval_map_apply]
    exact hu
  exact (sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hfac)).symm

/-- Subideal congruence sharpening for non-monic Hensel roots: if `f(a₀) ∈ J` and `f'(a₀)` is a unit
modulo `I`, then any root `a` of `f` congruent to `a₀` modulo `I` satisfies `a - a₀ ∈ J`. -/
theorem sub_mem_of_isRoot_of_sub_mem {f : R[X]} {a₀ a : R} (hfJ : f.eval a₀ ∈ J)
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)))
    (ha : f.IsRoot a) (haI : a - a₀ ∈ I) : a - a₀ ∈ J := by
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a₀ (a - a₀)
  rw [show a₀ + (a - a₀) = a by ring, ha.eq_zero] at hc
  have heq : (c * (a - a₀) + f.derivative.eval a₀) * (a - a₀) = -f.eval a₀ := by
    linear_combination hc
  have hunit : IsUnit (c * (a - a₀) + f.derivative.eval a₀) := by
    have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
    apply isUnit_of_map_unit (Ideal.Quotient.mk I)
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr haI] using hu
  exact (J.unit_mul_mem_iff_mem hunit).mp (heq ▸ J.neg_mem hfJ)

/-- **Unique non-monic Hensel lifting.** Over a Henselian pair `(R, I)`, any polynomial `f : R[X]`
with `f(a₀) ∈ I` and unit derivative coset in `R ⧸ I` has a unique root congruent to `a₀`
modulo `I`. -/
theorem existsUnique_isRoot_sub_mem (f : R[X]) {a₀ : R} (hfI : f.eval a₀ ∈ I)
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃! a : R, f.IsRoot a ∧ a - a₀ ∈ I := by
  obtain ⟨a, ha, haI⟩ := f.exists_isRoot_sub_mem hfI hu
  exact ⟨a, ⟨ha, haI⟩, fun b ⟨hb, hbI⟩ ↦ (eq_of_isRoot_of_sub_mem hu ha hb haI hbI).symm⟩

/-- **Unique non-monic Hensel lifting with subideal congruence.** If `J ≤ I`, `f(a₀) ∈ J`, and
`f'(a₀)` is a unit in `R ⧸ I`, then `f` has a unique root congruent to `a₀` modulo `J`. -/
theorem existsUnique_isRoot_sub_mem_of_le (hJI : J ≤ I) (f : R[X]) {a₀ : R}
    (hfJ : f.eval a₀ ∈ J) (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃! a : R, f.IsRoot a ∧ a - a₀ ∈ J := by
  let _ : HenselianRing R J := Ideal.henselianRing_of_le hJI
  exact f.existsUnique_isRoot_sub_mem hfJ (f.isUnit_quotientMk_eval_derivative J hu)

end NonMonicHensel

end Polynomial

namespace TauCeti.HenselianLocalRing

/-- Over a Henselian local ring `R`, any polynomial `f : R[X]` with `f(a₀) ∈ maximalIdeal R` and
`IsUnit (f'(a₀))` admits a unique root `a : R` having the same residue as `a₀`. -/
theorem existsUnique_isRoot_residue_eq {R : Type*} [CommRing R] [HenselianLocalRing R]
    (f : R[X]) {a₀ : R} (hf : f.eval a₀ ∈ maximalIdeal R) (hu : IsUnit (f.derivative.eval a₀)) :
    ∃! a : R, f.IsRoot a ∧ residue R a = residue R a₀ := by
  obtain ⟨a, ⟨ha, ha_mem⟩, huniq⟩ := f.existsUnique_isRoot_sub_mem hf
    (hu.map (Ideal.Quotient.mk (maximalIdeal R)))
  exact ⟨a, ⟨ha, Ideal.Quotient.eq.mpr ha_mem⟩, fun b ⟨hb, hbres⟩ ↦
    huniq b ⟨hb, Ideal.Quotient.eq.mp hbres⟩⟩

/-! ### Integral Local Permanence and Idempotent Locality over Henselian Local Rings -/

section IntegralLocality

/-- For any integral local algebra `S` over a local ring `R`, `√(𝔪_R S) = 𝔪_S`. -/
theorem radical_map_maximalIdeal_of_isIntegral {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Algebra.IsIntegral R S] :
    ((maximalIdeal R).map (algebraMap R S)).radical = maximalIdeal S := by
  apply le_antisymm
  · rw [(Ideal.IsPrime.radical_le_iff inferInstance), Ideal.map_le_iff_le_comap]
    exact (Ideal.comap_eq_maximalIdeal_of_isIntegral (maximalIdeal S)).ge
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hmap_le, hP⟩ ↦ ?_
    have hcomap_prime : (P.comap (algebraMap R S)).IsPrime := hP.comap (algebraMap R S)
    have hcomap_eq : P.comap (algebraMap R S) = maximalIdeal R :=
      ((maximalIdeal.isMaximal R).eq_of_le hcomap_prime.ne_top
        (Ideal.map_le_iff_le_comap.mp hmap_le)).symm
    have hP_max : P.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) P
        (by change (P.comap (algebraMap R S)).IsMaximal; exact hcomap_eq ▸ maximalIdeal.isMaximal R)
    exact (IsLocalRing.eq_maximalIdeal hP_max).ge

/-- **Integral local permanence.** Every integral local commutative algebra `S` over a Henselian
local ring `R` is itself a Henselian local ring, without any module-finiteness assumption. -/
theorem of_isIntegral (R S : Type*) [CommRing R] [HenselianLocalRing R] [CommRing S]
    [IsLocalRing S] [Algebra R S] [Algebra.IsIntegral R S] : HenselianLocalRing S := by
  let J := (maximalIdeal R).map (algebraMap R S)
  have hrad : HenselianRing S J.radical := inferInstance
  rw [radical_map_maximalIdeal_of_isIntegral (R := R) (S := S)] at hrad
  exact TauCeti.HenselianRing.henselianLocalRing S

private theorem isLocalRing_of_forall_quotient_isIdempotentElem {R S : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S]
    (h : ∀ e : S ⧸ (maximalIdeal R).map (algebraMap R S),
      IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsLocalRing S := by
  classical
  let J : Ideal S := (maximalIdeal R).map (algebraMap R S)
  let Sbar := S ⧸ J
  let κ := R ⧸ maximalIdeal R
  let _ : Field κ := Ideal.Quotient.field (maximalIdeal R)
  let κToSbar : κ →+* Sbar :=
    Ideal.Quotient.lift (maximalIdeal R) ((Ideal.Quotient.mk J).comp (algebraMap R S))
      fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap R S) hr)
  let _ : Algebra κ Sbar := κToSbar.toAlgebra
  have hκ_int : Algebra.IsIntegral κ Sbar := ⟨fun x ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hp_mon, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := R) s
    refine ⟨p.map (Ideal.Quotient.mk (maximalIdeal R)), hp_mon.map _, ?_⟩
    rw [eval₂_map]
    change eval₂ ((Ideal.Quotient.mk J).comp (algebraMap R S)) (Ideal.Quotient.mk J s) p = 0
    rw [← hom_eval₂, hp_eval, map_zero]⟩
  obtain ⟨m₁, hm₁⟩ := Ideal.exists_maximal S
  by_contra hnot_loc
  have hex_m₂ : ∃ m₂ : Ideal S, m₂.IsMaximal ∧ m₂ ≠ m₁ := by
    by_contra! hall
    have hm₁_jac : m₁ ≤ Ring.jacobson S := by
      rw [← Ideal.jacobson_bot]
      exact le_sInf fun M ⟨_, hM⟩ ↦ (hall M hM).ge
    let _ := Ideal.Quotient.field m₁
    have := isLocalHom_of_le_jacobson hm₁_jac
    exact hnot_loc (RingHom.domain_isLocalRing (Ideal.Quotient.mk m₁))
  obtain ⟨m₂, hm₂, hm₂_ne⟩ := hex_m₂
  have hJ_le_m₁ : J ≤ m₁ := Ideal.map_le_iff_le_comap.mpr
    (Ideal.comap_eq_maximalIdeal_of_isIntegral (R := R) m₁).ge
  have hJ_le_m₂ : J ≤ m₂ := Ideal.map_le_iff_le_comap.mpr
    (Ideal.comap_eq_maximalIdeal_of_isIntegral (R := R) m₂).ge
  obtain ⟨z, hz₁, hz₂⟩ := Set.not_subset.mp
    (fun hle ↦ hm₂_ne (hm₁.eq_of_le hm₂.ne_top hle).symm : ¬ m₁ ≤ m₂)
  set zbar : Sbar := Ideal.Quotient.mk J z
  let C : Subalgebra κ Sbar := Algebra.adjoin κ {zbar}
  have : Module.Finite κ C := .of_fg (Algebra.IsIntegral.isIntegral zbar).fg_adjoin_singleton
  have : IsArtinianRing C := IsArtinianRing.of_finite κ C
  let _ : Field (S ⧸ m₁) := Ideal.Quotient.field m₁
  let _ : Field (S ⧸ m₂) := Ideal.Quotient.field m₂
  let q₁ : Ideal C := RingHom.ker ((Ideal.Quotient.factor hJ_le_m₁).comp C.val.toRingHom)
  let q₂ : Ideal C := RingHom.ker ((Ideal.Quotient.factor hJ_le_m₂).comp C.val.toRingHom)
  have hq₁_prime : q₁.IsPrime := RingHom.ker_isPrime _
  have hq₂_prime : q₂.IsPrime := RingHom.ker_isPrime _
  have hq₁_max : q₁.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q₁
  have hq₂_max : q₂.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q₂
  have : Nontrivial C := (subsingleton_or_nontrivial C).resolve_left fun _ ↦
    hq₁_prime.ne_top (Subsingleton.elim _ _)
  let zC : C := ⟨zbar, Algebra.subset_adjoin (Set.mem_singleton zbar)⟩
  have hzC₁ : zC ∈ q₁ := Ideal.Quotient.eq_zero_iff_mem.mpr hz₁
  have hzC₂ : zC ∉ q₂ := fun h0 ↦ hz₂ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hC_not_loc : ¬ IsLocalRing C := fun _ ↦
    hzC₂ (((IsLocalRing.eq_maximalIdeal hq₁_max).trans
      (IsLocalRing.eq_maximalIdeal hq₂_max).symm) ▸ hzC₁)
  have hex_idem : ∃ e₀ : C, IsIdempotentElem e₀ ∧ e₀ ≠ 0 ∧ e₀ ≠ 1 := by
    by_contra! hall_C
    exact hC_not_loc (TauCeti.IsArtinianRing.isLocalRing_of_forall_isIdempotentElem fun e he ↦
      or_iff_not_imp_left.mpr (hall_C e he))
  obtain ⟨e₀, he₀, he₀0, he₀1⟩ := hex_idem
  rcases h e₀.1 (he₀.map C.val.toRingHom) with h0 | h1
  · exact he₀0 (Subtype.ext h0)
  · exact he₀1 (Subtype.ext h1)

/-- **Four-way locality characterization for nontrivial integral algebras over Henselian local
rings.** Over a Henselian local ring `R`, for any nontrivial integral commutative `R`-algebra `S`,
locality of `S`, connectedness of `PrimeSpectrum S`, triviality of idempotents in `S`, and
triviality of idempotents in `S ⧸ 𝔪_R S` are equivalent. -/
theorem isLocalRing_tfae_of_isIntegral (R S : Type*) [CommRing R] [HenselianLocalRing R]
    [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S] :
    List.TFAE
      [IsLocalRing S,
       ConnectedSpace (PrimeSpectrum S),
       ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1,
       ∀ e : S ⧸ (maximalIdeal R).map (algebraMap R S),
         IsIdempotentElem e → e = 0 ∨ e = 1] := by
  tfae_have 1 → 2 := fun h ↦ by
    let _ := h; exact TauCeti.connectedSpace_primeSpectrum_of_isLocalRing
  tfae_have 2 ↔ 3 := TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one
  tfae_have 3 → 4 := fun h ebar hebar ↦ by
    obtain ⟨e, he, rfl⟩ :=
      (TauCeti.HenselianRing.bijOn_quotient_mk_isIdempotentElem
        ((maximalIdeal R).map (algebraMap R S))).surjOn hebar
    rcases h e he with rfl | rfl
    · exact .inl (map_zero _)
    · exact .inr (map_one _)
  tfae_have 4 → 1 := isLocalRing_of_forall_quotient_isIdempotentElem (R := R)
  tfae_finish

/-- Over a Henselian local ring `R`, a nontrivial integral commutative `R`-algebra `S` is local iff
`PrimeSpectrum S` is connected. -/
theorem isLocalRing_iff_connectedSpace_of_isIntegral (R S : Type*) [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S] :
    IsLocalRing S ↔ ConnectedSpace (PrimeSpectrum S) :=
  (isLocalRing_tfae_of_isIntegral R S).out 1 2 (by simp) (by simp)

/-- Over a Henselian local ring `R`, a nontrivial integral commutative `R`-algebra `S` is local iff
`0` and `1` are its only idempotents. -/
theorem isLocalRing_iff_forall_isIdempotentElem_of_isIntegral (R S : Type*) [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S] :
    IsLocalRing S ↔ ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  (isLocalRing_tfae_of_isIntegral R S).out 1 3 (by simp) (by simp)

/-- Over a Henselian local ring `R`, a nontrivial integral commutative `R`-algebra `S` is local iff
`0` and `1` are the only idempotents of `S ⧸ 𝔪_R S`. -/
theorem isLocalRing_iff_forall_quotient_isIdempotentElem_of_isIntegral (R S : Type*) [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S] :
    IsLocalRing S ↔ ∀ e : S ⧸ (maximalIdeal R).map (algebraMap R S),
      IsIdempotentElem e → e = 0 ∨ e = 1 :=
  (isLocalRing_tfae_of_isIntegral R S).out 1 4 (by simp) (by simp)

/-- Every integral commutative `R`-algebra `S` over a Henselian local ring `R` that is an integral
domain is a local ring. -/
theorem isLocalRing_of_isIntegral_of_isDomain (R S : Type*) [CommRing R] [HenselianLocalRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S] : IsLocalRing S :=
  (isLocalRing_iff_forall_isIdempotentElem_of_isIntegral R S).mpr fun e he ↦ by
    have hmul : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp

/-- Every integral commutative `R`-algebra `S` over a Henselian local ring `R` that is an integral
domain is a Henselian local ring. -/
theorem of_isIntegral_of_isDomain (R S : Type*) [CommRing R] [HenselianLocalRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S] : HenselianLocalRing S := by
  have : IsLocalRing S := isLocalRing_of_isIntegral_of_isDomain R S
  exact of_isIntegral R S

end IntegralLocality

section IntegralClosure

private theorem faithfulSMul_of_isFractionRing (R K L : Type*) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] :
    FaithfulSMul R L :=
  (faithfulSMul_iff_algebraMap_injective R L).mpr <| by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)

/-- Over a Henselian local ring `R`, the integral closure of `R` in any commutative integral domain
`L` is a local ring. -/
theorem isLocalRing_integralClosure (R L : Type*) [CommRing R] [HenselianLocalRing R]
    [CommRing L] [IsDomain L] [Algebra R L] :
    IsLocalRing (integralClosure R L) := by
  have : IsDomain (integralClosure R L) := (integralClosure R L).toSubring.instIsDomainSubtypeMem
  exact isLocalRing_of_isIntegral_of_isDomain R (integralClosure R L)

/-- Over a Henselian local ring `R`, the integral closure of `R` in any commutative integral domain
`L` is a Henselian local ring. -/
theorem henselianLocalRing_integralClosure (R L : Type*) [CommRing R] [HenselianLocalRing R]
    [CommRing L] [IsDomain L] [Algebra R L] :
    HenselianLocalRing (integralClosure R L) := by
  have : IsLocalRing (integralClosure R L) := isLocalRing_integralClosure R L
  exact of_isIntegral R (integralClosure R L)

/-- If `R` is an integral domain with fraction field `K` and `L / K` is algebraic, then `L` is a
fraction field of `integralClosure R L` (`IsFractionRing R K` with `Field K` implies
`IsDomain R`). -/
theorem isFractionRing_integralClosure_of_isAlgebraic (R K L : Type*) [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [Algebra.IsAlgebraic K L] :
    IsFractionRing (integralClosure R L) L := by
  have := faithfulSMul_of_isFractionRing R K L
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  have : Algebra.IsAlgebraic R L :=
    ⟨fun x ↦ (IsFractionRing.isAlgebraic_iff R K L).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  exact integralClosure.isFractionRing_of_algebraic fun x hx ↦
    FaithfulSMul.algebraMap_injective R L (hx.trans (map_zero _).symm)

/-- If `R` is a Henselian local domain with fraction field `K` and `L / K` is algebraic, then
`integralClosure R L` is a Henselian local integrally closed domain with fraction field `L`. -/
theorem henselianLocalRing_integralClosure_of_isAlgebraic (R K L : Type*) [CommRing R]
    [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [Algebra.IsAlgebraic K L] :
    HenselianLocalRing (integralClosure R L) ∧
      IsDomain (integralClosure R L) ∧
      IsFractionRing (integralClosure R L) L ∧
      IsIntegrallyClosed (integralClosure R L) := by
  have := faithfulSMul_of_isFractionRing R K L
  exact ⟨henselianLocalRing_integralClosure R L,
    (integralClosure R L).toSubring.instIsDomainSubtypeMem,
    isFractionRing_integralClosure_of_isAlgebraic R K L,
    IsIntegrallyClosed.of_isIntegrallyClosedIn (integralClosure R L) L⟩

end IntegralClosure

end TauCeti.HenselianLocalRing
