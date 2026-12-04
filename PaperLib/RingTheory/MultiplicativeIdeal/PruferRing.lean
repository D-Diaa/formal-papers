module

public import PaperLib.RingTheory.Flat.WeakGlobalDimension
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import PaperLib.RingTheory.Polynomial.Gaussian
public import Mathlib.Order.Irreducible

import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.PicardGroup
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Prüfer Rings, Arithmetical Rings, Finite Conductor Rings, and the Bazzoni–Glaz Conjecture

This module develops multiplicative ideal theory for commutative rings possibly possessing
zero-divisors, extending `IsPruferDomain` (`PaperLib.RingTheory.MultiplicativeIdeal.Prufer`)
and `Ring.IsGaussian` (`PaperLib.RingTheory.Polynomial.Gaussian`) following Fuchs (1949),
Jensen (1966), Butts–Smith (1967), Griffin (1969), Huckaba (1988), Glaz (1989, 2000, 2005),
Fuchs–Heinzer–Olberding (2005), and Bazzoni–Glaz (2006, 2007).

We establish:
1. **Locally principal and regular ideals, and Huckaba's invertibility theorem**: defines
   `Ideal.IsLocallyPrincipal` and `Ideal.IsRegular`, proves maximal/prime local-global equivalence
   and permanence under surjections, localizations, and ideal products, and characterizes
   invertibility of an ideal $I \subseteq R$ in a total ring of quotients $Q$ via local
   principality and via projectivity
   (`Ideal.isUnit_coeIdeal_iff_fg_and_isRegular_and_isLocallyPrincipal`,
   `Ideal.isUnit_coeIdeal_iff_fg_and_isRegular_and_projective`).
2. **Total rings of quotients and arithmetical rings**: defines `Ring.IsTotalRingOfQuotients` and
   `Ring.IsArithmetical`, proves equivalence with pre-valuation localizations at all maximal or
   prime ideals (`Ring.isArithmetical_iff_forall_isMaximal_preValuationRing`,
   `Ring.isArithmetical_iff_forall_isPrime_preValuationRing`), quotient and localization
   permanence, `Ring.IsArithmetical.toIsGaussian`, domain specialization to `IsPruferDomain`, and
   the Fuchs–Heinzer–Olberding local `InfIrred` characterization
   (`Ring.isArithmetical_iff_forall_isMaximal_infIrred`).
3. **Prüfer rings and Tsang's theorem**: defines `Ring.IsPrufer`, characterizes it via local
   principality and projectivity (`Ring.isPrufer_iff_forall_fg_isRegular_isLocallyPrincipal`,
   `Ring.isPrufer_iff_forall_fg_isRegular_projective`), proves
   `Ring.IsTotalRingOfQuotients.toIsPrufer` and **Tsang's theorem** (`Ring.IsGaussian.toIsPrufer`),
   and establishes localization permanence at regular submonoids
   (`Ring.IsPrufer.of_isLocalization`).
4. **Finite conductor rings and the Bazzoni–Glaz conjecture**: defines `Ring.IsFiniteConductor`,
   proves `Ring.IsFiniteConductor.of_isCoherentRing`, formulates `Ring.BazzoniGlazConjectureAt`,
   `Ring.BazzoniGlazConjectureUniv`, and `Ring.BazzoniGlazConjecture`, and verifies weak global
   dimension values $0$, $1$, and $\top$ unconditionally on $\mathbb{Q}$, $\mathbb{Z}$, and
   $\mathbb{Z} / 4\mathbb{Z}$.

## Main declarations

- `Ideal.IsLocallyPrincipal`, `Ideal.IsRegular`,
  `Ideal.isUnit_coeIdeal_iff_fg_and_isRegular_and_isLocallyPrincipal`,
  `Ideal.isUnit_coeIdeal_iff_fg_and_isRegular_and_projective`.
- `Ring.IsTotalRingOfQuotients`, `Ring.IsArithmetical`,
  `Ring.isArithmetical_iff_forall_isMaximal_preValuationRing`,
  `Ring.isArithmetical_iff_forall_isPrime_preValuationRing`, `Ring.IsArithmetical.toIsGaussian`,
  `Ring.isArithmetical_iff_forall_isMaximal_infIrred`.
- `Ring.IsPrufer`, `Ring.isPrufer_iff_forall_fg_isRegular_isLocallyPrincipal`,
  `Ring.isPrufer_iff_forall_fg_isRegular_projective`, `Ring.IsTotalRingOfQuotients.toIsPrufer`,
  `Ring.IsGaussian.toIsPrufer`, `Ring.isPrufer_iff_isPruferDomain`,
  `Ring.IsPrufer.of_isLocalization`.
- `Ring.IsFiniteConductor`, `Ring.IsFiniteConductor.of_isCoherentRing`,
  `Ring.BazzoniGlazConjectureAt`, `Ring.BazzoniGlazConjectureUniv`, `Ring.BazzoniGlazConjecture`,
  `Ring.bazzoniGlazConjectureAt_rat`, `Ring.bazzoniGlazConjectureAt_int`,
  `Ring.bazzoniGlazConjectureAt_zmod_four`.
-/

public section

open scoped Polynomial TensorProduct nonZeroDivisors

universe u

/-! ### 1. Locally Principal Ideals -/

namespace Ideal

section LocallyPrincipal

variable {R : Type*} [CommRing R]

/-- An ideal `I` of a commutative ring `R` is *locally principal* if its extension `I R_M` in the
localization `Localization.AtPrime M` is principal for every maximal ideal `M` of `R`. -/
def IsLocallyPrincipal (I : Ideal R) : Prop :=
  ∀ (M : Ideal R) [M.IsMaximal], (I.map (algebraMap R (Localization.AtPrime M))).IsPrincipal

/-- Definitional equality for `Ideal.IsLocallyPrincipal`. -/
lemma isLocallyPrincipal_def (I : Ideal R) :
    I.IsLocallyPrincipal =
      ∀ (M : Ideal R) [M.IsMaximal],
        (I.map (algebraMap R (Localization.AtPrime M))).IsPrincipal := by rfl

/-- Equivalence characterization of `Ideal.IsLocallyPrincipal`. -/
@[simp, grind =]
theorem isLocallyPrincipal_iff {I : Ideal R} :
    I.IsLocallyPrincipal ↔
      ∀ (M : Ideal R) [M.IsMaximal],
        (I.map (algebraMap R (Localization.AtPrime M))).IsPrincipal := Iff.rfl

end LocallyPrincipal

end Ideal

namespace Submodule.IsPrincipal

/-- Every principal ideal of a commutative ring is locally principal. -/
theorem isLocallyPrincipal {R : Type*} [CommRing R] {I : Ideal R} (hI : I.IsPrincipal) :
    I.IsLocallyPrincipal := by
  have := hI; intro M _
  rw [← Ideal.span_singleton_generator I, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨_, rfl⟩⟩

end Submodule.IsPrincipal

namespace Ideal

section LocallyPrincipalAPI

variable {R : Type*} [CommRing R]

/-- The zero ideal is locally principal. -/
theorem isLocallyPrincipal_bot : (⊥ : Ideal R).IsLocallyPrincipal :=
  bot_isPrincipal.isLocallyPrincipal

/-- The unit ideal is locally principal. -/
theorem isLocallyPrincipal_top : (⊤ : Ideal R).IsLocallyPrincipal :=
  top_isPrincipal.isLocallyPrincipal

/-- Every principal ideal `Ideal.span {r}` is locally principal. -/
theorem isLocallyPrincipal_span_singleton (r : R) :
    (Ideal.span ({r} : Set R)).IsLocallyPrincipal :=
  (⟨⟨r, rfl⟩⟩ : (Ideal.span ({r} : Set R)).IsPrincipal).isLocallyPrincipal

private lemma isPrincipal_map_ringHom {A B : Type*} [CommSemiring A] [CommSemiring B]
    (ψ : A →+* B) {J : Ideal A} (hJ : J.IsPrincipal) : (J.map ψ).IsPrincipal := by
  have := hJ; rw [← Ideal.span_singleton_generator J, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨_, rfl⟩⟩

private lemma fg_map_ringHom {A B : Type*} [CommSemiring A] [CommSemiring B]
    (ψ : A →+* B) {I : Ideal A} (hI : I.FG) : (I.map ψ).FG := by
  classical
  obtain ⟨s, rfl⟩ := hI
  exact ⟨s.image ψ, by rw [Finset.coe_image, Ideal.map_span]⟩

/-- Over a local commutative ring `R`, an ideal is locally principal if and only if it is
principal. -/
theorem isLocallyPrincipal_iff_isPrincipal [IsLocalRing R] {I : Ideal R} :
    I.IsLocallyPrincipal ↔ I.IsPrincipal := by
  refine ⟨fun hI ↦ ?_, Submodule.IsPrincipal.isLocallyPrincipal⟩
  let M : Ideal R := IsLocalRing.maximalIdeal R
  have hprin : (I.map (algebraMap R (Localization.AtPrime M))).IsPrincipal := hI M
  let z := Submodule.IsPrincipal.generator (I.map (algebraMap R (Localization.AtPrime M)))
  have hz : Ideal.span ({z} : Set (Localization.AtPrime M)) =
      I.map (algebraMap R (Localization.AtPrime M)) := Ideal.span_singleton_generator _
  obtain ⟨⟨⟨c, hcI⟩, ⟨s, hs⟩⟩, hzs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff M.primeCompl (Localization.AtPrime M)).mp
      (hz ▸ Ideal.mem_span_singleton_self z)
  have hs_unit : IsUnit s := IsLocalRing.notMem_maximalIdeal.mp hs
  refine ⟨⟨c, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hcI)⟩⟩
  intro x hxI
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hz.symm ▸ Ideal.mem_map_of_mem _ hxI :
    algebraMap R (Localization.AtPrime M) x ∈ Ideal.span ({z} : Set (Localization.AtPrime M)))
  obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl q
  have hmk : IsLocalization.mk' (M := M.primeCompl) (Localization.AtPrime M) (x * s) 1 =
      IsLocalization.mk' (Localization.AtPrime M) (c * r) t := by
    rw [IsLocalization.mk'_one, map_mul, hq, mul_right_comm, hzs,
      ← IsLocalization.mk'_one (M := M.primeCompl) (Localization.AtPrime M) c,
      ← IsLocalization.mk'_mul, one_mul]
  obtain ⟨w, hw⟩ := IsLocalization.eq.mp hmk
  obtain ⟨u, hu_eq⟩ : IsUnit (s * t.1 * w.1) :=
    (hs_unit.mul (IsLocalRing.notMem_maximalIdeal.mp t.2)).mul
      (IsLocalRing.notMem_maximalIdeal.mp w.2)
  have hwx : x * (s * t.1 * w.1) = c * (r * w.1) := by
    change w.1 * (t.1 * (x * s)) = w.1 * (1 * (c * r)) at hw; linear_combination hw
  refine Ideal.mem_span_singleton.mpr ⟨r * w.1 * ↑u⁻¹, ?_⟩
  rw [← mul_assoc c, ← hwx, ← hu_eq, mul_assoc, Units.mul_inv, mul_one]

/-- **Prime local-global characterization of locally principal ideals**: an ideal `I` of `R` is
locally principal if and only if `I R_P` is principal in `Localization.AtPrime P` for every prime
ideal `P` of `R`. -/
theorem isLocallyPrincipal_iff_forall_isPrime {I : Ideal R} :
    I.IsLocallyPrincipal ↔
      ∀ (P : Ideal R) [P.IsPrime],
        (I.map (algebraMap R (Localization.AtPrime P))).IsPrincipal := by
  refine ⟨fun hI P hP ↦ ?_, fun h M hM ↦ ?_⟩
  · obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
    have : M.IsPrime := hM.isPrime
    let ψ : Localization.AtPrime M →+* Localization.AtPrime P :=
      IsLocalization.lift (M := M.primeCompl) (S := Localization.AtPrime M)
        (g := algebraMap R (Localization.AtPrime P)) fun y ↦
          IsLocalization.map_units (Localization.AtPrime P)
            (⟨y.1, fun hyP ↦ y.2 (hPM hyP)⟩ : P.primeCompl)
    have hcomp : ψ.comp (algebraMap R (Localization.AtPrime M)) =
        algebraMap R (Localization.AtPrime P) := IsLocalization.lift_comp _
    rw [← hcomp, ← Ideal.map_map]; exact isPrincipal_map_ringHom ψ (hI M)
  · have : M.IsPrime := hM.isPrime; exact h M

/-- Surjective ring homomorphisms preserve locally principal ideals. -/
theorem IsLocallyPrincipal.map_of_surjective {S : Type*} [CommRing S] (φ : R →+* S)
    (hφ : Function.Surjective φ) {I : Ideal R} (hI : I.IsLocallyPrincipal) :
    (I.map φ).IsLocallyPrincipal := by
  intro N hN
  have : N.IsPrime := hN.isPrime
  have hM : (N.comap φ).IsMaximal := Ideal.comap_isMaximal_of_surjective φ hφ (K := N)
  have : (N.comap φ).IsPrime := hM.isPrime
  let ψ : Localization.AtPrime (N.comap φ) →+* Localization.AtPrime N :=
    IsLocalization.lift (M := (N.comap φ).primeCompl) (S := Localization.AtPrime (N.comap φ))
      (g := (algebraMap S (Localization.AtPrime N)).comp φ)
      fun y ↦ IsLocalization.map_units (Localization.AtPrime N) (⟨φ y.1, y.2⟩ : N.primeCompl)
  have hcomp : ψ.comp (algebraMap R (Localization.AtPrime (N.comap φ))) =
      (algebraMap S (Localization.AtPrime N)).comp φ := IsLocalization.lift_comp _
  rw [Ideal.map_map, ← hcomp, ← Ideal.map_map]
  exact isPrincipal_map_ringHom ψ (hI (N.comap φ))

/-- Localization at an arbitrary multiplicative submonoid preserves locally principal ideals. -/
theorem IsLocallyPrincipal.map_algebraMap_of_isLocalization (W : Submonoid R) (A : Type*)
    [CommRing A] [Algebra R A] [IsLocalization W A] {I : Ideal R} (hI : I.IsLocallyPrincipal) :
    (I.map (algebraMap R A)).IsLocallyPrincipal := by
  intro N hN
  have hN_prime : N.IsPrime := hN.isPrime
  have : (N.comap (algebraMap R A)).IsPrime :=
    ((IsLocalization.isPrime_iff_isPrime_disjoint W A N).mp hN_prime).1
  let P : Ideal R := N.comap (algebraMap R A)
  let ψ : Localization.AtPrime P →+* Localization.AtPrime N :=
    IsLocalization.lift (M := P.primeCompl) (S := Localization.AtPrime P)
      (g := (algebraMap A (Localization.AtPrime N)).comp (algebraMap R A))
      fun y ↦ IsLocalization.map_units (Localization.AtPrime N)
        (⟨algebraMap R A y.1, y.2⟩ : N.primeCompl)
  have hcomp : ψ.comp (algebraMap R (Localization.AtPrime P)) =
      (algebraMap A (Localization.AtPrime N)).comp (algebraMap R A) := IsLocalization.lift_comp _
  rw [Ideal.map_map, ← hcomp, ← Ideal.map_map]
  exact isPrincipal_map_ringHom ψ (isLocallyPrincipal_iff_forall_isPrime.mp hI P)

/-- The product of two locally principal ideals is locally principal. -/
theorem IsLocallyPrincipal.mul {I J : Ideal R} (hI : I.IsLocallyPrincipal)
    (hJ : J.IsLocallyPrincipal) : (I * J).IsLocallyPrincipal := by
  intro M _; rw [Ideal.map_mul]; have := hI M; have := hJ M
  rw [← Ideal.span_singleton_generator (I.map (algebraMap R (Localization.AtPrime M))),
    ← Ideal.span_singleton_generator (J.map (algebraMap R (Localization.AtPrime M))),
    Ideal.span_singleton_mul_span_singleton]
  exact ⟨⟨_, rfl⟩⟩

end LocallyPrincipalAPI

/-! ### 2. Regular Ideals and Huckaba's Invertibility Criterion -/

section RegularAndInvertible

variable {R : Type*} [CommRing R]

/-- An ideal `I` of a commutative ring `R` is *regular* if it contains at least one
non-zero-divisor `r ∈ R⁰`. -/
def IsRegular (I : Ideal R) : Prop := ∃ r ∈ I, r ∈ R⁰

/-- Definitional equality for `Ideal.IsRegular`. -/
lemma isRegular_def (I : Ideal R) : I.IsRegular = ∃ r ∈ I, r ∈ R⁰ := by rfl

/-- Equivalence characterization of `Ideal.IsRegular`. -/
@[simp, grind =]
theorem isRegular_iff {I : Ideal R} : I.IsRegular ↔ ∃ r ∈ I, r ∈ R⁰ := Iff.rfl

/-- The unit ideal `⊤` is regular (`1 ∈ R⁰`). -/
theorem isRegular_top : (⊤ : Ideal R).IsRegular := ⟨1, Submodule.mem_top, Submonoid.one_mem R⁰⟩

/-- The product of two regular ideals is regular. -/
theorem IsRegular.mul {I J : Ideal R} (hI : I.IsRegular) (hJ : J.IsRegular) :
    (I * J).IsRegular := by
  obtain ⟨a, haI, ha0⟩ := hI; obtain ⟨b, hbJ, hb0⟩ := hJ
  exact ⟨a * b, Submodule.mul_mem_mul haI hbJ, Submonoid.mul_mem R⁰ ha0 hb0⟩

/-- Every natural power `I ^ n` of a regular ideal `I` is regular. -/
theorem IsRegular.pow {I : Ideal R} (hI : I.IsRegular) (n : ℕ) : (I ^ n).IsRegular := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact isRegular_top
  | succ _ ih => rw [pow_succ]; exact ih.mul hI

/-- A principal ideal `Ideal.span {r}` is regular if and only if `r` is a non-zero-divisor. -/
theorem isRegular_span_singleton_iff {r : R} :
    (Ideal.span ({r} : Set R)).IsRegular ↔ r ∈ R⁰ := by
  refine ⟨fun ⟨x, hx, hx0⟩ ↦ ?_, fun hr ↦ ⟨r, Ideal.mem_span_singleton_self r, hr⟩⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
  exact (mul_mem_nonZeroDivisors.mp hx0).1

/-- Over a nontrivial commutative ring, every regular ideal is nonzero. -/
theorem IsRegular.ne_bot [Nontrivial R] {I : Ideal R} (hI : I.IsRegular) : I ≠ ⊥ := by
  rintro rfl; obtain ⟨r, hr, hr0⟩ := hI
  exact zero_notMem_nonZeroDivisors ((Ideal.mem_bot.mp hr) ▸ hr0)

/-- Over an integral domain, an ideal is regular if and only if it is nonzero. -/
theorem isRegular_iff_ne_bot [IsDomain R] {I : Ideal R} : I.IsRegular ↔ I ≠ ⊥ := by
  refine ⟨IsRegular.ne_bot, fun hne ↦ ?_⟩
  obtain ⟨r, hrI, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨r, hrI, mem_nonZeroDivisors_of_ne_zero hr0⟩

private lemma algebraMap_mem_nonZeroDivisors_of_isLocalization (W : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization W S] {d : R} (hd : d ∈ R⁰) :
    algebraMap R S d ∈ S⁰ := by
  rw [mem_nonZeroDivisors_iff_right]; intro z hz
  obtain ⟨⟨u, v⟩, rfl⟩ := IsLocalization.mk'_surjective W z
  have hmk : IsLocalization.mk' S (u * d) v = 0 := by
    simpa only [← IsLocalization.mk'_one (M := W) S d, ← IsLocalization.mk'_mul, mul_one] using hz
  obtain ⟨t, ht⟩ := (IsLocalization.mk'_eq_zero_iff (u * d) v).mp hmk
  exact (IsLocalization.mk'_eq_zero_iff u v).mpr
    ⟨t, mem_nonZeroDivisors_iff_right.mp hd (t.1 * u) (by linear_combination ht)⟩

private lemma isPrincipal_of_free_ideal {S : Type*} [CommRing S] (J : Ideal S) [Module.Free S J] :
    J.IsPrincipal := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact ⟨⟨0, Subsingleton.elim _ _⟩⟩
  · let B := Module.Free.chooseBasis S J
    by_cases hE : IsEmpty (Module.Free.ChooseBasisIndex S J)
    · have : Subsingleton J := B.repr.toEquiv.subsingleton
      have hbot : J = ⊥ := eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr
        (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : J) 0))
      exact hbot ▸ bot_isPrincipal
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hE
      have huniq : ∀ i, i = i₀ := by
        intro i; by_contra hne
        have hrel : (B i).1 • B i₀ - (B i₀).1 • B i = 0 :=
          Subtype.ext (by simp [smul_eq_mul, mul_comm])
        have hrepr := congrArg (fun y ↦ B.repr y i₀) hrel
        have hsingle : (Finsupp.single i (1 : S)) i₀ = 0 := Finsupp.single_eq_of_ne (Ne.symm hne)
        simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, hsingle, smul_eq_mul, mul_one, mul_zero, sub_zero, map_zero,
          Finsupp.zero_apply] at hrepr
        have hBi0 : B i = 0 := Subtype.ext hrepr
        exact one_ne_zero (by simpa using congrArg (fun y ↦ B.repr y i) hBi0 : (1 : S) = 0)
      refine ⟨⟨(B i₀).1, le_antisymm (fun x hx ↦ ?_)
        ((Ideal.span_singleton_le_iff_mem J).mpr (B i₀).2)⟩⟩
      let y : J := ⟨x, hx⟩
      have hy : y = (B.repr y i₀) • B i₀ := by
        conv_lhs => rw [← B.linearCombination_repr y]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        by_cases hmem : i₀ ∈ (B.repr y).support
        · have hsupp : (B.repr y).support = {i₀} := by
            ext j
            exact ⟨fun _ ↦ Finset.mem_singleton.mpr (huniq j),
              fun hj ↦ Finset.mem_singleton.mp hj ▸ hmem⟩
          rw [hsupp, Finset.sum_singleton]
        · have hzero : B.repr y = 0 := by
            ext j; rw [huniq j]; simpa [Finsupp.mem_support_iff] using hmem
          simp [hzero]
      exact Ideal.mem_span_singleton.mpr ⟨B.repr y i₀, by
        simpa [y, smul_eq_mul, mul_comm] using congrArg Subtype.val hy⟩

private lemma exists_primeCompl_mul_eq_of_mem_span_algebraMap {M : Ideal R} [M.IsPrime]
    {x a : R} (h : algebraMap R (Localization.AtPrime M) x ∈
      Ideal.span ({algebraMap R (Localization.AtPrime M) a} : Set (Localization.AtPrime M))) :
    ∃ (u : M.primeCompl) (r : R), u.1 * x = r * a := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h
  obtain ⟨⟨r₀, u₀⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl q
  have hmk : IsLocalization.mk' (M := M.primeCompl) (Localization.AtPrime M) x 1 =
      IsLocalization.mk' (Localization.AtPrime M) (a * r₀) u₀ := by
    rw [IsLocalization.mk'_one, hq,
      ← IsLocalization.mk'_one (M := M.primeCompl) (Localization.AtPrime M) a,
      ← IsLocalization.mk'_mul, one_mul]
  obtain ⟨v, hv⟩ := IsLocalization.eq.mp hmk
  exact ⟨v * u₀, v.1 * r₀, by
    change v.1 * (u₀.1 * x) = v.1 * (1 * (a * r₀)) at hv
    change (v.1 * u₀.1) * x = (v.1 * r₀) * a; linear_combination hv⟩

/-- **Huckaba's invertibility criterion (sufficiency)**: in any commutative ring `R` with total
ring of quotients `Q`, every finitely generated, regular, locally principal ideal `I` of `R` is
invertible as a fractional ideal in `FractionalIdeal R⁰ Q`. -/
theorem isUnit_coeIdeal_of_fg_of_isRegular_of_isLocallyPrincipal {Q : Type*} [CommRing Q]
    [Algebra R Q] [IsFractionRing R Q] {I : Ideal R} (hfg : I.FG) (hreg : I.IsRegular)
    (hloc : I.IsLocallyPrincipal) : IsUnit (I : FractionalIdeal R⁰ Q) := by
  classical
  let IQ : Submodule R Q := (I : FractionalIdeal R⁰ Q)
  let JQ : Submodule R Q := (1 : Submodule R Q) / IQ
  have hmul_le : IQ * JQ ≤ 1 := Submodule.mul_one_div_le_one
  let L : Ideal R := (IQ * JQ).comap (Algebra.linearMap R Q)
  suffices hL : L = ⊤ by
    have h1_mem : (1 : Q) ∈ IQ * JQ := by simpa [L] using (hL ▸ Submodule.mem_top : (1 : R) ∈ L)
    have h1_le : (1 : Submodule R Q) ≤ IQ * JQ := by
      rw [Submodule.one_eq_span]; exact (Submodule.span_singleton_le_iff_mem (1 : Q) _).mpr h1_mem
    obtain ⟨u, hu⟩ : IsUnit IQ := .of_mul_eq_one JQ (le_antisymm hmul_le h1_le)
    exact ⟨FractionalIdeal.unitsMulEquivSubmodule.symm u,
      FractionalIdeal.coeToSubmodule_inj.mp hu⟩
  by_contra hL_ne
  obtain ⟨M, hM, hLM⟩ := L.exists_le_maximal hL_ne
  have hM_prime : M.IsPrime := hM.isPrime
  obtain ⟨s₀, hs₀⟩ := hfg; obtain ⟨d, hdI, hd0⟩ := hreg
  let d_reg : R⁰ := ⟨d, hd0⟩
  let s : Finset R := insert d s₀
  have hs_span : Ideal.span (s : Set R) = I := by
    rw [Finset.coe_insert, Ideal.span_insert, hs₀, sup_eq_right]
    exact (Ideal.span_singleton_le_iff_mem I).mpr hdI
  have hdS : algebraMap R (Localization.AtPrime M) d ∈ (Localization.AtPrime M)⁰ :=
    algebraMap_mem_nonZeroDivisors_of_isLocalization M.primeCompl (Localization.AtPrime M) hd0
  have hprinM : (I.map (algebraMap R (Localization.AtPrime M))).IsPrincipal := hloc M
  let z := Submodule.IsPrincipal.generator (I.map (algebraMap R (Localization.AtPrime M)))
  have hz : Ideal.span ({z} : Set (Localization.AtPrime M)) =
      I.map (algebraMap R (Localization.AtPrime M)) := Ideal.span_singleton_generator _
  have hrange : Set.range (fun i : s ↦ algebraMap R (Localization.AtPrime M) i.1) =
      algebraMap R (Localization.AtPrime M) '' (s : Set R) := by
    ext y; exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨a, ha, hay⟩ ↦ ⟨⟨a, ha⟩, hay⟩⟩
  have hmap_span : Ideal.span (Set.range (fun i : s ↦ algebraMap R (Localization.AtPrime M) i.1)) =
      Ideal.span ({z} : Set (Localization.AtPrime M)) := by
    rw [hrange, ← Ideal.map_span, hs_span, hz]
  obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (hmap_span.symm ▸ Ideal.mem_span_singleton_self z)
  have hβ_ex : ∀ i : s, ∃ b : Localization.AtPrime M,
      algebraMap R (Localization.AtPrime M) i.1 = b * z := fun i ↦ by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hmap_span ▸ Ideal.subset_span ⟨i, rfl⟩ :
      algebraMap R (Localization.AtPrime M) i.1 ∈ Ideal.span ({z} : Set (Localization.AtPrime M)))
    exact ⟨b, by linear_combination hb⟩
  choose β hβ using hβ_ex
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.mp (hz.symm ▸ Ideal.mem_map_of_mem _ hdI :
    algebraMap R (Localization.AtPrime M) d ∈ Ideal.span ({z} : Set (Localization.AtPrime M)))
  have hsum_d : (1 - ∑ i : s, α i * β i) * algebraMap R (Localization.AtPrime M) d = 0 := by
    have hz_eq : (∑ i : s, α i * β i) * z = z := by
      rw [Finset.sum_mul]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hα
      rw [mul_assoc, ← hβ i]
    rw [hγ, ← mul_assoc, sub_mul, one_mul, hz_eq, sub_self, zero_mul]
  have hsum_one : ∑ i : s, α i * β i = 1 :=
    (sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hdS _ hsum_d)).symm
  obtain ⟨i₀, -, hi₀_unit⟩ :=
    IsLocalRing.exists_of_isUnit_sum (s := Finset.univ) (hsum_one.symm ▸ isUnit_one)
  obtain ⟨uβ, huβ⟩ : IsUnit (β i₀) := isUnit_of_mul_isUnit_right hi₀_unit
  let a₀ : R := i₀.1
  have ha₀I : a₀ ∈ I := hs_span ▸ Ideal.subset_span i₀.2
  have hspan_a₀ : I.map (algebraMap R (Localization.AtPrime M)) =
      Ideal.span ({algebraMap R (Localization.AtPrime M) a₀} : Set (Localization.AtPrime M)) := by
    rw [← hz]
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr
      (hz.symm ▸ Ideal.mem_map_of_mem _ ha₀I))
    rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.mem_span_singleton.mpr ⟨↑uβ⁻¹, ?_⟩
    calc
      z = (β i₀ * ↑uβ⁻¹) * z := by rw [← huβ, Units.mul_inv, one_mul]
      _ = algebraMap R (Localization.AtPrime M) a₀ * ↑uβ⁻¹ := by
        linear_combination -(hβ i₀) * ↑uβ⁻¹
  obtain ⟨t₀, w, htw⟩ := exists_primeCompl_mul_eq_of_mem_span_algebraMap (M := M)
    (hspan_a₀ ▸ Ideal.mem_map_of_mem _ hdI)
  have hu_ex : ∀ i : s, ∃ (u : M.primeCompl) (r : R), u.1 * i.1 = r * a₀ := fun i ↦
    exists_primeCompl_mul_eq_of_mem_span_algebraMap (M := M)
      (hspan_a₀ ▸ Ideal.mem_map_of_mem _ (hs_span ▸ Ideal.subset_span i.2))
  choose u r hur using hu_ex
  let U : M.primeCompl := ∏ i : s, u i
  let c : R := U.1 * w
  have hc_span : ∀ x ∈ I, c * x ∈ Ideal.span ({d} : Set R) := by
    have hle : I ≤ Submodule.comap (LinearMap.lsmul R R c) (Ideal.span ({d} : Set R)) := by
      rw [← hs_span, Ideal.span_le]
      intro x hx
      let i : s := ⟨x, hx⟩
      let U_hat : M.primeCompl := ∏ j ∈ Finset.univ.erase i, u j
      have hU_split : U.1 = U_hat.1 * (u i).1 :=
        congrArg Subtype.val (Finset.prod_erase_mul Finset.univ u (Finset.mem_univ i)).symm
      change c * i.1 ∈ Ideal.span ({d} : Set R)
      refine Ideal.mem_span_singleton.mpr ⟨U_hat.1 * r i * t₀.1, ?_⟩
      calc
        c * i.1 = U_hat.1 * w * ((u i).1 * i.1) := by dsimp only [c]; rw [hU_split]; ring
        _ = U_hat.1 * r i * (w * a₀) := by rw [hur i]; ring
        _ = d * (U_hat.1 * r i * t₀.1) := by rw [← htw]; ring
    exact fun x hx ↦ hle hx
  let q : Q := IsLocalization.mk' Q c d_reg
  have hq_mem : q ∈ JQ := by
    rw [Submodule.mem_div_iff_forall_mul_mem]
    intro y hy
    obtain ⟨x, hxI, rfl⟩ : ∃ x ∈ I, algebraMap R Q x = y := by
      simpa [IQ, FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule] using hy
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hc_span x hxI)
    have hxc : x * c = k * d_reg.1 := by change x * c = k * d; linear_combination hk
    have hmul_q : algebraMap R Q x * q = algebraMap R Q k := by
      dsimp only [q]
      rw [← IsLocalization.mk'_one (M := R⁰) Q x, ← IsLocalization.mk'_mul, one_mul, hxc,
        IsLocalization.mk'_mul_cancel_right k d_reg]
    rw [mul_comm, hmul_q, Submodule.one_eq_range]
    exact LinearMap.mem_range_self (Algebra.linearMap R Q) k
  have hprod_IQJQ : algebraMap R Q (U.1 * t₀.1) ∈ IQ * JQ := by
    have hac : a₀ * c = (U.1 * t₀.1) * d_reg.1 := by
      change a₀ * (U.1 * w) = (U.1 * t₀.1) * d; linear_combination U.1 * htw.symm
    have hprod_eq : algebraMap R Q (U.1 * t₀.1) = algebraMap R Q a₀ * q := by
      dsimp only [q]
      rw [← IsLocalization.mk'_one (M := R⁰) Q a₀, ← IsLocalization.mk'_mul, one_mul, hac,
        IsLocalization.mk'_mul_cancel_right (U.1 * t₀.1) d_reg]
    rw [hprod_eq]
    exact Submodule.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha₀I) hq_mem
  exact (U * t₀).2 (hLM hprod_IQJQ)

/-- Every invertible integral ideal in a total ring of quotients `Q` of `R` is regular. -/
theorem isRegular_of_isUnit_coeIdeal {Q : Type*} [CommRing Q] [Algebra R Q] [IsFractionRing R Q]
    {I : Ideal R} (hI : IsUnit (I : FractionalIdeal R⁰ Q)) : I.IsRegular := by
  let U := hI.unit; let J : FractionalIdeal R⁰ Q := ↑U⁻¹
  obtain ⟨s, hs0, hJ⟩ := J.isFractional
  have hmul : ((I : FractionalIdeal R⁰ Q) : Submodule R Q) * (J : Submodule R Q) = 1 := by
    rw [← FractionalIdeal.coeToSubmodule_mul, show (I : FractionalIdeal R⁰ Q) * J =
      1 from U.mul_inv,
      FractionalIdeal.coeToSubmodule_one]
  have hind : ∀ z ∈ ((I : FractionalIdeal R⁰ Q) : Submodule R Q) * (J : Submodule R Q),
      ∃ r ∈ I, algebraMap R Q r = s • z := fun z hz ↦
    Submodule.mul_induction_on hz
      (fun x hx y hy ↦ by
        obtain ⟨a, haI, rfl⟩ : ∃ a ∈ I, algebraMap R Q a = x := by
          simpa [FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule] using hx
        obtain ⟨b, hb⟩ := hJ y hy
        exact ⟨a * b, I.mul_mem_right b haI, by
          rw [map_mul, hb, Algebra.smul_def, Algebra.smul_def]; ring⟩)
      (fun _ _ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ ↦
        ⟨r₁ + r₂, I.add_mem hr₁ hr₂, by rw [map_add, h₁, h₂, smul_add]⟩)
  obtain ⟨r, hrI, hr_eq⟩ := hind 1 (hmul ▸ Submodule.one_le.mp le_rfl)
  have hrs : r = s := IsFractionRing.injective R Q (by simpa [Algebra.smul_def] using hr_eq)
  exact ⟨s, hrs ▸ hrI, hs0⟩

/-- Every invertible integral ideal in a total ring of quotients `Q` of `R` is projective as an
`R`-module. -/
theorem projective_of_isUnit_coeIdeal {Q : Type*} [CommRing Q] [Algebra R Q] [IsFractionRing R Q]
    {I : Ideal R} (hI : IsUnit (I : FractionalIdeal R⁰ Q)) : Module.Projective R I := by
  have : FaithfulSMul R Q :=
    (faithfulSMul_iff_algebraMap_injective R Q).mpr (IsFractionRing.injective R Q)
  have : Module.Invertible R I := Ideal.moduleInvertible_of_isUnit_fractionalIdeal I hI
  infer_instance

/-- Every finitely generated projective ideal of a commutative ring is locally principal. -/
theorem isLocallyPrincipal_of_fg_of_projective {I : Ideal R} (hfg : I.FG)
    [Module.Projective R I] : I.IsLocallyPrincipal := by
  intro M hM
  have : M.IsPrime := hM.isPrime
  let S := Localization.AtPrime M
  let J : Ideal S := I.localized' S M.primeCompl (Algebra.linearMap R S)
  have hJ_eq : J = I.map (algebraMap R S) := by
    change I.localized' S M.primeCompl (Algebra.linearMap R S) = I.map (algebraMap R S)
    rw [Submodule.localized'_eq_span]
    rfl
  let e : S ⊗[R] I ≃ₗ[S] J :=
    (IsLocalizedModule.isBaseChange M.primeCompl S
      (I.toLocalized' S M.primeCompl (Algebra.linearMap R S))).equiv
  have : Module.Projective S J := Module.Projective.of_equiv e
  have : Module.Finite S J := Module.Finite.iff_fg.mpr (hJ_eq ▸ fg_map_ringHom (algebraMap R S) hfg)
  have : Module.Free S J := Module.free_of_projective_of_isLocalRing
  exact hJ_eq ▸ isPrincipal_of_free_ideal J

/-- Every invertible integral ideal in a total ring of quotients `Q` of `R` is locally
principal. -/
theorem isLocallyPrincipal_of_isUnit_coeIdeal {Q : Type*} [CommRing Q] [Algebra R Q]
    [IsFractionRing R Q] {I : Ideal R} (hI : IsUnit (I : FractionalIdeal R⁰ Q)) :
    I.IsLocallyPrincipal := by
  have : Module.Projective R I := projective_of_isUnit_coeIdeal hI
  exact isLocallyPrincipal_of_fg_of_projective
    (Ideal.fg_of_isUnit (IsFractionRing.injective R Q) I hI)

/-- **Huckaba's invertibility equivalence (local principality form)**: in any commutative ring `R`
with total ring of quotients `Q`, an ideal `I` of `R` is invertible in `FractionalIdeal R⁰ Q` if
and only if `I` is finitely generated, regular, and locally principal. -/
theorem isUnit_coeIdeal_iff_fg_and_isRegular_and_isLocallyPrincipal {Q : Type*} [CommRing Q]
    [Algebra R Q] [IsFractionRing R Q] {I : Ideal R} :
    IsUnit (I : FractionalIdeal R⁰ Q) ↔ I.FG ∧ I.IsRegular ∧ I.IsLocallyPrincipal :=
  ⟨fun h ↦ ⟨Ideal.fg_of_isUnit (IsFractionRing.injective R Q) I h,
    isRegular_of_isUnit_coeIdeal h, isLocallyPrincipal_of_isUnit_coeIdeal h⟩,
   fun ⟨hfg, hreg, hloc⟩ ↦
    isUnit_coeIdeal_of_fg_of_isRegular_of_isLocallyPrincipal hfg hreg hloc⟩

/-- **Huckaba's invertibility equivalence (projectivity form)**: in any commutative ring `R` with
total ring of quotients `Q`, an ideal `I` of `R` is invertible in `FractionalIdeal R⁰ Q` if and
only if `I` is finitely generated, regular, and projective as an `R`-module. -/
theorem isUnit_coeIdeal_iff_fg_and_isRegular_and_projective {Q : Type*} [CommRing Q]
    [Algebra R Q] [IsFractionRing R Q] {I : Ideal R} :
    IsUnit (I : FractionalIdeal R⁰ Q) ↔ I.FG ∧ I.IsRegular ∧ Module.Projective R I :=
  ⟨fun h ↦ ⟨Ideal.fg_of_isUnit (IsFractionRing.injective R Q) I h,
    isRegular_of_isUnit_coeIdeal h, projective_of_isUnit_coeIdeal h⟩,
   fun ⟨hfg, hreg, hproj⟩ ↦
    isUnit_coeIdeal_of_fg_of_isRegular_of_isLocallyPrincipal hfg hreg
      (@isLocallyPrincipal_of_fg_of_projective R _ I hfg hproj)⟩

end RegularAndInvertible

end Ideal

/-! ### 3. Total Rings of Quotients -/

private lemma ringEquiv_symm_mem_nonZeroDivisors {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A ≃+* B) {b : B} (hb : b ∈ B⁰) : f.symm b ∈ A⁰ := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun z hz ↦ f.injective ?_, fun z hz ↦ f.injective ?_⟩
  · rw [map_zero]
    refine hb.1 (f z) ?_
    calc
      b * f z = f (f.symm b * z) := by rw [map_mul, f.apply_symm_apply]
      _ = 0 := by rw [hz, map_zero]
  · rw [map_zero]
    refine hb.2 (f z) ?_
    calc
      f z * b = f (z * f.symm b) := by rw [map_mul, f.apply_symm_apply]
      _ = 0 := by rw [hz, map_zero]

namespace Ring

/-- A commutative semiring `R` is a *total ring of quotients* if every non-zero-divisor `r ∈ R⁰`
is already a unit in `R`. -/
class IsTotalRingOfQuotients (R : Type*) [CommSemiring R] : Prop where
  /-- Every non-zero-divisor of `R` is a unit. -/
  isUnit_of_mem_nonZeroDivisors : ∀ ⦃r : R⦄, r ∈ R⁰ → IsUnit r

/-- Equivalence characterization of `Ring.IsTotalRingOfQuotients`. -/
@[grind =]
theorem isTotalRingOfQuotients_iff {R : Type*} [CommSemiring R] :
    Ring.IsTotalRingOfQuotients R ↔ ∀ ⦃r : R⦄, r ∈ R⁰ → IsUnit r :=
  ⟨fun h ↦ h.isUnit_of_mem_nonZeroDivisors, fun h ↦ ⟨h⟩⟩

/-- Over a commutative ring `R`, `Ring.IsTotalRingOfQuotients R` holds if and only if `R` is its
own total ring of fractions (`IsFractionRing R R`). -/
theorem isTotalRingOfQuotients_iff_isFractionRing_self {R : Type*} [CommRing R] :
    Ring.IsTotalRingOfQuotients R ↔ IsFractionRing R R := by
  rw [IsFractionRing.self_iff_nonZeroDivisors_le_isUnit, isTotalRingOfQuotients_iff]
  rfl

/-- Every field is a total ring of quotients. -/
instance (priority := 100) instIsTotalRingOfQuotientsOfField {K : Type*} [Field K] :
    Ring.IsTotalRingOfQuotients K where
  isUnit_of_mem_nonZeroDivisors _ hr := (nonZeroDivisors.ne_zero hr).isUnit

end Ring

/-- Semiring equivalences preserve and reflect total rings of quotients. -/
theorem RingEquiv.isTotalRingOfQuotients_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) : Ring.IsTotalRingOfQuotients R ↔ Ring.IsTotalRingOfQuotients S :=
  ⟨fun hR ↦ ⟨fun _ hb ↦ by
    simpa using (hR.isUnit_of_mem_nonZeroDivisors (ringEquiv_symm_mem_nonZeroDivisors e hb)).map
      (e : R →+* S)⟩,
   fun hS ↦ ⟨fun _ ha ↦ by
    simpa using
      (hS.isUnit_of_mem_nonZeroDivisors (ringEquiv_symm_mem_nonZeroDivisors e.symm ha)).map
        (e.symm : S →+* R)⟩⟩

/-- Any commutative semiring satisfying `IsField` is a total ring of quotients. -/
theorem IsField.isTotalRingOfQuotients {R : Type*} [CommSemiring R] (hR : IsField R) :
    Ring.IsTotalRingOfQuotients R where
  isUnit_of_mem_nonZeroDivisors r hr := by
    have : Nontrivial R := ⟨hR.exists_pair_ne⟩
    obtain ⟨u, hu⟩ := hR.mul_inv_cancel (nonZeroDivisors.ne_zero hr)
    exact IsUnit.of_mul_eq_one u hu

/-- If every element of the maximal ideal of a local commutative ring `R` is a zero-divisor, then
`R` is a total ring of quotients. -/
theorem IsLocalRing.isTotalRingOfQuotients_of_forall_mem_maximalIdeal_not_mem_nonZeroDivisors
    {R : Type*} [CommRing R] [IsLocalRing R]
    (h : ∀ ⦃x : R⦄, x ∈ IsLocalRing.maximalIdeal R → x ∉ R⁰) :
    Ring.IsTotalRingOfQuotients R where
  isUnit_of_mem_nonZeroDivisors r hr := by
    by_contra hnu
    exact h ((IsLocalRing.mem_maximalIdeal r).mpr hnu) hr

/-! ### 4. Arithmetical Rings -/

namespace Ring

/-- A commutative ring `R` is *arithmetical* (Fuchs 1949; Jensen 1966) if every finitely generated
ideal of `R` is locally principal. -/
class IsArithmetical (R : Type*) [CommRing R] : Prop where
  /-- Every finitely generated ideal of `R` is locally principal. -/
  isLocallyPrincipal_of_fg : ∀ ⦃I : Ideal R⦄, I.FG → I.IsLocallyPrincipal

/-- Equivalence characterization of `Ring.IsArithmetical`. -/
@[grind =]
theorem isArithmetical_iff {R : Type*} [CommRing R] :
    Ring.IsArithmetical R ↔ ∀ ⦃I : Ideal R⦄, I.FG → I.IsLocallyPrincipal :=
  ⟨fun h ↦ h.isLocallyPrincipal_of_fg, fun h ↦ ⟨h⟩⟩

section ArithmeticalHelpers

private lemma fg_span_pair {R : Type*} [CommSemiring R] (a b : R) :
    (Ideal.span ({a, b} : Set R)).FG := by
  rw [Ideal.span_insert]
  exact (Submodule.fg_span_singleton a).sup (Submodule.fg_span_singleton b)

private lemma isPrincipal_of_fg_of_preValuationRing {S : Type*} [CommRing S] [PreValuationRing S]
    {J : Ideal S} (hJ : J.FG) : J.IsPrincipal := by
  classical
  obtain ⟨s, rfl⟩ := hJ
  by_cases hs : s.Nonempty
  · obtain ⟨a, has, hdvd⟩ := TauCeti.PreValuationRing.exists_mem_forall_dvd hs (id : S → S)
    refine ⟨⟨a, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span has))⟩⟩
    rw [Ideal.span_le]
    exact fun b hb ↦ Ideal.mem_span_singleton.mpr (hdvd b hb)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.coe_empty, Ideal.span_empty]
    exact bot_isPrincipal

private lemma preValuationRing_of_span_pair_isPrincipal {S : Type*} [CommRing S] [IsLocalRing S]
    (h2 : ∀ x y : S, (Ideal.span ({x, y} : Set S)).IsPrincipal) : PreValuationRing S := by
  rw [PreValuationRing.iff_dvd_total]
  refine ⟨fun x y ↦ ?_⟩
  have hxy := h2 x y
  let z := Submodule.IsPrincipal.generator (Ideal.span ({x, y} : Set S))
  have hz : Ideal.span ({z} : Set S) = Ideal.span ({x, y} : Set S) :=
    Ideal.span_singleton_generator _
  obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp (hz ▸ Ideal.mem_span_singleton_self z)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton.mp
    (hz.symm ▸ Ideal.subset_span (by simp) : x ∈ Ideal.span ({z} : Set S))
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.mp
    (hz.symm ▸ Ideal.subset_span (by simp) : y ∈ Ideal.span ({z} : Set S))
  have hrel : (1 - (r * α + s * β)) * z = 0 := by
    calc
      (1 - (r * α + s * β)) * z = z - (r * (z * α) + s * (z * β)) := by ring
      _ = z - (r * x + s * y) := by rw [← hα, ← hβ]
      _ = 0 := by rw [hrs, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel 1 (r * α + s * β)) with hu | hw
  · have hz0 : z = 0 := hu.mul_right_eq_zero.mp hrel
    rw [hz0, zero_mul] at hβ
    exact Or.inl (hβ ▸ dvd_zero x)
  · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hw with hrα | hsβ
    · obtain ⟨uα, huα⟩ : IsUnit α := isUnit_of_mul_isUnit_right hrα
      refine Or.inl ⟨β * ↑uα⁻¹, ?_⟩
      calc
        y = z * (α * ↑uα⁻¹) * β := by rw [← huα, Units.mul_inv, mul_one, hβ]
        _ = x * (β * ↑uα⁻¹) := by rw [← mul_assoc z, ← hα]; ring
    · obtain ⟨uβ, huβ⟩ : IsUnit β := isUnit_of_mul_isUnit_right hsβ
      refine Or.inr ⟨α * ↑uβ⁻¹, ?_⟩
      calc
        x = z * (β * ↑uβ⁻¹) * α := by rw [← huβ, Units.mul_inv, mul_one, hα]
        _ = y * (α * ↑uβ⁻¹) := by rw [← mul_assoc z, ← hβ]; ring

private lemma preValuationRing_atPrime_of_forall_span_pair {R : Type*} [CommRing R] (P : Ideal R)
    [P.IsPrime]
    (hloc : ∀ a b : R,
      ((Ideal.span ({a, b} : Set R)).map (algebraMap R (Localization.AtPrime P))).IsPrincipal) :
    PreValuationRing (Localization.AtPrime P) := by
  refine preValuationRing_of_span_pair_isPrincipal fun x y ↦ ?_
  obtain ⟨⟨a₁, s₁⟩, hx⟩ := IsLocalization.mk'_surjective P.primeCompl x
  obtain ⟨⟨a₂, s₂⟩, hy⟩ := IsLocalization.mk'_surjective P.primeCompl y
  let a : R := a₁ * s₂.1
  let b : R := a₂ * s₁.1
  have hab := hloc a b
  let z := Submodule.IsPrincipal.generator
    ((Ideal.span ({a, b} : Set R)).map (algebraMap R (Localization.AtPrime P)))
  have hz : Ideal.span ({z} : Set (Localization.AtPrime P)) =
      (Ideal.span ({a, b} : Set R)).map (algebraMap R (Localization.AtPrime P)) :=
    Ideal.span_singleton_generator _
  refine ⟨⟨z * IsLocalization.mk' (Localization.AtPrime P) 1 (s₁ * s₂), ?_⟩⟩
  have hmap_ab : (Ideal.span ({a, b} : Set R)).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span ({algebraMap R (Localization.AtPrime P) a,
        algebraMap R (Localization.AtPrime P) b} : Set (Localization.AtPrime P)) := by
    rw [Ideal.map_span, Set.image_pair]
  have hx_eq : x = algebraMap R (Localization.AtPrime P) a *
      IsLocalization.mk' (Localization.AtPrime P) 1 (s₁ * s₂) := by
    rw [← hx]
    change IsLocalization.mk' (Localization.AtPrime P) a₁ s₁ = _
    rw [← IsLocalization.mk'_cancel a₁ s₁ s₂, IsLocalization.mk'_eq_mul_mk'_one]
  have hy_eq : y = algebraMap R (Localization.AtPrime P) b *
      IsLocalization.mk' (Localization.AtPrime P) 1 (s₁ * s₂) := by
    rw [← hy]
    change IsLocalization.mk' (Localization.AtPrime P) a₂ s₂ = _
    rw [← IsLocalization.mk'_cancel a₂ s₂ s₁, show s₂ * s₁ = s₁ * s₂ from mul_comm s₂ s₁,
      IsLocalization.mk'_eq_mul_mk'_one]
  change Ideal.span ({x, y} : Set (Localization.AtPrime P)) =
    Ideal.span ({z * IsLocalization.mk' (Localization.AtPrime P) 1 (s₁ * s₂)} :
      Set (Localization.AtPrime P))
  rw [hx_eq, hy_eq, Ideal.span_insert, ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton, ← Submodule.add_eq_sup, ← add_mul,
    Submodule.add_eq_sup, ← Ideal.span_insert, ← hmap_ab, ← hz,
    Ideal.span_singleton_mul_span_singleton]

private lemma preValuationRing_iff_forall_infIrred {S : Type*} [CommRing S] :
    PreValuationRing S ↔ ∀ (J : Ideal S), J ≠ ⊤ → InfIrred J := by
  rw [PreValuationRing.iff_ideal_total]
  refine ⟨fun htot J hJ ↦ ⟨fun hm ↦ hJ (top_unique (hm le_top)), fun A B hAB ↦ ?_⟩,
    fun hirr ↦ ⟨fun A B ↦ ?_⟩⟩
  · rcases htot.total A B with hle | hle
    · exact Or.inl ((inf_eq_left.mpr hle).symm.trans hAB)
    · exact Or.inr ((inf_eq_right.mpr hle).symm.trans hAB)
  · by_cases htop : A ⊓ B = ⊤
    · exact Or.inl ((top_unique (htop ▸ inf_le_right) : B = ⊤) ▸ le_top)
    · rcases (hirr (A ⊓ B) htop).2 rfl with hA | hB
      · exact Or.inl (inf_eq_left.mp hA.symm)
      · exact Or.inr (inf_eq_right.mp hB.symm)

private lemma ideal_map_span_numerators_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (W : Submonoid R) [IsLocalization W A] (s : Finset A) (num : A → R) (den : A → W)
    (hmk : ∀ x : A, IsLocalization.mk' A (num x) (den x) = x) :
    (Ideal.span (Set.image num (s : Set A))).map (algebraMap R A) =
      Ideal.span (s : Set A) := by
  rw [Ideal.map_span, ← Set.image_comp]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨x, hxs, rfl⟩
    change algebraMap R A (num x) ∈ Ideal.span (s : Set A)
    have hspec := IsLocalization.mk'_spec A (num x) (den x)
    rw [hmk x] at hspec
    exact hspec.symm ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span hxs)
  · intro x hxs
    have hx_eq : x = algebraMap R A (num x) * IsLocalization.mk' A 1 (den x) := by
      conv_lhs => rw [← hmk x]
      exact IsLocalization.mk'_eq_mul_mk'_one (num x) (den x)
    exact hx_eq ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨x, hxs, rfl⟩)

end ArithmeticalHelpers

/-- Every commutative pre-valuation ring is arithmetical. -/
theorem isArithmetical_of_preValuationRing {R : Type*} [CommRing R] [PreValuationRing R] :
    Ring.IsArithmetical R where
  isLocallyPrincipal_of_fg _ hI := (isPrincipal_of_fg_of_preValuationRing hI).isLocallyPrincipal

/-- Every commutative pre-valuation ring is arithmetical (`instance` form). -/
instance (priority := 100) instIsArithmeticalOfPreValuationRing {R : Type*} [CommRing R]
    [PreValuationRing R] : Ring.IsArithmetical R :=
  isArithmetical_of_preValuationRing

/-- Every commutative Bézout ring is arithmetical. -/
instance (priority := 100) instIsArithmeticalOfIsBezout {R : Type*} [CommRing R] [IsBezout R] :
    Ring.IsArithmetical R where
  isLocallyPrincipal_of_fg I hI := (IsBezout.isPrincipal_of_FG I hI).isLocallyPrincipal

/-- **Maximal local-global characterization of arithmetical rings** (Jensen 1966): a commutative
ring `R` is arithmetical if and only if `Localization.AtPrime M` is a `PreValuationRing` for every
maximal ideal `M` of `R`. -/
theorem isArithmetical_iff_forall_isMaximal_preValuationRing {R : Type*} [CommRing R] :
    Ring.IsArithmetical R ↔
      ∀ (M : Ideal R) [M.IsMaximal], PreValuationRing (Localization.AtPrime M) := by
  refine ⟨fun hR M hM ↦ ?_, fun h ↦ ⟨fun _ hI M _ ↦ ?_⟩⟩
  · have : M.IsPrime := hM.isPrime
    exact preValuationRing_atPrime_of_forall_span_pair M fun a b ↦
      hR.isLocallyPrincipal_of_fg (fg_span_pair a b) M
  · have : PreValuationRing (Localization.AtPrime M) := h M
    exact isPrincipal_of_fg_of_preValuationRing
      (Ideal.fg_map_ringHom (algebraMap R (Localization.AtPrime M)) hI)

/-- **Prime local-global characterization of arithmetical rings**: a commutative ring `R` is
arithmetical if and only if `Localization.AtPrime P` is a `PreValuationRing` for every prime ideal
`P` of `R`. -/
theorem isArithmetical_iff_forall_isPrime_preValuationRing {R : Type*} [CommRing R] :
    Ring.IsArithmetical R ↔
      ∀ (P : Ideal R) [P.IsPrime], PreValuationRing (Localization.AtPrime P) :=
  ⟨fun hR P _ ↦ preValuationRing_atPrime_of_forall_span_pair P fun a b ↦
      Ideal.isLocallyPrincipal_iff_forall_isPrime.mp
        (hR.isLocallyPrincipal_of_fg (fg_span_pair a b)) P,
   fun h ↦ isArithmetical_iff_forall_isMaximal_preValuationRing.mpr fun M hM ↦
      have : M.IsPrime := hM.isPrime
      h M⟩

/-- Surjective ring homomorphisms preserve arithmetical rings. -/
theorem IsArithmetical.of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [Ring.IsArithmetical R] (φ : R →+* S) (hφ : Function.Surjective φ) : Ring.IsArithmetical S where
  isLocallyPrincipal_of_fg J hJ := by
    classical
    obtain ⟨s, rfl⟩ := hJ
    choose g hg using fun y : S ↦ hφ y
    let I : Ideal R := Ideal.span ((s.image g : Finset R) : Set R)
    have hmap : I.map φ = Ideal.span (s : Set S) := by
      dsimp only [I]; rw [Ideal.map_span, Finset.coe_image, ← Set.image_comp]
      congr 1; ext y; simp [hg]
    exact hmap ▸ (Ring.IsArithmetical.isLocallyPrincipal_of_fg ⟨s.image g, rfl⟩).map_of_surjective
      φ hφ

/-- Localization at an arbitrary multiplicative submonoid preserves arithmetical rings. -/
theorem IsArithmetical.of_isLocalization {R : Type*} [CommRing R] [Ring.IsArithmetical R]
    (W : Submonoid R) (A : Type*) [CommRing A] [Algebra R A] [IsLocalization W A] :
    Ring.IsArithmetical A where
  isLocallyPrincipal_of_fg _ hJ := by
    classical
    obtain ⟨s, rfl⟩ := hJ
    have hex : ∀ x : A, ∃ (r : R) (w : W), IsLocalization.mk' A r w = x := fun x ↦ by
      obtain ⟨⟨r, w⟩, h⟩ := IsLocalization.mk'_surjective W x; exact ⟨r, w, h⟩
    choose num den hmk using hex
    let I : Ideal R := Ideal.span ((s.image num : Finset R) : Set R)
    have hmap : I.map (algebraMap R A) = Ideal.span (s : Set A) := by
      simpa [I, Finset.coe_image] using ideal_map_span_numerators_eq W s num den hmk
    rw [← hmap]
    exact (Ring.IsArithmetical.isLocallyPrincipal_of_fg ⟨s.image num, rfl⟩)
      |>.map_algebraMap_of_isLocalization W A

/-- Every arithmetical ring is a Gaussian ring. -/
instance (priority := 100) IsArithmetical.toIsGaussian {R : Type*} [CommRing R]
    [Ring.IsArithmetical R] : Ring.IsGaussian R :=
  Ring.isGaussian_of_forall_isMaximal_preValuationRing
    (isArithmetical_iff_forall_isMaximal_preValuationRing.mp ‹_›)

/-- Over an integral domain `R`, `Ring.IsArithmetical R` holds if and only if `R` is a Prüfer
domain (`IsPruferDomain R`). -/
theorem isArithmetical_iff_isPruferDomain {R : Type*} [CommRing R] [IsDomain R] :
    Ring.IsArithmetical R ↔ IsPruferDomain R := by
  rw [isArithmetical_iff_forall_isPrime_preValuationRing,
    isPruferDomain_iff_forall_prime_valuationRing]
  exact forall₂_congr fun _ _ ↦ ⟨fun _ ↦ ValuationRing.mk, fun h ↦ h.toPreValuationRing⟩

/-- **Fuchs–Heinzer–Olberding characterization of arithmetical rings** (2005): a commutative ring
`R` is arithmetical if and only if in every maximal localization `Localization.AtPrime M`, every
proper ideal is meet-irreducible (`InfIrred`). -/
theorem isArithmetical_iff_forall_isMaximal_infIrred {R : Type*} [CommRing R] :
    Ring.IsArithmetical R ↔
      ∀ (M : Ideal R) [M.IsMaximal] (J : Ideal (Localization.AtPrime M)),
        J ≠ ⊤ → InfIrred J := by
  rw [isArithmetical_iff_forall_isMaximal_preValuationRing]
  exact forall₂_congr fun M _ ↦ preValuationRing_iff_forall_infIrred

end Ring

/-- Ring equivalences preserve and reflect arithmetical rings. -/
theorem RingEquiv.isArithmetical_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ring.IsArithmetical R ↔ Ring.IsArithmetical S :=
  ⟨fun _ ↦ Ring.IsArithmetical.of_surjective (e : R →+* S) e.surjective,
   fun _ ↦ Ring.IsArithmetical.of_surjective (e.symm : S →+* R) e.symm.surjective⟩

namespace Ideal.Quotient

/-- Every quotient `R ⧸ I` of an arithmetical commutative ring `R` is arithmetical. -/
instance instIsArithmetical {R : Type*} [CommRing R] [Ring.IsArithmetical R] (I : Ideal R) :
    Ring.IsArithmetical (R ⧸ I) :=
  Ring.IsArithmetical.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end Ideal.Quotient

namespace Localization

/-- The canonical localization `Localization W` of an arithmetical commutative ring `R` at any
multiplicative submonoid `W` is arithmetical. -/
instance instIsArithmetical {R : Type*} [CommRing R] [Ring.IsArithmetical R] (W : Submonoid R) :
    Ring.IsArithmetical (Localization W) :=
  Ring.IsArithmetical.of_isLocalization W (Localization W)

namespace AtPrime

/-- The localization `Localization.AtPrime P` of an arithmetical commutative ring `R` at any prime
ideal `P` is arithmetical. -/
instance instIsArithmetical {R : Type*} [CommRing R] [Ring.IsArithmetical R] (P : Ideal R)
    [P.IsPrime] : Ring.IsArithmetical (Localization.AtPrime P) :=
  Ring.IsArithmetical.of_isLocalization P.primeCompl (Localization.AtPrime P)

end AtPrime

end Localization

/-! ### 5. Prüfer Rings and Tsang's Theorem -/

namespace Ring

/-- A commutative ring `R` is a *Prüfer ring* (Butts–Smith 1967; Griffin 1969; Huckaba 1988) if
every finitely generated regular ideal of `R` is invertible in
`FractionalIdeal R⁰ (FractionRing R)`. -/
class IsPrufer (R : Type*) [CommRing R] : Prop where
  /-- Every finitely generated regular ideal of `R` is invertible in `FractionRing R`. -/
  isUnit_coeIdeal_of_fg_of_isRegular :
    ∀ ⦃I : Ideal R⦄, I.FG → I.IsRegular → IsUnit (I : FractionalIdeal R⁰ (FractionRing R))

/-- Equivalence characterization of `Ring.IsPrufer`. -/
@[grind =]
theorem isPrufer_iff {R : Type*} [CommRing R] :
    Ring.IsPrufer R ↔
      ∀ ⦃I : Ideal R⦄, I.FG → I.IsRegular → IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) :=
  ⟨fun h ↦ h.isUnit_coeIdeal_of_fg_of_isRegular, fun h ↦ ⟨h⟩⟩

/-- Total-quotient-ring-independent characterization of `Ring.IsPrufer`: for any total ring of
quotients `Q` of `R`, `Ring.IsPrufer R` holds if and only if every finitely generated regular ideal
of `R` is invertible in `FractionalIdeal R⁰ Q`. -/
theorem isPrufer_iff_isFractionRing {R : Type*} [CommRing R] (Q : Type*) [CommRing Q]
    [Algebra R Q] [IsFractionRing R Q] :
    Ring.IsPrufer R ↔ ∀ ⦃I : Ideal R⦄, I.FG → I.IsRegular → IsUnit (I : FractionalIdeal R⁰ Q) := by
  rw [isPrufer_iff]; refine forall₃_congr fun I _ _ ↦ ?_
  rw [← FractionalIdeal.canonicalEquiv_coeIdeal R⁰ (FractionRing R) Q I]
  exact (MulEquiv.isUnit_map (FractionalIdeal.canonicalEquiv R⁰ (FractionRing R) Q).toMulEquiv).symm

/-- Over a Prüfer ring `R`, every finitely generated regular ideal is invertible in any total ring
of quotients `Q` of `R`. -/
theorem IsPrufer.isUnit_coeIdeal {R : Type*} [CommRing R] [Ring.IsPrufer R] {Q : Type*}
    [CommRing Q] [Algebra R Q] [IsFractionRing R Q] {I : Ideal R} (hfg : I.FG)
    (hreg : I.IsRegular) : IsUnit (I : FractionalIdeal R⁰ Q) :=
  (isPrufer_iff_isFractionRing Q).mp ‹_› hfg hreg

/-- **Locally principal characterization of Prüfer rings**: a commutative ring `R` is Prüfer if and
only if every finitely generated regular ideal of `R` is locally principal. -/
theorem isPrufer_iff_forall_fg_isRegular_isLocallyPrincipal {R : Type*} [CommRing R] :
    Ring.IsPrufer R ↔ ∀ ⦃I : Ideal R⦄, I.FG → I.IsRegular → I.IsLocallyPrincipal := by
  rw [isPrufer_iff]; refine forall₃_congr fun I hfg hreg ↦ ?_
  rw [Ideal.isUnit_coeIdeal_iff_fg_and_isRegular_and_isLocallyPrincipal]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hfg, hreg, h⟩⟩

/-- **Projective characterization of Prüfer rings** (semihereditarity on regular ideals): a
commutative ring `R` is Prüfer if and only if every finitely generated regular ideal of `R` is
projective as an `R`-module. -/
theorem isPrufer_iff_forall_fg_isRegular_projective {R : Type*} [CommRing R] :
    Ring.IsPrufer R ↔ ∀ ⦃I : Ideal R⦄, I.FG → I.IsRegular → Module.Projective R I := by
  rw [isPrufer_iff]; refine forall₃_congr fun I hfg hreg ↦ ?_
  rw [Ideal.isUnit_coeIdeal_iff_fg_and_isRegular_and_projective]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hfg, hreg, h⟩⟩

/-- Every total ring of quotients is a Prüfer ring, because every regular ideal equals `⊤`. -/
instance (priority := 100) IsTotalRingOfQuotients.toIsPrufer {R : Type*} [CommRing R]
    [Ring.IsTotalRingOfQuotients R] : Ring.IsPrufer R where
  isUnit_coeIdeal_of_fg_of_isRegular I _ hreg := by
    obtain ⟨r, hrI, hr0⟩ := hreg
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hrI
      (Ring.IsTotalRingOfQuotients.isUnit_of_mem_nonZeroDivisors hr0)
    rw [htop, FractionalIdeal.coeIdeal_top]
    exact isUnit_one

section TsangTheorem

private lemma dvd_or_dvd_and_mem_nonZeroDivisors_of_isLocalRing_of_isGaussian {S : Type*}
    [CommRing S] [IsLocalRing S] [Ring.IsGaussian S] (a : S) {b : S} (hb : b ∈ S⁰) :
    b ∣ a ∨ (a ∣ b ∧ a ∈ S⁰) := by
  obtain ⟨r, s, hrs_eq⟩ := Ideal.mem_span_pair.mp (Ring.IsGaussian.mul_mem_span_pair_sq a b)
  have hrs : r * a ^ 2 + s * b ^ 2 = a * b := by linear_combination hrs_eq
  let f : S[X] := Polynomial.C (-(r * a)) + Polynomial.C b * Polynomial.X
  let g : S[X] := Polynomial.C (-(s * b)) + Polynomial.C a * Polynomial.X
  let q : S[X] := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (r * s)
  have hq_monic : q.Monic := by
    dsimp only [q]; rw [sub_add_eq_add_sub, add_sub_assoc]
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hfg : f * g = Polynomial.C (a * b) * q := by
    dsimp only [f, g, q]
    have hlin : (Polynomial.C (-(r * a)) + Polynomial.C b * Polynomial.X) *
        (Polynomial.C (-(s * b)) + Polynomial.C a * Polynomial.X) =
        Polynomial.C (a * b) * Polynomial.X ^ 2 -
          Polynomial.C (r * a ^ 2 + s * b ^ 2) * Polynomial.X +
          Polynomial.C (a * b * (r * s)) := by
      simp only [map_neg, map_add, map_mul, map_pow]; ring
    rw [hlin, hrs]; simp only [map_mul]; ring
  have hcf : f.contentIdeal = Ideal.span ({b, r * a} : Set S) := by
    dsimp only [f]
    rw [Polynomial.contentIdeal_C_add_C_mul_X, Ideal.span_insert_neg, Ideal.span_pair_comm]
  have hcg : g.contentIdeal = Ideal.span ({a, s * b} : Set S) := by
    dsimp only [g]
    rw [Polynomial.contentIdeal_C_add_C_mul_X, Ideal.span_insert_neg, Ideal.span_pair_comm]
  have hcfg : (f * g).contentIdeal = Ideal.span ({a * b} : Set S) := by
    rw [hfg, Polynomial.contentIdeal_C_mul, hq_monic.contentIdeal_eq_top, Ideal.mul_top]
  have hmul_ideal : Ideal.span ({b, r * a} : Set S) * Ideal.span ({a, s * b} : Set S) =
      Ideal.span ({a * b} : Set S) := by
    rw [← hcf, ← hcg, ← (Polynomial.isGaussian_of_isGaussian f).contentIdeal_mul g, hcfg]
  have hsb_mem : b * (s * b) ∈ Ideal.span ({a * b} : Set S) := by
    rw [← hmul_ideal]
    exact Submodule.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  obtain ⟨v, hv_eq⟩ := Ideal.mem_span_singleton.mp hsb_mem
  have hv : s * b = a * v :=
    sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hb (s * b - a * v)
      (by linear_combination hv_eq))
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel v 1) with hv_unit | hw_unit
  · obtain ⟨uv, huv⟩ := hv_unit
    refine Or.inl ⟨s * ↑uv⁻¹, ?_⟩
    calc
      a = (a * v) * ↑uv⁻¹ := by rw [← huv, mul_assoc, Units.mul_inv, mul_one]
      _ = b * (s * ↑uv⁻¹) := by rw [← hv]; ring
  · obtain ⟨uw, huw⟩ := hw_unit
    let c : S := r * ↑uw⁻¹
    let y : S := b - c * a
    have hay : a * y = 0 := by
      have hraw : a * (b * (1 - v) - r * a) = 0 := by linear_combination -hrs + b * hv
      calc
        a * y = a * (b * ((1 - v) * ↑uw⁻¹) - r * ↑uw⁻¹ * a) := by
          dsimp only [y, c]; rw [← huw, Units.mul_inv, mul_one]
        _ = (a * (b * (1 - v) - r * a)) * ↑uw⁻¹ := by ring
        _ = 0 := by rw [hraw, zero_mul]
    have ha2 : a ^ 2 ∈ Ideal.span ({a ^ 2 + y ^ 2} : Set S) := by
      rw [← Ring.IsGaussian.span_pair_sq_of_mul_eq_zero hay, sq, sq]
      exact Submodule.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha2
    have ha2y2 : a ^ 2 * y ^ 2 = 0 := by rw [← mul_pow, hay, zero_pow two_ne_zero]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel u 1) with hu_unit | h1u_unit
    · right
      have huy4 : u * y ^ 4 = 0 := by linear_combination -y ^ 2 * hu + (1 - u) * ha2y2
      have hy4 : y ^ 4 = 0 := hu_unit.mul_right_eq_zero.mp huy4
      have hb4 : b ^ 4 = (c ^ 4 * a ^ 3) * a := by
        have hbc : b = y + c * a := by dsimp only [y]; ring
        rw [hbc]
        linear_combination hy4 + (4 * y ^ 2 + 6 * y * c * a + 4 * c ^ 2 * a ^ 2) * c * hay
      have ha_reg : a ∈ S⁰ := (mul_mem_nonZeroDivisors.mp (hb4 ▸ Submonoid.pow_mem S⁰ hb 4)).2
      have hy0 : y = 0 := mem_nonZeroDivisors_iff_left.mp ha_reg y hay
      exact ⟨⟨c, by linear_combination (hy0 : b - c * a = 0)⟩, ha_reg⟩
    · left
      have h1ua4 : (1 - u) * a ^ 4 = 0 := by linear_combination a ^ 2 * hu + u * ha2y2
      have ha4 : a ^ 4 = 0 := h1u_unit.mul_right_eq_zero.mp h1ua4
      have hab : a * b = c * a ^ 2 := by linear_combination (hay : a * (b - c * a) = 0)
      have hab3 : a * b ^ 3 = 0 := by
        linear_combination b ^ 2 * hab + c * a * b * hab + c ^ 2 * a ^ 2 * hab + c ^ 3 * ha4
      rw [mem_nonZeroDivisors_iff_right.mp (Submonoid.pow_mem S⁰ hb 3) a hab3]
      exact dvd_zero b

private lemma isPrincipal_of_fg_of_isRegular_of_isLocalRing_of_isGaussian {S : Type*} [CommRing S]
    [IsLocalRing S] [Ring.IsGaussian S] {J : Ideal S} (hfg : J.FG) (hreg : J.IsRegular) :
    J.IsPrincipal := by
  classical
  obtain ⟨s, hs⟩ := hfg; obtain ⟨d, hdJ, hd0⟩ := hreg
  have hex : ∀ (t : Finset S), (t : Set S) ⊆ J → ∃ g ∈ J, g ∈ S⁰ ∧ ∀ x ∈ t, g ∣ x := by
    intro t; induction t using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨d, hdJ, hd0, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
    | insert a t _ ih =>
      intro ht
      have haJ : a ∈ J := ht (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
      obtain ⟨g, hgJ, hg0, hgdvd⟩ :=
        ih fun x hx ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
      rcases dvd_or_dvd_and_mem_nonZeroDivisors_of_isLocalRing_of_isGaussian a hg0 with
        hga | ⟨hag, ha0⟩
      · exact ⟨g, hgJ, hg0, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hga) (hgdvd x)⟩
      · exact ⟨a, haJ, ha0, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ dvd_refl a) fun hxt ↦ hag.trans (hgdvd x hxt)⟩
  obtain ⟨g, hgJ, -, hgdvd⟩ := hex s (hs ▸ Ideal.subset_span)
  refine ⟨⟨g, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem J).mpr hgJ)⟩⟩
  rw [← hs, Ideal.span_le]; exact fun x hxs ↦ Ideal.mem_span_singleton.mpr (hgdvd x hxs)

end TsangTheorem

/-- **Tsang's theorem** (Tsang 1965; Bazzoni–Glaz 2006, 2007): every Gaussian commutative ring is a
Prüfer ring. -/
instance (priority := 100) IsGaussian.toIsPrufer {R : Type*} [CommRing R] [Ring.IsGaussian R] :
    Ring.IsPrufer R := by
  rw [isPrufer_iff_forall_fg_isRegular_isLocallyPrincipal]
  intro I hfg hreg M hM
  have : M.IsPrime := hM.isPrime
  let S := Localization.AtPrime M
  obtain ⟨d, hdI, hd0⟩ := hreg
  exact isPrincipal_of_fg_of_isRegular_of_isLocalRing_of_isGaussian
    (Ideal.fg_map_ringHom (algebraMap R S) hfg)
    ⟨algebraMap R S d, Ideal.mem_map_of_mem _ hdI,
      Ideal.algebraMap_mem_nonZeroDivisors_of_isLocalization M.primeCompl S hd0⟩

/-- Over an integral domain `R`, `Ring.IsPrufer R` holds if and only if `R` is a Prüfer domain
(`IsPruferDomain R`). -/
theorem isPrufer_iff_isPruferDomain {R : Type*} [CommRing R] [IsDomain R] :
    Ring.IsPrufer R ↔ IsPruferDomain R := by
  rw [isPrufer_iff, isPruferDomain_iff_fractionRing]
  exact forall₂_congr fun I _ ↦ by rw [Ideal.isRegular_iff_ne_bot]

/-- **Localization permanence for Prüfer rings at regular submonoids**: if `R` is a Prüfer ring and
`W ≤ R⁰`, then any localization `A` of `R` at `W` is a Prüfer ring. -/
theorem IsPrufer.of_isLocalization {R : Type*} [CommRing R] [Ring.IsPrufer R] (W : Submonoid R)
    (hW : W ≤ R⁰) (A : Type*) [CommRing A] [Algebra R A] [IsLocalization W A] :
    Ring.IsPrufer A := by
  rw [isPrufer_iff_forall_fg_isRegular_isLocallyPrincipal]
  intro J hJfg hJreg
  classical
  obtain ⟨s₀, hs₀⟩ := hJfg; obtain ⟨dA, hdJ, hdA0⟩ := hJreg
  let s : Finset A := insert dA s₀
  have hs_span : Ideal.span (s : Set A) = J := by
    rw [Finset.coe_insert, Ideal.span_insert, hs₀, sup_eq_right]
    exact (Ideal.span_singleton_le_iff_mem J).mpr hdJ
  have hex : ∀ x : A, ∃ (r : R) (w : W), IsLocalization.mk' A r w = x := fun x ↦ by
    obtain ⟨⟨r, w⟩, h⟩ := IsLocalization.mk'_surjective W x; exact ⟨r, w, h⟩
  choose num den hmk using hex
  let I : Ideal R := Ideal.span ((s.image num : Finset R) : Set R)
  have hIfg : I.FG := ⟨s.image num, rfl⟩
  have hIreg : I.IsRegular := by
    refine ⟨num dA, Ideal.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self dA s₀))), ?_⟩
    rw [mem_nonZeroDivisors_iff_right]; intro z hz
    have hspec := IsLocalization.mk'_spec A (num dA) (den dA)
    rw [hmk dA] at hspec
    have hzA : (algebraMap R A z * algebraMap R A (den dA).1) * dA = 0 := by
      calc
        (algebraMap R A z * algebraMap R A (den dA).1) * dA
            = algebraMap R A (z * num dA) := by rw [map_mul, ← hspec]; ring
        _ = 0 := by rw [hz, map_zero]
    have hzw0 := mem_nonZeroDivisors_iff_right.mp hdA0 _ hzA
    have hz0 := (IsLocalization.map_units A (den dA)).mul_left_eq_zero.mp hzw0
    exact IsLocalization.injective A hW (hz0.trans (map_zero _).symm)
  have hmap : I.map (algebraMap R A) = J := by
    rw [← hs_span]
    simpa [I, Finset.coe_image] using ideal_map_span_numerators_eq W s num den hmk
  rw [← hmap]
  exact ((isPrufer_iff_forall_fg_isRegular_isLocallyPrincipal.mp ‹_›) hIfg hIreg)
    |>.map_algebraMap_of_isLocalization W A

end Ring

private theorem isPrufer_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B)
    (hA : Ring.IsPrufer A) : Ring.IsPrufer B := by
  rw [Ring.isPrufer_iff_forall_fg_isRegular_isLocallyPrincipal] at hA ⊢
  intro J hJfg hJreg
  let I : Ideal A := J.map (f.symm : B →+* A)
  have hmap : I.map (f : A →+* B) = J := by
    dsimp only [I]; rw [Ideal.map_map, f.comp_symm, Ideal.map_id]
  obtain ⟨b, hbJ, hb0⟩ := hJreg
  rw [← hmap]
  exact (hA (Ideal.fg_map_ringHom (f.symm : B →+* A) hJfg)
    ⟨f.symm b, Ideal.mem_map_of_mem _ hbJ, ringEquiv_symm_mem_nonZeroDivisors f hb0⟩)
    |>.map_of_surjective (f : A →+* B) f.surjective

/-- Ring equivalences preserve and reflect Prüfer rings. -/
theorem RingEquiv.isPrufer_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ring.IsPrufer R ↔ Ring.IsPrufer S :=
  ⟨isPrufer_of_ringEquiv e, isPrufer_of_ringEquiv e.symm⟩

/-- The canonical localization `Localization W` of a Prüfer ring `R` at a regular submonoid
`W ≤ R⁰` is a Prüfer ring. -/
theorem Localization.isPrufer_of_le_nonZeroDivisors {R : Type*} [CommRing R] [Ring.IsPrufer R]
    {W : Submonoid R} (hW : W ≤ R⁰) : Ring.IsPrufer (Localization W) :=
  Ring.IsPrufer.of_isLocalization W hW (Localization W)

/-! ### 6. Finite Conductor Rings and the Bazzoni–Glaz Conjecture -/

namespace Ring

/-- A commutative ring `R` is a *finite conductor ring* (Glaz 2000; Bazzoni–Glaz 2006, 2007) if the
intersection `(a) ⊓ (b)` of any two principal ideals is finitely generated and the principal
annihilator `ker(· c)` of any element `c : R` is finitely generated. -/
class IsFiniteConductor (R : Type*) [CommRing R] : Prop where
  /-- The intersection of any two principal ideals of `R` is finitely generated. -/
  fg_inf_span_singleton : ∀ a b : R, (Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R)).FG
  /-- The annihilator ideal of any element of `R` is finitely generated. -/
  fg_ker_lsmul : ∀ c : R, (LinearMap.ker (LinearMap.lsmul R R c)).FG

/-- Equivalence characterization of `Ring.IsFiniteConductor`. -/
@[grind =]
theorem isFiniteConductor_iff {R : Type*} [CommRing R] :
    Ring.IsFiniteConductor R ↔
      (∀ a b : R, (Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R)).FG) ∧
        (∀ c : R, (LinearMap.ker (LinearMap.lsmul R R c)).FG) :=
  ⟨fun h ↦ ⟨h.fg_inf_span_singleton, h.fg_ker_lsmul⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every coherent commutative ring is a finite conductor ring (Chase 1960; Glaz 1989). -/
instance (priority := 100) IsFiniteConductor.of_isCoherentRing {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] : Ring.IsFiniteConductor R where
  fg_inf_span_singleton a b := by
    have : Module.IsCoherent R (Ideal.span ({a} : Set R)) :=
      Module.IsCoherent.of_fg_submodule (Submodule.fg_span_singleton a)
    have : Module.IsCoherent R (Ideal.span ({b} : Set R)) :=
      Module.IsCoherent.of_fg_submodule (Submodule.fg_span_singleton b)
    exact Submodule.isCoherent_iff_fg.mp inferInstance
  fg_ker_lsmul c :=
    Submodule.isCoherent_iff_fg.mp
      (inferInstanceAs (Module.IsCoherent R (LinearMap.ker (LinearMap.lsmul R R c))))

/-- **The Bazzoni–Glaz conjecture at a commutative ring `R`** (Bazzoni–Glaz 2007, Conjecture 5.7):
if `R` is nontrivial and Gaussian, then the weak global dimension of `R` equals `0`, `1`, or `⊤`. -/
def BazzoniGlazConjectureAt (R : Type u) [CommRing R] : Prop :=
  Nontrivial R → Ring.IsGaussian R →
    Ring.weakGlobalDimension R = 0 ∨
      Ring.weakGlobalDimension R = 1 ∨
      Ring.weakGlobalDimension R = ⊤

/-- Definitional equality for `Ring.BazzoniGlazConjectureAt`. -/
lemma bazzoniGlazConjectureAt_def (R : Type u) [CommRing R] :
    Ring.BazzoniGlazConjectureAt R =
      (Nontrivial R → Ring.IsGaussian R →
        Ring.weakGlobalDimension R = 0 ∨
          Ring.weakGlobalDimension R = 1 ∨
          Ring.weakGlobalDimension R = ⊤) := by rfl

/-- Equivalence characterization of `Ring.BazzoniGlazConjectureAt`. -/
@[simp, grind =]
theorem bazzoniGlazConjectureAt_iff (R : Type u) [CommRing R] :
    Ring.BazzoniGlazConjectureAt R ↔
      (Nontrivial R → Ring.IsGaussian R →
        Ring.weakGlobalDimension R = 0 ∨
          Ring.weakGlobalDimension R = 1 ∨
          Ring.weakGlobalDimension R = ⊤) := Iff.rfl

/-- **Universe-polymorphic Bazzoni–Glaz conjecture**: every nontrivial Gaussian commutative ring in
`Type u` has weak global dimension `0`, `1`, or `⊤` (Bazzoni–Glaz, *J. Algebra* **310** (2007),
180–193, Conjecture 5.7). -/
def BazzoniGlazConjectureUniv : Prop :=
  ∀ (R : Type u) [CommRing R], Ring.BazzoniGlazConjectureAt R

/-- Definitional equality for `Ring.BazzoniGlazConjectureUniv`. -/
lemma bazzoniGlazConjectureUniv_def :
    Ring.BazzoniGlazConjectureUniv.{u} =
      ∀ (R : Type u) [CommRing R], Ring.BazzoniGlazConjectureAt R := by rfl

/-- Equivalence characterization of `Ring.BazzoniGlazConjectureUniv`. -/
@[simp, grind =]
theorem bazzoniGlazConjectureUniv_iff :
    Ring.BazzoniGlazConjectureUniv.{u} ↔
      ∀ (R : Type u) [CommRing R], Ring.BazzoniGlazConjectureAt R := Iff.rfl

/-- **The Bazzoni–Glaz conjecture** in `Type 0` (Bazzoni–Glaz, *J. Algebra* **310** (2007),
180–193, Conjecture 5.7): every nontrivial Gaussian commutative ring has weak global dimension
`0`, `1`, or `⊤`. -/
def BazzoniGlazConjecture : Prop := Ring.BazzoniGlazConjectureUniv.{0}

/-- Definitional equality for `Ring.BazzoniGlazConjecture`. -/
lemma bazzoniGlazConjecture_def :
    Ring.BazzoniGlazConjecture = Ring.BazzoniGlazConjectureUniv.{0} := by rfl

/-- Equivalence characterization of `Ring.BazzoniGlazConjecture`. -/
@[simp, grind =]
theorem bazzoniGlazConjecture_iff :
    Ring.BazzoniGlazConjecture ↔ ∀ (R : Type) [CommRing R], Ring.BazzoniGlazConjectureAt R :=
  Iff.rfl

/-- Unconditional verification of the Bazzoni–Glaz conjecture on `ℚ` (`weakGlobalDimension ℚ = 0`).
-/
theorem bazzoniGlazConjectureAt_rat : Ring.BazzoniGlazConjectureAt ℚ :=
  fun _ _ ↦ Or.inl Ring.weakGlobalDimension_rat

/-- Unconditional verification of the Bazzoni–Glaz conjecture on `ℤ` (`weakGlobalDimension ℤ = 1`).
-/
theorem bazzoniGlazConjectureAt_int : Ring.BazzoniGlazConjectureAt ℤ :=
  fun _ _ ↦ Or.inr (Or.inl Ring.weakGlobalDimension_int)

/-- Unconditional verification of the Bazzoni–Glaz conjecture on `ZMod 4`
(`weakGlobalDimension (ZMod 4) = ⊤`). -/
theorem bazzoniGlazConjectureAt_zmod_four : Ring.BazzoniGlazConjectureAt (ZMod 4) :=
  fun _ _ ↦ Or.inr (Or.inr Ring.weakGlobalDimension_zmod_four)

end Ring

private theorem isFiniteConductor_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (hA : Ring.IsFiniteConductor A) : Ring.IsFiniteConductor B where
  fg_inf_span_singleton a b := by
    have hmap : ((Ideal.span ({f.symm a} : Set A) ⊓ Ideal.span ({f.symm b} : Set A)).map
        (f : A →+* B)) = Ideal.span ({a} : Set B) ⊓ Ideal.span ({b} : Set B) := by
      ext x
      simp only [Ideal.mem_map_iff_of_surjective (f : A →+* B) f.surjective, Submodule.mem_inf,
        Ideal.mem_span_singleton]
      constructor
      · rintro ⟨y, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩
        exact ⟨⟨f u, by simpa [map_mul, f.apply_symm_apply] using congrArg f hu⟩,
          ⟨f v, by simpa [map_mul, f.apply_symm_apply] using congrArg f hv⟩⟩
      · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        refine ⟨f.symm x, ⟨⟨f.symm u, ?_⟩, ⟨f.symm v, ?_⟩⟩, f.apply_symm_apply x⟩
        · simpa [map_mul] using congrArg f.symm hu
        · simpa [map_mul] using congrArg f.symm hv
    rw [← hmap]
    exact Ideal.fg_map_ringHom (f : A →+* B) (hA.fg_inf_span_singleton (f.symm a) (f.symm b))
  fg_ker_lsmul c := by
    let K : Ideal A := LinearMap.ker (LinearMap.lsmul A A (f.symm c))
    have hmap : K.map (f : A →+* B) = LinearMap.ker (LinearMap.lsmul B B c) := by
      ext x
      simp only [K, Ideal.mem_map_iff_of_surjective (f : A →+* B) f.surjective, LinearMap.mem_ker,
        LinearMap.lsmul_apply, smul_eq_mul]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          simpa [← hyx, map_mul, f.apply_symm_apply] using congrArg f hy,
        fun hx ↦ ⟨f.symm x, f.injective (by
          rw [map_mul, f.apply_symm_apply, f.apply_symm_apply, hx, map_zero]),
          f.apply_symm_apply x⟩⟩
    exact hmap ▸ Ideal.fg_map_ringHom (f : A →+* B) (hA.fg_ker_lsmul (f.symm c))

/-- Ring equivalences preserve and reflect finite conductor rings. -/
theorem RingEquiv.isFiniteConductor_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ring.IsFiniteConductor R ↔ Ring.IsFiniteConductor S :=
  ⟨isFiniteConductor_of_ringEquiv e, isFiniteConductor_of_ringEquiv e.symm⟩

/-! ### 7. Concrete Non-Domain and Domain Separation Witnesses -/

section SeparationWitnesses

/-- `ZMod 4` is a non-reduced arithmetical, Gaussian, Prüfer, finite conductor, and total ring of
quotients of infinite weak global dimension. -/
theorem Ring.isArithmetical_and_isTotalRingOfQuotients_zmod_four :
    Ring.IsArithmetical (ZMod 4) ∧ Ring.IsGaussian (ZMod 4) ∧ Ring.IsPrufer (ZMod 4) ∧
      Ring.IsFiniteConductor (ZMod 4) ∧ Ring.IsTotalRingOfQuotients (ZMod 4) ∧
      ¬ IsReduced (ZMod 4) := by
  have hpre : PreValuationRing (ZMod 4) := ⟨fun a b ↦ by
    have ha : a.val < 4 := ZMod.val_lt a; have hb : b.val < 4 := ZMod.val_lt b
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
    interval_cases a.val <;> interval_cases b.val <;> first
      | exact ⟨0, .inl (by decide)⟩ | exact ⟨0, .inr (by decide)⟩ | exact ⟨1, .inl (by decide)⟩
      | exact ⟨2, .inl (by decide)⟩ | exact ⟨2, .inr (by decide)⟩ | exact ⟨3, .inl (by decide)⟩⟩
  have harith : Ring.IsArithmetical (ZMod 4) := Ring.isArithmetical_of_preValuationRing
  have hgauss : Ring.IsGaussian (ZMod 4) := harith.toIsGaussian
  have hpruf : Ring.IsPrufer (ZMod 4) := hgauss.toIsPrufer
  have htot : Ring.IsTotalRingOfQuotients (ZMod 4) := ⟨fun r hr ↦ by
    have hr4 : r.val < 4 := ZMod.val_lt r
    rw [← ZMod.natCast_zmod_val r] at hr ⊢
    interval_cases r.val
    · exfalso; exact absurd (hr.1 1 (by decide)) (by decide)
    · exact isUnit_one
    · exfalso; exact absurd (hr.1 2 (by decide)) (by decide)
    · exact ⟨⟨3, 3, by decide, by decide⟩, rfl⟩⟩
  exact ⟨harith, hgauss, hpruf, inferInstance, htot, ZMod.isGaussian_four_and_not_isReduced.2⟩

/-- The ring of integers `ℤ` is arithmetical, Gaussian, Prüfer, and finite conductor, but is not a
total ring of quotients. -/
theorem Ring.isArithmetical_and_not_isTotalRingOfQuotients_int :
    Ring.IsArithmetical ℤ ∧ Ring.IsGaussian ℤ ∧ Ring.IsPrufer ℤ ∧ Ring.IsFiniteConductor ℤ ∧
      ¬ Ring.IsTotalRingOfQuotients ℤ := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun htot ↦ ?_⟩
  obtain ⟨u, hu⟩ : IsUnit (2 : ℤ) :=
    htot.isUnit_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (by decide))
  have h1 : (u : ℤ) * ↑u⁻¹ = 1 := u.mul_inv
  rw [hu] at h1; omega

/-- The polynomial ring `ℤ[X]` is a Noetherian finite conductor domain that is neither Prüfer nor
arithmetical. -/
theorem Polynomial.not_isPrufer_int :
    Ring.IsFiniteConductor ℤ[X] ∧ ¬ Ring.IsPrufer ℤ[X] ∧ ¬ Ring.IsArithmetical ℤ[X] := by
  have hnp : ¬ Ring.IsPrufer ℤ[X] := by
    rw [Ring.isPrufer_iff_isPruferDomain]; exact Polynomial.not_isPruferDomain_int
  have hna : ¬ Ring.IsArithmetical ℤ[X] :=
    fun ha ↦ hnp (@Ring.IsGaussian.toIsPrufer _ _ (@Ring.IsArithmetical.toIsGaussian _ _ ha))
  exact ⟨inferInstance, hnp, hna⟩

end SeparationWitnesses
