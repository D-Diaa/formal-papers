module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv

import PaperLib.NumberTheory.ModularityLifting.IwasawaAlgebraBridges
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.ClassGroup.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Basic
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Relation

/-!
# Stickelberger's Theorem and Herbrand's Direction for $\mathbb{Q}(\zeta_p)$

This module proves Herbrand's direction of the Herbrand–Ribet theorem under standard Lean axioms
using
`TauCeti`'s Stickelberger factorization (`Ideal.span_stickelbergerPhi_of_isMaximal`) together with
the Jacobi-sum telescoping identity (`gaussSum_pow_eq_prod_jacobiSum_aux`) and Faulhaber's formula
(`sum_range_pow`).

## Main declarations

- `Iwasawa.classGroup_stickelberger_annihilate`: for a prime $p$ and $1 \le c < p$, the
  Stickelberger element $\sum_{\tau} \lfloor c \cdot a(\tau) / p \rfloor \tau^{-1}$ annihilates
  $\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_p)})$.
- `Iwasawa.herbrand_direction_classGroup`: if $\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_p)})[p]$
  contains a nontrivial element on which $\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ acts by
  $\omega_p^{1 - k}$ (for prime $p \ge 5$ and even $k$ with $2 \le k \le p - 3$), then
  $(p : \mathbb{Z}) \mid (\mathrm{bernoulli}\ k).\mathrm{num}$.
-/

public section

namespace Iwasawa

open NumberField UniqueFactorizationMonoid IsCyclotomicExtension.Rat
open scoped Pointwise nonZeroDivisors

/-! ### 1. Unique $n$-th Roots of Ideals in a Dedekind Domain -/

private lemma ideal_eq_of_pow_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} {n : ℕ} (hn : n ≠ 0) (h : I ^ n = J ^ n) : I = J := by
  classical
  by_cases hI : I = 0
  · subst hI
    rw [zero_pow hn] at h
    by_contra hJne
    exact pow_ne_zero n (Ne.symm hJne) h.symm
  by_cases hJ : J = 0
  · subst hJ
    rw [zero_pow hn] at h
    exact absurd h (pow_ne_zero n hI)
  have hnf : normalizedFactors (I ^ n) = normalizedFactors (J ^ n) := congrArg _ h
  rw [normalizedFactors_pow, normalizedFactors_pow] at hnf
  have hnf' : normalizedFactors I = normalizedFactors J := by
    ext q
    have hc := congrArg (Multiset.count q) hnf
    simp only [Multiset.count_nsmul] at hc
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) hc
  have h1 := Ideal.prod_normalizedFactors_eq_self hI
  have h2 := Ideal.prod_normalizedFactors_eq_self hJ
  rw [← h1, ← h2, hnf']

/-! ### 2. Jacobi-Sum $p$-th Root of Stickelberger's Relation -/

section StickelbergerAnnihilation

variable {p : ℕ} [hp : Fact p.Prime]

private lemma ringEquiv_mapRingEquiv_eq_mulSemiringAction (K : Type*) [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) :
    (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 K →+* 𝓞 K) =
      MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ := by
  ext x
  rfl

private lemma classGroupEquiv_mk0_eq_pointwise_smul (K : Type*) [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰) :
    RingEquiv.classGroupEquiv σ.toRingEquiv (ClassGroup.mk0 I) =
      ClassGroup.mk0 ⟨σ • I.1,
        mem_nonZeroDivisors_iff_ne_zero.mpr <| by
          rw [Ideal.zero_eq_bot, Ideal.pointwise_smul_def,
            ← ringEquiv_mapRingEquiv_eq_mulSemiringAction]
          exact (Ideal.map_eq_bot_iff_of_injective
            (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.2)⟩ := by
  rw [RingEquiv.classGroupEquiv_mk0]
  refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
  change Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 K →+* 𝓞 K) I.1 =
    σ • I.1
  rw [Ideal.pointwise_smul_def, ← ringEquiv_mapRingEquiv_eq_mulSemiringAction]

private lemma stickelbergerPhi_pow_eq_smul_mul_jacobiProd
    (P : Ideal (𝓞 (CyclotomicField p ℚ))) [P.IsMaximal]
    (hP : (Ideal.absNorm P).Coprime p) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    let K := CyclotomicField p ℚ
    have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
    let hc_cop : c.Coprime p :=
      (Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hcp) |>.symm
    let σc : Gal(K/ℚ) := (galEquivZMod p K).symm (ZMod.unitOfCoprime c hc_cop)
    ∃ γ : 𝓞 K,
      Ideal.stickelbergerPhi P p ^ c = (σc • Ideal.stickelbergerPhi P p) * γ ^ p := by
  intro K hcyc hc_cop σc
  let _ := Ideal.Quotient.field P
  let _ := Fintype.ofFinite (𝓞 K ⧸ P)
  have hm : 2 ≤ p := hp.out.two_le
  set χ₀ : MulChar (𝓞 K ⧸ P) (𝓞 K) := (Ideal.powerResidueSymbol P p)⁻¹
  refine ⟨∏ j ∈ Finset.Ico 1 c, jacobiSum χ₀ (χ₀ ^ j), ?_⟩
  let f : 𝓞 K →+* ℂ :=
    (Classical.arbitrary (K →+* ℂ)).comp (algebraMap (𝓞 K) K)
  have hf : Function.Injective f :=
    (Classical.arbitrary (K →+* ℂ)).injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (𝓞 K ⧸ P)
  set ψ := AddChar.FiniteField.primitiveChar_to_Complex (𝓞 K ⧸ P)
  have h1 := Ideal.stickelbergerPhi_prime P hP hm hf hψ
  let τc : 𝓞 K ≃+* 𝓞 K := MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) σc
  have hτc : ∀ ζ : 𝓞 K, ζ ^ p = 1 → τc ζ = ζ ^ c := by
    intro ζ hζ
    rw [MulSemiringAction.toRingEquiv_apply_apply, galEquivZMod_smul_of_pow_eq p K σc hζ]
    simp only [σc, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt hcp]
  have h2 := Ideal.apply_stickelbergerPhi_eq_gaussSum_pow P hP hm τc hτc hf hψ
  set χ : MulChar (𝓞 K ⧸ P) ℂ := χ₀.ringHomComp f
  have hχ : orderOf χ = p := by
    have hord_eq : orderOf χ = orderOf χ₀ := by
      rw [orderOf_eq_orderOf_iff]
      intro n
      have hcomp : χ ^ n = (χ₀ ^ n).ringHomComp f := by
        dsimp only [χ]
        rw [MulChar.ringHomComp_pow]
      constructor <;> intro h <;> refine MulChar.ext fun a ↦ ?_
      · have ha := congrArg (fun φ : MulChar (𝓞 K ⧸ P) ℂ ↦ φ (a : 𝓞 K ⧸ P)) (hcomp.symm.trans h)
        rw [MulChar.ringHomComp_apply, MulChar.one_apply a.isUnit, ← map_one f] at ha
        rw [MulChar.one_apply a.isUnit]
        exact hf ha
      · rw [hcomp, MulChar.ringHomComp_apply, h, MulChar.one_apply a.isUnit,
          MulChar.one_apply a.isUnit, map_one]
    rw [hord_eq, orderOf_inv, Ideal.orderOf_powerResidueSymbol hP]
  have haux := gaussSum_pow_eq_prod_jacobiSum_aux χ ψ (n := c) (by omega) (by omega)
  have hpow := congrArg (· ^ p) haux
  rw [← pow_mul, mul_comm c p, pow_mul, mul_pow, ← h1] at hpow
  rw [← MulChar.ringHomComp_pow] at h2
  have hjac : f (∏ j ∈ Finset.Ico 1 c, jacobiSum χ₀ (χ₀ ^ j)) =
      ∏ j ∈ Finset.Ico 1 c, jacobiSum χ (χ ^ j) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [χ]
    rw [MulChar.ringHomComp_pow, ← jacobiSum_ringHomComp]
  apply hf
  rw [map_pow, map_mul, map_pow, hjac]
  have hσc_eq : σc • Ideal.stickelbergerPhi P p = τc (Ideal.stickelbergerPhi P p) := rfl
  rw [hσc_eq, h2]
  exact hpow

private lemma ideal_eq_span_zeta_sub_one_of_not_coprime
    (P : Ideal (𝓞 (CyclotomicField p ℚ))) [P.IsMaximal]
    (hP : ¬ (Ideal.absNorm P).Coprime p) :
    ∃ x : 𝓞 (CyclotomicField p ℚ), P = Ideal.span {x} := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  refine ⟨hζ.toInteger - 1, ?_⟩
  have hp_dvd : p ∣ Ideal.absNorm P := by
    by_contra hndvd
    exact hP ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hndvd).symm
  obtain ⟨q, hq, hPq⟩ : ∃ q : ℕ, q.Prime ∧ P.LiesOver (Ideal.span {(q : ℤ)}) :=
    ⟨Ideal.absNorm (P.under ℤ), Nat.absNorm_under_prime P, inferInstance⟩
  have _ : Fact q.Prime := ⟨hq⟩
  have hNq : q ^ P.inertiaDeg ℤ = Ideal.absNorm P := Ideal.pow_inertiaDeg q P
  rw [← hNq] at hp_dvd
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp (hp.out.dvd_of_dvd_pow hp_dvd)
  subst hqp
  have hpP : (p : 𝓞 K) ∈ P := by
    simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.mem_span_singleton_self _)
  have hassoc : Associated ((hζ.toInteger - 1) ^ (p - 1)) (p : 𝓞 K) :=
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ
  have hpowP : (hζ.toInteger - 1) ^ (p - 1) ∈ P := by
    obtain ⟨u, hu⟩ := hassoc.symm
    have hmul : (p : 𝓞 K) * (u : 𝓞 K) ∈ P := P.mul_mem_right _ hpP
    rwa [hu] at hmul
  have hmem : hζ.toInteger - 1 ∈ P := ‹P.IsMaximal›.isPrime.mem_of_pow_mem (p - 1) hpowP
  have hspan_le : Ideal.span {hζ.toInteger - 1} ≤ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr hmem
  have hprime : Prime (hζ.toInteger - 1) := hζ.zeta_sub_one_prime'
  have hspan_prime : (Ideal.span {hζ.toInteger - 1}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have hspan_max : (Ideal.span {hζ.toInteger - 1}).IsMaximal :=
    hspan_prime.isMaximal (mt Ideal.span_singleton_eq_bot.mp hprime.ne_zero)
  exact (hspan_max.eq_of_le (‹P.IsMaximal›.ne_top) hspan_le).symm

private lemma span_jacobiProd_eq_stickelberger_quot
    (P : Ideal (𝓞 (CyclotomicField p ℚ))) [P.IsMaximal]
    (hP : (Ideal.absNorm P).Coprime p) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    let K := CyclotomicField p ℚ
    have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
    ∃ γ : 𝓞 K,
      Ideal.span {γ} =
        ∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val / p) := by
  intro K hcyc
  have hm : 2 ≤ p := hp.out.two_le
  have hc_cop : c.Coprime p :=
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hcp)).symm
  set σc : Gal(K/ℚ) := (galEquivZMod p K).symm (ZMod.unitOfCoprime c hc_cop)
  obtain ⟨γ, hγ⟩ := stickelbergerPhi_pow_eq_smul_mul_jacobiProd P hP hc1 hcp
  refine ⟨γ, ?_⟩
  have hspan_eq : Ideal.span {Ideal.stickelbergerPhi P p ^ c} =
      Ideal.span {(σc • Ideal.stickelbergerPhi P p) * γ ^ p} := congrArg (fun x ↦ Ideal.span {x}) hγ
  rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_pow] at hspan_eq
  have hΦ : Ideal.span {Ideal.stickelbergerPhi P p} =
      ∏ σ : Gal(K/ℚ), (σ⁻¹ • P) ^ (galEquivZMod p K σ : ZMod p).val :=
    Ideal.span_stickelbergerPhi_of_isMaximal hm P hP
  have hσc_span : Ideal.span {σc • Ideal.stickelbergerPhi P p} =
      σc • Ideal.span {Ideal.stickelbergerPhi P p} := by
    rw [Ideal.smul_closure, Set.smul_set_singleton]
  have hσc_prod : σc • Ideal.span {Ideal.stickelbergerPhi P p} =
      ∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val % p) := by
    have hsmul_pow (I : Ideal (𝓞 K)) (n : ℕ) : σc • I ^ n = (σc • I) ^ n := by
      rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def, Ideal.map_pow]
    rw [hΦ, Finset.smul_prod']
    refine Fintype.prod_equiv (Equiv.mulRight σc⁻¹) _ _ fun σ ↦ ?_
    simp only [Equiv.coe_mulRight, hsmul_pow, mul_inv_rev, inv_inv, mul_smul]
    congr 2
    have hmul : galEquivZMod p K σ =
        galEquivZMod p K (σ * σc⁻¹) * ZMod.unitOfCoprime c hc_cop := by
      rw [map_mul, map_inv, show galEquivZMod p K σc = ZMod.unitOfCoprime c hc_cop from
        MulEquiv.apply_symm_apply _ _]
      group
    rw [hmul, Units.val_mul, ZMod.coe_unitOfCoprime, mul_comm, ZMod.val_mul,
      ZMod.val_natCast, Nat.mod_mul_mod]
  have hlhs_prod : (Ideal.span {Ideal.stickelbergerPhi P p}) ^ c =
      (∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val / p)) ^ p *
        ∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val % p) := by
    rw [hΦ, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm _ c]
    congr 1
    exact (Nat.div_add_mod' (c * (galEquivZMod p K τ : ZMod p).val) p).symm
  rw [hlhs_prod, hσc_span, hσc_prod, mul_comm (∏ τ : Gal(K/ℚ), _)] at hspan_eq
  have hR_ne : (∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val % p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro τ _
    refine pow_ne_zero _ ?_
    have hPne : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField K)
    rw [Ideal.zero_eq_bot, Ideal.pointwise_smul_def, ← ringEquiv_mapRingEquiv_eq_mulSemiringAction]
    exact (Ideal.map_eq_bot_iff_of_injective
      (NumberField.RingOfIntegers.mapRingEquiv τ⁻¹.toRingEquiv).injective).not.mpr hPne
  have hpow_eq : (∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val / p)) ^ p =
      (Ideal.span {γ}) ^ p := mul_right_cancel₀ hR_ne hspan_eq
  exact (ideal_eq_of_pow_eq hp.out.ne_zero hpow_eq).symm

/-- **Stickelberger's annihilation theorem for $\mathbb{Q}(\zeta_p)$**: for every prime $p$ and
every $1 \le c < p$, the Stickelberger element $\sum_\tau \lfloor c a(\tau)/p \rfloor \tau^{-1}$
annihilates the entire ideal class group of $\mathbb{Q}(\zeta_p)$. -/
theorem classGroup_stickelberger_annihilate {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (x : ClassGroup (𝓞 (CyclotomicField p ℚ))) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    ∏ τ : Gal(CyclotomicField p ℚ / ℚ),
      (RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv x) ^
        (c * (galEquivZMod p (CyclotomicField p ℚ) τ : ZMod p).val / p) = 1 := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  rcases I with ⟨I, hI⟩
  suffices h : ∀ (J : Ideal (𝓞 K)) (hJ : J ∈ nonZeroDivisors (Ideal (𝓞 K))),
      ∏ τ : Gal(K/ℚ),
        (RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv (ClassGroup.mk0 ⟨J, hJ⟩)) ^
          (c * (galEquivZMod p K τ : ZMod p).val / p) = 1 from h I hI
  intro J
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro h0
    exact absurd (mem_nonZeroDivisors_iff_ne_zero.mp h0) (by simp)
  | h₂ A hA =>
    intro hA0
    have hAtop : A = ⊤ := Ideal.isUnit_iff.mp hA
    have hmk : ClassGroup.mk0 ⟨A, hA0⟩ = 1 := by
      have : (⟨A, hA0⟩ : (Ideal (𝓞 K))⁰) = 1 := Subtype.ext (hAtop.trans Ideal.one_eq_top.symm)
      rw [this, map_one]
    simp [hmk]
  | h₃ A P hA0 hPprime ih =>
    intro hAP
    have hPne : P ≠ 0 := hPprime.ne_zero
    have hA_mem : A ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_iff_ne_zero.mpr hA0
    have hP_mem : P ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_iff_ne_zero.mpr hPne
    have hmul : (⟨P * A, hAP⟩ : (Ideal (𝓞 K))⁰) = ⟨P, hP_mem⟩ * ⟨A, hA_mem⟩ := rfl
    rw [hmul, map_mul]
    simp only [map_mul, mul_pow, Finset.prod_mul_distrib, ih hA_mem, mul_one]
    have _ : P.IsMaximal := (Ideal.isPrime_of_prime hPprime).isMaximal hPne
    by_cases hPcop : (Ideal.absNorm P).Coprime p
    · obtain ⟨γ, hγ⟩ := span_jacobiProd_eq_stickelberger_quot P hPcop hc1 hcp
      have hγ_ne : γ ≠ 0 := by
        intro h0
        rw [h0, Ideal.span_singleton_zero, ← Ideal.zero_eq_bot] at hγ
        have hR : (∏ τ : Gal(K/ℚ),
            (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val / p)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro τ _
          refine pow_ne_zero _ ?_
          rw [Ideal.zero_eq_bot, Ideal.pointwise_smul_def,
            ← ringEquiv_mapRingEquiv_eq_mulSemiringAction]
          exact (Ideal.map_eq_bot_iff_of_injective
            (NumberField.RingOfIntegers.mapRingEquiv τ⁻¹.toRingEquiv).injective).not.mpr hPne
        exact hR hγ.symm
      have hmk_prod :
          (∏ τ : Gal(K/ℚ),
            (RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv (ClassGroup.mk0 ⟨P, hP_mem⟩)) ^
              (c * (galEquivZMod p K τ : ZMod p).val / p)) =
            ClassGroup.mk0 ⟨Ideal.span {γ},
              mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hγ_ne)⟩ := by
        have hstep (τ : Gal(K/ℚ)) :
            RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv (ClassGroup.mk0 ⟨P, hP_mem⟩) =
              ClassGroup.mk0 ⟨τ⁻¹ • P,
                mem_nonZeroDivisors_iff_ne_zero.mpr <| by
                  rw [Ideal.zero_eq_bot, Ideal.pointwise_smul_def,
                    ← ringEquiv_mapRingEquiv_eq_mulSemiringAction]
                  exact (Ideal.map_eq_bot_iff_of_injective
                    (NumberField.RingOfIntegers.mapRingEquiv τ⁻¹.toRingEquiv).injective).not.mpr
                    hPne⟩ := classGroupEquiv_mk0_eq_pointwise_smul K τ⁻¹ ⟨P, hP_mem⟩
        simp_rw [hstep, ← map_pow, ← map_prod]
        refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
        change (nonZeroDivisors (Ideal (𝓞 K))).subtype _ = Ideal.span {γ}
        rw [map_prod]
        simp only [map_pow, Submonoid.coe_subtype]
        exact hγ.symm
      rw [hmk_prod]
      exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨γ, rfl⟩
    · obtain ⟨y, hy⟩ := ideal_eq_span_zeta_sub_one_of_not_coprime P hPcop
      have hmkP : ClassGroup.mk0 ⟨P, hP_mem⟩ = 1 :=
        (ClassGroup.mk0_eq_one_iff _).mpr ⟨y, hy⟩
      simp [hmkP]

end StickelbergerAnnihilation

/-! ### 3. Elementary Bernoulli Congruence from Stickelberger Annihilation -/

section BernoulliCongruence

variable {p : ℕ} [hp : Fact p.Prime]

private lemma exists_primitive_root_nat (hp5 : 5 ≤ p) {k : ℕ} (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3) :
    ∃ c : ℕ, 1 ≤ c ∧ c < p ∧ (c : ZMod p) ^ k ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  refine ⟨(g : ZMod p).val, ?_, ZMod.val_lt _, ?_⟩
  · have hne0 : (g : ZMod p) ≠ 0 := Units.ne_zero g
    exact Nat.pos_of_ne_zero fun h0 ↦ hne0 ((ZMod.val_eq_zero _).mp h0)
  · rw [ZMod.natCast_zmod_val]
    intro h1
    have hgu : g ^ k = 1 := Units.ext (by simpa using h1)
    have hdvd : p - 1 ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one hgu
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma sum_floor_mul_pow_eq_zero_of_eigenspace {k : ℕ} (hk_ge : 2 ≤ k)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    {x : ClassGroup (𝓞 (CyclotomicField p ℚ))} (hx1 : x ≠ 1) (hxp : x ^ p = 1)
    (heig : have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
              CyclotomicField.isCyclotomicExtension p ℚ
            ∀ σ : Gal(CyclotomicField p ℚ / ℚ),
              RingEquiv.classGroupEquiv σ.toRingEquiv x =
                x ^ ((galEquivZMod p (CyclotomicField p ℚ) σ ^ (1 - (k : ℤ)) :
                  (ZMod p)ˣ) : ZMod p).val) :
    (∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ZMod p) * (a : ZMod p) ^ (k - 1)) = 0 := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have hann := classGroup_stickelberger_annihilate hc1 hcp x
  have hterm (τ : Gal(K/ℚ)) :
      RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv x =
        x ^ ((galEquivZMod p K τ : ZMod p) ^ (k - 1)).val := by
    rw [heig τ⁻¹]
    congr 2
    have hinv : galEquivZMod p K τ⁻¹ ^ (1 - (k : ℤ)) =
        galEquivZMod p K τ ^ (k - 1 : ℕ) := by
      rw [map_inv, inv_zpow, ← zpow_neg, neg_sub]
      have hk1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
      rw [hk1, zpow_natCast]
    rw [hinv, Units.val_pow_eq_pow_val]
  simp_rw [hterm, ← pow_mul] at hann
  rw [Finset.prod_pow_eq_pow_sum] at hann
  have hord : orderOf x = p := orderOf_eq_prime hxp hx1
  have hdvd : p ∣ ∑ τ : Gal(K/ℚ),
      ((galEquivZMod p K τ : ZMod p) ^ (k - 1)).val *
        (c * (galEquivZMod p K τ : ZMod p).val / p) := by
    have hdvd0 := orderOf_dvd_of_pow_eq_one hann
    rw [hord] at hdvd0
    exact hdvd0
  have hmod0 : ((∑ τ : Gal(K/ℚ),
      ((galEquivZMod p K τ : ZMod p) ^ (k - 1)).val *
        (c * (galEquivZMod p K τ : ZMod p).val / p) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hmod0
  simp_rw [ZMod.natCast_zmod_val, mul_comm ((galEquivZMod p K _ : ZMod p) ^ (k - 1))] at hmod0
  have hsum_units : (∑ u : (ZMod p)ˣ,
      ((c * (u : ZMod p).val / p : ℕ) : ZMod p) * (u : ZMod p) ^ (k - 1)) = 0 := by
    rw [← Fintype.sum_equiv (galEquivZMod p K).toEquiv _ _ (fun _ ↦ rfl)]
    exact hmod0
  rw [← hsum_units]
  symm
  refine Finset.sum_nbij (fun u : (ZMod p)ˣ ↦ (u : ZMod p).val) ?_ ?_ ?_ ?_
  · intro u _
    have hu0 : (u : ZMod p) ≠ 0 := Units.ne_zero u
    exact Finset.mem_Ico.mpr
      ⟨Nat.pos_of_ne_zero fun h0 ↦ hu0 ((ZMod.val_eq_zero _).mp h0), ZMod.val_lt _⟩
  · intro u _ v _ huv
    exact Units.ext (ZMod.val_injective p huv)
  · intro a ha
    have ha1 := (Finset.mem_Ico.mp ha).1
    have hap := (Finset.mem_Ico.mp ha).2
    have hcop : a.Coprime p :=
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Nat.not_dvd_of_pos_of_lt ha1 hap)).symm
    refine ⟨ZMod.unitOfCoprime a hcop, Finset.mem_univ _, ?_⟩
    simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hap]
  · intro u _
    simp

private lemma prime_sq_dvd_sum_pow_of_sum_floor_eq_zero {k : ℕ}
    (hk_ge : 2 ≤ k) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (hck : (c : ZMod p) ^ k ≠ 1)
    (hsum : (∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ZMod p) * (a : ZMod p) ^ (k - 1)) = 0) :
    p ^ 2 ∣ ∑ a ∈ Finset.range p, a ^ k := by
  have hrange : ∑ a ∈ Finset.range p, a ^ k = ∑ a ∈ Finset.Ico 1 p, a ^ k := by
    rw [Finset.sum_range_eq_add_Ico _ hp.out.pos, zero_pow (by omega), zero_add]
  rw [hrange]
  -- Expand `(c * a) ^ k = (p * q + r) ^ k` in `ZMod (p ^ 2)` where `(p : ZMod (p ^ 2)) ^ 2 = 0`.
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hterm_zmod (a : ℕ) :
      ((c * a : ℕ) : ZMod (p ^ 2)) ^ k =
        (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ k +
          (k : ZMod (p ^ 2)) * (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (k - 1) *
            ((p * (c * a / p) : ℕ) : ZMod (p ^ 2)) := by
    set r := (c * a) % p
    set q := c * a / p
    have hca : ((c * a : ℕ) : ZMod (p ^ 2)) =
        ((p * q : ℕ) : ZMod (p ^ 2)) + (r : ZMod (p ^ 2)) := by
      rw [← Nat.cast_add, Nat.div_add_mod]
    rw [hca, add_pow, show k + 1 = (k - 1) + 2 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range (k - 1),
        ((p * q : ℕ) : ZMod (p ^ 2)) ^ (x + 2) * (r : ZMod (p ^ 2)) ^ (k - (x + 2)) *
          (k.choose (x + 2) : ZMod (p ^ 2)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Nat.cast_mul, mul_pow, pow_add, hp2_zero, mul_zero, zero_mul, zero_mul, zero_mul]
    rw [htail, zero_add]
    simp only [zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one, pow_one, Nat.choose_one_right]
    ring
  have hsum_zmod :
      ((∑ a ∈ Finset.Ico 1 p, (c * a) ^ k : ℕ) : ZMod (p ^ 2)) =
        ((∑ a ∈ Finset.Ico 1 p, ((c * a) % p) ^ k : ℕ) : ZMod (p ^ 2)) +
        ((∑ a ∈ Finset.Ico 1 p, k * ((c * a) % p) ^ (k - 1) * (p * (c * a / p)) : ℕ) :
          ZMod (p ^ 2)) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simpa [Nat.cast_mul, Nat.cast_pow] using hterm_zmod a
  have hperm : ∑ a ∈ Finset.Ico 1 p, ((c * a) % p) ^ k = ∑ a ∈ Finset.Ico 1 p, a ^ k := by
    have hc_cop : c.Coprime p :=
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Nat.not_dvd_of_pos_of_lt hc1 hcp)).symm
    refine Finset.sum_nbij (fun a ↦ (c * a) % p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro a ha
      have ha1 := (Finset.mem_Ico.mp ha).1
      have hap := (Finset.mem_Ico.mp ha).2
      have hndvd : ¬ p ∣ c * a := fun h ↦ by
        rcases hp.out.dvd_mul.mp h with hc' | ha'
        · exact Nat.not_dvd_of_pos_of_lt hc1 hcp hc'
        · exact Nat.not_dvd_of_pos_of_lt ha1 hap ha'
      exact Finset.mem_Ico.mpr
        ⟨Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0), Nat.mod_lt _ hp.out.pos⟩
    · intro a ha b hb hab
      have hap := (Finset.mem_Ico.mp ha).2
      have hbp := (Finset.mem_Ico.mp hb).2
      have hmod : c * a ≡ c * b [MOD p] := hab
      have hmod' : a ≡ b [MOD p] := Nat.ModEq.cancel_left_of_coprime hc_cop.symm hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hap, Nat.mod_eq_of_lt hbp] at hmod'
      exact hmod'
    · intro b hb
      have hb1 := (Finset.mem_Ico.mp hb).1
      have hbp := (Finset.mem_Ico.mp hb).2
      let u := ZMod.unitOfCoprime c hc_cop
      set a := ((u⁻¹ * (b : ZMod p)) : ZMod p).val
      have ha0 : ((u⁻¹ * (b : ZMod p)) : ZMod p) ≠ 0 := by
        apply mul_ne_zero (Units.ne_zero _)
        intro hb0
        have := (ZMod.natCast_eq_zero_iff b p).mp hb0
        exact Nat.not_dvd_of_pos_of_lt hb1 hbp this
      refine ⟨a, Finset.mem_Ico.mpr
        ⟨Nat.pos_of_ne_zero fun h0 ↦ ha0 ((ZMod.val_eq_zero _).mp h0), ZMod.val_lt _⟩, ?_⟩
      have hca_zmod : ((c * a : ℕ) : ZMod p) = (b : ZMod p) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime c hc_cop]
        change (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) * (b : ZMod p)) = (b : ZMod p)
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      have hca_mod : (c * a) % p = b % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hca_zmod
      rwa [Nat.mod_eq_of_lt hbp] at hca_mod
  have hmid : p ^ 2 ∣ ∑ a ∈ Finset.Ico 1 p, k * ((c * a) % p) ^ (k - 1) * (p * (c * a / p)) := by
    have hfactor : ∑ a ∈ Finset.Ico 1 p, k * ((c * a) % p) ^ (k - 1) * (p * (c * a / p)) =
        p * ∑ a ∈ Finset.Ico 1 p, k * ((c * a) % p) ^ (k - 1) * (c * a / p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hfactor, sq]
    refine mul_dvd_mul_left p ?_
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hcongr : ∑ a ∈ Finset.Ico 1 p,
        (k : ZMod p) * (((c * a) % p : ℕ) : ZMod p) ^ (k - 1) * ((c * a / p : ℕ) : ZMod p) =
        (k : ZMod p) * (c : ZMod p) ^ (k - 1) *
          ∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ZMod p) * (a : ZMod p) ^ (k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hmodz : (((c * a) % p : ℕ) : ZMod p) = (c : ZMod p) * (a : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul]
      rw [hmodz, mul_pow]
      ring
    rw [hcongr, hsum, mul_zero]
  have hmid_zmod :
      ((∑ a ∈ Finset.Ico 1 p, k * ((c * a) % p) ^ (k - 1) * (p * (c * a / p)) : ℕ) :
        ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hmid
  have hlhs : ∑ a ∈ Finset.Ico 1 p, (c * a) ^ k = c ^ k * ∑ a ∈ Finset.Ico 1 p, a ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ mul_pow c a k
  rw [hlhs, hperm, hmid_zmod, add_zero] at hsum_zmod
  have hck_ge : 1 ≤ c ^ k := Nat.one_le_pow k c (by omega)
  have hsub : p ^ 2 ∣ (c ^ k - 1) * ∑ a ∈ Finset.Ico 1 p, a ^ k := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hck_ge, Nat.cast_one, sub_mul,
      one_mul, ← Nat.cast_mul, hsum_zmod, sub_self]
  have hcop_ck : (p ^ 2).Coprime (c ^ k - 1) := by
    refine Nat.Coprime.pow_left 2 ?_
    rw [Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hdvd
    have h0 : ((c ^ k - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hck_ge, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact hck h0
  exact hcop_ck.dvd_of_dvd_mul_left hsub

private lemma norm_bernoulli_le_one_of_lt (hp5 : 5 ≤ p) {i : ℕ} (hi : i < p - 1) :
    ‖(bernoulli i : ℚ_[p])‖ ≤ 1 := by
  have hden : ¬ p ∣ (bernoulli i).den := by
    rcases i with _ | _ | i
    · simp only [bernoulli_zero, Rat.den_ofNat, Nat.dvd_one]
      exact hp.out.ne_one
    · rw [bernoulli_one]; norm_num; intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega
    · rcases Nat.even_or_odd (i + 2) with heven | hodd
      · exact not_dvd_den_bernoulli_of_even_of_not_dvd heven
          (Nat.not_dvd_of_pos_of_lt (by omega) hi)
      · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
        simp only [Rat.den_ofNat, Nat.dvd_one]
        exact hp.out.ne_one
  have hcast : (bernoulli i : ℚ_[p]) =
      ((bernoulli i).num : ℚ_[p]) / ((bernoulli i).den : ℚ_[p]) := by
    exact_mod_cast (Rat.num_div_den (bernoulli i)).symm
  rw [hcast, norm_div]
  have hnum : ‖((bernoulli i).num : ℚ_[p])‖ ≤ 1 := by
    change ‖((bernoulli i).num : ℤ_[p])‖ ≤ 1
    exact PadicInt.norm_le_one _
  have hden_norm : ‖((bernoulli i).den : ℚ_[p])‖ = 1 := by
    change ‖((bernoulli i).den : ℤ_[p])‖ = 1
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd, map_natCast,
      ZMod.natCast_eq_zero_iff]
    exact hden
  rw [hden_norm, div_one]
  exact hnum

private lemma padic_norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    (hf : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _)
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma dvd_bernoulli_num_of_prime_sq_dvd_sum_pow (hp5 : 5 ≤ p) {k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hdvd : p ^ 2 ∣ ∑ a ∈ Finset.range p, a ^ k) :
    (p : ℤ) ∣ (bernoulli k).num := by
  have hndvd : ¬ (p - 1) ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [dvd_bernoulli_num_iff_padicNorm_lt_one hk_even hndvd]
  -- Express `bernoulli k` via Faulhaber's formula.
  have hfaul := sum_range_pow p k
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right, show k + 1 - k = 1 by omega, pow_one]
    at hfaul
  have hk1_ne : (k + 1 : ℚ) ≠ 0 := by positivity
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hbk : bernoulli k = (∑ a ∈ Finset.range p, (a : ℚ) ^ k) / (p : ℚ) -
      ∑ i ∈ Finset.range k,
        bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k - i) / ((k + 1 : ℕ) : ℚ) := by
    have hsplit : (∑ i ∈ Finset.range k,
        bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k + 1 - i) / (k + 1 : ℚ)) / (p : ℚ) =
        ∑ i ∈ Finset.range k,
          bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k - i) / ((k + 1 : ℕ) : ℚ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
      push_cast
      field_simp [hp_ne]
    have hlast : bernoulli k * ((k + 1 : ℕ) : ℚ) * (p : ℚ) / ((k : ℚ) + 1) =
        bernoulli k * (p : ℚ) := by
      push_cast
      field_simp [hk1_ne]
    rw [hlast] at hfaul
    have hdiv := congrArg (· / (p : ℚ)) hfaul
    rw [add_div, mul_div_cancel_right₀ _ hp_ne, hsplit] at hdiv
    linarith
  have hbk_p : (bernoulli k : ℚ_[p]) =
      ((∑ a ∈ Finset.range p, (a : ℚ) ^ k) / (p : ℚ) : ℚ) -
      ∑ i ∈ Finset.range k,
        (bernoulli i : ℚ_[p]) * (((k + 1).choose i : ℕ) : ℚ_[p]) *
          (p : ℚ_[p]) ^ (k - i) / ((k + 1 : ℕ) : ℚ_[p]) := by
    have h := congrArg (Rat.cast (K := ℚ_[p])) hbk
    simpa only [Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast] using h
  rw [hbk_p]
  have hp_norm_lt : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    exact inv_lt_one_of_one_lt₀ hp1
  have hfirst : ‖(((∑ a ∈ Finset.range p, (a : ℚ) ^ k) / (p : ℚ) : ℚ) : ℚ_[p])‖ < 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have hsum_q : (∑ a ∈ Finset.range p, (a : ℚ) ^ k) / (p : ℚ) = (p : ℚ) * (m : ℚ) := by
      have hcast : (∑ a ∈ Finset.range p, (a : ℚ) ^ k) = ((p ^ 2 * m : ℕ) : ℚ) := by
        rw [← hm]; push_cast; rfl
      rw [hcast]
      push_cast
      field_simp [hp_ne]
    rw [hsum_q, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, norm_mul]
    have hm_le : ‖(m : ℚ_[p])‖ ≤ 1 := by
      change ‖(m : ℤ_[p])‖ ≤ 1
      exact PadicInt.norm_le_one _
    calc ‖(p : ℚ_[p])‖ * ‖(m : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left hm_le (norm_nonneg _)
      _ = ‖(p : ℚ_[p])‖ := mul_one _
      _ < 1 := hp_norm_lt
  have hsecond : ‖∑ i ∈ Finset.range k,
      (bernoulli i : ℚ_[p]) * (((k + 1).choose i : ℕ) : ℚ_[p]) *
        (p : ℚ_[p]) ^ (k - i) / ((k + 1 : ℕ) : ℚ_[p])‖ < 1 := by
    refine padic_norm_sum_lt_one (Finset.range k) _ fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [norm_div, norm_mul, norm_mul, norm_pow]
    have hbi : ‖(bernoulli i : ℚ_[p])‖ ≤ 1 := norm_bernoulli_le_one_of_lt hp5 (by omega)
    have hch : ‖(((k + 1).choose i : ℕ) : ℚ_[p])‖ ≤ 1 := by
      change ‖(((k + 1).choose i : ℕ) : ℤ_[p])‖ ≤ 1
      exact PadicInt.norm_le_one _
    have hk1_norm : ‖((k + 1 : ℕ) : ℚ_[p])‖ = 1 := by
      change ‖((k + 1 : ℕ) : ℤ_[p])‖ = 1
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
      rw [PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd, map_natCast,
        ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hpow_lt : ‖(p : ℚ_[p])‖ ^ (k - i) < 1 :=
      pow_lt_one₀ (norm_nonneg _) hp_norm_lt (by omega)
    rw [hk1_norm, div_one]
    calc ‖(bernoulli i : ℚ_[p])‖ * ‖(((k + 1).choose i : ℕ) : ℚ_[p])‖ * ‖(p : ℚ_[p])‖ ^ (k - i)
        ≤ 1 * 1 * ‖(p : ℚ_[p])‖ ^ (k - i) := by gcongr
      _ = ‖(p : ℚ_[p])‖ ^ (k - i) := by ring
      _ < 1 := hpow_lt
  rw [sub_eq_add_neg]
  exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt hfirst (by rwa [norm_neg]))

/-- **Herbrand's Theorem** (class-group form): for prime $p \ge 5$ and even $k$ with
$2 \le k \le p - 3$, if $\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_p)})$ has a nontrivial
$p$-torsion element on which $\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ acts by
$\omega_p^{1 - k}$, then $(p : \mathbb{Z}) \mid (\mathrm{bernoulli}\ k).\mathrm{num}$. -/
theorem herbrand_direction_classGroup (hp5 : 5 ≤ p) {k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hnt : have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
             CyclotomicField.isCyclotomicExtension p ℚ
           ∃ x : ClassGroup (𝓞 (CyclotomicField p ℚ)),
             x ≠ 1 ∧ x ^ p = 1 ∧
             ∀ σ : Gal(CyclotomicField p ℚ / ℚ),
               RingEquiv.classGroupEquiv σ.toRingEquiv x =
                 x ^ ((galEquivZMod p (CyclotomicField p ℚ) σ ^ (1 - (k : ℤ)) :
                   (ZMod p)ˣ) : ZMod p).val) :
    (p : ℤ) ∣ (bernoulli k).num := by
  obtain ⟨c, hc1, hcp, hck⟩ := exists_primitive_root_nat hp5 hk_ge hk_le
  obtain ⟨x, hx1, hxp, heig⟩ := hnt
  have hsum := sum_floor_mul_pow_eq_zero_of_eigenspace hk_ge hc1 hcp hx1 hxp heig
  have hdvd := prime_sq_dvd_sum_pow_of_sum_floor_eq_zero hk_ge hc1 hcp hck hsum
  exact dvd_bernoulli_num_of_prime_sq_dvd_sum_pow hp5 hk_even hk_ge hk_le hdvd

end BernoulliCongruence

end Iwasawa
