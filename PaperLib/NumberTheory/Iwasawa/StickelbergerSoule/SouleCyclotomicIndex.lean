/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.StickelbergerSoule.CircularUnitIwasawa
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.SetTheory.Cardinal.Finite
import PaperLib.NumberTheory.Iwasawa.PoitouTate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Twisted Euler Characteristics and Exact Soulé Cyclotomic Index Descent

This module establishes the finite-length cardinality–length bridge over $\mathbb{Z}_p$,
twisted Euler characteristic and Herbrand comparison formulas at $\tau_\alpha = X - C(\alpha)$
($\|\alpha\|_p < 1$), and exact Soulé cyclotomic index descent from Tate descent short exact
sequences, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.StickelbergerSoule.quotSMulTopSubmoduleImage`,
  `cokerQuotSMulTopSubtypeEquiv`: coinvariant right-exactness equivalence.
* `PaperLib.NumberTheory.StickelbergerSoule.souleCyclotomicSubmodule`,
  `souleQuotientIncl`, `souleQuotientProj`: Soulé cyclotomic submodule and descent sequence.
* `PaperLib.NumberTheory.StickelbergerSoule.quotSMulTopXSubCSelfEquiv`: evaluation isomorphism
  $\mathbb{Z}_p\llbracket X \rrbracket / (X - C(\alpha)) \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$.

## Main results

* `natCard_eq_prime_pow_length_padicInt`, `natCard_quotient_span_padicInt_cast_eq_norm_inv`:
  cardinality–length identity for finite-length $\mathbb{Z}_p$-modules.
* `twisted_natCard_quotSMulTop_cast_eq_padicNorm_inv`,
  `twisted_herbrand_comparison_of_charIdeal_eq`: twisted Euler characteristic and Herbrand formula.
* `souleQuotient_shortExact`, `souleIndex_eq_natCard_H2_mul_torsion`,
  `souleIndex_eq_natCard_H2_of_isPseudoNullFree`,
  `souleIndex_cast_eq_padicNorm_inv_of_isPseudoNullFree`,
  `souleCyclotomicSubmodule_eq_top_of_isUnit_eval`: exact Soulé index descent and regular-prime
  generation corollary.

## References

* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295, doi:10.1007/BF01406843.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245,
  doi:10.1007/BF01456052.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  Math. Wiss. **323**, Springer (2008), ISBN 978-3-540-37888-4, Ch. XI.

## Tags

Iwasawa theory, Soule cyclotomic elements, Tate descent, Herbrand quotient, Euler characteristic
-/

public section

open scoped PowerSeries Pointwise
open PowerSeries

namespace PaperLib.NumberTheory.StickelbergerSoule

/-! ### 1. Short-Exact Cardinality Multiplicativity and $\mathbb{Z}_p$ Cardinality–Length -/

section ShortExactCardinality

/-- Set-theoretic splitting bijection $B \simeq C \times A$ for a short exact sequence
$0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ of additive commutative groups. -/
private noncomputable def equivProdOfShortExact {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {f : A →+ B} {g : B →+ C} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) : B ≃ C × A := by
  let σ : C → B := fun c ↦ Classical.choose (hg c)
  have hσ : ∀ c, g (σ c) = c := fun c ↦ Classical.choose_spec (hg c)
  have hsub : ∀ b : B, ∃ a : A, f a = b - σ (g b) := fun b ↦
    (hfg (b - σ (g b))).mp (by rw [map_sub, hσ, sub_self])
  refine
    { toFun := fun b ↦ (g b, Classical.choose (hsub b))
      invFun := fun ca ↦ σ ca.1 + f ca.2
      left_inv := fun b ↦ by
        simp only [Classical.choose_spec (hsub b), add_sub_cancel]
      right_inv := fun ⟨c, a⟩ ↦ by
        have hg_eq : g (σ c + f a) = c := by
          rw [map_add, hσ, (hfg (f a)).mpr ⟨a, rfl⟩, add_zero]
        refine Prod.ext hg_eq ?_
        apply hf
        rw [Classical.choose_spec (hsub (σ c + f a)), hg_eq, add_sub_cancel_left] }

/-- In a short exact sequence $0 \to A \to B \to C \to 0$ of $R$-modules, $B$ is finite whenever
both $A$ and $C$ are finite. -/
theorem finite_of_shortExact {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Finite A] [Finite C] : Finite B :=
  Finite.of_equiv (C × A)
    (equivProdOfShortExact (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) hf hfg hg).symm

/-- In a short exact sequence $0 \to A \to B \to C \to 0$ of $R$-modules,
$\# B = \# A \cdot \# C$. -/
theorem natCard_eq_mul_of_shortExact {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Nat.card B = Nat.card A * Nat.card C := by
  have e := equivProdOfShortExact (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) hf hfg hg
  rw [Nat.card_congr e, Nat.card_prod, mul_comm]

private theorem exact_subtype_mkQ_submodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) : Function.Exact S.subtype S.mkQ := by
  intro x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

end ShortExactCardinality

section PadicIntCardLength

private theorem padicInt_toZMod_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (PadicInt.toZMod (p := p)) := fun z ↦
  ⟨(z.val : ℤ_[p]), by simp⟩

private theorem ker_padicInt_toZMod (p : ℕ) [Fact p.Prime] :
    RingHom.ker (PadicInt.toZMod (p := p)) = IsLocalRing.maximalIdeal ℤ_[p] := by
  ext x
  rw [RingHom.mem_ker, PadicInt.toZMod_eq_zero_iff_dvd,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff,
    ← PadicInt.norm_lt_one_iff_dvd]
  have hle : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  exact ⟨fun h h1 ↦ (ne_of_lt h) h1, fun h ↦ lt_of_le_of_ne hle h⟩

private theorem finite_and_natCard_of_isSimpleModule_padicInt {p : ℕ} [Fact p.Prime] {S : Type*}
    [AddCommGroup S] [Module ℤ_[p] S] [IsSimpleModule ℤ_[p] S] :
    Finite S ∧ Nat.card S = p := by
  obtain ⟨I, hI_max, ⟨eS⟩⟩ := (isSimpleModule_iff_quot_maximal (R := ℤ_[p]) (M := S)).mp
    inferInstance
  have hI_eq : I = IsLocalRing.maximalIdeal ℤ_[p] := IsLocalRing.eq_maximalIdeal hI_max
  subst hI_eq
  let eZMod : (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) ≃+* ZMod p :=
    (Ideal.quotEquivOfEq (ker_padicInt_toZMod p).symm).trans
      (RingHom.quotientKerEquivOfSurjective (padicInt_toZMod_surjective p))
  let e : S ≃ ZMod p := eS.toEquiv.trans eZMod.toEquiv
  exact ⟨Finite.of_equiv (ZMod p) e.symm, by rw [Nat.card_congr e, Nat.card_zmod]⟩

private theorem exists_simple_submodule_of_length_eq_succ {R : Type*} [Ring R] {N : Type*}
    [AddCommGroup N] [Module R N] {n : ℕ} (h : Module.length R N = (n + 1 : ℕ)) :
    ∃ S : Submodule R N, IsSimpleModule R S ∧ Module.length R (N ⧸ S) = (n : ℕ) := by
  have hfin : Module.length R N ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top _
  have hfl : IsFiniteLength R N := Module.length_ne_top_iff.mp hfin
  have hArt : IsArtinian R N := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2
  have hne_bot : (⊤ : Submodule R N) ≠ ⊥ := by
    intro htb
    have hsub : Subsingleton N :=
      ⟨fun x y ↦ sub_eq_zero.mp ((Submodule.mem_bot R).mp (htb ▸ Submodule.mem_top))⟩
    have h0 : Module.length R N = 0 := Module.length_eq_zero_iff.mpr hsub
    rw [h0] at h
    exact (Nat.succ_ne_zero n) (ENat.natCast_inj.mp h.symm)
  obtain ⟨S, hS_ne, hS_min⟩ :=
    hArt.has_min {T : Submodule R N | T ≠ ⊥} ⟨⊤, hne_bot⟩
  have hS_atom : IsAtom S := ⟨hS_ne, fun T hTS ↦ by
    by_contra hT
    exact hS_min T hT hTS⟩
  have hS_simple : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS_atom
  have hS_len : Module.length R S = 1 := Module.length_eq_one_iff.mpr hS_simple
  have hadd : Module.length R N = Module.length R S + Module.length R (N ⧸ S) :=
    Module.length_eq_add_of_exact S.subtype S.mkQ S.injective_subtype
      (Submodule.mkQ_surjective S) (exact_subtype_mkQ_submodule S)
  rw [h, hS_len] at hadd
  have hQ_ne_top : Module.length R (N ⧸ S) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hadd
    exact ENat.natCast_ne_top (n + 1) hadd
  have hQ_eq : Module.length R (N ⧸ S) = (n : ℕ) := by
    rw [← ENat.natCast_toNat hQ_ne_top] at hadd ⊢
    have hcast : ((n + 1 : ℕ) : ℕ∞) = ((1 + (Module.length R (N ⧸ S)).toNat : ℕ) : ℕ∞) := by
      simpa [Nat.cast_add] using hadd
    have hnat : n + 1 = 1 + (Module.length R (N ⧸ S)).toNat := ENat.natCast_inj.mp hcast
    congr 1; omega
  exact ⟨S, hS_simple, hQ_eq⟩

private theorem finite_and_natCard_of_length_eq_nat_padicInt {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) (N : Type*) [AddCommGroup N] [Module ℤ_[p] N],
      Module.length ℤ_[p] N = (n : ℕ) → Finite N ∧ Nat.card N = p ^ n
  | 0, N, _, _, hlen => by
    have hsub : Subsingleton N := (Module.length_eq_zero_iff (R := ℤ_[p]) (M := N)).mp hlen
    exact ⟨Finite.of_subsingleton, by rw [pow_zero, Nat.card_unique]⟩
  | n + 1, N, _, _, hlen => by
    obtain ⟨S, hS_simple, hQ_len⟩ := exists_simple_submodule_of_length_eq_succ hlen
    have ⟨hS_fin, hS_card⟩ := finite_and_natCard_of_isSimpleModule_padicInt (p := p) (S := S)
    have ⟨hQ_fin, hQ_card⟩ :=
      finite_and_natCard_of_length_eq_nat_padicInt n (N ⧸ S) hQ_len
    refine ⟨finite_of_shortExact S.injective_subtype (exact_subtype_mkQ_submodule S)
      (Submodule.mkQ_surjective S), ?_⟩
    rw [natCard_eq_mul_of_shortExact S.injective_subtype (exact_subtype_mkQ_submodule S)
      (Submodule.mkQ_surjective S), hS_card, hQ_card, pow_succ']

/-- Every $\mathbb{Z}_p$-module of finite length is finite. -/
theorem finite_of_length_ne_top_padicInt {p : ℕ} [Fact p.Prime] {N : Type*}
    [AddCommGroup N] [Module ℤ_[p] N] (hfin : Module.length ℤ_[p] N ≠ ⊤) : Finite N := by
  have hlen : Module.length ℤ_[p] N = ((Module.length ℤ_[p] N).toNat : ℕ) :=
    (ENat.natCast_toNat hfin).symm
  exact (finite_and_natCard_of_length_eq_nat_padicInt _ N hlen).1

/-- **Cardinality–length identity for finite-length $\mathbb{Z}_p$-modules**:
$\# N = p^{\mathrm{length}_{\mathbb{Z}_p}(N)}$. -/
theorem natCard_eq_prime_pow_length_padicInt {p : ℕ} [Fact p.Prime] {N : Type*}
    [AddCommGroup N] [Module ℤ_[p] N] (hfin : Module.length ℤ_[p] N ≠ ⊤) :
    Nat.card N = p ^ (Module.length ℤ_[p] N).toNat := by
  have hlen : Module.length ℤ_[p] N = ((Module.length ℤ_[p] N).toNat : ℕ) :=
    (ENat.natCast_toNat hfin).symm
  exact (finite_and_natCard_of_length_eq_nat_padicInt _ N hlen).2

private theorem natCard_quotient_span_p_pow {p : ℕ} [hp : Fact p.Prime] :
    ∀ n : ℕ, Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) = p ^ n
  | 0 => by
    rw [pow_zero, pow_zero, Ideal.span_singleton_one]
    exact Nat.card_unique
  | n + 1 => by
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hpn0 : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n hp0
    let f : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) →ₗ[ℤ_[p]]
        (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ (n + 1)}) :=
      Submodule.mapQ (Ideal.span {(p : ℤ_[p])}) (Ideal.span {(p : ℤ_[p]) ^ (n + 1)})
        (((p : ℤ_[p]) ^ n) • LinearMap.id) <| by
          rintro x hx
          rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
          exact Ideal.mem_span_singleton.mpr ⟨r, by rw [pow_succ]; ring⟩
    let g : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ (n + 1)}) →ₗ[ℤ_[p]]
        (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) :=
      Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr ⟨(p : ℤ_[p]), by rw [pow_succ]⟩)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp
        ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hq))
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hs
      refine (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr ⟨s, ?_⟩)
      exact mul_left_cancel₀ hpn0 (by rw [pow_succ] at hs; linear_combination hs)
    have hg : Function.Surjective g := fun q ↦
      let ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ q; ⟨Submodule.Quotient.mk r, hr⟩
    have hfg : Function.Exact f g := fun q ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk r = (0 : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) ↔
        ∃ q₀, f q₀ = Submodule.Quotient.mk r
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      refine ⟨fun ⟨s, hs⟩ ↦ ⟨Submodule.Quotient.mk s, by
        change Submodule.Quotient.mk ((p : ℤ_[p]) ^ n * s) = Submodule.Quotient.mk r
        rw [hs]⟩, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hq₀)
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at ht
      exact ⟨s - (p : ℤ_[p]) * t, by rw [pow_succ] at ht; linear_combination -ht⟩
    have hmax : Ideal.span {(p : ℤ_[p])} = IsLocalRing.maximalIdeal ℤ_[p] := by
      ext x
      rw [Ideal.mem_span_singleton, ← PadicInt.toZMod_eq_zero_iff_dvd, ← RingHom.mem_ker,
        ker_padicInt_toZMod]
    let eMax : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) ≃+* ZMod p :=
      (Ideal.quotEquivOfEq hmax).trans
        ((Ideal.quotEquivOfEq (ker_padicInt_toZMod p).symm).trans
          (RingHom.quotientKerEquivOfSurjective (padicInt_toZMod_surjective p)))
    rw [natCard_eq_mul_of_shortExact hf hfg hg, Nat.card_congr eMax.toEquiv, Nat.card_zmod,
      natCard_quotient_span_p_pow n, pow_succ']

/-- For every nonzero $a \in \mathbb{Z}_p$, $\#(\mathbb{Z}_p / (a)) = p^{v_p(a)}$. -/
theorem natCard_quotient_span_padicInt {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : a ≠ 0) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {a}) =
      p ^ (IsDiscreteValuationRing.addVal ℤ_[p] a).toNat := by
  have haddVal : IsDiscreteValuationRing.addVal ℤ_[p] a = (a.valuation : ℕ∞) := by
    conv_lhs => rw [PadicInt.unitCoeff_spec ha]
    rw [AddValuation.map_mul, AddValuation.map_pow,
      IsDiscreteValuationRing.addVal_eq_zero_of_unit (PadicInt.unitCoeff ha),
      IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := p)),
      zero_add, nsmul_one]
  have hspan : Ideal.span {a} = Ideal.span {(p : ℤ_[p]) ^ a.valuation} := by
    conv_lhs => rw [PadicInt.unitCoeff_spec ha]
    exact Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff ha).isUnit _
  rw [haddVal, ENat.toNat_natCast, hspan]
  exact natCard_quotient_span_p_pow a.valuation

/-- Real-valued norm–cardinality identity for cyclic quotients of $\mathbb{Z}_p$:
$\#(\mathbb{Z}_p / (a)) = \|a\|_p^{-1}$ for every nonzero $a \in \mathbb{Z}_p$. -/
theorem natCard_quotient_span_padicInt_cast_eq_norm_inv {p : ℕ} [Fact p.Prime] {a : ℤ_[p]}
    (ha : a ≠ 0) :
    (Nat.card (ℤ_[p] ⧸ Ideal.span {a}) : ℝ) = ‖(a : ℚ_[p])‖⁻¹ := by
  rw [natCard_quotient_span_padicInt ha, Nat.cast_pow, padicNorm_inv_eq_prime_pow_addVal ha]

end PadicIntCardLength

/-! ### 2. Twisted Euler Characteristic and Herbrand Comparison at $X - C(\alpha)$ -/

section TwistedEulerChar

variable {p : ℕ} [hp : Fact p.Prime]

private lemma norm_neg_lt_one {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) :
    ‖((-α : ℤ_[p]) : ℚ_[p])‖ < 1 := by
  simpa [PadicInt.coe_neg] using hα

private lemma span_comap_padicShiftEquiv_neg {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1)
    (f : ℤ_[p]⟦X⟧) :
    (Ideal.span {f}).comap
        (padicShiftEquiv (-α) (norm_neg_lt_one hα) : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧) =
      Ideal.span {padicShiftEquiv α hα f} := by
  ext x
  change padicShiftEquiv (-α) (norm_neg_lt_one hα) x ∈ Ideal.span {f} ↔
    x ∈ Ideal.span {padicShiftEquiv α hα f}
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  let σ := padicShiftEquiv (-α) (norm_neg_lt_one hα)
  have hσ_symm : σ.symm = padicShiftEquiv α hα := by
    ext g
    simp only [σ, padicShiftEquiv_symm, neg_neg]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨padicShiftEquiv α hα q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨σ q, ?_⟩⟩
  · have h1 := congrArg (padicShiftEquiv α hα) hq
    rw [padicShiftEquiv_neg_apply α hα (norm_neg_lt_one hα) x, map_mul] at h1
    exact h1
  · have h1 := congrArg σ hq
    have hσf : σ (padicShiftEquiv α hα f) = f := by
      rw [← hσ_symm, AlgEquiv.apply_symm_apply]
    simpa only [map_mul, hσf] using h1

private noncomputable def shiftedTorsionByEquiv {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) :
    ShiftedIwasawaModule (-α) (norm_neg_lt_one hα)
        (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) ≃ₗ[ℤ_[p]⟦X⟧]
      Submodule.torsionBy ℤ_[p]⟦X⟧
        (ShiftedIwasawaModule (-α) (norm_neg_lt_one hα) M) (PowerSeries.X : ℤ_[p]⟦X⟧) where
  toFun x := ⟨toShift (-α) (norm_neg_lt_one hα) x.ofShift.1, by
    rw [Submodule.mem_torsionBy_iff]
    refine ShiftedIwasawaModule.ext ?_
    rw [ofShift_smul, ofShift_toShift, padicShiftEquiv_X, map_neg, ← sub_eq_add_neg, ofShift_zero]
    exact (Submodule.mem_torsionBy_iff _ _).mp x.ofShift.2⟩
  invFun y := toShift (-α) (norm_neg_lt_one hα) ⟨y.1.ofShift, by
    rw [Submodule.mem_torsionBy_iff]
    have hy := congrArg ShiftedIwasawaModule.ofShift ((Submodule.mem_torsionBy_iff _ _).mp y.2)
    rw [ofShift_smul, padicShiftEquiv_X, map_neg, ← sub_eq_add_neg, ofShift_zero] at hy
    exact hy⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp [← map_add]; rfl
  map_smul' r x := by ext; simp

/-- **Pseudo-nullity of $(X - C(\alpha))$-torsion** when $\mathrm{char}(M) = (f)$ and
$f(\alpha) \neq 0$ ($\|\alpha\|_p < 1$). -/
theorem isPseudoNull_torsionBy_X_sub_C {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [Module.Finite ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧
      (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) := by
  have hα' := norm_neg_lt_one hα
  have hM' : Module.IsTorsion ℤ_[p]⟦X⟧ (ShiftedIwasawaModule (-α) hα' M) :=
    (isTorsion_shifted_iff (-α) hα' M).mpr hM
  have hchar' : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (ShiftedIwasawaModule (-α) hα' M) =
      Ideal.span {padicShiftEquiv α hα f} := by
    rw [charIdeal_shifted, hchar, span_comap_padicShiftEquiv_neg hα f]
  have hg0 : (padicShiftEquiv α hα f).constantCoeff ≠ 0 := by
    rwa [constantCoeff_padicShiftEquiv]
  have hpn' := Iwasawa.isPseudoNull_torsionBy_X_of_charIdeal_eq_span hM' hchar' hg0
  have hpn_shift : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧
      (ShiftedIwasawaModule (-α) hα'
        (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α))) :=
    hpn'.of_surjective (shiftedTorsionByEquiv α hα).symm.toLinearMap
      (shiftedTorsionByEquiv α hα).symm.surjective
  exact (isPseudoNull_shifted_iff (-α) hα' _).mp hpn_shift

/-- For a pseudo-null-free torsion $\mathbb{Z}_p\llbracket X \rrbracket$-module $M$ with
$\mathrm{char}(M) = (f)$ and $f(\alpha) \neq 0$, the $(X - C(\alpha))$-torsion vanishes. -/
theorem subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    Subsingleton (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) :=
  TauCeti.Iwasawa.subsingleton_of_isPseudoNull_of_isPseudoNullFree
    (isPseudoNull_torsionBy_X_sub_C hM hchar hα hfα)

/-- **`ℕ∞`-valued twisted Euler characteristic formula at $X - C(\alpha)$**:
$\mathrm{length}_{\mathbb{Z}_p}(M / (X - C(\alpha)) M) =
\mathrm{length}_{\mathbb{Z}_p}(M[X - C(\alpha)]) + v_p(f(\alpha))$, with both lengths finite. -/
theorem twisted_eulerChar_length_enat_eq_addVal_eval {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    Module.length ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) =
        Module.length ℤ_[p] (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) +
          IsDiscreteValuationRing.addVal ℤ_[p] (Iwasawa.evalPadicPowerSeries f α) ∧
      Module.length ℤ_[p] (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) ≠ ⊤ ∧
      Module.length ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ≠ ⊤ := by
  have hα' := norm_neg_lt_one hα
  have hM' : Module.IsTorsion ℤ_[p]⟦X⟧ (ShiftedIwasawaModule (-α) hα' M) :=
    (isTorsion_shifted_iff (-α) hα' M).mpr hM
  have hchar' : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (ShiftedIwasawaModule (-α) hα' M) =
      Ideal.span {padicShiftEquiv α hα f} := by
    rw [charIdeal_shifted, hchar, span_comap_padicShiftEquiv_neg hα f]
  have hg0 : (padicShiftEquiv α hα f).constantCoeff ≠ 0 := by
    rwa [constantCoeff_padicShiftEquiv]
  obtain ⟨heq, htors_fin, hquot_fin⟩ :=
    Iwasawa.eulerChar_length_enat_eq_addVal_constantCoeff hM' hchar' hg0
  rw [constantCoeff_padicShiftEquiv] at heq
  have hq_len : Module.length ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) =
      Module.length ℤ_[p] (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧)
        (ShiftedIwasawaModule (-α) hα' M)) :=
    (quotSMulTopXShiftedEquiv α M hα').symm.length_eq
  have ht_len : Module.length ℤ_[p]
        (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) =
      Module.length ℤ_[p] (Submodule.torsionBy ℤ_[p]⟦X⟧
        (ShiftedIwasawaModule (-α) hα' M) (PowerSeries.X : ℤ_[p]⟦X⟧)) :=
    (torsionByXShiftedEquiv α M hα').symm.length_eq
  rw [hq_len, ht_len]
  exact ⟨heq, htors_fin, hquot_fin⟩

/-- Both $(X - C(\alpha))$-torsion and $(X - C(\alpha))$-coinvariants are finite when
$f(\alpha) \neq 0$. -/
theorem twisted_finite_torsionBy_and_quotSMulTop {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) ∧
      Finite (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) := by
  obtain ⟨-, htors_fin, hquot_fin⟩ :=
    twisted_eulerChar_length_enat_eq_addVal_eval hM hchar hα hfα
  exact ⟨finite_of_length_ne_top_padicInt htors_fin, finite_of_length_ne_top_padicInt hquot_fin⟩

/-- **Twisted cardinality Euler characteristic formula**:
$\#(M / (X - C(\alpha)) M) = \# M[X - C(\alpha)] \cdot p^{v_p(f(\alpha))}$. -/
theorem twisted_natCard_quotSMulTop_eq_mul_prime_pow {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    Nat.card (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) =
      Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) *
        p ^ (IsDiscreteValuationRing.addVal ℤ_[p] (Iwasawa.evalPadicPowerSeries f α)).toNat := by
  obtain ⟨heq, htors_fin, hquot_fin⟩ :=
    twisted_eulerChar_length_enat_eq_addVal_eval hM hchar hα hfα
  rw [natCard_eq_prime_pow_length_padicInt hquot_fin,
    natCard_eq_prime_pow_length_padicInt htors_fin, heq,
    ENat.toNat_add htors_fin (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hfα), pow_add]

/-- **Real-valued twisted cardinality Euler characteristic formula**:
$\#(M / (X - C(\alpha)) M) = \# M[X - C(\alpha)] \cdot \|f(\alpha)\|_p^{-1}$. -/
theorem twisted_natCard_quotSMulTop_cast_eq_padicNorm_inv {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    (Nat.card (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) : ℝ) =
      (Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) : ℝ) *
        ‖(Iwasawa.evalPadicPowerSeries f α : ℚ_[p])‖⁻¹ := by
  rw [twisted_natCard_quotSMulTop_eq_mul_prime_pow hM hchar hα hfα, Nat.cast_mul, Nat.cast_pow,
    padicNorm_inv_eq_prime_pow_addVal hfα]

/-- For a pseudo-null-free torsion $\mathbb{Z}_p\llbracket X \rrbracket$-module $M$,
$\#(M / (X - C(\alpha)) M) = p^{v_p(f(\alpha))}$. -/
theorem twisted_natCard_quotSMulTop_of_isPseudoNullFree {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    Nat.card (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) =
      p ^ (IsDiscreteValuationRing.addVal ℤ_[p] (Iwasawa.evalPadicPowerSeries f α)).toNat := by
  have := subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree hM hchar hα hfα
  rw [twisted_natCard_quotSMulTop_eq_mul_prime_pow hM hchar hα hfα, Nat.card_unique, one_mul]

/-- Real-valued coinvariant cardinality for pseudo-null-free torsion modules:
$\#(M / (X - C(\alpha)) M) = \|f(\alpha)\|_p^{-1}$. -/
theorem twisted_natCard_quotSMulTop_cast_of_isPseudoNullFree {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    (Nat.card (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) : ℝ) =
      ‖(Iwasawa.evalPadicPowerSeries f α : ℚ_[p])‖⁻¹ := by
  rw [twisted_natCard_quotSMulTop_of_isPseudoNullFree hM hchar hα hfα, Nat.cast_pow,
    padicNorm_inv_eq_prime_pow_addVal hfα]

/-- **Equal-characteristic-ideal Herbrand comparison**: if two finitely generated torsion
$\mathbb{Z}_p\llbracket X \rrbracket$-modules $M_1, M_2$ share the same characteristic ideal
$(f)$ with $f(\alpha) \neq 0$, then
$\#(M_1)_\tau \cdot \# M_2[\tau] = \#(M_2)_\tau \cdot \# M_1[\tau]$ for $\tau = X - C(\alpha)$. -/
theorem twisted_herbrand_comparison_of_charIdeal_eq {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℤ_[p]⟦X⟧ M₁] [Module.Finite ℤ_[p]⟦X⟧ M₁] [Module ℤ_[p] M₁]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M₁]
    [AddCommGroup M₂] [Module ℤ_[p]⟦X⟧ M₂] [Module.Finite ℤ_[p]⟦X⟧ M₂] [Module ℤ_[p] M₂]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M₂]
    (hM₁ : Module.IsTorsion ℤ_[p]⟦X⟧ M₁) (hM₂ : Module.IsTorsion ℤ_[p]⟦X⟧ M₂) {f : ℤ_[p]⟦X⟧}
    (hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M₁ = TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M₂)
    (hchar₂ : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M₂ = Ideal.span {f}) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    Nat.card (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₁) *
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ M₂ (PowerSeries.X - PowerSeries.C α)) =
      Nat.card (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₂) *
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ M₁ (PowerSeries.X - PowerSeries.C α)) := by
  rw [twisted_natCard_quotSMulTop_eq_mul_prime_pow hM₁ (hchar_eq.trans hchar₂) hα hfα,
    twisted_natCard_quotSMulTop_eq_mul_prime_pow hM₂ hchar₂ hα hfα]
  ring

end TwistedEulerChar

/-! ### 3. Exact Soulé Cyclotomic Index Descent via Snake Lemma and Herbrand Quotient -/

section CoinvariantRightExactness

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- Image of $C_\tau \to E_\tau$ inside the $\tau$-coinvariants `QuotSMulTop τ E`. -/
def quotSMulTopSubmoduleImage (τ : R) (C : Submodule R E) : Submodule R (QuotSMulTop τ E) :=
  LinearMap.range (QuotSMulTop.map τ C.subtype)

/-- Definitional expansion of `quotSMulTopSubmoduleImage`. -/
theorem quotSMulTopSubmoduleImage_def (τ : R) (C : Submodule R E) :
    quotSMulTopSubmoduleImage τ C = LinearMap.range (QuotSMulTop.map τ C.subtype) := (rfl)

/-- Membership criterion for `quotSMulTopSubmoduleImage`. -/
theorem mem_quotSMulTopSubmoduleImage_iff (τ : R) (C : Submodule R E) (q : QuotSMulTop τ E) :
    q ∈ quotSMulTopSubmoduleImage τ C ↔
      ∃ c : QuotSMulTop τ C, QuotSMulTop.map τ C.subtype c = q :=
  Iff.rfl

private theorem quotSMulTop_map_mkQ_surjective (τ : R) (C : Submodule R E) :
    Function.Surjective (QuotSMulTop.map τ C.mkQ) := fun q ↦ by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk x, by rw [QuotSMulTop.map_apply_mk]; rfl⟩

private theorem ker_quotSMulTop_map_mkQ (τ : R) (C : Submodule R E) :
    LinearMap.ker (QuotSMulTop.map τ C.mkQ) = quotSMulTopSubmoduleImage τ C := by
  have hex : Function.Exact (QuotSMulTop.map τ C.subtype) (QuotSMulTop.map τ C.mkQ) :=
    QuotSMulTop.map_exact (r := τ) (exact_subtype_mkQ_submodule C) (Submodule.mkQ_surjective C)
  exact hex.linearMap_ker_eq

/-- **Coinvariant right-exactness**: canonical $R$-linear equivalence
$(E / \tau E) / \mathrm{im}(C / \tau C) \simeq_R (E / C) / \tau (E / C)$. -/
noncomputable def cokerQuotSMulTopSubtypeEquiv (τ : R) (C : Submodule R E) :
    (QuotSMulTop τ E ⧸ quotSMulTopSubmoduleImage τ C) ≃ₗ[R] QuotSMulTop τ (E ⧸ C) :=
  (Submodule.quotEquivOfEq (quotSMulTopSubmoduleImage τ C)
    (LinearMap.ker (QuotSMulTop.map τ C.mkQ)) (ker_quotSMulTop_map_mkQ τ C).symm).trans
    (LinearMap.quotKerEquivOfSurjective (QuotSMulTop.map τ C.mkQ)
      (quotSMulTop_map_mkQ_surjective τ C))

/-- Action of `cokerQuotSMulTopSubtypeEquiv` on coset representatives. -/
@[simp, grind =]
theorem cokerQuotSMulTopSubtypeEquiv_apply_mk (τ : R) (C : Submodule R E) (x : E) :
    cokerQuotSMulTopSubtypeEquiv τ C
        (Submodule.Quotient.mk (Submodule.Quotient.mk x : QuotSMulTop τ E)) =
      Submodule.Quotient.mk (Submodule.Quotient.mk x : E ⧸ C) := by
  change QuotSMulTop.map τ C.mkQ (Submodule.Quotient.mk x) = _
  rw [QuotSMulTop.map_apply_mk]; rfl

/-- Action of `(cokerQuotSMulTopSubtypeEquiv τ C).symm` on coset representatives. -/
@[simp, grind =]
theorem cokerQuotSMulTopSubtypeEquiv_symm_apply_mk (τ : R) (C : Submodule R E) (x : E) :
    (cokerQuotSMulTopSubtypeEquiv τ C).symm
        (Submodule.Quotient.mk (Submodule.Quotient.mk x : E ⧸ C)) =
      Submodule.Quotient.mk (Submodule.Quotient.mk x : QuotSMulTop τ E) := by
  apply (cokerQuotSMulTopSubtypeEquiv τ C).injective
  rw [LinearEquiv.apply_symm_apply, cokerQuotSMulTopSubtypeEquiv_apply_mk]

end CoinvariantRightExactness

section SouleIndexDescent

variable {p : ℕ} [hp : Fact p.Prime]

section SouleSubmodule

variable {E H1 : Type*} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E] [Module ℤ_[p] E]
  [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ E] [AddCommGroup H1] [Module ℤ_[p] H1]

/-- The **Soulé cyclotomic submodule** $C_{\mathrm{Soule}} \subseteq H^1$ obtained as the image of
$C_\tau \to E_\tau \xrightarrow{\iota} H^1$. -/
noncomputable def souleCyclotomicSubmodule (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    (ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1) : Submodule ℤ_[p] H1 :=
  LinearMap.range (ι ∘ₗ (QuotSMulTop.map τ C.subtype).restrictScalars ℤ_[p])

/-- Definitional expansion of `souleCyclotomicSubmodule`. -/
theorem souleCyclotomicSubmodule_def (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    (ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1) :
    souleCyclotomicSubmodule τ C ι =
      LinearMap.range (ι ∘ₗ (QuotSMulTop.map τ C.subtype).restrictScalars ℤ_[p]) := (rfl)

/-- Membership criterion for `souleCyclotomicSubmodule`. -/
theorem mem_souleCyclotomicSubmodule_iff (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    (ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1) (h : H1) :
    h ∈ souleCyclotomicSubmodule τ C ι ↔
      ∃ c : QuotSMulTop τ C, ι (QuotSMulTop.map τ C.subtype c) = h :=
  Iff.rfl

private noncomputable def liftQuotImageToSoule (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    (ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1) :
    (QuotSMulTop τ E ⧸ quotSMulTopSubmoduleImage τ C) →ₗ[ℤ_[p]]
      (H1 ⧸ souleCyclotomicSubmodule τ C ι) where
  toFun q := Quotient.liftOn' q (fun y ↦ Submodule.Quotient.mk (ι y)) fun y₁ y₂ hy ↦ by
    refine (Submodule.Quotient.eq _).mpr ?_
    obtain ⟨c, hc⟩ := (Submodule.quotientRel_def _).mp hy
    refine ⟨c, ?_⟩
    change ι (QuotSMulTop.map τ C.subtype c) = ι y₁ - ι y₂
    rw [hc, map_sub]
  map_add' q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun y₁ y₂ ↦ by
    change Submodule.Quotient.mk (ι (y₁ + y₂)) =
      Submodule.Quotient.mk (ι y₁) + Submodule.Quotient.mk (ι y₂)
    rw [map_add]; rfl
  map_smul' r q := Quotient.inductionOn' q fun y ↦ by
    change Submodule.Quotient.mk (ι (r • y)) = r • Submodule.Quotient.mk (ι y)
    rw [map_smul]; rfl

/-- Induced inclusion $(E / C)_\tau \to H^1 / C_{\mathrm{Soule}}$ in the Soulé descent exact
sequence. -/
noncomputable def souleQuotientIncl (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    (ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1) :
    QuotSMulTop τ (E ⧸ C) →ₗ[ℤ_[p]] (H1 ⧸ souleCyclotomicSubmodule τ C ι) :=
  (liftQuotImageToSoule τ C ι).comp
    ((cokerQuotSMulTopSubtypeEquiv τ C).symm.toLinearMap.restrictScalars ℤ_[p])

/-- Action of `souleQuotientIncl` on coset representatives. -/
@[simp, grind =]
theorem souleQuotientIncl_apply_mk (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    (ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1) (x : E) :
    souleQuotientIncl τ C ι (Submodule.Quotient.mk (Submodule.Quotient.mk x : E ⧸ C)) =
      Submodule.Quotient.mk (ι (Submodule.Quotient.mk x)) := by
  change liftQuotImageToSoule τ C ι
      ((cokerQuotSMulTopSubtypeEquiv τ C).symm
        (Submodule.Quotient.mk (Submodule.Quotient.mk x : E ⧸ C))) = _
  rw [cokerQuotSMulTopSubtypeEquiv_symm_apply_mk]
  rfl

section ExactSequence

variable {X_inf : Type*} [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf] [Module ℤ_[p] X_inf]
  [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]

/-- Induced projection $H^1 / C_{\mathrm{Soule}} \to X_\infty[\tau]$ in the Soulé descent exact
sequence. -/
noncomputable def souleQuotientProj (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    (ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1)
    (π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ)
    (hιπ : Function.Exact ι π) :
    (H1 ⧸ souleCyclotomicSubmodule τ C ι) →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ :=
  Submodule.liftQ (souleCyclotomicSubmodule τ C ι) π <| by
    rintro h ⟨c, rfl⟩
    exact LinearMap.mem_ker.mpr ((hιπ _).mpr ⟨_, rfl⟩)

/-- Action of `souleQuotientProj` on coset representatives. -/
@[simp, grind =]
theorem souleQuotientProj_apply_mk (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    (ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1)
    (π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ)
    (hιπ : Function.Exact ι π) (h : H1) :
    souleQuotientProj τ C ι π hιπ (Submodule.Quotient.mk h) = π h := (rfl)

/-- **Exactness of the Soulé quotient descent sequence**:
$0 \to (E / C)_\tau \xrightarrow{\iota'} H^1 / C_{\mathrm{Soule}} \xrightarrow{\pi'}
X_\infty[\tau] \to 0$. -/
theorem souleQuotient_shortExact (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    {ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1}
    {π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ}
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π) :
    Function.Injective (souleQuotientIncl τ C ι) ∧
      Function.Exact (souleQuotientIncl τ C ι) (souleQuotientProj τ C ι π hιπ) ∧
      Function.Surjective (souleQuotientProj τ C ι π hιπ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    obtain ⟨y, rfl⟩ := (cokerQuotSMulTopSubtypeEquiv τ C).surjective q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h0 : liftQuotImageToSoule τ C ι (Submodule.Quotient.mk z) = 0 := by
      simpa only [souleQuotientIncl, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply] using hq
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    have hz : z ∈ quotSMulTopSubmoduleImage τ C := ⟨c, hι hc⟩
    have hy0 : (Submodule.Quotient.mk z : QuotSMulTop τ E ⧸ quotSMulTopSubmoduleImage τ C) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hz
    rw [hy0, map_zero]
  · intro q
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [souleQuotientProj_apply_mk, hιπ h]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨cokerQuotSMulTopSubtypeEquiv τ C (Submodule.Quotient.mk z), ?_⟩,
      fun ⟨u, hu⟩ ↦ ?_⟩
    · simp only [souleQuotientIncl, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      change Submodule.Quotient.mk (ι z) = Submodule.Quotient.mk h
      rw [hz]
    · obtain ⟨y, rfl⟩ := (cokerQuotSMulTopSubtypeEquiv τ C).surjective u
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      simp only [souleQuotientIncl, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hu
      have hdiff : ι z - h ∈ souleCyclotomicSubmodule τ C ι := (Submodule.Quotient.eq _).mp hu
      obtain ⟨c, hc⟩ := hdiff
      change ι (QuotSMulTop.map τ C.subtype c) = ι z - h at hc
      refine ⟨z - QuotSMulTop.map τ C.subtype c, ?_⟩
      rw [map_sub, hc]; abel
  · intro t
    obtain ⟨h, rfl⟩ := hπ t
    exact ⟨Submodule.Quotient.mk h, rfl⟩

/-- **Soulé quotient cardinality factorization**:
$\#(H^1 / C_{\mathrm{Soule}}) = \#(E / C)_\tau \cdot \# X_\infty[\tau]$. -/
theorem natCard_souleQuotient_eq_mul (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    {ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1}
    {π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ}
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π) :
    Nat.card (H1 ⧸ souleCyclotomicSubmodule τ C ι) =
      Nat.card (QuotSMulTop τ (E ⧸ C)) *
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ) := by
  obtain ⟨hinj, hex, hsurj⟩ := souleQuotient_shortExact τ C hι hιπ hπ
  exact natCard_eq_mul_of_shortExact hinj hex hsurj

/-- **Soulé index factorization**:
$[H^1 : C_{\mathrm{Soule}}] = \#(E / C)_\tau \cdot \# X_\infty[\tau]$. -/
theorem index_souleCyclotomicSubmodule_eq_mul (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    {ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1}
    {π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ}
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π) :
    (souleCyclotomicSubmodule τ C ι).toAddSubgroup.index =
      Nat.card (QuotSMulTop τ (E ⧸ C)) *
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ) :=
  natCard_souleQuotient_eq_mul τ C hι hιπ hπ

section MainTheorems

variable {H2 : Type*} [AddCommGroup H2] [Module ℤ_[p] H2] [Module.Finite ℤ_[p]⟦X⟧ X_inf]
  (C : Submodule ℤ_[p]⟦X⟧ E) [Module.Finite ℤ_[p]⟦X⟧ (E ⧸ C)]
  {α : ℤ_[p]} {f : ℤ_[p]⟦X⟧}
  {ι : QuotSMulTop (PowerSeries.X - PowerSeries.C α) E →ₗ[ℤ_[p]] H1}
  {π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)}

/-- **Exact Soulé index formula with explicit $(E / C)[\tau]$-torsion factor**:
$[H^1 : C_{\mathrm{Soule}}] = \# H^2 \cdot \#(E / C)[\tau]$ without assuming
$(E / C)[\tau] = 0$. -/
theorem souleIndex_eq_natCard_H2_mul_torsion (hα : ‖(α : ℚ_[p])‖ < 1)
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π)
    (hπ : Function.Surjective π) (hEC : Module.IsTorsion ℤ_[p]⟦X⟧ (E ⧸ C))
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) =
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0)
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :
    (souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι).toAddSubgroup.index =
        Nat.card H2 *
          Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (E ⧸ C) (PowerSeries.X - PowerSeries.C α)) ∧
      Nat.card (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) =
        Nat.card H2 *
          Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (E ⧸ C) (PowerSeries.X - PowerSeries.C α)) := by
  have hEq : Nat.card (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) =
      Nat.card H2 *
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (E ⧸ C) (PowerSeries.X - PowerSeries.C α)) := by
    rw [natCard_souleQuotient_eq_mul _ C hι hιπ hπ,
      twisted_herbrand_comparison_of_charIdeal_eq hEC hX hchar_eq hcharX hα hfα,
      Nat.card_congr eH2.toEquiv]
  exact ⟨hEq, hEq⟩

/-- **Explicit torsion-factor refinement** for a short exact sequence
$0 \to W \to X_{\infty,\tau} \to H^2 \to 0$ (capturing $w_i^{(p)} = \# W$):
$[H^1 : C_{\mathrm{Soule}}] = \# H^2 \cdot \# W \cdot \#(E / C)[\tau]$. -/
theorem souleIndex_eq_natCard_H2_mul_kernel_mul_torsion {W : Type*} [AddCommGroup W]
    [Module ℤ_[p] W] (hα : ‖(α : ℚ_[p])‖ < 1) (hι : Function.Injective ι)
    (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    (hEC : Module.IsTorsion ℤ_[p]⟦X⟧ (E ⧸ C)) (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) =
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0)
    {j : W →ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf}
    {q : QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf →ₗ[ℤ_[p]] H2}
    (hj : Function.Injective j) (hjq : Function.Exact j q) (hq : Function.Surjective q) :
    (souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι).toAddSubgroup.index =
      Nat.card H2 * Nat.card W *
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (E ⧸ C) (PowerSeries.X - PowerSeries.C α)) := by
  rw [index_souleCyclotomicSubmodule_eq_mul _ C hι hιπ hπ,
    twisted_herbrand_comparison_of_charIdeal_eq hEC hX hchar_eq hcharX hα hfα,
    natCard_eq_mul_of_shortExact hj hjq hq]
  ring

/-- **Main Soulé Cyclotomic Index Theorem**: under $(E / C)[\tau] = 0$,
$[H^1 : C_{\mathrm{Soule}}] = \#(H^1 / C_{\mathrm{Soule}}) = \# H^2 =
\# X_\infty[\tau] \cdot p^{v_p(f(\alpha))}$. -/
theorem souleIndex_eq_natCard_H2 (hα : ‖(α : ℚ_[p])‖ < 1)
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π)
    (hπ : Function.Surjective π) (hEC : Module.IsTorsion ℤ_[p]⟦X⟧ (E ⧸ C))
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) =
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0)
    [Subsingleton (Submodule.torsionBy ℤ_[p]⟦X⟧ (E ⧸ C) (PowerSeries.X - PowerSeries.C α))]
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :
    (souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι).toAddSubgroup.index =
        Nat.card H2 ∧
      Nat.card (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) =
        Nat.card H2 ∧
      Nat.card H2 =
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)) *
          p ^ (IsDiscreteValuationRing.addVal ℤ_[p] (Iwasawa.evalPadicPowerSeries f α)).toNat := by
  obtain ⟨hidx, hcard⟩ :=
    souleIndex_eq_natCard_H2_mul_torsion C hα hι hιπ hπ hEC hX hchar_eq hcharX hfα eH2
  have htriv :
      Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (E ⧸ C) (PowerSeries.X - PowerSeries.C α)) = 1 :=
    Nat.card_unique
  rw [htriv, mul_one] at hidx hcard
  refine ⟨hidx, hcard, ?_⟩
  rw [Nat.card_congr eH2.toEquiv]
  exact twisted_natCard_quotSMulTop_eq_mul_prime_pow hX hcharX hα hfα

/-- **Soulé Cyclotomic Index Theorem for pseudo-null-free $E / C$**: automatically discharges
$(E / C)[\tau] = 0$. -/
theorem souleIndex_eq_natCard_H2_of_isPseudoNullFree
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (E ⧸ C)] (hα : ‖(α : ℚ_[p])‖ < 1)
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    (hEC : Module.IsTorsion ℤ_[p]⟦X⟧ (E ⧸ C)) (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) =
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0)
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :
    (souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι).toAddSubgroup.index =
        Nat.card H2 ∧
      Nat.card (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) =
        Nat.card H2 ∧
      Nat.card H2 =
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)) *
          p ^ (IsDiscreteValuationRing.addVal ℤ_[p] (Iwasawa.evalPadicPowerSeries f α)).toNat := by
  have := subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree hEC (hchar_eq.trans hcharX) hα hfα
  exact souleIndex_eq_natCard_H2 C hα hι hιπ hπ hEC hX hchar_eq hcharX hfα eH2

/-- **Real-valued Soulé index norm identity** when both $E / C$ and $X_\infty$ are
pseudo-null-free: $[H^1 : C_{\mathrm{Soule}}] = \# H^2 = \|f(\alpha)\|_p^{-1}$. -/
theorem souleIndex_cast_eq_padicNorm_inv_of_isPseudoNullFree
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (E ⧸ C)]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ X_inf] (hα : ‖(α : ℚ_[p])‖ < 1)
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    (hEC : Module.IsTorsion ℤ_[p]⟦X⟧ (E ⧸ C)) (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) =
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0)
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :
    ((souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι).toAddSubgroup.index : ℝ) =
        ‖(Iwasawa.evalPadicPowerSeries f α : ℚ_[p])‖⁻¹ ∧
      (Nat.card H2 : ℝ) = ‖(Iwasawa.evalPadicPowerSeries f α : ℚ_[p])‖⁻¹ := by
  obtain ⟨hidx, -, hH2⟩ :=
    souleIndex_eq_natCard_H2_of_isPseudoNullFree C hα hι hιπ hπ hEC hX hchar_eq hcharX hfα eH2
  have := subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree hX hcharX hα hfα
  have htrivX :
      Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)) = 1 :=
    Nat.card_unique
  rw [htrivX, one_mul] at hH2
  have hH2_real : (Nat.card H2 : ℝ) = ‖(Iwasawa.evalPadicPowerSeries f α : ℚ_[p])‖⁻¹ := by
    rw [hH2, Nat.cast_pow, padicNorm_inv_eq_prime_pow_addVal hfα]
  exact ⟨by rw [hidx, hH2_real], hH2_real⟩

/-- **Regular-prime / unit-evaluation generation corollary**: if $f(\alpha) \in \mathbb{Z}_p^\times$
and both $E / C$ and $X_\infty$ are pseudo-null-free, then $\# H^2 = 1$,
$C_{\mathrm{Soule}} = H^1$, and $[H^1 : C_{\mathrm{Soule}}] = 1$. -/
theorem souleCyclotomicSubmodule_eq_top_of_isUnit_eval
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (E ⧸ C)]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ X_inf] (hα : ‖(α : ℚ_[p])‖ < 1)
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    (hEC : Module.IsTorsion ℤ_[p]⟦X⟧ (E ⧸ C)) (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) =
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (hunit : IsUnit (Iwasawa.evalPadicPowerSeries f α))
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :
    Nat.card H2 = 1 ∧
      souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι = ⊤ ∧
      (souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι).toAddSubgroup.index = 1 := by
  have hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0 := hunit.ne_zero
  obtain ⟨hidx, hcard, hH2⟩ :=
    souleIndex_eq_natCard_H2_of_isPseudoNullFree C hα hι hιπ hπ hEC hX hchar_eq hcharX hfα eH2
  have := subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree hX hcharX hα hfα
  have htrivX :
      Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)) = 1 :=
    Nat.card_unique
  have hval0 : IsDiscreteValuationRing.addVal ℤ_[p] (Iwasawa.evalPadicPowerSeries f α) = 0 :=
    IsDiscreteValuationRing.addVal_eq_zero_of_unit hunit.unit
  rw [htrivX, one_mul, hval0, ENat.toNat_zero, pow_zero] at hH2
  rw [hH2] at hidx hcard
  have hsub : Subsingleton (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  have htop : souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι = ⊤ := by
    rw [eq_top_iff]; intro h _
    exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
  exact ⟨hH2, htop, hidx⟩

end MainTheorems
end ExactSequence
end SouleSubmodule

end SouleIndexDescent

/-! ### 4. Evaluation Isomorphism on $\Lambda / (X - C(\alpha))$ and Witnesses -/

section SelfEvaluationEquiv

/-- Canonical $\mathbb{Z}_p$-linear identification
$\mathbb{Z}_p\llbracket X \rrbracket / (X - C(\alpha)) \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$
for $\|\alpha\|_p < 1$. -/
noncomputable def quotSMulTopXSubCSelfEquiv {p : ℕ} [Fact p.Prime] (α : ℤ_[p])
    (hα : ‖(α : ℚ_[p])‖ < 1) :
    QuotSMulTop (PowerSeries.X - PowerSeries.C α) ℤ_[p]⟦X⟧ ≃ₗ[ℤ_[p]] ℤ_[p] := by
  let φ : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := evalPadicRingHom α hα
      map_add' := map_add (evalPadicRingHom α hα)
      map_smul' := fun r f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, PowerSeries.smul_eq_C_mul]
        rw [map_mul, evalPadicRingHom_apply, evalPadicRingHom_apply,
          ← constantCoeff_padicShiftEquiv α hα, padicShiftEquiv_C, PowerSeries.constantCoeff_C] }
  have hmem_ker : ∀ g : ℤ_[p]⟦X⟧,
      g ∈ LinearMap.ker φ ↔
        g ∈ ((PowerSeries.X - PowerSeries.C α : ℤ_[p]⟦X⟧) •
          (⊤ : Submodule ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧)) := fun g ↦ by
    change evalPadicRingHom α hα g = 0 ↔ _
    rw [← RingHom.mem_ker, ker_evalPadicRingHom, Ideal.mem_span_singleton,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, trivial, hq.symm⟩, fun ⟨q, _, hq⟩ ↦ ⟨q, hq.symm⟩⟩
  let e1 : QuotSMulTop (PowerSeries.X - PowerSeries.C α) ℤ_[p]⟦X⟧ ≃ₗ[ℤ_[p]]
      (ℤ_[p]⟦X⟧ ⧸ LinearMap.ker φ) :=
    { toFun := fun q ↦ Quotient.liftOn' q (fun f ↦ Submodule.Quotient.mk f) fun f g hfg ↦
        (Submodule.Quotient.eq _).mpr ((hmem_ker (f -
          g)).mpr ((Submodule.quotientRel_def _).mp hfg))
      invFun := fun q ↦ Quotient.liftOn' q (fun f ↦ Submodule.Quotient.mk f) fun f g hfg ↦
        (Submodule.Quotient.eq _).mpr ((hmem_ker (f - g)).mp ((Submodule.quotientRel_def _).mp hfg))
      left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      map_add' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl
      map_smul' := fun r q ↦ Quotient.inductionOn' q fun _ ↦ rfl }
  exact e1.trans (LinearMap.quotKerEquivOfSurjective φ (evalPadicRingHom_surjective α hα))

/-- Action of `quotSMulTopXSubCSelfEquiv` on coset representatives. -/
@[simp, grind =]
theorem quotSMulTopXSubCSelfEquiv_apply_mk {p : ℕ} [Fact p.Prime] (α : ℤ_[p])
    (hα : ‖(α : ℚ_[p])‖ < 1) (f : ℤ_[p]⟦X⟧) :
    quotSMulTopXSubCSelfEquiv α hα
        (Ideal.Quotient.mk ((PowerSeries.X - PowerSeries.C α) • (⊤ : Ideal ℤ_[p]⟦X⟧)) f) =
      Iwasawa.evalPadicPowerSeries f α := by
  rw [quotSMulTopXSubCSelfEquiv]
  exact evalPadicRingHom_apply α hα f

/-- Inverse action of `quotSMulTopXSubCSelfEquiv` on $\mathbb{Z}_p$-scalars. -/
@[simp, grind =]
theorem quotSMulTopXSubCSelfEquiv_symm_apply {p : ℕ} [Fact p.Prime] (α : ℤ_[p])
    (hα : ‖(α : ℚ_[p])‖ < 1) (c : ℤ_[p]) :
    (quotSMulTopXSubCSelfEquiv α hα).symm c =
      Ideal.Quotient.mk ((PowerSeries.X - PowerSeries.C α) • (⊤ : Ideal ℤ_[p]⟦X⟧))
        (PowerSeries.C c) := by
  apply (quotSMulTopXSubCSelfEquiv α hα).injective
  rw [LinearEquiv.apply_symm_apply, quotSMulTopXSubCSelfEquiv_apply_mk,
    Iwasawa.evalPadicPowerSeries_C]

end SelfEvaluationEquiv

section Witnesses

private lemma ufd_padicPowerSeries (p : ℕ) [Fact p.Prime] :
    UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
  TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le

/-- **Regular-prime odd-weight Soulé index witness** for any prime $p$ and weight $i$:
$H^1 = \Lambda / (X - C(\alpha)) \simeq \mathbb{Z}_p$ is infinite and nontrivial, $H^2$ is
trivial ($\# H^2 = 1$), $C_{\mathrm{Soule}} = H^1$, and $[H^1 : C_{\mathrm{Soule}}] = 1$. -/
private theorem regular_prime_odd_weight_soule_index_witness (p : ℕ) [hp : Fact p.Prime] (i : ℕ) :
    let Λ := ℤ_[p]⟦X⟧
    let α := cyclotomicEvalPoint p ((i : ℤ) - 1)
    let τ : Λ := PowerSeries.X - PowerSeries.C α
    let C : Submodule Λ Λ := Ideal.span {(1 : Λ)}
    let X_inf := Λ ⧸ C
    let H1 := QuotSMulTop τ Λ
    let H2 := QuotSMulTop τ X_inf
    Nontrivial H1 ∧ Infinite H1 ∧ Nat.card H2 = 1 ∧
      souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1) = ⊤ ∧
      (souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)).toAddSubgroup.index = 1 := by
  let Λ := ℤ_[p]⟦X⟧
  let α := cyclotomicEvalPoint p ((i : ℤ) - 1)
  have hα : ‖(α : ℚ_[p])‖ < 1 := norm_cyclotomicEvalPoint_lt_one p ((i : ℤ) - 1)
  let τ : Λ := PowerSeries.X - PowerSeries.C α
  let C : Submodule Λ Λ := Ideal.span {(1 : Λ)}
  let X_inf := Λ ⧸ C
  let H1 := QuotSMulTop τ Λ
  let H2 := QuotSMulTop τ X_inf
  have : UniqueFactorizationMonoid Λ := ufd_padicPowerSeries p
  have h1_ne : (1 : Λ) ≠ 0 := one_ne_zero
  have hpnf : TauCeti.Iwasawa.IsPseudoNullFree Λ X_inf :=
    isPseudoNullFree_quotient_span_singleton h1_ne
  have hchar : TauCeti.Iwasawa.charIdeal Λ X_inf = Ideal.span {(1 : Λ)} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton h1_ne
  have htors : Module.IsTorsion Λ X_inf :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self (1 : Λ))
      (mem_nonZeroDivisors_of_ne_zero h1_ne)
  have heval1 : Iwasawa.evalPadicPowerSeries (1 : Λ) α = 1 := by
    rw [← constantCoeff_padicShiftEquiv α hα, map_one, PowerSeries.constantCoeff_one]
  have hunit : IsUnit (Iwasawa.evalPadicPowerSeries (1 : Λ) α) := by
    rw [heval1]; exact isUnit_one
  have hsubX : Subsingleton (Submodule.torsionBy Λ X_inf τ) :=
    subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree htors hchar hα hunit.ne_zero
  let π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy Λ X_inf τ := 0
  have hι : Function.Injective (LinearMap.id : H1 →ₗ[ℤ_[p]] H1) := Function.injective_id
  have hιπ : Function.Exact (LinearMap.id : H1 →ₗ[ℤ_[p]] H1) π := fun x ↦
    ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have hπ : Function.Surjective π := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨hH2, htop, hidx⟩ := souleCyclotomicSubmodule_eq_top_of_isUnit_eval C hα hι hιπ hπ
    htors htors rfl hchar hunit (LinearEquiv.refl ℤ_[p] H2)
  have eH1 : H1 ≃ₗ[ℤ_[p]] ℤ_[p] := quotSMulTopXSubCSelfEquiv α hα
  have hnt : Nontrivial H1 := eH1.symm.injective.nontrivial
  have hinfZp : Infinite ℤ_[p] :=
    Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  have hinf : Infinite H1 := Infinite.of_surjective eH1.toEquiv eH1.surjective
  exact ⟨hnt, hinf, hH2, htop, hidx⟩

/-- Concrete regular-prime odd-weight specializations at
$(p, i) \in \{(5, 3), (7, 5), (11, 7)\}$. -/
private theorem regular_prime_odd_weight_soule_index_concrete_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let τ5 : ℤ_[5]⟦X⟧ := PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint 5 ((3 : ℤ) - 1))
    let τ7 : ℤ_[7]⟦X⟧ := PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint 7 ((5 : ℤ) - 1))
    let τ11 : ℤ_[11]⟦X⟧ := PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint 11 ((7 : ℤ) - 1))
    (Nat.card (QuotSMulTop τ5 (ℤ_[5]⟦X⟧ ⧸ Ideal.span {(1 : ℤ_[5]⟦X⟧)})) = 1 ∧
      (souleCyclotomicSubmodule τ5 (Ideal.span {(1 : ℤ_[5]⟦X⟧)})
        LinearMap.id).toAddSubgroup.index = 1) ∧
    (Nat.card (QuotSMulTop τ7 (ℤ_[7]⟦X⟧ ⧸ Ideal.span {(1 : ℤ_[7]⟦X⟧)})) = 1 ∧
      (souleCyclotomicSubmodule τ7 (Ideal.span {(1 : ℤ_[7]⟦X⟧)})
        LinearMap.id).toAddSubgroup.index = 1) ∧
    (Nat.card (QuotSMulTop τ11 (ℤ_[11]⟦X⟧ ⧸ Ideal.span {(1 : ℤ_[11]⟦X⟧)})) = 1 ∧
      (souleCyclotomicSubmodule τ11 (Ideal.span {(1 : ℤ_[11]⟦X⟧)})
        LinearMap.id).toAddSubgroup.index = 1) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨-, -, h5c, -, h5i⟩ := regular_prime_odd_weight_soule_index_witness 5 3
  obtain ⟨-, -, h7c, -, h7i⟩ := regular_prime_odd_weight_soule_index_witness 7 5
  obtain ⟨-, -, h11c, -, h11i⟩ := regular_prime_odd_weight_soule_index_witness 11 7
  exact ⟨⟨h5c, h5i⟩, ⟨h7c, h7i⟩, ⟨h11c, h11i⟩⟩

/-- **Nontrivial rank-$1$ linear characteristic-ideal Soulé index witness** with
$\mathrm{char} = (X - C(a))$ at $\alpha = (1 + p)^{i - 1} - 1$ ($i \ge 1$):
$[H^1 : C_{\mathrm{Soule}}] = \# H^2 = \|(1 + p)^{i - 1} - 1 - a\|_p^{-1}$. -/
private theorem rankOne_linearChar_soule_index_witness (p : ℕ) [hp : Fact p.Prime] {i : ℕ}
    (hi : 1 ≤ i) {a : ℤ_[p]} (ha_lt : ‖(a : ℚ_[p])‖ < 1)
    (ha_ne : a ≠ cyclotomicEvalPoint p ((i : ℤ) - 1)) :
    let Λ := ℤ_[p]⟦X⟧
    let α := cyclotomicEvalPoint p ((i : ℤ) - 1)
    let τ : Λ := PowerSeries.X - PowerSeries.C α
    let C : Submodule Λ Λ := Ideal.span {PowerSeries.X - PowerSeries.C a}
    let X_inf := Λ ⧸ C
    let H1 := QuotSMulTop τ Λ
    let H2 := QuotSMulTop τ X_inf
    Nontrivial (Λ ⧸ C) ∧ Nontrivial H1 ∧
      (souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)).toAddSubgroup.index =
        Nat.card H2 ∧
      ((souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)).toAddSubgroup.index : ℝ) =
        ‖((((cyclotomicBaseUnit p : ℤ_[p]) ^ (i - 1) - 1 - a : ℤ_[p]) : ℚ_[p]))‖⁻¹ ∧
      (Nat.card H2 : ℝ) =
        ‖((((cyclotomicBaseUnit p : ℤ_[p]) ^ (i - 1) - 1 - a : ℤ_[p]) : ℚ_[p]))‖⁻¹ := by
  let Λ := ℤ_[p]⟦X⟧
  let α := cyclotomicEvalPoint p ((i : ℤ) - 1)
  have hα : ‖(α : ℚ_[p])‖ < 1 := norm_cyclotomicEvalPoint_lt_one p ((i : ℤ) - 1)
  let τ : Λ := PowerSeries.X - PowerSeries.C α
  let f : Λ := PowerSeries.X - PowerSeries.C a
  let C : Submodule Λ Λ := Ideal.span {f}
  let X_inf := Λ ⧸ C
  let H1 := QuotSMulTop τ Λ
  let H2 := QuotSMulTop τ X_inf
  have : UniqueFactorizationMonoid Λ := ufd_padicPowerSeries p
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff (R := ℤ_[p]) 1) h0
    simp [f] at h1
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have hcu : IsUnit (-a) := by
      have hc := hu.map (PowerSeries.constantCoeff (R := ℤ_[p]))
      rw [map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub] at hc
      exact hc
    have ha_u : IsUnit a := by simpa only [neg_neg] using hcu.neg
    have hnorm1 : ‖(a : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp ha_u
    exact (ne_of_lt ha_lt) hnorm1
  have hEC_nt : Nontrivial (Λ ⧸ C) :=
    Ideal.Quotient.nontrivial_iff.mpr ((Ideal.span_singleton_eq_top).not.mpr hf_nu)
  have hpnf : TauCeti.Iwasawa.IsPseudoNullFree Λ X_inf :=
    isPseudoNullFree_quotient_span_singleton hf_ne
  have hchar : TauCeti.Iwasawa.charIdeal Λ X_inf = Ideal.span {f} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf_ne
  have htors : Module.IsTorsion Λ X_inf :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
      (mem_nonZeroDivisors_of_ne_zero hf_ne)
  have hα_val : α = (cyclotomicBaseUnit p : ℤ_[p]) ^ (i - 1) - 1 := by
    have hcast : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
    simp only [α, hcast, cyclotomicEvalPoint_def, zpow_natCast, Units.val_pow_eq_pow_val]
  have heval : Iwasawa.evalPadicPowerSeries f α = α - a := by
    rw [← evalPadicRingHom_apply α hα, map_sub, evalPadicRingHom_apply, evalPadicRingHom_apply,
      ← constantCoeff_padicShiftEquiv α hα, ← constantCoeff_padicShiftEquiv α hα,
      padicShiftEquiv_X, padicShiftEquiv_C, map_add, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, zero_add]
  have heval' : Iwasawa.evalPadicPowerSeries f α =
      (cyclotomicBaseUnit p : ℤ_[p]) ^ (i - 1) - 1 - a := by
    rw [heval, hα_val]
  have hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0 := by
    rw [heval, sub_ne_zero]; exact ha_ne.symm
  have hsubX : Subsingleton (Submodule.torsionBy Λ X_inf τ) :=
    subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree htors hchar hα hfα
  let π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy Λ X_inf τ := 0
  have hι : Function.Injective (LinearMap.id : H1 →ₗ[ℤ_[p]] H1) := Function.injective_id
  have hιπ : Function.Exact (LinearMap.id : H1 →ₗ[ℤ_[p]] H1) π := fun x ↦
    ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have hπ : Function.Surjective π := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨hidx, -, -⟩ := souleIndex_eq_natCard_H2_of_isPseudoNullFree C hα hι hιπ hπ
    htors htors rfl hchar hfα (LinearEquiv.refl ℤ_[p] H2)
  obtain ⟨hidxR, hH2R⟩ := souleIndex_cast_eq_padicNorm_inv_of_isPseudoNullFree C hα hι hιπ hπ
    htors htors rfl hchar hfα (LinearEquiv.refl ℤ_[p] H2)
  rw [heval'] at hidxR hH2R
  have hH1_nt : Nontrivial H1 := (quotSMulTopXSubCSelfEquiv α hα).symm.injective.nontrivial
  exact ⟨hEC_nt, hH1_nt, hidx, hidxR, hH2R⟩

/-- Concrete numeric specialization at $p = 5$, $i = 3$, $a = 0$:
$(1 + 5)^2 - 1 - 0 = 35 = 5 \cdot 7$, giving $[H^1 : C_{\mathrm{Soule}}] = \# H^2 = 5$. -/
private theorem rankOne_linearChar_soule_index_p5_i3_a0 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Λ := ℤ_[5]⟦X⟧
    let α := cyclotomicEvalPoint 5 ((3 : ℤ) - 1)
    let τ : Λ := PowerSeries.X - PowerSeries.C α
    let C : Submodule Λ Λ := Ideal.span {PowerSeries.X - PowerSeries.C (0 : ℤ_[5])}
    let H1 := QuotSMulTop τ Λ
    let H2 := QuotSMulTop τ (Λ ⧸ C)
    (souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[5]] H1)).toAddSubgroup.index = 5 ∧
      Nat.card H2 = 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hα_eq : cyclotomicEvalPoint 5 ((3 : ℤ) - 1) = 35 := by
    rw [show ((3 : ℤ) - 1) = (2 : ℤ) by norm_num]
    simp only [cyclotomicEvalPoint_def, zpow_ofNat, Units.val_pow_eq_pow_val,
      val_cyclotomicBaseUnit]
    norm_num
  have hval : ((cyclotomicBaseUnit 5 : ℤ_[5]) ^ (3 - 1) - 1 - (0 : ℤ_[5])) = 35 := by
    rw [val_cyclotomicBaseUnit]; norm_num
  have h0_lt : ‖((0 : ℤ_[5]) : ℚ_[5])‖ < 1 := by simp
  have h0_ne : (0 : ℤ_[5]) ≠ cyclotomicEvalPoint 5 ((3 : ℤ) - 1) := by
    rw [hα_eq]; norm_num
  obtain ⟨-, -, hidx, -, hH2R⟩ :=
    rankOne_linearChar_soule_index_witness 5 (i := 3) (by decide) (a := (0 : ℤ_[5])) h0_lt h0_ne
  have hnorm7 : ‖((7 : ℤ_[5]) : ℚ_[5])‖ = 1 := by
    change ‖(7 : ℤ_[5])‖ = 1
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt ↦ ?_)
    have hz : PadicInt.toZMod (7 : ℤ_[5]) = 0 :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)
    have h7z : PadicInt.toZMod (7 : ℤ_[5]) = (7 : ZMod 5) := map_ofNat _ 7
    rw [h7z] at hz
    exact absurd hz (by decide)
  have hnorm35 : ‖((35 : ℤ_[5]) : ℚ_[5])‖⁻¹ = (5 : ℝ) := by
    have hfac : (35 : ℤ_[5]) = (5 : ℤ_[5]) * (7 : ℤ_[5]) := by norm_num
    have h5 : ‖((5 : ℤ_[5]) : ℚ_[5])‖ = (5 : ℝ)⁻¹ := by
      have hp5 : ((5 : ℤ_[5]) : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) := by push_cast; rfl
      rw [hp5, Padic.norm_p]; norm_num
    rw [hfac, PadicInt.coe_mul, norm_mul, mul_inv, hnorm7, inv_one, mul_one, h5, inv_inv]
  rw [hval, hnorm35] at hH2R
  have hH2_5 : Nat.card (QuotSMulTop (PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint 5
      ((3 : ℤ) - 1))) (ℤ_[5]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (0 : ℤ_[5])})) =
      5 := by
    exact_mod_cast hH2R
  exact ⟨hidx.trans hH2_5, hH2_5⟩

/-- Concrete numeric specialization at $p = 5$, $i = 3$, $a = 10$:
$(1 + 5)^2 - 1 - 10 = 25 = 5^2$, giving $[H^1 : C_{\mathrm{Soule}}] = \# H^2 = 25$. -/
private theorem rankOne_linearChar_soule_index_p5_i3_a10 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Λ := ℤ_[5]⟦X⟧
    let α := cyclotomicEvalPoint 5 ((3 : ℤ) - 1)
    let τ : Λ := PowerSeries.X - PowerSeries.C α
    let C : Submodule Λ Λ := Ideal.span {PowerSeries.X - PowerSeries.C (10 : ℤ_[5])}
    let H1 := QuotSMulTop τ Λ
    let H2 := QuotSMulTop τ (Λ ⧸ C)
    (souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[5]] H1)).toAddSubgroup.index = 25 ∧
      Nat.card H2 = 25 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hα_eq : cyclotomicEvalPoint 5 ((3 : ℤ) - 1) = 35 := by
    rw [show ((3 : ℤ) - 1) = (2 : ℤ) by norm_num]
    simp only [cyclotomicEvalPoint_def, zpow_ofNat, Units.val_pow_eq_pow_val,
      val_cyclotomicBaseUnit]
    norm_num
  have hval : ((cyclotomicBaseUnit 5 : ℤ_[5]) ^ (3 - 1) - 1 - (10 : ℤ_[5])) = 25 := by
    rw [val_cyclotomicBaseUnit]; norm_num
  have h10_lt : ‖((10 : ℤ_[5]) : ℚ_[5])‖ < 1 := by
    change ‖(10 : ℤ_[5])‖ < 1
    rw [PadicInt.norm_lt_one_iff_dvd]
    exact ⟨2, by norm_num⟩
  have h10_ne : (10 : ℤ_[5]) ≠ cyclotomicEvalPoint 5 ((3 : ℤ) - 1) := by
    rw [hα_eq]; norm_num
  obtain ⟨-, -, hidx, -, hH2R⟩ :=
    rankOne_linearChar_soule_index_witness 5 (i := 3) (by decide) (a := (10 : ℤ_[5])) h10_lt h10_ne
  have hnorm25 : ‖((25 : ℤ_[5]) : ℚ_[5])‖⁻¹ = (25 : ℝ) := by
    have hfac : (25 : ℤ_[5]) = (5 : ℤ_[5]) ^ 2 := by norm_num
    have h5 : ‖((5 : ℤ_[5]) : ℚ_[5])‖ = (5 : ℝ)⁻¹ := by
      have hp5 : ((5 : ℤ_[5]) : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) := by push_cast; rfl
      rw [hp5, Padic.norm_p]; norm_num
    rw [hfac, PadicInt.coe_pow, norm_pow, h5]
    norm_num
  rw [hval, hnorm25] at hH2R
  have hH2_25 : Nat.card (QuotSMulTop (PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint 5
      ((3 : ℤ) - 1))) (ℤ_[5]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (10 : ℤ_[5])})) =
      25 := by
    exact_mod_cast hH2R
  exact ⟨hidx.trans hH2_25, hH2_25⟩

end Witnesses

end PaperLib.NumberTheory.StickelbergerSoule
