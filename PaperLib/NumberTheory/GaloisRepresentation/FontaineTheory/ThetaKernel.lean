/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Perfectoid.BDeRham
public import Mathlib.RingTheory.Valuation.Integers
public import TauCeti.RingTheory.Perfectoid.Integral
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Perfectoid.Plus

/-!
# Fontaine's Witt Period Map $\theta$ and Principal Kernel Structure

Under standard Lean axioms, this module develops the structure, distinguished generators,
principal kernel criterion, quotient and jet isomorphisms, classical witnesses, and sharpness
counterexamples for `WittVector.fontaineTheta R p` and `fontaineThetaInvertP R p`:

1. **Uniqueness, Teichmüller expansion, and `(p)`-adic continuity**: truncation mod `p ^ (n + 1)`,
   uniqueness on Teichmüller lifts, mod-`p` Frobenius compatibility, `(p)`-adic continuity,
   `fontaineThetaInvertP_algebraMap_eq`, and surjectivity under surjective `ModP R p` Frobenius.
2. **Untilt-of-`p` and cyclotomic distinguished elements**: `xiOfUntiltAssoc`, `xiOfUntiltP`,
   `xiCyclotomic`, and `xiCyclotomicTilde`, with distinguishedness, regularity, kernel criteria,
   cyclotomic division, and `φ([ε] - 1) = xiCyclotomicTilde ε * ([ε] - 1)`.
3. **Principal Kernel Criterion and valuation rings**: one-step division, `(p)`-adic approximation
   `ker(θ_R) = Ideal.span {ξ}`, valuation-ring specialization, and unit association.
4. **Localization, quotients, and jets**: `ThetaJetQuotient`, `thetaJetTransition`,
   `thetaQuotientEquiv`, `thetaInvertPQuotientEquiv`, `ker_fontaineThetaInvertP_eq_span_xi`, and
   `thetaJetGradedEquiv`.
5. **Classical witnesses and sharpness**: `ℤ_[p]`, `ZMod p`, `𝒪_{ℂ_p}`, and strict ideal inclusions
   `Ideal.span {ξ ^ 2} < ker(θ_R)` and `Ideal.span {p * ξ} < ker(θ_R)`.

## Main declarations

* `fontaineTheta_dvd_sub_teichmuller_sum`, `eq_fontaineTheta_of_apply_teichmuller`,
  `continuous_fontaineTheta_adic`, `surjective_fontaineTheta_and_invertP`.
* `xiOfUntiltAssoc`, `xiOfUntiltP`, `xiCyclotomic`, `xiCyclotomicTilde`,
  `mul_sub_one_xiCyclotomic`, `frobenius_teichmuller_sub_one_eq_mul`,
  `isDistinguished_xiCyclotomic`.
* `exists_eq_teichmuller_mul_add_p_mul_of_mem_ker`, `ker_fontaineTheta_eq_span_of_ker_coeff_zero`,
  `ker_fontaineTheta_eq_span_of_valuationIntegers`, `associated_of_ker_fontaineTheta_eq_span`.
* `ThetaJetQuotient`, `thetaQuotientEquiv`, `thetaInvertPQuotientEquiv`,
  `ker_fontaineThetaInvertP_eq_span_xi`, `thetaJetGradedEquiv`.
* `padicIntPreTiltEquiv`, `ker_fontaineTheta_padicInt`, `padicIntThetaEquiv`,
  `exists_padicComplex_theta_generators`, `span_sq_lt_ker_fontaineTheta`,
  `span_p_mul_lt_ker_fontaineTheta`, `sharpness_padicComplex_nonprimitive_generators`.
-/

public section

open Ideal WittVector
open scoped nonZeroDivisors

namespace PaperLib.FontaineTheory.ThetaKernel

/-- Local nontriviality instance on `PreTilt O p` whenever `(p : O)` is not a unit. -/
local instance instNontrivialPreTilt {O : Type*} [CommRing O] {p : ℕ} [hp : Fact p.Prime]
    [Fact ¬IsUnit (p : O)] : Nontrivial (PreTilt O p) :=
  CharP.nontrivial_of_char_ne_one hp.out.ne_one

/-! ### 0. Internal Pretilt and Distinguished-Regularity Helpers -/

section InternalHelpers

private lemma preTilt_ext {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
    {x y : PreTilt O p} (h : ∀ n, PreTilt.coeff n x = PreTilt.coeff n y) : x = y :=
  Perfection.ext h

private lemma preTilt_isUnit_iff_coeff_zero {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime]
    [Fact ¬IsUnit (p : O)] {x : PreTilt O p} :
    IsUnit x ↔ IsUnit (PreTilt.coeff 0 x) := by
  refine ⟨fun hx ↦ hx.map (PreTilt.coeff 0), fun hx ↦ ?_⟩
  have hunit (n : ℕ) : IsUnit (PreTilt.coeff n x) :=
    (isUnit_pow_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
      (Perfection.coeffMonoidHom_pow_p_pow_self x n ▸ hx)
  let y : PreTilt O p :=
    ⟨fun n ↦ ↑(hunit n).unit⁻¹, fun n ↦ (hunit n).mul_right_inj.mp <| by
      rw [← PreTilt.coeff_pow_p x n, ← mul_pow, (hunit (n + 1)).mul_val_inv, one_pow,
        PreTilt.coeff_pow_p, (hunit n).mul_val_inv]⟩
  have hy (n : ℕ) : PreTilt.coeff n y = ↑(hunit n).unit⁻¹ := rfl
  exact isUnit_iff_exists_inv.mpr ⟨y, preTilt_ext fun n ↦ by
    rw [map_mul, map_one, hy, (hunit n).mul_val_inv]⟩

private lemma frobenius_teichmuller_charP {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    [CharP S p] (a : S) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p (a ^ p) := by
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, _root_.frobenius_def]

private lemma isDistinguished_mem_nonZeroDivisors {p : ℕ} [Fact p.Prime] {S : Type*}
    [CommRing S] [CharP S p] [PerfectRing S p] {ξ : WittVector p S}
    (hξ : WittVector.IsDistinguished ξ) :
    ξ ∈ (WittVector p S)⁰ := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  have : IsReduced S := TauCeti.isReduced_of_perfectRing S p
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ
  set a := ξ.coeff 0
  have hstep {x : WittVector p S} (hx : ξ * x = 0) :
      ∃ x' : WittVector p S, x = p * x' ∧ ξ * x' = 0 := by
    obtain ⟨x', hx'⟩ : ∃ x' : WittVector p S,
        x = WittVector.teichmuller p (x.coeff 0) + p * x' := by
      simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, mul_one,
        WittVector.teichmullerCoeff_zero] using
          WittVector.exists_eq_sum_teichmullerCoeff_add_pow_mul x 1
    have hax₀ : a * x.coeff 0 = 0 := by
      simpa only [WittVector.mul_coeff_zero, WittVector.zero_coeff] using
        congrArg (WittVector.coeff · 0) hx
    have hteich : WittVector.teichmuller p a * WittVector.teichmuller p (x.coeff 0) = 0 := by
      rw [← map_mul, hax₀, WittVector.teichmuller_zero]
    have hp_prod :
        (u * WittVector.teichmuller p (x.coeff 0) + WittVector.teichmuller p a * x' + p * u * x') *
          (p : WittVector p S) = 0 := by
      have hexp :
          (WittVector.teichmuller p a + p * u) * (WittVector.teichmuller p (x.coeff 0) + p * x') =
            WittVector.teichmuller p a * WittVector.teichmuller p (x.coeff 0) +
              (u * WittVector.teichmuller p (x.coeff 0) +
                WittVector.teichmuller p a * x' + p * u * x') * p := by ring
      rw [← hu, ← hx', hx, hteich, zero_add] at hexp
      exact hexp.symm
    have hc0 : (u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0 = 0 := by
      simpa only [WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.teichmuller_coeff_zero, WittVector.coeff_p_zero, zero_mul, add_zero,
        WittVector.zero_coeff] using
          congrArg (WittVector.coeff · 0) (WittVector.eq_zero_of_p_mul_eq_zero _ hp_prod)
    have hsq : (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 = 0 := by
      calc
        (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 =
            x.coeff 0 * ((u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0) -
              (a * x.coeff 0) * x'.coeff 0 := by ring
        _ = 0 := by rw [hc0, hax₀, mul_zero, zero_mul, sub_zero]
    have hu0 : IsUnit ((u : WittVector p S).coeff 0) :=
      WittVector.isUnit_iff_isUnit_coeff_zero.mp u.isUnit
    have hx0 : x.coeff 0 = 0 :=
      IsNilpotent.eq_zero ⟨2, hu0.mul_right_inj.mp (hsq.trans (mul_zero _).symm)⟩
    have hx_eq : x = p * x' := by rw [hx', hx0, WittVector.teichmuller_zero, zero_add]
    exact ⟨x', hx_eq, WittVector.eq_zero_of_p_mul_eq_zero _ (by linear_combination hx - ξ * hx_eq)⟩
  have hpow (n : ℕ) : ∀ {x : WittVector p S}, ξ * x = 0 → (p : WittVector p S) ^ n ∣ x := by
    induction n with
    | zero =>
      intro x _
      rw [pow_zero]
      exact one_dvd x
    | succ n ih =>
      intro x hx
      obtain ⟨x', rfl, hx'⟩ := hstep hx
      exact pow_succ' (p : WittVector p S) n ▸ mul_dvd_mul_left _ (ih hx')
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
    IsHausdorff.haus (WittVector.isAdicCompleteIdealSpanP (p := p) (k := S)).toIsHausdorff x
      fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton]
  exact hpow n hx

private lemma mul_left_cancel_of_isDistinguished {p : ℕ} [Fact p.Prime] {S : Type*}
    [CommRing S] [CharP S p] [PerfectRing S p] {ξ a b : WittVector p S}
    (hξ : WittVector.IsDistinguished ξ) (h : ξ * a = ξ * b) : a = b := by
  have hsub : (a - b) * ξ = 0 := by rw [sub_mul, mul_comm a ξ, mul_comm b ξ, h, sub_self]
  have h0 : a - b = 0 :=
    (mul_right_mem_nonZeroDivisors_eq_zero_iff (isDistinguished_mem_nonZeroDivisors hξ)).mp hsub
  exact sub_eq_zero.mp h0

end InternalHelpers

/-! ### 1. Uniqueness, Teichmüller Approximation, and `(p)`-Adic Continuity of `θ_R` -/

section ThetaStructure

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- Truncated Teichmüller expansion of `WittVector.fontaineTheta R p w` modulo `(p : R) ^ (n + 1)`.
-/
theorem fontaineTheta_dvd_sub_teichmuller_sum (w : WittVector p (PreTilt R p)) (n : ℕ) :
    (p : R) ^ (n + 1) ∣
      WittVector.fontaineTheta R p w -
        ∑ i ≤ n, (((_root_.frobeniusEquiv (PreTilt R p) p).symm ^ i) (w.coeff i)).untilt *
          (p : R) ^ i := by
  obtain ⟨c, hc⟩ := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff (p := p) w n
  refine ⟨WittVector.fontaineTheta R p c, ?_⟩
  simpa only [map_sub, map_sum, map_mul, map_pow, map_natCast,
    WittVector.fontaineTheta_teichmuller] using congrArg (WittVector.fontaineTheta R p) hc

/-- **Uniqueness of Fontaine's `θ_R`**: `WittVector.fontaineTheta R p` is the unique ring
homomorphism `WittVector p (PreTilt R p) →+* R` sending `teichmuller p x` to `x.untilt`. -/
theorem eq_fontaineTheta_of_apply_teichmuller (f : WittVector p (PreTilt R p) →+* R)
    (hf : ∀ x : PreTilt R p, f (WittVector.teichmuller p x) = x.untilt) :
    f = WittVector.fontaineTheta R p := by
  ext w
  refine (IsHausdorff.eq_iff_smodEq (I := span {(p : R)})).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top]
  let qn : R →+* R ⧸ span {(p : R)} ^ n := Ideal.Quotient.mk (span {(p : R)} ^ n)
  suffices hcomp : qn.comp f = qn.comp (WittVector.fontaineTheta R p) by
    exact SModEq.idealQuotientMk.mpr (RingHom.congr_fun hcomp w)
  refine WittVector.eq_of_apply_teichmuller_eq _ _ ⟨n, ?_⟩ fun x ↦ ?_
  · rw [← map_natCast qn, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (mem_span_singleton_self (p : R)) n
  · simp only [RingHom.comp_apply, hf, WittVector.fontaineTheta_teichmuller]

/-- Modulo `(p : R)`, `fontaineTheta R p` intertwines Witt Frobenius with `x ↦ x ^ p`. -/
theorem mk_fontaineTheta_frobenius (w : WittVector p (PreTilt R p)) :
    Ideal.Quotient.mk (span {(p : R)}) (WittVector.fontaineTheta R p (WittVector.frobenius w)) =
      Ideal.Quotient.mk (span {(p : R)}) (WittVector.fontaineTheta R p w ^ p) := by
  rw [WittVector.mk_fontaineTheta, WittVector.coeff_frobenius_charP, map_pow,
    ← WittVector.mk_fontaineTheta, map_pow]

/-- Pushing forward `(p) ^ n` along `WittVector.fontaineTheta R p` gives `span {(p : R)} ^ n`. -/
theorem map_span_p_pow_fontaineTheta (n : ℕ) :
    Ideal.map (WittVector.fontaineTheta R p) (span {(p : WittVector p (PreTilt R p))} ^ n) =
      span {(p : R)} ^ n := by
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]

/-- **Topological `(p)`-adic continuity of Fontaine's `θ_R`** for the `(p)`-adic topologies. -/
theorem continuous_fontaineTheta_adic :
    @Continuous (WittVector p (PreTilt R p)) R
      (Ideal.adicTopology (span {(p : WittVector p (PreTilt R p))}))
      (Ideal.adicTopology (span {(p : R)})) (WittVector.fontaineTheta R p) := by
  let wW : WithIdeal (WittVector p (PreTilt R p)) := ⟨span {(p : WittVector p (PreTilt R p))}⟩
  let wR : WithIdeal R := ⟨span {(p : R)}⟩
  have hle : wW.i.map (WittVector.fontaineTheta R p) ≤ wR.i := by
    change Ideal.map (WittVector.fontaineTheta R p)
        (span {(p : WittVector p (PreTilt R p))}) ≤ span {(p : R)}
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact (WithIdeal.uniformContinuous_of_map_le (f := WittVector.fontaineTheta R p) hle).continuous

/-- Compatibility of `fontaineThetaInvertP R p` with `WittVector.fontaineTheta R p`. -/
theorem fontaineThetaInvertP_algebraMap_eq (w : WittVector p (PreTilt R p)) :
    fontaineThetaInvertP R p
        (algebraMap (WittVector p (PreTilt R p))
          (Localization.Away (p : WittVector p (PreTilt R p))) w) =
      algebraMap R (Localization.Away (p : R)) (WittVector.fontaineTheta R p w) :=
  IsLocalization.Away.lift_eq (p : WittVector p (PreTilt R p))
    (by simpa using IsLocalization.Away.algebraMap_isUnit (p : R)) w

/-- When Frobenius `x ↦ x ^ p` on `ModP R p` is surjective, both `WittVector.fontaineTheta R p` and
`fontaineThetaInvertP R p` are surjective ring homomorphisms. -/
theorem surjective_fontaineTheta_and_invertP
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p)) :
    Function.Surjective (WittVector.fontaineTheta R p) ∧
      Function.Surjective (fontaineThetaInvertP R p) := by
  have hsurj : Function.Surjective (WittVector.fontaineTheta R p) :=
    _root_.surjective_fontaineTheta hF
  refine ⟨hsurj, fun y ↦ ?_⟩
  obtain ⟨m, r, hyr⟩ := IsLocalization.Away.surj (p : R) y
  obtain ⟨w, rfl⟩ := hsurj r
  let jW := algebraMap (WittVector p (PreTilt R p))
    (Localization.Away (p : WittVector p (PreTilt R p)))
  let jR := algebraMap R (Localization.Away (p : R))
  obtain ⟨uW, huW⟩ :=
    (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (p : WittVector p (PreTilt R p)))
      (p : WittVector p (PreTilt R p))).pow m
  have hpR : IsUnit (jR (p : R) ^ m) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : R)) (p : R)).pow m
  have hmap_u : fontaineThetaInvertP R p ↑uW = jR (p : R) ^ m := by
    rw [huW, map_pow, fontaineThetaInvertP_algebraMap_eq,
      map_natCast (WittVector.fontaineTheta R p) p]
  refine ⟨jW w * ↑uW⁻¹, hpR.mul_left_inj.mp ?_⟩
  rw [hyr, ← hmap_u, ← map_mul, mul_assoc, uW.inv_mul, mul_one,
    fontaineThetaInvertP_algebraMap_eq]

end ThetaStructure

/-! ### 2. Fontaine Distinguished Elements and the Cyclotomic Generator -/

section DistinguishedGenerators

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]

/-- The degree-one distinguished Witt element `[wflat] - p * u`. -/
@[expose] noncomputable def xiOfUntiltAssoc (wflat : PreTilt R p)
    (u : (WittVector p (PreTilt R p))ˣ) : WittVector p (PreTilt R p) :=
  WittVector.teichmuller p wflat - (p : WittVector p (PreTilt R p)) * u

/-- Defining formula for `xiOfUntiltAssoc`. -/
theorem xiOfUntiltAssoc_def (wflat : PreTilt R p) (u : (WittVector p (PreTilt R p))ˣ) :
    xiOfUntiltAssoc wflat u =
      WittVector.teichmuller p wflat - (p : WittVector p (PreTilt R p)) * u := rfl

/-- Fontaine's canonical untilt-of-`p` distinguished Witt element `ξ_p(wflat) = [wflat] - p`. -/
@[expose] noncomputable def xiOfUntiltP (wflat : PreTilt R p) : WittVector p (PreTilt R p) :=
  WittVector.teichmuller p wflat - p

/-- Defining formula for `xiOfUntiltP`. -/
theorem xiOfUntiltP_def (wflat : PreTilt R p) :
    xiOfUntiltP wflat = WittVector.teichmuller p wflat - p := rfl

/-- `xiOfUntiltP wflat` is the `u = 1` specialization of `xiOfUntiltAssoc`. -/
theorem xiOfUntiltP_eq_xiOfUntiltAssoc_one (wflat : PreTilt R p) :
    xiOfUntiltP wflat = xiOfUntiltAssoc wflat 1 := by simp [xiOfUntiltP, xiOfUntiltAssoc]

/-- Fontaine's cyclotomic distinguished Witt element `ξ_cyc(ε) = ∑_{i=0}^{p-1} [ε^{1/p}] ^ i`. -/
@[expose] noncomputable def xiCyclotomic (ε : PreTilt R p) : WittVector p (PreTilt R p) :=
  ∑ i ∈ Finset.range p,
    WittVector.teichmuller p ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε) ^ i

/-- Defining formula for `xiCyclotomic`. -/
theorem xiCyclotomic_def (ε : PreTilt R p) :
    xiCyclotomic ε = ∑ i ∈ Finset.range p,
      WittVector.teichmuller p ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε) ^ i := rfl

/-- The Frobenius-shifted cyclotomic Witt element `ξ̃(ε) = ∑_{i=0}^{p-1} [ε] ^ i`. -/
@[expose] noncomputable def xiCyclotomicTilde (ε : PreTilt R p) : WittVector p (PreTilt R p) :=
  ∑ i ∈ Finset.range p, WittVector.teichmuller p ε ^ i

/-- Defining formula for `xiCyclotomicTilde`. -/
theorem xiCyclotomicTilde_def (ε : PreTilt R p) :
    xiCyclotomicTilde ε = ∑ i ∈ Finset.range p, WittVector.teichmuller p ε ^ i := rfl

/-- The zeroth Witt coordinate of `xiOfUntiltAssoc wflat u` is `wflat`. -/
@[simp]
theorem xiOfUntiltAssoc_coeff_zero (wflat : PreTilt R p) (u : (WittVector p (PreTilt R p))ˣ) :
    (xiOfUntiltAssoc wflat u).coeff 0 = wflat := by
  have heq : xiOfUntiltAssoc wflat u =
      WittVector.teichmuller p wflat + (p : WittVector p (PreTilt R p)) * (-↑u) := by
    rw [xiOfUntiltAssoc_def, mul_neg, sub_eq_add_neg]
  rw [heq, WittVector.teichmuller_add_p_mul_coeff_zero]

/-- The zeroth Witt coordinate of `xiOfUntiltP wflat` is `wflat`. -/
@[simp]
theorem xiOfUntiltP_coeff_zero (wflat : PreTilt R p) :
    (xiOfUntiltP wflat).coeff 0 = wflat := by
  rw [xiOfUntiltP_eq_xiOfUntiltAssoc_one, xiOfUntiltAssoc_coeff_zero]

/-- For every `wflat` and Witt unit `u`, `xiOfUntiltAssoc wflat u` is distinguished. -/
theorem isDistinguished_xiOfUntiltAssoc (wflat : PreTilt R p)
    (u : (WittVector p (PreTilt R p))ˣ) :
    WittVector.IsDistinguished (xiOfUntiltAssoc wflat u) := by
  have heq : xiOfUntiltAssoc wflat u =
      WittVector.teichmuller p wflat + (p : WittVector p (PreTilt R p)) * (-↑u) := by
    rw [xiOfUntiltAssoc_def, mul_neg, sub_eq_add_neg]
  rw [heq, WittVector.isDistinguished_teichmuller_add_p_mul_iff,
    ← WittVector.isUnit_iff_isUnit_coeff_zero]
  exact u.isUnit.neg

/-- For every `wflat : PreTilt R p`, `xiOfUntiltP wflat = [wflat] - p` is distinguished. -/
theorem isDistinguished_xiOfUntiltP (wflat : PreTilt R p) :
    WittVector.IsDistinguished (xiOfUntiltP wflat) := by
  rw [xiOfUntiltP_eq_xiOfUntiltAssoc_one]
  exact isDistinguished_xiOfUntiltAssoc wflat 1

/-- Every `xiOfUntiltAssoc wflat u` is a non-zero-divisor in `WittVector p (PreTilt R p)`. -/
theorem xiOfUntiltAssoc_mem_nonZeroDivisors (wflat : PreTilt R p)
    (u : (WittVector p (PreTilt R p))ˣ) :
    xiOfUntiltAssoc wflat u ∈ (WittVector p (PreTilt R p))⁰ :=
  isDistinguished_mem_nonZeroDivisors (isDistinguished_xiOfUntiltAssoc wflat u)

/-- Every `xiOfUntiltP wflat` is a non-zero-divisor in `WittVector p (PreTilt R p)`. -/
theorem xiOfUntiltP_mem_nonZeroDivisors (wflat : PreTilt R p) :
    xiOfUntiltP wflat ∈ (WittVector p (PreTilt R p))⁰ :=
  isDistinguished_mem_nonZeroDivisors (isDistinguished_xiOfUntiltP wflat)

/-- Witt Frobenius maps `xiCyclotomic ε` to `xiCyclotomicTilde ε`. -/
@[simp]
theorem frobenius_xiCyclotomic (ε : PreTilt R p) :
    WittVector.frobenius (xiCyclotomic ε) = xiCyclotomicTilde ε := by
  rw [xiCyclotomic_def, xiCyclotomicTilde_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, frobenius_teichmuller_charP, _root_.frobeniusEquiv_symm_pow_p]

/-- **Cyclotomic division identity**: `([ε^{1/p}] - 1) * xiCyclotomic ε = [ε] - 1`. -/
theorem mul_sub_one_xiCyclotomic (ε : PreTilt R p) :
    (WittVector.teichmuller p ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε) - 1) *
        xiCyclotomic ε = WittVector.teichmuller p ε - 1 := by
  rw [mul_comm, xiCyclotomic_def, geom_sum_mul, ← map_pow, _root_.frobeniusEquiv_symm_pow_p]

/-- **Frobenius factorization relation**: `φ([ε] - 1) = xiCyclotomicTilde ε * ([ε] - 1)`. -/
theorem frobenius_teichmuller_sub_one_eq_mul (ε : PreTilt R p) :
    WittVector.frobenius (WittVector.teichmuller p ε - 1) =
      xiCyclotomicTilde ε * (WittVector.teichmuller p ε - 1) := by
  rw [map_sub, map_one, frobenius_teichmuller_charP, map_pow, xiCyclotomicTilde_def, geom_sum_mul]

private lemma geom_sum_eq_sub_one_pow_charP {S : Type*} [CommRing S] [CharP S p] (x : S) :
    ∑ i ∈ Finset.range p, x ^ i = (x - 1) ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  let X : Polynomial (ZMod p) := Polynomial.X
  have hX_ne : X - 1 ≠ 0 := Polynomial.X_sub_C_ne_zero (1 : ZMod p)
  have hpoly : (∑ i ∈ Finset.range p, X ^ i) * (X - 1) = (X - 1) ^ (p - 1) * (X - 1) := by
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le, sub_pow_char, one_pow]
  have heq : ∑ i ∈ Finset.range p, X ^ i = (X - 1) ^ (p - 1) := mul_right_cancel₀ hX_ne hpoly
  let ev : Polynomial (ZMod p) →+* S :=
    (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (ZMod.castHom dvd_rfl S))
  have hevX : ev X = x := by
    simp only [ev, X, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom,
      Polynomial.map_X, Polynomial.eval_X]
  simpa only [map_sum, map_pow, map_sub, map_one, hevX] using congrArg ev heq

/-- In characteristic `p`, `(xiCyclotomic ε).coeff 0 = (ε^{1/p} - 1) ^ (p - 1)`. -/
@[simp]
theorem xiCyclotomic_coeff_zero (ε : PreTilt R p) :
    (xiCyclotomic ε).coeff 0 =
      ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε - 1) ^ (p - 1) := by
  rw [← WittVector.constantCoeff_apply, xiCyclotomic_def, map_sum]
  have hsum : (∑ i ∈ Finset.range p, WittVector.constantCoeff
      (WittVector.teichmuller p ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε) ^ i)) =
        ∑ i ∈ Finset.range p, ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε) ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [hsum, geom_sum_eq_sub_one_pow_charP]

/-- The zeroth Witt coordinate of `xiCyclotomicTilde ε` equals `(ε - 1) ^ (p - 1)`. -/
@[simp]
theorem xiCyclotomicTilde_coeff_zero (ε : PreTilt R p) :
    (xiCyclotomicTilde ε).coeff 0 = (ε - 1) ^ (p - 1) := by
  rw [← WittVector.constantCoeff_apply, xiCyclotomicTilde_def, map_sum]
  have hsum : (∑ i ∈ Finset.range p, WittVector.constantCoeff (WittVector.teichmuller p ε ^ i)) =
      ∑ i ∈ Finset.range p, ε ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [hsum, geom_sum_eq_sub_one_pow_charP]

/-- Whenever `PreTilt.coeff 0 ε = 1`, `xiCyclotomic ε` is distinguished. -/
theorem isDistinguished_xiCyclotomic_of_coeff_zero_eq_one {ε : PreTilt R p}
    (hε0 : PreTilt.coeff 0 ε = 1) :
    WittVector.IsDistinguished (xiCyclotomic ε) := by
  let a : PreTilt R p := (_root_.frobeniusEquiv (PreTilt R p) p).symm ε
  let x : PreTilt R p := a - 1
  let q : PreTilt R p →+* PreTilt R p ⧸ span {x} := Ideal.Quotient.mk (span {x})
  have hqa : q a = 1 := sub_eq_zero.mp <| by
    rw [← map_one q, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self x)
  have hmap : WittVector.map q (xiCyclotomic ε) = (p : WittVector p (PreTilt R p ⧸ span {x})) := by
    rw [xiCyclotomic_def, map_sum]
    have h1 : (∑ i ∈ Finset.range p, WittVector.map q (WittVector.teichmuller p a ^ i)) =
        ∑ _ ∈ Finset.range p, (1 : WittVector p (PreTilt R p ⧸ span {x})) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_pow, WittVector.map_teichmuller, hqa, map_one, one_pow]
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_one]
  let f : ZMod p →+* PreTilt R p ⧸ span {x} := q.comp (ZMod.castHom dvd_rfl (PreTilt R p))
  have hp1 : ((p : WittVector p (PreTilt R p ⧸ span {x}))).coeff 1 = 1 := by
    have hfp : WittVector.map f (p : WittVector p (ZMod p)) = p := map_natCast _ p
    rw [← hfp, WittVector.map_coeff, WittVector.coeff_p_one, map_one]
  have hmem : (xiCyclotomic ε).coeff 1 - 1 ∈ span {x} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    exact sub_eq_zero.mpr (by rw [← WittVector.map_coeff, hmap, hp1])
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hmem
  have hc1 : (xiCyclotomic ε).coeff 1 = 1 + x * c := by linear_combination hc
  rw [WittVector.isDistinguished_iff, preTilt_isUnit_iff_coeff_zero, hc1, map_add, map_one,
    map_mul]
  let z : ModP R p := PreTilt.coeff 0 x * PreTilt.coeff 0 c
  have hxp : PreTilt.coeff 0 x ^ p = 0 := by
    change PreTilt.coeff 0 (a - 1) ^ p = 0
    rw [← map_pow, sub_pow_char, one_pow, _root_.frobeniusEquiv_symm_pow_p, map_sub, map_one, hε0,
      sub_self]
  have hnegp : (-z) ^ p = 0 := by
    dsimp only [z]
    rw [neg_pow, mul_pow, hxp, zero_mul, mul_zero]
  refine isUnit_iff_exists_inv.mpr ⟨∑ i ∈ Finset.range p, (-z) ^ i, ?_⟩
  have hgeom := mul_geom_sum (-z) p
  rw [hnegp, zero_sub] at hgeom
  linear_combination -hgeom

section CompleteTarget

variable [IsAdicComplete (span {(p : R)}) R]

/-- Evaluation of `WittVector.fontaineTheta R p` on `xiOfUntiltAssoc wflat u`. -/
@[simp]
theorem fontaineTheta_xiOfUntiltAssoc (wflat : PreTilt R p) (u : (WittVector p (PreTilt R p))ˣ) :
    WittVector.fontaineTheta R p (xiOfUntiltAssoc wflat u) =
      wflat.untilt - (p : R) * WittVector.fontaineTheta R p u := by
  rw [xiOfUntiltAssoc_def, map_sub, map_mul, map_natCast, WittVector.fontaineTheta_teichmuller]

/-- Evaluation of `WittVector.fontaineTheta R p` on `xiOfUntiltP wflat = [wflat] - p`. -/
@[simp]
theorem fontaineTheta_xiOfUntiltP (wflat : PreTilt R p) :
    WittVector.fontaineTheta R p (xiOfUntiltP wflat) = wflat.untilt - p := by
  rw [xiOfUntiltP_def, map_sub, map_natCast, WittVector.fontaineTheta_teichmuller]

/-- `xiOfUntiltP wflat` lies in `ker(fontaineTheta R p)` if and only if `wflat.untilt = p`. -/
theorem xiOfUntiltP_mem_ker_iff (wflat : PreTilt R p) :
    xiOfUntiltP wflat ∈ RingHom.ker (WittVector.fontaineTheta R p) ↔ wflat.untilt = p := by
  rw [RingHom.mem_ker, fontaineTheta_xiOfUntiltP, sub_eq_zero]

/-- Whenever `wflat.untilt = p`, `xiOfUntiltP wflat` belongs to `ker(fontaineTheta R p)`. -/
theorem xiOfUntiltP_mem_ker {wflat : PreTilt R p} (hw : wflat.untilt = p) :
    xiOfUntiltP wflat ∈ RingHom.ker (WittVector.fontaineTheta R p) :=
  (xiOfUntiltP_mem_ker_iff wflat).mpr hw

/-- For every distinguished `ξ ∈ ker(fontaineTheta R p)`, `(ξ.coeff 0).untilt` equals `p` times a
unit of `R`. -/
theorem untilt_coeff_zero_eq_p_mul_unit_of_isDistinguished_mem_ker
    {ξ : WittVector p (PreTilt R p)} (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ_ker : ξ ∈ RingHom.ker (WittVector.fontaineTheta R p)) :
    ∃ v : Rˣ, (ξ.coeff 0).untilt = (p : R) * v := by
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθ : WittVector.fontaineTheta R p ξ = 0 := RingHom.mem_ker.mp hξ_ker
  rw [hu, map_add, map_mul, map_natCast, WittVector.fontaineTheta_teichmuller] at hθ
  refine ⟨-(Units.map (WittVector.fontaineTheta R p).toMonoidHom u), ?_⟩
  change (ξ.coeff 0).untilt = (p : R) * (-WittVector.fontaineTheta R p u)
  linear_combination hθ

/-- Evaluation of `WittVector.fontaineTheta R p` on `xiCyclotomic ε`. -/
@[simp]
theorem fontaineTheta_xiCyclotomic (ε : PreTilt R p) :
    WittVector.fontaineTheta R p (xiCyclotomic ε) =
      ∑ i ∈ Finset.range p, (((_root_.frobeniusEquiv (PreTilt R p) p).symm ε).untilt) ^ i := by
  rw [xiCyclotomic_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, WittVector.fontaineTheta_teichmuller]

/-- Evaluation of `WittVector.fontaineTheta R p` on `xiCyclotomicTilde ε`. -/
@[simp]
theorem fontaineTheta_xiCyclotomicTilde (ε : PreTilt R p) :
    WittVector.fontaineTheta R p (xiCyclotomicTilde ε) =
      ∑ i ∈ Finset.range p, ε.untilt ^ i := by
  rw [xiCyclotomicTilde_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, WittVector.fontaineTheta_teichmuller]

/-- `xiCyclotomic ε` lies in `ker(fontaineTheta R p)` iff `∑_{i=0}^{p-1} ((ε^{1/p})♯) ^ i = 0`. -/
theorem xiCyclotomic_mem_ker_iff (ε : PreTilt R p) :
    xiCyclotomic ε ∈ RingHom.ker (WittVector.fontaineTheta R p) ↔
      (∑ i ∈ Finset.range p,
        (((_root_.frobeniusEquiv (PreTilt R p) p).symm ε).untilt) ^ i) = 0 := by
  rw [RingHom.mem_ker, fontaineTheta_xiCyclotomic]

/-- If `ε.untilt = 1` and `((ε^{1/p}).untilt - 1)` is a non-zero-divisor in `R`, then
`xiCyclotomic ε` lies in `RingHom.ker (WittVector.fontaineTheta R p)`. -/
theorem xiCyclotomic_mem_ker_of_untilt_eq_one {ε : PreTilt R p} (hε : ε.untilt = 1)
    (hreg : ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε).untilt - 1 ∈ R⁰) :
    xiCyclotomic ε ∈ RingHom.ker (WittVector.fontaineTheta R p) := by
  rw [xiCyclotomic_mem_ker_iff]
  let ζ : R := ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε).untilt
  have hζp : ζ ^ p = 1 := by
    dsimp only [ζ]
    rw [← map_pow, _root_.frobeniusEquiv_symm_pow_p, hε]
  exact mem_nonZeroDivisors_iff_right.mp hreg _ (by rw [geom_sum_mul, hζp, sub_self])

/-- Whenever `ε.untilt = 1`, `xiCyclotomic ε` is distinguished in `WittVector p (PreTilt R p)`. -/
theorem isDistinguished_xiCyclotomic {ε : PreTilt R p} (hε : ε.untilt = 1) :
    WittVector.IsDistinguished (xiCyclotomic ε) :=
  isDistinguished_xiCyclotomic_of_coeff_zero_eq_one <| by
    rw [← PreTilt.mk_untilt_eq_coeff_zero, hε, map_one]

/-- Whenever `ε.untilt = 1`, `xiCyclotomic ε` is a non-zero-divisor in
`WittVector p (PreTilt R p)`. -/
theorem xiCyclotomic_mem_nonZeroDivisors {ε : PreTilt R p} (hε : ε.untilt = 1) :
    xiCyclotomic ε ∈ (WittVector p (PreTilt R p))⁰ :=
  isDistinguished_mem_nonZeroDivisors (isDistinguished_xiCyclotomic hε)

end CompleteTarget

end DistinguishedGenerators

/-! ### 3. The Principal Kernel Criterion via `p`-Adic Approximation -/

section PrincipalKernel

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- **One-step division in `ker(θ_R)`**: if `(p : R)` is a non-zero-divisor on `R`,
`ξ ∈ ker(fontaineTheta R p)`, and every `y : PreTilt R p` with `PreTilt.coeff 0 y = 0` is divisible
by `ξ.coeff 0`, then every `z ∈ ker(fontaineTheta R p)` decomposes as `z = [q] * ξ + p * z'` with
`z' ∈ ker(fontaineTheta R p)`. -/
theorem exists_eq_teichmuller_mul_add_p_mul_of_mem_ker (hp_reg : (p : R) ∈ R⁰)
    {ξ : WittVector p (PreTilt R p)} (hξ_ker : ξ ∈ RingHom.ker (WittVector.fontaineTheta R p))
    (hdiv : ∀ y : PreTilt R p, PreTilt.coeff 0 y = 0 → ξ.coeff 0 ∣ y)
    {z : WittVector p (PreTilt R p)} (hz : z ∈ RingHom.ker (WittVector.fontaineTheta R p)) :
    ∃ (q : PreTilt R p) (z' : WittVector p (PreTilt R p)),
      z = WittVector.teichmuller p q * ξ + (p : WittVector p (PreTilt R p)) * z' ∧
        z' ∈ RingHom.ker (WittVector.fontaineTheta R p) := by
  have hz0 : PreTilt.coeff 0 (z.coeff 0) = 0 := by
    rw [← WittVector.mk_fontaineTheta, RingHom.mem_ker.mp hz, map_zero]
  obtain ⟨q, hq⟩ := hdiv (z.coeff 0) hz0
  have hsub0 : (z - WittVector.teichmuller p q * ξ).coeff 0 = 0 := by
    rw [WittVector.sub_coeff_zero, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
      hq, mul_comm, sub_self]
  obtain ⟨z', hz'⟩ :=
    mem_span_singleton.mp ((WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr hsub0)
  have hdecomp : z = WittVector.teichmuller p q * ξ + (p : WittVector p (PreTilt R p)) * z' := by
    linear_combination hz'
  refine ⟨q, z', hdecomp, RingHom.mem_ker.mpr ?_⟩
  have hθz : WittVector.fontaineTheta R p z = 0 := RingHom.mem_ker.mp hz
  rw [hdecomp, map_add, map_mul, map_mul, map_natCast, RingHom.mem_ker.mp hξ_ker, mul_zero,
    zero_add] at hθz
  exact mem_nonZeroDivisors_iff_left.mp hp_reg _ hθz

/-- **Principal Kernel Criterion for Fontaine's `θ_R`**: if `(p : R)` is a non-zero-divisor on `R`,
`ξ ∈ ker(fontaineTheta R p)`, and `RingHom.ker (PreTilt.coeff 0) ≤ Ideal.span {ξ.coeff 0}`, then
`RingHom.ker (WittVector.fontaineTheta R p) = Ideal.span {ξ}`. -/
theorem ker_fontaineTheta_eq_span_of_ker_coeff_zero (hp_reg : (p : R) ∈ R⁰)
    {ξ : WittVector p (PreTilt R p)} (hξ_ker : ξ ∈ RingHom.ker (WittVector.fontaineTheta R p))
    (hker0 : RingHom.ker (PreTilt.coeff (O := R) (p := p) 0) ≤ span {ξ.coeff 0}) :
    RingHom.ker (WittVector.fontaineTheta R p) = span {ξ} := by
  have hdiv : ∀ y : PreTilt R p, PreTilt.coeff 0 y = 0 → ξ.coeff 0 ∣ y := fun y hy ↦
    mem_span_singleton.mp (hker0 (RingHom.mem_ker.mpr hy))
  refine le_antisymm (fun x hx ↦ ?_) ((span_singleton_le_iff_mem _).mpr hξ_ker)
  classical
  let K := RingHom.ker (WittVector.fontaineTheta R p)
  let step : {z : WittVector p (PreTilt R p) // z ∈ K} →
      PreTilt R p × {z : WittVector p (PreTilt R p) // z ∈ K} := fun z ↦
    let h := exists_eq_teichmuller_mul_add_p_mul_of_mem_ker hp_reg hξ_ker hdiv z.2
    (h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2⟩)
  have hstep (z : {z : WittVector p (PreTilt R p) // z ∈ K}) :
      z.1 = WittVector.teichmuller p (step z).1 * ξ +
        (p : WittVector p (PreTilt R p)) * (step z).2.1 :=
    (exists_eq_teichmuller_mul_add_p_mul_of_mem_ker
      hp_reg hξ_ker hdiv z.2).choose_spec.choose_spec.1
  let zSeq : ℕ → {z : WittVector p (PreTilt R p) // z ∈ K} :=
    fun n ↦ Nat.rec ⟨x, hx⟩ (fun _ cur ↦ (step cur).2) n
  let qSeq : ℕ → PreTilt R p := fun n ↦ (step (zSeq n)).1
  let sSeq : ℕ → WittVector p (PreTilt R p) := fun n ↦
    ∑ i ∈ Finset.range n, WittVector.teichmuller p (qSeq i) * (p : WittVector p (PreTilt R p)) ^ i
  have hrem (n : ℕ) : x = sSeq n * ξ + (p : WittVector p (PreTilt R p)) ^ n * (zSeq n).1 := by
    induction n with
    | zero => simp [sSeq, zSeq]
    | succ n ih =>
      rw [ih, hstep (zSeq n)]
      simp only [sSeq, Finset.sum_range_succ, pow_succ]
      ring
  let Ip : Ideal (WittVector p (PreTilt R p)) := span {(p : WittVector p (PreTilt R p))}
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      sSeq m ≡ sSeq n [SMOD Ip ^ m • (⊤ : Ideal (WittVector p (PreTilt R p)))] := by
    intro m n hmn
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff : sSeq m - sSeq (m + (k + 1)) = (sSeq m - sSeq (m + k)) -
          WittVector.teichmuller p (qSeq (m + k)) *
            (p : WittVector p (PreTilt R p)) ^ (m + k) := by
        simp only [sSeq, ← add_assoc, Finset.sum_range_succ]
        ring
      rw [hdiff]
      refine Ideal.sub_mem _ ih (Ideal.mul_mem_left _ _ ?_)
      rw [pow_add]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (mem_span_singleton_self _) m)
  obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := Ip) (M := WittVector p (PreTilt R p)) sSeq hcauchy
  have hxy : x - y * ξ = 0 := by
    refine IsHausdorff.haus (I := Ip)
        (WittVector.isAdicCompleteIdealSpanP (p := p) (k := PreTilt R p)).toIsHausdorff
        (x - y * ξ) fun n ↦ ?_
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero]
    have hyn : sSeq n - y ∈ Ip ^ n := by
      have h := hy n
      rwa [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at h
    have hsplit : x - y * ξ =
        (p : WittVector p (PreTilt R p)) ^ n * (zSeq n).1 + (sSeq n - y) * ξ := by
      rw [hrem n]
      ring
    rw [hsplit]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (mem_span_singleton_self _) n))
      (Ideal.mul_mem_right ξ _ hyn)
  exact mem_span_singleton.mpr ⟨y, by linear_combination hxy⟩

/-- Specialization of the Principal Kernel Criterion to `xiOfUntiltP wflat = [wflat] - p`. -/
theorem ker_fontaineTheta_eq_span_xiOfUntiltP (hp_reg : (p : R) ∈ R⁰) {wflat : PreTilt R p}
    (hw : wflat.untilt = p)
    (hker0 : RingHom.ker (PreTilt.coeff (O := R) (p := p) 0) ≤ span {wflat}) :
    RingHom.ker (WittVector.fontaineTheta R p) = span {xiOfUntiltP wflat} := by
  refine ker_fontaineTheta_eq_span_of_ker_coeff_zero hp_reg (xiOfUntiltP_mem_ker hw) ?_
  rwa [xiOfUntiltP_coeff_zero]

/-- **Uniqueness of regular kernel generators up to Witt units**: if
`ker(fontaineTheta R p) = Ideal.span {ξ} = Ideal.span {η}` and `ξ` is distinguished, then `ξ` and
`η` are associated in `WittVector p (PreTilt R p)`. -/
theorem associated_of_ker_fontaineTheta_eq_span {ξ η : WittVector p (PreTilt R p)}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ})
    (hη : RingHom.ker (WittVector.fontaineTheta R p) = span {η}) :
    Associated ξ η := by
  have hη_mem : η ∈ span {ξ} := by
    rw [← hξ, hη]
    exact mem_span_singleton_self η
  have hξ_mem : ξ ∈ span {η} := by
    rw [← hη, hξ]
    exact mem_span_singleton_self ξ
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hη_mem
  obtain ⟨b, hb⟩ := mem_span_singleton.mp hξ_mem
  have hab1 : a * b = 1 := mul_left_cancel_of_isDistinguished hξ_dist <| by
    rw [← mul_assoc, ← ha, ← hb, mul_one]
  have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b, hab1⟩
  exact ⟨hu.unit, by rw [IsUnit.unit_spec, ha.symm]⟩

end PrincipalKernel

/-! ### 3b. Valuation-Ring Principal Kernel Specialization (Fontaine 1994 and Brinon–Conrad) -/

section ValuationRingPrincipalKernel

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀) {O : Type*} [CommRing O] [Algebra O K]
  {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]

omit [Fact p.Prime] [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O] in
private lemma natCast_mem_nonZeroDivisors_of_valuationIntegers
    (hv : v.Integers O) (hpK : (p : K) ≠ 0) : (p : O) ∈ O⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun r hr ↦ hv.hom_inj ?_
  have hmul : (p : K) * algebraMap O K r = 0 := by
    rw [← map_natCast (algebraMap O K) p, ← map_mul, hr, map_zero]
  simpa only [map_zero] using (mul_eq_zero.mp hmul).resolve_left hpK

/-- Over the valuation ring `O` of `v : K → Γ₀` with `(p : K) ≠ 0`, every distinguished
`ξ ∈ ker(fontaineTheta O p)` satisfies `RingHom.ker (PreTilt.coeff 0) = Ideal.span {ξ.coeff 0}`. -/
theorem ker_coeff_zero_eq_span_of_valuationIntegers (hv : v.Integers O) (hpK : (p : K) ≠ 0)
    {ξ : WittVector p (PreTilt O p)} (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ_ker : ξ ∈ RingHom.ker (WittVector.fontaineTheta O p)) :
    RingHom.ker (PreTilt.coeff (O := O) (p := p) 0) = span {ξ.coeff 0} := by
  have hp : p.Prime := Fact.out
  refine le_antisymm (fun y hy ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
  · rw [RingHom.mem_ker] at hy
    obtain ⟨u, hu⟩ := untilt_coeff_zero_eq_p_mul_unit_of_isDistinguished_mem_ker hξ_dist hξ_ker
    let sharpN : PreTilt O p → ℕ → O := fun z n ↦
      (((_root_.frobeniusEquiv (PreTilt O p) p).symm^[n]) z).untilt
    have hsharp_step (z : PreTilt O p) (n : ℕ) : sharpN z (n + 1) ^ p = sharpN z n := by
      dsimp only [sharpN]
      rw [← map_pow, Function.iterate_succ_apply', _root_.frobeniusEquiv_symm_pow_p]
    have hsharp_pow (z : PreTilt O p) (n : ℕ) : sharpN z n ^ p ^ n = z.untilt :=
      PreTilt.untilt_iterate_frobeniusEquiv_symm_pow z n
    have hsharp_mod (z : PreTilt O p) (n : ℕ) :
        Ideal.Quotient.mk (span {(p : O)}) (sharpN z n) = PreTilt.coeff n z := by
      dsimp only [sharpN]
      rw [PreTilt.mk_untilt_eq_coeff_zero, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]
    have hy_dvd_p : (p : O) ∣ y.untilt := by
      rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, PreTilt.mk_untilt_eq_coeff_zero]
      exact hy
    have hy_dvd_ξ0 : (ξ.coeff 0).untilt ∣ y.untilt := by
      obtain ⟨c, hc⟩ := hy_dvd_p
      refine ⟨↑u⁻¹ * c, ?_⟩
      rw [hu, hc]
      calc
        (p : O) * c = (p : O) * ((u : O) * ↑u⁻¹) * c := by rw [u.mul_inv, mul_one]
        _ = (p : O) * (u : O) * (↑u⁻¹ * c) := by ring
    have hv_le0 : v (algebraMap O K y.untilt) ≤ v (algebraMap O K (ξ.coeff 0).untilt) :=
      hv.le_iff_dvd.mpr hy_dvd_ξ0
    have hπ_ne (n : ℕ) : algebraMap O K (sharpN (ξ.coeff 0) n) ≠ 0 := by
      intro h0
      have hpow0 : algebraMap O K (ξ.coeff 0).untilt = 0 := by
        rw [← hsharp_pow (ξ.coeff 0) n, map_pow, h0, zero_pow (pow_ne_zero n hp.ne_zero)]
      rw [hu, map_mul, map_natCast] at hpow0
      have hu_ne : algebraMap O K (u : O) ≠ 0 := fun hu0 ↦ one_ne_zero (α := K) <| by
        calc
          (1 : K) = algebraMap O K ((u : O) * ↑u⁻¹) := by rw [u.mul_inv, map_one]
          _ = algebraMap O K (u : O) * algebraMap O K (↑u⁻¹ : O) := map_mul _ _ _
          _ = 0 := by rw [hu0, zero_mul]
      exact (mul_ne_zero hpK hu_ne) hpow0
    have hdvd_n (n : ℕ) : sharpN (ξ.coeff 0) n ∣ sharpN y n := by
      rw [← hv.le_iff_dvd]
      have hpow_le : v (algebraMap O K (sharpN y n)) ^ p ^ n ≤
          v (algebraMap O K (sharpN (ξ.coeff 0) n)) ^ p ^ n := by
        simpa only [← v.map_pow, ← map_pow, hsharp_pow] using hv_le0
      by_contra! hlt
      exact not_lt_of_ge hpow_le (pow_lt_pow_left₀ hlt zero_le (pow_ne_zero n hp.ne_zero))
    choose b hb using hdvd_n
    have hb_compat (n : ℕ) : b (n + 1) ^ p = b n := by
      apply hv.hom_inj
      refine mul_left_cancel₀ (hπ_ne n) ?_
      calc
        algebraMap O K (sharpN (ξ.coeff 0) n) * algebraMap O K (b (n + 1) ^ p)
          = algebraMap O K (sharpN (ξ.coeff 0) (n + 1) ^ p * b (n + 1) ^ p) := by
              rw [← map_mul, hsharp_step]
        _ = algebraMap O K ((sharpN (ξ.coeff 0) (n + 1) * b (n + 1)) ^ p) := by rw [mul_pow]
        _ = algebraMap O K (sharpN y (n + 1) ^ p) := by rw [← hb (n + 1)]
        _ = algebraMap O K (sharpN y n) := by rw [hsharp_step]
        _ = algebraMap O K (sharpN (ξ.coeff 0) n) * algebraMap O K (b n) := by rw [hb n, map_mul]
    let q : PreTilt O p :=
      ⟨fun n ↦ Ideal.Quotient.mk (span {(p : O)}) (b n), fun n ↦ by rw [← map_pow, hb_compat n]⟩
    refine mem_span_singleton.mpr ⟨q, preTilt_ext fun n ↦ ?_⟩
    have hqn : PreTilt.coeff n q = Ideal.Quotient.mk (span {(p : O)}) (b n) := rfl
    rw [map_mul, hqn, ← hsharp_mod (ξ.coeff 0) n, ← map_mul, ← hb n, hsharp_mod y n]
  · rw [RingHom.mem_ker, ← WittVector.mk_fontaineTheta, RingHom.mem_ker.mp hξ_ker, map_zero]

/-- **Valuation-Ring Principal Kernel Theorem (Fontaine 1994 and Brinon–Conrad Prop. 4.3.4)**:
over any `(p)`-adically complete valuation ring `O` of `K` with `(p : K) ≠ 0`, every distinguished
`ξ ∈ ker(fontaineTheta O p)` satisfies `RingHom.ker (WittVector.fontaineTheta O p) = span {ξ}`. -/
theorem ker_fontaineTheta_eq_span_of_valuationIntegers (hv : v.Integers O) (hpK : (p : K) ≠ 0)
    {ξ : WittVector p (PreTilt O p)} (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ_ker : ξ ∈ RingHom.ker (WittVector.fontaineTheta O p)) :
    RingHom.ker (WittVector.fontaineTheta O p) = span {ξ} :=
  ker_fontaineTheta_eq_span_of_ker_coeff_zero
    (natCast_mem_nonZeroDivisors_of_valuationIntegers v hv hpK) hξ_ker
    (ker_coeff_zero_eq_span_of_valuationIntegers v hv hpK hξ_dist hξ_ker).le

/-- Over a valuation ring `O` of `K` with `(p : K) ≠ 0`, any `wflat : PreTilt O p` with
`wflat.untilt = p` generates `ker(fontaineTheta O p)` via `xiOfUntiltP wflat`. -/
theorem ker_fontaineTheta_eq_span_xiOfUntiltP_of_valuationIntegers
    (hv : v.Integers O) (hpK : (p : K) ≠ 0) {wflat : PreTilt O p} (hw : wflat.untilt = p) :
    RingHom.ker (WittVector.fontaineTheta O p) = span {xiOfUntiltP wflat} :=
  ker_fontaineTheta_eq_span_of_valuationIntegers v hv hpK
    (isDistinguished_xiOfUntiltP wflat) (xiOfUntiltP_mem_ker hw)

/-- Over a valuation ring `O` of `K` with `(p : K) ≠ 0`, any `ε : PreTilt O p` with `ε.untilt = 1`
and `((ε^{1/p}).untilt) ≠ 1` generates `ker(fontaineTheta O p)` via `xiCyclotomic ε`. -/
theorem ker_fontaineTheta_eq_span_xiCyclotomic_of_valuationIntegers
    (hv : v.Integers O) (hpK : (p : K) ≠ 0) {ε : PreTilt O p} (hε : ε.untilt = 1)
    (hε1 : ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε).untilt ≠ 1) :
    RingHom.ker (WittVector.fontaineTheta O p) = span {xiCyclotomic ε} := by
  have hreg : ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε).untilt - 1 ∈ O⁰ := by
    refine mem_nonZeroDivisors_iff_right.mpr fun r hr ↦ hv.hom_inj ?_
    have hneK :
        algebraMap O K (((_root_.frobeniusEquiv (PreTilt O p) p).symm ε).untilt - 1) ≠ 0 := by
      intro h0
      apply hε1 (hv.hom_inj ?_)
      rw [map_sub, map_one] at h0
      simpa only [map_one] using sub_eq_zero.mp h0
    have hmul : algebraMap O K r *
        algebraMap O K (((_root_.frobeniusEquiv (PreTilt O p) p).symm ε).untilt - 1) = 0 := by
      rw [← map_mul, hr, map_zero]
    simpa only [map_zero] using (mul_eq_zero.mp hmul).resolve_right hneK
  exact ker_fontaineTheta_eq_span_of_valuationIntegers v hv hpK
    (isDistinguished_xiCyclotomic hε) (xiCyclotomic_mem_ker_of_untilt_eq_one hε hreg)

end ValuationRingPrincipalKernel

/-! ### 4. Localization, Quotient Isomorphisms, and Infinitesimal Jet Thickenings -/

section JetsAndQuotients

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]

variable (R p) in
/-- The `n`-th infinitesimal jet quotient `WittVector p (PreTilt R p) ⧸ Ideal.span {ξ ^ n}`. -/
abbrev ThetaJetQuotient (ξ : WittVector p (PreTilt R p)) (n : ℕ) : Type _ :=
  WittVector p (PreTilt R p) ⧸ span {ξ ^ n}

/-- Canonical quotient map `WittVector p (PreTilt R p) →+* ThetaJetQuotient R p ξ n`. -/
noncomputable abbrev thetaJetMk (ξ : WittVector p (PreTilt R p)) (n : ℕ) :
    WittVector p (PreTilt R p) →+* ThetaJetQuotient R p ξ n :=
  Ideal.Quotient.mk (span {ξ ^ n})

/-- Canonical transition map `ThetaJetQuotient R p ξ n →+* ThetaJetQuotient R p ξ m` (`m ≤ n`). -/
@[expose]
noncomputable def thetaJetTransition {ξ : WittVector p (PreTilt R p)} {m n : ℕ} (hmn : m ≤ n) :
    ThetaJetQuotient R p ξ n →+* ThetaJetQuotient R p ξ m :=
  Ideal.Quotient.factor (by
    rw [← span_singleton_pow, ← span_singleton_pow]
    exact Ideal.pow_le_pow_right hmn)

/-- `thetaJetTransition` commutes with `thetaJetMk`. -/
@[simp]
theorem thetaJetTransition_mk {ξ : WittVector p (PreTilt R p)} {m n : ℕ} (hmn : m ≤ n)
    (w : WittVector p (PreTilt R p)) :
    thetaJetTransition (R := R) (p := p) hmn (thetaJetMk ξ n w) = thetaJetMk ξ m w := rfl

/-- `thetaJetTransition` at `m = n` is the identity ring homomorphism. -/
@[simp]
theorem thetaJetTransition_refl (ξ : WittVector p (PreTilt R p)) (n : ℕ) :
    thetaJetTransition (R := R) (p := p) (ξ := ξ) (le_refl n) = RingHom.id _ := by
  ext w
  exact thetaJetTransition_mk (le_refl n) w

/-- Functoriality of `thetaJetTransition` along `k ≤ m ≤ n`. -/
theorem thetaJetTransition_comp {ξ : WittVector p (PreTilt R p)} {k m n : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) :
    (thetaJetTransition (R := R) (p := p) (ξ := ξ) hkm).comp
        (thetaJetTransition (R := R) (p := p) (ξ := ξ) hmn) =
      thetaJetTransition (R := R) (p := p) (ξ := ξ) (hkm.trans hmn) := by
  ext w
  change thetaJetTransition hkm (thetaJetTransition hmn (thetaJetMk ξ n w)) =
    thetaJetTransition (hkm.trans hmn) (thetaJetMk ξ n w)
  rw [thetaJetTransition_mk, thetaJetTransition_mk, thetaJetTransition_mk]

/-- Every transition map `thetaJetTransition hmn` is surjective. -/
theorem surjective_thetaJetTransition {ξ : WittVector p (PreTilt R p)} {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (thetaJetTransition (R := R) (p := p) (ξ := ξ) hmn) := fun y ↦ by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨thetaJetMk ξ n w, thetaJetTransition_mk hmn w⟩

/-- `RingHom.ker (thetaJetTransition (Nat.le_succ n))` is generated by `[ξ ^ n]`. -/
theorem ker_thetaJetTransition_succ (ξ : WittVector p (PreTilt R p)) (n : ℕ) :
    RingHom.ker (thetaJetTransition (R := R) (p := p) (ξ := ξ) (Nat.le_succ n)) =
      span {thetaJetMk ξ (n + 1) (ξ ^ n)} := by
  refine le_antisymm (fun z hz ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
  · obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, thetaJetTransition_mk] at hz
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    exact mem_span_singleton.mpr ⟨thetaJetMk ξ (n + 1) c, by rw [← map_mul, ← hc]⟩
  · rw [RingHom.mem_ker, thetaJetTransition_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self (ξ ^ n))

/-- Additive homomorphism sending `w` to the jet class of `w * ξ ^ n` inside
`RingHom.ker (thetaJetTransition (Nat.le_succ n))`. -/
@[expose] noncomputable def jetStepMulMap (ξ : WittVector p (PreTilt R p)) (n : ℕ) :
    WittVector p (PreTilt R p) →+
      RingHom.ker (thetaJetTransition (R := R) (p := p) (ξ := ξ) (Nat.le_succ n)) where
  toFun w := ⟨thetaJetMk ξ (n + 1) (w * ξ ^ n), by
    rw [RingHom.mem_ker, thetaJetTransition_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr ⟨w, mul_comm _ _⟩)⟩
  map_zero' := Subtype.ext <| by
    change thetaJetMk ξ (n + 1) (0 * ξ ^ n) = 0
    rw [zero_mul, map_zero]
  map_add' a b := Subtype.ext <| by
    change thetaJetMk ξ (n + 1) ((a + b) * ξ ^ n) =
      thetaJetMk ξ (n + 1) (a * ξ ^ n) + thetaJetMk ξ (n + 1) (b * ξ ^ n)
    rw [add_mul, map_add]

/-- Coercion formula for `jetStepMulMap`. -/
@[simp]
theorem coe_jetStepMulMap (ξ : WittVector p (PreTilt R p)) (n : ℕ)
    (w : WittVector p (PreTilt R p)) :
    (jetStepMulMap (R := R) (p := p) ξ n w : ThetaJetQuotient R p ξ (n + 1)) =
      thetaJetMk ξ (n + 1) (w * ξ ^ n) := rfl

/-- When `ξ` is distinguished, `AddMonoidHom.ker (jetStepMulMap ξ n)` equals `(span {ξ})`. -/
theorem ker_jetStepMulMap {ξ : WittVector p (PreTilt R p)}
    (hξ_dist : WittVector.IsDistinguished ξ) (n : ℕ) :
    AddMonoidHom.ker (jetStepMulMap (R := R) (p := p) ξ n) = (span {ξ}).toAddSubgroup := by
  ext w
  rw [AddMonoidHom.mem_ker, Subtype.ext_iff, coe_jetStepMulMap, Submodule.coe_zero,
    Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, Submodule.mem_toAddSubgroup,
    mem_span_singleton]
  have hpow_reg : ξ ^ n ∈ (WittVector p (PreTilt R p))⁰ :=
    Submonoid.pow_mem _ (isDistinguished_mem_nonZeroDivisors hξ_dist) n
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hpow_reg (w - ξ * c)
    (by
      rw [sub_mul, hc, pow_succ]
      ring))⟩, fun ⟨c, hc⟩ ↦ ⟨c, by
    rw [hc, pow_succ]
    ring⟩⟩

/-- Surjectivity of `jetStepMulMap ξ n` onto `RingHom.ker (thetaJetTransition (Nat.le_succ n))`. -/
theorem surjective_jetStepMulMap (ξ : WittVector p (PreTilt R p)) (n : ℕ) :
    Function.Surjective (jetStepMulMap (R := R) (p := p) ξ n) := fun ⟨z, hz⟩ ↦ by
  have hz' : z ∈ span {thetaJetMk ξ (n + 1) (ξ ^ n)} := by rwa [← ker_thetaJetTransition_succ]
  obtain ⟨q, hq⟩ := mem_span_singleton.mp hz'
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨w, Subtype.ext (by rw [coe_jetStepMulMap, map_mul, hw, mul_comm, ← hq])⟩

/-- Every distinguished `ξ` maps to a non-zero-divisor in `Localization.Away p`. -/
theorem algebraMap_mem_nonZeroDivisors_invertP {ξ : WittVector p (PreTilt R p)}
    (hξ : WittVector.IsDistinguished ξ) :
    algebraMap (WittVector p (PreTilt R p))
        (Localization.Away (p : WittVector p (PreTilt R p))) ξ ∈
      (Localization.Away (p : WittVector p (PreTilt R p)))⁰ :=
  IsLocalization.map_nonZeroDivisors_le (Submonoid.powers (p : WittVector p (PreTilt R p)))
    (Localization.Away (p : WittVector p (PreTilt R p)))
    (Set.mem_image_of_mem _ (isDistinguished_mem_nonZeroDivisors hξ))

section CompleteQuotients

variable [IsAdicComplete (span {(p : R)}) R]

/-- **Localization corollary**: `ker(fontaineTheta R p) = span {ξ}` implies
`ker(fontaineThetaInvertP R p) = span {ξ_Q}`. -/
theorem ker_fontaineThetaInvertP_eq_span_xi {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ}) :
    RingHom.ker (fontaineThetaInvertP R p) =
      span {(algebraMap (WittVector p (PreTilt R p))
        (Localization.Away (p : WittVector p (PreTilt R p))) ξ)} := by
  let jW := algebraMap (WittVector p (PreTilt R p))
    (Localization.Away (p : WittVector p (PreTilt R p)))
  let jR := algebraMap R (Localization.Away (p : R))
  refine le_antisymm (fun z hz ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
  · rw [RingHom.mem_ker] at hz
    obtain ⟨m, w, hzw⟩ := IsLocalization.Away.surj (p : WittVector p (PreTilt R p)) z
    have hθw : jR (WittVector.fontaineTheta R p w) = 0 := by
      have h1 := congrArg (fontaineThetaInvertP R p) hzw
      rw [map_mul, hz, zero_mul, fontaineThetaInvertP_algebraMap_eq] at h1
      exact h1.symm
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (p : R) (hθw.trans (map_zero _).symm)
    rw [mul_zero] at hk
    have hpw_span : (p : WittVector p (PreTilt R p)) ^ k * w ∈ span {ξ} := by
      rw [← hξ, RingHom.mem_ker, map_mul, map_pow, map_natCast]
      exact hk
    obtain ⟨y, hy⟩ := mem_span_singleton.mp hpw_span
    have hp_unit : IsUnit (jW (p : WittVector p (PreTilt R p))) :=
      IsLocalization.Away.algebraMap_isUnit (p : WittVector p (PreTilt R p))
    obtain ⟨u, hu⟩ := hp_unit.pow (m + k)
    refine mem_span_singleton.mpr ⟨jW y * ↑u⁻¹, (hp_unit.pow (m + k)).mul_right_inj.mp ?_⟩
    calc
      jW (p : WittVector p (PreTilt R p)) ^ (m + k) * z
        = jW (p : WittVector p (PreTilt R p)) ^ k *
            (z * jW (p : WittVector p (PreTilt R p)) ^ m) := by
          rw [pow_add]
          ring
      _ = jW ((p : WittVector p (PreTilt R p)) ^ k * w) := by rw [hzw, map_mul, map_pow]
      _ = jW (ξ * y) := by rw [hy]
      _ = jW (p : WittVector p (PreTilt R p)) ^ (m + k) * (jW ξ * (jW y * ↑u⁻¹)) := by
          rw [← hu, map_mul]
          calc
            jW ξ * jW y = jW ξ * jW y * (↑u * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
            _ = ↑u * (jW ξ * (jW y * ↑u⁻¹)) := by ring
  · have hξ_ker : ξ ∈ RingHom.ker (WittVector.fontaineTheta R p) := by
      rw [hξ]
      exact mem_span_singleton_self ξ
    rw [RingHom.mem_ker, fontaineThetaInvertP_algebraMap_eq, RingHom.mem_ker.mp hξ_ker, map_zero]

/-- Induced ring isomorphism `(WittVector p (PreTilt R p)) ⧸ Ideal.span {ξ} ≃+* R`. -/
@[expose] noncomputable def thetaQuotientEquiv {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ})
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p)) :
    (WittVector p (PreTilt R p) ⧸ span {ξ}) ≃+* R :=
  (Ideal.quotEquivOfEq hξ.symm).trans
    (RingHom.quotientKerEquivOfSurjective (_root_.surjective_fontaineTheta hF))

/-- Evaluation of `thetaQuotientEquiv` on quotient classes. -/
@[simp]
theorem thetaQuotientEquiv_mk {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ})
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p))
    (w : WittVector p (PreTilt R p)) :
    thetaQuotientEquiv hξ hF (Ideal.Quotient.mk (span {ξ}) w) =
      WittVector.fontaineTheta R p w := rfl

/-- Applying `(thetaQuotientEquiv hξ hF).symm` to `fontaineTheta R p w` recovers `[w]`. -/
@[simp]
theorem thetaQuotientEquiv_symm_fontaineTheta {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ})
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p))
    (w : WittVector p (PreTilt R p)) :
    (thetaQuotientEquiv hξ hF).symm (WittVector.fontaineTheta R p w) =
      Ideal.Quotient.mk (span {ξ}) w :=
  (thetaQuotientEquiv hξ hF).symm_apply_apply (Ideal.Quotient.mk (span {ξ}) w)

/-- Induced localized ring isomorphism `Localization.Away p ⧸ Ideal.span {ξ_Q} ≃+* R[1/p]`. -/
@[expose] noncomputable def thetaInvertPQuotientEquiv {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ})
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p)) :
    (Localization.Away (p : WittVector p (PreTilt R p)) ⧸
        span {(algebraMap (WittVector p (PreTilt R p))
          (Localization.Away (p : WittVector p (PreTilt R p))) ξ)}) ≃+*
      Localization.Away (p : R) :=
  (Ideal.quotEquivOfEq (ker_fontaineThetaInvertP_eq_span_xi hξ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta_and_invertP hF).2)

/-- Evaluation of `thetaInvertPQuotientEquiv` on quotient classes. -/
@[simp]
theorem thetaInvertPQuotientEquiv_mk {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ})
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p))
    (z : Localization.Away (p : WittVector p (PreTilt R p))) :
    thetaInvertPQuotientEquiv hξ hF (Ideal.Quotient.mk _ z) = fontaineThetaInvertP R p z := rfl

/-- **Graded Jet Exactness Isomorphism**: when `ξ` is distinguished, `ker(θ_R) = Ideal.span {ξ}`,
and Frobenius on `ModP R p` is surjective, multiplication by `ξ ^ n` induces an additive group
isomorphism `R ≃+ RingHom.ker (thetaJetTransition (Nat.le_succ n))`. -/
@[expose] noncomputable def thetaJetGradedEquiv {ξ : WittVector p (PreTilt R p)}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ})
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p)) (n : ℕ) :
    R ≃+ RingHom.ker (thetaJetTransition (R := R) (p := p) (ξ := ξ) (Nat.le_succ n)) :=
  (thetaQuotientEquiv hξ hF).symm.toAddEquiv.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (ker_jetStepMulMap hξ_dist n).symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective
        (jetStepMulMap ξ n) (surjective_jetStepMulMap ξ n)))

/-- Evaluating `thetaJetGradedEquiv` on `WittVector.fontaineTheta R p w` sends it to the jet class
of `w * ξ ^ n` modulo `ξ ^ (n + 1)`. -/
@[simp]
theorem coe_thetaJetGradedEquiv_fontaineTheta {ξ : WittVector p (PreTilt R p)}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ})
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p))
    (n : ℕ) (w : WittVector p (PreTilt R p)) :
    (thetaJetGradedEquiv hξ_dist hξ hF n (WittVector.fontaineTheta R p w) :
        ThetaJetQuotient R p ξ (n + 1)) =
      thetaJetMk ξ (n + 1) (w * ξ ^ n) := by
  have h1 : ((QuotientAddGroup.quotientAddEquivOfEq (ker_jetStepMulMap hξ_dist n).symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective
        (jetStepMulMap ξ n) (surjective_jetStepMulMap ξ n)))
        (Ideal.Quotient.mk (span {ξ}) w) = jetStepMulMap ξ n w := rfl
  exact congrArg Subtype.val
    ((congrArg _ (thetaQuotientEquiv_symm_fontaineTheta hξ hF w)).trans h1)

end CompleteQuotients

end JetsAndQuotients

/-! ### 5. Classical Witnesses (`ℤ_[p]`, `ZMod p`, `𝒪_{ℂ_p}`) and Sharpness Counterexamples -/

section PadicIntBaseCase

variable (p : ℕ) [Fact p.Prime]

/-- `Fact` instance recording that `(p : ℤ_[p])` is not a unit in `ℤ_[p]`. -/
local instance instFactNotIsUnitPadicInt : Fact ¬IsUnit (p : ℤ_[p]) :=
  ⟨mem_nonunits_iff.mp (_root_.PadicInt.p_nonunit (p := p))⟩

/-- `IsAdicComplete` instance for `(p)` on `ℤ_[p]`. -/
local instance instIsAdicCompletePadicInt : IsAdicComplete (span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← _root_.PadicInt.maximalIdeal_eq_span_p]
  infer_instance

/-- Canonical ring isomorphism `ModP ℤ_[p] p ≃+* ZMod p`. -/
@[expose] noncomputable def padicIntModPEquiv : ModP ℤ_[p] p ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (by
    rw [← _root_.PadicInt.maximalIdeal_eq_span_p, ← _root_.PadicInt.ker_toZMod])).trans
    (RingHom.quotientKerEquivOfSurjective (f := _root_.PadicInt.toZMod) fun z ↦ ⟨z.val, by simp⟩)

/-- Evaluating `padicIntModPEquiv p` on a quotient class applies `PadicInt.toZMod`. -/
@[simp]
theorem padicIntModPEquiv_mk (x : ℤ_[p]) :
    padicIntModPEquiv p (Ideal.Quotient.mk (span {(p : ℤ_[p])}) x) =
      _root_.PadicInt.toZMod x := rfl

/-- Canonical ring isomorphism `PreTilt ℤ_[p] p ≃+* ZMod p` on the unramified base ring `ℤ_[p]`. -/
@[expose] noncomputable def padicIntPreTiltEquiv : PreTilt ℤ_[p] p ≃+* ZMod p :=
  (RingEquiv.ofRingHom (Perfection.map p (padicIntModPEquiv p).toRingHom)
    (Perfection.map p (padicIntModPEquiv p).symm.toRingHom)
    (RingHom.ext fun x ↦ Perfection.ext fun n ↦
      (padicIntModPEquiv p).apply_symm_apply (Perfection.coeff (ZMod p) p n x))
    (RingHom.ext fun x ↦ Perfection.ext fun n ↦
      (padicIntModPEquiv p).symm_apply_apply (Perfection.coeff (ModP ℤ_[p] p) p n x))).trans
    (PerfectionMap.id p (ZMod p)).equiv.symm

/-- Evaluating `padicIntPreTiltEquiv p` recovers `padicIntModPEquiv p` on the zeroth coordinate. -/
@[simp]
theorem padicIntPreTiltEquiv_apply (x : PreTilt ℤ_[p] p) :
    padicIntPreTiltEquiv p x = padicIntModPEquiv p (PreTilt.coeff 0 x) :=
  ((PerfectionMap.id p (ZMod p)).comp_symm_equiv _).trans
    (Perfection.coeff_map p (padicIntModPEquiv p).toRingHom x 0)

/-- For the unramified ring `ℤ_[p]`, `ker(fontaineTheta ℤ_[p] p) = Ideal.span {0}`. -/
theorem ker_fontaineTheta_padicInt :
    RingHom.ker (WittVector.fontaineTheta ℤ_[p] p) = span {0} := by
  have hp : p.Prime := Fact.out
  have hp_reg : (p : ℤ_[p]) ∈ (ℤ_[p])⁰ :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ker_fontaineTheta_eq_span_of_ker_coeff_zero hp_reg (RingHom.mem_ker.mpr (map_zero _)) ?_
  intro y hy
  have hy_eq : padicIntPreTiltEquiv p y = 0 := by
    rw [padicIntPreTiltEquiv_apply, RingHom.mem_ker.mp hy, map_zero]
  have hy0 : y = 0 := (padicIntPreTiltEquiv p).injective (hy_eq.trans (map_zero _).symm)
  rw [WittVector.zero_coeff, hy0]
  exact mem_span_singleton_self 0

/-- Fontaine's `θ_{ℤ_p}` induces a ring isomorphism `WittVector p (PreTilt ℤ_[p] p) ≃+* ℤ_[p]`. -/
@[expose] noncomputable def padicIntThetaEquiv : WittVector p (PreTilt ℤ_[p] p) ≃+* ℤ_[p] :=
  RingEquiv.ofBijective (WittVector.fontaineTheta ℤ_[p] p)
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr <| by
        rw [ker_fontaineTheta_padicInt, span_singleton_eq_bot],
      _root_.surjective_fontaineTheta fun z ↦ by
        let e := padicIntModPEquiv p
        refine ⟨e.symm ((_root_.frobeniusEquiv (ZMod p) p).symm (e z)), e.injective ?_⟩
        rw [_root_.frobenius_def, map_pow, e.apply_symm_apply, _root_.frobeniusEquiv_symm_pow_p]⟩

/-- Evaluating `padicIntThetaEquiv p` applies `WittVector.fontaineTheta ℤ_[p] p`. -/
@[simp]
theorem padicIntThetaEquiv_apply (w : WittVector p (PreTilt ℤ_[p] p)) :
    padicIntThetaEquiv p w = WittVector.fontaineTheta ℤ_[p] p w := rfl

/-- **Root-existence sharpness on `ℤ_[p]`**: no distinguished element lies in `ker(θ_{ℤ_p})`. -/
theorem not_exists_isDistinguished_mem_ker_padicInt :
    ¬∃ ξ : WittVector p (PreTilt ℤ_[p] p),
      WittVector.IsDistinguished ξ ∧ ξ ∈ RingHom.ker (WittVector.fontaineTheta ℤ_[p] p) := by
  rintro ⟨ξ, hdist, hker⟩
  rw [ker_fontaineTheta_padicInt] at hker
  have h0 : ξ = 0 := zero_dvd_iff.mp (mem_span_singleton.mp hker)
  rw [h0, WittVector.isDistinguished_iff, WittVector.zero_coeff] at hdist
  exact not_isUnit_zero hdist

end PadicIntBaseCase

section NonVacuityAndSharpness

/-- Non-unit `Fact` instance on `ZMod p` for `(p : ZMod p) = 0`. -/
local instance instFactNotIsUnitZMod (p : ℕ) [Fact p.Prime] : Fact ¬IsUnit (p : ZMod p) :=
  ⟨by
    rw [CharP.cast_eq_zero (ZMod p) p]
    exact not_isUnit_zero⟩

/-- Trivial `(0)`-adic completeness of `ZMod p` along `span {(p : ZMod p)} = ⊥`. -/
local instance instIsAdicCompleteZMod (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (span {(p : ZMod p)}) (ZMod p) := by
  rw [show span {(p : ZMod p)} = ⊥ by rw [CharP.cast_eq_zero (ZMod p) p, span_singleton_eq_bot]]
  infer_instance

/-- Non-unit `Fact` instance on `powerBoundedSubring ℂ_[p]`. -/
local instance instFactNotIsUnitPadicComplexPB (p : ℕ) [Fact p.Prime] :
    Fact ¬IsUnit (p : TauCeti.Huber.powerBoundedSubring ℂ_[p]) :=
  ⟨(TauCeti.Huber.isRingOfIntegralElements_powerBoundedSubring ℂ_[p]).not_isUnit_natCast (p := p)⟩

/-- `(p)`-adic completeness of `powerBoundedSubring ℂ_[p]`. -/
local instance instIsAdicCompletePadicComplexPB (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (span {(p : TauCeti.Huber.powerBoundedSubring ℂ_[p])})
      (TauCeti.Huber.powerBoundedSubring ℂ_[p]) :=
  (TauCeti.Huber.isRingOfIntegralElements_powerBoundedSubring ℂ_[p]).isAdicComplete_span_singleton
    (p : TauCeti.Huber.powerBoundedSubring ℂ_[p])
    (TauCeti.Perfectoid.isPseudoUniformizer_natCast_padicComplex p)

/-- **Characteristic-`p` Witt reduction witness**: for `R = ZMod p`, `xiOfUntiltP 0 = -p` is a
nonzero distinguished generator of `RingHom.ker (WittVector.fontaineTheta (ZMod p) p)`. -/
theorem ker_fontaineTheta_zmod_xiOfUntiltP (p : ℕ) [Fact p.Prime] :
    xiOfUntiltP (0 : PreTilt (ZMod p) p) ≠ 0 ∧
      WittVector.IsDistinguished (xiOfUntiltP (0 : PreTilt (ZMod p) p)) ∧
      RingHom.ker (WittVector.fontaineTheta (ZMod p) p) =
        span {xiOfUntiltP (0 : PreTilt (ZMod p) p)} := by
  have hdist : WittVector.IsDistinguished (xiOfUntiltP (0 : PreTilt (ZMod p) p)) :=
    isDistinguished_xiOfUntiltP 0
  have hne : xiOfUntiltP (0 : PreTilt (ZMod p) p) ≠ 0 := fun h0 ↦ by
    have hu := hdist
    rw [h0, WittVector.isDistinguished_iff, WittVector.zero_coeff] at hu
    exact not_isUnit_zero hu
  have heq : xiOfUntiltP (0 : PreTilt (ZMod p) p) =
      -(p : WittVector p (PreTilt (ZMod p) p)) := by
    rw [xiOfUntiltP_def, WittVector.teichmuller_zero, zero_sub]
  refine ⟨hne, hdist, ?_⟩
  rw [WittVector.ker_fontaineTheta_eq_span_p, heq, span_singleton_neg]

/-- **Mixed-characteristic non-vacuity witness on `𝒪_{ℂ_p} = powerBoundedSubring ℂ_[p]`**:
there exist `wflat, ε : PreTilt (powerBoundedSubring ℂ_[p]) p` with `wflat.untilt = p`,
`ε.untilt = 1`, and `((ε^{1/p}).untilt) ≠ 1` such that `xiOfUntiltP wflat` and `xiCyclotomic ε`
both generate `ker(fontaineTheta (powerBoundedSubring ℂ_[p]) p)` and are associated. -/
theorem exists_padicComplex_theta_generators (p : ℕ) [Fact p.Prime] :
    ∃ (wflat ε : PreTilt (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p),
      wflat.untilt = p ∧
      ε.untilt = 1 ∧
      ((_root_.frobeniusEquiv (PreTilt (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p) p).symm
          ε).untilt ≠ 1 ∧
      RingHom.ker (WittVector.fontaineTheta (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p) =
        span {xiOfUntiltP wflat} ∧
      RingHom.ker (WittVector.fontaineTheta (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p) =
        span {xiCyclotomic ε} ∧
      Associated (xiOfUntiltP wflat) (xiCyclotomic ε) := by
  have hp : p.Prime := Fact.out
  let O := TauCeti.Huber.powerBoundedSubring ℂ_[p]
  have hv : (NormedField.valuation (K := ℂ_[p])).Integers O :=
    { hom_inj := O.subtype_injective
      map_le_one := fun x ↦ by
        change (NormedField.valuation (K := ℂ_[p])) (x : ℂ_[p]) ≤ 1
        rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact TauCeti.Huber.isPowerBounded_iff_norm_le_one.mp
          (TauCeti.Huber.mem_powerBoundedSubring.mp x.2)
      exists_of_le_one := fun {x} hx ↦ by
        rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one] at hx
        exact ⟨⟨x, TauCeti.Huber.mem_powerBoundedSubring.mpr
          (TauCeti.Huber.isPowerBounded_iff_norm_le_one.mpr hx)⟩, rfl⟩ }
  have hp_root : ∀ a : O, ∃ b : O, b ^ p = a := fun a ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ_[p]) hp.pos
    have hz_norm : ‖z‖ ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg (norm_nonneg z) hp.ne_zero, ← norm_pow, hz]
      exact TauCeti.Huber.isPowerBounded_iff_norm_le_one.mp
        (TauCeti.Huber.mem_powerBoundedSubring.mp a.2)
    exact ⟨⟨z, TauCeti.Huber.mem_powerBoundedSubring.mpr
      (TauCeti.Huber.isPowerBounded_iff_norm_le_one.mpr hz_norm)⟩, Subtype.ext hz⟩
  obtain ⟨rP, hrP⟩ := Perfection.coeffMonoidHom_surjective hp_root 0 (p : O)
  let wflat : PreTilt O p := Perfection.mapMonoidHom p (Ideal.Quotient.mk (span {(p : O)})) rP
  have hw_untilt : wflat.untilt = p := by
    change Perfection.teichmuller₀ p (span {(p : O)})
        (Perfection.mapMonoidHom p (Ideal.Quotient.mk (span {(p : O)})) rP) = p
    rw [Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk, hrP]
  have hdeg : (Polynomial.cyclotomic p ℂ_[p]).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic, Nat.totient_prime hp]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt)
  obtain ⟨ζK, hζK_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p ℂ_[p]) hdeg
  have hζK_pow : ζK ^ p = 1 :=
    Polynomial.isRoot_of_unity_of_root_cyclotomic (Nat.mem_divisors_self p hp.ne_zero) hζK_root
  have hζK_ne1 : ζK ≠ 1 := fun h1 ↦ by
    rw [Polynomial.IsRoot.def, h1, Polynomial.eval_one_cyclotomic_prime] at hζK_root
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hζK_root
  have hζK_norm : ‖ζK‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg ζK) hp.ne_zero, ← norm_pow, hζK_pow, norm_one]
  let ζO : O := ⟨ζK, TauCeti.Huber.mem_powerBoundedSubring.mpr
    (TauCeti.Huber.isPowerBounded_iff_norm_le_one.mpr hζK_norm)⟩
  obtain ⟨rE, hrE⟩ := Perfection.coeffMonoidHom_surjective hp_root 1 ζO
  let ε : PreTilt O p := Perfection.mapMonoidHom p (Ideal.Quotient.mk (span {(p : O)})) rE
  have hε_untilt : ε.untilt = 1 := by
    change Perfection.teichmuller₀ p (span {(p : O)})
        (Perfection.mapMonoidHom p (Ideal.Quotient.mk (span {(p : O)})) rE) = 1
    rw [Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk,
      ← Perfection.coeffMonoidHom_pow_p' rE 0, hrE]
    exact Subtype.ext hζK_pow
  have hε1_untilt : ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε).untilt = ζO := by
    have hsymm : (_root_.frobeniusEquiv (PreTilt O p) p).symm ε =
        Perfection.mapMonoidHom p (Ideal.Quotient.mk (span {(p : O)}))
          (Perfection.pthRootMonoidHom O p rE) :=
      preTilt_ext fun n ↦ PreTilt.coeff_frobeniusEquiv_symm n ε
    rw [hsymm]
    change Perfection.teichmuller₀ p (span {(p : O)})
        (Perfection.mapMonoidHom p (Ideal.Quotient.mk (span {(p : O)}))
          (Perfection.pthRootMonoidHom O p rE)) = ζO
    rw [Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk]
    exact hrE
  have hε1_ne1 : ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε).untilt ≠ 1 := by
    rw [hε1_untilt]
    exact fun h1 ↦ hζK_ne1 (congrArg Subtype.val h1)
  have hpC : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hker_p : RingHom.ker (WittVector.fontaineTheta O p) = span {xiOfUntiltP wflat} :=
    ker_fontaineTheta_eq_span_xiOfUntiltP_of_valuationIntegers
      (NormedField.valuation (K := ℂ_[p])) hv hpC hw_untilt
  have hker_cyc : RingHom.ker (WittVector.fontaineTheta O p) = span {xiCyclotomic ε} :=
    ker_fontaineTheta_eq_span_xiCyclotomic_of_valuationIntegers
      (NormedField.valuation (K := ℂ_[p])) hv hpC hε_untilt hε1_ne1
  exact ⟨wflat, ε, hw_untilt, hε_untilt, hε1_ne1, hker_p, hker_cyc,
    associated_of_ker_fontaineTheta_eq_span (isDistinguished_xiOfUntiltP wflat) hker_p hker_cyc⟩

section GeneralSharpness

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

private lemma not_isUnit_coeff_zero_of_mem_ker {ξ : WittVector p (PreTilt R p)}
    (hξ : ξ ∈ RingHom.ker (WittVector.fontaineTheta R p)) : ¬IsUnit (ξ.coeff 0) := by
  rw [preTilt_isUnit_iff_coeff_zero, ← WittVector.mk_fontaineTheta, RingHom.mem_ker.mp hξ,
    map_zero]
  exact not_isUnit_zero

/-- For any `ξ ∈ ker(fontaineTheta R p)`, its square `ξ ^ 2` is not distinguished. -/
theorem not_isDistinguished_sq_of_mem_ker {ξ : WittVector p (PreTilt R p)}
    (hξ : ξ ∈ RingHom.ker (WittVector.fontaineTheta R p)) :
    ¬WittVector.IsDistinguished (ξ ^ 2) := by
  have hp : p.Prime := Fact.out
  rw [WittVector.isDistinguished_iff, sq, WittVector.mul_coeff_one_charP]
  intro hu
  have hpow : ξ.coeff 0 ^ p = ξ.coeff 0 * ξ.coeff 0 ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
  have hdvd : ξ.coeff 0 ∣ ξ.coeff 0 ^ p * ξ.coeff 1 + ξ.coeff 0 ^ p * ξ.coeff 1 := by
    refine ⟨ξ.coeff 0 ^ (p - 1) * ξ.coeff 1 + ξ.coeff 0 ^ (p - 1) * ξ.coeff 1, ?_⟩
    rw [hpow]
    ring
  exact not_isUnit_coeff_zero_of_mem_ker hξ (isUnit_of_dvd_unit hdvd hu)

/-- For any `ξ ∈ ker(fontaineTheta R p)`, the multiple `p * ξ` is not distinguished. -/
theorem not_isDistinguished_p_mul_of_mem_ker {ξ : WittVector p (PreTilt R p)}
    (hξ : ξ ∈ RingHom.ker (WittVector.fontaineTheta R p)) :
    ¬WittVector.IsDistinguished ((p : WittVector p (PreTilt R p)) * ξ) := by
  have hp : p.Prime := Fact.out
  rw [WittVector.isDistinguished_iff, WittVector.mul_coeff_one_charP, WittVector.coeff_p_zero,
    WittVector.coeff_p_one, zero_pow hp.ne_zero, zero_mul, zero_add, mul_one,
    isUnit_pow_iff hp.ne_zero]
  exact not_isUnit_coeff_zero_of_mem_ker hξ

/-- **Sharpness for `ξ ^ 2`**: whenever `ξ` is a distinguished generator of
`ker(fontaineTheta R p)`, `Ideal.span {ξ ^ 2} < RingHom.ker (WittVector.fontaineTheta R p)`. -/
theorem span_sq_lt_ker_fontaineTheta {ξ : WittVector p (PreTilt R p)}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ}) :
    span {ξ ^ 2} < RingHom.ker (WittVector.fontaineTheta R p) := by
  rw [hξ]
  refine lt_of_le_of_ne ((span_singleton_le_iff_mem _).mpr (mem_span_singleton.mpr ⟨ξ, sq ξ⟩))
    fun heq ↦ ?_
  have hmem : ξ ∈ span {ξ ^ 2} := by
    rw [heq]
    exact mem_span_singleton_self ξ
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hmem
  have h1 : ξ * c = 1 := mul_left_cancel_of_isDistinguished hξ_dist <| by
    rw [← mul_assoc, ← sq, ← hc, mul_one]
  have hu0 : IsUnit (ξ.coeff 0) :=
    WittVector.isUnit_iff_isUnit_coeff_zero.mp (isUnit_iff_exists_inv.mpr ⟨c, h1⟩)
  have hξ_ker : ξ ∈ RingHom.ker (WittVector.fontaineTheta R p) := by
    rw [hξ]
    exact mem_span_singleton_self ξ
  exact not_isUnit_coeff_zero_of_mem_ker hξ_ker hu0

/-- **Sharpness for `p * ξ`**: whenever `ξ` is a distinguished generator of
`ker(fontaineTheta R p)`, `Ideal.span {p * ξ} < RingHom.ker (WittVector.fontaineTheta R p)`. -/
theorem span_p_mul_lt_ker_fontaineTheta {ξ : WittVector p (PreTilt R p)}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ}) :
    span {(p : WittVector p (PreTilt R p)) * ξ} < RingHom.ker (WittVector.fontaineTheta R p) := by
  rw [hξ]
  refine lt_of_le_of_ne
      ((span_singleton_le_iff_mem _).mpr (mem_span_singleton.mpr ⟨p, mul_comm _ _⟩)) fun heq ↦ ?_
  have hmem : ξ ∈ span {(p : WittVector p (PreTilt R p)) * ξ} := by
    rw [heq]
    exact mem_span_singleton_self ξ
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hmem
  have h1 : (p : WittVector p (PreTilt R p)) * c = 1 :=
    mul_left_cancel_of_isDistinguished hξ_dist <| by
      rw [← mul_assoc, mul_comm ξ, ← hc, mul_one]
  have hp0 : IsUnit ((p : WittVector p (PreTilt R p)).coeff 0) :=
    WittVector.isUnit_iff_isUnit_coeff_zero.mp (isUnit_iff_exists_inv.mpr ⟨c, h1⟩)
  rw [WittVector.coeff_p_zero] at hp0
  exact not_isUnit_zero hp0

end GeneralSharpness

/-- **Concrete mixed-characteristic sharpness counterexample on `𝒪_{ℂ_p}`**: there exists a
nonzero distinguished generator `ξ` of `ker(fontaineTheta (powerBoundedSubring ℂ_[p]) p)` whose
multiples `ξ ^ 2` and `p * ξ` are nonzero and generate ideals strictly smaller than `ker(θ)`. -/
theorem sharpness_padicComplex_nonprimitive_generators (p : ℕ) [Fact p.Prime] :
    ∃ ξ : WittVector p (PreTilt (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p),
      WittVector.IsDistinguished ξ ∧
      RingHom.ker (WittVector.fontaineTheta (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p) =
        span {ξ} ∧
      ξ ^ 2 ≠ 0 ∧
      (p : WittVector p (PreTilt (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p)) * ξ ≠ 0 ∧
      span {ξ ^ 2} <
        RingHom.ker (WittVector.fontaineTheta (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p) ∧
      span {(p : WittVector p (PreTilt (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p)) * ξ} <
        RingHom.ker (WittVector.fontaineTheta (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p) := by
  obtain ⟨wflat, _, _, _, _, hker, _, _⟩ := exists_padicComplex_theta_generators p
  let ξ := xiOfUntiltP wflat
  have hdist : WittVector.IsDistinguished ξ := isDistinguished_xiOfUntiltP wflat
  have hreg : ξ ∈ (WittVector p (PreTilt (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p))⁰ :=
    xiOfUntiltP_mem_nonZeroDivisors wflat
  have hξ_ne : ξ ≠ 0 := nonZeroDivisors.ne_zero hreg
  have hsq_ne : ξ ^ 2 ≠ 0 := by
    rw [sq]
    exact nonZeroDivisors.ne_zero (Submonoid.mul_mem _ hreg hreg)
  have hp_mul_ne :
      (p : WittVector p (PreTilt (TauCeti.Huber.powerBoundedSubring ℂ_[p]) p)) * ξ ≠ 0 := by
    intro h0
    rw [mul_comm] at h0
    exact hξ_ne (WittVector.eq_zero_of_p_mul_eq_zero ξ h0)
  exact ⟨ξ, hdist, hker, hsq_ne, hp_mul_ne, span_sq_lt_ker_fontaineTheta hdist hker,
    span_p_mul_lt_ker_fontaineTheta hdist hker⟩

end NonVacuityAndSharpness

end PaperLib.FontaineTheory.ThetaKernel
