/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSatakeBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Satake Transform, Box Summation, and Siegel Parabolic Descent for $\mathrm{GSp}_4$

Constructs the genuine Satake transform
$\mathcal{S} : \mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p) \to
\mathbb{Q}[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]$ as a $\mathbb{Q}$-algebra homomorphism,
defines the canonical Hecke generators $R_p$, $R_p^{-1}$, $T(p)$, $T_1(p^2)$, and $T_0(p^2)$,
establishes the $p$-adic box summation representation of $\mathcal{S}(f)$, proves the rank-$1$
$\mathrm{GL}_2(\mathbb{Q}_p)$ Satake symmetry lemma, and deduces Siegel parabolic
($s_1$-reflection) invariance of $\mathcal{S}(f)$, unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `satakeUnitP`, `satakeCoeff`, `satakeTransform`.
* `gsp4HeckeRp`, `gsp4HeckeRpInv`, `gsp4HeckeTp`, `gsp4HeckeT1p2`, `gsp4HeckeT0p2`.

## Main results

* `satakeTransform_coeff`, `satakeTransform_eval_vol`, `gsp4Hecke_generators_eq`.
* `satake_unip_rep_inj`, `satake_hecke_box_bound`, `satake_coeff_eq_box_sum`,
  `satake_gl2_symm`, `satakeCoeff_s1_inv`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS **18** (1963), 5--69, doi:10.1007/bf02684781.
* B. H. Gross, *On the Satake isomorphism*, in *Galois Representations in Arithmetic Algebraic
  Geometry*, LMS Lecture Note Ser. **254**, Cambridge Univ. Press, 1998, 223--237,
  doi:10.1017/cbo9780511662010.006.

## Tags

Satake transform, spherical Hecke algebra, Siegel parabolic descent, GSp(4)
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Genuine Satake Transform and Canonical Hecke Generators -/

section SatakeTransformDef

/-- Prime $p$ viewed as a unit in $\mathbb{Q}^\times$. -/
def satakeUnitP (p : ℕ) [Fact p.Prime] : ℚˣ :=
  Units.mk0 (p : ℚ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

/-- Underlying rational value of `satakeUnitP p`. -/
@[simp]
theorem satakeUnitP_val (p : ℕ) [Fact p.Prime] :
    ((satakeUnitP p : ℚˣ) : ℚ) = (p : ℚ) := by rfl

/-- Raw $w$-th coefficient of the Satake transform:
$p^{-(2 w.a + w.b)} \sum_{q \in G/K_p,\, \mathrm{Iw}(q) = w} f(q)$. -/
noncomputable def satakeCoeff (p : ℕ) [Fact p.Prime] (f : GSp4Hecke p) (w : CartanCochar) : ℚ :=
  (p : ℚ) ^ (-(2 * w.a + w.b)) *
    ∑ᶠ q : GSp4LeftCoset p, if cartanIwasawaCochar p q = w then gsp4HeckeCoset f q else 0

/-- Formula for `satakeCoeff`. -/
theorem satakeCoeff_eq (p : ℕ) [Fact p.Prime] (f : GSp4Hecke p) (w : CartanCochar) :
    satakeCoeff p f w = (p : ℚ) ^ (-(2 * w.a + w.b)) *
      ∑ᶠ q : GSp4LeftCoset p,
        if cartanIwasawaCochar p q = w then gsp4HeckeCoset f q else 0 := by
  rfl

private lemma satakeCoeff_finSupp {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p) :
    (Function.support (satakeCoeff p f)).Finite := by
  let S : Finset CartanCochar := (gsp4HeckeCoset_spec f 1).2.toFinset.image (cartanIwasawaCochar p)
  refine S.finite_toSet.subset fun w hw ↦ ?_
  have hsum : (∑ᶠ q : GSp4LeftCoset p,
      if cartanIwasawaCochar p q = w then gsp4HeckeCoset f q else 0) ≠ 0 :=
    right_ne_zero_of_mul hw
  have hex : ∃ q : GSp4LeftCoset p,
      (if cartanIwasawaCochar p q = w then gsp4HeckeCoset f q else 0) ≠ 0 := by
    by_contra hall; push Not at hall; exact hsum (by simp [hall])
  rcases hex with ⟨q, hq⟩
  by_cases hqw : cartanIwasawaCochar p q = w
  · simp only [hqw, ↓reduceIte] at hq
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr hq, hqw⟩)
  · exact absurd (by simp [hqw]) hq

private lemma satakeCoeff_zero {p : ℕ} [Fact p.Prime] (w : CartanCochar) :
    satakeCoeff p (0 : GSp4Hecke p) w = 0 := by
  rw [satakeCoeff_eq]
  have h0 : ∀ q : GSp4LeftCoset p,
      (if cartanIwasawaCochar p q = w then gsp4HeckeCoset (0 : GSp4Hecke p) q else 0) = 0 :=
    fun q ↦ Quotient.inductionOn' q fun g ↦ by
      rw [(gsp4HeckeCoset_spec 0 g).1, (gsp4Hecke_algebra_apply 0 0 0 g).1, ite_self]
  simp [h0]

private lemma satakeCoeff_add {p : ℕ} [Fact p.Prime] (f1 f2 : GSp4Hecke p) (w : CartanCochar) :
    satakeCoeff p (f1 + f2) w = satakeCoeff p f1 w + satakeCoeff p f2 w := by
  rw [satakeCoeff_eq, satakeCoeff_eq, satakeCoeff_eq, ← mul_add]
  congr 1
  have hs1 : (Function.support fun q : GSp4LeftCoset p ↦
      if cartanIwasawaCochar p q = w then gsp4HeckeCoset f1 q else 0).Finite :=
    (gsp4HeckeCoset_spec f1 1).2.subset fun q hq ↦ by
      by_cases h : cartanIwasawaCochar p q = w <;> simp_all [Function.mem_support]
  have hs2 : (Function.support fun q : GSp4LeftCoset p ↦
      if cartanIwasawaCochar p q = w then gsp4HeckeCoset f2 q else 0).Finite :=
    (gsp4HeckeCoset_spec f2 1).2.subset fun q hq ↦ by
      by_cases h : cartanIwasawaCochar p q = w <;> simp_all [Function.mem_support]
  rw [← finsum_add_distrib hs1 hs2]
  refine finsum_congr fun q ↦ Quotient.inductionOn' q fun g ↦ ?_
  rw [(gsp4HeckeCoset_spec (f1 + f2) g).1, (gsp4HeckeCoset_spec f1 g).1,
    (gsp4HeckeCoset_spec f2 g).1, (gsp4Hecke_algebra_apply f1 f2 0 g).2.2.2.1]
  by_cases h : cartanIwasawaCochar p (g : GSp4LeftCoset p) = w <;> simp [h]

private lemma satakeCoeff_smul {p : ℕ} [Fact p.Prime] (r : ℚ) (f : GSp4Hecke p)
    (w : CartanCochar) :
    satakeCoeff p (r • f) w = r * satakeCoeff p f w := by
  rw [satakeCoeff_eq, satakeCoeff_eq]
  have heq : (fun q : GSp4LeftCoset p ↦
      if cartanIwasawaCochar p q = w then gsp4HeckeCoset (r • f) q else 0) =
      fun q : GSp4LeftCoset p ↦
        r * (if cartanIwasawaCochar p q = w then gsp4HeckeCoset f q else 0) := by
    funext q; induction q using Quotient.inductionOn' with
    | h g =>
      rw [(gsp4HeckeCoset_spec (r • f) g).1, (gsp4HeckeCoset_spec f g).1,
        (gsp4Hecke_algebra_apply f 0 r g).2.2.2.2.2.1]
      by_cases h : cartanIwasawaCochar p (g : GSp4LeftCoset p) = w <;> simp [h]
  rw [heq, ← mul_finsum]; ring

private lemma satakeCoeff_one {p : ℕ} [Fact p.Prime] (w : CartanCochar) :
    satakeCoeff p (1 : GSp4Hecke p) w = if w = 0 then 1 else 0 := by
  rw [satakeCoeff_eq]
  have hsupp : Function.support (fun q : GSp4LeftCoset p ↦
      if cartanIwasawaCochar p q = w then gsp4HeckeCoset (1 : GSp4Hecke p) q else 0) ⊆
      ({((1 : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)} : Finset (GSp4LeftCoset p)) := by
    intro q hq
    induction q using Quotient.inductionOn' with
    | h g =>
      change (if cartanIwasawaCochar p (g : GSp4LeftCoset p) = w then
        gsp4HeckeCoset (1 : GSp4Hecke p) (g : GSp4LeftCoset p) else 0) ≠ 0 at hq
      rw [(gsp4HeckeCoset_spec 1 g).1] at hq
      have hg : g ∈ cartanCompactSubgroup p := by
        by_contra hnot
        rw [(gsp4Hecke_algebra_apply 0 0 0 g).2.2.1 hnot, ite_self] at hq; exact hq rfl
      exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr (QuotientGroup.eq.mpr
        (by simpa using (cartanCompactSubgroup p).inv_mem hg)))
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton, (gsp4HeckeCoset_spec 1 1).1,
    (gsp4Hecke_algebra_apply 0 0 0 1).2.1 (cartanCompactSubgroup p).one_mem]
  have hiw1 : cartanIwasawaCochar p ((1 : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = 0 := by
    have h1 : (1 : CartanGSp4 ℚ_[p]) = cartanCocharMat p 0 * cartanUnipMat 0 0 0 0 := by
      rw [(cartanCocharMat_hom p 0 0).1, (cartanUnipMat_laws (0 : ℚ_[p]) 0 0 0 0 0 0 0).1,
        mul_one]
    rw [h1, (cartanIwasawaCochar_laws p 0 0 0 0 0 1).2.1]
  rw [hiw1]
  by_cases hw : w = 0
  · subst hw; simp
  · have hne : (0 : CartanCochar) ≠ w := Ne.symm hw
    simp [hw, hne]

private lemma satakeCoeff_mul {p : ℕ} [Fact p.Prime] (f1 f2 : GSp4Hecke p) (w : CartanCochar) :
    satakeCoeff p (f1 * f2) w =
      ∑ w1 ∈ ((gsp4HeckeCoset_spec f1 1).2.toFinset.image (cartanIwasawaCochar p)),
        satakeCoeff p f1 w1 * satakeCoeff p f2 (w - w1) := by
  classical
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let S1 := (gsp4HeckeCoset_spec f1 1).2.toFinset
  let S2 := (gsp4HeckeCoset_spec f2 1).2.toFinset
  let W1 := S1.image (cartanIwasawaCochar p)
  have hconv_supp1 : ∀ (z : CartanGSp4 ℚ_[p]) (r : GSp4LeftCoset p),
      gsp4ConvTerm f1 f2 z r ≠ 0 → r ∈ S1 := fun z r hr ↦ by
    refine (Set.Finite.mem_toFinset _).mpr ?_
    induction r using Quotient.inductionOn' with
    | h x =>
      change gsp4ConvTerm f1 f2 z (x : GSp4LeftCoset p) ≠ 0 at hr
      rw [(gsp4ConvTerm_spec f1 f2 z x).1] at hr
      change gsp4HeckeCoset f1 (x : GSp4LeftCoset p) ≠ 0
      rw [(gsp4HeckeCoset_spec f1 x).1]; exact left_ne_zero_of_mul hr
  have hS12_sub : Function.support (fun q : GSp4LeftCoset p ↦
      if cartanIwasawaCochar p q = w then gsp4HeckeCoset (f1 * f2) q else 0) ⊆
      (((S1 ×ˢ S2).image fun pq ↦
        ((Quotient.out pq.1 * Quotient.out pq.2 : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)) :
        Set _) := by
    intro q hq
    induction q using Quotient.inductionOn' with
    | h g =>
      have hne : (f1 * f2).toFun g ≠ 0 := by
        change (if cartanIwasawaCochar p (g : GSp4LeftCoset p) = w then
          gsp4HeckeCoset (f1 * f2) (g : GSp4LeftCoset p) else 0) ≠ 0 at hq
        by_cases h : cartanIwasawaCochar p (g : GSp4LeftCoset p) = w
        · simp only [h, ↓reduceIte, (gsp4HeckeCoset_spec (f1 * f2) g).1] at hq; exact hq
        · simp [h] at hq
      rw [(gsp4Hecke_algebra_apply f1 f2 0 g).2.2.2.2.2.2] at hne
      have hex : ∃ r : GSp4LeftCoset p, gsp4ConvTerm f1 f2 g r ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (by simp [hall])
      rcases hex with ⟨r, hr⟩
      have hr1 : r ∈ S1 := hconv_supp1 g r hr
      let r2 : GSp4LeftCoset p :=
        (((Quotient.out r)⁻¹ * g : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
      have hr2 : r2 ∈ S2 := (Set.Finite.mem_toFinset _).mpr (by
        have hre : gsp4ConvTerm f1 f2 g r =
            f1.toFun (Quotient.out r) * f2.toFun ((Quotient.out r)⁻¹ * g) := by
          have hout : ((Quotient.out r : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = r :=
            Quotient.out_eq' r
          have h := (gsp4ConvTerm_spec f1 f2 g (Quotient.out r)).1
          rwa [hout] at h
        rw [hre] at hr
        change gsp4HeckeCoset f2 _ ≠ 0
        rw [(gsp4HeckeCoset_spec f2 _).1]; exact right_ne_zero_of_mul hr)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(r, r2), Finset.mem_product.mpr ⟨hr1, hr2⟩, QuotientGroup.eq.mpr ?_⟩)
      simpa [mul_assoc] using QuotientGroup.eq.mp (Quotient.out_eq' r2)
  let S12 : Finset (GSp4LeftCoset p) := (S1 ×ˢ S2).image fun pq ↦
    ((Quotient.out pq.1 * Quotient.out pq.2 : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
  have hLHS : (∑ᶠ q : GSp4LeftCoset p,
      if cartanIwasawaCochar p q = w then gsp4HeckeCoset (f1 * f2) q else 0) =
      ∑ r ∈ S1, f1.toFun (Quotient.out r) *
        ∑ q2 ∈ S2, if cartanIwasawaCochar p q2 = w - cartanIwasawaCochar p r then
          f2.toFun (Quotient.out q2) else 0 := by
    rw [finsum_eq_sum_of_support_subset _ hS12_sub]
    have hstep : ∀ q ∈ S12,
        (if cartanIwasawaCochar p q = w then gsp4HeckeCoset (f1 * f2) q else 0) =
        ∑ r ∈ S1, if cartanIwasawaCochar p q = w then
          f1.toFun (Quotient.out r) * f2.toFun ((Quotient.out r)⁻¹ * Quotient.out q) else 0 := by
      intro q _
      have hout : ((Quotient.out q : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = q :=
        Quotient.out_eq' q
      have hsub : Function.support (gsp4ConvTerm f1 f2 (Quotient.out q)) ⊆ (S1 : Set _) :=
        fun r hr ↦ Finset.mem_coe.mpr (hconv_supp1 (Quotient.out q) r hr)
      by_cases hqw : cartanIwasawaCochar p q = w
      · simp only [hqw, ↓reduceIte]
        have hcos := (gsp4HeckeCoset_spec (f1 * f2) (Quotient.out q)).1
        rw [hout] at hcos
        rw [hcos, (gsp4Hecke_algebra_apply f1 f2 0 (Quotient.out q)).2.2.2.2.2.2,
          finsum_eq_sum_of_support_subset _ hsub]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have houtr : ((Quotient.out r : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = r :=
          Quotient.out_eq' r
        have h := (gsp4ConvTerm_spec f1 f2 (Quotient.out q) (Quotient.out r)).1
        rwa [houtr] at h
      · simp [hqw]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have houtr : ((Quotient.out r : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = r := Quotient.out_eq' r
    let wr : CartanCochar := cartanIwasawaCocharG p (Quotient.out r)
    rcases (cartanIwasawaCocharG_spec p (Quotient.out r)).1 with
      ⟨xr, s1r, s2r, s3r, kr, hkr, hreq⟩
    let b := cartanCocharMat p wr * cartanUnipMat xr s1r s2r s3r
    have hreq' : Quotient.out r = b * kr := hreq
    have hriw : cartanIwasawaCochar p r = wr := by
      have h := (cartanIwasawaCochar_laws p 0 0 0 0 0 (Quotient.out r)).1
      rwa [houtr] at h
    have hfin1 : (∑ q ∈ S12, if cartanIwasawaCochar p q = w then
        f1.toFun (Quotient.out r) * f2.toFun ((Quotient.out r)⁻¹ * Quotient.out q) else 0) =
        ∑ᶠ q : GSp4LeftCoset p, if cartanIwasawaCochar p q = w then
          f1.toFun (Quotient.out r) * gsp4HeckeCoset f2 ((gsp4LeftMulEquiv b).symm q) else 0 := by
      have hterm : ∀ q : GSp4LeftCoset p,
          gsp4HeckeCoset f2 ((gsp4LeftMulEquiv b).symm q) =
            f2.toFun ((Quotient.out r)⁻¹ * Quotient.out q) := fun q ↦ by
        have houtq : ((Quotient.out q : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = q :=
          Quotient.out_eq' q
        have hlm := (gsp4LeftMulEquiv_mk b (Quotient.out q)).2
        rw [houtq] at hlm
        rw [hlm, (gsp4HeckeCoset_spec f2 _).1]
        have hEq : (Quotient.out r)⁻¹ * Quotient.out q =
            kr⁻¹ * (b⁻¹ * Quotient.out q) * 1 := by
          calc (Quotient.out r)⁻¹ * Quotient.out q
              = (b * kr)⁻¹ * Quotient.out q := by rw [hreq']
            _ = kr⁻¹ * (b⁻¹ * Quotient.out q) * 1 := by group
        rw [hEq, f2.biInv _ ((cartanCompactSubgroup p).inv_mem hkr) 1
          (cartanCompactSubgroup p).one_mem]
      have hsubq : Function.support (fun q : GSp4LeftCoset p ↦
          if cartanIwasawaCochar p q = w then
            f1.toFun (Quotient.out r) * gsp4HeckeCoset f2 ((gsp4LeftMulEquiv b).symm q)
          else 0) ⊆ (S12 : Set _) := by
        intro q hq
        induction q using Quotient.inductionOn' with
        | h x =>
          have hne : gsp4HeckeCoset f2 ((gsp4LeftMulEquiv b).symm (x : GSp4LeftCoset p)) ≠ 0 := by
            by_contra hz
            have : (if cartanIwasawaCochar p (x : GSp4LeftCoset p) = w then
                f1.toFun (Quotient.out r) *
                  gsp4HeckeCoset f2 ((gsp4LeftMulEquiv b).symm (x : GSp4LeftCoset p))
                else 0) = 0 := by simp [hz]
            exact hq this
          rw [(gsp4LeftMulEquiv_mk b x).2, (gsp4HeckeCoset_spec f2 _).1] at hne
          have hbx : f2.toFun ((Quotient.out r)⁻¹ * x) ≠ 0 := by
            have hEq : (Quotient.out r)⁻¹ * x = kr⁻¹ * (b⁻¹ * x) * 1 := by
              calc (Quotient.out r)⁻¹ * x = (b * kr)⁻¹ * x := by rw [hreq']
                _ = kr⁻¹ * (b⁻¹ * x) * 1 := by group
            rwa [hEq, f2.biInv _ ((cartanCompactSubgroup p).inv_mem hkr) 1
              (cartanCompactSubgroup p).one_mem]
          let r2 : GSp4LeftCoset p := (((Quotient.out r)⁻¹ * x : CartanGSp4 ℚ_[p]) :
            GSp4LeftCoset p)
          have hr2 : r2 ∈ S2 := (Set.Finite.mem_toFinset _).mpr (by
            change gsp4HeckeCoset f2 _ ≠ 0; rwa [(gsp4HeckeCoset_spec f2 _).1])
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨(r, r2), Finset.mem_product.mpr ⟨hr, hr2⟩, QuotientGroup.eq.mpr ?_⟩)
          simpa [mul_assoc] using QuotientGroup.eq.mp (Quotient.out_eq' r2)
      rw [finsum_eq_sum_of_support_subset _ hsubq]
      refine Finset.sum_congr rfl fun q _ ↦ by rw [hterm q]
    rw [hfin1, ← finsum_comp_equiv (gsp4LeftMulEquiv b)]
    have hcomp : ∀ q2 : GSp4LeftCoset p,
        (if cartanIwasawaCochar p (gsp4LeftMulEquiv b q2) = w then
          f1.toFun (Quotient.out r) *
            gsp4HeckeCoset f2 ((gsp4LeftMulEquiv b).symm (gsp4LeftMulEquiv b q2)) else 0) =
        f1.toFun (Quotient.out r) *
          (if cartanIwasawaCochar p q2 = w - cartanIwasawaCochar p r then
            gsp4HeckeCoset f2 q2 else 0) := fun q2 ↦ by
      rw [Equiv.symm_apply_apply]
      induction q2 using Quotient.inductionOn' with
      | h y =>
        rw [(gsp4LeftMulEquiv_mk b y).1, (cartanIwasawaCochar_laws p _ xr s1r s2r s3r y).2.2,
          ← hriw]
        have hiff : cartanIwasawaCochar p r + cartanIwasawaCochar p (y : GSp4LeftCoset p) = w ↔
            cartanIwasawaCochar p (y : GSp4LeftCoset p) = w - cartanIwasawaCochar p r :=
          ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h, add_sub_cancel]⟩
        by_cases h : cartanIwasawaCochar p (y : GSp4LeftCoset p) = w - cartanIwasawaCochar p r
        · simp [h]
        · simp [mt hiff.mp h, h]
    simp_rw [hcomp]
    rw [← mul_finsum]
    congr 1
    have hsub2 : Function.support (fun q2 : GSp4LeftCoset p ↦
        if cartanIwasawaCochar p q2 = w - cartanIwasawaCochar p r then
          gsp4HeckeCoset f2 q2 else 0) ⊆ (S2 : Set _) := fun q2 hq2 ↦ by
      by_cases h : cartanIwasawaCochar p q2 = w - cartanIwasawaCochar p r
      · simp only [Function.mem_support, h, ↓reduceIte] at hq2
        exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hq2)
      · simp [Function.mem_support, h] at hq2
    rw [finsum_eq_sum_of_support_subset _ hsub2]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    have hout2 : ((Quotient.out q2 : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = q2 :=
      Quotient.out_eq' q2
    have hq2_eq : gsp4HeckeCoset f2 q2 = f2.toFun (Quotient.out q2) := by
      have h := (gsp4HeckeCoset_spec f2 (Quotient.out q2)).1
      rwa [hout2] at h
    rw [hq2_eq]
  rw [satakeCoeff_eq, hLHS]
  have hpart : ∀ F : GSp4LeftCoset p → ℚ,
      ∑ r ∈ S1, F r =
        ∑ w1 ∈ W1, ∑ r ∈ S1 with cartanIwasawaCochar p r = w1, F r := fun F ↦
    (Finset.sum_fiberwise_of_maps_to (fun r hr ↦ Finset.mem_image_of_mem _ hr) F).symm
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w1 _ ↦ ?_
  rw [satakeCoeff_eq, satakeCoeff_eq]
  have hsub1 : Function.support (fun q : GSp4LeftCoset p ↦
      if cartanIwasawaCochar p q = w1 then gsp4HeckeCoset f1 q else 0) ⊆ (S1 : Set _) :=
    fun q hq ↦ by
      by_cases h : cartanIwasawaCochar p q = w1
      · simp only [Function.mem_support, h, ↓reduceIte] at hq
        exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hq)
      · simp [Function.mem_support, h] at hq
  have hsub2 : Function.support (fun q : GSp4LeftCoset p ↦
      if cartanIwasawaCochar p q = w - w1 then gsp4HeckeCoset f2 q else 0) ⊆ (S2 : Set _) :=
    fun q hq ↦ by
      by_cases h : cartanIwasawaCochar p q = w - w1
      · simp only [Function.mem_support, h, ↓reduceIte] at hq
        exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hq)
      · simp [Function.mem_support, h] at hq
  rw [finsum_eq_sum_of_support_subset _ hsub1, finsum_eq_sum_of_support_subset _ hsub2]
  have hpow : (p : ℚ) ^ (-(2 * w.a + w.b)) =
      (p : ℚ) ^ (-(2 * w1.a + w1.b)) * (p : ℚ) ^ (-(2 * (w - w1).a + (w - w1).b)) := by
    rw [← zpow_add₀ hp0]; congr 1
    rw [sub_eq_add_neg]
    simp only [cartanCochar_add_a, cartanCochar_add_b, cartanCochar_neg_a, cartanCochar_neg_b]
    ring
  have hfib : (∑ r ∈ S1 with cartanIwasawaCochar p r = w1,
      f1.toFun (Quotient.out r) *
        ∑ q2 ∈ S2, if cartanIwasawaCochar p q2 = w - cartanIwasawaCochar p r then
          f2.toFun (Quotient.out q2) else 0) =
      (∑ r ∈ S1, if cartanIwasawaCochar p r = w1 then gsp4HeckeCoset f1 r else 0) *
      (∑ q2 ∈ S2, if cartanIwasawaCochar p q2 = w - w1 then gsp4HeckeCoset f2 q2 else 0) := by
    have h1 : ∀ r ∈ S1.filter (fun r ↦ cartanIwasawaCochar p r = w1),
        f1.toFun (Quotient.out r) *
          (∑ q2 ∈ S2, if cartanIwasawaCochar p q2 = w - cartanIwasawaCochar p r then
            f2.toFun (Quotient.out q2) else 0) =
        f1.toFun (Quotient.out r) *
          (∑ q2 ∈ S2,
            if cartanIwasawaCochar p q2 = w - w1 then gsp4HeckeCoset f2 q2 else 0) := by
      intro r hr
      rw [(Finset.mem_filter.mp hr).2]
      congr 1; refine Finset.sum_congr rfl fun q2 _ ↦ ?_
      have hout2 : ((Quotient.out q2 : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = q2 :=
        Quotient.out_eq' q2
      have hq2_eq : gsp4HeckeCoset f2 q2 = f2.toFun (Quotient.out q2) := by
        have h := (gsp4HeckeCoset_spec f2 (Quotient.out q2)).1
        rwa [hout2] at h
      rw [hq2_eq]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, Finset.sum_filter]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have houtr : ((Quotient.out r : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = r := Quotient.out_eq' r
    have hr_eq : gsp4HeckeCoset f1 r = f1.toFun (Quotient.out r) := by
      have h := (gsp4HeckeCoset_spec f1 (Quotient.out r)).1
      rwa [houtr] at h
    rw [hr_eq]
  rw [hfib, hpow]; ring

/-- The genuine Satake transform $\mathcal{S} : \mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)
\to \mathbb{Q}[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]$ as a $\mathbb{Q}$-algebra
homomorphism. -/
noncomputable def satakeTransform (p : ℕ) [Fact p.Prime] :
    GSp4Hecke p →ₐ[ℚ] SatakeLaurent ℚ where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (satakeCoeff p f)
    (satakeCoeff_finSupp f))
  map_zero' := by
    apply AddMonoidAlgebra.ext; ext w; exact satakeCoeff_zero w
  map_add' f1 f2 := by
    apply AddMonoidAlgebra.ext; ext w; exact satakeCoeff_add f1 f2 w
  map_one' := by
    apply AddMonoidAlgebra.ext; ext w
    change satakeCoeff p 1 w = (AddMonoidAlgebra.single (0 : CartanCochar) (1 : ℚ)).coeff w
    rw [satakeCoeff_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : w = 0 <;> simp [h, eq_comm]
  map_mul' f1 f2 := by
    apply AddMonoidAlgebra.ext; ext w
    change satakeCoeff p (f1 * f2) w = _
    rw [satakeCoeff_mul, AddMonoidAlgebra.coeff_mul]
    let W1 := (gsp4HeckeCoset_spec f1 1).2.toFinset.image (cartanIwasawaCochar p)
    let F1 := Finsupp.ofSupportFinite (satakeCoeff p f1) (satakeCoeff_finSupp f1)
    let F2 := Finsupp.ofSupportFinite (satakeCoeff p f2) (satakeCoeff_finSupp f2)
    have hsub_W1 : F1.support ⊆ W1 := by
      intro w1 hw1
      have hne : satakeCoeff p f1 w1 ≠ 0 := by simpa [F1, Finsupp.mem_support_iff] using hw1
      rw [satakeCoeff_eq] at hne
      have hsum := right_ne_zero_of_mul hne
      have hex : ∃ q : GSp4LeftCoset p,
          (if cartanIwasawaCochar p q = w1 then gsp4HeckeCoset f1 q else 0) ≠ 0 := by
        by_contra hall; push Not at hall; exact hsum (by simp [hall])
      rcases hex with ⟨q, hq⟩
      by_cases hqw : cartanIwasawaCochar p q = w1
      · simp only [hqw, ↓reduceIte] at hq
        exact Finset.mem_image.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr hq, hqw⟩
      · exact absurd (by simp [hqw]) hq
    change ∑ w1 ∈ W1, satakeCoeff p f1 w1 * satakeCoeff p f2 (w - w1) =
      F1.sum fun a1 b1 ↦ F2.sum fun a2 b2 ↦ if a1 + a2 = w then b1 * b2 else 0
    rw [Finsupp.sum, Finset.sum_subset hsub_W1]
    · refine Finset.sum_congr rfl fun w1 _ ↦ ?_
      rw [Finsupp.sum]
      by_cases hmem : w - w1 ∈ F2.support
      · rw [Finset.sum_eq_single (w - w1)]
        · simp [F1, F2, add_sub_cancel]
        · intro w2 _ hne; simp [show w1 + w2 ≠ w from fun heq ↦ hne (eq_sub_of_add_eq' heq)]
        · intro hnot; exact absurd hmem hnot
      · have h0 : satakeCoeff p f2 (w - w1) = 0 := by
          simpa [F2, Finsupp.mem_support_iff] using hmem
        rw [h0, mul_zero]; symm; refine Finset.sum_eq_zero fun w2 _ ↦ ?_
        have hne : w1 + w2 ≠ w := fun heq ↦ hmem (by rwa [← eq_sub_of_add_eq' heq])
        simp [hne]
    · intro w1 _ hnot
      have h0 : F1 w1 = 0 := by simpa [F1, Finsupp.mem_support_iff] using hnot
      simp [h0]
  commutes' r := by
    apply AddMonoidAlgebra.ext; ext w
    have halg : algebraMap ℚ (GSp4Hecke p) r = r • (1 : GSp4Hecke p) := by
      rw [Algebra.algebraMap_eq_smul_one]
    rw [halg]
    change satakeCoeff p (r • (1 : GSp4Hecke p)) w =
      (AddMonoidAlgebra.single (0 : CartanCochar) r).coeff w
    rw [satakeCoeff_smul, satakeCoeff_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : w = 0 <;> simp [h, eq_comm]

/-- Coefficient extraction for `satakeTransform`. -/
theorem satakeTransform_coeff (p : ℕ) [Fact p.Prime] (f : GSp4Hecke p) (w : CartanCochar) :
    (satakeTransform p f).coeff w = satakeCoeff p f w := by
  rfl

/-- Evaluating $\mathcal{S}(f)$ at $(1, p^2, p)$ recovers the total left-coset sum
$\sum_{q \in G / K_p} f(q)$. -/
theorem satakeTransform_eval_vol (p : ℕ) [Fact p.Prime] (f : GSp4Hecke p) :
    satakeEval (1 : ℚˣ) (satakeUnitP p ^ 2) (satakeUnitP p) (satakeTransform p f) =
      ∑ᶠ q : GSp4LeftCoset p, gsp4HeckeCoset f q := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let S := (gsp4HeckeCoset_spec f 1).2.toFinset
  let W := S.image (cartanIwasawaCochar p)
  have hdec : satakeTransform p f =
      ∑ w ∈ W, AddMonoidAlgebra.single w (satakeCoeff p f w) := by
    apply AddMonoidAlgebra.ext; ext u
    rw [satakeTransform_coeff, satakeLaurent_coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hmem : u ∈ W
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      by_contra hne
      have hsum : (∑ᶠ q : GSp4LeftCoset p,
          if cartanIwasawaCochar p q = u then gsp4HeckeCoset f q else 0) ≠ 0 :=
        right_ne_zero_of_mul hne
      have hex : ∃ q : GSp4LeftCoset p,
          (if cartanIwasawaCochar p q = u then gsp4HeckeCoset f q else 0) ≠ 0 := by
        by_contra hall; push Not at hall; exact hsum (by simp [hall])
      rcases hex with ⟨q, hq⟩
      by_cases hqu : cartanIwasawaCochar p q = u
      · simp only [hqu, ↓reduceIte] at hq
        exact hmem (Finset.mem_image.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr hq, hqu⟩)
      · exact absurd (by simp [hqu]) hq
  rw [hdec, map_sum]
  have hterm : ∀ w ∈ W,
      satakeEval (1 : ℚˣ) (satakeUnitP p ^ 2) (satakeUnitP p)
        (AddMonoidAlgebra.single w (satakeCoeff p f w)) =
      ∑ q ∈ S with cartanIwasawaCochar p q = w, gsp4HeckeCoset f q := by
    intro w _
    rw [satakeEval_single, satakeCoeff_eq]
    have hpow :
        (((1 : ℚˣ) ^ w.c * (satakeUnitP p ^ 2) ^ w.a * satakeUnitP p ^ w.b : ℚˣ) : ℚ) =
        (p : ℚ) ^ (2 * w.a + w.b) := by
      simp only [one_zpow, one_mul, Units.val_mul, Units.val_zpow_eq_zpow_val,
        Units.val_pow_eq_pow_val, satakeUnitP_val]
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp0]; congr 1
    rw [Rat.cast_id, hpow, mul_comm ((p : ℚ) ^ (-(2 * w.a + w.b))), mul_assoc,
      ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, mul_one]
    have hsub : Function.support (fun q : GSp4LeftCoset p ↦
        if cartanIwasawaCochar p q = w then gsp4HeckeCoset f q else 0) ⊆ (S : Set _) :=
      fun q hq ↦ by
        by_cases h : cartanIwasawaCochar p q = w
        · simp only [Function.mem_support, h, ↓reduceIte] at hq
          exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hq)
        · simp [Function.mem_support, h] at hq
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_filter]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem _ hq),
    finsum_eq_sum_of_support_subset _ (s := S) (fun q hq ↦ Finset.mem_coe.mpr
      ((Set.Finite.mem_toFinset _).mpr hq))]

/-- Central similitude operator $R_p = \mathbf{1}_{K_p \mathrm{diag}(p, p, p, p) K_p}$. -/
noncomputable def gsp4HeckeRp (p : ℕ) [Fact p.Prime] : GSp4Hecke p :=
  gsp4HeckeBasis p ⟨⟨1, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩

/-- Inverse central similitude operator $R_p^{-1} = \mathbf{1}_{K_p \mathrm{diag}(p^{-1}, p^{-1},
p^{-1}, p^{-1}) K_p}$. -/
noncomputable def gsp4HeckeRpInv (p : ℕ) [Fact p.Prime] : GSp4Hecke p :=
  gsp4HeckeBasis p ⟨⟨-1, -1, -2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩

/-- Primary Hecke operator $T(p) = \mathbf{1}_{K_p \mathrm{diag}(p, p, 1, 1) K_p}$. -/
noncomputable def gsp4HeckeTp (p : ℕ) [Fact p.Prime] : GSp4Hecke p :=
  gsp4HeckeBasis p ⟨⟨1, 1, 1⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩

/-- Secondary Hecke operator $T_1(p^2) = \mathbf{1}_{K_p \mathrm{diag}(p^2, p, 1, p) K_p}$. -/
noncomputable def gsp4HeckeT1p2 (p : ℕ) [Fact p.Prime] : GSp4Hecke p :=
  gsp4HeckeBasis p ⟨⟨2, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩

/-- Degree-$2$ top Hecke operator $T_0(p^2) = \mathbf{1}_{K_p \mathrm{diag}(p^2, p^2, 1, 1) K_p}$.
-/
noncomputable def gsp4HeckeT0p2 (p : ℕ) [Fact p.Prime] : GSp4Hecke p :=
  gsp4HeckeBasis p ⟨⟨2, 2, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩

/-- Defining double-coset basis expressions for the canonical Hecke generators. -/
theorem gsp4Hecke_generators_eq (p : ℕ) [Fact p.Prime] :
    gsp4HeckeRp p =
      gsp4HeckeBasis p ⟨⟨1, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ ∧
    gsp4HeckeRpInv p =
      gsp4HeckeBasis p
        ⟨⟨-1, -1, -2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ ∧
    gsp4HeckeTp p =
      gsp4HeckeBasis p ⟨⟨1, 1, 1⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ ∧
    gsp4HeckeT1p2 p =
      gsp4HeckeBasis p ⟨⟨2, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ ∧
    gsp4HeckeT0p2 p =
      gsp4HeckeBasis p
        ⟨⟨2, 2, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end SatakeTransformDef

/-! ### 2. $W(C_2)$-Invariance via Siegel and Klingen Parabolic Descent -/

section WeylInvariance

/-- Injectivity of canonical $p$-adic unipotent box representatives in $G / K_p$. -/
theorem satake_unip_rep_inj {p : ℕ} [Fact p.Prime] (w : CartanCochar) (B : ℕ) :
    Function.Injective (fun t : Fin (p ^ B) × Fin (p ^ (2 * B)) × Fin (p ^ B) × Fin (p ^ B) ↦
      ((cartanCocharMat p w *
        cartanUnipMat (satakePadicRep p B t.1) (satakePadicRep p (2 * B) t.2.1)
          (satakePadicRep p B t.2.2.1) (satakePadicRep p B t.2.2.2) :
        CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)) := by
  intro t1 t2 h
  rcases t1 with ⟨x1, a1, b1, c1⟩; rcases t2 with ⟨x2, a2, b2, c2⟩
  have hmem : (cartanCocharMat p w * cartanUnipMat (satakePadicRep p B x1)
      (satakePadicRep p (2 * B) a1) (satakePadicRep p B b1) (satakePadicRep p B c1))⁻¹ *
      (cartanCocharMat p w * cartanUnipMat (satakePadicRep p B x2)
      (satakePadicRep p (2 * B) a2) (satakePadicRep p B b2) (satakePadicRep p B c2)) ∈
      cartanCompactSubgroup p := QuotientGroup.eq.mp h
  have hmul : (cartanCocharMat p w * cartanUnipMat (satakePadicRep p B x1)
      (satakePadicRep p (2 * B) a1) (satakePadicRep p B b1) (satakePadicRep p B c1))⁻¹ *
      (cartanCocharMat p w * cartanUnipMat (satakePadicRep p B x2)
      (satakePadicRep p (2 * B) a2) (satakePadicRep p B b2) (satakePadicRep p B c2)) =
      (cartanUnipMat (satakePadicRep p B x1) (satakePadicRep p (2 * B) a1)
        (satakePadicRep p B b1) (satakePadicRep p B c1))⁻¹ *
      cartanUnipMat (satakePadicRep p B x2) (satakePadicRep p (2 * B) a2)
        (satakePadicRep p B b2) (satakePadicRep p B c2) := by group
  rw [hmul, (cartanUnipMat_laws _ _ _ _ 0 0 0 0).2.2, (cartanUnipMat_laws _ _ _ _ _ _ _ _).2.1,
    cartanUnipMat_mem_compact_iff] at hmem
  have hx : x1 = x2 := ((satakePadicRep_existsUnique B).2.1 x1 x2).mp (by
    rw [show satakePadicRep p B x1 - satakePadicRep p B x2 =
      -(-satakePadicRep p B x1 + satakePadicRep p B x2) by ring, norm_neg]; exact hmem.1)
  subst hx
  have hc : c1 = c2 := ((satakePadicRep_existsUnique B).2.1 c1 c2).mp (by
    rw [show satakePadicRep p B c1 - satakePadicRep p B c2 =
      -(-satakePadicRep p B c1 + satakePadicRep p B c2) by ring, norm_neg]; exact hmem.2.2.2)
  subst hc
  have hb : b1 = b2 := ((satakePadicRep_existsUnique B).2.1 b1 b2).mp (by
    have h2 := hmem.2.2.1
    rw [show -(satakePadicRep p B b1 + satakePadicRep p B x1 * satakePadicRep p B c1) -
      satakePadicRep p B x1 * -satakePadicRep p B c1 + satakePadicRep p B b2 =
      -(satakePadicRep p B b1 - satakePadicRep p B b2) by ring, norm_neg] at h2
    exact h2)
  subst hb
  have ha : a1 = a2 := ((satakePadicRep_existsUnique (2 * B)).2.1 a1 a2).mp (by
    have h1 := hmem.2.1
    rw [show -(satakePadicRep p (2 * B) a1 + 2 * satakePadicRep p B x1 * satakePadicRep p B b1 +
      satakePadicRep p B x1 ^ 2 * satakePadicRep p B c1) -
      2 * satakePadicRep p B x1 * -(satakePadicRep p B b1 + satakePadicRep p B x1 *
        satakePadicRep p B c1) +
      satakePadicRep p B x1 ^ 2 * -satakePadicRep p B c1 + satakePadicRep p (2 * B) a2 =
      -(satakePadicRep p (2 * B) a1 - satakePadicRep p (2 * B) a2) by ring, norm_neg] at h1
    exact h1)
  subst ha; rfl

/-- Every spherical Hecke function has uniformly bounded unipotent Iwasawa support. -/
theorem satake_hecke_box_bound {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p) :
    ∃ B : ℕ, ∀ (w : CartanCochar) (x s1 s2 s3 : ℚ_[p]),
      f.toFun (cartanCocharMat p w * cartanUnipMat x s1 s2 s3) ≠ 0 →
        ‖x‖ ≤ (p : ℝ) ^ B ∧ ‖s1‖ ≤ (p : ℝ) ^ (2 * B) ∧
        ‖s2‖ ≤ (p : ℝ) ^ B ∧ ‖s3‖ ≤ (p : ℝ) ^ B := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases gsp4Hecke_eq_sum_basis f with ⟨s, hfeq⟩
  let B : ℕ := s.sup fun v ↦ (2 * v.val.a - v.val.c).toNat
  refine ⟨B, fun w x s1 s2 s3 hne ↦ ?_⟩
  let v := cartanDomInvariant p (cartanCocharMat p w * cartanUnipMat x s1 s2 s3)
  have hv_mem : v ∈ s := by
    by_contra hnot
    apply hne
    rw [hfeq, gsp4Hecke_sum_apply]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [(gsp4Hecke_algebra_apply _ 0 _ _).2.2.2.2.2.1, gsp4HeckeBasis_apply]
    have hvu : v ≠ u := fun h ↦ hnot (h ▸ hu)
    simp [v, hvu]
  have hb := cartan_doubleCoset_iwasawa_bounds (v := v) rfl
  have hdom := (cartanIsDominant_iff v.val).mp v.isDom
  have hle : 2 * v.val.a - v.val.c ≤ (B : ℤ) := by
    have hnat : (2 * v.val.a - v.val.c).toNat ≤ B :=
      Finset.le_sup (f := fun u : CartanDomCochar ↦ (2 * u.val.a - u.val.c).toNat) hv_mem
    have := Int.toNat_of_nonneg (show 0 ≤ 2 * v.val.a - v.val.c by omega)
    omega
  refine ⟨le_trans hb.2.2.2.2.2.2.2.1
      (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hp1.le hle),
    le_trans hb.2.2.2.2.2.2.2.2.2.2 (by
      rw [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      exact zpow_le_zpow_right₀ hp1.le (by omega)),
    le_trans hb.2.2.2.2.2.2.2.2.1
      (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hp1.le hle),
    le_trans hb.2.2.2.2.2.2.2.2.2.1
      (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hp1.le hle)⟩

/-- Finite $p$-adic box summation formula for the Satake coefficient `satakeCoeff`. -/
theorem satake_coeff_eq_box_sum {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p) (w : CartanCochar)
    {B : ℕ} (hB : ∀ (x s1 s2 s3 : ℚ_[p]),
      f.toFun (cartanCocharMat p w * cartanUnipMat x s1 s2 s3) ≠ 0 →
        ‖x‖ ≤ (p : ℝ) ^ B ∧ ‖s1‖ ≤ (p : ℝ) ^ (2 * B) ∧
        ‖s2‖ ≤ (p : ℝ) ^ B ∧ ‖s3‖ ≤ (p : ℝ) ^ B) :
    satakeCoeff p f w = (p : ℚ) ^ (-(2 * w.a + w.b)) *
      ∑ x : Fin (p ^ B), ∑ s1 : Fin (p ^ (2 * B)), ∑ s2 : Fin (p ^ B), ∑ s3 : Fin (p ^ B),
        f.toFun (cartanCocharMat p w *
          cartanUnipMat (satakePadicRep p B x) (satakePadicRep p (2 * B) s1)
            (satakePadicRep p B s2) (satakePadicRep p B s3)) := by
  classical
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [satakeCoeff_eq]; congr 1
  let φ : Fin (p ^ B) × Fin (p ^ (2 * B)) × Fin (p ^ B) × Fin (p ^ B) → GSp4LeftCoset p :=
    fun t ↦ ((cartanCocharMat p w *
      cartanUnipMat (satakePadicRep p B t.1) (satakePadicRep p (2 * B) t.2.1)
        (satakePadicRep p B t.2.2.1) (satakePadicRep p B t.2.2.2) :
      CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
  have hsub : Function.support (fun q : GSp4LeftCoset p ↦
      if cartanIwasawaCochar p q = w then gsp4HeckeCoset f q else 0) ⊆
      ((Finset.univ.image φ) : Set _) := by
    intro q hq
    induction q using Quotient.inductionOn' with
    | h g =>
      change (if cartanIwasawaCochar p (g : GSp4LeftCoset p) = w then
        gsp4HeckeCoset f (g : GSp4LeftCoset p) else 0) ≠ 0 at hq
      have hqw : cartanIwasawaCochar p (g : GSp4LeftCoset p) = w := by
        by_contra hne; exact hq (by simp [hne])
      simp only [hqw, ↓reduceIte, (gsp4HeckeCoset_spec f g).1] at hq
      rcases (cartanIwasawaCocharG_spec p g).1 with ⟨x, s1, s2, s3, k, hk, hgeq⟩
      have hwg : cartanIwasawaCocharG p g = w := by
        rwa [← (cartanIwasawaCochar_laws p 0 0 0 0 0 g).1]
      rw [hwg] at hgeq
      have htu_ne : f.toFun (cartanCocharMat p w * cartanUnipMat x s1 s2 s3) ≠ 0 := by
        have h1 := f.biInv 1 (cartanCompactSubgroup p).one_mem k hk
          (cartanCocharMat p w * cartanUnipMat x s1 s2 s3)
        rw [one_mul, ← hgeq] at h1; rwa [← h1]
      rcases hB x s1 s2 s3 htu_ne with ⟨hxB, hs1B, hs2B, hs3B⟩
      rcases ((satakePadicRep_existsUnique B).2.2 x hxB).exists with ⟨mx, hmx⟩
      let dx := satakePadicRep p B mx - x
      have hdx : ‖dx‖ ≤ 1 := by rwa [show dx = -(x - satakePadicRep p B mx) by ring, norm_neg]
      rcases ((satakePadicRep_existsUnique B).2.2 s3 hs3B).exists with ⟨m3, hm3⟩
      let d3 := satakePadicRep p B m3 - s3
      have hd3 : ‖d3‖ ≤ 1 := by
        rwa [show d3 = -(s3 - satakePadicRep p B m3) by ring, norm_neg]
      have hs2' : ‖s2 - dx * s3‖ ≤ (p : ℝ) ^ B := by
        rw [sub_eq_add_neg]; refine (Padic.nonarchimedean _ _).trans (max_le hs2B ?_)
        rw [norm_neg, norm_mul]
        exact le_trans (mul_le_mul hdx hs3B (norm_nonneg _) zero_le_one) (by rw [one_mul])
      rcases ((satakePadicRep_existsUnique B).2.2 (s2 - dx * s3) hs2').exists with ⟨m2, hm2⟩
      let d2 := satakePadicRep p B m2 - (s2 - dx * s3)
      have hd2 : ‖d2‖ ≤ 1 := by
        rwa [show d2 = -((s2 - dx * s3) - satakePadicRep p B m2) by ring, norm_neg]
      have hs1' : ‖s1 - 2 * dx * s2 + dx ^ 2 * s3‖ ≤ (p : ℝ) ^ (2 * B) := by
        have h2B : (p : ℝ) ^ B ≤ (p : ℝ) ^ (2 * B) := pow_le_pow_right₀ hp1.le (by omega)
        have hnorm2 : ‖(2 : ℚ_[p])‖ ≤ 1 := by
          simpa using Padic.norm_int_le_one (p := p) (2 : ℤ)
        have ht1 : ‖-(2 * dx * s2)‖ ≤ (p : ℝ) ^ (2 * B) := by
          rw [norm_neg, norm_mul, norm_mul]
          have h2dx : ‖(2 : ℚ_[p])‖ * ‖dx‖ ≤ 1 := le_trans (mul_le_mul
            hnorm2 hdx (norm_nonneg _) zero_le_one) (by norm_num)
          exact le_trans (mul_le_mul h2dx (le_trans hs2B h2B) (norm_nonneg _) zero_le_one)
            (by rw [one_mul])
        have ht2 : ‖dx ^ 2 * s3‖ ≤ (p : ℝ) ^ (2 * B) := by
          rw [norm_mul, norm_pow]
          have hdx2 : ‖dx‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg dx]
          exact le_trans (mul_le_mul hdx2 (le_trans hs3B h2B) (norm_nonneg _) zero_le_one)
            (by rw [one_mul])
        rw [sub_eq_add_neg]
        exact (Padic.nonarchimedean _ _).trans
          (max_le ((Padic.nonarchimedean _ _).trans (max_le hs1B ht1)) ht2)
      rcases ((satakePadicRep_existsUnique (2 * B)).2.2 _ hs1').exists with ⟨m1, hm1⟩
      let d1 := satakePadicRep p (2 * B) m1 - (s1 - 2 * dx * s2 + dx ^ 2 * s3)
      have hd1 : ‖d1‖ ≤ 1 := by
        rwa [show d1 = -((s1 - 2 * dx * s2 + dx ^ 2 * s3) - satakePadicRep p (2 * B) m1) by ring,
          norm_neg]
      have huk : cartanUnipMat dx d1 d2 d3 ∈ cartanCompactSubgroup p :=
        (cartanUnipMat_mem_compact_iff dx d1 d2 d3).mpr ⟨hdx, hd1, hd2, hd3⟩
      have hprod : cartanUnipMat x s1 s2 s3 * cartanUnipMat dx d1 d2 d3 =
          cartanUnipMat (satakePadicRep p B mx) (satakePadicRep p (2 * B) m1)
            (satakePadicRep p B m2) (satakePadicRep p B m3) := by
        rw [(cartanUnipMat_laws x s1 s2 s3 dx d1 d2 d3).2.1]
        congr 1 <;> simp only [dx, d1, d2, d3] <;> ring
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(mx, m1, m2, m3), Finset.mem_univ _,
        QuotientGroup.eq.mpr ?_⟩)
      have hrel : (cartanCocharMat p w * cartanUnipMat (satakePadicRep p B mx)
          (satakePadicRep p (2 * B) m1) (satakePadicRep p B m2) (satakePadicRep p B m3))⁻¹ * g =
          (cartanUnipMat dx d1 d2 d3)⁻¹ * k := by rw [hgeq, ← hprod]; group
      rw [hrel]; exact (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem huk) hk
  rw [finsum_eq_sum_of_support_subset _ hsub,
    Finset.sum_image (fun a _ b _ h ↦ satake_unip_rep_inj w B h)]
  have heval : ∀ t : Fin (p ^ B) × Fin (p ^ (2 * B)) × Fin (p ^ B) × Fin (p ^ B),
      (if cartanIwasawaCochar p (φ t) = w then gsp4HeckeCoset f (φ t) else 0) =
      f.toFun (cartanCocharMat p w *
        cartanUnipMat (satakePadicRep p B t.1) (satakePadicRep p (2 * B) t.2.1)
          (satakePadicRep p B t.2.2.1) (satakePadicRep p B t.2.2.2)) := fun t ↦ by
    simp only [φ, (cartanIwasawaCochar_laws p w _ _ _ _ 1).2.1, ↓reduceIte,
      (gsp4HeckeCoset_spec f _).1]
  rw [Finset.sum_congr rfl fun t _ ↦ heval t]
  simp only [Fintype.sum_prod_type]

/-- Shared rank-$1$ $\mathrm{GL}_2(\mathbb{Q}_p)$ Satake symmetry lemma: any function $F(u, v, x)$
invariant under left/right $\mathrm{GL}_2(\mathbb{Z}_p)$ action on
$\bigl(\begin{smallmatrix} p^u & p^u x \\ 0 & p^v \end{smallmatrix}\bigr)$ satisfies
$p^{-u} \sum_x F(u, v, x) = p^{-v} \sum_y F(v, u, y)$. -/
theorem satake_gl2_symm {p : ℕ} [Fact p.Prime] (F : ℤ → ℤ → ℚ_[p] → ℚ) (B : ℕ)
    (u v : ℤ) (huv : v ≤ u)
    (hB_uv : ∀ x : ℚ_[p], F u v x ≠ 0 → ‖x‖ ≤ (p : ℝ) ^ B)
    (hB_big : (u - v).toNat ≤ B)
    (h_swap : F v u 0 = F u v 0)
    (h_small : ∀ x : ℚ_[p], ‖x‖ ≤ (p : ℝ) ^ ((u - v).toNat) → F u v x = F u v 0)
    (h_large : ∀ (a b : ℤ) (k : ℕ) (x : ℚ_[p]), 1 ≤ k → a ≤ b + k →
      ‖x‖ = (p : ℝ) ^ k → F a b x = F (a - k) (b + k) 0) :
    (p : ℚ) ^ (-u) * ∑ m : Fin (p ^ B), F u v (satakePadicRep p B m) =
      (p : ℚ) ^ (-v) * ∑ m : Fin (p ^ B), F v u (satakePadicRep p B m) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let d : ℕ := (u - v).toNat
  have hd : (d : ℤ) = u - v := Int.toNat_of_nonneg (by omega)
  have hnorm_dichot : ∀ (m : Fin (p ^ B)) (k0 : ℕ), k0 ≤ B →
      ‖satakePadicRep p B m‖ ≤ (p : ℝ) ^ k0 ∨
      ∃ j ∈ Finset.Icc (k0 + 1) B, ‖satakePadicRep p B m‖ = (p : ℝ) ^ j := by
    intro m k0 _
    by_cases hle : ‖satakePadicRep p B m‖ ≤ (p : ℝ) ^ k0
    · exact Or.inl hle
    · right
      push Not at hle
      have hnz : satakePadicRep p B m ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hle; linarith [pow_pos (zero_lt_one.trans hp1) k0]
      have hnorm := Padic.norm_eq_zpow_neg_valuation hnz
      have hup := (satakePadicRep_existsUnique B).1 m
      rw [hnorm] at hle hup
      have hv_lt : (k0 : ℤ) < -(satakePadicRep p B m).valuation := by
        rw [← zpow_natCast] at hle; exact (zpow_lt_zpow_iff_right₀ hp1).mp hle
      have hv_le : -(satakePadicRep p B m).valuation ≤ (B : ℤ) := by
        rw [← zpow_natCast] at hup; exact (zpow_le_zpow_iff_right₀ hp1).mp hup
      let j : ℕ := (-(satakePadicRep p B m).valuation).toNat
      have hj : (j : ℤ) = -(satakePadicRep p B m).valuation := Int.toNat_of_nonneg (by omega)
      refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hnorm, ← hj, zpow_natCast]
  have hsplit_sum : ∀ (G : ℚ_[p] → ℚ) (k0 : ℕ), k0 ≤ B →
      ∑ m : Fin (p ^ B), G (satakePadicRep p B m) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin (p ^ B) ↦
          ‖satakePadicRep p B m‖ ≤ (p : ℝ) ^ k0), G (satakePadicRep p B m)) +
      ∑ j ∈ Finset.Icc (k0 + 1) B,
        ∑ m ∈ Finset.univ.filter (fun m : Fin (p ^ B) ↦
            ‖satakePadicRep p B m‖ = (p : ℝ) ^ j), G (satakePadicRep p B m) := by
    intro G k0 hk0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin (p ^ B) ↦ ‖satakePadicRep p B m‖ ≤ (p : ℝ) ^ k0)]
    congr 1
    rw [← Finset.sum_biUnion]
    · congr 1; ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hnot
        rcases hnorm_dichot m k0 hk0 with hle | ⟨j, hj, heq⟩
        · exact absurd hle hnot
        · exact ⟨j, hj, heq⟩
      · rintro ⟨j, hj, heq⟩; rw [heq]; push Not
        exact pow_lt_pow_right₀ hp1 (by have := (Finset.mem_Icc.mp hj).1; omega)
    · intro j1 _ j2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_filter]; intro m _ h1 h2; rw [h1] at h2
      exact hne ((StrictMono.injective (pow_right_strictMono₀ hp1)) h2)
  have hLHS : ∑ m : Fin (p ^ B), F u v (satakePadicRep p B m) =
      (p : ℚ) ^ d * F u v 0 +
      ∑ j ∈ Finset.Icc 1 (B - d),
        ((p : ℚ) ^ (d + j - 1) * ((p : ℚ) - 1)) * F (v - (j : ℤ)) (u + (j : ℤ)) 0 := by
    rw [hsplit_sum (F u v) d hB_big]
    have h1 : (∑ m ∈ Finset.univ.filter (fun m : Fin (p ^ B) ↦
        ‖satakePadicRep p B m‖ ≤ (p : ℝ) ^ d), F u v (satakePadicRep p B m)) =
        (p : ℚ) ^ d * F u v 0 := by
      have hc : ∀ m ∈ Finset.univ.filter (fun m : Fin (p ^ B) ↦
          ‖satakePadicRep p B m‖ ≤ (p : ℝ) ^ d), F u v (satakePadicRep p B m) = F u v 0 :=
        fun m hm ↦ h_small _ (Finset.mem_filter.mp hm).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, satakePadicRep_card_le hB_big, nsmul_eq_mul,
        Nat.cast_pow]
    rw [h1]; congr 1
    refine Finset.sum_bij (fun k _ ↦ k - d) ?_ ?_ ?_ ?_
    · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 hk1 k2 hk2 h; have := (Finset.mem_Icc.mp hk1).1; have := (Finset.mem_Icc.mp hk2).1
      omega
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact ⟨d + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hc : ∀ m ∈ Finset.univ.filter (fun m : Fin (p ^ B) ↦
          ‖satakePadicRep p B m‖ = (p : ℝ) ^ k),
          F u v (satakePadicRep p B m) =
            F (v - ((k - d : ℕ) : ℤ)) (u + ((k - d : ℕ) : ℤ)) 0 := by
        intro m hm
        have hEq := h_large u v k (satakePadicRep p B m) (by omega) (by omega)
          (Finset.mem_filter.mp hm).2
        have ha : u - (k : ℤ) = v - ((k - d : ℕ) : ℤ) := by omega
        have hb : v + (k : ℤ) = u + ((k - d : ℕ) : ℤ) := by omega
        rwa [ha, hb] at hEq
      rw [Finset.sum_congr rfl hc, Finset.sum_const, satakePadicRep_card_eq (by omega) hk2,
        nsmul_eq_mul, show d + (k - d) - 1 = k - 1 by omega]
      have hcast : ((p ^ (k - 1) * (p - 1) : ℕ) : ℚ) =
          (p : ℚ) ^ (k - 1) * ((p : ℚ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
      rw [hcast]
  have hRHS : ∑ m : Fin (p ^ B), F v u (satakePadicRep p B m) =
      F u v 0 +
      ∑ j ∈ Finset.Icc 1 (B - d),
        ((p : ℚ) ^ (j - 1) * ((p : ℚ) - 1)) * F (v - (j : ℤ)) (u + (j : ℤ)) 0 := by
    rw [hsplit_sum (F v u) 0 (Nat.zero_le B)]
    have h0 : (∑ m ∈ Finset.univ.filter (fun m : Fin (p ^ B) ↦
        ‖satakePadicRep p B m‖ ≤ (p : ℝ) ^ 0), F v u (satakePadicRep p B m)) = F u v 0 := by
      have hfilt : Finset.univ.filter (fun m : Fin (p ^ B) ↦
          ‖satakePadicRep p B m‖ ≤ (p : ℝ) ^ 0) = {⟨0, pow_pos hp.pos B⟩} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          pow_zero]
        have h0eq : satakePadicRep p B ⟨0, pow_pos hp.pos B⟩ = 0 := by
          rw [satakePadicRep_eq]; simp
        have hiff := (satakePadicRep_existsUnique B).2.1 m ⟨0, pow_pos hp.pos B⟩
        rwa [h0eq, sub_zero] at hiff
      rw [hfilt, Finset.sum_singleton, show satakePadicRep p B ⟨0, pow_pos hp.pos B⟩ = 0 by
        rw [satakePadicRep_eq]; simp, h_swap]
    rw [h0]; congr 1
    have hterm : ∀ j ∈ Finset.Icc 1 B,
        (∑ m ∈ Finset.univ.filter (fun m : Fin (p ^ B) ↦
            ‖satakePadicRep p B m‖ = (p : ℝ) ^ j), F v u (satakePadicRep p B m)) =
        ((p : ℚ) ^ (j - 1) * ((p : ℚ) - 1)) * F (v - (j : ℤ)) (u + (j : ℤ)) 0 := by
      intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      have hc : ∀ m ∈ Finset.univ.filter (fun m : Fin (p ^ B) ↦
          ‖satakePadicRep p B m‖ = (p : ℝ) ^ j),
          F v u (satakePadicRep p B m) = F (v - (j : ℤ)) (u + (j : ℤ)) 0 := fun m hm ↦
        h_large v u j (satakePadicRep p B m) hj1 (by omega) (Finset.mem_filter.mp hm).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, satakePadicRep_card_eq hj1 hj2, nsmul_eq_mul]
      have hcast : ((p ^ (j - 1) * (p - 1) : ℕ) : ℚ) =
          (p : ℚ) ^ (j - 1) * ((p : ℚ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
      rw [hcast]
    rw [Finset.sum_congr rfl hterm]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le B d)) ?_).symm
    intro j hj hnot
    rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
    have hj_gt : B < d + j := by
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
    have hzero : F (v - (j : ℤ)) (u + (j : ℤ)) 0 = 0 := by
      let x0 : ℚ_[p] := ((cartanPrimeUnit p ^ (-((d + j : ℕ) : ℤ)) : ℚ_[p]ˣ) : ℚ_[p])
      have hx0_norm : ‖x0‖ = (p : ℝ) ^ (d + j) := by
        simp only [x0, cartan_norm_primeUnit_zpow, neg_neg, zpow_natCast]
      have hEq := h_large u v (d + j) x0 (by omega) (by omega) hx0_norm
      have ha : u - ((d + j : ℕ) : ℤ) = v - (j : ℤ) := by omega
      have hb : v + ((d + j : ℕ) : ℤ) = u + (j : ℤ) := by omega
      rw [ha, hb] at hEq
      rw [← hEq]
      by_contra hne
      have hle := hB_uv x0 hne
      rw [hx0_norm] at hle
      exact not_lt_of_ge ((pow_le_pow_iff_right₀ hp1).mp hle) hj_gt
    rw [hzero, mul_zero]
  rw [hLHS, hRHS, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hpu : (p : ℚ) ^ (-u) * (p : ℚ) ^ d = (p : ℚ) ^ (-v) := by
    rw [← zpow_natCast, ← zpow_add₀ hp0]; congr 1; omega
  congr 1
  · rw [← mul_assoc, hpu]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hpow : (p : ℚ) ^ (-u) * (p : ℚ) ^ (d + j - 1) =
        (p : ℚ) ^ (-v) * (p : ℚ) ^ (j - 1) := by
      rw [show d + j - 1 = d + (j - 1) by omega, pow_add, ← mul_assoc, hpu]
    calc (p : ℚ) ^ (-u) * ((p : ℚ) ^ (d + j - 1) * ((p : ℚ) - 1) * F (v - ↑j) (u + ↑j) 0)
        = ((p : ℚ) ^ (-u) * (p : ℚ) ^ (d + j - 1)) *
            (((p : ℚ) - 1) * F (v - ↑j) (u + ↑j) 0) := by ring
      _ = ((p : ℚ) ^ (-v) * (p : ℚ) ^ (j - 1)) *
            (((p : ℚ) - 1) * F (v - ↑j) (u + ↑j) 0) := by rw [hpow]
      _ = (p : ℚ) ^ (-v) * ((p : ℚ) ^ (j - 1) * ((p : ℚ) - 1) *
            F (v - ↑j) (u + ↑j) 0) := by ring

private noncomputable def satakeSiegelMat {K : Type*} [Field K] (a b c d : K)
    (hdet : a * d - b * c ≠ 0) : CartanGSp4 K where
  mat := let Δ := a * d - b * c
    cartanMat4
      (cartanVec4 a b 0 0) (cartanVec4 c d 0 0)
      (cartanVec4 0 0 (d / Δ) (-c / Δ)) (cartanVec4 0 0 (-b / Δ) (a / Δ))
  sim := 1
  isGSp := by
    rw [cartanIsGSp4_iff]
    have hΔ : ∀ Δ : K, Δ = a * d - b * c → Δ ≠ 0 →
        (cartanMat4 (cartanVec4 a b 0 0) (cartanVec4 c d 0 0)
          (cartanVec4 0 0 (d / Δ) (-c / Δ)) (cartanVec4 0 0 (-b / Δ) (a / Δ)))ᵀ *
        cartanSympJ K *
        cartanMat4 (cartanVec4 a b 0 0) (cartanVec4 c d 0 0)
          (cartanVec4 0 0 (d / Δ) (-c / Δ)) (cartanVec4 0 0 (-b / Δ) (a / Δ)) =
        (1 : K) • cartanSympJ K := by
      intro Δ hΔeq hΔnz; ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        one_mul, Fin.sum_univ_four, cartanSympJ_eq, cartanMat4_apply]
      fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval] <;>
        field_simp [hΔnz] <;> rw [hΔeq] <;> ring
    exact hΔ (a * d - b * c) rfl hdet

private lemma satakeSiegelMat_mem_compact {p : ℕ} [Fact p.Prime] {a b c d : ℚ_[p]}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hdet : ‖a * d - b * c‖ = 1) :
    satakeSiegelMat a b c d (norm_ne_zero_iff.mp (by rw [hdet]; exact one_ne_zero)) ∈
      cartanCompactSubgroup p := by
  rw [cartanCompactSubgroup_mem_iff]
  refine ⟨by simp [satakeSiegelMat], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [satakeSiegelMat, cartanMat4_apply, cartanVec4_eval, norm_div, hdet, ha, hb, hc, hd]

private lemma satakeSiegelMat_conj_u1 {K : Type*} [Field K] (a b c d s1 s2 s3 : K)
    (hdet : a * d - b * c ≠ 0) :
    satakeSiegelMat a b c d hdet * cartanUnipMat 0 s1 s2 s3 *
      (satakeSiegelMat a b c d hdet)⁻¹ =
      cartanUnipMat 0 (a ^ 2 * s1 + 2 * a * b * s2 + b ^ 2 * s3)
        (a * c * s1 + (a * d + b * c) * s2 + b * d * s3)
        (c ^ 2 * s1 + 2 * c * d * s2 + d ^ 2 * s3) := by
  have hmul : satakeSiegelMat a b c d hdet * cartanUnipMat 0 s1 s2 s3 =
      cartanUnipMat 0 (a ^ 2 * s1 + 2 * a * b * s2 + b ^ 2 * s3)
        (a * c * s1 + (a * d + b * c) * s2 + b * d * s3)
        (c ^ 2 * s1 + 2 * c * d * s2 + d ^ 2 * s3) * satakeSiegelMat a b c d hdet := by
    ext1
    · have hΔ : ∀ Δ : K, Δ = a * d - b * c → Δ ≠ 0 →
          cartanMat4 (cartanVec4 a b 0 0) (cartanVec4 c d 0 0)
            (cartanVec4 0 0 (d / Δ) (-c / Δ)) (cartanVec4 0 0 (-b / Δ) (a / Δ)) *
          (cartanUnipMat 0 s1 s2 s3).mat =
          (cartanUnipMat 0 (a ^ 2 * s1 + 2 * a * b * s2 + b ^ 2 * s3)
            (a * c * s1 + (a * d + b * c) * s2 + b * d * s3)
            (c ^ 2 * s1 + 2 * c * d * s2 + d ^ 2 * s3)).mat *
          cartanMat4 (cartanVec4 a b 0 0) (cartanVec4 c d 0 0)
            (cartanVec4 0 0 (d / Δ) (-c / Δ)) (cartanVec4 0 0 (-b / Δ) (a / Δ)) := by
        intro Δ hΔeq hΔnz; ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_four, cartanUnipMat_mat, cartanMat4_apply]
        fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval] <;>
          field_simp [hΔnz] <;> rw [hΔeq] <;> ring
      exact hΔ (a * d - b * c) rfl hdet
    · simp [cartanGSp4_mul_sim, satakeSiegelMat, cartanUnipMat_sim]
  rw [hmul, mul_inv_cancel_right]

private lemma satakeSiegelMat_small_mat_eq {K : Type*} [Field K]
    (x pa pb pca pcb pab : K) (h1 : pab * pb = pa) (h2 : pab * pca = pcb) :
    (satakeSiegelMat 1 (-pab * x) 0 1 (by norm_num)).mat *
      (Matrix.diagonal (cartanVec4 pa pb pca pcb) * (cartanUnipMat x 0 0 0).mat) =
    Matrix.diagonal (cartanVec4 pa pb pca pcb) * (cartanUnipMat 0 0 0 0).mat := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four, satakeSiegelMat,
    cartanUnipMat_mat, cartanMat4_apply]
  fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval]
  · linear_combination -x * h1
  · linear_combination x * h2

private lemma satakeSiegelMat_large_mat_eq {K : Type*} [Field K]
    (uε pa pb pca pcb pk pmk pexp pak pbk pcak pcbk : K)
    (hε : uε ≠ 0) (hp12 : pa * pmk = pak) (hp34 : pmk * pk = 1)
    (hp56 : pb * pk = pbk) (hp78 : pexp * pak = pb)
    (hp90 : pk * pcbk = pcb) (hpab : pcak * pmk = pca) (hpcd : pexp * pcb = pcak) :
    (satakeSiegelMat 1 0 (-uε⁻¹ * pexp) 1 (by norm_num)).mat *
      (Matrix.diagonal (cartanVec4 pa pb pca pcb) *
        (cartanUnipMat (pmk * uε) 0 0 0).mat) *
      (satakeSiegelMat 0 1 uε⁻¹ (-uε⁻¹ * pk) (by simp [hε])).mat =
    (satakeSiegelMat 1 0 0 (-uε⁻¹) (by simp [hε])).mat *
      (Matrix.diagonal (cartanVec4 pak pbk pcak pcbk) *
        (cartanUnipMat 0 0 0 0).mat) := by
  have h1 : (0 : K) * (-uε⁻¹ * pk) - 1 * uε⁻¹ = -uε⁻¹ := by ring
  have h2 : (1 : K) * (-uε⁻¹) - 0 * 0 = -uε⁻¹ := by ring
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four, satakeSiegelMat,
    cartanUnipMat_mat, cartanMat4_apply, h1, h2]
  fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval] <;> field_simp [hε]
  · exact hp12
  · linear_combination -pa * hp34
  · left; linear_combination -pexp * hp12 - hp78
  · linear_combination pexp * pa * hp34 - hp56
  · linear_combination -pexp * pcb * hp34 - pk * hpab + pcak * hp34
  · left; linear_combination -pmk * hpcd - hpab
  · linear_combination -pcb * uε * hp34
  · linear_combination -pmk * hp90 + pcbk * hp34

/-- Siegel parabolic descent: the Satake transform is invariant under the simple reflection
$s_1 \in W(C_2)$. -/
theorem satakeCoeff_s1_inv {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p) (w : CartanCochar) :
    satakeCoeff p f (CartanWeyl.s1 • w) = satakeCoeff p f w := by
  classical
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpadic2 : ‖(2 : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) (2 : ℤ)
  rcases satake_hecke_box_bound f with ⟨B0, hB0⟩
  wlog hle : w.b ≤ w.a generalizing w
  · have hw' : (CartanWeyl.s1 • w).b ≤ (CartanWeyl.s1 • w).a := by
      simp only [cartanWeyl_smul_eval]; omega
    have hinv := this (CartanWeyl.s1 • w) hw'
    have hs12 : CartanWeyl.s1 • (CartanWeyl.s1 • w) = w := by
      ext <;> simp [cartanWeyl_smul_eval]
    rw [hs12] at hinv; exact hinv.symm
  let B : ℕ := max B0 (w.a - w.b).toNat
  have hB_ge : B0 ≤ B := le_max_left _ _
  have hB_big : (w.a - w.b).toNat ≤ B := le_max_right _ _
  have hB_mon : ∀ (u : CartanCochar) (x s1 s2 s3 : ℚ_[p]),
      f.toFun (cartanCocharMat p u * cartanUnipMat x s1 s2 s3) ≠ 0 →
        ‖x‖ ≤ (p : ℝ) ^ B ∧ ‖s1‖ ≤ (p : ℝ) ^ (2 * B) ∧
        ‖s2‖ ≤ (p : ℝ) ^ B ∧ ‖s3‖ ≤ (p : ℝ) ^ B := fun u x s1 s2 s3 hne ↦ by
    rcases hB0 u x s1 s2 s3 hne with ⟨h1, h2, h3, h4⟩
    exact ⟨le_trans h1 (pow_le_pow_right₀ hp1.le hB_ge),
      le_trans h2 (pow_le_pow_right₀ hp1.le (by omega)),
      le_trans h3 (pow_le_pow_right₀ hp1.le hB_ge),
      le_trans h4 (pow_le_pow_right₀ hp1.le hB_ge)⟩
  let N : ℕ := 2 * B
  let F : ℤ → ℤ → ℚ_[p] → ℚ := fun u v x ↦
    ∑ m1 : Fin (p ^ N), ∑ m2 : Fin (p ^ N), ∑ m3 : Fin (p ^ N),
      f.toFun (cartanCocharMat p ⟨u, v, w.c⟩ * cartanUnipMat x 0 0 0 *
        cartanUnipMat 0 (satakePadicRep p N m1) (satakePadicRep p N m2) (satakePadicRep p N m3))
  have hF_box : ∀ u v : ℤ,
      satakeCoeff p f ⟨u, v, w.c⟩ =
        (p : ℚ) ^ (-(u + v)) *
          ((p : ℚ) ^ (-u) * ∑ m : Fin (p ^ N), F u v (satakePadicRep p N m)) := by
    intro u v
    have hBN : ∀ (x s1 s2 s3 : ℚ_[p]),
        f.toFun (cartanCocharMat p ⟨u, v, w.c⟩ * cartanUnipMat x s1 s2 s3) ≠ 0 →
          ‖x‖ ≤ (p : ℝ) ^ N ∧ ‖s1‖ ≤ (p : ℝ) ^ (2 * N) ∧
          ‖s2‖ ≤ (p : ℝ) ^ N ∧ ‖s3‖ ≤ (p : ℝ) ^ N := fun x s1 s2 s3 hne ↦ by
      rcases hB_mon ⟨u, v, w.c⟩ x s1 s2 s3 hne with ⟨h1, h2, h3, h4⟩
      exact ⟨le_trans h1 (pow_le_pow_right₀ hp1.le (by omega)),
        le_trans h2 (pow_le_pow_right₀ hp1.le (by omega)),
        le_trans h3 (pow_le_pow_right₀ hp1.le (by omega)),
        le_trans h4 (pow_le_pow_right₀ hp1.le (by omega))⟩
    rw [satake_coeff_eq_box_sum f ⟨u, v, w.c⟩ hBN]
    have hpow : (p : ℚ) ^ (-(2 * u + v)) = (p : ℚ) ^ (-(u + v)) * (p : ℚ) ^ (-u) := by
      rw [← zpow_add₀ hp0]; congr 1; ring
    rw [hpow, mul_assoc]; congr 2
    refine Finset.sum_congr rfl fun mx _ ↦ ?_
    let emb : Fin (p ^ N) → Fin (p ^ (2 * N)) := fun r ↦
      ⟨p ^ N * r.val, by
        calc p ^ N * r.val < p ^ N * p ^ N :=
              Nat.mul_lt_mul_of_pos_left r.isLt (pow_pos (Fact.out : p.Prime).pos _)
          _ = p ^ (2 * N) := by rw [← pow_add, two_mul]⟩
    have hemb_rep : ∀ r : Fin (p ^ N),
        satakePadicRep p (2 * N) (emb r) = satakePadicRep p N r := by
      intro r
      rw [satakePadicRep_eq, satakePadicRep_eq]
      dsimp only [emb]
      rw [Nat.cast_mul, Nat.cast_pow, mul_comm ((p : ℚ_[p]) ^ N), mul_assoc]
      congr 1
      rw [← cartanPrimeUnit_val p, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← zpow_natCast, ← zpow_add]
      congr 2; omega
    have hsum1 : ∀ (g : Fin (p ^ (2 * N)) → ℚ),
        (∀ m : Fin (p ^ (2 * N)), g m ≠ 0 →
          ‖satakePadicRep p (2 * N) m‖ ≤ (p : ℝ) ^ N) →
        ∑ m : Fin (p ^ (2 * N)), g m = ∑ m : Fin (p ^ N), g (emb m) := by
      intro g hsupp
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image]
        intro r1 _ r2 _ hr
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _)
          (congrArg Fin.val hr))
      · intro m _ hnot; by_contra hne
        have hle := hsupp m hne
        rcases ((satakePadicRep_existsUnique N).2.2 _ hle).exists with ⟨r, hr⟩
        have hmeq : m = emb r := ((satakePadicRep_existsUnique (2 * N)).2.1 _ _).mp
          (by rwa [hemb_rep r])
        exact hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hmeq.symm⟩)
    rw [hsum1 (fun m1 ↦ ∑ m2 : Fin (p ^ N), ∑ m3 : Fin (p ^ N),
        f.toFun (cartanCocharMat p ⟨u, v, w.c⟩ *
          cartanUnipMat (satakePadicRep p N mx) (satakePadicRep p (2 * N) m1)
            (satakePadicRep p N m2) (satakePadicRep p N m3)))]
    · refine Finset.sum_congr rfl fun m1 _ ↦ Finset.sum_congr rfl fun m2 _ ↦
        Finset.sum_congr rfl fun m3 _ ↦ ?_
      rw [hemb_rep m1, mul_assoc]
      have huprod : cartanUnipMat (satakePadicRep p N mx) 0 0 0 *
          cartanUnipMat 0 (satakePadicRep p N m1) (satakePadicRep p N m2)
            (satakePadicRep p N m3) =
          cartanUnipMat (satakePadicRep p N mx) (satakePadicRep p N m1)
            (satakePadicRep p N m2) (satakePadicRep p N m3) := by
        rw [(cartanUnipMat_laws _ 0 0 0 0 _ _ _).2.1]; congr 1 <;> ring
      rw [huprod]
    · intro m1 hne
      have hex : ∃ m2 : Fin (p ^ N), ∃ m3 : Fin (p ^ N),
          f.toFun (cartanCocharMat p ⟨u, v, w.c⟩ *
            cartanUnipMat (satakePadicRep p N mx) (satakePadicRep p (2 * N) m1)
              (satakePadicRep p N m2) (satakePadicRep p N m3)) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (by simp [hall])
      rcases hex with ⟨m2, m3, hm⟩
      exact (hB_mon ⟨u, v, w.c⟩ _ _ _ _ hm).2.1
  have hF_conj : ∀ (g : CartanGSp4 ℚ_[p]) (a b c d : ℚ_[p]),
      ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖d‖ ≤ 1 →
      ∀ (hdet : ‖a * d - b * c‖ = 1),
      let R := satakeSiegelMat a b c d (norm_ne_zero_iff.mp (by rw [hdet]; exact one_ne_zero))
      (∑ m1 : Fin (p ^ N), ∑ m2 : Fin (p ^ N), ∑ m3 : Fin (p ^ N),
        f.toFun (g * R * cartanUnipMat 0 (satakePadicRep p N m1)
          (satakePadicRep p N m2) (satakePadicRep p N m3))) =
      ∑ m1 : Fin (p ^ N), ∑ m2 : Fin (p ^ N), ∑ m3 : Fin (p ^ N),
        f.toFun (g * cartanUnipMat 0 (satakePadicRep p N m1)
          (satakePadicRep p N m2) (satakePadicRep p N m3)) := by
    intro g a b c d ha hb hc hd hdet R
    have hRmem : R ∈ cartanCompactSubgroup p := satakeSiegelMat_mem_compact ha hb hc hd hdet
    have hdnz : a * d - b * c ≠ 0 := norm_ne_zero_iff.mp (by rw [hdet]; exact one_ne_zero)
    have hstep : ∀ (a0 b0 c0 d0 : ℚ_[p]),
        ‖a0‖ ≤ 1 → ‖b0‖ ≤ 1 → ‖c0‖ ≤ 1 → ‖d0‖ ≤ 1 →
        ∀ t : (Fin (p ^ N) × Fin (p ^ N)) × Fin (p ^ N),
        let s1 := satakePadicRep p N t.1.1; let s2 := satakePadicRep p N t.1.2
        let s3 := satakePadicRep p N t.2
        ‖a0 ^ 2 * s1 + 2 * a0 * b0 * s2 + b0 ^ 2 * s3‖ ≤ (p : ℝ) ^ N ∧
        ‖a0 * c0 * s1 + (a0 * d0 + b0 * c0) * s2 + b0 * d0 * s3‖ ≤ (p : ℝ) ^ N ∧
        ‖c0 ^ 2 * s1 + 2 * c0 * d0 * s2 + d0 ^ 2 * s3‖ ≤ (p : ℝ) ^ N := by
      intro a0 b0 c0 d0 ha0 hb0 hc0 hd0 t
      have hs1 := (satakePadicRep_existsUnique N).1 t.1.1
      have hs2 := (satakePadicRep_existsUnique N).1 t.1.2
      have hs3 := (satakePadicRep_existsUnique N).1 t.2
      have hmul1 : ∀ x y : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ (p : ℝ) ^ N →
          ‖x * y‖ ≤ (p : ℝ) ^ N := fun x y hx hy ↦ by
        rw [norm_mul]; simpa using mul_le_mul hx hy (norm_nonneg _) zero_le_one
      have hmul2 : ∀ x y : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun x y hx hy ↦
        by rw [norm_mul]; simpa using mul_le_mul hx hy (norm_nonneg _) zero_le_one
      have haddN : ∀ x y : ℚ_[p], ‖x‖ ≤ (p : ℝ) ^ N → ‖y‖ ≤ (p : ℝ) ^ N →
          ‖x + y‖ ≤ (p : ℝ) ^ N := fun x y hx hy ↦ (Padic.nonarchimedean _ _).trans (max_le hx hy)
      have hadd1 : ∀ x y : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun x y hx hy ↦
        (Padic.nonarchimedean _ _).trans (max_le hx hy)
      refine ⟨haddN _ _ (haddN _ _ (hmul1 _ _ (by rw [norm_pow]; nlinarith [norm_nonneg a0]) hs1)
          (hmul1 _ _ (hmul2 _ _ (hmul2 _ _ hpadic2 ha0) hb0) hs2))
          (hmul1 _ _ (by rw [norm_pow]; nlinarith [norm_nonneg b0]) hs3),
        haddN _ _ (haddN _ _ (hmul1 _ _ (hmul2 _ _ ha0 hc0) hs1)
          (hmul1 _ _ (hadd1 _ _ (hmul2 _ _ ha0 hd0) (hmul2 _ _ hb0 hc0)) hs2))
          (hmul1 _ _ (hmul2 _ _ hb0 hd0) hs3),
        haddN _ _ (haddN _ _ (hmul1 _ _ (by rw [norm_pow]; nlinarith [norm_nonneg c0]) hs1)
          (hmul1 _ _ (hmul2 _ _ (hmul2 _ _ hpadic2 hc0) hd0) hs2))
          (hmul1 _ _ (by rw [norm_pow]; nlinarith [norm_nonneg d0]) hs3)⟩
    let act : ((Fin (p ^ N) × Fin (p ^ N)) × Fin (p ^ N)) →
        ((Fin (p ^ N) × Fin (p ^ N)) × Fin (p ^ N)) := fun t ↦
      have hbd := hstep a b c d ha hb hc hd t
      ((Classical.choose ((satakePadicRep_existsUnique N).2.2 _ hbd.1).exists,
        Classical.choose ((satakePadicRep_existsUnique N).2.2 _ hbd.2.1).exists),
       Classical.choose ((satakePadicRep_existsUnique N).2.2 _ hbd.2.2).exists)
    have hact_spec : ∀ t, ∃ k ∈ cartanCompactSubgroup p,
        R * cartanUnipMat 0 (satakePadicRep p N t.1.1) (satakePadicRep p N t.1.2)
          (satakePadicRep p N t.2) =
        cartanUnipMat 0 (satakePadicRep p N (act t).1.1) (satakePadicRep p N (act t).1.2)
          (satakePadicRep p N (act t).2) * k := by
      intro t
      have hbd := hstep a b c d ha hb hc hd t
      have h1 := Classical.choose_spec ((satakePadicRep_existsUnique N).2.2 _ hbd.1).exists
      have h2 := Classical.choose_spec ((satakePadicRep_existsUnique N).2.2 _ hbd.2.1).exists
      have h3 := Classical.choose_spec ((satakePadicRep_existsUnique N).2.2 _ hbd.2.2).exists
      let u0 := cartanUnipMat 0
        ((a ^ 2 * satakePadicRep p N t.1.1 + 2 * a * b * satakePadicRep p N t.1.2 +
          b ^ 2 * satakePadicRep p N t.2) - satakePadicRep p N (act t).1.1)
        ((a * c * satakePadicRep p N t.1.1 + (a * d + b * c) * satakePadicRep p N t.1.2 +
          b * d * satakePadicRep p N t.2) - satakePadicRep p N (act t).1.2)
        ((c ^ 2 * satakePadicRep p N t.1.1 + 2 * c * d * satakePadicRep p N t.1.2 +
          d ^ 2 * satakePadicRep p N t.2) - satakePadicRep p N (act t).2)
      have hu0 : u0 ∈ cartanCompactSubgroup p :=
        (cartanUnipMat_mem_compact_iff _ _ _ _).mpr ⟨by simp, h1, h2, h3⟩
      refine ⟨u0 * R, (cartanCompactSubgroup p).mul_mem hu0 hRmem, ?_⟩
      have hconj := satakeSiegelMat_conj_u1 a b c d (satakePadicRep p N t.1.1)
        (satakePadicRep p N t.1.2) (satakePadicRep p N t.2) hdnz
      have hprod : cartanUnipMat 0 (satakePadicRep p N (act t).1.1)
          (satakePadicRep p N (act t).1.2) (satakePadicRep p N (act t).2) * u0 =
          R * cartanUnipMat 0 (satakePadicRep p N t.1.1) (satakePadicRep p N t.1.2)
            (satakePadicRep p N t.2) * R⁻¹ := by
        rw [hconj, (cartanUnipMat_laws 0 _ _ _ 0 _ _ _).2.1]
        congr 1 <;> ring
      calc R * cartanUnipMat 0 (satakePadicRep p N t.1.1) (satakePadicRep p N t.1.2)
            (satakePadicRep p N t.2)
          = (R * cartanUnipMat 0 (satakePadicRep p N t.1.1) (satakePadicRep p N t.1.2)
              (satakePadicRep p N t.2) * R⁻¹) * R := by group
        _ = _ := by rw [← hprod, mul_assoc]
    have hact_inj : Function.Injective act := by
      intro t1 t2 heq
      rcases hact_spec t1 with ⟨k1, hk1, h1⟩; rcases hact_spec t2 with ⟨k2, hk2, h2⟩
      rw [heq] at h1
      have hdiff : (cartanUnipMat 0 (satakePadicRep p N t1.1.1) (satakePadicRep p N t1.1.2)
          (satakePadicRep p N t1.2))⁻¹ *
          cartanUnipMat 0 (satakePadicRep p N t2.1.1) (satakePadicRep p N t2.1.2)
            (satakePadicRep p N t2.2) = k1⁻¹ * k2 := by
        have hrel : R * cartanUnipMat 0 (satakePadicRep p N t1.1.1) (satakePadicRep p N t1.1.2)
            (satakePadicRep p N t1.2) * k1⁻¹ =
            R * cartanUnipMat 0 (satakePadicRep p N t2.1.1) (satakePadicRep p N t2.1.2)
              (satakePadicRep p N t2.2) * k2⁻¹ := by rw [h1, h2]; group
        calc _ = (R * cartanUnipMat 0 (satakePadicRep p N t1.1.1) (satakePadicRep p N t1.1.2)
              (satakePadicRep p N t1.2))⁻¹ *
              (R * cartanUnipMat 0 (satakePadicRep p N t2.1.1) (satakePadicRep p N t2.1.2)
                (satakePadicRep p N t2.2) * k2⁻¹ * k2) := by group
          _ = (R * cartanUnipMat 0 (satakePadicRep p N t1.1.1) (satakePadicRep p N t1.1.2)
              (satakePadicRep p N t1.2))⁻¹ *
              (R * cartanUnipMat 0 (satakePadicRep p N t1.1.1) (satakePadicRep p N t1.1.2)
                (satakePadicRep p N t1.2) * k1⁻¹ * k2) := by rw [← hrel]
          _ = k1⁻¹ * k2 := by group
      have hmem : (cartanUnipMat 0 (satakePadicRep p N t1.1.1) (satakePadicRep p N t1.1.2)
          (satakePadicRep p N t1.2))⁻¹ *
          cartanUnipMat 0 (satakePadicRep p N t2.1.1) (satakePadicRep p N t2.1.2)
            (satakePadicRep p N t2.2) ∈ cartanCompactSubgroup p := by
        rw [hdiff]
        exact (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem hk1) hk2
      rw [(cartanUnipMat_laws (0 : ℚ_[p]) _ _ _ 0 0 0 0).2.2] at hmem
      simp only [neg_zero] at hmem
      rw [(cartanUnipMat_laws (0 : ℚ_[p]) _ _ _ 0 _ _ _).2.1,
        cartanUnipMat_mem_compact_iff] at hmem
      have e1 : t1.1.1 = t2.1.1 := ((satakePadicRep_existsUnique N).2.1 _ _).mp (by
        have h := hmem.2.1
        rw [show -(satakePadicRep p N t1.1.1 + 2 * 0 * satakePadicRep p N t1.1.2 +
          0 ^ 2 * satakePadicRep p N t1.2) - 2 * 0 * -(satakePadicRep p N t1.1.2 +
          0 * satakePadicRep p N t1.2) + 0 ^ 2 * -satakePadicRep p N t1.2 +
          satakePadicRep p N t2.1.1 = -(satakePadicRep p N t1.1.1 - satakePadicRep p N t2.1.1) by
            ring, norm_neg] at h; exact h)
      have e2 : t1.1.2 = t2.1.2 := ((satakePadicRep_existsUnique N).2.1 _ _).mp (by
        have h := hmem.2.2.1
        rw [show -(satakePadicRep p N t1.1.2 + 0 * satakePadicRep p N t1.2) -
          0 * -satakePadicRep p N t1.2 + satakePadicRep p N t2.1.2 =
          -(satakePadicRep p N t1.1.2 - satakePadicRep p N t2.1.2) by ring, norm_neg] at h
        exact h)
      have e3 : t1.2 = t2.2 := ((satakePadicRep_existsUnique N).2.1 _ _).mp (by
        have h := hmem.2.2.2
        rw [show -satakePadicRep p N t1.2 + satakePadicRep p N t2.2 =
          -(satakePadicRep p N t1.2 - satakePadicRep p N t2.2) by ring, norm_neg] at h; exact h)
      exact Prod.ext (Prod.ext e1 e2) e3
    have hbij : Function.Bijective act := Finite.injective_iff_bijective.mp hact_inj
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Fintype.sum_prod_type']
    refine Fintype.sum_bijective act hbij _ _ fun t ↦ ?_
    rcases hact_spec t with ⟨k, hk, heq⟩
    rw [mul_assoc, heq, ← mul_assoc]
    simpa [one_mul] using f.biInv 1 (cartanCompactSubgroup p).one_mem k hk _
  have hF_left : ∀ (L : CartanGSp4 ℚ_[p]), L ∈ cartanCompactSubgroup p →
      ∀ (g : CartanGSp4 ℚ_[p]),
      (∑ m1 : Fin (p ^ N), ∑ m2 : Fin (p ^ N), ∑ m3 : Fin (p ^ N),
        f.toFun (L * g * cartanUnipMat 0 (satakePadicRep p N m1)
          (satakePadicRep p N m2) (satakePadicRep p N m3))) =
      ∑ m1 : Fin (p ^ N), ∑ m2 : Fin (p ^ N), ∑ m3 : Fin (p ^ N),
        f.toFun (g * cartanUnipMat 0 (satakePadicRep p N m1)
          (satakePadicRep p N m2) (satakePadicRep p N m3)) := fun L hL g ↦ by
    refine Finset.sum_congr rfl fun m1 _ ↦ Finset.sum_congr rfl fun m2 _ ↦
      Finset.sum_congr rfl fun m3 _ ↦ ?_
    rw [mul_assoc]
    simpa [mul_one] using f.biInv L hL 1 (cartanCompactSubgroup p).one_mem _
  have h_swap : F w.b w.a 0 = F w.a w.b 0 := by
    have hS : satakeSiegelMat (0 : ℚ_[p]) 1 1 0 (by norm_num) ∈ cartanCompactSubgroup p :=
      satakeSiegelMat_mem_compact (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have hmat : satakeSiegelMat (0 : ℚ_[p]) 1 1 0 (by norm_num) *
        cartanCocharMat p ⟨w.b, w.a, w.c⟩ * satakeSiegelMat (0 : ℚ_[p]) 1 1 0 (by norm_num) =
        cartanCocharMat p ⟨w.a, w.b, w.c⟩ := by
      ext1
      · ext i j
        simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, satakeSiegelMat,
          cartanCocharMat_mat_apply, cartanMat4_apply]
        fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval]
      · simp [cartanGSp4_mul_sim, satakeSiegelMat, cartanCocharMat_sim]
    have hu0 : cartanUnipMat (0 : ℚ_[p]) 0 0 0 = 1 :=
      (cartanUnipMat_laws (0 : ℚ_[p]) 0 0 0 0 0 0 0).1
    dsimp only [F]; rw [hu0, mul_one, mul_one, ← hmat, hF_conj _ 0 1 1 0 (by simp) (by simp)
      (by simp) (by simp) (by norm_num), hF_left _ hS]
  have hdiag : ∀ u : CartanCochar, (cartanCocharMat p u).mat = Matrix.diagonal (cartanVec4
      ((cartanPrimeUnit p ^ u.a : ℚ_[p]ˣ) : ℚ_[p])
      ((cartanPrimeUnit p ^ u.b : ℚ_[p]ˣ) : ℚ_[p])
      ((cartanPrimeUnit p ^ (u.c - u.a) : ℚ_[p]ˣ) : ℚ_[p])
      ((cartanPrimeUnit p ^ (u.c - u.b) : ℚ_[p]ˣ) : ℚ_[p])) := fun u ↦ by
    ext i j; simp only [cartanCocharMat_mat_apply, Matrix.diagonal_apply]
  have h_small : ∀ x : ℚ_[p], ‖x‖ ≤ (p : ℝ) ^ (w.a - w.b).toNat →
      F w.a w.b x = F w.a w.b 0 := by
    intro x hx
    let t := -((cartanPrimeUnit p ^ (w.a - w.b) : ℚ_[p]ˣ) : ℚ_[p]) * x
    have ht : ‖t‖ ≤ 1 := by
      simp only [t, norm_mul, norm_neg, cartan_norm_primeUnit_zpow]
      have hd : ((w.a - w.b).toNat : ℤ) = w.a - w.b := Int.toNat_of_nonneg (by omega)
      calc (p : ℝ) ^ (-(w.a - w.b)) * ‖x‖
          ≤ (p : ℝ) ^ (-(w.a - w.b)) * (p : ℝ) ^ (w.a - w.b).toNat :=
            mul_le_mul_of_nonneg_left hx (zpow_nonneg (zero_le_one.trans hp1.le) _)
        _ = 1 := by rw [← zpow_natCast, hd, ← zpow_add₀ (zero_lt_one.trans hp1).ne',
            neg_add_cancel, zpow_zero]
    have hLmem : satakeSiegelMat 1 t 0 1 (by norm_num) ∈ cartanCompactSubgroup p :=
      satakeSiegelMat_mem_compact (by simp) ht (by simp) (by simp) (by norm_num)
    have hmat : satakeSiegelMat 1 t 0 1 (by norm_num) *
        (cartanCocharMat p ⟨w.a, w.b, w.c⟩ * cartanUnipMat x 0 0 0) =
        cartanCocharMat p ⟨w.a, w.b, w.c⟩ * cartanUnipMat 0 0 0 0 := by
      have he1 : ((cartanPrimeUnit p ^ (w.a - w.b) : ℚ_[p]ˣ) : ℚ_[p]) *
          ((cartanPrimeUnit p ^ w.b : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ w.a : ℚ_[p]ˣ) : ℚ_[p]) := by
        rw [← Units.val_mul, ← zpow_add, sub_add_cancel]
      have he2 : ((cartanPrimeUnit p ^ (w.a - w.b) : ℚ_[p]ˣ) : ℚ_[p]) *
          ((cartanPrimeUnit p ^ (w.c - w.a) : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ (w.c - w.b) : ℚ_[p]ˣ) : ℚ_[p]) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      ext1
      · simp only [cartanGSp4_mul_mat, hdiag, t]
        exact satakeSiegelMat_small_mat_eq x _ _ _ _ _ he1 he2
      · simp [cartanGSp4_mul_sim, satakeSiegelMat, cartanCocharMat_sim, cartanUnipMat_sim]
    dsimp only [F]; rw [← hF_left _ hLmem, hmat]
  have h_large : ∀ (a b : ℤ) (k : ℕ) (x : ℚ_[p]), 1 ≤ k → a ≤ b + k →
      ‖x‖ = (p : ℝ) ^ k → F a b x = F (a - k) (b + k) 0 := by
    intro a b k x hk hab hx
    have hxn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; positivity)
    rcases cartan_padic_factor_unit hxn with ⟨e, ε, hε_norm, hxeq⟩
    have he_eq : e = -(k : ℤ) := by
      have h1 : ‖x‖ = (p : ℝ) ^ (-e) := by
        rw [hxeq, norm_mul, cartan_norm_primeUnit_zpow, hε_norm, mul_one]
      rw [hx, ← zpow_natCast] at h1
      have := (zpow_right_strictMono₀ hp1).injective h1; omega
    subst he_eq
    let uε : ℚ_[p] := (ε : ℚ_[p])
    have hxeq' : x = ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) * uε := hxeq
    have hε_nz : uε ≠ 0 := ε.ne_zero
    have hεi_norm : ‖uε⁻¹‖ = 1 := by
      rw [norm_inv, show ‖uε‖ = 1 from hε_norm, inv_one]
    let pk : ℚ_[p] := ((cartanPrimeUnit p ^ (k : ℤ) : ℚ_[p]ˣ) : ℚ_[p])
    let p_exp : ℚ_[p] := ((cartanPrimeUnit p ^ (b - a + (k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p])
    have hpk_le : ‖pk‖ ≤ 1 := by
      rw [show ‖pk‖ = (p : ℝ) ^ (-(k : ℤ)) from cartan_norm_primeUnit_zpow p k]
      exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
    have hpexp_le : ‖p_exp‖ ≤ 1 := by
      rw [show ‖p_exp‖ = (p : ℝ) ^ (-(b - a + (k : ℤ))) from
        cartan_norm_primeUnit_zpow p (b - a + (k : ℤ))]
      exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
    have hLdet : ‖(1 : ℚ_[p]) * 1 - 0 * (-uε⁻¹ * p_exp)‖ = 1 := by simp
    have hRdet : ‖(0 : ℚ_[p]) * (-uε⁻¹ * pk) - 1 * uε⁻¹‖ = 1 := by simp [hεi_norm]
    have hDdet : ‖(1 : ℚ_[p]) * (-uε⁻¹) - 0 * 0‖ = 1 := by simp [hεi_norm]
    have hLmem : satakeSiegelMat 1 0 (-uε⁻¹ * p_exp) 1
        (norm_ne_zero_iff.mp (by rw [hLdet]; norm_num)) ∈ cartanCompactSubgroup p :=
      satakeSiegelMat_mem_compact (by simp) (by simp)
        (by rw [norm_mul, norm_neg, hεi_norm, one_mul]; exact hpexp_le) (by simp) hLdet
    have hDmem : satakeSiegelMat 1 0 0 (-uε⁻¹)
        (norm_ne_zero_iff.mp (by rw [hDdet]; norm_num)) ∈ cartanCompactSubgroup p :=
      satakeSiegelMat_mem_compact (by simp) (by simp) (by simp)
        (by rw [norm_neg]; exact hεi_norm.le) hDdet
    have hmat : satakeSiegelMat 1 0 (-uε⁻¹ * p_exp) 1
          (norm_ne_zero_iff.mp (by rw [hLdet]; norm_num)) *
        (cartanCocharMat p ⟨a, b, w.c⟩ * cartanUnipMat x 0 0 0) *
        satakeSiegelMat 0 1 uε⁻¹ (-uε⁻¹ * pk)
          (norm_ne_zero_iff.mp (by rw [hRdet]; norm_num)) =
        satakeSiegelMat 1 0 0 (-uε⁻¹)
          (norm_ne_zero_iff.mp (by rw [hDdet]; norm_num)) *
        (cartanCocharMat p ⟨a - k, b + k, w.c⟩ * cartanUnipMat 0 0 0 0) := by
      have hp12 : ((cartanPrimeUnit p ^ a : ℚ_[p]ˣ) : ℚ_[p]) *
          ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ (a - k) : ℚ_[p]ˣ) : ℚ_[p]) := by
        rw [← Units.val_mul, ← zpow_add, ← sub_eq_add_neg]
      have hp34 : ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) * pk = 1 := by
        simp only [pk]; rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      have hp56 : ((cartanPrimeUnit p ^ b : ℚ_[p]ˣ) : ℚ_[p]) * pk =
          ((cartanPrimeUnit p ^ (b + k) : ℚ_[p]ˣ) : ℚ_[p]) := by
        simp only [pk]; rw [← Units.val_mul, ← zpow_add]
      have hp78 : p_exp * ((cartanPrimeUnit p ^ (a - k) : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ b : ℚ_[p]ˣ) : ℚ_[p]) := by
        simp only [p_exp]; rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have hp90 : pk * ((cartanPrimeUnit p ^ (w.c - (b + k)) : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ (w.c - b) : ℚ_[p]ˣ) : ℚ_[p]) := by
        simp only [pk]; rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have hpab : ((cartanPrimeUnit p ^ (w.c - (a - k)) : ℚ_[p]ˣ) : ℚ_[p]) *
          ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ (w.c - a) : ℚ_[p]ˣ) : ℚ_[p]) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have hpcd : p_exp * ((cartanPrimeUnit p ^ (w.c - b) : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ (w.c - (a - k)) : ℚ_[p]ˣ) : ℚ_[p]) := by
        simp only [p_exp]; rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      ext1
      · simp only [cartanGSp4_mul_mat, hdiag, hxeq']
        exact satakeSiegelMat_large_mat_eq uε _ _ _ _ pk _ p_exp _ _ _ _
          hε_nz hp12 hp34 hp56 hp78 hp90 hpab hpcd
      · simp [cartanGSp4_mul_sim, satakeSiegelMat, cartanCocharMat_sim, cartanUnipMat_sim]
    dsimp only [F]
    rw [← hF_left _ hLmem, ← hF_conj _ 0 1 uε⁻¹ (-uε⁻¹ * pk) (by simp) (by simp) hεi_norm.le
        (by rw [norm_mul, norm_neg, hεi_norm, one_mul]; exact hpk_le) hRdet,
      hmat, hF_left _ hDmem]
  have hB_uv : ∀ x : ℚ_[p], F w.a w.b x ≠ 0 → ‖x‖ ≤ (p : ℝ) ^ N := fun x hne ↦ by
    have hex : ∃ m1 m2 m3 : Fin (p ^ N),
        f.toFun (cartanCocharMat p ⟨w.a, w.b, w.c⟩ * cartanUnipMat x 0 0 0 *
          cartanUnipMat 0 (satakePadicRep p N m1) (satakePadicRep p N m2)
            (satakePadicRep p N m3)) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by simp [F, hall])
    rcases hex with ⟨m1, m2, m3, hm⟩
    rw [mul_assoc, (cartanUnipMat_laws x 0 0 0 0 _ _ _).2.1] at hm
    simp only [add_zero, mul_zero, sub_zero, zero_add] at hm
    exact le_trans (hB_mon _ _ _ _ _ hm).1 (pow_le_pow_right₀ hp1.le (by omega))
  have hsym := satake_gl2_symm F N w.a w.b hle hB_uv (by omega) h_swap h_small h_large
  have hw_eq : w = ⟨w.a, w.b, w.c⟩ := by ext <;> rfl
  have hs1_eq : CartanWeyl.s1 • w = ⟨w.b, w.a, w.c⟩ := by ext <;> simp [cartanWeyl_smul_eval]
  rw [hs1_eq, hF_box w.b w.a, hw_eq, hF_box w.a w.b, add_comm w.b w.a, hsym]

end WeylInvariance

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
