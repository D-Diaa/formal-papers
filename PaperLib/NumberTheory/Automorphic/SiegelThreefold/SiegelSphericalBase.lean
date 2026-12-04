/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckePoly

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Principal Series and Zonal Spherical Functions for $\mathrm{GSp}_4$

Constructs the unramified principal series representation $I(\chi_\alpha)$ of
$\mathrm{GSp}_4(\mathbb{Q}_p)$, proves uniqueness of its normalized $K_p$-spherical line
$\phi_\alpha^0$, and defines the genuine zonal spherical function
$\omega_\alpha^{\mathrm{sph}}(g)$ via the normalized Satake transform, proving its $K_p$-average
representation, $K_p$-bi-invariance, $W(C_2)$-invariance in $\alpha$, simultaneous Hecke
eigenfunction identity for all $f \in \mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$, and the
Cartan--Godement spherical functional equation unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `unramifiedPrincipalSeries`, `sphericalStdCoset`, `sphericalStdVector`, `gsp4DoubleCosetVol`,
  `zonalSphericalFun`, `zonalSphericalCoset`.

## Main results

* `unramifiedPrincipalSeries_mem_iff`, `sphericalStdVector_spec`, `gsp4DoubleCosetVol_spec`,
  `zonalSphericalFun_eq`, `zonalSphericalFun_biInv`, `zonalSphericalCoset_mk`,
  `zonalSphericalFun_weyl_invariant`, `zonalSphericalFun_eq_avg`, `zonalSphericalFun_hecke_eval`,
  `zonalSphericalFun_hecke_eigen`, `zonalSphericalFun_functional_eq`.

## References

* I. G. Macdonald, *Spherical Functions on a Group of $p$-adic Type*, Ramanujan Inst. Publ.
  **2**, Univ. of Madras, 1971; Springer, 2026, doi:10.1007/978-3-032-15671-6.
* B. H. Gross, *On the Satake isomorphism*, in Galois Representations in Arithmetic Algebraic
  Geometry (Durham, 1996), LMS Lecture Note Ser. **254**, Cambridge Univ. Press, 1998,
  223--237, doi:10.1017/cbo9780511662010.006.

## Tags

unramified principal series, zonal spherical function, Hecke eigenfunction, GSp(4)
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Unramified Principal Series and Zonal Spherical Functions -/

section ZonalSpherical

/-- Unramified principal series space $I(\chi_\alpha)$ of functions $\phi :
\mathrm{GSp}_4(\mathbb{Q}_p) \to K$ transforming on the left under the Borel subgroup by
$\delta_B^{1/2}(t_v) \chi_\alpha(t_v) = p^{-(2 v.a + v.b)} \alpha_0^{v.c} \alpha_1^{v.a}
\alpha_2^{v.b}$. -/
noncomputable def unramifiedPrincipalSeries (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (α0 α1 α2 : Kˣ) : Submodule K (CartanGSp4 ℚ_[p] → K) where
  carrier := {ϕ | ∀ (v : CartanCochar) (x s1 s2 s3 : ℚ_[p]) (g : CartanGSp4 ℚ_[p]),
    ϕ (cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * g) =
      (p : K) ^ (-(2 * v.a + v.b)) * ((α0 ^ v.c * α1 ^ v.a * α2 ^ v.b : Kˣ) : K) * ϕ g}
  zero_mem' := by intro v x s1 s2 s3 g; simp
  add_mem' := by
    intro ϕ1 ϕ2 h1 h2 v x s1 s2 s3 g
    simp only [Pi.add_apply, h1 v x s1 s2 s3 g, h2 v x s1 s2 s3 g, mul_add]
  smul_mem' := by
    intro c ϕ hϕ v x s1 s2 s3 g
    simp only [Pi.smul_apply, smul_eq_mul, hϕ v x s1 s2 s3 g]; ring

/-- Membership characterization for `unramifiedPrincipalSeries`. -/
theorem unramifiedPrincipalSeries_mem_iff {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (α0 α1 α2 : Kˣ) (ϕ : CartanGSp4 ℚ_[p] → K) :
    ϕ ∈ unramifiedPrincipalSeries p α0 α1 α2 ↔
      ∀ (v : CartanCochar) (x s1 s2 s3 : ℚ_[p]) (g : CartanGSp4 ℚ_[p]),
        ϕ (cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * g) =
          (p : K) ^ (-(2 * v.a + v.b)) *
            ((α0 ^ v.c * α1 ^ v.a * α2 ^ v.b : Kˣ) : K) * ϕ g := by exact Iff.rfl

/-- Normalized $K_p$-spherical function on left cosets $G / K_p$ associated to
$(\alpha_0, \alpha_1, \alpha_2)$. -/
noncomputable def sphericalStdCoset (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (α0 α1 α2 : Kˣ) (q : GSp4LeftCoset p) : K :=
  let w := cartanIwasawaCochar p q
  (p : K) ^ (-(2 * w.a + w.b)) * ((α0 ^ w.c * α1 ^ w.a * α2 ^ w.b : Kˣ) : K)

/-- Normalized $K_p$-fixed vector $\phi_\alpha^0 \in I(\chi_\alpha)$ on
$\mathrm{GSp}_4(\mathbb{Q}_p)$. -/
noncomputable def sphericalStdVector (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (α0 α1 α2 : Kˣ) (g : CartanGSp4 ℚ_[p]) : K :=
  sphericalStdCoset p α0 α1 α2 (g : GSp4LeftCoset p)

private lemma cartanIwasawaCocharG_borel_mul {p : ℕ} [Fact p.Prime] (v : CartanCochar)
    (x s1 s2 s3 : ℚ_[p]) (g : CartanGSp4 ℚ_[p]) :
    cartanIwasawaCocharG p (cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * g) =
      v + cartanIwasawaCocharG p g := by
  let w := cartanIwasawaCocharG p g
  rcases (cartanIwasawaCocharG_spec p g).1 with ⟨xg, s1g, s2g, s3g, k, hk, hgeq⟩
  let u1 := (cartanCocharMat p w)⁻¹ * cartanUnipMat x s1 s2 s3 * cartanCocharMat p w
  have hu1 : ∃ x1 a1 a2 a3 : ℚ_[p], u1 = cartanUnipMat x1 a1 a2 a3 := by
    have hconj := cartanCocharMat_conj_unipMat p (-w) x s1 s2 s3
    rw [(cartanCocharMat_hom p w 0).2.2.1, inv_inv] at hconj
    exact ⟨_, _, _, _, hconj⟩
  rcases hu1 with ⟨x1, a1, a2, a3, hu1eq⟩
  have hprod : cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * g =
      cartanCocharMat p (v + w) *
        (cartanUnipMat x1 a1 a2 a3 * cartanUnipMat xg s1g s2g s3g) * k := by
    rw [hgeq, (cartanCocharMat_hom p v w).2.1, ← hu1eq]; dsimp only [u1, w]; group
  rw [(cartanUnipMat_laws x1 a1 a2 a3 xg s1g s2g s3g).2.1] at hprod
  exact (cartanIwasawaCocharG_spec p _).2 (v + w) _ _ _ _ k hk hprod

/-- The normalized spherical vector $\phi_\alpha^0$ lies in $I(\chi_\alpha)$, is right-$K_p$-
invariant, satisfies $\phi_\alpha^0(1) = 1$, and spans the $1$-dimensional $K_p$-fixed line
$I(\chi_\alpha)^{K_p}$. -/
theorem sphericalStdVector_spec {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) :
    sphericalStdVector p α0 α1 α2 ∈ unramifiedPrincipalSeries p α0 α1 α2 ∧
    (∀ g k, k ∈ cartanCompactSubgroup p →
      sphericalStdVector p α0 α1 α2 (g * k) = sphericalStdVector p α0 α1 α2 g) ∧
    sphericalStdVector p α0 α1 α2 1 = 1 ∧
    (∀ ϕ ∈ unramifiedPrincipalSeries p α0 α1 α2,
      (∀ g k, k ∈ cartanCompactSubgroup p → ϕ (g * k) = ϕ g) →
      ∀ g, ϕ g = ϕ 1 * sphericalStdVector p α0 α1 α2 g) := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have heval : ∀ g : CartanGSp4 ℚ_[p],
      sphericalStdVector p α0 α1 α2 g =
        let w := cartanIwasawaCocharG p g
        (p : K) ^ (-(2 * w.a + w.b)) * ((α0 ^ w.c * α1 ^ w.a * α2 ^ w.b : Kˣ) : K) := fun g ↦ by
    simp only [sphericalStdVector, sphericalStdCoset,
      (cartanIwasawaCochar_laws p 0 0 0 0 0 g).1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v x s1 s2 s3 g
    rw [heval, heval, cartanIwasawaCocharG_borel_mul]
    simp only [cartanCochar_add_a, cartanCochar_add_b, cartanCochar_add_c, zpow_add,
      Units.val_mul]
    rw [show -(2 * (v.a + (cartanIwasawaCocharG p g).a) + (v.b + (cartanIwasawaCocharG p g).b)) =
      -(2 * v.a + v.b) + -(2 * (cartanIwasawaCocharG p g).a + (cartanIwasawaCocharG p g).b) by
        ring,
      zpow_add₀ hp0]
    ring
  · intro g k hk
    simp only [sphericalStdVector]
    have hq : ((g * k : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = (g : GSp4LeftCoset p) := by
      refine QuotientGroup.eq.mpr ?_
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact (cartanCompactSubgroup p).inv_mem hk
    rw [hq]
  · rw [heval]
    have h1 : cartanIwasawaCocharG p (1 : CartanGSp4 ℚ_[p]) = 0 :=
      (cartanIwasawaCocharG_spec p 1).2 0 0 0 0 0 1 (cartanCompactSubgroup p).one_mem
        (by rw [(cartanCocharMat_hom p 0 0).1, (cartanUnipMat_laws (0 : ℚ_[p]) 0 0 0 0 0 0 0).1,
          one_mul, one_mul])
    simp [h1]
  · intro ϕ hϕ hK g
    rcases cartan_iwasawa_decomp g with ⟨w, x, s1, s2, s3, k, hk, hgeq⟩
    have hiw : cartanIwasawaCocharG p g = w := (cartanIwasawaCocharG_spec p g).2 w x s1 s2 s3 k hk
      hgeq
    rw [heval, hiw, hgeq, hK _ k hk]
    have h := hϕ w x s1 s2 s3 1
    rw [mul_one] at h; rw [h]; ring

/-- Double-coset index $\mathrm{vol}(K_p g K_p) / \mathrm{vol}(K_p) =
\#(K_p g K_p / K_p) \in \mathbb{Q}_{>0}$. -/
noncomputable def gsp4DoubleCosetVol (p : ℕ) [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) : ℚ :=
  ∑ᶠ q : GSp4LeftCoset p, gsp4HeckeCoset (gsp4HeckeBasis p (cartanDomInvariant p g)) q

/-- Basic properties of `gsp4DoubleCosetVol`: agreement with $\mathrm{ev}_{(1, p^2, p)}
\circ \mathcal{S}$, positivity ($\ge 1$), $K_p$-bi-invariance, and normalization at $1$. -/
theorem gsp4DoubleCosetVol_spec {p : ℕ} [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    gsp4DoubleCosetVol p g =
      satakeEval (1 : ℚˣ) (satakeUnitP p ^ 2) (satakeUnitP p)
        (satakeTransform p (gsp4HeckeBasis p (cartanDomInvariant p g))) ∧
    1 ≤ gsp4DoubleCosetVol p g ∧
    (∀ k1, k1 ∈ cartanCompactSubgroup p → ∀ k2, k2 ∈ cartanCompactSubgroup p →
      gsp4DoubleCosetVol p (k1 * g * k2) = gsp4DoubleCosetVol p g) ∧
    gsp4DoubleCosetVol p 1 = 1 := by
  classical
  have heval : gsp4DoubleCosetVol p g =
      satakeEval (1 : ℚˣ) (satakeUnitP p ^ 2) (satakeUnitP p)
        (satakeTransform p (gsp4HeckeBasis p (cartanDomInvariant p g))) :=
    (satakeTransform_eval_vol p (gsp4HeckeBasis p (cartanDomInvariant p g))).symm
  have hge1 : 1 ≤ gsp4DoubleCosetVol p g := by
    let f := gsp4HeckeBasis p (cartanDomInvariant p g)
    let S := (gsp4HeckeCoset_spec f 1).2.toFinset
    have hsub : Function.support (gsp4HeckeCoset f) ⊆ (S : Set _) := fun q hq ↦
      Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hq)
    have hnn : ∀ q : GSp4LeftCoset p, 0 ≤ gsp4HeckeCoset f q := fun q ↦ by
      induction q using Quotient.inductionOn' with
      | h x =>
        rw [(gsp4HeckeCoset_spec f x).1, gsp4HeckeBasis_apply]
        by_cases h : cartanDomInvariant p x = cartanDomInvariant p g <;> simp [h]
    have hg1 : gsp4HeckeCoset f (g : GSp4LeftCoset p) = 1 := by
      rw [(gsp4HeckeCoset_spec f g).1, gsp4HeckeBasis_apply]; simp
    have hmem : (g : GSp4LeftCoset p) ∈ S :=
      (Set.Finite.mem_toFinset _).mpr (by rw [Function.mem_support, hg1]; norm_num)
    unfold gsp4DoubleCosetVol
    rw [finsum_eq_sum_of_support_subset _ hsub]
    calc (1 : ℚ) = gsp4HeckeCoset f (g : GSp4LeftCoset p) := hg1.symm
      _ ≤ ∑ q ∈ S, gsp4HeckeCoset f q := Finset.single_le_sum (fun q _ ↦ hnn q) hmem
  have hbi : ∀ k1, k1 ∈ cartanCompactSubgroup p → ∀ k2, k2 ∈ cartanCompactSubgroup p →
      gsp4DoubleCosetVol p (k1 * g * k2) = gsp4DoubleCosetVol p g := by
    intro k1 hk1 k2 hk2
    unfold gsp4DoubleCosetVol
    rw [(cartanDomInvariant_laws p g).2.2.1 k1 hk1 k2 hk2]
  have h1 : gsp4DoubleCosetVol p 1 = 1 := by
    unfold gsp4DoubleCosetVol
    rw [← satakeTransform_eval_vol]
    have hinv1 : cartanDomInvariant p (1 : CartanGSp4 ℚ_[p]) =
        ⟨0, (cartanIsDominant_iff 0).mpr ⟨by simp, by simp⟩⟩ := by
      have h := (cartanDomInvariant_laws p 1).2.2.2.1
        ⟨0, (cartanIsDominant_iff 0).mpr ⟨by simp, by simp⟩⟩
      simpa [(cartanCocharMat_hom p 0 0).1] using h
    have hb1 : gsp4HeckeBasis p (cartanDomInvariant p (1 : CartanGSp4 ℚ_[p])) = 1 := by
      rw [hinv1]; ext x
      rw [gsp4HeckeBasis_apply]
      have hiff : cartanDomInvariant p x =
          ⟨0, (cartanIsDominant_iff 0).mpr ⟨by simp, by simp⟩⟩ ↔
          x ∈ cartanCompactSubgroup p := by
        rw [(cartanDomInvariant_laws p x).2.1]
        simp only [(cartanCocharMat_hom p 0 0).1, mul_one]
        constructor
        · rintro ⟨k1, hk1, k2, hk2, rfl⟩; exact (cartanCompactSubgroup p).mul_mem hk1 hk2
        · intro hx; exact ⟨x, hx, 1, (cartanCompactSubgroup p).one_mem, (mul_one x).symm⟩
      by_cases h : x ∈ cartanCompactSubgroup p
      · rw [(gsp4Hecke_algebra_apply 0 0 0 x).2.1 h]; simp [hiff, h]
      · rw [(gsp4Hecke_algebra_apply 0 0 0 x).2.2.1 h]; simp [hiff, h]
    rw [hb1, map_one, map_one]
  exact ⟨heval, hge1, hbi, h1⟩

/-- The genuine zonal spherical function $\omega_\alpha^{\mathrm{sph}}(g)$ on
$\mathrm{GSp}_4(\mathbb{Q}_p)$ associated to Satake parameters $(\alpha_0, \alpha_1, \alpha_2) \in
(K^\times)^3$. -/
noncomputable def zonalSphericalFun (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (g : CartanGSp4 ℚ_[p]) : K :=
  satakeEval α0 α1 α2 (satakeTransform p (gsp4HeckeBasis p (cartanDomInvariant p g))) /
    (gsp4DoubleCosetVol p g : K)

/-- Definitional formula for `zonalSphericalFun`. -/
theorem zonalSphericalFun_eq {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (g : CartanGSp4 ℚ_[p]) :
    zonalSphericalFun p α0 α1 α2 g =
      satakeEval α0 α1 α2 (satakeTransform p (gsp4HeckeBasis p (cartanDomInvariant p g))) /
        (gsp4DoubleCosetVol p g : K) := by
  rfl

/-- $K_p$-bi-invariance and normalization $\omega_\alpha^{\mathrm{sph}}(1) = 1$. -/
theorem zonalSphericalFun_biInv {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) :
    (∀ g k1, k1 ∈ cartanCompactSubgroup p → ∀ k2, k2 ∈ cartanCompactSubgroup p →
      zonalSphericalFun p α0 α1 α2 (k1 * g * k2) = zonalSphericalFun p α0 α1 α2 g) ∧
    zonalSphericalFun p α0 α1 α2 1 = 1 := by
  refine ⟨fun g k1 hk1 k2 hk2 ↦ ?_, ?_⟩
  · unfold zonalSphericalFun
    rw [(cartanDomInvariant_laws p g).2.2.1 k1 hk1 k2 hk2,
      (gsp4DoubleCosetVol_spec g).2.2.1 k1 hk1 k2 hk2]
  · unfold zonalSphericalFun
    rw [(gsp4DoubleCosetVol_spec (1 : CartanGSp4 ℚ_[p])).2.2.2, Rat.cast_one, div_one]
    have hinv1 : cartanDomInvariant p (1 : CartanGSp4 ℚ_[p]) =
        ⟨0, (cartanIsDominant_iff 0).mpr ⟨by simp, by simp⟩⟩ := by
      have h := (cartanDomInvariant_laws p 1).2.2.2.1
        ⟨0, (cartanIsDominant_iff 0).mpr ⟨by simp, by simp⟩⟩
      simpa [(cartanCocharMat_hom p 0 0).1] using h
    have hb1 : gsp4HeckeBasis p (cartanDomInvariant p (1 : CartanGSp4 ℚ_[p])) = 1 := by
      rw [hinv1]; ext x
      rw [gsp4HeckeBasis_apply]
      have hiff : cartanDomInvariant p x =
          ⟨0, (cartanIsDominant_iff 0).mpr ⟨by simp, by simp⟩⟩ ↔
          x ∈ cartanCompactSubgroup p := by
        rw [(cartanDomInvariant_laws p x).2.1]
        simp only [(cartanCocharMat_hom p 0 0).1, mul_one]
        constructor
        · rintro ⟨k1, hk1, k2, hk2, rfl⟩; exact (cartanCompactSubgroup p).mul_mem hk1 hk2
        · intro hx; exact ⟨x, hx, 1, (cartanCompactSubgroup p).one_mem, (mul_one x).symm⟩
      by_cases h : x ∈ cartanCompactSubgroup p
      · rw [(gsp4Hecke_algebra_apply 0 0 0 x).2.1 h]; simp [hiff, h]
      · rw [(gsp4Hecke_algebra_apply 0 0 0 x).2.2.1 h]; simp [hiff, h]
    rw [hb1, map_one, map_one]

/-- Descent of `zonalSphericalFun` to the left-coset space $G / K_p$. -/
noncomputable def zonalSphericalCoset (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) : GSp4LeftCoset p → K :=
  Quotient.lift (zonalSphericalFun p α0 α1 α2) fun g1 g2 h ↦ by
    have hk : g1⁻¹ * g2 ∈ cartanCompactSubgroup p := QuotientGroup.leftRel_apply.mp h
    have heq : g2 = 1 * g1 * (g1⁻¹ * g2) := by group
    rw [heq, (zonalSphericalFun_biInv α0 α1 α2).1 g1 1 (cartanCompactSubgroup p).one_mem _ hk]

/-- Evaluation of `zonalSphericalCoset` on a coset representative. -/
@[simp]
theorem zonalSphericalCoset_mk {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (g : CartanGSp4 ℚ_[p]) :
    zonalSphericalCoset p α0 α1 α2 (g : GSp4LeftCoset p) = zonalSphericalFun p α0 α1 α2 g := by
  rfl

/-- $W(C_2)$-invariance of the zonal spherical function in its Satake parameter $\alpha$. -/
theorem zonalSphericalFun_weyl_invariant {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (w : CartanWeyl) (α0 α1 α2 : Kˣ) (g : CartanGSp4 ℚ_[p]) :
    let β := satakeParamWeyl w α0 α1 α2
    zonalSphericalFun p β.1 β.2.1 β.2.2 g = zonalSphericalFun p α0 α1 α2 g := by
  dsimp only; unfold zonalSphericalFun; congr 1
  have hinv := (satakeInvariantSubalgebra_mem_iff ℚ _).mp
    (satakeTransform_weyl_invariant p (gsp4HeckeBasis p (cartanDomInvariant p g))) w
  rw [← satakeEval_weylAct w α0 α1 α2, hinv]

private lemma satakeEval_satakeTransform_eq_sum {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] (α0 α1 α2 : Kˣ) (f : GSp4Hecke p) :
    satakeEval α0 α1 α2 (satakeTransform p f) =
      ∑ᶠ q : GSp4LeftCoset p, (gsp4HeckeCoset f q : K) * sphericalStdCoset p α0 α1 α2 q := by
  classical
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
      rw [satakeCoeff_eq] at hne
      have hsum := right_ne_zero_of_mul hne
      have hex : ∃ q : GSp4LeftCoset p,
          (if cartanIwasawaCochar p q = u then gsp4HeckeCoset f q else 0) ≠ 0 := by
        by_contra hall; push Not at hall; exact hsum (by simp [hall])
      rcases hex with ⟨q, hq⟩
      by_cases hqu : cartanIwasawaCochar p q = u
      · simp only [hqu, ↓reduceIte] at hq
        exact hmem (Finset.mem_image.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr hq, hqu⟩)
      · exact absurd (by simp [hqu]) hq
  have hsub_all : Function.support (fun q : GSp4LeftCoset p ↦
      (gsp4HeckeCoset f q : K) * sphericalStdCoset p α0 α1 α2 q) ⊆ (S : Set _) := fun q hq ↦ by
    rw [Function.mem_support] at hq
    have h1 : gsp4HeckeCoset f q ≠ 0 := fun h ↦ hq (by simp [h])
    exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr h1)
  rw [hdec, map_sum, finsum_eq_sum_of_support_subset _ hsub_all,
    ← Finset.sum_fiberwise_of_maps_to (g := cartanIwasawaCochar p)
      (fun q hq ↦ Finset.mem_image_of_mem _ hq)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [satakeEval_single, satakeCoeff_eq]
  have hsubw : Function.support (fun q : GSp4LeftCoset p ↦
      if cartanIwasawaCochar p q = w then gsp4HeckeCoset f q else 0) ⊆ (S : Set _) := fun q hq ↦ by
    by_cases h : cartanIwasawaCochar p q = w
    · simp only [Function.mem_support, h, ↓reduceIte] at hq
      exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hq)
    · simp [Function.mem_support, h] at hq
  rw [finsum_eq_sum_of_support_subset _ hsubw, ← Finset.sum_filter, Rat.cast_mul, Rat.cast_zpow,
    Rat.cast_natCast, Rat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqw := (Finset.mem_filter.mp hq).2
  simp only [sphericalStdCoset, hqw]; ring

/-- Average formula: the zonal spherical function equals the normalized $K_p$-average of the
unramified principal series spherical vector $\phi_\alpha^0$ over $K_p g K_p / K_p$. -/
theorem zonalSphericalFun_eq_avg {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (g : CartanGSp4 ℚ_[p]) :
    zonalSphericalFun p α0 α1 α2 g =
      (∑ᶠ q : GSp4LeftCoset p,
        (gsp4HeckeCoset (gsp4HeckeBasis p (cartanDomInvariant p g)) q : K) *
          sphericalStdCoset p α0 α1 α2 q) / (gsp4DoubleCosetVol p g : K) := by
  unfold zonalSphericalFun
  rw [satakeEval_satakeTransform_eq_sum]

/-- Pairing any spherical Hecke operator $f$ against the zonal spherical function recovers
$\mathrm{ev}_\alpha(\mathcal{S}(f))$. -/
theorem zonalSphericalFun_hecke_eval {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (f : GSp4Hecke p) :
    (∑ᶠ q : GSp4LeftCoset p,
      (gsp4HeckeCoset f q : K) * zonalSphericalCoset p α0 α1 α2 q) =
      satakeEval α0 α1 α2 (satakeTransform p f) := by
  classical
  rcases gsp4Hecke_eq_sum_basis f with ⟨s, hf⟩
  have hlin : ∀ v : CartanDomCochar,
      (∑ᶠ q : GSp4LeftCoset p,
        (gsp4HeckeCoset (gsp4HeckeBasis p v) q : K) * zonalSphericalCoset p α0 α1 α2 q) =
      satakeEval α0 α1 α2 (satakeTransform p (gsp4HeckeBasis p v)) := by
    intro v
    let b := gsp4HeckeBasis p v
    let S := (gsp4HeckeCoset_spec b 1).2.toFinset
    have hsub1 : Function.support (fun q : GSp4LeftCoset p ↦
        (gsp4HeckeCoset b q : K) * zonalSphericalCoset p α0 α1 α2 q) ⊆ (S : Set _) :=
      fun q hq ↦ by
        rw [Function.mem_support] at hq
        exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (fun h ↦ hq (by simp [h])))
    have hsub2 : Function.support (gsp4HeckeCoset b) ⊆ (S : Set _) :=
      fun q hq ↦ Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hq)
    have hinv_tv : cartanDomInvariant p (cartanCocharMat p v.val) = v :=
      (cartanDomInvariant_laws p 1).2.2.2.1 v
    have hconst : ∀ q ∈ S, (gsp4HeckeCoset b q : K) * zonalSphericalCoset p α0 α1 α2 q =
        (gsp4HeckeCoset b q : K) * zonalSphericalFun p α0 α1 α2 (cartanCocharMat p v.val) := by
      intro q _
      induction q using Quotient.inductionOn' with
      | h x =>
        rw [(gsp4HeckeCoset_spec b x).1, gsp4HeckeBasis_apply, zonalSphericalCoset_mk]
        by_cases hx : cartanDomInvariant p x = v
        · simp only [hx, ↓reduceIte, Rat.cast_one, one_mul]
          unfold zonalSphericalFun gsp4DoubleCosetVol
          rw [hx, hinv_tv]
        · simp [hx]
    have hvol_ne : (gsp4DoubleCosetVol p (cartanCocharMat p v.val) : K) ≠ 0 := by
      have hpos : (0 : ℚ) < gsp4DoubleCosetVol p (cartanCocharMat p v.val) :=
        lt_of_lt_of_le zero_lt_one (gsp4DoubleCosetVol_spec _).2.1
      exact Rat.cast_ne_zero.mpr (ne_of_gt hpos)
    rw [finsum_eq_sum_of_support_subset _ hsub1, Finset.sum_congr rfl hconst, ← Finset.sum_mul,
      ← Rat.cast_sum, ← finsum_eq_sum_of_support_subset _ hsub2]
    have hvol_eq : (∑ᶠ q : GSp4LeftCoset p, gsp4HeckeCoset b q) =
        gsp4DoubleCosetVol p (cartanCocharMat p v.val) := by
      unfold gsp4DoubleCosetVol; rw [hinv_tv]
    rw [hvol_eq]; unfold zonalSphericalFun; rw [hinv_tv, mul_div_cancel₀ _ hvol_ne]
  rw [hf, map_sum, map_sum]
  let S := s.biUnion fun v ↦ (gsp4HeckeCoset_spec (gsp4HeckeBasis p v) 1).2.toFinset
  have hsub_f : Function.support (fun q : GSp4LeftCoset p ↦
      (gsp4HeckeCoset (∑ v ∈ s, f.toFun (cartanCocharMat p v.val) • gsp4HeckeBasis p v) q : K) *
        zonalSphericalCoset p α0 α1 α2 q) ⊆ (S : Set _) := fun q hq ↦ by
    rw [Function.mem_support] at hq
    have hne : gsp4HeckeCoset
        (∑ v ∈ s, f.toFun (cartanCocharMat p v.val) • gsp4HeckeBasis p v) q ≠ 0 :=
      fun h ↦ hq (by simp [h])
    induction q using Quotient.inductionOn' with
    | h x =>
      rw [(gsp4HeckeCoset_spec _ x).1, gsp4Hecke_sum_apply] at hne
      obtain ⟨v, hvs, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [(gsp4Hecke_algebra_apply (gsp4HeckeBasis p v) 0 _ x).2.2.2.2.2.1] at hvne
      have hbne : gsp4HeckeCoset (gsp4HeckeBasis p v) (x : GSp4LeftCoset p) ≠ 0 := by
        rw [(gsp4HeckeCoset_spec _ x).1]; exact right_ne_zero_of_mul hvne
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨v, hvs, (Set.Finite.mem_toFinset _).mpr hbne⟩)
  rw [finsum_eq_sum_of_support_subset _ hsub_f]
  have hterm : ∀ q ∈ S,
      (gsp4HeckeCoset (∑ v ∈ s, f.toFun (cartanCocharMat p v.val) • gsp4HeckeBasis p v) q : K) *
        zonalSphericalCoset p α0 α1 α2 q =
      ∑ v ∈ s, (f.toFun (cartanCocharMat p v.val) : K) *
        ((gsp4HeckeCoset (gsp4HeckeBasis p v) q : K) * zonalSphericalCoset p α0 α1 α2 q) := by
    intro q _
    induction q using Quotient.inductionOn' with
    | h x =>
      rw [(gsp4HeckeCoset_spec _ x).1, gsp4Hecke_sum_apply, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [(gsp4Hecke_algebra_apply (gsp4HeckeBasis p v) 0 _ x).2.2.2.2.2.1,
        (gsp4HeckeCoset_spec _ x).1, Rat.cast_mul, mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← Finset.mul_sum, map_smul, map_smul, Algebra.smul_def, eq_ratCast]
  congr 1
  have hsubv : Function.support (fun q : GSp4LeftCoset p ↦
      (gsp4HeckeCoset (gsp4HeckeBasis p v) q : K) * zonalSphericalCoset p α0 α1 α2 q) ⊆
      (S : Set _) := fun q hq ↦ by
    rw [Function.mem_support] at hq
    have hbne : gsp4HeckeCoset (gsp4HeckeBasis p v) q ≠ 0 := fun h ↦ hq (by simp [h])
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨v, hv, (Set.Finite.mem_toFinset _).mpr hbne⟩)
  rw [← finsum_eq_sum_of_support_subset _ hsubv, hlin v]

/-- Simultaneous Hecke eigenfunction theorem: for every $f \in
\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$ and every $g \in \mathrm{GSp}_4(\mathbb{Q}_p)$,
$\sum_{q \in G / K_p} f(q) \omega_\alpha^{\mathrm{sph}}(g q) =
\mathrm{ev}_\alpha(\mathcal{S}(f)) \omega_\alpha^{\mathrm{sph}}(g)$. -/
theorem zonalSphericalFun_hecke_eigen {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (f : GSp4Hecke p) (g : CartanGSp4 ℚ_[p]) :
    (∑ᶠ q : GSp4LeftCoset p,
      (gsp4HeckeCoset f q : K) * zonalSphericalCoset p α0 α1 α2 (gsp4LeftMulEquiv g q)) =
      satakeEval α0 α1 α2 (satakeTransform p f) * zonalSphericalFun p α0 α1 α2 g := by
  classical
  let b := gsp4HeckeBasis p (cartanDomInvariant p g)
  let Sb := (gsp4HeckeCoset_spec b 1).2.toFinset
  let Sf := (gsp4HeckeCoset_spec f 1).2.toFinset
  let S : CartanGSp4 ℚ_[p] → K := fun x ↦
    ∑ᶠ q : GSp4LeftCoset p,
      (gsp4HeckeCoset f q : K) * zonalSphericalCoset p α0 α1 α2 (gsp4LeftMulEquiv x q)
  have hS_biInv : ∀ x k1, k1 ∈ cartanCompactSubgroup p → ∀ k2, k2 ∈ cartanCompactSubgroup p →
      S (k1 * x * k2) = S x := by
    intro x k1 hk1 k2 hk2
    dsimp only [S]
    rw [← finsum_comp_equiv (gsp4LeftMulEquiv k2⁻¹)]
    refine finsum_congr fun q ↦ ?_
    induction q using Quotient.inductionOn' with
    | h y =>
      rw [(gsp4LeftMulEquiv_mk k2⁻¹ y).1, (gsp4LeftMulEquiv_mk (k1 * x * k2) _).1,
        (gsp4LeftMulEquiv_mk x y).1, (gsp4HeckeCoset_spec f _).1, (gsp4HeckeCoset_spec f y).1,
        zonalSphericalCoset_mk, zonalSphericalCoset_mk]
      have h1 : f.toFun (k2⁻¹ * y) = f.toFun y := by
        simpa [mul_one] using f.biInv k2⁻¹ ((cartanCompactSubgroup p).inv_mem hk2) 1
          (cartanCompactSubgroup p).one_mem y
      have h2 : k1 * x * k2 * (k2⁻¹ * y) = k1 * (x * y) * 1 := by group
      rw [h1, h2, (zonalSphericalFun_biInv α0 α1 α2).1 _ k1 hk1 1 (cartanCompactSubgroup p).one_mem]
  have hsub_f : ∀ x : CartanGSp4 ℚ_[p], Function.support (fun q : GSp4LeftCoset p ↦
      (gsp4HeckeCoset f q : K) * zonalSphericalCoset p α0 α1 α2 (gsp4LeftMulEquiv x q)) ⊆
      (Sf : Set _) := fun x q hq ↦ by
    rw [Function.mem_support] at hq
    exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (fun h ↦ hq (by simp [h])))
  have hsub_b : Function.support (gsp4HeckeCoset b) ⊆ (Sb : Set _) := fun r hr ↦
    Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hr)
  have hvol_mul : (gsp4DoubleCosetVol p g : K) * S g =
      ∑ r ∈ Sb, ∑ q ∈ Sf, (gsp4HeckeCoset b r : K) * (gsp4HeckeCoset f q : K) *
        zonalSphericalCoset p α0 α1 α2 (gsp4LeftMulEquiv (Quotient.out r) q) := by
    unfold gsp4DoubleCosetVol
    rw [finsum_eq_sum_of_support_subset _ hsub_b, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have houtr : ((Quotient.out r : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = r := Quotient.out_eq' r
    have hbr : gsp4HeckeCoset b r = b.toFun (Quotient.out r) := by
      have h := (gsp4HeckeCoset_spec b (Quotient.out r)).1; rwa [houtr] at h
    rw [hbr, gsp4HeckeBasis_apply]
    by_cases hr : cartanDomInvariant p (Quotient.out r) = cartanDomInvariant p g
    · simp only [hr, ↓reduceIte, Rat.cast_one, one_mul]
      have hSr : S g = S (Quotient.out r) := by
        rcases ((cartanDomInvariant_laws p (Quotient.out r)).2.1 (cartanDomInvariant p g)).mp hr
          with ⟨k1, hk1, k2, hk2, hreq⟩
        rcases (cartanDomInvariant_laws p g).1 with ⟨j1, hj1, j2, hj2, hgeq⟩
        have h1 := hS_biInv (cartanCocharMat p (cartanDomInvariant p g).val) k1 hk1 k2 hk2
        rw [← hreq] at h1
        have h2 := hS_biInv (cartanCocharMat p (cartanDomInvariant p g).val) j1 hj1 j2 hj2
        rw [← hgeq] at h2
        exact h2.trans h1.symm
      rw [hSr]; dsimp only [S]
      rw [finsum_eq_sum_of_support_subset _ (hsub_f (Quotient.out r))]
    · simp [hr]
  let Sbf : Finset (GSp4LeftCoset p) := (Sb ×ˢ Sf).image fun rq ↦
    gsp4LeftMulEquiv (Quotient.out rq.1) rq.2
  have hconv_eq : (∑ r ∈ Sb, ∑ q ∈ Sf, (gsp4HeckeCoset b r : K) * (gsp4HeckeCoset f q : K) *
        zonalSphericalCoset p α0 α1 α2 (gsp4LeftMulEquiv (Quotient.out r) q)) =
      ∑ᶠ x : GSp4LeftCoset p,
        (gsp4HeckeCoset (b * f) x : K) * zonalSphericalCoset p α0 α1 α2 x := by
    have hsub_bf : Function.support (fun x : GSp4LeftCoset p ↦
        (gsp4HeckeCoset (b * f) x : K) * zonalSphericalCoset p α0 α1 α2 x) ⊆ (Sbf : Set _) := by
      intro x hx
      rw [Function.mem_support] at hx
      have hne : gsp4HeckeCoset (b * f) x ≠ 0 := fun h ↦ hx (by simp [h])
      induction x using Quotient.inductionOn' with
      | h y =>
        rw [(gsp4HeckeCoset_spec (b * f) y).1, (gsp4Hecke_algebra_apply b f 0 y).2.2.2.2.2.2] at hne
        have hex : ∃ r : GSp4LeftCoset p, gsp4ConvTerm b f y r ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (by simp [hall])
        rcases hex with ⟨r, hr⟩
        have houtr : ((Quotient.out r : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = r :=
          Quotient.out_eq' r
        have hct := (gsp4ConvTerm_spec b f y (Quotient.out r)).1
        rw [houtr] at hct; rw [hct] at hr
        have hr_in : r ∈ Sb := (Set.Finite.mem_toFinset _).mpr (by
          have h := (gsp4HeckeCoset_spec b (Quotient.out r)).1
          rw [houtr] at h; rw [Function.mem_support, h]; exact left_ne_zero_of_mul hr)
        let q : GSp4LeftCoset p := (((Quotient.out r)⁻¹ * y : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
        have hq_in : q ∈ Sf := (Set.Finite.mem_toFinset _).mpr (by
          rw [Function.mem_support, (gsp4HeckeCoset_spec f _).1]; exact right_ne_zero_of_mul hr)
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(r, q), Finset.mem_product.mpr
          ⟨hr_in, hq_in⟩, ?_⟩)
        dsimp only [q]; rw [(gsp4LeftMulEquiv_mk _ _).1, mul_inv_cancel_left]
    rw [finsum_eq_sum_of_support_subset _ hsub_bf]
    have hstep : ∀ x ∈ Sbf,
        (gsp4HeckeCoset (b * f) x : K) * zonalSphericalCoset p α0 α1 α2 x =
        ∑ r ∈ Sb, (gsp4HeckeCoset b r : K) *
          (gsp4HeckeCoset f ((gsp4LeftMulEquiv (Quotient.out r)).symm x) : K) *
          zonalSphericalCoset p α0 α1 α2 x := by
      intro x _
      induction x using Quotient.inductionOn' with
      | h y =>
        rw [(gsp4HeckeCoset_spec (b * f) y).1, (gsp4Hecke_algebra_apply b f 0 y).2.2.2.2.2.2]
        have hsubr : Function.support (gsp4ConvTerm b f y) ⊆ (Sb : Set _) := fun r hr ↦ by
          rw [Function.mem_support] at hr
          have houtr : ((Quotient.out r : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = r :=
            Quotient.out_eq' r
          have hct := (gsp4ConvTerm_spec b f y (Quotient.out r)).1
          rw [houtr] at hct; rw [hct] at hr
          have h := (gsp4HeckeCoset_spec b (Quotient.out r)).1
          rw [houtr] at h
          exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr
            (by rw [Function.mem_support, h]; exact left_ne_zero_of_mul hr))
        rw [finsum_eq_sum_of_support_subset _ hsubr, Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have houtr : ((Quotient.out r : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = r :=
          Quotient.out_eq' r
        have hct := (gsp4ConvTerm_spec b f y (Quotient.out r)).1
        rw [houtr] at hct
        have hbr := (gsp4HeckeCoset_spec b (Quotient.out r)).1
        rw [houtr] at hbr
        rw [hct, ← hbr, (gsp4LeftMulEquiv_mk (Quotient.out r) y).2, (gsp4HeckeCoset_spec f _).1,
          Rat.cast_mul]
    conv_rhs => rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hbij : (∑ x ∈ Sbf, (gsp4HeckeCoset b r : K) *
          (gsp4HeckeCoset f ((gsp4LeftMulEquiv (Quotient.out r)).symm x) : K) *
          zonalSphericalCoset p α0 α1 α2 x) =
        ∑ q ∈ Sf, (gsp4HeckeCoset b r : K) * (gsp4HeckeCoset f q : K) *
          zonalSphericalCoset p α0 α1 α2 (gsp4LeftMulEquiv (Quotient.out r) q) := by
      let T : Finset (GSp4LeftCoset p) := Sf.image (gsp4LeftMulEquiv (Quotient.out r))
      have hsubT : T ⊆ Sbf := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
        exact Finset.mem_image.mpr ⟨(r, q), Finset.mem_product.mpr ⟨hr, hq⟩, rfl⟩
      rw [← Finset.sum_subset hsubT]
      · rw [Finset.sum_image (fun q1 _ q2 _ h ↦ (gsp4LeftMulEquiv _).injective h)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Equiv.symm_apply_apply]
      · intro x _ hxT
        have hq0 : gsp4HeckeCoset f ((gsp4LeftMulEquiv (Quotient.out r)).symm x) = 0 := by
          by_contra hne
          have hq_in : (gsp4LeftMulEquiv (Quotient.out r)).symm x ∈ Sf :=
            (Set.Finite.mem_toFinset _).mpr hne
          exact hxT (Finset.mem_image.mpr ⟨_, hq_in, Equiv.apply_symm_apply _ x⟩)
        simp [hq0]
    exact hbij.symm
  have hvol_ne : (gsp4DoubleCosetVol p g : K) ≠ 0 := by
    have hpos : (0 : ℚ) < gsp4DoubleCosetVol p g :=
      lt_of_lt_of_le zero_lt_one (gsp4DoubleCosetVol_spec g).2.1
    exact Rat.cast_ne_zero.mpr (ne_of_gt hpos)
  have hmain : (gsp4DoubleCosetVol p g : K) * S g =
      satakeEval α0 α1 α2 (satakeTransform p b) * satakeEval α0 α1 α2 (satakeTransform p f) := by
    rw [hvol_mul, hconv_eq, zonalSphericalFun_hecke_eval, map_mul, map_mul]
  change S g = _
  unfold zonalSphericalFun
  apply mul_left_cancel₀ hvol_ne
  rw [hmain]; dsimp only [b]; field_simp [hvol_ne]

/-- Cartan--Godement spherical functional equation: averaging $\omega_\alpha^{\mathrm{sph}}(g q)$
over $q \in K_p h K_p / K_p$ equals $\omega_\alpha^{\mathrm{sph}}(g)
\omega_\alpha^{\mathrm{sph}}(h)$. -/
theorem zonalSphericalFun_functional_eq {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (g h : CartanGSp4 ℚ_[p]) :
    (∑ᶠ q : GSp4LeftCoset p,
      (gsp4HeckeCoset (gsp4HeckeBasis p (cartanDomInvariant p h)) q : K) *
        zonalSphericalCoset p α0 α1 α2 (gsp4LeftMulEquiv g q)) /
      (gsp4DoubleCosetVol p h : K) =
      zonalSphericalFun p α0 α1 α2 g * zonalSphericalFun p α0 α1 α2 h := by
  rw [zonalSphericalFun_hecke_eigen]
  unfold zonalSphericalFun; ring

end ZonalSpherical

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
