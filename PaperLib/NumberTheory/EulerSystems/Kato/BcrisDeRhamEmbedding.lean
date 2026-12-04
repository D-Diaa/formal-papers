/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.DeRhamGalois
public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.AcrisCompletion
public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.AxSenTate
public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.TateVanishing
public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.FontainePeriodT

import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.Ring

/-!
# Fontaine's Crystalline-to-de Rham Embedding and Galois Invariants

For every prime $p$, establishes Fontaine's $G_{\mathbb{Q}_p}$-equivariant $\mathbb{Q}_p$-algebra
embedding $j_{\mathrm{cris}} : B_{\mathrm{cris}} \hookrightarrow B_{\mathrm{dR}}$, the integral
domain property of $B_{\mathrm{cris}}$, the Ax–Sen–Tate / Tate-vanishing invariant theorem
$B_{\mathrm{dR}}^{G_{\mathbb{Q}_p}} = \mathbb{Q}_p$, and the Galois regularity of
$B_{\mathrm{cris}}$.
-/

public section

noncomputable section

open Ideal Submodule TauCeti TauCeti.Huber TauCeti.Perfectoid PadicHodge
open scoped nonZeroDivisors Pointwise Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding

section CrystallineToDeRham

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Fontaine's crystalline-to-de Rham embedding** $j_{\mathrm{cris}} : B_{\mathrm{cris}}
\to_{\mathbb{Q}_p} B_{\mathrm{dR}}$. -/
def jCris : _root_.Iwasawa.Bcris p →ₐ[ℚ_[p]] BdR p :=
  bcrisEmbedding p

/-- $G_{\mathbb{Q}_p}$-equivariance of $j_{\mathrm{cris}} : B_{\mathrm{cris}} \to
B_{\mathrm{dR}}$. -/
theorem hjCris_gal (g : Field.absoluteGaloisGroup ℚ_[p]) (b : _root_.Iwasawa.Bcris p) :
    jCris p (g • b) = g • jCris p b :=
  bcrisEmbedding_gal p g b

/-- Injectivity of Fontaine's crystalline-to-de Rham embedding
$j_{\mathrm{cris}} : B_{\mathrm{cris}} \hookrightarrow B_{\mathrm{dR}}$. -/
theorem hjCris_inj : Function.Injective (jCris p) :=
  bcrisEmbedding_injective p

/-- Fontaine's crystalline period ring $B_{\mathrm{cris}}$ is an integral domain. -/
theorem isDomain_bcris : IsDomain (_root_.Iwasawa.Bcris p) :=
  isDomain_bcris_of_embedding p

end CrystallineToDeRham

section DeRhamGaloisInvariants

variable (p : ℕ) [hp : Fact p.Prime]

private lemma smul_fontainePeriodT_pow (g : Field.absoluteGaloisGroup ℚ_[p]) (k : ℕ) :
    g • (fontainePeriodT p ^ k) =
      algebraMap ℚ_[p] (BdRPlus p)
        (((localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) : ℚ_[p]) ^ k) *
        fontainePeriodT p ^ k := by
  have hpow : g • (fontainePeriodT p ^ k) = (g • fontainePeriodT p) ^ k :=
    map_pow (bdrPlusGalHom p g) (fontainePeriodT p) k
  rw [hpow, smul_fontainePeriodT, mul_pow, ← map_pow]

private lemma bdrPlus_unit_twist_impossible {u : (BdRPlus p)ˣ} {i : ℤ} (hi : i ≠ 0)
    (hu : ∀ g : Field.absoluteGaloisGroup ℚ_[p],
      g • (u : BdRPlus p) *
        algebraMap ℚ_[p] (BdRPlus p)
          (((localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) : ℚ_[p]) ^ i) =
      (u : BdRPlus p)) : False := by
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p])
  have hc_ne : θ (u : BdRPlus p) ≠ 0 := by
    intro h0
    have hmem : (u : BdRPlus p) ∈ IsLocalRing.maximalIdeal (BdRPlus p) := by
      rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := p) (K := ℂ_[p]),
        RingHom.mem_ker]
      exact h0
    exact (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit) hmem
  have hc_twist : ∀ g : Field.absoluteGaloisGroup ℚ_[p],
      padicComplexGalRingHom p g (θ (u : BdRPlus p)) *
        algebraMap ℚ_[p] ℂ_[p] (((localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) : ℚ_[p]) ^ i) =
      θ (u : BdRPlus p) := fun g ↦ by
    have h1 := congrArg θ (hu g)
    rw [map_mul, fontaineThetaDeRhamField_smul p g,
      show θ (algebraMap ℚ_[p] (BdRPlus p) _) = _ from
        fontaineThetaDeRhamField_padicToBdRPlus p _] at h1
    exact h1
  exact hc_ne (tate_h0_padicComplex_twist_eq_zero p hi (θ (u : BdRPlus p)) hc_twist)

private lemma bdrPlus_gal_invariants (y : BdRPlus p)
    (hy : ∀ g : Field.absoluteGaloisGroup ℚ_[p], g • y = y) :
    ∃ q : ℚ_[p], y = padicToBdRPlus p q := by
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p])
  have hθ_gal : ∀ g : Field.absoluteGaloisGroup ℚ_[p],
      padicComplexGalRingHom p g (θ y) = θ y := fun g ↦ by
    rw [← fontaineThetaDeRhamField_smul p g, hy g]
  obtain ⟨q, hq⟩ := ax_sen_tate p (θ y) hθ_gal
  refine ⟨q, ?_⟩
  let z : BdRPlus p := y - padicToBdRPlus p q
  suffices hz : z = 0 from sub_eq_zero.mp hz
  by_contra hz_ne
  have hz_gal : ∀ g : Field.absoluteGaloisGroup ℚ_[p], g • z = z := fun g ↦ by
    have hq_fix : g • padicToBdRPlus p q = padicToBdRPlus p q := by
      have h := smul_comm g q (1 : BdRPlus p)
      rw [Algebra.smul_def, mul_one, smul_one, Algebra.smul_def, mul_one] at h
      exact h
    change bdrPlusGalHom p g (y - padicToBdRPlus p q) = y - padicToBdRPlus p q
    rw [map_sub]
    exact congrArg₂ (· - ·) (hy g) hq_fix
  have hz_theta : θ z = 0 := by
    dsimp only [z]
    rw [map_sub, hq, fontaineThetaDeRhamField_padicToBdRPlus, sub_self]
  obtain ⟨k, u, hzu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz_ne (irreducible_fontainePeriodT p)
  have hk_ne : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one] at hzu
    have hmem : (u : BdRPlus p) ∈ IsLocalRing.maximalIdeal (BdRPlus p) := by
      rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := p) (K := ℂ_[p]),
        RingHom.mem_ker, ← hzu]
      exact hz_theta
    exact (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit) hmem
  refine bdrPlus_unit_twist_impossible p (u := u) (i := (k : ℤ))
    (Int.natCast_ne_zero.mpr hk_ne) fun g ↦ ?_
  have h1 : g • ((u : BdRPlus p) * fontainePeriodT p ^ k) =
      (u : BdRPlus p) * fontainePeriodT p ^ k := by
    rw [← hzu]; exact hz_gal g
  rw [smul_mul', smul_fontainePeriodT_pow p g k, ← mul_assoc, ← zpow_natCast] at h1
  exact mul_right_cancel₀ (pow_ne_zero k (irreducible_fontainePeriodT p).ne_zero) h1

/-- **Ax–Sen–Tate / Tate-vanishing invariant theorem for $B_{\mathrm{dR}}$**:
$B_{\mathrm{dR}}^{G_{\mathbb{Q}_p}} = \mathbb{Q}_p$. -/
theorem bdr_gal_invariants (x : BdR p)
    (hx : ∀ g : Field.absoluteGaloisGroup ℚ_[p], g • x = x) :
    ∃ q : ℚ_[p], x = algebraMap ℚ_[p] (BdR p) q := by
  rcases eq_or_ne x 0 with rfl | hx_ne
  · exact ⟨0, (map_zero _).symm⟩
  have hF : IsField (BdR p) :=
    IsPerfectoidField.isField_bDeRham_powerBoundedSubring (p := p) (K := ℂ_[p])
  have _ : IsDomain (BdR p) := hF.isDomain
  let ι : BdRPlus p →+* BdR p := algebraMap (BdRPlus p) (BdR p)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (BdRPlus p) (BdR p)
  obtain ⟨⟨a, b⟩, hxab⟩ := IsLocalization.mk'_surjective (BdRPlus p)⁰ x
  dsimp only at hxab
  have hmul : x * ι (b : BdRPlus p) = ι a := by
    rw [← hxab, mul_comm]
    exact IsLocalization.mk'_spec' (BdR p) a b
  have hb_ne : (b : BdRPlus p) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero] at hmul
    have hιb_ne : ι (b : BdRPlus p) ≠ 0 := fun h0 ↦
      hb_ne (hι_inj (h0.trans (map_zero ι).symm))
    exact hx_ne ((mul_eq_zero.mp hmul).resolve_right hιb_ne)
  obtain ⟨ma, ua, hua⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha_ne (irreducible_fontainePeriodT p)
  obtain ⟨mb, ub, hub⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_ne (irreducible_fontainePeriodT p)
  let u : (BdRPlus p)ˣ := ua * ub⁻¹
  have hua_eq : (ua : BdRPlus p) = (u : BdRPlus p) * (ub : BdRPlus p) := by
    change (ua : BdRPlus p) = ((u * ub : (BdRPlus p)ˣ) : BdRPlus p)
    simp [u]
  have hmul' : x * ι (fontainePeriodT p ^ mb) = ι ((u : BdRPlus p) * fontainePeriodT p ^ ma) := by
    have h1 : (x * ι (fontainePeriodT p ^ mb)) * ι (ub : BdRPlus p) =
        ι ((u : BdRPlus p) * fontainePeriodT p ^ ma) * ι (ub : BdRPlus p) := by
      calc (x * ι (fontainePeriodT p ^ mb)) * ι (ub : BdRPlus p)
          = x * ι ((ub : BdRPlus p) * fontainePeriodT p ^ mb) := by rw [map_mul]; ring
        _ = ι a := by rw [← hub]; exact hmul
        _ = ι ((u : BdRPlus p) * fontainePeriodT p ^ ma) * ι (ub : BdRPlus p) := by
            rw [hua, hua_eq, map_mul, map_mul, map_mul]; ring
    have hub_ne : ι (ub : BdRPlus p) ≠ 0 := fun h0 ↦
      ub.ne_zero (hι_inj (h0.trans (map_zero ι).symm))
    exact mul_right_cancel₀ hub_ne h1
  have ht_ne : fontainePeriodT p ≠ 0 := (irreducible_fontainePeriodT p).ne_zero
  have hy_exists : ∃ y : BdRPlus p, x = ι y := by
    by_cases hle : mb ≤ ma
    · let k : ℕ := ma - mb
      have hma_eq : ma = k + mb := (Nat.sub_add_cancel hle).symm
      have hx_eq : x = ι ((u : BdRPlus p) * fontainePeriodT p ^ k) := by
        have h1 : x * ι (fontainePeriodT p ^ mb) =
            ι ((u : BdRPlus p) * fontainePeriodT p ^ k) * ι (fontainePeriodT p ^ mb) := by
          rw [hmul', hma_eq, pow_add, ← mul_assoc, map_mul]
        have htmb_ne : ι (fontainePeriodT p ^ mb) ≠ 0 := fun h0 ↦
          pow_ne_zero mb ht_ne (hι_inj (h0.trans (map_zero ι).symm))
        exact mul_right_cancel₀ htmb_ne h1
      exact ⟨(u : BdRPlus p) * fontainePeriodT p ^ k, hx_eq⟩
    · exfalso
      let k : ℕ := mb - ma
      have hk_pos : 0 < k := Nat.sub_pos_of_lt (lt_of_not_ge hle)
      have hmb_eq : mb = k + ma := (Nat.sub_add_cancel (le_of_not_ge hle)).symm
      have hx_mul : x * ι (fontainePeriodT p ^ k) = ι (u : BdRPlus p) := by
        have h1 : (x * ι (fontainePeriodT p ^ k)) * ι (fontainePeriodT p ^ ma) =
            ι (u : BdRPlus p) * ι (fontainePeriodT p ^ ma) := by
          rw [mul_assoc, ← map_mul, ← pow_add, ← hmb_eq, hmul', map_mul]
        have htma_ne : ι (fontainePeriodT p ^ ma) ≠ 0 := fun h0 ↦
          pow_ne_zero ma ht_ne (hι_inj (h0.trans (map_zero ι).symm))
        exact mul_right_cancel₀ htma_ne h1
      refine bdrPlus_unit_twist_impossible p (u := u) (i := -(k : ℤ))
        (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hk_pos))) fun g ↦ ?_
      have hgal_eq := congrArg (bdrGalHom p g) hx_mul
      rw [map_mul, bdrGalHom_algebraMap, bdrGalHom_algebraMap] at hgal_eq
      change (g • x) * ι (g • fontainePeriodT p ^ k) = ι (g • (u : BdRPlus p)) at hgal_eq
      rw [hx g, smul_fontainePeriodT_pow p g k, map_mul, mul_comm (ι (algebraMap _ _ _)),
        ← mul_assoc, hx_mul, ← map_mul] at hgal_eq
      have hu_eq : (u : BdRPlus p) *
          algebraMap ℚ_[p] (BdRPlus p)
            (((localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) : ℚ_[p]) ^ k) =
          g • (u : BdRPlus p) := hι_inj hgal_eq
      have hχ_ne : ((localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h0 ↦
        (localCyclotomicCharacter p ℚ_[p] g).ne_zero (Subtype.ext h0)
      rw [← hu_eq, mul_assoc, ← map_mul, ← zpow_natCast, ← zpow_add₀ hχ_ne, add_neg_cancel,
        zpow_zero, map_one, mul_one]
  obtain ⟨y, rfl⟩ := hy_exists
  have hy_gal : ∀ g : Field.absoluteGaloisGroup ℚ_[p], g • y = y := fun g ↦
    hι_inj (by
      change algebraMap (BdRPlus p) (BdR p) (bdrPlusGalHom p g y) = ι y
      rw [← bdrGalHom_algebraMap p g y]
      exact hx g)
  obtain ⟨q, rfl⟩ := bdrPlus_gal_invariants p y hy_gal
  exact ⟨q, rfl⟩

/-- **Galois regularity of $B_{\mathrm{cris}}$**: any $a, b \in B_{\mathrm{cris}}$ with $b \ne 0$
satisfying $(g \cdot a) b = a (g \cdot b)$ for all $g \in G_{\mathbb{Q}_p}$ are $\mathbb{Q}_p$-
proportional ($a = q \cdot b$ for some $q \in \mathbb{Q}_p$). -/
theorem bcris_gal_regular (a b : _root_.Iwasawa.Bcris p) (hb : b ≠ 0)
    (h : ∀ g : Field.absoluteGaloisGroup ℚ_[p], (g • a) * b = a * (g • b)) :
    ∃ q : ℚ_[p], a = q • b := by
  have hjb_ne : jCris p b ≠ 0 := fun h0 ↦
    hb (hjCris_inj p (h0.trans (map_zero (jCris p)).symm))
  have hF : IsField (BdR p) :=
    IsPerfectoidField.isField_bDeRham_powerBoundedSubring (p := p) (K := ℂ_[p])
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hjb_ne
  let x : BdR p := jCris p a * u
  have hx_mul : x * jCris p b = jCris p a := by
    dsimp only [x]
    rw [mul_assoc, mul_comm u (jCris p b), hu, mul_one]
  have hx_gal : ∀ g : Field.absoluteGaloisGroup ℚ_[p], g • x = x := fun g ↦ by
    have hgb_ne : g • jCris p b ≠ 0 := by
      rw [← hjCris_gal]
      intro h0
      have hgb0 : g • b = 0 := hjCris_inj p (h0.trans (map_zero (jCris p)).symm)
      have hb0 : b = 0 := by
        have h1 := congrArg (g⁻¹ • ·) hgb0
        rwa [inv_smul_smul, smul_zero] at h1
      exact hb hb0
    have hmul_eq : (g • x) * (g • jCris p b) = x * (g • jCris p b) := by
      rw [← smul_mul', hx_mul]
      have hmap := congrArg (jCris p) (h g)
      rw [map_mul, map_mul, hjCris_gal, hjCris_gal] at hmap
      have h1 : ((g • jCris p a) * jCris p b) * u = (jCris p a * (g • jCris p b)) * u :=
        congrArg (· * u) hmap
      have hL : ((g • jCris p a) * jCris p b) * u = g • jCris p a := by
        rw [mul_assoc, hu, mul_one]
      have hR : (jCris p a * (g • jCris p b)) * u = x * (g • jCris p b) := by
        dsimp only [x]; ring
      rw [hL, hR] at h1
      exact h1
    have _ : IsDomain (BdR p) := hF.isDomain
    exact mul_right_cancel₀ hgb_ne hmul_eq
  obtain ⟨q, hq⟩ := bdr_gal_invariants p x hx_gal
  refine ⟨q, hjCris_inj p ?_⟩
  rw [← hx_mul, hq, Algebra.smul_def, map_mul, (jCris p).commutes q]

end DeRhamGaloisInvariants

end PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding
