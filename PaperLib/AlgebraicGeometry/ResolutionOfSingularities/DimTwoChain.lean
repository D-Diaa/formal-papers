/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompletionDerivation
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveFiber

import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Termination of Equimultiple 2D Point-Blowup Chains

This module proves `no_infinite_dim2_pointBlowup_chain`: given an infinite chain of equimultiple
point blowups of 2-dimensional regular local rings `(A n, 𝔪_n)` along a hypersurface `f n` of
constant multiplicity `m ≥ 2`, if `f 0` is prime and admits a `ℤ`-derivation `E` with
`E (f 0) ∉ Ideal.span {f 0}`, a contradiction ensues.

The proof constructs by recursion a Cauchy sequence `(w_n)` in `A 0` whose limit `w` in the
`𝔪_0`-adic completion `A_0^∧` is a regular parameter (`Prime w`), uses a weighted pullback
induction (`mem_weightedPairIdeal_of_pow_dvd`) to show `of (f 0) ∈ ⟨w ^ m⟩ + 𝔪_0 ^ n` for all
`n ≥ 1`, deduces `w ^ m ∣ of (f 0)` via Krull's intersection theorem, and contradicts
`not_prime_pow_dvd_adicCompletion`.
-/

universe u

namespace AlgebraicGeometry

open IsLocalRing TauCeti.Localization

public section

/-- Composition `A 0 →+* A n` along a chain of ring homomorphisms `φ k : A k →+* A (k + 1)`. -/
private def chainHom (A : ℕ → Type u) [∀ n, CommRing (A n)]
    (φ : ∀ n, A n →+* A (n + 1)) : ∀ n, A 0 →+* A n
  | 0 => RingHom.id (A 0)
  | n + 1 => (φ n).comp (chainHom A φ n)

/-- `ordMax` is preserved by ring isomorphisms between Noetherian local rings. -/
private lemma ordMax_ringEquiv {R S : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (e : R ≃+* S) {x : R} (hx : x ≠ 0) :
    ordMax (e x) = ordMax x := by
  have hex : e x ≠ 0 := fun h ↦ hx (e.injective (h.trans (map_zero e).symm))
  rw [ordMax_eq_iff hex]
  have hmem (k : ℕ) : e x ∈ maximalIdeal S ^ k ↔ x ∈ maximalIdeal R ^ k := by
    have hmax : maximalIdeal S = (maximalIdeal R).map e.toRingHom :=
      (IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective).symm
    rw [hmax, ← Ideal.map_pow]
    exact ⟨fun h ↦ by
        have h' := Ideal.mem_map_of_mem e.symm.toRingHom h
        rw [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id] at h'
        simpa using h',
      fun h ↦ Ideal.mem_map_of_mem e.toRingHom h⟩
  exact ⟨(hmem _).mpr (mem_maximalIdeal_pow_ordMax hx),
    fun h ↦ notMem_maximalIdeal_pow_ordMax_succ hx ((hmem _).mp h)⟩

/-- `ordMax (u * x) = ordMax x` for a unit `u` of a regular local ring. -/
private lemma ordMax_unit_mul {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {u x : R} (hu : IsUnit u) (hx : x ≠ 0) : ordMax (u * x) = ordMax x := by
  rw [ordMax_mul hu.ne_zero hx]
  have hu0 : ordMax u = 0 := (ordMax_eq_iff hu.ne_zero 0).mpr
    ⟨by simp, by simpa [pow_one] using (mem_maximalIdeal u).not.mpr (not_not.mpr hu)⟩
  omega

/-- In a 2D regular local ring, any element `a ∈ 𝔪 \ 𝔪²` extends to a regular system `{a, b}`. -/
private lemma exists_compl_param_dim2 {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {a : R} (ha : a ∈ maximalIdeal R) (ha2 : a ∉ maximalIdeal R ^ 2) :
    ∃ b : R, Ideal.span {a, b} = maximalIdeal R := by
  have _ : IsRegularLocalRing (R ⧸ Ideal.span {a}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton ha ha2
  have ha0 : a ≠ 0 := fun h0 ↦ ha2 (h0 ▸ Ideal.zero_mem _)
  have hdim_q : ringKrullDim (R ⧸ Ideal.span {a}) = 1 := by
    have hsucc := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha0) ha
    rw [hdim] at hsucc
    cases hd : ringKrullDim (R ⧸ Ideal.span {a}) with
    | bot => exact absurd hd ringKrullDim_ne_bot
    | coe d =>
      rw [hd] at hsucc
      have hd1 : d = 1 := by
        have h' : d + 1 = (2 : ℕ∞) := WithBot.coe_inj.mp hsucc
        cases d with
        | top => simp at h'
        | coe k =>
          have hk : k + 1 = 2 := Nat.cast_injective (R := ℕ∞) (by simpa using h')
          exact congrArg Nat.cast (by omega : k = 1)
      rw [hd1]; rfl
  have _ : IsDiscreteValuationRing (R ⧸ Ideal.span {a}) :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr hdim_q
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R ⧸ Ideal.span {a})
  have hmax_q : maximalIdeal (R ⧸ Ideal.span {a}) = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ϖ
  refine ⟨b, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro y (hy | hy)
    · rw [hy]; exact ha
    · rw [hy]
      have hbm : Ideal.Quotient.mk (Ideal.span {a}) b ∈ maximalIdeal (R ⧸ Ideal.span {a}) := by
        rw [hb, hmax_q]; exact Ideal.subset_span rfl
      rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at hbm
      have hsub : Ideal.span {a} ≤ maximalIdeal R :=
        (Ideal.span_singleton_le_iff_mem _).mpr ha
      have hcomap : ((maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {a}))).comap
          (Ideal.Quotient.mk (Ideal.span {a})) = maximalIdeal R := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
        change maximalIdeal R ⊔ RingHom.ker (Ideal.Quotient.mk (Ideal.span {a})) = maximalIdeal R
        rw [Ideal.mk_ker, sup_eq_left.mpr hsub]
      rw [← hcomap]
      exact hbm
  · intro x hx
    have hxm : Ideal.Quotient.mk (Ideal.span {a}) x ∈ Ideal.span {ϖ} := by
      rw [← hmax_q, ← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hx
    rw [Ideal.mem_span_singleton] at hxm
    obtain ⟨q_bar, hq_bar⟩ := hxm
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q_bar
    rw [← hb, ← map_mul] at hq_bar
    have hdiff : x - b * q ∈ Ideal.span {a} := Ideal.Quotient.eq.mp hq_bar
    rw [Ideal.mem_span_singleton] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    have hx_eq : x = r * a + q * b := by linear_combination hr
    rw [hx_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ r (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ q (Ideal.subset_span (by simp)))

/-- **Key cancellation lemma**: if `ψ : R →+* R'` is a local homomorphism sending `maximalIdeal R`
into `Ideal.span {x'}`, `Prime x'`, `z' ∈ maximalIdeal R'`, and `z' ∉ Ideal.span {x'}`, then
`x' ∣ ∑ j : Fin d, ψ (a j) * z' ^ j.1` forces every `a j ∈ maximalIdeal R`. -/
private lemma mem_maximalIdeal_of_dvd_sum_pow {R R' : Type u} [CommRing R] [IsLocalRing R]
    [CommRing R'] [IsLocalRing R'] (ψ : R →+* R')
    {x' z' : R'} (hx'_prime : Prime x') (hz'_m : z' ∈ maximalIdeal R')
    (hz'_not : z' ∉ Ideal.span {x'})
    (hψm : ∀ t ∈ maximalIdeal R, x' ∣ ψ t) :
    ∀ (d : ℕ) (a : Fin d → R),
      x' ∣ ∑ j : Fin d, ψ (a j) * z' ^ j.1 → ∀ j : Fin d, a j ∈ maximalIdeal R := by
  intro d
  induction d with
  | zero => intro _ _ j; exact Fin.elim0 j
  | succ d ih =>
    intro a hdvd
    have hsplit : ∑ j : Fin (d + 1), ψ (a j) * z' ^ j.1 =
        ψ (a 0) + z' * ∑ j : Fin d, ψ (a j.succ) * z' ^ j.1 := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.val_succ, pow_succ']; ring
    have hsum_m : ∑ j : Fin (d + 1), ψ (a j) * z' ^ j.1 ∈ maximalIdeal R' := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq]
      exact Ideal.mul_mem_right q _ ((mem_maximalIdeal x').mpr hx'_prime.not_isUnit)
    have ha0_m' : ψ (a 0) ∈ maximalIdeal R' := by
      rw [hsplit] at hsum_m
      have htail : z' * ∑ j : Fin d, ψ (a j.succ) * z' ^ j.1 ∈ maximalIdeal R' :=
        Ideal.mul_mem_right _ _ hz'_m
      have heq : ψ (a 0) = (ψ (a 0) + z' * ∑ j : Fin d, ψ (a j.succ) * z' ^ j.1) -
          z' * ∑ j : Fin d, ψ (a j.succ) * z' ^ j.1 := by ring
      rw [heq]
      exact Ideal.sub_mem _ hsum_m htail
    have ha0_m : a 0 ∈ maximalIdeal R :=
      (mem_maximalIdeal (a 0)).mpr fun hu ↦ (mem_maximalIdeal (ψ (a 0))).mp ha0_m' (hu.map ψ)
    have hx_dvd_tail : x' ∣ z' * ∑ j : Fin d, ψ (a j.succ) * z' ^ j.1 := by
      rw [hsplit] at hdvd
      have hdvd0 : x' ∣ ψ (a 0) := hψm (a 0) ha0_m
      have heq : z' * ∑ j : Fin d, ψ (a j.succ) * z' ^ j.1 =
          (ψ (a 0) + z' * ∑ j : Fin d, ψ (a j.succ) * z' ^ j.1) - ψ (a 0) := by ring
      rw [heq]
      exact dvd_sub hdvd hdvd0
    have hx_dvd_sum : x' ∣ ∑ j : Fin d, ψ (a j.succ) * z' ^ j.1 :=
      (hx'_prime.dvd_or_dvd hx_dvd_tail).resolve_left fun hxz ↦
        hz'_not (Ideal.mem_span_singleton.mpr hxz)
    have hsucc := ih (fun j ↦ a j.succ) hx_dvd_sum
    intro j
    exact Fin.cases ha0_m hsucc j

/-- Weighted monomial ideal `J_n(r) = ⟨x ^ i * y ^ j | i + n * j ≥ r⟩`. -/
private def weightedPairIdeal {R : Type u} [CommRing R] (x y : R) (n r : ℕ) : Ideal R :=
  Ideal.span { t : R | ∃ i j : ℕ, r ≤ i + n * j ∧ t = x ^ i * y ^ j }

/-- **Weighted pullback lemma**: under `ψ x = x'` and `ψ y = x' ^ n * z'` (`1 ≤ n`),
`x' ^ r ∣ ψ g` forces `g ∈ weightedPairIdeal x y n r`. -/
private lemma mem_weightedPairIdeal_of_pow_dvd {R R' : Type u} [CommRing R] [IsLocalRing R]
    [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ψ : R →+* R')
    {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R)
    {x' z' : R'} (hx'_prime : Prime x') (hz'_m : z' ∈ maximalIdeal R')
    (hz'_not : z' ∉ Ideal.span {x'})
    {n : ℕ} (hn : 1 ≤ n) (hψx : ψ x = x') (hψy : ψ y = x' ^ n * z') :
    ∀ (r : ℕ) {g : R}, x' ^ r ∣ ψ g → g ∈ weightedPairIdeal x y n r := by
  have hψm : ∀ t ∈ maximalIdeal R, x' ∣ ψ t := fun t ht ↦ by
    rw [← hspan] at ht
    refine Submodule.span_induction (p := fun s _ ↦ x' ∣ ψ s)
      (fun s hs ↦ ?_) ⟨0, by simp⟩
      (fun s₁ s₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact dvd_add h₁ h₂)
      (fun c s _ h ↦ by rw [smul_eq_mul, map_mul]; exact dvd_mul_of_dvd_right h _) ht
    rcases hs with rfl | rfl
    · rw [hψx]
    · rw [hψy, show x' ^ n * z' = x' * (x' ^ (n - 1) * z') by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]]
      exact dvd_mul_right _ _
  have hJ_dvd : ∀ (r : ℕ) {h : R}, h ∈ weightedPairIdeal x y n r → x' ^ r ∣ ψ h := by
    intro r h hh
    refine Submodule.span_induction (p := fun s _ ↦ x' ^ r ∣ ψ s)
      (fun s hs ↦ ?_) ⟨0, by simp⟩
      (fun s₁ s₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact dvd_add h₁ h₂)
      (fun c s _ h ↦ by rw [smul_eq_mul, map_mul]; exact dvd_mul_of_dvd_right h _) hh
    rcases hs with ⟨i, j, hij, rfl⟩
    rw [map_mul, map_pow, map_pow, hψx, hψy, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow x' (by simpa [mul_comm] using hij)) _
  intro r
  induction r with
  | zero =>
    intro g _
    have h1 : (1 : R) ∈ weightedPairIdeal x y n 0 :=
      Ideal.subset_span ⟨0, 0, le_rfl, by simp⟩
    rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]
    trivial
  | succ r ih =>
    intro g hdvd
    have hg_r : g ∈ weightedPairIdeal x y n r :=
      ih ((pow_dvd_pow x' (Nat.le_succ r)).trans hdvd)
    have hdecomp : ∀ s ∈ weightedPairIdeal x y n r,
        ∃ (h : R) (a : Fin (r / n + 1) → R),
          h ∈ weightedPairIdeal x y n (r + 1) ∧
          s = h + ∑ j : Fin (r / n + 1), a j * x ^ (r - n * j.1) * y ^ j.1 := by
      intro s hs
      refine Submodule.span_induction
        (p := fun s _ ↦ ∃ (h : R) (a : Fin (r / n + 1) → R),
          h ∈ weightedPairIdeal x y n (r + 1) ∧
          s = h + ∑ j : Fin (r / n + 1), a j * x ^ (r - n * j.1) * y ^ j.1)
        (fun s hs ↦ ?_)
        ⟨0, 0, Ideal.zero_mem _, by simp⟩
        (fun s₁ s₂ _ _ ⟨h₁, a₁, hh₁, hs₁⟩ ⟨h₂, a₂, hh₂, hs₂⟩ ↦
          ⟨h₁ + h₂, fun j ↦ a₁ j + a₂ j, Ideal.add_mem _ hh₁ hh₂, by
            rw [hs₁, hs₂]
            have hsum : ∑ j : Fin (r / n + 1), (a₁ j + a₂ j) * x ^ (r - n * j.1) * y ^ j.1 =
                (∑ j : Fin (r / n + 1), a₁ j * x ^ (r - n * j.1) * y ^ j.1) +
                  ∑ j : Fin (r / n + 1), a₂ j * x ^ (r - n * j.1) * y ^ j.1 := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum]; ring⟩)
        (fun c s _ ⟨h, a, hh, hs⟩ ↦
          ⟨c * h, fun j ↦ c * a j, Ideal.mul_mem_left _ c hh, by
            rw [smul_eq_mul, hs, mul_add, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by ring⟩) hs
      rcases hs with ⟨i, j, hij, rfl⟩
      by_cases hgt : r + 1 ≤ i + n * j
      · exact ⟨x ^ i * y ^ j, 0, Ideal.subset_span ⟨i, j, hgt, rfl⟩, by simp⟩
      · have heq : i + n * j = r := by omega
        have hj_le : j ≤ r / n := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < n), mul_comm]
          omega
        let j0 : Fin (r / n + 1) := ⟨j, Nat.lt_succ_of_le hj_le⟩
        refine ⟨0, fun k ↦ if k = j0 then 1 else 0, Ideal.zero_mem _, ?_⟩
        rw [zero_add, Finset.sum_eq_single j0]
        · simp only [↓reduceIte, one_mul, j0]
          have hi : r - n * j = i := by omega
          rw [hi]
        · intro k _ hkne; simp [hkne]
        · intro h; exact absurd (Finset.mem_univ j0) h
    obtain ⟨h, a, hh, hg_eq⟩ := hdecomp g hg_r
    have hψh : x' ^ (r + 1) ∣ ψ h := hJ_dvd (r + 1) hh
    have hψsum : ψ (∑ j : Fin (r / n + 1), a j * x ^ (r - n * j.1) * y ^ j.1) =
        x' ^ r * ∑ j : Fin (r / n + 1), ψ (a j) * z' ^ j.1 := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_mul : n * j.1 ≤ r := by
        have hj1 : j.1 ≤ r / n := Nat.lt_succ_iff.mp j.2
        exact (Nat.mul_le_mul_left n hj1).trans (Nat.mul_div_le r n)
      have hexp : r - n * j.1 + n * j.1 = r := Nat.sub_add_cancel hj_mul
      rw [map_mul, map_mul, map_pow, map_pow, hψx, hψy, mul_pow, ← pow_mul]
      calc ψ (a j) * x' ^ (r - n * j.1) * (x' ^ (n * j.1) * z' ^ j.1)
          = x' ^ (r - n * j.1 + n * j.1) * (ψ (a j) * z' ^ j.1) := by rw [pow_add]; ring
        _ = x' ^ r * (ψ (a j) * z' ^ j.1) := by rw [hexp]
    have hdvd_prod : x' ^ (r + 1) ∣ x' ^ r * ∑ j : Fin (r / n + 1), ψ (a j) * z' ^ j.1 := by
      rw [← hψsum]
      have hdiff : ψ (∑ j : Fin (r / n + 1), a j * x ^ (r - n * j.1) * y ^ j.1) = ψ g - ψ h := by
        rw [hg_eq, map_add, add_sub_cancel_left]
      rw [hdiff]
      exact dvd_sub hdvd hψh
    have hdvd_sum : x' ∣ ∑ j : Fin (r / n + 1), ψ (a j) * z' ^ j.1 := by
      obtain ⟨q, hq⟩ := hdvd_prod
      rw [pow_succ, mul_assoc] at hq
      exact ⟨q, mul_left_cancel₀ (pow_ne_zero r hx'_prime.ne_zero) hq⟩
    have ha_m : ∀ j : Fin (r / n + 1), a j ∈ maximalIdeal R :=
      mem_maximalIdeal_of_dvd_sum_pow ψ hx'_prime hz'_m hz'_not hψm (r / n + 1) a hdvd_sum
    rw [hg_eq]
    refine Ideal.add_mem _ hh (Ideal.sum_mem _ fun j _ ↦ ?_)
    have haj : a j ∈ Ideal.span {x, y} := hspan.symm ▸ ha_m j
    have hj_mul : n * j.1 ≤ r := by
      have hj1 : j.1 ≤ r / n := Nat.lt_succ_iff.mp j.2
      exact (Nat.mul_le_mul_left n hj1).trans (Nat.mul_div_le r n)
    have h1 : x * (x ^ (r - n * j.1) * y ^ j.1) ∈ weightedPairIdeal x y n (r + 1) := by
      refine Ideal.subset_span ⟨r - n * j.1 + 1, j.1, by omega, ?_⟩
      rw [pow_succ']; ring
    have h2 : y * (x ^ (r - n * j.1) * y ^ j.1) ∈ weightedPairIdeal x y n (r + 1) := by
      refine Ideal.subset_span ⟨r - n * j.1, j.1 + 1, by rw [Nat.mul_succ]; omega, ?_⟩
      rw [pow_succ']; ring
    have hmul : a j * (x ^ (r - n * j.1) * y ^ j.1) ∈ weightedPairIdeal x y n (r + 1) := by
      refine Submodule.span_induction
        (p := fun s _ ↦ s * (x ^ (r - n * j.1) * y ^ j.1) ∈ weightedPairIdeal x y n (r + 1))
        (fun s hs ↦ ?_) (by simp)
        (fun s₁ s₂ _ _ hs₁ hs₂ ↦ by rw [add_mul]; exact Ideal.add_mem _ hs₁ hs₂)
        (fun c s _ hs ↦ by
          rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hs) haj
      rcases hs with rfl | rfl
      · exact h1
      · exact h2
    rwa [mul_assoc]

/-- Corollary of `mem_weightedPairIdeal_of_pow_dvd`: `x' ^ (n * m) ∣ ψ g` forces
`g ∈ Ideal.span {y ^ m} ⊔ Ideal.span {x ^ n}`. -/
private lemma mem_span_y_pow_sup_x_pow_of_pow_dvd {R R' : Type u} [CommRing R] [IsLocalRing R]
    [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ψ : R →+* R')
    {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R)
    {x' z' : R'} (hx'_prime : Prime x') (hz'_m : z' ∈ maximalIdeal R')
    (hz'_not : z' ∉ Ideal.span {x'})
    {n m : ℕ} (hn : 1 ≤ n) (hψx : ψ x = x') (hψy : ψ y = x' ^ n * z')
    {g : R} (hdvd : x' ^ (n * m) ∣ ψ g) :
    g ∈ Ideal.span {y ^ m} ⊔ Ideal.span {x ^ n} := by
  have hmem := mem_weightedPairIdeal_of_pow_dvd ψ hspan hx'_prime hz'_m hz'_not hn hψx hψy
    (n * m) hdvd
  have hle : weightedPairIdeal x y n (n * m) ≤ Ideal.span {y ^ m} ⊔ Ideal.span {x ^ n} := by
    rw [weightedPairIdeal, Ideal.span_le]
    rintro t ⟨i, j, hij, rfl⟩
    by_cases hjm : m ≤ j
    · refine Ideal.mem_sup_left ?_
      rw [Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_right (pow_dvd_pow y hjm) _
    · have hi_ge : n ≤ i := by
        have h1 : j + 1 ≤ m := by omega
        have h2 : n * j + n ≤ n * m := by
          calc n * j + n = n * (j + 1) := by ring
            _ ≤ n * m := Nat.mul_le_mul_left n h1
        omega
      refine Ideal.mem_sup_right ?_
      rw [Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (pow_dvd_pow x hi_ge) _
  exact hle hmem

/-- Transport surjectivity on residue fields across a ring isomorphism `e : S ≃+* R'`. -/
private lemma surjective_residueFieldMap_of_ringEquiv {R S R' : Type u}
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] [CommRing R'] [IsLocalRing R']
    (ψ : R →+* S) [IsLocalHom ψ] (e : S ≃+* R') (φ : R →+* R') [IsLocalHom φ]
    (hφ : ∀ r, φ r = e (ψ r)) (hsurj : Function.Surjective (ResidueField.map ψ)) :
    Function.Surjective (ResidueField.map φ) := fun y ↦ by
  obtain ⟨r', rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨x_res, hx_res⟩ := hsurj (residue S (e.symm r'))
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x_res
  refine ⟨residue R r, ?_⟩
  rw [ResidueField.map_residue] at hx_res ⊢
  have hmem : ψ r - e.symm r' ∈ maximalIdeal S := Ideal.Quotient.eq.mp hx_res
  have hmem' : φ r - r' ∈ maximalIdeal R' := by
    have heq : φ r - r' = e (ψ r - e.symm r') := by rw [map_sub, e.apply_symm_apply, hφ]
    rw [heq]
    refine (mem_maximalIdeal _).mpr fun hu' ↦ (mem_maximalIdeal _).mp hmem ?_
    have hu'' : IsUnit (e.symm (e (ψ r - e.symm r'))) := hu'.map e.symm
    rwa [e.symm_apply_apply] at hu''
  exact Ideal.Quotient.eq.mpr hmem'

/-- Transfer the unit top `z^m`-coefficient condition across a single 2D equimultiple blowup
step. -/
private lemma dim2_blowup_step_unit_topCoeff {R R' : Type u} [CommRing R] [IsRegularLocalRing R]
    [CommRing R'] [IsRegularLocalRing R'] (hdim' : ringKrullDim R' = 2)
    (φ : R →+* R') {f : R} {f' u' : R'} {m : ℕ}
    (hf'0 : f' ≠ 0) (hord' : ordMax f' = m)
    {x z c_R : R} {z' : R'} (hspan : Ideal.span {x, z} = maximalIdeal R)
    (hspan' : Ideal.span {φ x, z'} = maximalIdeal R')
    (hφz_c : φ (z - c_R * x) = φ x * z') (hφf' : φ f = u' * φ x ^ m * f')
    {coeffs : Fin (m + 1) → R}
    (hf_sum : f = ∑ k : Fin (m + 1), coeffs k * x ^ (m - k.1) * z ^ k.1)
    (hcm_unit : IsUnit (coeffs ⟨m, by omega⟩)) :
    ∃ coeffs' : Fin (m + 1) → R',
      f' = ∑ k : Fin (m + 1), coeffs' k * φ x ^ (m - k.1) * z' ^ k.1 ∧
      IsUnit (coeffs' ⟨m, by omega⟩) := by
  have hφx_prime : Prime (φ x) ∧ z' ∉ Ideal.span {φ x} :=
    prime_and_notMem_of_span_pair_dim2 hdim' hspan'
  have hφz_eq : φ z = φ x * (z' + φ c_R) := by
    have h1 : φ z - φ c_R * φ x = φ x * z' := by simpa [map_sub, map_mul] using hφz_c
    linear_combination h1
  have hφm_dvd : ∀ t ∈ maximalIdeal R, φ x ∣ φ t := fun t ht ↦ by
    rw [← hspan] at ht
    refine Submodule.span_induction (p := fun s _ ↦ φ x ∣ φ s)
      (fun s hs ↦ ?_) ⟨0, by simp⟩
      (fun s₁ s₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact dvd_add h₁ h₂)
      (fun c s _ h ↦ by rw [smul_eq_mul, map_mul]; exact dvd_mul_of_dvd_right h _) ht
    rcases hs with rfl | rfl
    · exact dvd_refl _
    · exact ⟨z' + φ c_R, hφz_eq⟩
  obtain ⟨coeffs', hf'_sum⟩ :=
    exists_homog_expansion_pair m (hspan'.symm ▸ (hord' ▸ mem_maximalIdeal_pow_ordMax hf'0))
  refine ⟨coeffs', hf'_sum, ?_⟩
  have hpoly : u' * f' = ∑ k : Fin (m + 1), φ (coeffs k) * (z' + φ c_R) ^ k.1 := by
    apply mul_left_cancel₀ (pow_ne_zero m hφx_prime.1.ne_zero)
    have h1 : φ x ^ m * (u' * f') = φ f := by rw [hφf']; ring
    rw [h1, hf_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : m - k.1 + k.1 = m := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
    rw [map_mul, map_mul, map_pow, map_pow, hφz_eq, mul_pow]
    calc φ (coeffs k) * φ x ^ (m - k.1) * (φ x ^ k.1 * (z' + φ c_R) ^ k.1)
        = φ x ^ (m - k.1 + k.1) * (φ (coeffs k) * (z' + φ c_R) ^ k.1) := by rw [pow_add]; ring
      _ = φ x ^ m * (φ (coeffs k) * (z' + φ c_R) ^ k.1) := by rw [hk]
  have hbinom : ∀ k : Fin (m + 1),
      (z' + φ c_R) ^ k.1 = ∑ j ∈ Finset.range (m + 1),
        (if j ≤ k.1 then (Nat.choose k.1 j : R') * φ c_R ^ (k.1 - j) else 0) * z' ^ j := by
    intro k
    rw [add_pow]
    symm
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.filter (fun j ↦ j ≤ k.1) (Finset.range (m + 1)) =
        Finset.range (k.1 + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let b_R (j : ℕ) : R := ∑ k : Fin (m + 1),
    coeffs k * if j ≤ k.1 then (Nat.choose k.1 j : R) * c_R ^ (k.1 - j) else 0
  have hpoly_b : u' * f' = ∑ j : Fin (m + 1), φ (b_R j.1) * z' ^ j.1 := by
    rw [hpoly]
    have h1 : ∑ k : Fin (m + 1), φ (coeffs k) * (z' + φ c_R) ^ k.1 =
        ∑ k : Fin (m + 1), ∑ j : Fin (m + 1),
          φ (coeffs k * if j.1 ≤ k.1 then (Nat.choose k.1 j.1 : R) * c_R ^ (k.1 - j.1) else 0) *
            z' ^ j.1 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hbinom k, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [map_mul, map_pow, mul_assoc]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum]
  have hbm_eq : b_R m = coeffs ⟨m, by omega⟩ := by
    dsimp only [b_R]
    rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1))]
    · simp
    · intro k _ hkne
      have hlt : ¬ m ≤ k.1 := by
        have : k.1 ≠ m := fun h ↦ hkne (Fin.ext h)
        omega
      simp [hlt]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmod_x : φ x ∣ u' * f' - u' * coeffs' ⟨m, by omega⟩ * z' ^ m := by
    rw [hf'_sum, Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin (m + 1)))]
    have hlast : u' * (coeffs' ⟨m, by omega⟩ * φ x ^ (m - m) * z' ^ m) =
        u' * coeffs' ⟨m, by omega⟩ * z' ^ m := by simp [mul_assoc]
    rw [hlast, add_sub_cancel_left]
    exact Finset.dvd_sum fun k hk ↦ by
      have hklt : k.1 < m := by
        have hne : k ≠ ⟨m, by omega⟩ := (Finset.mem_erase.mp hk).1
        have : k.1 ≠ m := fun h ↦ hne (Fin.ext h)
        omega
      have hpow : φ x ∣ φ x ^ (m - k.1) := by
        rw [show m - k.1 = (m - k.1 - 1) + 1 by omega, pow_succ]
        exact dvd_mul_left _ _
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _) _
  have hz'_m : z' ∈ maximalIdeal R' := hspan' ▸ Ideal.subset_span (by simp)
  let Q := R' ⧸ Ideal.span {φ x}
  let qmk : R' →+* Q := Ideal.Quotient.mk (Ideal.span {φ x})
  have _ : (Ideal.span {φ x}).IsPrime :=
    (Ideal.span_singleton_prime hφx_prime.1.ne_zero).mpr hφx_prime.1
  have _ : IsDomain Q := Ideal.Quotient.isDomain _
  have hz_bar_ne : qmk z' ≠ 0 := fun h0 ↦ hφx_prime.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hq_uf' : qmk (u' * f') = qmk (u' * coeffs' ⟨m, by omega⟩) * (qmk z') ^ m := by
    have h0 : qmk (u' * f' - u' * coeffs' ⟨m, by omega⟩ * z' ^ m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hmod_x)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, map_mul, map_pow]
  have hbj_m : ∀ j : Fin m, b_R j.1 ∈ maximalIdeal R := by
    have hdiv_all : ∀ k : ℕ, k ≤ m → ∀ j : Fin k, b_R j.1 ∈ maximalIdeal R := by
      intro k
      induction k with
      | zero => intro _ j; exact Fin.elim0 j
      | succ k ih =>
        intro hkm
        have hprev := ih (by omega)
        have hq_prev : ∀ j : Fin k, qmk (φ (b_R j.1)) = 0 := fun j ↦
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hφm_dvd _ (hprev j)))
        have hq_poly : qmk (u' * f') =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ k ≤ j.1),
              qmk (φ (b_R j.1)) * (qmk z') ^ j.1 := by
          rw [hpoly_b, map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (m + 1) ↦ k ≤ j.1)]
          have hlt_zero : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬ k ≤ j.1),
              qmk (φ (b_R j.1) * z' ^ j.1) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
              rw [map_mul, hq_prev ⟨j.1, hj⟩, zero_mul]
          rw [hlt_zero, add_zero]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow]
        have hq_k : qmk (φ (b_R k)) * (qmk z') ^ k +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ k + 1 ≤ j.1),
              qmk (φ (b_R j.1)) * (qmk z') ^ j.1 =
            qmk (u' * coeffs' ⟨m, by omega⟩) * (qmk z') ^ m := by
          rw [← hq_uf', hq_poly]
          let k0 : Fin (m + 1) := ⟨k, by omega⟩
          have hk0_mem : k0 ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ k ≤ j.1) := by simp [k0]
          rw [← Finset.add_sum_erase _ _ hk0_mem]
          congr 1
          refine Finset.sum_congr (by
            ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              ne_eq, Fin.ext_iff, k0]; omega) fun _ _ ↦ rfl
        have hq_bk_dvd : qmk z' ∣ qmk (φ (b_R k)) := by
          have htail_dvd : (qmk z') ^ (k + 1) ∣
              ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ k + 1 ≤ j.1),
                qmk (φ (b_R j.1)) * (qmk z') ^ j.1 :=
            Finset.dvd_sum fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact dvd_mul_of_dvd_right (pow_dvd_pow _ hj) _
          have hrhs_dvd : (qmk z') ^ (k + 1) ∣
              qmk (u' * coeffs' ⟨m, by omega⟩) * (qmk z') ^ m :=
            dvd_mul_of_dvd_right (pow_dvd_pow _ hkm) _
          have hbk_pow : (qmk z') ^ (k + 1) ∣ qmk (φ (b_R k)) * (qmk z') ^ k := by
            rw [eq_sub_of_add_eq hq_k]
            exact dvd_sub hrhs_dvd htail_dvd
          obtain ⟨t, ht⟩ := hbk_pow
          refine ⟨t, mul_left_cancel₀ (pow_ne_zero k hz_bar_ne) ?_⟩
          rw [pow_succ] at ht
          linear_combination ht
        obtain ⟨t_bar, ht_bar⟩ := hq_bk_dvd
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t_bar
        rw [← map_mul] at ht_bar
        have hmem_x : φ (b_R k) - z' * t ∈ Ideal.span {φ x} := Ideal.Quotient.eq.mp ht_bar
        have hφbk_m : φ (b_R k) ∈ maximalIdeal R' := by
          have hx_m' : Ideal.span {φ x} ≤ maximalIdeal R' :=
            (Ideal.span_singleton_le_iff_mem _).mpr
              ((mem_maximalIdeal (φ x)).mpr hφx_prime.1.not_isUnit)
          have heq : φ (b_R k) = (φ (b_R k) - z' * t) + z' * t := by ring
          rw [heq]
          exact Ideal.add_mem _ (hx_m' hmem_x) (Ideal.mul_mem_right t _ hz'_m)
        have hbk_m : b_R k ∈ maximalIdeal R :=
          (mem_maximalIdeal _).mpr fun hu' ↦ (mem_maximalIdeal _).mp hφbk_m (hu'.map φ)
        intro j
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hlt | heq
        · exact hprev ⟨j.1, hlt⟩
        · rw [heq]; exact hbk_m
    exact hdiv_all m le_rfl
  have hq_rhs : qmk (u' * f') = qmk (φ (coeffs ⟨m, by omega⟩)) * (qmk z') ^ m := by
    rw [hpoly_b, map_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin (m + 1)))]
    have hrest : ∑ j ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin (m + 1)),
        qmk (φ (b_R j.1) * z' ^ j.1) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjlt : j.1 < m := by
          have hne : j ≠ ⟨m, by omega⟩ := (Finset.mem_erase.mp hj).1
          have : j.1 ≠ m := fun h ↦ hne (Fin.ext h)
          omega
        have h0 : qmk (φ (b_R j.1)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (hφm_dvd _ (hbj_m ⟨j.1, hjlt⟩)))
        rw [map_mul, h0, zero_mul]
    rw [hrest, add_zero, hbm_eq, map_mul, map_pow]
  have hcancel : qmk (u' * coeffs' ⟨m, by omega⟩) = qmk (φ (coeffs ⟨m, by omega⟩)) :=
    mul_right_cancel₀ (pow_ne_zero m hz_bar_ne) (hq_uf'.symm.trans hq_rhs)
  have hdiff_m : u' * coeffs' ⟨m, by omega⟩ - φ (coeffs ⟨m, by omega⟩) ∈ maximalIdeal R' :=
    ((Ideal.span_singleton_le_iff_mem _).mpr
      ((mem_maximalIdeal (φ x)).mpr hφx_prime.1.not_isUnit)) (Ideal.Quotient.eq.mp hcancel)
  have hu'cm'_unit : IsUnit (u' * coeffs' ⟨m, by omega⟩) := by
    by_contra hnu
    have hmem : φ (coeffs ⟨m, by omega⟩) ∈ maximalIdeal R' := by
      have heq : φ (coeffs ⟨m, by omega⟩) =
          u' * coeffs' ⟨m, by omega⟩ -
            (u' * coeffs' ⟨m, by omega⟩ - φ (coeffs ⟨m, by omega⟩)) := by ring
      rw [heq]
      exact Ideal.sub_mem _ ((mem_maximalIdeal _).mpr hnu) hdiff_m
    exact (mem_maximalIdeal _).mp hmem (hcm_unit.map φ)
  exact isUnit_of_mul_isUnit_right hu'cm'_unit

/-- Single-step coordinate continuation in a 2D equimultiple point-blowup chain. -/
private lemma dim2_blowup_step_data {R R' : Type u} [CommRing R] [IsRegularLocalRing R]
    [CommRing R'] [IsRegularLocalRing R']
    (hdim : ringKrullDim R = 2) (hdim' : ringKrullDim R' = 2)
    (φ : R →+* R') [IsLocalHom φ]
    {f : R} {f' : R'} {m : ℕ} (hm : 1 ≤ m)
    (hf0 : f ≠ 0) (hord : ordMax f = m) (hf'0 : f' ≠ 0) (hord' : ordMax f' = m)
    {x z : R} (hspan : Ideal.span {x, z} = maximalIdeal R)
    (hunit_zm : ∃ coeffs : Fin (m + 1) → R,
      f = ∑ k : Fin (m + 1), coeffs k * x ^ (m - k.1) * z ^ k.1 ∧ IsUnit (coeffs ⟨m, by omega⟩))
    {a : R} (ha : a ∈ maximalIdeal R) (ha2 : a ∉ maximalIdeal R ^ 2)
    {P : Ideal ((maximalIdeal R).affineBlowup a (Localization.Away a))} [P.IsPrime]
    (hP_over : P.comap (algebraMap R ((maximalIdeal R).affineBlowup a (Localization.Away a))) =
      maximalIdeal R)
    (e : Localization.AtPrime P ≃+* R') {u : R'} (hu : IsUnit u)
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((maximalIdeal R).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap R ((maximalIdeal R).affineBlowup a (Localization.Away a)))))
    (hφf : φ f = u * φ a ^ m * f') :
    ∃ (c_R : R) (z' u' : R'),
      IsUnit u' ∧
      Function.Surjective (ResidueField.map φ) ∧
      Ideal.span {φ x, z'} = maximalIdeal R' ∧
      φ (z - c_R * x) = φ x * z' ∧
      φ f = u' * φ x ^ m * f' ∧
      ∃ coeffs' : Fin (m + 1) → R',
        f' = ∑ k : Fin (m + 1), coeffs' k * φ x ^ (m - k.1) * z' ^ k.1 ∧
        IsUnit (coeffs' ⟨m, by omega⟩) := by
  let B := (maximalIdeal R).affineBlowup a (Localization.Away a)
  let loc : B →+* Localization.AtPrime P := algebraMap B (Localization.AtPrime P)
  have ha0 : a ≠ 0 := fun h0 ↦ ha2 (h0 ▸ Ideal.zero_mem _)
  have _ : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
  have _ : IsDomain B := inferInstance
  have _ : IsNoetherianRing (Localization.AtPrime P) :=
    isNoetherianRing_of_ringEquiv R' e.symm
  have hinjB : Function.Injective (algebraMap R B) := fun r₁ r₂ h ↦
    IsLocalization.injective (Localization.Away a)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0)) (congrArg Subtype.val h)
  have hinjLoc : Function.Injective loc :=
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have hx_m : x ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  have hz_m : z ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  obtain ⟨coeffs, hf_sum, hcm_unit⟩ := hunit_zm
  -- Step 1: Express `f` on the `a`-chart and show `x / a ∉ P`.
  let x_div : B := ⟨divBy (S := Localization.Away a) x a, Ideal.divBy_mem_affineBlowup hx_m⟩
  let z_div : B := ⟨divBy (S := Localization.Away a) z a, Ideal.divBy_mem_affineBlowup hz_m⟩
  have hx_div_mul : algebraMap R B a * x_div = algebraMap R B x :=
    Subtype.ext (algebraMap_mul_divBy (S := Localization.Away a) x a)
  have hz_div_mul : algebraMap R B a * z_div = algebraMap R B z :=
    Subtype.ext (algebraMap_mul_divBy (S := Localization.Away a) z a)
  let f_B : B := ∑ k : Fin (m + 1), algebraMap R B (coeffs k) * x_div ^ (m - k.1) * z_div ^ k.1
  have hf_B_eq : algebraMap R B f = algebraMap R B a ^ m * f_B := by
    rw [hf_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : m - k.1 + k.1 = m := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
    rw [map_mul, map_mul, map_pow, map_pow, ← hx_div_mul, ← hz_div_mul, mul_pow, mul_pow]
    calc algebraMap R B (coeffs k) * (algebraMap R B a ^ (m - k.1) * x_div ^ (m - k.1)) *
          (algebraMap R B a ^ k.1 * z_div ^ k.1)
        = algebraMap R B a ^ (m - k.1 + k.1) *
            (algebraMap R B (coeffs k) * x_div ^ (m - k.1) * z_div ^ k.1) := by
          rw [pow_add]; ring
      _ = algebraMap R B a ^ m *
            (algebraMap R B (coeffs k) * x_div ^ (m - k.1) * z_div ^ k.1) := by rw [hk]
  have hφa0 : φ a ≠ 0 := fun h0 ↦ by
    have h0' : e (loc (algebraMap R B a)) = 0 := by rw [hφ_eq] at h0; exact h0
    have h1 : loc (algebraMap R B a) = 0 := e.injective (h0'.trans (map_zero e).symm)
    have h2 : algebraMap R B a = 0 := hinjLoc (h1.trans (map_zero loc).symm)
    exact ha0 (hinjB (h2.trans (map_zero _).symm))
  have hefB_eq : e (loc f_B) = u * f' := by
    have h1 := congrArg (fun t ↦ e (loc t)) hf_B_eq
    simp only [map_mul, map_pow] at h1
    have h2 : φ f = φ a ^ m * e (loc f_B) := by
      simpa only [hφ_eq, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h1
    have h3 : φ a ^ m * e (loc f_B) = φ a ^ m * (u * f') := by rw [← h2, hφf]; ring
    exact mul_left_cancel₀ (pow_ne_zero m hφa0) h3
  have hx_div_not_P : x_div ∉ P := by
    intro hxP
    obtain ⟨α, β, hab⟩ : ∃ α β : R, α * x + β * z = a := Ideal.mem_span_pair.mp (hspan.symm ▸ ha)
    have h1_B : (1 : B) = algebraMap R B α * x_div + algebraMap R B β * z_div := by
      apply mul_left_cancel₀ (a := algebraMap R B a)
      · exact fun h0 ↦ ha0 (hinjB (h0.trans (map_zero _).symm))
      · calc algebraMap R B a * 1 = algebraMap R B a := mul_one _
          _ = algebraMap R B α * (algebraMap R B a * x_div) +
                algebraMap R B β * (algebraMap R B a * z_div) := by
              rw [hx_div_mul, hz_div_mul, ← map_mul, ← map_mul, ← map_add, hab]
          _ = algebraMap R B a * (algebraMap R B α * x_div + algebraMap R B β * z_div) := by ring
    have hz_div_not_P : z_div ∉ P := fun hzP ↦
      (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P
        (h1_B ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxP) (Ideal.mul_mem_left _ _ hzP))
        isUnit_one)
    have hfB_not_P : f_B ∉ P := fun hfBP ↦ by
      have htail : ∑ k ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin (m + 1)),
          algebraMap R B (coeffs k) * x_div ^ (m - k.1) * z_div ^ k.1 ∈ P :=
        Ideal.sum_mem _ fun k hk ↦ by
          have hklt : k.1 < m := by
            have hne : k ≠ ⟨m, by omega⟩ := (Finset.mem_erase.mp hk).1
            have : k.1 ≠ m := fun h ↦ hne (Fin.ext h)
            omega
          have hpow : x_div ^ (m - k.1) ∈ P := by
            rw [show m - k.1 = (m - k.1 - 1) + 1 by omega, pow_succ]
            exact Ideal.mul_mem_left _ _ hxP
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hpow)
      have hsplit : f_B = algebraMap R B (coeffs ⟨m, by omega⟩) * x_div ^ 0 * z_div ^ m +
          ∑ k ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin (m + 1)),
            algebraMap R B (coeffs k) * x_div ^ (m - k.1) * z_div ^ k.1 := by
        dsimp only [f_B]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin (m + 1)))]
        simp
      have hlast_P : algebraMap R B (coeffs ⟨m, by omega⟩) * z_div ^ m ∈ P := by
        rw [hsplit, pow_zero, mul_one] at hfBP
        simpa using Ideal.sub_mem P hfBP htail
      have hcm_not_P : algebraMap R B (coeffs ⟨m, by omega⟩) ∉ P := fun hmem ↦
        (mem_maximalIdeal _).mp (hP_over ▸ Ideal.mem_comap.mpr hmem) hcm_unit
      rcases (inferInstance : P.IsPrime).mem_or_mem hlast_P with hcmP | hzpowP
      · exact hcm_not_P hcmP
      · exact hz_div_not_P ((inferInstance : P.IsPrime).mem_of_pow_mem m hzpowP)
    have hfB_unit : IsUnit (e (loc f_B)) :=
      (IsLocalization.map_units (Localization.AtPrime P) (⟨f_B, hfB_not_P⟩ : P.primeCompl)).map e
    rw [hefB_eq] at hfB_unit
    have hf'_unit : IsUnit f' := isUnit_of_mul_isUnit_right hfB_unit
    have hf'_not_m : f' ∉ maximalIdeal R' := (mem_maximalIdeal f').not.mpr (not_not.mpr hf'_unit)
    have hf'_m : f' ∈ maximalIdeal R' :=
      Ideal.pow_le_self (by omega) (hord' ▸ mem_maximalIdeal_pow_ordMax hf'0)
    exact hf'_not_m hf'_m
  -- Step 2: Classify `P` on the `a`-chart via `pointBlowup_dim2_chart_classification`.
  obtain ⟨b, hspan_ab⟩ := exists_compl_param_dim2 hdim ha ha2
  have hP_dim : ringKrullDim (Localization.AtPrime P) = 2 := by
    rw [ringKrullDim_eq_of_ringEquiv e, hdim']
  have hord_fB : ordMax (loc f_B) = ordMax f := by
    have hne : loc f_B ≠ 0 := fun h0 ↦ by
      have h1 : e (loc f_B) = 0 := by rw [h0, map_zero]
      rw [hefB_eq] at h1
      exact mul_ne_zero hu.ne_zero hf'0 h1
    rw [← ordMax_ringEquiv e hne, hefB_eq, ordMax_unit_mul hu hf'0, hord', hord]
  have hf_B_eq' : algebraMap R B f = algebraMap R B a ^ ordMax f * f_B := by rwa [hord]
  obtain ⟨_, _, c_ab, _, _, _, _, _, hsurj_res_loc, hspan_ab', hmax_loc, hrel_loc⟩ :=
    pointBlowup_dim2_chart_classification hdim hspan_ab hf0 (by omega : 1 ≤ ordMax f)
      hf_B_eq' P hP_over hP_dim hord_fB
  let b0 : R := b - c_ab * a
  have hb0_m : b0 ∈ maximalIdeal R := hspan_ab' ▸ Ideal.subset_span (by simp [b0])
  let w' : R' := e (loc ⟨divBy (S := Localization.Away a) b0 a, Ideal.divBy_mem_affineBlowup hb0_m⟩)
  have hφ_apply : ∀ r : R, φ r = e (algebraMap R (Localization.AtPrime P) r) := fun r ↦ by
    rw [hφ_eq, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, ← IsScalarTower.algebraMap_apply R B (Localization.AtPrime P)]
  have hmax_aw' : Ideal.span {φ a, w'} = maximalIdeal R' := by
    have h1 := congrArg (Ideal.map e.toRingHom) hmax_loc
    rw [Ideal.map_span, Set.image_pair,
      IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective] at h1
    simpa only [w', b0, hφ_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h1
  have hφb0 : φ b0 = φ a * w' := by
    have h1 := congrArg e hrel_loc
    rw [map_mul] at h1
    simpa only [w', b0, hφ_apply] using h1
  have hsurj_res : Function.Surjective (ResidueField.map φ) := by
    have _ : IsLocalHom (algebraMap R (Localization.AtPrime P)) :=
      isLocalHom_algebraMap_localization_of_comap hP_over
    exact surjective_residueFieldMap_of_ringEquiv
      (algebraMap R (Localization.AtPrime P)) e φ hφ_apply hsurj_res_loc
  -- Step 3: Change coordinates from `(a, b0)` to `(x, z)` and construct `c_R`, `z'`.
  let v : R' := e (loc x_div)
  have hv_unit : IsUnit v :=
    (IsLocalization.map_units (Localization.AtPrime P) (⟨x_div, hx_div_not_P⟩ : P.primeCompl)).map e
  have hφx_eq : φ x = φ a * v := by
    have h1 := congrArg (fun t ↦ e (loc t)) hx_div_mul
    rw [map_mul, map_mul] at h1
    simpa only [v, hφ_eq, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe] using h1.symm
  obtain ⟨r₁, r₂, hx_lin⟩ : ∃ r₁ r₂ : R, r₁ * a + r₂ * b0 = x :=
    Ideal.mem_span_pair.mp (hspan_ab'.symm ▸ hx_m)
  obtain ⟨s₁, s₂, hz_lin⟩ : ∃ s₁ s₂ : R, s₁ * a + s₂ * b0 = z :=
    Ideal.mem_span_pair.mp (hspan_ab'.symm ▸ hz_m)
  have hv_lin : v = φ r₁ + φ r₂ * w' := by
    apply mul_left_cancel₀ hφa0
    have h1 := congrArg φ hx_lin.symm
    rw [map_add, map_mul, map_mul, hφx_eq, hφb0] at h1
    rw [h1]; ring
  have hw'_m : w' ∈ maximalIdeal R' := hmax_aw' ▸ Ideal.subset_span (by simp)
  have hφr₁_unit : IsUnit (φ r₁) := by
    by_contra hnu
    have hv_m : v ∈ maximalIdeal R' := by
      rw [hv_lin]
      exact Ideal.add_mem _ ((mem_maximalIdeal (φ r₁)).mpr hnu) (Ideal.mul_mem_left _ _ hw'_m)
    exact (mem_maximalIdeal v).mp hv_m hv_unit
  have hr₁_unit : IsUnit r₁ := isUnit_of_map_unit φ r₁ hφr₁_unit
  obtain ⟨r₁_inv, hr₁_inv⟩ := isUnit_iff_exists_inv.mp hr₁_unit
  have hdet_unit : IsUnit (r₁ * s₂ - r₂ * s₁) := by
    by_contra hdet_nu
    have hdet_m : r₁ * s₂ - r₂ * s₁ ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hdet_nu
    have hzb : z - (r₁_inv * s₁) * x = r₁_inv * (r₁ * s₂ - r₂ * s₁) * b0 := by
      rw [← hx_lin, ← hz_lin]
      linear_combination (-s₁ * a - s₂ * b0) * hr₁_inv
    have hzb_sq : z - (r₁_inv * s₁) * x ∈ maximalIdeal R • maximalIdeal R := by
      rw [hzb, smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ r₁_inv hdet_m) hb0_m
    have hle : maximalIdeal R ≤ Ideal.span {x} ⊔ maximalIdeal R • maximalIdeal R := by
      have hspan_le : Ideal.span {x, z} ≤ Ideal.span {x} ⊔ maximalIdeal R • maximalIdeal R := by
        refine Ideal.span_le.mpr ?_
        rintro q (hq | hq)
        · rw [hq]; exact Ideal.mem_sup_left (Ideal.subset_span rfl)
        · rw [hq]
          have hq' : z = (r₁_inv * s₁) * x + (z - (r₁_inv * s₁) * x) := by ring
          rw [hq']
          exact Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
            (Ideal.mem_sup_right hzb_sq)
      rwa [hspan] at hspan_le
    have hspan_x : Ideal.span {x} = maximalIdeal R :=
      le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hx_m)
        (Submodule.le_of_le_smul_of_le_jacobson ((maximalIdeal R).fg_of_isNoetherianRing)
          (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge hle)
    have hrank : (maximalIdeal R).spanFinrank ≤ 1 := by
      rw [← hspan_x]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)).trans
        (by simp)
    have h2 : (maximalIdeal R).spanFinrank = 2 := spanFinrank_maximalIdeal_eq_two hdim
    omega
  let c_R : R := r₁_inv * s₁
  obtain ⟨v_inv, hv_inv⟩ := isUnit_iff_exists_inv.mp hv_unit
  let z' : R' := (e (loc z_div) - φ c_R * v) * v_inv
  have hφz : φ z = φ a * e (loc z_div) := by
    have h1 := congrArg (fun t ↦ e (loc t)) hz_div_mul
    rw [map_mul, map_mul] at h1
    simpa only [hφ_eq, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe] using h1.symm
  have hφz_c : φ (z - c_R * x) = φ x * z' := by
    rw [map_sub, map_mul, hφz, hφx_eq]
    dsimp only [z']
    calc φ a * e (loc z_div) - φ c_R * (φ a * v)
        = φ a * (e (loc z_div) - φ c_R * v) * (v * v_inv) := by rw [hv_inv]; ring
      _ = φ a * v * ((e (loc z_div) - φ c_R * v) * v_inv) := by ring
  have hz'_eq_w' : v * z' = φ r₁_inv * φ (r₁ * s₂ - r₂ * s₁) * w' := by
    have hφz_div : e (loc z_div) = φ s₁ + φ s₂ * w' := by
      apply mul_left_cancel₀ hφa0
      have h1 := congrArg φ hz_lin.symm
      rw [map_add, map_mul, map_mul, hφz, hφb0] at h1
      rw [h1]; ring
    have hvz : v * z' = e (loc z_div) - φ c_R * v := by
      dsimp only [z']
      calc v * ((e (loc z_div) - φ c_R * v) * v_inv)
          = (e (loc z_div) - φ c_R * v) * (v * v_inv) := by ring
        _ = e (loc z_div) - φ c_R * v := by rw [hv_inv, mul_one]
    rw [hvz, hφz_div, hv_lin]
    dsimp only [c_R]
    have h1 : φ r₁_inv * φ r₁ = 1 := by rw [← map_mul, mul_comm, hr₁_inv, map_one]
    rw [map_mul, map_sub, map_mul, map_mul]
    linear_combination (-φ s₁ - φ s₂ * w') * h1
  have hspan' : Ideal.span {φ x, z'} = maximalIdeal R' := by
    have hdet_u' : IsUnit (φ r₁_inv * φ (r₁ * s₂ - r₂ * s₁)) :=
      ((isUnit_iff_exists_inv.mpr ⟨r₁, mul_comm r₁ r₁_inv ▸ hr₁_inv⟩).map φ).mul (hdet_unit.map φ)
    obtain ⟨d_inv, hd_inv⟩ := isUnit_iff_exists_inv.mp hdet_u'
    have hz'_m : z' ∈ maximalIdeal R' := by
      have hvz_m : v * z' ∈ maximalIdeal R' := by
        rw [hz'_eq_w']; exact Ideal.mul_mem_left _ _ hw'_m
      have heq : z' = v_inv * (v * z') := by rw [← mul_assoc, mul_comm v_inv v, hv_inv, one_mul]
      rw [heq]; exact Ideal.mul_mem_left _ v_inv hvz_m
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro q (rfl | rfl)
      · exact (mem_maximalIdeal _).mpr fun hu' ↦
          (mem_maximalIdeal x).mp hx_m (isUnit_of_map_unit φ _ hu')
      · exact hz'_m
    · rw [← hmax_aw', Ideal.span_le]
      rintro q (rfl | rfl)
      · have hqa : φ a = v_inv * φ x := by
          rw [hφx_eq, mul_comm v_inv (φ a * v), mul_assoc, hv_inv, mul_one]
        rw [hqa]
        exact Ideal.mul_mem_left _ v_inv (Ideal.subset_span (by simp))
      · have hqw : w' = (d_inv * v) * z' := by
          calc w' = 1 * w' := (one_mul _).symm
            _ = (d_inv * (φ r₁_inv * φ (r₁ * s₂ - r₂ * s₁))) * w' := by
              rw [mul_comm d_inv, hd_inv]
            _ = d_inv * (v * z') := by rw [mul_assoc, ← hz'_eq_w']
            _ = (d_inv * v) * z' := by ring
        rw [hqw]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  -- Step 4: Express `φ f = u' * φ x ^ m * f'` and extract `IsUnit (coeffs' m)`.
  let u' : R' := u * v_inv ^ m
  have hu' : IsUnit u' := hu.mul ((isUnit_iff_exists_inv.mpr ⟨v, mul_comm v v_inv ▸ hv_inv⟩).pow m)
  have hφf' : φ f = u' * φ x ^ m * f' := by
    rw [hφf, hφx_eq, mul_pow]
    dsimp only [u']
    calc u * φ a ^ m * f' = u * φ a ^ m * (v * v_inv) ^ m * f' := by rw [hv_inv, one_pow, mul_one]
      _ = u * v_inv ^ m * (φ a ^ m * v ^ m) * f' := by rw [mul_pow]; ring
  have hunit_next := dim2_blowup_step_unit_topCoeff hdim' φ hf'0 hord' hspan hspan' hφz_c hφf'
    hf_sum hcm_unit
  exact ⟨c_R, z', u', hu', hsurj_res, hspan', hφz_c, hφf', hunit_next⟩

/-- **2D point-blowup chain termination**: there is no infinite sequence of equimultiple
point blowups of a 2D regular local ring `(A 0, 𝔪)` at a prime element `f 0` of multiplicity
`m ≥ 2` admitting a `ℤ`-derivation `E` with `E (f 0) ∉ Ideal.span {f 0}`. -/
theorem no_infinite_dim2_pointBlowup_chain
    (A : ℕ → Type u) [∀ n, CommRing (A n)] [∀ n, IsRegularLocalRing (A n)]
    (hdim : ∀ n, ringKrullDim (A n) = 2)
    (φ : ∀ n, A n →+* A (n + 1)) [∀ n, IsLocalHom (φ n)]
    (f : ∀ n, A n) {m : ℕ} (hm : 2 ≤ m)
    (hord : ∀ n, f n ≠ 0 ∧ ordMax (f n) = m)
    (hf0_prime : Prime (f 0))
    (hE0 : ∃ E : Derivation ℤ (A 0) (A 0), E (f 0) ∉ Ideal.span {f 0})
    (hstep : ∀ n,
      ∃ (a : A n), a ∈ maximalIdeal (A n) ∧ a ∉ maximalIdeal (A n) ^ 2 ∧
        let B := (maximalIdeal (A n)).affineBlowup a (Localization.Away a)
        ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
          P.comap (algebraMap (A n) B) = maximalIdeal (A n) ∧
          algebraMap (A n) B a ∈ P ∧
          ∃ (e : Localization.AtPrime P ≃+* A (n + 1)) (u : A (n + 1)),
            IsUnit u ∧
            φ n = e.toRingHom.comp
              ((algebraMap B (Localization.AtPrime P)).comp (algebraMap (A n) B)) ∧
            φ n (f n) = u * φ n a ^ m * f (n + 1)) :
    False := by
  classical
  -- Step 1: Extract the initial regular system `(x₀, z₀)` of `A 0` where `z₀ ^ m` appears
  -- with unit coefficient in `f 0`.
  obtain ⟨a₀, ha₀, ha₀2, P₀, hP₀_prime, _, hP₀_over, _, e₀, u₀, hu₀, hφ₀_eq, hφ₀f⟩ := hstep 0
  have _ : P₀.IsPrime := hP₀_prime
  obtain ⟨b₀, hspan₀_ab⟩ := exists_compl_param_dim2 (hdim 0) ha₀ ha₀2
  have hb₀_m : b₀ ∈ maximalIdeal (A 0) := hspan₀_ab ▸ Ideal.subset_span (by simp)
  have ha₀0 : a₀ ≠ 0 := fun h0 ↦ ha₀2 (h0 ▸ Ideal.zero_mem _)
  let B₀ := (maximalIdeal (A 0)).affineBlowup a₀ (Localization.Away a₀)
  have _ : IsDomain (Localization.Away a₀) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a₀)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha₀0))
  have _ : IsDomain B₀ := inferInstance
  have _ : IsNoetherianRing (Localization.AtPrime P₀) :=
    isNoetherianRing_of_ringEquiv (A 1) e₀.symm
  have hinjB₀ : Function.Injective (algebraMap (A 0) B₀) := fun r₁ r₂ h ↦
    IsLocalization.injective (Localization.Away a₀)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha₀0)) (congrArg Subtype.val h)
  have hinjLoc₀ : Function.Injective (algebraMap B₀ (Localization.AtPrime P₀)) :=
    IsLocalization.injective (Localization.AtPrime P₀) P₀.primeCompl_le_nonZeroDivisors
  obtain ⟨coeffs₀, hf₀_ab⟩ := exists_homog_expansion_pair m
    (hspan₀_ab.symm ▸ ((hord 0).2 ▸ mem_maximalIdeal_pow_ordMax (hord 0).1))
  let b₀_div : B₀ := ⟨divBy (S := Localization.Away a₀) b₀ a₀, Ideal.divBy_mem_affineBlowup hb₀_m⟩
  let f₀_B : B₀ := ∑ k : Fin (m + 1), algebraMap (A 0) B₀ (coeffs₀ k) * b₀_div ^ k.1
  have hf₀_B_eq : algebraMap (A 0) B₀ (f 0) = algebraMap (A 0) B₀ a₀ ^ ordMax (f 0) * f₀_B := by
    rw [(hord 0).2, hf₀_ab, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : algebraMap (A 0) B₀ a₀ * b₀_div = algebraMap (A 0) B₀ b₀ :=
      Subtype.ext (algebraMap_mul_divBy (S := Localization.Away a₀) b₀ a₀)
    have hk : m - k.1 + k.1 = m := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
    rw [map_mul, map_mul, map_pow, map_pow, ← hmul, mul_pow]
    calc algebraMap (A 0) B₀ (coeffs₀ k) * algebraMap (A 0) B₀ a₀ ^ (m - k.1) *
          (algebraMap (A 0) B₀ a₀ ^ k.1 * b₀_div ^ k.1)
        = algebraMap (A 0) B₀ a₀ ^ (m - k.1 + k.1) *
            (algebraMap (A 0) B₀ (coeffs₀ k) * b₀_div ^ k.1) := by rw [pow_add]; ring
      _ = algebraMap (A 0) B₀ a₀ ^ m * (algebraMap (A 0) B₀ (coeffs₀ k) * b₀_div ^ k.1) := by
          rw [hk]
  have hφ₀a0 : φ 0 a₀ ≠ 0 := fun h0 ↦ by
    have h0' : e₀ (algebraMap B₀ (Localization.AtPrime P₀) (algebraMap (A 0) B₀ a₀)) = 0 := by
      simpa [hφ₀_eq] using h0
    have h1 : algebraMap B₀ (Localization.AtPrime P₀) (algebraMap (A 0) B₀ a₀) = 0 :=
      e₀.injective (h0'.trans (map_zero e₀).symm)
    have h2 : algebraMap (A 0) B₀ a₀ = 0 := hinjLoc₀ (h1.trans (map_zero _).symm)
    exact ha₀0 (hinjB₀ (h2.trans (map_zero _).symm))
  have he₀fB : e₀ (algebraMap B₀ (Localization.AtPrime P₀) f₀_B) = u₀ * f 1 := by
    have h1 := congrArg (fun t ↦ e₀ (algebraMap B₀ (Localization.AtPrime P₀) t)) hf₀_B_eq
    simp only [map_mul, map_pow, (hord 0).2] at h1
    have h2 : φ 0 (f 0) = φ 0 a₀ ^ m * e₀ (algebraMap B₀ (Localization.AtPrime P₀) f₀_B) := by
      simpa only [hφ₀_eq, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h1
    exact mul_left_cancel₀ (pow_ne_zero m hφ₀a0) (by rw [← h2, hφ₀f]; ring)
  have hord_fB₀ : ordMax (algebraMap B₀ (Localization.AtPrime P₀) f₀_B) = ordMax (f 0) := by
    have hne : algebraMap B₀ (Localization.AtPrime P₀) f₀_B ≠ 0 := fun h0 ↦ by
      have h1 : e₀ (algebraMap B₀ (Localization.AtPrime P₀) f₀_B) = 0 := by rw [h0, map_zero]
      rw [he₀fB] at h1
      exact mul_ne_zero hu₀.ne_zero (hord 1).1 h1
    rw [← ordMax_ringEquiv e₀ hne, he₀fB, ordMax_unit_mul hu₀ (hord 1).1, (hord 1).2, (hord 0).2]
  have hP₀_dim : ringKrullDim (Localization.AtPrime P₀) = 2 := by
    rw [ringKrullDim_eq_of_ringEquiv e₀, hdim 1]
  obtain ⟨α₀, c₀_res, c₀_R, hc₀_res, hc₀_eq, _, hψ_fB₀, _, _, hspan₀_xz, _, _⟩ :=
    pointBlowup_dim2_chart_classification (hdim 0) hspan₀_ab (hord 0).1
      (by rw [(hord 0).2]; omega) hf₀_B_eq P₀ hP₀_over hP₀_dim hord_fB₀
  let x₀ : A 0 := a₀
  let z₀ : A 0 := b₀ - c₀_R * a₀
  have hz₀_m : z₀ ∈ maximalIdeal (A 0) := hspan₀_xz ▸ Ideal.subset_span (by simp [z₀])
  have hunit_zm₀ : ∃ coeffs : Fin (m + 1) → A 0,
      f 0 = ∑ k : Fin (m + 1), coeffs k * x₀ ^ (m - k.1) * z₀ ^ k.1 ∧
      IsUnit (coeffs ⟨m, by omega⟩) := by
    obtain ⟨coeffs, hf_xz⟩ := exists_homog_expansion_pair m
      (hspan₀_xz.symm ▸ ((hord 0).2 ▸ mem_maximalIdeal_pow_ordMax (hord 0).1))
    refine ⟨coeffs, hf_xz, ?_⟩
    have hψ_fB_xz : pointBlowupDim2FiberHom (hdim 0) hspan₀_ab f₀_B =
        ∑ k : Fin (m + 1),
          Polynomial.C (residue (A 0) (coeffs k)) *
            (Polynomial.X - Polynomial.C α₀) ^ k.1 := by
      have hz₀_div : b₀_div - algebraMap (A 0) B₀ c₀_R =
          ⟨divBy (S := Localization.Away a₀) z₀ a₀, Ideal.divBy_mem_affineBlowup hz₀_m⟩ := by
        apply mul_left_cancel₀ (a := algebraMap (A 0) B₀ a₀)
        · exact fun h0 ↦ ha₀0 (hinjB₀ (h0.trans (map_zero _).symm))
        · apply Subtype.ext
          change algebraMap (A 0) (Localization.Away a₀) a₀ *
              (divBy (S := Localization.Away a₀) b₀ a₀ -
                algebraMap (A 0) (Localization.Away a₀) c₀_R) =
            algebraMap (A 0) (Localization.Away a₀) a₀ * divBy (S := Localization.Away a₀) z₀ a₀
          rw [mul_sub, algebraMap_mul_divBy, algebraMap_mul_divBy]
          dsimp only [z₀]; rw [map_sub, map_mul]; ring
      have hf₀_B_m : algebraMap (A 0) B₀ (f 0) = algebraMap (A 0) B₀ a₀ ^ m * f₀_B := by
        simpa only [(hord 0).2] using hf₀_B_eq
      have hf₀_B_alt : f₀_B = ∑ k : Fin (m + 1),
          algebraMap (A 0) B₀ (coeffs k) * (b₀_div - algebraMap (A 0) B₀ c₀_R) ^ k.1 := by
        apply mul_left_cancel₀ (a := algebraMap (A 0) B₀ a₀ ^ m)
        · exact pow_ne_zero m fun h0 ↦ ha₀0 (hinjB₀ (h0.trans (map_zero _).symm))
        · rw [← hf₀_B_m, hf_xz, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          let z₀_div : B₀ :=
            ⟨divBy (S := Localization.Away a₀) z₀ a₀, Ideal.divBy_mem_affineBlowup hz₀_m⟩
          rw [hz₀_div]
          have hmul_z : algebraMap (A 0) B₀ a₀ * z₀_div = algebraMap (A 0) B₀ z₀ :=
            Subtype.ext (algebraMap_mul_divBy (S := Localization.Away a₀) z₀ a₀)
          have hk : m - k.1 + k.1 = m := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
          rw [map_mul, map_mul, map_pow, map_pow, ← hmul_z, mul_pow]
          calc algebraMap (A 0) B₀ (coeffs k) * algebraMap (A 0) B₀ a₀ ^ (m - k.1) *
                (algebraMap (A 0) B₀ a₀ ^ k.1 * z₀_div ^ k.1)
              = algebraMap (A 0) B₀ a₀ ^ (m - k.1 + k.1) *
                  (algebraMap (A 0) B₀ (coeffs k) * z₀_div ^ k.1) := by rw [pow_add]; ring
            _ = algebraMap (A 0) B₀ a₀ ^ m *
                  (algebraMap (A 0) B₀ (coeffs k) * z₀_div ^ k.1) := by rw [hk]
      rw [hf₀_B_alt, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, map_sub, pointBlowupDim2FiberHom_algebraMap,
        pointBlowupDim2FiberHom_algebraMap, pointBlowupDim2FiberHom_divBy, hc₀_eq]
    have hcoeff_m := congrArg (fun p : Polynomial (ResidueField (A 0)) ↦ p.coeff m)
      (hψ_fB_xz.symm.trans hψ_fB₀)
    have hmon : (Polynomial.X - Polynomial.C α₀ : Polynomial (ResidueField (A 0))).Monic :=
      Polynomial.monic_X_sub_C α₀
    have hmon_m : ((Polynomial.X - Polynomial.C α₀ : Polynomial (ResidueField (A 0))) ^ m).coeff m =
        1 := by
      have hdeg :
          ((Polynomial.X - Polynomial.C α₀ :
            Polynomial (ResidueField (A 0))) ^ m).natDegree = m := by
        rw [hmon.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hlc :
          ((Polynomial.X - Polynomial.C α₀ : Polynomial (ResidueField (A 0))) ^ m).coeff
            ((Polynomial.X - Polynomial.C α₀ : Polynomial (ResidueField (A 0))) ^ m).natDegree =
          1 := (hmon.pow m).leadingCoeff
      rwa [hdeg] at hlc
    have hlhs_m : (∑ k : Fin (m + 1), Polynomial.C (residue (A 0) (coeffs k)) *
        (Polynomial.X - Polynomial.C α₀) ^ k.1).coeff m =
        residue (A 0) (coeffs ⟨m, by omega⟩) := by
      have hcsum : (∑ k : Fin (m + 1), Polynomial.C (residue (A 0) (coeffs k)) *
          (Polynomial.X - Polynomial.C α₀) ^ k.1).coeff m =
          ∑ k : Fin (m + 1), (Polynomial.C (residue (A 0) (coeffs k)) *
            (Polynomial.X - Polynomial.C α₀) ^ k.1).coeff m :=
        map_sum (Polynomial.lcoeff (ResidueField (A 0)) m) _ _
      rw [hcsum, Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1))]
      · rw [Polynomial.coeff_C_mul, hmon_m, mul_one]
      · intro k _ hkne
        have hklt : k.1 < m := by
          have : k.1 ≠ m := fun h ↦ hkne (Fin.ext h)
          omega
        rw [Polynomial.coeff_C_mul]
        have hdeg_le :
            ((Polynomial.X - Polynomial.C α₀ : Polynomial (ResidueField (A 0))) ^ k.1).natDegree ≤
              k.1 := by
          calc _ ≤ k.1 * (Polynomial.X - Polynomial.C α₀ :
                  Polynomial (ResidueField (A 0))).natDegree := Polynomial.natDegree_pow_le
            _ = k.1 := by rw [Polynomial.natDegree_X_sub_C, mul_one]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hklt), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs_m : (Polynomial.C c₀_res * (Polynomial.X - Polynomial.C α₀) ^ ordMax (f 0)).coeff m =
        c₀_res := by
      rw [(hord 0).2, Polynomial.coeff_C_mul, hmon_m, mul_one]
    rw [hlhs_m, hrhs_m] at hcoeff_m
    by_contra hnu
    have hzero : residue (A 0) (coeffs ⟨m, by omega⟩) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximalIdeal _).mpr hnu)
    exact hc₀_res (hcoeff_m.symm.trans hzero)
  -- Step 2: Use top-level `chainHom A φ` so `ψ 0 = id` and `ψ (n + 1) = (φ n).comp (ψ n)` by `rfl`.
  let ψ := chainHom A φ
  have hψ_loc : ∀ n, IsLocalHom (ψ n) := fun n ↦ by
    induction n with
    | zero => change IsLocalHom (RingHom.id (A 0)); infer_instance
    | succ n ih =>
      have _ : IsLocalHom (ψ n) := ih
      change IsLocalHom ((φ n).comp (ψ n))
      infer_instance
  -- Step 3: Build the infinite coordinate tower `(w_n ∈ A 0, z_n ∈ A n, U_n ∈ A n)` by recursion.
  let State (n : ℕ) :=
    { d : A 0 × A n × A n //
      let w_n := d.1
      let z_n := d.2.1
      let U_n := d.2.2
      IsUnit U_n ∧
      Ideal.span {x₀, w_n} = maximalIdeal (A 0) ∧
      Ideal.span {ψ n x₀, z_n} = maximalIdeal (A n) ∧
      ψ n w_n = ψ n x₀ ^ n * z_n ∧
      ψ n (f 0) = U_n * ψ n x₀ ^ (n * m) * f n ∧
      Function.Surjective (ResidueField.map (ψ n)) ∧
      ∃ coeffs : Fin (m + 1) → A n,
        f n = ∑ k : Fin (m + 1), coeffs k * ψ n x₀ ^ (m - k.1) * z_n ^ k.1 ∧
        IsUnit (coeffs ⟨m, by omega⟩) }
  have hstate0 : State 0 :=
    ⟨(z₀, z₀, 1), isUnit_one, hspan₀_xz, hspan₀_xz,
      by change z₀ = x₀ ^ 0 * z₀; simp,
      by change f 0 = 1 * x₀ ^ (0 * m) * f 0; simp,
      fun y ↦ ⟨y, by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
        change ResidueField.map (RingHom.id (A 0)) (residue (A 0) r) = residue (A 0) r
        rw [ResidueField.map_residue]; rfl⟩,
      hunit_zm₀⟩
  have hnext : ∀ n (st : State n),
      ∃ (st' : State (n + 1)) (c : A 0), st'.1.1 = st.1.1 - c * x₀ ^ (n + 1) := by
    intro n ⟨⟨w_n, z_n, U_n⟩, hst⟩
    dsimp only at hst
    rcases hst with ⟨hU_n, hspan_w, hspan_z, hψw, hψf, hsurj_n, hunit_z⟩
    obtain ⟨a, ha, ha2, P, hP_prime, _, hP_over, _, e, u, hu, hφ_eq, hφf⟩ := hstep n
    have _ : P.IsPrime := hP_prime
    obtain ⟨c_R, z', u', hu', hsurj_φ, hspan_z', hφz_c, hφf', hunit_z'⟩ :=
      dim2_blowup_step_data (hdim n) (hdim (n + 1)) (φ n) (by omega : 1 ≤ m)
        (hord n).1 (hord n).2 (hord (n + 1)).1 (hord (n + 1)).2 hspan_z hunit_z
        ha ha2 hP_over e hu hφ_eq hφf
    have _ : IsLocalHom (ψ n) := hψ_loc n
    obtain ⟨c_bar, hc_bar⟩ := hsurj_n (residue (A n) c_R)
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c_bar
    have hc_diff : ψ n c - c_R ∈ maximalIdeal (A n) := by
      rw [ResidueField.map_residue] at hc_bar
      exact Ideal.Quotient.eq.mp hc_bar
    have hδ_div : ∃ δ : A (n + 1), φ n (ψ n c - c_R) = φ n (ψ n x₀) * δ := by
      obtain ⟨p₁, p₂, hp⟩ := Ideal.mem_span_pair.mp (hspan_z.symm ▸ hc_diff)
      have hφz_eq : φ n z_n = φ n (ψ n x₀) * (z' + φ n c_R) := by
        have h1 : φ n z_n - φ n c_R * φ n (ψ n x₀) = φ n (ψ n x₀) * z' := by
          simpa [map_sub, map_mul] using hφz_c
        linear_combination h1
      refine ⟨φ n p₁ + φ n p₂ * (z' + φ n c_R), ?_⟩
      have h1 := congrArg (φ n) hp.symm
      rw [map_add, map_mul, map_mul, hφz_eq] at h1
      rw [h1]; ring
    obtain ⟨δ, hδ⟩ := hδ_div
    let z_next : A (n + 1) := z' - φ n (ψ n x₀) * δ
    have hspan_next : Ideal.span {ψ (n + 1) x₀, z_next} = maximalIdeal (A (n + 1)) := by
      rw [← hspan_z']
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le]
        rintro q (hq | hq)
        · rw [hq]; exact Ideal.subset_span (by simp [ψ, chainHom])
        · rw [hq]
          exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
            (Ideal.mul_mem_right δ _ (Ideal.subset_span (by simp)))
      · rw [Ideal.span_le]
        rintro q (hq | hq)
        · rw [hq]; exact Ideal.subset_span (by simp [ψ, chainHom])
        · rw [hq]
          have hz'_eq : z' = z_next + ψ (n + 1) x₀ * δ := by
            dsimp only [z_next, ψ, chainHom, RingHom.comp_apply]; ring
          rw [hz'_eq]
          exact Ideal.add_mem _ (Ideal.subset_span (by simp))
            (Ideal.mul_mem_right δ _ (Ideal.subset_span (by simp)))
    have hψw_next : ψ (n + 1) (w_n - c * x₀ ^ (n + 1)) = ψ (n + 1) x₀ ^ (n + 1) * z_next := by
      change φ n (ψ n (w_n - c * x₀ ^ (n + 1))) = φ n (ψ n x₀) ^ (n + 1) * z_next
      rw [map_sub, map_mul, map_pow, hψw, pow_succ]
      have hfact : ψ n x₀ ^ n * z_n - ψ n c * (ψ n x₀ ^ n * ψ n x₀) =
          ψ n x₀ ^ n * ((z_n - c_R * ψ n x₀) - (ψ n c - c_R) * ψ n x₀) := by ring
      rw [hfact, map_mul, map_pow, map_sub, hφz_c, map_mul, hδ]
      dsimp only [z_next]
      ring
    have hspan_w_next : Ideal.span {x₀, w_n - c * x₀ ^ (n + 1)} = maximalIdeal (A 0) := by
      rw [← hspan_w]
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le]
        rintro q (hq | hq)
        · rw [hq]; exact Ideal.subset_span (by simp)
        · rw [hq]
          exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ c (by
              rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      · rw [Ideal.span_le]
        rintro q (hq | hq)
        · rw [hq]; exact Ideal.subset_span (by simp)
        · rw [hq]
          have heq : w_n = (w_n - c * x₀ ^ (n + 1)) + c * x₀ ^ (n + 1) := by ring
          rw [heq]
          exact Ideal.add_mem _ (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ c (by
              rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    have hψf_next :
        ψ (n + 1) (f 0) = (φ n U_n * u') * ψ (n + 1) x₀ ^ ((n + 1) * m) * f (n + 1) := by
      change φ n (ψ n (f 0)) = (φ n U_n * u') * φ n (ψ n x₀) ^ ((n + 1) * m) * f (n + 1)
      rw [hψf, map_mul, map_mul, map_pow, hφf', Nat.succ_mul, pow_add]
      ring
    have hsurj_next : Function.Surjective (ResidueField.map (ψ (n + 1))) := by
      have _ : IsLocalHom (ψ (n + 1)) := hψ_loc (n + 1)
      have hcomp : ResidueField.map (ψ (n + 1)) =
          (ResidueField.map (φ n)).comp (ResidueField.map (ψ n)) := by
        ext y
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        change ResidueField.map (ψ (n + 1)) (residue (A 0) r) =
          ResidueField.map (φ n) (ResidueField.map (ψ n) (residue (A 0) r))
        rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue]
        rfl
      rw [hcomp]
      exact hsurj_φ.comp hsurj_n
    have hunit_next : ∃ coeffs : Fin (m + 1) → A (n + 1),
        f (n + 1) = ∑ k : Fin (m + 1), coeffs k * ψ (n + 1) x₀ ^ (m - k.1) * z_next ^ k.1 ∧
        IsUnit (coeffs ⟨m, by omega⟩) := by
      obtain ⟨coeffs_z', hf'_z', hcm_z'⟩ := hunit_z'
      obtain ⟨coeffs_next, hf'_next⟩ := exists_homog_expansion_pair m
        (hspan_next.symm ▸ ((hord (n + 1)).2 ▸ mem_maximalIdeal_pow_ordMax (hord (n + 1)).1))
      refine ⟨coeffs_next, hf'_next, ?_⟩
      have hprime_x' := prime_and_notMem_of_span_pair_dim2 (hdim (n + 1)) hspan_next
      let Q := A (n + 1) ⧸ Ideal.span {ψ (n + 1) x₀}
      let qmk : A (n + 1) →+* Q := Ideal.Quotient.mk (Ideal.span {ψ (n + 1) x₀})
      have _ : (Ideal.span {ψ (n + 1) x₀}).IsPrime :=
        (Ideal.span_singleton_prime hprime_x'.1.ne_zero).mpr hprime_x'.1
      have _ : IsDomain Q := Ideal.Quotient.isDomain _
      have hz_ne : qmk z_next ≠ 0 := fun h0 ↦ hprime_x'.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hz_eq_q : qmk z' = qmk z_next := by
        apply Ideal.Quotient.eq.mpr
        have : z' - z_next = ψ (n + 1) x₀ * δ := by
          dsimp only [z_next, ψ, chainHom, RingHom.comp_apply]; ring
        rw [this]; exact Ideal.mul_mem_right δ _ (Ideal.subset_span rfl)
      have hq1 : qmk (f (n + 1)) = qmk (coeffs_next ⟨m, by omega⟩) * (qmk z_next) ^ m := by
        rw [hf'_next, map_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin (m + 1)))]
        have hrest : ∑ k ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin (m + 1)),
            qmk (coeffs_next k * ψ (n + 1) x₀ ^ (m - k.1) * z_next ^ k.1) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hklt : k.1 < m := by
              have hne : k ≠ ⟨m, by omega⟩ := (Finset.mem_erase.mp hk).1
              have : k.1 ≠ m := fun h ↦ hne (Fin.ext h)
              omega
            have h0 : qmk (ψ (n + 1) x₀ ^ (m - k.1)) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (by
                rw [show m - k.1 = (m - k.1 - 1) + 1 by omega, pow_succ]
                exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
            rw [map_mul, map_mul, h0, mul_zero, zero_mul]
        rw [hrest, add_zero]; simp [map_mul, map_pow]
      have hq2 : qmk (f (n + 1)) = qmk (coeffs_z' ⟨m, by omega⟩) * (qmk z_next) ^ m := by
        rw [hf'_z', map_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin (m + 1)))]
        have hrest : ∑ k ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin (m + 1)),
            qmk (coeffs_z' k * φ n (ψ n x₀) ^ (m - k.1) * z' ^ k.1) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hklt : k.1 < m := by
              have hne : k ≠ ⟨m, by omega⟩ := (Finset.mem_erase.mp hk).1
              have : k.1 ≠ m := fun h ↦ hne (Fin.ext h)
              omega
            have h0 : qmk (φ n (ψ n x₀) ^ (m - k.1)) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (by
                rw [show m - k.1 = (m - k.1 - 1) + 1 by omega, pow_succ]
                exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
            rw [map_mul, map_mul, h0, mul_zero, zero_mul]
        rw [hrest, add_zero]; simp [map_mul, map_pow, hz_eq_q]
      have hceq : qmk (coeffs_next ⟨m, by omega⟩) = qmk (coeffs_z' ⟨m, by omega⟩) :=
        mul_right_cancel₀ (pow_ne_zero m hz_ne) (hq1.symm.trans hq2)
      have hdiff_m : coeffs_next ⟨m, by omega⟩ - coeffs_z' ⟨m, by omega⟩ ∈
          maximalIdeal (A (n + 1)) :=
        ((Ideal.span_singleton_le_iff_mem _).mpr
          ((mem_maximalIdeal _).mpr hprime_x'.1.not_isUnit)) (Ideal.Quotient.eq.mp hceq)
      by_contra hnu
      have hmem : coeffs_z' ⟨m, by omega⟩ ∈ maximalIdeal (A (n + 1)) := by
        have heq : coeffs_z' ⟨m, by omega⟩ =
            coeffs_next ⟨m, by omega⟩ - (coeffs_next ⟨m, by omega⟩ - coeffs_z' ⟨m, by omega⟩) := by
          ring
        rw [heq]
        exact Ideal.sub_mem _ ((mem_maximalIdeal _).mpr hnu) hdiff_m
      exact (mem_maximalIdeal _).mp hmem hcm_z'
    exact ⟨⟨(w_n - c * x₀ ^ (n + 1), z_next, φ n U_n * u'),
      (hU_n.map (φ n)).mul hu', hspan_w_next, hspan_next, hψw_next, hψf_next, hsurj_next,
      hunit_next⟩, c, rfl⟩
  obtain ⟨seq, hseq_diff⟩ :
      ∃ seq : ∀ n, State n,
        ∀ n, ∃ c : A 0, (seq (n + 1)).1.1 = (seq n).1.1 - c * x₀ ^ (n + 1) :=
    ⟨Nat.rec hstate0 fun n st ↦ (hnext n st).choose, fun n ↦ (hnext n _).choose_spec⟩
  -- Step 4: Pass to the formal limit `w ∈ A_0^∧` and contradict `not_prime_pow_dvd_adicCompletion`.
  obtain ⟨w, hw_prime, hwm_dvd_f0⟩ :=
    dim2_blowup_formal_limit (hdim 0) ha₀ hm (fun n ↦ (seq n).1.1)
      (fun n ↦ (seq n).2.2.1) hseq_diff fun n hn ↦ by
        have hpr := prime_and_notMem_of_span_pair_dim2 (hdim n) (seq n).2.2.2.1
        have hsp : Ideal.span {ψ n x₀, (seq n).1.2.1} = maximalIdeal (A n) := (seq n).2.2.2.1
        have hz_m : (seq n).1.2.1 ∈ maximalIdeal (A n) :=
          hsp.le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        have hdvd : ψ n x₀ ^ (n * m) ∣ ψ n (f 0) := by
          rw [(seq n).2.2.2.2.2.1]
          exact ⟨(seq n).1.2.2 * f n, by ring⟩
        exact mem_span_y_pow_sup_x_pow_of_pow_dvd (ψ n) (seq n).2.2.1
          hpr.1 hz_m hpr.2 hn rfl (seq n).2.2.2.2.1 hdvd
  obtain ⟨E, hEf⟩ := hE0
  exact not_prime_pow_dvd_adicCompletion hf0_prime hEf hm
    ((hord 0).2 ▸ notMem_maximalIdeal_pow_ordMax_succ (hord 0).1) w hw_prime hwm_dvd_f0

end

end AlgebraicGeometry
