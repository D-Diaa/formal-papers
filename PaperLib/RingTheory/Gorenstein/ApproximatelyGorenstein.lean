/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Gorenstein.ColonDuality
public import PaperLib.RingTheory.MultiplicativeIdeal.PruferRing

import PaperLib.RingTheory.Depth.Gorenstein
import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein
import PaperLib.RingTheory.Polynomial.GaussianContent

/-!
# Approximately Gorenstein Rings and Heinzer–Huneke's Theorem on Gaussian Polynomials

This module develops the theory of approximately Gorenstein local rings (Hochster, 1977) and
proves Heinzer–Huneke's theorem (1997, Theorem 1.5 and Remark 1.6) characterizing when Gaussian
polynomials have principal or locally principal content ideals. All results are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.IsLocalRing.IsApproximatelyGorenstein`: a Noetherian local ring `(R, 𝔪)` admitting for
  every `n > 0` an ideal `I ≤ 𝔪 ^ n` such that `R ⧸ I` is Iwanaga–Gorenstein.
- `PaperLib.Ring.IsLocallyApproximatelyGorenstein`: a commutative ring `R` whose localizations at
  all maximal ideals are approximately Gorenstein.

## Main results

- `PaperLib.IsLocalRing.isGorensteinArtin_iff_infIrred_bot`: over an Artinian local ring `R`,
  `IsLocalRing.IsGorensteinArtin R ↔ InfIrred (⊥ : Ideal R)`.
- `PaperLib.Polynomial.IsGaussian.isPrincipal_contentIdeal_of_isGorensteinArtin`,
  `PaperLib.Polynomial.forall_isGaussian_isPrincipal_contentIdeal_iff_isGorensteinArtin`,
  `PaperLib.Polynomial.forall_isGaussian_isPrincipal_contentIdeal_iff_infIrred_bot`:
  Heinzer–Huneke Theorem 1.5 and Remark 1.6 over Artinian local rings.
- `PaperLib.IsLocalRing.isApproximatelyGorenstein_iff`,
  `PaperLib.IsLocalRing.isApproximatelyGorenstein_of_isIwanagaGorenstein`,
  `PaperLib.IsLocalRing.isApproximatelyGorenstein_iff_exists_isGorensteinArtin`:
  equivalence with Artinian Gorenstein quotients modulo ideals `I ≤ maximalIdeal R ^ n`.
- `PaperLib.IsLocalRing.isPrincipal_contentIdeal_of_forall_pow_quotient`,
  `PaperLib.Polynomial.IsGaussian.isPrincipal_contentIdeal_of_isApproximatelyGorenstein`:
  Krull–Nakayama approximation criterion and local Heinzer–Huneke Theorem 1.5.
- Global Heinzer–Huneke equivalence for locally approximately Gorenstein rings
  (`PaperLib.Ring.isLocallyApproximatelyGorenstein_iff`,
  `PaperLib.Ring.isLocallyApproximatelyGorenstein_of_isIwanagaGorenstein`,
  `isLocallyPrincipal_contentIdeal_of_isLocallyApproximatelyGorenstein`, and
  `isGaussian_iff_isLocallyPrincipal_of_isLocallyApproximatelyGorenstein` in
  `PaperLib.Polynomial`).
- `PaperLib.ZMod.isApproximatelyGorenstein_four`,
  `PaperLib.TrivSqZeroExt.not_isGorensteinArtin_and_exists_isGaussian_not_isPrincipal_prod_self`:
  concrete approximately Gorenstein and non-Gorenstein Artinian local examples.

## References

- W. Heinzer and C. Huneke, *Gaussian polynomials and content ideals*, Proc. Amer. Math. Soc.
  **125** (1997), 739–745, doi:10.1090/s0002-9939-97-03921-x.
- M. Hochster, *Cyclic purity versus purity in excellent Noetherian rings*, Trans. Amer. Math. Soc.
  **231** (1977), 463–488, doi:10.1090/s0002-9947-1977-0463152-5.
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  doi:10.1017/cbo9781139171762.
- W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, Cambridge Studies in Advanced Mathematics **39**,
  Cambridge University Press, 1998, doi:10.1017/cbo9780511608681.
-/

public section

universe u

open Polynomial
open _root_.IsLocalRing

namespace PaperLib

/-! ### Zero-ideal irreducibility in Artinian local rings -/

namespace IsLocalRing

section InfIrredBot

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]

private theorem exists_inf_eq_bot_pair_in_socle
    (hnot : ¬ IsSimpleModule R ((maximalIdeal R).socle R)) :
    ∃ x y : R, x ∈ (maximalIdeal R).socle R ∧ y ∈ (maximalIdeal R).socle R ∧
      Ideal.span ({x} : Set R) ≠ ⊥ ∧ Ideal.span ({y} : Set R) ≠ ⊥ ∧
      Ideal.span ({x} : Set R) ⊓ Ideal.span ({y} : Set R) = ⊥ := by
  let S := (maximalIdeal R).socle R
  have hS_ne : S ≠ ⊥ := fun hb ↦
    absurd (Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing.mp hb) (not_subsingleton (α := R))
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
  let Ix : Ideal R := Ideal.span ({x} : Set R)
  have hIx_ne : Ix ≠ S := fun hEq ↦ hnot <| by
    have hnt : Nontrivial (Submodule R S) :=
      ⟨⟨⊥, ⊤, fun h ↦ hS_ne <| eq_bot_iff.mpr fun a ha ↦ by
        rw [Ideal.mem_bot]
        have h0 : (⟨a, ha⟩ : S) ∈ (⊥ : Submodule R S) := h ▸ Submodule.mem_top
        exact congrArg Subtype.val ((Submodule.mem_bot R).mp h0)⟩⟩
    have hSimpleOrder : IsSimpleOrder (Submodule R S) :=
      @IsSimpleOrder.mk (Submodule R S) _ _ hnt fun N ↦ by
        by_cases hN : N = ⊥
        · exact Or.inl hN
        · right; rw [eq_top_iff]
          obtain ⟨z, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hEq.symm ▸ z.2 : (z : R) ∈ Ix)
          have hru : IsUnit r := by_contra fun hnu ↦ hz0.2 <| Subtype.ext <| hr.symm.trans <| by
            simpa [smul_eq_mul] using
              Ideal.mem_socle_iff.mp hxS r ((mem_maximalIdeal r).mpr hnu)
          obtain ⟨u, rfl⟩ := hru
          have hx_eq : (u⁻¹ : Rˣ) • z = ⟨x, hxS⟩ := Subtype.ext <| by
            change ((u⁻¹ : Rˣ) : R) * (z : R) = x
            rw [← hr, ← mul_assoc, Units.inv_mul, one_mul]
          have hxN : (⟨x, hxS⟩ : S) ∈ N := hx_eq ▸ N.smul_mem (u⁻¹ : Rˣ) hz0.1
          rintro ⟨w, hwS⟩ _
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hEq.symm ▸ hwS)
          have hcw : c • (⟨x, hxS⟩ : S) = ⟨w, hwS⟩ := Subtype.ext hc
          exact hcw ▸ N.smul_mem c hxN
    exact @IsSimpleModule.mk _ _ _ _ _ hSimpleOrder
  obtain ⟨y, hyS, hyIx⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem S).mpr hxS) hIx_ne)
  have hy0 : y ≠ 0 := fun h ↦ hyIx (h ▸ Ix.zero_mem)
  refine ⟨x, y, hxS, hyS, fun h ↦ hx0 (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self x)),
    fun h ↦ hy0 (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self y)),
    eq_bot_iff.mpr fun z hz ↦ ?_⟩
  rw [Ideal.mem_bot]
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz.1
  by_cases ha : a ∈ maximalIdeal R
  · simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hxS a ha
  · obtain ⟨u, rfl⟩ := notMem_maximalIdeal.mp ha
    have hxIy : x ∈ Ideal.span ({y} : Set R) := by
      have hm := (Ideal.span ({y} : Set R)).mul_mem_left (u⁻¹ : Rˣ) hz.2
      change ((u⁻¹ : Rˣ) : R) * ((u : R) * x) ∈ Ideal.span ({y} : Set R) at hm
      simpa [← mul_assoc] using hm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hxIy
    have hbu : IsUnit b := by_contra fun hnu ↦ hx0 <| hb.symm.trans <| by
      simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hyS b ((mem_maximalIdeal b).mpr hnu)
    obtain ⟨v, rfl⟩ := hbu
    have heq : ((v⁻¹ : Rˣ) : R) * x = y := by rw [← hb, ← mul_assoc, Units.inv_mul, one_mul]
    exact (hyIx (heq ▸ Ix.mul_mem_left ((v⁻¹ : Rˣ) : R) (Ideal.mem_span_singleton_self x))).elim

/-- An Artinian local ring `R` is Gorenstein Artinian if and only if `(⊥ : Ideal R)` is
meet-irreducible (`InfIrred (⊥ : Ideal R)`). -/
theorem isGorensteinArtin_iff_infIrred_bot :
    IsGorensteinArtin R ↔ InfIrred (⊥ : Ideal R) := by
  constructor
  · intro hG
    have _ : IsSimpleModule R ((maximalIdeal R).socle R) :=
      (isGorensteinArtin_iff_isSimpleModule_socle R).mp hG
    refine ⟨bot_ne_top.lt_top.not_isMax, fun {I₁ I₂} hinf ↦ ?_⟩
    by_contra hboth; push Not at hboth
    have mkK : ∀ I : Ideal R, I ≠ ⊥ → Submodule.comap ((maximalIdeal R).socle R).subtype I = ⊤ :=
      fun I hI ↦ (eq_bot_or_eq_top _).resolve_left fun hb ↦
        Submodule.inf_socle_maximalIdeal_ne_bot hI <| eq_bot_iff.mpr fun z hz ↦ by
          rw [Ideal.mem_bot]
          have h0 : (⟨z, hz.2⟩ : (maximalIdeal R).socle R) ∈ (⊥ : Submodule R _) :=
            hb ▸ (hz.1 : (⟨z, hz.2⟩ : (maximalIdeal R).socle R) ∈ _)
          exact congrArg Subtype.val ((Submodule.mem_bot R).mp h0)
    have hS_le : (maximalIdeal R).socle R ≤ I₁ ⊓ I₂ := fun z hz ↦
      ⟨by change (⟨z, hz⟩ : (maximalIdeal R).socle R) ∈
            Submodule.comap ((maximalIdeal R).socle R).subtype I₁
          rw [mkK I₁ hboth.1]; exact Submodule.mem_top,
       by change (⟨z, hz⟩ : (maximalIdeal R).socle R) ∈
            Submodule.comap ((maximalIdeal R).socle R).subtype I₂
          rw [mkK I₂ hboth.2]; exact Submodule.mem_top⟩
    rw [hinf, le_bot_iff] at hS_le
    exact absurd (Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing.mp hS_le)
      (not_subsingleton (α := R))
  · intro hinf; by_contra hnot
    rw [isGorensteinArtin_iff_isSimpleModule_socle] at hnot
    obtain ⟨x, y, _, _, hx_ne, hy_ne, hxy_bot⟩ := exists_inf_eq_bot_pair_in_socle hnot
    exact (hinf.2 hxy_bot).elim hx_ne hy_ne

end InfIrredBot

end IsLocalRing

/-! ### Heinzer–Huneke Theorem 1.5 and Remark 1.6 over Artinian local rings -/

section ArtinianHeinzerHuneke

open IsLocalRing

private theorem not_isPrincipal_span_pair_in_socle
    {R : Type u} [CommRing R] [IsLocalRing R]
    {x y : R} (hxS : x ∈ (maximalIdeal R).socle R) (hyS : y ∈ (maximalIdeal R).socle R)
    (hx_ne : Ideal.span ({x} : Set R) ≠ ⊥) (hy_ne : Ideal.span ({y} : Set R) ≠ ⊥)
    (hxy : Ideal.span ({x} : Set R) ⊓ Ideal.span ({y} : Set R) = ⊥) :
    ¬ (Ideal.span ({x, y} : Set R)).IsPrincipal := by
  rintro ⟨⟨z, hz⟩⟩
  have hx0 : x ≠ 0 := fun h ↦ hx_ne (by simp [h])
  have hy0 : y ≠ 0 := fun h ↦ hy_ne (by simp [h])
  have hzeq : Ideal.span ({x, y} : Set R) = Ideal.span ({z} : Set R) := hz
  have hzS : z ∈ (maximalIdeal R).socle R :=
    (Ideal.span_le.mpr fun w hw ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> assumption) (hzeq ▸ Ideal.mem_span_singleton_self z)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hzeq ▸ Ideal.subset_span (by simp) : x ∈ _)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hzeq ▸ Ideal.subset_span (by simp) : y ∈ _)
  have hau : IsUnit a := by_contra fun hnu ↦ hx0 <| ha.symm.trans <| by
    simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hzS a ((mem_maximalIdeal a).mpr hnu)
  have hbu : IsUnit b := by_contra fun hnu ↦ hy0 <| hb.symm.trans <| by
    simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hzS b ((mem_maximalIdeal b).mpr hnu)
  obtain ⟨u, rfl⟩ := hau; obtain ⟨v, rfl⟩ := hbu
  have hz0 : z ∈ Ideal.span ({x} : Set R) ⊓ Ideal.span ({y} : Set R) :=
    ⟨Ideal.mem_span_singleton'.mpr ⟨(u⁻¹ : Rˣ), by rw [← ha, ← mul_assoc, Units.inv_mul, one_mul]⟩,
     Ideal.mem_span_singleton'.mpr ⟨(v⁻¹ : Rˣ), by rw [← hb, ← mul_assoc, Units.inv_mul, one_mul]⟩⟩
  rw [hxy, Ideal.mem_bot] at hz0; rw [hz0, mul_zero] at ha; exact hx0 ha.symm

private theorem isGaussian_C_add_C_mul_X_of_mem_socle
    {R : Type u} [CommRing R] [IsLocalRing R]
    {x y : R} (hxS : x ∈ (maximalIdeal R).socle R) (hyS : y ∈ (maximalIdeal R).socle R) :
    (C x + C y * X).IsGaussian := by
  classical
  rw [Polynomial.isGaussian_iff_mul_contentIdeal_le]
  intro g
  by_cases hg : g.contentIdeal = ⊤
  · rw [hg, Ideal.mul_top, Polynomial.contentIdeal_C_add_C_mul_X, Ideal.span_le]
    have hne : ∃ n : ℕ, g.coeff n ∉ maximalIdeal R := by_contra fun h ↦ by
      push Not at h
      have hle : g.contentIdeal ≤ maximalIdeal R := by
        rw [Polynomial.contentIdeal_def, Ideal.span_le]
        rintro c hc; obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp (Finset.mem_coe.mp hc)
        exact h n
      exact Ideal.IsMaximal.ne_top inferInstance (top_le_iff.mp (hg ▸ hle))
    let S := (Finset.range (g.natDegree + 1)).filter (fun n ↦ g.coeff n ∉ maximalIdeal R)
    have hSne : S.Nonempty := by
      obtain ⟨n, hn⟩ := hne
      have hle : n ≤ g.natDegree := by_contra fun hgt ↦
        hn ((Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hgt)).symm ▸
          (maximalIdeal R).zero_mem)
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hn⟩⟩
    let n₀ := S.min' hSne; let n₁ := S.max' hSne
    obtain ⟨u₀, hu₀⟩ := notMem_maximalIdeal.mp (Finset.mem_filter.mp (S.min'_mem hSne)).2
    obtain ⟨u₁, hu₁⟩ := notMem_maximalIdeal.mp (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hx_mem : x ∈ ((C x + C y * X) * g).contentIdeal := by
      have hc := ((C x + C y * X) * g).coeff_mem_contentIdeal n₀
      have hcalc : ((C x + C y * X) * g).coeff n₀ = x * g.coeff n₀ := by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc]
        cases hn₀ : n₀ with
        | zero => simp
        | succ k =>
          have hlt : n₀ < g.natDegree + 1 :=
            Finset.mem_range.mp (Finset.mem_filter.mp (S.min'_mem hSne)).1
          have hk_mem : g.coeff k ∈ maximalIdeal R := by_contra fun hkn ↦ by
            have := S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkn⟩)
            omega
          have hyk : y * g.coeff k = 0 := by
            rw [mul_comm]; simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hyS (g.coeff k) hk_mem
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hyk, add_zero]
      rw [hcalc, ← hu₀] at hc
      have hm := (((C x + C y * X) * g).contentIdeal).mul_mem_left ((u₀⁻¹ : Rˣ) : R) hc
      simpa [← mul_assoc] using hm
    have hy_mem : y ∈ ((C x + C y * X) * g).contentIdeal := by
      have hc := ((C x + C y * X) * g).coeff_mem_contentIdeal (n₁ + 1)
      have hcalc : ((C x + C y * X) * g).coeff (n₁ + 1) = y * g.coeff n₁ := by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        have hn₁m : g.coeff (n₁ + 1) ∈ maximalIdeal R := by
          by_cases hlt : n₁ + 1 < g.natDegree + 1
          · by_contra hnm
            have := S.le_max' (n₁ + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hnm⟩)
            omega
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            exact (maximalIdeal R).zero_mem
        have hxn : x * g.coeff (n₁ + 1) = 0 := by
          rw [mul_comm]
          simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hxS (g.coeff (n₁ + 1)) hn₁m
        rw [hxn, zero_add]
      rw [hcalc, ← hu₁] at hc
      have hm := (((C x + C y * X) * g).contentIdeal).mul_mem_left ((u₁⁻¹ : Rˣ) : R) hc
      simpa [← mul_assoc] using hm
    rintro z hz; rcases hz with rfl | rfl <;> assumption
  · have hmul : (C x + C y * X).contentIdeal * g.contentIdeal = ⊥ := by
      rw [Polynomial.contentIdeal_C_add_C_mul_X, eq_bot_iff, Ideal.mul_le]
      intro a ha b hb; rw [Ideal.mem_bot]
      have haS : a ∈ (maximalIdeal R).socle R :=
        (Ideal.span_le.mpr fun w hw ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl <;> assumption) ha
      rw [mul_comm]; simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp haS b (le_maximalIdeal hg hb)
    rw [hmul]; exact bot_le

private noncomputable def artinianSocleEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    (_hS_simple : IsSimpleModule R (Submodule.torsionBySet R R (maximalIdeal R)))
    {σ : R} (hσS : σ ∈ Submodule.torsionBySet R R (maximalIdeal R)) (hσ0 : σ ≠ 0) :
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
    (R ⧸ maximalIdeal R) ≃ₗ[R ⧸ maximalIdeal R] Submodule.torsionBySet R R (maximalIdeal R) :=
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  let M := maximalIdeal R; let K := R ⧸ M; let S := Submodule.torsionBySet R R M
  let σSub : S := ⟨σ, hσS⟩
  have hσSub0 : σSub ≠ 0 := fun h ↦ hσ0 (congrArg Subtype.val h)
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton K S σSub)
    ⟨fun c₁ c₂ h ↦ sub_eq_zero.mp <| by_contra fun hne ↦ ((smul_eq_zero.mp (by
      simpa [LinearMap.toSpanSingleton_apply, sub_smul] using sub_eq_zero.mpr h))).elim
      hne hσSub0,
    fun s ↦ by
      have hsp : Submodule.span R ({σSub} : Set S) = ⊤ := (eq_bot_or_eq_top _).resolve_left
        fun hb ↦ hσSub0 ((Submodule.mem_bot R).mp (hb ▸ Submodule.subset_span (by simp)))
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hsp ▸ Submodule.mem_top : s ∈ _)
      exact ⟨Ideal.Quotient.mk M r, hr⟩⟩

private theorem artinian_two_le_finrank_of_not_isPrincipal
    {R : Type u} [CommRing R] [IsLocalRing R] {I : Ideal R} (hI_fg : I.FG)
    (hnot : ¬ I.IsPrincipal) :
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
    2 ≤ Module.finrank (R ⧸ maximalIdeal R) (↥I ⧸ (maximalIdeal R • (⊤ : Submodule R I))) := by
  classical
  intro _
  let M := maximalIdeal R; let K := R ⧸ M; let MI : Submodule R I := M • (⊤ : Submodule R I)
  let Q := ↥I ⧸ MI
  have _ : Module.Finite R I := Module.Finite.of_fg hI_fg
  have _ : Module.Finite R Q := Module.Finite.quotient R MI
  have _ : Module.Finite K Q := Module.Finite.of_restrictScalars_finite R K Q
  by_contra hlt
  have hle : Module.finrank K Q ≤ 1 := by dsimp only [K, Q, M, MI] at hlt ⊢; omega
  have hex : ∃ x₀ : R, ∃ hx₀ : x₀ ∈ I,
      Submodule.span K ({Submodule.Quotient.mk (⟨x₀, hx₀⟩ : I)} : Set Q) = ⊤ := by
    by_cases hnt : Nontrivial Q
    · obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
      obtain ⟨⟨x₀, hx₀⟩, rfl⟩ := Submodule.Quotient.mk_surjective (p := MI) q₀
      have hlin := finrank_span_singleton (K := K) hq₀
      have hpos : 0 < Module.finrank K Q := Module.finrank_pos
      dsimp only [K, Q, M, MI] at hlin hpos hle ⊢
      exact ⟨x₀, hx₀, Submodule.eq_top_of_finrank_eq (by omega)⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨0, I.zero_mem, eq_top_iff.mpr fun q _ ↦ ?_⟩
      rw [Subsingleton.elim q 0]; exact zero_mem _
  obtain ⟨x₀, hx₀, hspan_top⟩ := hex
  have hI_le : (I : Submodule R R) ≤ Ideal.span ({x₀} : Set R) ⊔ M • (I : Submodule R R) :=
    fun y hyI ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_top ▸ Submodule.mem_top :
        (Submodule.Quotient.mk ⟨y, hyI⟩ : Q) ∈ _)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [Module.Quotient.mk_smul_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_eq_zero] at hc
      have hm : ((r • (⟨x₀, hx₀⟩ : I) - ⟨y, hyI⟩ : I) : R) ∈ Submodule.map I.subtype MI :=
        ⟨_, hc, rfl⟩
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hm
      rw [show y = r * x₀ - (r * x₀ - y) by ring]
      exact sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩))
        (Ideal.mem_sup_right hm)
  exact hnot ⟨⟨x₀, le_antisymm
    (Submodule.le_of_le_smul_of_le_jacobson hI_fg
      (ringJacobson_eq_maximalIdeal (R := R)).ge hI_le)
    ((Ideal.span_singleton_le_iff_mem I).mpr hx₀)⟩⟩

private theorem artinian_mul_mem_torsionBySet {R : Type u} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (w : (⊥ : Ideal R).colon (maximalIdeal R * I : Ideal R)) (x : I) :
    x.1 * w.1 ∈ Submodule.torsionBySet R R (maximalIdeal R) := by
  rw [Submodule.mem_torsionBySet_iff]; rintro ⟨m, hm⟩
  have hw := (Submodule.mem_colon.mp w.2) (m * x.1) (Ideal.mul_mem_mul hm x.2)
  rw [Submodule.mem_bot, smul_eq_mul] at hw
  change m * (x.1 * w.1) = 0; calc m * (x.1 * w.1) = w.1 * (m * x.1) := by ring
    _ = 0 := hw

private noncomputable def artinianPairFun {R : Type u} [CommRing R] [IsLocalRing R]
    (eS : let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
      (R ⧸ maximalIdeal R) ≃ₗ[R ⧸ maximalIdeal R] Submodule.torsionBySet R R (maximalIdeal R))
    (I : Ideal R) (w : (⊥ : Ideal R).colon (maximalIdeal R * I : Ideal R)) (x : I) :
    R ⧸ maximalIdeal R :=
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  eS.symm ⟨x.1 * w.1, artinian_mul_mem_torsionBySet I w x⟩

private noncomputable def artinianPairQ {R : Type u} [CommRing R] [IsLocalRing R]
    (eS : let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
      (R ⧸ maximalIdeal R) ≃ₗ[R ⧸ maximalIdeal R] Submodule.torsionBySet R R (maximalIdeal R))
    (I : Ideal R) (w : (⊥ : Ideal R).colon (maximalIdeal R * I : Ideal R)) :
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
    Module.Dual (R ⧸ maximalIdeal R) (↥I ⧸ (maximalIdeal R • (⊤ : Submodule R I))) :=
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  let M := maximalIdeal R; let K := R ⧸ M; let MI : Submodule R I := M • (⊤ : Submodule R I)
  let pairR : I →ₗ[R] K :=
    { toFun := artinianPairFun eS I w
      map_add' := fun x₁ x₂ ↦ (map_add eS.symm _ _).symm ▸ congrArg eS.symm
        (Subtype.ext (add_mul x₁.1 x₂.1 w.1))
      map_smul' := fun r x ↦ (map_smul eS.symm (Ideal.Quotient.mk M r) _).symm ▸ congrArg eS.symm
        (Subtype.ext (by
          rw [Submodule.torsionBySet.mk_smul]; change (r * x.1) * w.1 = r * (x.1 * w.1); ring)) }
  have hker : MI ≤ LinearMap.ker pairR := fun x hx ↦ by
    have hxm : (x : R) ∈ M * I := by
      have hm : (x : R) ∈ Submodule.map I.subtype MI := ⟨x, hx, rfl⟩
      rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul] at hm
    have hw := (Submodule.mem_colon.mp w.2) x.1 hxm
    rw [Submodule.mem_bot, smul_eq_mul, mul_comm] at hw; change eS.symm ⟨x.1 * w.1, _⟩ = 0
    rw [show (⟨x.1 * w.1, artinian_mul_mem_torsionBySet I w x⟩ :
      Submodule.torsionBySet R R M) = 0 from Subtype.ext hw, map_zero]
  { toFun := Submodule.liftQ MI pairR hker
    map_add' := fun q₁ q₂ ↦ map_add (Submodule.liftQ MI pairR hker) q₁ q₂
    map_smul' := fun c q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      induction q using Submodule.Quotient.induction_on with
      | H x => rw [Module.Quotient.mk_smul_mk, Submodule.liftQ_apply, Submodule.liftQ_apply,
          RingHom.id_apply]; exact pairR.map_smul r x }

private theorem artinian_exists_socle_pairing {R : Type u} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [hGA : IsGorensteinArtin R] (I : Ideal R) :
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
    let M := maximalIdeal R; let K := R ⧸ M; let Q := ↥I ⧸ (M • (⊤ : Submodule R I))
    ∃ (eS : K ≃ₗ[K] Submodule.torsionBySet R R M),
      ∀ (ψ : Module.Dual K Q), ∃ w ∈ (⊥ : Ideal R).colon (M * I : Ideal R),
        ∀ (x : R) (hx : x ∈ I), x * w = (eS (ψ (Submodule.Quotient.mk ⟨x, hx⟩)) : R) := by
  intro _ M K Q
  have _ : IsNoetherianRing R := inferInstance
  have _ : Module.Finite R I := Module.Finite.of_fg (IsNoetherian.noetherian I)
  have _ : Module.Finite R Q := Module.Finite.quotient R _
  have _ : Module.Finite K Q := Module.Finite.of_restrictScalars_finite R K Q
  have hS_eq : TauCeti.socle R R = Submodule.torsionBySet R R M :=
    TauCeti.socle_eq_torsionBySet_maximalIdeal R R
  have hS_simple : IsSimpleModule R (Submodule.torsionBySet R R M) := by
    have h1 := (isGorensteinArtin_iff_isSimpleModule_tauCetiSocle R).mp hGA; rwa [← hS_eq]
  have hS_ne : Submodule.torsionBySet R R M ≠ ⊥ := fun hb ↦
    absurd (Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing.mp
      ((socle_maximalIdeal_eq_socle R R).trans (hS_eq.trans hb))) (not_subsingleton (α := R))
  obtain ⟨σ, hσS, hσ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
  let eS := artinianSocleEquiv hS_simple hσS hσ0
  refine ⟨eS, ?_⟩
  let Φ : Subspace K (Module.Dual K Q) := Submodule.span K (Set.range (artinianPairQ eS I))
  have hcoann : Φ.dualCoannihilator = ⊥ := eq_bot_iff.mpr fun q hq ↦ by
    rw [Submodule.mem_bot]
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.Quotient.mk_eq_zero]
      have hxW : x.1 ∈ (⊥ : Ideal R).colon ((⊥ : Ideal R).colon (M * I : Ideal R)) := by
        rw [Submodule.mem_colon]; intro w hw; rw [Submodule.mem_bot, smul_eq_mul]
        have hpw := (Submodule.mem_dualCoannihilator (Submodule.Quotient.mk x)).mp hq
          (artinianPairQ eS I ⟨w, hw⟩) (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
        simpa [mul_comm] using congrArg (fun z : Submodule.torsionBySet R R M ↦ (z : R))
          (eS.symm.injective ((hpw : artinianPairFun eS I ⟨w, hw⟩ x = 0).trans
            (map_zero eS.symm).symm))
      rw [hGA.bot_colon_bot_colon_eq_self (M * I)] at hxW
      have hx_sub : x.1 ∈ Submodule.map I.subtype (M • (⊤ : Submodule R I)) := by
        rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul]
      obtain ⟨y, hyMI, hyx⟩ := hx_sub; exact (Subtype.ext hyx) ▸ hyMI
  have hfin := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  rw [hcoann, finrank_bot, add_zero] at hfin
  have hΦ_top : Φ = ⊤ := Submodule.eq_top_of_finrank_eq (hfin.trans Subspace.dual_finrank_eq.symm)
  intro ψ
  have hψ_range : ψ ∈ Set.range (artinianPairQ eS I) := by
    refine Submodule.span_induction (p := fun f _ ↦ f ∈ Set.range (artinianPairQ eS I))
      (fun _ h ↦ h) ⟨0, ?_⟩ ?_ ?_ (hΦ_top ▸ Submodule.mem_top)
    · apply LinearMap.ext; intro q; induction q using Submodule.Quotient.induction_on with
      | H x =>
        change eS.symm ⟨x.1 * 0, _⟩ = 0
        rw [show (⟨x.1 * 0, _⟩ : Submodule.torsionBySet R R M) = 0
          from Subtype.ext (mul_zero x.1), map_zero]
    · rintro _ _ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
      refine ⟨w₁ + w₂, LinearMap.ext fun q ↦ ?_⟩
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        change eS.symm ⟨x.1 * (w₁.1 + w₂.1), _⟩ =
          eS.symm ⟨x.1 * w₁.1, _⟩ + eS.symm ⟨x.1 * w₂.1, _⟩
        rw [← map_add]; exact congrArg eS.symm (Subtype.ext (mul_add x.1 w₁.1 w₂.1))
    · rintro c _ _ ⟨w, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨r • w, LinearMap.ext fun q ↦ ?_⟩
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        change eS.symm ⟨x.1 * (r * w.1), _⟩ = Ideal.Quotient.mk M r • eS.symm ⟨x.1 * w.1, _⟩
        rw [← map_smul]; refine congrArg eS.symm (Subtype.ext ?_)
        rw [Submodule.torsionBySet.mk_smul]; change x.1 * (r * w.1) = r * (x.1 * w.1); ring
  obtain ⟨w, hw⟩ := hψ_range
  refine ⟨w.1, w.2, fun x hx ↦ ?_⟩
  have hval := DFunLike.congr_fun hw (Submodule.Quotient.mk ⟨x, hx⟩)
  change artinianPairFun eS I w ⟨x, hx⟩ = ψ (Submodule.Quotient.mk ⟨x, hx⟩) at hval
  simpa [artinianPairFun, eS.apply_symm_apply] using congrArg (fun c : K ↦ (eS c : R)) hval

private lemma contentIdeal_eq_span_range_coeff {R : Type u} [CommSemiring R] (f : R[X]) :
    f.contentIdeal = Ideal.span (Set.range fun i : Fin (f.natDegree + 1) ↦ f.coeff i) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ f.coeff_mem_contentIdeal i)
  rw [Polynomial.contentIdeal_def, Ideal.span_le]
  rintro c hc
  obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp (Finset.mem_coe.mp hc)
  by_cases hn : n < f.natDegree + 1
  · exact Ideal.subset_span ⟨⟨n, hn⟩, rfl⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Ideal.zero_mem _

/-- **Heinzer–Huneke (1997), Theorem 1.5 (Artinian Gorenstein case)**: over an Artinian Gorenstein
local ring `R`, the content ideal of every Gaussian polynomial `f : R[X]` is principal. -/
theorem Polynomial.IsGaussian.isPrincipal_contentIdeal_of_isGorensteinArtin
    {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    [hGA : IsGorensteinArtin R] {f : R[X]} (hf : f.IsGaussian) :
    f.contentIdeal.IsPrincipal := by
  classical
  by_contra hnot_prin
  let I : Ideal R := f.contentIdeal
  let M : Ideal R := maximalIdeal R
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  let K := R ⧸ M
  let MI : Submodule R I := M • (⊤ : Submodule R I)
  let Q := ↥I ⧸ MI
  have _ : Module.Finite R I := Module.Finite.of_fg f.contentIdeal_FG
  have _ : Module.Finite R Q := Module.Finite.quotient R MI
  have _ : Module.Finite K Q := Module.Finite.of_restrictScalars_finite R K Q
  -- Step 1: `dim_K (I / M I) ≥ 2`, so `Dual K Q` contains two linearly independent functionals.
  have htwo_le : 2 ≤ Module.finrank K Q :=
    artinian_two_le_finrank_of_not_isPrincipal f.contentIdeal_FG hnot_prin
  obtain ⟨eS, hpair⟩ := artinian_exists_socle_pairing I
  have hdual_dim : 2 ≤ Module.finrank K (Module.Dual K Q) := by
    rw [Subspace.dual_finrank_eq]; exact htwo_le
  have _ : Nontrivial (Module.Dual K Q) := by_contra fun hs ↦ by
    rw [not_nontrivial_iff_subsingleton] at hs
    have : Module.finrank K (Module.Dual K Q) = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨ψ₁, hψ₁⟩ := exists_ne (0 : Module.Dual K Q)
  have hspan_lt : Submodule.span K ({ψ₁} : Set (Module.Dual K Q)) < ⊤ :=
    lt_of_le_of_ne le_top fun htop ↦ by
      have h1 := finrank_span_singleton (K := K) hψ₁
      have htop' : Module.finrank K (Submodule.span K ({ψ₁} : Set (Module.Dual K Q))) =
          Module.finrank K (Module.Dual K Q) := by rw [htop, finrank_top]
      omega
  obtain ⟨ψ₂, _, hψ₂_not⟩ := IsConcreteLE.exists_of_lt hspan_lt
  -- Step 2: The residue classes `v j` of `f`'s coefficients span `Q`, giving `p₁, p₂ ∈ K[X]`.
  let d := f.natDegree
  let v : ℕ → Q := fun j ↦ Submodule.Quotient.mk ⟨f.coeff j, f.coeff_mem_contentIdeal j⟩
  have hv_span : Submodule.span K (Set.range fun j : Fin (d + 1) ↦ v j) = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        have hI_le : (I : Ideal R) ≤ Ideal.span (Set.range fun j : Fin (d + 1) ↦ f.coeff j) :=
          (contentIdeal_eq_span_range_coeff f).le
        have hsub : ∀ y ∈ Ideal.span (Set.range fun j : Fin (d + 1) ↦ f.coeff j),
            ∃ z ∈ Submodule.span R (Set.range fun j : Fin (d + 1) ↦
              (⟨f.coeff j, f.coeff_mem_contentIdeal j⟩ : I)), z.1 = y := fun y hy ↦ by
          refine Submodule.span_induction ?_ ⟨0, zero_mem _, rfl⟩ ?_ ?_ hy
          · rintro _ ⟨j, rfl⟩
            exact ⟨⟨f.coeff j, f.coeff_mem_contentIdeal j⟩, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
          · rintro _ _ _ _ ⟨za, hza, rfl⟩ ⟨zb, hzb, rfl⟩
            exact ⟨za + zb, add_mem hza hzb, rfl⟩
          · rintro c _ _ ⟨za, hza, rfl⟩
            exact ⟨c • za, Submodule.smul_mem _ c hza, rfl⟩
        obtain ⟨z, hz_span, hzx⟩ := hsub x.1 (hI_le x.2)
        rw [← Subtype.ext hzx]
        refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ Submodule.subset_span ⟨j, rfl⟩)
          (zero_mem _) (fun _ _ _ _ ha hb ↦ by rw [Submodule.Quotient.mk_add]; exact add_mem ha hb)
          (fun r a _ ha ↦ by
            rw [← Module.Quotient.mk_smul_mk I M r a]; exact Submodule.smul_mem _ _ ha)
          hz_span
  let p₁ : K[X] := ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (ψ₁ (v j))
  let p₂ : K[X] := ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (ψ₂ (v j))
  have hp_ne : ∀ ψ : Module.Dual K Q, ψ ≠ 0 → ∃ j ∈ Finset.range (d + 1), ψ (v j) ≠ 0 :=
    fun ψ hψ ↦ by_contra fun h ↦ hψ <| LinearMap.ext fun q ↦ by
      push Not at h
      exact Submodule.span_induction (p := fun q _ ↦ ψ q = 0)
        (by rintro _ ⟨j, rfl⟩; exact h j (Finset.mem_range.mpr j.2)) (map_zero ψ)
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) (hv_span ▸ Submodule.mem_top)
  have hp₁_ne : p₁ ≠ 0 := by
    obtain ⟨j, hj, hj0⟩ := hp_ne ψ₁ hψ₁
    exact fun h0 ↦ hj0 (by
      simpa [p₁, Finsupp.single_apply, hj] using congrArg (·.coeff j) h0)
  obtain ⟨l₀, hl₀_mem, hl₀_ne⟩ : ∃ l ∈ Finset.range (d + 1), p₁.coeff l ≠ 0 := by_contra fun h ↦ by
    push Not at h
    exact hp₁_ne (by
      ext l; by_cases hl : l ∈ Finset.range (d + 1)
      · simpa using h l hl
      · simp [p₁, Finsupp.single_apply, hl])
  -- Step 3: Lift `η l := p₂.coeff l • ψ₁ - p₁.coeff l • ψ₂` to `g ∈ R[X]` with `f * g = 0`
  -- while `f.coeff j₀ * g.coeff l₀ ≠ 0`, contradicting Gaussianity of `f`.
  let η : ℕ → Module.Dual K Q := fun l ↦ p₂.coeff l • ψ₁ - p₁.coeff l • ψ₂
  choose pickW _ hpickW using fun l ↦ hpair (η l)
  have hT_coeff : ∀ l j : ℕ, f.coeff j * pickW l = (eS (η l (v j)) : R) :=
    fun l j ↦ hpickW l (f.coeff j) (f.coeff_mem_contentIdeal j)
  let g : R[X] := ∑ l ∈ Finset.range (d + 1), Polynomial.monomial l (pickW l)
  have hfg_zero : f * g = 0 := by
    ext r
    rw [Polynomial.coeff_zero, Polynomial.coeff_mul]
    have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal r, f.coeff x.1 * g.coeff x.2 =
        (eS (p₂.coeff x.2 * ψ₁ (v x.1) - p₁.coeff x.2 * ψ₂ (v x.1)) : R) := fun ⟨j, l⟩ _ ↦ by
      by_cases hl : l ∈ Finset.range (d + 1)
      · rw [show g.coeff l = pickW l by simp [g, Finsupp.single_apply, hl],
          hT_coeff l j]; rfl
      · simp [g, p₁, p₂, Finsupp.single_apply, hl]
    rw [Finset.sum_congr rfl hterm, show (∑ x ∈ Finset.HasAntidiagonal.antidiagonal r,
        (eS (p₂.coeff x.2 * ψ₁ (v x.1) - p₁.coeff x.2 * ψ₂ (v x.1)) : R)) =
        (eS (∑ x ∈ Finset.HasAntidiagonal.antidiagonal r,
          (p₂.coeff x.2 * ψ₁ (v x.1) - p₁.coeff x.2 * ψ₂ (v x.1))) : R) by
      rw [map_sum, Submodule.coe_sum]]
    have hsum_zero : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal r,
        (p₂.coeff x.2 * ψ₁ (v x.1) - p₁.coeff x.2 * ψ₂ (v x.1))) = 0 := by
      have hp₁c : ∀ j, p₁.coeff j = if j ∈ Finset.range (d + 1) then ψ₁ (v j) else 0 :=
        fun j ↦ by simp [p₁, Finsupp.single_apply]
      have hp₂c : ∀ j, p₂.coeff j = if j ∈ Finset.range (d + 1) then ψ₂ (v j) else 0 :=
        fun j ↦ by simp [p₂, Finsupp.single_apply]
      have htk : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal r,
          (p₂.coeff x.2 * ψ₁ (v x.1) - p₁.coeff x.2 * ψ₂ (v x.1)) =
            p₁.coeff x.1 * p₂.coeff x.2 - p₂.coeff x.1 * p₁.coeff x.2 := fun ⟨j, l⟩ _ ↦ by
        by_cases hj : j ∈ Finset.range (d + 1)
        · rw [hp₁c j, hp₂c j, ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hj).elim]; ring
        · have hf0 : f.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
            (Nat.lt_of_succ_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)))
          have hv0 : v j = 0 := by
            change Submodule.Quotient.mk (p := MI) ⟨f.coeff j, f.coeff_mem_contentIdeal j⟩ = 0
            rw [show (⟨f.coeff j, f.coeff_mem_contentIdeal j⟩ : I) = 0 from Subtype.ext hf0,
              Submodule.Quotient.mk_zero]
          rw [hv0, map_zero, map_zero, mul_zero, mul_zero, sub_self, hp₁c j, hp₂c j,
            ite_eq_right_iff.mpr fun h ↦ (hj h).elim, ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
            zero_mul, zero_mul, sub_self]
      rw [Finset.sum_congr rfl htk, Finset.sum_sub_distrib, ← Polynomial.coeff_mul p₁ p₂ r,
        ← Polynomial.coeff_mul p₂ p₁ r, mul_comm p₁ p₂, sub_self]
    rw [hsum_zero, map_zero]; rfl
  have hη_ne : η l₀ ≠ 0 := fun h0 ↦ hψ₂_not <| by
    have hlin : p₁.coeff l₀ • ψ₂ = p₂.coeff l₀ • ψ₁ := (sub_eq_zero.mp h0).symm
    have heq : ψ₂ = ((p₁.coeff l₀)⁻¹ * p₂.coeff l₀) • ψ₁ := by
      calc ψ₂ = (1 : K) • ψ₂ := (one_smul K ψ₂).symm
        _ = ((p₁.coeff l₀)⁻¹ * p₁.coeff l₀) • ψ₂ := by rw [inv_mul_cancel₀ hl₀_ne]
        _ = (p₁.coeff l₀)⁻¹ • (p₁.coeff l₀ • ψ₂) := by rw [mul_smul]
        _ = (p₁.coeff l₀)⁻¹ • (p₂.coeff l₀ • ψ₁) := by rw [hlin]
        _ = ((p₁.coeff l₀)⁻¹ * p₂.coeff l₀) • ψ₁ := by rw [← mul_smul]
    exact heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨j₀, _, hj₀_ne⟩ := hp_ne (η l₀) hη_ne
  have hprod_ne : f.coeff j₀ * pickW l₀ ≠ 0 := by
    rw [hT_coeff l₀ j₀]; intro h0
    exact hj₀_ne (eS.injective ((Subtype.ext h0 : eS (η l₀ (v j₀)) = 0).trans (map_zero eS).symm))
  have hmem_mul : f.coeff j₀ * g.coeff l₀ ∈ f.contentIdeal * g.contentIdeal :=
    Submodule.mul_mem_mul (f.coeff_mem_contentIdeal j₀) (g.coeff_mem_contentIdeal l₀)
  rw [← hf.contentIdeal_mul g, hfg_zero, Polynomial.contentIdeal_zero, Ideal.mem_bot] at hmem_mul
  have hgl : g.coeff l₀ = pickW l₀ := by simp [g, Finsupp.single_apply, hl₀_mem]
  exact hprod_ne (hgl ▸ hmem_mul)

/-- **Heinzer–Huneke (1997), Remark 1.6 (Gorenstein Artinian equivalence)**: over an Artinian local
ring `R`, every Gaussian polynomial `f : R[X]` has a principal content ideal if and only if `R` is
Gorenstein Artinian. -/
theorem Polynomial.forall_isGaussian_isPrincipal_contentIdeal_iff_isGorensteinArtin
    {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] :
    (∀ ⦃f : R[X]⦄, f.IsGaussian → f.contentIdeal.IsPrincipal) ↔ IsGorensteinArtin R := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_,
    fun _ _ hf ↦ Polynomial.IsGaussian.isPrincipal_contentIdeal_of_isGorensteinArtin hf⟩
  rw [isGorensteinArtin_iff_isSimpleModule_socle] at hnot
  obtain ⟨x, y, hxS, hyS, hx_ne, hy_ne, hxy_bot⟩ := exists_inf_eq_bot_pair_in_socle hnot
  have hprin := h (isGaussian_C_add_C_mul_X_of_mem_socle hxS hyS)
  rw [Polynomial.contentIdeal_C_add_C_mul_X] at hprin
  exact not_isPrincipal_span_pair_in_socle hxS hyS hx_ne hy_ne hxy_bot hprin

/-- **Heinzer–Huneke (1997), Remark 1.6 (irreducibility equivalence)**: over an Artinian local ring
`R`, every Gaussian polynomial `f : R[X]` has a principal content ideal if and only if
`(⊥ : Ideal R)` is meet-irreducible. -/
theorem Polynomial.forall_isGaussian_isPrincipal_contentIdeal_iff_infIrred_bot
    {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] :
    (∀ ⦃f : R[X]⦄, f.IsGaussian → f.contentIdeal.IsPrincipal) ↔ InfIrred (⊥ : Ideal R) :=
  Polynomial.forall_isGaussian_isPrincipal_contentIdeal_iff_isGorensteinArtin.trans
    isGorensteinArtin_iff_infIrred_bot

end ArtinianHeinzerHuneke

/-! ### Approximately Gorenstein and locally approximately Gorenstein rings (Heinzer–Huneke) -/

section ApproximatelyGorenstein

namespace IsLocalRing

/-- A commutative Noetherian local ring `(R, M)` is *approximately Gorenstein* (Hochster, 1977)
if for every `n > 0` there exists an ideal `I ≤ M ^ n` such that `R ⧸ I` is Iwanaga–Gorenstein. -/
class IsApproximatelyGorenstein (R : Type u) [CommRing R] [IsLocalRing R] : Prop where
  /-- Every approximately Gorenstein local ring is Noetherian. -/
  isNoetherianRing : IsNoetherianRing R
  /-- For every `n > 0`, there exists `I ≤ maximalIdeal R ^ n` with `R ⧸ I` Iwanaga–Gorenstein. -/
  exists_quotient_iwanagaGorenstein :
    ∀ n : ℕ, 0 < n →
      ∃ I : Ideal R, I ≤ maximalIdeal R ^ n ∧ TauCeti.IsIwanagaGorenstein (R ⧸ I)

scoped[PaperLib.IsLocalRing] attribute [instance] IsApproximatelyGorenstein.isNoetherianRing

/-- Equivalence characterization of `PaperLib.IsLocalRing.IsApproximatelyGorenstein`. -/
@[grind =]
theorem isApproximatelyGorenstein_iff {R : Type u} [CommRing R] [IsLocalRing R] :
    IsApproximatelyGorenstein R ↔
      IsNoetherianRing R ∧
        ∀ n : ℕ, 0 < n →
          ∃ I : Ideal R, I ≤ maximalIdeal R ^ n ∧ TauCeti.IsIwanagaGorenstein (R ⧸ I) :=
  ⟨fun h ↦ ⟨h.isNoetherianRing, h.exists_quotient_iwanagaGorenstein⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every Noetherian local Iwanaga–Gorenstein ring is approximately Gorenstein. -/
instance (priority := 100) isApproximatelyGorenstein_of_isIwanagaGorenstein
    (R : Type u) [CommRing R] [IsLocalRing R] [TauCeti.IsIwanagaGorenstein R] :
    IsApproximatelyGorenstein R where
  isNoetherianRing := TauCeti.IsIwanagaGorenstein.isNoetherianRing
  exists_quotient_iwanagaGorenstein _ _ :=
    ⟨⊥, bot_le, (RingEquiv.quotientBot R).symm.isIwanagaGorenstein⟩

private theorem lift_quotient_isGorensteinArtin_ideal {R : Type u} [CommRing R] [IsLocalRing R]
    (I : Ideal R) [IsLocalRing (R ⧸ I)] {n : ℕ} (hI_le : I ≤ maximalIdeal R ^ n)
    (K : Ideal (R ⧸ I)) (hK_le : K ≤ maximalIdeal (R ⧸ I) ^ n)
    [IsLocalRing ((R ⧸ I) ⧸ K)] [IsArtinianRing ((R ⧸ I) ⧸ K)]
    (hGAK : IsGorensteinArtin ((R ⧸ I) ⧸ K)) :
    ∃ (L : Ideal R) (_ : IsLocalRing (R ⧸ L)),
      L ≤ maximalIdeal R ^ n ∧ IsArtinianRing (R ⧸ L) ∧ IsGorensteinArtin (R ⧸ L) := by
  let L : Ideal R := Ideal.comap (Ideal.Quotient.mk I) K
  have hIL : I ≤ L := fun y hy ↦ by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hy]; exact K.zero_mem
  let e : (R ⧸ I) ⧸ K ≃+* R ⧸ L :=
    (Ideal.quotEquivOfEq
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective K).symm).trans
      (DoubleQuot.quotQuotEquivQuotOfLE hIL)
  have _ : IsLocalRing (R ⧸ L) := e.isLocalRing
  have _ : IsArtinianRing (R ⧸ L) := e.isArtinianRing
  have hL_le : L ≤ maximalIdeal R ^ n := by
    have hcom := Ideal.comap_mono (f := Ideal.Quotient.mk I) hK_le
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      ← Ideal.map_pow, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      show Ideal.comap (Ideal.Quotient.mk I) ⊥ = I from Ideal.mk_ker] at hcom
    exact hcom.trans (sup_le le_rfl hI_le)
  exact ⟨L, inferInstance, hL_le, inferInstance, e.isGorensteinArtin_iff.mp hGAK⟩

private theorem exists_quotient_isGorensteinArtin_of_isIwanagaGorenstein :
    ∀ (d : ℕ) {S : Type u} [CommRing S] [IsLocalRing S] [TauCeti.IsIwanagaGorenstein S],
      ringKrullDim S = d → ∀ n : ℕ, 0 < n →
        ∃ (I : Ideal S) (_ : IsLocalRing (S ⧸ I)),
          I ≤ maximalIdeal S ^ n ∧ IsArtinianRing (S ⧸ I) ∧ IsGorensteinArtin (S ⧸ I)
  | 0, S, _, _, _, hd, _, _ => by
    have _ : IsNoetherianRing S := TauCeti.IsIwanagaGorenstein.isNoetherianRing
    have _ : Ring.KrullDimLE 0 S := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hd
    have _ : IsArtinianRing S := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    have hGA : IsGorensteinArtin S :=
      isGorensteinArtin_iff_injective.mpr
        (TauCeti.isIwanagaGorenstein_iff_injective_self.mp inferInstance)
    let e := (RingEquiv.quotientBot S).symm
    have _ : IsLocalRing (S ⧸ (⊥ : Ideal S)) := e.isLocalRing
    have _ : IsArtinianRing (S ⧸ (⊥ : Ideal S)) := e.isArtinianRing
    exact ⟨⊥, inferInstance, bot_le, inferInstance, e.isGorensteinArtin_iff.mp hGA⟩
  | d + 1, S, _, _, _, hd, n, hn => by
    have _ : IsNoetherianRing S := TauCeti.IsIwanagaGorenstein.isNoetherianRing
    have hdep : (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) =
        ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [Module.IsCohenMacaulay.depth_eq TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self,
        Module.supportDim_self_eq_ringKrullDim, hd]
    have hdep' : 1 ≤ (maximalIdeal S).depth (ModuleCat.of S S) := by
      change 1 ≤ IsLocalRing.depth (ModuleCat.of S S)
      rw [WithBot.coe_eq_coe.mp hdep]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)
    obtain ⟨x, hxM, hreg⟩ :=
      ((maximalIdeal S).one_le_depth_iff_exists_isSMulRegular (ModuleCat.of S S)).mp hdep'
    have hreg_pow : IsSMulRegular S (x ^ n) := hreg.pow n
    have hxnM : x ^ n ∈ maximalIdeal S := Ideal.pow_le_self hn.ne' (Ideal.pow_mem_pow hxM n)
    let J : Ideal S := Ideal.span ({x ^ n} : Set S)
    have _ : IsLocalRing (S ⧸ J) := isLocalRing_quotient_span_singleton hxnM
    have _ : TauCeti.IsIwanagaGorenstein (S ⧸ J) :=
      (TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton hxnM hreg_pow).mp inferInstance
    have hid' : CategoryTheory.injectiveDimension (ModuleCat.of (S ⧸ J) (S ⧸ J)) + 1 =
        ((d + 1 : ℕ) : WithBot ℕ∞) :=
      (injectiveDimension_quotient_span_singleton_add_one hxnM hreg_pow).trans
        (TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim.trans hd)
    have hdim' : ringKrullDim (S ⧸ J) = d := by
      rw [← TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim (R := S ⧸ J)]
      cases hval : CategoryTheory.injectiveDimension (ModuleCat.of (S ⧸ J) (S ⧸ J)) with
      | bot =>
        rw [hval] at hid'
        exact absurd (by simpa using hid' : (⊥ : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞))
          WithBot.bot_ne_coe
      | coe a =>
        cases a with
        | top =>
          rw [hval] at hid'
          exact absurd (WithBot.coe_eq_coe.mp (by simpa using hid' :
            ((⊤ : ℕ∞) : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞))) (ENat.top_ne_natCast (d + 1))
        | coe m =>
          rw [hval] at hid'
          have hm : ((m + 1 : ℕ) : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
            simpa [WithBot.coe_add, ENat.natCast_add] using hid'
          rw [Nat.succ.inj (ENat.natCast_inj.mp (WithBot.coe_eq_coe.mp hm))]; rfl
    obtain ⟨K, _, hK_le, hArtK, hGAK⟩ :=
      exists_quotient_isGorensteinArtin_of_isIwanagaGorenstein d (S := S ⧸ J) hdim' n hn
    exact lift_quotient_isGorensteinArtin_ideal J
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hxM n)) K hK_le hGAK

/-- An Artinian Gorenstein quotient exists inside every `maximalIdeal R ^ n` if and only if
`R` is approximately Gorenstein. -/
theorem isApproximatelyGorenstein_iff_exists_isGorensteinArtin
    {R : Type u} [CommRing R] [IsLocalRing R] :
    IsApproximatelyGorenstein R ↔
      IsNoetherianRing R ∧
        ∀ n : ℕ, 0 < n →
          ∃ (I : Ideal R) (_ : IsLocalRing (R ⧸ I)),
            I ≤ maximalIdeal R ^ n ∧ IsArtinianRing (R ⧸ I) ∧ IsGorensteinArtin (R ⧸ I) := by
  refine ⟨fun h ↦ ⟨h.isNoetherianRing, fun n hn ↦ ?_⟩,
    fun ⟨hNoeth, hex⟩ ↦ ⟨hNoeth, fun n hn ↦ ?_⟩⟩
  · obtain ⟨I, hI_le, hIG⟩ := h.exists_quotient_iwanagaGorenstein n hn
    have _ : IsNoetherianRing (R ⧸ I) := Ideal.Quotient.isNoetherianRing I
    have _ : TauCeti.IsIwanagaGorenstein (R ⧸ I) := hIG
    have _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance)
        (hI_le.trans (Ideal.pow_le_self hn.ne')))
    have _ : IsLocalRing (R ⧸ I) :=
      of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (R := R ⧸ I)
    obtain ⟨K, _, hK_le, hArtK, hGAK⟩ :=
      exists_quotient_isGorensteinArtin_of_isIwanagaGorenstein d (S := R ⧸ I) hd n hn
    exact lift_quotient_isGorensteinArtin_ideal I hI_le K hK_le hGAK
  · obtain ⟨I, _, hI_le, hArtI, hGAI⟩ := hex n hn
    exact ⟨I, hI_le, hGAI.isIwanagaGorenstein⟩

private theorem isLocalRing_principal_quotient_generator {S : Type u} [CommRing S] [IsLocalRing S]
    {m : ℕ} (hm : 0 < m) (b : Fin m → S) (hprin : (Ideal.span (Set.range b)).IsPrincipal) :
    ∃ i : Fin m, Ideal.span (Set.range b) = Ideal.span ({b i} : Set S) := by
  classical
  obtain ⟨⟨z, hz⟩⟩ := hprin
  by_cases hz0 : z = 0
  · have hb0 : b ⟨0, hm⟩ = 0 := by
      have hm' : b ⟨0, hm⟩ ∈ (S ∙ z : Submodule S S) := by
        rw [← hz]; exact Ideal.subset_span ⟨⟨0, hm⟩, rfl⟩
      rw [hz0, Submodule.span_zero_singleton, Submodule.mem_bot] at hm'; exact hm'
    refine ⟨⟨0, hm⟩, ?_⟩; rw [hz, hz0, hb0]
  · have hz_span : z ∈ Ideal.span (Set.range b) := by
      rw [hz]; exact Submodule.mem_span_singleton_self z
    have hsum : ∀ x ∈ Ideal.span (Set.range b), ∃ c : Fin m → S, ∑ i, c i * b i = x := fun x hx ↦ by
      refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
      · rintro _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
        exact ⟨c₁ + c₂, by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc₁, hc₂]⟩
      · rintro r _ _ ⟨c, hc⟩
        exact ⟨fun i ↦ r * c i, by simp only [mul_assoc, ← Finset.mul_sum, hc, smul_eq_mul]⟩
    obtain ⟨c, hc⟩ := hsum z hz_span
    choose d hd using fun i : Fin m ↦
      Ideal.mem_span_singleton'.mp (show b i ∈ Ideal.span ({z} : Set S) by
        change b i ∈ (S ∙ z : Submodule S S); rw [← hz]; exact Ideal.subset_span ⟨i, rfl⟩)
    have hmul_z : (1 - ∑ i : Fin m, c i * d i) * z = 0 := by
      rw [sub_mul, one_mul, Finset.sum_mul]
      have hs : ∑ i : Fin m, c i * d i * z = z := by
        calc ∑ i, c i * d i * z = ∑ i, c i * (d i * z) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          _ = ∑ i, c i * b i := Finset.sum_congr rfl fun i _ ↦ by rw [hd i]
          _ = z := hc
      rw [hs, sub_self]
    have hunit_sum : IsUnit (∑ i : Fin m, c i * d i) :=
      (isUnit_or_isUnit_of_add_one (sub_add_cancel 1 _)).resolve_left
        fun hu ↦ hz0 (hu.mul_right_eq_zero.mp hmul_z)
    have hex_i : ∃ i : Fin m, IsUnit (d i) := by_contra fun hnone ↦ by
      push Not at hnone
      exact (notMem_maximalIdeal.mpr hunit_sum) (Ideal.sum_mem _ fun i _ ↦
        Ideal.mul_mem_left _ _ ((mem_maximalIdeal (d i)).mpr (hnone i)))
    obtain ⟨i, u, hu⟩ := hex_i
    refine ⟨i, le_antisymm ?_
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨i, rfl⟩))⟩
    rw [hz]
    exact (Ideal.span_singleton_le_iff_mem (Ideal.span ({b i} : Set S))).mpr
      (Ideal.mem_span_singleton'.mpr ⟨(u⁻¹ : Sˣ), by
        rw [← hd i, ← hu, ← mul_assoc, Units.inv_mul, one_mul]⟩)

/-- **Krull–Nakayama approximation criterion for principality of content ideals**: over a
Noetherian local ring `(R, M)`, if `f : R[X]` has a principal content ideal modulo an ideal
`Iₙ ≤ M ^ n` for every `n > 0`, then `f.contentIdeal` is already principal in `R`. -/
theorem isPrincipal_contentIdeal_of_forall_pow_quotient {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {f : R[X]}
    (happrox : ∀ n : ℕ, 0 < n → ∃ I : Ideal R, I ≤ maximalIdeal R ^ n ∧ I ≠ ⊤ ∧
      (f.map (Ideal.Quotient.mk I)).contentIdeal.IsPrincipal) :
    f.contentIdeal.IsPrincipal := by
  classical
  -- Step 1: Extract a single coefficient generator `f.coeff i` of `c(f)` modulo each `Iₙ ≤ M ^ n`.
  let d := f.natDegree
  have hsp_eq := contentIdeal_eq_span_range_coeff f
  have hex_i : ∀ n : ℕ, ∃ i : Fin (d + 1),
      f.contentIdeal ≤ Ideal.span ({f.coeff i} : Set R) ⊔ maximalIdeal R ^ (n + 1) := by
    intro n
    obtain ⟨I, hI_le, hI_ne, hprin⟩ := happrox (n + 1) (Nat.succ_pos n)
    have _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
    have _ : IsLocalRing (R ⧸ I) :=
      of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hmap_sp : (f.map (Ideal.Quotient.mk I)).contentIdeal =
        Ideal.span (Set.range fun i : Fin (d + 1) ↦ Ideal.Quotient.mk I (f.coeff i)) := by
      rw [Polynomial.contentIdeal_map_eq_map_contentIdeal, hsp_eq, Ideal.map_span]
      congr 1; exact (Set.range_comp _ _).symm
    rw [hmap_sp] at hprin
    obtain ⟨i, hi⟩ := isLocalRing_principal_quotient_generator (Nat.succ_pos d)
      (fun i : Fin (d + 1) ↦ Ideal.Quotient.mk I (f.coeff i)) hprin
    refine ⟨i, fun y hy ↦ ?_⟩
    have hy_map : Ideal.Quotient.mk I y ∈
        Ideal.span ({Ideal.Quotient.mk I (f.coeff i)} : Set (R ⧸ I)) := by
      rw [← hi, ← hmap_sp, Polynomial.contentIdeal_map_eq_map_contentIdeal]
      exact Ideal.mem_map_of_mem _ hy
    rw [show Ideal.span ({Ideal.Quotient.mk I (f.coeff i)} : Set (R ⧸ I)) =
      Ideal.map (Ideal.Quotient.mk I) (Ideal.span ({f.coeff i} : Set R)) by
        rw [Ideal.map_span, Set.image_singleton]] at hy_map
    have hy_com : y ∈ Ideal.comap (Ideal.Quotient.mk I)
        (Ideal.map (Ideal.Quotient.mk I) (Ideal.span ({f.coeff i} : Set R))) := hy_map
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      show Ideal.comap (Ideal.Quotient.mk I) ⊥ = I from Ideal.mk_ker] at hy_com
    exact (sup_le le_sup_left (hI_le.trans le_sup_right)) hy_com
  -- Step 2: By pigeonhole, one index `i₀` works for arbitrarily large `k`, and Krull intersection
  -- modulo `(f.coeff i₀)` yields `f.contentIdeal = (f.coeff i₀)`.
  choose idx hidx using hex_i
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
  have hle_all : ∀ k : ℕ,
      f.contentIdeal ≤ Ideal.span ({f.coeff i₀} : Set R) ⊔ maximalIdeal R ^ k := fun k ↦ by
    obtain ⟨n, hn_eq, hk_le⟩ := (Set.infinite_coe_iff.mp hi₀_inf).exists_gt k
    have h1 := hidx n
    have hi_eq : idx n = i₀ := hn_eq
    rw [hi_eq] at h1
    exact h1.trans (sup_le le_sup_left ((Ideal.pow_le_pow_right (by omega)).trans le_sup_right))
  let J := Ideal.span ({f.coeff i₀} : Set R)
  let M := maximalIdeal R
  have hkrull : (⨅ k : ℕ, M ^ k • (⊤ : Submodule R (R ⧸ J))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing M (Ideal.IsMaximal.ne_top inferInstance)
  have hle_J : f.contentIdeal ≤ J := fun y hy ↦ by
    have hmem_inf : (Ideal.Quotient.mk J y : R ⧸ J) ∈
        ⨅ k : ℕ, M ^ k • (⊤ : Submodule R (R ⧸ J)) := by
      rw [Submodule.mem_iInf]; intro k
      obtain ⟨a, haJ, b, hbM, rfl⟩ := Submodule.mem_sup.mp (hle_all k hy)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr haJ, zero_add, Ideal.smul_top_eq_map,
        Submodule.restrictScalars_mem, ← Ideal.Quotient.algebraMap_eq]
      exact Ideal.mem_map_of_mem _ hbM
    rw [hkrull, Submodule.mem_bot] at hmem_inf
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem_inf
  exact ⟨⟨f.coeff i₀, le_antisymm hle_J ((Ideal.span_singleton_le_iff_mem _).mpr
    (f.coeff_mem_contentIdeal i₀))⟩⟩

end IsLocalRing

/-- **Heinzer–Huneke (1997), Theorem 1.5 (local case)**: over an approximately Gorenstein
local ring `R`, the content ideal of every Gaussian polynomial `f : R[X]` is principal. -/
theorem Polynomial.IsGaussian.isPrincipal_contentIdeal_of_isApproximatelyGorenstein
    {R : Type u} [CommRing R] [IsLocalRing R] [hAG : IsLocalRing.IsApproximatelyGorenstein R]
    {f : R[X]} (hf : f.IsGaussian) :
    f.contentIdeal.IsPrincipal := by
  have _ : IsNoetherianRing R := hAG.isNoetherianRing
  refine IsLocalRing.isPrincipal_contentIdeal_of_forall_pow_quotient fun n hn ↦ ?_
  obtain ⟨I, _, hI_le, hArtI, hGAI⟩ :=
    (IsLocalRing.isApproximatelyGorenstein_iff_exists_isGorensteinArtin.mp hAG).2 n hn
  have hI_ne : I ≠ ⊤ := ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance)
    (hI_le.trans (Ideal.pow_le_self hn.ne'))
  exact ⟨I, hI_le, hI_ne,
    Polynomial.IsGaussian.isPrincipal_contentIdeal_of_isGorensteinArtin
      (hf.map_of_surjective _ Ideal.Quotient.mk_surjective)⟩

/-- A commutative ring `R` is *locally approximately Gorenstein* if `Localization.AtPrime M` is
approximately Gorenstein for every maximal ideal `M` of `R`. -/
class Ring.IsLocallyApproximatelyGorenstein (R : Type u) [CommRing R] : Prop where
  /-- Every localization of `R` at a maximal ideal is approximately Gorenstein. -/
  isApproximatelyGorenstein_atMaximal :
    ∀ (M : Ideal R) [M.IsMaximal], IsLocalRing.IsApproximatelyGorenstein (Localization.AtPrime M)

/-- Equivalence characterization of `PaperLib.Ring.IsLocallyApproximatelyGorenstein`. -/
@[grind =]
theorem Ring.isLocallyApproximatelyGorenstein_iff (R : Type u) [CommRing R] :
    Ring.IsLocallyApproximatelyGorenstein R ↔
      ∀ (M : Ideal R) [M.IsMaximal],
        IsLocalRing.IsApproximatelyGorenstein (Localization.AtPrime M) :=
  ⟨fun h ↦ h.isApproximatelyGorenstein_atMaximal, fun h ↦ ⟨h⟩⟩

/-- Every Noetherian Iwanaga–Gorenstein commutative ring is locally approximately Gorenstein. -/
instance (priority := 100) Ring.isLocallyApproximatelyGorenstein_of_isIwanagaGorenstein
    (R : Type u) [CommRing R] [TauCeti.IsIwanagaGorenstein R] :
    Ring.IsLocallyApproximatelyGorenstein R where
  isApproximatelyGorenstein_atMaximal M _ := by
    have _ : TauCeti.IsIwanagaGorenstein (Localization.AtPrime M) :=
      TauCeti.IsIwanagaGorenstein.localization M.primeCompl
    exact IsLocalRing.isApproximatelyGorenstein_of_isIwanagaGorenstein _

/-- **Heinzer–Huneke (1997), Theorem 1.5 (global forward direction)**: over a locally approximately
Gorenstein ring `R`, the content ideal of every Gaussian polynomial `f : R[X]` is locally
principal. -/
theorem Polynomial.IsGaussian.isLocallyPrincipal_contentIdeal_of_isLocallyApproximatelyGorenstein
    {R : Type u} [CommRing R] [hLAG : Ring.IsLocallyApproximatelyGorenstein R] {f : R[X]}
    (hf : f.IsGaussian) :
    f.contentIdeal.IsLocallyPrincipal := by
  rw [Ideal.isLocallyPrincipal_iff]; intro M _
  have _ : M.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have _ : IsLocalRing.IsApproximatelyGorenstein (Localization.AtPrime M) :=
    hLAG.isApproximatelyGorenstein_atMaximal M
  rw [← Polynomial.contentIdeal_map_eq_map_contentIdeal]
  exact Polynomial.IsGaussian.isPrincipal_contentIdeal_of_isApproximatelyGorenstein
    (hf.map_algebraMap_of_isLocalization M.primeCompl (Localization.AtPrime M))

/-- **Heinzer–Huneke (1997), Theorem 1.5 (global equivalence)**: over a locally approximately
Gorenstein ring `R`, a polynomial `f : R[X]` is Gaussian if and only if `f.contentIdeal` is locally
principal. -/
theorem Polynomial.isGaussian_iff_isLocallyPrincipal_of_isLocallyApproximatelyGorenstein
    {R : Type u} [CommRing R] [Ring.IsLocallyApproximatelyGorenstein R] {f : R[X]} :
    f.IsGaussian ↔ f.contentIdeal.IsLocallyPrincipal := by
  refine ⟨fun hf ↦
    Polynomial.IsGaussian.isLocallyPrincipal_contentIdeal_of_isLocallyApproximatelyGorenstein hf,
    fun hloc ↦ ?_⟩
  rw [Polynomial.isGaussian_iff_forall_isMaximal]; intro M _
  have _ : M.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  rw [Ideal.isLocallyPrincipal_iff] at hloc
  have hprin : (f.map (algebraMap R (Localization.AtPrime M))).contentIdeal.IsPrincipal := by
    rw [Polynomial.contentIdeal_map_eq_map_contentIdeal]; exact hloc M
  exact Polynomial.isGaussian_of_isPrincipal_contentIdeal hprin

end ApproximatelyGorenstein

/-! ### Concrete benchmarks for approximately Gorenstein and non-Gorenstein Artinian local rings -/

section SeparationExamples

/-- `ZMod 4` is Artinian Gorenstein and hence approximately Gorenstein. -/
theorem ZMod.isApproximatelyGorenstein_four :
    IsLocalRing.IsApproximatelyGorenstein (ZMod 4) :=
  inferInstance

/-- `TrivSqZeroExt ℚ (ℚ × ℚ)` is an Artinian local ring that is not Gorenstein Artinian and admits
a Gaussian polynomial `C (0, (1, 0)) + C (0, (0, 1)) * X` whose content ideal is not principal. -/
theorem TrivSqZeroExt.not_isGorensteinArtin_and_exists_isGaussian_not_isPrincipal_prod_self :
    ¬ _root_.IsLocalRing.IsGorensteinArtin (TrivSqZeroExt ℚ (ℚ × ℚ)) ∧
      ∃ f : (TrivSqZeroExt ℚ (ℚ × ℚ))[X], f.IsGaussian ∧ ¬ f.contentIdeal.IsPrincipal := by
  refine ⟨TrivSqZeroExt.not_isGorensteinArtin_prod_self ℚ, ?_⟩
  let x : TrivSqZeroExt ℚ (ℚ × ℚ) := (0, (1, 0))
  let y : TrivSqZeroExt ℚ (ℚ × ℚ) := (0, (0, 1))
  have hxS : x ∈ (maximalIdeal (TrivSqZeroExt ℚ (ℚ × ℚ))).socle _ :=
    (TrivSqZeroExt.mem_socle_maximalIdeal_iff x).mpr rfl
  have hyS : y ∈ (maximalIdeal (TrivSqZeroExt ℚ (ℚ × ℚ))).socle _ :=
    (TrivSqZeroExt.mem_socle_maximalIdeal_iff y).mpr rfl
  have hx_ne : Ideal.span ({x} : Set (TrivSqZeroExt ℚ (ℚ × ℚ))) ≠ ⊥ := fun h ↦ by
    have h0 := Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self x)
    have h1 := congrArg (fun z : TrivSqZeroExt ℚ (ℚ × ℚ) ↦ z.snd.1) h0
    simp [x] at h1
  have hy_ne : Ideal.span ({y} : Set (TrivSqZeroExt ℚ (ℚ × ℚ))) ≠ ⊥ := fun h ↦ by
    have h0 := Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self y)
    have h1 := congrArg (fun z : TrivSqZeroExt ℚ (ℚ × ℚ) ↦ z.snd.2) h0
    simp [y] at h1
  have hxy : Ideal.span ({x} : Set _) ⊓ Ideal.span ({y} : Set _) = ⊥ :=
    eq_bot_iff.mpr fun z ⟨hzx, hzy⟩ ↦ by
      rw [Ideal.mem_bot]
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hzx
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hzy
      have h1 : (b * y).snd.1 = (a * x).snd.1 := congrArg (fun w ↦ w.snd.1) hb
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul] at h1
      have hfst : a.fst = 0 := by simpa [x, y] using h1.symm
      exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul]; simp [x, hfst])
        (by rw [TrivSqZeroExt.snd_mul]; simp [x, hfst])
  refine ⟨Polynomial.C x + Polynomial.C y * Polynomial.X,
    isGaussian_C_add_C_mul_X_of_mem_socle hxS hyS, ?_⟩
  rw [Polynomial.contentIdeal_C_add_C_mul_X]
  exact not_isPrincipal_span_pair_in_socle hxS hyS hx_ne hy_ne hxy

end SeparationExamples

end PaperLib

