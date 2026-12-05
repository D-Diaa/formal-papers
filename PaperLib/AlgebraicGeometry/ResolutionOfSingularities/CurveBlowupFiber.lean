/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveDeltaInvariant
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularCurveSnc
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceResolution

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupStalkChart
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ProjectiveConsequences
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Local Fiber Analysis and Singular Loci for Embedded Curve Desingularization

This module provides the local commutative-algebraic and scheme-theoretic foundations for
`CurveDesingularization.lean`:

1. **Local curve regularity and blowup chart minimal primes**:
   - `height_and_dim_quotient_of_prime_dim_two`: height and quotient Krull dimension of non-minimal,
     non-maximal primes in a 2-dimensional regular local ring.
   - `regularCurve_iff_isRegularLocalRing_quotient`: equivalence between `RegularCurve p` and
     `IsRegularLocalRing (A ⧸ p)` for height-1 primes in a 2-dimensional regular local ring.
   - `minimalPrimes_blowup_chart_general`: classifies minimal primes of the reduced total transform
     of a radical ideal `I ≤ 𝔪_A` on an affine blowup chart `B_x` at a maximal prime `P ∋ x`.
2. **Global isolated/singular loci and `δ`-invariant**:
   - `isolatedCurveLocus`, `NoIsolatedPoints`, `singularCurveLocus`, `stalkDelta`, `globalDelta`.
   - `finite_isolatedCurveLocus` (Noetherianity) and `finite_singularCurveLocus` (`IsJ2Scheme`).
   - `mem_support_stalkDelta_iff` (`HasN1Curves`) and `notMem_isolated_and_singular_of_rnc`.
3. **Closed-point blowup two-chart covering and away-from-center helpers**:
   - `exists_stalk_equiv_of_chart`, `pointBlowup_two_charts`, `pointBlowup_totalTransform_setup`,
     `rnc_comap_of_isIso_restrict`, `notMem_isolatedCurveLocus_fiber`.
-/

public section

universe u

open CategoryTheory Limits IsLocalRing TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra

namespace AlgebraicGeometry

/-! ### 1. Local Curve Regularity and Blowup Chart Minimal Primes -/

section LocalCurveAlgebra

/-- In a 2-dimensional regular local ring `A`, every prime `p` with `p ≠ ⊥` and `p ≠ 𝔪` has
`p.height = 1` and `ringKrullDim (A ⧸ p) = 1`. -/
theorem height_and_dim_quotient_of_prime_dim_two {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A = 2) {p : Ideal A} [hp : p.IsPrime]
    (hp_bot : p ≠ ⊥) (hp_max : p ≠ maximalIdeal A) :
    p.height = 1 ∧ ringKrullDim (A ⧸ p) = 1 := by
  have hlt_bot : (⊥ : Ideal A) < p := bot_lt_iff_ne_bot.mpr hp_bot
  have hlt_max : p < maximalIdeal A := lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) hp_max
  have hht_ge : (1 : ℕ∞) ≤ p.height := by
    have h0 : (⊥ : Ideal A).height + 1 ≤ p.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hlt_bot
    simpa using h0
  have hht_lt : p.height < 2 := by
    have h1 : p.height + 1 ≤ (maximalIdeal A).height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hlt_max
    have hmax_ht : (maximalIdeal A).height = 2 := by
      have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
      rw [hdim] at h; exact WithBot.coe_injective h
    rw [hmax_ht] at h1
    by_contra hge
    have h2 : (2 : ℕ∞) ≤ p.height := not_lt.mp hge
    have h3 : (3 : ℕ∞) ≤ 2 := (add_le_add h2 le_rfl).trans h1
    exact absurd h3 (by decide)
  have hht1 : p.height = 1 := le_antisymm (Order.le_of_lt_succ hht_lt) hht_ge
  have hdim_ge : (1 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) := by
    let P_bot : PrimeSpectrum (A ⧸ p) := ⟨⊥, Ideal.isPrime_bot⟩
    let P_max : PrimeSpectrum (A ⧸ p) :=
      ⟨(maximalIdeal A).map (Ideal.Quotient.mk p),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hlt_max.le)⟩
    have hltQ : P_bot < P_max := by
      change (⊥ : Ideal (A ⧸ p)) < (maximalIdeal A).map (Ideal.Quotient.mk p)
      rw [bot_lt_iff_ne_bot]
      intro h0
      obtain ⟨m, hm, hmp⟩ := IsConcreteLE.not_le_iff_exists.mp hlt_max.not_ge
      have hm0 : Ideal.Quotient.mk p m = 0 :=
        Ideal.mem_bot.mp (h0 ▸ Ideal.mem_map_of_mem (Ideal.Quotient.mk p) hm)
      exact hmp (Ideal.Quotient.eq_zero_iff_mem.mp hm0)
    let ser : LTSeries (PrimeSpectrum (A ⧸ p)) :=
      { length := 1, toFun := ![P_bot, P_max], step := fun i ↦ by fin_cases i; exact hltQ }
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr
      (le_iSup (fun s : LTSeries (PrimeSpectrum (A ⧸ p)) ↦ (s.length : ℕ∞)) ser)
  have hdim_le : ringKrullDim (A ⧸ p) ≤ 1 := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    change ((⨆ s : LTSeries (PrimeSpectrum (A ⧸ p)), (s.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤ (1 : ℕ∞)
    rw [WithBot.coe_le_coe]
    refine iSup_le fun s ↦ ?_
    by_contra hgt
    have hs2 : 2 ≤ s.length :=
      Nat.succ_le_of_lt (Nat.cast_lt.mp (not_le.mp hgt))
    let q₀ : PrimeSpectrum A := ⟨(s ⟨0, by omega⟩).asIdeal.comap (Ideal.Quotient.mk p),
      (s ⟨0, by omega⟩).isPrime.comap _⟩
    let q₁ : PrimeSpectrum A := ⟨(s ⟨1, by omega⟩).asIdeal.comap (Ideal.Quotient.mk p),
      (s ⟨1, by omega⟩).isPrime.comap _⟩
    let q₂ : PrimeSpectrum A := ⟨(s ⟨2, by omega⟩).asIdeal.comap (Ideal.Quotient.mk p),
      (s ⟨2, by omega⟩).isPrime.comap _⟩
    have hstep_lift : ∀ (i : Fin s.length),
        (⟨(s i.castSucc).asIdeal.comap (Ideal.Quotient.mk p),
            (s i.castSucc).isPrime.comap _⟩ : PrimeSpectrum A) <
          ⟨(s i.succ).asIdeal.comap (Ideal.Quotient.mk p), (s i.succ).isPrime.comap _⟩ := fun i ↦ by
      have hst := s.step i
      refine lt_of_le_of_ne (Ideal.comap_mono hst.le) fun heq ↦ hst.ne (PrimeSpectrum.ext ?_)
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (s i.castSucc).asIdeal,
        ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (s i.succ).asIdeal]
      exact congrArg (Ideal.map (Ideal.Quotient.mk p)) (congrArg PrimeSpectrum.asIdeal heq)
    have hlt01 : q₀ < q₁ := hstep_lift ⟨0, by omega⟩
    have hlt12 : q₁ < q₂ := hstep_lift ⟨1, by omega⟩
    have hbot0 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) < q₀ :=
      lt_of_lt_of_le (show (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) < ⟨p, hp⟩ from hlt_bot)
        (fun a ha ↦ by
          change Ideal.Quotient.mk p a ∈ (s ⟨0, by omega⟩).asIdeal
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact (s ⟨0, by omega⟩).asIdeal.zero_mem)
    let serA : LTSeries (PrimeSpectrum A) :=
      { length := 3
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, q₀, q₁, q₂]
        step := fun i ↦ by fin_cases i <;> assumption }
    have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim A := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun t : LTSeries (PrimeSpectrum A) ↦ (t.length : ℕ∞)) serA)
    rw [hdim] at h3; exact absurd h3 (by decide)
  exact ⟨hht1, le_antisymm hdim_le hdim_ge⟩

/-- In a 2-dimensional regular local ring `A`, a height-1 prime `p` (`p ≠ ⊥`, `p ≠ 𝔪`) is a
`RegularCurve` iff `A ⧸ p` is a regular local ring. -/
theorem regularCurve_iff_isRegularLocalRing_quotient {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A = 2) {p : Ideal A} [p.IsPrime]
    (hp_bot : p ≠ ⊥) (hp_max : p ≠ maximalIdeal A) :
    RegularCurve p ↔ IsRegularLocalRing (A ⧸ p) := by
  have ⟨hht1, _⟩ := height_and_dim_quotient_of_prime_dim_two hdim hp_bot hp_max
  constructor
  · intro hreg
    obtain ⟨t, htm, ht2, rfl⟩ := (regularCurve_iff p).mp hreg
    exact IsRegularLocalRing.quotient_span_singleton htm ht2
  · intro _
    exact (regularCurve_iff p).mpr (Ideal.exists_eq_span_singleton_of_height_eq_one hht1)

/-- Every minimal prime of a locally RNC ideal in a regular local ring is a `RegularCurve`. -/
theorem regularCurve_of_mem_minimalPrimes_of_isLocalRNC {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {I : Ideal A} (hRNC : IsLocalRNC I)
    {p : Ideal A} (hp : p ∈ I.minimalPrimes) : RegularCurve p := by
  obtain ⟨r, t, ht, hli, hI⟩ := hRNC
  have hprod : (∏ i : Fin r, t i) ∈ p := hp.1.2 (hI ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨i, _, hti⟩ := hp.1.1.prod_mem_iff.mp hprod
  have hti2 : t i ∉ maximalIdeal A ^ 2 := fun hsq ↦
    hli.ne_zero i ((Ideal.toCotangent_eq_zero _ _).mpr hsq)
  have hreg_i : RegularCurve (Ideal.span {t i}) := (regularCurve_iff _).mpr ⟨t i, ht i, hti2, rfl⟩
  have hI_le : I ≤ Ideal.span {t i} := by
    rw [hI, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem t (Finset.mem_univ i))
  have hle_p : Ideal.span {t i} ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr hti
  have hEq : p = Ideal.span {t i} := le_antisymm (hp.2 ⟨hreg_i.isPrime, hI_le⟩ hle_p) hle_p
  exact hEq ▸ hreg_i

/-- For any single `RegularCurve` `p` in a 2-dim regular local ring `A`, every minimal prime of
the reduced total transform of `p` on an affine blowup chart `Bx` at a maximal prime `P ∋ x` is a
`RegularCurve`. -/
private lemma minimalPrimes_blowup_chart_of_regularCurve {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {p : Ideal A} (hreg_p : RegularCurve p)
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))}
    (hP_max : P.IsMaximal) (hxP : algebraMap A _ x ∈ P) :
    let _ : P.IsPrime := hP_max.isPrime
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Bp := Localization.AtPrime P
    let _ : IsRegularLocalRing Bp :=
      (isRegularRing_affineBlowup_maximalIdeal hdim hxy).isRegularLocalRing_localization P
    ringKrullDim Bp = 2 ∧
    RegularCurve (Ideal.span {algebraMap A Bp x}) ∧
    ∀ q ∈ (((p.map (algebraMap A Bx)).map (algebraMap Bx Bp)).radical).minimalPrimes,
      RegularCurve q := by
  intro _ Bx Bp _
  obtain ⟨t, htm, ht2, hp_eq⟩ := (regularCurve_iff p).mp hreg_p
  have hmin_p : p.minimalPrimes = {p} := by
    ext r
    constructor
    · intro hr; exact le_antisymm (hr.2 ⟨hreg_p.isPrime, le_rfl⟩ hr.1.2) hr.1.2
    · rintro rfl; exact ⟨⟨hreg_p.isPrime, le_rfl⟩, fun _ h _ ↦ h.2⟩
  obtain ⟨hdimBp, hregP, hminP, -, -, -, -⟩ :=
    minimalPrimes_blowup_chart hdim hxy hreg_p.isPrime.isRadical hreg_p.isPrime.ne_top
      (fun r hr ↦ by rw [hmin_p, Set.mem_singleton_iff] at hr; exact hr ▸ hreg_p)
      (fun _ ↦ t) (fun _ _ ↦ htm) (fun _ _ ↦ ht2)
      (fun r hr ↦ by rw [hmin_p, Set.mem_singleton_iff] at hr; exact hr.trans hp_eq)
      hP_max hxP
  exact ⟨hdimBp, hregP _ (hminP ▸ Set.mem_insert _ _), hregP⟩

/-- Strict transform prime inclusion: if `p` is a prime of `A` with `x ∉ p`, and `Q'` is a prime
of `Bx = affineBlowup 𝔪 x` containing `p.map (algebraMap A Bx)` but not `algebraMap A Bx x`, then
`affineBlowupStrictTransformPrime p hx_not_p ≤ Q'`. -/
private lemma affineBlowupStrictTransformPrime_le_of_notMem_param {A : Type u} [CommRing A]
    [IsLocalRing A] (p : Ideal A) [p.IsPrime] {x : A} (hx_not_p : x ∉ p)
    {Q' : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))} [hQ' : Q'.IsPrime]
    (hpQ' : p.map (algebraMap A _) ≤ Q') (hxQ' : algebraMap A _ x ∉ Q') :
    affineBlowupStrictTransformPrime p hx_not_p ≤ Q' := by
  intro b hb
  obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers x) b.1
  have hmul : algebraMap A ((maximalIdeal A).affineBlowup x (Localization.Away x)) x ^ k * b =
      algebraMap A _ r := Subtype.ext (by
    change algebraMap A (Localization.Away x) x ^ k * b.1 = algebraMap A (Localization.Away x) r
    rw [← map_pow, mul_comm]; exact hr)
  have hrp : r ∈ p := by
    have h0 := congrArg (affineBlowupToFractionRing p hx_not_p) hmul
    rw [map_mul, RingHom.mem_ker.mp hb, mul_zero, affineBlowupToFractionRing_algebraMap] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ p) (FractionRing (A ⧸ p)) (h0.symm.trans (map_zero _).symm))
  have hmem : algebraMap A _ x ^ k * b ∈ Q' :=
    hmul ▸ hpQ' (Ideal.mem_map_of_mem _ hrp)
  exact (hQ'.mem_or_mem hmem).resolve_left fun hpow ↦ hxQ' (hQ'.mem_of_pow_mem k hpow)

private lemma exists_mem_finset_map_le_of_iInf_le {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (F : Finset (Ideal A)) {q : Ideal B} (hq : q.IsPrime)
    (hle : (⨅ p ∈ F, p).map φ ≤ q) : ∃ p ∈ F, p.map φ ≤ q := by
  classical
  induction F using Finset.induction with
  | empty =>
    exfalso
    have htop : (⨅ p ∈ (∅ : Finset (Ideal A)), p) = ⊤ := by simp
    rw [htop, Ideal.map_top] at hle
    exact hq.ne_top (top_le_iff.mp hle)
  | @insert a s has ih =>
    have hinf : (⨅ p ∈ insert a s, p) = a ⊓ ⨅ p ∈ s, p := le_antisymm
      (le_inf (biInf_le _ (Finset.mem_insert_self a s))
        (le_iInf₂ fun p hp ↦ biInf_le _ (Finset.mem_insert_of_mem hp)))
      (le_iInf₂ fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact inf_le_left
        · exact inf_le_right.trans (biInf_le _ hp))
    have hmul : a * (⨅ p ∈ s, p) ≤ ⨅ p ∈ insert a s, p := by
      rw [hinf]; exact Ideal.mul_le_inf
    have hmap_mul : a.map φ * (⨅ p ∈ s, p).map φ ≤ q := by
      rw [← Ideal.map_mul]; exact (Ideal.map_mono hmul).trans hle
    rcases hq.mul_le.mp hmap_mul with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨p, hp, hple⟩ := ih hs
      exact ⟨p, Finset.mem_insert_of_mem hp, hple⟩

private lemma maximalIdeal_map_affineBlowup_eq_span {A : Type u} [CommRing A] [IsLocalRing A]
    {x y : A} (hxy : Ideal.span {x, y} = maximalIdeal A) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    (maximalIdeal A).map (algebraMap A Bx) = Ideal.span {algebraMap A Bx x} := by
  intro Bx
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  rw [← hxy, Ideal.map_span, Set.image_pair]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ (rfl | rfl)
    · exact Ideal.mem_span_singleton_self _
    · exact Ideal.mem_span_singleton.mpr ⟨⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩,
        Subtype.ext (algebraMap_mul_divBy y x).symm⟩
  · rintro _ rfl; exact Ideal.subset_span (Or.inl rfl)

private lemma regularCurve_ne_maximalIdeal {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {q : Ideal R} (hq : RegularCurve q) : q ≠ maximalIdeal R := by
  intro heq
  obtain ⟨t, -, -, ht⟩ := (regularCurve_iff q).mp hq
  exact IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (R := R)
    (hdim ▸ by decide) ⟨⟨t, heq.symm.trans ht⟩⟩

/-- On an affine blowup chart `Bx` at a maximal prime `P ∋ x`, no minimal prime of the reduced
total transform of an ideal `I ≤ 𝔪_A` equals `maximalIdeal (Localization.AtPrime P)`. -/
theorem minimalPrimes_blowup_chart_ne_maximalIdeal {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 2) {x y : A} (hxy : Ideal.span {x, y} = maximalIdeal A)
    {I : Ideal A} (hI_le : I ≤ maximalIdeal A)
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))}
    (hP_max : P.IsMaximal) (hxP : algebraMap A _ x ∈ P) :
    let _ : P.IsPrime := hP_max.isPrime
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Bp := Localization.AtPrime P
    let I_P := ((I.map (algebraMap A Bx)).map (algebraMap Bx Bp)).radical
    ∀ q ∈ I_P.minimalPrimes, q ≠ maximalIdeal Bp := by
  intro _ Bx Bp I_P q hq hq_max
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (R := A) (hdim ▸ by decide)
  have hx2 : x ∉ maximalIdeal A ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hxy
  have hreg_x : RegularCurve (Ideal.span {x}) := (regularCurve_iff _).mpr ⟨x, hxm, hx2, rfl⟩
  have _ : IsRegularLocalRing Bp :=
    (isRegularRing_affineBlowup_maximalIdeal hdim hxy).isRegularLocalRing_localization P
  have ⟨hdimBp, hregE, _⟩ := minimalPrimes_blowup_chart_of_regularCurve hdim hxy hreg_x hP_max hxP
  let E_P : Ideal Bp := Ideal.span {algebraMap A Bp x}
  have hmax_map_Bp : ((maximalIdeal A).map (algebraMap A Bx)).map (algebraMap Bx Bp) = E_P := by
    rw [maximalIdeal_map_affineBlowup_eq_span hxy, Ideal.map_span, Set.image_singleton,
      ← IsScalarTower.algebraMap_apply A Bx Bp x]
  have hIP_le_E : I_P ≤ E_P := by
    rw [hregE.isPrime.isRadical.radical_le_iff]
    exact (Ideal.map_mono (Ideal.map_mono hI_le)).trans hmax_map_Bp.le
  have hE_ne_max : E_P ≠ maximalIdeal Bp := regularCurve_ne_maximalIdeal hdimBp hregE
  have hE_le : E_P ≤ q := hq_max ▸ IsLocalRing.le_maximalIdeal hregE.isPrime.ne_top
  exact hE_ne_max ((le_antisymm (hq.2 ⟨hregE.isPrime, hIP_le_E⟩ hE_le) hE_le).symm.trans hq_max)

/-- On an affine blowup chart `Bx` at a maximal prime `P ∋ x`, every non-regular minimal prime
`q ∈ I_P.minimalPrimes` of a radical ideal `I ≤ 𝔪_A` without isolated/minimal primes equals
`(affineBlowupStrictTransformPrime p hx).map _` for some singular `p ∈ I.minimalPrimes`. -/
theorem minimalPrimes_blowup_chart_nonRegular {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 2) {x y : A} (hxy : Ideal.span {x, y} = maximalIdeal A)
    {I : Ideal A} (hrad : I.IsRadical) (hI_le : I ≤ maximalIdeal A)
    (hnoIso : ∀ p ∈ I.minimalPrimes, p ≠ ⊥ ∧ p ≠ maximalIdeal A)
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))}
    (hP_max : P.IsMaximal) (hxP : algebraMap A _ x ∈ P) :
    let _ : P.IsPrime := hP_max.isPrime
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Bp := Localization.AtPrime P
    let I_P := ((I.map (algebraMap A Bx)).map (algebraMap Bx Bp)).radical
    let _ : IsRegularLocalRing Bp :=
      (isRegularRing_affineBlowup_maximalIdeal hdim hxy).isRegularLocalRing_localization P
    ∀ q ∈ I_P.minimalPrimes, ¬ RegularCurve q →
      ∃ (p : Ideal A) (_ : p ∈ I.minimalPrimes) (_ : p.IsPrime)
        (_ : ¬ IsRegularLocalRing (A ⧸ p)) (hx_not_p : x ∉ p),
        affineBlowupStrictTransformPrime p hx_not_p ≤ P ∧
        q = (affineBlowupStrictTransformPrime p hx_not_p).map (algebraMap Bx Bp) := by
  classical
  intro _ Bx Bp I_P _ q hq hq_not_reg
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (R := A) (hdim ▸ by decide)
  have hx2 : x ∉ maximalIdeal A ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hxy
  have hreg_x : RegularCurve (Ideal.span {x}) := (regularCurve_iff _).mpr ⟨x, hxm, hx2, rfl⟩
  have ⟨_, hregE, _⟩ := minimalPrimes_blowup_chart_of_regularCurve hdim hxy hreg_x hP_max hxP
  let E_P : Ideal Bp := Ideal.span {algebraMap A Bp x}
  have hmax_map_Bp : ((maximalIdeal A).map (algebraMap A Bx)).map (algebraMap Bx Bp) = E_P := by
    rw [maximalIdeal_map_affineBlowup_eq_span hxy, Ideal.map_span, Set.image_singleton,
      ← IsScalarTower.algebraMap_apply A Bx Bp x]
  have hIP_le_E : I_P ≤ E_P := by
    rw [hregE.isPrime.isRadical.radical_le_iff]
    exact (Ideal.map_mono (Ideal.map_mono hI_le)).trans hmax_map_Bp.le
  have _ : q.IsPrime := hq.1.1
  let F := (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset
  have hI_eq_inf : ⨅ p ∈ F, p = I := by
    rw [← hrad.radical, Ideal.radical_eq_sInf]
    refine le_antisymm (le_sInf fun r hr ↦ ?_) (le_iInf₂ fun p hp ↦ ?_)
    · have _ : r.IsPrime := hr.2
      obtain ⟨p, hp, hpr⟩ := Ideal.exists_minimalPrimes_le (J := r) hr.1
      exact (biInf_le _ ((I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mpr hp)).trans
        hpr
    · have hp' := (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hp
      exact sInf_le ⟨hp'.1.2, hp'.1.1⟩
  let φ : A →+* Bp := (algebraMap Bx Bp).comp (algebraMap A Bx)
  have hmap_inf : (⨅ p ∈ F, p).map φ ≤ q := by
    rw [hI_eq_inf, ← Ideal.map_map]; exact Ideal.le_radical.trans hq.1.2
  obtain ⟨p, hpF, hp_le_q'⟩ := exists_mem_finset_map_le_of_iInf_le φ F hq.1.1 hmap_inf
  have hp_le_q : (p.map (algebraMap A Bx)).map (algebraMap Bx Bp) ≤ q := by rwa [Ideal.map_map]
  have hp_min : p ∈ I.minimalPrimes :=
    (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hpF
  have _ : p.IsPrime := hp_min.1.1
  have hq_min_p : q ∈ (((p.map (algebraMap A Bx)).map (algebraMap Bx Bp)).radical).minimalPrimes :=
    ⟨⟨hq.1.1, hq.1.1.isRadical.radical_le_iff.mpr hp_le_q⟩, fun q' hq' hq'q ↦
      hq.2 ⟨hq'.1, (Ideal.radical_mono (Ideal.map_mono (Ideal.map_mono hp_min.1.2))).trans hq'.2⟩
        hq'q⟩
  have ⟨hp_bot, hp_max⟩ := hnoIso p hp_min
  have ⟨_, hp_dim⟩ := height_and_dim_quotient_of_prime_dim_two hdim hp_bot hp_max
  by_cases hreg_p : RegularCurve p
  · exfalso
    exact hq_not_reg
      ((minimalPrimes_blowup_chart_of_regularCurve hdim hxy hreg_p hP_max hxP).2.2 q hq_min_p)
  · have hp_sing : ¬ IsRegularLocalRing (A ⧸ p) :=
      fun h ↦ hreg_p ((regularCurve_iff_isRegularLocalRing_quotient hdim hp_bot hp_max).mpr h)
    have hx_not_p : x ∉ p := notMem_singular_prime_of_notMem_sq hdim hxm hx2 p hp_dim hp_sing
    let Q' : Ideal Bx := q.comap (algebraMap Bx Bp)
    have _ : Q'.IsPrime := hq.1.1.comap _
    have hQ'_le_P : Q' ≤ P := fun b hb ↦ by
      by_contra hbP
      exact hq.1.1.ne_top (Ideal.eq_top_of_isUnit_mem q hb
        (IsLocalization.map_units Bp (⟨b, hbP⟩ : P.primeCompl)))
    have hQ'_map : Q'.map (algebraMap Bx Bp) = q := by
      refine le_antisymm Ideal.map_comap_le fun z hz ↦ ?_
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
      have hr : algebraMap Bx Bp r ∈ q := by
        rw [← IsLocalization.mk'_spec Bp r s]; exact q.mul_mem_right _ hz
      obtain ⟨u, hu⟩ := (IsLocalization.map_units Bp s).exists_left_inv
      have hmk : IsLocalization.mk' Bp r s = u * algebraMap Bx Bp r := by
        rw [← IsLocalization.mk'_spec Bp r s, mul_comm u, mul_assoc, mul_comm _ u, hu, mul_one]
      rw [hmk]; exact Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem _ hr)
    have hx_not_Q' : algebraMap A Bx x ∉ Q' := fun hxQ' ↦ by
      have hE_le : E_P ≤ q := (Ideal.span_singleton_le_iff_mem q).mpr
        (by rw [IsScalarTower.algebraMap_apply A Bx Bp x]; exact hxQ')
      exact hq_not_reg ((le_antisymm (hq.2 ⟨hregE.isPrime, hIP_le_E⟩ hE_le) hE_le) ▸ hregE)
    have hp_map_Q' : p.map (algebraMap A Bx) ≤ Q' :=
      Ideal.map_le_iff_le_comap.mpr fun a ha ↦ hp_le_q (Ideal.mem_map_of_mem _
        (Ideal.mem_map_of_mem _ ha))
    have hp1_le_Q' : affineBlowupStrictTransformPrime p hx_not_p ≤ Q' :=
      affineBlowupStrictTransformPrime_le_of_notMem_param p hx_not_p hp_map_Q' hx_not_Q'
    have hp1_le_P : affineBlowupStrictTransformPrime p hx_not_p ≤ P := hp1_le_Q'.trans hQ'_le_P
    have hdisj : Disjoint (P.primeCompl : Set Bx)
        (affineBlowupStrictTransformPrime p hx_not_p : Set Bx) :=
      Set.disjoint_left.mpr fun b hb hb1 ↦ hb (hp1_le_P hb1)
    have hp1_Bp_prime : ((affineBlowupStrictTransformPrime p hx_not_p).map
        (algebraMap Bx Bp)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl Bp _ inferInstance hdisj
    have hp_le_p1 : p.map (algebraMap A Bx) ≤ affineBlowupStrictTransformPrime p hx_not_p :=
      Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
        change affineBlowupToFractionRing p hx_not_p (algebraMap A Bx a) = 0
        rw [affineBlowupToFractionRing_algebraMap, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
          map_zero]
    have hp1_le_q : (affineBlowupStrictTransformPrime p hx_not_p).map (algebraMap Bx Bp) ≤ q :=
      (Ideal.map_mono hp1_le_Q').trans hQ'_map.le
    have hq_eq : q = (affineBlowupStrictTransformPrime p hx_not_p).map (algebraMap Bx Bp) :=
      le_antisymm (hq_min_p.2 ⟨hp1_Bp_prime, hp1_Bp_prime.isRadical.radical_le_iff.mpr
        (Ideal.map_mono hp_le_p1)⟩ hp1_le_q) hp1_le_q
    exact ⟨p, hp_min, hp_min.1.1, hp_sing, hx_not_p, hp1_le_P, hq_eq⟩

end LocalCurveAlgebra

/-! ### 2. Global Isolated Locus, Singular Curve Locus, and `δ`-Invariant -/

section GlobalLoci

variable {Y : Scheme.{u}}

/-- The isolated-point locus of a closed subset `S ⊆ Y`: coheight-2 points where the maximal ideal
of the stalk is a minimal prime of `(vanishingIdeal S).stalkIdeal y`. -/
@[expose] def isolatedCurveLocus (S : Closeds Y) : Set Y :=
  {y : Y | Order.coheight y = 2 ∧ maximalIdeal (Y.presheaf.stalk y) ∈
    ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes}

/-- Predicate asserting that `S` has no isolated coheight-2 points. -/
@[expose] def NoIsolatedPoints (S : Closeds Y) : Prop := isolatedCurveLocus S = ∅

/-- Coheight-2 points of `S` with a singular minimal prime in the stalk of `vanishingIdeal S`. -/
@[expose] def singularCurveLocus (S : Closeds Y) : Set Y :=
  {y : Y | Order.coheight y = 2 ∧
    ∃ p ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes,
      ¬ IsRegularLocalRing (Y.presheaf.stalk y ⧸ p)}

/-- Sum of `δ`-invariants of the minimal prime quotients of `(vanishingIdeal S).stalkIdeal y`. -/
@[expose] noncomputable def stalkDelta [IsLocallyNoetherian Y] (S : Closeds Y) (y : Y) : ℕ :=
  let _ : Decidable (Order.coheight y = 2) := Classical.dec _
  if Order.coheight y = 2 then
    let I := (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y
    let _ : IsNoetherianRing (Y.presheaf.stalk y) := inferInstance
    ∑ p ∈ (I.finite_minimalPrimes_of_isNoetherianRing (Y.presheaf.stalk y)).toFinset,
      deltaInvariant (Y.presheaf.stalk y ⧸ p)
  else 0

/-- Total `δ`-invariant of a closed subset `S ⊆ Y`, summed over all coheight-2 points. -/
@[expose] noncomputable def globalDelta [IsLocallyNoetherian Y] (S : Closeds Y) : ℕ :=
  ∑ᶠ y : Y, stalkDelta S y

theorem noIsolatedPoints_iff (S : Closeds Y) :
    NoIsolatedPoints S ↔ isolatedCurveLocus S = ∅ := Iff.rfl

theorem stalkDelta_eq_of_coheight_eq_two [IsLocallyNoetherian Y] (S : Closeds Y) {y : Y}
    (hco : Order.coheight y = 2) :
    stalkDelta S y = ∑ p ∈ (((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y
      ).finite_minimalPrimes_of_isNoetherianRing (Y.presheaf.stalk y)).toFinset,
      deltaInvariant (Y.presheaf.stalk y ⧸ p) := by
  simp only [stalkDelta, hco, ↓reduceIte]

theorem stalkDelta_eq_zero_of_coheight_ne_two [IsLocallyNoetherian Y] (S : Closeds Y) {y : Y}
    (hco : Order.coheight y ≠ 2) : stalkDelta S y = 0 := by
  simp only [stalkDelta, hco, ↓reduceIte]

theorem globalDelta_eq_finsum [IsLocallyNoetherian Y] (S : Closeds Y) :
    globalDelta S = ∑ᶠ y : Y, stalkDelta S y := rfl

@[simp] theorem mem_isolatedCurveLocus_iff (S : Closeds Y) (y : Y) :
    y ∈ isolatedCurveLocus S ↔ Order.coheight y = 2 ∧
      maximalIdeal (Y.presheaf.stalk y) ∈
        ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes := Iff.rfl

@[simp] theorem mem_singularCurveLocus_iff (S : Closeds Y) (y : Y) :
    y ∈ singularCurveLocus S ↔ Order.coheight y = 2 ∧
      ∃ p ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes,
        ¬ IsRegularLocalRing (Y.presheaf.stalk y ⧸ p) := Iff.rfl

theorem isRadical_stalkIdeal_vanishingIdeal (S : Closeds Y) (y : Y) :
    ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).IsRadical := by
  rw [← Ideal.radical_eq_iff, ← stalkIdeal_radical]
  have hrad : (Scheme.IdealSheafData.vanishingIdeal S).radical =
      Scheme.IdealSheafData.vanishingIdeal S :=
    (Scheme.IdealSheafData.vanishingIdeal_support).symm.trans
      (congrArg Scheme.IdealSheafData.vanishingIdeal
        (Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal S)))
  rw [hrad]

theorem mem_of_nonempty_minimalPrimes_stalkIdeal {S : Closeds Y} {y : Y}
    (hne : (((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes).Nonempty) :
    y ∈ (S : Set Y) := by
  by_contra hnot
  obtain ⟨U, hU, hyU, hUsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨(S : Set Y)ᶜ, S.isClosed.isOpen_compl⟩) hnot
  have hid : (Scheme.IdealSheafData.vanishingIdeal S).ideal ⟨U, hU⟩ = ⊤ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal, eq_top_iff]
    intro a _
    rw [PrimeSpectrum.mem_vanishingIdeal]
    intro p hp
    exact False.elim (hUsub (hU.range_fromSpec.le ⟨p, rfl⟩) hp)
  have htop : (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y = ⊤ := by
    rw [(Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal_eq_map_germ ⟨U, hU⟩ y hyU, hid,
      Ideal.map_top]
  obtain ⟨p, hp⟩ := hne
  exact hp.1.1.ne_top (top_le_iff.mp (htop ▸ hp.1.2))

private lemma comap_minimalPrime_atPrime {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {Q J : Ideal R} [Q.IsPrime] [IsLocalization Q.primeCompl S]
    {p : Ideal S} (hp : p ∈ (J.map (algebraMap R S)).minimalPrimes) :
    p.comap (algebraMap R S) ∈ J.minimalPrimes ∧ p.comap (algebraMap R S) ≤ Q ∧
    (p.comap (algebraMap R S)).map (algebraMap R S) = p := by
  have hmap_comap : ∀ K : Ideal S, (K.comap (algebraMap R S)).map (algebraMap R S) = K := fun K ↦ by
    refine le_antisymm Ideal.map_comap_le fun z hz ↦ ?_
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl z
    have hr : algebraMap R S r ∈ K := by
      rw [← IsLocalization.mk'_spec S r s]; exact K.mul_mem_right _ hz
    obtain ⟨u, hu⟩ := (IsLocalization.map_units S s).exists_left_inv
    have hmk : IsLocalization.mk' S r s = u * algebraMap R S r := by
      rw [← IsLocalization.mk'_spec S r s, mul_comm u, mul_assoc, mul_comm _ u, hu, mul_one]
    rw [hmk]; exact Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem _ hr)
  have hcomap_map : ∀ {P : Ideal R}, P.IsPrime → P ≤ Q →
      (P.map (algebraMap R S)).comap (algebraMap R S) = P := fun {P} hP hPQ ↦ by
    refine le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map
    obtain ⟨⟨⟨i, hi⟩, ⟨r, hr⟩⟩, hEq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff Q.primeCompl S).mp ha
    have hmul : algebraMap R S (r * a) = algebraMap R S i := by rw [map_mul, mul_comm]; exact hEq
    obtain ⟨⟨c, hc⟩, hcEq⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hmul
    have hmem : c * (r * a) ∈ P := hcEq.symm ▸ P.mul_mem_left c hi
    have hra : r * a ∈ P := (hP.mem_or_mem hmem).resolve_left fun hcP ↦ hc (hPQ hcP)
    exact (hP.mem_or_mem hra).resolve_left fun hrP ↦ hr (hPQ hrP)
  have hleQ : p.comap (algebraMap R S) ≤ Q := fun r hr ↦ by
    by_contra hrQ
    exact hp.1.1.ne_top (Ideal.eq_top_of_isUnit_mem p hr
      (IsLocalization.map_units S (⟨r, hrQ⟩ : Q.primeCompl)))
  refine ⟨⟨⟨hp.1.1.comap _, Ideal.le_comap_map.trans (Ideal.comap_mono hp.1.2)⟩, ?_⟩,
    hleQ, hmap_comap p⟩
  intro P ⟨hP_prime, hJP⟩ hPle
  have hdisj : Disjoint (Q.primeCompl : Set R) (P : Set R) :=
    Set.disjoint_left.mpr fun r hr hrP ↦ hr (hleQ (hPle hrP))
  have hp'_prime : (P.map (algebraMap R S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl S P hP_prime hdisj
  have hp'_le : P.map (algebraMap R S) ≤ p := (Ideal.map_mono hPle).trans (hmap_comap p).le
  have hp_le' : p ≤ P.map (algebraMap R S) := hp.2 ⟨hp'_prime, Ideal.map_mono hJP⟩ hp'_le
  exact (Ideal.comap_mono hp_le').trans (hcomap_map hP_prime (hPle.trans hleQ)).le

private lemma finite_of_forall_affineOpens {Y : Scheme.{u}} [IsNoetherian Y] {T : Set Y}
    (haff : ∀ U : Y.affineOpens, ∃ M : Set (Ideal Γ(Y, U.1)), M.Finite ∧
      (fun z : {y : Y // y ∈ U.1} ↦ (U.2.primeIdealOf z).asIdeal) ''
        {z : {y : Y // y ∈ U.1} | z.1 ∈ T} ⊆ M) : T.Finite := by
  have hcov : (Set.univ : Set Y) ⊆ ⋃ U : Y.affineOpens, (U.1 : Set Y) := fun y _ ↦ by
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hyU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : Y.affineOpens ↦ (U.1 : Set Y))
    (fun U ↦ U.1.isOpen) hcov
  have hU_fin : ∀ U : Y.affineOpens, (T ∩ (U.1 : Set Y)).Finite := fun U ↦ by
    obtain ⟨M, hM, hsub⟩ := haff U
    have hinj : Function.Injective
        (fun z : {y : Y // y ∈ U.1} ↦ (U.2.primeIdealOf z).asIdeal) := fun z₁ z₂ h ↦
      Subtype.ext (by
        have h1 := congrArg U.2.fromSpec (PrimeSpectrum.ext h)
        rwa [U.2.fromSpec_primeIdealOf, U.2.fromSpec_primeIdealOf] at h1)
    refine (((hM.subset hsub).of_finite_image hinj.injOn).image Subtype.val).subset ?_
    rintro y ⟨hyT, hyU⟩; exact ⟨⟨y, hyU⟩, hyT, rfl⟩
  refine (s.finite_toSet.biUnion fun U _ ↦ hU_fin U).subset fun y hy ↦ ?_
  obtain ⟨U, hUs, hyU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact Set.mem_iUnion₂.mpr ⟨U, hUs, hy, hyU⟩

/-- `isolatedCurveLocus S` is finite on any Noetherian scheme `Y`. -/
theorem finite_isolatedCurveLocus [IsNoetherian Y] (S : Closeds Y) :
    (isolatedCurveLocus S).Finite := by
  classical
  refine finite_of_forall_affineOpens fun U ↦ ?_
  let R := Γ(Y, U.1)
  have _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  let J : Ideal R := (Scheme.IdealSheafData.vanishingIdeal S).ideal U
  refine ⟨J.minimalPrimes, J.finite_minimalPrimes_of_isNoetherianRing R, ?_⟩
  rintro _ ⟨⟨y, hyU⟩, hyIso, rfl⟩
  let Q := (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal
  let _ : Algebra R (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hyU).hom.toAlgebra
  have _ : IsLocalization Q.primeCompl (Y.presheaf.stalk y) := U.2.isLocalization_stalk ⟨y, hyU⟩
  have hst : (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y =
      J.map (algebraMap R (Y.presheaf.stalk y)) :=
    (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal_eq_map_germ U y hyU
  have hmin : maximalIdeal (Y.presheaf.stalk y) ∈
      (J.map (algebraMap R (Y.presheaf.stalk y))).minimalPrimes := hst ▸ hyIso.2
  have hcomap := (comap_minimalPrime_atPrime (Q := Q) (S := Y.presheaf.stalk y) hmin).1
  have hQ_eq : (maximalIdeal (Y.presheaf.stalk y)).comap
      (algebraMap R (Y.presheaf.stalk y)) = Q := by
    refine le_antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · by_contra haQ
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ ha
          (IsLocalization.map_units (Y.presheaf.stalk y) (⟨a, haQ⟩ : Q.primeCompl)))
    · change algebraMap R (Y.presheaf.stalk y) a ∈ maximalIdeal (Y.presheaf.stalk y)
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Y.presheaf.stalk y)]
      exact Ideal.mem_map_of_mem _ ha
  change Q ∈ J.minimalPrimes
  exact hQ_eq ▸ hcomap

/-- On a regular Noetherian J-2 surface `Y`, `singularCurveLocus S` is finite for any closed subset
`S` with dense complement. -/
theorem finite_singularCurveLocus [IsRegular Y] [IsNoetherian Y] [IsJ2Scheme Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y} (hS : Dense (S.compl : Set Y)) :
    (singularCurveLocus S).Finite := by
  classical
  refine finite_of_forall_affineOpens fun U ↦ ?_
  let R := Γ(Y, U.1)
  have _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  have _ : TauCeti.Excellence.IsJ2 R := inferInstance
  let J : Ideal R := (Scheme.IdealSheafData.vanishingIdeal S).ideal U
  have hdimR : ringKrullDim R ≤ 2 := by
    rw [ringKrullDim_le_iff_height_le]
    intro Q hQ
    let q : PrimeSpectrum R := ⟨Q, hQ⟩
    let y : Y := U.2.fromSpec q
    have hyU : y ∈ U.1 := U.2.range_fromSpec.le ⟨q, rfl⟩
    have _ : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    have hq_eq : U.2.primeIdealOf ⟨y, hyU⟩ = q :=
      U.2.fromSpec.isOpenEmbedding.injective (U.2.fromSpec_primeIdealOf ⟨y, hyU⟩)
    let _ : Algebra R (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hyU).hom.toAlgebra
    have _ : IsLocalization Q.primeCompl (Y.presheaf.stalk y) := by
      have hloc := U.2.isLocalization_stalk ⟨y, hyU⟩; rwa [hq_eq] at hloc
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height Q (Y.presheaf.stalk y)]
    exact ringKrullDim_stalk_le_two hdim y
  have hfin_P : ∀ P ∈ J.minimalPrimes,
      ({Q : Ideal R | ∃ (hQ : Q.IsPrime) (hPQ : P ≤ Q),
        (⟨Q.map (Ideal.Quotient.mk P),
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Ideal.mk_ker]; exact hPQ)⟩ : PrimeSpectrum (R ⧸ P)) ∉
          TauCeti.Excellence.regularLocus (R ⧸ P)} : Set (Ideal R)).Finite := by
    intro P hP
    have _ : P.IsPrime := hP.1.1
    have _ : TauCeti.Excellence.IsJ1 (R ⧸ P) :=
      TauCeti.Excellence.IsJ2.isJ1_of_finiteType (R := R) (R ⧸ P)
    have hclosed : IsClosed (TauCeti.Excellence.regularLocus (R ⧸ P))ᶜ :=
      (TauCeti.Excellence.IsJ1.isOpen_regularLocus (R := R ⧸ P)).isClosed_compl
    obtain ⟨K, hK⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
    have hK_ne_bot : K ≠ ⊥ := by
      intro hbot
      have hbot_in : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (R ⧸ P)) ∈
          (TauCeti.Excellence.regularLocus (R ⧸ P))ᶜ := by
        rw [hK, hbot]
        intro x hx
        rw [SetLike.mem_coe, Ideal.mem_bot] at hx
        rw [hx]; exact Ideal.zero_mem _
      apply hbot_in
      rw [TauCeti.Excellence.mem_regularLocus]
      let L := Localization.AtPrime (⊥ : Ideal (R ⧸ P))
      have _ : IsFractionRing (R ⧸ P) L := by
        have hEq : (⊥ : Ideal (R ⧸ P)).primeCompl = nonZeroDivisors (R ⧸ P) := by
          ext x; simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
        change IsLocalization (nonZeroDivisors (R ⧸ P)) L
        rw [← hEq]; infer_instance
      let _ : Field L := IsFractionRing.toField (R ⧸ P)
      infer_instance
    have hP_pos_ht : ∃ P₀ : PrimeSpectrum R, P₀ < ⟨P, hP.1.1⟩ := by
      by_contra hno
      push Not at hno
      let q0 : PrimeSpectrum R := ⟨P, hP.1.1⟩
      let y0 : Y := U.2.fromSpec q0
      have hy0U : y0 ∈ U.1 := U.2.range_fromSpec.le ⟨q0, rfl⟩
      have _ : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
      have hq0_eq : U.2.primeIdealOf ⟨y0, hy0U⟩ = q0 :=
        U.2.fromSpec.isOpenEmbedding.injective (U.2.fromSpec_primeIdealOf ⟨y0, hy0U⟩)
      let _ : Algebra R (Y.presheaf.stalk y0) := (Y.presheaf.germ U.1 y0 hy0U).hom.toAlgebra
      have _ : IsLocalization P.primeCompl (Y.presheaf.stalk y0) := by
        have hloc := U.2.isLocalization_stalk ⟨y0, hy0U⟩; rwa [hq0_eq] at hloc
      have _ : IsRegularLocalRing (Y.presheaf.stalk y0) := ‹IsRegular Y›.isRegularLocalRing_stalk y0
      have hP_ht0 : P.height = 0 := by
        rw [Ideal.height_eq_zero_iff]
        refine ⟨⟨hP.1.1, bot_le⟩, fun Q hQ hQP ↦ ?_⟩
        by_contra hnot
        exact hno ⟨Q, hQ.1⟩ (lt_of_le_of_ne hQP fun heq ↦ hnot heq.symm.le)
      have hdim0 : ringKrullDim (Y.presheaf.stalk y0) = 0 := by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Y.presheaf.stalk y0), hP_ht0]; rfl
      have hmax_bot : maximalIdeal (Y.presheaf.stalk y0) = ⊥ := by
        by_contra hne
        have hlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Y.presheaf.stalk y0)) <
            ⟨maximalIdeal _, (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩ :=
          show (⊥ : Ideal _) < maximalIdeal _ from bot_lt_iff_ne_bot.mpr hne
        let ser : LTSeries (PrimeSpectrum (Y.presheaf.stalk y0)) :=
          { length := 1, toFun := ![⟨⊥, Ideal.isPrime_bot⟩,
              ⟨maximalIdeal _, (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩],
            step := fun i ↦ by fin_cases i; exact hlt }
        have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y0) := by
          rw [ringKrullDim, Order.krullDim_eq_iSup_length]
          exact WithBot.coe_le_coe.mpr
            (le_iSup (fun t : LTSeries (PrimeSpectrum _) ↦ (t.length : ℕ∞)) ser)
        rw [hdim0] at h1; exact absurd h1 (by decide)
      have hdense : Dense ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) := by
        simpa [Scheme.IdealSheafData.coe_support_vanishingIdeal] using hS
      have hne_bot := stalkIdeal_ne_bot_of_dense_support_compl hdense y0
      rw [(Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal_eq_map_germ U y0 hy0U] at hne_bot
      have hle_max : J.map (algebraMap R (Y.presheaf.stalk y0)) ≤
          maximalIdeal (Y.presheaf.stalk y0) := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Y.presheaf.stalk y0)]
        exact Ideal.map_mono hP.1.2
      exact hne_bot (le_bot_iff.mp (hmax_bot ▸ hle_max))
    have hdim_quot : ringKrullDim (R ⧸ P) ≤ 1 := by
      obtain ⟨P₀, hP₀_lt⟩ := hP_pos_ht
      have _ : Nonempty (PrimeSpectrum R) := ⟨P₀⟩
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      change ((⨆ s : LTSeries (PrimeSpectrum (R ⧸ P)), (s.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤
        (1 : ℕ∞)
      rw [WithBot.coe_le_coe]
      refine iSup_le fun s ↦ ?_
      by_contra hgt
      have hs2 : 2 ≤ s.length :=
        Nat.succ_le_of_lt (Nat.cast_lt.mp (not_le.mp hgt))
      let q₀ : PrimeSpectrum R := ⟨(s ⟨0, by omega⟩).asIdeal.comap (Ideal.Quotient.mk P),
        (s ⟨0, by omega⟩).isPrime.comap _⟩
      let q₁ : PrimeSpectrum R := ⟨(s ⟨1, by omega⟩).asIdeal.comap (Ideal.Quotient.mk P),
        (s ⟨1, by omega⟩).isPrime.comap _⟩
      let q₂ : PrimeSpectrum R := ⟨(s ⟨2, by omega⟩).asIdeal.comap (Ideal.Quotient.mk P),
        (s ⟨2, by omega⟩).isPrime.comap _⟩
      have hP_le0 : (⟨P, hP.1.1⟩ : PrimeSpectrum R) ≤ q₀ := fun a ha ↦ by
        change Ideal.Quotient.mk P a ∈ (s ⟨0, by omega⟩).asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact (s ⟨0, by omega⟩).asIdeal.zero_mem
      have hlt0 : P₀ < q₀ := lt_of_lt_of_le hP₀_lt hP_le0
      have hstep : ∀ (i : Fin s.length),
          (⟨(s i.castSucc).asIdeal.comap (Ideal.Quotient.mk P),
              (s i.castSucc).isPrime.comap _⟩ : PrimeSpectrum R) <
            ⟨(s i.succ).asIdeal.comap (Ideal.Quotient.mk P),
              (s i.succ).isPrime.comap _⟩ := fun i ↦ by
        have hst := s.step i
        refine lt_of_le_of_ne (Ideal.comap_mono hst.le) fun heq ↦ hst.ne (PrimeSpectrum.ext ?_)
        rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (s i.castSucc).asIdeal,
          ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (s i.succ).asIdeal]
        exact congrArg (Ideal.map (Ideal.Quotient.mk P)) (congrArg PrimeSpectrum.asIdeal heq)
      have hlt1 : q₀ < q₁ := hstep ⟨0, by omega⟩
      have hlt2 : q₁ < q₂ := hstep ⟨1, by omega⟩
      let serR : LTSeries (PrimeSpectrum R) :=
        { length := 3, toFun := ![P₀, q₀, q₁, q₂], step := fun i ↦ by fin_cases i <;> assumption }
      have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim R := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun t : LTSeries (PrimeSpectrum R) ↦ (t.length : ℕ∞)) serR)
      exact absurd (h3.trans hdimR) (by decide)
    have hsub_K : (fun Q : Ideal R ↦ Q.map (Ideal.Quotient.mk P)) ''
        {Q : Ideal R | ∃ (hQ : Q.IsPrime) (hPQ : P ≤ Q),
          (⟨Q.map (Ideal.Quotient.mk P),
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
              (by rw [Ideal.mk_ker]; exact hPQ)⟩ : PrimeSpectrum (R ⧸ P)) ∉
            TauCeti.Excellence.regularLocus (R ⧸ P)} ⊆ K.minimalPrimes := by
      rintro _ ⟨Q, ⟨hQ, hPQ, hQ_not⟩, rfl⟩
      have hQ'_prime : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hPQ)
      have hKQ' : K ≤ Q.map (Ideal.Quotient.mk P) := by
        have hm : (⟨Q.map (Ideal.Quotient.mk P), hQ'_prime⟩ : PrimeSpectrum (R ⧸ P)) ∈
            PrimeSpectrum.zeroLocus (K : Set (R ⧸ P)) := hK ▸ hQ_not
        exact hm
      refine ⟨⟨hQ'_prime, hKQ'⟩, fun L ⟨hL_prime, hKL⟩ hLQ ↦ ?_⟩
      by_contra hnot
      have hL_ne_bot : L ≠ ⊥ := fun h0 ↦ hK_ne_bot (le_bot_iff.mp (h0 ▸ hKL))
      have hlt1 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (R ⧸ P)) < ⟨L, hL_prime⟩ :=
        show (⊥ : Ideal (R ⧸ P)) < L from bot_lt_iff_ne_bot.mpr hL_ne_bot
      have hlt2 : (⟨L, hL_prime⟩ : PrimeSpectrum (R ⧸ P)) <
          ⟨Q.map (Ideal.Quotient.mk P), hQ'_prime⟩ :=
        lt_of_le_of_ne hLQ fun heq ↦ hnot heq.symm.le
      let ser : LTSeries (PrimeSpectrum (R ⧸ P)) :=
        { length := 2
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨L, hL_prime⟩,
            ⟨Q.map (Ideal.Quotient.mk P), hQ'_prime⟩]
          step := fun i ↦ by fin_cases i <;> assumption }
      have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun t : LTSeries (PrimeSpectrum (R ⧸ P)) ↦ (t.length : ℕ∞)) ser)
      exact absurd (h2.trans hdim_quot) (by decide)
    refine ((K.finite_minimalPrimes_of_isNoetherianRing (R ⧸ P)).subset hsub_K).of_finite_image
      fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ ?_
    have hcomap : ∀ Q : Ideal R, P ≤ Q →
        (Q.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = Q := fun Q hPQ ↦ by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      change Q ⊔ RingHom.ker (Ideal.Quotient.mk P) = Q
      rw [Ideal.mk_ker, sup_eq_left.mpr hPQ]
    have h1 := hcomap Q₁ hQ₁.2.1
    have h2 := hcomap Q₂ hQ₂.2.1
    dsimp only at heq
    rw [← h1, ← h2, heq]
  let M : Set (Ideal R) := ⋃ P ∈ J.minimalPrimes,
    {Q : Ideal R | ∃ (hQ : Q.IsPrime) (hPQ : P ≤ Q),
      (⟨Q.map (Ideal.Quotient.mk P),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hPQ)⟩ : PrimeSpectrum (R ⧸ P)) ∉
        TauCeti.Excellence.regularLocus (R ⧸ P)}
  have hM_fin : M.Finite := (J.finite_minimalPrimes_of_isNoetherianRing R).biUnion hfin_P
  have hsub : (fun z : {y : Y // y ∈ U.1} ↦ (U.2.primeIdealOf z).asIdeal) ''
      {z : {y : Y // y ∈ U.1} | z.1 ∈ singularCurveLocus S} ⊆ M := by
    rintro _ ⟨⟨y, hyU⟩, hySing, rfl⟩
    let Q := (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal
    let _ : Algebra R (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hyU).hom.toAlgebra
    have _ : IsLocalization Q.primeCompl (Y.presheaf.stalk y) := U.2.isLocalization_stalk ⟨y, hyU⟩
    obtain ⟨p, hp_min, hp_sing⟩ := hySing.2
    have hst : (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y =
        J.map (algebraMap R (Y.presheaf.stalk y)) :=
      (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal_eq_map_germ U y hyU
    obtain ⟨hP_min, hPQ, hP_map⟩ := comap_minimalPrime_atPrime (Q := Q) (S := Y.presheaf.stalk y)
      (hst ▸ hp_min)
    let P := p.comap (algebraMap R (Y.presheaf.stalk y))
    have _ : P.IsPrime := hP_min.1.1
    refine Set.mem_iUnion₂.mpr ⟨P, hP_min, (U.2.primeIdealOf ⟨y, hyU⟩).isPrime, hPQ,
      fun hreg ↦ hp_sing ?_⟩
    rw [TauCeti.Excellence.mem_regularLocus] at hreg
    let qbar : Ideal (R ⧸ P) := Q.map (Ideal.Quotient.mk P)
    have _ : qbar.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPQ)
    let f : (R ⧸ P) →+* (Y.presheaf.stalk y ⧸ p) :=
      Ideal.Quotient.lift P ((Ideal.Quotient.mk p).comp (algebraMap R (Y.presheaf.stalk y)))
        fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha
    let _ : Algebra (R ⧸ P) (Y.presheaf.stalk y ⧸ p) := f.toAlgebra
    have hloc_quot : IsLocalization qbar.primeCompl (Y.presheaf.stalk y ⧸ p) := by
      rw [isLocalization_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨xbar, hxbar⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
        have hxQ : x ∉ Q := fun hxQ ↦ hxbar (Ideal.mem_map_of_mem _ hxQ)
        exact (IsLocalization.map_units (Y.presheaf.stalk y) (⟨x, hxQ⟩ : Q.primeCompl)).map
          (Ideal.Quotient.mk p)
      · intro z
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj Q.primeCompl w
        have hs_bar : Ideal.Quotient.mk P s.1 ∈ qbar.primeCompl := fun hmem ↦ by
          obtain ⟨b, hbQ, hsb⟩ :=
            (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem
          have hdiff : b - s.1 ∈ P := Ideal.Quotient.eq.mp hsb
          exact s.2 (by
            have : s.1 = b - (b - s.1) := by ring
            rw [this]; exact Q.sub_mem hbQ (hPQ hdiff))
        refine ⟨(Ideal.Quotient.mk P a, ⟨Ideal.Quotient.mk P s.1, hs_bar⟩), ?_⟩
        change Ideal.Quotient.mk p w * Ideal.Quotient.mk p (algebraMap R _ s.1) =
          Ideal.Quotient.mk p (algebraMap R _ a)
        rw [← map_mul, has]
      · intro x₁ x₂ hx
        obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
        obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
        have hdiff : algebraMap R (Y.presheaf.stalk y) (a₁ - a₂) ∈ p := by
          rw [map_sub]; exact Ideal.Quotient.eq.mp hx
        rw [← hP_map] at hdiff
        obtain ⟨⟨⟨b, hbP⟩, ⟨s, hsQ⟩⟩, hbs⟩ :=
          (IsLocalization.mem_map_algebraMap_iff Q.primeCompl (Y.presheaf.stalk y)).mp hdiff
        have hmul : algebraMap R (Y.presheaf.stalk y) (s * (a₁ - a₂)) =
            algebraMap R (Y.presheaf.stalk y) b := by rw [map_mul, mul_comm]; exact hbs
        obtain ⟨⟨c, hcQ⟩, hcEq⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hmul
        have hcsQ : c * s ∉ Q := (U.2.primeIdealOf ⟨y, hyU⟩).isPrime.mul_notMem hcQ hsQ
        have hcs_bar : Ideal.Quotient.mk P (c * s) ∈ qbar.primeCompl := fun hmem ↦ by
          obtain ⟨d, hdQ, hcd⟩ :=
            (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem
          have hsub : d - c * s ∈ P := Ideal.Quotient.eq.mp hcd
          exact hcsQ (by
            have : c * s = d - (d - c * s) := by ring
            rw [this]; exact Q.sub_mem hdQ (hPQ hsub))
        refine ⟨⟨Ideal.Quotient.mk P (c * s), hcs_bar⟩, ?_⟩
        rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
        have hmem : c * s * a₁ - c * s * a₂ = c * (s * (a₁ - a₂)) := by ring
        rw [hmem, hcEq]; exact P.mul_mem_left c hbP
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv qbar.primeCompl (Localization.AtPrime qbar)
        (Y.presheaf.stalk y ⧸ p)).toRingEquiv
  exact ⟨M, hM_fin, hsub⟩

/-- Transparent N-1 curve hypothesis on stalks of `Y`, matching `HasN1Curves Y`. -/
@[expose]
def HasN1StalkCurves (Y : Scheme.{u}) : Prop :=
  ∀ (y : Y) (p : Ideal (Y.presheaf.stalk y)),
    p.IsPrime → ringKrullDim (Y.presheaf.stalk y ⧸ p) ≤ 1 →
      TauCeti.Ring.IsN1 (Y.presheaf.stalk y ⧸ p)

/-- Under `Dense (S.compl)`, `NoIsolatedPoints S`, and `HasN1StalkCurves Y`, `stalkDelta S y ≠ 0`
iff `y ∈ singularCurveLocus S`. -/
theorem mem_support_stalkDelta_iff [IsRegular Y] (hN1 : HasN1StalkCurves Y)
    {S : Closeds Y} (hS : Dense (S.compl : Set Y)) (hnoIso : NoIsolatedPoints S) (y : Y) :
    y ∈ Function.support (stalkDelta S) ↔ y ∈ singularCurveLocus S := by
  classical
  rw [Function.mem_support, stalkDelta]
  by_cases hco : Order.coheight y = 2
  · simp only [hco, ↓reduceIte, mem_singularCurveLocus_iff, true_and]
    let A := Y.presheaf.stalk y
    let I := (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y
    have _ : IsRegularLocalRing A := ‹IsRegular Y›.isRegularLocalRing_stalk y
    have hdimA : ringKrullDim A = 2 := by rw [ringKrullDim_stalk_eq_coheight, hco]; rfl
    have hI_ne_bot : I ≠ ⊥ := by
      have hdense : Dense ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) := by
        simpa [Scheme.IdealSheafData.coe_support_vanishingIdeal] using hS
      exact stalkIdeal_ne_bot_of_dense_support_compl hdense y
    have hp_props : ∀ p ∈ I.minimalPrimes,
        p.IsPrime ∧ ringKrullDim (A ⧸ p) = 1 ∧ TauCeti.Ring.IsN1 (A ⧸ p) := fun p hp ↦ by
      have _ : p.IsPrime := hp.1.1
      have hp_bot : p ≠ ⊥ := fun h0 ↦ hI_ne_bot (le_bot_iff.mp (h0 ▸ hp.1.2))
      have hp_max : p ≠ maximalIdeal A := fun hmax ↦
        Set.eq_empty_iff_forall_notMem.mp hnoIso y ⟨hco, hmax ▸ hp⟩
      have ⟨_, hp_dim⟩ := height_and_dim_quotient_of_prime_dim_two hdimA hp_bot hp_max
      exact ⟨hp.1.1, hp_dim, hN1 y p hp.1.1 hp_dim.le⟩
    rw [ne_eq, Finset.sum_eq_zero_iff]
    push Not
    constructor
    · rintro ⟨p, hpF, hp_ne⟩
      have hp : p ∈ I.minimalPrimes :=
        (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hpF
      obtain ⟨_, hp_dim, _⟩ := hp_props p hp
      have _ : IsLocalRing (A ⧸ p) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
      refine ⟨p, hp, fun hreg ↦ hp_ne ?_⟩
      exact (deltaInvariant_eq_zero_iff_isRegularLocalRing hp_dim).mpr hreg
    · rintro ⟨p, hp, hp_sing⟩
      obtain ⟨_, hp_dim, _⟩ := hp_props p hp
      have _ : IsLocalRing (A ⧸ p) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
      refine ⟨p, (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mpr hp, fun h0 ↦ ?_⟩
      exact hp_sing ((deltaInvariant_eq_zero_iff_isRegularLocalRing hp_dim).mp h0)
  · simp [hco]

/-- An open `V ⊆ Y` where `(vanishingIdeal S)|_V` is RNC avoids both `isolatedCurveLocus S` and
`singularCurveLocus S`. -/
theorem notMem_isolated_and_singular_of_rnc [IsRegular Y]
    {S : Closeds Y} {V : Y.Opens}
    (hV : ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings)
    {y : Y} (hyV : y ∈ V) :
    y ∉ isolatedCurveLocus S ∧ y ∉ singularCurveLocus S := by
  have hRNC : IsLocalRNC ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y) := by
    have hnot := notMem_nonRNCLocus_of_isRegularNormalCrossings_comap hV hyV
    rw [mem_nonRNCLocus_iff] at hnot
    exact not_not.mp hnot
  have _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  constructor
  · rintro ⟨hco, hmax⟩
    have hdimA : ringKrullDim (Y.presheaf.stalk y) = 2 := by
      rw [ringKrullDim_stalk_eq_coheight, hco]; rfl
    have hreg := regularCurve_of_mem_minimalPrimes_of_isLocalRNC hRNC hmax
    obtain ⟨t, -, -, ht⟩ := (regularCurve_iff _).mp hreg
    exact IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdimA ▸ by decide)
      ⟨⟨t, ht⟩⟩
  · rintro ⟨_, p, hp, hsing⟩
    have hreg := regularCurve_of_mem_minimalPrimes_of_isLocalRNC hRNC hp
    obtain ⟨t, htm, ht2, rfl⟩ := (regularCurve_iff p).mp hreg
    exact hsing (IsRegularLocalRing.quotient_span_singleton htm ht2)

end GlobalLoci

/-! ### 3. Point-Blowup Chart and Away-from-Center Helpers -/

section BlowupHelpers

private lemma ofIdealTop_ideal_top {R : CommRingCat.{u}} (K : Ideal Γ(Spec R, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop K).ideal ⟨⊤, isAffineOpen_top _⟩ = K := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  have hid : (Spec R).presheaf.map (homOfLE (le_top : ⊤ ≤ ⊤)).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [hid]
  exact Ideal.map_id K

private lemma comap_ofIdealTop_SpecMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : Ideal R) :
    (Scheme.IdealSheafData.ofIdealTop
      (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)).comap (Spec.map (CommRingCat.ofHom φ)) =
    Scheme.IdealSheafData.ofIdealTop
      ((L.map φ).map (Scheme.ΓSpecIso (.of S)).inv.hom) := by
  let J := Scheme.IdealSheafData.ofIdealTop (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)
  let f := Spec.map (CommRingCat.ofHom φ)
  refine idealSheafData_eq_of_ideal_top ?_
  rw [Scheme.IdealSheafData.ideal_comap_of_le J f ⟨⊤, isAffineOpen_top _⟩
    ⟨⊤, isAffineOpen_top _⟩ le_top, ofIdealTop_ideal_top, ofIdealTop_ideal_top]
  have happ : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app (U := ⊤)
  rw [happ, Ideal.map_map, Ideal.map_map]
  refine congrArg (Ideal.map · L) ?_
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom =
    (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv).hom
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

/-- Stalk ring isomorphism along an affine chart `φ : Spec B ⟶ Z` over `Y.fromSpecStalk y`. -/
theorem exists_stalk_equiv_of_chart {Y Z : Scheme.{u}} {y : Y}
    {B : Type u} [CommRing B] [Algebra (Y.presheaf.stalk y) B]
    (π : Z ⟶ Y) (φ : Spec (.of B) ⟶ Z)
    (hcomp : φ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) B)) ≫
      Y.fromSpecStalk y)
    (hiso_stalk : ∀ p : Spec (.of B), IsIso (φ.stalkMap p))
    (I : Y.IdealSheafData) (p : Spec (.of B)) [p.asIdeal.IsPrime] :
    ∃ e : Localization.AtPrime p.asIdeal ≃+* Z.presheaf.stalk (φ p),
      (((I.stalkIdeal y).map (algebraMap (Y.presheaf.stalk y) B)).map
          (algebraMap B (Localization.AtPrime p.asIdeal))).map e.toRingHom =
        (I.comap π).stalkIdeal (φ p) := by
  let A := Y.presheaf.stalk y
  have hcomap_eq : (I.comap π).comap φ =
      Scheme.IdealSheafData.ofIdealTop
        (((I.stalkIdeal y).map (algebraMap A B)).map (Scheme.ΓSpecIso (.of B)).inv.hom) := by
    rw [← Scheme.IdealSheafData.comap_comp, hcomp, Scheme.IdealSheafData.comap_comp,
      comap_fromSpecStalk_eq_ofIdealTop I y]
    exact comap_ofIdealTop_SpecMap (algebraMap A B) (I.stalkIdeal y)
  let e₁ : Localization.AtPrime p.asIdeal ≃+* (Spec (.of B)).presheaf.stalk p :=
    (Spec.stalkIso (.of B) p).symm.commRingCatIsoToRingEquiv
  let K : Ideal B := (I.stalkIdeal y).map (algebraMap A B)
  have he₁ : (K.map (algebraMap B (Localization.AtPrime p.asIdeal))).map e₁.toRingHom =
      ((I.comap π).comap φ).stalkIdeal p := by
    rw [hcomap_eq, Scheme.IdealSheafData.stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ p
      (Opens.mem_top _), ofIdealTop_ideal_top]
    change (K.map (algebraMap B (Localization.AtPrime p.asIdeal))).map e₁.toRingHom =
      (K.map (Scheme.ΓSpecIso (.of B)).inv.hom).map
        ((Spec (.of B)).presheaf.germ ⊤ p (Opens.mem_top _)).hom
    conv_lhs => rw [Ideal.map_map]
    conv_rhs => rw [Ideal.map_map]
    refine congrArg (fun g : B →+* (Spec (.of B)).presheaf.stalk p ↦ K.map g) ?_
    exact congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := .of B) p)
  have _ : IsIso (φ.stalkMap p) := hiso_stalk p
  let eφ : Z.presheaf.stalk (φ p) ≃+* (Spec (.of B)).presheaf.stalk p :=
    (asIso (φ.stalkMap p)).commRingCatIsoToRingEquiv
  have hinv : (((I.comap π).comap φ).stalkIdeal p).map eφ.symm.toRingHom =
      (I.comap π).stalkIdeal (φ p) := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap, Ideal.map_map]
    have hcomp_id : eφ.symm.toRingHom.comp (φ.stalkMap p).hom = RingHom.id _ := by
      ext z; exact show eφ.symm (eφ z) = z from eφ.symm_apply_apply z
    rw [hcomp_id, Ideal.map_id]
  refine ⟨e₁.trans eφ.symm, ?_⟩
  have htr : (e₁.trans eφ.symm).toRingHom = eφ.symm.toRingHom.comp e₁.toRingHom := rfl
  rw [htr, ← Ideal.map_map, he₁, hinv]

theorem isMaximal_of_ringKrullDim_atPrime_eq_two {B : Type u} [CommRing B]
    (hdimB : ringKrullDim B ≤ 2) {P : Ideal B} [hP : P.IsPrime]
    (hdimP : ringKrullDim (Localization.AtPrime P) = 2) : P.IsMaximal := by
  refine ⟨hP.ne_top, fun Q hPQ ↦ ?_⟩
  by_contra hne_top
  obtain ⟨M, hM_max, hQM⟩ := Ideal.exists_le_maximal Q hne_top
  have hhtP : P.height = 2 := by
    have h := IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)
    rw [hdimP] at h; exact WithBot.coe_injective h.symm
  have _ : M.IsPrime := hM_max.isPrime
  have hle1 : P.height + 1 ≤ M.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_lt_of_le hPQ hQM)
  have hMle : M.height ≤ 2 :=
    WithBot.coe_le_coe.mp ((ringKrullDim_le_iff_height_le 2).mp hdimB hM_max.isPrime)
  rw [hhtP] at hle1; exact absurd (hle1.trans hMle) (by decide)

private lemma eqToIso_proj_toSpecCoeff {A : Type u} [CommRing A] {I₁ I₂ : Ideal A} (h : I₁ = I₂) :
    (eqToIso (congrArg (fun K ↦ Proj (grade K)) h)).hom ≫ Proj.toSpecCoeff (grade I₂) =
      Proj.toSpecCoeff (grade I₁) := by
  subst h; exact Category.id_comp _

private lemma affineBlowupι_comp_toSpecCoeff {A : Type u} [CommRing A] [IsLocalRing A]
    {a : A} (ha : a ∈ maximalIdeal A) :
    TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a) ha ≫
      Proj.toSpecCoeff (grade (maximalIdeal A)) =
    Spec.map (CommRingCat.ofHom
      (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a)))) := by
  rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra,
    TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]

private lemma mem_asIdeal_of_affineBlowupι_over_maximalIdeal {A : Type u} [CommRing A]
    [IsLocalRing A] {a : A} (ha : a ∈ maximalIdeal A)
    {p : PrimeSpectrum ((maximalIdeal A).affineBlowup a (Localization.Away a))}
    (hp : Proj.toSpecCoeff (grade (maximalIdeal A))
      (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a) ha p) =
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩)
    {b : A} (hb : b ∈ maximalIdeal A) :
    algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a)) b ∈ p.asIdeal := by
  have hover : Spec.map (CommRingCat.ofHom (algebraMap A _)) p =
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ :=
    (congrArg (fun f ↦ f p) (affineBlowupι_comp_toSpecCoeff ha)).symm.trans hp
  have hcomap : p.asIdeal.comap (algebraMap A _) = maximalIdeal A :=
    congrArg PrimeSpectrum.asIdeal hover
  exact Ideal.mem_comap.mp (hcomap.symm ▸ hb)

private lemma affineBlowupι_ne_infinity {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdimA : ringKrullDim A = 2) {x y₀ : A} (hxy : Ideal.span {x, y₀} = maximalIdeal A)
    (hxm : x ∈ maximalIdeal A) (hym : y₀ ∈ maximalIdeal A)
    (p : PrimeSpectrum ((maximalIdeal A).affineBlowup x (Localization.Away x))) :
    TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away x) hxm p ≠
      TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym
        (⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩ :
          PrimeSpectrum ((maximalIdeal A).affineBlowup y₀ (Localization.Away y₀))) := by
  intro hι_eq
  let p_inf : PrimeSpectrum ((maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)) :=
    ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
  have hmem : TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym p_inf ∈
      Proj.basicOpen (grade (maximalIdeal A)) (reesAlgebra.monomialDegreeOne hxm) := by
    rw [← hι_eq, ← TauCeti.AlgebraicGeometry.opensRange_affineBlowupι
      (S := Localization.Away x) hxm]
    exact ⟨p, rfl⟩
  have hp_mem : p_inf ∈ TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym ⁻¹ᵁ
      Proj.basicOpen (grade (maximalIdeal A)) (reesAlgebra.monomialDegreeOne hxm) := hmem
  rw [TauCeti.AlgebraicGeometry.affineBlowupι_preimage_basicOpen] at hp_mem
  refine hp_mem (show (⟨divBy x y₀, Ideal.divBy_mem_affineBlowup hxm⟩ :
      (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)) ∈ infinityIdeal hxy from ?_)
  rw [infinityIdeal_eq_span hxy]; exact Ideal.subset_span (Or.inr rfl)

private lemma proj_maximalIdeal_fiber_cover {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdimA : ringKrullDim A = 2) {x y₀ : A} (hxy : Ideal.span {x, y₀} = maximalIdeal A)
    (hxm : x ∈ maximalIdeal A) (hym : y₀ ∈ maximalIdeal A)
    (w : Proj (grade (maximalIdeal A)))
    (hw_over : Proj.toSpecCoeff (grade (maximalIdeal A)) w =
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩) :
    (∃ p : PrimeSpectrum ((maximalIdeal A).affineBlowup x (Localization.Away x)),
      TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away x) hxm p = w ∧
      algebraMap A _ x ∈ p.asIdeal) ∨
    TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym
      (⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩ :
        PrimeSpectrum ((maximalIdeal A).affineBlowup y₀ (Localization.Away y₀))) = w := by
  let ι₁ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away x) hxm
  let ι₂ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym
  by_cases hwx : w ∈ ι₁.opensRange
  · obtain ⟨p, hp⟩ := hwx
    exact Or.inl ⟨p, hp, mem_asIdeal_of_affineBlowupι_over_maximalIdeal hxm
      ((congrArg (Proj.toSpecCoeff (grade (maximalIdeal A))) hp).trans hw_over) hxm⟩
  · right
    let s_fin : Fin 2 → A := ![x, y₀]
    have hs_fin : Ideal.span (Set.range s_fin) = maximalIdeal A := by
      rw [show Set.range s_fin = {x, y₀} by ext a; simp [s_fin, or_comm]]; exact hxy
    have hcov :=
      TauCeti.AlgebraicGeometry.iSup_opensRange_affineBlowupι (I := maximalIdeal A) hs_fin
    have hw_cov : w ∈ ⨆ i : Fin 2,
        (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away (s_fin i))
          (hs_fin ▸ Ideal.subset_span (Set.mem_range_self i))).opensRange := by
      rw [hcov]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hw_cov
    have hwy : w ∈ ι₂.opensRange := by fin_cases i; exacts [False.elim (hwx hi), hi]
    obtain ⟨q, hq⟩ := hwy
    have hq_eq : q = ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩ := by
      refine PrimeSpectrum.ext ?_
      have hle : infinityIdeal hxy ≤ q.asIdeal := by
        rw [infinityIdeal_eq_span hxy, Ideal.span_le]
        rintro b (hb | hb)
        · rw [SetLike.mem_coe, hb]
          exact mem_asIdeal_of_affineBlowupι_over_maximalIdeal hym
            ((congrArg (Proj.toSpecCoeff (grade (maximalIdeal A))) hq).trans hw_over) hym
        · rw [SetLike.mem_coe, hb]
          by_contra hnot
          apply hwx
          rw [TauCeti.AlgebraicGeometry.opensRange_affineBlowupι (S := Localization.Away x) hxm,
            ← hq]
          change q ∈ ι₂ ⁻¹ᵁ Proj.basicOpen (grade (maximalIdeal A))
            (reesAlgebra.monomialDegreeOne hxm)
          rw [TauCeti.AlgebraicGeometry.affineBlowupι_preimage_basicOpen]
          exact hnot
      exact ((isMaximal_infinityIdeal hdimA hxy).eq_of_le q.isPrime.ne_top hle).symm
    exact (congrArg ι₂ hq_eq).symm.trans hq

/-- Two-chart covering of the closed fiber `π⁻¹(y)` of a closed-point blowup of a regular surface.
-/
theorem pointBlowup_two_charts {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy_co : Order.coheight y = 2)
    (hdimA : ringKrullDim (Y.presheaf.stalk y) = 2)
    {x y₀ : Y.presheaf.stalk y}
    (hxy : Ideal.span {x, y₀} = maximalIdeal (Y.presheaf.stalk y)) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
    let J := pointIdeal Y y hyc
    let A := Y.presheaf.stalk y
    let _ : IsRegularLocalRing A := ‹IsRegular Y›.isRegularLocalRing_stalk y
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let By := (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)
    let p_inf : PrimeSpectrum By :=
      ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
    ∃ (φ₁ : Spec (.of Bx) ⟶ J.blowup) (φ₂ : Spec (.of By) ⟶ J.blowup),
      (φ₁ ≫ J.blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap A Bx)) ≫ Y.fromSpecStalk y) ∧
      (φ₂ ≫ J.blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap A By)) ≫ Y.fromSpecStalk y) ∧
      (∀ p : Spec (.of Bx), IsIso (φ₁.stalkMap p)) ∧
      (∀ p : Spec (.of By), IsIso (φ₂.stalkMap p)) ∧
      Function.Injective φ₁ ∧
      (∀ p : PrimeSpectrum Bx, φ₁ p ≠ φ₂ p_inf) ∧
      (∀ z : J.blowup, J.blowupToBase z = y →
        (∃ p : PrimeSpectrum Bx, φ₁ p = z ∧ algebraMap A Bx x ∈ p.asIdeal) ∨ φ₂ p_inf = z) := by
  intro hyc J A _ Bx By p_inf
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y₀ ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let ι₁ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away x) hxm
  let ι₂ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym
  let eJ : Proj (grade (maximalIdeal A)) ≅ Proj (grade (J.stalkIdeal y)) :=
    eqToIso (congrArg (fun K ↦ Proj (grade K)) (stalkIdeal_pointIdeal_self Y y hyc).symm)
  let ψ : Proj (grade (maximalIdeal A)) ⟶ J.blowup := eJ.hom ≫ blowupStalkChart J y
  have heJ_proj : eJ.hom ≫ Proj.toSpecCoeff (grade (J.stalkIdeal y)) =
      Proj.toSpecCoeff (grade (maximalIdeal A)) :=
    eqToIso_proj_toSpecCoeff (stalkIdeal_pointIdeal_self Y y hyc).symm
  have hψ_comp : ψ ≫ J.blowupToBase =
      Proj.toSpecCoeff (grade (maximalIdeal A)) ≫ Y.fromSpecStalk y := by
    dsimp only [ψ]
    rw [Category.assoc, blowupStalkChart_comp_blowupToBase, ← Category.assoc, heJ_proj]
  have hψ_stalk : ∀ w, IsIso (ψ.stalkMap w) := fun w ↦ by
    dsimp only [ψ]; rw [Scheme.Hom.stalkMap_comp]
    exact isIso_comp_of (isIso_stalkMap_blowupStalkChart J y _) inferInstance
  have hψ_inj : Function.Injective ψ :=
    (blowupStalkChart_injective J y).comp
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso eJ)).injective
  refine ⟨ι₁ ≫ ψ, ι₂ ≫ ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hψ_comp, ← Category.assoc, affineBlowupι_comp_toSpecCoeff]
  · rw [Category.assoc, hψ_comp, ← Category.assoc, affineBlowupι_comp_toSpecCoeff]
  · intro p; rw [Scheme.Hom.stalkMap_comp]
    exact isIso_comp_of (hψ_stalk _)
      (((IsOpenImmersion.iff_isIso_stalkMap (f := ι₁)).mp inferInstance).2 p)
  · intro p; rw [Scheme.Hom.stalkMap_comp]
    exact isIso_comp_of (hψ_stalk _)
      (((IsOpenImmersion.iff_isIso_stalkMap (f := ι₂)).mp inferInstance).2 p)
  · exact hψ_inj.comp ι₁.isOpenEmbedding.injective
  · intro p heq
    exact affineBlowupι_ne_infinity hdimA hxy hxm hym p (hψ_inj heq)
  · intro z hz
    obtain ⟨w₀, hw₀z, hw₀_over⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq J y hz
    let w : Proj (grade (maximalIdeal A)) := eJ.inv w₀
    have heJw : eJ.hom w = w₀ :=
      congrArg (fun f : Proj (grade (J.stalkIdeal y)) ⟶ Proj (grade (J.stalkIdeal y)) ↦ f w₀)
        eJ.inv_hom_id
    have hw_over : Proj.toSpecCoeff (grade (maximalIdeal A)) w =
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ :=
      (congrArg (fun f ↦ f w) heJ_proj).symm.trans
        ((congrArg (Proj.toSpecCoeff (grade (J.stalkIdeal y))) heJw).trans hw₀_over)
    rcases proj_maximalIdeal_fiber_cover hdimA hxy hxm hym w hw_over with ⟨p, hp, hxp⟩ | hpinf
    · exact Or.inl ⟨p, (congrArg ψ hp).trans ((congrArg (blowupStalkChart J y) heJw).trans hw₀z),
        hxp⟩
    · exact Or.inr ((congrArg ψ hpinf).trans ((congrArg (blowupStalkChart J y) heJw).trans hw₀z))

/-- Pullback of a closed subset `S` containing `y` along a point blowup at `y`, together with
away-from-center stalk isomorphisms and bijection away from `y`. -/
theorem pointBlowup_totalTransform_setup {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y} (hS : Dense (S.compl : Set Y))
    {y : Y} (hyS : y ∈ (S : Set Y)) (hy_co : Order.coheight y = 2) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
    let J := pointIdeal Y y hyc
    let π := J.blowupToBase
    let S' : Closeds J.blowup := ⟨π ⁻¹' (S : Set Y) ∪ π.exceptionalLocus,
      (S.isClosed.preimage π.continuous).union π.isClosed_exceptionalLocus⟩
    Dense (S'.compl : Set J.blowup) ∧
    Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap π).radical ∧
    (∀ z : J.blowup, π z ≠ y →
      ∃ e : Y.presheaf.stalk (π z) ≃+* J.blowup.presheaf.stalk z,
        ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal (π z)).map e.toRingHom =
          (Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal z) ∧
    (∀ {z₁ z₂ : J.blowup}, π z₁ ≠ y → π z₂ ≠ y → π z₁ = π z₂ → z₁ = z₂) ∧
    (∀ {w : Y}, w ≠ y → ∃ z : J.blowup, π z = w) := by
  intro hyc J π S'
  have hS'_eq_pre : (S' : Set J.blowup) = π ⁻¹' (S : Set Y) := by
    ext z; simp only [S', Closeds.coe_mk, Set.mem_union, Set.mem_preimage]
    rw [exceptionalLocus_pointBlowupToBase hdim hy_co, Scheme.IdealSheafData.support_comap]
    change (π z ∈ (S : Set Y) ∨ π z ∈ (J.support : Set Y)) ↔ π z ∈ (S : Set Y)
    rw [support_pointIdeal Y y hyc, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim id (fun hzy ↦ hzy ▸ hyS), Or.inl⟩
  have hsupp_eq : ((Scheme.IdealSheafData.vanishingIdeal S).comap π).support = S' := Closeds.ext (by
    rw [hS'_eq_pre, Scheme.IdealSheafData.support_comap]; ext z
    change π z ∈ ((Scheme.IdealSheafData.vanishingIdeal S).support : Set Y) ↔ π z ∈ (S : Set Y)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal])
  have hS'_dense : Dense (S'.compl : Set J.blowup) := by
    have hI_dense : Dense ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) := by
      simpa [Scheme.IdealSheafData.coe_support_vanishingIdeal] using hS
    have h1 := dense_support_compl_pointBlowup hdim hI_dense hy_co
    dsimp only at h1; rwa [hsupp_eq] at h1
  have hvan_eq : Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap π).radical := by
    rw [← hsupp_eq, Scheme.IdealSheafData.vanishingIdeal_support]
  let Ucompl : Y.Opens := ⟨{y}ᶜ, hyc.isOpen_compl⟩
  have hiso_U : IsIso (π ∣_ Ucompl) :=
    J.isIso_blowupToBase_restrict_of_disjoint_support
      (by rw [support_pointIdeal Y y hyc]; exact disjoint_compl_left)
  let hHomeo := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (π ∣_ Ucompl)))
  refine ⟨hS'_dense, hvan_eq, ?_, ?_, ?_⟩
  · intro z hz
    have hz_in : z ∈ π ⁻¹ᵁ Ucompl := hz
    have hiso_z : IsIso (π.stalkMap z) := isIso_stalkMap_of_isIso_morphismRestrict π hz_in
    let e : Y.presheaf.stalk (π z) ≃+* J.blowup.presheaf.stalk z :=
      (@asIso _ _ _ _ _ hiso_z).commRingCatIsoToRingEquiv
    refine ⟨e, ?_⟩
    rw [hvan_eq, stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_comap]
    change Ideal.map e.toRingHom _ = (Ideal.map e.toRingHom _).radical
    rw [← map_radical_ringEquiv e, (isRadical_stalkIdeal_vanishingIdeal S (π z)).radical]
  · intro z₁ z₂ hz₁ hz₂ hEq
    have h1 : hHomeo ⟨z₁, hz₁⟩ = hHomeo ⟨z₂, hz₂⟩ := by
      apply Ucompl.ι.isOpenEmbedding.injective
      change (π ∣_ Ucompl ≫ Ucompl.ι) ⟨z₁, hz₁⟩ = (π ∣_ Ucompl ≫ Ucompl.ι) ⟨z₂, hz₂⟩
      rw [morphismRestrict_ι]; exact hEq
    exact congrArg Subtype.val (hHomeo.injective h1)
  · intro w hw
    let z_sub := hHomeo.symm ⟨w, hw⟩
    refine ⟨z_sub.1, ?_⟩
    have h1 : (π ∣_ Ucompl ≫ Ucompl.ι) z_sub = Ucompl.ι ⟨w, hw⟩ :=
      congrArg Ucompl.ι (hHomeo.apply_symm_apply ⟨w, hw⟩)
    rw [morphismRestrict_ι] at h1; exact h1

theorem preimage_union_exceptionalLocus_comp {Z Z₁ Y : Scheme.{u}} [IsRegular Z₁]
    (g : Z ⟶ Z₁) (f : Z₁ ⟶ Y) (hg : Function.Surjective g) (hf : IsModification f)
    (S : Closeds Y) :
    (g ≫ f) ⁻¹' (S : Set Y) ∪ (g ≫ f).exceptionalLocus =
      g ⁻¹' (f ⁻¹' (S : Set Y) ∪ f.exceptionalLocus) ∪ g.exceptionalLocus := by
  have _ : IsReduced Z₁ := Scheme.isReduced_of_regularLocus_eq_univ Z₁.regularLocus_eq_univ
  have _ : Surjective g := ⟨hg⟩
  have _ : IsSeparated f := hf.toIsProper.toIsSeparated
  rw [Scheme.Hom.exceptionalLocus_comp_of_isReduced g f, Set.preimage_union, Set.union_assoc]
  rfl

theorem radical_comap_vanishingIdeal_open {Z : Scheme.{u}} (S : Closeds Z) (W : Z.Opens) :
    ((Scheme.IdealSheafData.vanishingIdeal S).comap W.ι).radical =
      (Scheme.IdealSheafData.vanishingIdeal S).comap W.ι := by
  refine Scheme.IdealSheafData.ext <| funext fun U ↦ U.2.ideal_ext_iff.mpr fun z hzU ↦ ?_
  rw [← ((Scheme.IdealSheafData.vanishingIdeal S).comap W.ι).radical.stalkIdeal_eq_map_germ
      U z hzU,
    ← ((Scheme.IdealSheafData.vanishingIdeal S).comap W.ι).stalkIdeal_eq_map_germ U z hzU,
    stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_comap]
  have hiso := ((IsOpenImmersion.iff_isIso_stalkMap (f := W.ι)).mp inferInstance).2 z
  let e := (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
  change (Ideal.map e.toRingHom _).radical = Ideal.map e.toRingHom _
  rw [← map_radical_ringEquiv e, (isRadical_stalkIdeal_vanishingIdeal S (W.ι z)).radical]

theorem rnc_comap_of_isIso_restrict {Z Y : Scheme.{u}} [IsRegular Z]
    (f : Z ⟶ Y) {S : Closeds Y} {S_Z : Closeds Z}
    (hS_Z : (S_Z : Set Z) = f ⁻¹' (S : Set Y) ∪ f.exceptionalLocus)
    {V : Y.Opens} (hfV : IsIso (f ∣_ V))
    (hV : ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings) :
    ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap (f ⁻¹ᵁ V).ι).IsRegularNormalCrossings := by
  let W : Z.Opens := f ⁻¹ᵁ V
  have hW_disj : Disjoint (W : Set Z) f.exceptionalLocus := by
    rw [Set.disjoint_left]
    intro z hzW hzExc
    exact (f.mem_exceptionalLocus_iff.mp hzExc) ((f.le_maxIsoOpen_iff.mpr hfV) hzW)
  have hsupp_eq : ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).support =
      (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V)).support := by
    ext z
    have hmap : V.ι ((f ∣_ V) z) = f (W.ι z) :=
      congrArg (fun φ : W.toScheme ⟶ Y ↦ φ z) (morphismRestrict_ι f V)
    have hL : z ∈ ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).support ↔
        W.ι z ∈ (S_Z : Set Z) := by
      rw [Scheme.IdealSheafData.support_comap]
      change W.ι z ∈ ((Scheme.IdealSheafData.vanishingIdeal S_Z).support : Set Z) ↔ _
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    have hR : z ∈ (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V)).support ↔
        V.ι ((f ∣_ V) z) ∈ (S : Set Y) := by
      rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
      change V.ι ((f ∣_ V) z) ∈ ((Scheme.IdealSheafData.vanishingIdeal S).support : Set Y) ↔ _
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change z ∈ ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).support ↔
      z ∈ (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V)).support
    rw [hL, hR, hmap, hS_Z]
    exact ⟨fun h ↦ h.resolve_right (Set.disjoint_left.mp hW_disj z.2), Or.inl⟩
  have hrad_W := radical_comap_vanishingIdeal_open S_Z W
  have hrad_R : (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V)).radical =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V) := by
    refine Scheme.IdealSheafData.ext <| funext fun U ↦ U.2.ideal_ext_iff.mpr fun z hzU ↦ ?_
    rw [← (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap
          (f ∣_ V)).radical.stalkIdeal_eq_map_germ U z hzU,
      ← (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap
          (f ∣_ V)).stalkIdeal_eq_map_germ U z hzU,
      stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_comap]
    have hiso := ((IsOpenImmersion.iff_isIso_stalkMap (f := f ∣_ V)).mp inferInstance).2 z
    let e := (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
    have hradV :=
      ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).isReduced_subscheme_iff_radical_eq.mp
        hV.isReduced_subscheme
    have hstV :
        (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).stalkIdeal ((f ∣_ V) z)).radical =
        ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).stalkIdeal ((f ∣_ V) z) := by
      rw [← stalkIdeal_radical, hradV]
    change (Ideal.map e.toRingHom _).radical = Ideal.map e.toRingHom _
    rw [← map_radical_ringEquiv e, hstV]
  have hcomap_eq : (Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V) := by
    rw [← hrad_W, ← hrad_R, ← Scheme.IdealSheafData.vanishingIdeal_support,
      ← Scheme.IdealSheafData.vanishingIdeal_support, hsupp_eq]
  have hreg_W : IsRegular W.toScheme := ⟨fun w ↦ by
    have hiso := ((IsOpenImmersion.iff_isIso_stalkMap (f := W.ι)).mp inferInstance).2 w
    let e := (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
    have _ : IsRegularLocalRing (Z.presheaf.stalk w.1) := ‹IsRegular Z›.isRegularLocalRing_stalk w.1
    exact IsRegularLocalRing.of_ringEquiv e⟩
  have hlocal_W : ∀ w : W.toScheme,
      IsLocalRNC (((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).stalkIdeal w) := fun w ↦ by
    rw [hcomap_eq, Scheme.IdealSheafData.stalkIdeal_comap]
    have hiso := ((IsOpenImmersion.iff_isIso_stalkMap (f := f ∣_ V)).mp inferInstance).2 w
    exact isLocalRNC_map_ringEquiv ((@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv)
      (hV.2.2.2 ((f ∣_ V) w))
  exact ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).isRegularNormalCrossings_iff.mpr
    ⟨hreg_W, isEffectiveCartier_of_forall_localRNC hlocal_W,
      ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).isReduced_subscheme_iff_radical_eq.mpr
        hrad_W, hlocal_W⟩

theorem isIso_comp_pointBlowup_of_notMem {Y Z : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y} {y : Y} (hy_co : Order.coheight y = 2)
    (hy_not : ∀ V : Y.Opens,
      ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings → y ∉ V)
    (g : Z ⟶ (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)
    (S' : Closeds (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)
    (hS'_eq : (S' : Set _) =
      (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase ⁻¹'
        (S : Set Y) ∪
      (pointIdeal Y y
        (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase.exceptionalLocus)
    (hg_iso : ∀ W, ((Scheme.IdealSheafData.vanishingIdeal S').comap W.ι).IsRegularNormalCrossings →
      IsIso (g ∣_ W))
    {V : Y.Opens}
    (hV : ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings) :
    IsIso ((g ≫ (pointIdeal Y y
      (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase) ∣_ V) := by
  let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
  let J := pointIdeal Y y hyc
  let π := J.blowupToBase
  have _ : IsRegular J.blowup := (isRegular_and_dim_pointBlowup hdim hy_co).1
  have hdisj : Disjoint (V : Set Y) (J.support : Set Y) := by
    rw [support_pointIdeal Y y hyc, Set.disjoint_singleton_right]; exact hy_not V hV
  have hπV : IsIso (π ∣_ V) := J.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hV' := rnc_comap_of_isIso_restrict π hS'_eq hπV hV
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' (hg_iso (π ⁻¹ᵁ V) hV') hπV

theorem eq_maximalIdeal_of_map_ringEquiv {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) {p : Ideal R}
    (hp : p.map e.toRingHom = maximalIdeal S) : p = maximalIdeal R := by
  have hmap_max : (maximalIdeal R).map e.toRingHom = maximalIdeal S :=
    IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective
  ext x
  have hiff : ∀ K : Ideal R, e x ∈ K.map e.toRingHom ↔ x ∈ K := fun K ↦ by
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ e.injective hax ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← hiff p, ← hiff (maximalIdeal R), hp, hmap_max]

theorem stalkIdeal_vanishingIdeal_le_maximalIdeal {Y : Scheme.{u}} {S : Closeds Y} {y : Y}
    (hyS : y ∈ (S : Set Y)) :
    (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y ≤ maximalIdeal (Y.presheaf.stalk y) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let Q := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  let _ : Algebra Γ(Y, U) (Y.presheaf.stalk y) := (Y.presheaf.germ U y hyU).hom.toAlgebra
  have _ : IsLocalization Q.primeCompl (Y.presheaf.stalk y) := hU.isLocalization_stalk ⟨y, hyU⟩
  have hleQ : (Scheme.IdealSheafData.vanishingIdeal S).ideal ⟨U, hU⟩ ≤ Q := fun a ha ↦ by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal] at ha
    exact ha (hU.primeIdealOf ⟨y, hyU⟩)
      (by change hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) ∈ (S : Set Y)
          rw [hU.fromSpec_primeIdealOf]; exact hyS)
  rw [(Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal_eq_map_germ ⟨U, hU⟩ y hyU,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Y.presheaf.stalk y)]
  exact Ideal.map_mono hleQ

private lemma notMem_minimalPrimes_maximalIdeal_of_ringEquiv {R S : Type u} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] (e : R ≃+* S) {I : Ideal R} {J : Ideal S}
    (he : I.map e.toRingHom = J) (hne : ∀ q ∈ I.minimalPrimes, q ≠ maximalIdeal R) :
    maximalIdeal S ∉ J.minimalPrimes := by
  rw [← he, minimalPrimes_map_ringEquiv e]
  rintro ⟨q₀, hq₀, hq₀_eq⟩
  exact hne q₀ hq₀ (eq_maximalIdeal_of_map_ringEquiv e hq₀_eq)

/-- On the exceptional fiber `π⁻¹(y)` of a point blowup at `y ∈ S`, no coheight-2 point belongs to
`isolatedCurveLocus S'`. -/
theorem notMem_isolatedCurveLocus_fiber {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y}
    {y : Y} (hyS : y ∈ (S : Set Y)) (hy_co : Order.coheight y = 2)
    (S' : Closeds (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)
    (hvan_eq : Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap
        (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase).radical)
    {z : (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup}
    (hzy : (pointIdeal Y y
      (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase z = y) :
    z ∉ isolatedCurveLocus S' := by
  let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
  let J := pointIdeal Y y hyc
  let π := J.blowupToBase
  let A := Y.presheaf.stalk y
  have _ : IsRegularLocalRing A := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hdimA : ringKrullDim A = 2 := by rw [ringKrullDim_stalk_eq_coheight, hy_co]; rfl
  obtain ⟨x, y₀, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdimA
  have hyx : Ideal.span {y₀, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  let By := (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)
  have hdimBx : ringKrullDim Bx ≤ 2 := ringKrullDim_affineBlowup_maximalIdeal_le_two hdimA hxy
  have hI_le : (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y ≤ maximalIdeal A :=
    stalkIdeal_vanishingIdeal_le_maximalIdeal hyS
  obtain ⟨φ₁, φ₂, hcomp₁, hcomp₂, hiso₁, hiso₂, -, -, hcover⟩ :=
    pointBlowup_two_charts hdim hy_co hdimA hxy
  intro hzIso
  have hdim_z : ringKrullDim (J.blowup.presheaf.stalk z) = 2 := by
    rw [ringKrullDim_stalk_eq_coheight, hzIso.1]; rfl
  rcases hcover z hzy with ⟨P, hPz, hxP⟩ | hinfz
  · subst hPz
    obtain ⟨e, he⟩ := exists_stalk_equiv_of_chart π φ₁ hcomp₁ hiso₁
      (Scheme.IdealSheafData.vanishingIdeal S) P
    have hP_max : P.asIdeal.IsMaximal :=
      isMaximal_of_ringKrullDim_atPrime_eq_two hdimBx
        (by rw [ringKrullDim_eq_of_ringEquiv e]; exact hdim_z)
    have he_rad : ((((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).map
        (algebraMap A Bx)).map (algebraMap Bx (Localization.AtPrime P.asIdeal))).radical.map
          e.toRingHom =
        (Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal (φ₁ P) := by
      rw [hvan_eq, stalkIdeal_radical, map_radical_ringEquiv e, he]
    exact notMem_minimalPrimes_maximalIdeal_of_ringEquiv e he_rad
      (minimalPrimes_blowup_chart_ne_maximalIdeal hdimA hxy hI_le hP_max hxP) hzIso.2
  · let p_inf : PrimeSpectrum By := ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
    have _ : p_inf.asIdeal.IsPrime := p_inf.isPrime
    have hinfz' : φ₂ p_inf = z := hinfz
    subst hinfz'
    obtain ⟨e, he⟩ := exists_stalk_equiv_of_chart π φ₂ hcomp₂ hiso₂
      (Scheme.IdealSheafData.vanishingIdeal S) p_inf
    have hP_max : p_inf.asIdeal.IsMaximal := isMaximal_infinityIdeal hdimA hxy
    have hyp : algebraMap A By y₀ ∈ p_inf.asIdeal := by
      change algebraMap A By y₀ ∈ infinityIdeal hxy
      rw [infinityIdeal_eq_span hxy]; exact Ideal.subset_span (Or.inl rfl)
    have he_rad : ((((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).map
        (algebraMap A By)).map (algebraMap By (Localization.AtPrime p_inf.asIdeal))).radical.map
          e.toRingHom =
        (Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal (φ₂ p_inf) := by
      rw [hvan_eq, stalkIdeal_radical, map_radical_ringEquiv e, he]
    exact notMem_minimalPrimes_maximalIdeal_of_ringEquiv e he_rad
      (minimalPrimes_blowup_chart_ne_maximalIdeal hdimA hyx hI_le hP_max hyp) hzIso.2

end BlowupHelpers

end AlgebraicGeometry
