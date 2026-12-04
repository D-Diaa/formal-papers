/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import PaperLib.Algebra.Module.FormalGroupsModules.CartierCurve.Basic
public import TauCeti.RingTheory.FormalGroup.Typical

/-!
# p-Typical Formal Group Laws, Cartier Operators, and Cartier–Möbius Projection

Building on `TauCeti.RingTheory.FormalGroup.Typical` (which defines `FormalGroup.IsPTypical`,
`FormalGroup.pTypicalCoordinate`, `FormalGroup.pTypicalFormalGroup`, `FormalGroup.pTypicalIso`,
and Hazewinkel universality over commutative rings), this module establishes the Cartier-operator
and Cartier–Möbius characterizations of `p`-typical formal group laws over `ℚ`-algebras.

## Main results

- `PaperLib.FormalGroup.isPTypical_iff_cartier_log_eq_zero`: Cartier's power-series
  characterization of `p`-typicality over a `ℚ`-algebra via `PowerSeries.cartier`.
- `PaperLib.FormalGroup.isPTypical_iff_frobenius_identity_eq_zero`: Cartier's curve-Frobenius
  characterization `F_q γ₀ = 0` for every prime `q ≠ p`.
- `PaperLib.FormalGroup.hazewinkelFormalGroup_ne_additive` and
  `PaperLib.FormalGroup.not_isPTypical_multiplicative`: separation of nontrivial Hazewinkel
  formal group laws from `𝔾ₐ` and non-`p`-typicality of `𝔾ₘ` over nontrivial `ℚ`-algebras.
- `PaperLib.FormalGroup.pTypicalIso_eq_logIso_trans_symm` and
  `PaperLib.FormalGroup.eq_pTypicalIso`: explicit logarithmic formula and uniqueness of the
  canonical strict `p`-typification isomorphism over a `ℚ`-algebra.
- `PaperLib.FormalGroup.sum_moebius_mul_coeff_log`,
  `PaperLib.FormalGroup.moebius_div_smul_coeff_verschiebung_additiveFrobenius_log`, and
  `PaperLib.FormalGroup.coeff_log_pTypicalFormalGroup_eq_sum_verschiebung_additiveFrobenius`:
  Cartier–Möbius projection formulas in divisor-sum and operator forms.

## References

- M. Hazewinkel, *Formal Groups and Applications*, Academic Press, 1978, Zbl 0454.14020.
- D. Quillen, *On the formal group laws of unoriented and complex cobordism theory*, Bull. Amer.
  Math. Soc. 75 (1969), 1293–1298, doi:10.1090/s0002-9904-1969-12401-8.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136.
- N. Bourbaki, *Algebra II. Chapters 4–7*, Springer, 1990.
-/

public section

noncomputable section

namespace PaperLib.FormalGroup

open _root_.FormalGroup (𝔾ₐ 𝔾ₘ)
open scoped PaperLib.FormalGroup

section PTypical

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Exact characterization of `p ^ Nat.log p n = n` valid uniformly for every `p, n : ℕ`. -/
private lemma pow_log_eq_self_iff {p n : ℕ} :
    p ^ Nat.log p n = n ↔ n ≠ 0 ∧ ∃ k : ℕ, n = p ^ k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨fun _ ↦ ⟨one_ne_zero, 0, (pow_zero p).symm⟩, fun _ ↦ by simp⟩
  by_cases hp : 1 < p
  · exact ⟨fun h ↦ ⟨hn0, Nat.log p n, h.symm⟩, fun ⟨_, k, hk⟩ ↦ by subst hk; rw [Nat.log_pow hp]⟩
  · rw [Nat.log_of_left_le_one (by omega) n, pow_zero]
    refine ⟨fun h ↦ absurd h.symm hn1, fun ⟨_, k, hk⟩ ↦ ?_⟩
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · cases k <;> simp_all
    · simp_all

/-- **Cartier's characterization of `p`-typicality (power-series form)**: a formal group law `F`
over a `ℚ`-algebra `K` is `p`-typical if and only if `PowerSeries.cartier K q 0 F.log = 0` for
every prime `q ≠ p`. -/
theorem isPTypical_iff_cartier_log_eq_zero {p : ℕ} {F : FormalGroup K} :
    F.IsPTypical p ↔ ∀ q : ℕ, q.Prime → q ≠ p → PowerSeries.cartier K q 0 F.log = 0 := by
  rw [_root_.FormalGroup.isPTypical_iff_coeff_log_eq_zero]
  refine forall₃_congr fun q hq _ ↦ ?_
  constructor
  · intro h
    ext m
    rw [PowerSeries.coeff_cartier, Nat.add_zero, map_zero]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, F.constantCoeff_log]
    · exact h (q * m) (mul_ne_zero hq.ne_zero hm0) (dvd_mul_right q m)
  · intro h k _ hqk
    obtain ⟨m, rfl⟩ := hqk
    simpa only [PowerSeries.coeff_cartier, Nat.add_zero, map_zero] using
      congrArg (PowerSeries.coeff m) h

/-- **Cartier's curve characterization of `p`-typicality**: a formal group law `F` over a
`ℚ`-algebra `K` is `p`-typical if and only if `F_q γ₀ = 0` for every prime `q ≠ p`, where `γ₀` is
the generic curve `Curve.identity F`. -/
theorem isPTypical_iff_frobenius_identity_eq_zero {p : ℕ} {F : FormalGroup K} :
    F.IsPTypical p ↔
      ∀ q : ℕ, q.Prime → q ≠ p → Curve.frobenius F q (Curve.identity F) = 0 := by
  rw [isPTypical_iff_cartier_log_eq_zero]
  refine forall₃_congr fun q hq _ ↦ ?_
  rw [← (Curve.logEquiv F).injective.eq_iff, map_zero, Curve.logEquiv_frobenius,
    Curve.logEquiv_identity, _root_.FormalGroup.Curve.ext_iff,
    Curve.additiveFrobenius_toPowerSeries, Curve.zero_toPowerSeries,
    ← Nat.cast_smul_eq_nsmul ℚ]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  dsimp only
  refine ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ ?_⟩
  calc PowerSeries.cartier K q 0 F.log
    _ = ((q : ℚ)⁻¹ * q) • PowerSeries.cartier K q 0 F.log := by rw [inv_mul_cancel₀ hq0, one_smul]
    _ = (q : ℚ)⁻¹ • (q : ℚ) • PowerSeries.cartier K q 0 F.log := mul_smul _ _ _
    _ = 0 := by rw [h, smul_zero]

/-- Any Hazewinkel formal group law `TauCeti.hazewinkelFormalGroup p v` over a `ℚ`-algebra `K`
with `1 < p` and `v 1 ≠ 0` is distinct from the additive formal group law `𝔾ₐ`. -/
theorem hazewinkelFormalGroup_ne_additive {p : ℕ} (hp : 1 < p) {v : ℕ+ → K} (hv : v 1 ≠ 0) :
    TauCeti.hazewinkelFormalGroup p v ≠ 𝔾ₐ := by
  intro h
  have hp_coeff := congrArg (fun G : FormalGroup K ↦ PowerSeries.coeff (p ^ 1) G.log) h
  rw [TauCeti.log_hazewinkelFormalGroup, TauCeti.coeff_hazewinkelLog_pow v hp 1,
    TauCeti.hazewinkelLogCoeff_one, _root_.FormalGroup.log_𝔾ₐ, PowerSeries.coeff_X,
    pow_one, ite_eq_right hp.ne'] at hp_coeff
  have hmul := congrArg (fun x : K ↦ (p : ℚ) • x) hp_coeff
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [smul_zero, smul_smul, mul_inv_cancel₀ hp0, one_smul] at hmul
  exact hv hmul

/-- Over any nontrivial `ℚ`-algebra `K`, the multiplicative formal group law `𝔾ₘ` is not
`p`-typical for any `p : ℕ`. -/
theorem not_isPTypical_multiplicative [Nontrivial K] (p : ℕ) : ¬ (𝔾ₘ (R := K)).IsPTypical p := by
  intro h
  obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hqne : q ≠ p := by omega
  have hcoeff := (_root_.FormalGroup.isPTypical_iff_coeff_log_eq_zero (𝔾ₘ (R := K)) p).mp h
    q hq hqne q hq.ne_zero dvd_rfl
  rw [_root_.FormalGroup.log_𝔾ₘ, PowerSeries.coeff_log, ite_eq_right hq.ne_zero] at hcoeff
  have hrat : (-1 : ℚ) ^ (q + 1) / (q : ℚ) = 0 :=
    (algebraMap ℚ K).injective (hcoeff.trans (map_zero _).symm)
  exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr hq.ne_zero) hrat

/-! #### Uniqueness of the canonical strict `p`-typification isomorphism -/

/-- Over a `ℚ`-algebra `K`, every strict isomorphism `e : TauCeti.FormalGroupIso F G` equals
`F.logIso.trans G.logIso.symm`. -/
theorem formalGroupIso_eq_logIso_trans_symm {F G : FormalGroup K}
    (e : TauCeti.FormalGroupIso F G) [e.IsStrict] :
    e = F.logIso.trans G.logIso.symm := by
  calc
    e = (e.trans G.logIso).trans G.logIso.symm := by
        rw [TauCeti.FormalGroupIso.trans_assoc, TauCeti.FormalGroupIso.self_trans_symm,
          TauCeti.FormalGroupIso.trans_refl]
    _ = F.logIso.trans G.logIso.symm := by
        rw [TauCeti.FormalGroupIso.trans_logIso e]

/-- Over a `ℚ`-algebra `K`, the canonical strict `p`-typification isomorphism `F.pTypicalIso p`
equals `F.logIso.trans (F.pTypicalFormalGroup p hunit).logIso.symm`. -/
theorem pTypicalIso_eq_logIso_trans_symm {p : ℕ} {F : FormalGroup K}
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : K)) :
    F.pTypicalIso p hunit = F.logIso.trans (F.pTypicalFormalGroup p hunit).logIso.symm :=
  formalGroupIso_eq_logIso_trans_symm (F.pTypicalIso p hunit)

/-- Over a `ℚ`-algebra `K`, `F.pTypicalIso p hunit` is the unique strict isomorphism from `F` to
its `p`-typification `F.pTypicalFormalGroup p hunit`. -/
theorem eq_pTypicalIso {p : ℕ} {F : FormalGroup K}
    {hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : K)}
    (e : TauCeti.FormalGroupIso F (F.pTypicalFormalGroup p hunit)) [e.IsStrict] :
    e = F.pTypicalIso p hunit :=
  (formalGroupIso_eq_logIso_trans_symm e).trans (pTypicalIso_eq_logIso_trans_symm hunit).symm

/-! #### Cartier–Möbius projection formula -/

/-- **Cartier–Möbius projection formula (divisor-sum form)**: for a prime `p` and any `n : ℕ`,
multiplying `PowerSeries.coeff n F.log` by `∑_{d ∣ n, gcd(d, p) = 1} μ(d)` extracts the `n`-th
coefficient of `(F.pTypicalFormalGroup p hunit).log`. -/
theorem sum_moebius_mul_coeff_log {p : ℕ} (hp : p.Prime) (F : FormalGroup K)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : K)) (n : ℕ) :
    (∑ d ∈ n.divisors with d.Coprime p, (ArithmeticFunction.moebius d : K)) *
        PowerSeries.coeff n F.log =
      PowerSeries.coeff n (F.pTypicalFormalGroup p hunit).log := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.divisors_zero, Finset.filter_empty, Finset.sum_empty, zero_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.FormalGroup.constantCoeff_log]
  have hdiv : {d ∈ n.divisors | d.Coprime p} = (ordCompl[p] n).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hn0, ne_eq, not_false_eq_true, and_true,
      (Nat.ordCompl_pos p hn0).ne', Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact ⟨fun ⟨hdn, hpd⟩ ↦ Nat.dvd_ordCompl_of_dvd_not_dvd hdn hpd,
      fun hd ↦ ⟨dvd_trans hd (Nat.ordCompl_dvd n p),
        fun hpd ↦ Nat.not_dvd_ordCompl hp hn0 (dvd_trans hpd hd)⟩⟩
  have hsum : (∑ d ∈ (ordCompl[p] n).divisors, ArithmeticFunction.moebius d) =
      if ordCompl[p] n = 1 then 1 else 0 := by
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using
      congrArg (fun f : ArithmeticFunction ℤ ↦ f (ordCompl[p] n))
        ArithmeticFunction.moebius_mul_coe_zeta
  have hiff : ordCompl[p] n = 1 ↔ p ^ Nat.log p n = n := by
    rw [pow_log_eq_self_iff, and_iff_right hn0]
    refine ⟨fun h1 ↦ ⟨n.factorization p, ?_⟩, fun ⟨k, hk⟩ ↦ hk ▸ Nat.ordCompl_self_pow hp⟩
    have hproj := Nat.ordProj_mul_ordCompl_eq_self n p
    rwa [h1, mul_one, eq_comm] at hproj
  rw [hdiv, ← Int.cast_sum, hsum,
    _root_.FormalGroup.coeff_log_pTypicalFormalGroup_of_prime F hp hunit n]
  by_cases h1 : ordCompl[p] n = 1
  · simp [h1, hiff.mp h1]
  · simp [h1, hiff.not.mp h1]

/-- Each divisor summand `μ(d) * coeff n F.log` (`d ≠ 0`, `d ∣ n`) is the `n`-th coefficient of
`(μ(d) / d) • V_d (F_d ⟨F.log, _⟩)` on `(𝔾ₐ (R := K)).Curve`. -/
theorem moebius_div_smul_coeff_verschiebung_additiveFrobenius_log (F : FormalGroup K) {d n : ℕ}
    (hd : d ≠ 0) (hdn : d ∣ n) :
    ((ArithmeticFunction.moebius d : ℚ) / d) •
        PowerSeries.coeff n
          (Curve.verschiebung (𝔾ₐ (R := K)) d hd
            (Curve.additiveFrobenius d ⟨F.log, F.constantCoeff_log⟩)).toPowerSeries =
      (ArithmeticFunction.moebius d : K) * PowerSeries.coeff n F.log := by
  have hd_rat : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [Curve.coeff_verschiebung, ite_eq_left hdn, Curve.coeff_additiveFrobenius,
    Nat.mul_div_cancel' hdn, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, div_mul_cancel₀ _ hd_rat,
    Int.cast_smul_eq_zsmul ℚ, zsmul_eq_mul]

/-- **Cartier–Möbius projection formula (operator form)**: for a prime `p` and `n : ℕ`, the `n`-th
coefficient of `(F.pTypicalFormalGroup p hunit).log` is the sum over coprime divisors `d ∣ n` of
the `n`-th coefficient of `(μ(d) / d) • V_d (F_d ⟨F.log, _⟩)`. -/
theorem coeff_log_pTypicalFormalGroup_eq_sum_verschiebung_additiveFrobenius {p : ℕ} (hp : p.Prime)
    (F : FormalGroup K) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : K)) (n : ℕ) :
    PowerSeries.coeff n (F.pTypicalFormalGroup p hunit).log =
      ∑ d ∈ ({d ∈ n.divisors | d.Coprime p}).attach,
        ((ArithmeticFunction.moebius d.1 : ℚ) / d.1) •
          PowerSeries.coeff n
            (Curve.verschiebung (𝔾ₐ (R := K)) d.1
              (Nat.pos_of_mem_divisors (Finset.mem_filter.mp d.2).1).ne'
              (Curve.additiveFrobenius d.1 ⟨F.log, F.constantCoeff_log⟩)).toPowerSeries := by
  rw [← sum_moebius_mul_coeff_log hp F hunit n, Finset.sum_mul, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd_mem := (Finset.mem_filter.mp d.2).1
  exact (moebius_div_smul_coeff_verschiebung_additiveFrobenius_log F
    (Nat.pos_of_mem_divisors hd_mem).ne' (Nat.dvd_of_mem_divisors hd_mem)).symm

/-! #### Examples -/

example : ∃ F : FormalGroup ℚ, F.IsPTypical 2 ∧ F ≠ 𝔾ₐ :=
  ⟨TauCeti.hazewinkelFormalGroup 2 (fun _ ↦ 1),
    TauCeti.isPTypical_hazewinkelFormalGroup Nat.prime_two _,
    hazewinkelFormalGroup_ne_additive Nat.one_lt_two one_ne_zero⟩

example : ∃ F : FormalGroup ℚ, ¬ F.IsPTypical 2 :=
  ⟨𝔾ₘ, not_isPTypical_multiplicative 2⟩

end PTypical

end PaperLib.FormalGroup

end
