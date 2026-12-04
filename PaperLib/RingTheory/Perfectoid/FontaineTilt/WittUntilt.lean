module

public import PaperLib.RingTheory.Perfectoid.TiltField
public import PaperLib.RingTheory.Perfectoid.Untilt

import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.WittVector.Primitive.Quotient

/-!
# Characteristic-Zero Untilts of Perfectoid Fields via Distinguished Witt Quotients

Fix a prime `p` and a perfectoid field `F` of characteristic `p`. This module constructs a
characteristic-zero perfectoid field `K` at `p` together with an isometric ring isomorphism
`Tilt p K ≃+* F` carrying `valuationSubring (Tilt p K)` onto `valuationSubring F`:

1. **Adic completeness and perfection of `O_F`**: for `S = valuationSubring F` and any nonzero
   topologically nilpotent element `ϖ ∈ S`, `S` is a perfect `𝔽_p`-valuation ring that is
   `(ϖ)`-adically complete and separated (`PerfectoidField.isAdicComplete_valuationSubring`).
2. **Unit-monomial factorization and domain structure of `W(O_F) ⧸ ([ϖ] + p)`**: for the
   distinguished Witt vector `ξ = teichmuller p ϖ + p`, every nonzero element of
   `A = WittVector p S ⧸ Ideal.span {ξ}` factors as `q_ξ([s]_p) * u` with `s ≠ 0` in `S` and
   `u ∈ Aˣ`, making `A` an integral domain with nonarchimedean multiplicative gauge `a ↦ ‖s‖_F`.
3. **Valued fraction field and isometric tilt recovery**: equipping `FractionRing A` with the
   quotient norm `‖a / b‖ = normA a / normA b` yields a complete ultrametric characteristic-zero
   perfectoid field `K` whose integral tilt recovers `S` isometrically, extending to a norm- and
   valuation-preserving isomorphism `Tilt p K ≃+* F`
   (`PerfectoidField.Tilt.exists_charZero_untilt_isometric`).

## Main declarations

* `PerfectoidField.charP_valuationSubring`: `valuationSubring F` has characteristic `p` when
  `[CharP F p]`.
* `PerfectoidField.perfectRing_valuationSubring_of_charP`: `valuationSubring F` is a `PerfectRing`
  in characteristic `p`.
* `PerfectoidField.isAdicComplete_valuationSubring`: `valuationSubring F` is `(ϖ)`-adically
  complete and separated for every `ϖ` with `0 < ‖(ϖ : F)‖ < 1`.
* `PerfectoidField.Tilt.exists_charZero_untilt_isometric`: every characteristic-`p` perfectoid
  field admits a characteristic-zero perfectoid untilt `K` with an isometric ring isomorphism
  `e : Tilt p K ≃+* F` satisfying `∀ x, ‖e x‖ = ‖x‖` and
  `(valuationSubring F).comap e.toRingHom = valuationSubring (Tilt p K)`.
-/

@[expose] public section

noncomputable section

universe u

open Filter Topology Ideal TauCeti.Huber TauCeti.Perfectoid
open scoped nonZeroDivisors

namespace PerfectoidField

section ValuationSubringCharP

/-- For a field `F` of characteristic `p`, its valuation subring `valuationSubring F` also has
characteristic `p`. -/
theorem charP_valuationSubring (p : ℕ) (F : Type u) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CharP F p] : CharP (valuationSubring F) p where
  cast_eq_zero_iff n := by
    rw [← map_eq_zero_iff (valuationSubring F).subtype Subtype.val_injective, map_natCast,
      CharP.cast_eq_zero_iff F p]

local instance instCharPValuationSubringLocal {p : ℕ} {F : Type u} [NontriviallyNormedField F]
    [IsUltrametricDist F] [CharP F p] : CharP (valuationSubring F) p :=
  charP_valuationSubring p F

/-- For a perfectoid field `F` of characteristic `p`, its valuation subring `valuationSubring F`
is a perfect `𝔽_p`-algebra. -/
theorem perfectRing_valuationSubring_of_charP (p : ℕ) [Fact p.Prime] (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharP F p]
    [IsPerfectoidField p F] :
    PerfectRing (valuationSubring F) p := by
  have hp : p.Prime := Fact.out
  have _instPerfF : PerfectRing F p := isPerfectoidField_iff_perfectRing.mp inferInstance
  refine PerfectRing.ofSurjective (valuationSubring F) p fun s ↦ ?_
  let r : F := (frobeniusEquiv F p).symm s.1
  have hrp : r ^ p = s.1 := frobeniusEquiv_symm_pow_p F p s.1
  have hr_le : ‖r‖ ≤ 1 := by
    by_contra! hgt
    have hpow_gt : 1 < ‖r‖ ^ p := one_lt_pow₀ hgt hp.ne_zero
    rw [← norm_pow, hrp] at hpow_gt
    exact hpow_gt.not_ge (mem_valuationSubring_iff.mp s.2)
  refine ⟨⟨r, mem_valuationSubring_iff.mpr hr_le⟩, Subtype.ext ?_⟩
  change r ^ p = s.1
  exact hrp

private theorem dvd_valuationSubring_iff (F : Type u) [NontriviallyNormedField F]
    [IsUltrametricDist F] {a b : valuationSubring F} :
    b ∣ a ↔ ‖(a : F)‖ ≤ ‖(b : F)‖ := by
  let e := valuationSubringEquivPowerBounded F
  rw [← map_dvd_iff e, powerBoundedSubring.dvd_iff_norm_le]
  dsimp only [e]
  rw [coe_valuationSubringEquivPowerBounded, coe_valuationSubringEquivPowerBounded]

/-- In a complete ultrametric nontrivially normed field `F`, `valuationSubring F` is
`(ϖ)`-adically complete and separated for every element `ϖ` with `0 < ‖(ϖ : F)‖ < 1`. -/
theorem isAdicComplete_valuationSubring (F : Type u) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] {ϖ : valuationSubring F}
    (hϖ0 : 0 < ‖(ϖ : F)‖) (hϖ1 : ‖(ϖ : F)‖ < 1) :
    IsAdicComplete (Ideal.span {ϖ}) (valuationSubring F) where
  haus' x hx := by
    apply Subtype.ext
    change (x : F) = 0
    rw [← norm_le_zero_iff]
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hϖ0.le hϖ1) fun n ↦ ?_
    have hmem : x ∈ Ideal.span {ϖ} ^ n := by
      have hsm := hx n
      rw [smul_eq_mul, Ideal.mul_top, SModEq.zero] at hsm
      exact hsm
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    have hle : ‖(x : F)‖ ≤ ‖(ϖ : F) ^ n‖ := (dvd_valuationSubring_iff F).mp hmem
    rwa [norm_pow] at hle
  prec' f hf := by
    have hpow_bound : ∀ {m n : ℕ}, m ≤ n → ‖(f m : F) - (f n : F)‖ ≤ ‖(ϖ : F)‖ ^ m := by
      intro m n hmn
      have hsm := hf hmn
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at hsm
      have hle : ‖(f m : F) - (f n : F)‖ ≤ ‖(ϖ : F) ^ m‖ :=
        (dvd_valuationSubring_iff F).mp hsm
      rwa [norm_pow] at hle
    have hcauchy : CauchySeq (fun n ↦ (f n : F)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hϖ1
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      rcases le_total m n with hmn | hnm
      · exact (hpow_bound hmn).trans_lt
          ((pow_le_pow_of_le_one hϖ0.le hϖ1.le hm).trans_lt hN)
      · rw [norm_sub_rev]
        exact (hpow_bound hnm).trans_lt
          ((pow_le_pow_of_le_one hϖ0.le hϖ1.le hn).trans_lt hN)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_le : ‖L‖ ≤ 1 :=
      le_of_tendsto (continuous_norm.tendsto L |>.comp hL)
        (Eventually.of_forall fun n ↦ mem_valuationSubring_iff.mp (f n).2)
    refine ⟨⟨L, mem_valuationSubring_iff.mpr hL_le⟩, fun m ↦ ?_⟩
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, dvd_valuationSubring_iff]
    change ‖(f m : F) - L‖ ≤ ‖(ϖ : F) ^ m‖
    rw [norm_pow]
    have htend : Tendsto (fun n ↦ ‖(f m : F) - (f n : F)‖) atTop (𝓝 ‖(f m : F) - L‖) :=
      (tendsto_const_nhds.sub hL).norm
    have hev : ∀ᶠ n in atTop, ‖(f m : F) - (f n : F)‖ ≤ ‖(ϖ : F)‖ ^ m :=
      eventually_ge_atTop m |>.mono fun n hmn ↦ hpow_bound hmn
    exact le_of_tendsto htend hev

end ValuationSubringCharP

namespace Tilt

section WittUntiltConstruction

local instance instCharPValLocal {p : ℕ} {F : Type u} [NontriviallyNormedField F]
    [IsUltrametricDist F] [CharP F p] : CharP (valuationSubring F) p :=
  charP_valuationSubring p F

local instance instPerfValLocal {p : ℕ} [Fact p.Prime] {F : Type u} [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [IsPerfectoidField p F] :
    PerfectRing (valuationSubring F) p :=
  perfectRing_valuationSubring_of_charP p F

private noncomputable def chooseUniformizer (F : Type u) [NontriviallyNormedField F]
    [IsUltrametricDist F] : valuationSubring F :=
  let h := NormedField.exists_norm_lt_one F
  ⟨h.choose, mem_valuationSubring_iff.mpr h.choose_spec.2.le⟩

private theorem chooseUniformizer_norm_pos (F : Type u) [NontriviallyNormedField F]
    [IsUltrametricDist F] : 0 < ‖(chooseUniformizer F : F)‖ :=
  (NormedField.exists_norm_lt_one F).choose_spec.1

private theorem chooseUniformizer_norm_lt_one (F : Type u) [NontriviallyNormedField F]
    [IsUltrametricDist F] : ‖(chooseUniformizer F : F)‖ < 1 :=
  (NormedField.exists_norm_lt_one F).choose_spec.2

private theorem chooseUniformizer_ne_zero (F : Type u) [NontriviallyNormedField F]
    [IsUltrametricDist F] : chooseUniformizer F ≠ 0 := by
  intro h0
  have hF0 : (chooseUniformizer F : F) = 0 := congrArg Subtype.val h0
  have hp0 := chooseUniformizer_norm_pos F
  rw [hF0, norm_zero] at hp0
  exact lt_irrefl 0 hp0

@[nolint unusedArguments]
private noncomputable def untiltGen (p : ℕ) [Fact p.Prime] (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CharP F p] :
    WittVector p (valuationSubring F) :=
  WittVector.teichmuller p (chooseUniformizer F) + (p : WittVector p (valuationSubring F))

private theorem untiltGen_coeff_zero (p : ℕ) [Fact p.Prime] (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CharP F p] :
    (untiltGen p F).coeff 0 = chooseUniformizer F := by
  change (WittVector.teichmuller p (chooseUniformizer F) +
    (p : WittVector p (valuationSubring F))).coeff 0 = chooseUniformizer F
  rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.coeff_p_zero,
    add_zero]

private theorem untiltGen_mem_radical (p : ℕ) [Fact p.Prime] (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CharP F p] :
    (untiltGen p F).coeff 0 ∈ (Ideal.span {chooseUniformizer F}).radical := by
  refine ⟨1, ?_⟩
  rw [pow_one, untiltGen_coeff_zero]
  exact Ideal.mem_span_singleton_self _

section WithPerfectoidF

variable (p : ℕ) [Fact p.Prime] (F : Type u)
variable [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
variable [CharP F p] [IsPerfectoidField p F]

omit [CompleteSpace F] [IsPerfectoidField p F] in
private theorem untiltGen_isDistinguished : (untiltGen p F).IsDistinguished := by
  have heq : untiltGen p F =
      WittVector.teichmuller p (chooseUniformizer F) +
        (p : WittVector p (valuationSubring F)) * 1 := by
    change WittVector.teichmuller p (chooseUniformizer F) + _ = _
    rw [mul_one]
  rw [heq, WittVector.isDistinguished_teichmuller_add_p_mul_iff, WittVector.one_coeff_zero]
  exact isUnit_one

private abbrev UntiltInt : Type u :=
  WittVector p (valuationSubring F) ⧸ Ideal.span {untiltGen p F}

private noncomputable def sharpInt : valuationSubring F →*₀ UntiltInt p F where
  toFun s := Ideal.Quotient.mk (Ideal.span {untiltGen p F}) (WittVector.teichmuller p s)
  map_zero' := by
    rw [WittVector.teichmuller_zero, map_zero]
  map_one' := by
    rw [map_one, map_one]
  map_mul' a b := by
    rw [map_mul, map_mul]

omit [CompleteSpace F] [IsPerfectoidField p F] in
private theorem sharpInt_apply (s : valuationSubring F) :
    sharpInt p F s =
      Ideal.Quotient.mk (Ideal.span {untiltGen p F}) (WittVector.teichmuller p s) :=
  rfl

omit [CompleteSpace F] [IsPerfectoidField p F] in
private theorem sharpInt_uniformizer :
    sharpInt p F (chooseUniformizer F) = -(p : UntiltInt p F) := by
  have hsum : sharpInt p F (chooseUniformizer F) + (p : UntiltInt p F) = 0 := by
    rw [sharpInt_apply, ← map_natCast (Ideal.Quotient.mk (Ideal.span {untiltGen p F})), ← map_add]
    exact Ideal.Quotient.mk_singleton_self (untiltGen p F)
  exact eq_neg_of_add_eq_zero_left hsum

private theorem isAdicComplete_untiltInt :
    IsAdicComplete (Ideal.span {(p : UntiltInt p F)}) (UntiltInt p F) := by
  let _instAdicS : IsAdicComplete (Ideal.span {chooseUniformizer F}) (valuationSubring F) :=
    isAdicComplete_valuationSubring F (chooseUniformizer_norm_pos F)
      (chooseUniformizer_norm_lt_one F)
  exact (untiltGen_isDistinguished p F).isAdicComplete_quotient_natCast (untiltGen_mem_radical p F)

private theorem not_isUnit_natCast_untiltInt : ¬ IsUnit (p : UntiltInt p F) := by
  let _instAdicS : IsAdicComplete (Ideal.span {chooseUniformizer F}) (valuationSubring F) :=
    isAdicComplete_valuationSubring F (chooseUniformizer_norm_pos F)
      (chooseUniformizer_norm_lt_one F)
  exact (untiltGen_isDistinguished p F).not_isUnit_natCast_quotient (untiltGen_mem_radical p F)

private theorem nontrivial_untiltInt : Nontrivial (UntiltInt p F) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact not_isUnit_natCast_untiltInt p F (isUnit_of_subsingleton _)

private theorem isIntegralPerfectoid_untiltInt :
    TauCeti.Perfectoid.IsIntegralPerfectoid p (UntiltInt p F) := by
  let _instAdicS : IsAdicComplete (Ideal.span {chooseUniformizer F}) (valuationSubring F) :=
    isAdicComplete_valuationSubring F (chooseUniformizer_norm_pos F)
      (chooseUniformizer_norm_lt_one F)
  exact (untiltGen_isDistinguished p F).isIntegralPerfectoid_quotient (untiltGen_mem_radical p F)

private theorem sharpInt_mem_nonZeroDivisors {s : valuationSubring F} (hs : s ≠ 0) :
    sharpInt p F s ∈ (UntiltInt p F)⁰ := by
  have hsF : (s : F) ≠ 0 := fun h0 ↦ hs (Subtype.ext h0)
  have hs_pos : 0 < ‖(s : F)‖ := norm_pos_iff.mpr hsF
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hs_pos (chooseUniformizer_norm_lt_one F)
  have hdvd : s ∣ chooseUniformizer F ^ m := by
    rw [dvd_valuationSubring_iff]
    change ‖(chooseUniformizer F : F) ^ m‖ ≤ ‖(s : F)‖
    rw [norm_pow]
    exact hm.le
  obtain ⟨c, hc⟩ := hdvd
  have hϖ_nzd : chooseUniformizer F ∈ (valuationSubring F)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (chooseUniformizer_ne_zero F)
  have hmk_nzd : sharpInt p F (chooseUniformizer F) ∈ (UntiltInt p F)⁰ :=
    (untiltGen_isDistinguished p F).mk_teichmuller_mem_nonZeroDivisors
      (untiltGen_mem_radical p F) hϖ_nzd
  have hpow_nzd : sharpInt p F (chooseUniformizer F) ^ m ∈ (UntiltInt p F)⁰ :=
    Submonoid.pow_mem _ hmk_nzd m
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hprod : sharpInt p F (chooseUniformizer F) ^ m * z = 0 := by
      rw [← map_pow, hc, map_mul, mul_comm (sharpInt p F s), mul_assoc, hz, mul_zero]
    exact (mem_nonZeroDivisors_iff.mp hpow_nzd).1 z hprod
  · have hprod : z * sharpInt p F (chooseUniformizer F) ^ m = 0 := by
      rw [← map_pow, hc, map_mul, ← mul_assoc, hz, zero_mul]
    exact (mem_nonZeroDivisors_iff.mp hpow_nzd).2 z hprod

private theorem sharpInt_ne_zero {s : valuationSubring F} (hs : s ≠ 0) :
    sharpInt p F s ≠ 0 := by
  have _instNontriv : Nontrivial (UntiltInt p F) := nontrivial_untiltInt p F
  exact nonZeroDivisors.ne_zero (sharpInt_mem_nonZeroDivisors p F hs)

private theorem exists_sharpInt_mul_unit {a : UntiltInt p F} (ha : a ≠ 0) :
    ∃ (s : valuationSubring F), s ≠ 0 ∧ ∃ u : (UntiltInt p F)ˣ, a = sharpInt p F s * u := by
  classical
  let instAdicA : IsAdicComplete (Ideal.span {(p : UntiltInt p F)}) (UntiltInt p F) :=
    isAdicComplete_untiltInt p F
  have hex : ∃ n : ℕ, ¬ (p : UntiltInt p F) ^ (n + 1) ∣ a := by
    by_contra! hall
    have ha0 : a = 0 := by
      refine IsHausdorff.haus (I := Ideal.span {(p : UntiltInt p F)}) instAdicA.toIsHausdorff a
        fun n ↦ ?_
      rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      rcases n with _ | k
      · rw [pow_zero]
        exact one_dvd a
      · exact hall k
    exact ha ha0
  let n : ℕ := Nat.find hex
  have hn_not : ¬ (p : UntiltInt p F) ^ (n + 1) ∣ a := Nat.find_spec hex
  have hn_dvd_p : (p : UntiltInt p F) ^ n ∣ a := by
    rcases eq_or_ne n 0 with h0 | hpos
    · rw [h0, pow_zero]
      exact one_dvd a
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have hlt : k < n := by omega
      have hnotnot := Nat.find_min hex hlt
      push Not at hnotnot
      rwa [hk]
  have hn_dvd : (-(p : UntiltInt p F)) ^ n ∣ a := by
    obtain ⟨d, hd⟩ := hn_dvd_p
    refine ⟨(-1 : UntiltInt p F) ^ n * d, ?_⟩
    rw [hd, ← mul_assoc, ← mul_pow, neg_mul_neg, mul_one]
  obtain ⟨b, hb⟩ := hn_dvd
  have hb_not_p : ¬ (p : UntiltInt p F) ∣ b := by
    rintro ⟨d, rfl⟩
    apply hn_not
    refine ⟨(-1 : UntiltInt p F) ^ n * d, ?_⟩
    rw [hb, neg_eq_neg_one_mul (p : UntiltInt p F), mul_pow, pow_succ]
    ring
  let modEquiv := (untiltGen_isDistinguished p F).modPQuotientEquiv
  obtain ⟨s₀, hs₀⟩ := Ideal.Quotient.mk_surjective
    (modEquiv (Ideal.Quotient.mk (Ideal.span {(p : UntiltInt p F)}) b))
  have hsymm := (untiltGen_isDistinguished p F).modPQuotientEquiv_symm_mk s₀
  rw [hs₀, modEquiv.symm_apply_apply] at hsymm
  have hsub_mem : b - sharpInt p F s₀ ∈ Ideal.span {(p : UntiltInt p F)} :=
    Ideal.Quotient.eq.mp hsymm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub_mem
  have hb_eq : b = sharpInt p F s₀ + (p : UntiltInt p F) * c := by
    linear_combination hc
  have hnot_dvd_s₀ : ¬ chooseUniformizer F ∣ s₀ := by
    rintro ⟨q, rfl⟩
    apply hb_not_p
    rw [hb_eq, map_mul, sharpInt_uniformizer]
    refine ⟨-sharpInt p F q + c, ?_⟩
    ring
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ hnot_dvd_s₀ (h0 ▸ dvd_zero _)
  have hs₀F_ne : (s₀ : F) ≠ 0 := fun h0 ↦ hs₀_ne (Subtype.ext h0)
  have hϖ_lt_s₀ : ‖(chooseUniformizer F : F)‖ < ‖(s₀ : F)‖ := by
    by_contra! hle
    exact hnot_dvd_s₀ ((dvd_valuationSubring_iff F).mpr hle)
  have ht_le : ‖(chooseUniformizer F : F) / (s₀ : F)‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ hϖ_lt_s₀.le (norm_nonneg _)
  let t : valuationSubring F := ⟨(chooseUniformizer F : F) / (s₀ : F),
    mem_valuationSubring_iff.mpr ht_le⟩
  have ht_lt1 : ‖(t : F)‖ < 1 := by
    change ‖(chooseUniformizer F : F) / (s₀ : F)‖ < 1
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hs₀F_ne)).mpr hϖ_lt_s₀
  have hmul_t : s₀ * t = chooseUniformizer F := by
    apply Subtype.ext
    change (s₀ : F) * ((chooseUniformizer F : F) / (s₀ : F)) = (chooseUniformizer F : F)
    exact mul_div_cancel₀ _ hs₀F_ne
  have hp_eq : (p : UntiltInt p F) = -(sharpInt p F s₀ * sharpInt p F t) := by
    have h1 := congrArg (sharpInt p F) hmul_t
    rw [map_mul, sharpInt_uniformizer] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  have hb_fact : b = sharpInt p F s₀ * (1 - sharpInt p F t * c) := by
    rw [hb_eq, hp_eq]
    ring
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (chooseUniformizer_norm_pos F) ht_lt1
  let M : ℕ := m + 1
  have htM_le : ‖(t : F)‖ ^ M ≤ ‖(chooseUniformizer F : F)‖ :=
    (pow_le_pow_of_le_one (norm_nonneg _) ht_lt1.le (Nat.le_succ m)).trans hm.le
  have hϖ_dvd_tM : chooseUniformizer F ∣ t ^ M := by
    rw [dvd_valuationSubring_iff]
    change ‖(t : F) ^ M‖ ≤ ‖(chooseUniformizer F : F)‖
    rw [norm_pow]
    exact htM_le
  obtain ⟨d, hd⟩ := hϖ_dvd_tM
  have hpow_mem_jac : (sharpInt p F t * c) ^ M ∈ Ring.jacobson (UntiltInt p F) := by
    refine IsAdicComplete.le_jacobson (I := Ideal.span {(p : UntiltInt p F)}) ?_
    rw [Ideal.mem_span_singleton, mul_pow, ← map_pow, hd, map_mul, sharpInt_uniformizer]
    exact ⟨-sharpInt p F d * c ^ M, by ring⟩
  have hunit_pow : IsUnit (1 - (sharpInt p F t * c) ^ M) := by
    have hmem := Ring.mem_jacobson_iff.mp hpow_mem_jac (-1)
    rw [mul_neg, mul_one, add_comm, ← sub_eq_add_neg] at hmem
    exact hmem
  have hgeom : (1 - sharpInt p F t * c) *
      (∑ i ∈ Finset.range M, (sharpInt p F t * c) ^ i) =
      1 - (sharpInt p F t * c) ^ M := by
    linear_combination geom_sum_mul_neg (sharpInt p F t * c) M
  have hunit_factor : IsUnit (1 - sharpInt p F t * c) :=
    isUnit_of_mul_isUnit_left (hgeom ▸ hunit_pow)
  let s : valuationSubring F := chooseUniformizer F ^ n * s₀
  have hs_ne : s ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (chooseUniformizer_ne_zero F)) hs₀_ne
  refine ⟨s, hs_ne, hunit_factor.unit, ?_⟩
  have hpow_sharp : (-(p : UntiltInt p F)) ^ n = sharpInt p F (chooseUniformizer F ^ n) := by
    rw [map_pow, sharpInt_uniformizer]
  rw [IsUnit.unit_spec, hb, hb_fact, hpow_sharp, ← mul_assoc, ← map_mul]

private noncomputable instance instUntiltIntIsDomain : IsDomain (UntiltInt p F) := by
  have _instNontriv : Nontrivial (UntiltInt p F) := nontrivial_untiltInt p F
  have _instNZD : NoZeroDivisors (UntiltInt p F) := ⟨fun {a b} hab ↦ by
    by_cases ha : a = 0
    · exact Or.inl ha
    · obtain ⟨s, hs, u, rfl⟩ := exists_sharpInt_mul_unit p F ha
      have hub : (u : UntiltInt p F) * b = 0 :=
        (mem_nonZeroDivisors_iff.mp (sharpInt_mem_nonZeroDivisors p F hs)).1 (u * b) (by
          rw [← mul_assoc]
          exact hab)
      exact Or.inr (u.mul_right_eq_zero.mp hub)⟩
  exact NoZeroDivisors.to_isDomain (UntiltInt p F)

private theorem norm_eq_of_sharpInt_mul_unit {s₁ s₂ : valuationSubring F}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) {u₁ u₂ : (UntiltInt p F)ˣ}
    (heq : sharpInt p F s₁ * u₁ = sharpInt p F s₂ * u₂) :
    ‖(s₁ : F)‖ = ‖(s₂ : F)‖ := by
  have hnot_lt : ∀ {x y : valuationSubring F}, x ≠ 0 → y ≠ 0 →
      ∀ {v₁ v₂ : (UntiltInt p F)ˣ}, sharpInt p F x * v₁ = sharpInt p F y * v₂ →
      ¬ ‖(x : F)‖ < ‖(y : F)‖ := by
    intro x y hx hy v₁ v₂ hxy hlt
    have hyF : (y : F) ≠ 0 := fun h0 ↦ hy (Subtype.ext h0)
    have hr_le : ‖(x : F) / (y : F)‖ ≤ 1 := by
      rw [norm_div]
      exact div_le_one_of_le₀ hlt.le (norm_nonneg _)
    let r : valuationSubring F := ⟨(x : F) / (y : F), mem_valuationSubring_iff.mpr hr_le⟩
    have hr_lt1 : ‖(r : F)‖ < 1 := by
      change ‖(x : F) / (y : F)‖ < 1
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hyF)).mpr hlt
    have hmul_r : y * r = x := Subtype.ext (mul_div_cancel₀ _ hyF)
    have hcancel : sharpInt p F r * v₁ = v₂ := by
      apply mul_left_cancel₀ (sharpInt_ne_zero p F hy)
      rw [← mul_assoc, ← map_mul, hmul_r, hxy]
    have hunit_r : IsUnit (sharpInt p F r) :=
      isUnit_of_mul_isUnit_left (hcancel ▸ v₂.isUnit)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (chooseUniformizer_norm_pos F) hr_lt1
    have hϖ_dvd : chooseUniformizer F ∣ r ^ m := by
      rw [dvd_valuationSubring_iff]
      change ‖(r : F) ^ m‖ ≤ ‖(chooseUniformizer F : F)‖
      rw [norm_pow]
      exact hm.le
    obtain ⟨q, hq⟩ := hϖ_dvd
    have hunit_rm : IsUnit (sharpInt p F (r ^ m)) := by
      rw [map_pow]
      exact hunit_r.pow m
    rw [hq, map_mul, sharpInt_uniformizer] at hunit_rm
    have hunit_neg_p : IsUnit (-(p : UntiltInt p F)) := isUnit_of_mul_isUnit_left hunit_rm
    have hunit_p : IsUnit (p : UntiltInt p F) := by
      simpa only [neg_neg] using hunit_neg_p.neg
    exact not_isUnit_natCast_untiltInt p F hunit_p
  exact le_antisymm (not_lt.mp (hnot_lt hs₂ hs₁ heq.symm)) (not_lt.mp (hnot_lt hs₁ hs₂ heq))

private noncomputable def normInt (a : UntiltInt p F) : ℝ := by
  classical
  exact if ha : a = 0 then 0 else ‖((exists_sharpInt_mul_unit p F ha).choose : F)‖

private theorem normInt_zero : normInt p F 0 = 0 := by
  simp [normInt]

private theorem normInt_of_sharpInt_mul_unit {a : UntiltInt p F} {s : valuationSubring F}
    (hs : s ≠ 0) {u : (UntiltInt p F)ˣ} (ha : a = sharpInt p F s * u) :
    normInt p F a = ‖(s : F)‖ := by
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact mul_ne_zero (sharpInt_ne_zero p F hs) u.ne_zero
  classical
  have hdef : normInt p F a = ‖((exists_sharpInt_mul_unit p F ha0).choose : F)‖ := by
    simp [normInt, ha0]
  rw [hdef]
  obtain ⟨hs', u', hu'⟩ := (exists_sharpInt_mul_unit p F ha0).choose_spec
  exact norm_eq_of_sharpInt_mul_unit p F hs' hs (hu'.symm.trans ha)

private theorem normInt_sharpInt (s : valuationSubring F) :
    normInt p F (sharpInt p F s) = ‖(s : F)‖ := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [map_zero, normInt_zero, ZeroMemClass.coe_zero, norm_zero]
  · exact normInt_of_sharpInt_mul_unit p F hs (u := 1) (by rw [Units.val_one, mul_one])

private theorem normInt_one : normInt p F 1 = 1 := by
  simpa using normInt_sharpInt p F 1

private theorem normInt_nonneg (a : UntiltInt p F) : 0 ≤ normInt p F a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [normInt_zero]
  · obtain ⟨s, hs, u, hu⟩ := exists_sharpInt_mul_unit p F ha
    rw [normInt_of_sharpInt_mul_unit p F hs hu]
    exact norm_nonneg _

private theorem normInt_le_one (a : UntiltInt p F) : normInt p F a ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [normInt_zero]
    exact zero_le_one
  · obtain ⟨s, hs, u, hu⟩ := exists_sharpInt_mul_unit p F ha
    rw [normInt_of_sharpInt_mul_unit p F hs hu]
    exact mem_valuationSubring_iff.mp s.2

private theorem normInt_eq_zero_iff {a : UntiltInt p F} : normInt p F a = 0 ↔ a = 0 := by
  constructor
  · intro h0
    by_contra ha
    obtain ⟨s, hs, u, hu⟩ := exists_sharpInt_mul_unit p F ha
    rw [normInt_of_sharpInt_mul_unit p F hs hu, norm_eq_zero] at h0
    exact hs (Subtype.ext h0)
  · rintro rfl
    exact normInt_zero p F

private theorem normInt_mul (a b : UntiltInt p F) :
    normInt p F (a * b) = normInt p F a * normInt p F b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul, normInt_zero, zero_mul]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, normInt_zero, mul_zero]
  obtain ⟨s₁, hs₁, u₁, ha_eq⟩ := exists_sharpInt_mul_unit p F ha
  obtain ⟨s₂, hs₂, u₂, hb_eq⟩ := exists_sharpInt_mul_unit p F hb
  have hab_eq : a * b = sharpInt p F (s₁ * s₂) * ↑(u₁ * u₂) := by
    rw [ha_eq, hb_eq, map_mul, Units.val_mul]
    ring
  rw [normInt_of_sharpInt_mul_unit p F (mul_ne_zero hs₁ hs₂) hab_eq,
    normInt_of_sharpInt_mul_unit p F hs₁ ha_eq,
    normInt_of_sharpInt_mul_unit p F hs₂ hb_eq]
  change ‖(s₁ : F) * (s₂ : F)‖ = ‖(s₁ : F)‖ * ‖(s₂ : F)‖
  exact norm_mul _ _

private theorem dvd_iff_normInt_le {a b : UntiltInt p F} :
    b ∣ a ↔ normInt p F a ≤ normInt p F b := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [normInt_mul]
    exact mul_le_of_le_one_right (normInt_nonneg p F b) (normInt_le_one p F c)
  · intro hle
    rcases eq_or_ne a 0 with rfl | ha
    · exact dvd_zero b
    have hb : b ≠ 0 := by
      intro hb0
      rw [hb0, normInt_zero] at hle
      exact ha ((normInt_eq_zero_iff p F).mp (le_antisymm hle (normInt_nonneg p F a)))
    obtain ⟨s₁, hs₁, u₁, ha_eq⟩ := exists_sharpInt_mul_unit p F ha
    obtain ⟨s₂, hs₂, u₂, hb_eq⟩ := exists_sharpInt_mul_unit p F hb
    rw [normInt_of_sharpInt_mul_unit p F hs₁ ha_eq,
      normInt_of_sharpInt_mul_unit p F hs₂ hb_eq] at hle
    obtain ⟨r, hr⟩ := (dvd_valuationSubring_iff F).mpr hle
    refine ⟨↑u₂⁻¹ * sharpInt p F r * u₁, ?_⟩
    rw [ha_eq, hb_eq, hr, map_mul]
    have hu₂ : (u₂ : UntiltInt p F) * ↑u₂⁻¹ = 1 := u₂.mul_inv
    linear_combination -sharpInt p F s₂ * sharpInt p F r * (u₁ : UntiltInt p F) * hu₂

private theorem normInt_add_le_max (a b : UntiltInt p F) :
    normInt p F (a + b) ≤ max (normInt p F a) (normInt p F b) := by
  rcases le_total (normInt p F a) (normInt p F b) with hab | hba
  · rw [max_eq_right hab]
    have hdvd_a : b ∣ a := (dvd_iff_normInt_le p F).mpr hab
    exact (dvd_iff_normInt_le p F).mp (dvd_add hdvd_a (dvd_refl b))
  · rw [max_eq_left hba]
    have hdvd_b : a ∣ b := (dvd_iff_normInt_le p F).mpr hba
    exact (dvd_iff_normInt_le p F).mp (dvd_add (dvd_refl a) hdvd_b)

private theorem normInt_natCast_p :
    normInt p F (p : UntiltInt p F) = ‖(chooseUniformizer F : F)‖ := by
  have hneg : (p : UntiltInt p F) =
      sharpInt p F (chooseUniformizer F) * ↑(-1 : (UntiltInt p F)ˣ) := by
    rw [sharpInt_uniformizer, Units.val_neg, Units.val_one]
    ring
  exact normInt_of_sharpInt_mul_unit p F (chooseUniformizer_ne_zero F) hneg

/-- Carrier of the characteristic-zero untilt field `FractionRing (W(O_F) ⧸ ([ϖ] + p))`. -/
@[ext]
private structure UntiltCarrier : Type u where
  val : FractionRing (UntiltInt p F)

@[instance_reducible]
private noncomputable def untiltCarrierCommRing : CommRing (UntiltCarrier p F) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨(n : FractionRing (UntiltInt p F))⟩
  intCast n := ⟨(n : FractionRing (UntiltInt p F))⟩
  add_assoc a b c := UntiltCarrier.ext (add_assoc a.val b.val c.val)
  zero_add a := UntiltCarrier.ext (zero_add a.val)
  add_zero a := UntiltCarrier.ext (add_zero a.val)
  nsmul_zero a := UntiltCarrier.ext (zero_nsmul a.val)
  nsmul_succ n a := UntiltCarrier.ext (succ_nsmul a.val n)
  zsmul_zero' a := UntiltCarrier.ext (zero_zsmul a.val)
  zsmul_succ' n a := UntiltCarrier.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := UntiltCarrier.ext (SubNegMonoid.zsmul_neg' n a.val)
  sub_eq_add_neg a b := UntiltCarrier.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := UntiltCarrier.ext (neg_add_cancel a.val)
  add_comm a b := UntiltCarrier.ext (add_comm a.val b.val)
  left_distrib a b c := UntiltCarrier.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := UntiltCarrier.ext (right_distrib a.val b.val c.val)
  zero_mul a := UntiltCarrier.ext (zero_mul a.val)
  mul_zero a := UntiltCarrier.ext (mul_zero a.val)
  mul_assoc a b c := UntiltCarrier.ext (mul_assoc a.val b.val c.val)
  one_mul a := UntiltCarrier.ext (one_mul a.val)
  mul_one a := UntiltCarrier.ext (mul_one a.val)
  npow_zero a := UntiltCarrier.ext (pow_zero a.val)
  npow_succ n a := UntiltCarrier.ext (pow_succ a.val n)
  natCast_zero := UntiltCarrier.ext Nat.cast_zero
  natCast_succ n := UntiltCarrier.ext (Nat.cast_succ n)
  intCast_ofNat n := UntiltCarrier.ext (Int.cast_natCast n)
  intCast_negSucc n := UntiltCarrier.ext (Int.cast_negSucc n)
  mul_comm a b := UntiltCarrier.ext (mul_comm a.val b.val)

@[instance_reducible]
private noncomputable def untiltFieldBase : Field (UntiltCarrier p F) :=
  let _instCR : CommRing (UntiltCarrier p F) := untiltCarrierCommRing p F
  { untiltCarrierCommRing p F with
    inv := fun x ↦ ⟨x.val⁻¹⟩
    exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg UntiltCarrier.val h)⟩
    mul_inv_cancel := fun x hx ↦ UntiltCarrier.ext
      (mul_inv_cancel₀ (fun h0 ↦ hx (UntiltCarrier.ext h0)))
    inv_zero := UntiltCarrier.ext inv_zero
    nnqsmul := _
    qsmul := _ }

private noncomputable def normFrac (x : FractionRing (UntiltInt p F)) : ℝ :=
  let pair := (IsLocalization.surj (UntiltInt p F)⁰ x).choose
  normInt p F pair.1 / normInt p F pair.2.1

private theorem normFrac_eq_div {x : FractionRing (UntiltInt p F)} {a b : UntiltInt p F}
    (hb : b ≠ 0)
    (hx : x * algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) b =
      algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) a) :
    normFrac p F x = normInt p F a / normInt p F b := by
  let pair := (IsLocalization.surj (UntiltInt p F)⁰ x).choose
  have hspec : x * algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) pair.2.1 =
      algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) pair.1 :=
    (IsLocalization.surj (UntiltInt p F)⁰ x).choose_spec
  have hpair_ne : pair.2.1 ≠ 0 := nonZeroDivisors.ne_zero pair.2.2
  have hmap_eq :
      algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (pair.1 * b) =
        algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (a * pair.2.1) := by
    rw [map_mul, map_mul, ← hspec, mul_assoc, mul_comm _ (algebraMap _ _ b), ← mul_assoc, hx]
  have hint_eq : pair.1 * b = a * pair.2.1 :=
    IsFractionRing.injective (UntiltInt p F) (FractionRing (UntiltInt p F)) hmap_eq
  have hnorm_eq := congrArg (normInt p F) hint_eq
  rw [normInt_mul, normInt_mul] at hnorm_eq
  have hnb : normInt p F b ≠ 0 := (normInt_eq_zero_iff p F).not.mpr hb
  have hnp : normInt p F pair.2.1 ≠ 0 := (normInt_eq_zero_iff p F).not.mpr hpair_ne
  change normInt p F pair.1 / normInt p F pair.2.1 = normInt p F a / normInt p F b
  rwa [div_eq_div_iff hnp hnb]

private theorem normFrac_algebraMap (a : UntiltInt p F) :
    normFrac p F (algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) a) =
      normInt p F a := by
  rw [normFrac_eq_div p F (a := a) (b := 1) one_ne_zero (by rw [map_one, mul_one]),
    normInt_one, div_one]

private theorem normFrac_add_le_max (x y : FractionRing (UntiltInt p F)) :
    normFrac p F (x + y) ≤ max (normFrac p F x) (normFrac p F y) := by
  obtain ⟨⟨a₁, b₁⟩, h₁⟩ := IsLocalization.surj (UntiltInt p F)⁰ x
  obtain ⟨⟨a₂, b₂⟩, h₂⟩ := IsLocalization.surj (UntiltInt p F)⁰ y
  dsimp only at h₁ h₂
  have hb₁ : b₁.1 ≠ 0 := nonZeroDivisors.ne_zero b₁.2
  have hb₂ : b₂.1 ≠ 0 := nonZeroDivisors.ne_zero b₂.2
  have hb₁₂ : b₁.1 * b₂.1 ≠ 0 := mul_ne_zero hb₁ hb₂
  have hsum : (x + y) * algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (b₁.1 * b₂.1) =
      algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (a₁ * b₂.1 + a₂ * b₁.1) := by
    have hleft : x * algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (b₁.1 * b₂.1) =
        algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (a₁ * b₂.1) := by
      rw [map_mul, ← mul_assoc, h₁, map_mul]
    have hright : y * algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (b₁.1 * b₂.1) =
        algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (a₂ * b₁.1) := by
      rw [map_mul, mul_comm (algebraMap _ _ b₁.1), ← mul_assoc, h₂, map_mul]
    rw [add_mul, hleft, hright, map_add]
  rw [normFrac_eq_div p F hb₁₂ hsum, normFrac_eq_div p F hb₁ h₁, normFrac_eq_div p F hb₂ h₂]
  have hnb₁ : normInt p F b₁.1 ≠ 0 := (normInt_eq_zero_iff p F).not.mpr hb₁
  have hnb₂ : normInt p F b₂.1 ≠ 0 := (normInt_eq_zero_iff p F).not.mpr hb₂
  have hpos₁ : 0 < normInt p F b₁.1 := lt_of_le_of_ne (normInt_nonneg p F b₁.1) hnb₁.symm
  have hpos₂ : 0 < normInt p F b₂.1 := lt_of_le_of_ne (normInt_nonneg p F b₂.1) hnb₂.symm
  rw [normInt_mul, div_le_iff₀ (mul_pos hpos₁ hpos₂)]
  refine (normInt_add_le_max p F _ _).trans ?_
  rw [normInt_mul, normInt_mul]
  rcases le_total (normInt p F a₁ / normInt p F b₁.1)
      (normInt p F a₂ / normInt p F b₂.1) with hle | hle
  · rw [max_eq_right hle]
    have hmul : normInt p F a₁ * normInt p F b₂.1 ≤ normInt p F a₂ * normInt p F b₁.1 := by
      have hdiv := (div_le_div_iff₀ hpos₁ hpos₂).mp hle
      linarith
    rw [max_eq_right hmul]
    have heq : normInt p F a₂ / normInt p F b₂.1 * (normInt p F b₁.1 * normInt p F b₂.1) =
        normInt p F a₂ * normInt p F b₁.1 := by
      field_simp [hpos₂.ne']
    linarith
  · rw [max_eq_left hle]
    have hmul : normInt p F a₂ * normInt p F b₁.1 ≤ normInt p F a₁ * normInt p F b₂.1 := by
      have hdiv := (div_le_div_iff₀ hpos₂ hpos₁).mp hle
      linarith
    rw [max_eq_left hmul]
    have heq : normInt p F a₁ / normInt p F b₁.1 * (normInt p F b₁.1 * normInt p F b₂.1) =
        normInt p F a₁ * normInt p F b₂.1 := by
      field_simp [hpos₁.ne']
    linarith

private noncomputable def untiltAbsoluteValue :
    let _instF : Field (UntiltCarrier p F) := untiltFieldBase p F
    AbsoluteValue (UntiltCarrier p F) ℝ :=
  let _instF : Field (UntiltCarrier p F) := untiltFieldBase p F
  { toFun := fun x ↦ normFrac p F x.val
    map_mul' := fun x y ↦ by
      obtain ⟨⟨a₁, b₁⟩, h₁⟩ := IsLocalization.surj (UntiltInt p F)⁰ x.val
      obtain ⟨⟨a₂, b₂⟩, h₂⟩ := IsLocalization.surj (UntiltInt p F)⁰ y.val
      dsimp only at h₁ h₂
      have hb₁ : b₁.1 ≠ 0 := nonZeroDivisors.ne_zero b₁.2
      have hb₂ : b₂.1 ≠ 0 := nonZeroDivisors.ne_zero b₂.2
      have hprod : (x.val * y.val) *
          algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (b₁.1 * b₂.1) =
          algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) (a₁ * a₂) := by
        rw [map_mul, map_mul, ← h₁, ← h₂]
        ring
      change normFrac p F (x.val * y.val) = normFrac p F x.val * normFrac p F y.val
      rw [normFrac_eq_div p F (mul_ne_zero hb₁ hb₂) hprod, normFrac_eq_div p F hb₁ h₁,
        normFrac_eq_div p F hb₂ h₂, normInt_mul, normInt_mul, div_mul_div_comm]
    nonneg' := fun x ↦ by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (UntiltInt p F)⁰ x.val
      dsimp only at h
      rw [normFrac_eq_div p F (nonZeroDivisors.ne_zero b.2) h]
      exact div_nonneg (normInt_nonneg p F a) (normInt_nonneg p F b.1)
    eq_zero' := fun x ↦ by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (UntiltInt p F)⁰ x.val
      dsimp only at h
      have hb : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
      have hnb : normInt p F b.1 ≠ 0 := (normInt_eq_zero_iff p F).not.mpr hb
      change normFrac p F x.val = 0 ↔ x = ⟨0⟩
      rw [normFrac_eq_div p F hb h, div_eq_zero_iff, or_iff_left hnb, normInt_eq_zero_iff]
      constructor
      · intro ha0
        rw [ha0, map_zero] at h
        have hmap_ne : algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) b.1 ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
        exact UntiltCarrier.ext ((mul_eq_zero.mp h).resolve_right hmap_ne)
      · rintro rfl
        change (0 : FractionRing (UntiltInt p F)) * _ = _ at h
        rw [zero_mul, ← map_zero (algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)))] at h
        exact IsFractionRing.injective (UntiltInt p F) (FractionRing (UntiltInt p F)) h.symm
    add_le' := fun x y ↦
      (normFrac_add_le_max p F x.val y.val).trans
        (max_le (le_add_of_nonneg_right (by
            obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (UntiltInt p F)⁰ y.val
            dsimp only at h
            rw [normFrac_eq_div p F (nonZeroDivisors.ne_zero b.2) h]
            exact div_nonneg (normInt_nonneg p F a) (normInt_nonneg p F b.1)))
          (le_add_of_nonneg_left (by
            obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (UntiltInt p F)⁰ x.val
            dsimp only at h
            rw [normFrac_eq_div p F (nonZeroDivisors.ne_zero b.2) h]
            exact div_nonneg (normInt_nonneg p F a) (normInt_nonneg p F b.1)))) }

private noncomputable instance instUntiltCarrierNormedField : NormedField (UntiltCarrier p F) :=
  let _instF : Field (UntiltCarrier p F) := untiltFieldBase p F
  (untiltAbsoluteValue p F).toNormedField

private instance instUntiltCarrierUltrametric : IsUltrametricDist (UntiltCarrier p F) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦
    normFrac_add_le_max p F x.val y.val

private noncomputable def intToCarrier : UntiltInt p F →+* UntiltCarrier p F where
  toFun a := ⟨algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) a⟩
  map_one' := UntiltCarrier.ext (map_one _)
  map_mul' a b := UntiltCarrier.ext (map_mul _ a b)
  map_zero' := UntiltCarrier.ext (map_zero _)
  map_add' a b := UntiltCarrier.ext (map_add _ a b)

private theorem intToCarrier_injective : Function.Injective (intToCarrier p F) :=
  fun _ _ h ↦ IsFractionRing.injective (UntiltInt p F) (FractionRing (UntiltInt p F))
    (congrArg UntiltCarrier.val h)

private theorem norm_intToCarrier (a : UntiltInt p F) :
    ‖intToCarrier p F a‖ = normInt p F a :=
  normFrac_algebraMap p F a

private theorem norm_natCast_p_carrier :
    ‖(p : UntiltCarrier p F)‖ = ‖(chooseUniformizer F : F)‖ := by
  have heq : (p : UntiltCarrier p F) = intToCarrier p F (p : UntiltInt p F) := by
    rw [map_natCast]
  rw [heq, norm_intToCarrier, normInt_natCast_p]

private noncomputable instance instUntiltCarrierNontriviallyNormedField :
    NontriviallyNormedField (UntiltCarrier p F) := by
  refine NontriviallyNormedField.ofNormNeOne ⟨(p : UntiltCarrier p F), ?_, ?_⟩
  · intro hp0
    have hnorm := norm_natCast_p_carrier p F
    rw [hp0, norm_zero] at hnorm
    exact (chooseUniformizer_norm_pos F).ne' hnorm.symm
  · rw [norm_natCast_p_carrier]
    exact (chooseUniformizer_norm_lt_one F).ne

private instance instUntiltCarrierCharZero : CharZero (UntiltCarrier p F) := by
  refine charZero_of_inj_zero fun n hn ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rfl
    · have hp : p.Prime := Fact.out
      by_cases hdvd : p ∣ n
      · obtain ⟨m, rfl⟩ := hdvd
        have hm0_ne : m ≠ 0 := fun h0 ↦ hn0 (by rw [h0, mul_zero])
        have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0_ne) hp.one_lt
        have hp_ne : (p : UntiltCarrier p F) ≠ 0 := by
          intro hp0
          have hnorm := norm_natCast_p_carrier p F
          rw [hp0, norm_zero] at hnorm
          exact (chooseUniformizer_norm_pos F).ne' hnorm.symm
        have hm0 : (m : UntiltCarrier p F) = 0 := by
          rw [Nat.cast_mul] at hn
          exact (mul_eq_zero.mp hn).resolve_left hp_ne
        exact absurd (ih m hm_lt hm0) hm0_ne
      · exfalso
        let _instFactA : Fact ¬IsUnit (p : UntiltInt p F) := ⟨not_isUnit_natCast_untiltInt p F⟩
        have _instCharQ : CharP (valuationSubring F ⧸ Ideal.span {(untiltGen p F).coeff 0}) p :=
          (untiltGen_isDistinguished p F).charP_quotient_coeff_zero
        have hnA : (n : UntiltInt p F) = 0 := by
          apply intToCarrier_injective p F
          rw [map_natCast, map_zero]
          exact hn
        let modEquiv := (untiltGen_isDistinguished p F).modPQuotientEquiv
        have hq0 : (n : valuationSubring F ⧸ Ideal.span {(untiltGen p F).coeff 0}) = 0 := by
          rw [← map_natCast (modEquiv.toRingHom.comp
            (Ideal.Quotient.mk (Ideal.span {(p : UntiltInt p F)}))),
            RingHom.comp_apply, hnA, map_zero, map_zero]
        exact hdvd ((CharP.cast_eq_zero_iff _ p n).mp hq0)

private theorem exists_intToCarrier_of_norm_le_one {x : UntiltCarrier p F} (hx : ‖x‖ ≤ 1) :
    ∃ a : UntiltInt p F, intToCarrier p F a = x := by
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (UntiltInt p F)⁰ x.val
  dsimp only at h
  have hb : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hnb : normInt p F b.1 ≠ 0 := (normInt_eq_zero_iff p F).not.mpr hb
  have hpos : 0 < normInt p F b.1 := lt_of_le_of_ne (normInt_nonneg p F b.1) hnb.symm
  have hle : normInt p F a ≤ normInt p F b.1 := by
    have hdiv : normInt p F a / normInt p F b.1 ≤ 1 := by
      rw [← normFrac_eq_div p F hb h]
      exact hx
    exact (div_le_one hpos).mp hdiv
  obtain ⟨c, hc⟩ := (dvd_iff_normInt_le p F).mpr hle
  refine ⟨c, UntiltCarrier.ext ?_⟩
  have hmap_ne : algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) b.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  apply mul_right_cancel₀ hmap_ne
  change algebraMap (UntiltInt p F) (FractionRing (UntiltInt p F)) c * _ = _
  rw [h, hc, map_mul, mul_comm]

private noncomputable def untiltIntEquivPowerBounded :
    UntiltInt p F ≃+* powerBoundedSubring (UntiltCarrier p F) where
  toFun a := ⟨intToCarrier p F a,
    mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr
      ((norm_intToCarrier p F a).trans_le (normInt_le_one p F a)))⟩
  invFun x := (exists_intToCarrier_of_norm_le_one p F
    (isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.2))).choose
  left_inv a := intToCarrier_injective p F
    (exists_intToCarrier_of_norm_le_one p F
      ((norm_intToCarrier p F a).trans_le (normInt_le_one p F a))).choose_spec
  right_inv x := Subtype.ext (exists_intToCarrier_of_norm_le_one p F
    (isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.2))).choose_spec
  map_mul' a b := Subtype.ext (map_mul (intToCarrier p F) a b)
  map_add' a b := Subtype.ext (map_add (intToCarrier p F) a b)

private instance instUntiltCarrierCompleteSpace : CompleteSpace (UntiltCarrier p F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨R, hR⟩ := hf.isBounded_range.subset_ball (0 : UntiltCarrier p F)
  let C : ℝ := max R 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hf_bound : ∀ n, ‖f n‖ ≤ C := by
    intro n
    have hmem := hR ⟨n, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hmem
    exact hmem.le.trans (le_max_left R 1)
  have hp_pos : 0 < ‖(p : UntiltCarrier p F)‖ := by
    rw [norm_natCast_p_carrier]
    exact chooseUniformizer_norm_pos F
  have hp_lt1 : ‖(p : UntiltCarrier p F)‖ < 1 := by
    rw [norm_natCast_p_carrier]
    exact chooseUniformizer_norm_lt_one F
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC_pos) hp_lt1
  let g : ℕ → UntiltCarrier p F := fun n ↦ (p : UntiltCarrier p F) ^ M * f n
  have hg_le1 : ∀ n, ‖g n‖ ≤ 1 := by
    intro n
    rw [norm_mul, norm_pow]
    calc
      ‖(p : UntiltCarrier p F)‖ ^ M * ‖f n‖ ≤ C⁻¹ * C :=
        mul_le_mul hM.le (hf_bound n) (norm_nonneg _) (inv_nonneg.mpr hC_pos.le)
      _ = 1 := inv_mul_cancel₀ hC_pos.ne'
  have hpM_pos : 0 < ‖(p : UntiltCarrier p F)‖ ^ M := pow_pos hp_pos M
  let aSeq : ℕ → UntiltInt p F := fun n ↦
    (exists_intToCarrier_of_norm_le_one p F (hg_le1 n)).choose
  have haSeq : ∀ n, intToCarrier p F (aSeq n) = g n := fun n ↦
    (exists_intToCarrier_of_norm_le_one p F (hg_le1 n)).choose_spec
  have hexN : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖g m - g n‖ ≤ ‖(p : UntiltCarrier p F)‖ ^ k := by
    intro k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf
      (‖(p : UntiltCarrier p F)‖ ^ k / ‖(p : UntiltCarrier p F)‖ ^ M)
      (div_pos (pow_pos hp_pos k) hpM_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : ‖f m - f n‖ < ‖(p : UntiltCarrier p F)‖ ^ k / ‖(p : UntiltCarrier p F)‖ ^ M := by
      rw [← dist_eq_norm]
      exact hN m hm n hn
    change ‖(p : UntiltCarrier p F) ^ M * f m - (p : UntiltCarrier p F) ^ M * f n‖ ≤ _
    rw [← mul_sub, norm_mul, norm_pow]
    calc
      ‖(p : UntiltCarrier p F)‖ ^ M * ‖f m - f n‖
          ≤ ‖(p : UntiltCarrier p F)‖ ^ M *
              (‖(p : UntiltCarrier p F)‖ ^ k / ‖(p : UntiltCarrier p F)‖ ^ M) :=
        mul_le_mul_of_nonneg_left hdist.le hpM_pos.le
      _ = ‖(p : UntiltCarrier p F)‖ ^ k := mul_div_cancel₀ _ hpM_pos.ne'
  let Nseq : ℕ → ℕ := fun k ↦ Nat.recOn k (hexN 0).choose
    fun j prev ↦ max (prev + 1) (hexN (j + 1)).choose
  have hNseq_mono : StrictMono Nseq :=
    strictMono_nat_of_lt_succ fun j ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hNseq_bound : ∀ k n, Nseq k ≤ n →
      ‖g (Nseq k) - g n‖ ≤ ‖(p : UntiltCarrier p F)‖ ^ k := by
    intro k n hkn
    rcases k with _ | j
    · exact (hexN 0).choose_spec (Nseq 0) le_rfl n hkn
    · have hge : (hexN (j + 1)).choose ≤ Nseq (j + 1) := le_max_right _ _
      exact (hexN (j + 1)).choose_spec (Nseq (j + 1)) hge n (hge.trans hkn)
  let instAdicA : IsAdicComplete (Ideal.span {(p : UntiltInt p F)}) (UntiltInt p F) :=
    isAdicComplete_untiltInt p F
  have hadic_cauchy : ∀ {k l : ℕ}, k ≤ l →
      aSeq (Nseq k) ≡ aSeq (Nseq l)
        [SMOD (Ideal.span {(p : UntiltInt p F)}) ^ k • (⊤ : Ideal (UntiltInt p F))] := by
    intro k l hkl
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, dvd_iff_normInt_le]
    have hp_pow : normInt p F ((p : UntiltInt p F) ^ k) = ‖(p : UntiltCarrier p F)‖ ^ k := by
      rw [← norm_intToCarrier, map_pow, map_natCast, norm_pow]
    rw [← norm_intToCarrier, map_sub, haSeq, haSeq, hp_pow]
    exact hNseq_bound k (Nseq l) (hNseq_mono.monotone hkl)
  obtain ⟨L_A, hLA⟩ := instAdicA.toIsPrecomplete.prec hadic_cauchy
  have hg_lim : Tendsto g atTop (𝓝 (intToCarrier p F L_A)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp_lt1
    refine ⟨Nseq k, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hLA_k := hLA k
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, dvd_iff_normInt_le] at hLA_k
    have hnorm_LA : ‖g (Nseq k) - intToCarrier p F L_A‖ ≤ ‖(p : UntiltCarrier p F)‖ ^ k := by
      rw [← haSeq, ← map_sub, norm_intToCarrier]
      have hp_pow : normInt p F ((p : UntiltInt p F) ^ k) = ‖(p : UntiltCarrier p F)‖ ^ k := by
        rw [← norm_intToCarrier, map_pow, map_natCast, norm_pow]
      exact hp_pow ▸ hLA_k
    have hnorm_gn : ‖g n - g (Nseq k)‖ ≤ ‖(p : UntiltCarrier p F)‖ ^ k := by
      rw [norm_sub_rev]
      exact hNseq_bound k n hn
    have htri : ‖g n - intToCarrier p F L_A‖ ≤
        max ‖g n - g (Nseq k)‖ ‖g (Nseq k) - intToCarrier p F L_A‖ := by
      simpa only [sub_add_sub_cancel] using
        IsUltrametricDist.norm_add_le_max (g n - g (Nseq k)) (g (Nseq k) - intToCarrier p F L_A)
    exact (htri.trans (max_le hnorm_gn hnorm_LA)).trans_lt hk
  have hpM_ne : (p : UntiltCarrier p F) ^ M ≠ 0 := pow_ne_zero M (norm_pos_iff.mp hp_pos)
  refine ⟨((p : UntiltCarrier p F) ^ M)⁻¹ * intToCarrier p F L_A, ?_⟩
  have hfeq : f = fun n ↦ ((p : UntiltCarrier p F) ^ M)⁻¹ * g n :=
    funext fun n ↦ (inv_mul_cancel_left₀ hpM_ne (f n)).symm
  rw [hfeq]
  exact tendsto_const_nhds.mul hg_lim

private instance instUntiltCarrierPerfectoid : IsPerfectoidField p (UntiltCarrier p F) := by
  rw [TauCeti.Perfectoid.isPerfectoidField_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨y, hy1, hyε⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := F) hε
    have hy0 : y ≠ 0 := norm_pos_iff.mp (one_pos.trans hy1)
    have hinv_le : ‖y⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hy1.le
    let s : valuationSubring F := ⟨y⁻¹, mem_valuationSubring_iff.mpr hinv_le⟩
    let z : UntiltCarrier p F := (intToCarrier p F (sharpInt p F s))⁻¹
    have hz_norm : ‖z‖ = ‖y‖ := by
      change ‖(intToCarrier p F (sharpInt p F s))⁻¹‖ = ‖y‖
      rw [norm_inv, norm_intToCarrier, normInt_sharpInt]
      change ‖y⁻¹‖⁻¹ = ‖y‖
      rw [norm_inv, inv_inv]
    exact ⟨z, hz_norm ▸ hy1, hz_norm ▸ hyε⟩
  · rw [norm_natCast_p_carrier]
    exact chooseUniformizer_norm_lt_one F
  · let _instIntPerf : IsIntegralPerfectoid p (UntiltInt p F) := isIntegralPerfectoid_untiltInt p F
    let e := untiltIntEquivPowerBounded p F
    have hspan : Ideal.span {(p : powerBoundedSubring (UntiltCarrier p F))} =
        (Ideal.span {(p : UntiltInt p F)}).map e.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    let qe : ModP (UntiltInt p F) p ≃+* ModP (powerBoundedSubring (UntiltCarrier p F)) p :=
      Ideal.quotientEquiv _ _ e hspan
    intro y
    obtain ⟨x, hx⟩ := IsIntegralPerfectoid.frobenius_surjective (p := p) (qe.symm y)
    refine ⟨qe x, ?_⟩
    dsimp only at hx ⊢
    rw [← map_pow, hx, qe.apply_symm_apply]

end WithPerfectoidF

/-- **Isometric Characteristic-Zero Untilt of a Perfectoid Field**: every perfectoid field `F` of
characteristic `p` admits a characteristic-zero perfectoid field `K` at `p` and an isometric ring
isomorphism `e : Tilt p K ≃+* F` satisfying `∀ x, ‖e x‖ = ‖x‖` and
`(valuationSubring F).comap e.toRingHom = valuationSubring (Tilt p K)`. -/
theorem exists_charZero_untilt_isometric (p : ℕ) [Fact p.Prime] (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharP F p]
    [IsPerfectoidField p F] :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharZero K) (_ : IsPerfectoidField p K)
      (e : Tilt p K ≃+* F),
      (∀ x : Tilt p K, ‖e x‖ = ‖x‖) ∧
        (valuationSubring F).comap e.toRingHom = valuationSubring (Tilt p K) := by
  let K : Type u := UntiltCarrier p F
  let _instAdicS : IsAdicComplete (Ideal.span {chooseUniformizer F}) (valuationSubring F) :=
    isAdicComplete_valuationSubring F (chooseUniformizer_norm_pos F)
      (chooseUniformizer_norm_lt_one F)
  let instAdicA : IsAdicComplete (Ideal.span {(p : UntiltInt p F)}) (UntiltInt p F) :=
    isAdicComplete_untiltInt p F
  let _instFactA : Fact ¬IsUnit (p : UntiltInt p F) := ⟨not_isUnit_natCast_untiltInt p F⟩
  let _instNilpK : Fact (IsTopologicallyNilpotent (p : K)) :=
    ⟨by
      change Tendsto (fun n : ℕ ↦ (p : K) ^ n) atTop (𝓝 0)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : K))
          (IsPerfectoidField.norm_natCast_lt_one p K)⟩
  let eA : UntiltInt p F ≃+* powerBoundedSubring K := untiltIntEquivPowerBounded p F
  have hspanPB : Ideal.span {(p : powerBoundedSubring K)} =
      (Ideal.span {(p : UntiltInt p F)}).map eA.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let qPB : ModP (UntiltInt p F) p ≃+* ModP (powerBoundedSubring K) p :=
    Ideal.quotientEquiv _ _ eA hspanPB
  have instCharModA : CharP (ModP (UntiltInt p F) p) p := inferInstance
  let _instCharModPB : CharP (ModP (powerBoundedSubring K) p) p :=
    (qPB.symm.toRingHom.charP_iff qPB.symm.injective p).mpr instCharModA
  let _instAdicPB : IsAdicComplete (Ideal.span {(p : powerBoundedSubring K)})
      (powerBoundedSubring K) :=
    { haus' := fun x hx ↦ by
        apply eA.symm.injective
        rw [map_zero]
        refine instAdicA.toIsHausdorff.haus (eA.symm x) fun n ↦ ?_
        have hxn := hx n
        rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton] at hxn ⊢
        obtain ⟨c, hc⟩ := hxn
        refine ⟨eA.symm c, ?_⟩
        apply eA.injective
        rw [map_mul, map_pow, map_natCast, eA.apply_symm_apply, eA.apply_symm_apply]
        exact hc
      prec' := fun f hf ↦ by
        have hf' : ∀ {m n : ℕ}, m ≤ n →
            eA.symm (f m) ≡ eA.symm (f n)
              [SMOD Ideal.span {(p : UntiltInt p F)} ^ m • (⊤ : Ideal (UntiltInt p F))] := by
          intro m n hmn
          have hmn' := hf hmn
          rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
            Ideal.mem_span_singleton] at hmn' ⊢
          obtain ⟨c, hc⟩ := hmn'
          refine ⟨eA.symm c, ?_⟩
          apply eA.injective
          rw [map_sub, map_mul, map_pow, map_natCast, eA.apply_symm_apply, eA.apply_symm_apply,
            eA.apply_symm_apply]
          exact hc
        obtain ⟨L, hL⟩ := instAdicA.toIsPrecomplete.prec hf'
        refine ⟨eA L, fun n ↦ ?_⟩
        have hLn := hL n
        rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton] at hLn ⊢
        obtain ⟨c, hc⟩ := hLn
        refine ⟨eA c, ?_⟩
        have heq := congrArg eA hc
        rwa [map_sub, map_mul, map_pow, map_natCast, eA.apply_symm_apply] at heq }
  let eValPlus : valuationSubring (Tilt p K) ≃+*
      uniformTilt.plusSubring p (isRingOfIntegralElements_powerBoundedSubring K) :=
    { toFun := fun x ↦ ⟨x.1.val, by
        rw [uniformTilt.mem_plusSubring_iff_coeff_zero, mem_powerBoundedSubring,
          isPowerBounded_iff_norm_le_one]
        have hx_norm : ‖(x : Tilt p K)‖ ≤ 1 := mem_valuationSubring_iff.mp x.2
        rwa [norm_eq_norm_sharp, sharp_apply] at hx_norm⟩
      invFun := fun x ↦ ⟨⟨x.1⟩, by
        rw [mem_valuationSubring_iff, norm_eq_norm_sharp, sharp_apply]
        exact isPowerBounded_iff_norm_le_one.mp
          (mem_powerBoundedSubring.mp (uniformTilt.mem_plusSubring_iff_coeff_zero.mp x.2))⟩
      left_inv := fun x ↦ Subtype.ext (Tilt.ext rfl)
      right_inv := fun x ↦ Subtype.ext rfl
      map_mul' := fun x y ↦ Subtype.ext (by
        change (x.1 * y.1).val = x.1.val * y.1.val
        rw [val_mul])
      map_add' := fun x y ↦ Subtype.ext (by
        change (x.1 + y.1).val = x.1.val + y.1.val
        rw [val_add]) }
  let ePlusPerf : uniformTilt.plusSubring p (isRingOfIntegralElements_powerBoundedSubring K) ≃+*
      Perfection (ModP (powerBoundedSubring K) p) p :=
    uniformTilt.plusEquiv (isRingOfIntegralElements_powerBoundedSubring K)
      (Ideal.span {(p : powerBoundedSubring K)})
  let ePerfA : PreTilt (UntiltInt p F) p ≃+* Perfection (ModP (powerBoundedSubring K) p) p :=
    Perfection.mapEquiv p qPB
  let eSA : valuationSubring F ≃+* PreTilt (UntiltInt p F) p :=
    (untiltGen_isDistinguished p F).preTiltQuotientEquiv (untiltGen_mem_radical p F)
  let ψ : valuationSubring F ≃+* valuationSubring (Tilt p K) :=
    ((eSA.trans ePerfA).trans ePlusPerf.symm).trans eValPlus.symm
  have hψ_sharp : ∀ s : valuationSubring F,
      sharp ((ψ s : valuationSubring (Tilt p K)) : Tilt p K) =
        intToCarrier p F (sharpInt p F s) := by
    intro s
    rw [sharp_apply]
    have hval_eq : (((ψ s : valuationSubring (Tilt p K)) : Tilt p K)).val =
        (ePlusPerf.symm (ePerfA (eSA s)) : uniformTilt p K) := rfl
    rw [hval_eq, uniformTilt.coeff_zero_plusEquiv_symm]
    suffices hteich : Perfection.teichmuller p (Ideal.span {(p : powerBoundedSubring K)})
        (ePerfA (eSA s)) = eA (sharpInt p F s) by
      rw [← Perfection.coe_teichmuller_eq_teichmuller₀, hteich]
      rfl
    refine Perfection.teichmuller_spec fun n ↦ ?_
    let rn : valuationSubring F := (frobeniusEquiv (valuationSubring F) p).symm^[n] s
    refine ⟨eA (sharpInt p F rn), ?_, ?_⟩
    · have hmap_c :
          Perfection.coeff (ModP (powerBoundedSubring K) p) p n (ePerfA (eSA s)) =
            qPB (Perfection.coeff (ModP (UntiltInt p F) p) p n (eSA s)) :=
        Perfection.coeff_mapEquiv qPB (eSA s) n
      change Ideal.Quotient.mk _ (eA (sharpInt p F rn)) =
        Perfection.coeff (ModP (powerBoundedSubring K) p) p n (ePerfA (eSA s))
      rw [hmap_c, ← PreTilt.coeff_def,
        (untiltGen_isDistinguished p F).coeff_preTiltQuotientEquiv (untiltGen_mem_radical p F)]
      exact (Ideal.quotientEquiv_mk _ _ eA hspanPB (sharpInt p F rn)).symm
    · rw [← map_pow, ← map_pow, iterate_frobeniusEquiv_symm_pow_p_pow (valuationSubring F) p s n]
      exact SModEq.refl _
  have hψ_norm : ∀ s : valuationSubring F,
      ‖((ψ s : valuationSubring (Tilt p K)) : Tilt p K)‖ = ‖(s : F)‖ := by
    intro s
    rw [norm_eq_norm_sharp, hψ_sharp, norm_intToCarrier, normInt_sharpInt]
  let e : Tilt p K ≃+* F := IsFractionRing.ringEquivOfRingEquiv ψ.symm
  have he_val : ∀ x : valuationSubring (Tilt p K), e (x : Tilt p K) = (ψ.symm x : F) :=
    fun x ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap ψ.symm x
  have he_norm : ∀ z : Tilt p K, ‖e z‖ = ‖z‖ := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · let x : valuationSubring (Tilt p K) := ⟨z, mem_valuationSubring_iff.mpr hz⟩
      have hzx : z = (x : Tilt p K) := rfl
      rw [hzx, he_val x, ← hψ_norm (ψ.symm x), ψ.apply_symm_apply]
    · push Not at hz
      have hz_inv : ‖z⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hz.le
      let x : valuationSubring (Tilt p K) := ⟨z⁻¹, mem_valuationSubring_iff.mpr hz_inv⟩
      have he_inv : e z⁻¹ = (ψ.symm x : F) := he_val x
      have hnorm_inv : ‖e z⁻¹‖ = ‖z⁻¹‖ := by
        rw [he_inv, ← hψ_norm (ψ.symm x), ψ.apply_symm_apply]
      rw [map_inv₀, norm_inv, norm_inv, inv_inj] at hnorm_inv
      exact hnorm_inv
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e,
    he_norm, ?_⟩
  ext z
  rw [ValuationSubring.mem_comap, mem_valuationSubring_iff, mem_valuationSubring_iff,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he_norm]

end WittUntiltConstruction

end Tilt

end PerfectoidField
