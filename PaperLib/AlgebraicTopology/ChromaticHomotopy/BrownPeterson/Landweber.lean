/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.BrownPeterson.Basic
public import PaperLib.RingTheory.FormalGroup.Landweber

import PaperLib.AlgebraicTopology.ChromaticHomotopy.BrownPeterson.HeightIdeal
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange

/-!
# Landweber Exactness of $BP_*$ and $E(n)_*$ vs.\ Chromatic Height and Torsion of $K(n)_*$

Building on `PaperLib.AlgebraicTopology.ChromaticHomotopy.BrownPeterson.HeightIdeal`,
this module proves Landweber exactness of both $BP_*$ and the Johnson–Wilson algebras $E(n)_*$
across all primes $\ell$, computes the $[p]$-series coefficients and exact chromatic height $n$ of
$F_{K(n)}$ over $\mathbb{F}_p(v_n)$, and proves that $K(n)_*$ fails Landweber exactness at
$\ell = p$, $k = 0$. All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.BrownPeterson.isLandweberExact_brownPetersonFormalGroup`: Landweber exactness of $BP_*$
  across all primes.
- `PaperLib.BrownPeterson.isLandweberExact_johnsonWilsonFormalGroup`: Landweber exactness of
  Johnson–Wilson $E(n)_*$ across all primes.
- `PaperLib.BrownPeterson.coeff_nsmulSeries_moravaKFormalGroup_of_lt`,
  `PaperLib.BrownPeterson.coeff_pow_nsmulSeries_moravaKFormalGroup`,
  `PaperLib.BrownPeterson.height_moravaKRatFuncFormalGroup`,
  `PaperLib.BrownPeterson.not_isLandweberExact_moravaKFormalGroup`: $[p]$-series coefficients,
  exact chromatic height $n$ over $\mathbb{F}_p(v_n)$, and non-Landweber-exactness of $K(n)_*$.

## References

- D. C. Johnson and W. S. Wilson, *$BP$ operations and Morava's extraordinary $K$-theories*,
  Math. Z. **144** (1975), 55–75, doi:10.1007/bf01214408.
- P. S. Landweber, *Homological properties of comodules over $MU_*(MU)$ and $BP_*(BP)$*,
  Amer. J. Math. **98** (1976), 591–610, doi:10.2307/2373808.
- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea
  Publishing, 2003, doi:10.1090/chel/347.
-/

public section

open BrownPeterson

namespace PaperLib.BrownPeterson

private lemma isSMulRegular_quotient_of_isUnit_natCast {R M : Type*} [CommRing R]
    {F : FormalGroup R} [F.IsComm] [AddCommGroup M] [Module R M] {q : ℕ} (hq : q.Prime)
    (hu : IsUnit (q : R)) (k : ℕ) :
    IsSMulRegular (M ⧸ (F.heightIdeal q k • (⊤ : Submodule R M)))
      (PowerSeries.coeff (q ^ k) (F.nsmulSeries q)) := by
  rcases k with _ | k
  · rw [pow_zero, F.coeff_one_nsmulSeries]
    exact fun _ _ hxy ↦ hu.smul_left_cancel.mp hxy
  · have htop : F.heightIdeal q (k + 1) = ⊤ := by
      rw [← top_le_iff, ← Ideal.span_singleton_eq_top.mpr hu, ← F.heightIdeal_one hq]
      exact F.heightIdeal_mono (Nat.succ_pos k)
    have : Subsingleton (M ⧸ (F.heightIdeal q (k + 1) • (⊤ : Submodule R M))) := by
      simp [htop, Submodule.Quotient.subsingleton_iff]
    exact fun _ _ _ ↦ Subsingleton.elim _ _

/-- **Landweber exactness of $BP_*$** across all primes $\ell$. -/
theorem isLandweberExact_brownPetersonFormalGroup (p : ℕ) [Fact p.Prime] :
    (brownPetersonFormalGroup p).IsLandweberExact (BrownPetersonRing p) := by
  rw [FormalGroup.isLandweberExact_iff_isSMulRegular]
  intro q hq k
  by_cases hqp : q = p
  · subst hqp
    have hk := ((isRegular_landweberSequence_brownPetersonFormalGroup q (k + 1)).toIsWeaklyRegular
      |>.regular_mod_prev k (by simp))
    rwa [FormalGroup.getElem_landweberSequence, FormalGroup.take_landweberSequence,
      Nat.min_eq_left k.le_succ,
      FormalGroup.span_landweberSequence_eq_heightIdeal (brownPetersonFormalGroup q) hq k] at hk
  · have hu : IsUnit (q : BrownPetersonRing p) := by
      simpa using IsUnit.map (MvPolynomial.C : IntLocalAtPrime p →+* BrownPetersonRing p)
        (isUnit_natCast_intLocalAtPrime_of_ne p hq hqp)
    exact isSMulRegular_quotient_of_isUnit_natCast hq hu k

private noncomputable def johnsonWilsonPolyFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    FormalGroup (JohnsonWilsonPolyRing p n) :=
  (brownPetersonFormalGroup p).map (brownPetersonToJohnsonWilsonPoly p n)

private instance instIsCommJohnsonWilsonPolyFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (johnsonWilsonPolyFormalGroup p n).IsComm := by
  rw [johnsonWilsonPolyFormalGroup]; infer_instance

private lemma heightIdeal_johnsonWilsonPolyFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (n : ℕ) + 1) :
    (johnsonWilsonPolyFormalGroup p n).heightIdeal p k =
      Ideal.span ({(p : JohnsonWilsonPolyRing p n)} ∪
        (fun i : {j : {m : ℕ+ // m ≤ n} // ¬ k ≤ (j.1 : ℕ)} ↦ MvPolynomial.X i.1) '' Set.univ) := by
  rw [johnsonWilsonPolyFormalGroup, ← FormalGroup.map_heightIdeal,
    heightIdeal_brownPetersonFormalGroup_eq_genIdeal, brownPetersonGenIdeal_def,
    ite_eq_right (by omega), Ideal.map_span]
  congr 1; ext f
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.image_univ, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl | ⟨⟨j, hj⟩, rfl⟩, rfl⟩
    · exact Or.inl (map_natCast (brownPetersonToJohnsonWilsonPoly p n) p)
    · have hjn : j ≤ n := by change (j : ℕ) ≤ (n : ℕ); omega
      refine Or.inr ⟨⟨⟨j, hjn⟩, not_le.mpr hj⟩, ?_⟩
      rw [brownPetersonToJohnsonWilsonPoly_def]
      simpa using (MvPolynomial.killCompl_rename_app (R := IntLocalAtPrime p)
        (f := (Subtype.val : {m : ℕ+ // m ≤ n} → ℕ+)) Subtype.val_injective
        (MvPolynomial.X ⟨j, hjn⟩)).symm
  · rintro (rfl | ⟨⟨⟨j, hjn⟩, hj⟩, rfl⟩)
    · exact ⟨p, Or.inl rfl, map_natCast _ p⟩
    · refine ⟨MvPolynomial.X j, Or.inr ⟨⟨j, not_le.mp hj⟩, rfl⟩, ?_⟩
      rw [brownPetersonToJohnsonWilsonPoly_def]
      simpa using MvPolynomial.killCompl_rename_app (R := IntLocalAtPrime p)
        (f := (Subtype.val : {m : ℕ+ // m ≤ n} → ℕ+)) Subtype.val_injective
        (MvPolynomial.X ⟨j, hjn⟩)

private lemma jw_vk_congruence (p : ℕ) [Fact p.Prime] (n k : ℕ+) (hkn : k ≤ n) :
    PowerSeries.coeff (p ^ (k : ℕ)) ((johnsonWilsonFormalGroup p n).nsmulSeries p) -
      (1 - (p : JohnsonWilsonRing p n) ^ (p ^ (k : ℕ) - 1)) *
        algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)
          (MvPolynomial.X ⟨k, hkn⟩) ∈
      (johnsonWilsonFormalGroup p n).heightIdeal p k := by
  have hcong := Ideal.mem_map_of_mem (brownPetersonToJohnsonWilson p n)
    (coeff_pow_nsmulSeries_brownPetersonFormalGroup_sub_mem_genIdeal p k)
  rw [← heightIdeal_brownPetersonFormalGroup_eq_genIdeal, FormalGroup.map_heightIdeal,
    ← johnsonWilsonFormalGroup_def] at hcong
  have hcoeff := (brownPetersonFormalGroup p).coeff_nsmulSeries_map
    (brownPetersonToJohnsonWilson p n) p (p ^ (k : ℕ))
  rw [← johnsonWilsonFormalGroup_def] at hcoeff
  simpa only [map_sub, map_mul, map_one, map_pow, map_natCast, ← hcoeff,
    brownPetersonToJohnsonWilson_X_of_le p n k hkn] using hcong

private lemma isSMulRegular_johnsonWilson_of_lt (p : ℕ) [Fact p.Prime] (n : ℕ+) {k : ℕ}
    (hkpos : 0 < k) (hklt : k < (n : ℕ)) :
    IsSMulRegular
      (JohnsonWilsonRing p n ⧸
        ((johnsonWilsonFormalGroup p n).heightIdeal p k •
          (⊤ : Submodule (JohnsonWilsonRing p n) (JohnsonWilsonRing p n))))
      (PowerSeries.coeff (p ^ k) ((johnsonWilsonFormalGroup p n).nsmulSeries p)) := by
  have hp : p.Prime := Fact.out
  set Jpoly := (johnsonWilsonPolyFormalGroup p n).heightIdeal p k
  have hJpoly := heightIdeal_johnsonWilsonPolyFormalGroup p n hkpos (by omega)
  let ePoly := (Ideal.quotEquivOfEq hJpoly).trans
    (mvPolyIntLocalQuotSpanEquiv p fun j : {m : ℕ+ // m ≤ n} ↦ k ≤ (j.1 : ℕ))
  set Rrem := MvPolynomial {j : {m : ℕ+ // m ≤ n} // k ≤ (j.1 : ℕ)} (ZMod p)
  let topIdx : {j : {m : ℕ+ // m ≤ n} // k ≤ (j.1 : ℕ)} := ⟨⟨n, le_rfl⟩, hklt.le⟩
  set Sloc := Localization.Away (MvPolynomial.X topIdx : Rrem)
  have : IsDomain Sloc := Localization.Away.isDomain (MvPolynomial.X_ne_zero topIdx)
  let φpoly : JohnsonWilsonPolyRing p n →+* Sloc :=
    (algebraMap Rrem Sloc).comp (ePoly.toRingHom.comp (Ideal.Quotient.mk Jpoly))
  have hePoly_X : ∀ (s : {j : {m : ℕ+ // m ≤ n} // k ≤ (j.1 : ℕ)}),
      ePoly (Ideal.Quotient.mk Jpoly (MvPolynomial.X s.1)) = MvPolynomial.X s := fun s ↦ by
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, mvPolyIntLocalQuotSpanEquiv_mk_X_of_pos]
  have hφunit : IsUnit (φpoly (MvPolynomial.X (⟨n, le_rfl⟩ : {m : ℕ+ // m ≤ n}))) := by
    change IsUnit (algebraMap Rrem Sloc (ePoly (Ideal.Quotient.mk Jpoly (MvPolynomial.X topIdx.1))))
    rw [hePoly_X topIdx]; exact IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X topIdx)
  let φ : JohnsonWilsonRing p n →+* Sloc :=
    IsLocalization.Away.lift
      (MvPolynomial.X (⟨n, le_rfl⟩ : {m : ℕ+ // m ≤ n}) : JohnsonWilsonPolyRing p n)
      (g := φpoly) hφunit
  have hI_eq : (johnsonWilsonFormalGroup p n).heightIdeal p k =
      Jpoly.map (algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)) := by
    have hmap_fg : johnsonWilsonFormalGroup p n =
        (johnsonWilsonPolyFormalGroup p n).map
          (algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)) := by
      rw [johnsonWilsonFormalGroup_def, johnsonWilsonPolyFormalGroup, FormalGroup.map_comp,
        brownPetersonToJohnsonWilson_def, brownPetersonToJohnsonWilsonPoly_def]
    rw [hmap_fg, FormalGroup.map_heightIdeal]
  have hinj_loc : Function.Injective (algebraMap Rrem Sloc) :=
    IsLocalization.injective Sloc
      (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero topIdx))
  have hker_eq : RingHom.ker φ = (johnsonWilsonFormalGroup p n).heightIdeal p k := by
    refine le_antisymm ?_ ?_
    · intro z hz
      obtain ⟨m, a, hza⟩ := IsLocalization.Away.surj
        (MvPolynomial.X (⟨n, le_rfl⟩ : {i : ℕ+ // i ≤ n}) : JohnsonWilsonPolyRing p n) z
      have hφa : φpoly a = 0 := by
        have hmul := congrArg φ hza
        rw [map_mul, RingHom.mem_ker.mp hz, zero_mul, IsLocalization.Away.lift_eq _ hφunit] at hmul
        exact hmul.symm
      have ha_mem : a ∈ Jpoly := by
        have he0 : ePoly (Ideal.Quotient.mk Jpoly a) = 0 := hinj_loc (by simpa [φpoly] using hφa)
        exact Ideal.Quotient.eq_zero_iff_mem.mp (ePoly.injective (by simpa using he0))
      have hza_mem : z * algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)
            (MvPolynomial.X ⟨n, le_rfl⟩) ^ m ∈
          (johnsonWilsonFormalGroup p n).heightIdeal p k := by
        rw [hza, hI_eq]; exact Ideal.mem_map_of_mem _ ha_mem
      obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_pow_isUnit
        (S := JohnsonWilsonRing p n)
        (MvPolynomial.X (⟨n, le_rfl⟩ : {i : ℕ+ // i ≤ n}) : JohnsonWilsonPolyRing p n) m
      have hmul_u := Ideal.mul_mem_right (↑u⁻¹ : JohnsonWilsonRing p n) _ hza_mem
      rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at hmul_u
    · rw [hI_eq, Ideal.map_le_iff_le_comap]; intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.Away.lift_eq _ hφunit]
      simp [φpoly, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  let kP : ℕ+ := ⟨k, hkpos⟩
  let kIdx : {j : {m : ℕ+ // m ≤ n} // k ≤ (j.1 : ℕ)} := ⟨⟨kP, hklt.le⟩, le_rfl⟩
  have hvk_cong := jw_vk_congruence p n kP hklt.le
  change PowerSeries.coeff (p ^ k) ((johnsonWilsonFormalGroup p n).nsmulSeries p) -
      (1 - (p : JohnsonWilsonRing p n) ^ (p ^ k - 1)) *
        algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)
          (MvPolynomial.X ⟨kP, hklt.le⟩) ∈
      (johnsonWilsonFormalGroup p n).heightIdeal p k at hvk_cong
  have hφ_sub : φ (PowerSeries.coeff (p ^ k) ((johnsonWilsonFormalGroup p n).nsmulSeries p) -
      (1 - (p : JohnsonWilsonRing p n) ^ (p ^ k - 1)) *
        algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)
          (MvPolynomial.X ⟨kP, hklt.le⟩)) = 0 := by rwa [← RingHom.mem_ker, hker_eq]
  have hp0 : φ (p : JohnsonWilsonRing p n) = 0 := by
    rw [← map_natCast (algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)) p,
      IsLocalization.Away.lift_eq _ hφunit]
    have hp_in : (p : JohnsonWilsonPolyRing p n) ∈ Jpoly := by
      change (p : JohnsonWilsonPolyRing p n) ∈ (johnsonWilsonPolyFormalGroup p n).heightIdeal p k
      rw [hJpoly]; exact Ideal.subset_span (Or.inl rfl)
    change algebraMap Rrem Sloc
      (ePoly (Ideal.Quotient.mk Jpoly (p : JohnsonWilsonPolyRing p n))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp_in, map_zero, map_zero]
  have h1ge : 1 ≤ p ^ k - 1 := by
    have : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow hkpos.ne' p)
    omega
  have hφ_vk : φ (PowerSeries.coeff (p ^ k) ((johnsonWilsonFormalGroup p n).nsmulSeries p)) =
      algebraMap Rrem Sloc (MvPolynomial.X kIdx) := by
    have heq_vk := sub_eq_zero.mp (by rwa [map_sub] at hφ_sub)
    rw [heq_vk, map_mul, map_sub, map_one, map_pow, hp0, zero_pow (by omega), sub_zero, one_mul,
      IsLocalization.Away.lift_eq _ hφunit]
    change algebraMap Rrem Sloc (ePoly (Ideal.Quotient.mk Jpoly (MvPolynomial.X kIdx.1))) = _
    rw [hePoly_X kIdx]
  have hφ_vk_ne : φ (PowerSeries.coeff (p ^ k)
      ((johnsonWilsonFormalGroup p n).nsmulSeries p)) ≠ 0 := by
    rw [hφ_vk]; exact fun h0 ↦ MvPolynomial.X_ne_zero kIdx (hinj_loc (by simpa using h0))
  rw [Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx; rw [← hker_eq, RingHom.mem_ker] at hx ⊢
  rw [smul_eq_mul, map_mul, mul_eq_zero] at hx
  exact hx.resolve_left hφ_vk_ne

/-- **Landweber exactness of Johnson–Wilson $E(n)_*$** across all primes $\ell$. -/
theorem isLandweberExact_johnsonWilsonFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (johnsonWilsonFormalGroup p n).IsLandweberExact (JohnsonWilsonRing p n) := by
  rw [FormalGroup.isLandweberExact_iff_isSMulRegular]
  intro q hq k
  by_cases hqp : q = p
  · subst hqp
    have hu1 : IsUnit ((1 : JohnsonWilsonRing q n) -
        (q : JohnsonWilsonRing q n) ^ (q ^ (n : ℕ) - 1)) := by
      simpa using IsUnit.map (brownPetersonToJohnsonWilson q n)
        (isUnit_one_sub_prime_pow_brownPeterson q n)
    have hjw_top_unit : IsUnit ((1 - (q : JohnsonWilsonRing q n) ^ (q ^ (n : ℕ) - 1)) *
        algebraMap (JohnsonWilsonPolyRing q n) (JohnsonWilsonRing q n)
          (MvPolynomial.X ⟨n, le_rfl⟩)) :=
      hu1.mul (IsLocalization.Away.algebraMap_isUnit _)
    rcases k.eq_zero_or_pos with rfl | hkpos
    · have h0_sub : (johnsonWilsonFormalGroup q n).heightIdeal q 0 •
          (⊤ : Submodule (JohnsonWilsonRing q n) (JohnsonWilsonRing q n)) = ⊥ := by simp
      have : IsDomain (JohnsonWilsonRing q n) :=
        Localization.Away.isDomain (MvPolynomial.X_ne_zero (⟨n, le_rfl⟩ : {m : ℕ+ // m ≤ n}))
      have hinj_loc : Function.Injective
          (algebraMap (JohnsonWilsonPolyRing q n) (JohnsonWilsonRing q n)) :=
        IsLocalization.injective (JohnsonWilsonRing q n)
          (powers_le_nonZeroDivisors_of_noZeroDivisors
            (MvPolynomial.X_ne_zero (⟨n, le_rfl⟩ : {m : ℕ+ // m ≤ n})))
      have hq_ne : (q : JohnsonWilsonRing q n) ≠ 0 := fun h0 ↦
        hq.ne_zero (Nat.cast_eq_zero.mp (hinj_loc (by simpa using h0)))
      rw [pow_zero, (johnsonWilsonFormalGroup q n).coeff_one_nsmulSeries, h0_sub,
        isSMulRegular_quotient_iff_mem_of_smul_mem]
      intro x hx; rw [Submodule.mem_bot, smul_eq_mul, mul_eq_zero] at hx
      exact hx.resolve_left hq_ne
    · rcases lt_trichotomy k (n : ℕ) with hklt | hkeq | hkgt
      · exact isSMulRegular_johnsonWilson_of_lt q n hkpos hklt
      · subst hkeq
        obtain ⟨u, hu⟩ := hjw_top_unit
        rw [Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem]
        intro x hx
        set I := (johnsonWilsonFormalGroup q n).heightIdeal q n
        have hux : (u : JohnsonWilsonRing q n) * x ∈ I := by
          rw [hu]
          have hsub := Ideal.sub_mem _ hx (Ideal.mul_mem_right x I (jw_vk_congruence q n n le_rfl))
          rwa [smul_eq_mul, ← sub_mul, sub_sub_cancel] at hsub
        have hinv := Ideal.mul_mem_left I (↑u⁻¹ : JohnsonWilsonRing q n) hux
        rwa [← mul_assoc, Units.inv_mul, one_mul] at hinv
      · have hdiff_in := (johnsonWilsonFormalGroup q n).heightIdeal_mono (Nat.le_succ _)
          (jw_vk_congruence q n n le_rfl)
        have hvn_in : PowerSeries.coeff (q ^ (n : ℕ))
            ((johnsonWilsonFormalGroup q n).nsmulSeries q) ∈
            (johnsonWilsonFormalGroup q n).heightIdeal q ((n : ℕ) + 1) :=
          FormalGroup.coeff_nsmulSeries_mem_heightIdeal
            (Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self (n : ℕ)))
        have hu_mem : (1 - (q : JohnsonWilsonRing q n) ^ (q ^ (n : ℕ) - 1)) *
              algebraMap (JohnsonWilsonPolyRing q n) (JohnsonWilsonRing q n)
                (MvPolynomial.X ⟨n, le_rfl⟩) ∈
            (johnsonWilsonFormalGroup q n).heightIdeal q ((n : ℕ) + 1) := by
          have hsub := Ideal.sub_mem _ hvn_in hdiff_in; rwa [sub_sub_cancel] at hsub
        have htop_succ := Ideal.eq_top_of_isUnit_mem _ hu_mem hjw_top_unit
        have htop : (johnsonWilsonFormalGroup q n).heightIdeal q k = ⊤ :=
          top_unique (htop_succ ▸ (johnsonWilsonFormalGroup q n).heightIdeal_mono hkgt)
        have : Subsingleton (JohnsonWilsonRing q n ⧸
            ((johnsonWilsonFormalGroup q n).heightIdeal q k •
              (⊤ : Submodule (JohnsonWilsonRing q n) (JohnsonWilsonRing q n)))) := by
          simp [htop, Submodule.Quotient.subsingleton_iff]
        exact fun _ _ _ ↦ Subsingleton.elim _ _
  · have hu : IsUnit (q : JohnsonWilsonRing p n) := by
      simpa using IsUnit.map (algebraMap (IntLocalAtPrime p) (JohnsonWilsonRing p n))
        (isUnit_natCast_intLocalAtPrime_of_ne p hq hqp)
    exact isSMulRegular_quotient_of_isUnit_natCast hq hu k

private lemma natCast_prime_moravaKRing (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (p : MoravaKRing p n) = 0 := by
  rw [← map_natCast LaurentPolynomial.C p, CharP.cast_eq_zero (ZMod p) p, map_zero]

private lemma brownPetersonToMoravaK_comp_X (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    ((brownPetersonToMoravaK p n : BrownPetersonRing p →+* MoravaKRing p n) ∘ MvPolynomial.X) =
      fun j : ℕ+ ↦ if j = n then (LaurentPolynomial.T 1 : MoravaKRing p n) else 0 := by
  funext j; simp

/-- Below degree $p^n$, every $[p]$-series coefficient of `moravaKFormalGroup p n` vanishes. -/
theorem coeff_nsmulSeries_moravaKFormalGroup_of_lt (p : ℕ) [Fact p.Prime] (n : ℕ+) {m : ℕ}
    (hm : m < p ^ (n : ℕ)) :
    PowerSeries.coeff m ((moravaKFormalGroup p n).nsmulSeries p) = 0 := by
  rw [moravaKFormalGroup_def, map_brownPetersonFormalGroup, brownPetersonToMoravaK_comp_X,
    coeff_nsmulSeries_single_hazewinkel p n (LaurentPolynomial.T 1) m]
  rcases m with _ | _ | m'
  · rw [Nat.zero_sub, ite_eq_left (dvd_zero _), Nat.zero_div, pow_zero, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (FormalGroup.hondaFormalGroup p n (MoravaKRing p n)).constantCoeff_nsmulSeries]
  · rw [Nat.sub_self, ite_eq_left (dvd_zero _), Nat.zero_div, pow_zero, mul_one,
      FormalGroup.coeff_one_nsmulSeries_hondaFormalGroup]
    exact natCast_prime_moravaKRing p n
  · split_ifs with hdvd
    · rw [FormalGroup.coeff_nsmulSeries_hondaFormalGroup_eq_zero p n (by omega) hm, zero_mul]
    · rfl

/-- At degree $p^n$, the $[p]$-series coefficient of `moravaKFormalGroup p n` is $v_n = T^1$. -/
@[simp, grind =]
theorem coeff_pow_nsmulSeries_moravaKFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    PowerSeries.coeff (p ^ (n : ℕ)) ((moravaKFormalGroup p n).nsmulSeries p) =
      LaurentPolynomial.T 1 := by
  have hp : p.Prime := Fact.out
  have hpn_pos : 0 < p ^ (n : ℕ) - 1 := by simpa using TauCeti.hazewinkelGenWeight_pos hp.two_le n
  rw [moravaKFormalGroup_def, map_brownPetersonFormalGroup, brownPetersonToMoravaK_comp_X,
    coeff_pow_nsmulSeries_single_hazewinkel, natCast_prime_moravaKRing, zero_pow hpn_pos.ne',
    sub_zero, one_mul]

/-- **Exact chromatic height of Morava $K(n)$**: over $\mathbb{F}_p(v_n)$,
`moravaKRatFuncFormalGroup p n` has exact height $n$. -/
@[simp, grind =]
theorem height_moravaKRatFuncFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (moravaKRatFuncFormalGroup p n).height p = (n : ℕ) := by
  rw [FormalGroup.height_eq_natCast_iff, PowerSeries.order_eq_nat]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [moravaKRatFuncFormalGroup_def, FormalGroup.coeff_nsmulSeries_map,
      coeff_pow_nsmulSeries_moravaKFormalGroup, moravaKToRatFunc_T, zpow_one]
    exact RatFunc.X_ne_zero
  · rw [moravaKRatFuncFormalGroup_def, FormalGroup.coeff_nsmulSeries_map,
      coeff_nsmulSeries_moravaKFormalGroup_of_lt p n hm, map_zero]

/-- **Non-Landweber-exactness of Morava $K(n)_*$**: `MoravaKRing p n` is not Landweber exact for
`moravaKFormalGroup p n` (failing at $\ell = p$, $k = 0$). -/
theorem not_isLandweberExact_moravaKFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    ¬ (moravaKFormalGroup p n).IsLandweberExact (MoravaKRing p n) := by
  have hp : p.Prime := Fact.out
  intro hexact
  have h0 := FormalGroup.isLandweberExact_iff_isSMulRegular.mp hexact p hp 0
  have h0_sub : (moravaKFormalGroup p n).heightIdeal p 0 •
      (⊤ : Submodule (MoravaKRing p n) (MoravaKRing p n)) = ⊥ := by simp
  rw [pow_zero, (moravaKFormalGroup p n).coeff_one_nsmulSeries, natCast_prime_moravaKRing, h0_sub,
    isSMulRegular_quotient_iff_mem_of_smul_mem] at h0
  exact one_ne_zero ((Submodule.mem_bot (MoravaKRing p n)).mp (h0 1 (by simp)))

end PaperLib.BrownPeterson
