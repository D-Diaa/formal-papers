/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure

import PaperLib.NumberTheory.Height.Resultant
import PaperLib.NumberTheory.MahlerMeasure.DobrowolskiLehmerBound
import PaperLib.NumberTheory.MahlerMeasure.DubickasSeparation.SineConvolution
import PaperLib.NumberTheory.MahlerMeasure.JensenMahlerHeight
import PaperLib.NumberTheory.MahlerMeasure.KroneckerCyclotomicUnit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Dubickas's Separation Theorem for Algebraic Numbers Near Unity

This module proves Dubickas's theorem (1995) giving a lower bound on `|z - 1|` for nonzero
non-cyclotomic complex algebraic numbers `z` of degree `d = [ℚ(z) : ℚ]` in terms of `d` and the
Mahler measure `M(z)`, together with unconditional Liouville and global bounds. All
results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.NumberField.cyclotomic_pow_resultant_log_ineq`: cyclotomic-power resultant inequality
  relating `k * log M(z)`, `log k`, `log |z - 1|`, and `∑_{j=2}^d log |1 - β_j^k|` for
  unit-disk conjugates `β_j`.
* `PaperLib.NumberField.liouville_norm_sub_one_ge`: unconditional Liouville separation bound
  `2^{-(d - 1)} M(z)^{-1} ≤ |z - 1|`.
* `PaperLib.NumberField.log_mahlerMeasure_pos_of_isAlgebraic_not_rootOfUnity` and
  `PaperLib.NumberField.dobrowolski_mahlerMeasure_lower_bound_of_isAlgebraic`: extension of
  Kronecker positivity and Dobrowolski's lower bound to arbitrary nonzero non-cyclotomic algebraic
  numbers.
* `PaperLib.NumberField.dubickas_separation_small_mahlerMeasure`: Dubickas's separation theorem
  `|z - 1| > exp(-(π / 4 + ε) √(d log d log M(z)))` in the small-measure regime
  `log M(z) ≤ η_ε d log d`.
* `PaperLib.NumberField.dubickas_separation_linear_log_mahlerMeasure`,
  `PaperLib.NumberField.dubickas_separation_bounded_mahlerMeasure`, and
  `PaperLib.NumberField.dubickas_separation_global`: specializations to `log M(z) ≤ C d`, fixed
  `M(z) ≤ B`, and the global bound with `-log M(z)`.

## References

* A. Dubickas, *On algebraic numbers of small measure*,
  Lithuanian Mathematical Journal **35** (1995), 333–342.
-/

open scoped Polynomial Real
open Polynomial (X C)

public section

namespace PaperLib.NumberField

/-! ### Section 1: Cyclotomic-power resultant inequality and Liouville separation -/

private lemma norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma map_intCast_ne_zero {S : Type*} [Ring S] [CharZero S]
    {p : ℤ[X]} (hp : p ≠ 0) : p.map (Int.castRingHom S) ≠ 0 := by
  intro h
  exact hp (Polynomial.map_injective _ (RingHom.injective_int _) (by simpa using h))

private lemma log_multiset_prod_eq_sum {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) :
    Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have hprod_pos : 0 < s.prod := Multiset.prod_pos hs'
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Real.log_mul ha.ne' hprod_pos.ne', ih hs']

private lemma multiset_prod_map_prod_real {α β : Type*} (s : Multiset α) (t : Multiset β)
    (g : α → β → ℝ) :
    (s.map fun a ↦ (t.map fun b ↦ g a b).prod).prod =
      ((s ×ˢ t).map fun ab ↦ g ab.1 ab.2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.cons_product, Multiset.map_add,
      Multiset.prod_add, Multiset.map_map, Function.comp_def, ih]

private lemma primitiveMinpoly_map_rat_eq {F : Type*} [Field F] [CharZero F] {z : F}
    (hz : IsAlgebraic ℚ z) :
    ((TauCeti.primitiveMinpoly z).map (Int.castRingHom ℚ)) =
      C ((TauCeti.primitiveMinpoly z).leadingCoeff : ℚ) * minpoly ℚ z :=
  TauCeti.map_primitiveMinpoly hz

private lemma primitiveMinpoly_root_minpoly_eq {z α : ℂ} (hz : IsAlgebraic ℚ z)
    (hα : α ∈ ((TauCeti.primitiveMinpoly z).map (Int.castRingHom ℂ)).roots) :
    minpoly ℚ α = minpoly ℚ z := by
  set P : ℤ[X] := TauCeti.primitiveMinpoly z
  set Pℂ : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hP_ne : P ≠ 0 := TauCeti.primitiveMinpoly_ne_zero z
  have hPℂ_ne : Pℂ ≠ 0 := map_intCast_ne_zero hP_ne
  have hPℂ_root : Pℂ.IsRoot α := (Polynomial.mem_roots hPℂ_ne).mp hα
  have hmap_comp : Pℂ = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  have hmapQ := primitiveMinpoly_map_rat_eq hz
  have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast (TauCeti.leadingCoeff_primitiveMinpoly_pos z).ne'
  have haeval_min : Polynomial.aeval α (minpoly ℚ z) = 0 := by
    rw [Polynomial.IsRoot.def, hmap_comp, hmapQ, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_C] at hPℂ_root
    have hlc_cast : algebraMap ℚ ℂ (P.leadingCoeff : ℚ) = (P.leadingCoeff : ℂ) := by norm_cast
    rw [hlc_cast] at hPℂ_root
    have h0 := (mul_eq_zero.mp hPℂ_root).resolve_left hlc_ne
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact h0
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hz.isIntegral) haeval_min
    (minpoly.monic hz.isIntegral)).symm

private lemma primitiveMinpoly_root_ne_zero_and_not_pow_one {z : ℂ} (hz : IsAlgebraic ℚ z)
    (hz0 : z ≠ 0) (hnot : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) {α : ℂ}
    (hα : α ∈ ((TauCeti.primitiveMinpoly z).map (Int.castRingHom ℂ)).roots) :
    α ≠ 0 ∧ ∀ n : ℕ, 0 < n → α ^ n ≠ 1 := by
  have hmin : minpoly ℚ α = minpoly ℚ z := primitiveMinpoly_root_minpoly_eq hz hα
  refine ⟨?_, ?_⟩
  · intro h0
    subst h0
    have hmin0 : minpoly ℚ (0 : ℂ) = X := by
      simp
    have hz_eval : Polynomial.aeval z (X : ℚ[X]) = 0 := by
      rw [← hmin0, hmin]
      exact minpoly.aeval ℚ z
    rw [Polynomial.aeval_X] at hz_eval
    exact hz0 hz_eval
  · intro n hn hpow
    have haeval : Polynomial.aeval α (X ^ n - 1 : ℚ[X]) = 0 := by simp [hpow]
    have hdvd : minpoly ℚ z ∣ (X ^ n - 1 : ℚ[X]) := by
      rw [← hmin]
      exact minpoly.dvd ℚ α haeval
    have hz_eval : Polynomial.aeval z (X ^ n - 1 : ℚ[X]) = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℚ z)
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at hz_eval
    exact hnot n hn hz_eval

private lemma mem_primitiveMinpoly_roots {z : ℂ} (hz : IsAlgebraic ℚ z) :
    z ∈ ((TauCeti.primitiveMinpoly z).map (Int.castRingHom ℂ)).roots := by
  set P : ℤ[X] := TauCeti.primitiveMinpoly z
  set Pℂ : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hP_ne : P ≠ 0 := TauCeti.primitiveMinpoly_ne_zero z
  have hPℂ_ne : Pℂ ≠ 0 := map_intCast_ne_zero hP_ne
  refine (Polynomial.mem_roots hPℂ_ne).mpr ?_
  rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
  simpa [Polynomial.aeval_def] using TauCeti.aeval_primitiveMinpoly hz

/-- **Cyclotomic-power resultant inequality**: for any nonzero non-cyclotomic algebraic number
`z : ℂ` of degree `d = [ℚ(z) : ℚ]` and any integer `k ≥ 1`, letting `β w` denote `w` if `‖w‖ ≤ 1`
and `w⁻¹` otherwise over the `d - 1` remaining roots `S` of the primitive integer minimal
polynomial of `z`, every `α ∈ S` satisfies `0 < ‖β α‖ ≤ 1` and `β α ^ k ≠ 1`, and
$$0 \le k \log M(z) + \log k + \log |z - 1| + \sum_{\alpha \in S} \log |1 - \beta(\alpha)^k|.$$ -/
theorem cyclotomic_pow_resultant_log_ineq {z : ℂ} (hz : IsAlgebraic ℚ z) (hz0 : z ≠ 0)
    (hnot : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    let Pℂ : ℂ[X] := (TauCeti.primitiveMinpoly z).map (Int.castRingHom ℂ)
    let S : Multiset ℂ := Pℂ.roots.erase z
    let β : ℂ → ℂ := fun w ↦ if ‖w‖ ≤ 1 then w else w⁻¹
    S.card = Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) - 1 ∧
      (∀ α ∈ S, 0 < ‖β α‖ ∧ ‖β α‖ ≤ 1 ∧ β α ^ k ≠ 1) ∧
      0 ≤ (k : ℝ) * Real.log (TauCeti.mahlerMeasure z) + Real.log (k : ℝ) +
        Real.log ‖z - 1‖ + (S.map fun α ↦ Real.log ‖1 - β α ^ k‖).sum := by
  intro Pℂ S β
  set P : ℤ[X] := TauCeti.primitiveMinpoly z
  have hP_ne : P ≠ 0 := TauCeti.primitiveMinpoly_ne_zero z
  have hPℂ_ne : Pℂ ≠ 0 := map_intCast_ne_zero hP_ne
  have hz_mem : z ∈ Pℂ.roots := mem_primitiveMinpoly_roots hz
  have hroots_card :
      Pℂ.roots.card = Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) := by
    rw [(IsAlgClosed.splits Pℂ).natDegree_eq_card_roots.symm,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      TauCeti.natDegree_primitiveMinpoly z, IntermediateField.adjoin.finrank hz.isIntegral]
  have hS_card :
      S.card = Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) - 1 := by
    rw [← hroots_card]
    exact Multiset.card_erase_of_mem hz_mem
  have hβ_props : ∀ α ∈ S, 0 < ‖β α‖ ∧ ‖β α‖ ≤ 1 ∧ β α ^ k ≠ 1 := by
    intro α hα
    have hα_root : α ∈ Pℂ.roots := Multiset.mem_of_mem_erase hα
    obtain ⟨hα0, hα_not⟩ := primitiveMinpoly_root_ne_zero_and_not_pow_one hz hz0 hnot hα_root
    have hαk : α ^ k ≠ 1 := hα_not k hk
    dsimp only [β]
    split_ifs with hnorm
    · exact ⟨norm_pos_iff.mpr hα0, hnorm, hαk⟩
    · push Not at hnorm
      have h1 : ‖α⁻¹‖ = ‖α‖⁻¹ := norm_inv α
      have hpos : 0 < ‖α⁻¹‖ := by rw [h1]; positivity
      have hle1 : ‖α⁻¹‖ ≤ 1 := by rw [h1]; exact (inv_le_one_of_one_le₀ hnorm.le)
      have hpow_ne : (α⁻¹) ^ k ≠ 1 := by
        intro heq
        rw [inv_pow, inv_eq_one] at heq
        exact hαk heq
      exact ⟨hpos, hle1, hpow_ne⟩
  set gk : ℤ[X] := X ^ k - 1
  set gkQ : ℚ[X] := X ^ k - 1
  set gkℂ : ℂ[X] := X ^ k - 1
  have hgk_mapQ : gk.map (Int.castRingHom ℚ) = gkQ := by simp [gk, gkQ]
  have hgk_mapℂ : gk.map (Int.castRingHom ℂ) = gkℂ := by simp [gk, gkℂ]
  have hgk_deg : gk.natDegree = k := by
    simpa [gk] using Polynomial.natDegree_X_pow_sub_C (n := k) (1 : ℤ)
  have hgkQ_deg : gkQ.natDegree = k := by
    simpa [gkQ] using Polynomial.natDegree_X_pow_sub_C (n := k) (1 : ℚ)
  have hgkℂ_deg : gkℂ.natDegree = k := by
    simpa [gkℂ] using Polynomial.natDegree_X_pow_sub_C (n := k) (1 : ℂ)
  have hgkℂ_monic : gkℂ.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hgkℂ_ne : gkℂ ≠ 0 := hgkℂ_monic.ne_zero
  have hndvd : ¬ minpoly ℚ z ∣ gkQ := by
    intro hdvd
    have hev := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℚ z)
    simp only [gkQ, map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at hev
    exact hnot k hk hev
  have hcop : IsCoprime (minpoly ℚ z) gkQ :=
    (minpoly.irreducible hz.isIntegral).coprime_iff_not_dvd.mpr hndvd
  have hres_min_ne : (minpoly ℚ z).resultant gkQ ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ hcop
  have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos z
  have hlcQ_ne : (P.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast hlc_pos.ne'
  have hresQ_ne : (P.map (Int.castRingHom ℚ)).resultant gkQ ≠ 0 := by
    rw [primitiveMinpoly_map_rat_eq hz,
      Polynomial.natDegree_C_mul hlcQ_ne,
      Polynomial.resultant_C_mul_left]
    exact mul_ne_zero (pow_ne_zero _ hlcQ_ne) hres_min_ne
  have hP_degQ : (P.map (Int.castRingHom ℚ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) P
  have hP_degℂ : Pℂ.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) P
  rw [← hgk_mapQ, Polynomial.resultant_map_of_natDegree_eq (Int.castRingHom ℚ)
    hP_degQ (by rw [hgk_mapQ, hgkQ_deg, hgk_deg])] at hresQ_ne
  have hresZ_ne : P.resultant gk ≠ 0 := fun h ↦ hresQ_ne (by simp [h])
  have hresℂ_ge : 1 ≤ ‖Pℂ.resultant gkℂ‖ := by
    rw [← hgk_mapℂ, Polynomial.resultant_map_of_natDegree_eq (Int.castRingHom ℂ)
      hP_degℂ (by rw [hgk_mapℂ, hgkℂ_deg, hgk_deg]),
      Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hresZ_ne
  have hprod_eval : ∀ α : ℂ, (gkℂ.roots.map fun ζ ↦ ‖α - ζ‖).prod = ‖α ^ k - 1‖ := by
    intro α
    have hsplit : gkℂ = (gkℂ.roots.map fun ζ ↦ X - C ζ).prod := by
      have hs := (IsAlgClosed.splits gkℂ).eq_prod_roots
      rw [hgkℂ_monic.leadingCoeff, map_one, one_mul] at hs
      exact hs
    have hev : gkℂ.eval α = (gkℂ.roots.map fun ζ ↦ α - ζ).prod := by
      conv_lhs => rw [hsplit]
      simp [Polynomial.eval_multiset_prod]
    have hnorm : ‖gkℂ.eval α‖ = (gkℂ.roots.map fun ζ ↦ ‖α - ζ‖).prod := by
      rw [hev, norm_multiset_prod, Multiset.map_map]
      rfl
    rw [← hnorm]
    simp [gkℂ]
  have hres_eq : ‖Pℂ.resultant gkℂ‖ =
      ‖Pℂ.leadingCoeff‖ ^ k * (Pℂ.roots.map fun α ↦ ‖α ^ k - 1‖).prod := by
    rw [Polynomial.norm_resultant_eq_prod_roots_sub hPℂ_ne hgkℂ_ne, hgkℂ_deg,
      hgkℂ_monic.leadingCoeff, norm_one, one_pow, mul_one]
    congr 1
    rw [← multiset_prod_map_prod_real Pℂ.roots gkℂ.roots (fun a b ↦ ‖a - b‖)]
    congr 1
    exact Multiset.map_congr rfl fun α _ ↦ hprod_eval α
  have hcons : z ::ₘ S = Pℂ.roots := Multiset.cons_erase hz_mem
  have hz_pow_bound : ‖z ^ k - 1‖ ≤ (k : ℝ) * max 1 ‖z‖ ^ k * ‖z - 1‖ := by
    have hgeom : z ^ k - 1 = (z - 1) * ∑ r ∈ Finset.range k, z ^ r := by
      simpa [mul_comm] using (geom_sum_mul z k).symm
    have hsum_le : ‖∑ r ∈ Finset.range k, z ^ r‖ ≤ (k : ℝ) * max 1 ‖z‖ ^ k := by
      calc ‖∑ r ∈ Finset.range k, z ^ r‖
          ≤ ∑ r ∈ Finset.range k, ‖z ^ r‖ := norm_sum_le _ _
        _ = ∑ r ∈ Finset.range k, ‖z‖ ^ r := by simp [norm_pow]
        _ ≤ ∑ _r ∈ Finset.range k, max 1 ‖z‖ ^ k := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_lt : r < k := Finset.mem_range.mp hr
            calc ‖z‖ ^ r ≤ max 1 ‖z‖ ^ r :=
                  pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 ‖z‖) r
              _ ≤ max 1 ‖z‖ ^ k :=
                  pow_le_pow_right₀ (le_max_left 1 ‖z‖) hr_lt.le
        _ = (k : ℝ) * max 1 ‖z‖ ^ k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ‖z ^ k - 1‖
        = ‖z - 1‖ * ‖∑ r ∈ Finset.range k, z ^ r‖ := by rw [hgeom, norm_mul]
      _ ≤ ‖z - 1‖ * ((k : ℝ) * max 1 ‖z‖ ^ k) :=
            mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = (k : ℝ) * max 1 ‖z‖ ^ k * ‖z - 1‖ := by ring
  have hβ_factor : ∀ α ∈ S,
      ‖α ^ k - 1‖ = max 1 ‖α‖ ^ k * ‖1 - β α ^ k‖ := by
    intro α hα
    have hα_root : α ∈ Pℂ.roots := Multiset.mem_of_mem_erase hα
    obtain ⟨hα0, _⟩ := primitiveMinpoly_root_ne_zero_and_not_pow_one hz hz0 hnot hα_root
    dsimp only [β]
    split_ifs with hnorm
    · rw [max_eq_left hnorm, one_pow, one_mul, norm_sub_rev]
    · push Not at hnorm
      rw [max_eq_right hnorm.le]
      have hfac : α ^ k - 1 = α ^ k * (1 - (α⁻¹) ^ k) := by
        have hpow0 : α ^ k ≠ 0 := pow_ne_zero k hα0
        rw [inv_pow]
        field_simp [hpow0]
      rw [hfac, norm_mul, norm_pow]
  have hroots_prod_le :
      (Pℂ.roots.map fun α ↦ ‖α ^ k - 1‖).prod ≤
        (k : ℝ) * (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod ^ k * ‖z - 1‖ *
          (S.map fun α ↦ ‖1 - β α ^ k‖).prod := by
    have h1 : (Pℂ.roots.map fun α ↦ ‖α ^ k - 1‖).prod =
        ‖z ^ k - 1‖ * (S.map fun α ↦ ‖α ^ k - 1‖).prod := by
      rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
    have h2 : (S.map fun α ↦ ‖α ^ k - 1‖).prod =
        (S.map fun α ↦ max 1 ‖α‖ ^ k).prod * (S.map fun α ↦ ‖1 - β α ^ k‖).prod := by
      rw [Multiset.map_congr rfl hβ_factor, ← Multiset.prod_map_mul]
    have h3 : (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod ^ k =
        max 1 ‖z‖ ^ k * (S.map fun α ↦ max 1 ‖α‖ ^ k).prod := by
      have hmap_pow : ∀ s : Multiset ℂ,
          (s.map fun α ↦ max 1 ‖α‖).prod ^ k = (s.map fun α ↦ max 1 ‖α‖ ^ k).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons a s ih => simp [mul_pow, ih]
      rw [hmap_pow Pℂ.roots, ← hcons, Multiset.map_cons, Multiset.prod_cons]
    rw [h1, h2]
    have hS_nn1 : 0 ≤ (S.map fun α ↦ max 1 ‖α‖ ^ k).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨α, _, rfl⟩
        positivity
    have hS_nn2 : 0 ≤ (S.map fun α ↦ ‖1 - β α ^ k‖).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨α, _, rfl⟩
        exact norm_nonneg _
    calc ‖z ^ k - 1‖ * ((S.map fun α ↦ max 1 ‖α‖ ^ k).prod *
            (S.map fun α ↦ ‖1 - β α ^ k‖).prod)
        ≤ ((k : ℝ) * max 1 ‖z‖ ^ k * ‖z - 1‖) *
            ((S.map fun α ↦ max 1 ‖α‖ ^ k).prod *
              (S.map fun α ↦ ‖1 - β α ^ k‖).prod) :=
          mul_le_mul_of_nonneg_right hz_pow_bound (mul_nonneg hS_nn1 hS_nn2)
      _ = (k : ℝ) * (max 1 ‖z‖ ^ k * (S.map fun α ↦ max 1 ‖α‖ ^ k).prod) *
            ‖z - 1‖ * (S.map fun α ↦ ‖1 - β α ^ k‖).prod := by ring
      _ = (k : ℝ) * (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod ^ k * ‖z - 1‖ *
            (S.map fun α ↦ ‖1 - β α ^ k‖).prod := by rw [h3]
  have hM_eq : ‖Pℂ.leadingCoeff‖ * (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod =
      TauCeti.mahlerMeasure z := by
    rw [TauCeti.mahlerMeasure_def, Pℂ.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  have hmain_prod : 1 ≤ (k : ℝ) * TauCeti.mahlerMeasure z ^ k * ‖z - 1‖ *
      (S.map fun α ↦ ‖1 - β α ^ k‖).prod := by
    calc (1 : ℝ) ≤ ‖Pℂ.resultant gkℂ‖ := hresℂ_ge
      _ = ‖Pℂ.leadingCoeff‖ ^ k * (Pℂ.roots.map fun α ↦ ‖α ^ k - 1‖).prod := hres_eq
      _ ≤ ‖Pℂ.leadingCoeff‖ ^ k *
            ((k : ℝ) * (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod ^ k * ‖z - 1‖ *
              (S.map fun α ↦ ‖1 - β α ^ k‖).prod) :=
          mul_le_mul_of_nonneg_left hroots_prod_le (pow_nonneg (norm_nonneg _) k)
      _ = (k : ℝ) * (‖Pℂ.leadingCoeff‖ * (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod) ^ k *
            ‖z - 1‖ * (S.map fun α ↦ ‖1 - β α ^ k‖).prod := by
          rw [mul_pow]; ring
      _ = (k : ℝ) * TauCeti.mahlerMeasure z ^ k * ‖z - 1‖ *
            (S.map fun α ↦ ‖1 - β α ^ k‖).prod := by rw [hM_eq]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hM_pos : 0 < TauCeti.mahlerMeasure z :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure z)
  have hz1_pos : 0 < ‖z - 1‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    have h1 := hnot 1 one_pos
    simpa using h1
  have hS_prod_pos : 0 < (S.map fun α ↦ ‖1 - β α ^ k‖).prod := by
    refine Multiset.prod_pos fun x hx ↦ ?_
    rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
    have hne := (hβ_props α hα).2.2
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hlog_le := Real.log_le_log zero_lt_one hmain_prod
  rw [Real.log_one, Real.log_mul (by positivity) hS_prod_pos.ne',
    Real.log_mul (by positivity) hz1_pos.ne',
    Real.log_mul hk_pos.ne' (pow_pos hM_pos k).ne',
    Real.log_pow] at hlog_le
  have hlog_prod : Real.log (S.map fun α ↦ ‖1 - β α ^ k‖).prod =
      (S.map fun α ↦ Real.log ‖1 - β α ^ k‖).sum := by
    have h1 := log_multiset_prod_eq_sum (s := S.map fun α ↦ ‖1 - β α ^ k‖) fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hβ_props α hα).2.2.symm)
    simpa [Multiset.map_map, Function.comp_def] using h1
  rw [hlog_prod] at hlog_le
  refine ⟨hS_card, hβ_props, ?_⟩
  linarith

/-- **Unconditional Liouville separation from unity**: for any nonzero algebraic number
`z ∈ ℂ \ {0, 1}` of degree `d = [ℚ(z) : ℚ]`,
$$2^{-(d - 1)} M(z)^{-1} \le |z - 1|$$
and equivalently
$$\exp\bigl(-(d - 1)\log 2 - \log M(z)\bigr) \le |z - 1|.$$ -/
theorem liouville_norm_sub_one_ge {z : ℂ} (hz : IsAlgebraic ℚ z) (hz1 : z ≠ 1) :
    let d : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ))
    (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ)) * (TauCeti.mahlerMeasure z)⁻¹ ≤ ‖z - 1‖ ∧
      Real.exp (-((d - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (TauCeti.mahlerMeasure z)) ≤
        ‖z - 1‖ := by
  intro d
  set P : ℤ[X] := TauCeti.primitiveMinpoly z
  set Pℂ : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hP_ne : P ≠ 0 := TauCeti.primitiveMinpoly_ne_zero z
  have hPℂ_ne : Pℂ ≠ 0 := map_intCast_ne_zero hP_ne
  have hz_mem : z ∈ Pℂ.roots := mem_primitiveMinpoly_roots hz
  set S : Multiset ℂ := Pℂ.roots.erase z
  have hcons : z ::ₘ S = Pℂ.roots := Multiset.cons_erase hz_mem
  have hroots_card : Pℂ.roots.card = d := by
    rw [(IsAlgClosed.splits Pℂ).natDegree_eq_card_roots.symm,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      TauCeti.natDegree_primitiveMinpoly z]
    exact (IntermediateField.adjoin.finrank hz.isIntegral).symm
  have hS_card : S.card = d - 1 := by
    rw [← hroots_card]
    exact Multiset.card_erase_of_mem hz_mem
  have hP1_ne : P.eval 1 ≠ 0 := by
    intro h0
    have haeval1 : Polynomial.aeval (1 : ℂ) (minpoly ℚ z) = 0 := by
      have hmapQ := primitiveMinpoly_map_rat_eq hz
      have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos z
      have h1Q : (P.map (Int.castRingHom ℚ)).eval 1 = 0 := by
        simpa [Polynomial.eval_map] using congrArg (Int.castRingHom ℚ) h0
      rw [hmapQ, Polynomial.eval_mul, Polynomial.eval_C] at h1Q
      have hmin1 : (minpoly ℚ z).eval 1 = 0 :=
        (mul_eq_zero.mp h1Q).resolve_left (by exact_mod_cast hlc_pos.ne')
      rw [Polynomial.aeval_def, ← map_one (algebraMap ℚ ℂ), Polynomial.eval₂_hom, hmin1, map_zero]
    have hmin_eq : minpoly ℚ (1 : ℂ) = minpoly ℚ z :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hz.isIntegral) haeval1
        (minpoly.monic hz.isIntegral)).symm
    have hz_eval : Polynomial.aeval z (X - 1 : ℚ[X]) = 0 := by
      have hmin1 : minpoly ℚ (1 : ℂ) = X - 1 := by
        simp
      rw [← hmin1, hmin_eq]
      exact minpoly.aeval ℚ z
    simp only [map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at hz_eval
    exact hz1 hz_eval
  have hP1_ge : (1 : ℝ) ≤ ‖Pℂ.eval 1‖ := by
    have h1 : Pℂ.eval 1 = ((P.eval 1 : ℤ) : ℂ) := by
      simp [Pℂ, Polynomial.eval_map]
    rw [h1, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hP1_ne
  have hsplit : Pℂ = C Pℂ.leadingCoeff * (Pℂ.roots.map fun α ↦ X - C α).prod :=
    (IsAlgClosed.splits Pℂ).eq_prod_roots
  have hP1_eq : ‖Pℂ.eval 1‖ = ‖Pℂ.leadingCoeff‖ * (Pℂ.roots.map fun α ↦ ‖1 - α‖).prod := by
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, norm_mul,
      norm_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ ?_)
    simp [Function.comp_def]
  have hS_bound : (S.map fun α ↦ ‖1 - α‖).prod ≤
      2 ^ (d - 1) * (S.map fun α ↦ max 1 ‖α‖).prod := by
    have hterm : ∀ α ∈ S, ‖1 - α‖ ≤ 2 * max 1 ‖α‖ := fun α _ ↦ by
      calc ‖1 - α‖ ≤ ‖(1 : ℂ)‖ + ‖α‖ := norm_sub_le 1 α
        _ = 1 + ‖α‖ := by simp
        _ ≤ max 1 ‖α‖ + max 1 ‖α‖ := add_le_add (le_max_left 1 ‖α‖) (le_max_right 1 ‖α‖)
        _ = 2 * max 1 ‖α‖ := by ring
    calc (S.map fun α ↦ ‖1 - α‖).prod
        ≤ (S.map fun α ↦ 2 * max 1 ‖α‖).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) hterm
      _ = (S.map fun _ ↦ (2 : ℝ)).prod * (S.map fun α ↦ max 1 ‖α‖).prod := by
          rw [← Multiset.prod_map_mul]
      _ = 2 ^ (d - 1) * (S.map fun α ↦ max 1 ‖α‖).prod := by
          simp [hS_card]
  have hS_max_le : (S.map fun α ↦ max 1 ‖α‖).prod ≤
      (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod := by
    rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
    exact le_mul_of_one_le_left
      (Multiset.prod_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨α, _, rfl⟩
        positivity)
      (le_max_left 1 ‖z‖)
  have hM_eq : ‖Pℂ.leadingCoeff‖ * (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod =
      TauCeti.mahlerMeasure z := by
    rw [TauCeti.mahlerMeasure_def, Pℂ.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  have h1_le : 1 ≤ 2 ^ (d - 1) * TauCeti.mahlerMeasure z * ‖z - 1‖ := by
    calc (1 : ℝ) ≤ ‖Pℂ.eval 1‖ := hP1_ge
      _ = ‖Pℂ.leadingCoeff‖ * (‖1 - z‖ * (S.map fun α ↦ ‖1 - α‖).prod) := by
          rw [hP1_eq, ← hcons, Multiset.map_cons, Multiset.prod_cons]
      _ ≤ ‖Pℂ.leadingCoeff‖ * (‖z - 1‖ * (2 ^ (d - 1) * (S.map fun α ↦ max 1 ‖α‖).prod)) := by
          rw [norm_sub_rev 1 z]
          gcongr
      _ ≤ ‖Pℂ.leadingCoeff‖ * (‖z - 1‖ * (2 ^ (d - 1) * (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod)) :=
          by gcongr
      _ = 2 ^ (d - 1) * (‖Pℂ.leadingCoeff‖ * (Pℂ.roots.map fun α ↦ max 1 ‖α‖).prod) * ‖z - 1‖ :=
          by ring
      _ = 2 ^ (d - 1) * TauCeti.mahlerMeasure z * ‖z - 1‖ := by rw [hM_eq]
  have hM_pos : 0 < TauCeti.mahlerMeasure z :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure z)
  have hden_pos : 0 < (2 : ℝ) ^ (d - 1) * TauCeti.mahlerMeasure z := by positivity
  have hpow_le : (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ)) * (TauCeti.mahlerMeasure z)⁻¹ ≤ ‖z - 1‖ := by
    rw [zpow_neg, zpow_natCast, ← mul_inv, inv_le_iff_one_le_mul₀ hden_pos]
    linarith [h1_le]
  have hexp_eq :
      Real.exp (-((d - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (TauCeti.mahlerMeasure z)) =
        (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ)) * (TauCeti.mahlerMeasure z)⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hM_pos,
      show -((d - 1 : ℕ) : ℝ) * Real.log 2 = -(((d - 1 : ℕ) : ℝ) * Real.log 2) by ring,
      Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), zpow_neg, zpow_natCast]
  exact ⟨hpow_le, hexp_eq.symm ▸ hpow_le⟩

/-! ### Section 2: Positivity and Dobrowolski lower bounds for algebraic numbers -/

private lemma leadingCoeff_primitiveMinpoly_le_mahlerMeasure {F : Type*} [Field F] [CharZero F]
    (α : F) :
    ((TauCeti.primitiveMinpoly α).leadingCoeff : ℝ) ≤ TauCeti.mahlerMeasure α := by
  set P : ℤ[X] := TauCeti.primitiveMinpoly α
  set Pℂ : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos α
  have hlcℂ : ‖Pℂ.leadingCoeff‖ = (P.leadingCoeff : ℝ) := by
    have hP_ne : P ≠ 0 := TauCeti.primitiveMinpoly_ne_zero α
    have hlc_eq : Pℂ.leadingCoeff = (P.leadingCoeff : ℂ) := by
      rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _)]
      simp
    rw [hlc_eq, Complex.norm_intCast, abs_of_pos (by exact_mod_cast hlc_pos)]
  have hprod_ge : 1 ≤ (Pℂ.roots.map fun w ↦ max 1 ‖w‖).prod :=
    Multiset.one_le_prod fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩
      exact le_max_left 1 ‖w‖
  rw [TauCeti.mahlerMeasure_def, Pℂ.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hlcℂ]
  exact le_mul_of_one_le_right (by exact_mod_cast hlc_pos.le) hprod_ge

private lemma isIntegral_of_leadingCoeff_primitiveMinpoly_eq_one {F : Type*} [Field F]
    [CharZero F] {α : F} (hα : IsAlgebraic ℚ α)
    (hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1) :
    IsIntegral ℤ α := by
  refine ⟨TauCeti.primitiveMinpoly α, ?_, TauCeti.aeval_primitiveMinpoly hα⟩
  exact Polynomial.Monic.def.mpr hlc

/-- Every nonzero non-cyclotomic algebraic number in a field of characteristic zero has strictly
positive logarithmic Mahler measure `0 < log M(α)`. -/
theorem log_mahlerMeasure_pos_of_isAlgebraic_not_rootOfUnity {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) :
    0 < Real.log (TauCeti.mahlerMeasure α) := by
  have hlc_pos : 0 < (TauCeti.primitiveMinpoly α).leadingCoeff :=
    TauCeti.leadingCoeff_primitiveMinpoly_pos α
  rcases eq_or_lt_of_le (by omega : 1 ≤ (TauCeti.primitiveMinpoly α).leadingCoeff) with h1 | h2
  · exact log_mahlerMeasure_pos_of_not_rootOfUnity
      (isIntegral_of_leadingCoeff_primitiveMinpoly_eq_one hα h1.symm) h0 hnot
  · have hM2 : (2 : ℝ) ≤ TauCeti.mahlerMeasure α := by
      have hlc2 : (2 : ℝ) ≤ ((TauCeti.primitiveMinpoly α).leadingCoeff : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ (TauCeti.primitiveMinpoly α).leadingCoeff)
      exact hlc2.trans (leadingCoeff_primitiveMinpoly_le_mahlerMeasure α)
    exact lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hM2)

/-- **Dobrowolski's lower bound for arbitrary algebraic numbers**: every nonzero non-cyclotomic
algebraic number `α` of degree `d = [ℚ(α) : ℚ] ≥ 3` satisfies
$$\frac{1}{100000}\left(\frac{\log\log d}{\log d}\right)^3 \le \log M(\alpha).$$ -/
theorem dobrowolski_mahlerMeasure_lower_bound_of_isAlgebraic {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    (hd : 3 ≤ (minpoly ℚ α).natDegree) :
    (1 : ℝ) / 100000 *
        (Real.log (Real.log ((minpoly ℚ α).natDegree : ℝ)) /
          Real.log ((minpoly ℚ α).natDegree : ℝ)) ^ 3 ≤
      Real.log (TauCeti.mahlerMeasure α) := by
  have hlc_pos : 0 < (TauCeti.primitiveMinpoly α).leadingCoeff :=
    TauCeti.leadingCoeff_primitiveMinpoly_pos α
  rcases eq_or_lt_of_le (by omega : 1 ≤ (TauCeti.primitiveMinpoly α).leadingCoeff) with h1 | h2
  · exact dobrowolski_mahlerMeasure_lower_bound
      (isIntegral_of_leadingCoeff_primitiveMinpoly_eq_one hα h1.symm) h0 hnot hd
  · have hM2 : (2 : ℝ) ≤ TauCeti.mahlerMeasure α := by
      have hlc2 : (2 : ℝ) ≤ ((TauCeti.primitiveMinpoly α).leadingCoeff : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ (TauCeti.primitiveMinpoly α).leadingCoeff)
      exact hlc2.trans (leadingCoeff_primitiveMinpoly_le_mahlerMeasure α)
    have hlogM : Real.log 2 ≤ Real.log (TauCeti.mahlerMeasure α) :=
      Real.log_le_log zero_lt_two hM2
    set d : ℕ := (minpoly ℚ α).natDegree
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlogd_gt1 : 1 < Real.log (d : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hratio_pos : 0 < Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) :=
      div_pos (Real.log_pos hlogd_gt1) (by linarith)
    have hratio_le : Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) ≤ (Real.exp 1)⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos
        (show 0 < Real.log (d : ℝ) / Real.exp 1 by positivity)
      rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h1
      rw [div_le_iff₀ (by linarith)]
      have h2 : Real.log (d : ℝ) / Real.exp 1 = (Real.exp 1)⁻¹ * Real.log (d : ℝ) := by ring
      linarith
    have hpow_le : (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 ≤
        ((Real.exp 1)⁻¹) ^ 3 :=
      pow_le_pow_left₀ hratio_pos.le hratio_le 3
    have hexp_inv : ((Real.exp 1)⁻¹) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
      linarith [Real.exp_one_gt_d9]
    have hbound : (1 : ℝ) / 100000 * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 ≤
        Real.log 2 := by
      have h1 : (1 : ℝ) / 100000 * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 ≤
          (1 : ℝ) / 100000 * (1 / 2 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (hpow_le.trans hexp_inv) (by positivity)
      linarith [Real.log_two_gt_d9]
    exact hbound.trans hlogM

/-! ### Section 3: Dubickas's theorem in the small-measure regime -/

private lemma exists_dubickas_degree_threshold {ε' : ℝ} (hε' : 0 < ε') (C₀ : ℝ) :
    ∃ D : ℕ, 16 ≤ D ∧ ∀ d : ℕ, D < d →
      Real.sqrt 100000 * Real.log (d : ℝ) *
          ((1 / 2 : ℝ) * Real.log (d : ℝ) + 2 * Real.log (Real.log (d : ℝ)) + C₀) /
          Real.sqrt (d : ℝ) < ε' / 4 ∧
        (4 * Real.log (Real.log (d : ℝ)) + 2 * C₀) / Real.log (d : ℝ) < ε' / 4 ∧
        4 / (Real.pi * Real.log (d : ℝ)) < ε' / 4 := by
  have hlog_o : Real.log =o[Filter.atTop] fun x : ℝ ↦ x ^ (1 / 8 : ℝ) :=
    isLittleO_log_rpow_atTop (by positivity)
  have h1 : Filter.Tendsto
      (fun x : ℝ ↦ Real.sqrt 100000 * Real.log x *
        ((1 / 2 : ℝ) * Real.log x + 2 * Real.log (Real.log x) + C₀) / Real.sqrt x)
      Filter.atTop (nhds 0) := by
    have h_mul : (fun x : ℝ ↦ Real.sqrt 100000 * Real.log x *
          ((1 / 2 : ℝ) * Real.log x + 2 * Real.log (Real.log x) + C₀) / Real.sqrt x)
        =ᶠ[Filter.atTop]
        fun x : ℝ ↦ Real.sqrt 100000 * (Real.log x / x ^ (1 / 8 : ℝ)) *
          ((1 / 2 : ℝ) * (Real.log x / x ^ (1 / 8 : ℝ)) +
            2 * (Real.log (Real.log x) / x ^ (1 / 8 : ℝ)) + C₀ / x ^ (1 / 8 : ℝ)) *
          x ^ (-(1 / 4 : ℝ)) := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hsqrt : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      have hpow : x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) / x ^ (1 / 2 : ℝ) =
          x ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_sub hx0]
        norm_num
      have hpow_ne : x ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      rw [hsqrt, ← hpow]
      field_simp [hpow_ne]
    have ht_log : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 8 : ℝ))
        Filter.atTop (nhds 0) := hlog_o.tendsto_div_nhds_zero
    have ht_loglog : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / x ^ (1 / 8 : ℝ))
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_log ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
        have hx1 : 1 ≤ Real.log x := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) hx
        have h2 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hx1
        have h3 : 0 ≤ x ^ (1 / 8 : ℝ) := Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hx).le _
        exact div_nonneg h2 h3
      · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
        have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
        have hlog_pos : 0 < Real.log x := by
          refine lt_of_lt_of_le zero_lt_one ?_
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) hx
        have hle : Real.log (Real.log x) ≤ Real.log x :=
          (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
        exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg hx_pos.le _)
    have ht_inv : Filter.Tendsto (fun x : ℝ ↦ C₀ / x ^ (1 / 8 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
    have ht_neg : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by positivity)
    have hprod : Filter.Tendsto
        (fun x : ℝ ↦ Real.sqrt 100000 * (Real.log x / x ^ (1 / 8 : ℝ)) *
          ((1 / 2 : ℝ) * (Real.log x / x ^ (1 / 8 : ℝ)) +
            2 * (Real.log (Real.log x) / x ^ (1 / 8 : ℝ)) + C₀ / x ^ (1 / 8 : ℝ)) *
          x ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (((tendsto_const_nhds.mul ht_log).mul
        (((tendsto_const_nhds.mul ht_log).add (tendsto_const_nhds.mul ht_loglog)).add ht_inv)).mul
        ht_neg)
    exact hprod.congr' h_mul.symm
  have h2 : Filter.Tendsto (fun x : ℝ ↦ (4 * Real.log (Real.log x) + 2 * C₀) / Real.log x)
      Filter.atTop (nhds 0) := by
    have h_div : Filter.Tendsto (fun u : ℝ ↦ Real.log u / u) Filter.atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    have h_comp : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x)
        Filter.atTop (nhds 0) := h_div.comp Real.tendsto_log_atTop
    have h_c : Filter.Tendsto (fun x : ℝ ↦ 2 * C₀ / Real.log x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h_sum : Filter.Tendsto
        (fun x : ℝ ↦ 4 * (Real.log (Real.log x) / Real.log x) + 2 * C₀ / Real.log x)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul h_comp).add h_c
    refine h_sum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    ring
  have h3 : Filter.Tendsto (fun x : ℝ ↦ 4 / (Real.pi * Real.log x)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop Real.pi_pos Real.tendsto_log_atTop)
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop,
      Real.sqrt 100000 * Real.log x *
        ((1 / 2 : ℝ) * Real.log x + 2 * Real.log (Real.log x) + C₀) / Real.sqrt x < ε' / 4 :=
    h1.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop,
      (4 * Real.log (Real.log x) + 2 * C₀) / Real.log x < ε' / 4 :=
    h2.eventually (gt_mem_nhds (by positivity))
  have hev3 : ∀ᶠ x : ℝ in Filter.atTop, 4 / (Real.pi * Real.log x) < ε' / 4 :=
    h3.eventually (gt_mem_nhds (by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨max 16 (Nat.ceil M), le_max_left _ _, fun d hd ↦ ?_⟩
  have hMd : M ≤ (d : ℝ) := by
    have hdM : Nat.ceil M < d := lt_of_le_of_lt (le_max_right _ _) hd
    exact (Nat.le_ceil M).trans (by exact_mod_cast hdM.le)
  exact hM (d : ℝ) hMd

/-- **Dubickas's separation theorem for algebraic numbers of small Mahler measure**
(A. Dubickas, *On algebraic numbers of small measure*, Lithuanian Math. J. **35** (1995),
Theorem 1): for every `ε > 0`, there exist `η > 0` and `D ≥ 1` such that every nonzero
non-cyclotomic complex algebraic number `z` of degree `d = [ℚ(z) : ℚ] > D` with
`log M(z) ≤ η * d * log d` satisfies
$$|z - 1| > \exp\Bigl(-\Bigl(\frac{\pi}{4} + \varepsilon\Bigr)\sqrt{d \log d \log M(z)}\Bigr).$$
-/
theorem dubickas_separation_small_mahlerMeasure {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ D : ℕ, 1 ≤ D ∧
      ∀ z : ℂ, IsAlgebraic ℚ z → z ≠ 0 → (∀ n : ℕ, 0 < n → z ^ n ≠ 1) →
        D < Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) →
        Real.log (TauCeti.mahlerMeasure z) ≤
          η * (Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) *
            Real.log (Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) →
        Real.exp (-(Real.pi / 4 + ε) *
          Real.sqrt ((Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) *
            Real.log (Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) *
            Real.log (TauCeti.mahlerMeasure z))) < ‖z - 1‖ := by
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  set N₀ : ℕ := Nat.ceil (44 / ε')
  have hN₀_ge44 : 44 ≤ N₀ := by
    have h44 : (44 : ℝ) ≤ 44 / ε' := by
      rw [le_div_iff₀ hε'_pos]
      nlinarith
    have h44_ceil : (44 : ℝ) ≤ (N₀ : ℝ) := h44.trans (Nat.le_ceil _)
    exact_mod_cast h44_ceil
  have hN₀_ge20 : 20 ≤ N₀ := by omega
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have h11_N₀ : 11 / (N₀ : ℝ) ≤ ε' / 4 := by
    have h44 : 44 / ε' ≤ (N₀ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hN₀_pos]
    rw [div_le_iff₀ hε'_pos] at h44
    nlinarith
  have hprod_N₀ : (1 + 1 / (N₀ : ℝ)) * (1 + 6 / (N₀ : ℝ)) ≤ 1 + ε' / 4 := by
    have h6_le : 6 / (N₀ : ℝ) ≤ 1 := by
      rw [div_le_one hN₀_pos]
      exact_mod_cast (by omega : 6 ≤ N₀)
    have h1 : (1 + 1 / (N₀ : ℝ)) * (1 + 6 / (N₀ : ℝ)) ≤ 1 + 8 / (N₀ : ℝ) := by
      have hsq : 1 / (N₀ : ℝ) * (6 / (N₀ : ℝ)) ≤ 1 / (N₀ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h6_le (by positivity)
      have hexp : (1 + 1 / (N₀ : ℝ)) * (1 + 6 / (N₀ : ℝ)) =
          1 + 7 / (N₀ : ℝ) + 1 / (N₀ : ℝ) * (6 / (N₀ : ℝ)) := by ring
      have h7 : (7 : ℝ) / (N₀ : ℝ) + 1 / (N₀ : ℝ) * 1 = 8 / (N₀ : ℝ) := by ring
      linarith
    have h8_le : 8 / (N₀ : ℝ) ≤ 11 / (N₀ : ℝ) := by gcongr; norm_num
    linarith
  set η : ℝ := Real.pi ^ 2 / (4 * ((N₀ : ℝ) + 1) ^ 2)
  have hη_pos : 0 < η := by positivity
  set C₀ : ℝ := Real.log (Real.pi / 2 * Real.sqrt 100000)
  have hC₀_pos : 0 < C₀ := by
    refine Real.log_pos ?_
    have hpi : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hsq : 1 ≤ Real.sqrt 100000 := by
      rw [Real.le_sqrt' one_pos]
      norm_num
    nlinarith
  obtain ⟨D, hD16, hD_thresh⟩ := exists_dubickas_degree_threshold hε'_pos C₀
  refine ⟨η, hη_pos, D, by omega, fun z hz hz0 hnot hd_gt hM_le ↦ ?_⟩
  set d : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ))
  have hd_eq_deg : d = (minpoly ℚ z).natDegree :=
    IntermediateField.adjoin.finrank hz.isIntegral
  have hd_gt16 : 16 < d := lt_of_le_of_lt hD16 hd_gt
  have hd3 : 3 ≤ d := by omega
  have hd_real : (16 : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt16
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hloglogd_ge1 : 1 ≤ Real.log (Real.log (d : ℝ)) := by
    have hee : Real.exp (Real.exp 1) < 16 := by
      have hlog16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      calc Real.exp (Real.exp 1)
          < Real.exp (Real.log 16) :=
            Real.exp_lt_exp.mpr (by linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9])
        _ = 16 := Real.exp_log (by norm_num)
    have hexp_le : Real.exp 1 ≤ Real.log (d : ℝ) := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_le_log (Real.exp_pos _) (hee.le.trans hd_real.le)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp_le
  set logM : ℝ := Real.log (TauCeti.mahlerMeasure z)
  have hdob_raw := dobrowolski_mahlerMeasure_lower_bound_of_isAlgebraic hz hz0 hnot
    (hd_eq_deg ▸ hd3)
  rw [← hd_eq_deg] at hdob_raw
  have hlogM_lb : 1 / (100000 * Real.log (d : ℝ) ^ 3) ≤ logM := by
    have h1 : 1 / (100000 * Real.log (d : ℝ) ^ 3) =
        (1 : ℝ) / 100000 * (1 / Real.log (d : ℝ)) ^ 3 := by ring
    have h2 : (1 / Real.log (d : ℝ)) ^ 3 ≤
        (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      exact div_le_div_of_nonneg_right hloglogd_ge1 hlogd_pos.le
    calc 1 / (100000 * Real.log (d : ℝ) ^ 3)
        = (1 : ℝ) / 100000 * (1 / Real.log (d : ℝ)) ^ 3 := h1
      _ ≤ (1 : ℝ) / 100000 * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ logM := hdob_raw
  have hlogM_pos : 0 < logM := lt_of_lt_of_le (by positivity) hlogM_lb
  set X : ℝ := Real.pi / 2 * Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM)
  have hX_ge : (N₀ : ℝ) + 1 ≤ X := by
    have h1 : (4 * ((N₀ : ℝ) + 1) ^ 2) / Real.pi ^ 2 ≤ (d : ℝ) * Real.log (d : ℝ) / logM := by
      rw [div_le_div_iff₀ (by positivity) hlogM_pos]
      have hη_mul : logM * (4 * ((N₀ : ℝ) + 1) ^ 2) ≤
          Real.pi ^ 2 * ((d : ℝ) * Real.log (d : ℝ)) := by
        have h' : logM ≤ Real.pi ^ 2 / (4 * ((N₀ : ℝ) + 1) ^ 2) *
            ((d : ℝ) * Real.log (d : ℝ)) := by simpa [η, mul_assoc] using hM_le
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h'
        exact h'
      linarith
    have h2 : 2 * ((N₀ : ℝ) + 1) / Real.pi ≤
        Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ((N₀ : ℝ) + 1) / Real.pi)]
      exact Real.sqrt_le_sqrt (by convert h1 using 1; ring)
    have h3 : Real.pi / 2 * (2 * ((N₀ : ℝ) + 1) / Real.pi) = (N₀ : ℝ) + 1 := by
      field_simp [Real.pi_pos.ne']
    calc (N₀ : ℝ) + 1
        = Real.pi / 2 * (2 * ((N₀ : ℝ) + 1) / Real.pi) := h3.symm
      _ ≤ X := mul_le_mul_of_nonneg_left h2 (by positivity)
  set N : ℕ := Nat.floor X
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
  have hN_ge_N₀1 : N₀ + 1 ≤ N := by
    have : ((N₀ + 1 : ℕ) : ℝ) ≤ X := by push_cast; exact hX_ge
    exact Nat.le_floor this
  have hN_ge_N₀ : N₀ ≤ N := by omega
  have hN_ge20 : 20 ≤ N := by omega
  have hN_ge2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_le_X : (N : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hX_lt_N1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hinvN_le_invN₀ : 1 / (N : ℝ) ≤ 1 / (N₀ : ℝ) :=
    one_div_le_one_div_of_le hN₀_pos (by exact_mod_cast hN_ge_N₀)
  have hinvN_le_X : 1 / (N : ℝ) ≤ 1 / X * (1 + 1 / (N₀ : ℝ)) := by
    have hN1_le : (N : ℝ) + 1 ≤ (N : ℝ) * (1 + 1 / (N₀ : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) / (N₀ : ℝ) := by
        rw [one_le_div hN₀_pos]
        exact_mod_cast hN_ge_N₀
      linarith [show (N : ℝ) * (1 + 1 / (N₀ : ℝ)) = (N : ℝ) + (N : ℝ) / (N₀ : ℝ) by
        field_simp [hN₀_pos.ne']]
    have hX_div : X / (N : ℝ) ≤ 1 + 1 / (N₀ : ℝ) := by
      rw [div_le_iff₀ hN_pos]
      linarith
    calc 1 / (N : ℝ) = (1 / X) * (X / (N : ℝ)) := by field_simp [hX_pos.ne']
      _ ≤ 1 / X * (1 + 1 / (N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_div (by positivity)
  have hweights := PaperLib.Real.quantized_sine_convolution_bounds hN_ge20
  set αw : ℝ := Real.pi / ((N : ℝ) + 1)
  set a : ℕ → ℕ := fun j ↦ Nat.floor ((N : ℝ) * Real.sin ((j : ℝ) * αw))
  set c0 : ℕ := ∑ j ∈ Finset.range (N + 1), a j ^ 2
  set c : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k)
  set S : ℕ := ∑ k ∈ Finset.Icc 1 N, c k
  set T : ℕ := ∑ k ∈ Finset.Icc 1 N, k * c k
  rcases hweights with ⟨hS_pos_nat, _hS_ge, hc0_bound, hT_bound⟩
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos_nat
  have hres0 := cyclotomic_pow_resultant_log_ineq hz hz0 hnot (k := 1) le_rfl
  set Pℂ : ℂ[X] := (TauCeti.primitiveMinpoly z).map (Int.castRingHom ℂ)
  set rootsErase : Multiset ℂ := Pℂ.roots.erase z
  set β : ℂ → ℂ := fun w ↦ if ‖w‖ ≤ 1 then w else w⁻¹
  have hres_k : ∀ k ∈ Finset.Icc 1 N,
      0 ≤ (k : ℝ) * logM + Real.log (k : ℝ) + Real.log ‖z - 1‖ +
        (rootsErase.map fun α ↦ Real.log ‖1 - β α ^ k‖).sum := fun k hk ↦
    (cyclotomic_pow_resultant_log_ineq hz hz0 hnot (Finset.mem_Icc.mp hk).1).2.2
  have hβ_mem : ∀ α ∈ rootsErase, ‖β α‖ ≤ 1 ∧
      (∀ k ∈ Finset.Icc 1 N, 0 < c k → β α ^ k ≠ 1) := by
    intro α hα
    refine ⟨(hres0.2.1 α hα).2.1, fun k hk _ ↦ ?_⟩
    exact (cyclotomic_pow_resultant_log_ineq hz hz0 hnot (Finset.mem_Icc.mp hk).1).2.1 α hα |>.2.2
  have hsum_res :
      (S : ℝ) * (-Real.log ‖z - 1‖) ≤
        ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log (k : ℝ) +
          (T : ℝ) * logM +
          ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) *
            (rootsErase.map fun α ↦ Real.log ‖1 - β α ^ k‖).sum := by
    have hterm_le : ∀ k ∈ Finset.Icc 1 N,
        (c k : ℝ) * (-Real.log ‖z - 1‖) ≤
          (c k : ℝ) * Real.log (k : ℝ) + ((k * c k : ℕ) : ℝ) * logM +
            (c k : ℝ) * (rootsErase.map fun α ↦ Real.log ‖1 - β α ^ k‖).sum := by
      intro k hk
      have hck_nn : (0 : ℝ) ≤ (c k : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left (hres_k k hk) hck_nn
      push_cast
      linarith
    have hsum := Finset.sum_le_sum hterm_le
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    simpa only [S, T, Nat.cast_sum] using hsum
  have hlogk_sum :
      ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log (k : ℝ) ≤ (S : ℝ) * Real.log (N : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log (k : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          exact mul_le_mul_of_nonneg_left (Real.log_le_log hk1 hkN) (by positivity)
      _ = (S : ℝ) * Real.log (N : ℝ) := by
          rw [← Finset.sum_mul]
          congr 1
          simp [S]
  have hconj_sum :
      ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) *
          (rootsErase.map fun α ↦ Real.log ‖1 - β α ^ k‖).sum ≤
        (d : ℝ) * ((c0 : ℝ) / 2 * Real.log (N : ℝ) + (S : ℝ) / (2 * ((N : ℝ) - 1))) := by
    have hswap :
        ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) *
            (rootsErase.map fun α ↦ Real.log ‖1 - β α ^ k‖).sum =
          (rootsErase.map fun α ↦
            ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - β α ^ k‖).sum := by
      clear * -
      induction rootsErase using Multiset.induction_on with
      | empty => simp
      | @cons α s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    rw [hswap]
    have hbound_pos : 0 ≤ (c0 : ℝ) / 2 * Real.log (N : ℝ) +
        (S : ℝ) / (2 * ((N : ℝ) - 1)) := by
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
      have hN1_pos : 0 < (N : ℝ) - 1 := by linarith
      positivity
    have hcard_le : (rootsErase.card : ℝ) ≤ (d : ℝ) := by
      have hc : rootsErase.card = d - 1 := hres0.1
      exact_mod_cast (by omega : rootsErase.card ≤ d)
    have hle_each :
        (rootsErase.map fun α ↦
            ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - β α ^ k‖).sum ≤
          (rootsErase.map fun _ ↦
            (c0 : ℝ) / 2 * Real.log (N : ℝ) + (S : ℝ) / (2 * ((N : ℝ) - 1))).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun α hα ↦ ?_
      obtain ⟨hβ_norm, hβ_ne⟩ := hβ_mem α hα
      exact PaperLib.Complex.sum_convolution_log_norm_one_sub_pow_le hN_ge2 a hS_pos_nat
        hβ_norm hβ_ne
    have hconst_sum :
        (rootsErase.map fun _ ↦
            (c0 : ℝ) / 2 * Real.log (N : ℝ) + (S : ℝ) / (2 * ((N : ℝ) - 1))).sum =
          (rootsErase.card : ℝ) *
            ((c0 : ℝ) / 2 * Real.log (N : ℝ) + (S : ℝ) / (2 * ((N : ℝ) - 1))) := by
      simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    calc (rootsErase.map fun α ↦
            ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - β α ^ k‖).sum
        ≤ (rootsErase.card : ℝ) *
            ((c0 : ℝ) / 2 * Real.log (N : ℝ) + (S : ℝ) / (2 * ((N : ℝ) - 1))) :=
          hle_each.trans_eq hconst_sum
      _ ≤ (d : ℝ) *
            ((c0 : ℝ) / 2 * Real.log (N : ℝ) + (S : ℝ) / (2 * ((N : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_right hcard_le hbound_pos
  have hneg_log_le :
      -Real.log ‖z - 1‖ ≤
        Real.log (N : ℝ) + (N : ℝ) / 4 * (1 + 11 / (N : ℝ)) * logM +
          Real.pi ^ 2 * (d : ℝ) * Real.log (N : ℝ) / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) +
          (d : ℝ) / (2 * ((N : ℝ) - 1)) := by
    have hcombined : (S : ℝ) * (-Real.log ‖z - 1‖) ≤
        (S : ℝ) * (Real.log (N : ℝ) + (T : ℝ) / (S : ℝ) * logM +
          (d : ℝ) * ((c0 : ℝ) / (2 * (S : ℝ)) * Real.log (N : ℝ) + 1 / (2 * ((N : ℝ) - 1)))) := by
      have heq : (S : ℝ) * (Real.log (N : ℝ) + (T : ℝ) / (S : ℝ) * logM +
            (d : ℝ) * ((c0 : ℝ) / (2 * (S : ℝ)) * Real.log (N : ℝ) + 1 / (2 * ((N : ℝ) - 1)))) =
          (S : ℝ) * Real.log (N : ℝ) + (T : ℝ) * logM +
            (d : ℝ) * ((c0 : ℝ) / 2 * Real.log (N : ℝ) + (S : ℝ) / (2 * ((N : ℝ) - 1))) := by
        field_simp [hS_pos.ne']
      rw [heq]
      linarith [hsum_res, hlogk_sum, hconj_sum]
    have hdivS := (mul_le_mul_iff_right₀ hS_pos).mp hcombined
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hc0_mul : (d : ℝ) * ((c0 : ℝ) / (2 * (S : ℝ)) * Real.log (N : ℝ)) ≤
        Real.pi ^ 2 * (d : ℝ) * Real.log (N : ℝ) / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) := by
      calc (d : ℝ) * ((c0 : ℝ) / (2 * (S : ℝ)) * Real.log (N : ℝ))
          ≤ (d : ℝ) * (Real.pi ^ 2 / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) * Real.log (N : ℝ)) := by
            gcongr
        _ = Real.pi ^ 2 * (d : ℝ) * Real.log (N : ℝ) / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) := by
            ring
    have hT_mul : (T : ℝ) / (S : ℝ) * logM ≤ (N : ℝ) / 4 * (1 + 11 / (N : ℝ)) * logM :=
      mul_le_mul_of_nonneg_right hT_bound hlogM_pos.le
    have hd_dist : (d : ℝ) * ((c0 : ℝ) / (2 * (S : ℝ)) * Real.log (N : ℝ) +
          1 / (2 * ((N : ℝ) - 1))) =
        (d : ℝ) * ((c0 : ℝ) / (2 * (S : ℝ)) * Real.log (N : ℝ)) +
          (d : ℝ) / (2 * ((N : ℝ) - 1)) := by ring
    linarith [hdivS, hc0_mul, hT_mul, hd_dist]
  set W : ℝ := Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * logM)
  have hW_pos : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have hlogN_ub : Real.log (N : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (d : ℝ) + 2 * Real.log (Real.log (d : ℝ)) + C₀ := by
    clear * - hd_real hN_pos hN_le_X hlogd_pos hlogM_pos hlogM_lb
    have hlogX_eq : Real.log X = (1 / 2 : ℝ) * Real.log (d : ℝ) +
        (1 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) + Real.log (Real.pi / 2) -
        (1 / 2 : ℝ) * Real.log logM := by
      have hsqrt : Real.log (Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM)) =
          (1 / 2 : ℝ) * Real.log ((d : ℝ) * Real.log (d : ℝ) / logM) := by
        rw [Real.log_sqrt (by positivity)]; ring
      simp only [X]
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne', hsqrt,
        Real.log_div (by positivity) hlogM_pos.ne',
        Real.log_mul (by positivity) hlogd_pos.ne']
      ring
    have hneg_logM : -(1 / 2 : ℝ) * Real.log logM ≤
        (3 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) + (1 / 2 : ℝ) * Real.log 100000 := by
      have hlog_lb := Real.log_le_log (by positivity) hlogM_lb
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
        Real.log_mul (by norm_num) (pow_ne_zero 3 hlogd_pos.ne'), Real.log_pow] at hlog_lb
      norm_num at hlog_lb
      linarith
    have hC₀_eq : Real.log (Real.pi / 2) + (1 / 2 : ℝ) * Real.log 100000 = C₀ := by
      simp only [C₀]
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by norm_num)).ne',
        Real.log_sqrt (by norm_num)]
      ring
    have hlogN_le_X : Real.log (N : ℝ) ≤ Real.log X := Real.log_le_log hN_pos hN_le_X
    linarith [hlogN_le_X, hlogX_eq, hneg_logM, hC₀_eq]
  have hW_lb : Real.sqrt (d : ℝ) / (Real.sqrt 100000 * Real.log (d : ℝ)) ≤ W := by
    clear * - hlogd_pos hlogM_lb
    have h1 : (d : ℝ) / (100000 * Real.log (d : ℝ) ^ 2) ≤ (d : ℝ) * Real.log (d : ℝ) * logM := by
      have hmul := mul_le_mul_of_nonneg_left hlogM_lb
        (show 0 ≤ (d : ℝ) * Real.log (d : ℝ) by positivity)
      have heq : (d : ℝ) * Real.log (d : ℝ) * (1 / (100000 * Real.log (d : ℝ) ^ 3)) =
          (d : ℝ) / (100000 * Real.log (d : ℝ) ^ 2) := by
        field_simp [hlogd_pos.ne']
      linarith
    calc Real.sqrt (d : ℝ) / (Real.sqrt 100000 * Real.log (d : ℝ))
        = Real.sqrt ((d : ℝ) / (100000 * Real.log (d : ℝ) ^ 2)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
            Real.sqrt_sq hlogd_pos.le]
      _ ≤ W := Real.sqrt_le_sqrt h1
  obtain ⟨ht1, ht2, ht3⟩ := hD_thresh d hd_gt
  have hterm1 : Real.log (N : ℝ) < ε' / 4 * W := by
    clear * - hε'_pos hd_real hlogd_pos hloglogd_ge1 hC₀_pos hlogN_ub hW_lb ht1
    have hnum_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (d : ℝ) +
        2 * Real.log (Real.log (d : ℝ)) + C₀ := by
      have : 0 ≤ Real.log (Real.log (d : ℝ)) := by linarith
      positivity
    calc Real.log (N : ℝ)
        ≤ (1 / 2 : ℝ) * Real.log (d : ℝ) + 2 * Real.log (Real.log (d : ℝ)) + C₀ := hlogN_ub
      _ = (Real.sqrt 100000 * Real.log (d : ℝ) *
            ((1 / 2 : ℝ) * Real.log (d : ℝ) + 2 * Real.log (Real.log (d : ℝ)) + C₀) /
            Real.sqrt (d : ℝ)) *
            (Real.sqrt (d : ℝ) / (Real.sqrt 100000 * Real.log (d : ℝ))) := by
          field_simp [hlogd_pos.ne']
      _ < (ε' / 4) * (Real.sqrt (d : ℝ) / (Real.sqrt 100000 * Real.log (d : ℝ))) :=
          mul_lt_mul_of_pos_right ht1 (by positivity)
      _ ≤ (ε' / 4) * W := mul_le_mul_of_nonneg_left hW_lb (by positivity)
  have hterm2 : (N : ℝ) / 4 * (1 + 11 / (N : ℝ)) * logM ≤ (1 + ε' / 4) * (Real.pi / 8) * W := by
    clear * - hd_real hlogd_pos hlogM_pos hN_le_X hN_ge_N₀ hN₀_pos h11_N₀
    have hX_W : X * logM = Real.pi / 2 * W := by
      have harg : (d : ℝ) * Real.log (d : ℝ) / logM * logM ^ 2 =
          (d : ℝ) * Real.log (d : ℝ) * logM := by
        field_simp [hlogM_pos.ne']
      have heq1 : Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM) * logM = W := by
        calc Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM) * logM
            = Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM) * Real.sqrt (logM ^ 2) := by
              rw [Real.sqrt_sq hlogM_pos.le]
          _ = Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM * logM ^ 2) :=
              (Real.sqrt_mul (by positivity) _).symm
          _ = W := by simp only [W, harg]
      calc X * logM
          = Real.pi / 2 * (Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM) * logM) := by
            simp only [X]; ring
        _ = Real.pi / 2 * W := by rw [heq1]
    have h11_le : 1 + 11 / (N : ℝ) ≤ 1 + ε' / 4 := by
      have h11 : 11 / (N : ℝ) ≤ 11 / (N₀ : ℝ) := by gcongr
      linarith
    calc (N : ℝ) / 4 * (1 + 11 / (N : ℝ)) * logM
        ≤ X / 4 * (1 + ε' / 4) * logM := by gcongr
      _ = (1 + ε' / 4) * (X * logM / 4) := by ring
      _ = (1 + ε' / 4) * (Real.pi / 8) * W := by rw [hX_W]; ring
  have hpi_d_X : Real.pi ^ 2 * (d : ℝ) / (8 * X) = Real.pi * W / (4 * Real.log (d : ℝ)) := by
    clear * - hd_real hlogd_pos hlogM_pos hX_pos
    have heq2 : (d : ℝ) * Real.log (d : ℝ) / logM * ((d : ℝ) * Real.log (d : ℝ) * logM) =
        ((d : ℝ) * Real.log (d : ℝ)) ^ 2 := by
      field_simp [hlogM_pos.ne']
    have heq1 : Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM) * W =
        (d : ℝ) * Real.log (d : ℝ) := by
      calc Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM) * W
          = Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM * ((d : ℝ) * Real.log (d : ℝ) * logM)) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (((d : ℝ) * Real.log (d : ℝ)) ^ 2) := by rw [heq2]
        _ = (d : ℝ) * Real.log (d : ℝ) := Real.sqrt_sq (by positivity)
    have hXW : X * W = Real.pi / 2 * ((d : ℝ) * Real.log (d : ℝ)) := by
      calc X * W
          = Real.pi / 2 * (Real.sqrt ((d : ℝ) * Real.log (d : ℝ) / logM) * W) := by
            simp only [X]; ring
        _ = Real.pi / 2 * ((d : ℝ) * Real.log (d : ℝ)) := by rw [heq1]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [show Real.pi * W * (8 * X) = 8 * Real.pi * (X * W) by ring, hXW]
    ring
  have hterm3 : Real.pi ^ 2 * (d : ℝ) * Real.log (N : ℝ) / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) <
      (1 + ε' / 4) ^ 2 * (Real.pi / 8) * W := by
    clear * - hε'_pos hd_real hlogd_pos hN_ge2 hN_ge_N₀ hN₀_pos hinvN_le_X hprod_N₀ hlogN_ub ht2
      hpi_d_X hW_pos
    have h6_le : 1 + 6 / (N : ℝ) ≤ 1 + 6 / (N₀ : ℝ) := by gcongr
    have hlogN_div_d : Real.log (N : ℝ) / Real.log (d : ℝ) <
        (1 + ε' / 4) / 2 := by
      have h1 : Real.log (N : ℝ) / Real.log (d : ℝ) ≤
          (1 + (4 * Real.log (Real.log (d : ℝ)) + 2 * C₀) / Real.log (d : ℝ)) / 2 := by
        have heq : ((1 / 2 : ℝ) * Real.log (d : ℝ) + 2 * Real.log (Real.log (d : ℝ)) + C₀) /
              Real.log (d : ℝ) =
            (1 + (4 * Real.log (Real.log (d : ℝ)) + 2 * C₀) / Real.log (d : ℝ)) / 2 := by
          field_simp [hlogd_pos.ne']
          ring
        rw [← heq]
        exact div_le_div_of_nonneg_right hlogN_ub hlogd_pos.le
      linarith [ht2]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    calc Real.pi ^ 2 * (d : ℝ) * Real.log (N : ℝ) / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ))
        = (Real.pi ^ 2 * (d : ℝ) / 8) * Real.log (N : ℝ) * ((1 / (N : ℝ)) * (1 + 6 / (N : ℝ))) :=
          by ring
      _ ≤ (Real.pi ^ 2 * (d : ℝ) / 8) * Real.log (N : ℝ) *
            ((1 / X * (1 + 1 / (N₀ : ℝ))) * (1 + 6 / (N₀ : ℝ))) := by gcongr
      _ = (Real.pi ^ 2 * (d : ℝ) / (8 * X)) * Real.log (N : ℝ) *
            ((1 + 1 / (N₀ : ℝ)) * (1 + 6 / (N₀ : ℝ))) := by ring
      _ ≤ (Real.pi ^ 2 * (d : ℝ) / (8 * X)) * Real.log (N : ℝ) * (1 + ε' / 4) := by
          gcongr
      _ = (1 + ε' / 4) * (Real.pi * W / 4) * (Real.log (N : ℝ) / Real.log (d : ℝ)) := by
          rw [hpi_d_X]; ring
      _ < (1 + ε' / 4) * (Real.pi * W / 4) * ((1 + ε' / 4) / 2) := by
          gcongr
      _ = (1 + ε' / 4) ^ 2 * (Real.pi / 8) * W := by ring
  have hterm4 : (d : ℝ) / (2 * ((N : ℝ) - 1)) < ε' / 4 * W := by
    clear * - hN_ge20 hN_ge_N₀1 hX_pos hX_lt_N1 hpi_d_X hlogd_pos ht3 hW_pos
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge20
    have hN1_ge : X / 4 ≤ (N : ℝ) - 1 := by linarith
    have hX_div : (d : ℝ) / (2 * ((N : ℝ) - 1)) ≤ 2 * (d : ℝ) / X := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
      calc (d : ℝ) / (2 * ((N : ℝ) - 1))
          ≤ (d : ℝ) / (2 * (X / 4)) := by gcongr
        _ = 2 * (d : ℝ) / X := by ring
    have hd_X_W : 2 * (d : ℝ) / X = 4 / (Real.pi * Real.log (d : ℝ)) * W := by
      calc 2 * (d : ℝ) / X = (16 / Real.pi ^ 2) * (Real.pi ^ 2 * (d : ℝ) / (8 * X)) := by
            field_simp [Real.pi_pos.ne']
            ring
        _ = (16 / Real.pi ^ 2) * (Real.pi * W / (4 * Real.log (d : ℝ))) := by rw [hpi_d_X]
        _ = 4 / (Real.pi * Real.log (d : ℝ)) * W := by
            field_simp [Real.pi_pos.ne', hlogd_pos.ne']
            norm_num
    calc (d : ℝ) / (2 * ((N : ℝ) - 1))
        ≤ 2 * (d : ℝ) / X := hX_div
      _ = 4 / (Real.pi * Real.log (d : ℝ)) * W := hd_X_W
      _ < ε' / 4 * W := mul_lt_mul_of_pos_right ht3 hW_pos
  have hcoeff_lt :
      ε' / 4 + (1 + ε' / 4) * (Real.pi / 8) + (1 + ε' / 4) ^ 2 * (Real.pi / 8) + ε' / 4 <
        Real.pi / 4 + ε := by
    clear * - hε'_pos hε'_le1 hε'_le
    have hsq : ε' ^ 2 ≤ ε' := by nlinarith
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hcomb : ε' / 4 + (1 + ε' / 4) * (Real.pi / 8) +
        (1 + ε' / 4) ^ 2 * (Real.pi / 8) + ε' / 4 =
        Real.pi / 4 + (1 / 2 + 3 * Real.pi / 32) * ε' + Real.pi / 128 * ε' ^ 2 := by ring
    rw [hcomb]
    have h1 : Real.pi / 128 * ε' ^ 2 ≤ Real.pi / 128 * ε' :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : (1 / 2 + 3 * Real.pi / 32 + Real.pi / 128) * ε' < 1 * ε' := by
      refine mul_lt_mul_of_pos_right ?_ hε'_pos
      linarith
    linarith
  have hneg_log_lt : -Real.log ‖z - 1‖ < (Real.pi / 4 + ε) * W := by
    clear * - hneg_log_le hterm1 hterm2 hterm3 hterm4 hcoeff_lt hW_pos
    calc -Real.log ‖z - 1‖
        ≤ Real.log (N : ℝ) + (N : ℝ) / 4 * (1 + 11 / (N : ℝ)) * logM +
            Real.pi ^ 2 * (d : ℝ) * Real.log (N : ℝ) / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) +
            (d : ℝ) / (2 * ((N : ℝ) - 1)) := hneg_log_le
      _ < ε' / 4 * W + (1 + ε' / 4) * (Real.pi / 8) * W +
            (1 + ε' / 4) ^ 2 * (Real.pi / 8) * W + ε' / 4 * W := by
          linarith [hterm1, hterm2, hterm3, hterm4]
      _ = (ε' / 4 + (1 + ε' / 4) * (Real.pi / 8) +
            (1 + ε' / 4) ^ 2 * (Real.pi / 8) + ε' / 4) * W := by ring
      _ < (Real.pi / 4 + ε) * W := mul_lt_mul_of_pos_right hcoeff_lt hW_pos
  have hz1_pos : 0 < ‖z - 1‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    have h1 := hnot 1 one_pos
    simpa using h1
  have hexp_lt : Real.exp (-(Real.pi / 4 + ε) * W) < ‖z - 1‖ := by
    rw [show -(Real.pi / 4 + ε) * W = -((Real.pi / 4 + ε) * W) by ring]
    calc Real.exp (-((Real.pi / 4 + ε) * W))
        < Real.exp (Real.log ‖z - 1‖) := Real.exp_lt_exp.mpr (by linarith)
      _ = ‖z - 1‖ := Real.exp_log hz1_pos
  exact hexp_lt

/-! ### Section 4: Linear log-Mahler, bounded-Mahler, and global corollaries -/

/-- **Dubickas's separation theorem for `log M(z) ≤ C d`**: for every `ε > 0` and `C > 0`, there
exists `D ≥ 1` such that every nonzero non-cyclotomic algebraic `z : ℂ` of degree `d > D` with
`log M(z) ≤ C d` satisfies `|z - 1| > exp(-(π / 4 + ε) √(d log d log M(z)))`. -/
theorem dubickas_separation_linear_log_mahlerMeasure {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ D : ℕ, 1 ≤ D ∧
      ∀ z : ℂ, IsAlgebraic ℚ z → z ≠ 0 → (∀ n : ℕ, 0 < n → z ^ n ≠ 1) →
        D < Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) →
        Real.log (TauCeti.mahlerMeasure z) ≤
          C * (Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) →
        Real.exp (-(Real.pi / 4 + ε) *
          Real.sqrt ((Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) *
            Real.log (Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) *
            Real.log (TauCeti.mahlerMeasure z))) < ‖z - 1‖ := by
  have _hC_pos : 0 < C := hC
  obtain ⟨η, hη, D₀, hD₀, hmain⟩ := dubickas_separation_small_mahlerMeasure hε
  refine ⟨max D₀ (Nat.ceil (Real.exp (C / η))), le_max_of_le_left hD₀,
    fun z hz hz0 hnot hd hM_le ↦ ?_⟩
  set d : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ))
  have hd_D₀ : D₀ < d := lt_of_le_of_lt (le_max_left _ _) hd
  have hd_ceil : Nat.ceil (Real.exp (C / η)) < d := lt_of_le_of_lt (le_max_right _ _) hd
  have hexp_lt : Real.exp (C / η) < (d : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hd_ceil)
  have hlogd : C / η ≤ Real.log (d : ℝ) := by
    rw [← Real.log_exp (C / η)]
    exact (Real.log_lt_log (Real.exp_pos _) hexp_lt).le
  have hC_le : C * (d : ℝ) ≤ η * (d : ℝ) * Real.log (d : ℝ) := by
    have h1 : C ≤ η * Real.log (d : ℝ) := (div_le_iff₀ hη).mp hlogd |>.trans_eq (mul_comm _ _)
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
  exact hmain z hz hz0 hnot hd_D₀ (hM_le.trans hC_le)

/-- **Dubickas's separation theorem for bounded Mahler measure `M(z) ≤ B`**: for every `ε > 0`
and `B ≥ 1`, there exists `D ≥ 1` such that every nonzero non-cyclotomic algebraic `z : ℂ` of
degree `d > D` with `M(z) ≤ B` satisfies `|z - 1| > exp(-(π / 4 + ε) √(d log d log M(z)))`. -/
theorem dubickas_separation_bounded_mahlerMeasure {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ D : ℕ, 1 ≤ D ∧
      ∀ z : ℂ, IsAlgebraic ℚ z → z ≠ 0 → (∀ n : ℕ, 0 < n → z ^ n ≠ 1) →
        D < Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) →
        TauCeti.mahlerMeasure z ≤ B →
        Real.exp (-(Real.pi / 4 + ε) *
          Real.sqrt ((Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) *
            Real.log (Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) *
            Real.log (TauCeti.mahlerMeasure z))) < ‖z - 1‖ := by
  have _hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB
  set C : ℝ := max (Real.log B) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨D, hD1, hlin⟩ := dubickas_separation_linear_log_mahlerMeasure hε hC
  refine ⟨D, hD1, fun z hz hz0 hnot hd hMB ↦ ?_⟩
  set d : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ))
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hM_pos : 0 < TauCeti.mahlerMeasure z :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure z)
  have hlog_le : Real.log (TauCeti.mahlerMeasure z) ≤ C * (d : ℝ) := by
    calc Real.log (TauCeti.mahlerMeasure z)
        ≤ Real.log B := Real.log_le_log hM_pos hMB
      _ ≤ C := le_max_left _ _
      _ ≤ C * (d : ℝ) := le_mul_of_one_le_right hC.le hd1
  exact hlin z hz hz0 hnot hd hlog_le

/-- **Global Dubickas–Liouville separation theorem**: for every `ε > 0`, there exists `D ≥ 1`
such that every nonzero non-cyclotomic complex algebraic number `z` of degree `d = [ℚ(z) : ℚ] > D`
(with no upper bound on `M(z)`) satisfies
$$|z - 1| > \exp\Bigl(-\Bigl(\frac{\pi}{4} + \varepsilon\Bigr)
  \sqrt{d \log d \log M(z)} - \log M(z)\Bigr).$$ -/
theorem dubickas_separation_global {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧
      ∀ z : ℂ, IsAlgebraic ℚ z → z ≠ 0 → (∀ n : ℕ, 0 < n → z ^ n ≠ 1) →
        D < Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) →
        Real.exp (-(Real.pi / 4 + ε) *
          Real.sqrt ((Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) *
            Real.log (Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) : ℝ) *
            Real.log (TauCeti.mahlerMeasure z)) -
          Real.log (TauCeti.mahlerMeasure z)) < ‖z - 1‖ := by
  obtain ⟨η, hη, D₀, _hD₀, hmain⟩ := dubickas_separation_small_mahlerMeasure hε
  refine ⟨max D₀ (max 2 (Nat.ceil (Real.exp (1 / Real.sqrt η)))),
    le_max_of_le_right (le_max_of_le_left (by norm_num)),
    fun z hz hz0 hnot hd ↦ ?_⟩
  set d : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ))
  have hd_D₀ : D₀ < d := lt_of_le_of_lt (le_max_left _ _) hd
  have hd_gt2 : 2 < d := lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hd
  have hd3 : 3 ≤ d := by omega
  have hd_ceil : Nat.ceil (Real.exp (1 / Real.sqrt η)) < d :=
    lt_of_le_of_lt (le_max_of_le_right (le_max_right _ _)) hd
  have hexp_lt : Real.exp (1 / Real.sqrt η) < (d : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hd_ceil)
  have hlogd_gt : 1 / Real.sqrt η < Real.log (d : ℝ) := by
    rw [← Real.log_exp (1 / Real.sqrt η)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans (by positivity) hlogd_gt
  have hlogM_pos : 0 < Real.log (TauCeti.mahlerMeasure z) :=
    log_mahlerMeasure_pos_of_isAlgebraic_not_rootOfUnity hz hz0 hnot
  set logM : ℝ := Real.log (TauCeti.mahlerMeasure z)
  by_cases hsmall : logM ≤ (d : ℝ) / Real.log (d : ℝ)
  · have hinv_η : 1 / η < Real.log (d : ℝ) ^ 2 := by
      have h1 : (1 / Real.sqrt η) ^ 2 < Real.log (d : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlogd_gt (by positivity) two_ne_zero
      rwa [div_pow, one_pow, Real.sq_sqrt hη.le] at h1
    have hη_le : (d : ℝ) / Real.log (d : ℝ) ≤ η * (d : ℝ) * Real.log (d : ℝ) := by
      rw [div_le_iff₀ hlogd_pos]
      have h1 : 1 ≤ η * Real.log (d : ℝ) ^ 2 := (div_lt_iff₀ hη).mp (by simpa using hinv_η)
        |>.le.trans_eq (mul_comm _ _)
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
    have hlt := hmain z hz hz0 hnot hd_D₀ (hsmall.trans hη_le)
    have hexp_lt :
        Real.exp (-(Real.pi / 4 + ε) *
            Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * logM) - logM) <
          Real.exp (-(Real.pi / 4 + ε) *
            Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * logM)) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact hexp_lt.trans hlt
  · push Not at hsmall
    have hz1 : z ≠ 1 := by
      have h1 := hnot 1 one_pos
      simpa using h1
    have hliou := (liouville_norm_sub_one_ge hz hz1).2
    have hsq_gt : (d : ℝ) ^ 2 < (d : ℝ) * Real.log (d : ℝ) * logM := by
      have h1 : (d : ℝ) < Real.log (d : ℝ) * logM :=
        (div_lt_iff₀ hlogd_pos).mp hsmall |>.trans_eq (mul_comm _ _)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      nlinarith
    have hd_lt_sqrt : (d : ℝ) < Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * logM) := by
      conv_lhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ (d : ℝ))]
      exact Real.sqrt_lt_sqrt (by positivity) hsq_gt
    have hlog2_lt : Real.log 2 < Real.pi / 4 := by
      linarith [Real.log_two_lt_d9, Real.pi_gt_d4]
    have hd1_le : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by
      exact_mod_cast (by omega : d - 1 < d)
    have hcomp : ((d - 1 : ℕ) : ℝ) * Real.log 2 <
        (Real.pi / 4 + ε) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * logM) := by
      calc ((d - 1 : ℕ) : ℝ) * Real.log 2
          < (d : ℝ) * Real.log 2 := mul_lt_mul_of_pos_right hd1_le (Real.log_pos one_lt_two)
        _ < (d : ℝ) * (Real.pi / 4 + ε) := by
            refine mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ < Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * logM) * (Real.pi / 4 + ε) :=
            mul_lt_mul_of_pos_right hd_lt_sqrt (by positivity)
        _ = (Real.pi / 4 + ε) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * logM) := mul_comm _ _
    have hexp_lt :
        Real.exp (-(Real.pi / 4 + ε) *
            Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * logM) - logM) <
          Real.exp (-((d - 1 : ℕ) : ℝ) * Real.log 2 - logM) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact hexp_lt.trans_le hliou

end PaperLib.NumberField
