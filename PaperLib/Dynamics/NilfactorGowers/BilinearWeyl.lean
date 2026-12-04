module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import Mathlib.Algebra.Polynomial.Basic

import PaperLib.Dynamics.NilfactorGowers.BilinearEnergy
import PaperLib.Dynamics.NilfactorGowers.WeylLogBounds
import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Bilinear Rectangle Polynomial Exponential Sum Bound

Provides the zero-$N^\varepsilon$-loss bilinear polynomial exponential sum bound
`exists_bilinear_rect_poly_bound` for Type II Vaughan sums over rectangles
`Ico M₁ (M₁ + M₀) × Ico L₁ (L₁ + L₀)` with arbitrary complex weights `a, b : ℕ → ℂ` and any
real polynomial `P : ℝ[X]` of degree at most `d` (`2 ≤ d`).
-/

@[expose] public section

open Finset Polynomial
open scoped fwdDiff

namespace MeasureTheory.WeylPrimeArcs

/-! ### 3. Fiber Multiplicity and Bilinear Rectangle Exponential Sum Bound -/

section BilinearRectBound

private lemma linearExpBound_neg (N : ℕ) (t : ℝ) :
    Real.linearExpBound N (-t) = Real.linearExpBound N t := by
  rw [Real.linearExpBound_def, Real.linearExpBound_def]
  have hnorm : ‖((-t : ℝ) : UnitAddCircle)‖ = ‖(t : UnitAddCircle)‖ := by
    rw [QuotientAddGroup.mk_neg, norm_neg]
  rw [hnorm]

private lemma linearExpBound_intCast_mul (N : ℕ) (z : ℤ) (α : ℝ) :
    Real.linearExpBound N ((z : ℝ) * α) = Real.linearExpBound N ((z.natAbs : ℝ) * α) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, linearExpBound_neg]

private lemma sum_bilinear_fiber_le {d M₀ L₀ L₁ L_hi : ℕ} (hd : 2 ≤ d)
    (hL₁ : 1 ≤ L₁) (hLhi : L₁ + L₀ ≤ L_hi)
    {φ : ℕ → ℝ} (hφ : ∀ u, 0 ≤ φ u) :
    let U_max : ℕ := d.factorial ^ 2 * M₀ ^ (d - 1) * L₀ ^ (d - 1) * L_hi
    ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ (Ioo (-(L₀ : ℤ)) L₀).erase 0),
      ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
        ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
          φ (d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
            (2 * r + ∑ j, h j).toNat) ≤
      (2 : ℝ) ^ (d - 1) * ∑ u ∈ Icc 1 U_max, (#u.divisors : ℝ) ^ (2 * d - 2) * φ u := by
  classical
  intro U_max
  let H₀ := Fintype.piFinset (fun _ : Fin (d - 1) ↦ (Ioo (-(L₀ : ℤ)) L₀).erase 0)
  let K₀ := Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀)
  let S := (H₀.sigma (fun h ↦ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h)) ×ˢ K₀
  let f : (Σ _ : Fin (d - 1) → ℤ, ℤ) × (Fin (d - 1) → ℕ) → ℕ := fun x ↦
    d.factorial * (d.factorial / 2) * (∏ i, x.2 i) * (∏ j, (x.1.1 j).natAbs) *
      (2 * x.1.2 + ∑ j, x.1.1 j).toNat
  have hsum_eq : ∑ h ∈ H₀, ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
      ∑ k ∈ K₀, φ (d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
        (2 * r + ∑ j, h j).toNat) = ∑ x ∈ S, φ (f x) := by
    rw [Finset.sum_product, Finset.sum_sigma]
  rw [hsum_eq]
  have h2dvd : 2 * (d.factorial / 2) = d.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) hd)
  have hfac2_pos : 1 ≤ d.factorial / 2 := by
    have : 2 ≤ d.factorial := by
      have h1 : (2 : ℕ).factorial ≤ d.factorial := Nat.factorial_le hd
      simpa using h1
    omega
  have hmaps : ∀ x ∈ S, f x ∈ Icc 1 U_max := by
    intro x hx
    rcases mem_product.mp hx with ⟨hhr, hk⟩
    rcases mem_sigma.mp hhr with ⟨hh, hr⟩
    rw [Fintype.mem_piFinset] at hh hk
    have hbounds := mem_weylInterval_bounds hr
    have hw_lo : 2 * (L₁ : ℤ) ≤ 2 * x.1.2 + ∑ j, x.1.1 j := by omega
    have hw_hi : 2 * x.1.2 + ∑ j, x.1.1 j < 2 * ((L₁ + L₀ : ℕ) : ℤ) := by omega
    have hw_pos : 1 ≤ (2 * x.1.2 + ∑ j, x.1.1 j).toNat := by omega
    have hw_le : (2 * x.1.2 + ∑ j, x.1.1 j).toNat ≤ 2 * L_hi := by omega
    have hk_pos : 1 ≤ ∏ i, x.2 i :=
      Finset.one_le_prod fun i _ ↦ (mem_Ico.mp (hk i)).1
    have hk_le : ∏ i, x.2 i ≤ M₀ ^ (d - 1) := by
      calc ∏ i : Fin (d - 1), x.2 i ≤ ∏ _ : Fin (d - 1), M₀ := by
            gcongr with i _; exact (mem_Ico.mp (hk i)).2.le
        _ = M₀ ^ (d - 1) := by simp
    have hh_pos : 1 ≤ ∏ j, (x.1.1 j).natAbs := Finset.one_le_prod fun j _ ↦ by
      have hne : x.1.1 j ≠ 0 := (mem_erase.mp (hh j)).1
      exact Int.natAbs_pos.mpr hne
    have hh_le : ∏ j, (x.1.1 j).natAbs ≤ L₀ ^ (d - 1) := by
      calc ∏ j : Fin (d - 1), (x.1.1 j).natAbs ≤ ∏ _ : Fin (d - 1), L₀ := by
            gcongr with j _
            have hmem := mem_Ioo.mp (mem_erase.mp (hh j)).2
            omega
        _ = L₀ ^ (d - 1) := by simp
    rw [mem_Icc]
    refine ⟨?_, ?_⟩
    · dsimp [f]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos d) hfac2_pos)
        hk_pos) hh_pos) hw_pos
    · dsimp [f, U_max]
      calc d.factorial * (d.factorial / 2) * (∏ i, x.2 i) * (∏ j, (x.1.1 j).natAbs) *
            (2 * x.1.2 + ∑ j, x.1.1 j).toNat
          ≤ d.factorial * (d.factorial / 2) * M₀ ^ (d - 1) * L₀ ^ (d - 1) * (2 * L_hi) := by
            gcongr
        _ = d.factorial * (2 * (d.factorial / 2)) * M₀ ^ (d - 1) * L₀ ^ (d - 1) * L_hi := by ring
        _ = d.factorial ^ 2 * M₀ ^ (d - 1) * L₀ ^ (d - 1) * L_hi := by rw [h2dvd, sq]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hu_pos : 1 ≤ u := (mem_Icc.mp hu).1
  have hu_ne : u ≠ 0 := by omega
  have hconst : ∑ x ∈ S.filter (fun x ↦ f x = u), φ (f x) =
      (#(S.filter (fun x ↦ f x = u)) : ℝ) * φ u := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [hconst]
  have hfib_card : #(S.filter (fun x ↦ f x = u)) ≤ 2 ^ (d - 1) * (#u.divisors) ^ (2 * d - 2) := by
    let g : (Σ _ : Fin (d - 1) → ℤ, ℤ) × (Fin (d - 1) → ℕ) →
        (Fin (d - 1) → Bool) × (Fin (d - 1) → ℕ) × (Fin (d - 1) → ℕ) :=
      fun x ↦ (fun j ↦ decide (0 < x.1.1 j), fun j ↦ (x.1.1 j).natAbs, x.2)
    let box := (Finset.univ : Finset (Fin (d - 1) → Bool)) ×ˢ
      (Fintype.piFinset (fun _ : Fin (d - 1) ↦ u.divisors) ×ˢ
        Fintype.piFinset (fun _ : Fin (d - 1) ↦ u.divisors))
    have hg_maps : ∀ x ∈ S.filter (fun x ↦ f x = u), g x ∈ box := by
      intro x hx
      rcases mem_filter.mp hx with ⟨hxS, hfx⟩
      rcases mem_product.mp hxS with ⟨hhr, hk⟩
      rcases mem_sigma.mp hhr with ⟨hh, _⟩
      rw [mem_product, mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨mem_univ _, fun j ↦ ?_, fun i ↦ ?_⟩
      · rw [Nat.mem_divisors]
        refine ⟨?_, hu_ne⟩
        rw [← hfx]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (mem_univ j)) _) _
      · rw [Nat.mem_divisors]
        refine ⟨?_, hu_ne⟩
        rw [← hfx]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (mem_univ i)) _) _) _
    have hg_inj : Set.InjOn g (S.filter (fun x ↦ f x = u) : Set _) := by
      intro x hx y hy hxy
      rcases mem_filter.mp hx with ⟨hxS, hfx⟩
      rcases mem_filter.mp hy with ⟨hyS, hfy⟩
      rcases mem_product.mp hxS with ⟨hxhr, hxk⟩
      rcases mem_product.mp hyS with ⟨hyhr, hyk⟩
      rcases mem_sigma.mp hxhr with ⟨hxh, hxr⟩
      rcases mem_sigma.mp hyhr with ⟨hyh, hyr⟩
      rw [Fintype.mem_piFinset] at hxh hyh hxk hyk
      have hsign : ∀ j, decide (0 < x.1.1 j) = decide (0 < y.1.1 j) :=
        fun j ↦ congr_fun (congr_arg Prod.fst hxy) j
      have habs : ∀ j, (x.1.1 j).natAbs = (y.1.1 j).natAbs :=
        fun j ↦ congr_fun (congr_arg (fun p ↦ p.2.1) hxy) j
      have hk_eq : x.2 = y.2 := congr_arg (fun p ↦ p.2.2) hxy
      have hh_eq : x.1.1 = y.1.1 := by
        ext j
        have hxne : x.1.1 j ≠ 0 := (mem_erase.mp (hxh j)).1
        have hyne : y.1.1 j ≠ 0 := (mem_erase.mp (hyh j)).1
        have hsj := hsign j
        have haj := habs j
        by_cases hpos : 0 < x.1.1 j
        · have hypos : 0 < y.1.1 j := by simpa [hpos] using hsj.symm
          omega
        · have hyneg : ¬0 < y.1.1 j := by simpa [hpos] using hsj.symm
          omega
      have hprod_pos : 0 < d.factorial * (d.factorial / 2) * (∏ i, x.2 i) *
          (∏ j, (x.1.1 j).natAbs) := by
        refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos d) hfac2_pos) ?_) ?_
        · exact Finset.one_le_prod fun i _ ↦ (mem_Ico.mp (hxk i)).1
        · exact Finset.one_le_prod fun j _ ↦
            Nat.succ_le_of_lt (Int.natAbs_pos.mpr (mem_erase.mp (hxh j)).1)
      have hw_eq : (2 * x.1.2 + ∑ j, x.1.1 j).toNat = (2 * y.1.2 + ∑ j, y.1.1 j).toNat := by
        have hfeq : f x = f y := hfx.trans hfy.symm
        dsimp [f] at hfeq
        rw [← hh_eq, ← hk_eq] at hfeq
        have hfeq' := Nat.eq_of_mul_eq_mul_left hprod_pos hfeq
        simpa [hh_eq] using hfeq'
      have hx_nn : 0 ≤ 2 * x.1.2 + ∑ j, x.1.1 j := by
        have := mem_weylInterval_bounds hxr; omega
      have hy_nn : 0 ≤ 2 * y.1.2 + ∑ j, y.1.1 j := by
        have := mem_weylInterval_bounds hyr; omega
      have hr_eq : x.1.2 = y.1.2 := by
        have hz : 2 * x.1.2 + ∑ j, x.1.1 j = 2 * y.1.2 + ∑ j, y.1.1 j := by omega
        rw [hh_eq] at hz; omega
      rcases x with ⟨⟨xh, xr⟩, xk⟩
      rcases y with ⟨⟨yh, yr⟩, yk⟩
      dsimp only at hh_eq hr_eq hk_eq
      subst hh_eq; subst hr_eq; subst hk_eq; rfl
    have hcard_le := Finset.card_le_card_of_injOn g hg_maps hg_inj
    refine hcard_le.trans_eq ?_
    dsimp [box]
    rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add]
    rw [show (d - 1) + (d - 1) = 2 * d - 2 by omega]
  have hcast : (#(S.filter (fun x ↦ f x = u)) : ℝ) ≤
      (2 : ℝ) ^ (d - 1) * (#u.divisors : ℝ) ^ (2 * d - 2) := by exact_mod_cast hfib_card
  have := mul_le_mul_of_nonneg_right hcast (hφ u)
  linarith

private lemma bilinear_S_nz_quad {d M₀ L₀ L_hi q : ℕ} (hd : 2 ≤ d) (hM₀ : 1 ≤ M₀)
    (hL₀ : 1 ≤ L₀) (hLhi : L₀ ≤ L_hi) (hq : 1 ≤ q) {Λ_log : ℝ} (hΛ : 1 ≤ Λ_log) :
    let U : ℕ := d.factorial ^ 2 * M₀ ^ (d - 1) * L₀ ^ (d - 1) * L_hi
    let B_rad : ℝ := (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
      (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
      ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
        ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)
    (U : ℝ) * (M₀ : ℝ) * (((U : ℝ) / (q : ℝ) + 1) * (3 * (M₀ : ℝ) + (q : ℝ) * Λ_log)) ≤
      16 * (d.factorial : ℝ) ^ 4 * Λ_log * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 * B_rad ^ 2 := by
  intro U B_rad
  have hM₀p : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  have hL₀p : (0 : ℝ) < L₀ := Nat.cast_pos.mpr hL₀
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hratio_ge1 : 1 ≤ (L_hi : ℝ) / (L₀ : ℝ) := (one_le_div hL₀p).mpr (by exact_mod_cast hLhi)
  have hUcast : (U : ℝ) = (d.factorial : ℝ) ^ 2 * (M₀ : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ (d - 1) *
      (L_hi : ℝ) := by dsimp [U]; push_cast; rfl
  have hfac1 : (1 : ℝ) ≤ (d.factorial : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.factorial_pos d)
  have hpowM : (M₀ : ℝ) ^ (d - 1) * (M₀ : ℝ) = (M₀ : ℝ) ^ d := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hpowL : (L₀ : ℝ) ^ (d - 1) * (L₀ : ℝ) = (L₀ : ℝ) ^ d := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hT1_sq : ((L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 =
      ((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (q : ℝ) := by
    rw [div_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hqp.le]
    norm_num
  have hT2_sq : ((L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ)) ^ 2 =
      ((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (M₀ : ℝ) := by
    rw [div_pow, ← Real.rpow_natCast ((M₀ : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hM₀p.le]
    norm_num
  have hT3_sq : (((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
      ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)) ^ 2 =
      ((L_hi : ℝ) / (L₀ : ℝ)) * (q : ℝ) / ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) := by
    rw [div_pow, mul_pow,
      ← Real.rpow_natCast (((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hqp.le,
      ← Real.rpow_natCast (((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)),
      ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_natCast, mul_pow]
  have hBrad_sq : ((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (q : ℝ) +
      ((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (M₀ : ℝ) +
      ((L_hi : ℝ) / (L₀ : ℝ)) * (q : ℝ) / ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ≤ B_rad ^ 2 := by
    have ha : 0 ≤ (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hb : 0 ≤ (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hc : 0 ≤ ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
        ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2) := by positivity
    rw [← hT1_sq, ← hT2_sq, ← hT3_sq]
    dsimp [B_rad]; nlinarith
  have h1 : (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * (3 * (M₀ : ℝ))) =
      3 * (d.factorial : ℝ) ^ 4 * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 *
        (((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (q : ℝ)) := by
    rw [hUcast, ← hpowM, ← hpowL]; field_simp
  have h2 : (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * ((q : ℝ) * Λ_log)) =
      (d.factorial : ℝ) ^ 4 * Λ_log * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 *
        (((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (M₀ : ℝ)) := by
    rw [hUcast, ← hpowM, ← hpowL]; field_simp
  have hfac_sq : (d.factorial : ℝ) ^ 2 ≤ (d.factorial : ℝ) ^ 4 := by nlinarith
  have h3 : (U : ℝ) * (M₀ : ℝ) * (1 * (3 * (M₀ : ℝ))) ≤
      3 * (d.factorial : ℝ) ^ 4 * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 *
        (((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (M₀ : ℝ)) := by
    have hL_ge1 : (1 : ℝ) ≤ (L₀ : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hL₀)
    have hU_le : (U : ℝ) * (M₀ : ℝ) ^ 2 =
        (d.factorial : ℝ) ^ 2 * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) *
          ((M₀ : ℝ) * ((L_hi : ℝ) / (L₀ : ℝ))) := by
      rw [hUcast, ← hpowM, ← hpowL]; field_simp
    have hML : (M₀ : ℝ) ≤ (M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d / (M₀ : ℝ) := by
      rw [le_div_iff₀ hM₀p]
      have hM2 : (M₀ : ℝ) ^ 2 ≤ (M₀ : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast hM₀) hd
      calc (M₀ : ℝ) * (M₀ : ℝ) = (M₀ : ℝ) ^ 2 * 1 := by ring
        _ ≤ (M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d := mul_le_mul hM2 hL_ge1 zero_le_one (by positivity)
    have hrat_sq : (L_hi : ℝ) / (L₀ : ℝ) ≤ ((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 := by nlinarith
    calc (U : ℝ) * (M₀ : ℝ) * (1 * (3 * (M₀ : ℝ)))
        = 3 * ((U : ℝ) * (M₀ : ℝ) ^ 2) := by ring
      _ = 3 * (d.factorial : ℝ) ^ 2 * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) *
            ((M₀ : ℝ) * ((L_hi : ℝ) / (L₀ : ℝ))) := by rw [hU_le]; ring
      _ ≤ 3 * (d.factorial : ℝ) ^ 4 * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) *
            (((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d / (M₀ : ℝ)) * ((L_hi : ℝ) / (L₀ : ℝ)) ^ 2) := by
          gcongr
      _ = 3 * (d.factorial : ℝ) ^ 4 * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 *
            (((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (M₀ : ℝ)) := by ring
  have h4 : (U : ℝ) * (M₀ : ℝ) * (1 * ((q : ℝ) * Λ_log)) ≤
      (d.factorial : ℝ) ^ 4 * Λ_log * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 *
        (((L_hi : ℝ) / (L₀ : ℝ)) * (q : ℝ) / ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d)) := by
    have h4eq : (U : ℝ) * (M₀ : ℝ) * (1 * ((q : ℝ) * Λ_log)) =
        (d.factorial : ℝ) ^ 2 * Λ_log * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 *
          (((L_hi : ℝ) / (L₀ : ℝ)) * (q : ℝ) / ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d)) := by
      rw [hUcast, ← hpowM, ← hpowL]; field_simp
    rw [h4eq]; gcongr
  have hexpand : (U : ℝ) * (M₀ : ℝ) *
      (((U : ℝ) / (q : ℝ) + 1) * (3 * (M₀ : ℝ) + (q : ℝ) * Λ_log)) =
      (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * (3 * (M₀ : ℝ))) +
      (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * ((q : ℝ) * Λ_log)) +
      (U : ℝ) * (M₀ : ℝ) * (1 * (3 * (M₀ : ℝ))) +
      (U : ℝ) * (M₀ : ℝ) * (1 * ((q : ℝ) * Λ_log)) := by ring
  rw [hexpand]
  set P₀ : ℝ := (d.factorial : ℝ) ^ 4 * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2
  set X₁ : ℝ := ((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (q : ℝ)
  set X₂ : ℝ := ((L_hi : ℝ) / (L₀ : ℝ)) ^ 2 / (M₀ : ℝ)
  set X₃ : ℝ := ((L_hi : ℝ) / (L₀ : ℝ)) * (q : ℝ) / ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d)
  have hP₀_nn : 0 ≤ P₀ := by positivity
  have hX₁_nn : 0 ≤ X₁ := by positivity
  have hX₂_nn : 0 ≤ X₂ := by positivity
  have hX₃_nn : 0 ≤ X₃ := by positivity
  have hL1 : 3 * P₀ * X₁ ≤ 4 * P₀ * Λ_log * X₁ := by
    have h1 : 3 ≤ 4 * Λ_log := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hP₀_nn hX₁_nn)
    linarith
  have hL2 : 3 * P₀ * X₂ ≤ 3 * P₀ * Λ_log * X₂ := by
    have h2 := mul_le_mul_of_nonneg_right hΛ
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hP₀_nn) hX₂_nn)
    linarith
  have hL4 : 0 ≤ 3 * P₀ * Λ_log * X₃ := by positivity
  have hsum4 : (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * (3 * (M₀ : ℝ))) +
      (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * ((q : ℝ) * Λ_log)) +
      (U : ℝ) * (M₀ : ℝ) * (1 * (3 * (M₀ : ℝ))) +
      (U : ℝ) * (M₀ : ℝ) * (1 * ((q : ℝ) * Λ_log)) ≤
      4 * P₀ * Λ_log * (X₁ + X₂ + X₃) := by
    have h1' : (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * (3 * (M₀ : ℝ))) = 3 * P₀ * X₁ := by
      dsimp only [P₀, X₁]; rw [h1]; ring
    have h2' : (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * ((q : ℝ) * Λ_log)) =
        P₀ * Λ_log * X₂ := by
      dsimp only [P₀, X₂]; rw [h2]; ring
    have h3' : (U : ℝ) * (M₀ : ℝ) * (1 * (3 * (M₀ : ℝ))) ≤ 3 * P₀ * X₂ := by
      dsimp only [P₀, X₂]; exact h3.trans_eq (by ring)
    have h4' : (U : ℝ) * (M₀ : ℝ) * (1 * ((q : ℝ) * Λ_log)) ≤ P₀ * Λ_log * X₃ := by
      dsimp only [P₀, X₃]; exact h4.trans_eq (by ring)
    linarith
  calc (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * (3 * (M₀ : ℝ))) +
        (U : ℝ) * (M₀ : ℝ) * ((U : ℝ) / (q : ℝ) * ((q : ℝ) * Λ_log)) +
        (U : ℝ) * (M₀ : ℝ) * (1 * (3 * (M₀ : ℝ))) +
        (U : ℝ) * (M₀ : ℝ) * (1 * ((q : ℝ) * Λ_log))
      ≤ 4 * P₀ * Λ_log * (X₁ + X₂ + X₃) := hsum4
    _ ≤ 4 * P₀ * Λ_log * B_rad ^ 2 := mul_le_mul_of_nonneg_left hBrad_sq (by positivity)
    _ ≤ 16 * P₀ * Λ_log * B_rad ^ 2 := by
        have hnn : 0 ≤ P₀ * Λ_log * B_rad ^ 2 := by positivity
        linarith
    _ = 16 * (d.factorial : ℝ) ^ 4 * Λ_log * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 * B_rad ^ 2 := by
        dsimp only [P₀]; ring

private lemma bilinear_S_nz_le {d M₀ L₀ L₁ L_hi q : ℕ} (hd : 2 ≤ d) (hM₀ : 1 ≤ M₀)
    (hL₀ : 1 ≤ L₀) (hL₁ : 1 ≤ L₁) (hLhi : L₁ + L₀ ≤ L_hi) (hq : 1 ≤ q)
    {α : ℝ} {p : ℤ} (hcop : Nat.Coprime p.natAbs q)
    (hap : |α - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let E_div : ℕ := 2 ^ (4 * d - 4)
    let P_nat : ℕ := E_div + 1
    let A_log : ℝ := max 1 (Real.log ((d.factorial ^ 2 : ℕ) : ℝ) + (2 * d : ℝ))
    let B_rad : ℝ := (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
      (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
      ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
        ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)
    ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ (Ioo (-(L₀ : ℤ)) L₀).erase 0),
      ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
        ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
          Real.linearExpBound M₀
            (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
              (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * α) ≤
      (2 : ℝ) ^ (d + 1) * (d.factorial : ℝ) ^ 2 * A_log ^ P_nat *
        (1 + Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ)) ^ P_nat *
        (M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d * B_rad := by
  intro E_div P_nat A_log B_rad
  set U : ℕ := d.factorial ^ 2 * M₀ ^ (d - 1) * L₀ ^ (d - 1) * L_hi
  set S_nz : ℝ := ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ (Ioo (-(L₀ : ℤ)) L₀).erase 0),
    ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
      ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
        Real.linearExpBound M₀
          (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
            (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * α)
  set Λ_log : ℝ := 1 + Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ)
  have hM₀p : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  have hL₀p : (0 : ℝ) < L₀ := Nat.cast_pos.mpr hL₀
  have hLhip : (0 : ℝ) < L_hi := Nat.cast_pos.mpr (by omega)
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hΛ_ge1 : 1 ≤ Λ_log := by
    dsimp [Λ_log]; linarith [Real.log_natCast_nonneg (M₀ + L_hi + q + 2)]
  have hA_ge1 : 1 ≤ A_log := le_max_left _ _
  have hU1 : 1 ≤ U := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.factorial_pos d) 2)
    (pow_pos hM₀ _)) (pow_pos hL₀ _)) (by omega)
  have hlogU : Real.log (U : ℝ) + 1 ≤ A_log * Λ_log := by
    have hZ : (M₀ : ℝ) ≤ ((M₀ + L_hi + q + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ ≤ _)
    have hZ2 : (L₀ : ℝ) ≤ ((M₀ + L_hi + q + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : L₀ ≤ _)
    have hZ3 : (L_hi : ℝ) ≤ ((M₀ + L_hi + q + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : L_hi ≤ _)
    have hlogM : Real.log (M₀ : ℝ) ≤ Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) :=
      Real.log_le_log hM₀p hZ
    have hlogL0 : Real.log (L₀ : ℝ) ≤ Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) :=
      Real.log_le_log hL₀p hZ2
    have hlogLhi : Real.log (L_hi : ℝ) ≤ Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) :=
      Real.log_le_log hLhip hZ3
    have hUeq : Real.log (U : ℝ) = Real.log ((d.factorial ^ 2 : ℕ) : ℝ) +
        ((d - 1 : ℕ) : ℝ) * Real.log (M₀ : ℝ) +
        ((d - 1 : ℕ) : ℝ) * Real.log (L₀ : ℝ) + Real.log (L_hi : ℝ) := by
      dsimp [U]
      have hne1 : ((d.factorial ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((M₀ ^ (d - 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : ((L₀ ^ (d - 1) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Real.log_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hLhip.ne',
        Real.log_mul (mul_ne_zero hne1 hne2) hne3,
        Real.log_mul hne1 hne2]
      simp only [Nat.cast_pow, Real.log_pow]
    rw [hUeq]
    have hlogZ_nn : 0 ≤ Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hA_r : Real.log ((d.factorial ^ 2 : ℕ) : ℝ) + (2 * d : ℝ) ≤ A_log := le_max_right _ _
    have hd1 : ((d - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) + 1 ≤ 2 * (d : ℝ) := by
      have : (d - 1) + (d - 1) + 1 ≤ 2 * d := by omega
      exact_mod_cast this
    have hsum_log : ((d - 1 : ℕ) : ℝ) * Real.log (M₀ : ℝ) +
        ((d - 1 : ℕ) : ℝ) * Real.log (L₀ : ℝ) + Real.log (L_hi : ℝ) ≤
        (2 * (d : ℝ)) * Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) := by
      calc ((d - 1 : ℕ) : ℝ) * Real.log (M₀ : ℝ) +
            ((d - 1 : ℕ) : ℝ) * Real.log (L₀ : ℝ) + Real.log (L_hi : ℝ)
          ≤ ((d - 1 : ℕ) : ℝ) * Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) +
              ((d - 1 : ℕ) : ℝ) * Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) +
              Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) := by gcongr
        _ = (((d - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) + 1) *
              Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) := by ring
        _ ≤ (2 * (d : ℝ)) * Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hd1 hlogZ_nn
    have hfac_nn : 0 ≤ Real.log ((d.factorial ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have h2d_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
      have : 1 ≤ 2 * d := by omega
      exact_mod_cast this
    dsimp [Λ_log]; nlinarith
  have hlogq : 1 + Real.log (q : ℝ) ≤ Λ_log := by
    dsimp [Λ_log]
    have h1 := Real.log_le_log hqp (by exact_mod_cast (by omega : q ≤ M₀ + L_hi + q + 2) :
      (q : ℝ) ≤ ((M₀ + L_hi + q + 2 : ℕ) : ℝ))
    linarith
  have hfib := sum_bilinear_fiber_le (M₀ := M₀) (L₀ := L₀) hd hL₁ hLhi
    (φ := fun u ↦ Real.linearExpBound M₀ ((u : ℝ) * α))
    (fun u ↦ Real.linearExpBound_nonneg M₀ _)
  have hSnz_nn : 0 ≤ S_nz := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.linearExpBound_nonneg M₀ _
  have hcs : S_nz ^ 2 ≤ ((2 : ℝ) ^ (d - 1)) ^ 2 *
      ((∑ u ∈ Icc 1 U, (#u.divisors : ℝ) ^ (4 * d - 4)) *
        (∑ u ∈ Icc 1 U, (Real.linearExpBound M₀ ((u : ℝ) * α)) ^ 2)) := by
    have h1 := pow_le_pow_left₀ hSnz_nn hfib 2
    rw [mul_pow] at h1
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 U)
      (fun u ↦ (#u.divisors : ℝ) ^ (2 * d - 2))
      (fun u ↦ Real.linearExpBound M₀ ((u : ℝ) * α))
    have h2' : ∑ u ∈ Icc 1 U, ((#u.divisors : ℝ) ^ (2 * d - 2)) ^ 2 =
        ∑ u ∈ Icc 1 U, (#u.divisors : ℝ) ^ (4 * d - 4) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← pow_mul, show (2 * d - 2) * 2 = 4 * d - 4 by omega]
    rw [h2'] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hdiv_mom : ∑ u ∈ Icc 1 U, (#u.divisors : ℝ) ^ (4 * d - 4) ≤
      (U : ℝ) * (A_log * Λ_log) ^ E_div :=
    (sum_Icc_card_divisors_pow_le hU1 (4 * d - 4)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg U]) hlogU E_div) (by positivity))
  have hlin_sq : ∑ u ∈ Icc 1 U, (Real.linearExpBound M₀ ((u : ℝ) * α)) ^ 2 ≤
      (M₀ : ℝ) * (((U : ℝ) / (q : ℝ) + 1) * (3 * (M₀ : ℝ) + (q : ℝ) * Λ_log)) := by
    have hsq_le : ∑ u ∈ Icc 1 U, (Real.linearExpBound M₀ ((u : ℝ) * α)) ^ 2 ≤
        (M₀ : ℝ) * ∑ u ∈ Icc 1 U, Real.linearExpBound M₀ ((u : ℝ) * α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Real.linearExpBound_le M₀ _)
        (Real.linearExpBound_nonneg M₀ _)
    have hsum_u := PaperLib.Real.sum_Icc_linearExpBound_le (M := U) (N := M₀) hq hcop hap
    have hqlog : 3 * (M₀ : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
        3 * (M₀ : ℝ) + (q : ℝ) * Λ_log := by
      gcongr
    exact hsq_le.trans (mul_le_mul_of_nonneg_left
      (hsum_u.trans (mul_le_mul_of_nonneg_left hqlog (by positivity))) hM₀p.le)
  have hquad := bilinear_S_nz_quad hd hM₀ hL₀ (by omega : L₀ ≤ L_hi) hq hΛ_ge1
  have hlog_pow : (A_log * Λ_log) ^ E_div * Λ_log ≤ A_log ^ (2 * P_nat) * Λ_log ^ (2 * P_nat) := by
    rw [mul_pow]
    have hA : A_log ^ E_div ≤ A_log ^ (2 * P_nat) :=
      pow_le_pow_right₀ hA_ge1 (by dsimp [P_nat]; omega)
    have hL : Λ_log ^ E_div * Λ_log ≤ Λ_log ^ (2 * P_nat) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hΛ_ge1 (by dsimp [P_nat]; omega)
    calc A_log ^ E_div * Λ_log ^ E_div * Λ_log = A_log ^ E_div * (Λ_log ^ E_div * Λ_log) := by ring
      _ ≤ A_log ^ (2 * P_nat) * Λ_log ^ (2 * P_nat) :=
          mul_le_mul hA hL (by positivity) (by positivity)
  have hS_sq : S_nz ^ 2 ≤ ((2 : ℝ) ^ (d + 1) * (d.factorial : ℝ) ^ 2 * A_log ^ P_nat *
      Λ_log ^ P_nat * (M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d * B_rad) ^ 2 := by
    have hprod := hcs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hdiv_mom hlin_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      (sq_nonneg _))
    have h2pow : ((2 : ℝ) ^ (d - 1)) ^ 2 * 16 = ((2 : ℝ) ^ (d + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]
      congr 1; omega
    calc S_nz ^ 2
        ≤ ((2 : ℝ) ^ (d - 1)) ^ 2 * ((U : ℝ) * (A_log * Λ_log) ^ E_div *
            ((M₀ : ℝ) * (((U : ℝ) / (q : ℝ) + 1) * (3 * (M₀ : ℝ) + (q : ℝ) * Λ_log)))) := hprod
      _ = ((2 : ℝ) ^ (d - 1)) ^ 2 * (A_log * Λ_log) ^ E_div *
            ((U : ℝ) * (M₀ : ℝ) *
              (((U : ℝ) / (q : ℝ) + 1) * (3 * (M₀ : ℝ) + (q : ℝ) * Λ_log))) := by
          ring
      _ ≤ ((2 : ℝ) ^ (d - 1)) ^ 2 * (A_log * Λ_log) ^ E_div *
            (16 * (d.factorial : ℝ) ^ 4 * Λ_log * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 * B_rad ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = (((2 : ℝ) ^ (d - 1)) ^ 2 * 16) * (d.factorial : ℝ) ^ 4 *
            ((A_log * Λ_log) ^ E_div * Λ_log) * ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 * B_rad ^ 2 := by
          ring
      _ ≤ ((2 : ℝ) ^ (d + 1)) ^ 2 * (d.factorial : ℝ) ^ 4 *
            (A_log ^ (2 * P_nat) * Λ_log ^ (2 * P_nat)) *
            ((M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d) ^ 2 * B_rad ^ 2 := by
          rw [h2pow]; gcongr
      _ = ((2 : ℝ) ^ (d + 1) * (d.factorial : ℝ) ^ 2 * A_log ^ P_nat *
            Λ_log ^ P_nat * (M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d * B_rad) ^ 2 := by
          rw [show (2 * P_nat : ℕ) = P_nat * 2 by ring, pow_mul, pow_mul]; ring
  have hR_nn : 0 ≤ (2 : ℝ) ^ (d + 1) * (d.factorial : ℝ) ^ 2 * A_log ^ P_nat *
      Λ_log ^ P_nat * (M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d * B_rad := by positivity
  nlinarith

private lemma bilinear_energy_le {d M₁ M₀ L₁ L₀ L_hi q : ℕ} (hd : 2 ≤ d) (hM₀ : 1 ≤ M₀)
    (hL₀ : 1 ≤ L₀) (hL₁ : 1 ≤ L₁) (hLhi : L₁ + L₀ ≤ L_hi) (hq : 1 ≤ q)
    {P : ℝ[X]} (hP : P.natDegree ≤ d) {p : ℤ} (hcop : Nat.Coprime p.natAbs q)
    (hap : |P.coeff d - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let E_div : ℕ := 2 ^ (4 * d - 4)
    let P_nat : ℕ := E_div + 1
    let A_log : ℝ := max 1 (Real.log ((d.factorial ^ 2 : ℕ) : ℝ) + (2 * d : ℝ))
    let C_e : ℝ := (2 : ℝ) ^ (2 ^ (2 * d - 3) + 2 ^ (d - 1) + 2 * d) *
      ((d : ℝ) + (d.factorial : ℝ) ^ 2 * A_log ^ P_nat)
    let B_tot : ℝ := 1 / (L₀ : ℝ) + 1 / (M₀ : ℝ) +
      (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
      (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
      ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
        ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)
    let I := Ico (M₁ : ℤ) ((M₁ + M₀ : ℕ) : ℤ)
    let J := Ico (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ)
    (∑ m₁ ∈ I, ∑ m₂ ∈ I,
        ‖∑ r ∈ J, CircleMethod.stdExp
          (P.eval ((m₁ : ℝ) * (r : ℝ)) - P.eval ((m₂ : ℝ) * (r : ℝ)))‖ ^ 2) ^ (2 ^ (2 * d - 4)) ≤
      C_e * ((M₀ : ℝ) ^ 2 * (L₀ : ℝ) ^ 2) ^ (2 ^ (2 * d - 4)) *
        (1 + Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ)) ^ P_nat * B_tot := by
  intro E_div P_nat A_log C_e B_tot I J
  set Λ_log : ℝ := 1 + Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ)
  set H := Ioo (-(L₀ : ℤ)) L₀
  set A_all := Fintype.piFinset (fun _ : Fin (d - 1) ↦ H)
  set A_nz := Fintype.piFinset (fun _ : Fin (d - 1) ↦ H.erase 0)
  set S_hr := A_all.sigma (fun h ↦ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h)
  have hM₀p : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  have hL₀p : (0 : ℝ) < L₀ := Nat.cast_pos.mpr hL₀
  have hI_card : #I = M₀ := by dsimp [I]; rw [Int.card_Ico]; omega
  have hΛ_ge1 : 1 ≤ Λ_log := by
    dsimp [Λ_log]; linarith [Real.log_natCast_nonneg (M₀ + L_hi + q + 2)]
  have hΛP_ge1 : 1 ≤ Λ_log ^ P_nat := one_le_pow₀ hΛ_ge1
  have hstep1 := energy2D_to_m_sum hd I (L₁ := (L₁ : ℤ)) (L₂ := ((L₁ + L₀ : ℕ) : ℤ)) (L₀ := L₀)
    (by omega) (fun m r ↦ P.eval ((m : ℝ) * (r : ℝ)))
  rw [hI_card] at hstep1
  let G : (Σ _ : Fin (d - 1) → ℤ, ℤ) → ℝ := fun x ↦
    ‖∑ m ∈ I, CircleMethod.stdExp
      (TauCeti.fwdDiffList (List.ofFn x.1) (fun y : ℤ ↦ P.eval ((m : ℝ) * (y : ℝ))) x.2)‖ ^ 2
  have hstep1' : (∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ J, CircleMethod.stdExp
      (P.eval ((m₁ : ℝ) * (r : ℝ)) - P.eval ((m₂ : ℝ) * (r : ℝ)))‖ ^ 2) ^ (2 ^ (d - 2)) ≤
      (2 * (L₀ : ℝ)) ^ (2 ^ (d - 1) - d) * ((M₀ : ℝ) ^ 2) ^ (2 ^ (d - 2) - 1) *
        ∑ x ∈ S_hr, G x := by
    simpa [S_hr, Finset.sum_sigma, G, A_all, H, J] using hstep1
  have hcard_Shr : (#S_hr : ℝ) ≤ (2 : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ d := by
    have h1 : #S_hr = ∑ h ∈ A_all, #(CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h) :=
      Finset.card_sigma _ _
    have h2 : #S_hr ≤ #A_all * L₀ := by
      rw [h1]
      exact (Finset.sum_le_sum fun h _ ↦
        CircleMethod.card_weylInterval_le (N := L₀) (by omega) h).trans_eq (by simp)
    have hA : #A_all ≤ (2 * L₀) ^ (d - 1) := by
      dsimp [A_all]; rw [Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine Nat.pow_le_pow_left ?_ _
      dsimp [H]; rw [Int.card_Ioo]; omega
    have htot : #S_hr ≤ (2 * L₀) ^ (d - 1) * L₀ :=
      h2.trans (Nat.mul_le_mul_right L₀ hA)
    have hcast : (#S_hr : ℝ) ≤ ((2 * L₀) ^ (d - 1) * L₀ : ℕ) := by exact_mod_cast htot
    refine hcast.trans_eq ?_
    push_cast
    rw [mul_pow, mul_assoc, ← pow_succ, show d - 1 + 1 = d by omega]
  have hpowG : (∑ x ∈ S_hr, G x) ^ (2 ^ (d - 2)) ≤
      ((2 : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ d) ^ (2 ^ (d - 2) - 1) *
        ∑ x ∈ S_hr, G x ^ (2 ^ (d - 2)) := by
    have h1 := pow_two_pow_sum_le_local S_hr G (d - 2)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_Shr _)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hGpow : ∀ x : Σ _ : Fin (d - 1) → ℤ, ℤ,
      G x ^ (2 ^ (d - 2)) =
        ‖∑ m ∈ I, CircleMethod.stdExp
          (TauCeti.fwdDiffList (List.ofFn x.1) (fun y : ℤ ↦ P.eval ((m : ℝ) * (y : ℝ))) x.2)‖ ^
            (2 ^ (d - 1)) := fun x ↦ by
    dsimp [G]; rw [← pow_mul, ← pow_succ', show d - 2 + 1 = d - 1 by omega]
  have hsplit : ∑ x ∈ S_hr, G x ^ (2 ^ (d - 2)) =
      (∑ h ∈ A_all \ A_nz, ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
        G ⟨h, r⟩ ^ (2 ^ (d - 2))) +
      (∑ h ∈ A_nz, ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
        G ⟨h, r⟩ ^ (2 ^ (d - 2))) := by
    rw [Finset.sum_sigma, ← Finset.sum_sdiff (Fintype.piFinset_subset _ _ fun _ ↦ erase_subset 0 H :
      A_nz ⊆ A_all)]
  have hzero_h : (∑ h ∈ A_all \ A_nz,
      ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
        G ⟨h, r⟩ ^ (2 ^ (d - 2))) ≤
      ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (L₀ : ℝ) ^ (d - 1) * (M₀ : ℝ) ^ (2 ^ (d - 1)) := by
    have hterm : ∀ h ∈ A_all \ A_nz,
        (∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
          G ⟨h, r⟩ ^ (2 ^ (d - 2))) ≤ (L₀ : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) := by
      intro h _
      have hr_le : ∀ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
          G ⟨h, r⟩ ^ (2 ^ (d - 2)) ≤ (M₀ : ℝ) ^ (2 ^ (d - 1)) := fun r _ ↦ by
        rw [hGpow]
        have htriv : ‖∑ m ∈ I, CircleMethod.stdExp
            (TauCeti.fwdDiffList (List.ofFn h) (fun y : ℤ ↦ P.eval ((m : ℝ) * (y : ℝ))) r)‖ ≤
            (M₀ : ℝ) := by
          simpa [hI_card] using CircleMethod.norm_sum_stdExp_le_card I _
        exact pow_le_pow_left₀ (norm_nonneg _) htriv _
      refine (Finset.sum_le_sum hr_le).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (#(CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h) : ℝ) ≤ L₀ := by
        exact_mod_cast CircleMethod.card_weylInterval_le (N := L₀) (by omega) h
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcd : (#(A_all \ A_nz) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * (2 * (L₀ : ℝ)) ^ (d - 2) := by
      have h1 := card_pi_sdiff_Ioo_le (r := d - 1) (N := L₀) (by omega) hL₀
      rw [show d - 1 - 1 = d - 2 by omega] at h1
      have hcast : (#(A_all \ A_nz) : ℝ) ≤ (((d - 1) * (2 * L₀) ^ (d - 2) : ℕ) : ℝ) := by
        exact_mod_cast h1
      simpa using hcast
    calc (#(A_all \ A_nz) : ℝ) * ((L₀ : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)))
        ≤ (((d - 1 : ℕ) : ℝ) * (2 * (L₀ : ℝ)) ^ (d - 2)) *
            ((L₀ : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1))) :=
          mul_le_mul_of_nonneg_right hcd (by positivity)
      _ = ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * ((L₀ : ℝ) ^ (d - 2) * (L₀ : ℝ)) *
            (M₀ : ℝ) ^ (2 ^ (d - 1)) := by rw [mul_pow]; ring
      _ = ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (L₀ : ℝ) ^ (d - 1) *
            (M₀ : ℝ) ^ (2 ^ (d - 1)) := by
          rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  have hnz_h : (∑ h ∈ A_nz, ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
      G ⟨h, r⟩ ^ (2 ^ (d - 2))) ≤
      (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) *
        (((2 : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ d) *
          (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1)) +
          (2 : ℝ) ^ (d - 1) *
            ∑ h ∈ A_nz, ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
              ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
                Real.linearExpBound M₀
                  (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
                    (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * P.coeff d)) := by
    have hhr : ∀ h ∈ A_nz, ∀ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
        G ⟨h, r⟩ ^ (2 ^ (d - 2)) ≤
          (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) *
            (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1) +
              (2 : ℝ) ^ (d - 1) * ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
                Real.linearExpBound M₀
                  (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
                    (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * P.coeff d)) := by
      intro h _ r hr
      rw [hGpow]
      obtain ⟨Q, hQdeg, hQcoeff, hQeval⟩ := poly_fwdDiff_mul_eq hd P hP h r
      have hcongr : (∑ m ∈ I, CircleMethod.stdExp
          (TauCeti.fwdDiffList (List.ofFn h) (fun y : ℤ ↦ P.eval ((m : ℝ) * (y : ℝ))) r)) =
          ∑ m ∈ I, CircleMethod.stdExp (Q.eval (m : ℝ)) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [hQeval m]
      rw [hcongr]
      have hfold := CircleMethod.norm_sum_stdExp_pow_two_pow_le_folded (r := d - 1) (N := M₀)
        (a := (M₁ : ℤ)) (b := ((M₁ + M₀ : ℕ) : ℤ)) (by omega) hM₀ (by omega)
        (fun m : ℤ ↦ Q.eval (m : ℝ))
      rw [show 2 ^ (d - 1) - (d - 1) - 1 = 2 ^ (d - 1) - d by omega,
        show d - 1 - 1 = d - 2 by omega] at hfold
      refine hfold.trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)) _)
        (by positivity))
      obtain ⟨c₀, hc₀⟩ :=
        Q.exists_fwdDiffList_ofFn_eval_intCast_eq (by omega) hQdeg (fun i ↦ (k i : ℤ))
      have hlin_eq : (∑ m ∈ CircleMethod.weylInterval (M₁ : ℤ) ((M₁ + M₀ : ℕ) : ℤ)
            (fun i ↦ (k i : ℤ)),
          CircleMethod.stdExp (TauCeti.fwdDiffList (List.ofFn (fun i ↦ (k i : ℤ)))
            (fun j : ℤ ↦ Q.eval (j : ℝ)) m)) =
          ∑ m ∈ CircleMethod.weylInterval (M₁ : ℤ) ((M₁ + M₀ : ℕ) : ℤ) (fun i ↦ (k i : ℤ)),
            CircleMethod.stdExp
              (((d.factorial : ℝ) * (∏ i, ((k i : ℤ) : ℝ)) * Q.coeff d) * (m : ℝ) + c₀) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [hc₀ m]
      rw [hlin_eq]
      have hlin := CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound (N := M₀)
        ((CircleMethod.weylIntervalBounds_sub_le (M₁ : ℤ) ((M₁ + M₀ : ℕ) : ℤ)
          (fun i ↦ (k i : ℤ))).trans (by omega))
        ((d.factorial : ℝ) * (∏ i, ((k i : ℤ) : ℝ)) * Q.coeff d) c₀
      refine hlin.trans_eq ?_
      have hw_nn : 0 ≤ 2 * r + ∑ j, h j := by have := mem_weylInterval_bounds hr; omega
      set c_d : ℕ := d.factorial / 2
      have hprod_eq : (d.factorial : ℝ) * (∏ i, ((k i : ℤ) : ℝ)) * Q.coeff d =
          (((((d.factorial : ℤ) * (c_d : ℤ) * (∏ i, (k i : ℤ)) *
            (∏ j, h j) * (2 * r + ∑ j, h j)) : ℤ) : ℝ)) * P.coeff d := by
        rw [hQcoeff]; push_cast; ring
      rw [hprod_eq, linearExpBound_intCast_mul]
      congr 2
      have hnat : ((d.factorial : ℤ) * (c_d : ℤ) * (∏ i, (k i : ℤ)) *
          (∏ j, h j) * (2 * r + ∑ j, h j)).natAbs =
          d.factorial * c_d * (∏ i, k i) * (∏ j, (h j).natAbs) *
            (2 * r + ∑ j, h j).toNat := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_prod, Int.natAbs_prod]
        have hk_abs : ∏ i, (k i : ℤ).natAbs = ∏ i, k i :=
          Finset.prod_congr rfl fun i _ ↦ Int.natAbs_natCast (k i)
        have hw_abs : (2 * r + ∑ j, h j).natAbs = (2 * r + ∑ j, h j).toNat := by omega
        rw [hk_abs, hw_abs]
      rw [hnat]
    have hsum1 := Finset.sum_le_sum fun h hh ↦ Finset.sum_le_sum fun r hr ↦ hhr h hh r hr
    have hrhs : (∑ h ∈ A_nz, ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
        (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) *
          (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1) +
            (2 : ℝ) ^ (d - 1) * ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
              Real.linearExpBound M₀
                (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
                  (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * P.coeff d))) =
        (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) *
          ((∑ h ∈ A_nz, ∑ _r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
            ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1)) +
            (2 : ℝ) ^ (d - 1) *
              ∑ h ∈ A_nz, ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
                ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
                  Real.linearExpBound M₀
                    (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
                      (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * P.coeff d)) := by
      have h1 : ∀ h : Fin (d - 1) → ℤ,
          (∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
            (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) *
              (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1) +
                (2 : ℝ) ^ (d - 1) * ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
                  Real.linearExpBound M₀
                    (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
                      (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * P.coeff d))) =
          (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) *
            ((∑ _r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
              ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1)) +
              (2 : ℝ) ^ (d - 1) *
                ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
                  ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
                    Real.linearExpBound M₀
                      (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
                        (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * P.coeff d)) := fun h ↦ by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 2; rw [← Finset.mul_sum]
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 2; rw [← Finset.mul_sum]
    rw [hrhs] at hsum1
    refine hsum1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
    have hcard_nz : ∑ h ∈ A_nz, ∑ _r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
        ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1) ≤
        ((2 : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ d) *
          (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1)) := by
      have hsub : A_nz ⊆ A_all := Fintype.piFinset_subset _ _ fun _ ↦ erase_subset 0 H
      have h1 : (∑ h ∈ A_nz, ∑ _r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
          (1 : ℝ)) ≤ (#S_hr : ℝ) := by
        have hle : ∑ h ∈ A_nz, (#(CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h) : ℝ) ≤
            ∑ h ∈ A_all, (#(CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
        simpa [S_hr, Finset.card_sigma] using hle
      have h2 : ∑ h ∈ A_nz, ∑ _r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
          ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1) =
          (∑ h ∈ A_nz, ∑ _r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
            (1 : ℝ)) * (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1)) := by
        simp [Finset.sum_const, Finset.sum_mul]
      rw [h2]
      exact mul_le_mul_of_nonneg_right (h1.trans hcard_Shr) (by positivity)
    exact hcard_nz
  have hSnz := bilinear_S_nz_le hd hM₀ hL₀ hL₁ hLhi hq hcop hap
  have hGtot : ∑ x ∈ S_hr, G x ^ (2 ^ (d - 2)) ≤
      (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * ((d : ℝ) + (d.factorial : ℝ) ^ 2 * A_log ^ P_nat) *
        (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d * Λ_log ^ P_nat * B_tot := by
    have hd_le_2 : d ≤ 2 ^ (d - 1) := by have := Nat.lt_two_pow_self (n := d - 1); omega
    have hM_comb : (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) * (M₀ : ℝ) ^ d =
        (2 : ℝ) ^ (2 ^ (d - 1) - d) * (M₀ : ℝ) ^ (2 ^ (d - 1)) := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hd_le_2]
    have hM_comb1 : (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) * (M₀ : ℝ) ^ (d - 1) =
        (2 : ℝ) ^ (2 ^ (d - 1) - d) * (M₀ : ℝ) ^ (2 ^ (d - 1)) * (1 / (M₀ : ℝ)) := by
      rw [show (M₀ : ℝ) ^ (d - 1) = (M₀ : ℝ) ^ d * (1 / (M₀ : ℝ)) by
        rw [show (M₀ : ℝ) ^ d = (M₀ : ℝ) ^ (d - 1) * (M₀ : ℝ) by
          rw [← pow_succ, show d - 1 + 1 = d by omega]]
        field_simp]
      rw [← mul_assoc, hM_comb]
    have hL_comb1 : (L₀ : ℝ) ^ (d - 1) = (L₀ : ℝ) ^ d * (1 / (L₀ : ℝ)) := by
      rw [show (L₀ : ℝ) ^ d = (L₀ : ℝ) ^ (d - 1) * (L₀ : ℝ) by
        rw [← pow_succ, show d - 1 + 1 = d by omega]]
      field_simp
    have h2_1 : (2 : ℝ) ^ (d - 2) ≤ (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have h2_2 : (2 : ℝ) ^ (2 ^ (d - 1) - d) * (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 2) ≤
        (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) := by
      rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
    have h2_3 : (2 : ℝ) ^ (2 ^ (d - 1) - d) * (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d + 1) ≤
        (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) := by
      rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
    have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have hB1 : 1 / (L₀ : ℝ) + 1 / (M₀ : ℝ) ≤ B_tot := by
      dsimp [B_tot]; linarith [show 0 ≤ (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
        (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
        ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
          ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2) by positivity]
    have hB2 : (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
        (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
        ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
          ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2) ≤ B_tot := by
      dsimp [B_tot]; linarith [show 0 ≤ 1 / (L₀ : ℝ) + 1 / (M₀ : ℝ) by positivity]
    have ht1 : ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (L₀ : ℝ) ^ (d - 1) *
        (M₀ : ℝ) ^ (2 ^ (d - 1)) ≤
        (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d *
          Λ_log ^ P_nat * (1 / (L₀ : ℝ)) := by
      rw [hL_comb1]
      calc ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * ((L₀ : ℝ) ^ d * (1 / (L₀ : ℝ))) *
            (M₀ : ℝ) ^ (2 ^ (d - 1))
          = (2 : ℝ) ^ (d - 2) * ((d - 1 : ℕ) : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d *
              1 * (1 / (L₀ : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d *
              Λ_log ^ P_nat * (1 / (L₀ : ℝ)) := by gcongr
    have ht2 : (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) *
        (((2 : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ d) *
          (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1))) ≤
        (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d *
          Λ_log ^ P_nat * (1 / (M₀ : ℝ)) := by
      calc (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) *
            (((2 : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ d) *
              (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1)))
          = ((2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) * (M₀ : ℝ) ^ (d - 1)) *
              ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 2)) * ((d - 1 : ℕ) : ℝ) * (L₀ : ℝ) ^ d := by ring
        _ = ((2 : ℝ) ^ (2 ^ (d - 1) - d) * (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 2)) *
              ((d - 1 : ℕ) : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d * 1 * (1 / (M₀ : ℝ)) := by
            rw [hM_comb1]; ring
        _ ≤ (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d *
              Λ_log ^ P_nat * (1 / (M₀ : ℝ)) := by gcongr
    have ht3 : (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) * ((2 : ℝ) ^ (d - 1) *
        ∑ h ∈ A_nz, ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
          ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
            Real.linearExpBound M₀
              (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
                (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * P.coeff d)) ≤
        (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * ((d.factorial : ℝ) ^ 2 * A_log ^ P_nat) *
          (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d * Λ_log ^ P_nat * B_tot := by
      calc (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) * ((2 : ℝ) ^ (d - 1) * _)
          ≤ (2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) * ((2 : ℝ) ^ (d - 1) *
              ((2 : ℝ) ^ (d + 1) * (d.factorial : ℝ) ^ 2 * A_log ^ P_nat * Λ_log ^ P_nat *
                (M₀ : ℝ) ^ d * (L₀ : ℝ) ^ d *
                ((L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
                  (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
                  ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
                    ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)))) := by gcongr
        _ = ((2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d) * (M₀ : ℝ) ^ d) *
              ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d + 1)) *
              ((d.factorial : ℝ) ^ 2 * A_log ^ P_nat) * (L₀ : ℝ) ^ d * Λ_log ^ P_nat *
              ((L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
                (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
                ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
                  ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)) := by ring
        _ = ((2 : ℝ) ^ (2 ^ (d - 1) - d) * (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d + 1)) *
              ((d.factorial : ℝ) ^ 2 * A_log ^ P_nat) * (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d *
              Λ_log ^ P_nat *
              ((L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
                (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
                ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
                  ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)) := by rw [hM_comb]; ring
        _ ≤ (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * ((d.factorial : ℝ) ^ 2 * A_log ^ P_nat) *
              (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d * Λ_log ^ P_nat * B_tot := by gcongr
    rw [hsplit]
    have hmul_dist := mul_add ((2 * (M₀ : ℝ)) ^ (2 ^ (d - 1) - d))
      (((2 : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ d) *
        (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (M₀ : ℝ) ^ (d - 1)))
      ((2 : ℝ) ^ (d - 1) *
        ∑ h ∈ A_nz, ∑ r ∈ CircleMethod.weylInterval (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ) h,
          ∑ k ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 M₀),
            Real.linearExpBound M₀
              (((d.factorial * (d.factorial / 2) * (∏ i, k i) * (∏ j, (h j).natAbs) *
                (2 * r + ∑ j, h j).toNat : ℕ) : ℝ) * P.coeff d))
    have hsum12 : (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) *
        (L₀ : ℝ) ^ d * Λ_log ^ P_nat * (1 / (L₀ : ℝ)) +
        (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) *
          (L₀ : ℝ) ^ d * Λ_log ^ P_nat * (1 / (M₀ : ℝ)) ≤
        (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) *
          (L₀ : ℝ) ^ d * Λ_log ^ P_nat * B_tot := by
      have hfac : (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) *
          (L₀ : ℝ) ^ d * Λ_log ^ P_nat * (1 / (L₀ : ℝ)) +
          (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) *
            (L₀ : ℝ) ^ d * Λ_log ^ P_nat * (1 / (M₀ : ℝ)) =
          (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * (d : ℝ) * (M₀ : ℝ) ^ (2 ^ (d - 1)) *
            (L₀ : ℝ) ^ d * Λ_log ^ P_nat * (1 / (L₀ : ℝ) + 1 / (M₀ : ℝ)) := by ring
      rw [hfac]; gcongr
    linarith
  have hE_pow : (∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ J, CircleMethod.stdExp
      (P.eval ((m₁ : ℝ) * (r : ℝ)) - P.eval ((m₂ : ℝ) * (r : ℝ)))‖ ^ 2) ^ (2 ^ (2 * d - 4)) ≤
      ((2 * (L₀ : ℝ)) ^ (2 ^ (d - 1) - d) * ((M₀ : ℝ) ^ 2) ^ (2 ^ (d - 2) - 1)) ^ (2 ^ (d - 2)) *
        ((2 : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ d) ^ (2 ^ (d - 2) - 1) *
        ∑ x ∈ S_hr, G x ^ (2 ^ (d - 2)) := by
    have hnn : 0 ≤ ∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ J, CircleMethod.stdExp
        (P.eval ((m₁ : ℝ) * (r : ℝ)) - P.eval ((m₂ : ℝ) * (r : ℝ)))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 := pow_le_pow_left₀ (pow_nonneg hnn _) hstep1' (2 ^ (d - 2))
    have hexp_E : 2 ^ (d - 2) * 2 ^ (d - 2) = 2 ^ (2 * d - 4) := by
      rw [← pow_add, show (d - 2) + (d - 2) = 2 * d - 4 by omega]
    rw [← pow_mul, hexp_E, mul_pow] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hpowG (by positivity)).trans_eq (by ring))
  refine hE_pow.trans ((mul_le_mul_of_nonneg_left hGtot (by positivity)).trans ?_)
  have hd_le_2 : d ≤ 2 ^ (d - 1) := by have := Nat.lt_two_pow_self (n := d - 1); omega
  have h2d2_pos : 1 ≤ 2 ^ (d - 2) := Nat.one_le_two_pow
  have h2d1_eq : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
    rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
  have h2d3_eq : 2 ^ (2 * d - 3) = 2 * 2 ^ (2 * d - 4) := by
    rw [← pow_succ', show 2 * d - 4 + 1 = 2 * d - 3 by omega]
  have h2d4_eq : 2 ^ (2 * d - 4) = 2 ^ (d - 2) * 2 ^ (d - 2) := by
    rw [← pow_add, show (d - 2) + (d - 2) = 2 * d - 4 by omega]
  have hexpM : 2 * (2 ^ (d - 2) - 1) * 2 ^ (d - 2) + 2 ^ (d - 1) = 2 * 2 ^ (2 * d - 4) := by
    rw [h2d1_eq, h2d4_eq]
    zify [h2d2_pos]; ring
  have hexpL : (2 ^ (d - 1) - d) * 2 ^ (d - 2) + d * (2 ^ (d - 2) - 1) + d =
      2 * 2 ^ (2 * d - 4) := by
    rw [h2d4_eq]
    zify [hd_le_2, h2d2_pos]
    have h2d1Z : (2 ^ (d - 1) : ℤ) = 2 * (2 ^ (d - 2) : ℤ) := by exact_mod_cast h2d1_eq
    rw [h2d1Z]; ring
  have hexp2 : (2 ^ (d - 1) - d) * 2 ^ (d - 2) + (d - 1) * (2 ^ (d - 2) - 1) ≤
      2 ^ (2 * d - 3) := by
    rw [h2d3_eq]
    have h1 : (2 ^ (d - 1) - d) * 2 ^ (d - 2) + (d - 1) * (2 ^ (d - 2) - 1) ≤
        (2 ^ (d - 1) - d) * 2 ^ (d - 2) + d * (2 ^ (d - 2) - 1) + d := by
      have : (d - 1) * (2 ^ (d - 2) - 1) ≤ d * (2 ^ (d - 2) - 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le d 1)
      omega
    omega
  have h2bound : (2 : ℝ) ^ ((2 ^ (d - 1) - d) * 2 ^ (d - 2) + (d - 1) * (2 ^ (d - 2) - 1)) ≤
      (2 : ℝ) ^ (2 ^ (2 * d - 3)) := pow_le_pow_right₀ one_le_two hexp2
  have hrew : ((2 * (L₀ : ℝ)) ^ (2 ^ (d - 1) - d) * ((M₀ : ℝ) ^ 2) ^ (2 ^ (d - 2) - 1)) ^
        (2 ^ (d - 2)) *
      ((2 : ℝ) ^ (d - 1) * (L₀ : ℝ) ^ d) ^ (2 ^ (d - 2) - 1) *
      ((2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * ((d : ℝ) + (d.factorial : ℝ) ^ 2 * A_log ^ P_nat) *
        (M₀ : ℝ) ^ (2 ^ (d - 1)) * (L₀ : ℝ) ^ d * Λ_log ^ P_nat * B_tot) =
      (2 : ℝ) ^ ((2 ^ (d - 1) - d) * 2 ^ (d - 2) + (d - 1) * (2 ^ (d - 2) - 1)) *
        (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) * ((d : ℝ) + (d.factorial : ℝ) ^ 2 * A_log ^ P_nat) *
        ((M₀ : ℝ) ^ 2 * (L₀ : ℝ) ^ 2) ^ (2 ^ (2 * d - 4)) * Λ_log ^ P_nat * B_tot := by
    simp only [mul_pow, ← pow_mul]
    rw [show (M₀ : ℝ) ^ (2 * 2 ^ (2 * d - 4)) =
          (M₀ : ℝ) ^ (2 * (2 ^ (d - 2) - 1) * 2 ^ (d - 2) + 2 ^ (d - 1)) by rw [hexpM],
      show (L₀ : ℝ) ^ (2 * 2 ^ (2 * d - 4)) =
          (L₀ : ℝ) ^ ((2 ^ (d - 1) - d) * 2 ^ (d - 2) + d * (2 ^ (d - 2) - 1) + d) by rw [hexpL]]
    simp only [pow_add]
    ring
  rw [hrew]
  have hCeq : (2 : ℝ) ^ (2 ^ (2 * d - 3)) * (2 : ℝ) ^ (2 ^ (d - 1) + 2 * d) *
      ((d : ℝ) + (d.factorial : ℝ) ^ 2 * A_log ^ P_nat) = C_e := by
    dsimp [C_e]; rw [← pow_add, ← add_assoc]
  rw [← hCeq]
  gcongr

/-- **Zero-$N^\varepsilon$-loss bilinear rectangle polynomial exponential sum bound**:
for every degree $d \ge 2$, there exist constants $C, K > 0$ depending only on $d$ such that for
any rectangle `Ico M₁ (M₁ + M₀) × Ico L₁ (L₁ + L₀)` with `1 ≤ M₀, L₀, L₁` and `L₁ + L₀ ≤ L_hi`,
any complex weights `a, b : ℕ → ℂ`, any real polynomial `P` of degree `≤ d`, and any coprime
approximation `|P.coeff d - p / q| ≤ 1 / q^2` (`1 ≤ q`), the bilinear sum
`∑ m ∈ Ico M₁ (M₁ + M₀), a m * ∑ r ∈ Ico L₁ (L₁ + L₀), b r * e(P(mr))` is bounded by
`C * ‖a‖₂ * ‖b‖₂ * (M₀ * L₀)^(1/2) * (1 + log(M₀ + L_hi + q + 2))^K * B^(1 / 2^(2d - 2))`. -/
theorem exists_bilinear_rect_poly_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ (C K : ℝ), 0 < C ∧ 0 < K ∧
      ∀ (M₁ M₀ L₁ L₀ L_hi : ℕ), 1 ≤ M₀ → 1 ≤ L₀ → 1 ≤ L₁ → L₁ + L₀ ≤ L_hi →
        ∀ (a b : ℕ → ℂ) (P : ℝ[X]), P.natDegree ≤ d →
          ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
            |P.coeff d - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
            ‖∑ m ∈ Ico M₁ (M₁ + M₀), a m *
                ∑ r ∈ Ico L₁ (L₁ + L₀), b r *
                  CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
              C * (∑ m ∈ Ico M₁ (M₁ + M₀), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
                (∑ r ∈ Ico L₁ (L₁ + L₀), ‖b r‖ ^ 2) ^ (1 / 2 : ℝ) *
                ((M₀ : ℝ) * (L₀ : ℝ)) ^ (1 / 2 : ℝ) *
                (1 + Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ)) ^ K *
                (1 / (L₀ : ℝ) + 1 / (M₀ : ℝ) +
                  (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
                  (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
                  ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
                    ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)) ^ (1 / (2 : ℝ) ^ (2 * d - 2)) := by
  set E_div : ℕ := 2 ^ (4 * d - 4)
  set P_nat : ℕ := E_div + 1
  set A_log : ℝ := max 1 (Real.log ((d.factorial ^ 2 : ℕ) : ℝ) + (2 * d : ℝ))
  set C_e : ℝ := (2 : ℝ) ^ (2 ^ (2 * d - 3) + 2 ^ (d - 1) + 2 * d) *
    ((d : ℝ) + (d.factorial : ℝ) ^ 2 * A_log ^ P_nat)
  set δ : ℝ := 1 / (2 : ℝ) ^ (2 * d - 2)
  have hC_e_pos : 0 < C_e := by
    have hd_pos : (0 : ℝ) < d := by positivity
    have hA_pos : 0 < A_log := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp [C_e]; positivity
  have hP_pos : (0 : ℝ) < (P_nat : ℝ) := by positivity
  refine ⟨C_e ^ δ, (P_nat : ℝ), Real.rpow_pos_of_pos hC_e_pos _, hP_pos,
    fun M₁ M₀ L₁ L₀ L_hi hM₀ hL₀ hL₁ hLhi a b P hP p q hq hcop hap ↦ ?_⟩
  set I_nat := Ico M₁ (M₁ + M₀)
  set J_nat := Ico L₁ (L₁ + L₀)
  set I := Ico (M₁ : ℤ) ((M₁ + M₀ : ℕ) : ℤ)
  set J := Ico (L₁ : ℤ) ((L₁ + L₀ : ℕ) : ℤ)
  set T : ℂ := ∑ m ∈ I_nat, a m * ∑ r ∈ J_nat, b r *
    CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))
  set A2 : ℝ := ∑ m ∈ I_nat, ‖a m‖ ^ 2
  set B2 : ℝ := ∑ r ∈ J_nat, ‖b r‖ ^ 2
  set E : ℝ := ∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ J, CircleMethod.stdExp
    (P.eval ((m₁ : ℝ) * (r : ℝ)) - P.eval ((m₂ : ℝ) * (r : ℝ)))‖ ^ 2
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT_fourth : ‖T‖ ^ 4 ≤ A2 ^ 2 * B2 ^ 2 * E := by
    have hcs1 : ‖T‖ ^ 2 ≤ A2 * ∑ m ∈ I_nat,
        ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2 := by
      have htri : ‖T‖ ≤ ∑ m ∈ I_nat, ‖a m‖ *
          ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun m _ ↦ norm_mul _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq I_nat (fun m ↦ ‖a m‖)
          (fun m ↦ ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖))
    have hswap : (∑ m ∈ I_nat,
        ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2) ≤
        B2 * E ^ (1 / 2 : ℝ) := by
      have hexp : (((∑ m ∈ I_nat,
          ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2 : ℝ) : ℂ)) =
          ∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat, b r₁ * star (b r₂) *
            ∑ m ∈ I_nat, CircleMethod.stdExp
              (P.eval ((m : ℝ) * (r₁ : ℝ)) - P.eval ((m : ℝ) * (r₂ : ℝ))) := by
        simp only [Complex.ofReal_sum]
        have hsq : ∀ m ∈ I_nat,
            ((‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
              ∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat, b r₁ * star (b r₂) *
                CircleMethod.stdExp
                  (P.eval ((m : ℝ) * (r₁ : ℝ)) - P.eval ((m : ℝ) * (r₂ : ℝ))) := by
          intro m _
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          change (∑ r₁ ∈ J_nat, b r₁ * CircleMethod.stdExp (P.eval ((m : ℝ) * (r₁ : ℝ)))) *
              star (∑ r₂ ∈ J_nat, b r₂ * CircleMethod.stdExp (P.eval ((m : ℝ) * (r₂ : ℝ)))) = _
          rw [star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
          rw [star_mul', CircleMethod.star_stdExp, sub_eq_add_neg, CircleMethod.stdExp_add]; ring
        rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ ↦ by rw [Finset.mul_sum]
      have hre_le : (∑ m ∈ I_nat,
          ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2) ≤
          ∑ p ∈ J_nat ×ˢ J_nat, (‖b p.1‖ * ‖b p.2‖) *
            ‖∑ m ∈ I_nat, CircleMethod.stdExp
              (P.eval ((m : ℝ) * (p.1 : ℝ)) - P.eval ((m : ℝ) * (p.2 : ℝ)))‖ := by
        have hnn_lhs : 0 ≤ ∑ m ∈ I_nat,
            ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hnorm_eq : ‖(((∑ m ∈ I_nat,
            ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2 : ℝ) : ℂ))‖ =
            ∑ m ∈ I_nat,
              ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn_lhs]
        rw [← hnorm_eq, hexp, ← Finset.sum_product']
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star]
      have hE_eq : ∑ p ∈ J_nat ×ˢ J_nat,
          ‖∑ m ∈ I_nat, CircleMethod.stdExp
            (P.eval ((m : ℝ) * (p.1 : ℝ)) - P.eval ((m : ℝ) * (p.2 : ℝ)))‖ ^ 2 = E := by
        suffices hC : (((∑ p ∈ J_nat ×ˢ J_nat,
            ‖∑ m ∈ I_nat, CircleMethod.stdExp
              (P.eval ((m : ℝ) * (p.1 : ℝ)) - P.eval ((m : ℝ) * (p.2 : ℝ)))‖ ^ 2 : ℝ) : ℂ)) =
            ((E : ℝ) : ℂ) from Complex.ofReal_injective hC
        have hbij_I : ∀ (f : ℤ → ℂ), ∑ m ∈ I, f m = ∑ m ∈ I_nat, f (m : ℤ) := fun f ↦
          Finset.sum_bij' (fun m _ ↦ m.toNat) (fun m _ ↦ (m : ℤ))
            (fun m hm ↦ by dsimp [I, I_nat] at hm ⊢; rw [mem_Ico] at hm ⊢; omega)
            (fun m hm ↦ by dsimp [I, I_nat] at hm ⊢; rw [mem_Ico] at hm ⊢; omega)
            (fun m hm ↦ by dsimp [I] at hm; rw [mem_Ico] at hm; omega)
            (fun _ _ ↦ rfl) (fun m hm ↦ by
              dsimp [I] at hm; rw [mem_Ico] at hm
              congr 1; omega)
        have hbij_J : ∀ (f : ℤ → ℂ), ∑ r ∈ J, f r = ∑ r ∈ J_nat, f (r : ℤ) := fun f ↦
          Finset.sum_bij' (fun r _ ↦ r.toNat) (fun r _ ↦ (r : ℤ))
            (fun r hr ↦ by dsimp [J, J_nat] at hr ⊢; rw [mem_Ico] at hr ⊢; omega)
            (fun r hr ↦ by dsimp [J, J_nat] at hr ⊢; rw [mem_Ico] at hr ⊢; omega)
            (fun r hr ↦ by dsimp [J] at hr; rw [mem_Ico] at hr; omega)
            (fun _ _ ↦ rfl) (fun r hr ↦ by
              dsimp [J] at hr; rw [mem_Ico] at hr
              congr 1; omega)
        rw [Finset.sum_product]
        have hL : (((∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat,
            ‖∑ m ∈ I_nat, CircleMethod.stdExp
              (P.eval ((m : ℝ) * (r₁ : ℝ)) - P.eval ((m : ℝ) * (r₂ : ℝ)))‖ ^ 2 : ℝ) : ℂ)) =
            ∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat, ∑ m₁ ∈ I_nat, ∑ m₂ ∈ I_nat,
              CircleMethod.stdExp
                (P.eval ((m₁ : ℝ) * (r₁ : ℝ)) - P.eval ((m₁ : ℝ) * (r₂ : ℝ)) -
                  P.eval ((m₂ : ℝ) * (r₁ : ℝ)) + P.eval ((m₂ : ℝ) * (r₂ : ℝ))) := by
          simp only [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          change (∑ m₁ ∈ I_nat, CircleMethod.stdExp
              (P.eval ((m₁ : ℝ) * (r₁ : ℝ)) - P.eval ((m₁ : ℝ) * (r₂ : ℝ)))) *
            star (∑ m₂ ∈ I_nat, CircleMethod.stdExp
              (P.eval ((m₂ : ℝ) * (r₁ : ℝ)) - P.eval ((m₂ : ℝ) * (r₂ : ℝ)))) = _
          rw [star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
          rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; congr 1; ring
        have hR : ((E : ℝ) : ℂ) =
            ∑ m₁ ∈ I_nat, ∑ m₂ ∈ I_nat, ∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat,
              CircleMethod.stdExp
                (P.eval ((m₁ : ℝ) * (r₁ : ℝ)) - P.eval ((m₁ : ℝ) * (r₂ : ℝ)) -
                  P.eval ((m₂ : ℝ) * (r₁ : ℝ)) + P.eval ((m₂ : ℝ) * (r₂ : ℝ))) := by
          dsimp [E]; simp only [Complex.ofReal_sum]
          rw [hbij_I]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          rw [hbij_I]
          refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hbij_J]
          change (∑ r₁ ∈ J_nat, CircleMethod.stdExp
              (P.eval ((((m₁ : ℤ) : ℝ)) * (((r₁ : ℤ) : ℝ))) -
                P.eval ((((m₂ : ℤ) : ℝ)) * (((r₁ : ℤ) : ℝ))))) *
            star (∑ r₂ ∈ J_nat, CircleMethod.stdExp
              (P.eval ((((m₁ : ℤ) : ℝ)) * (((r₂ : ℤ) : ℝ))) -
                P.eval ((((m₂ : ℤ) : ℝ)) * (((r₂ : ℤ) : ℝ))))) = _
          rw [star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
          rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; congr 1
          push_cast; ring
        rw [hL, hR]
        let g : ℕ → ℕ → ℕ → ℕ → ℂ := fun m₁ m₂ r₁ r₂ ↦
          CircleMethod.stdExp
            (P.eval ((m₁ : ℝ) * (r₁ : ℝ)) - P.eval ((m₁ : ℝ) * (r₂ : ℝ)) -
              P.eval ((m₂ : ℝ) * (r₁ : ℝ)) + P.eval ((m₂ : ℝ) * (r₂ : ℝ)))
        change ∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat, ∑ m₁ ∈ I_nat, ∑ m₂ ∈ I_nat, g m₁ m₂ r₁ r₂ =
          ∑ m₁ ∈ I_nat, ∑ m₂ ∈ I_nat, ∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat, g m₁ m₂ r₁ r₂
        calc ∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat, ∑ m₁ ∈ I_nat, ∑ m₂ ∈ I_nat, g m₁ m₂ r₁ r₂
            = ∑ r₁ ∈ J_nat, ∑ m₁ ∈ I_nat, ∑ r₂ ∈ J_nat, ∑ m₂ ∈ I_nat, g m₁ m₂ r₁ r₂ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ m₁ ∈ I_nat, ∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat, ∑ m₂ ∈ I_nat, g m₁ m₂ r₁ r₂ :=
              Finset.sum_comm
          _ = ∑ m₁ ∈ I_nat, ∑ r₁ ∈ J_nat, ∑ m₂ ∈ I_nat, ∑ r₂ ∈ J_nat, g m₁ m₂ r₁ r₂ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ m₁ ∈ I_nat, ∑ m₂ ∈ I_nat, ∑ r₁ ∈ J_nat, ∑ r₂ ∈ J_nat, g m₁ m₂ r₁ r₂ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (J_nat ×ˢ J_nat)
        (fun p ↦ ‖b p.1‖ * ‖b p.2‖)
        (fun p ↦ ‖∑ m ∈ I_nat, CircleMethod.stdExp
          (P.eval ((m : ℝ) * (p.1 : ℝ)) - P.eval ((m : ℝ) * (p.2 : ℝ)))‖)
      have hB2_sq : ∑ p ∈ J_nat ×ˢ J_nat, (‖b p.1‖ * ‖b p.2‖) ^ 2 = B2 ^ 2 := by
        rw [Finset.sum_product]
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp [B2]; ring
      rw [hB2_sq, hE_eq] at hcs2
      have hnn1 : 0 ≤ ∑ m ∈ I_nat,
          ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq : (∑ m ∈ I_nat,
          ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2) ^ 2 ≤
          (B2 * E ^ (1 / 2 : ℝ)) ^ 2 := by
        have hE_half : (E ^ (1 / 2 : ℝ)) ^ 2 = E := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hE_nn]; norm_num
        calc (∑ m ∈ I_nat,
              ‖∑ r ∈ J_nat, b r * CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ^ 2) ^ 2
            ≤ (∑ p ∈ J_nat ×ˢ J_nat, (‖b p.1‖ * ‖b p.2‖) *
                ‖∑ m ∈ I_nat, CircleMethod.stdExp
                  (P.eval ((m : ℝ) * (p.1 : ℝ)) - P.eval ((m : ℝ) * (p.2 : ℝ)))‖) ^ 2 :=
              pow_le_pow_left₀ hnn1 hre_le 2
          _ ≤ B2 ^ 2 * E := hcs2
          _ = (B2 * E ^ (1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hE_half]
      have hnn2 : 0 ≤ B2 * E ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    have h2 := hcs1.trans (mul_le_mul_of_nonneg_left hswap hA2_nn)
    have hE_half : (E ^ (1 / 2 : ℝ)) ^ 2 = E := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hE_nn]; norm_num
    calc ‖T‖ ^ 4 = (‖T‖ ^ 2) ^ 2 := by ring
      _ ≤ (A2 * (B2 * E ^ (1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ = A2 ^ 2 * B2 ^ 2 * E := by rw [mul_pow, mul_pow, hE_half]; ring
  have hE_pow := bilinear_energy_le (M₁ := M₁) hd hM₀ hL₀ hL₁ hLhi hq hP hcop hap
  set B_tot : ℝ := 1 / (L₀ : ℝ) + 1 / (M₀ : ℝ) +
    (L_hi : ℝ) / (L₀ : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
    (L_hi : ℝ) / (L₀ : ℝ) / (M₀ : ℝ) ^ (1 / 2 : ℝ) +
    ((L_hi : ℝ) / (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
      ((M₀ : ℝ) * (L₀ : ℝ)) ^ ((d : ℝ) / 2)
  set Λ_log : ℝ := 1 + Real.log ((M₀ + L_hi + q + 2 : ℕ) : ℝ)
  have hT_big : ‖T‖ ^ (2 ^ (2 * d - 2)) ≤
      (A2 ^ 2 * B2 ^ 2) ^ (2 ^ (2 * d - 4)) *
        (C_e * ((M₀ : ℝ) ^ 2 * (L₀ : ℝ) ^ 2) ^ (2 ^ (2 * d - 4)) * Λ_log ^ P_nat * B_tot) := by
    have h1 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 4) hT_fourth (2 ^ (2 * d - 4))
    have hexp : 4 * 2 ^ (2 * d - 4) = 2 ^ (2 * d - 2) := by
      calc 4 * 2 ^ (2 * d - 4) = 2 ^ 2 * 2 ^ (2 * d - 4) := rfl
        _ = 2 ^ (2 + (2 * d - 4)) := (pow_add _ _ _).symm
        _ = 2 ^ (2 * d - 2) := by congr 1; omega
    rw [← pow_mul, hexp, mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hE_pow (by positivity))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le1 : δ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hroot := Real.rpow_le_rpow (by positivity) hT_big hδ_pos.le
  have hKδ : ((2 ^ (2 * d - 2) : ℕ) : ℝ) * δ = 1 := by
    dsimp [δ]; push_cast; exact mul_one_div_cancel (by positivity)
  have hhalf_δ : (2 : ℝ) * (2 : ℝ) ^ (2 * d - 4) * δ = 1 / 2 := by
    dsimp [δ]
    have h4 : (2 : ℝ) ^ (2 * d - 2) = 4 * (2 : ℝ) ^ (2 * d - 4) := by
      calc (2 : ℝ) ^ (2 * d - 2) = (2 : ℝ) ^ (2 + (2 * d - 4)) := by congr 1; omega
        _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * d - 4) := pow_add _ _ _
        _ = 4 * (2 : ℝ) ^ (2 * d - 4) := by norm_num
    rw [h4]; field_simp; ring
  have hΛ_ge1 : 1 ≤ Λ_log := by
    dsimp [Λ_log]; linarith [Real.log_natCast_nonneg (M₀ + L_hi + q + 2)]
  have hL_root : (Λ_log ^ P_nat) ^ δ ≤ Λ_log ^ (P_nat : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hΛ_ge1 (by nlinarith)
  have hA2_pow : ((A2 ^ 2) ^ (2 ^ (2 * d - 4))) ^ δ = A2 ^ (1 / 2 : ℝ) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hA2_nn]
    congr 1; push_cast; exact hhalf_δ
  have hB2_pow : ((B2 ^ 2) ^ (2 ^ (2 * d - 4))) ^ δ = B2 ^ (1 / 2 : ℝ) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hB2_nn]
    congr 1; push_cast; exact hhalf_δ
  have hML_pow : (((M₀ : ℝ) ^ 2 * (L₀ : ℝ) ^ 2) ^ (2 ^ (2 * d - 4))) ^ δ =
      ((M₀ : ℝ) * (L₀ : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← mul_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; exact hhalf_δ
  rw [← Real.rpow_natCast ‖T‖, ← Real.rpow_mul (norm_nonneg _), hKδ, Real.rpow_one,
    mul_pow (A2 ^ 2) (B2 ^ 2),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    hA2_pow, hB2_pow, hML_pow] at hroot
  calc ‖T‖ ≤ A2 ^ (1 / 2 : ℝ) * B2 ^ (1 / 2 : ℝ) *
          (C_e ^ δ * ((M₀ : ℝ) * (L₀ : ℝ)) ^ (1 / 2 : ℝ) * (Λ_log ^ P_nat) ^ δ * B_tot ^ δ) := hroot
    _ = C_e ^ δ * A2 ^ (1 / 2 : ℝ) * B2 ^ (1 / 2 : ℝ) * ((M₀ : ℝ) * (L₀ : ℝ)) ^ (1 / 2 : ℝ) *
          (Λ_log ^ P_nat) ^ δ * B_tot ^ δ := by ring
    _ ≤ C_e ^ δ * A2 ^ (1 / 2 : ℝ) * B2 ^ (1 / 2 : ℝ) * ((M₀ : ℝ) * (L₀ : ℝ)) ^ (1 / 2 : ℝ) *
          Λ_log ^ (P_nat : ℝ) * B_tot ^ δ := by gcongr

end BilinearRectBound

end MeasureTheory.WeylPrimeArcs
