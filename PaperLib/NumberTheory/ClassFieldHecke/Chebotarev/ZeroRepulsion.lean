/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HigherLogDeriv

/-!
# Deuring–Heilbronn zero repulsion for Dedekind zeta functions

Using the Fejér kernel inequality and local zero counts from `ZeroFree` together with the rotated
higher-derivative positivity and Hadamard identity from `HigherLogDeriv`, this module proves an
unconditional, completely explicit Deuring–Heilbronn zero-repulsion theorem for `ζ_K = heckeL 1`:

* `tsum_tail_zero_pow_le`: tail bound for zeros outside `‖1 + i u - ρ‖ ≤ 100 * r`.
* `deuringHeilbronn_heckeL_one`: if `β₁ : ℝ` is a real zero of `entireHeckeL 1` and
  `ρ₀ ∉ {(β₁ : ℂ), ((1 - β₁ : ℝ) : ℂ)}` is any other zero, then
  `(1 / 60000000) * log ((1 / 6000000000) / ((1 - β₁) * L(ρ₀.im))) / L(ρ₀.im) ≤
    min (1 - ρ₀.re) ρ₀.re`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField NumberField.InfinitePlace Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Tail zero bound outside `‖1 + i u - ρ‖ ≤ 100 * r` -/

/-- For every zero `ρ` of `ζ_K`, `‖1 + i u - ρ‖ ≤ ‖(1 + r) + i u - ρ‖` when `0 < r`. -/
private theorem norm_one_add_sub_le_norm_add_r {r : ℝ} (hr : 0 < r) (u : ℝ) {ρ : ℂ}
    (hm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≠ 0) :
    ‖(1 : ℂ) + (u : ℂ) * I - ρ‖ ≤ ‖((1 + r : ℝ) : ℂ) + (u : ℂ) * I - ρ‖ := by
  have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hm
  have hsq : ‖(1 : ℂ) + (u : ℂ) * I - ρ‖ ^ 2 ≤ ‖((1 + r : ℝ) : ℂ) + (u : ℂ) * I - ρ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    have hr1 : ((1 : ℂ) + (u : ℂ) * I - ρ).re = 1 - ρ.re := by simp
    have hi1 : ((1 : ℂ) + (u : ℂ) * I - ρ).im = u - ρ.im := by simp
    have hr2 : (((1 + r : ℝ) : ℂ) + (u : ℂ) * I - ρ).re = 1 + r - ρ.re := by simp
    have hi2 : (((1 + r : ℝ) : ℂ) + (u : ℂ) * I - ρ).im = u - ρ.im := by simp
    rw [hr1, hi1, hr2, hi2]
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) + (u : ℂ) * I - ρ),
    norm_nonneg (((1 + r : ℝ) : ℂ) + (u : ℂ) * I - ρ)]

/-- Absolute summability of `ρ ↦ m_1(ρ) * (r / (s - ρ))^m` for `m ≥ 2` and `r > 0`. -/
private theorem summable_norm_heckeZeroMult_mul_div_pow {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr0 : 0 < r) (s : ℂ) :
    Summable (fun ρ : ℂ ↦
      ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((r : ℂ) / (s - ρ)) ^ m‖) := by
  set B : ℝ := max (2 * ‖s‖) 1
  have hdom := (summable_heckeZeroMult_div_norm_sq (1 : PrimitiveRayClassCharacter K)).mul_left
    ((2 * r) ^ m)
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Filter.eventually_cofinite]
  refine (finite_heckeZeroMult_ne_zero_norm_le (1 : PrimitiveRayClassCharacter K) B).subset
    fun ρ hρ ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, norm_norm] at hρ ⊢
  by_cases hzm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ = 0
  · rw [hzm] at hρ; simp at hρ
  · refine ⟨hzm, ?_⟩
    by_contra hgt; push Not at hgt
    have h1 : 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hgt.le
    have h2s : 2 * ‖s‖ ≤ ‖ρ‖ := (le_max_left _ _).trans hgt.le
    have hdiff : ‖ρ‖ / 2 ≤ ‖s - ρ‖ := by
      have := norm_sub_norm_le ρ s; rw [norm_sub_rev] at this; linarith
    have hpow : (‖ρ‖ / 2) ^ m ≤ ‖s - ρ‖ ^ m := pow_le_pow_left₀ (by positivity) hdiff m
    have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ‖ ^ m := pow_le_pow_right₀ h1 (by omega)
    have hbd : ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
          ((r : ℂ) / (s - ρ)) ^ m‖ ≤
        (2 * r) ^ m *
          ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ 2) := by
      rw [norm_mul, Complex.norm_natCast, norm_pow, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr0, div_pow]
      calc (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * (r ^ m / ‖s - ρ‖ ^ m)
          ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
              (r ^ m / (‖ρ‖ / 2) ^ m) := by gcongr
        _ = (2 * r) ^ m *
              ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ m) := by
            rw [mul_pow, div_pow]; field_simp [show (‖ρ‖ : ℝ) ≠ 0 by positivity]
        _ ≤ (2 * r) ^ m *
              ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ 2) := by
            gcongr
    exact not_lt_of_ge hbd hρ

/-- **Tail zero bound**: for `m ≥ 10`, `0 < r ≤ 1`, and `u : ℝ`, the sum of norms over zeros
outside `heckeZeroBall 1 u (100 * r)` is at most
`(8 + 3500000 * r * logConductorHeight 1 u) * (1 / 100)^m`. -/
private theorem tsum_tail_zero_pow_le {m : ℕ} (hm : 10 ≤ m) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (u : ℝ) :
    let R : ℝ := 100 * r
    let S_loc := heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R
    let s : ℂ := ((1 + r : ℝ) : ℂ) + (u : ℂ) * I
    ∑' ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ),
        ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) * ((r : ℂ) / (s - ρ.1)) ^ m‖ ≤
      (8 + 3500000 * r * logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
        (1 / 100 : ℝ) ^ m := by
  intro R S_loc s
  set M_rad : ℝ := max R 2
  set S_big := heckeZeroBall (1 : PrimitiveRayClassCharacter K) u M_rad
  have hsub_ball : S_loc ⊆ S_big := by
    intro ρ hρ
    obtain ⟨hzm, hd⟩ := (mem_heckeZeroBall _ u R).mp hρ
    exact (mem_heckeZeroBall _ u M_rad).mpr ⟨hzm, hd.trans (le_max_left R 2)⟩
  let f : ℂ → ℝ := fun ρ ↦
    ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((r : ℂ) / (s - ρ)) ^ m‖
  have hf_sum : Summable f := summable_norm_heckeZeroMult_mul_div_pow (by omega) hr0 s
  have htsum_eq : ∑' ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ), f ρ.1 =
      (∑ ρ ∈ S_big \ S_loc, f ρ) + ∑' ρ : ((S_big : Set ℂ)ᶜ : Set ℂ), f ρ.1 := by
    have hsp1 := hf_sum.sum_add_tsum_compl (s := S_loc)
    have hsp2 := hf_sum.sum_add_tsum_compl (s := S_big)
    have hsum_diff : ∑ ρ ∈ S_big, f ρ = (∑ ρ ∈ S_loc, f ρ) + ∑ ρ ∈ S_big \ S_loc, f ρ := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub_ball]
    linarith
  -- Region 1: far zeros `ρ ∉ S_big` (`‖1 + i u - ρ‖ > max R 2`).
  have hfar : ∑' ρ : ((S_big : Set ℂ)ᶜ : Set ℂ), f ρ.1 ≤
      3000000 * r * logConductorHeight (1 : PrimitiveRayClassCharacter K) u *
        (1 / 100 : ℝ) ^ m := by
    have hdom : Summable (fun ρ : ((S_big : Set ℂ)ᶜ : Set ℂ) ↦
        (2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) *
          ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
            (1 + (u - ρ.1.im) ^ 2))) :=
      ((summable_heckeZeroMult_div_one_add_sq _ u).comp_injective
        Subtype.val_injective).mul_left _
    have hpt : ∀ ρ : ((S_big : Set ℂ)ᶜ : Set ℂ),
        f ρ.1 ≤ (2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) *
          ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
            (1 + (u - ρ.1.im) ^ 2)) := by
      intro ρ
      dsimp only [f]
      by_cases hzm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 = 0
      · rw [hzm]; simp
      · have hgt : M_rad < ‖(1 : ℂ) + (u : ℂ) * I - ρ.1‖ := by
          by_contra hle; push Not at hle
          exact ρ.2 ((mem_heckeZeroBall _ u M_rad).mpr ⟨hzm, hle⟩)
        have hgtR : R < ‖(1 : ℂ) + (u : ℂ) * I - ρ.1‖ := lt_of_le_of_lt (le_max_left R 2) hgt
        have hgt2 : 2 < ‖(1 : ℂ) + (u : ℂ) * I - ρ.1‖ := lt_of_le_of_lt (le_max_right R 2) hgt
        have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hzm
        have him1 : 1 ≤ |u - ρ.1.im| := by
          have htri := Complex.norm_le_abs_re_add_abs_im ((1 : ℂ) + (u : ℂ) * I - ρ.1)
          have hr1 : ((1 : ℂ) + (u : ℂ) * I - ρ.1).re = 1 - ρ.1.re := by simp
          have hi1 : ((1 : ℂ) + (u : ℂ) * I - ρ.1).im = u - ρ.1.im := by simp
          rw [hr1, hi1, abs_of_pos (by linarith)] at htri
          linarith
        have hnorm_ge : ‖(1 : ℂ) + (u : ℂ) * I - ρ.1‖ ≤ ‖s - ρ.1‖ :=
          norm_one_add_sub_le_norm_add_r hr0 u hzm
        have hs_pos : 0 < ‖s - ρ.1‖ := by linarith
        have hrat : r / ‖s - ρ.1‖ ≤ 1 / 100 := by
          have h1 : 100 * r ≤ ‖s - ρ.1‖ := by linarith
          rw [div_le_div_iff₀ hs_pos (by norm_num)]
          linarith
        have hsq_ge : (1 + (u - ρ.1.im) ^ 2) / 2 ≤ ‖s - ρ.1‖ ^ 2 := by
          have h1 : |u - ρ.1.im| ≤ ‖s - ρ.1‖ := by
            have := Complex.abs_im_le_norm (s - ρ.1)
            have hi : (s - ρ.1).im = u - ρ.1.im := by simp [s]
            rwa [hi] at this
          have h2 : (u - ρ.1.im) ^ 2 ≤ ‖s - ρ.1‖ ^ 2 := by
            nlinarith [sq_abs (u - ρ.1.im), abs_nonneg (u - ρ.1.im)]
          have h3 : (1 : ℝ) ≤ (u - ρ.1.im) ^ 2 := by
            nlinarith [sq_abs (u - ρ.1.im), abs_nonneg (u - ρ.1.im)]
          linarith
        have hpow_split :
            (r / ‖s - ρ.1‖) ^ m = (r / ‖s - ρ.1‖) ^ (m - 2) * (r / ‖s - ρ.1‖) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h100 : (1 / 100 : ℝ) ^ (m - 2) = 100 ^ 2 * (1 / 100 : ℝ) ^ m := by
          have hm2 : m = (m - 2) + 2 := (Nat.sub_add_cancel (by omega)).symm
          conv_rhs => rw [hm2, pow_add]
          norm_num; ring
        rw [norm_mul, Complex.norm_natCast, norm_pow, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr0]
        have hpow_bd : (r / ‖s - ρ.1‖) ^ m ≤
            (2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) / (1 + (u - ρ.1.im) ^ 2) := by
          calc (r / ‖s - ρ.1‖) ^ m
              = (r / ‖s - ρ.1‖) ^ (m - 2) * (r ^ 2 / ‖s - ρ.1‖ ^ 2) := by
                rw [hpow_split, div_pow r ‖s - ρ.1‖ 2]
            _ ≤ (1 / 100 : ℝ) ^ (m - 2) * (r ^ 2 / ((1 + (u - ρ.1.im) ^ 2) / 2)) := by
                refine mul_le_mul (pow_le_pow_left₀ (by positivity) hrat _) ?_ (by positivity)
                  (by positivity)
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
            _ = (2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) / (1 + (u - ρ.1.im) ^ 2) := by
                rw [h100, div_div_eq_mul_div]; ring
        calc (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) * (r / ‖s - ρ.1‖) ^ m
            ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) *
                ((2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) / (1 + (u - ρ.1.im) ^ 2)) := by
              gcongr
          _ = (2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) *
                ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                  (1 + (u - ρ.1.im) ^ 2)) := by ring
    have hf_compl : Summable (fun ρ : ((S_big : Set ℂ)ᶜ : Set ℂ) ↦ f ρ.1) :=
      hf_sum.comp_injective Subtype.val_injective
    have hr_sq : r ^ 2 ≤ r := by nlinarith
    have hL_nn : 0 ≤ logConductorHeight (1 : PrimitiveRayClassCharacter K) u :=
      (lt_trans zero_lt_one (one_lt_logConductorHeight _ _)).le
    calc ∑' ρ : ((S_big : Set ℂ)ᶜ : Set ℂ), f ρ.1
        ≤ ∑' ρ : ((S_big : Set ℂ)ᶜ : Set ℂ),
            (2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) *
              ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                (1 + (u - ρ.1.im) ^ 2)) := hf_compl.tsum_le_tsum hpt hdom
      _ = (2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) *
            ∑' ρ : ((S_big : Set ℂ)ᶜ : Set ℂ),
              (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                (1 + (u - ρ.1.im) ^ 2) := tsum_mul_left
      _ ≤ (2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) *
            ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) /
              (1 + (u - ρ.im) ^ 2) := by
          gcongr
          have hsp := (summable_heckeZeroMult_div_one_add_sq (1 : PrimitiveRayClassCharacter K) u)
            |>.sum_add_tsum_compl (s := S_big)
          have hnn : 0 ≤ ∑ ρ ∈ S_big,
              (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / (1 + (u - ρ.im) ^ 2) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
      _ ≤ (2 * 100 ^ 2 * r ^ 2 * (1 / 100 : ℝ) ^ m) *
            (150 * logConductorHeight (1 : PrimitiveRayClassCharacter K) u) := by
          gcongr; exact tsum_heckeZeroMult_div_one_add_sq_le _ u
      _ = 3000000 * r ^ 2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) u *
            (1 / 100 : ℝ) ^ m := by ring
      _ ≤ 3000000 * r * logConductorHeight (1 : PrimitiveRayClassCharacter K) u *
            (1 / 100 : ℝ) ^ m := by gcongr
  -- Region 2: medium shells `S_big \ S_loc` (nonempty only when `R < 2`).
  have hmed : ∑ ρ ∈ S_big \ S_loc, f ρ ≤
      (8 + 500000 * r * logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
        (1 / 100 : ℝ) ^ m := by
    by_cases hR2 : 2 ≤ R
    · have heq : S_big = S_loc := by
        dsimp only [S_big, S_loc, M_rad]
        rw [max_eq_left hR2]
      rw [heq, Finset.sdiff_self, Finset.sum_empty]
      have hL_nn : 0 ≤ logConductorHeight (1 : PrimitiveRayClassCharacter K) u :=
        (lt_trans zero_lt_one (one_lt_logConductorHeight _ _)).le
      positivity
    · push Not at hR2
      have hM_eq : M_rad = 2 := max_eq_right hR2.le
      obtain ⟨J, hJ⟩ : ∃ J : ℕ, 2 ≤ (2 : ℝ) ^ J * R := by
        obtain ⟨J, hJ⟩ := exists_nat_gt (2 / R)
        refine ⟨J, ?_⟩
        have h2J : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := fun n ↦ by
          induction n with
          | zero => norm_num
          | succ n ih =>
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            rw [pow_succ]; push_cast; linarith
        have : 2 / R < (2 : ℝ) ^ J := lt_of_lt_of_le hJ (h2J J)
        exact (div_lt_iff₀ (by positivity : 0 < R)).mp this |>.le
      classical
      let shell : ℕ → Finset ℂ := fun j ↦
        (S_big \ S_loc).filter fun ρ ↦
          (2 : ℝ) ^ j * R < ‖(1 : ℂ) + (u : ℂ) * I - ρ‖ ∧
            ‖(1 : ℂ) + (u : ℂ) * I - ρ‖ ≤ (2 : ℝ) ^ (j + 1) * R
      have hcover : S_big \ S_loc ⊆ (Finset.range J).biUnion shell := by
        intro ρ hρ
        rw [Finset.mem_sdiff] at hρ
        obtain ⟨hzm, hle2⟩ := (mem_heckeZeroBall _ u M_rad).mp hρ.1
        rw [hM_eq] at hle2
        have hgtR : R < ‖(1 : ℂ) + (u : ℂ) * I - ρ‖ := by
          by_contra hle; push Not at hle
          exact hρ.2 ((mem_heckeZeroBall _ u R).mpr ⟨hzm, hle⟩)
        set d : ℝ := ‖(1 : ℂ) + (u : ℂ) * I - ρ‖
        have hex : ∃ n : ℕ, d ≤ (2 : ℝ) ^ n * R := ⟨J, hle2.trans hJ⟩
        set n₀ := Nat.find hex
        have hn₀_le : d ≤ (2 : ℝ) ^ n₀ * R := Nat.find_spec hex
        have hn₀_pos : 0 < n₀ := by
          by_contra h0
          have hn0 : n₀ = 0 := by omega
          rw [hn0, pow_zero, one_mul] at hn₀_le
          linarith
        have hn₀_leJ : n₀ ≤ J := Nat.find_min' hex (hle2.trans hJ)
        have hprev : (2 : ℝ) ^ (n₀ - 1) * R < d := by
          by_contra hle; push Not at hle
          exact Nat.find_min hex (show n₀ - 1 < n₀ by omega) hle
        rw [Finset.mem_biUnion]
        refine ⟨n₀ - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_sdiff.mpr hρ, hprev, by rwa [Nat.sub_add_cancel hn₀_pos]⟩
      have hshell_bd : ∀ j ∈ Finset.range J,
          ∑ ρ ∈ shell j, f ρ ≤
            (4 + 858 * (2 : ℝ) ^ (j + 1) * R *
              logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
              ((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m := by
        intro j _
        by_cases hemp : (shell j).Nonempty
        · obtain ⟨ρ₀, hρ₀⟩ := hemp
          have hρ₀' := Finset.mem_filter.mp hρ₀
          have hρ₀_le2 : ‖(1 : ℂ) + (u : ℂ) * I - ρ₀‖ ≤ 2 := by
            have := ((mem_heckeZeroBall _ u M_rad).mp (Finset.mem_sdiff.mp hρ₀'.1).1).2
            rwa [hM_eq] at this
          have h2j_lt2 : (2 : ℝ) ^ j * R < 2 := lt_of_lt_of_le hρ₀'.2.1 hρ₀_le2
          have hrad_le4 : (2 : ℝ) ^ (j + 1) * R ≤ 4 := by rw [pow_succ]; linarith
          have hsub_ball_j : shell j ⊆
              heckeZeroBall (1 : PrimitiveRayClassCharacter K) u ((2 : ℝ) ^ (j + 1) * R) := by
            intro ρ hρ
            have h1 := Finset.mem_filter.mp hρ
            have hzm := ((mem_heckeZeroBall _ u M_rad).mp (Finset.mem_sdiff.mp h1.1).1).1
            exact (mem_heckeZeroBall _ u _).mpr ⟨hzm, h1.2.2⟩
          have hterm_j : ∀ ρ ∈ shell j,
              f ρ ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
                (((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m) := by
            intro ρ hρ
            have h1 := Finset.mem_filter.mp hρ
            have hzm := ((mem_heckeZeroBall _ u M_rad).mp (Finset.mem_sdiff.mp h1.1).1).1
            have hnorm_ge : (2 : ℝ) ^ j * R < ‖s - ρ‖ :=
              lt_of_lt_of_le h1.2.1 (norm_one_add_sub_le_norm_add_r hr0 u hzm)
            have hs_pos : 0 < ‖s - ρ‖ := lt_trans (by positivity) hnorm_ge
            have hrat : r / ‖s - ρ‖ ≤ (1 / 2 : ℝ) ^ j * (1 / 100 : ℝ) := by
              rw [one_div, inv_pow, ← one_div, one_div_mul_one_div,
                div_le_div_iff₀ hs_pos (by positivity)]
              have hR_def : R = 100 * r := rfl
              nlinarith
            dsimp only [f]
            rw [norm_mul, Complex.norm_natCast, norm_pow, norm_div, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hr0]
            have hpow : (r / ‖s - ρ‖) ^ m ≤ ((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m := by
              calc (r / ‖s - ρ‖) ^ m ≤ ((1 / 2 : ℝ) ^ j * (1 / 100 : ℝ)) ^ m :=
                    pow_le_pow_left₀ (by positivity) hrat m
                _ = ((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m := by
                    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j m]
            exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
          have hcnt := sum_heckeZeroMult_ball_le (K := K) u (R := (2 : ℝ) ^ (j + 1) * R)
            (α := 4) (by positivity) hrad_le4
          have hsum_sub :
              ∑ ρ ∈ shell j, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) ≤
                ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u ((2 : ℝ) ^ (j + 1) * R),
                  (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ball_j fun _ _ _ ↦ Nat.cast_nonneg _
          calc ∑ ρ ∈ shell j, f ρ
              ≤ ∑ ρ ∈ shell j, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
                  (((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m) := Finset.sum_le_sum hterm_j
            _ = (∑ ρ ∈ shell j, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)) *
                  (((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m) := (Finset.sum_mul _ _ _).symm
            _ ≤ (4 + (108 + 150 * (1 + 4)) * ((2 : ℝ) ^ (j + 1) * R) *
                  logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
                  (((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m) := by
                gcongr; exact hsum_sub.trans hcnt
            _ = (4 + 858 * (2 : ℝ) ^ (j + 1) * R *
                  logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
                  ((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
          have hL_nn : 0 ≤ logConductorHeight (1 : PrimitiveRayClassCharacter K) u :=
            (lt_trans zero_lt_one (one_lt_logConductorHeight _ _)).le
          positivity
      have hhalf_m : (1 / 2 : ℝ) ^ m ≤ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      have hgeom_le2 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 →
          ∑ j ∈ Finset.range J, q ^ j ≤ 2 := fun q hq0 hq1 ↦ by
        have hlt : q < 1 := by linarith
        have h1 : ∑ j ∈ Finset.range J, q ^ j ≤ ∑' j : ℕ, q ^ j :=
          (summable_geometric_of_lt_one hq0 hlt).sum_le_tsum _ (fun _ _ ↦ by positivity)
        rw [tsum_geometric_of_lt_one hq0 hlt] at h1
        have h2 : (1 - q)⁻¹ ≤ 2 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (show 1 / 2 ≤ 1 - q by linarith)
          linarith
        exact h1.trans h2
      have hbiUnion_le : ∀ (I : Finset ℕ),
          ∑ ρ ∈ I.biUnion shell, f ρ ≤ ∑ j ∈ I, ∑ ρ ∈ shell j, f ρ := by
        intro I
        refine Finset.induction_on I (by simp) fun a I ha ih ↦ ?_
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have huni := Finset.sum_union_inter (s₁ := shell a) (s₂ := I.biUnion shell) (f := f)
        have hinter_nn : 0 ≤ ∑ ρ ∈ shell a ∩ I.biUnion shell, f ρ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
      have hsum_cov : ∑ ρ ∈ S_big \ S_loc, f ρ ≤
          ∑ j ∈ Finset.range J, ∑ ρ ∈ shell j, f ρ := by
        calc ∑ ρ ∈ S_big \ S_loc, f ρ
            ≤ ∑ ρ ∈ (Finset.range J).biUnion shell, f ρ :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ norm_nonneg _
          _ ≤ ∑ j ∈ Finset.range J, ∑ ρ ∈ shell j, f ρ := hbiUnion_le (Finset.range J)
      have hsum1 : ∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ m) ^ j ≤ 2 :=
        hgeom_le2 ((1 / 2 : ℝ) ^ m) (by positivity) (by linarith)
      have hsum2 : ∑ j ∈ Finset.range J, (2 * (1 / 2 : ℝ) ^ m) ^ j ≤ 2 :=
        hgeom_le2 (2 * (1 / 2 : ℝ) ^ m) (by positivity) (by linarith)
      have hL_nn : 0 ≤ logConductorHeight (1 : PrimitiveRayClassCharacter K) u :=
        (lt_trans zero_lt_one (one_lt_logConductorHeight _ _)).le
      have hsplit : ∑ j ∈ Finset.range J,
          (4 + 858 * (2 : ℝ) ^ (j + 1) * R *
            logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
            ((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m =
          (4 * (∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ m) ^ j) +
            1716 * R * logConductorHeight (1 : PrimitiveRayClassCharacter K) u *
              (∑ j ∈ Finset.range J, (2 * (1 / 2 : ℝ) ^ m) ^ j)) *
            (1 / 100 : ℝ) ^ m := by
        rw [← Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ, mul_pow]
        ring
      calc ∑ ρ ∈ S_big \ S_loc, f ρ
          ≤ ∑ j ∈ Finset.range J, ∑ ρ ∈ shell j, f ρ := hsum_cov
        _ ≤ ∑ j ∈ Finset.range J,
              (4 + 858 * (2 : ℝ) ^ (j + 1) * R *
                logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
                ((1 / 2 : ℝ) ^ m) ^ j * (1 / 100 : ℝ) ^ m := Finset.sum_le_sum hshell_bd
        _ = (4 * (∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ m) ^ j) +
              1716 * R * logConductorHeight (1 : PrimitiveRayClassCharacter K) u *
                (∑ j ∈ Finset.range J, (2 * (1 / 2 : ℝ) ^ m) ^ j)) *
              (1 / 100 : ℝ) ^ m := hsplit
        _ ≤ (4 * 2 + 1716 * (100 * r) *
              logConductorHeight (1 : PrimitiveRayClassCharacter K) u * 2) *
              (1 / 100 : ℝ) ^ m := by
            gcongr
        _ ≤ (8 + 500000 * r * logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
              (1 / 100 : ℝ) ^ m := by
            have hcoeff : 4 * 2 + 1716 * (100 * r) *
                logConductorHeight (1 : PrimitiveRayClassCharacter K) u * 2 ≤
                8 + 500000 * r * logConductorHeight (1 : PrimitiveRayClassCharacter K) u := by
              nlinarith
            exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith

/-! ### 2. Deuring–Heilbronn zero repulsion for `ζ_K = heckeL 1` -/

/-- For `‖w₁‖ ≤ 1`, `‖w₂‖ ≤ 1`, `‖w₁^m - w₂^m‖ ≤ m * ‖w₁ - w₂‖`. -/
private theorem norm_pow_sub_pow_le_mul {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) (m : ℕ) :
    ‖w₁ ^ m - w₂ ^ m‖ ≤ (m : ℝ) * ‖w₁ - w₂‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : w₁ ^ (m + 1) - w₂ ^ (m + 1) =
        w₁ * (w₁ ^ m - w₂ ^ m) + (w₁ - w₂) * w₂ ^ m := by ring
    rw [hsplit]
    calc ‖w₁ * (w₁ ^ m - w₂ ^ m) + (w₁ - w₂) * w₂ ^ m‖
        ≤ ‖w₁ * (w₁ ^ m - w₂ ^ m)‖ + ‖(w₁ - w₂) * w₂ ^ m‖ := norm_add_le _ _
      _ = ‖w₁‖ * ‖w₁ ^ m - w₂ ^ m‖ + ‖w₁ - w₂‖ * ‖w₂‖ ^ m := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * ((m : ℝ) * ‖w₁ - w₂‖) + ‖w₁ - w₂‖ * 1 ^ m := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) * ‖w₁ - w₂‖ := by push_cast; ring

/-- The field degree `[K : ℚ]` is bounded above by `logConductorHeight 1 u`. -/
private theorem finrank_le_logConductorHeight (u : ℝ) :
    (Module.finrank ℚ K : ℝ) ≤ logConductorHeight (1 : PrimitiveRayClassCharacter K) u := by
  rw [logConductorHeight_def]
  have hcond : (1 : ℝ) ≤ (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℝ) :=
    Nat.one_le_cast.mpr (analyticConductor_pos _)
  have hlog_c : 0 ≤ Real.log (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℝ) :=
    Real.log_nonneg hcond
  have hlog4 : 1 ≤ Real.log (|u| + 4) := by
    have hexp : Real.exp 1 ≤ |u| + 4 := by
      have := Real.exp_one_lt_d9
      linarith [abs_nonneg u]
    have h1 := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h1
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Geometric sum bound `∑ k ∈ Icc 1 K, q^k ≤ 2 * q` for `0 ≤ q ≤ 1 / 2`. -/
private theorem sum_Icc_pow_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, q ^ k ≤ 2 * q := by
  have hshift : ∑ k ∈ Finset.Icc 1 N, q ^ k = q * ∑ j ∈ Finset.range N, q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hk₁
      obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hk₂
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      rw [← pow_succ', Nat.sub_add_cancel hk1]
  rw [hshift]
  have hlt : q < 1 := by linarith
  have hgeom : ∑ j ∈ Finset.range N, q ^ j ≤ 2 := by
    have h1 : ∑ j ∈ Finset.range N, q ^ j ≤ ∑' j : ℕ, q ^ j :=
      (summable_geometric_of_lt_one hq0 hlt).sum_le_tsum _ (fun _ _ ↦ by positivity)
    rw [tsum_geometric_of_lt_one hq0 hlt] at h1
    have h2 : (1 - q)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (show 1 / 2 ≤ 1 - q by linarith)
      linarith
    exact h1.trans h2
  nlinarith

/-- Shifted ratio `r / (1 + r + i u - ρ)` appearing in the higher logarithmic derivative. -/
private def shiftRatio (r u : ℝ) (ρ : ℂ) : ℂ :=
  (r : ℂ) / (((1 + r : ℝ) : ℂ) + (u : ℂ) * I - ρ)

/-- One-step maximum-modulus rotation finding `(uS, ρS)` maximizing `‖shiftRatio r u ρ‖`
simultaneously over `u = 0` and `u = uS`. -/
private theorem exists_rotated_max_zero {β₁ : ℝ} {ρ₀ : ℂ}
    (hρ₀ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ₀ ≠ 0)
    (hne : ρ₀ ≠ (β₁ : ℂ)) (hhalf : (1 / 2 : ℝ) ≤ ρ₀.re) :
    let δ : ℝ := 1 - ρ₀.re
    let r : ℝ := 2 * δ
    let Lγ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im
    ∃ (uS : ℝ) (ρS : ℂ),
      heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρS ≠ 0 ∧
      ρS ≠ (β₁ : ℂ) ∧
      ρS ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) uS (2 * r) ∧
      logConductorHeight (1 : PrimitiveRayClassCharacter K) uS ≤ 2 * Lγ ∧
      (2 / 3 : ℝ) ≤ ‖shiftRatio r uS ρS‖ ∧
      ∀ ρ : ℂ, heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≠ 0 → ρ ≠ (β₁ : ℂ) →
        ‖shiftRatio r 0 ρ‖ ≤ ‖shiftRatio r uS ρS‖ ∧
        ‖shiftRatio r uS ρ‖ ≤ ‖shiftRatio r uS ρS‖ := by
  classical
  intro δ r Lγ
  have hρ₀_re := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hρ₀
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 / 2 := by dsimp only [δ]; linarith
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have hr1 : r ≤ 1 := by dsimp only [r]; linarith
  have hL₀_le : logConductorHeight (1 : PrimitiveRayClassCharacter K) 0 ≤ Lγ :=
    logConductorHeight_zero_le _ ρ₀.im
  have hLγ_gt : 1 < Lγ := one_lt_logConductorHeight _ _
  have hz_out : ∀ (u : ℝ) (ρ : ℂ), heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≠ 0 →
      ρ ∉ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u (2 * r) →
        ‖shiftRatio r u ρ‖ < 1 / 2 := by
    intro u ρ hzm hnot
    have hgt : 2 * r < ‖(1 : ℂ) + (u : ℂ) * I - ρ‖ := by
      by_contra hle; push Not at hle
      exact hnot ((mem_heckeZeroBall _ u (2 * r)).mpr ⟨hzm, hle⟩)
    have hnorm := lt_of_lt_of_le hgt (norm_one_add_sub_le_norm_add_r hr0 u hzm)
    dsimp only [shiftRatio]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hz_ρ₀ : ‖shiftRatio r ρ₀.im ρ₀‖ = 2 / 3 := by
    have hsub : (((1 + r : ℝ) : ℂ) + (ρ₀.im : ℂ) * I - ρ₀) = ((3 * δ : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [r, δ]; ring
    dsimp only [shiftRatio]
    rw [hsub, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr0, abs_of_pos (by positivity)]
    dsimp only [r]; field_simp [hδ_pos.ne']
  set Fγ : Finset ℂ := (heckeZeroBall (1 : PrimitiveRayClassCharacter K) ρ₀.im (2 * r)).erase
    (β₁ : ℂ)
  have hρ₀_mem : ρ₀ ∈ Fγ := by
    rw [Finset.mem_erase, mem_heckeZeroBall]
    refine ⟨hne, hρ₀, ?_⟩
    have hsub : (1 : ℂ) + (ρ₀.im : ℂ) * I - ρ₀ = (δ : ℂ) := by
      apply Complex.ext <;> simp [δ]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    linarith
  obtain ⟨ρ₁, hρ₁_mem, hρ₁_max⟩ :=
    Finset.exists_max_image Fγ (fun ρ ↦ ‖shiftRatio r ρ₀.im ρ‖) ⟨ρ₀, hρ₀_mem⟩
  have hM₁_ge : (2 / 3 : ℝ) ≤ ‖shiftRatio r ρ₀.im ρ₁‖ := hz_ρ₀ ▸ hρ₁_max ρ₀ hρ₀_mem
  set F₀ : Finset ℂ := (heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 (2 * r)).erase (β₁ : ℂ)
  by_cases hcase : ∀ ρ ∈ F₀, ‖shiftRatio r 0 ρ‖ ≤ ‖shiftRatio r ρ₀.im ρ₁‖
  · refine ⟨ρ₀.im, ρ₁, ?_, (Finset.mem_erase.mp hρ₁_mem).1,
      (Finset.mem_erase.mp hρ₁_mem).2, by linarith, hM₁_ge, ?_⟩
    · exact ((mem_heckeZeroBall _ _ _).mp (Finset.mem_erase.mp hρ₁_mem).2).1
    · intro ρ hzm hneβ
      constructor
      · by_cases hmem : ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 (2 * r)
        · exact hcase ρ (Finset.mem_erase.mpr ⟨hneβ, hmem⟩)
        · exact (hz_out 0 ρ hzm hmem).le.trans (by linarith)
      · by_cases hmem : ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) ρ₀.im (2 * r)
        · exact hρ₁_max ρ (Finset.mem_erase.mpr ⟨hneβ, hmem⟩)
        · exact (hz_out ρ₀.im ρ hzm hmem).le.trans (by linarith)
  · push Not at hcase
    obtain ⟨ρ_wit, hρ_wit, hρ_wit_lt⟩ := hcase
    obtain ⟨ρ₂, hρ₂_mem, hρ₂_max⟩ :=
      Finset.exists_max_image F₀ (fun ρ ↦ ‖shiftRatio r 0 ρ‖) ⟨ρ_wit, hρ_wit⟩
    have hρ₂_ne : ρ₂ ≠ (β₁ : ℂ) := (Finset.mem_erase.mp hρ₂_mem).1
    have hρ₂_ball := (mem_heckeZeroBall _ 0 (2 * r)).mp (Finset.mem_erase.mp hρ₂_mem).2
    have hM₀_ge : (2 / 3 : ℝ) ≤ ‖shiftRatio r 0 ρ₂‖ :=
      hM₁_ge.trans (lt_of_lt_of_le hρ_wit_lt (hρ₂_max ρ_wit hρ_wit)).le
    set uS : ℝ := ρ₂.im
    set Fu : Finset ℂ := (heckeZeroBall (1 : PrimitiveRayClassCharacter K) uS (2 * r)).erase
      (β₁ : ℂ)
    have hρ₂_mem_u : ρ₂ ∈ Fu := by
      rw [Finset.mem_erase, mem_heckeZeroBall]
      refine ⟨hρ₂_ne, hρ₂_ball.1, ?_⟩
      have hre2 := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hρ₂_ball.1
      have hsub : (1 : ℂ) + (uS : ℂ) * I - ρ₂ = ((1 - ρ₂.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [uS]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hre_le : 1 - ρ₂.re ≤ ‖(1 : ℂ) + ((0 : ℝ) : ℂ) * I - ρ₂‖ := by
        have := Complex.re_le_norm ((1 : ℂ) + ((0 : ℝ) : ℂ) * I - ρ₂)
        simpa using this
      exact hre_le.trans hρ₂_ball.2
    obtain ⟨ρS, hρS_mem, hρS_max⟩ :=
      Finset.exists_max_image Fu (fun ρ ↦ ‖shiftRatio r uS ρ‖) ⟨ρ₂, hρ₂_mem_u⟩
    have hρ₂_up : ‖shiftRatio r 0 ρ₂‖ ≤ ‖shiftRatio r uS ρ₂‖ := by
      dsimp only [shiftRatio]
      rw [norm_div, norm_div]
      refine div_le_div_of_nonneg_left (norm_nonneg _) ?_ ?_
      · have hre2 := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hρ₂_ball.1
        have hsub : ((1 + r : ℝ) : ℂ) + (uS : ℂ) * I - ρ₂ = ((1 + r - ρ₂.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [uS]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
      · have hre2 := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hρ₂_ball.1
        have hsub : ((1 + r : ℝ) : ℂ) + (uS : ℂ) * I - ρ₂ = ((1 + r - ρ₂.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [uS]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have := Complex.re_le_norm (((1 + r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - ρ₂)
        simpa [sub_eq_add_neg, add_assoc] using this
    have hRmax_ge_M₀ : ‖shiftRatio r 0 ρ₂‖ ≤ ‖shiftRatio r uS ρS‖ :=
      hρ₂_up.trans (hρS_max ρ₂ hρ₂_mem_u)
    have hRmax_ge : (2 / 3 : ℝ) ≤ ‖shiftRatio r uS ρS‖ := hM₀_ge.trans hRmax_ge_M₀
    have hu_abs : |uS| ≤ 2 := by
      have him : |uS| ≤ ‖(1 : ℂ) + ((0 : ℝ) : ℂ) * I - ρ₂‖ := by
        have := Complex.abs_im_le_norm ((1 : ℂ) + ((0 : ℝ) : ℂ) * I - ρ₂)
        simpa [uS, abs_neg] using this
      linarith [hρ₂_ball.2]
    have hLu : logConductorHeight (1 : PrimitiveRayClassCharacter K) uS ≤ 2 * Lγ :=
      (logConductorHeight_le_two_mul_zero _ hu_abs).trans (by linarith)
    refine ⟨uS, ρS, ((mem_heckeZeroBall _ _ _).mp (Finset.mem_erase.mp hρS_mem).2).1,
      (Finset.mem_erase.mp hρS_mem).1, (Finset.mem_erase.mp hρS_mem).2, hLu, hRmax_ge, ?_⟩
    intro ρ hzm hneβ
    constructor
    · by_cases hmem : ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 (2 * r)
      · exact (hρ₂_max ρ (Finset.mem_erase.mpr ⟨hneβ, hmem⟩)).trans hRmax_ge_M₀
      · exact (hz_out 0 ρ hzm hmem).le.trans (by linarith)
    · by_cases hmem : ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) uS (2 * r)
      · exact hρS_max ρ (Finset.mem_erase.mpr ⟨hneβ, hmem⟩)
      · exact (hz_out uS ρ hzm hmem).le.trans (by linarith)

/-- Per-frequency upper bound for the Fejér sum in Deuring–Heilbronn (`m = 10 * k`, `k ≥ 1`). -/
private theorem deuringHeilbronn_freq_bound {β₁ : ℝ} (hβ₁_re : 0 < β₁ ∧ β₁ < 1)
    (hβ₁_mult : heckeZeroMult (1 : PrimitiveRayClassCharacter K) (β₁ : ℂ) = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (uS : ℝ) {R_max : ℝ} (hRmax_ge : (2 / 3 : ℝ) ≤ R_max)
    (θ₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let R : ℝ := 100 * r
    let S₀ : Finset ℂ := (heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 R).erase (β₁ : ℂ)
    let S₁ : Finset ℂ := (heckeZeroBall (1 : PrimitiveRayClassCharacter K) uS R).erase (β₁ : ℂ)
    let b : ℂ → ℝ := fun ρ ↦ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)
    let w₀ : ℂ → ℂ := fun ρ ↦ (shiftRatio r 0 ρ / (R_max : ℂ)) ^ 10
    let w₁ : ℂ → ℂ :=
      fun ρ ↦ (Complex.exp (-(θ₀ : ℂ) * I) * shiftRatio r uS ρ / (R_max : ℂ)) ^ 10
    (∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k).re + (∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k).re ≤
      2 * ((10 * k : ℕ) : ℝ) * (3 / 2 : ℝ) ^ (10 * k) * ((1 - β₁) / r) +
        24 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (3 / 4 : ℝ) ^ (10 * k) +
        (16 + 3500000 * r *
          (logConductorHeight (1 : PrimitiveRayClassCharacter K) 0 +
            logConductorHeight (1 : PrimitiveRayClassCharacter K) uS)) *
          (3 / 200 : ℝ) ^ (10 * k) := by
  classical
  intro R S₀ S₁ b w₀ w₁
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter K) 0
  have hRmax_pos : 0 < R_max := by linarith
  set m : ℕ := 10 * k
  have hm10 : 10 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  set φ : ℝ := -(m : ℝ) * θ₀
  set eφ : ℂ := Complex.exp ((φ : ℂ) * I)
  have heφ_norm : ‖eφ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hrot_pos := rotated_higherVonMangoldtSum_nonneg (K := K) m hr0 uS φ
  have heq0 := higherVonMangoldtSum_eq (K := K) hm2 hr0 0
  have heq1 := higherVonMangoldtSum_eq (K := K) hm2 hr0 uS
  let tail_adj : ℝ → ℂ := fun u ↦
    (∑' ρ : (((heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R : Finset ℂ) : Set ℂ)ᶜ : Set ℂ),
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
          ((r : ℂ) / (((1 + r : ℝ) : ℂ) + (u : ℂ) * I - ρ.1)) ^ m) -
      (if (β₁ : ℂ) ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R then (0 : ℂ)
        else shiftRatio r u (β₁ : ℂ) ^ m)
  have hsplit_u : ∀ (u : ℝ),
      let B := heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R
      let S := B.erase (β₁ : ℂ)
      let s : ℂ := ((1 + r : ℝ) : ℂ) + (u : ℂ) * I
      ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
          ((r : ℂ) / (s - ρ)) ^ m =
        shiftRatio r u (β₁ : ℂ) ^ m + (∑ ρ ∈ S, (b ρ : ℂ) * shiftRatio r u ρ ^ m) +
          tail_adj u := by
    intro u B S s
    have hsum_all : Summable (fun ρ : ℂ ↦
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((r : ℂ) / (s - ρ)) ^ m) :=
      (summable_norm_heckeZeroMult_mul_div_pow hm2 hr0 s).of_norm
    rw [← hsum_all.sum_add_tsum_compl (s := B)]
    dsimp only [tail_adj]
    by_cases hmem : (β₁ : ℂ) ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R
    · simp only [hmem, ↓reduceIte, sub_zero]
      have h1 := Finset.add_sum_erase B
        (fun ρ ↦ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
          ((r : ℂ) / (s - ρ)) ^ m) hmem
      rw [← h1, hβ₁_mult, Nat.cast_one, one_mul]
      have hcongr : ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
            ((r : ℂ) / (s - ρ)) ^ m = ∑ ρ ∈ S, (b ρ : ℂ) * shiftRatio r u ρ ^ m :=
        Finset.sum_congr rfl fun ρ _ ↦ by simp [b, shiftRatio, s]
      rw [hcongr]
      change shiftRatio r u (β₁ : ℂ) ^ m + _ + _ = _
      ring
    · simp only [hmem, ↓reduceIte]
      have hS_eq : S = B := Finset.erase_eq_of_notMem hmem
      have hcongr : ∑ ρ ∈ B, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
            ((r : ℂ) / (s - ρ)) ^ m = ∑ ρ ∈ S, (b ρ : ℂ) * shiftRatio r u ρ ^ m := by
        rw [hS_eq]; exact Finset.sum_congr rfl fun ρ _ ↦ by simp [b, shiftRatio, s]
      rw [hcongr]
      ring
  have htail_bd : ∀ (u : ℝ),
      ‖tail_adj u‖ ≤
        (8 + 3500000 * r * logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
          (1 / 100 : ℝ) ^ m := by
    intro u
    set B := heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R
    set s : ℂ := ((1 + r : ℝ) : ℂ) + (u : ℂ) * I
    have hsum_c_norm : Summable (fun ρ : ((B : Set ℂ)ᶜ : Set ℂ) ↦
        ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
          ((r : ℂ) / (s - ρ.1)) ^ m‖) :=
      (summable_norm_heckeZeroMult_mul_div_pow hm2 hr0 s).comp_injective Subtype.val_injective
    dsimp only [tail_adj]
    by_cases hmem : (β₁ : ℂ) ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R
    · simp only [hmem, ↓reduceIte, sub_zero]
      exact (norm_tsum_le_tsum_norm hsum_c_norm).trans (tsum_tail_zero_pow_le hm10 hr0 hr1 u)
    · simp only [hmem, ↓reduceIte]
      set βsub : ((B : Set ℂ)ᶜ : Set ℂ) := ⟨(β₁ : ℂ), hmem⟩
      have hsub_eq : (∑' ρ : ((B : Set ℂ)ᶜ : Set ℂ),
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
            ((r : ℂ) / (s - ρ.1)) ^ m) - shiftRatio r u (β₁ : ℂ) ^ m =
          ∑' ρ : ((B : Set ℂ)ᶜ : Set ℂ),
            if ρ = βsub then (0 : ℂ)
            else (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
              ((r : ℂ) / (s - ρ.1)) ^ m := by
        have h2 := hsum_c_norm.of_norm.tsum_eq_add_tsum_ite βsub
        have hval : (heckeZeroMult (1 : PrimitiveRayClassCharacter K) βsub.1 : ℂ) *
            ((r : ℂ) / (s - βsub.1)) ^ m = shiftRatio r u (β₁ : ℂ) ^ m := by
          change (heckeZeroMult (1 : PrimitiveRayClassCharacter K) (β₁ : ℂ) : ℂ) *
            ((r : ℂ) / (s - (β₁ : ℂ))) ^ m = shiftRatio r u (β₁ : ℂ) ^ m
          rw [hβ₁_mult]
          simp [shiftRatio, s]
        rw [hval] at h2
        linear_combination h2
      rw [hsub_eq]
      have hpt_le : ∀ ρ : ((B : Set ℂ)ᶜ : Set ℂ),
          ‖if ρ = βsub then (0 : ℂ)
            else (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
              ((r : ℂ) / (s - ρ.1)) ^ m‖ ≤
            ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
              ((r : ℂ) / (s - ρ.1)) ^ m‖ := fun ρ ↦ by
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
      have hsum_ite : Summable (fun ρ : ((B : Set ℂ)ᶜ : Set ℂ) ↦
          ‖if ρ = βsub then (0 : ℂ)
            else (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
              ((r : ℂ) / (s - ρ.1)) ^ m‖) :=
        hsum_c_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_le
      calc ‖∑' ρ : ((B : Set ℂ)ᶜ : Set ℂ),
              if ρ = βsub then (0 : ℂ)
              else (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
                ((r : ℂ) / (s - ρ.1)) ^ m‖
          ≤ ∑' ρ : ((B : Set ℂ)ᶜ : Set ℂ),
              ‖if ρ = βsub then (0 : ℂ)
                else (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
                  ((r : ℂ) / (s - ρ.1)) ^ m‖ := norm_tsum_le_tsum_norm hsum_ite
        _ ≤ ∑' ρ : ((B : Set ℂ)ᶜ : Set ℂ),
              ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
                ((r : ℂ) / (s - ρ.1)) ^ m‖ := hsum_ite.tsum_le_tsum hpt_le hsum_c_norm
        _ ≤ (8 + 3500000 * r * logConductorHeight (1 : PrimitiveRayClassCharacter K) u) *
              (1 / 100 : ℝ) ^ m := tsum_tail_zero_pow_le hm10 hr0 hr1 u
  have hpole_siegel : ∀ (u : ℝ),
      let s : ℂ := ((1 + r : ℝ) : ℂ) + (u : ℂ) * I
      ‖((r : ℂ) / (s - 1)) ^ m - shiftRatio r u (β₁ : ℂ) ^ m‖ ≤ (m : ℝ) * ((1 - β₁) / r) := by
    intro u s
    set a₁ : ℂ := (r : ℂ) / (s - 1)
    set a₂ : ℂ := (r : ℂ) / (s - (β₁ : ℂ))
    have h1β : 0 < 1 - β₁ := by linarith
    have hs1_re : (s - 1).re = r := by simp [s]
    have hsβ_re : (s - (β₁ : ℂ)).re = 1 + r - β₁ := by simp [s]
    have hs1_norm : r ≤ ‖s - 1‖ := hs1_re ▸ Complex.re_le_norm (s - 1)
    have hsβ_norm : r ≤ ‖s - (β₁ : ℂ)‖ := by
      have := Complex.re_le_norm (s - (β₁ : ℂ))
      linarith
    have hs1_ne : s - 1 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hs1_norm; linarith
    have hsβ_ne : s - (β₁ : ℂ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hsβ_norm; linarith
    have ha₁ : ‖a₁‖ ≤ 1 := by
      dsimp only [a₁]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_le_one (by linarith)]
      exact hs1_norm
    have ha₂ : ‖a₂‖ ≤ 1 := by
      dsimp only [a₂]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_le_one (by linarith)]
      exact hsβ_norm
    have hdiff_eq : a₁ - a₂ = (r : ℂ) * ((1 - β₁ : ℝ) : ℂ) / ((s - 1) * (s - (β₁ : ℂ))) := by
      dsimp only [a₁, a₂]
      rw [div_sub_div _ _ hs1_ne hsβ_ne]
      push_cast
      congr 1; ring
    have hdiff_bd : ‖a₁ - a₂‖ ≤ (1 - β₁) / r := by
      rw [hdiff_eq, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0, abs_of_pos h1β]
      have hden : r * r ≤ ‖s - 1‖ * ‖s - (β₁ : ℂ)‖ :=
        mul_le_mul hs1_norm hsβ_norm hr0.le (norm_nonneg _)
      calc r * (1 - β₁) / (‖s - 1‖ * ‖s - (β₁ : ℂ)‖)
          ≤ r * (1 - β₁) / (r * r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (1 - β₁) / r := by field_simp [hr0.ne']
    exact (norm_pow_sub_pow_le_mul ha₁ ha₂ m).trans
      (mul_le_mul_of_nonneg_left hdiff_bd (Nat.cast_nonneg m))
  set s₀ : ℂ := ((1 + r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I
  set s₁ : ℂ := ((1 + r : ℝ) : ℂ) + (uS : ℂ) * I
  have hS0 : higherVonMangoldtSum K m r 0 =
      (((r : ℂ) / (s₀ - 1)) ^ m - shiftRatio r 0 (β₁ : ℂ) ^ m) -
        (∑ ρ ∈ S₀, (b ρ : ℂ) * shiftRatio r 0 ρ ^ m) - tail_adj 0 +
        higherGammaZeroError K m r 0 := by
    rw [heq0, hsplit_u 0]
    change (((r : ℂ) / (s₀ - 1)) ^ m -
      (shiftRatio r 0 (β₁ : ℂ) ^ m + (∑ ρ ∈ S₀, (b ρ : ℂ) * shiftRatio r 0 ρ ^ m) + tail_adj 0) +
      higherGammaZeroError K m r 0) = _
    ring
  have hS1 : higherVonMangoldtSum K m r uS =
      (((r : ℂ) / (s₁ - 1)) ^ m - shiftRatio r uS (β₁ : ℂ) ^ m) -
        (∑ ρ ∈ S₁, (b ρ : ℂ) * shiftRatio r uS ρ ^ m) - tail_adj uS +
        higherGammaZeroError K m r uS := by
    rw [heq1, hsplit_u uS]
    change (((r : ℂ) / (s₁ - 1)) ^ m -
      (shiftRatio r uS (β₁ : ℂ) ^ m + (∑ ρ ∈ S₁, (b ρ : ℂ) * shiftRatio r uS ρ ^ m) +
        tail_adj uS) +
      higherGammaZeroError K m r uS) = _
    ring
  have hw₀_sum : (∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k).re =
      (R_max ^ m)⁻¹ * (∑ ρ ∈ S₀, (b ρ : ℂ) * shiftRatio r 0 ρ ^ m).re := by
    have h1 : ∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k =
        (((R_max ^ m)⁻¹ : ℝ) : ℂ) * ∑ ρ ∈ S₀, (b ρ : ℂ) * shiftRatio r 0 ρ ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      dsimp only [w₀]
      rw [← pow_mul, div_pow, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv]
      ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hw₁_sum : (∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k).re =
      (R_max ^ m)⁻¹ * (eφ * ∑ ρ ∈ S₁, (b ρ : ℂ) * shiftRatio r uS ρ ^ m).re := by
    have heφ_pow : Complex.exp (-(θ₀ : ℂ) * I) ^ m = eφ := by
      rw [← Complex.exp_nat_mul]
      dsimp only [eφ, φ]
      congr 1; push_cast; ring
    have h1 : ∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k =
        (((R_max ^ m)⁻¹ : ℝ) : ℂ) * (eφ * ∑ ρ ∈ S₁, (b ρ : ℂ) * shiftRatio r uS ρ ^ m) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      dsimp only [w₁]
      rw [← pow_mul, div_pow, mul_pow, heφ_pow, Complex.ofReal_inv, Complex.ofReal_pow,
        div_eq_mul_inv]
      ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hraw : (∑ ρ ∈ S₀, (b ρ : ℂ) * shiftRatio r 0 ρ ^ m).re +
      (eφ * ∑ ρ ∈ S₁, (b ρ : ℂ) * shiftRatio r uS ρ ^ m).re ≤
      2 * (m : ℝ) * ((1 - β₁) / r) +
        24 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (1 / 2 : ℝ) ^ m +
        (16 + 3500000 * r * (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS)) *
          (1 / 100 : ℝ) ^ m := by
    have hre_split :
        (higherVonMangoldtSum K m r 0).re + (eφ * higherVonMangoldtSum K m r uS).re =
          ((((r : ℂ) / (s₀ - 1)) ^ m - shiftRatio r 0 (β₁ : ℂ) ^ m).re +
            (eφ * (((r : ℂ) / (s₁ - 1)) ^ m - shiftRatio r uS (β₁ : ℂ) ^ m)).re) +
          ((higherGammaZeroError K m r 0).re +
            (eφ * higherGammaZeroError K m r uS).re) +
          ((-tail_adj 0).re + (-(eφ * tail_adj uS)).re) -
          ((∑ ρ ∈ S₀, (b ρ : ℂ) * shiftRatio r 0 ρ ^ m).re +
            (eφ * ∑ ρ ∈ S₁, (b ρ : ℂ) * shiftRatio r uS ρ ^ m).re) := by
      rw [hS0, hS1]
      have hmul : eφ * ((((r : ℂ) / (s₁ - 1)) ^ m - shiftRatio r uS (β₁ : ℂ) ^ m) -
            (∑ ρ ∈ S₁, (b ρ : ℂ) * shiftRatio r uS ρ ^ m) - tail_adj uS +
            higherGammaZeroError K m r uS) =
          eφ * (((r : ℂ) / (s₁ - 1)) ^ m - shiftRatio r uS (β₁ : ℂ) ^ m) -
            eφ * (∑ ρ ∈ S₁, (b ρ : ℂ) * shiftRatio r uS ρ ^ m) -
            eφ * tail_adj uS +
            eφ * higherGammaZeroError K m r uS := by ring
      rw [hmul]
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]
      ring
    have hp0 := (Complex.re_le_norm _).trans (hpole_siegel 0)
    have hp1 : (eφ * (((r : ℂ) / (s₁ - 1)) ^ m - shiftRatio r uS (β₁ : ℂ) ^ m)).re ≤
        (m : ℝ) * ((1 - β₁) / r) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, heφ_norm, one_mul]
      exact hpole_siegel uS
    have hG0 := (Complex.re_le_norm _).trans (norm_higherGammaZeroError_le (K := K) hm2 hr0 hr1 0)
    have hG1 : (eφ * higherGammaZeroError K m r uS).re ≤
        12 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (1 / 2 : ℝ) ^ m := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, heφ_norm, one_mul]
      exact norm_higherGammaZeroError_le (K := K) hm2 hr0 hr1 uS
    have hT0 : (-tail_adj 0).re ≤ (8 + 3500000 * r * L₀) * (1 / 100 : ℝ) ^ m := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_neg]
      exact htail_bd 0
    have hT1 : (-(eφ * tail_adj uS)).re ≤
        (8 + 3500000 * r * logConductorHeight (1 : PrimitiveRayClassCharacter K) uS) *
          (1 / 100 : ℝ) ^ m := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_neg, norm_mul, heφ_norm, one_mul]
      exact htail_bd uS
    linarith
  have hinv_le : R_max⁻¹ ≤ 3 / 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) hRmax_ge
    linarith
  have hinv_pow : (R_max ^ m)⁻¹ ≤ (3 / 2 : ℝ) ^ m := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hinv_le m
  have hhalf_pow : (R_max ^ m)⁻¹ * (1 / 2 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ m := by
    rw [← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) m
  have h100_pow : (R_max ^ m)⁻¹ * (1 / 100 : ℝ) ^ m ≤ (3 / 200 : ℝ) ^ m := by
    rw [← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) m
  have hpos_inv : 0 ≤ (R_max ^ m)⁻¹ := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hraw hpos_inv
  rw [hw₀_sum, hw₁_sum, ← mul_add]
  have hA_nn : 0 ≤ 2 * (m : ℝ) * ((1 - β₁) / r) := by
    have : 0 ≤ 1 - β₁ := by linarith
    positivity
  have hB_nn : 0 ≤ 24 * (Module.finrank ℚ K : ℝ) * r ^ 2 := by positivity
  have hC_nn : 0 ≤ 16 + 3500000 * r *
      (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS) := by
    have hL₀_nn : 0 ≤ L₀ := (lt_trans zero_lt_one (one_lt_logConductorHeight _ _)).le
    have hLu_nn : 0 ≤ logConductorHeight (1 : PrimitiveRayClassCharacter K) uS :=
      (lt_trans zero_lt_one (one_lt_logConductorHeight _ _)).le
    positivity
  calc (R_max ^ m)⁻¹ * ((∑ ρ ∈ S₀, (b ρ : ℂ) * shiftRatio r 0 ρ ^ m).re +
          (eφ * ∑ ρ ∈ S₁, (b ρ : ℂ) * shiftRatio r uS ρ ^ m).re)
      ≤ (R_max ^ m)⁻¹ * (2 * (m : ℝ) * ((1 - β₁) / r) +
          24 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (1 / 2 : ℝ) ^ m +
          (16 + 3500000 * r * (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS)) *
            (1 / 100 : ℝ) ^ m) := hscaled
    _ = (2 * (m : ℝ) * ((1 - β₁) / r)) * (R_max ^ m)⁻¹ +
          (24 * (Module.finrank ℚ K : ℝ) * r ^ 2) * ((R_max ^ m)⁻¹ * (1 / 2 : ℝ) ^ m) +
          (16 + 3500000 * r * (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS)) *
            ((R_max ^ m)⁻¹ * (1 / 100 : ℝ) ^ m) := by ring
    _ ≤ (2 * (m : ℝ) * ((1 - β₁) / r)) * (3 / 2 : ℝ) ^ m +
          (24 * (Module.finrank ℚ K : ℝ) * r ^ 2) * (3 / 4 : ℝ) ^ m +
          (16 + 3500000 * r * (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS)) *
            (3 / 200 : ℝ) ^ m := by
        gcongr
    _ = 2 * ((10 * k : ℕ) : ℝ) * (3 / 2 : ℝ) ^ (10 * k) * ((1 - β₁) / r) +
          24 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (3 / 4 : ℝ) ^ (10 * k) +
          (16 + 3500000 * r * (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS)) *
            (3 / 200 : ℝ) ^ (10 * k) := by ring

/-- Pure real-variable closing step of Deuring–Heilbronn repulsion: converts the power lower
bound from Fejér summation into the logarithmic zero-repulsion inequality. -/
private lemma deuringHeilbronn_algebra_step {Lγ δ β₁ : ℝ} {N : ℕ}
    (hLγ : 0 < Lγ) (hδ : 0 < δ) (hβ₁ : β₁ < 1) (hx_gt : (1 / 20000 : ℝ) < δ * Lγ)
    (hN_le : (N : ℝ) ≤ 12000000 * (δ * Lγ))
    (hmain_x : 500000 * (δ * Lγ) ≤
      40 * (N : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / (2 * δ))) :
    (1 / 60000000 : ℝ) * Real.log ((1 / 6000000000 : ℝ) / ((1 - β₁) * Lγ)) / Lγ ≤ δ := by
  set x : ℝ := δ * Lγ
  have hx_pos : 0 < x := by linarith only [hx_gt]
  have h1sub : 0 < 1 - β₁ := by linarith only [hβ₁]
  have hr_eq : (1 - β₁) / (2 * δ) = (1 - β₁) * Lγ / (2 * x) := by
    dsimp only [x]
    field_simp [hδ.ne', hLγ.ne']
  have hpow_lb : (1 / 6000000000 : ℝ) / ((1 - β₁) * Lγ) ≤ (3 / 2 : ℝ) ^ (10 * N) := by
    have h1 : 500000 * x ≤
        20 * (12000000 * x) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) * Lγ) / x := by
      rw [hr_eq] at hmain_x
      have hNsq : (N : ℝ) ^ 2 ≤ (12000000 * x) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
      have h2 : 40 * (N : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) * Lγ / (2 * x)) =
          20 * (N : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) * Lγ) / x := by
        field_simp [hx_pos.ne']; ring
      rw [h2] at hmain_x
      have h1βL : 0 ≤ (1 - β₁) * Lγ := mul_nonneg h1sub.le hLγ.le
      have h3 : 20 * (N : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) * Lγ) / x ≤
          20 * (12000000 * x) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) * Lγ) / x := by
        gcongr
      exact hmain_x.trans h3
    have h2 : 500000 ≤ 2880000000000000 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) * Lγ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hx_pos.le
      have hrhs : 20 * (12000000 * x) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) * Lγ) / x * x =
          (2880000000000000 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) * Lγ)) * (x * x) := by
        field_simp [hx_pos.ne']; ring
      have hlhs : 500000 * x * x = 500000 * (x * x) := by ring
      rw [hrhs, hlhs] at hmul
      exact le_of_mul_le_mul_right hmul (mul_pos hx_pos hx_pos)
    have hden_pos : 0 < (1 - β₁) * Lγ := mul_pos h1sub hLγ
    rw [div_le_iff₀ hden_pos]
    have h3 : (1 / 6000000000 : ℝ) * 2880000000000000 ≤
        ((3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) * Lγ)) * 2880000000000000 := by
      linarith only [h2]
    exact le_of_mul_le_mul_right h3 (by norm_num)
  have hlog_32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    have hexp : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith only [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h1 := Real.log_le_log (by norm_num) hexp
    rwa [Real.log_exp] at h1
  have hlog_bd : Real.log ((1 / 6000000000 : ℝ) / ((1 - β₁) * Lγ)) ≤ 60000000 * x := by
    have harg_pos : 0 < (1 / 6000000000 : ℝ) / ((1 - β₁) * Lγ) :=
      div_pos (by norm_num) (mul_pos h1sub hLγ)
    have h1 := Real.log_le_log harg_pos hpow_lb
    rw [Real.log_pow] at h1
    have h2 : ((10 * N : ℕ) : ℝ) * Real.log (3 / 2 : ℝ) ≤ 5 * (N : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hlog_32 (by positivity : 0 ≤ 10 * (N : ℝ))
      linarith only [this]
    linarith only [h1, h2, hN_le]
  rw [div_le_iff₀ hLγ]
  dsimp only [x] at hlog_bd
  linarith only [hlog_bd]

/-- Core Deuring–Heilbronn repulsion when `1/2 ≤ ρ₀.re < 1` and `ρ₀ ≠ (β₁ : ℂ)`. -/
private theorem deuringHeilbronn_heckeL_one_of_half_le {β₁ : ℝ}
    (hβ₁ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) (β₁ : ℂ) ≠ 0)
    {ρ₀ : ℂ} (hρ₀ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ₀ ≠ 0)
    (hne : ρ₀ ≠ (β₁ : ℂ)) (hhalf : (1 / 2 : ℝ) ≤ ρ₀.re) :
    (1 / 60000000 : ℝ) *
        Real.log ((1 / 6000000000 : ℝ) /
          ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im)) /
        logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im ≤
      1 - ρ₀.re := by
  classical
  have hβ₁_re := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hβ₁
  simp only [Complex.ofReal_re] at hβ₁_re
  have hρ₀_re := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hρ₀
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter K) 0
  set Lγ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im
  have hL₀_gt : 1 < L₀ := one_lt_logConductorHeight _ 0
  have hL₀_le : L₀ ≤ Lγ := logConductorHeight_zero_le _ ρ₀.im
  have hLγ_gt : 1 < Lγ := lt_of_lt_of_le hL₀_gt hL₀_le
  -- Trivial case: if `1 - β₁ ≥ 1 / (20000 * L₀)`, the logarithm is negative.
  by_cases hnot_siegel : 1 / (20000 * L₀) ≤ 1 - β₁
  · have hprod : (1 / 20000 : ℝ) ≤ (1 - β₁) * Lγ := by
      have h1 : (1 / 20000 : ℝ) ≤ (1 - β₁) * L₀ := by
        have := mul_le_mul_of_nonneg_right hnot_siegel (by linarith only [hL₀_gt] : 0 ≤ L₀)
        have heq : 1 / (20000 * L₀) * L₀ = 1 / 20000 := by
          field_simp [show L₀ ≠ 0 by linarith only [hL₀_gt]]
        linarith only [this, heq]
      nlinarith only [h1, hL₀_le, show 0 < 1 - β₁ by linarith only [hβ₁_re.2]]
    have harg_le : (1 / 6000000000 : ℝ) / ((1 - β₁) * Lγ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [hprod]
    have hlog_le : Real.log ((1 / 6000000000 : ℝ) / ((1 - β₁) * Lγ)) ≤ 0 :=
      Real.log_nonpos (by positivity) harg_le
    have hlhs_le : (1 / 60000000 : ℝ) *
        Real.log ((1 / 6000000000 : ℝ) / ((1 - β₁) * Lγ)) / Lγ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlog_le)
        (by linarith only [hLγ_gt])
    linarith only [hlhs_le, hρ₀_re.2]
  -- Genuine Siegel-zero case: `1 - β₁ < 1 / (20000 * L₀)`.
  push Not at hnot_siegel
  have hβ₁_mult : heckeZeroMult (1 : PrimitiveRayClassCharacter K) (β₁ : ℂ) = 1 :=
    (heckeZeroMult_one_eq_one_of_zeroFree hβ₁ (by simpa using hnot_siegel.le)).2
  have hδ_gt : 1 / (20000 * Lγ) < 1 - ρ₀.re := by
    by_contra hle; push Not at hle
    exact hne (unique_zero_in_zeroFree_heckeL_one hρ₀ hle hβ₁ (by simpa using hnot_siegel.le))
  set δ : ℝ := 1 - ρ₀.re
  have hδ_pos : 0 < δ := by linarith only [hρ₀_re.2]
  have hδ_le : δ ≤ 1 / 2 := by linarith only [hhalf]
  set r : ℝ := 2 * δ
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by linarith only [hδ_le]
  set x : ℝ := δ * Lγ
  have hx_gt : (1 / 20000 : ℝ) < x := by
    have := mul_lt_mul_of_pos_right hδ_gt (by linarith only [hLγ_gt] : 0 < Lγ)
    have heq : 1 / (20000 * Lγ) * Lγ = 1 / 20000 := by
      field_simp [show Lγ ≠ 0 by linarith only [hLγ_gt]]
    linarith only [this, heq]
  obtain ⟨uS, ρS, hρS_m, hρS_neβ, hρS_ball2, hLu_le, hRmax_ge, hmax_all⟩ :=
    exists_rotated_max_zero hρ₀ hne hhalf
  set R_max : ℝ := ‖shiftRatio r uS ρS‖
  have hRmax_pos : 0 < R_max := by linarith only [hRmax_ge]
  set θ₀ : ℝ := (shiftRatio r uS ρS).arg
  set R : ℝ := 100 * r
  set S₀ : Finset ℂ := (heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 R).erase (β₁ : ℂ)
  set S₁ : Finset ℂ := (heckeZeroBall (1 : PrimitiveRayClassCharacter K) uS R).erase (β₁ : ℂ)
  let b : ℂ → ℝ := fun ρ ↦ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)
  let w₀ : ℂ → ℂ := fun ρ ↦ (shiftRatio r 0 ρ / (R_max : ℂ)) ^ 10
  let w₁ : ℂ → ℂ :=
    fun ρ ↦ (Complex.exp (-(θ₀ : ℂ) * I) * shiftRatio r uS ρ / (R_max : ℂ)) ^ 10
  have hw₀ : ∀ ρ ∈ S₀, ‖w₀ ρ‖ ≤ 1 := by
    intro ρ hρ
    have hneβ := (Finset.mem_erase.mp hρ).1
    have hzm := ((mem_heckeZeroBall _ 0 R).mp (Finset.mem_erase.mp hρ).2).1
    dsimp only [w₀]
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRmax_pos]
    exact pow_le_one₀ (by positivity) ((div_le_one hRmax_pos).mpr (hmax_all ρ hzm hneβ).1)
  have hw₁ : ∀ ρ ∈ S₁, ‖w₁ ρ‖ ≤ 1 := by
    intro ρ hρ
    have hneβ := (Finset.mem_erase.mp hρ).1
    have hzm := ((mem_heckeZeroBall _ uS R).mp (Finset.mem_erase.mp hρ).2).1
    dsimp only [w₁]
    rw [norm_pow, norm_div, norm_mul,
      show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hRmax_pos]
    exact pow_le_one₀ (by positivity) ((div_le_one hRmax_pos).mpr (hmax_all ρ hzm hneβ).2)
  have hρS_S₁ : ρS ∈ S₁ := by
    rw [Finset.mem_erase, mem_heckeZeroBall]
    exact ⟨hρS_neβ, hρS_m,
      ((mem_heckeZeroBall _ uS (2 * r)).mp hρS_ball2).2.trans (by linarith only [hr0])⟩
  have hw₁_star : w₁ ρS = 1 := by
    dsimp only [w₁]
    have hpolar : shiftRatio r uS ρS = (R_max : ℂ) * Complex.exp ((θ₀ : ℂ) * I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    have h1 : Complex.exp (-(θ₀ : ℂ) * I) * shiftRatio r uS ρS / (R_max : ℂ) = 1 := by
      rw [hpolar]
      have hexp : Complex.exp (-(θ₀ : ℂ) * I) * Complex.exp ((θ₀ : ℂ) * I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc Complex.exp (-(θ₀ : ℂ) * I) * ((R_max : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) / (R_max : ℂ)
          = (R_max : ℂ) * (Complex.exp (-(θ₀ : ℂ) * I) * Complex.exp ((θ₀ : ℂ) * I)) /
              (R_max : ℂ) := by ring
        _ = 1 := by rw [hexp, mul_one, div_self (Complex.ofReal_ne_zero.mpr hRmax_pos.ne')]
    rw [h1, one_pow]
  have hb_star : 1 ≤ b ρS := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hρS_m)
  have hfreq : ∀ k : ℕ, 1 ≤ k →
      (∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k).re + (∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k).re ≤
        2 * ((10 * k : ℕ) : ℝ) * (3 / 2 : ℝ) ^ (10 * k) * ((1 - β₁) / r) +
          24 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (3 / 4 : ℝ) ^ (10 * k) +
          (16 + 3500000 * r * (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS)) *
            (3 / 200 : ℝ) ^ (10 * k) := fun k hk ↦
    deuringHeilbronn_freq_bound hβ₁_re hβ₁_mult hr0 hr1 uS hRmax_ge θ₀ hk
  -- Step 3: Fejér summation with `N := Nat.ceil (11000000 * x)`.
  set N : ℕ := Nat.ceil (11000000 * x)
  have hN_ge : 11000000 * x ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt : (N : ℝ) < 11000000 * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN_le : (N : ℝ) ≤ 12000000 * x := by linarith only [hN_lt, hx_gt]
  have hfejer0 := fejer_weighted_nonneg S₀ b w₀ (fun _ _ ↦ Nat.cast_nonneg _) hw₀ N
  have hfejer1 := fejer_weighted_bound S₁ b w₁ (fun _ _ ↦ Nat.cast_nonneg _) hw₁
    hρS_S₁ hw₁_star hb_star N
  -- Bound the zero-frequency term `∑_{S₀} b + ∑_{S₁} b ≤ 10000000 * x`.
  have hR_le100 : R ≤ 100 := by dsimp only [R]; linarith only [hr1]
  have hcnt0 : ∑ ρ ∈ S₀, b ρ ≤ 4 + 3051600 * x := by
    have hsub : ∑ ρ ∈ S₀, b ρ ≤
        ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) 0 R, b ρ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
    have hball := sum_heckeZeroMult_ball_le (K := K) 0 (R := R) (α := 100) (by positivity) hR_le100
    have h1 : (108 + 150 * (1 + 100)) * R * L₀ ≤ 3051600 * x := by
      have : (108 + 150 * (1 + 100)) * R * L₀ = 3051600 * δ * L₀ := by
        dsimp only [R, r]; ring
      rw [this]
      nlinarith only [hL₀_le, hδ_pos]
    linarith only [hsub, hball, h1]
  have hcnt1 : ∑ ρ ∈ S₁, b ρ ≤ 4 + 6103200 * x := by
    have hsub : ∑ ρ ∈ S₁, b ρ ≤
        ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) uS R, b ρ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
    have hball := sum_heckeZeroMult_ball_le (K := K) uS (R := R) (α := 100) (by positivity) hR_le100
    have h1 : (108 + 150 * (1 + 100)) * R *
        logConductorHeight (1 : PrimitiveRayClassCharacter K) uS ≤ 6103200 * x := by
      have : (108 + 150 * (1 + 100)) * R *
          logConductorHeight (1 : PrimitiveRayClassCharacter K) uS =
          3051600 * δ * logConductorHeight (1 : PrimitiveRayClassCharacter K) uS := by
        dsimp only [R, r]; ring
      rw [this]
      nlinarith only [hLu_le, hδ_pos]
    linarith only [hsub, hball, h1]
  have hzero_freq : (∑ ρ ∈ S₀, b ρ) + (∑ ρ ∈ S₁, b ρ) ≤ 10000000 * x := by
    linarith only [hcnt0, hcnt1, hx_gt]
  -- Bound the Fejér-weighted sum over `k ∈ Icc 1 N`.
  have hGamma_coeff : 24 * (Module.finrank ℚ K : ℝ) * r ^ 2 ≤ 48 * x := by
    have hdeg := finrank_le_logConductorHeight (K := K) ρ₀.im
    have hr_sq : r ^ 2 ≤ r := by nlinarith only [hr0, hr1]
    have : 24 * (Module.finrank ℚ K : ℝ) * r ^ 2 ≤ 24 * Lγ * r := by
      calc 24 * (Module.finrank ℚ K : ℝ) * r ^ 2
          ≤ 24 * Lγ * r ^ 2 := by gcongr
        _ ≤ 24 * Lγ * r := by gcongr
    dsimp only [r, x] at this ⊢
    linarith only [this]
  have hTail_coeff :
      16 + 3500000 * r * (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS) ≤
        22000000 * x := by
    have h1 : 3500000 * r * (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS) ≤
        21000000 * x := by
      have hLsum : L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS ≤ 3 * Lγ := by
        linarith only [hL₀_le, hLu_le]
      dsimp only [r, x]
      nlinarith only [hLsum, hδ_pos]
    linarith only [h1, hx_gt]
  have hweight_bounds : ∀ k ∈ Finset.Icc 1 N,
      0 ≤ 1 - (k : ℝ) / ((N : ℝ) + 1) ∧ 1 - (k : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
    intro k hk
    obtain ⟨_, hkN⟩ := Finset.mem_Icc.mp hk
    have hkn : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    have hdiv_le : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hkn]
    have hdiv_nn : 0 ≤ (k : ℝ) / ((N : ℝ) + 1) := by positivity
    exact ⟨by linarith only [hdiv_le], by linarith only [hdiv_nn]⟩
  have hsum_k_le :
      2 * ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) *
        ((∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k).re + (∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k).re) ≤
      40 * (N : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) + 21 * x := by
    have hterm : ∀ k ∈ Finset.Icc 1 N,
        (1 - (k : ℝ) / ((N : ℝ) + 1)) *
          ((∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k).re + (∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k).re) ≤
        20 * (N : ℝ) * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) +
          48 * x * ((3 / 4 : ℝ) ^ 10) ^ k +
          22000000 * x * ((3 / 200 : ℝ) ^ 10) ^ k := by
      intro k hk
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      obtain ⟨hw0, hw1⟩ := hweight_bounds k hk
      have hf := hfreq k hk1
      have h1 : 2 * ((10 * k : ℕ) : ℝ) * (3 / 2 : ℝ) ^ (10 * k) * ((1 - β₁) / r) ≤
          20 * (N : ℝ) * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) := by
        have hk_le : ((10 * k : ℕ) : ℝ) ≤ 10 * (N : ℝ) := by
          push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkN) (by norm_num)
        have hpow_le : (3 / 2 : ℝ) ^ (10 * k) ≤ (3 / 2 : ℝ) ^ (10 * N) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpos_r : 0 ≤ (1 - β₁) / r := div_nonneg (by linarith only [hβ₁_re.2]) hr0.le
        calc 2 * ((10 * k : ℕ) : ℝ) * (3 / 2 : ℝ) ^ (10 * k) * ((1 - β₁) / r)
            ≤ 2 * (10 * (N : ℝ)) * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) := by gcongr
          _ = 20 * (N : ℝ) * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) := by ring
      have h2 : 24 * (Module.finrank ℚ K : ℝ) * r ^ 2 * (3 / 4 : ℝ) ^ (10 * k) ≤
          48 * x * ((3 / 4 : ℝ) ^ 10) ^ k := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_right hGamma_coeff (by positivity)
      have h3 : (16 + 3500000 * r *
            (L₀ + logConductorHeight (1 : PrimitiveRayClassCharacter K) uS)) *
            (3 / 200 : ℝ) ^ (10 * k) ≤
          22000000 * x * ((3 / 200 : ℝ) ^ 10) ^ k := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_right hTail_coeff (by positivity)
      have hsum_pos : 0 ≤ 20 * (N : ℝ) * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) +
          48 * x * ((3 / 4 : ℝ) ^ 10) ^ k +
          22000000 * x * ((3 / 200 : ℝ) ^ 10) ^ k := by
        have : 0 ≤ 1 - β₁ := by linarith only [hβ₁_re.2]
        positivity
      calc (1 - (k : ℝ) / ((N : ℝ) + 1)) *
            ((∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k).re + (∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k).re)
          ≤ (1 - (k : ℝ) / ((N : ℝ) + 1)) *
              (20 * (N : ℝ) * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) +
                48 * x * ((3 / 4 : ℝ) ^ 10) ^ k +
                22000000 * x * ((3 / 200 : ℝ) ^ 10) ^ k) :=
            mul_le_mul_of_nonneg_left (by linarith only [hf, h1, h2, h3]) hw0
        _ ≤ 1 * (20 * (N : ℝ) * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) +
              48 * x * ((3 / 4 : ℝ) ^ 10) ^ k +
              22000000 * x * ((3 / 200 : ℝ) ^ 10) ^ k) :=
            mul_le_mul_of_nonneg_right hw1 hsum_pos
        _ = _ := one_mul _
    have hsum_all := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
    have hq1_le : (3 / 4 : ℝ) ^ 10 ≤ 1 / 10 := by norm_num
    have hq2_le : (3 / 200 : ℝ) ^ 10 ≤ 1 / 1000000000 := by norm_num
    have hgeom1 : ∑ k ∈ Finset.Icc 1 N, ((3 / 4 : ℝ) ^ 10) ^ k ≤ 1 / 5 :=
      (sum_Icc_pow_le_two_mul (by positivity) (by linarith only [hq1_le]) N).trans
        (by linarith only [hq1_le])
    have hgeom2 : ∑ k ∈ Finset.Icc 1 N, ((3 / 200 : ℝ) ^ 10) ^ k ≤ 2 / 1000000000 :=
      (sum_Icc_pow_le_two_mul (by positivity) (by linarith only [hq2_le]) N).trans
        (by linarith only [hq2_le])
    have h1 : 48 * x * ∑ k ∈ Finset.Icc 1 N, ((3 / 4 : ℝ) ^ 10) ^ k ≤ 10 * x := by
      have := mul_le_mul_of_nonneg_left hgeom1 (by positivity : 0 ≤ 48 * x)
      linarith only [this, hx_gt]
    have h2 : 22000000 * x * ∑ k ∈ Finset.Icc 1 N, ((3 / 200 : ℝ) ^ 10) ^ k ≤ (1 / 2) * x := by
      have := mul_le_mul_of_nonneg_left hgeom2 (by positivity : 0 ≤ 22000000 * x)
      linarith only [this, hx_gt]
    have hconst : (N : ℝ) * (20 * (N : ℝ) * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r)) =
        20 * (N : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) := by ring
    linarith only [hsum_all, h1, h2, hconst]
  -- Combine Fejér inequalities and solve for `x = δ * Lγ`.
  have hcombine : (N : ℝ) + 1 ≤
      (∑ ρ ∈ S₀, b ρ) + (∑ ρ ∈ S₁, b ρ) +
        2 * ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) *
          ((∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k).re + (∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k).re) := by
    have hadd : (∑ k ∈ Finset.Icc 1 N,
          (1 - (k : ℝ) / ((N : ℝ) + 1)) * (∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k).re) +
        (∑ k ∈ Finset.Icc 1 N,
          (1 - (k : ℝ) / ((N : ℝ) + 1)) * (∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k).re) =
        ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) *
          ((∑ ρ ∈ S₀, (b ρ : ℂ) * w₀ ρ ^ k).re + (∑ ρ ∈ S₁, (b ρ : ℂ) * w₁ ρ ^ k).re) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith only [hfejer0, hfejer1, hadd]
  have hmain_x : 500000 * x ≤ 40 * (N : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (10 * N) * ((1 - β₁) / r) := by
    linarith only [hcombine, hzero_freq, hsum_k_le, hN_ge, hx_gt]
  exact deuringHeilbronn_algebra_step (by linarith only [hLγ_gt]) hδ_pos hβ₁_re.2 hx_gt hN_le
    hmain_x


/-- **Deuring–Heilbronn zero repulsion** for `ζ_K = heckeL 1`:
if `β₁ : ℝ` is a real zero of `entireHeckeL 1` and `ρ₀` is any zero of `entireHeckeL 1`
distinct from `β₁` and `1 - β₁`, then
`(1 / 60000000) * Real.log ((1 / 6000000000) / ((1 - β₁) * L(ρ₀.im))) / L(ρ₀.im) ≤
  min (1 - ρ₀.re) ρ₀.re`. -/
theorem deuringHeilbronn_heckeL_one {β₁ : ℝ}
    (hβ₁ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) (β₁ : ℂ) ≠ 0)
    {ρ₀ : ℂ} (hρ₀ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ₀ ≠ 0)
    (hne₁ : ρ₀ ≠ (β₁ : ℂ)) (hne₂ : ρ₀ ≠ ((1 - β₁ : ℝ) : ℂ)) :
    (1 / 60000000 : ℝ) *
        Real.log ((1 / 6000000000 : ℝ) /
          ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im)) /
        logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im ≤
      min (1 - ρ₀.re) ρ₀.re := by
  by_cases hhalf : (1 / 2 : ℝ) ≤ ρ₀.re
  · rw [min_eq_left (by linarith)]
    exact deuringHeilbronn_heckeL_one_of_half_le hβ₁ hρ₀ hne₁ hhalf
  · push Not at hhalf
    rw [min_eq_right (by linarith)]
    have h1sub : heckeZeroMult (1 : PrimitiveRayClassCharacter K) (1 - ρ₀) ≠ 0 := by
      rw [heckeZeroMult_one_sub, PrimitiveRayClassCharacter.inv_one]
      exact hρ₀
    have hne' : 1 - ρ₀ ≠ (β₁ : ℂ) := fun h ↦ hne₂ (by push_cast; linear_combination -h)
    have hhalf' : (1 / 2 : ℝ) ≤ (1 - ρ₀).re := by simp; linarith
    have him' : (1 - ρ₀).im = -ρ₀.im := by simp
    have hre' : 1 - (1 - ρ₀).re = ρ₀.re := by simp
    have hbd := deuringHeilbronn_heckeL_one_of_half_le hβ₁ h1sub hne' hhalf'
    rwa [him', logConductorHeight_neg, hre'] at hbd

end TauCeti.LFunctions

end
