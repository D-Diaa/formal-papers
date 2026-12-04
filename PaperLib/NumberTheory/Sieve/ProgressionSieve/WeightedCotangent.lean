/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.PreissmannMaximal
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.PeriodicCotangent

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Periodic Cosecant Kernels and the Montgomery–Vaughan Weighted Additive Large Sieve

This module completes the proof of Montgomery and Vaughan's weighted additive large sieve
inequality with per-index denominators `N + (3 / 2) * (δ r)⁻¹` (Montgomery–Vaughan 1973,
*Mathematika* 20, 119–134, Theorem 1 and Lemma 1; Preissmann 1984, *Enseign. Math.* 30, 95–113):

1. **Periodic cosecant Hilbert kernel and frequency-doubled Hilbert inequalities**:
   defining `periodicCscKernel` and doubling frequencies via `θ(r, false) = α_r / 2` and
   `θ(r, true) = (α_r + 1) / 2` with `cot(x) - cot(x - π / 2) = 2 csc(2 x)`, we deduce
   `weighted_cosecant_hilbert_bilinear_le` and `weighted_cosecant_hilbert_le` with constant `3 / 2`
   from `weighted_periodic_cotangent_hilbert_le`.
2. **Montgomery–Vaughan weighted dual and primal additive large sieve inequalities**:
   expanding `∑_{n ∈ Ioc M (M + N)} ‖∑_{r ∈ R} u_r e(n α_r)‖²` into diagonal plus two phase-shifted
   cosecant forms gives `weighted_dual_additive_large_sieve`, and finite-dimensional Cauchy–Schwarz
   duality yields `weighted_additive_large_sieve_mv` unconditionally for all `N : ℕ`.
3. **Per-index spacing witnesses and sharpness of the `(δ r)⁻¹` weight**:
   `isPerIndexSpacedModOne_two_point`, `exists_nonuniform_isPerIndexSpacedModOne_fin_three`,
   `weighted_additive_large_sieve_unbounded_two_point`, and
   `weighted_additive_large_sieve_unbounded_clustered` show that no bounded constant `B` can
   replace `(3 / 2) * (δ r)⁻¹` on clustered modulo-`1` frequency families.

## Main declarations

* `ProgressionSieve.periodicCscKernel`, `ProgressionSieve.periodicCscKernel_self`,
  `ProgressionSieve.periodicCscKernel_of_ne`, `ProgressionSieve.periodicCscKernel_swap`,
  `ProgressionSieve.periodicCscKernel_neg`, `ProgressionSieve.periodicCscKernel_half_fin_two`.
* `ProgressionSieve.weighted_cosecant_hilbert_bilinear_le`,
  `ProgressionSieve.weighted_cosecant_hilbert_le`.
* `ProgressionSieve.weighted_dual_additive_large_sieve`,
  `ProgressionSieve.weighted_additive_large_sieve_mv`.
* `ProgressionSieve.isPerIndexSpacedModOne_two_point`,
  `ProgressionSieve.exists_nonuniform_isPerIndexSpacedModOne_fin_three`,
  `ProgressionSieve.weighted_additive_large_sieve_unbounded_two_point`,
  `ProgressionSieve.weighted_additive_large_sieve_unbounded_clustered`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### 1. Periodic Cosecant Kernel and Weighted Cosecant Hilbert Inequalities -/

private lemma wc_distNearestInt_eq (β : ℝ) : distNearestInt β = |β - round β| := rfl

private lemma wc_distNearestInt_le_abs_sub_int (β : ℝ) (k : ℤ) :
    distNearestInt β ≤ |β - (k : ℝ)| := by
  rw [wc_distNearestInt_eq]
  exact round_le β k

private lemma wc_sieveAddExp_eq (x : ℝ) :
    sieveAddExp x = Complex.exp (2 * Real.pi * Complex.I * x) := rfl

private lemma wc_sieveTrigPoly_eq (c : ℤ → ℂ) (M : ℤ) (N : ℕ) (α : ℝ) :
    sieveTrigPoly c M N α =
      ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), c n * sieveAddExp ((n : ℝ) * α) := rfl

/-- The periodic cosecant Hilbert kernel `(sin(π(α_r - α_s)))⁻¹` for `r ≠ s`, guarded to `0` on
the diagonal `r = s`. -/
@[expose]
def periodicCscKernel {ι : Type*} (α : ι → ℝ) (r s : ι) : ℝ := by
  classical
  exact if r = s then 0 else (Real.sin (Real.pi * (α r - α s)))⁻¹

/-- On the diagonal `r = s`, `periodicCscKernel α r r = 0`. -/
@[scoped simp]
theorem periodicCscKernel_self {ι : Type*} (α : ι → ℝ) (r : ι) :
    periodicCscKernel α r r = 0 := by
  classical
  simp [periodicCscKernel]

/-- Off the diagonal `r ≠ s`, `periodicCscKernel α r s = (sin(π(α_r - α_s)))⁻¹`. -/
theorem periodicCscKernel_of_ne {ι : Type*} (α : ι → ℝ) {r s : ι} (h : r ≠ s) :
    periodicCscKernel α r s = (Real.sin (Real.pi * (α r - α s)))⁻¹ := by
  classical
  simp [periodicCscKernel, h]

/-- Skew-symmetry `periodicCscKernel α s r = -periodicCscKernel α r s`. -/
theorem periodicCscKernel_swap {ι : Type*} (α : ι → ℝ) (r s : ι) :
    periodicCscKernel α s r = -periodicCscKernel α r s := by
  by_cases h : r = s
  · subst h
    simp
  · rw [periodicCscKernel_of_ne α (Ne.symm h), periodicCscKernel_of_ne α h,
      show Real.pi * (α s - α r) = -(Real.pi * (α r - α s)) by ring, Real.sin_neg, inv_neg]

/-- Negating the frequency family negates `periodicCscKernel`. -/
theorem periodicCscKernel_neg {ι : Type*} (α : ι → ℝ) (r s : ι) :
    periodicCscKernel (-α) r s = -periodicCscKernel α r s := by
  by_cases h : r = s
  · subst h
    simp
  · rw [periodicCscKernel_of_ne (-α) h, periodicCscKernel_of_ne α h, Pi.neg_apply, Pi.neg_apply,
      show Real.pi * (-α r - -α s) = -(Real.pi * (α r - α s)) by ring, Real.sin_neg, inv_neg]

/-- Concrete evaluation on `(0, 1 / 2)` (`Fin 2`): `periodicCscKernel (i ↦ i / 2) 1 0 = 1`. -/
theorem periodicCscKernel_half_fin_two :
    periodicCscKernel (fun i : Fin 2 ↦ (i.val : ℝ) / 2) 1 0 = 1 := by
  rw [periodicCscKernel_of_ne _ (by decide)]
  norm_num
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]

private lemma wc_cotKernel_doubled_sub {κ : Type*} (α : κ → ℝ)
    (hsin : ∀ ⦃r s : κ⦄, r ≠ s → Real.sin (Real.pi * (α r - α s)) ≠ 0) (r s : κ) :
    let θ : κ × Bool → ℝ := fun p ↦ if p.2 then (α p.1 + 1) / 2 else α p.1 / 2
    periodicCotKernel θ (r, false) (s, false) - periodicCotKernel θ (r, false) (s, true) =
        2 * periodicCscKernel α r s ∧
      periodicCotKernel θ (r, true) (s, false) - periodicCotKernel θ (r, true) (s, true) =
        -(2 * periodicCscKernel α r s) := by
  intro θ
  by_cases hrs : r = s
  · subst hrs
    have h01 : (r, false) ≠ (r, true) := by simp
    have h10 : (r, true) ≠ (r, false) := by simp
    rw [periodicCotKernel_self, periodicCotKernel_self, periodicCscKernel_self, mul_zero,
      periodicCotKernel_of_ne θ h01, periodicCotKernel_of_ne θ h10]
    dsimp [θ]
    rw [show Real.pi * (α r / 2 - (α r + 1) / 2) = -(Real.pi / 2) by ring,
      show Real.pi * ((α r + 1) / 2 - α r / 2) = Real.pi / 2 by ring,
      Real.cos_neg, Real.cos_pi_div_two]
    simp
  · have hff : (r, false) ≠ (s, false) := fun h ↦ hrs (Prod.ext_iff.mp h).1
    have hft : (r, false) ≠ (s, true) := fun h ↦ hrs (Prod.ext_iff.mp h).1
    have htf : (r, true) ≠ (s, false) := fun h ↦ hrs (Prod.ext_iff.mp h).1
    have htt : (r, true) ≠ (s, true) := fun h ↦ hrs (Prod.ext_iff.mp h).1
    rw [periodicCotKernel_of_ne θ hff, periodicCotKernel_of_ne θ hft, periodicCotKernel_of_ne θ htf,
      periodicCotKernel_of_ne θ htt, periodicCscKernel_of_ne α hrs]
    dsimp [θ]
    set x : ℝ := Real.pi * (α r - α s) / 2
    have h2x : 2 * x = Real.pi * (α r - α s) := by
      dsimp [x]
      ring
    have hsin2 : Real.sin (2 * x) ≠ 0 := h2x ▸ hsin hrs
    have hsx : Real.sin x ≠ 0 := fun h0 ↦ hsin2 (by rw [Real.sin_two_mul, h0, mul_zero, zero_mul])
    have hcx : Real.cos x ≠ 0 := fun h0 ↦ hsin2 (by rw [Real.sin_two_mul, h0, mul_zero])
    rw [show Real.pi * (α r / 2 - α s / 2) = x by
        dsimp [x]
        ring,
      show Real.pi * (α r / 2 - (α s + 1) / 2) = x - Real.pi / 2 by
        dsimp [x]
        ring,
      show Real.pi * ((α r + 1) / 2 - (α s + 1) / 2) = x by
        dsimp [x]
        ring,
      show Real.pi * ((α r + 1) / 2 - α s / 2) = x + Real.pi / 2 by
        dsimp [x]
        ring,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, ← h2x, Real.sin_two_mul]
    constructor
    · field_simp [hsx, hcx]
      linarith [Real.cos_sq_add_sin_sq x]
    · field_simp [hsx, hcx]
      linarith [Real.cos_sq_add_sin_sq x]

/-- **Weighted periodic cosecant Hilbert inequality (sesquilinear form)** (Montgomery–Vaughan 1973,
Lemma 1): for any per-index modulo-`1` spaced family `(δ, α)`, finite set `R`, and `u, v : ι → ℂ`,
the off-diagonal cosecant form is bounded by
`(3 / 2) * (∑_{r ∈ R} δ_r⁻¹ ‖u_r‖²)^{1/2} * (∑_{s ∈ R} δ_s⁻¹ ‖v_s‖²)^{1/2}`. -/
theorem weighted_cosecant_hilbert_bilinear_le {ι : Type*} [DecidableEq ι]
    {δ α : ι → ℝ} (hα : IsPerIndexSpacedModOne δ α) (R : Finset ι) (u v : ι → ℂ) :
    ‖∑ r ∈ R, ∑ s ∈ R.erase r, u r * star (v s) * (periodicCscKernel α r s : ℂ)‖ ≤
      (3 / 2 : ℝ) * (∑ r ∈ R, (δ r)⁻¹ * ‖u r‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ s ∈ R, (δ s)⁻¹ * ‖v s‖ ^ 2) ^ (1 / 2 : ℝ) := by
  let θ : ι × Bool → ℝ := fun p ↦ if p.2 then (α p.1 + 1) / 2 else α p.1 / 2
  let η : ι × Bool → ℝ := fun p ↦ δ p.1 / 2
  have hθ : IsPerIndexSpacedModOne η θ := by
    refine ⟨fun p ↦ ⟨half_pos (hα.1 p.1).1, by
      dsimp [η]
      linarith [(hα.1 p.1).2]⟩, fun p q hpq ↦ ?_⟩
    dsimp only
    rcases p with ⟨r, br⟩
    rcases q with ⟨s, bs⟩
    by_cases hrs : r = s
    · subst hrs
      have hbr : br ≠ bs := fun h ↦ hpq (congrArg (Prod.mk r) h)
      have hdist : distNearestInt (θ (r, br) - θ (r, bs)) = 1 / 2 := by
        have hhalf : distNearestInt (1 / 2) = 1 / 2 := by
          rw [distNearestInt_eq_abs_of_abs_le_half (by norm_num)]
          norm_num
        cases br
        · cases bs
          · exact absurd rfl hbr
          · dsimp [θ]
            rw [show α r / 2 - (α r + 1) / 2 = -(1 / 2) by ring, distNearestInt_neg, hhalf]
        · cases bs
          · dsimp [θ]
            rw [show (α r + 1) / 2 - α r / 2 = 1 / 2 by ring, hhalf]
          · exact absurd rfl hbr
      dsimp [η]
      rw [max_self, hdist]
      linarith [(hα.1 r).2]
    · let k : ℤ := (if br then 1 else 0) - (if bs then 1 else 0)
      have h2diff : 2 * (θ (r, br) - θ (s, bs)) = α r - α s + (k : ℝ) := by
        cases br
        · cases bs
          · dsimp [θ, k]
            ring
          · dsimp [θ, k]
            ring
        · cases bs
          · dsimp [θ, k]
            ring
          · dsimp [θ, k]
            ring
      set m : ℤ := round (θ (r, br) - θ (s, bs))
      set km : ℤ := 2 * m - k
      have hle : max (δ r) (δ s) ≤ 2 * distNearestInt (θ (r, br) - θ (s, bs)) := by
        have hstep : 2 * distNearestInt (θ (r, br) - θ (s, bs)) =
            |(α r - α s) - (km : ℝ)| := by
          rw [wc_distNearestInt_eq, ← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul]
          congr 1
          dsimp [km]
          push_cast
          linarith
        rw [hstep]
        exact (hα.2 hrs).trans (wc_distNearestInt_le_abs_sub_int (α r - α s) km)
      dsimp [η]
      rcases le_total (δ r) (δ s) with h | h
      · rw [max_eq_right (by linarith)]
        rw [max_eq_right h] at hle
        linarith
      · rw [max_eq_left (by linarith)]
        rw [max_eq_left h] at hle
        linarith
  let R2 : Finset (ι × Bool) := R ×ˢ Finset.univ
  let U : ι × Bool → ℂ := fun p ↦ if p.2 then -u p.1 else u p.1
  let V : ι × Bool → ℂ := fun p ↦ if p.2 then -v p.1 else v p.1
  have hcot := weighted_periodic_cotangent_hilbert_le hθ R2 U V
  have hsin : ∀ ⦃r s : ι⦄, r ≠ s → Real.sin (Real.pi * (α r - α s)) ≠ 0 := fun r s hrs ↦
    sin_pi_ne_zero_of_distNearestInt_pos
      ((hα.1 r).1.trans_le ((le_max_left _ _).trans (hα.2 hrs)))
  have hlhs_R2 : ∑ p ∈ R2, ∑ q ∈ R2.erase p, U p * star (V q) * (periodicCotKernel θ p q : ℂ) =
      4 * ∑ r ∈ R, ∑ s ∈ R.erase r, u r * star (v s) * (periodicCscKernel α r s : ℂ) := by
    have hfull_R2 : ∑ p ∈ R2, ∑ q ∈ R2.erase p, U p * star (V q) * (periodicCotKernel θ p q : ℂ) =
        ∑ p ∈ R2, ∑ q ∈ R2, U p * star (V q) * (periodicCotKernel θ p q : ℂ) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [← Finset.add_sum_erase R2 _ hp, periodicCotKernel_self, Complex.ofReal_zero,
          mul_zero, zero_add]
    have hfull_R : ∑ r ∈ R, ∑ s ∈ R.erase r, u r * star (v s) * (periodicCscKernel α r s : ℂ) =
        ∑ r ∈ R, ∑ s ∈ R, u r * star (v s) * (periodicCscKernel α r s : ℂ) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [← Finset.add_sum_erase R _ hr, periodicCscKernel_self, Complex.ofReal_zero,
          mul_zero, zero_add]
    rw [hfull_R2, hfull_R]
    dsimp only [R2]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_bool, Finset.sum_product, Finset.sum_product, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    obtain ⟨hd0, hd1⟩ := wc_cotKernel_doubled_sub α hsin r s
    have hd0C : (periodicCotKernel θ (r, false) (s, false) : ℂ) -
        (periodicCotKernel θ (r, false) (s, true) : ℂ) =
        2 * (periodicCscKernel α r s : ℂ) := by exact_mod_cast hd0
    have hd1C : (periodicCotKernel θ (r, true) (s, false) : ℂ) -
        (periodicCotKernel θ (r, true) (s, true) : ℂ) =
        -(2 * (periodicCscKernel α r s : ℂ)) := by exact_mod_cast hd1
    dsimp only [U, V]
    rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ite_eq_left rfl,
      ite_eq_right Bool.false_ne_true, star_neg]
    calc (-u r * -star (v s) * (periodicCotKernel θ (r, true) (s, true) : ℂ) +
            -u r * star (v s) * (periodicCotKernel θ (r, true) (s, false) : ℂ)) +
          (u r * -star (v s) * (periodicCotKernel θ (r, false) (s, true) : ℂ) +
            u r * star (v s) * (periodicCotKernel θ (r, false) (s, false) : ℂ))
        = u r * star (v s) *
            (((periodicCotKernel θ (r, false) (s, false) : ℂ) -
                (periodicCotKernel θ (r, false) (s, true) : ℂ)) -
              ((periodicCotKernel θ (r, true) (s, false) : ℂ) -
                (periodicCotKernel θ (r, true) (s, true) : ℂ))) := by ring
      _ = 4 * (u r * star (v s) * (periodicCscKernel α r s : ℂ)) := by
          rw [hd0C, hd1C]
          ring
  have hnorm_pair : ∀ w : ι → ℂ,
      ∑ p ∈ R2, (η p)⁻¹ * ‖(if p.2 then -w p.1 else w p.1)‖ ^ 2 =
        4 * ∑ r ∈ R, (δ r)⁻¹ * ‖w r‖ ^ 2 := fun w ↦ by
    dsimp only [R2, η]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_bool]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, norm_neg, inv_div, div_eq_mul_inv]
    ring
  rw [hlhs_R2, norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num,
    show ∑ p ∈ R2, (η p)⁻¹ * ‖U p‖ ^ 2 = 4 * ∑ r ∈ R, (δ r)⁻¹ * ‖u r‖ ^ 2 from hnorm_pair u,
    show ∑ q ∈ R2, (η q)⁻¹ * ‖V q‖ ^ 2 = 4 * ∑ s ∈ R, (δ s)⁻¹ * ‖v s‖ ^ 2 from hnorm_pair v]
    at hcot
  simp only [← Real.sqrt_eq_rpow] at hcot ⊢
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = (2 : ℝ) by norm_num] at hcot
  linarith

/-- **Weighted periodic cosecant Hilbert inequality** (Montgomery–Vaughan 1973, Lemma 1):
for any per-index modulo-`1` spaced family `(δ, α)`, finite set `R`, and `u : ι → ℂ`,
`‖∑_{r ∈ R} ∑_{s ∈ R \ {r}} u_r conj(u_s) csc(π(α_r - α_s))‖ ≤ (3 / 2) ∑_{r ∈ R} δ_r⁻¹ ‖u_r‖²`. -/
theorem weighted_cosecant_hilbert_le {ι : Type*} [DecidableEq ι]
    {δ α : ι → ℝ} (hα : IsPerIndexSpacedModOne δ α) (R : Finset ι) (u : ι → ℂ) :
    ‖∑ r ∈ R, ∑ s ∈ R.erase r, u r * star (u s) * (periodicCscKernel α r s : ℂ)‖ ≤
      (3 / 2 : ℝ) * ∑ r ∈ R, (δ r)⁻¹ * ‖u r‖ ^ 2 := by
  have h := weighted_cosecant_hilbert_bilinear_le hα R u u
  have hnn : 0 ≤ ∑ r ∈ R, (δ r)⁻¹ * ‖u r‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (inv_nonneg.mpr (hα.1 r).1.le) (sq_nonneg _)
  refine h.trans_eq ?_
  rw [← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt hnn]

/-! ### 2. Montgomery–Vaughan Weighted Dual and Primal Additive Large Sieve Inequalities -/

private lemma wc_norm_sieveAddExp (x : ℝ) : ‖sieveAddExp x‖ = 1 := by
  rw [wc_sieveAddExp_eq, show (2 : ℂ) * Real.pi * Complex.I * x =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma wc_star_sieveAddExp (x : ℝ) : star (sieveAddExp x) = sieveAddExp (-x) := by
  change starRingEnd ℂ (sieveAddExp x) = sieveAddExp (-x)
  rw [wc_sieveAddExp_eq, wc_sieveAddExp_eq,
    show (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast
      ring,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  push_cast
  ring

private lemma wc_two_I_sin_mul_sum_Ioc_sieveAddExp (M : ℤ) (N : ℕ) (β : ℝ) :
    2 * Complex.I * (Real.sin (Real.pi * β) : ℂ) *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), sieveAddExp ((n : ℝ) * β) =
      sieveAddExp (((M : ℝ) + (N : ℝ) + 1 / 2) * β) -
        sieveAddExp (((M : ℝ) + 1 / 2) * β) := by
  have hsin_exp : (2 : ℂ) * Complex.I * (Real.sin (Real.pi * β) : ℂ) =
      sieveAddExp (β / 2) - sieveAddExp (-(β / 2)) := by
    rw [wc_sieveAddExp_eq, wc_sieveAddExp_eq,
      show (2 : ℂ) * Real.pi * Complex.I * ((β / 2 : ℝ) : ℂ) =
        ((Real.pi * β : ℝ) : ℂ) * Complex.I by
          push_cast
          ring,
      show (2 : ℂ) * Real.pi * Complex.I * ((-(β / 2) : ℝ) : ℂ) =
        -((Real.pi * β : ℝ) : ℂ) * Complex.I by
          push_cast
          ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [hsin_exp, Finset.mul_sum]
  induction N with
  | zero => simp
  | succ N ih =>
    have hins : Finset.Ioc M (M + ((N + 1 : ℕ) : ℤ)) =
        insert (M + (N : ℤ) + 1) (Finset.Ioc M (M + (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : M + (N : ℤ) + 1 ∉ Finset.Ioc M (M + (N : ℤ)) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hins, Finset.sum_insert hnot, ih]
    have hstep : (sieveAddExp (β / 2) - sieveAddExp (-(β / 2))) *
        sieveAddExp (((M + (N : ℤ) + 1 : ℤ) : ℝ) * β) =
        sieveAddExp (((M : ℝ) + ((N + 1 : ℕ) : ℝ) + 1 / 2) * β) -
          sieveAddExp (((M : ℝ) + (N : ℝ) + 1 / 2) * β) := by
      rw [sub_mul, ← sieveAddExp_add, ← sieveAddExp_add]
      congr 2
      · push_cast
        ring
      · push_cast
        ring
    rw [hstep]
    ring

/-- **Weighted dual additive large sieve inequality** (Montgomery–Vaughan 1973, Theorem 1 dual):
for any per-index modulo-`1` spaced family `(δ, α)`, finite set `R`, `M : ℤ`, `N : ℕ`, and
`u : ι → ℂ`,
`∑_{n = M + 1}^{M + N} ‖∑_{r ∈ R} u_r e(n α_r)‖² ≤ ∑_{r ∈ R} (N + (3 / 2) δ_r⁻¹) ‖u_r‖²`. -/
theorem weighted_dual_additive_large_sieve {ι : Type*}
    {δ α : ι → ℝ} (hα : IsPerIndexSpacedModOne δ α)
    (R : Finset ι) (M : ℤ) (N : ℕ) (u : ι → ℂ) :
    ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        ‖∑ r ∈ R, u r * sieveAddExp ((n : ℝ) * α r)‖ ^ 2 ≤
      ∑ r ∈ R, ((N : ℝ) + (3 / 2 : ℝ) * (δ r)⁻¹) * ‖u r‖ ^ 2 := by
  classical
  let A : ℝ := (M : ℝ) + (N : ℝ) + 1 / 2
  let B : ℝ := (M : ℝ) + 1 / 2
  let x₁ : ι → ℂ := fun r ↦ u r * sieveAddExp (A * α r)
  let x₂ : ι → ℂ := fun r ↦ u r * sieveAddExp (B * α r)
  have hdiag : ∀ r : ι, (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      sieveAddExp ((n : ℝ) * (α r - α r))) = (N : ℂ) := fun r ↦ by
    simp only [sub_self, mul_zero, sieveAddExp_zero, Finset.sum_const, Int.card_Ioc,
      add_sub_cancel_left, Int.toNat_natCast, nsmul_one]
  have hoff : ∀ {r s : ι}, r ≠ s →
      (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), sieveAddExp ((n : ℝ) * (α r - α s))) =
        (2 * Complex.I)⁻¹ *
          ((sieveAddExp (A * α r) * star (sieveAddExp (A * α s)) -
            sieveAddExp (B * α r) * star (sieveAddExp (B * α s))) *
              (periodicCscKernel α r s : ℂ)) := fun {r s} hrs ↦ by
    have hsin := sin_pi_ne_zero_of_distNearestInt_pos
      ((hα.1 r).1.trans_le ((le_max_left _ _).trans (hα.2 hrs)))
    have hmul := wc_two_I_sin_mul_sum_Ioc_sieveAddExp M N (α r - α s)
    have h2I : (2 : ℂ) * Complex.I * (Real.sin (Real.pi * (α r - α s)) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
    have hrhs_eq : sieveAddExp (A * (α r - α s)) - sieveAddExp (B * (α r - α s)) =
        sieveAddExp (A * α r) * star (sieveAddExp (A * α s)) -
          sieveAddExp (B * α r) * star (sieveAddExp (B * α s)) := by
      simp_rw [wc_star_sieveAddExp, ← sieveAddExp_add]
      congr 2
      · ring
      · ring
    rw [show ((M : ℝ) + (N : ℝ) + 1 / 2) = A from rfl, show ((M : ℝ) + 1 / 2) = B from rfl,
      hrhs_eq] at hmul
    rw [periodicCscKernel_of_ne α hrs, Complex.ofReal_inv]
    calc ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), sieveAddExp ((n : ℝ) * (α r - α s))
        = (2 * Complex.I * (Real.sin (Real.pi * (α r - α s)) : ℂ))⁻¹ *
            (sieveAddExp (A * α r) * star (sieveAddExp (A * α s)) -
              sieveAddExp (B * α r) * star (sieveAddExp (B * α s))) := by
          rw [← hmul, inv_mul_cancel_left₀ h2I]
      _ = _ := by
          rw [mul_inv]
          ring
  have hC : ((∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        ‖∑ r ∈ R, u r * sieveAddExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ) * ((∑ r ∈ R, ‖u r‖ ^ 2 : ℝ) : ℂ) + (2 * Complex.I)⁻¹ *
        ((∑ r ∈ R, ∑ s ∈ R.erase r, x₁ r * star (x₁ s) * (periodicCscKernel α r s : ℂ)) -
          ∑ r ∈ R, ∑ s ∈ R.erase r, x₂ r * star (x₂ s) * (periodicCscKernel α r s : ℂ)) := by
    have hexp : ((∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ‖∑ r ∈ R, u r * sieveAddExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ R, ∑ s ∈ R, u r * star (u s) *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), sieveAddExp ((n : ℝ) * (α r - α s)) := by
      rw [Complex.ofReal_sum]
      trans ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ∑ r ∈ R, ∑ s ∈ R,
          u r * star (u s) * sieveAddExp ((n : ℝ) * (α r - α s))
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [star_mul, wc_star_sieveAddExp,
          show (u r * sieveAddExp ((n : ℝ) * α r)) *
              (sieveAddExp (-((n : ℝ) * α s)) * star (u s)) =
            u r * star (u s) * (sieveAddExp ((n : ℝ) * α r) *
              sieveAddExp (-((n : ℝ) * α s))) by ring, ← sieveAddExp_add]
        congr 2
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
    have hsplit : ∑ r ∈ R, ∑ s ∈ R, u r * star (u s) *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), sieveAddExp ((n : ℝ) * (α r - α s)) =
        (∑ r ∈ R, u r * star (u r) * (N : ℂ)) +
          ∑ r ∈ R, ∑ s ∈ R.erase r, u r * star (u s) *
            ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), sieveAddExp ((n : ℝ) * (α r - α s)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [← Finset.add_sum_erase R _ hr, hdiag r]
    have hdiag_eq : ∑ r ∈ R, u r * star (u r) * (N : ℂ) =
        (N : ℂ) * ((∑ r ∈ R, ‖u r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      ring
    have hoff_eq : ∑ r ∈ R, ∑ s ∈ R.erase r, u r * star (u s) *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), sieveAddExp ((n : ℝ) * (α r - α s)) =
        (2 * Complex.I)⁻¹ *
          ((∑ r ∈ R, ∑ s ∈ R.erase r, x₁ r * star (x₁ s) * (periodicCscKernel α r s : ℂ)) -
            ∑ r ∈ R, ∑ s ∈ R.erase r, x₂ r * star (x₂ s) * (periodicCscKernel α r s : ℂ)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hoff (Finset.ne_of_mem_erase hs).symm]
      dsimp only [x₁, x₂]
      rw [star_mul, star_mul]
      ring
    rw [hexp, hsplit, hdiag_eq, hoff_eq]
  have hx₁_norm : ∑ r ∈ R, (δ r)⁻¹ * ‖x₁ r‖ ^ 2 = ∑ r ∈ R, (δ r)⁻¹ * ‖u r‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by
      dsimp [x₁]
      rw [norm_mul, wc_norm_sieveAddExp, mul_one]
  have hx₂_norm : ∑ r ∈ R, (δ r)⁻¹ * ‖x₂ r‖ ^ 2 = ∑ r ∈ R, (δ r)⁻¹ * ‖u r‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by
      dsimp [x₂]
      rw [norm_mul, wc_norm_sieveAddExp, mul_one]
  have h1 := weighted_cosecant_hilbert_le hα R x₁
  have h2 := weighted_cosecant_hilbert_le hα R x₂
  rw [hx₁_norm] at h1
  rw [hx₂_norm] at h2
  have hoff_norm : ‖(2 * Complex.I)⁻¹ *
      ((∑ r ∈ R, ∑ s ∈ R.erase r, x₁ r * star (x₁ s) * (periodicCscKernel α r s : ℂ)) -
        ∑ r ∈ R, ∑ s ∈ R.erase r, x₂ r * star (x₂ s) * (periodicCscKernel α r s : ℂ))‖ ≤
      (3 / 2 : ℝ) * ∑ r ∈ R, (δ r)⁻¹ * ‖u r‖ ^ 2 := by
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hdiff_le := (norm_sub_le _ _).trans (add_le_add h1 h2)
    linarith [mul_le_mul_of_nonneg_left hdiff_le (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.add_re, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hre
  have hre_le := Complex.re_le_norm ((2 * Complex.I)⁻¹ *
    ((∑ r ∈ R, ∑ s ∈ R.erase r, x₁ r * star (x₁ s) * (periodicCscKernel α r s : ℂ)) -
      ∑ r ∈ R, ∑ s ∈ R.erase r, x₂ r * star (x₂ s) * (periodicCscKernel α r s : ℂ)))
  have hrhs_expand : (N : ℝ) * (∑ r ∈ R, ‖u r‖ ^ 2) +
      (3 / 2 : ℝ) * ∑ r ∈ R, (δ r)⁻¹ * ‖u r‖ ^ 2 =
      ∑ r ∈ R, ((N : ℝ) + (3 / 2 : ℝ) * (δ r)⁻¹) * ‖u r‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **Montgomery–Vaughan weighted additive large sieve inequality** (Montgomery–Vaughan 1973,
Theorem 1): for any per-index modulo-`1` spaced family `(δ, α)`, finite set `R`, `M : ℤ`, `N : ℕ`,
and `c : ℤ → ℂ`,
`∑_{r ∈ R} (N + (3 / 2) δ_r⁻¹)⁻¹ ‖S_c(M, N; α_r)‖² ≤ ∑_{n = M + 1}^{M + N} ‖c_n‖²`. -/
theorem weighted_additive_large_sieve_mv {ι : Type*}
    {δ α : ι → ℝ} (hα : IsPerIndexSpacedModOne δ α)
    (R : Finset ι) (M : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    ∑ r ∈ R, ((N : ℝ) + (3 / 2 : ℝ) * (δ r)⁻¹)⁻¹ * ‖sieveTrigPoly c M N (α r)‖ ^ 2 ≤
      ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖c n‖ ^ 2 := by
  let W : ι → ℝ := fun r ↦ (N : ℝ) + (3 / 2 : ℝ) * (δ r)⁻¹
  have hW_pos : ∀ r : ι, 0 < W r := fun r ↦ by
    dsimp [W]
    have hδ_pos : 0 < δ r := (hα.1 r).1
    positivity
  let S : ℝ := ∑ r ∈ R, (W r)⁻¹ * ‖sieveTrigPoly c M N (α r)‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun r _ ↦
    mul_nonneg (inv_nonneg.mpr (hW_pos r).le) (sq_nonneg _)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · change S ≤ _
    rw [← hS0]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · let u : ι → ℂ := fun r ↦ (((W r)⁻¹ : ℝ) : ℂ) * star (sieveTrigPoly c M N (α r))
    have hS_eq : (S : ℂ) =
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), c n * ∑ r ∈ R, u r * sieveAddExp ((n : ℝ) * α r) := by
      calc (S : ℂ)
          = ∑ r ∈ R, u r * sieveTrigPoly c M N (α r) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [u]
            rw [mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_mul,
              Complex.ofReal_pow]
        _ = ∑ r ∈ R, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
              c n * (u r * sieveAddExp ((n : ℝ) * α r)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [wc_sieveTrigPoly_eq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have hS_norm : S ^ 2 ≤ (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖c n‖ ^ 2) *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖∑ r ∈ R, u r * sieveAddExp ((n : ℝ) * α r)‖ ^ 2 := by
      have htri : S ≤ ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ‖c n‖ * ‖∑ r ∈ R, u r * sieveAddExp ((n : ℝ) * α r)‖ := by
        calc S
            = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos]
          _ ≤ ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
                ‖c n * ∑ r ∈ R, u r * sieveAddExp ((n : ℝ) * α r)‖ := by
              rw [hS_eq]
              exact norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
      exact (pow_le_pow_left₀ hS_pos.le htri 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M (M + (N : ℤ))) _ _)
    have hu_sum : ∑ r ∈ R, W r * ‖u r‖ ^ 2 = S := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [u]
      have hWr : W r ≠ 0 := (hW_pos r).ne'
      rw [norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (hW_pos r).le), mul_pow]
      field_simp [hWr]
    have hdual : ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ‖∑ r ∈ R, u r * sieveAddExp ((n : ℝ) * α r)‖ ^ 2 ≤ S := by
      have hd := weighted_dual_additive_large_sieve hα R M N u
      rwa [show (∑ r ∈ R, ((N : ℝ) + (3 / 2 : ℝ) * (δ r)⁻¹) * ‖u r‖ ^ 2) =
        ∑ r ∈ R, W r * ‖u r‖ ^ 2 from rfl, hu_sum] at hd
    have hbound : S ^ 2 ≤ (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖c n‖ ^ 2) * S :=
      hS_norm.trans (mul_le_mul_of_nonneg_left hdual (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [sq] at hbound
    exact le_of_mul_le_mul_right hbound hS_pos

/-! ### 3. Per-Index Spacing Witnesses and Sharpness of Unbounded Weights -/

/-- Two-point family `(0, ε)` (`0 < ε ≤ 1 / 2`) is per-index modulo-`1` spaced with radius `ε`. -/
theorem isPerIndexSpacedModOne_two_point {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    IsPerIndexSpacedModOne (fun _ : Fin 2 ↦ ε) ![0, ε] := by
  refine ⟨fun _ ↦ ⟨hε0, hε_half⟩, fun i j hij ↦ ?_⟩
  dsimp only
  rw [max_self]
  have hε_abs : |ε| ≤ 1 / 2 := by
    rw [abs_of_pos hε0]
    exact hε_half
  fin_cases i
  · fin_cases j
    · exact absurd rfl hij
    · change ε ≤ distNearestInt ((0 : ℝ) - ε)
      rw [zero_sub, distNearestInt_neg, distNearestInt_eq_abs_of_abs_le_half hε_abs,
        abs_of_pos hε0]
  · fin_cases j
    · change ε ≤ distNearestInt (ε - 0)
      rw [sub_zero, distNearestInt_eq_abs_of_abs_le_half hε_abs, abs_of_pos hε0]
    · exact absurd rfl hij

/-- Concrete non-uniform per-index modulo-`1` spaced family on `Fin 3`: `(0, 1 / 8, 1 / 2)` with
strictly distinct radii `δ = (1 / 8, 1 / 8, 3 / 8)`. -/
theorem exists_nonuniform_isPerIndexSpacedModOne_fin_three :
    IsPerIndexSpacedModOne (![1 / 8, 1 / 8, 3 / 8] : Fin 3 → ℝ)
      (![0, 1 / 8, 1 / 2] : Fin 3 → ℝ) ∧
      (![1 / 8, 1 / 8, 3 / 8] : Fin 3 → ℝ) 0 ≠ (![1 / 8, 1 / 8, 3 / 8] : Fin 3 → ℝ) 2 := by
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, by norm_num⟩
  · fin_cases i
    · norm_num
    · norm_num
    · norm_num
  · dsimp only
    fin_cases i
    · fin_cases j
      · exact absurd rfl hij
      · norm_num
        rw [distNearestInt_eq_abs_of_abs_le_half (by norm_num)]
        norm_num
      · norm_num
        rw [distNearestInt_eq_abs_of_abs_le_half (by norm_num)]
        norm_num
    · fin_cases j
      · norm_num
        rw [distNearestInt_eq_abs_of_abs_le_half (by norm_num)]
        norm_num
      · exact absurd rfl hij
      · norm_num
        rw [distNearestInt_eq_abs_of_abs_le_half (by norm_num)]
        norm_num
    · fin_cases j
      · norm_num
        rw [distNearestInt_eq_abs_of_abs_le_half (by norm_num)]
        norm_num
      · norm_num
        rw [distNearestInt_eq_abs_of_abs_le_half (by norm_num)]
        norm_num
      · exact absurd rfl hij

/-- **Two-point sharpness of the unbounded spacing weight**: on `(0, ε)` (`0 < ε ≤ 1 / 2`) at
`N = 1`, for every constant `B` with `0 ≤ B < 1` (`2 * (1 + B)⁻¹ > 1`), there is a single-mode
polynomial `S_c(M, 1; ·)` whose `(1 + B)⁻¹`-weighted sum strictly exceeds `∑ ‖c_n‖²`. -/
theorem weighted_additive_large_sieve_unbounded_two_point
    {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (M : ℤ) :
    IsPerIndexSpacedModOne (fun _ : Fin 2 ↦ ε) ![0, ε] ∧
      ∃ c : ℤ → ℂ,
        ∑ n ∈ Finset.Ioc M (M + ((1 : ℕ) : ℤ)), ‖c n‖ ^ 2 <
          ∑ r : Fin 2, ((1 : ℝ) + B)⁻¹ * ‖sieveTrigPoly c M 1 (![0, ε] r)‖ ^ 2 := by
  refine ⟨isPerIndexSpacedModOne_two_point hε0 hε_half, ?_⟩
  let c : ℤ → ℂ := fun n ↦ if n = M + 1 then 1 else 0
  refine ⟨c, ?_⟩
  have hIoc : Finset.Ioc M (M + ((1 : ℕ) : ℤ)) = {M + 1} := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  have hrhs : ∑ n ∈ Finset.Ioc M (M + ((1 : ℕ) : ℤ)), ‖c n‖ ^ 2 = 1 := by
    rw [hIoc, Finset.sum_singleton]
    simp [c]
  have htrig_norm : ∀ α : ℝ, ‖sieveTrigPoly c M 1 α‖ ^ 2 = 1 := fun α ↦ by
    rw [wc_sieveTrigPoly_eq, hIoc, Finset.sum_singleton]
    simp only [c, ite_true, one_mul, wc_norm_sieveAddExp, one_pow]
  simp only [hrhs, htrig_norm, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [show 2 * ((1 : ℝ) + B)⁻¹ = 2 / ((1 : ℝ) + B) by ring, one_lt_div (by linarith)]
  linarith

/-- **Multi-point clustered sharpness of the unbounded spacing weight**: for every bounded constant
`B ≥ 0`, every `M : ℤ`, and every `N ≥ 1`, there exist `K ≥ 2`, `ε ∈ (0, 1 / 2]`, a `K`-point
clustered family `α : Fin K → ℝ` satisfying `IsPerIndexSpacedModOne (fun _ ↦ ε) α`, and
coefficients `c : ℤ → ℂ` whose `(N + B)⁻¹`-weighted sum strictly exceeds `∑ ‖c_n‖²`. -/
theorem weighted_additive_large_sieve_unbounded_clustered
    {B : ℝ} (hB : 0 ≤ B) (M : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (K : ℕ) (ε : ℝ) (α : Fin K → ℝ) (c : ℤ → ℂ),
      2 ≤ K ∧ IsPerIndexSpacedModOne (fun _ : Fin K ↦ ε) α ∧
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖c n‖ ^ 2 <
          ∑ r : Fin K, ((N : ℝ) + B)⁻¹ * ‖sieveTrigPoly c M N (α r)‖ ^ 2 := by
  let K : ℕ := max 2 (⌊(N : ℝ) + B⌋₊ + 2)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_gt : (N : ℝ) + B < (K : ℝ) := by
    have hfl : (N : ℝ) + B < ((⌊(N : ℝ) + B⌋₊ + 2 : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((N : ℝ) + B)
      push_cast
      linarith
    exact hfl.trans_le (by exact_mod_cast le_max_right 2 _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    linarith
  let ε : ℝ := 1 / (2 * (K : ℝ))
  have hε0 : 0 < ε := by positivity
  have hε_half : ε ≤ 1 / 2 := by
    dsimp [ε]
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let α : Fin K → ℝ := fun r ↦ (r.val : ℝ) * ε
  have hspaced : IsPerIndexSpacedModOne (fun _ : Fin K ↦ ε) α := by
    refine ⟨fun _ ↦ ⟨hε0, hε_half⟩, fun i j hij ↦ ?_⟩
    dsimp only
    rw [max_self]
    have hij_val : (i.val : ℤ) ≠ (j.val : ℤ) := fun hv ↦ hij (Fin.ext (Int.ofNat.inj hv))
    have h1 : (1 : ℝ) ≤ |((i.val : ℤ) - (j.val : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij_val)
    have hdiff_abs : |α i - α j| = |((i.val : ℤ) - (j.val : ℤ) : ℝ)| * ε := by
      dsimp [α]
      rw [show (i.val : ℝ) * ε - (j.val : ℝ) * ε = (((i.val : ℤ) - (j.val : ℤ) : ℝ)) * ε by
        push_cast
        ring, abs_mul, abs_of_pos hε0]
    have hij_le_K : |((i.val : ℤ) - (j.val : ℤ) : ℝ)| ≤ (K : ℝ) := by
      have hi : i.val < K := i.2
      have hj : j.val < K := j.2
      rw [abs_le]
      exact ⟨by
        have h_int : -(K : ℤ) ≤ (i.val : ℤ) - (j.val : ℤ) := by omega
        exact_mod_cast h_int, by
        have h_int : (i.val : ℤ) - (j.val : ℤ) ≤ (K : ℤ) := by omega
        exact_mod_cast h_int⟩
    have habs_half : |α i - α j| ≤ 1 / 2 := by
      rw [hdiff_abs]
      refine (mul_le_mul_of_nonneg_right hij_le_K hε0.le).trans_eq ?_
      dsimp [ε]
      field_simp [hK_pos.ne']
    rw [distNearestInt_eq_abs_of_abs_le_half habs_half, hdiff_abs]
    nlinarith
  let c : ℤ → ℂ := fun n ↦ if n = M + 1 then 1 else 0
  have hM1_mem : M + 1 ∈ Finset.Ioc M (M + (N : ℤ)) := by
    simp only [Finset.mem_Ioc]
    omega
  have hc_sum : ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖c n‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (M + 1)]
    · simp [c]
    · intro n _ hne
      simp [c, hne]
    · intro hnot
      exact absurd hM1_mem hnot
  have htrig_norm : ∀ r : Fin K, ‖sieveTrigPoly c M N (α r)‖ ^ 2 = 1 := fun r ↦ by
    rw [wc_sieveTrigPoly_eq, Finset.sum_eq_single (M + 1)]
    · simp [c, wc_norm_sieveAddExp]
    · intro n _ hne
      simp [c, hne]
    · intro hnot
      exact absurd hM1_mem hnot
  refine ⟨K, ε, α, c, hK2, hspaced, ?_⟩
  rw [hc_sum]
  simp only [htrig_norm, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hNB_pos : 0 < (N : ℝ) + B := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    linarith
  rw [show (K : ℝ) * ((N : ℝ) + B)⁻¹ = (K : ℝ) / ((N : ℝ) + B) by ring, one_lt_div hNB_pos]
  exact hK_gt

end PaperLib.NumberTheory.Sieve.ProgressionSieve
