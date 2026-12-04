module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Kusmin–Landau and Weyl Exponential Sum Bounds for `n^{-it}`

Establishes two elementary exponential sum bounds for `∑_{N < n ≤ M} n^{-it}` (`N < M ≤ 2 N`):
* `RiemannZeta.norm_sum_cpow_neg_I_le_large`: Kusmin–Landau bound for `t ≤ N`.
* `RiemannZeta.norm_sum_cpow_neg_I_le_medium_large`: Weyl differencing + Kusmin–Landau for
  `t^(3/5) ≤ N ≤ t`.
-/

@[expose] public section

open Complex Real Finset
open scoped ComplexConjugate

namespace RiemannZeta

private lemma sum_Icc_mul_sub_succ {a b : ℕ} (hab : a ≤ b) (u z : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc a b, u n * (z (n + 1) - z n) =
      u b * z (b + 1) - u a * z a -
        ∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp [mul_sub]
  | succ k hak ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hak, ih]; ring

private lemma sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih]; ring

private lemma kusmin_factor_mul_eq_one {θ : ℝ} (hs : Real.sin (θ / 2) ≠ 0) :
    (-((1 / 2 : ℝ) : ℂ) - ((1 / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) * I) *
      (Complex.exp (I * (θ : ℂ)) - 1) = 1 := by
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h2
  have hexp : Complex.exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  rw [hexp]; apply Complex.ext
  · simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, neg_re, neg_im,
      ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, hcos2, hsin2]
    field_simp [hs]; linear_combination 2 * Real.sin (θ / 2) * hsc
  · simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, neg_re, neg_im,
      ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, hcos2, hsin2]
    field_simp [hs]; ring

private lemma norm_sum_exp_I_le_of_antitone_diff {a b : ℕ} {g : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hlo : ∀ n ∈ Finset.Icc a b, δ ≤ g (n + 1) - g n)
    (hhi : ∀ n ∈ Finset.Icc a b, g (n + 1) - g n ≤ π)
    (hanti : ∀ n, a ≤ n → n < b → g (n + 1 + 1) - g (n + 1) ≤ g (n + 1) - g n) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (I * (g n : ℂ))‖ ≤ 8 / δ := by
  by_cases hab : a ≤ b
  · let Δ : ℕ → ℝ := fun n ↦ g (n + 1) - g n
    let z : ℕ → ℂ := fun n ↦ Complex.exp (I * (g n : ℂ))
    let cotH : ℕ → ℝ := fun n ↦ Real.cos (Δ n / 2) / Real.sin (Δ n / 2)
    let u : ℕ → ℂ := fun n ↦ -((1 / 2 : ℝ) : ℂ) - ((1 / 2 * cotH n : ℝ) : ℂ) * I
    have hsin_pos : ∀ n ∈ Finset.Icc a b, 0 < Real.sin (Δ n / 2) := fun n hn ↦
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hlo n hn]) (by linarith [hhi n hn, Real.pi_pos])
    have hcos_nn : ∀ n ∈ Finset.Icc a b, 0 ≤ Real.cos (Δ n / 2) := fun n hn ↦
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hlo n hn, Real.pi_pos], by linarith [hhi n hn]⟩
    have hcot_le : ∀ n ∈ Finset.Icc a b, cotH n ≤ π / δ := fun n hn ↦ by
      have h1 : 2 / π * (Δ n / 2) ≤ Real.sin (Δ n / 2) :=
        Real.mul_le_sin (by linarith [hlo n hn]) (by linarith [hhi n hn])
      have h2 : δ / π ≤ Real.sin (Δ n / 2) := by
        have : 2 / π * (Δ n / 2) = Δ n / π := by field_simp [Real.pi_ne_zero]
        have h3 : δ / π ≤ Δ n / π := div_le_div_of_nonneg_right (hlo n hn) Real.pi_pos.le
        linarith
      calc cotH n ≤ 1 / Real.sin (Δ n / 2) :=
            div_le_div_of_nonneg_right (Real.cos_le_one _) (hsin_pos n hn).le
        _ ≤ 1 / (δ / π) := one_div_le_one_div_of_le (div_pos hδ Real.pi_pos) h2
        _ = π / δ := one_div_div δ π
    have hcot_nn : ∀ n ∈ Finset.Icc a b, 0 ≤ cotH n := fun n hn ↦
      div_nonneg (hcos_nn n hn) (hsin_pos n hn).le
    have hid : ∀ n ∈ Finset.Icc a b, u n * (z (n + 1) - z n) = z n := fun n hn ↦ by
      have hfac : z (n + 1) - z n = (Complex.exp (I * (Δ n : ℂ)) - 1) * z n := by
        dsimp only [z, Δ]; rw [sub_mul, one_mul, ← Complex.exp_add]; congr 1
        push_cast; ring
      rw [hfac, ← mul_assoc, kusmin_factor_mul_eq_one (hsin_pos n hn).ne', one_mul]
    have hsum_eq : ∑ n ∈ Finset.Icc a b, z n =
        u b * z (b + 1) - u a * z a - ∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1) := by
      rw [← Finset.sum_congr rfl hid, sum_Icc_mul_sub_succ hab]
    have hnorm_z : ∀ m, ‖z m‖ = 1 := fun m ↦ by
      simp only [z, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    have hnorm_u : ∀ n ∈ Finset.Icc a b, ‖u n‖ ≤ 1 / 2 + π / (2 * δ) := fun n hn ↦ by
      have h1 : ‖u n‖ ≤
          ‖-((1 / 2 : ℝ) : ℂ)‖ + ‖((1 / 2 * cotH n : ℝ) : ℂ) * I‖ := norm_sub_le _ _
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_nonneg (mul_nonneg (by norm_num) (hcot_nn n hn))] at h1
      have h3 : 1 / 2 * cotH n ≤ π / (2 * δ) :=
        (mul_le_mul_of_nonneg_left (hcot_le n hn) (by norm_num)).trans_eq (by ring)
      linarith
    have hcot_mono : ∀ n ∈ Finset.Ico a b, cotH n ≤ cotH (n + 1) := fun n hn ↦ by
      rcases Finset.mem_Ico.mp hn with ⟨han, hnb⟩
      have hnI : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨han, hnb.le⟩
      have hn1I : n + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, hnb⟩
      have hd : Δ (n + 1) / 2 ≤ Δ n / 2 := by linarith [hanti n han hnb]
      have hs : Real.sin (Δ (n + 1) / 2) ≤ Real.sin (Δ n / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hlo (n + 1) hn1I, Real.pi_pos]) (by linarith [hhi n hnI]) hd
      have hc : Real.cos (Δ n / 2) ≤ Real.cos (Δ (n + 1) / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hlo (n + 1) hn1I])
          (by linarith [hhi n hnI, Real.pi_pos]) hd
      exact (div_le_div_of_nonneg_right hc (hsin_pos n hnI).le).trans
        (div_le_div_of_nonneg_left (hcos_nn (n + 1) hn1I) (hsin_pos (n + 1) hn1I) hs)
    have hdiff_sum :
        ‖∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1)‖ ≤ π / (2 * δ) := by
      calc _ ≤ ∑ n ∈ Finset.Ico a b, ‖(u (n + 1) - u n) * z (n + 1)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico a b, (1 / 2 * cotH (n + 1) - 1 / 2 * cotH n) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [norm_mul, hnorm_z, mul_one]
            have hsub : u (n + 1) - u n =
                -(((1 / 2 * cotH (n + 1) - 1 / 2 * cotH n : ℝ) : ℂ) * I) := by
              simp only [u]; push_cast; ring
            rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
              mul_one, abs_of_nonneg (by linarith [hcot_mono n hn])]
        _ = 1 / 2 * cotH b - 1 / 2 * cotH a := sum_Ico_sub_succ hab (fun n ↦ 1 / 2 * cotH n)
        _ ≤ 1 / 2 * (π / δ) := by
            linarith [hcot_le b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩),
              hcot_nn a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)]
        _ = π / (2 * δ) := by ring
    have h1_le : 1 ≤ π / δ := (one_le_div hδ).mpr
      ((hlo a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)).trans
        (hhi a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)))
    have htri : ‖∑ n ∈ Finset.Icc a b, z n‖ ≤ ‖u b‖ + ‖u a‖ +
        ‖∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1)‖ := by
      rw [hsum_eq]
      have h1 := norm_sub_le (u b * z (b + 1) - u a * z a)
        (∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1))
      have h2 := norm_sub_le (u b * z (b + 1)) (u a * z a)
      rw [norm_mul, norm_mul, hnorm_z, hnorm_z, mul_one, mul_one] at h2
      linarith
    have hb := hnorm_u b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    have ha := hnorm_u a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hcomb : 1 + π / (2 * δ) + π / (2 * δ) + π / (2 * δ) ≤ 5 * π / (2 * δ) := by
      have : π / δ + π / (2 * δ) + π / (2 * δ) + π / (2 * δ) = 5 * π / (2 * δ) := by ring
      linarith
    have hpi : 5 * π / (2 * δ) ≤ 8 / δ := by
      have : 5 * π / 2 ≤ 8 := by linarith [Real.pi_lt_d2]
      calc 5 * π / (2 * δ) = (5 * π / 2) / δ := by ring
        _ ≤ 8 / δ := div_le_div_of_nonneg_right this hδ.le
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero]; positivity

private lemma cpow_neg_I_mul_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(I * (t : ℂ))) = Complex.exp (-(I * ((t * Real.log n : ℝ) : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  congr 1; push_cast; ring

private lemma norm_sum_cpow_neg_I_eq_pos {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (t : ℝ) :
    ‖∑ n ∈ S, (n : ℂ) ^ (-(I * (t : ℂ)))‖ =
      ‖∑ n ∈ S, Complex.exp (I * ((t * Real.log n : ℝ) : ℂ))‖ := by
  rw [← Complex.norm_conj, map_sum]
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [cpow_neg_I_mul_eq_exp (hS n hn), ← Complex.exp_conj]
  congr 1; simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Kusmin–Landau exponential sum bound for `∑_{N < n ≤ M} n^{-it}` when `t ≤ N` and
`M ≤ 2 N`. -/
theorem norm_sum_cpow_neg_I_le_large {N M : ℕ} {t : ℝ} (ht : 1 ≤ t) (hNt : t ≤ N)
    (hMN : M ≤ 2 * N) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      24 * (N : ℝ) / t := by
  have hNpos : (0 : ℝ) < N := by linarith
  rw [norm_sum_cpow_neg_I_eq_pos (fun n hn ↦ by have := (Finset.mem_Icc.mp hn).1; omega)]
  have hdiff_eq : ∀ n : ℕ, 1 ≤ n →
      t * Real.log (n + 1 : ℕ) - t * Real.log n = t * Real.log (1 + 1 / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_sub, ← Real.log_div (Nat.cast_pos.mpr (by omega)).ne' hn_pos.ne']
    congr 2; push_cast; field_simp
  have hkl := norm_sum_exp_I_le_of_antitone_diff (a := N + 1) (b := M)
    (g := fun n ↦ t * Real.log n) (δ := t / (3 * (N : ℝ))) (by positivity) ?_ ?_ ?_
  · exact hkl.trans_eq (by field_simp; ring)
  · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hdiff_eq n (by omega)]
    have hlog : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ))
      refine (le_of_eq ?_).trans h1; field_simp; ring
    have hM3 : (n : ℝ) + 1 ≤ 3 * (N : ℝ) := by
      have : (n : ℝ) ≤ 2 * N := by exact_mod_cast hnM.trans hMN
      linarith
    calc t / (3 * (N : ℝ)) ≤ t / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hM3
      _ = t * (1 / ((n : ℝ) + 1)) := by ring
      _ ≤ t * Real.log (1 + 1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
  · intro n hn; have hn1 : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hdiff_eq n (by omega)]
    have hlog : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ))]
    have htn : t * (1 / (n : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hn_pos]
      exact hNt.trans (by exact_mod_cast (by omega : N ≤ n))
    calc t * Real.log (1 + 1 / (n : ℝ)) ≤ t * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 1 := htn
      _ ≤ π := by linarith [Real.pi_gt_three]
  · intro n han _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hdiff_eq (n + 1) (by omega), hdiff_eq n (by omega)]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    gcongr; linarith

private lemma weyl_double_sum_bound {H : ℕ} {g : ℕ → ℕ → ℝ} {C : ℝ} {B : ℕ → ℝ}
    (hB_nn : ∀ d, 0 ≤ B d)
    (hdiag : ∀ h ∈ Finset.range H, g h h ≤ C)
    (hoff : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H,
      h₁ < h₂ → g h₁ h₂ ≤ B (h₂ - h₁))
    (hsymm : ∀ h₁ h₂, g h₂ h₁ = g h₁ h₂) :
    ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, g h₁ h₂ ≤
      (H : ℝ) * (C + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), B d) := by
  have hrow : ∀ h₁ ∈ Finset.range H,
      ∑ h₂ ∈ Finset.range H, g h₁ h₂ ≤ C + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), B d := by
    intro h₁ hh₁
    have hh₁H := Finset.mem_range.mp hh₁
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range H) (· = h₁)]
    have hA : (Finset.range H).filter (· = h₁) = {h₁} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hh₁, h⟩⟩
    rw [hA, Finset.sum_singleton]
    have hne : ∑ h₂ ∈ (Finset.range H).filter (· ≠ h₁), g h₁ h₂ ≤
        2 * ∑ d ∈ Finset.Icc 1 (H - 1), B d := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun h₂ ↦ h₁ < h₂)]
      set Shi := ((Finset.range H).filter (· ≠ h₁)).filter (fun h₂ ↦ h₁ < h₂)
      set Slo := ((Finset.range H).filter (· ≠ h₁)).filter (fun h₂ ↦ ¬h₁ < h₂)
      have hhi : ∑ h₂ ∈ Shi, g h₁ h₂ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), B d :=
        calc _ ≤ ∑ h₂ ∈ Shi, B (h₂ - h₁) := Finset.sum_le_sum fun h₂ hh₂ ↦
              hoff h₁ hh₁ h₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).1
                (Finset.mem_filter.mp hh₂).2
          _ = ∑ d ∈ Shi.image (· - h₁), B d :=
              (Finset.sum_image fun x hx y hy hxy ↦ by
                have := (Finset.mem_filter.mp hx).2
                have := (Finset.mem_filter.mp hy).2; omega).symm
          _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), B d := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ hB_nn d)
              intro d hd; rcases Finset.mem_image.mp hd with ⟨h₂, hh₂, rfl⟩
              have hlt := (Finset.mem_filter.mp hh₂).2
              have hh₂H := Finset.mem_range.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).1
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hlo : ∑ h₂ ∈ Slo, g h₁ h₂ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), B d :=
        calc _ ≤ ∑ h₂ ∈ Slo, B (h₁ - h₂) := Finset.sum_le_sum fun h₂ hh₂ ↦ by
              have hne' := (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).2
              have hlt : h₂ < h₁ := by have := (Finset.mem_filter.mp hh₂).2; omega
              rw [← hsymm]; exact hoff h₂
                (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).1 h₁ hh₁ hlt
          _ = ∑ d ∈ Slo.image (h₁ - ·), B d :=
              (Finset.sum_image fun x hx y hy hxy ↦ by
                have := (Finset.mem_filter.mp hx).2
                have := (Finset.mem_filter.mp hy).2; omega).symm
          _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), B d := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ hB_nn d)
              intro d hd; rcases Finset.mem_image.mp hd with ⟨h₂, hh₂, rfl⟩
              have hne' := (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).2
              have hnlt := (Finset.mem_filter.mp hh₂).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      linarith
    linarith [hdiag h₁ hh₁]
  exact (Finset.sum_le_sum hrow).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

private lemma weyl_differencing_sq_le {a b H : ℕ} (ha : 1 ≤ a) (hH : 1 ≤ H) (f : ℕ → ℂ)
    (hf : ∀ n ∈ Finset.Icc a b, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc a b, f n‖ ^ 2 ≤
      (((Finset.Icc a b).card : ℝ) + H) / H *
        (((Finset.Icc a b).card : ℝ) +
          2 * ∑ d ∈ Finset.Icc 1 (H - 1),
            ‖∑ n ∈ Finset.Icc a (b - d), f (n + d) * conj (f n)‖) := by
  by_cases hab : a ≤ b
  · let F : ℕ → ℕ → ℂ := fun m h ↦
      if h ≤ m ∧ m - h ∈ Finset.Icc a b then f (m - h) else 0
    have hF_mem : ∀ n h : ℕ, n ∈ Finset.Icc a b → F (n + h) h = f n := fun n h hn ↦ by
      dsimp only [F]; simp only [Nat.le_add_left, Nat.add_sub_cancel, hn, and_self, ite_true]
    have hF_nmem : ∀ m h : ℕ, ¬(h ≤ m ∧ m - h ∈ Finset.Icc a b) → F m h = 0 := by
      intro m h hc; dsimp only [F]; simp only [hc, ite_false]
    have hshift : ∀ h ∈ Finset.range H,
        ∑ m ∈ Finset.Icc a (b + H - 1), F m h = ∑ n ∈ Finset.Icc a b, f n := fun h hh ↦ by
      have hhH : h < H := Finset.mem_range.mp hh
      have hsub : (Finset.Icc a b).image (· + h) ⊆ Finset.Icc a (b + H - 1) := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h' ↦ by omega)]
        exact Finset.sum_congr rfl fun n hn ↦ hF_mem n h hn
      · intro m _ hm
        exact hF_nmem m h fun ⟨h1, h2⟩ ↦
          hm (Finset.mem_image.mpr ⟨m - h, h2, Nat.sub_add_cancel h1⟩)
    have hH_sum : (H : ℂ) * ∑ n ∈ Finset.Icc a b, f n =
        ∑ m ∈ Finset.Icc a (b + H - 1), ∑ h ∈ Finset.range H, F m h := by
      rw [Finset.sum_comm, Finset.sum_congr rfl hshift, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have hcs : ((H : ℝ) * ‖∑ n ∈ Finset.Icc a b, f n‖) ^ 2 ≤
        ((Finset.Icc a (b + H - 1)).card : ℝ) *
          ∑ m ∈ Finset.Icc a (b + H - 1), ‖∑ h ∈ Finset.range H, F m h‖ ^ 2 := by
      have hnorm : (H : ℝ) * ‖∑ n ∈ Finset.Icc a b, f n‖ =
          ‖∑ m ∈ Finset.Icc a (b + H - 1), ∑ h ∈ Finset.range H, F m h‖ := by
        rw [← hH_sum, norm_mul, Complex.norm_natCast]
      rw [hnorm]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le (Finset.Icc a (b + H - 1)) fun m ↦ ∑ h ∈ Finset.range H, F m h) 2).trans
        (sq_sum_le_card_mul_sum_sq (s := Finset.Icc a (b + H - 1))
          (f := fun m ↦ ‖∑ h ∈ Finset.range H, F m h‖))
    have hcard_le : ((Finset.Icc a (b + H - 1)).card : ℝ) ≤
        ((Finset.Icc a b).card : ℝ) + H := by
      simp only [Nat.card_Icc]; exact_mod_cast (by omega : b + H - 1 + 1 - a ≤ b + 1 - a + H)
    let g : ℕ → ℕ → ℝ := fun h₁ h₂ ↦
      (∑ m ∈ Finset.Icc a (b + H - 1), F m h₁ * conj (F m h₂)).re
    have hre : ∑ m ∈ Finset.Icc a (b + H - 1), ‖∑ h ∈ Finset.range H, F m h‖ ^ 2 =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, g h₁ h₂ := by
      have hC : (∑ m ∈ Finset.Icc a (b + H - 1),
          (‖∑ h ∈ Finset.range H, F m h‖ ^ 2 : ℂ)) =
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            ∑ m ∈ Finset.Icc a (b + H - 1), F m h₁ * conj (F m h₂) := by
        have h1 : ∀ m, (‖∑ h ∈ Finset.range H, F m h‖ ^ 2 : ℂ) =
            ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
              F m h₁ * conj (F m h₂) := by
          intro m
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun h₁ _ ↦ Finset.mul_sum _ _ _
        simp_rw [h1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_comm
      simpa only [g, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using
        congrArg Complex.re hC
    have hdiag : ∀ h ∈ Finset.range H, g h h ≤ (Finset.Icc a b).card := fun h hh ↦ by
      have hhH : h < H := Finset.mem_range.mp hh
      dsimp only [g]; rw [Complex.re_sum]
      have hsub : (Finset.Icc a b).image (· + h) ⊆ Finset.Icc a (b + H - 1) := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h' ↦ by omega)]
        calc _ ≤ ∑ _n ∈ Finset.Icc a b, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              rw [hF_mem n h hn, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
              exact (sq_le_one_iff_abs_le_one _).mpr
                (by rw [abs_of_nonneg (norm_nonneg _)]; exact hf n hn)
          _ = (Finset.Icc a b).card := by simp
      · intro m _ hm
        rw [hF_nmem m h fun ⟨h1, h2⟩ ↦
          hm (Finset.mem_image.mpr ⟨m - h, h2, Nat.sub_add_cancel h1⟩),
          zero_mul, Complex.zero_re]
    have hoff : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H, h₁ < h₂ →
        g h₁ h₂ ≤ ‖∑ n ∈ Finset.Icc a (b - (h₂ - h₁)),
          f (n + (h₂ - h₁)) * conj (f n)‖ := fun h₁ hh₁ h₂ hh₂ hlt ↦ by
      have hh₁H := Finset.mem_range.mp hh₁; have hh₂H := Finset.mem_range.mp hh₂
      set d := h₂ - h₁
      have hsum_eq : ∑ m ∈ Finset.Icc a (b + H - 1), F m h₁ * conj (F m h₂) =
          ∑ n ∈ Finset.Icc a (b - d), f (n + d) * conj (f n) := by
        have hsub : (Finset.Icc a (b - d)).image (· + h₂) ⊆ Finset.Icc a (b + H - 1) := by
          intro m hm; rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
          rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun _ _ _ _ h' ↦ by omega)]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
          have hmem1 : n + d ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hmem2 : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨han, by omega⟩
          have heq : n + h₂ = (n + d) + h₁ := by omega
          rw [heq, hF_mem (n + d) h₁ hmem1, ← heq, hF_mem n h₂ hmem2]
        · intro m _ hm
          by_cases h1 : h₁ ≤ m ∧ m - h₁ ∈ Finset.Icc a b
          · by_cases h2 : h₂ ≤ m ∧ m - h₂ ∈ Finset.Icc a b
            · rcases Finset.mem_Icc.mp h1.2 with ⟨_, h1r⟩
              rcases Finset.mem_Icc.mp h2.2 with ⟨h2l, _⟩
              exact absurd (Finset.mem_image.mpr
                ⟨m - h₂, Finset.mem_Icc.mpr ⟨h2l, by omega⟩, by omega⟩) hm
            · rw [hF_nmem m h₂ h2, map_zero, mul_zero]
          · rw [hF_nmem m h₁ h1, zero_mul]
      dsimp only [g]; rw [hsum_eq]; exact Complex.re_le_norm _
    have hsymm : ∀ h₁ h₂, g h₂ h₁ = g h₁ h₂ := fun h₁ h₂ ↦ by
      dsimp only [g]
      have : ∑ m ∈ Finset.Icc a (b + H - 1), F m h₂ * conj (F m h₁) =
          conj (∑ m ∈ Finset.Icc a (b + H - 1), F m h₁ * conj (F m h₂)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [this, Complex.conj_re]
    set S₂ : ℝ := ((Finset.Icc a b).card : ℝ) +
        2 * ∑ d ∈ Finset.Icc 1 (H - 1),
          ‖∑ n ∈ Finset.Icc a (b - d), f (n + d) * conj (f n)‖
    have hexpand : ∑ m ∈ Finset.Icc a (b + H - 1), ‖∑ h ∈ Finset.range H, F m h‖ ^ 2 ≤
        (H : ℝ) * S₂ := by
      rw [hre]; exact weyl_double_sum_bound (fun _ ↦ norm_nonneg _) hdiag hoff hsymm
    have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hcomb : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc a b, f n‖ ^ 2 ≤
        (((Finset.Icc a b).card : ℝ) + H) * ((H : ℝ) * S₂) := by
      have hnn1 :
          0 ≤ ∑ m ∈ Finset.Icc a (b + H - 1), ‖∑ h ∈ Finset.range H, F m h‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnn2 : (0 : ℝ) ≤ ((Finset.Icc a b).card : ℝ) + H :=
        add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [show (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc a b, f n‖ ^ 2 =
        ((H : ℝ) * ‖∑ n ∈ Finset.Icc a b, f n‖) ^ 2 by ring]
      exact hcs.trans (mul_le_mul hcard_le hexpand hnn1 hnn2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
    have hmul : ‖∑ n ∈ Finset.Icc a b, f n‖ ^ 2 * (H : ℝ) * (H : ℝ) ≤
        (((Finset.Icc a b).card : ℝ) + H) * S₂ * (H : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hHpos
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero, zero_pow two_ne_zero]; positivity

private lemma sum_inv_Icc_le_one_add_log (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (1 / (d : ℝ)) ≤ 1 + Real.log (max (m : ℝ) 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hmax1 : max (k : ℝ) 1 = k := max_eq_left (by exact_mod_cast hk1)
      have hmax2 : max ((k + 1 : ℕ) : ℝ) 1 = (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]; exact max_eq_left (by linarith)
      rw [hmax1] at ih; rw [hmax2]
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
        rw [← Real.log_div (by positivity) hkpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos
          (by positivity : (0 : ℝ) < ((k : ℝ) + 1) / (k : ℝ))
        refine (le_of_eq ?_).trans h1; field_simp; ring
      push_cast; linarith

private lemma weyl_alg_finish {S N t : ℝ} (hN : 0 < N) (ht : 32 ≤ t)
    (hNlo : t ^ (3 / 5 : ℝ) ≤ N) (hmain : S ^ 2 ≤ 4 * t + 576 * N * (1 + Real.log t)) :
    S ≤ 25 * N * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t) := by
  have htpos : 0 < t := by linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  set P : ℝ := N ^ 2 * t ^ (-(1 / 5 : ℝ))
  have hP_pos : 0 ≤ P := by positivity
  have htP : t ≤ P := by
    have h1 : t * t ^ (1 / 5 : ℝ) ≤ N ^ 2 := by
      calc t * t ^ (1 / 5 : ℝ) = t ^ ((1 : ℝ) + 1 / 5) :=
            (Real.rpow_one_add' htpos.le (by norm_num)).symm
        _ = (t ^ (3 / 5 : ℝ)) ^ 2 := by
            rw [show (1 : ℝ) + 1 / 5 = (3 / 5 : ℝ) * 2 by norm_num, Real.rpow_mul htpos.le,
              Real.rpow_two]
        _ ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hNlo 2
    calc t = t * t ^ (1 / 5 : ℝ) * t ^ (-(1 / 5 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ P := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hNP : N ≤ P := by
    have h1 : t ^ (1 / 5 : ℝ) ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 5 : ℝ) ≤ 3 / 5)).trans
        hNlo
    calc N = N * (t ^ (1 / 5 : ℝ) * t ^ (-(1 / 5 : ℝ))) := by
          rw [← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ N * (N * t ^ (-(1 / 5 : ℝ))) := by gcongr
      _ = P := by dsimp only [P]; ring
  have h1L : 1 ≤ 1 + Real.log t := by linarith
  have hL2 : 1 + Real.log t ≤ (1 + Real.log t) ^ 2 := by nlinarith
  have h4t : 4 * t ≤ 4 * P * (1 + Real.log t) ^ 2 := by nlinarith
  have h576 : 576 * N * (1 + Real.log t) ≤ 576 * P * (1 + Real.log t) ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNP (by norm_num)) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hL2 (by positivity))
  have hrpow_sq : (t ^ (-(1 / 10 : ℝ))) ^ 2 = t ^ (-(1 / 5 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; norm_num
  have hsq : S ^ 2 ≤ (25 * N * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t)) ^ 2 := by
    rw [show (25 * N * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t)) ^ 2 =
      625 * P * (1 + Real.log t) ^ 2 by dsimp only [P]; rw [← hrpow_sq]; ring]
    linarith
  nlinarith [show 0 ≤ 25 * N * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t) by positivity]

private lemma log_diff_shift_eq {n d : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    t * (Real.log (n + 1 : ℕ) - Real.log (n + 1 + d : ℕ)) -
      t * (Real.log n - Real.log (n + d : ℕ)) =
      t * Real.log (1 + (d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < (n + d : ℕ) := Nat.cast_pos.mpr (by omega)
  have h3 : (0 : ℝ) < (n + 1 + d : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_sub, show (Real.log (n + 1 : ℕ) - Real.log (n + 1 + d : ℕ)) -
      (Real.log n - Real.log (n + d : ℕ)) =
      Real.log (((n + 1 : ℕ) : ℝ) * ((n + d : ℕ) : ℝ)) -
        Real.log ((n : ℝ) * ((n + 1 + d : ℕ) : ℝ)) by
    rw [Real.log_mul h1.ne' h2.ne', Real.log_mul hn_pos.ne' h3.ne']; ring,
    ← Real.log_div (mul_pos h1 h2).ne' (mul_pos hn_pos h3).ne']
  congr 2; push_cast; field_simp; ring

/-- Weyl differencing + Kusmin–Landau bound for `∑_{N < n ≤ M} n^{-it}` when
`t^(3/5) ≤ N ≤ t`, `N < M ≤ 2 N`, and `32 ≤ t`. -/
theorem norm_sum_cpow_neg_I_le_medium_large {N M : ℕ} {t : ℝ} (ht : 32 ≤ t)
    (hNlo : t ^ (3 / 5 : ℝ) ≤ N) (hNhi : (N : ℝ) ≤ t) (hNM : N < M) (hM2N : M ≤ 2 * N) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      25 * (N : ℝ) * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t) := by
  have htpos : 0 < t := by linarith
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNlo
  have hN1 : (1 : ℝ) ≤ N :=
    (Real.one_le_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans hNlo
  have hN2t : 2 ≤ (N : ℝ) ^ 2 / t := by
    have h1 : t ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ 2 / t := by
      rw [le_div_iff₀ htpos, ← Real.rpow_add_one htpos.ne',
        show (1 / 5 : ℝ) + 1 = (3 / 5 : ℝ) * 2 by norm_num,
        Real.rpow_mul htpos.le, Real.rpow_two]
      exact pow_le_pow_left₀ (by positivity) hNlo 2
    have h2 : (2 : ℝ) ≤ t ^ (1 / 5 : ℝ) := by
      calc (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
            rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul zero_le_two]; norm_num
        _ ≤ t ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) ht (by norm_num)
    linarith
  set H : ℕ := ⌊(N : ℝ) ^ 2 / t⌋₊
  have hH2 : 2 ≤ H := Nat.le_floor hN2t
  have hH_le : (H : ℝ) ≤ (N : ℝ) ^ 2 / t := Nat.floor_le (by positivity)
  have hH_ge : (N : ℝ) ^ 2 / (2 * t) ≤ H := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) ^ 2 / t)
    have : (N : ℝ) ^ 2 / t = 2 * ((N : ℝ) ^ 2 / (2 * t)) := by ring
    linarith
  have hH_le_N : (H : ℝ) ≤ N := hH_le.trans ((div_le_iff₀ htpos).mpr (by nlinarith))
  have hweyl := weyl_differencing_sq_le (a := N + 1) (b := M) (by omega) (by omega : 1 ≤ H)
    (fun n ↦ (n : ℂ) ^ (-(I * (t : ℂ)))) fun n hn ↦ by
      rw [cpow_neg_I_mul_eq_exp (by have := (Finset.mem_Icc.mp hn).1; omega),
        show -(I * ((t * Real.log n : ℝ) : ℂ)) = ((-(t * Real.log n) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hinner : ∀ d ∈ Finset.Icc 1 (H - 1),
      ‖∑ n ∈ Finset.Icc (N + 1) (M - d),
        ((n + d : ℕ) : ℂ) ^ (-(I * (t : ℂ))) * conj ((n : ℂ) ^ (-(I * (t : ℂ))))‖ ≤
        72 * (N : ℝ) ^ 2 / (t * (d : ℝ)) := by
    intro d hd; rcases Finset.mem_Icc.mp hd with ⟨hd1, hdH⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hterm : ∀ n ∈ Finset.Icc (N + 1) (M - d),
        ((n + d : ℕ) : ℂ) ^ (-(I * (t : ℂ))) * conj ((n : ℂ) ^ (-(I * (t : ℂ)))) =
        Complex.exp (I * ((t * (Real.log n - Real.log (n + d : ℕ)) : ℝ) : ℂ)) := by
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [cpow_neg_I_mul_eq_exp (by omega), cpow_neg_I_mul_eq_exp hn1, ← Complex.exp_conj,
        ← Complex.exp_add]
      congr 1; simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    have hkl := norm_sum_exp_I_le_of_antitone_diff (a := N + 1) (b := M - d)
      (g := fun n ↦ t * (Real.log n - Real.log (n + d : ℕ)))
      (δ := t * (d : ℝ) / (9 * (N : ℝ) ^ 2)) (by positivity) ?_ ?_ ?_
    · exact hkl.trans_eq (by field_simp; ring)
    · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [log_diff_shift_eq (by omega) t]
      have hlog : (d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1) + (d : ℝ)) ≤
          Real.log (1 + (d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1))) := by
        have h1 := Real.one_sub_inv_le_log_of_pos
          (by positivity : (0 : ℝ) < 1 + (d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1)))
        refine (le_of_eq ?_).trans h1; field_simp; ring
      have hn2N : (n : ℝ) ≤ 2 * N := by exact_mod_cast (hnM.trans (Nat.sub_le M d)).trans hM2N
      have hdN : (d : ℝ) ≤ N :=
        (by exact_mod_cast (by omega : d ≤ H) : (d : ℝ) ≤ H).trans hH_le_N
      have hden : (n : ℝ) * ((n : ℝ) + (d : ℝ) + 1) + (d : ℝ) ≤ 9 * (N : ℝ) ^ 2 := by
        nlinarith
      calc t * (d : ℝ) / (9 * (N : ℝ) ^ 2)
          ≤ t * ((d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1) + (d : ℝ))) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hd_pos.le (by positivity) hden) htpos.le
        _ ≤ t * Real.log (1 + (d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hlog htpos.le
    · intro n hn; have hn1 : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [log_diff_shift_eq (by omega) t]
      have hlog : Real.log (1 + (d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1))) ≤
          (d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1)) := by
        linarith [Real.log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < 1 + (d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1)))]
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
      have hdH' : (d : ℝ) ≤ H := by exact_mod_cast (by omega : d ≤ H)
      have h1 : t * ((d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1))) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by positivity)]
        have : t * (H : ℝ) ≤ (N : ℝ) ^ 2 := (le_div_iff₀' htpos).mp hH_le
        nlinarith
      calc t * Real.log (1 + (d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1)))
          ≤ t * ((d : ℝ) / ((n : ℝ) * ((n : ℝ) + (d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hlog htpos.le
        _ ≤ 1 := h1
        _ ≤ π := by linarith [Real.pi_gt_three]
    · intro n han _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [log_diff_shift_eq (by omega) t, log_diff_shift_eq (by omega) t]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) htpos.le
      refine add_le_add le_rfl (div_le_div_of_nonneg_left hd_pos.le (by positivity) ?_)
      push_cast; nlinarith
  have hsum_d : ∑ d ∈ Finset.Icc 1 (H - 1),
      ‖∑ n ∈ Finset.Icc (N + 1) (M - d),
        ((n + d : ℕ) : ℂ) ^ (-(I * (t : ℂ))) * conj ((n : ℂ) ^ (-(I * (t : ℂ))))‖ ≤
      72 * (N : ℝ) ^ 2 / t * (1 + Real.log t) := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), 72 * (N : ℝ) ^ 2 / (t * (d : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = 72 * (N : ℝ) ^ 2 / t * ∑ d ∈ Finset.Icc 1 (H - 1), (1 / (d : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ ≤ 72 * (N : ℝ) ^ 2 / t * (1 + Real.log (max ((H - 1 : ℕ) : ℝ) 1)) := by
          gcongr; exact sum_inv_Icc_le_one_add_log (H - 1)
      _ ≤ 72 * (N : ℝ) ^ 2 / t * (1 + Real.log t) := by
          gcongr
          exact max_le
            ((by exact_mod_cast Nat.sub_le H 1 : ((H - 1 : ℕ) : ℝ) ≤ H).trans
              (hH_le_N.trans hNhi)) (by linarith)
  have hcard : ((Finset.Icc (N + 1) M).card : ℝ) ≤ N := by
    simp only [Nat.card_Icc]; exact_mod_cast (by omega : M + 1 - (N + 1) ≤ N)
  have hfrac : (((Finset.Icc (N + 1) M).card : ℝ) + H) / H ≤ 4 * t / (N : ℝ) := by
    have hHpos : (0 : ℝ) < H := by positivity
    rw [div_le_div_iff₀ hHpos hNpos]
    have h1 : (N : ℝ) ^ 2 / (2 * t) * (4 * t) = 2 * (N : ℝ) ^ 2 := by field_simp; ring
    have h2 : 2 * (N : ℝ) ^ 2 ≤ (H : ℝ) * (4 * t) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right hH_ge (by positivity)
    nlinarith
  have hmain : ‖∑ n ∈ Finset.Icc (N + 1) M, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 ≤
      4 * t + 576 * (N : ℝ) * (1 + Real.log t) := by
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    calc _ ≤ 4 * t / (N : ℝ) * ((N : ℝ) + 2 * (72 * (N : ℝ) ^ 2 / t * (1 + Real.log t))) :=
          hweyl.trans (mul_le_mul hfrac (by linarith) (by positivity) (by positivity))
      _ = 4 * t + 576 * (N : ℝ) * (1 + Real.log t) := by field_simp; ring
  exact weyl_alg_finish hNpos ht hNlo hmain

end RiemannZeta
