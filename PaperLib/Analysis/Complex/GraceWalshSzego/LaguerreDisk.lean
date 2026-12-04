module

public import PaperLib.Analysis.Polynomial.PolarDerivative

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Open-Disk Inversion and Laguerre's Polar Derivative Theorem

This module proves the open-disk Möbius inversion identity on `ℂ` and Laguerre's open-disk
polar-derivative theorem for univariate complex polynomials.

## Main declarations

* `Complex.norm_inv_sub_diskCenter_sq`, `Complex.norm_diskCenter_lt`,
  `Complex.norm_inv_sub_diskCenter_le_iff`, `Complex.norm_inv_sub_diskCenter_lt_iff`,
  `Complex.diskCenter_lt_norm_inv_sub_iff`.
* `Polynomial.polarDeriv_ne_zero_of_ball`, `Polynomial.polarDeriv_ne_zero_of_eval_ne_zero_ball`.
* Witnesses: `Polynomial.polarDeriv_witness_ball`,
  `Polynomial.not_polarDeriv_ne_zero_boundary_witness`.
-/

@[expose] public section

namespace Complex

/-- Exact open-disk inversion identity for `w, u : ℂ` with `‖w‖ < κ` and `u ≠ w`:
`‖(u - w)⁻¹ - star w / (κ^2 - ‖w‖^2)‖^2 - (κ / (κ^2 - ‖w‖^2))^2`
`= (κ^2 - ‖u‖^2) / ((κ^2 - ‖w‖^2) * ‖u - w‖^2)`. -/
theorem norm_inv_sub_diskCenter_sq {κ : ℝ} (hκ : 0 < κ) {w u : ℂ} (hw : ‖w‖ < κ)
    (huw : u ≠ w) :
    ‖(u - w)⁻¹ - star w / ((κ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 -
        (κ / (κ ^ 2 - ‖w‖ ^ 2)) ^ 2 =
      (κ ^ 2 - ‖u‖ ^ 2) / ((κ ^ 2 - ‖w‖ ^ 2) * ‖u - w‖ ^ 2) := by
  set E : ℝ := κ ^ 2 - ‖w‖ ^ 2
  have hE : 0 < E := by
    have hsq : ‖w‖ ^ 2 < κ ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hκ, abs_of_nonneg (norm_nonneg w)]; exact hw)
    linarith
  have hsub_ne : u - w ≠ 0 := sub_ne_zero.mpr huw
  have hzn : ‖u - w‖ ^ 2 ≠ 0 := (by positivity : 0 < ‖u - w‖ ^ 2).ne'
  have hEc : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE.ne'
  have halg :
      (u - w)⁻¹ - star w / (E : ℂ) =
        ((E : ℂ) - star w * (u - w)) / ((u - w) * (E : ℂ)) := by
    field_simp [hsub_ne, hEc]
  have hstar : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnum_eq : (E : ℂ) - star w * (u - w) = ((κ ^ 2 : ℝ) : ℂ) - star w * u := by
    calc
      (E : ℂ) - star w * (u - w)
          = ((κ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ) + star w * w - star w * u := by ring
      _ = ((κ ^ 2 : ℝ) : ℂ) - star w * u := by rw [hstar]; push_cast; ring
  have hnum_sq :
      ‖((κ ^ 2 : ℝ) : ℂ) - star w * u‖ ^ 2 - κ ^ 2 * ‖u - w‖ ^ 2 =
        E * (κ ^ 2 - ‖u‖ ^ 2) := by
    rw [Complex.star_def]
    simp only [E, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_im]
    ring
  rw [halg, hnum_eq, norm_div, norm_mul, Complex.norm_of_nonneg hE.le, div_pow, mul_pow, div_pow]
  calc
    ‖((κ ^ 2 : ℝ) : ℂ) - star w * u‖ ^ 2 / (‖u - w‖ ^ 2 * E ^ 2) - κ ^ 2 / E ^ 2
        = (‖((κ ^ 2 : ℝ) : ℂ) - star w * u‖ ^ 2 - κ ^ 2 * ‖u - w‖ ^ 2) /
            (‖u - w‖ ^ 2 * E ^ 2) := by field_simp [hzn, hE.ne']
    _ = (κ ^ 2 - ‖u‖ ^ 2) / (E * ‖u - w‖ ^ 2) := by rw [hnum_sq]; field_simp [hzn, hE.ne']

/-- The inversion disk center `star w / (κ^2 - ‖w‖^2)` lies strictly inside radius
`κ / (κ^2 - ‖w‖^2)` whenever `‖w‖ < κ`. -/
theorem norm_diskCenter_lt {κ : ℝ} {w : ℂ} (hw : ‖w‖ < κ) :
    ‖star w / ((κ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ < κ / (κ ^ 2 - ‖w‖ ^ 2) := by
  have hE : 0 < κ ^ 2 - ‖w‖ ^ 2 := by
    have hsq : ‖w‖ ^ 2 < κ ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg w) (by decide : 2 ≠ 0)
    linarith
  rw [norm_div, norm_star, Complex.norm_of_nonneg hE.le]
  exact div_lt_div_of_pos_right hw hE

/-- Closed-disk characterization of exterior points under open-disk inversion:
for `0 < κ`, `‖w‖ < κ`, and `u ≠ w`, `‖(u - w)⁻¹ - c‖ ≤ R ↔ κ ≤ ‖u‖`. -/
theorem norm_inv_sub_diskCenter_le_iff {κ : ℝ} (hκ : 0 < κ) {w u : ℂ} (hw : ‖w‖ < κ)
    (huw : u ≠ w) :
    ‖(u - w)⁻¹ - star w / ((κ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ ≤ κ / (κ ^ 2 - ‖w‖ ^ 2) ↔
      κ ≤ ‖u‖ := by
  have hE : 0 < κ ^ 2 - ‖w‖ ^ 2 := by
    have hsq : ‖w‖ ^ 2 < κ ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg w) (by decide : 2 ≠ 0)
    linarith
  have hden : 0 < (κ ^ 2 - ‖w‖ ^ 2) * ‖u - w‖ ^ 2 :=
    mul_pos hE (by have : u - w ≠ 0 := sub_ne_zero.mpr huw; positivity)
  have hR : 0 ≤ κ / (κ ^ 2 - ‖w‖ ^ 2) := div_nonneg hκ.le hE.le
  have hsq := norm_inv_sub_diskCenter_sq hκ hw huw
  refine ⟨fun hle ↦ ?_, fun hku ↦ ?_⟩
  · have hsub : (κ ^ 2 - ‖u‖ ^ 2) / ((κ ^ 2 - ‖w‖ ^ 2) * ‖u - w‖ ^ 2) ≤ 0 := by
      rw [← hsq]; linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    have hnum : κ ^ 2 - ‖u‖ ^ 2 ≤ 0 := (div_le_iff₀ hden).mp hsub |>.trans_eq (zero_mul _)
    exact le_of_sq_le_sq (by linarith) (norm_nonneg u)
  · have hnum : κ ^ 2 - ‖u‖ ^ 2 ≤ 0 := by
      linarith [pow_le_pow_left₀ hκ.le hku 2]
    have hdiv : (κ ^ 2 - ‖u‖ ^ 2) / ((κ ^ 2 - ‖w‖ ^ 2) * ‖u - w‖ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hden.le
    exact le_of_sq_le_sq (by linarith [hsq]) hR

/-- Strict exterior characterization under open-disk inversion:
for `0 < κ`, `‖w‖ < κ`, and `u ≠ w`, `‖(u - w)⁻¹ - c‖ < R ↔ κ < ‖u‖`. -/
theorem norm_inv_sub_diskCenter_lt_iff {κ : ℝ} (hκ : 0 < κ) {w u : ℂ} (hw : ‖w‖ < κ)
    (huw : u ≠ w) :
    ‖(u - w)⁻¹ - star w / ((κ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ < κ / (κ ^ 2 - ‖w‖ ^ 2) ↔
      κ < ‖u‖ := by
  have hE : 0 < κ ^ 2 - ‖w‖ ^ 2 := by
    have hsq : ‖w‖ ^ 2 < κ ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg w) (by decide : 2 ≠ 0)
    linarith
  have hden : 0 < (κ ^ 2 - ‖w‖ ^ 2) * ‖u - w‖ ^ 2 :=
    mul_pos hE (by have : u - w ≠ 0 := sub_ne_zero.mpr huw; positivity)
  have hR : 0 ≤ κ / (κ ^ 2 - ‖w‖ ^ 2) := div_nonneg hκ.le hE.le
  have hsq := norm_inv_sub_diskCenter_sq hκ hw huw
  refine ⟨fun hlt ↦ ?_, fun hku ↦ ?_⟩
  · have hsub : (κ ^ 2 - ‖u‖ ^ 2) / ((κ ^ 2 - ‖w‖ ^ 2) * ‖u - w‖ ^ 2) < 0 := by
      rw [← hsq]
      linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0)]
    have hnum : κ ^ 2 - ‖u‖ ^ 2 < 0 := (div_lt_iff₀ hden).mp hsub |>.trans_eq (zero_mul _)
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u) (by linarith)
  · have hnum : κ ^ 2 - ‖u‖ ^ 2 < 0 := by
      linarith [pow_lt_pow_left₀ hku hκ.le (by decide : 2 ≠ 0)]
    have hdiv : (κ ^ 2 - ‖u‖ ^ 2) / ((κ ^ 2 - ‖w‖ ^ 2) * ‖u - w‖ ^ 2) < 0 :=
      div_neg_of_neg_of_pos hnum hden
    exact lt_of_pow_lt_pow_left₀ 2 hR (by linarith [hsq])

/-- Open-disk characterization under disk inversion:
for `0 < κ`, `‖w‖ < κ`, and `u ≠ w`, `R < ‖(u - w)⁻¹ - c‖ ↔ ‖u‖ < κ`. -/
theorem diskCenter_lt_norm_inv_sub_iff {κ : ℝ} (hκ : 0 < κ) {w u : ℂ} (hw : ‖w‖ < κ)
    (huw : u ≠ w) :
    κ / (κ ^ 2 - ‖w‖ ^ 2) < ‖(u - w)⁻¹ - star w / ((κ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ ↔
      ‖u‖ < κ := by
  rw [← not_le, ← not_le, norm_inv_sub_diskCenter_le_iff hκ hw huw]

end Complex

namespace Polynomial

/-- **Laguerre's Polar Derivative Theorem on Open Disks**: if `0 < κ`, `g : ℂ[X]` is nonzero with
`g.natDegree ≤ n` (`1 ≤ n`) and every root `r` of `g` satisfies `κ ≤ ‖r‖`, then for all
`‖ζ‖ < κ` and `‖w‖ < κ`, `(polarDeriv n ζ g).eval w ≠ 0`. -/
theorem polarDeriv_ne_zero_of_ball {κ : ℝ} (hκ : 0 < κ) {g : ℂ[X]} (hg : g ≠ 0) {n : ℕ}
    (hdeg : g.natDegree ≤ n) (hn : 1 ≤ n) (hroots : ∀ r : ℂ, g.IsRoot r → κ ≤ ‖r‖)
    {ζ w : ℂ} (hζ : ‖ζ‖ < κ) (hw : ‖w‖ < κ) :
    (polarDeriv n ζ g).eval w ≠ 0 := by
  intro hev
  have hgw : g.eval w ≠ 0 := fun h0 ↦ hw.not_ge (hroots w h0)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζw : ζ ≠ w := by
    rintro rfl
    rw [eval_polarDeriv_self, mul_eq_zero] at hev
    exact hgw (hev.resolve_left hn_ne)
  have hsplit : g.Splits := IsAlgClosed.splits g
  have hcard : g.roots.card ≤ n := by
    rw [← hsplit.natDegree_eq_card_roots]; exact hdeg
  have hdiv : (n : ℂ) + (ζ - w) * (g.derivative.eval w / g.eval w) = 0 := by
    rw [eval_polarDeriv] at hev
    have := congrArg (· / g.eval w) hev
    rwa [add_div, mul_div_cancel_right₀ _ hgw, mul_div_assoc, zero_div] at this
  rw [hsplit.eval_derivative_div_eval_of_ne_zero hgw] at hdiv
  have hmap_neg :
      (g.roots.map fun r ↦ 1 / (w - r)).sum = -(g.roots.map fun r ↦ (r - w)⁻¹).sum := by
    have hcongr : g.roots.map (fun r ↦ 1 / (w - r)) = g.roots.map (fun r ↦ -(r - w)⁻¹) := by
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      rw [one_div, show w - r = -(r - w) by ring, neg_inv]
    rw [hcongr]
    induction g.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, add_comm]
  rw [hmap_neg] at hdiv
  set S : ℂ := (g.roots.map fun r ↦ (r - w)⁻¹).sum
  have hS_eq : (ζ - w) * S = (n : ℂ) := by linear_combination -hdiv
  have hζw_ne : ζ - w ≠ 0 := sub_ne_zero.mpr hζw
  have hinv_eq : (ζ - w)⁻¹ = (n : ℂ)⁻¹ * S := by
    calc
      (ζ - w)⁻¹ = (ζ - w)⁻¹ * ((n : ℂ)⁻¹ * ((ζ - w) * S)) := by
        rw [hS_eq, inv_mul_cancel₀ hn_ne, mul_one]
      _ = (n : ℂ)⁻¹ * (((ζ - w)⁻¹ * (ζ - w)) * S) := by ring
      _ = (n : ℂ)⁻¹ * S := by rw [inv_mul_cancel₀ hζw_ne, one_mul]
  set E : ℝ := κ ^ 2 - ‖w‖ ^ 2
  set c : ℂ := star w / (E : ℂ)
  set R : ℝ := κ / E
  have hc_lt : ‖0 - c‖ ≤ R := by
    rw [zero_sub, norm_neg]
    exact (Complex.norm_diskCenter_lt hw).le
  have hroot_le : ∀ r ∈ g.roots, ‖(r - w)⁻¹ - c‖ ≤ R := fun r hr ↦ by
    have hkr : κ ≤ ‖r‖ := hroots r ((mem_roots hg).mp hr)
    have hrw : r ≠ w := fun h ↦ by rw [h] at hkr; exact hw.not_ge hkr
    exact (Complex.norm_inv_sub_diskCenter_le_iff hκ hw hrw).mpr hkr
  have hdiff :
      (ζ - w)⁻¹ - c =
        (n : ℂ)⁻¹ * ((g.roots.map fun r ↦ (r - w)⁻¹ - c).sum +
          ((n - g.roots.card : ℕ) : ℂ) * (0 - c)) := by
    have hsum_sub :
        (g.roots.map fun r ↦ (r - w)⁻¹ - c).sum = S - (g.roots.card : ℂ) * c := by
      rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    rw [hinv_eq, hsum_sub, Nat.cast_sub hcard]
    field_simp [hn_ne]
    ring
  have hsum_norm :
      ‖(g.roots.map fun r ↦ (r - w)⁻¹ - c).sum + ((n - g.roots.card : ℕ) : ℂ) * (0 - c)‖ ≤
        (n : ℝ) * R := by
    have h1 : ‖(g.roots.map fun r ↦ (r - w)⁻¹ - c).sum‖ ≤ (g.roots.card : ℝ) * R := by
      refine (norm_multiset_sum_le _).trans ?_
      have hle := Multiset.sum_map_le_sum_map (fun r ↦ ‖(r - w)⁻¹ - c‖) (fun _ ↦ R) hroot_le
      simpa [Multiset.map_map, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using hle
    have h2 : ‖((n - g.roots.card : ℕ) : ℂ) * (0 - c)‖ ≤ ((n - g.roots.card : ℕ) : ℝ) * R := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hc_lt (Nat.cast_nonneg _)
    calc
      ‖(g.roots.map fun r ↦ (r - w)⁻¹ - c).sum + ((n - g.roots.card : ℕ) : ℂ) * (0 - c)‖
          ≤ ‖(g.roots.map fun r ↦ (r - w)⁻¹ - c).sum‖ +
              ‖((n - g.roots.card : ℕ) : ℂ) * (0 - c)‖ := norm_add_le _ _
      _ ≤ (g.roots.card : ℝ) * R + ((n - g.roots.card : ℕ) : ℝ) * R := add_le_add h1 h2
      _ = (n : ℝ) * R := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hcard]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_le : ‖(ζ - w)⁻¹ - c‖ ≤ R := by
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (n : ℝ)⁻¹ *
          ‖(g.roots.map fun r ↦ (r - w)⁻¹ - c).sum + ((n - g.roots.card : ℕ) : ℂ) * (0 - c)‖
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * R) :=
        mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hn_pos.le)
      _ = R := by field_simp [hn_pos.ne']
  have hκζ : κ ≤ ‖ζ‖ := (Complex.norm_inv_sub_diskCenter_le_iff hκ hw hζw).mp hinv_le
  exact hζ.not_ge hκζ

/-- Evaluation-hypothesized form of Laguerre's open-disk polar-derivative theorem. -/
theorem polarDeriv_ne_zero_of_eval_ne_zero_ball {κ : ℝ} (hκ : 0 < κ) {g : ℂ[X]} (hg : g ≠ 0)
    {n : ℕ} (hdeg : g.natDegree ≤ n) (hn : 1 ≤ n)
    (hball : ∀ z : ℂ, ‖z‖ < κ → g.eval z ≠ 0) {ζ w : ℂ} (hζ : ‖ζ‖ < κ) (hw : ‖w‖ < κ) :
    (polarDeriv n ζ g).eval w ≠ 0 :=
  polarDeriv_ne_zero_of_ball hκ hg hdeg hn
    (fun r hr ↦ not_lt.mp fun hlt ↦ hball r hlt hr) hζ hw

/-- Positive witness for `Polynomial.polarDeriv_ne_zero_of_ball` on `g = X - 2` (`κ = 2`,
`n = 2`), showing `(polarDeriv 2 ζ (X - 2)).eval w ≠ 0` for `‖ζ‖ < 2` and `‖w‖ < 2`. -/
theorem polarDeriv_witness_ball {ζ w : ℂ} (hζ : ‖ζ‖ < 2) (hw : ‖w‖ < 2) :
    (polarDeriv 2 ζ (X - C (2 : ℂ))).eval w ≠ 0 := by
  refine polarDeriv_ne_zero_of_ball (by norm_num : (0 : ℝ) < 2)
    (X_sub_C_ne_zero 2) (by compute_degree!) (by omega) ?_ hζ hw
  intro r hr
  rw [IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at hr
  subst hr; norm_num

/-- Boundary sharpness for `Polynomial.polarDeriv_ne_zero_of_ball`: at `‖ζ‖ = κ` (`ζ = κ`),
`polarDeriv 1 κ (X - C κ) = 0`, vanishing at `w = 0` (`‖0‖ < κ`). -/
theorem not_polarDeriv_ne_zero_boundary_witness {κ : ℝ} (hκ : 0 < κ) :
    let g : ℂ[X] := X - C (κ : ℂ)
    (∀ r : ℂ, g.IsRoot r → κ ≤ ‖r‖) ∧ ‖(κ : ℂ)‖ = κ ∧
      (polarDeriv 1 (κ : ℂ) g).eval 0 = 0 := by
  refine ⟨fun r hr ↦ ?_, Complex.norm_of_nonneg hκ.le, ?_⟩
  · rw [IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at hr
    rw [hr, Complex.norm_of_nonneg hκ.le]
  · simp

end Polynomial
