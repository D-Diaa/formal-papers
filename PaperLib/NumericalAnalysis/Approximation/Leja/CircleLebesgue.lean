module

public import PaperLib.NumericalAnalysis.Approximation.Leja.ChebyshevFiber

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Disk Lebesgue Constant Bounds on Leja Circle Sets

Reusable infrastructure for Chkifa's binary Lebesgue constant estimate on symmetric unit-circle
nodal sets (`IsLejaCircleSet`):

* `Leja.rootsOfUnityLebesgueConstant_two_pow_le_self`: dyadic roots-of-unity Lebesgue bound
  $U_{2^d} \le 2^d$.
* `Leja.diskLebesgueConstant_isLejaCircleSet_le`: strong-induction bound on $\sigma_1(l)$ proving
  that for every `IsLejaCircleSet s l Z`,
  - if $l = 0$, `diskLebesgueConstant Z ≤ 2 * 2^s`;
  - if $l \ge 1$, `diskLebesgueConstant Z ≤ 6 * 2^(s + σ₁(l) - σ₀(l)) * U_{2^{σ₀(l)}}`.
-/

public section

open scoped Polynomial

namespace Leja

/-- The Lebesgue constant of the $(2^d)$-th roots of unity on the unit disk is at most $2^d$. -/
theorem rootsOfUnityLebesgueConstant_two_pow_le_self (d : ℕ) :
    rootsOfUnityLebesgueConstant (2 ^ d) ≤ (2 : ℝ) ^ d := by
  exact_mod_cast (rootsOfUnityLebesgueConstant_le_self (2 ^ d))

private lemma norm_lagrange_basis_eq_div {S : Finset ℂ} {w z : ℂ} :
    ‖(Lagrange.basis S id w).eval z‖ =
      ‖∏ u ∈ S.erase w, (z - u)‖ / ‖∏ u ∈ S.erase w, (w - u)‖ := by
  rw [Lagrange.basis, Polynomial.eval_prod, norm_prod, norm_prod, norm_prod,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  dsimp only [id_eq]
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_inv, div_eq_mul_inv, mul_comm]

private lemma norm_prod_le_of_isLejaCircleSet_prod {s l : ℕ} {Wp : Finset ℂ} {c : ℕ → ℂ}
    (hl : Odd l)
    (hc_norm : ∀ k ∈ Finset.equivBitIndices (l - 1), ‖c k‖ = 1)
    (hWp_prod : ∏ w ∈ Wp, (Polynomial.X - Polynomial.C w) =
      (Polynomial.X ^ 2 ^ (s + 1) - 1) *
        ∏ k ∈ Finset.equivBitIndices (l - 1),
          (Polynomial.X ^ 2 ^ k - Polynomial.C (c k)) *
            (Polynomial.X ^ 2 ^ k - Polynomial.C (starRingEnd ℂ (c k))))
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∏ u ∈ Wp, (z - u)‖ ≤ 2 * (4 : ℝ) ^ (l.popcount - 1) := by
  have hm_sub : (l - 1).popcount = l.popcount - 1 := popcount_sub_one_of_odd hl
  have hev := congrArg (Polynomial.eval z) hWp_prod
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one] at hev
  rw [hev, norm_mul]
  have h1 : ‖z ^ 2 ^ (s + 1) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_pow, hz, one_pow, norm_one]; norm_num)
  have h2 : ‖∏ k ∈ Finset.equivBitIndices (l - 1),
      (z ^ 2 ^ k - c k) * (z ^ 2 ^ k - starRingEnd ℂ (c k))‖ ≤
      (4 : ℝ) ^ (l.popcount - 1) := by
    rw [norm_prod, ← hm_sub, Nat.popcount_def, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
    rw [norm_mul]
    have ha : ‖z ^ 2 ^ k - c k‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_pow, hz, one_pow, hc_norm k hk]; norm_num)
    have hb' : ‖z ^ 2 ^ k - starRingEnd ℂ (c k)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        rw [norm_pow, hz, one_pow, Complex.norm_conj, hc_norm k hk]; norm_num)
    calc ‖z ^ 2 ^ k - c k‖ * ‖z ^ 2 ^ k - starRingEnd ℂ (c k)‖
        ≤ 2 * 2 := mul_le_mul ha hb' (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)

private lemma norm_mul_conj_sub_eq_two_abs_re {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(u - v) * (u - starRingEnd ℂ v)‖ = 2 * |u.re - v.re| := by
  have hum : u * starRingEnd ℂ u = 1 := by rw [Complex.mul_conj', hu]; norm_num
  have hvm : v * starRingEnd ℂ v = 1 := by rw [Complex.mul_conj', hv]; norm_num
  have hus : u + starRingEnd ℂ u = 2 * (u.re : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hvs : v + starRingEnd ℂ v = 2 * (v.re : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hfac : (u - v) * (u - starRingEnd ℂ v) = u * (2 * ((u.re : ℂ) - (v.re : ℂ))) := by
    linear_combination hvm - hum + u * hus - u * hvs
  rw [show (u.re : ℂ) - (v.re : ℂ) = ((u.re - v.re : ℝ) : ℂ) by push_cast; rfl] at hfac
  rw [hfac, norm_mul, hu, one_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs]

private lemma odd_step_lead_pair_bound {s l : ℕ} {W Wp : Finset ℂ}
    (hW : IsLejaCircleSet s l W) (hl : Odd l)
    {η b : ℂ} {c : ℕ → ℂ} (hη : η = Complex.I ∨ η = -Complex.I)
    (hb_norm : ‖b‖ = 1) (hb_ne_sb : b ≠ starRingEnd ℂ b) (hb_top : b ^ 2 ^ s = η)
    (hc_norm : ∀ k ∈ Finset.equivBitIndices (l - 1), ‖c k‖ = 1)
    (hb_rel : ∀ k ∈ Finset.equivBitIndices (l - 1), b ^ 2 ^ k = -c k)
    (hWp_eq : Wp = (W.erase b).erase (starRingEnd ℂ b))
    (hW_eq : W = insert b (insert (starRingEnd ℂ b) Wp))
    (hWp_set : IsLejaCircleSet s (l - 1) Wp)
    (hWp_prod : ∏ w ∈ Wp, (Polynomial.X - Polynomial.C w) =
      (Polynomial.X ^ 2 ^ (s + 1) - 1) *
        ∏ k ∈ Finset.equivBitIndices (l - 1),
          (Polynomial.X ^ 2 ^ k - Polynomial.C (c k)) *
            (Polynomial.X ^ 2 ^ k - Polynomial.C (starRingEnd ℂ (c k))))
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Lagrange.basis W id b).eval z‖ ≤ (2 : ℝ) ^ s ∧
    ‖(Lagrange.basis W id (starRingEnd ℂ b)).eval z‖ ≤ (2 : ℝ) ^ s := by
  classical
  have hl1 : 1 ≤ l := by rcases hl with ⟨k, rfl⟩; omega
  have hm1 : 1 ≤ l.popcount := Nat.popcount_pos_iff.mpr hl1
  have hm_sub : (l - 1).popcount = l.popcount - 1 := popcount_sub_one_of_odd hl
  have hb_not_Wp : b ∉ Wp := by simp [hWp_eq]
  have hsb_not_Wp : starRingEnd ℂ b ∉ Wp := by simp [hWp_eq]
  have hb_not_ins : b ∉ insert (starRingEnd ℂ b) Wp := fun h ↦ by
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hb_ne_sb h1
    · exact hb_not_Wp h2
  have hlb_b := (normNodal_double_angle_lower_bounds hW hl hη hb_norm hb_top hb_rel
    (hWp_eq ▸ hWp_set) (hWp_eq ▸ hWp_prod) hc_norm).1
  rw [← hWp_eq] at hlb_b
  set Pp := Wp.image Complex.re
  have hPp_card : Pp.card = 2 ^ s + 1 + (l - 1) := isLejaCircleSet_re_card hWp_set
  have hden_b : (2 : ℝ) ^ ((2 * l.popcount : ℤ) - (s : ℤ)) ≤
      ‖b - starRingEnd ℂ b‖ * ‖∏ u ∈ Wp, (b - u)‖ := by
    have hA := norm_nodal_unit_circle_preimage_eval
      (Finset.mem_image.mpr ⟨1, isLejaCircleSet_one_mem hWp_set, by simp⟩)
      (Finset.mem_image.mpr ⟨-1, isLejaCircleSet_neg_one_mem hWp_set, by simp⟩)
      (fun y hy ↦ isLejaCircleSet_re_mem_Icc hWp_set hy)
      (isLejaCircleSet_mem_iff_re hWp_set) hb_norm
    have hle_exp : 1 + (l - 1).popcount ≤ 2 ^ s + (l - 1) := by
      have := Nat.one_le_two_pow (n := s); have := Nat.popcount_le_self (l - 1); omega
    have hpow_split : (2 : ℝ) ^ Pp.card =
        (2 : ℝ) ^ (l.popcount + 1) * (2 : ℝ) ^ (2 ^ s + (l - 1) - 1 - (l - 1).popcount) := by
      rw [← pow_add, hPp_card, hm_sub]; congr 1; omega
    rw [hpow_split, mul_assoc ((2 : ℝ) ^ (l.popcount + 1)), ← normNodal_def, norm_mul] at hA
    rw [hA]
    calc (2 : ℝ) ^ ((2 * l.popcount : ℤ) - (s : ℤ))
        = (2 : ℝ) ^ ((l.popcount + 1 : ℕ) : ℤ) * (2 : ℝ) ^ ((l.popcount : ℤ) - 1 - (s : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (l.popcount + 1) * normNodal s (l - 1) Pp b.re := by
          rw [zpow_natCast]; gcongr
  have hden_pos : 0 < ‖b - starRingEnd ℂ b‖ * ‖∏ u ∈ Wp, (b - u)‖ :=
    lt_of_lt_of_le (by positivity) hden_b
  have hnum_le_s : ∀ u : ℂ, ‖u‖ = 1 →
      ‖z - u‖ * ‖∏ x ∈ Wp, (z - x)‖ ≤
        (2 : ℝ) ^ s * (‖b - starRingEnd ℂ b‖ * ‖∏ x ∈ Wp, (b - x)‖) := fun u hu ↦ by
    have hzu : ‖z - u‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hz, hu]; norm_num)
    have hnod := norm_prod_le_of_isLejaCircleSet_prod hl hc_norm hWp_prod hz
    calc ‖z - u‖ * ‖∏ x ∈ Wp, (z - x)‖
        ≤ 2 * (2 * (4 : ℝ) ^ (l.popcount - 1)) :=
          mul_le_mul hzu hnod (norm_nonneg _) (by norm_num)
      _ = (2 : ℝ) ^ (2 * l.popcount) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
            show (2 : ℝ) * (2 * (2 : ℝ) ^ (2 * (l.popcount - 1))) =
              (2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (l.popcount - 1)) by ring, ← pow_add]
          congr 1; omega
      _ = (2 : ℝ) ^ s * (2 : ℝ) ^ ((2 * l.popcount : ℤ) - (s : ℤ)) := by
          rw [← zpow_natCast (2 : ℝ) (2 * l.popcount), ← zpow_natCast (2 : ℝ) s,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      _ ≤ (2 : ℝ) ^ s * (‖b - starRingEnd ℂ b‖ * ‖∏ x ∈ Wp, (b - x)‖) := by gcongr
  constructor
  · rw [norm_lagrange_basis_eq_div, show W.erase b = insert (starRingEnd ℂ b) Wp by
      rw [hW_eq, Finset.erase_insert hb_not_ins],
      Finset.prod_insert hsb_not_Wp, Finset.prod_insert hsb_not_Wp,
      norm_mul, norm_mul, div_le_iff₀ hden_pos]
    exact hnum_le_s (starRingEnd ℂ b) ((Complex.norm_conj b).trans hb_norm)
  · rw [norm_lagrange_basis_eq_div, show W.erase (starRingEnd ℂ b) = insert b Wp by
      rw [hW_eq, Finset.erase_insert_of_ne hb_ne_sb, Finset.erase_insert hsb_not_Wp],
      Finset.prod_insert hb_not_Wp, Finset.prod_insert hb_not_Wp, norm_mul, norm_mul]
    have hconj_den : ‖starRingEnd ℂ b - b‖ * ‖∏ x ∈ Wp, (starRingEnd ℂ b - x)‖ =
        ‖b - starRingEnd ℂ b‖ * ‖∏ x ∈ Wp, (b - x)‖ := by
      rw [norm_sub_rev (starRingEnd ℂ b) b]; congr 1
      have hbij : ∏ x ∈ Wp, (starRingEnd ℂ b - x) = starRingEnd ℂ (∏ u ∈ Wp, (b - u)) := by
        rw [map_prod]
        refine Finset.prod_nbij (starRingEnd ℂ)
          (fun u hu ↦ (isLejaCircleSet_conj_mem_iff hWp_set u).mpr hu)
          (fun u _ v _ h ↦ (starRingEnd ℂ).injective h)
          (fun x hx ↦ ⟨starRingEnd ℂ x, (isLejaCircleSet_conj_mem_iff hWp_set x).mpr hx, by simp⟩)
          (fun u _ ↦ by simp)
      rw [hbij, Complex.norm_conj]
    rw [hconj_den, div_le_iff₀ hden_pos]
    exact hnum_le_s b hb_norm

private lemma odd_step_prev_term_le {s l : ℕ} {W Wp : Finset ℂ}
    {b : ℂ} (hb_norm : ‖b‖ = 1) (hb_ne_sb : b ≠ starRingEnd ℂ b)
    (hbre_not : b.re ∉ Wp.image Complex.re)
    (hWp_eq : Wp = (W.erase b).erase (starRingEnd ℂ b))
    (hW_eq : W = insert b (insert (starRingEnd ℂ b) Wp))
    (hWp_set : IsLejaCircleSet s (l - 1) Wp)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : w ∈ Wp) :
    ‖(Lagrange.basis W id w).eval z‖ ≤
      ‖(Lagrange.basis Wp id w).eval z‖ +
        ‖∏ u ∈ Wp, (z - u)‖ * (|w.re - b.re| * ‖∏ u ∈ Wp.erase w, (w - u)‖)⁻¹ := by
  classical
  have hwn : ‖w‖ = 1 := isLejaCircleSet_norm_eq_one hWp_set hw
  have hw_er : w ∈ (W.erase b).erase (starRingEnd ℂ b) := hWp_eq ▸ hw
  have hw_ne_b : w ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_er).2).1
  have hw_ne_sb : w ≠ starRingEnd ℂ b := (Finset.mem_erase.mp hw_er).1
  have herase_w : W.erase w = insert b (insert (starRingEnd ℂ b) (Wp.erase w)) := by
    rw [hW_eq, Finset.erase_insert_of_ne hw_ne_b.symm, Finset.erase_insert_of_ne hw_ne_sb.symm]
  have hb_not_er : b ∉ insert (starRingEnd ℂ b) (Wp.erase w) := fun h ↦ by
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hb_ne_sb h1
    · have := Finset.mem_of_mem_erase h2; simp [hWp_eq] at this
  have hsb_not_er : starRingEnd ℂ b ∉ Wp.erase w := fun h ↦ by
    have := Finset.mem_of_mem_erase h; simp [hWp_eq] at this
  rw [norm_lagrange_basis_eq_div, norm_lagrange_basis_eq_div, herase_w,
    Finset.prod_insert hb_not_er, Finset.prod_insert hsb_not_er,
    Finset.prod_insert hb_not_er, Finset.prod_insert hsb_not_er,
    ← mul_assoc (z - b), ← mul_assoc (w - b),
    norm_mul ((z - b) * (z - starRingEnd ℂ b)),
    norm_mul ((w - b) * (w - starRingEnd ℂ b)),
    norm_mul_conj_sub_eq_two_abs_re hz hb_norm,
    norm_mul_conj_sub_eq_two_abs_re hwn hb_norm]
  have hwre_ne : |w.re - b.re| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦
    hbre_not (h ▸ Finset.mem_image_of_mem _ hw))
  have hwre_pos : 0 < |w.re - b.re| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦
    hbre_not (h ▸ Finset.mem_image_of_mem _ hw))
  have hratio : (2 * |z.re - b.re|) / (2 * |w.re - b.re|) ≤
      1 + |z.re - w.re| / |w.re - b.re| := by
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_le_iff₀ hwre_pos]
    calc |z.re - b.re| ≤ |w.re - b.re| + |z.re - w.re| := by
          simpa [add_comm] using abs_sub_le z.re w.re b.re
      _ = (1 + |z.re - w.re| / |w.re - b.re|) * |w.re - b.re| := by field_simp [hwre_ne]
  have hzw_le : |z.re - w.re| * ‖∏ u ∈ Wp.erase w, (z - u)‖ ≤ ‖∏ u ∈ Wp, (z - u)‖ := by
    have h1 := norm_mul_conj_sub_eq_two_abs_re hz hwn
    have h2 : ‖z - starRingEnd ℂ w‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [hz, Complex.norm_conj, hwn]; norm_num)
    have h3 : 2 * |z.re - w.re| ≤ 2 * ‖z - w‖ := by
      rw [← h1, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    rw [← Finset.mul_prod_erase Wp (fun u ↦ z - u) hw, norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  calc 2 * |z.re - b.re| * ‖∏ x ∈ Wp.erase w, (z - x)‖ /
        (2 * |w.re - b.re| * ‖∏ x ∈ Wp.erase w, (w - x)‖)
      = ((2 * |z.re - b.re|) / (2 * |w.re - b.re|)) *
          (‖∏ x ∈ Wp.erase w, (z - x)‖ / ‖∏ x ∈ Wp.erase w, (w - x)‖) := by ring
    _ ≤ (1 + |z.re - w.re| / |w.re - b.re|) *
          (‖∏ x ∈ Wp.erase w, (z - x)‖ / ‖∏ x ∈ Wp.erase w, (w - x)‖) :=
        mul_le_mul_of_nonneg_right hratio (div_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖∏ x ∈ Wp.erase w, (z - x)‖ / ‖∏ x ∈ Wp.erase w, (w - x)‖ +
          (|z.re - w.re| * ‖∏ x ∈ Wp.erase w, (z - x)‖) *
            (|w.re - b.re| * ‖∏ x ∈ Wp.erase w, (w - x)‖)⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ ≤ ‖∏ x ∈ Wp.erase w, (z - x)‖ / ‖∏ x ∈ Wp.erase w, (w - x)‖ +
          ‖∏ x ∈ Wp, (z - x)‖ *
            (|w.re - b.re| * ‖∏ x ∈ Wp.erase w, (w - x)‖)⁻¹ := by gcongr

private lemma odd_step_prev_sum_bound {s l : ℕ} {W Wp : Finset ℂ}
    (hW : IsLejaCircleSet s l W) (hl : Odd l)
    {η b : ℂ} {c : ℕ → ℂ} (hη : η = Complex.I ∨ η = -Complex.I)
    (hb_norm : ‖b‖ = 1) (hb_ne_sb : b ≠ starRingEnd ℂ b) (hb_top : b ^ 2 ^ s = η)
    (hbre_not : b.re ∉ Wp.image Complex.re)
    (hc_norm : ∀ k ∈ Finset.equivBitIndices (l - 1), ‖c k‖ = 1)
    (hb_rel : ∀ k ∈ Finset.equivBitIndices (l - 1), b ^ 2 ^ k = -c k)
    (hWp_eq : Wp = (W.erase b).erase (starRingEnd ℂ b))
    (hW_eq : W = insert b (insert (starRingEnd ℂ b) Wp))
    (hWp_mem : ∀ w : ℂ, w ∈ (W.erase b).erase (starRingEnd ℂ b) ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices (l - 1), w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k))
    (hWp_set : IsLejaCircleSet s (l - 1) Wp)
    (hWp_prod : ∏ w ∈ Wp, (Polynomial.X - Polynomial.C w) =
      (Polynomial.X ^ 2 ^ (s + 1) - 1) *
        ∏ k ∈ Finset.equivBitIndices (l - 1),
          (Polynomial.X ^ 2 ^ k - Polynomial.C (c k)) *
            (Polynomial.X ^ 2 ^ k - Polynomial.C (starRingEnd ℂ (c k))))
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ w ∈ Wp, ‖(Lagrange.basis W id w).eval z‖ ≤
      diskLebesgueConstant Wp +
        (2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ (s + l.popcount) := by
  have hl1 : 1 ≤ l := by rcases hl with ⟨k, rfl⟩; omega
  have hm1 : 1 ≤ l.popcount := Nat.popcount_pos_iff.mpr hl1
  have hm_sub : (l - 1).popcount = l.popcount - 1 := popcount_sub_one_of_odd hl
  set Pp := Wp.image Complex.re
  have hPp_card : Pp.card = 2 ^ s + 1 + (l - 1) := isLejaCircleSet_re_card hWp_set
  calc ∑ w ∈ Wp, ‖(Lagrange.basis W id w).eval z‖
      ≤ ∑ w ∈ Wp, (‖(Lagrange.basis Wp id w).eval z‖ +
          ‖∏ u ∈ Wp, (z - u)‖ * (|w.re - b.re| * ‖∏ u ∈ Wp.erase w, (w - u)‖)⁻¹) :=
        Finset.sum_le_sum fun w hw ↦
          odd_step_prev_term_le hb_norm hb_ne_sb hbre_not hWp_eq hW_eq hWp_set hz hw
    _ = diskLebesgueFunction Wp z +
          ‖∏ u ∈ Wp, (z - u)‖ * ∑ w ∈ Wp, (|w.re - b.re| * ‖∏ u ∈ Wp.erase w, (w - u)‖)⁻¹ := by
        rw [Finset.sum_add_distrib, ← diskLebesgueFunction_def, ← Finset.mul_sum]
    _ ≤ diskLebesgueConstant Wp +
          (2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ (s + l.popcount) := by
        refine add_le_add (diskLebesgueFunction_le_diskLebesgueConstant Wp hz.le) ?_
        have hconv := sum_inv_re_sub_mul_deriv_unit_circle_preimage
          (Finset.mem_image.mpr ⟨1, isLejaCircleSet_one_mem hWp_set, by simp⟩)
          (Finset.mem_image.mpr ⟨-1, isLejaCircleSet_neg_one_mem hWp_set, by simp⟩)
          (fun y hy ↦ isLejaCircleSet_re_mem_Icc hWp_set hy)
          (isLejaCircleSet_mem_iff_re hWp_set) b.re
        have hqsum_eq : ((2 : ℝ) ^ (Pp.card - 2))⁻¹ *
            ∑ y ∈ Pp, (|y - b.re| * |∏ t ∈ Pp.erase y, (y - t)|)⁻¹ =
            ((2 : ℝ) ^ (l.popcount - 1))⁻¹ * lejaQSum s (l - 1) Pp b.re := by
          have hle_exp : 1 + (l - 1).popcount ≤ 2 ^ s + (l - 1) := by
            have := Nat.one_le_two_pow (n := s)
            have := Nat.popcount_le_self (l - 1); omega
          have hpow_c : (2 : ℝ) ^ (Pp.card - 2) =
              (2 : ℝ) ^ (l.popcount - 1) * (2 : ℝ) ^ (2 ^ s + (l - 1) - 1 - (l - 1).popcount) := by
            rw [← pow_add, hPp_card, hm_sub]; congr 1; omega
          rw [hpow_c, mul_inv, mul_assoc, Finset.mul_sum, lejaQSum_def]
          congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [abs_sub_comm y b.re, mul_inv, mul_inv]; ring
        have hq_le := lejaQSum_prev_le hW hl hη hb_norm hb_top hb_rel hWp_mem
        rw [← hWp_eq] at hq_le
        have hcoeff_nn : 0 ≤ 2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ)) := by
          have : (2 : ℝ) ^ (1 - (l.popcount : ℤ)) ≤ 1 :=
            zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          linarith
        have hnod := norm_prod_le_of_isLejaCircleSet_prod hl hc_norm hWp_prod hz
        rw [hconv, hqsum_eq]
        calc ‖∏ u ∈ Wp, (z - u)‖ * (((2 : ℝ) ^ (l.popcount - 1))⁻¹ * lejaQSum s (l - 1) Pp b.re)
            ≤ (2 * (4 : ℝ) ^ (l.popcount - 1)) *
                (((2 : ℝ) ^ (l.popcount - 1))⁻¹ *
                  ((2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ s)) :=
              mul_le_mul hnod (mul_le_mul_of_nonneg_left hq_le (by positivity))
                (mul_nonneg (by positivity) (lejaQSum_nonneg _ _ _ _)) (by positivity)
          _ = (2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) *
                (2 * (2 : ℝ) ^ (l.popcount - 1) * (2 : ℝ) ^ s) := by
              rw [show (4 : ℝ) ^ (l.popcount - 1) =
                (2 : ℝ) ^ (l.popcount - 1) * (2 : ℝ) ^ (l.popcount - 1) by
                rw [← mul_pow]; norm_num]
              have hne : (2 : ℝ) ^ (l.popcount - 1) ≠ 0 := by positivity
              field_simp [hne]
          _ = (2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ (s + l.popcount) := by
              rw [← pow_succ', Nat.sub_add_cancel hm1, ← pow_add, add_comm]

private lemma diskLebesgueConstant_odd_step_le {s l : ℕ} {W : Finset ℂ}
    (hW : IsLejaCircleSet s l W) (hl : Odd l) :
    diskLebesgueConstant W ≤
      diskLebesgueConstant
        ((W.erase (Classical.choose (Classical.choose_spec
          (isLejaCircleSet_erase_pair_of_odd hW hl).2))).erase
          (starRingEnd ℂ (Classical.choose (Classical.choose_spec
            (isLejaCircleSet_erase_pair_of_odd hW hl).2)))) +
        (3 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ (s + l.popcount) := by
  classical
  set η := Classical.choose (isLejaCircleSet_erase_pair_of_odd hW hl).2
  set hη_spec := Classical.choose_spec (isLejaCircleSet_erase_pair_of_odd hW hl).2
  set b := Classical.choose hη_spec
  obtain ⟨c, hη, hb_norm, hb_mem, hsb_mem, hb_ne_sb, hb_top, _, hbre_not, _,
    hc_norm, hb_rel, hc_top, hc_rel, hWp_mem, hWp_set⟩ := Classical.choose_spec hη_spec
  set Wp := (W.erase b).erase (starRingEnd ℂ b)
  have hl1 : 1 ≤ l := by rcases hl with ⟨k, rfl⟩; omega
  have hm1 : 1 ≤ l.popcount := Nat.popcount_pos_iff.mpr hl1
  obtain ⟨_, hWp_prod⟩ := isLejaCircleSet_prod_eq_of_data
    ((isLejaCircleSet_def _ _ _).mp hWp_set).1 hη hc_norm hc_top hc_rel hWp_mem
  have hW_eq : W = insert b (insert (starRingEnd ℂ b) Wp) := by
    ext w; simp only [Wp, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hw
      by_cases h1 : w = b
      · exact Or.inl h1
      · by_cases h2 : w = starRingEnd ℂ b
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, hw⟩)
    · rintro (rfl | rfl | ⟨_, _, hw⟩)
      · exact hb_mem
      · exact hsb_mem
      · exact hw
  have hb_not_Wp : b ∉ Wp := by simp [Wp]
  have hsb_not_Wp : starRingEnd ℂ b ∉ Wp := by simp [Wp]
  have hb_not_ins : b ∉ insert (starRingEnd ℂ b) Wp := fun h ↦ by
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hb_ne_sb h1
    · exact hb_not_Wp h2
  refine diskLebesgueConstant_le_of_sphere W fun z hz ↦ ?_
  rw [diskLebesgueFunction_def, hW_eq, Finset.sum_insert hb_not_ins,
    Finset.sum_insert hsb_not_Wp, ← hW_eq]
  obtain ⟨hterm_b, hterm_sb⟩ := odd_step_lead_pair_bound hW hl hη hb_norm hb_ne_sb hb_top
    hc_norm hb_rel rfl hW_eq hWp_set hWp_prod hz
  have hsum_Wp := odd_step_prev_sum_bound hW hl hη hb_norm hb_ne_sb hb_top hbre_not
    hc_norm hb_rel rfl hW_eq hWp_mem hWp_set hWp_prod hz
  have h2s_eq : 2 * (2 : ℝ) ^ s =
      (2 : ℝ) ^ (1 - (l.popcount : ℤ)) * (2 : ℝ) ^ (s + l.popcount) := by
    rw [← zpow_natCast (2 : ℝ) (s + l.popcount),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (1 - (l.popcount : ℤ)) + ((s + l.popcount : ℕ) : ℤ) = ((s + 1 : ℕ) : ℤ) by omega,
      zpow_natCast, pow_succ']
  have hle1 : (2 : ℝ) ^ (1 - (l.popcount : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (s + l.popcount) := by positivity
  calc ‖(Lagrange.basis W id b).eval z‖ +
        (‖(Lagrange.basis W id (starRingEnd ℂ b)).eval z‖ +
          ∑ x ∈ Wp, ‖(Lagrange.basis W id x).eval z‖)
      ≤ (2 : ℝ) ^ s + ((2 : ℝ) ^ s +
          (diskLebesgueConstant Wp +
            (2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ (s + l.popcount))) :=
        add_le_add hterm_b (add_le_add hterm_sb hsum_Wp)
    _ = diskLebesgueConstant Wp + 2 * (2 : ℝ) ^ s +
          (2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ (s + l.popcount) := by ring
    _ = diskLebesgueConstant Wp + 2 * (2 : ℝ) ^ (s + l.popcount) := by rw [h2s_eq]; ring
    _ ≤ diskLebesgueConstant Wp +
          (3 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ (s + l.popcount) := by nlinarith

/-- **Disk Lebesgue bound for Leja circle sets**: for every `IsLejaCircleSet s l Z`,
- if `l = 0`, `diskLebesgueConstant Z ≤ 2 ^ (s + 1)`;
- if `l ≥ 1`, `diskLebesgueConstant Z ≤ 6 * 2 ^ (s + l.popcount - binaryTrailingZeros l) *
    rootsOfUnityLebesgueConstant (2 ^ binaryTrailingZeros l)`. -/
theorem diskLebesgueConstant_isLejaCircleSet_le :
    ∀ m s l : ℕ, ∀ Z : Finset ℂ,
      IsLejaCircleSet s l Z → l.popcount = m →
      (l = 0 → diskLebesgueConstant Z ≤ 2 * (2 : ℝ) ^ s) ∧
      (1 ≤ l → diskLebesgueConstant Z ≤
        6 * (2 : ℝ) ^ (s + l.popcount - binaryTrailingZeros l) *
          rootsOfUnityLebesgueConstant (2 ^ binaryTrailingZeros l)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s l Z hZ hm
    constructor
    · intro hl0
      subst hl0
      have hZ_eq : Z = (Finset.univ : Finset (Fin (2 ^ (s + 1)))).image
          (rootOfUnity (2 ^ (s + 1))) := by
        obtain ⟨_, _, _, _, _, _, _, hmem⟩ := (isLejaCircleSet_def s 0 Z).mp hZ
        obtain ⟨_, _, _, _, _, _, _, hmemR⟩ :=
          (isLejaCircleSet_def s 0 _).mp (isLejaCircleSet_rootsOfUnity s)
        have h0 : Finset.equivBitIndices 0 = ∅ := by simp [Finset.equivBitIndices_apply]
        ext w; rw [hmem, hmemR]; simp [h0]
      rw [hZ_eq, ← rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant, pow_succ']
      exact_mod_cast rootsOfUnityLebesgueConstant_le_self (2 * 2 ^ s)
    · intro hl1
      have hl_ne : l ≠ 0 := by omega
      set d := binaryTrailingZeros l
      set l' := l / 2 ^ d
      have hl_fac : 2 ^ d * l' = l := Nat.mul_div_cancel' (two_pow_binaryTrailingZeros_dvd l)
      have hl'_odd : Odd l' := odd_div_two_pow_binaryTrailingZeros hl_ne
      have hd_lt : d < s :=
        binaryTrailingZeros_lt_of_lt_two_pow hl1 ((isLejaCircleSet_def s l Z).mp hZ).1
      have hZ_fac : IsLejaCircleSet s (2 ^ d * l') Z := by rwa [hl_fac]
      obtain ⟨hW, hZW_iff⟩ := isLejaCircleSet_image_pow_two hZ_fac hd_lt.le
      set W := Z.image (· ^ 2 ^ d)
      have hm_eq : l'.popcount = l.popcount := by
        rw [← Nat.popcount_two_pow_mul d l', hl_fac]
      have hstep := diskLebesgueConstant_odd_step_le hW hl'_odd
      set b := Classical.choose (Classical.choose_spec
        (isLejaCircleSet_erase_pair_of_odd hW hl'_odd).2)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWp_set⟩ :=
        Classical.choose_spec (Classical.choose_spec
          (isLejaCircleSet_erase_pair_of_odd hW hl'_odd).2)
      set Wp := (W.erase b).erase (starRingEnd ℂ b)
      have hm_prev : (l' - 1).popcount = m - 1 := by
        rw [popcount_sub_one_of_odd hl'_odd, hm_eq, hm]
      have hm1 : 1 ≤ m := hm ▸ Nat.popcount_pos_iff.mpr hl1
      have hWp_le : diskLebesgueConstant Wp ≤ 3 * (2 : ℝ) ^ (s - d + l'.popcount) := by
        rcases eq_or_ne (l' - 1) 0 with h0 | hne0
        · have h0_le := (ih 0 (by omega) (s - d) (l' - 1) Wp hWp_set
            (by rw [h0, Nat.popcount_zero])).1 h0
          calc diskLebesgueConstant Wp
              ≤ 2 * (2 : ℝ) ^ (s - d) := h0_le
            _ ≤ 3 * ((2 : ℝ) ^ (s - d) * (2 : ℝ) ^ l'.popcount) := by
                have : (1 : ℝ) ≤ (2 : ℝ) ^ l'.popcount := one_le_pow₀ (by norm_num)
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (s - d)]
            _ = 3 * (2 : ℝ) ^ (s - d + l'.popcount) := by rw [← pow_add]
        · have hpos_prev : 1 ≤ l' - 1 := Nat.pos_of_ne_zero hne0
          have hih := (ih (m - 1) (by omega) (s - d) (l' - 1) Wp hWp_set hm_prev).2 hpos_prev
          set d' := binaryTrailingZeros (l' - 1)
          have hd'_lt : d' < s - d := binaryTrailingZeros_lt_of_lt_two_pow hpos_prev
            ((isLejaCircleSet_def _ _ _).mp hWp_set).1
          have hU_le : rootsOfUnityLebesgueConstant (2 ^ d') ≤ (2 : ℝ) ^ d' :=
            rootsOfUnityLebesgueConstant_two_pow_le_self d'
          calc diskLebesgueConstant Wp
              ≤ 6 * (2 : ℝ) ^ (s - d + (l' - 1).popcount - d') * (2 : ℝ) ^ d' :=
                hih.trans (mul_le_mul_of_nonneg_left hU_le (by positivity))
            _ = 6 * (2 : ℝ) ^ (s - d + (l'.popcount - 1)) := by
                rw [mul_assoc, ← pow_add, popcount_sub_one_of_odd hl'_odd]
                congr 2; omega
            _ = 3 * (2 : ℝ) ^ (s - d + l'.popcount) := by
                have h1 : 1 ≤ l'.popcount := hm_eq ▸ hm ▸ hm1
                rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_assoc, ← pow_succ',
                  show s - d + (l'.popcount - 1) + 1 = s - d + l'.popcount by omega]
      have hW_le : diskLebesgueConstant W ≤ 6 * (2 : ℝ) ^ (s - d + l'.popcount) := by
        have hpos_pow : 0 ≤ (2 : ℝ) ^ (1 - (l'.popcount : ℤ)) *
            (2 : ℝ) ^ (s - d + l'.popcount) := by positivity
        linarith
      have hZ_fib := diskLebesgueConstant_preimage_pow_le (M := 2 ^ d) Nat.one_le_two_pow
        (fun u hu ↦ isLejaCircleSet_norm_eq_one hW hu) hZW_iff
      have hU_nn : 0 ≤ rootsOfUnityLebesgueConstant (2 ^ d) := by
        rw [rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant]
        exact diskLebesgueConstant_nonneg _
      calc diskLebesgueConstant Z
          ≤ rootsOfUnityLebesgueConstant (2 ^ d) * (6 * (2 : ℝ) ^ (s - d + l'.popcount)) :=
            hZ_fib.trans (mul_le_mul_of_nonneg_left hW_le hU_nn)
        _ = 6 * (2 : ℝ) ^ (s + l.popcount - d) * rootsOfUnityLebesgueConstant (2 ^ d) := by
            rw [hm_eq, show s - d + l.popcount = s + l.popcount - d by omega]; ring

end Leja

end
