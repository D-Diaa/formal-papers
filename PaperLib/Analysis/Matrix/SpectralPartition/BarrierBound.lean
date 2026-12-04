/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import PaperLib.Analysis.Interlacing.Obreschkoff
import PaperLib.Analysis.Interlacing.Wagner
import PaperLib.Analysis.PolyaSchur.Basic
import Mathlib.Analysis.Polynomial.Basic

/-!
# Multivariate Real-Stability Barrier Method

Develops the Marcus–Spielman–Srivastava (2015, Section 5) multivariate real-stability barrier method
without multivariate calculus:

1. **Above-roots cone (`MvPolynomial.IsRealAboveRoots`) and barrier ratio
   (`MvPolynomial.barrierRatio`)**: defines the upper-orthant nonvanishing domain for real-stable
   multivariate polynomials, proves upward monotonicity (`MvPolynomial.IsRealAboveRoots.mono`), and
   relates univariate coordinate slices (`MvPolynomial.univarCoordShift`) to univariate derivatives
   (`MvPolynomial.univarCoordShift_pderiv_self`).
2. **Slice interlacing and convexity shift**: proves that `(∂_i p)(z + t e_j)` Brändén-interlaces
   `p(z + t e_j)` via `HalfPlaneStability` and `Wagner.brandenInterlaces_of_im_div_nonpos`, derives
   rational partial-fraction positivity from `Obreschkoff`, and establishes barrier-ratio
   nonnegativity (`MvPolynomial.barrierRatio_nonneg`), coordinate monotonicity
   (`MvPolynomial.barrierRatio_mono`), and positivity/monotonicity preservation under
   `p ↦ p - pderiv j p` (`MvPolynomial.IsRealAboveRoots.sub_pderiv_shift`).
3. **Explicit `2`-variable barrier-shift witness (`MvPolynomial.barrierShift_finTwo_witness`)**:
   verifies exact hypotheses and barrier ratios for `(X 0 + 2) * (X 1 + 2)` under shift `δ = 2`.

## Main declarations

* `MvPolynomial.IsRealAboveRoots`, `MvPolynomial.isRealAboveRoots_def`,
  `MvPolynomial.isRealAboveRoots_iff`, `MvPolynomial.IsRealAboveRoots.isHalfPlaneStable`,
  `MvPolynomial.IsRealAboveRoots.eval_pos`, `MvPolynomial.IsRealAboveRoots.eval_ne_zero`,
  `MvPolynomial.IsRealAboveRoots.mono`.
* `MvPolynomial.barrierRatio`, `MvPolynomial.barrierRatio_def`,
  `MvPolynomial.univarCoordShift`, `MvPolynomial.univarCoordShift_def`,
  `MvPolynomial.eval_univarCoordShift`, `MvPolynomial.univarCoordShift_pderiv_self`.
* `MvPolynomial.barrierRatio_nonneg`, `MvPolynomial.barrierRatio_mono`,
  `MvPolynomial.IsRealAboveRoots.sub_pderiv_shift`, `MvPolynomial.barrierShift_finTwo_witness`.
-/

public section

section UnivariateBarrierHelpers

open Polynomial

private lemma eval_prod_X_sub_C_ne_zero_real (s : Multiset ℝ) {t : ℝ} (ht : ∀ r ∈ s, t - r ≠ 0) :
    ((s.map (X - C ·)).prod).eval t ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (ht a (Multiset.mem_cons_self a s))
      (ih fun r hr ↦ ht r (Multiset.mem_cons_of_mem hr))

private lemma eval_derivative_div_prod_X_sub_C_real (s : Multiset ℝ) {t : ℝ}
    (ht : ∀ r ∈ s, t - r ≠ 0) :
    ((s.map (X - C ·)).prod).derivative.eval t / ((s.map (X - C ·)).prod).eval t =
      (s.map fun r ↦ (t - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : t - a ≠ 0 := ht a (Multiset.mem_cons_self a s)
    have hs : ∀ r ∈ s, t - r ≠ 0 := fun r hr ↦ ht r (Multiset.mem_cons_of_mem hr)
    have hprod_ne := eval_prod_X_sub_C_ne_zero_real s hs
    rw [Multiset.map_cons, Multiset.prod_cons, derivative_mul, derivative_X_sub_C, one_mul,
      eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, Multiset.map_cons, Multiset.sum_cons,
      ← ih hs]
    field_simp [ha, hprod_ne]

private lemma eval_derivative_div_eval_eq_sum_roots_real {g : ℝ[X]} (hg : g.Splits)
    {t : ℝ} (ht : g.eval t ≠ 0) :
    g.derivative.eval t / g.eval t = (g.roots.map fun r ↦ (t - r)⁻¹).sum := by
  have hg0 : g ≠ 0 := fun h0 ↦ by rw [h0, eval_zero] at ht; exact ht rfl
  have htr : ∀ r ∈ g.roots, t - r ≠ 0 := fun r hr h0 ↦ by
    rw [sub_eq_zero.mp h0] at ht
    exact ht ((mem_roots hg0).mp hr)
  conv_lhs => rw [hg.eq_prod_roots]
  rw [derivative_C_mul, eval_mul, eval_mul, eval_C,
    mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hg0)]
  exact eval_derivative_div_prod_X_sub_C_real g.roots htr

private lemma leadingCoeff_pos_of_eval_nonneg {f : ℝ[X]} (hf0 : f ≠ 0)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f.eval t) : 0 < f.leadingCoeff := by
  refine lt_of_le_of_ne ?_ (leadingCoeff_ne_zero.mpr hf0).symm
  by_contra! hlt
  have hneg_lead : 0 < (-f).leadingCoeff := by rwa [leadingCoeff_neg, neg_pos]
  by_cases hdeg : (-f).natDegree = 0
  · have hc := hnn 0 le_rfl
    have hcf : -f = C ((-f).coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hev0 : (-f).eval 0 = (-f).coeff 0 := by
      conv_lhs => rw [hcf, eval_C]
    have hlc : (-f).leadingCoeff = (-f).coeff 0 := by rw [leadingCoeff, hdeg]
    rw [eval_neg] at hev0
    linarith
  · have hpos_deg : 0 < (-f).degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
    obtain ⟨t, ht1, ht2⟩ :=
      ((((-f).tendsto_atTop_of_leadingCoeff_nonneg hpos_deg hneg_lead.le).eventually
        (Filter.eventually_gt_atTop (0 : ℝ))).and (Filter.eventually_ge_atTop (0 : ℝ))).exists
    have hf_nn := hnn t ht2
    rw [eval_neg] at ht1
    linarith

private lemma eq_C_mul_add_sum_of_nodup {f g : ℝ[X]} (hg : g.IsPosLeadRealRooted)
    (hnd : g.roots.Nodup) (hdeg : f.natDegree ≤ g.natDegree) :
    let c₀ : ℝ := if f.natDegree = g.natDegree then f.leadingCoeff / g.leadingCoeff else 0
    f = C c₀ * g + ∑ a : Fin g.sortedRootsDesc.length,
      C (f.eval g.sortedRootsDesc[a.val] / g.derivative.eval g.sortedRootsDesc[a.val]) *
        (C g.leadingCoeff * ∏ k ∈ Finset.univ.erase a, (X - C g.sortedRootsDesc[k.val])) := by
  intro c₀
  let q : Fin g.sortedRootsDesc.length → ℝ[X] := fun a ↦
    C g.leadingCoeff * ∏ k ∈ Finset.univ.erase a, (X - C g.sortedRootsDesc[k.val])
  have hprod : ∀ i : Fin g.sortedRootsDesc.length,
      (X - C g.sortedRootsDesc[i.val]) * q i = g := fun i ↦ by
    have hg0 : g = C g.leadingCoeff *
        ∏ j : Fin g.sortedRootsDesc.length, (X - C g.sortedRootsDesc[j.val]) := by
      conv_lhs => rw [hg.splits.eq_prod_roots, ← Polynomial.coe_sortedRootsDesc g]
      simp only [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
      congr 2
      exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    conv_rhs => rw [hg0, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    dsimp [q]
    ring
  have hq_eval (i : Fin g.sortedRootsDesc.length) :
      (q i).eval g.sortedRootsDesc[i.val] = g.derivative.eval g.sortedRootsDesc[i.val] := by
    have hd := congrArg (eval g.sortedRootsDesc[i.val] ∘ derivative) (hprod i)
    simpa [eval_mul, eval_sub, eval_X, eval_C] using hd
  let r : ℝ[X] := f - C c₀ * g
  let P : ℝ[X] := ∑ a : Fin g.sortedRootsDesc.length,
    C (f.eval g.sortedRootsDesc[a.val] / g.derivative.eval g.sortedRootsDesc[a.val]) * q a
  have hP_eq_r : P = r := by
    by_contra hne
    have hsub0 : P - r ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_r : r.degree < g.degree := by
      rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
      intro k hk
      simp only [r, c₀, coeff_sub, coeff_C_mul]
      by_cases heq : f.natDegree = g.natDegree
      · simp only [heq, ↓reduceIte]
        rcases eq_or_lt_of_le hk with rfl | hgt
        · rw [show f.coeff g.natDegree = f.leadingCoeff by rw [leadingCoeff, heq],
            show g.coeff g.natDegree = g.leadingCoeff from rfl,
            div_mul_cancel₀ _ hg.leadingCoeff_pos.ne', sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt hgt,
            mul_zero, sub_zero]
      · simp only [heq, ↓reduceIte, zero_mul, sub_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hdeg_P : P.degree < g.degree := lt_of_le_of_lt (degree_sum_le _ _)
      ((Finset.sup_lt_iff (by rw [degree_eq_natDegree hg.ne_zero]; exact WithBot.bot_lt_coe _)).mpr
        fun a _ ↦ lt_of_le_of_lt ((degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le))
          (by
            have hne_q : q a ≠ 0 := fun h0 ↦
              hg.ne_zero (by have := hprod a; rw [h0, mul_zero] at this; exact this.symm)
            have h1 := congrArg natDegree (hprod a)
            rw [natDegree_mul (X_sub_C_ne_zero _) hne_q, natDegree_X_sub_C] at h1
            have hlt : (q a).natDegree < g.natDegree := by omega
            rw [degree_eq_natDegree hne_q, degree_eq_natDegree hg.ne_zero]
            exact WithBot.coe_lt_coe.mpr hlt))
    have hdeg_sub : (P - r).natDegree < g.natDegree := by
      have hlt := lt_of_le_of_lt (degree_sub_le P r) (max_lt hdeg_P hdeg_r)
      rw [degree_eq_natDegree hsub0, degree_eq_natDegree hg.ne_zero] at hlt
      exact_mod_cast hlt
    have hle_roots : g.roots ≤ (P - r).roots := Multiset.le_iff_count.mpr fun x ↦ by
      by_cases hx : x ∈ g.roots
      · have := (Multiset.nodup_iff_count_eq_one.mp hnd) x hx
        rcases List.getElem_of_mem (Polynomial.mem_sortedRootsDesc.mpr hx) with ⟨a, ha, rfl⟩
        have hgb : g.eval g.sortedRootsDesc[a] = 0 := (mem_roots hg.ne_zero).mp hx
        have hPe : P.eval g.sortedRootsDesc[a] = f.eval g.sortedRootsDesc[a] := by
          change (evalRingHom g.sortedRootsDesc[a]) P = f.eval g.sortedRootsDesc[a]
          simp only [P, map_sum, coe_evalRingHom, eval_mul, eval_C]
          rw [Finset.sum_eq_single ⟨a, ha⟩ (fun k _ hka ↦ by
              simp only [q, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
              rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hka.symm, Finset.mem_univ _⟩)
                (sub_self _), mul_zero, mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim),
            hq_eval ⟨a, ha⟩, div_mul_cancel₀ _ fun h0 ↦ by
              have hpos := Polynomial.eval_derivative_sortedRootsDesc_sign_pos hg hnd ha
              rw [h0, mul_zero] at hpos
              exact lt_irrefl 0 hpos]
        have : 1 ≤ (P - r).roots.count g.sortedRootsDesc[a] :=
          Multiset.one_le_count_iff_mem.mpr ((mem_roots hsub0).mpr (by simp [r, hgb, hPe]))
        omega
      · rw [Multiset.count_eq_zero.mpr hx]
        exact Nat.zero_le _
    have hcard := Multiset.card_le_card hle_roots
    have := card_roots' (P - r)
    rw [hg.card_roots_eq_natDegree] at hcard
    omega
  change f = C c₀ * g + P
  rw [hP_eq_r]
  simp [r]

private lemma partialFraction_eval_and_wronskian {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hfg : f.BrandenInterlaces g)
    (hg_lt : ∀ r ∈ g.roots, r < 0) :
    ∃ (n : ℕ) (c₀ : ℝ) (w b : Fin n → ℝ),
      0 ≤ c₀ ∧ (∀ a, 0 < w a) ∧ (∀ a, b a < 0) ∧
      (∀ t : ℝ, 0 ≤ t → f.eval t / g.eval t = c₀ + ∑ a : Fin n, w a / (t - b a)) ∧
      (∀ t : ℝ, 0 ≤ t →
        (Polynomial.interlacingWronskian g f).eval t / (g.eval t) ^ 2 =
          ∑ a : Fin n, w a / (t - b a) ^ 2) := by
  obtain ⟨d, f₀, g₀, hd, hf₀, hg₀, hcop, rfl, rfl⟩ :=
    Polynomial.exists_isCoprime_factor_of_isPosLeadRealRooted hf hg
  have h₀ := (Polynomial.brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd).mp hfg
  have hint₀ := h₀.hasInterlacingRoots hf₀.ne_zero hg₀.ne_zero
  have hnd : g₀.roots.Nodup :=
    hint₀.nodup_right_of_isCoprime hf₀.ne_zero hg₀.ne_zero hcop
  have hdeg₀ : f₀.natDegree ≤ g₀.natDegree := by
    rcases hint₀.natDegree_eq_or_succ hf₀.splits hg₀.splits with h | h <;> omega
  have hg₀_lt : ∀ r ∈ g₀.roots, r < 0 := fun r hr ↦ by
    have hmem : r ∈ (d * g₀).roots := by
      rw [roots_mul (mul_ne_zero hd.ne_zero hg₀.ne_zero)]
      exact Multiset.mem_add.mpr (Or.inr hr)
    exact hg_lt r hmem
  have hd_lt : ∀ r ∈ d.roots, r < 0 := fun r hr ↦ by
    have hmem : r ∈ (d * g₀).roots := by
      rw [roots_mul (mul_ne_zero hd.ne_zero hg₀.ne_zero)]
      exact Multiset.mem_add.mpr (Or.inl hr)
    exact hg_lt r hmem
  have hd_ne : ∀ t : ℝ, 0 ≤ t → d.eval t ≠ 0 := fun t ht h0 ↦ by
    have hmem := (mem_roots hd.ne_zero).mpr h0
    linarith [hd_lt t hmem]
  have hg₀_ne : ∀ t : ℝ, 0 ≤ t → g₀.eval t ≠ 0 := fun t ht h0 ↦ by
    have hmem := (mem_roots hg₀.ne_zero).mpr h0
    linarith [hg₀_lt t hmem]
  let n : ℕ := g₀.sortedRootsDesc.length
  let b : Fin n → ℝ := fun a ↦ g₀.sortedRootsDesc[a.val]
  let w : Fin n → ℝ := fun a ↦ f₀.eval (b a) / g₀.derivative.eval (b a)
  let c₀ : ℝ := if f₀.natDegree = g₀.natDegree then f₀.leadingCoeff / g₀.leadingCoeff else 0
  let q : Fin n → ℝ[X] := fun a ↦
    C g₀.leadingCoeff * ∏ k ∈ Finset.univ.erase a, (X - C (b k))
  have hc₀_nn : 0 ≤ c₀ := by
    dsimp [c₀]; split_ifs
    · exact div_nonneg hf₀.leadingCoeff_pos.le hg₀.leadingCoeff_pos.le
    · exact le_rfl
  have hw_pos (a : Fin n) : 0 < w a := by
    have h1 := Polynomial.eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime
      hf₀ hg₀ hcop h₀ a.isLt
    have h2 := Polynomial.eval_derivative_sortedRootsDesc_sign_pos hg₀ hnd a.isLt
    have hdiv := div_pos h1 h2
    rwa [mul_div_mul_left _ _ (pow_ne_zero a.val (by norm_num : (-1 : ℝ) ≠ 0))] at hdiv
  have hb_lt (a : Fin n) : b a < 0 :=
    hg₀_lt (b a) (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem a.isLt))
  have hprod (a : Fin n) : (X - C (b a)) * q a = g₀ := by
    have hg0 : g₀ = C g₀.leadingCoeff *
        ∏ j : Fin n, (X - C (b j)) := by
      conv_lhs => rw [hg₀.splits.eq_prod_roots, ← Polynomial.coe_sortedRootsDesc g₀]
      simp only [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
      congr 2
      exact List.ext_getElem (by simp [n]) fun _ _ _ ↦ by simp [b]
    conv_rhs => rw [hg0, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    dsimp [q]
    ring
  have hdiv_q (a : Fin n) {t : ℝ} (ht : 0 ≤ t) :
      (q a).eval t / g₀.eval t = (t - b a)⁻¹ := by
    have hgt : g₀.eval t ≠ 0 := hg₀_ne t ht
    have hmul : (t - b a) * (q a).eval t = g₀.eval t := by
      simpa using congrArg (fun p : ℝ[X] ↦ p.eval t) (hprod a)
    refine eq_inv_of_mul_eq_one_left ?_
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hgt, mul_comm, hmul]
  have hf₀_eq := eq_C_mul_add_sum_of_nodup hg₀ hnd hdeg₀
  have hwr_eq := Polynomial.interlacingWronskian_eq_sum_sq_of_nodup hg₀ hnd hdeg₀
  refine ⟨n, c₀, w, b, hc₀_nn, hw_pos, hb_lt, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hdt := hd_ne t ht
    have hgt := hg₀_ne t ht
    rw [eval_mul, eval_mul, mul_div_mul_left _ _ hdt]
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval t) hf₀_eq
    simp only [eval_add, eval_mul, eval_C, eval_finsetSum] at hev
    rw [hev, add_div, mul_div_cancel_right₀ _ hgt, show ∀ S, S / g₀.eval t = S * (g₀.eval t)⁻¹ from
      fun _ ↦ div_eq_mul_inv _ _, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hqa : g₀.leadingCoeff *
        eval t (∏ k ∈ Finset.univ.erase a, (X - C g₀.sortedRootsDesc[k.val])) =
        (q a).eval t := by
      dsimp [q, b]; rw [eval_mul, eval_C]
    have hwa : eval g₀.sortedRootsDesc[a.val] f₀ /
        eval g₀.sortedRootsDesc[a.val] (derivative g₀) = w a := rfl
    rw [hwa, hqa, ← div_eq_mul_inv, mul_div_assoc, hdiv_q a ht, div_eq_mul_inv]
  · have hdt := hd_ne t ht
    have hgt := hg₀_ne t ht
    rw [Polynomial.interlacingWronskian_mul_common, eval_mul, eval_mul, eval_pow, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 hdt)]
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval t) hwr_eq
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow] at hev
    rw [hev, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hqa : g₀.leadingCoeff *
        eval t (∏ j ∈ Finset.univ.erase a, (X - C g₀.sortedRootsDesc[j.val])) =
        (q a).eval t := by
      dsimp [q, b]; rw [eval_mul, eval_C]
    have hwa : eval g₀.sortedRootsDesc[a.val] f₀ /
        eval g₀.sortedRootsDesc[a.val] (derivative g₀) = w a := rfl
    rw [hwa, hqa, ← div_eq_mul_inv, mul_div_assoc, ← div_pow, hdiv_q a ht, inv_pow, div_eq_mul_inv]

end UnivariateBarrierHelpers

namespace MvPolynomial

open Polynomial

private lemma eval_map_ofReal {ι : Type*} (p : MvPolynomial ι ℝ) (z : ι → ℝ) :
    MvPolynomial.eval (fun k ↦ (z k : ℂ)) (p.map (algebraMap ℝ ℂ)) = (p.eval z : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf => simp [hf]

/-! ### 1. Above-Roots Cone, Barrier Ratio, and Coordinate Slicing -/

section AboveRootsCore

/-- A point `z : ι → ℝ` lies strictly above all real-dominated roots of `p : MvPolynomial ι ℝ` if
`p` is upper-half-plane stable over `ℂ`, `0 < p.eval z`, and `p` does not vanish on `{y | z ≤ y}`.
-/
def IsRealAboveRoots {ι : Type*} (p : MvPolynomial ι ℝ) (z : ι → ℝ) : Prop :=
  (p.map (algebraMap ℝ ℂ)).IsHalfPlaneStable ∧ 0 < p.eval z ∧
    ∀ y : ι → ℝ, (∀ i, z i ≤ y i) → p.eval y ≠ 0

/-- Definitional expansion of `MvPolynomial.IsRealAboveRoots`. -/
theorem isRealAboveRoots_def {ι : Type*} (p : MvPolynomial ι ℝ) (z : ι → ℝ) :
    p.IsRealAboveRoots z =
      ((p.map (algebraMap ℝ ℂ)).IsHalfPlaneStable ∧ 0 < p.eval z ∧
        ∀ y : ι → ℝ, (∀ i, z i ≤ y i) → p.eval y ≠ 0) := by
  rw [IsRealAboveRoots]

/-- Characterization of `MvPolynomial.IsRealAboveRoots`. -/
theorem isRealAboveRoots_iff {ι : Type*} (p : MvPolynomial ι ℝ) (z : ι → ℝ) :
    p.IsRealAboveRoots z ↔
      (p.map (algebraMap ℝ ℂ)).IsHalfPlaneStable ∧ 0 < p.eval z ∧
        ∀ y : ι → ℝ, (∀ i, z i ≤ y i) → p.eval y ≠ 0 := by
  rw [isRealAboveRoots_def]

theorem IsRealAboveRoots.isHalfPlaneStable {ι : Type*} {p : MvPolynomial ι ℝ} {z : ι → ℝ}
    (h : p.IsRealAboveRoots z) : (p.map (algebraMap ℝ ℂ)).IsHalfPlaneStable :=
  h.1

theorem IsRealAboveRoots.eval_pos {ι : Type*} {p : MvPolynomial ι ℝ} {z : ι → ℝ}
    (h : p.IsRealAboveRoots z) : 0 < p.eval z :=
  h.2.1

theorem IsRealAboveRoots.eval_ne_zero {ι : Type*} {p : MvPolynomial ι ℝ} {z : ι → ℝ}
    (h : p.IsRealAboveRoots z) {y : ι → ℝ} (hy : ∀ i, z i ≤ y i) : p.eval y ≠ 0 :=
  h.2.2 y hy

/-- Barrier sensitivity ratio `Φ_p^i(z) = (∂_i p)(z) / p(z)`. -/
noncomputable def barrierRatio {ι : Type*} (p : MvPolynomial ι ℝ) (i : ι) (z : ι → ℝ) : ℝ :=
  (MvPolynomial.pderiv i p).eval z / p.eval z

/-- Definitional expansion of `MvPolynomial.barrierRatio`. -/
theorem barrierRatio_def {ι : Type*} (p : MvPolynomial ι ℝ) (i : ι) (z : ι → ℝ) :
    barrierRatio p i z = (MvPolynomial.pderiv i p).eval z / p.eval z := by
  rw [barrierRatio]

/-- Univariate coordinate slice `t ↦ p(Function.update z j (z j + t))` in `ℝ[X]`. -/
noncomputable def univarCoordShift {ι : Type*} [DecidableEq ι] (p : MvPolynomial ι ℝ)
    (z : ι → ℝ) (j : ι) : ℝ[X] :=
  MvPolynomial.aeval
    (Function.update (fun k ↦ Polynomial.C (z k)) j (Polynomial.C (z j) + Polynomial.X)) p

/-- Definitional expansion of `MvPolynomial.univarCoordShift`. -/
theorem univarCoordShift_def {ι : Type*} [DecidableEq ι] (p : MvPolynomial ι ℝ) (z : ι → ℝ)
    (j : ι) :
    univarCoordShift p z j =
      MvPolynomial.aeval
        (Function.update (fun k ↦ Polynomial.C (z k)) j (Polynomial.C (z j) + Polynomial.X)) p :=
  by rw [univarCoordShift]

@[simp]
theorem eval_univarCoordShift {ι : Type*} [DecidableEq ι] (p : MvPolynomial ι ℝ) (z : ι → ℝ)
    (j : ι) (t : ℝ) :
    (univarCoordShift p z j).eval t = p.eval (Function.update z j (z j + t)) := by
  rw [univarCoordShift_def]
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf =>
    rw [map_mul, Polynomial.eval_mul, hf, MvPolynomial.eval_mul, MvPolynomial.aeval_X,
      MvPolynomial.eval_X]
    congr 1
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]

/-- The univariate derivative of `univarCoordShift p z j` equals the coordinate slice of
`MvPolynomial.pderiv j p`. -/
theorem univarCoordShift_pderiv_self {ι : Type*} [DecidableEq ι] (p : MvPolynomial ι ℝ)
    (z : ι → ℝ) (j : ι) :
    univarCoordShift (MvPolynomial.pderiv j p) z j = (univarCoordShift p z j).derivative := by
  rw [univarCoordShift_def, univarCoordShift_def]
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f k hf =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hf]
    by_cases hkj : k = j
    · subst hkj
      simp [derivative_mul]
    · simp [pderiv_X_of_ne hkj, hkj, derivative_mul]

private lemma univarCoordShift_sub_pderiv {ι : Type*} [DecidableEq ι] (p : MvPolynomial ι ℝ)
    (z : ι → ℝ) (j : ι) :
    univarCoordShift (p - MvPolynomial.pderiv j p) z j =
      univarCoordShift p z j - (univarCoordShift p z j).derivative := by
  rw [univarCoordShift_def, map_sub, ← univarCoordShift_def, ← univarCoordShift_def,
    univarCoordShift_pderiv_self]

private lemma aeval_univarCoordShift_complex {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (z : ι → ℝ) (j : ι) (w : ℂ) :
    Polynomial.aeval w (univarCoordShift p z j) =
      MvPolynomial.eval (Function.update (fun k ↦ (z k : ℂ)) j ((z j : ℂ) + w))
        (p.map (algebraMap ℝ ℂ)) := by
  rw [univarCoordShift_def]
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f k hf =>
    rw [map_mul, map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.map_X,
      MvPolynomial.eval_X]
    congr 1
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]

private lemma univarCoordShift_splits_of_eval_ne_zero {ι : Type*} [Finite ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} (hp : (p.map (algebraMap ℝ ℂ)).IsHalfPlaneStable) {z : ι → ℝ}
    (hz : p.eval z ≠ 0) (j : ι) :
    (univarCoordShift p z j).Splits ∧ univarCoordShift p z j ≠ 0 := by
  have := Fintype.ofFinite ι
  let F : MvPolynomial ι ℂ := p.map (algebraMap ℝ ℂ)
  let U : Finset ι := Finset.univ.erase j
  let H : MvPolynomial ι ℂ := MvPolynomial.subsetSpecialize U (fun k ↦ (z k : ℂ)) F
  have hH_stab : H.IsHalfPlaneStable := by
    refine (hp.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable U z).resolve_left fun h0 ↦ ?_
    have hev : MvPolynomial.eval (Function.update (fun _ ↦ Complex.I) j (z j : ℂ)) H = 0 := by
      dsimp [H]; rw [h0, map_zero]
    rw [MvPolynomial.eval_subsetSpecialize] at hev
    have hvec : (fun k : ι ↦
        if k ∈ U then (z k : ℂ) else Function.update (fun _ ↦ Complex.I) j (z j : ℂ) k) =
        fun k ↦ (z k : ℂ) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [U]
      · have hkU : k ∈ U := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
        simp [hkU]
    rw [hvec, show F = p.map (algebraMap ℝ ℂ) from rfl, eval_map_ofReal] at hev
    exact hz (Complex.ofReal_eq_zero.mp hev)
  have hne0 : univarCoordShift p z j ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun q : ℝ[X] ↦ q.eval 0) h0
    rw [eval_univarCoordShift, add_zero, Function.update_eq_self, Polynomial.eval_zero] at h
    exact hz h
  refine ⟨Polynomial.splits_of_aeval_complex_ne_zero hne0 fun w hw hev ↦ ?_, hne0⟩
  rw [aeval_univarCoordShift_complex] at hev
  let v : ι → ℂ := Function.update (fun _ ↦ Complex.I) j ((z j : ℂ) + w)
  have hv_im : ∀ k : ι, 0 < (v k).im := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simpa [v] using hw
    · simp [v, hkj]
  have hneq := hH_stab.eval_ne_zero hv_im
  rw [MvPolynomial.eval_subsetSpecialize] at hneq
  have hvec : (fun k : ι ↦ if k ∈ U then (z k : ℂ) else v k) =
      Function.update (fun k ↦ (z k : ℂ)) j ((z j : ℂ) + w) := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [U, v]
    · have hkU : k ∈ U := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
      simp [hkU, hkj]
  rw [hvec] at hneq
  exact hneq hev

private lemma roots_lt_zero_and_posLead_of_splits {g : ℝ[X]} (hg_sp : g.Splits)
    (hg0 : 0 < g.eval 0) (hne : ∀ t : ℝ, 0 ≤ t → g.eval t ≠ 0) :
    g.IsPosLeadRealRooted ∧ (∀ r ∈ g.roots, r < 0) ∧ ∀ t : ℝ, 0 ≤ t → 0 < g.eval t := by
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.eval_zero] at hg0; exact lt_irrefl 0 hg0
  have hroots_lt : ∀ r ∈ g.roots, r < 0 := fun r hr ↦ by
    by_contra! hr0
    exact hne r hr0 ((Polynomial.mem_roots hg_ne).mp hr)
  have hprod_pos : ∀ t : ℝ, 0 ≤ t → 0 < (g.roots.map fun r ↦ t - r).prod := fun t ht ↦
    Multiset.prod_pos fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      linarith [hroots_lt r hr]
  have hlead_pos : 0 < g.leadingCoeff := by
    have h0 := hg_sp.eval_eq_prod_roots 0
    rw [h0] at hg0
    exact pos_of_mul_pos_left hg0 (hprod_pos 0 le_rfl).le
  refine ⟨⟨hg_sp, hlead_pos⟩, hroots_lt, fun t ht ↦ ?_⟩
  rw [hg_sp.eval_eq_prod_roots t]
  exact mul_pos hlead_pos (hprod_pos t ht)

private lemma univarCoordShift_props_of_isRealAboveRoots {ι : Type*} [Finite ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {z : ι → ℝ} (hp : p.IsRealAboveRoots z) (j : ι) :
    let g := univarCoordShift p z j
    g.IsPosLeadRealRooted ∧ (∀ r ∈ g.roots, r < 0) ∧ ∀ t : ℝ, 0 ≤ t → 0 < g.eval t := by
  obtain ⟨hsp, _⟩ := univarCoordShift_splits_of_eval_ne_zero hp.1 hp.2.1.ne' j
  refine roots_lt_zero_and_posLead_of_splits hsp (by simpa using hp.2.1) fun t ht ↦ ?_
  rw [eval_univarCoordShift]
  exact hp.2.2 _ fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simpa using ht
    · simp [hkj]

/-- Upward closure of `MvPolynomial.IsRealAboveRoots`: if `z` is strictly above all real-dominated
roots of `p` and `∀ i, z i ≤ y i`, then `y` is also strictly above all real-dominated roots of `p`.
-/
theorem IsRealAboveRoots.mono {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℝ} {z y : ι → ℝ} (hp : p.IsRealAboveRoots z) (hzy : ∀ i, z i ≤ y i) :
    p.IsRealAboveRoots y := by
  classical
  have := Fintype.ofFinite ι
  have hstep : ∀ S : Finset ι, p.IsRealAboveRoots (fun k ↦ if k ∈ S then y k else z k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hp
    | insert j S hj ih =>
      set w : ι → ℝ := fun k ↦ if k ∈ S then y k else z k
      have hw_upd : (fun k ↦ if k ∈ insert j S then y k else z k) = Function.update w j (y j) := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, w]
      have hw_j : w j = z j := by simp [w, hj]
      have hpos : 0 < p.eval (Function.update w j (y j)) := by
        have ht : 0 ≤ y j - z j := sub_nonneg.mpr (hzy j)
        have h3 := (univarCoordShift_props_of_isRealAboveRoots ih j).2.2 (y j - z j) ht
        rw [eval_univarCoordShift, hw_j, add_sub_cancel] at h3
        exact h3
      rw [hw_upd]
      refine ⟨hp.1, hpos, fun u hu ↦ hp.2.2 u fun k ↦ ?_⟩
      by_cases hkj : k = j
      · subst hkj
        exact (hzy k).trans (by simpa using hu k)
      · have hwk : z k ≤ w k := by
          dsimp [w]; split_ifs with hkS
          · exact hzy k
          · exact le_rfl
        exact hwk.trans (by simpa [hkj] using hu k)
  simpa using hstep Finset.univ

end AboveRootsCore

/-! ### 2. Slice Interlacing, Partial Fractions, and Barrier Shift Step -/

section BarrierMethod

/-- Nonnegativity of `MvPolynomial.barrierRatio`: whenever `p.IsRealAboveRoots z`, every
coordinate `i` satisfies `0 ≤ barrierRatio p i z`. -/
theorem barrierRatio_nonneg {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℝ} {z : ι → ℝ} (hp : p.IsRealAboveRoots z) (i : ι) :
    0 ≤ barrierRatio p i z := by
  classical
  obtain ⟨hg_pos, hg_roots, hg_ev⟩ := univarCoordShift_props_of_isRealAboveRoots hp i
  have h0_ne : (univarCoordShift p z i).eval 0 ≠ 0 := (hg_ev 0 le_rfl).ne'
  have hratio : barrierRatio p i z =
      (univarCoordShift p z i).derivative.eval 0 / (univarCoordShift p z i).eval 0 := by
    rw [barrierRatio_def, ← univarCoordShift_pderiv_self, eval_univarCoordShift,
      eval_univarCoordShift]
    simp
  rw [hratio, eval_derivative_div_eval_eq_sum_roots_real hg_pos.splits h0_ne]
  exact Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact inv_nonneg.mpr (by linarith [hg_roots r hr])

private lemma im_div_nonpos_univarCoordShift_pderiv {ι : Type*} [Finite ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {z : ι → ℝ} (hp : p.IsRealAboveRoots z) (i j : ι) :
    ∀ w : ℂ, 0 < w.im →
      (Polynomial.aeval w (univarCoordShift (MvPolynomial.pderiv i p) z j) /
        Polynomial.aeval w (univarCoordShift p z j)).im ≤ 0 := by
  intro w hw
  have := Fintype.ofFinite ι
  let F : MvPolynomial ι ℂ := p.map (algebraMap ℝ ℂ)
  let G : MvPolynomial (Option ι) ℂ :=
    MvPolynomial.rename some F + MvPolynomial.X none * MvPolynomial.rename some (pderiv i F)
  have hG_stab : G.IsHalfPlaneStable := hp.1.add_X_none_mul_pderiv i
  let U : Finset (Option ι) := (Finset.univ.erase j).image some
  let wU : Option ι → ℝ
    | none => 0
    | some k => z k
  let H : MvPolynomial (Option ι) ℂ := MvPolynomial.subsetSpecialize U (fun o ↦ (wU o : ℂ)) G
  have hH_stab : H.IsHalfPlaneStable := by
    refine (hG_stab.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable U wU).resolve_left fun h0 ↦
      ?_
    let pt : Option ι → ℂ
      | none => 0
      | some k => if k = j then (z j : ℂ) else Complex.I
    have hev : MvPolynomial.eval pt H = 0 := by dsimp [H]; rw [h0, map_zero]
    rw [MvPolynomial.eval_subsetSpecialize] at hev
    have hpt : (fun o : Option ι ↦ if o ∈ U then (wU o : ℂ) else pt o) =
        Option.elim' (0 : ℂ) (fun k ↦ (z k : ℂ)) := by
      ext o
      cases o with
      | none => simp [U, pt]
      | some k =>
        by_cases hkj : k = j
        · subst hkj; simp [U, pt]
        · have hkU : some k ∈ U := Finset.mem_image.mpr
            ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, rfl⟩
          simp [hkU, wU]
    rw [hpt] at hev
    have hev' : MvPolynomial.eval (fun k ↦ (z k : ℂ)) F = 0 := by
      simpa [G, MvPolynomial.eval_rename, Function.comp_def] using hev
    rw [show F = p.map (algebraMap ℝ ℂ) from rfl, eval_map_ofReal] at hev'
    exact hp.2.1.ne' (Complex.ofReal_eq_zero.mp hev')
  by_contra! hpos
  let fC := Polynomial.aeval w (univarCoordShift (MvPolynomial.pderiv i p) z j)
  let gC := Polynomial.aeval w (univarCoordShift p z j)
  have hfC_ne : fC ≠ 0 := by
    intro h0
    change fC = 0 at h0
    change 0 < (fC / gC).im at hpos
    rw [h0, zero_div, Complex.zero_im] at hpos
    exact lt_irrefl 0 hpos
  have hgC_ne : gC ≠ 0 := by
    intro h0
    change gC = 0 at h0
    change 0 < (fC / gC).im at hpos
    rw [h0, div_zero, Complex.zero_im] at hpos
    exact lt_irrefl 0 hpos
  let y : ℂ := -(gC / fC)
  have hy_im : 0 < y.im := by
    have hy_eq : y = -(fC / gC)⁻¹ := by simp [y]
    rw [hy_eq, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hpos (Complex.normSq_pos.mpr (div_ne_zero hfC_ne hgC_ne))
  let v : Option ι → ℂ
    | none => y
    | some k => if k = j then (z j : ℂ) + w else Complex.I
  have hv_im : ∀ o : Option ι, 0 < (v o).im := fun o ↦ by
    cases o with
    | none => exact hy_im
    | some k =>
      by_cases hkj : k = j
      · subst hkj; simpa [v] using hw
      · simp [v, hkj]
  have hneq := hH_stab.eval_ne_zero hv_im
  rw [MvPolynomial.eval_subsetSpecialize] at hneq
  have hvec : (fun o : Option ι ↦ if o ∈ U then (wU o : ℂ) else v o) =
      Option.elim' y (Function.update (fun k ↦ (z k : ℂ)) j ((z j : ℂ) + w)) := by
    ext o
    cases o with
    | none => simp [U, v]
    | some k =>
      by_cases hkj : k = j
      · subst hkj; simp [U, v]
      · have hkU : some k ∈ U := Finset.mem_image.mpr
          ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, rfl⟩
        simp [hkU, wU, hkj]
  have hpderiv_F : MvPolynomial.pderiv i F = (MvPolynomial.pderiv i p).map (algebraMap ℝ ℂ) := by
    simp [F, MvPolynomial.pderiv_map]
  have hgC_ev : MvPolynomial.eval (Function.update (fun k ↦ (z k : ℂ)) j ((z j : ℂ) + w)) F =
      gC :=
    (aeval_univarCoordShift_complex p z j w).symm
  have hev_zero : MvPolynomial.eval
      (Option.elim' y (Function.update (fun k ↦ (z k : ℂ)) j ((z j : ℂ) + w))) G = 0 := by
    simp only [G, map_add, map_mul, eval_X, Option.elim'_none, eval_rename, hpderiv_F,
      show Option.elim' y (Function.update (fun k ↦ (z k : ℂ)) j ((z j : ℂ) + w)) ∘ some =
        Function.update (fun k ↦ (z k : ℂ)) j ((z j : ℂ) + w) from rfl,
      ← aeval_univarCoordShift_complex, hgC_ev]
    change gC + y * fC = 0
    dsimp [y]
    field_simp [hfC_ne]
    ring
  rw [hvec] at hneq
  exact hneq hev_zero

private lemma brandenInterlaces_univarCoordShift_pderiv {ι : Type*} [Finite ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {z : ι → ℝ} (hp : p.IsRealAboveRoots z) (i j : ι) :
    (univarCoordShift (MvPolynomial.pderiv i p) z j).BrandenInterlaces
      (univarCoordShift p z j) := by
  have := Fintype.ofFinite ι
  let f : ℝ[X] := univarCoordShift (MvPolynomial.pderiv i p) z j
  let g : ℝ[X] := univarCoordShift p z j
  obtain ⟨hg_pos, _, hg_ev⟩ := univarCoordShift_props_of_isRealAboveRoots hp j
  by_cases hf0 : f = 0
  · change f.BrandenInterlaces g
    rw [hf0]
    exact Polynomial.brandenInterlaces_zero_left hg_pos
  · have hf_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f.eval t := fun t ht ↦ by
      let y : ι → ℝ := Function.update z j (z j + t)
      have hy : p.IsRealAboveRoots y := hp.mono fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa [y] using ht
        · simp [y, hkj]
      have hbr := barrierRatio_nonneg hy i
      have hgt : 0 < g.eval t := hg_ev t ht
      have heq : f.eval t = barrierRatio p i y * g.eval t := by
        have hge : g.eval t = p.eval y := by simp [g, y, eval_univarCoordShift]
        have hfe : f.eval t = (MvPolynomial.pderiv i p).eval y := by
          simp [f, y, eval_univarCoordShift]
        rw [barrierRatio_def, hge, hfe, div_mul_cancel₀ _ (by rw [← hge]; exact hgt.ne')]
      rw [heq]
      exact mul_nonneg hbr hgt.le
    have hf_lead : 0 < f.leadingCoeff := leadingCoeff_pos_of_eval_nonneg hf0 hf_nn
    have hf_splits : f.Splits := by
      have hp_deriv_stab : (MvPolynomial.pderiv i (p.map (algebraMap ℝ ℂ))).IsHalfPlaneStable := by
        have hdisj := hp.1.pderiv_eq_zero_or_isHalfPlaneStable i
        refine hdisj.resolve_left fun h0 ↦ hf0 ?_
        have hpd0 : MvPolynomial.pderiv i p = 0 := by
          rw [MvPolynomial.pderiv_map] at h0
          exact MvPolynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
            (by simpa using h0)
        simp [f, hpd0, univarCoordShift_def]
      let U : Finset ι := Finset.univ.erase j
      let H : MvPolynomial ι ℂ := MvPolynomial.subsetSpecialize U (fun k ↦ (z k : ℂ))
        (MvPolynomial.pderiv i (p.map (algebraMap ℝ ℂ)))
      have hH_stab : H.IsHalfPlaneStable := by
        refine (hp_deriv_stab.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable U z).resolve_left
          fun h0 ↦ hf0 ?_
        exact Polynomial.funext fun x ↦ by
          rw [Polynomial.eval_zero]
          have hevx : MvPolynomial.eval
              (Function.update (fun _ ↦ Complex.I) j ((z j + x : ℝ) : ℂ)) H = 0 := by
            dsimp [H]; rw [h0, map_zero]
          rw [MvPolynomial.eval_subsetSpecialize] at hevx
          have hvec2 : (fun k : ι ↦ if k ∈ U then (z k : ℂ) else
              Function.update (fun _ ↦ Complex.I) j ((z j + x : ℝ) : ℂ) k) =
              fun k ↦ (Function.update z j (z j + x) k : ℂ) := by
            ext k
            by_cases hkj : k = j
            · subst hkj; simp [U]
            · have hkU : k ∈ U := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
              simp [hkU, hkj]
          rw [hvec2, MvPolynomial.pderiv_map, eval_map_ofReal, ← eval_univarCoordShift] at hevx
          exact Complex.ofReal_eq_zero.mp hevx
      refine Polynomial.splits_of_aeval_complex_ne_zero hf0 fun w hw hev ↦ ?_
      rw [show f = univarCoordShift (MvPolynomial.pderiv i p) z j from rfl,
        aeval_univarCoordShift_complex] at hev
      let v : ι → ℂ := Function.update (fun _ ↦ Complex.I) j ((z j : ℂ) + w)
      have hv_im : ∀ k : ι, 0 < (v k).im := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa [v] using hw
        · simp [v, hkj]
      have hneq := hH_stab.eval_ne_zero hv_im
      rw [MvPolynomial.eval_subsetSpecialize] at hneq
      have hvec : (fun k : ι ↦ if k ∈ U then (z k : ℂ) else v k) =
          Function.update (fun k ↦ (z k : ℂ)) j ((z j : ℂ) + w) := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [U, v]
        · have hkU : k ∈ U := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
          simp [hkU, hkj]
      rw [hvec, MvPolynomial.pderiv_map] at hneq
      exact hneq hev
    exact Polynomial.brandenInterlaces_of_im_div_nonpos ⟨hf_splits, hf_lead⟩ hg_pos
      (im_div_nonpos_univarCoordShift_pderiv hp i j)

/-- Multi-coordinate monotonicity of `MvPolynomial.barrierRatio`: whenever `p.IsRealAboveRoots z`
and `∀ k, z k ≤ y k`, every coordinate `i` satisfies `barrierRatio p i y ≤ barrierRatio p i z`. -/
theorem barrierRatio_mono {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℝ} {z y : ι → ℝ} (hp : p.IsRealAboveRoots z) (hzy : ∀ k, z k ≤ y k)
    (i : ι) : barrierRatio p i y ≤ barrierRatio p i z := by
  classical
  have := Fintype.ofFinite ι
  have hsingle : ∀ (u : ι → ℝ) (j : ι) {t : ℝ}, p.IsRealAboveRoots u → 0 ≤ t →
      barrierRatio p i (Function.update u j (u j + t)) ≤ barrierRatio p i u := by
    intro u j t hu ht
    let f := univarCoordShift (MvPolynomial.pderiv i p) u j
    let g := univarCoordShift p u j
    obtain ⟨hg_pos, hg_lt, hg_ev⟩ := univarCoordShift_props_of_isRealAboveRoots hu j
    have hf_int := brandenInterlaces_univarCoordShift_pderiv hu i j
    have hbr_t : barrierRatio p i (Function.update u j (u j + t)) = f.eval t / g.eval t := by
      simp [barrierRatio_def, f, g, eval_univarCoordShift]
    have hbr_0 : barrierRatio p i u = f.eval 0 / g.eval 0 := by
      simp [barrierRatio_def, f, g, eval_univarCoordShift]
    rw [hbr_t, hbr_0]
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hf_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ f.eval s := fun s hs ↦ by
        let u' := Function.update u j (u j + s)
        have hu' : p.IsRealAboveRoots u' := hu.mono fun k ↦ by
          by_cases hkj : k = j
          · subst hkj; simpa [u'] using hs
          · simp [u', hkj]
        have hgt := hg_ev s hs
        have hbr := barrierRatio_nonneg hu' i
        have heq : f.eval s = barrierRatio p i u' * g.eval s := by
          have hge : g.eval s = p.eval u' := by simp [g, u', eval_univarCoordShift]
          have hfe : f.eval s = (MvPolynomial.pderiv i p).eval u' := by
            simp [f, u', eval_univarCoordShift]
          rw [barrierRatio_def, hge, hfe, div_mul_cancel₀ _ (by rw [← hge]; exact hgt.ne')]
        rw [heq]
        exact mul_nonneg hbr hgt.le
      have hf_pos : f.IsPosLeadRealRooted := by
        rcases hf_int with ⟨h0, _⟩ | ⟨hg0, _⟩ | ⟨hf_p, _, _⟩
        · exact (hf0 h0).elim
        · exact (hg_pos.ne_zero hg0).elim
        · exact hf_p
      obtain ⟨n, c₀, w, b, _, hw_pos, hb_lt, hev_pf, _⟩ :=
        partialFraction_eval_and_wronskian hf_pos hg_pos hf_int hg_lt
      rw [hev_pf t ht, hev_pf 0 le_rfl]
      refine add_le_add_right (Finset.sum_le_sum fun a _ ↦ ?_) c₀
      exact div_le_div_of_nonneg_left (hw_pos a).le (by linarith [hb_lt a]) (by linarith [hb_lt a])
  have hS : ∀ S : Finset ι,
      barrierRatio p i (fun k ↦ if k ∈ S then y k else z k) ≤ barrierRatio p i z := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      let u : ι → ℝ := fun k ↦ if k ∈ S then y k else z k
      have hu_roots : p.IsRealAboveRoots u := hp.mono fun k ↦ by
        dsimp [u]; split_ifs with hk
        · exact hzy k
        · exact le_rfl
      have hu_upd : (fun k ↦ if k ∈ insert j S then y k else z k) =
          Function.update u j (u j + (y j - z j)) := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [u, hj]
        · simp [u, hkj]
      rw [hu_upd]
      exact (hsingle u j hu_roots (sub_nonneg.mpr (hzy j))).trans ih
  simpa using hS Finset.univ

/-- **Barrier-shift theorem** (Marcus–Spielman–Srivastava 2015, Theorem 5.2): if
`p.IsRealAboveRoots z`, `δ > 0`, and `barrierRatio p j z + 1 / δ ≤ 1`, then setting
`q := p - MvPolynomial.pderiv j p` and `z' := Function.update z j (z j + δ)` preserves
`IsRealAboveRoots` and does not increase any coordinate barrier ratio:
`q.IsRealAboveRoots z'` and `∀ i, barrierRatio q i z' ≤ barrierRatio p i z`. -/
theorem IsRealAboveRoots.sub_pderiv_shift {ι : Type*} [Finite ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {z : ι → ℝ} (hp : p.IsRealAboveRoots z) (j : ι)
    {δ : ℝ} (hδ : 0 < δ) (hslack : barrierRatio p j z + 1 / δ ≤ 1) :
    let q := p - MvPolynomial.pderiv j p
    let z' := Function.update z j (z j + δ)
    q.IsRealAboveRoots z' ∧ ∀ i : ι, barrierRatio q i z' ≤ barrierRatio p i z := by
  intro q z'
  have hinv_pos : 0 < 1 / δ := one_div_pos.mpr hδ
  have hq_stab : (q.map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
    have heq : q.map (algebraMap ℝ ℂ) =
        p.map (algebraMap ℝ ℂ) + C (-1 : ℂ) * MvPolynomial.pderiv j (p.map (algebraMap ℝ ℂ)) := by
      simp [q, MvPolynomial.pderiv_map, sub_eq_add_neg]
    rw [heq]
    exact hp.1.add_C_mul_pderiv j (by simp)
  have hq_pos_above : ∀ u : ι → ℝ, (∀ k, z' k ≤ u k) → 0 < q.eval u := fun u hu ↦ by
    have hzu : ∀ k, z k ≤ u k := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; linarith [show z' k = z k + δ by simp [z'], hu k]
      · simpa [z', hkj] using hu k
    have hu_roots : p.IsRealAboveRoots u := hp.mono hzu
    have hbr_le : barrierRatio p j u ≤ barrierRatio p j z := barrierRatio_mono hp hzu j
    have h1sub : 0 < 1 - barrierRatio p j u := by linarith
    have hqu : q.eval u = p.eval u * (1 - barrierRatio p j u) := by
      rw [barrierRatio_def]
      field_simp [hu_roots.eval_pos.ne']
      simp [q]
    rw [hqu]
    exact mul_pos hu_roots.eval_pos h1sub
  have hq_roots : q.IsRealAboveRoots z' :=
    ⟨hq_stab, hq_pos_above z' (fun _ ↦ le_rfl), fun u hu ↦ (hq_pos_above u hu).ne'⟩
  refine ⟨hq_roots, fun i ↦ ?_⟩
  let f := univarCoordShift (MvPolynomial.pderiv i p) z j
  let g := univarCoordShift p z j
  obtain ⟨hg_pos, hg_lt, hg_ev⟩ := univarCoordShift_props_of_isRealAboveRoots hp j
  have hf_int := brandenInterlaces_univarCoordShift_pderiv hp i j
  have hqi_eq : (MvPolynomial.pderiv i q).eval z' = (f - f.derivative).eval δ := by
    have hpd : MvPolynomial.pderiv i q =
        MvPolynomial.pderiv i p - MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
      simp only [q, map_sub, MvPolynomial.pderiv_comm i j p]
    rw [hpd, ← univarCoordShift_sub_pderiv (MvPolynomial.pderiv i p) z j, eval_univarCoordShift]
  have hq_eq : q.eval z' = (g - g.derivative).eval δ := by
    rw [show q = p - MvPolynomial.pderiv j p from rfl, ← univarCoordShift_sub_pderiv p z j,
      eval_univarCoordShift]
  have hz'_ge : ∀ k, z k ≤ z' k := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [z', hδ.le]
    · simp [z', hkj]
  have hp_z'_pos : 0 < g.eval δ := hg_ev δ hδ.le
  have hq_z'_pos : 0 < (g - g.derivative).eval δ := by
    rw [← hq_eq]; exact hq_roots.eval_pos
  have hbr_j_z' : barrierRatio p j z' = g.derivative.eval δ / g.eval δ := by
    rw [barrierRatio_def, ← univarCoordShift_pderiv_self p z j, eval_univarCoordShift,
      eval_univarCoordShift]
  have h1sub_ge : 1 / δ ≤ 1 - barrierRatio p j z' := by
    linarith [barrierRatio_mono hp hz'_ge j]
  have h1sub_pos : 0 < 1 - barrierRatio p j z' := lt_of_lt_of_le hinv_pos h1sub_ge
  have hbr_p_z : barrierRatio p i z = f.eval 0 / g.eval 0 := by
    simp [barrierRatio_def, f, g, eval_univarCoordShift]
  have hbr_p_z' : barrierRatio p i z' = f.eval δ / g.eval δ := by
    simp [barrierRatio_def, f, g, eval_univarCoordShift, z']
  have hbr_q_z' : barrierRatio q i z' = (f - f.derivative).eval δ / (g - g.derivative).eval δ := by
    rw [barrierRatio_def, hqi_eq, hq_eq]
  by_cases hf0 : f = 0
  · simp [hbr_q_z', hf0, barrierRatio_nonneg hp i]
  · have hf_pos : f.IsPosLeadRealRooted := by
      rcases hf_int with ⟨h0, _⟩ | ⟨hg0, _⟩ | ⟨hf_p, _, _⟩
      · exact (hf0 h0).elim
      · exact (hg_pos.ne_zero hg0).elim
      · exact hf_p
    obtain ⟨n, c₀, w, b, _, hw_pos, hb_lt, hev_pf, hev_wr⟩ :=
      partialFraction_eval_and_wronskian hf_pos hg_pos hf_int hg_lt
    have hdiff_id :
        barrierRatio q i z' - barrierRatio p i z' =
          ((Polynomial.interlacingWronskian g f).eval δ / (g.eval δ) ^ 2) /
            (1 - barrierRatio p j z') := by
      rw [hbr_q_z', hbr_p_z', hbr_j_z', Polynomial.eval_interlacingWronskian]
      simp only [Polynomial.eval_sub] at hq_z'_pos ⊢
      have hg_ne : g.eval δ ≠ 0 := hp_z'_pos.ne'
      have hsub_ne : g.eval δ - g.derivative.eval δ ≠ 0 := hq_z'_pos.ne'
      have h1_ne : 1 - g.derivative.eval δ / g.eval δ ≠ 0 := by
        simpa [hbr_j_z'] using h1sub_pos.ne'
      field_simp [hg_ne, hsub_ne, h1_ne]
      ring
    have hwr_nn : 0 ≤ (Polynomial.interlacingWronskian g f).eval δ / (g.eval δ) ^ 2 := by
      rw [hev_wr δ hδ.le]
      exact Finset.sum_nonneg fun a _ ↦ div_nonneg (hw_pos a).le (sq_nonneg _)
    have hinv_le_delta : (1 - barrierRatio p j z')⁻¹ ≤ δ := by
      rw [inv_le_comm₀ h1sub_pos hδ]
      simpa [one_div] using h1sub_ge
    have hdiv_le :
        ((Polynomial.interlacingWronskian g f).eval δ / (g.eval δ) ^ 2) /
            (1 - barrierRatio p j z') ≤
          δ * ((Polynomial.interlacingWronskian g f).eval δ / (g.eval δ) ^ 2) := by
      rw [div_eq_mul_inv, mul_comm δ]
      exact mul_le_mul_of_nonneg_left hinv_le_delta hwr_nn
    have hconv_le :
        δ * ((Polynomial.interlacingWronskian g f).eval δ / (g.eval δ) ^ 2) ≤
          barrierRatio p i z - barrierRatio p i z' := by
      rw [hev_wr δ hδ.le, hbr_p_z, hbr_p_z', hev_pf 0 le_rfl, hev_pf δ hδ.le, Finset.mul_sum]
      have hsum_sub :
          (c₀ + ∑ a : Fin n, w a / (0 - b a)) - (c₀ + ∑ a : Fin n, w a / (δ - b a)) =
            ∑ a : Fin n, (w a / (0 - b a) - w a / (δ - b a)) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [hsum_sub]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hneg_b : 0 < -b a := by linarith [hb_lt a]
      have hdel_b : 0 < δ - b a := by linarith [hb_lt a]
      have hdiff_term : w a / (0 - b a) - w a / (δ - b a) =
          δ * w a / ((-b a) * (δ - b a)) := by
        rw [zero_sub]
        field_simp [(hb_lt a).ne, hdel_b.ne']
        ring
      rw [hdiff_term, mul_div_assoc']
      refine div_le_div_of_nonneg_left (mul_pos hδ (hw_pos a)).le (mul_pos hneg_b hdel_b) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hdel_b.le
    linarith [hdiff_id, hdiv_le, hconv_le]

end BarrierMethod

/-! ### 3. Base-Case Witness -/

section Witnesses

/-- Concrete `2`-variable barrier-shift witness for `p = (X 0 + 2) * (X 1 + 2)` at `z = 0`:
`p` is strictly above its roots at `0` with `barrierRatio p i 0 = 1 / 2`, and shifting by
`δ = 2` along coordinate `0` leaves `(p - ∂_0 p)` above all roots at `(2, 0)` with exact ratio
`barrierRatio = 1 / 2`. -/
theorem barrierShift_finTwo_witness :
    let p : MvPolynomial (Fin 2) ℝ := (MvPolynomial.X 0 + 2) * (MvPolynomial.X 1 + 2)
    p.IsRealAboveRoots (0 : Fin 2 → ℝ) ∧
      (∀ i : Fin 2, MvPolynomial.barrierRatio p i (0 : Fin 2 → ℝ) = 1 / 2) ∧
      (p - MvPolynomial.pderiv 0 p).IsRealAboveRoots ![2, 0] ∧
      MvPolynomial.barrierRatio (p - MvPolynomial.pderiv 0 p) 1 ![2, 0] = 1 / 2 := by
  dsimp only
  set p : MvPolynomial (Fin 2) ℝ := (MvPolynomial.X 0 + 2) * (MvPolynomial.X 1 + 2)
  have hp_eq : p = (MvPolynomial.X 0 + MvPolynomial.C (2 : ℝ)) *
      (MvPolynomial.X 1 + MvPolynomial.C (2 : ℝ)) := by
    have h2 : (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (2 : ℝ) := by
      simpa using (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 2).symm
    rw [show p = (MvPolynomial.X 0 + 2) * (MvPolynomial.X 1 + 2) from rfl, h2]
  have hstab : (p.map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
    rw [MvPolynomial.isHalfPlaneStable_iff_forall]
    intro z hz heval
    have hev : (z 0 + 2) * (z 1 + 2) = 0 := by simpa [hp_eq] using heval
    rcases mul_eq_zero.mp hev with h0 | h1
    · have := congrArg Complex.im h0; simp at this; linarith [hz 0]
    · have := congrArg Complex.im h1; simp at this; linarith [hz 1]
  have hp_pos : 0 < p.eval (0 : Fin 2 → ℝ) := by simp [hp_eq]
  have hp_above : p.IsRealAboveRoots (0 : Fin 2 → ℝ) := by
    refine ⟨hstab, hp_pos, fun y hy hev ↦ ?_⟩
    have hmul : (y 0 + 2) * (y 1 + 2) = 0 := by simpa [hp_eq] using hev
    rcases mul_eq_zero.mp hmul with h0 | h1
    · linarith [show (0 : ℝ) ≤ y 0 from hy 0]
    · linarith [show (0 : ℝ) ≤ y 1 from hy 1]
  have hbr0 : MvPolynomial.barrierRatio p 0 (0 : Fin 2 → ℝ) = 1 / 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [MvPolynomial.barrierRatio_def, hp_eq, MvPolynomial.pderiv_mul]
    simp [MvPolynomial.pderiv_X_of_ne h01.symm]
  have hbr1 : MvPolynomial.barrierRatio p 1 (0 : Fin 2 → ℝ) = 1 / 2 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [MvPolynomial.barrierRatio_def, hp_eq, MvPolynomial.pderiv_mul]
    simp [MvPolynomial.pderiv_X_of_ne h10.symm]
  have hstep := hp_above.sub_pderiv_shift 0 (δ := 2) (by norm_num) (by linarith [hbr0])
  have hz_eq : Function.update (0 : Fin 2 → ℝ) 0 ((0 : Fin 2 → ℝ) 0 + 2) = ![2, 0] := by
    ext i; fin_cases i <;> simp
  rw [hz_eq] at hstep
  have hbr_q1 : MvPolynomial.barrierRatio (p - MvPolynomial.pderiv 0 p) 1 ![2, 0] = 1 / 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hpd0 : MvPolynomial.pderiv 0 p = MvPolynomial.X 1 + MvPolynomial.C (2 : ℝ) := by
      rw [hp_eq, MvPolynomial.pderiv_mul]
      simp [MvPolynomial.pderiv_X_of_ne h01.symm]
    have hpd1 : MvPolynomial.pderiv 1 (p - MvPolynomial.pderiv 0 p) =
        MvPolynomial.X 0 + MvPolynomial.C (1 : ℝ) := by
      rw [map_sub, hpd0, hp_eq, MvPolynomial.pderiv_mul]
      simp only [map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne h01, add_zero, mul_one, zero_mul, zero_add]
      have hC : (MvPolynomial.C (2 : ℝ) - 1 : MvPolynomial (Fin 2) ℝ) =
          MvPolynomial.C (1 : ℝ) := by
        rw [← map_one (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ), ← map_sub]
        norm_num
      rw [add_sub_assoc, hC]
    rw [MvPolynomial.barrierRatio_def, hpd1, hpd0, hp_eq]
    simp
    norm_num
  refine ⟨hp_above, fun i ↦ ?_, hstep.1, hbr_q1⟩
  fin_cases i
  · exact hbr0
  · exact hbr1

end Witnesses

end MvPolynomial

end
