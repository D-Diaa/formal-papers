module

public import PaperLib.Analysis.Interlacing.Obreschkoff
public import PaperLib.Analysis.PolyaSchur.RankTwo
public import PaperLib.Analysis.Polynomial.PolarDerivative
public import PaperLib.Probability.FiniteFreeProbability.Basic
public import PaperLib.Probability.FiniteFreeProbability.DifferentialOperators

import PaperLib.Analysis.Polynomial.HyperbolicPolynomial.Basic
import PaperLib.Analysis.Polynomial.LaguerreInequality
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laguerre Inequalities, Polar-Derivative Interlacing, and Wronskian Preservation

Develops the interlacing and Wronskian positivity results needed in finite free probability:

1. **Strict second-order Laguerre inequality**
   (`Polynomial.interlacingWronskian_derivative_second_pos`):
   if `p : ℝ[X]` splits with simple roots and `2 ≤ p.natDegree`, then
   `W[p', p''](x) = p''(x)^2 - p'(x) p'''(x) > 0` for all `x : ℝ`.
2. **Polar-derivative interlacing and Wronskian positivity**
   (`Polynomial.hasSymmetricInterlacingRoots_polarDeriv_derivative`,
   `Polynomial.interlacingWronskian_polarDeriv_derivative_nonneg`): `polarDeriv d 0 q` and `q'`
   have symmetrically interlacing roots and satisfy `W[polarDeriv d 0 q, q'](x) ≥ 0` on `ℝ`.
3. **Wronskian constant sign and preservation under convolution**
   (`Polynomial.HasSymmetricInterlacingRoots.interlacingWronskian_const_sign`,
   `Polynomial.hasSymmetricInterlacingRoots_finiteFreeAddConv`,
   `Polynomial.interlacingWronskian_finiteFreeAddConv_nonneg`): symmetric interlacing implies
   constant Wronskian sign, and convolving with a monic real-rooted degree-`d` polynomial
   preserves both symmetric interlacing and nonnegative Wronskians.
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

/-! ### 1. Strict second-order Laguerre inequality -/

section StrictLaguerre

/-- **Strict second-order Laguerre inequality**: if `p : ℝ[X]` is real-rooted with simple roots
and `2 ≤ p.natDegree`, then `W[p', p''](x) = p''(x)^2 - p'(x) p'''(x) > 0` for every `x : ℝ`. -/
theorem interlacingWronskian_derivative_second_pos {p : ℝ[X]} (hp0 : p ≠ 0) (hps : p.Splits)
    (hnd : p.roots.Nodup) (hd : 2 ≤ p.natDegree) (x : ℝ) :
    0 < (interlacingWronskian p.derivative p.derivative.derivative).eval x := by
  have hp_strict : PaperLib.Polynomial.IsStrictlyHyperbolic p := ⟨⟨hp0, hps⟩, hnd⟩
  set g : ℝ[X] := p.derivative
  have hg_strict : PaperLib.Polynomial.IsStrictlyHyperbolic g := hp_strict.derivative (by omega)
  have hg_deg : g.natDegree = p.natDegree - 1 :=
    PaperLib.Polynomial.natDegree_derivative_of_isHyperbolic hp_strict.isHyperbolic (by omega)
  have hg_deg1 : 1 ≤ g.natDegree := by omega
  have hg_deriv_strict : PaperLib.Polynomial.IsStrictlyHyperbolic g.derivative :=
    hg_strict.derivative hg_deg1
  have hlag := laguerre_second_order_ineq_of_splits hg_strict.splits x
  rw [eval_interlacingWronskian]
  have hdeg_pos : (0 : ℝ) < (g.natDegree : ℝ) := by exact_mod_cast hg_deg1
  by_cases hgx : g.derivative.eval x = 0
  · have hg_ne : g.eval x ≠ 0 := by
      intro h0
      obtain ⟨a, b, hab⟩ := hg_strict.isCoprime_derivative
      have hev := congrArg (eval x) hab
      simp only [eval_add, eval_mul, eval_one, h0, hgx, mul_zero, add_zero] at hev
      exact one_ne_zero hev.symm
    have hg2_ne : g.derivative.derivative.eval x ≠ 0 := by
      intro h0
      obtain ⟨a, b, hab⟩ := hg_deriv_strict.isCoprime_derivative
      have hev := congrArg (eval x) hab
      simp only [eval_add, eval_mul, eval_one, hgx, h0, mul_zero, add_zero] at hev
      exact one_ne_zero hev.symm
    have hmul_le : 0 ≤ -(g.natDegree : ℝ) * (g.eval x * g.derivative.derivative.eval x) := by
      rw [hgx] at hlag
      linarith
    have hmul_nonpos : g.eval x * g.derivative.derivative.eval x ≤ 0 := by
      nlinarith [hmul_le, hdeg_pos]
    have hmul_lt : g.eval x * g.derivative.derivative.eval x < 0 :=
      lt_of_le_of_ne hmul_nonpos (mul_ne_zero hg_ne hg2_ne)
    rw [hgx]
    simp [neg_pos.mpr hmul_lt]
  · have hmul : (g.derivative.eval x) ^ 2 ≤
        (g.natDegree : ℝ) *
          ((g.derivative.eval x) ^ 2 - g.eval x * g.derivative.derivative.eval x) := by
      linarith
    have hsq_pos : 0 < (g.derivative.eval x) ^ 2 := sq_pos_of_ne_zero hgx
    nlinarith

end StrictLaguerre

/-! ### 2. Polar-derivative symmetric interlacing -/

section PolarInterlacing

/-- For any real-rooted polynomial `q : ℝ[X]` with `q.natDegree ≤ d`, the polar derivative
`polarDeriv d 0 q` and the ordinary derivative `q'` have symmetrically interlacing roots. -/
theorem hasSymmetricInterlacingRoots_polarDeriv_derivative {d : ℕ} {q : ℝ[X]}
    (hq : q.Splits) (hdeg : q.natDegree ≤ d) :
    HasSymmetricInterlacingRoots (polarDeriv d 0 q) q.derivative := by
  rw [hasSymmetricInterlacingRoots_iff_splits_linearCombination]
  intro a b
  rw [isRealHyperbolic_iff_splits]
  by_cases ha : a = 0
  · subst ha
    rw [C_0, zero_mul, zero_add]
    exact isRealHyperbolic_iff_splits.mp
      (isRealHyperbolic_C_mul b (isRealHyperbolic_iff_splits.mpr hq).derivative)
  · have hlin : C a * polarDeriv d 0 q + C b * q.derivative =
        C a * polarDeriv d (b / a) q := by
      rw [polarDeriv_apply, polarDeriv_apply]
      have hba : a * (b / a) = b := mul_div_cancel₀ b ha
      calc
        C a * ((d : ℝ[X]) * q + (C 0 - X) * q.derivative) + C b * q.derivative
            = C a * ((d : ℝ[X]) * q + (C 0 - X) * q.derivative) +
                C (a * (b / a)) * q.derivative := by rw [hba]
        _ = C a * ((d : ℝ[X]) * q + (C (b / a) - X) * q.derivative) := by
              rw [C_0, zero_sub, C_mul]; ring
    rw [hlin]
    exact isRealHyperbolic_iff_splits.mp
      (isRealHyperbolic_C_mul a
        (isRealHyperbolic_iff_splits.mpr (splits_polarDeriv d (b / a) hq hdeg)))

end PolarInterlacing

/-! ### 3. Constant-sign Wronskian and convolution preservation -/

section WronskianAndConvolution

private lemma exists_eval_pos_of_leadingCoeff_pos {f : ℝ[X]} (hf : 0 < f.leadingCoeff) :
    ∃ x : ℝ, 0 < f.eval x := by
  by_cases hdeg : f.natDegree = 0
  · refine ⟨0, ?_⟩
    rw [eq_C_of_natDegree_eq_zero hdeg, eval_C]
    simpa [leadingCoeff, hdeg] using hf
  · obtain ⟨x, hx⟩ := ((f.tendsto_atTop_of_leadingCoeff_nonneg
        (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)) hf.le).eventually
      (Filter.eventually_gt_atTop (0 : ℝ))).exists
    exact ⟨x, hx⟩

private lemma leadingCoeff_nonneg_of_eval_nonneg {P : ℝ[X]} (hP : ∀ x : ℝ, 0 ≤ P.eval x) :
    0 ≤ P.leadingCoeff := by
  by_contra hlt
  have hneg : 0 < (-P).leadingCoeff := by simp [not_le.mp hlt]
  obtain ⟨x, hx⟩ := exists_eval_pos_of_leadingCoeff_pos hneg
  simp only [eval_neg, neg_pos] at hx
  exact absurd (hP x) (not_le_of_gt hx)

private lemma nonneg_of_const_sign_of_leadingCoeff_nonneg {P : ℝ[X]}
    (hsign : (∀ x : ℝ, 0 ≤ P.eval x) ∨ (∀ x : ℝ, P.eval x ≤ 0))
    (hle : 0 ≤ P.leadingCoeff) (x : ℝ) :
    0 ≤ P.eval x := by
  rcases hsign with hpos | hneg
  · exact hpos x
  · by_cases hP0 : P = 0
    · simp [hP0]
    · have hlc_pos : 0 < P.leadingCoeff :=
        lt_of_le_of_ne hle (leadingCoeff_ne_zero.mpr hP0).symm
      obtain ⟨x₀, hx₀⟩ := exists_eval_pos_of_leadingCoeff_pos hlc_pos
      exact False.elim (lt_irrefl (0 : ℝ) (lt_of_lt_of_le hx₀ (hneg x₀)))

/-- If two real polynomials have symmetrically interlacing roots, their interlacing Wronskian
`W[f, g]` does not change sign on `ℝ`. -/
theorem HasSymmetricInterlacingRoots.interlacingWronskian_const_sign {f g : ℝ[X]}
    (h : HasSymmetricInterlacingRoots f g) :
    (∀ x : ℝ, 0 ≤ (interlacingWronskian f g).eval x) ∨
      (∀ x : ℝ, (interlacingWronskian f g).eval x ≤ 0) := by
  by_cases hf0 : f = 0
  · subst hf0; left; intro x; simp [interlacingWronskian_def]
  by_cases hg0 : g = 0
  · subst hg0; left; intro x; simp [interlacingWronskian_def]
  let sf : ℝ := if 0 < f.leadingCoeff then 1 else -1
  let sg : ℝ := if 0 < g.leadingCoeff then 1 else -1
  have hsf0 : sf ≠ 0 := by dsimp [sf]; split_ifs <;> norm_num
  have hsg0 : sg ≠ 0 := by dsimp [sg]; split_ifs <;> norm_num
  let f₀ : ℝ[X] := C sf * f
  let g₀ : ℝ[X] := C sg * g
  have hf_splits : f.Splits := isRealHyperbolic_iff_splits.mp h.1
  have hg_splits : g.Splits := isRealHyperbolic_iff_splits.mp h.2.1
  have hf₀_pos : f₀.IsPosLeadRealRooted := by
    refine ⟨Splits.mul (Splits.C _) hf_splits, ?_⟩
    rw [leadingCoeff_mul, leadingCoeff_C]
    dsimp [sf]
    split_ifs with hlt
    · simpa using hlt
    · have hne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
      have hneg : f.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp hlt) hne
      linarith
  have hg₀_pos : g₀.IsPosLeadRealRooted := by
    refine ⟨Splits.mul (Splits.C _) hg_splits, ?_⟩
    rw [leadingCoeff_mul, leadingCoeff_C]
    dsimp [sg]
    split_ifs with hlt
    · simpa using hlt
    · have hne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
      have hneg : g.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp hlt) hne
      linarith
  have hsymm₀ : HasSymmetricInterlacingRoots f₀ g₀ := by
    rw [hasSymmetricInterlacingRoots_iff_splits_linearCombination]
    intro a b
    have hcomb := hasSymmetricInterlacingRoots_iff_splits_linearCombination.mp h (a * sf) (b * sg)
    simpa [f₀, g₀, C_mul, mul_assoc] using hcomb
  have hbr_cases : f₀.BrandenInterlaces g₀ ∨ g₀.BrandenInterlaces f₀ := by
    have hsym := hasSymmetricInterlacingRoots_iff_splits_linearCombination.mp hsymm₀
    have hi := (splits_linearCombination_iff_hasInterlacingRoots_or
      hf₀_pos.ne_zero hg₀_pos.ne_zero hf₀_pos.splits hg₀_pos.splits).mp
      (fun a b ↦ isRealHyperbolic_iff_splits.mp (hsym a b))
    rcases hi with hfg | hgf
    · exact Or.inl (brandenInterlaces_of_hasInterlacingRoots hf₀_pos hg₀_pos hfg)
    · exact Or.inr (brandenInterlaces_of_hasInterlacingRoots hg₀_pos hf₀_pos hgf)
  have hw₀ : interlacingWronskian f₀ g₀ = C (sf * sg) * interlacingWronskian f g := by
    simp only [interlacingWronskian_def, f₀, g₀, derivative_mul, derivative_C, zero_mul, zero_add,
      C_mul]
    ring
  have hprod_sign : sf * sg = 1 ∨ sf * sg = -1 := by
    dsimp [sf, sg]; split_ifs <;> norm_num
  rcases hbr_cases with hfg | hgf
  · have hnonneg := fun x ↦
      interlacingWronskian_eval_nonneg_of_brandenInterlaces hf₀_pos hg₀_pos hfg x
    rcases hprod_sign with h1 | hm1
    · right; intro x
      have hx := hnonneg x
      rw [interlacingWronskian_eq_neg_wronskian, ← interlacingWronskian_eq_wronskian_swap,
        eval_neg, hw₀, h1, C_1, one_mul] at hx
      linarith
    · left; intro x
      have hx := hnonneg x
      rw [interlacingWronskian_eq_neg_wronskian, ← interlacingWronskian_eq_wronskian_swap,
        eval_neg, hw₀, hm1, C_neg, C_1, neg_one_mul, eval_neg, neg_neg] at hx
      exact hx
  · have hnonneg := fun x ↦
      interlacingWronskian_eval_nonneg_of_brandenInterlaces hg₀_pos hf₀_pos hgf x
    rcases hprod_sign with h1 | hm1
    · left; intro x
      have hx := hnonneg x
      rwa [hw₀, h1, C_1, one_mul] at hx
    · right; intro x
      have hx := hnonneg x
      rw [hw₀, hm1, C_neg, C_1, neg_one_mul, eval_neg] at hx
      linarith

private lemma interlacingWronskian_C_mul_left {R : Type*} [CommRing R] (c : R) (g f : R[X]) :
    interlacingWronskian (C c * g) f = C c * interlacingWronskian g f := by
  simp only [interlacingWronskian_def, derivative_mul, derivative_C, zero_mul, zero_add]; ring

private lemma interlacingWronskian_add_left {R : Type*} [CommRing R] (g₁ g₂ f : R[X]) :
    interlacingWronskian (g₁ + g₂) f = interlacingWronskian g₁ f + interlacingWronskian g₂ f := by
  simp only [interlacingWronskian_def, derivative_add]; ring

private lemma interlacingWronskian_X_pow_X_pow {R : Type*} [CommRing R] (m n : ℕ) :
    interlacingWronskian (X ^ m : R[X]) (X ^ n) =
      if m = 0 ∧ n = 0 then 0 else C (((m : R) - (n : R))) * X ^ (m + n - 1) := by
  split_ifs with h0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rw [interlacingWronskian_def, derivative_X_pow, derivative_X_pow]
    rcases m with _ | m'
    · simp only [Nat.cast_zero, pow_zero, C_0, zero_mul, one_mul, zero_sub, Nat.zero_add]
      rw [map_natCast, ← C_eq_natCast, ← neg_mul, ← C_neg]
    · rcases n with _ | n'
      · simp
      · have h1 : m' + (n' + 1) = (m' + 1) + (n' + 1) - 1 := by omega
        have h2 : (m' + 1) + n' = (m' + 1) + (n' + 1) - 1 := by omega
        calc
          ((m' + 1 : ℕ) : R[X]) * X ^ m' * X ^ (n' + 1) -
              X ^ (m' + 1) * (((n' + 1 : ℕ) : R[X]) * X ^ n')
              = C ((m' + 1 : ℕ) : R) * X ^ (m' + (n' + 1)) -
                  C ((n' + 1 : ℕ) : R) * X ^ ((m' + 1) + n') := by
                simp only [← C_eq_natCast, mul_assoc, ← pow_add]; ring
          _ = C (((m' + 1 : ℕ) : R) - ((n' + 1 : ℕ) : R)) *
                X ^ ((m' + 1) + (n' + 1) - 1) := by
              rw [h1, h2, C_sub]; ring

private lemma degree_interlacingWronskian_le {R : Type*} [CommRing R] {u v : R[X]}
    {a b : ℕ} (hu : u.degree ≤ a) (hv : v.degree ≤ b) (hab : 1 ≤ a + b) :
    (interlacingWronskian u v).degree ≤ (a + b - 1 : ℕ) := by
  rw [interlacingWronskian_def]
  refine le_trans (degree_sub_le _ _) (max_le ?_ ?_)
  · by_cases ha : a = 0
    · subst ha
      have hu0 : u = C (u.coeff 0) := eq_C_of_degree_le_zero hu
      rw [hu0, derivative_C, zero_mul, degree_zero]; exact bot_le
    · have hdu : u.derivative.degree ≤ (a - 1 : ℕ) := by
        rcases eq_or_ne u.derivative 0 with hd0 | hd0
        · rw [hd0, degree_zero]; exact bot_le
        · have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hd0
          have hlt : u.derivative.degree < (a : WithBot ℕ) :=
            lt_of_lt_of_le (degree_derivative_lt hu_ne) hu
          have hnat : u.derivative.natDegree < a := by
            rw [degree_eq_natDegree hd0] at hlt; exact_mod_cast hlt
          rw [degree_eq_natDegree hd0]; exact_mod_cast (by omega : u.derivative.natDegree ≤ a - 1)
      have hm := degree_mul_le u.derivative v
      exact hm.trans (le_trans (add_le_add hdu hv) (by norm_cast; omega))
  · by_cases hb : b = 0
    · subst hb
      have hv0 : v = C (v.coeff 0) := eq_C_of_degree_le_zero hv
      rw [hv0, derivative_C, mul_zero, degree_zero]; exact bot_le
    · have hdv : v.derivative.degree ≤ (b - 1 : ℕ) := by
        rcases eq_or_ne v.derivative 0 with hd0 | hd0
        · rw [hd0, degree_zero]; exact bot_le
        · have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hd0
          have hlt : v.derivative.degree < (b : WithBot ℕ) :=
            lt_of_lt_of_le (degree_derivative_lt hv_ne) hv
          have hnat : v.derivative.natDegree < b := by
            rw [degree_eq_natDegree hd0] at hlt; exact_mod_cast hlt
          rw [degree_eq_natDegree hd0]; exact_mod_cast (by omega : v.derivative.natDegree ≤ b - 1)
      have hm := degree_mul_le u v.derivative
      exact hm.trans (le_trans (add_le_add hu hdv) (by norm_cast; omega))

private lemma one_term_decomp {R : Type*} [CommRing R] {u : R[X]} {M : ℕ}
    (_hM : 1 ≤ M) (hu : u.natDegree ≤ M) :
    ∃ u₀ : R[X], u₀.degree ≤ (M - 1 : ℕ) ∧
      u = C (u.coeff M) * X ^ M + u₀ := by
  refine ⟨u - C (u.coeff M) * X ^ M, ?_, by ring⟩
  refine degree_le_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
  simp only [coeff_sub, coeff_C_mul_X_pow]
  rcases eq_or_lt_of_le (by omega : M ≤ k) with rfl | hkM
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu hkM)]
    simp [show k ≠ M by omega]

private lemma two_term_decomp {R : Type*} [CommRing R] {u : R[X]} {M : ℕ}
    (hM : 2 ≤ M) (hu : u.natDegree ≤ M) :
    ∃ u₀ : R[X], u₀.degree ≤ (M - 2 : ℕ) ∧
      u = C (u.coeff M) * X ^ M + C (u.coeff (M - 1)) * X ^ (M - 1) + u₀ := by
  refine ⟨u - (C (u.coeff M) * X ^ M + C (u.coeff (M - 1)) * X ^ (M - 1)), ?_, by ring⟩
  refine degree_le_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
  simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow]
  rcases eq_or_lt_of_le (by omega : M - 1 ≤ k) with rfl | hgt
  · have hM_ne : M - 1 ≠ M := by omega
    simp [hM_ne]
  · rcases eq_or_lt_of_le (by omega : M ≤ k) with rfl | hkM
    · have hM_ne : M ≠ M - 1 := by omega
      simp [hM_ne]
    · have hk_lt1 : k ≠ M := by omega
      have hk_lt2 : k ≠ M - 1 := by omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu hkM)]
      simp [hk_lt1, hk_lt2]

private lemma coeff_interlacingWronskian_one_term {R : Type*} [CommRing R]
    {u v : R[X]} {M N : ℕ} (hMN : 1 ≤ M + N) (hu : u.natDegree ≤ M) (hv : v.natDegree ≤ N) :
    (∀ k, M + N - 1 < k → (interlacingWronskian u v).coeff k = 0) ∧
      (interlacingWronskian u v).coeff (M + N - 1) =
        ((M : R) - (N : R)) * u.coeff M * v.coeff N := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hv1 : 1 ≤ N := by omega
    have hu_eq : u = C (u.coeff 0) := eq_C_of_natDegree_le_zero hu
    obtain ⟨v₀, hv₀_deg, hv_eq⟩ := one_term_decomp hv1 hv
    have hrem : (interlacingWronskian (C (u.coeff 0)) v₀).degree ≤ (N - 2 : ℕ) := by
      rcases eq_or_ne N 1 with rfl | hN2
      · have hv₀_c : v₀ = C (v₀.coeff 0) := eq_C_of_degree_le_zero hv₀_deg
        rw [hv₀_c]
        simp only [interlacingWronskian_def, derivative_C, zero_mul, mul_zero, sub_self,
          degree_zero, bot_le]
      · have hv2 : 2 ≤ N := by omega
        exact (degree_interlacingWronskian_le (a := 0) (b := N - 1)
          degree_C_le hv₀_deg (by omega)).trans (by norm_cast; omega)
    have hw_eq : interlacingWronskian u v =
        C (((0 : R) - (N : R)) * u.coeff 0 * v.coeff N) * X ^ (N - 1) +
          interlacingWronskian (C (u.coeff 0)) v₀ := by
      conv_lhs => rw [hu_eq, hv_eq]
      rw [interlacingWronskian_add_right, interlacingWronskian_C_mul_right]
      have hconst : interlacingWronskian (C (u.coeff 0)) (X ^ N) =
          C ((0 - (N : R)) * u.coeff 0) * X ^ (N - 1) := by
        rw [show (C (u.coeff 0) : R[X]) = C (u.coeff 0) * X ^ 0 by simp,
          interlacingWronskian_C_mul_left, interlacingWronskian_X_pow_X_pow]
        split_ifs with hcond
        · exfalso; omega
        · simp only [Nat.zero_add, Nat.cast_zero, C_sub, C_mul]; ring
      rw [hconst]
      simp only [C_sub, C_mul]; ring
    rw [hw_eq, Nat.zero_add]
    have hrem_c : ∀ k, N - 1 ≤ k →
        (interlacingWronskian (C (u.coeff 0)) v₀).coeff k = 0 := fun k hk ↦ by
      rcases eq_or_ne N 1 with rfl | hN2
      · have hv₀_c : v₀ = C (v₀.coeff 0) := eq_C_of_degree_le_zero hv₀_deg
        rw [hv₀_c]
        simp only [interlacingWronskian_def, derivative_C, zero_mul, mul_zero, sub_self, coeff_zero]
      · exact coeff_eq_zero_of_degree_lt
          (lt_of_le_of_lt hrem (by exact_mod_cast (by omega : N - 2 < k)))
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [coeff_add, coeff_C_mul_X_pow, hrem_c k hk.le, add_zero]
      simp [show k ≠ N - 1 by omega]
    · rw [coeff_add, coeff_C_mul_X_pow, hrem_c _ le_rfl, add_zero]
      simp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hv_eq : v = C (v.coeff 0) := eq_C_of_natDegree_le_zero hv
    obtain ⟨u₀, hu₀_deg, hu_eq⟩ := one_term_decomp hM hu
    have hrem : (interlacingWronskian u₀ (C (v.coeff 0))).degree ≤ (M - 2 : ℕ) := by
      rcases eq_or_ne M 1 with rfl | hM2
      · have hu₀_c : u₀ = C (u₀.coeff 0) := eq_C_of_degree_le_zero hu₀_deg
        rw [hu₀_c]
        simp only [interlacingWronskian_def, derivative_C, zero_mul, mul_zero, sub_self,
          degree_zero, bot_le]
      · have hm2 : 2 ≤ M := by omega
        exact (degree_interlacingWronskian_le (a := M - 1) (b := 0)
          hu₀_deg degree_C_le (by omega)).trans
          (by exact_mod_cast (by omega : M - 1 + 0 - 1 ≤ M - 2))
    have hw_eq : interlacingWronskian u v =
        C (((M : R) - (0 : R)) * u.coeff M * v.coeff 0) * X ^ (M - 1) +
          interlacingWronskian u₀ (C (v.coeff 0)) := by
      conv_lhs => rw [hu_eq, hv_eq]
      rw [interlacingWronskian_add_left, interlacingWronskian_C_mul_left]
      have hconst : interlacingWronskian (X ^ M) (C (v.coeff 0)) =
          C (((M : R) - 0) * v.coeff 0) * X ^ (M - 1) := by
        rw [show (C (v.coeff 0) : R[X]) = C (v.coeff 0) * X ^ 0 by simp,
          interlacingWronskian_C_mul_right, interlacingWronskian_X_pow_X_pow]
        split_ifs with hcond
        · exfalso; exact hM.ne' hcond.1
        · simp only [Nat.add_zero, Nat.cast_zero, C_sub, C_mul]; ring
      rw [hconst]
      simp only [C_sub, C_mul]; ring
    rw [hw_eq, Nat.add_zero]
    have hrem_c : ∀ k, M - 1 ≤ k →
        (interlacingWronskian u₀ (C (v.coeff 0))).coeff k = 0 := fun k hk ↦ by
      rcases eq_or_ne M 1 with rfl | hM2
      · have hu₀_c : u₀ = C (u₀.coeff 0) := eq_C_of_degree_le_zero hu₀_deg
        rw [hu₀_c]
        simp only [interlacingWronskian_def, derivative_C, zero_mul, mul_zero, sub_self, coeff_zero]
      · exact coeff_eq_zero_of_degree_lt
          (lt_of_le_of_lt hrem (by exact_mod_cast (by omega : M - 2 < k)))
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [coeff_add, coeff_C_mul_X_pow, hrem_c k hk.le, add_zero]
      simp [show k ≠ M - 1 by omega]
    · rw [coeff_add, coeff_C_mul_X_pow, hrem_c _ le_rfl, add_zero]
      simp
  · obtain ⟨u₀, hu₀_deg, hu_eq⟩ := one_term_decomp hM hu
    obtain ⟨v₀, hv₀_deg, hv_eq⟩ := one_term_decomp hN hv
    set ut := C (u.coeff M) * X ^ M
    set vt := C (v.coeff N) * X ^ N
    have hut_deg : ut.degree ≤ M := degree_C_mul_X_pow_le _ _
    have hvt_deg : vt.degree ≤ N := degree_C_mul_X_pow_le _ _
    have hrem : (interlacingWronskian ut v₀ + interlacingWronskian u₀ vt +
        interlacingWronskian u₀ v₀).degree ≤ (M + N - 2 : ℕ) := by
      refine le_trans (degree_add_le _ _) (max_le (le_trans (degree_add_le _ _) (max_le ?_ ?_)) ?_)
      · exact (degree_interlacingWronskian_le hut_deg hv₀_deg (by omega)).trans
          (by norm_cast; omega)
      · exact (degree_interlacingWronskian_le hu₀_deg hvt_deg (by omega)).trans
          (by norm_cast; omega)
      · rcases eq_or_ne (M + N) 2 with h2 | hgt
        · have hM1 : M = 1 := by omega
          have hN1 : N = 1 := by omega
          subst hM1; subst hN1
          have hu₀_c : u₀ = C (u₀.coeff 0) := eq_C_of_degree_le_zero hu₀_deg
          have hv₀_c : v₀ = C (v₀.coeff 0) := eq_C_of_degree_le_zero hv₀_deg
          rw [hu₀_c, hv₀_c]
          simp only [interlacingWronskian_def, derivative_C, zero_mul, mul_zero, sub_self,
            degree_zero, bot_le]
        · exact (degree_interlacingWronskian_le hu₀_deg hv₀_deg (by omega)).trans
            (by norm_cast; omega)
    have hw_eq : interlacingWronskian u v =
        C (((M : R) - (N : R)) * u.coeff M * v.coeff N) * X ^ (M + N - 1) +
          (interlacingWronskian ut v₀ + interlacingWronskian u₀ vt +
            interlacingWronskian u₀ v₀) := by
      conv_lhs => rw [hu_eq, hv_eq]
      rw [interlacingWronskian_add_left, interlacingWronskian_add_right,
        interlacingWronskian_add_right]
      have hmain : interlacingWronskian ut vt =
          C (((M : R) - (N : R)) * u.coeff M * v.coeff N) * X ^ (M + N - 1) := by
        dsimp [ut, vt]
        rw [interlacingWronskian_C_mul_left, interlacingWronskian_C_mul_right,
          interlacingWronskian_X_pow_X_pow]
        have hmn0 : ¬(M = 0 ∧ N = 0) := by omega
        simp only [hmn0, ↓reduceIte, C_sub, C_mul]
        ring
      rw [hmain]; ring
    have hrem_c : ∀ k, M + N - 1 ≤ k →
        (interlacingWronskian ut v₀ + interlacingWronskian u₀ vt +
          interlacingWronskian u₀ v₀).coeff k = 0 := fun k hk ↦
      coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt hrem (by exact_mod_cast (by omega : M + N - 2 < k)))
    rw [hw_eq]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [coeff_add, coeff_C_mul_X_pow, hrem_c k hk.le, add_zero]
      simp [show k ≠ M + N - 1 by omega]
    · rw [coeff_add, coeff_C_mul_X_pow, hrem_c _ le_rfl, add_zero]
      simp

private lemma coeff_interlacingWronskian_two_term {R : Type*} [CommRing R]
    {u v : R[X]} {M : ℕ} (hM : 2 ≤ M) (hu : u.natDegree ≤ M) (hv : v.natDegree ≤ M) :
    (∀ k, 2 * M - 2 < k → (interlacingWronskian u v).coeff k = 0) ∧
      (interlacingWronskian u v).coeff (2 * M - 2) =
        u.coeff M * v.coeff (M - 1) - u.coeff (M - 1) * v.coeff M := by
  obtain ⟨u₀, hu₀_deg, hu_eq⟩ := two_term_decomp hM hu
  obtain ⟨v₀, hv₀_deg, hv_eq⟩ := two_term_decomp hM hv
  set u_top := C (u.coeff M) * X ^ M + C (u.coeff (M - 1)) * X ^ (M - 1)
  set v_top := C (v.coeff M) * X ^ M + C (v.coeff (M - 1)) * X ^ (M - 1)
  have hu_top_deg : u_top.degree ≤ M := le_trans (degree_add_le _ _)
    (max_le (degree_C_mul_X_pow_le _ _)
      ((degree_C_mul_X_pow_le _ _).trans (by norm_cast; omega)))
  have hv_top_deg : v_top.degree ≤ M := le_trans (degree_add_le _ _)
    (max_le (degree_C_mul_X_pow_le _ _)
      ((degree_C_mul_X_pow_le _ _).trans (by norm_cast; omega)))
  have htop : interlacingWronskian u_top v_top =
      C (u.coeff M * v.coeff (M - 1) - u.coeff (M - 1) * v.coeff M) * X ^ (2 * M - 2) := by
    dsimp [u_top, v_top]
    simp only [interlacingWronskian_add_left, interlacingWronskian_add_right,
      interlacingWronskian_C_mul_left, interlacingWronskian_C_mul_right,
      interlacingWronskian_self, interlacingWronskian_X_pow_X_pow]
    have hne1 : ¬(M = 0 ∧ M - 1 = 0) := by omega
    have hne2 : ¬(M - 1 = 0 ∧ M = 0) := by omega
    simp only [hne1, hne2, ↓reduceIte]
    have hexp1 : M + (M - 1) - 1 = 2 * M - 2 := by omega
    have hexp2 : (M - 1) + M - 1 = 2 * M - 2 := by omega
    have hcastM : (M : R) = ((M - 1 : ℕ) : R) + 1 := by
      have hnat : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hnat]
      push_cast; rfl
    have hdiff1 : ((M : R) - ((M - 1 : ℕ) : R)) = 1 := by rw [hcastM]; ring
    have hdiff2 : (((M - 1 : ℕ) : R) - (M : R)) = -1 := by rw [hcastM]; ring
    rw [hexp1, hexp2, hdiff1, hdiff2, C_1, C_neg, C_1, C_sub, C_mul, C_mul]
    ring
  have hrem_deg :
      (interlacingWronskian u_top v₀ + interlacingWronskian u₀ v_top +
        interlacingWronskian u₀ v₀).degree ≤ (2 * M - 3 : ℕ) := by
    refine le_trans (degree_add_le _ _) (max_le (le_trans (degree_add_le _ _) (max_le ?_ ?_)) ?_)
    · exact (degree_interlacingWronskian_le hu_top_deg hv₀_deg (by omega)).trans
        (by norm_cast; omega)
    · exact (degree_interlacingWronskian_le hu₀_deg hv_top_deg (by omega)).trans
        (by norm_cast; omega)
    · rcases eq_or_ne M 2 with rfl | hM3
      · have hu₀_c : u₀ = C (u₀.coeff 0) := eq_C_of_degree_le_zero hu₀_deg
        have hv₀_c : v₀ = C (v₀.coeff 0) := eq_C_of_degree_le_zero hv₀_deg
        rw [hu₀_c, hv₀_c]
        simp only [interlacingWronskian_def, derivative_C, zero_mul, mul_zero, sub_self,
          degree_zero, bot_le]
      · exact (degree_interlacingWronskian_le hu₀_deg hv₀_deg (by omega)).trans
          (by norm_cast; omega)
  have hw_eq : interlacingWronskian u v =
      C (u.coeff M * v.coeff (M - 1) - u.coeff (M - 1) * v.coeff M) * X ^ (2 * M - 2) +
        (interlacingWronskian u_top v₀ + interlacingWronskian u₀ v_top +
          interlacingWronskian u₀ v₀) := by
    conv_lhs => rw [hu_eq, hv_eq]
    have hsplit : interlacingWronskian (u_top + u₀) (v_top + v₀) =
        interlacingWronskian u_top v_top + interlacingWronskian u_top v₀ +
          interlacingWronskian u₀ v_top + interlacingWronskian u₀ v₀ := by
      simp only [interlacingWronskian_add_left, interlacingWronskian_add_right]
      ring
    rw [hsplit, htop]
    ring
  have hrem_coeff : ∀ k, 2 * M - 2 ≤ k →
      (interlacingWronskian u_top v₀ + interlacingWronskian u₀ v_top +
        interlacingWronskian u₀ v₀).coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hrem_deg (by exact_mod_cast (by omega : 2 * M - 3 < k)))
  rw [hw_eq]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [coeff_add, coeff_C_mul_X_pow, hrem_coeff k hk.le, add_zero]
    simp [show k ≠ 2 * M - 2 by omega]
  · rw [coeff_add, coeff_C_mul_X_pow, hrem_coeff _ le_rfl, add_zero]
    simp

private lemma coeff_list_prod_X_sub_C {R : Type*} [CommRing R] [IsDomain R] (l : List R) :
    (1 ≤ l.length → ((l.map fun r ↦ X - C r).prod).coeff (l.length - 1) = -l.sum) ∧
      (2 ≤ l.length →
        2 * ((l.map fun r ↦ X - C r).prod).coeff (l.length - 2) =
          l.sum ^ 2 - (l.map fun r ↦ r ^ 2).sum) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    set Q := (t.map fun r ↦ X - C r).prod
    have hQ_eq : Q = ((t : Multiset R).map fun r ↦ X - C r).prod := by simp [Q]
    have hQ_monic : Q.Monic := by
      rw [hQ_eq]
      exact monic_multiset_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r
    have hQ_deg : Q.natDegree = t.length := by
      rw [hQ_eq, natDegree_multiset_prod_X_sub_C_eq_card]
      simp
    have hQ_lead : Q.coeff t.length = 1 := hQ_deg ▸ hQ_monic.leadingCoeff
    have hmul : ((a :: t).map fun r ↦ X - C r).prod = (X - C a) * Q := by simp [Q]
    constructor
    · intro _
      rcases t with _ | ⟨b, u⟩
      · simp
      · have hlen_bu : (b :: u).length = u.length + 1 := rfl
        have ih1 := ih.1 (by simp)
        rw [hlen_bu, Nat.add_sub_cancel] at ih1
        rw [List.length_cons, Nat.add_sub_cancel, hmul, sub_mul, coeff_sub, coeff_C_mul,
          hQ_lead, hlen_bu, coeff_X_mul, ih1]
        simp only [List.sum_cons]
        ring
    · intro hlen
      have ht1 : 1 ≤ t.length := by simpa using hlen
      rcases eq_or_lt_of_le ht1 with ht_eq | ht_gt
      · rcases t with _ | ⟨b, _ | ⟨c, u⟩⟩
        · simp at ht_eq
        · rw [hmul]
          dsimp [Q]
          rw [List.map_singleton, List.prod_singleton, coeff_zero_eq_eval_zero, eval_mul]
          simp only [eval_sub, eval_X, eval_C]
          have hmap : (List.map (fun r : R ↦ r ^ 2) [a, b]).sum = a ^ 2 + b ^ 2 := by simp
          rw [hmap]
          ring
        · simp at ht_eq
      · have hidx1 : (a :: t).length - 2 = (t.length - 2) + 1 := by
          rw [List.length_cons]; omega
        have hidx2 : (a :: t).length - 2 = t.length - 1 := by
          rw [List.length_cons]; omega
        have hexp : ((X - C a) * Q).coeff ((a :: t).length - 2) =
            Q.coeff (t.length - 2) - a * Q.coeff (t.length - 1) := by
          rw [sub_mul, coeff_sub]
          conv_lhs => lhs; rw [hidx1, coeff_X_mul]
          conv_lhs => rhs; rw [hidx2, coeff_C_mul]
        have ih1 := ih.1 ht1
        have ih2 := ih.2 ht_gt
        rw [hmul, hexp, mul_sub, ih2, ih1, List.sum_cons, List.map_cons, List.sum_cons]
        ring

private lemma coeff_polarDeriv_Wronskian_monic_eq {d : ℕ} (hd : 2 ≤ d) {q : ℝ[X]}
    (hq_monic : q.Monic) (hq_deg : q.natDegree = d) (hq_splits : q.Splits) :
    ((d : ℝ) - 1) * (q.coeff (d - 1)) ^ 2 - 2 * (d : ℝ) * q.coeff (d - 2) =
      (1 / 2 : ℝ) * ∑ i : Fin q.sortedRootsDesc.length,
        ∑ j : Fin q.sortedRootsDesc.length,
          (q.sortedRootsDesc[i.val] - q.sortedRootsDesc[j.val]) ^ 2 := by
  set l := q.sortedRootsDesc
  have hl_len : l.length = d := (length_sortedRootsDesc_of_splits hq_splits).trans hq_deg
  have hq_prod : q = (l.map fun r ↦ X - C r).prod := by
    have h1 := hq_splits.eq_prod_roots
    rw [hq_monic.leadingCoeff, C_1, one_mul, ← coe_sortedRootsDesc] at h1
    simpa [l] using h1
  have hprod := coeff_list_prod_X_sub_C l
  have h1 := hprod.1 (by omega)
  have h2 := hprod.2 (by omega)
  rw [← hq_prod, hl_len] at h1 h2
  have hsum_l : l.sum = ∑ i : Fin l.length, l[i.val] := by
    rw [← List.sum_ofFn, List.ofFn_getElem]
  have hsum_l2 : (l.map fun r ↦ r ^ 2).sum = ∑ i : Fin l.length, l[i.val] ^ 2 := by
    conv_lhs => rw [← List.ofFn_getElem (xs := l), List.map_ofFn]
    simp [Function.comp_def, List.sum_ofFn]
  have hpair : (∑ i : Fin l.length, ∑ j : Fin l.length, (l[i.val] - l[j.val]) ^ 2) =
      2 * (l.length : ℝ) * (∑ i : Fin l.length, l[i.val] ^ 2) -
        2 * (∑ i : Fin l.length, l[i.val]) ^ 2 := by
    have h1_sum : (∑ i : Fin l.length, ∑ j : Fin l.length, (l[i.val] - l[j.val]) ^ 2) =
        ∑ i : Fin l.length,
          ((l.length : ℝ) * l[i.val] ^ 2 - 2 * l[i.val] * (∑ j : Fin l.length, l[j.val]) +
            ∑ j : Fin l.length, l[j.val] ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : ∀ j : Fin l.length,
          (l[i.val] - l[j.val]) ^ 2 = l[i.val] ^ 2 - 2 * l[i.val] * l[j.val] + l[j.val] ^ 2 :=
        fun j ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hmid : (∑ i : Fin l.length, 2 * l[i.val] * ∑ j : Fin l.length, l[j.val]) =
        2 * (∑ i : Fin l.length, l[i.val]) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h1_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hl_len_r : (l.length : ℝ) = (d : ℝ) := by rw [hl_len]
  rw [hl_len_r] at hpair
  rw [hsum_l, hsum_l2] at h2
  have hq2 : q.coeff (d - 2) = ((∑ i : Fin l.length, l[i.val]) ^ 2 -
      ∑ i : Fin l.length, l[i.val] ^ 2) / 2 := by
    linarith [h2]
  rw [h1, hsum_l, hq2, hpair]
  ring

/-- For any real-rooted polynomial `q : ℝ[X]` with `q.natDegree ≤ d`, the interlacing Wronskian
`W[polarDeriv d 0 q, q']` is globally nonnegative on `ℝ`. -/
theorem interlacingWronskian_polarDeriv_derivative_nonneg {d : ℕ} {q : ℝ[X]}
    (hq_deg : q.natDegree ≤ d) (hq_splits : q.Splits) (x : ℝ) :
    0 ≤ (interlacingWronskian (polarDeriv d 0 q) q.derivative).eval x := by
  have hconst := (hasSymmetricInterlacingRoots_polarDeriv_derivative hq_splits
    hq_deg).interlacingWronskian_const_sign
  by_cases hq0 : q = 0
  · subst hq0; rw [interlacingWronskian_def]; simp
  rcases Nat.eq_zero_or_pos q.natDegree with hm0 | hm_pos
  · have hq_c : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hm0
    rw [hq_c]; simp [interlacingWronskian_def]
  rcases lt_or_eq_of_le hq_deg with hm_lt | hm_eq
  · set m := q.natDegree
    have hpd_deg : (polarDeriv d 0 q).natDegree ≤ m :=
      natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [coeff_polarDeriv]
        simp only [mul_zero, zero_mul, add_zero]
        rw [coeff_eq_zero_of_natDegree_lt hk, mul_zero]
    have hpd_coeff : (polarDeriv d 0 q).coeff m = ((d - m : ℕ) : ℝ) * q.leadingCoeff := by
      rw [coeff_polarDeriv]
      simp only [mul_zero, zero_mul, add_zero]
      have hsub : ((d : ℤ) - (m : ℤ) : ℝ) = ((d - m : ℕ) : ℝ) := by
        push_cast [hq_deg]; rfl
      rw [hsub, leadingCoeff]
    have hqd_ne : q.derivative ≠ 0 := by
      intro h0
      have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by push_cast [hm_pos]; ring
      have hcoeff : q.derivative.coeff (m - 1) = (m : ℝ) * q.leadingCoeff := by
        rw [coeff_derivative, show m - 1 + 1 = m by omega, leadingCoeff, hm_cast, mul_comm]
      have hnz : (m : ℝ) * q.leadingCoeff ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne') (leadingCoeff_ne_zero.mpr hq0)
      rw [h0, coeff_zero] at hcoeff
      exact hnz hcoeff.symm
    have hqd_deg : q.derivative.natDegree ≤ m - 1 := by
      have hlt : q.derivative.degree < (m : WithBot ℕ) :=
        (degree_derivative_lt hq0).trans_le (by rw [degree_eq_natDegree hq0])
      have hnat : q.derivative.natDegree < m := by
        rw [degree_eq_natDegree hqd_ne] at hlt; exact_mod_cast hlt
      omega
    have hqd_coeff : q.derivative.coeff (m - 1) = (m : ℝ) * q.leadingCoeff := by
      have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by push_cast [hm_pos]; ring
      rw [coeff_derivative, show m - 1 + 1 = m by omega, leadingCoeff, hm_cast, mul_comm]
    have hw_top := coeff_interlacingWronskian_one_term (M := m) (N := m - 1) (by omega)
      hpd_deg hqd_deg
    have hw_coeff : (interlacingWronskian (polarDeriv d 0 q) q.derivative).coeff (m + (m - 1) - 1) =
        ((d - m : ℕ) : ℝ) * (m : ℝ) * q.leadingCoeff ^ 2 := by
      rw [hw_top.2, hpd_coeff, hqd_coeff]
      have hdiff : ((m : ℝ) - ((m - 1 : ℕ) : ℝ)) = 1 := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => lhs; rw [hm1]
        push_cast; ring
      rw [hdiff, one_mul]; ring
    have hw_pos_c : 0 <
        (interlacingWronskian (polarDeriv d 0 q) q.derivative).coeff (m + (m - 1) - 1) := by
      rw [hw_coeff]
      have hdm : (0 : ℝ) < ((d - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - m)
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hq_sq : 0 < q.leadingCoeff ^ 2 := sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hq0)
      positivity
    have hw_nat :
        (interlacingWronskian (polarDeriv d 0 q) q.derivative).natDegree = m + (m - 1) - 1 :=
      le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hw_top.1)
        (le_natDegree_of_ne_zero hw_pos_c.ne')
    have hw_lc : 0 ≤ (interlacingWronskian (polarDeriv d 0 q) q.derivative).leadingCoeff := by
      rw [leadingCoeff, hw_nat]; exact hw_pos_c.le
    exact nonneg_of_const_sign_of_leadingCoeff_nonneg hconst hw_lc x
  · have hq0_lc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
    let c := q.leadingCoeff
    let q₀ := C c⁻¹ * q
    have hq₀_monic : q₀.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hq0_lc]
    have hq₀_deg : q₀.natDegree = d := by
      rw [natDegree_C_mul (inv_ne_zero hq0_lc), hm_eq]
    have hq₀_splits : q₀.Splits := Splits.mul (Splits.C _) hq_splits
    have hq_eq : q = C c * q₀ := by
      dsimp [q₀]; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hq0_lc, C_1, one_mul]
    have hw_scale : interlacingWronskian (polarDeriv d 0 q) q.derivative =
        C (c ^ 2) * interlacingWronskian (polarDeriv d 0 q₀) q₀.derivative := by
      rw [hq_eq, show polarDeriv d 0 (C c * q₀) = C c * polarDeriv d 0 q₀ by
          simp [polarDeriv_apply]; ring,
        show (C c * q₀).derivative = C c * q₀.derivative by simp,
        interlacingWronskian_C_mul_left, interlacingWronskian_C_mul_right, ← mul_assoc, ← C_mul, sq]
    rw [hw_scale, eval_mul, eval_C]
    refine mul_nonneg (sq_nonneg c) ?_
    have hconst₀ :=
      (hasSymmetricInterlacingRoots_polarDeriv_derivative hq₀_splits
        hq₀_deg.le).interlacingWronskian_const_sign
    have hd2 : 2 ≤ d ∨ d = 1 := by omega
    rcases hd2 with hd2 | rfl
    · have hpd0_deg : (polarDeriv d 0 q₀).natDegree ≤ d - 1 :=
        natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
          rw [coeff_polarDeriv]
          simp only [mul_zero, zero_mul, add_zero]
          rcases eq_or_lt_of_le (by omega : d ≤ k) with rfl | hk_gt
          · simp
          · rw [coeff_eq_zero_of_natDegree_lt (hq₀_deg ▸ hk_gt), mul_zero]
      have hqd0_deg : q₀.derivative.natDegree ≤ d - 1 := by
        have := natDegree_derivative_le q₀
        omega
      rcases eq_or_lt_of_le hd2 with rfl | hd3
      · have hw_c : (interlacingWronskian (polarDeriv 2 0 q₀) q₀.derivative).coeff 0 =
            (q₀.coeff 1) ^ 2 - 4 * q₀.coeff 0 := by
          have hpd_eq : polarDeriv 2 0 q₀ = C (q₀.coeff 1) * X + C (2 * q₀.coeff 0) := by
            ext k
            rw [coeff_polarDeriv]
            simp only [mul_zero, zero_mul, add_zero, coeff_add, coeff_C_mul_X, coeff_C]
            rcases k with _ | _ | _ | k'
            · norm_num
            · norm_num
            · norm_num
            · have hq0_c : q₀.coeff (k' + 3) = 0 :=
                coeff_eq_zero_of_natDegree_lt (by rw [hq₀_deg]; omega)
              rw [hq0_c, mul_zero]; simp
          have hqd_eq : q₀.derivative = C 2 * X + C (q₀.coeff 1) := by
            ext k
            rw [coeff_derivative, coeff_add, coeff_C_mul_X, coeff_C]
            rcases k with _ | _ | k'
            · simp
            · have h2 := hq₀_monic.leadingCoeff
              rw [leadingCoeff, hq₀_deg] at h2
              simp [h2]; norm_num
            · have hq0_c : q₀.coeff (k' + 2 + 1) = 0 :=
                coeff_eq_zero_of_natDegree_lt (by rw [hq₀_deg]; omega)
              rw [hq0_c, zero_mul]; simp
          rw [hpd_eq, hqd_eq]
          simp [interlacingWronskian_def]; ring
        have hw_gt0 : ∀ k, 0 < k →
            (interlacingWronskian (polarDeriv 2 0 q₀) q₀.derivative).coeff k = 0 :=
          fun k hk ↦ by
            have := coeff_interlacingWronskian_one_term (M := 1) (N := 1) (by omega)
              hpd0_deg hqd0_deg
            rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hgt
            · simpa using this.2
            · exact this.1 k (by omega)
        have hpos_diff := coeff_polarDeriv_Wronskian_monic_eq le_rfl hq₀_monic hq₀_deg hq₀_splits
        have hsum_nonneg : 0 ≤ (q₀.coeff 1) ^ 2 - 4 * q₀.coeff 0 := by
          have hsq : (q₀.coeff 1) ^ 2 - 4 * q₀.coeff 0 =
              ((2 : ℕ) - 1 : ℝ) * (q₀.coeff (2 - 1)) ^ 2 -
                2 * ((2 : ℕ) : ℝ) * q₀.coeff (2 - 2) := by
            norm_num
          rw [hsq, hpos_diff]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
            Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        have hw_const : interlacingWronskian (polarDeriv 2 0 q₀) q₀.derivative =
            C ((q₀.coeff 1) ^ 2 - 4 * q₀.coeff 0) := by
          ext k
          rcases k with _ | k'
          · simp only [coeff_C_zero, hw_c]
          · rw [coeff_C_succ, hw_gt0 _ (Nat.succ_pos k')]
        rw [hw_const, eval_C]
        exact hsum_nonneg
      · have hw_two := coeff_interlacingWronskian_two_term (M := d - 1) (by omega) hpd0_deg hqd0_deg
        have hpd_c1 : (polarDeriv d 0 q₀).coeff (d - 1) = q₀.coeff (d - 1) := by
          rw [coeff_polarDeriv]; simp only [mul_zero, zero_mul, add_zero]
          have : ((d : ℤ) - ((d - 1 : ℕ) : ℤ) : ℝ) = 1 := by
            have hd1 : (d : ℤ) = ((d - 1 : ℕ) : ℤ) + 1 := by omega
            rw [hd1]; push_cast; ring
          rw [this, one_mul]
        have hpd_c2 : (polarDeriv d 0 q₀).coeff (d - 2) = 2 * q₀.coeff (d - 2) := by
          rw [coeff_polarDeriv]; simp only [mul_zero, zero_mul, add_zero]
          have : ((d : ℤ) - ((d - 2 : ℕ) : ℤ) : ℝ) = 2 := by
            have hd2' : (d : ℤ) = ((d - 2 : ℕ) : ℤ) + 2 := by omega
            rw [hd2']; push_cast; ring
          rw [this]
        have hqd_c1 : q₀.derivative.coeff (d - 1) = (d : ℝ) := by
          have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by push_cast [show 1 ≤ d by omega]; ring
          rw [coeff_derivative, show d - 1 + 1 = d by omega,
            show q₀.coeff d = q₀.leadingCoeff by rw [leadingCoeff, hq₀_deg],
            hq₀_monic.leadingCoeff, one_mul, hd_cast]
        have hqd_c2 : q₀.derivative.coeff (d - 2) = ((d - 1 : ℕ) : ℝ) * q₀.coeff (d - 1) := by
          have hd_cast : ((d - 2 : ℕ) : ℝ) + 1 = ((d - 1 : ℕ) : ℝ) := by
            have h2d : 2 ≤ d := by omega
            have hd_nat : (d - 2) + 1 = d - 1 := by omega
            exact_mod_cast hd_nat
          rw [coeff_derivative, show d - 2 + 1 = d - 1 by omega, hd_cast, mul_comm]
        have hw_lead_expr :
            (interlacingWronskian (polarDeriv d 0 q₀) q₀.derivative).coeff (2 * (d - 1) - 2) =
              ((d : ℝ) - 1) * (q₀.coeff (d - 1)) ^ 2 - 2 * (d : ℝ) * q₀.coeff (d - 2) := by
          rw [hw_two.2, show d - 1 - 1 = d - 2 by omega, hpd_c1, hpd_c2, hqd_c1, hqd_c2]
          have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            have hd_nat : (d - 1) + 1 = d := by omega
            have hd_r : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd_nat
            linarith
          rw [hd_cast]; ring
        have hpos_diff := coeff_polarDeriv_Wronskian_monic_eq hd2 hq₀_monic hq₀_deg hq₀_splits
        rw [← hw_lead_expr] at hpos_diff
        have hsum_nonneg : 0 ≤
            (interlacingWronskian (polarDeriv d 0 q₀) q₀.derivative).coeff (2 * (d - 1) - 2) := by
          rw [hpos_diff]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
            Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        rcases eq_or_lt_of_le hsum_nonneg with heq0 | hgt0
        · rw [← heq0] at hpos_diff
          have hss_zero : ∑ i : Fin q₀.sortedRootsDesc.length,
              ∑ j : Fin q₀.sortedRootsDesc.length,
                (q₀.sortedRootsDesc[i.val] - q₀.sortedRootsDesc[j.val]) ^ 2 = 0 := by linarith
          have hpair_zero : ∀ i j : Fin q₀.sortedRootsDesc.length,
              q₀.sortedRootsDesc[i.val] = q₀.sortedRootsDesc[j.val] := by
            intro i j
            have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
              Finset.sum_nonneg fun l _ ↦ sq_nonneg _)).mp hss_zero i (Finset.mem_univ i)
            have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg _)).mp hi j
              (Finset.mem_univ j)
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
          have hlen_pos : 0 < q₀.sortedRootsDesc.length := by
            rw [length_sortedRootsDesc_of_splits hq₀_splits, hq₀_deg]; omega
          let i₀ : Fin q₀.sortedRootsDesc.length := ⟨0, hlen_pos⟩
          let r₀ := q₀.sortedRootsDesc[i₀.val]
          have hq₀_pow : q₀ = (X - C r₀) ^ d := by
            have hl_len : q₀.sortedRootsDesc.length = d :=
              (length_sortedRootsDesc_of_splits hq₀_splits).trans hq₀_deg
            have h1 := hq₀_splits.eq_prod_roots
            rw [hq₀_monic.leadingCoeff, C_1, one_mul, ← coe_sortedRootsDesc] at h1
            have hmap : q₀.sortedRootsDesc.map (fun r ↦ X - C r) =
                List.replicate d (X - C r₀) := by
              refine List.ext_getElem (by simp [hl_len]) fun k hk1 hk2 ↦ ?_
              simp only [List.getElem_map, List.getElem_replicate]
              have hk_eq := hpair_zero ⟨k, by simpa using hk1⟩ i₀
              rw [hk_eq]
            rw [h1, Multiset.map_coe, Multiset.prod_coe, hmap, List.prod_replicate]
          have hpd_pow : polarDeriv d 0 q₀ = C (-(d : ℝ) * r₀) * (X - C r₀) ^ (d - 1) := by
            rw [hq₀_pow, polarDeriv_apply, derivative_pow, derivative_sub, derivative_X,
              derivative_C, sub_zero, mul_one]
            have hdn : d = (d - 1) + 1 := by omega
            conv_lhs => lhs; rhs; rw [hdn, pow_succ]
            simp only [C_neg, C_mul, C_0, zero_sub, C_eq_natCast]
            ring
          have hqd_pow : q₀.derivative = C (d : ℝ) * (X - C r₀) ^ (d - 1) := by
            rw [hq₀_pow, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
              mul_one, C_eq_natCast]
          rw [hpd_pow, hqd_pow, interlacingWronskian_C_mul_left, interlacingWronskian_C_mul_right,
            interlacingWronskian_self, mul_zero, mul_zero, eval_zero]
        · have hw_nat : (interlacingWronskian (polarDeriv d 0 q₀) q₀.derivative).natDegree =
              2 * (d - 1) - 2 :=
            le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hw_two.1)
              (le_natDegree_of_ne_zero hgt0.ne')
          have hw_lc :
              0 ≤ (interlacingWronskian (polarDeriv d 0 q₀) q₀.derivative).leadingCoeff := by
            rw [leadingCoeff, hw_nat]; exact hgt0.le
          exact nonneg_of_const_sign_of_leadingCoeff_nonneg hconst₀ hw_lc x
    · have hqd_c : q₀.derivative = 1 := by
        have h1 : q₀ = X + C (q₀.coeff 0) := by
          ext k
          rcases k with _ | _ | k'
          · simp
          · have := hq₀_monic.leadingCoeff; rw [leadingCoeff, hq₀_deg] at this; simp [this]
          · have hq0_c : q₀.coeff (k' + 2) = 0 :=
              coeff_eq_zero_of_natDegree_lt (by rw [hq₀_deg]; omega)
            rw [hq0_c, coeff_add, coeff_X_of_ne_one (by omega), coeff_C_succ, zero_add]
        rw [h1]; simp
      have hpd_c : polarDeriv 1 0 q₀ = C (q₀.coeff 0) := by
        have h1 : q₀ = X + C (q₀.coeff 0) := by
          ext k
          rcases k with _ | _ | k'
          · simp
          · have := hq₀_monic.leadingCoeff; rw [leadingCoeff, hq₀_deg] at this; simp [this]
          · have hq0_c : q₀.coeff (k' + 2) = 0 :=
              coeff_eq_zero_of_natDegree_lt (by rw [hq₀_deg]; omega)
            rw [hq0_c, coeff_add, coeff_X_of_ne_one (by omega), coeff_C_succ, zero_add]
        rw [h1]; simp [polarDeriv_apply]
      rw [hpd_c, hqd_c]; simp [interlacingWronskian_def]

/-- Finite free additive convolution with a real-rooted polynomial `p ∈ degreeLE ℝ d` preserves
symmetric root interlacing. -/
theorem hasSymmetricInterlacingRoots_finiteFreeAddConv {d : ℕ} {f g p : ℝ[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (hp : p.natDegree ≤ d) (hps : p.Splits)
    (hfg : HasSymmetricInterlacingRoots f g) :
    HasSymmetricInterlacingRoots (finiteFreeAddConv d f p) (finiteFreeAddConv d g p) := by
  rw [hasSymmetricInterlacingRoots_iff_splits_linearCombination]
  intro a b
  rw [isRealHyperbolic_iff_splits]
  have hlin : C a * finiteFreeAddConv d f p + C b * finiteFreeAddConv d g p =
      finiteFreeAddConv d (C a * f + C b * g) p := by
    rw [finiteFreeAddConv_add_left, finiteFreeAddConv_C_mul_left, finiteFreeAddConv_C_mul_left]
  rw [hlin]
  have hcomb_deg : (C a * f + C b * g).natDegree ≤ d :=
    natDegree_add_le_of_degree_le
      (natDegree_C_mul_le a f |>.trans hf) (natDegree_C_mul_le b g |>.trans hg)
  have hcomb_splits : (C a * f + C b * g).Splits :=
    isRealHyperbolic_iff_splits.mp (hfg.splits_linearCombination a b)
  exact splits_finiteFreeAddConv_degreeLE hcomb_deg hcomb_splits hp hps

private lemma degree_iterate_derivative_le {R : Type*} [CommRing R] (k : ℕ) (w : R[X]) :
    (Polynomial.derivative^[k] w).degree ≤ w.degree := by
  induction k with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact degree_derivative_le.trans ih

private lemma coeff_finiteFreeAddConv_monic_top {d : ℕ} {u p : ℝ[X]} (hu : u.natDegree ≤ d)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = d) :
    (finiteFreeAddConv d u p).natDegree = u.natDegree ∧
      (finiteFreeAddConv d u p).leadingCoeff = u.leadingCoeff ∧
      (1 ≤ u.natDegree →
        (finiteFreeAddConv d u p).coeff (u.natDegree - 1) =
          u.coeff (u.natDegree - 1) +
            (-signedCoeff d p 1 / (d : ℝ)) * (u.natDegree : ℝ) * u.leadingCoeff) := by
  rw [finiteFreeAddConv_eq_sum_iterate_derivative hu p]
  have h0_coeff : (-1 : ℝ) ^ 0 / ((0 : ℕ)! : ℝ) * (signedCoeff d p 0 / (d.choose 0 : ℝ)) = 1 := by
    simp [signedCoeff_zero_of_monic hp_monic hp_deg]
  have hsum_split :
      (∑ k ∈ range (d + 1),
          C ((-1 : ℝ) ^ k / (k ! : ℝ) * (signedCoeff d p k / (d.choose k : ℝ))) *
            (Polynomial.derivative^[k] u)) =
        u + ∑ k ∈ (range (d + 1)).erase 0,
          C ((-1 : ℝ) ^ k / (k ! : ℝ) * (signedCoeff d p k / (d.choose k : ℝ))) *
            (Polynomial.derivative^[k] u) := by
    rw [← Finset.add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos d)),
      Function.iterate_zero_apply, h0_coeff, C_1, one_mul]
  rw [hsum_split]
  set R := ∑ k ∈ (range (d + 1)).erase 0,
    C ((-1 : ℝ) ^ k / (k ! : ℝ) * (signedCoeff d p k / (d.choose k : ℝ))) *
      (Polynomial.derivative^[k] u)
  by_cases hu0 : u = 0
  · subst hu0
    have hR0 : R = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have hk0 : ∀ m : ℕ, Polynomial.derivative^[m] (0 : ℝ[X]) = 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_zero]
      simp [hk0]
    simp [hR0]
  have hiter_deg : ∀ k : ℕ, 1 ≤ k →
      (Polynomial.derivative^[k] u).degree < u.degree := fun k hk ↦ by
    rcases k with _ | k'
    · omega
    · rw [Function.iterate_succ_apply]
      exact lt_of_le_of_lt (degree_iterate_derivative_le k' u.derivative) (degree_derivative_lt hu0)
  have hR_deg : R.degree < u.degree := by
    rcases eq_or_ne R 0 with hR0 | hR0
    · rw [hR0, degree_zero]; exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hu0)
    · refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff
        (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hu0))).mpr fun k hk ↦ ?_)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      exact lt_of_le_of_lt ((degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le))
        (hiter_deg k hk1)
  have hnat : (u + R).natDegree = u.natDegree := natDegree_add_eq_left_of_degree_lt hR_deg
  have hlead : (u + R).leadingCoeff = u.leadingCoeff := by
    rw [add_comm u R]; exact leadingCoeff_add_of_degree_lt hR_deg
  refine ⟨hnat, hlead, fun hu1 ↦ ?_⟩
  have hd1 : 1 ≤ d := hu1.trans hu
  have h1_mem : 1 ∈ (range (d + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨Nat.one_ne_zero, mem_range.mpr (by omega)⟩
  have hR_split :
      R = C ((-1 : ℝ) ^ 1 / ((1 : ℕ)! : ℝ) * (signedCoeff d p 1 / (d.choose 1 : ℝ))) *
          u.derivative +
        ∑ k ∈ ((range (d + 1)).erase 0).erase 1,
          C ((-1 : ℝ) ^ k / (k ! : ℝ) * (signedCoeff d p k / (d.choose k : ℝ))) *
            (Polynomial.derivative^[k] u) := by
    dsimp [R]
    rw [← Finset.add_sum_erase _ _ h1_mem]
    simp
  have hud_cast : ((u.natDegree - 1 : ℕ) : ℝ) + 1 = (u.natDegree : ℝ) := by
    push_cast [hu1]; ring
  have hud_ne : u.derivative ≠ 0 := by
    intro h0
    have hcoeff : u.derivative.coeff (u.natDegree - 1) = (u.natDegree : ℝ) * u.leadingCoeff := by
      rw [coeff_derivative, show u.natDegree - 1 + 1 = u.natDegree by omega, leadingCoeff,
        hud_cast, mul_comm]
    rw [h0, coeff_zero] at hcoeff
    have hnz : (u.natDegree : ℝ) * u.leadingCoeff ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hu0)
    exact hnz hcoeff.symm
  have hud_deg : u.derivative.degree ≤ ((u.natDegree - 1 : ℕ) : WithBot ℕ) := by
    have hlt : u.derivative.degree < (u.natDegree : WithBot ℕ) :=
      (degree_derivative_lt hu0).trans_le (by rw [degree_eq_natDegree hu0])
    have hnat' : u.derivative.natDegree < u.natDegree := by
      rw [degree_eq_natDegree hud_ne] at hlt; exact_mod_cast hlt
    rw [degree_eq_natDegree hud_ne]
    exact_mod_cast (by omega : u.derivative.natDegree ≤ u.natDegree - 1)
  have htail_coeff :
      (∑ k ∈ ((range (d + 1)).erase 0).erase 1,
          C ((-1 : ℝ) ^ k / (k ! : ℝ) * (signedCoeff d p k / (d.choose k : ℝ))) *
            (Polynomial.derivative^[k] u)).coeff (u.natDegree - 1) = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ne1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    have hk_ne0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk2 : 2 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hdeg_lt : (Polynomial.derivative^[m + 2] u).degree <
        ((u.natDegree - 1 : ℕ) : WithBot ℕ) := by
      rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one]
      exact lt_of_le_of_lt (degree_iterate_derivative_le m u.derivative.derivative)
        ((degree_derivative_lt hud_ne).trans_le hud_deg)
    have hm_lt : (C ((-1 : ℝ) ^ (m + 2) / ((m + 2)! : ℝ) *
        (signedCoeff d p (m + 2) / (d.choose (m + 2) : ℝ))) *
        (Polynomial.derivative^[m + 2] u)).degree < ((u.natDegree - 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt ((degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le)) hdeg_lt
    exact coeff_eq_zero_of_degree_lt hm_lt
  rw [coeff_add, hR_split, coeff_add, htail_coeff, add_zero, coeff_C_mul, coeff_derivative,
    show u.natDegree - 1 + 1 = u.natDegree by omega, leadingCoeff, hud_cast]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.choose_one_right]
  ring

private lemma equal_sorted_roots_of_sum_eq {f g : ℝ[X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hfs : f.Splits) (hgs : g.Splits) (hdeg : f.natDegree = g.natDegree)
    (hfg : HasSymmetricInterlacingRoots f g)
    (hsum : (f.roots.sort (· ≤ ·)).sum = (g.roots.sort (· ≤ ·)).sum) :
    C g.leadingCoeff * f = C f.leadingCoeff * g := by
  set lf := f.roots.sort (· ≤ ·)
  set lg := g.roots.sort (· ≤ ·)
  have hlen_f : lf.length = f.natDegree := by
    rw [Multiset.length_sort, ← hfs.natDegree_eq_card_roots]
  have hlen_g : lg.length = g.natDegree := by
    rw [Multiset.length_sort, ← hgs.natDegree_eq_card_roots]
  have hlen_eq : lf.length = lg.length := by omega
  rcases hfg with ⟨_, _, h0 | h0 | hlf | hlg⟩
  · exact False.elim (hf0 h0)
  · exact False.elim (hg0 h0)
  · have hle : ∀ i (hi : i < lf.length), lf[i] ≤ lg[i]'(hlen_eq ▸ hi) := fun i hi ↦
      hlf.2.1 i hi (hlen_eq ▸ hi)
    have hsum_f : lf.sum = ∑ i : Fin lf.length, lf[i.val] := by
      rw [← List.sum_ofFn, List.ofFn_getElem]
    have hsum_g : lg.sum = ∑ i : Fin lf.length, lg[i.val]'(hlen_eq ▸ i.isLt) := by
      have hof : lg = List.ofFn (fun i : Fin lf.length ↦ lg[i.val]'(hlen_eq ▸ i.isLt)) :=
        List.ext_getElem (by simp [hlen_eq]) fun k hk1 hk2 ↦ by simp
      conv_lhs => rw [hof, List.sum_ofFn]
    rw [hsum_f, hsum_g] at hsum
    have hdiff_zero : ∑ i : Fin lf.length, (lg[i.val]'(hlen_eq ▸ i.isLt) - lf[i.val]) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    have hall : lf = lg := by
      refine List.ext_getElem hlen_eq fun i hi1 hi2 ↦ ?_
      have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        sub_nonneg.mpr (hle k.val k.isLt))).mp hdiff_zero ⟨i, hi1⟩ (Finset.mem_univ _)
      linarith
    have hfp := hfs.eq_prod_roots
    have hgp := hgs.eq_prod_roots
    rw [show f.roots = (lf : Multiset ℝ) from (Multiset.sort_eq f.roots (· ≤ ·)).symm] at hfp
    rw [show g.roots = (lg : Multiset ℝ) from (Multiset.sort_eq g.roots (· ≤ ·)).symm] at hgp
    conv_lhs => rhs; rw [hfp]
    conv_rhs => rhs; rw [hgp]
    rw [hall]; ring
  · have hle : ∀ i (hi : i < lf.length), lg[i]'(hlen_eq ▸ hi) ≤ lf[i] := fun i hi ↦
      hlg.2.1 i (hlen_eq ▸ hi) hi
    have hsum_f : lf.sum = ∑ i : Fin lf.length, lf[i.val] := by
      rw [← List.sum_ofFn, List.ofFn_getElem]
    have hsum_g : lg.sum = ∑ i : Fin lf.length, lg[i.val]'(hlen_eq ▸ i.isLt) := by
      have hof : lg = List.ofFn (fun i : Fin lf.length ↦ lg[i.val]'(hlen_eq ▸ i.isLt)) :=
        List.ext_getElem (by simp [hlen_eq]) fun k hk1 hk2 ↦ by simp
      conv_lhs => rw [hof, List.sum_ofFn]
    rw [hsum_f, hsum_g] at hsum
    have hdiff_zero : ∑ i : Fin lf.length, (lf[i.val] - lg[i.val]'(hlen_eq ▸ i.isLt)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    have hall : lf = lg := by
      refine List.ext_getElem hlen_eq fun i hi1 hi2 ↦ ?_
      have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        sub_nonneg.mpr (hle k.val k.isLt))).mp hdiff_zero ⟨i, hi1⟩ (Finset.mem_univ _)
      linarith
    have hfp := hfs.eq_prod_roots
    have hgp := hgs.eq_prod_roots
    rw [show f.roots = (lf : Multiset ℝ) from (Multiset.sort_eq f.roots (· ≤ ·)).symm] at hfp
    rw [show g.roots = (lg : Multiset ℝ) from (Multiset.sort_eq g.roots (· ≤ ·)).symm] at hgp
    conv_lhs => rhs; rw [hfp]
    conv_rhs => rhs; rw [hgp]
    rw [hall]; ring

/-- **Preservation of nonnegative Wronskians under convolution**: if `f, g ∈ degreeLE ℝ d` satisfy
`HasSymmetricInterlacingRoots f g` and `0 ≤ W[f, g](x)` for all `x : ℝ`, and `p` is monic of
degree `d` and splits over `ℝ`, then `0 ≤ W[f ⊞_d p, g ⊞_d p](x)` for all `x : ℝ`. -/
theorem interlacingWronskian_finiteFreeAddConv_nonneg {d : ℕ} {f g p : ℝ[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (hp_monic : p.Monic) (hp_deg : p.natDegree = d)
    (hps : p.Splits) (hfg : HasSymmetricInterlacingRoots f g)
    (hw : ∀ x : ℝ, 0 ≤ (interlacingWronskian f g).eval x) (x : ℝ) :
    0 ≤ (interlacingWronskian (finiteFreeAddConv d f p) (finiteFreeAddConv d g p)).eval x := by
  set F := finiteFreeAddConv d f p
  set G := finiteFreeAddConv d g p
  have hFG_sym := hasSymmetricInterlacingRoots_finiteFreeAddConv hf hg hp_deg.le hps hfg
  have hconst := hFG_sym.interlacingWronskian_const_sign
  by_cases hf0 : f = 0
  · subst hf0
    have hF0 : F = 0 := by simp [F, finiteFreeAddConv_def, signedCoeff_def]
    simp [hF0, interlacingWronskian_def]
  by_cases hg0 : g = 0
  · subst hg0
    have hG0 : G = 0 := by simp [G, finiteFreeAddConv_def, signedCoeff_def]
    simp [hG0, interlacingWronskian_def]
  obtain ⟨hF_deg, hF_lc, hF_sub⟩ := coeff_finiteFreeAddConv_monic_top hf hp_monic hp_deg
  obtain ⟨hG_deg, hG_lc, hG_sub⟩ := coeff_finiteFreeAddConv_monic_top hg hp_monic hp_deg
  by_cases hdeg_ne : f.natDegree ≠ g.natDegree
  · have hsum_pos : 1 ≤ f.natDegree + g.natDegree := by omega
    have hw_old := coeff_interlacingWronskian_one_term hsum_pos le_rfl le_rfl (u := f) (v := g)
    have hw_new := coeff_interlacingWronskian_one_term (M := f.natDegree) (N := g.natDegree)
      hsum_pos hF_deg.le hG_deg.le (u := F) (v := G)
    have hne_coeff :
        ((f.natDegree : ℝ) - (g.natDegree : ℝ)) * f.leadingCoeff * g.leadingCoeff ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr hf0))
        (leadingCoeff_ne_zero.mpr hg0)
      intro h0
      have : (f.natDegree : ℝ) = (g.natDegree : ℝ) := sub_eq_zero.mp h0
      exact hdeg_ne (Nat.cast_injective this)
    have hnat_old : (interlacingWronskian f g).natDegree = f.natDegree + g.natDegree - 1 :=
      le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hw_old.1)
        (le_natDegree_of_ne_zero (by rw [hw_old.2]; exact hne_coeff))
    have hnat_new : (interlacingWronskian F G).natDegree = f.natDegree + g.natDegree - 1 :=
      le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hw_new.1)
        (le_natDegree_of_ne_zero (by
          rw [hw_new.2, show F.coeff f.natDegree = F.leadingCoeff by rw [leadingCoeff, hF_deg],
            show G.coeff g.natDegree = G.leadingCoeff by rw [leadingCoeff, hG_deg], hF_lc, hG_lc]
          exact hne_coeff))
    have hlc_eq :
        (interlacingWronskian F G).leadingCoeff = (interlacingWronskian f g).leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hnat_new, hnat_old, hw_new.2, hw_old.2,
        show F.coeff f.natDegree = F.leadingCoeff by rw [leadingCoeff, hF_deg],
        show G.coeff g.natDegree = G.leadingCoeff by rw [leadingCoeff, hG_deg], hF_lc, hG_lc]
      rfl
    have hlc_nonneg : 0 ≤ (interlacingWronskian F G).leadingCoeff := by
      rw [hlc_eq]; exact leadingCoeff_nonneg_of_eval_nonneg hw
    exact nonneg_of_const_sign_of_leadingCoeff_nonneg hconst hlc_nonneg x
  · have hdeg_eq : f.natDegree = g.natDegree := not_ne_iff.mp hdeg_ne
    set m := f.natDegree
    have hgm : g.natDegree = m := hdeg_eq.symm
    rcases Nat.lt_trichotomy m 1 with hm0 | hm1 | hm2
    · have hm_eq0 : m = 0 := by omega
      have hF0 : F = C (F.coeff 0) := eq_C_of_natDegree_le_zero (by rw [hF_deg, hm_eq0])
      have hG0 : G = C (G.coeff 0) := eq_C_of_natDegree_le_zero (by rw [hG_deg, hgm, hm_eq0])
      rw [hF0, hG0]
      simp [interlacingWronskian_def]
    · have hF_eq : F = C (F.coeff 1) * X + C (F.coeff 0) :=
        eq_X_add_C_of_natDegree_le_one (by rw [hF_deg, hm1])
      have hG_eq : G = C (G.coeff 1) * X + C (G.coeff 0) :=
        eq_X_add_C_of_natDegree_le_one (by rw [hG_deg, hgm, hm1])
      have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
        eq_X_add_C_of_natDegree_le_one (by change m ≤ 1; omega)
      have hg_eq : g = C (g.coeff 1) * X + C (g.coeff 0) :=
        eq_X_add_C_of_natDegree_le_one (by rw [hgm, hm1])
      have hwFG : interlacingWronskian F G = C (F.coeff 1 * G.coeff 0 - F.coeff 0 * G.coeff 1) := by
        conv_lhs => rw [hF_eq, hG_eq]
        simp [interlacingWronskian_def]; ring
      have hwfg : interlacingWronskian f g = C (f.coeff 1 * g.coeff 0 - f.coeff 0 * g.coeff 1) := by
        conv_lhs => rw [hf_eq, hg_eq]
        simp [interlacingWronskian_def]; ring
      have hF1 : F.coeff 1 = f.coeff 1 := by
        have h1 : F.coeff m = F.leadingCoeff := by rw [leadingCoeff, hF_deg]
        have h2 : f.coeff m = f.leadingCoeff := rfl
        rw [← hm1, h1, hF_lc, h2]
      have hG1 : G.coeff 1 = g.coeff 1 := by
        have h1 : G.coeff m = G.leadingCoeff := by rw [leadingCoeff, hG_deg, hgm]
        have h2 : g.coeff m = g.leadingCoeff := by rw [leadingCoeff, hgm]
        rw [← hm1, h1, hG_lc, h2]
      have hF0 : F.coeff 0 = f.coeff 0 + (-signedCoeff d p 1 / (d : ℝ)) * f.coeff 1 := by
        have hsub := hF_sub (by omega : 1 ≤ f.natDegree)
        change F.coeff (m - 1) =
          f.coeff (m - 1) + -signedCoeff d p 1 / (d : ℝ) * (m : ℝ) * f.leadingCoeff at hsub
        have hfl : f.leadingCoeff = f.coeff 1 := by rw [leadingCoeff, show f.natDegree = 1 from hm1]
        rw [hm1] at hsub
        simpa [hfl] using hsub
      have hG0 : G.coeff 0 = g.coeff 0 + (-signedCoeff d p 1 / (d : ℝ)) * g.coeff 1 := by
        have hsub := hG_sub (by omega : 1 ≤ g.natDegree)
        rw [hgm, hm1] at hsub
        have hgl : g.leadingCoeff = g.coeff 1 := by
          rw [leadingCoeff, show g.natDegree = 1 from hgm.trans hm1]
        simpa [hgl] using hsub
      have hweq : interlacingWronskian F G = interlacingWronskian f g := by
        rw [hwFG, hwfg, hF1, hG1, hF0, hG0]
        congr 1; ring
      rw [hweq]; exact hw x
    · have hm2' : 2 ≤ m := by omega
      have hw_old := coeff_interlacingWronskian_two_term hm2' le_rfl hgm.le (u := f) (v := g)
      have hw_new := coeff_interlacingWronskian_two_term hm2' hF_deg.le (hG_deg.trans hgm |>.le)
        (u := F) (v := G)
      have htop_eq : (interlacingWronskian F G).coeff (2 * m - 2) =
          (interlacingWronskian f g).coeff (2 * m - 2) := by
        rw [hw_new.2, hw_old.2]
        have hF_m : F.coeff m = f.coeff m := by
          have h1 : F.coeff m = F.leadingCoeff := by rw [leadingCoeff, hF_deg]
          have h2 : f.coeff m = f.leadingCoeff := rfl
          rw [h1, hF_lc, h2]
        have hG_m : G.coeff m = g.coeff m := by
          have h1 : G.coeff m = G.leadingCoeff := by rw [leadingCoeff, hG_deg, hgm]
          have h2 : g.coeff m = g.leadingCoeff := by rw [leadingCoeff, hgm]
          rw [h1, hG_lc, h2]
        have hF_m1 := hF_sub (by omega)
        have hG_m1 := hG_sub (by omega)
        rw [hgm] at hG_m1
        rw [hF_m, hG_m, hF_m1, hG_m1]
        have hflc : f.leadingCoeff = f.coeff m := by rw [leadingCoeff]
        have hglc : g.leadingCoeff = g.coeff m := by rw [leadingCoeff, hgm]
        rw [hflc, hglc]; ring
      by_cases htop0 : (interlacingWronskian f g).coeff (2 * m - 2) = 0
      · have hfs : f.Splits := isRealHyperbolic_iff_splits.mp hfg.1
        have hgs : g.Splits := isRealHyperbolic_iff_splits.mp hfg.2.1
        have hf_c1 : f.coeff (m - 1) = -f.leadingCoeff * (f.roots.sort (· ≤ ·)).sum := by
          have hfp := hfs.eq_prod_roots
          rw [show f.roots = (f.roots.sort (· ≤ ·) : Multiset ℝ) from
            (Multiset.sort_eq f.roots (· ≤ ·)).symm] at hfp
          have hlen : (f.roots.sort (· ≤ ·)).length = m := by
            rw [Multiset.length_sort, ← hfs.natDegree_eq_card_roots]
          have hc := (coeff_list_prod_X_sub_C (f.roots.sort (· ≤ ·))).1 (by omega)
          rw [hlen] at hc
          conv_lhs => rw [hfp, Multiset.map_coe, Multiset.prod_coe, coeff_C_mul, hc]
          ring
        have hg_c1 : g.coeff (m - 1) = -g.leadingCoeff * (g.roots.sort (· ≤ ·)).sum := by
          have hgp := hgs.eq_prod_roots
          rw [show g.roots = (g.roots.sort (· ≤ ·) : Multiset ℝ) from
            (Multiset.sort_eq g.roots (· ≤ ·)).symm] at hgp
          have hlen : (g.roots.sort (· ≤ ·)).length = m := by
            rw [Multiset.length_sort, ← hgs.natDegree_eq_card_roots, hgm]
          have hc := (coeff_list_prod_X_sub_C (g.roots.sort (· ≤ ·))).1 (by omega)
          rw [hlen] at hc
          conv_lhs => rw [hgp, Multiset.map_coe, Multiset.prod_coe, coeff_C_mul, hc]
          ring
        rw [hw_old.2] at htop0
        have hfl : f.coeff m = f.leadingCoeff := rfl
        have hgl : g.coeff m = g.leadingCoeff := by rw [leadingCoeff, hgm]
        rw [hfl, hgl, hf_c1, hg_c1] at htop0
        have hsum_eq : (f.roots.sort (· ≤ ·)).sum = (g.roots.sort (· ≤ ·)).sum := by
          have hmul : f.leadingCoeff * g.leadingCoeff *
              ((f.roots.sort (· ≤ ·)).sum - (g.roots.sort (· ≤ ·)).sum) = 0 := by
            linarith
          rcases mul_eq_zero.mp hmul with hfg_zero | hsub_zero
          · exact False.elim (mul_ne_zero (leadingCoeff_ne_zero.mpr hf0)
              (leadingCoeff_ne_zero.mpr hg0) hfg_zero)
          · exact sub_eq_zero.mp hsub_zero
        have hprop := equal_sorted_roots_of_sum_eq hf0 hg0 hfs hgs hdeg_eq hfg hsum_eq
        have hProp_conv : C g.leadingCoeff * F = C f.leadingCoeff * G := by
          dsimp [F, G]
          rw [← finiteFreeAddConv_C_mul_left, ← finiteFreeAddConv_C_mul_left, hprop]
        have hw_zero : C (g.leadingCoeff * f.leadingCoeff) * interlacingWronskian F G = 0 := by
          calc
            C (g.leadingCoeff * f.leadingCoeff) * interlacingWronskian F G
                = interlacingWronskian (C g.leadingCoeff * F) (C f.leadingCoeff * G) := by
                  rw [interlacingWronskian_C_mul_left, interlacingWronskian_C_mul_right, C_mul]
                  ring
            _ = interlacingWronskian (C g.leadingCoeff * F) (C g.leadingCoeff * F) := by
                  rw [hProp_conv]
            _ = 0 := interlacingWronskian_self _
        have hgf_ne : C (g.leadingCoeff * f.leadingCoeff) ≠ 0 :=
          C_ne_zero.mpr (mul_ne_zero (leadingCoeff_ne_zero.mpr hg0) (leadingCoeff_ne_zero.mpr hf0))
        rcases mul_eq_zero.mp hw_zero with h0 | hwFG0
        · exact False.elim (hgf_ne h0)
        · simp [hwFG0]
      · have hnat_old : (interlacingWronskian f g).natDegree = 2 * m - 2 :=
          le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hw_old.1) (le_natDegree_of_ne_zero htop0)
        have hnat_new : (interlacingWronskian F G).natDegree = 2 * m - 2 :=
          le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hw_new.1)
            (le_natDegree_of_ne_zero (htop_eq ▸ htop0))
        have hlc_eq :
            (interlacingWronskian F G).leadingCoeff = (interlacingWronskian f g).leadingCoeff := by
          rw [leadingCoeff, leadingCoeff, hnat_new, hnat_old, htop_eq]
        have hlc_nonneg : 0 ≤ (interlacingWronskian F G).leadingCoeff := by
          rw [hlc_eq]; exact leadingCoeff_nonneg_of_eval_nonneg hw
        exact nonneg_of_const_sign_of_leadingCoeff_nonneg hconst hlc_nonneg x

end WronskianAndConvolution

end Polynomial
