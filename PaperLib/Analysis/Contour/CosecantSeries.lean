module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Contour.SeriesSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Mittag–Leffler Cosecant Partial-Fraction Series and Closed-Form Rational Summations

Building on the half-integer square contour summation theorems of
`PaperLib.Analysis.Contour.SeriesSummation`, this module establishes:

1. **Mittag–Leffler cosecant partial-fraction expansion**: paired absolutely convergent `HasSum` and
   `tsum` representations of $\frac{\pi}{\sin(\pi w)}$ over $\mathbb{N}_+$ for
   $w \in \mathbb{C} \setminus \mathbb{Z}$, symmetric conditional convergence over $[-N, N]$, and
   failure of unconditional summability of $n \mapsto \frac{(-1)^n}{w - n}$ on $\mathbb{Z}$.
2. **Closed-form rational series evaluations**: exact hyperbolic evaluations of
   $\sum_{n \in \mathbb{Z}} \frac{1}{n^2 + a^2} = \frac{\pi \cosh(\pi a)}{a \sinh(\pi a)}$ and
   $\sum_{n \in \mathbb{Z}} \frac{(-1)^n}{n^2 + a^2} = \frac{\pi}{a \sinh(\pi a)}$ for all real
   $a > 0$.

## Main declarations

- `TauCeti.Contour.hasSum_neg_one_pow_mul_one_div_sub_add_one_div_add`,
  `TauCeti.Contour.hasSum_neg_one_pow_mul_two_mul_div_sq_sub_sq`,
  `TauCeti.Contour.pi_div_sin_pi_mul_eq_inv_add_tsum`,
  `TauCeti.Contour.pi_div_sin_pi_mul_eq_inv_add_tsum_two_mul_div_sq_sub_sq`
- `TauCeti.Contour.tendsto_sum_Icc_neg_one_zpow_div_sub_pi_div_sin`,
  `TauCeti.Contour.not_summable_int_neg_one_zpow_div_sub`
- `TauCeti.Contour.hasSum_int_inv_sq_add_sq`, `TauCeti.Contour.tsum_int_inv_sq_add_sq`,
  `TauCeti.Contour.hasSum_int_neg_one_zpow_div_sq_add_sq`,
  `TauCeti.Contour.tsum_int_neg_one_zpow_div_sq_add_sq`
-/

public section

noncomputable section

open Complex Filter Topology Set

namespace TauCeti.Contour

/-! ### Mittag–Leffler cosecant partial-fraction expansion and conditional sharpness -/

private lemma residue_csc_div_id_zero :
    residue (fun z : ℂ ↦ (Real.pi : ℂ) / (z * Complex.sin ((Real.pi : ℂ) * z))) 0 = 0 := by
  let F : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) / (z * Complex.sin ((Real.pi : ℂ) * z))
  have heven : (fun z : ℂ ↦ F (-1 * z)) = F := by
    ext z
    simp only [F, mul_neg, Complex.sin_neg, neg_mul, neg_neg, one_mul]
  have h := residue_comp_const_mul F (-1) 0
  rw [heven, mul_zero, inv_neg, inv_one, neg_one_mul] at h
  linear_combination h / 2

private lemma residue_csc_mul_z_div_zero {w : ℂ} (hw0 : w ≠ 0) :
    residue (fun z : ℂ ↦ ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
      (z * (1 / (w ^ 2 * (z - w))))) 0 = 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin0 : Complex.sin ((Real.pi : ℂ) * 0) = 0 := by simp
  have hda : HasDerivAt (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w))
      ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * 0)) 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csin
  have hderiv0 : deriv (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) 0 = (Real.pi : ℂ) := by
    simpa using hda.deriv
  have hne : deriv (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) 0 ≠ 0 := by
    rw [hderiv0]; exact hpi
  have hd : AnalyticAt ℂ (fun z : ℂ ↦ w ^ 2 * (z - w)) 0 :=
    AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_sub analyticAt_id analyticAt_const)
  have hq : AnalyticAt ℂ (fun z : ℂ ↦ 1 / (w ^ 2 * (z - w))) 0 :=
    AnalyticAt.fun_div analyticAt_const hd
      (mul_ne_zero (pow_ne_zero 2 hw0) (sub_ne_zero.mpr hw0.symm))
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) * (z * (1 / (w ^ 2 * (z - w))))) 0 :=
    AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_mul analyticAt_id hq)
  have hsin_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) 0 :=
    Complex.analyticAt_sin.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
  have hrew : (fun z : ℂ ↦ ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
      (z * (1 / (w ^ 2 * (z - w))))) =
      fun z : ℂ ↦ ((Real.pi : ℂ) * (z * (1 / (w ^ 2 * (z - w))))) /
        Complex.sin ((Real.pi : ℂ) * z) := by
    ext z; ring
  rw [hrew, residue_div_of_zero_deriv_ne_zero (g := fun z ↦ (Real.pi : ℂ) *
      (z * (1 / (w ^ 2 * (z - w))))) hg hsin_an hsin0 hne]
  simp

private lemma residue_csc_div_mul_sub_zero {w : ℂ} (hw0 : w ≠ 0) :
    residue (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) *
      (1 / (z * (z - w)))) 0 = -1 / w ^ 2 := by
  have hsin_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) 0 :=
    Complex.analyticAt_sin.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
  have hK_mero : MeromorphicAt (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) 0 :=
    MeromorphicAt.fun_div analyticAt_const.meromorphicAt hsin_an.meromorphicAt
  have hd : AnalyticAt ℂ (fun z : ℂ ↦ w ^ 2 * (z - w)) 0 :=
    AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_sub analyticAt_id analyticAt_const)
  have hq_ana : AnalyticAt ℂ (fun z : ℂ ↦ 1 / (w ^ 2 * (z - w))) 0 :=
    AnalyticAt.fun_div analyticAt_const hd
      (mul_ne_zero (pow_ne_zero 2 hw0) (sub_ne_zero.mpr hw0.symm))
  have hR_mero : MeromorphicAt (fun z : ℂ ↦ ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
      (z * (1 / (w ^ 2 * (z - w))))) 0 :=
    MeromorphicAt.fun_mul hK_mero
      (MeromorphicAt.fun_mul analyticAt_id.meromorphicAt hq_ana.meromorphicAt)
  have hA_mero : MeromorphicAt (fun z : ℂ ↦ (-w⁻¹) *
      ((Real.pi : ℂ) / (z * Complex.sin ((Real.pi : ℂ) * z)))) 0 :=
    MeromorphicAt.fun_mul analyticAt_const.meromorphicAt
      (MeromorphicAt.fun_div analyticAt_const.meromorphicAt
        (MeromorphicAt.fun_mul analyticAt_id.meromorphicAt hsin_an.meromorphicAt))
  have hB_mero : MeromorphicAt (fun z : ℂ ↦ (-1 / w ^ 2) *
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))) 0 :=
    MeromorphicAt.fun_mul analyticAt_const.meromorphicAt hK_mero
  have heq : (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) *
      (1 / (z * (z - w)))) =ᶠ[𝓝[≠] 0]
      ((fun z ↦ (-w⁻¹) * ((Real.pi : ℂ) / (z * Complex.sin ((Real.pi : ℂ) * z)))) +
        (fun z ↦ (-1 / w ^ 2) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)))) +
      (fun z ↦ ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
        (z * (1 / (w ^ 2 * (z - w))))) := by
    have hw_open : {z : ℂ | z ≠ w} ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw0.symm)
    filter_upwards [self_mem_nhdsWithin, hw_open] with z hz0 hzw
    have hz0' : z ≠ 0 := hz0
    have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
    simp only [Pi.add_apply]
    by_cases hsin : Complex.sin ((Real.pi : ℂ) * z) = 0
    · simp [hsin]
    · field_simp [hz0', hzw', hw0, hsin]
      ring
  have hK0 : residue (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) 0 = 1 := by
    simpa using residue_pi_div_sin_pi_mul_intCast 0
  rw [residue_congr_nhdsNE heq, residue_add (hA_mero.add hB_mero) hR_mero,
    residue_add hA_mero hB_mero, residue_csc_mul_z_div_zero hw0, add_zero,
    residue_const_mul, residue_const_mul, residue_csc_div_id_zero, hK0,
    mul_zero, mul_one, zero_add]

private lemma residue_csc_div_mul_sub_at {w : ℂ} (hw : ∀ n : ℤ, w ≠ (n : ℂ)) :
    residue (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) *
      (1 / (z * (z - w)))) w = (Real.pi : ℂ) / (w * Complex.sin ((Real.pi : ℂ) * w)) := by
  have hw0 : w ≠ 0 := by simpa using hw 0
  have hsinw : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 :=
    sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ ↦ hw n hn.symm)
  have hsin_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) w :=
    Complex.analyticAt_sin.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
  have hg : AnalyticAt ℂ
      (fun z : ℂ ↦ (Real.pi : ℂ) / (z * Complex.sin ((Real.pi : ℂ) * z))) w :=
    AnalyticAt.fun_div analyticAt_const
      (AnalyticAt.fun_mul analyticAt_id hsin_an)
      (mul_ne_zero hw0 hsinw)
  have hh : AnalyticAt ℂ (fun z : ℂ ↦ z - w) w :=
    AnalyticAt.fun_sub analyticAt_id analyticAt_const
  have hd : HasDerivAt (fun z : ℂ ↦ z - w) 1 w := (hasDerivAt_id w).sub_const w
  have hrew : (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) *
      (1 / (z * (z - w)))) =
      fun z : ℂ ↦ ((Real.pi : ℂ) / (z * Complex.sin ((Real.pi : ℂ) * z))) / (z - w) := by
    ext z
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hrew, residue_div_of_zero_deriv_ne_zero hg hh (sub_self w) (hd.deriv ▸ one_ne_zero),
    hd.deriv, div_one]

private lemma sum_Icc_filter_ne_zero_eq_sum_range {E : Type*} [AddCommMonoid E]
    (a : ℤ → E) (N : ℕ) :
    ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0), a n =
      ∑ k ∈ Finset.range N, (a ((k + 1 : ℕ) : ℤ) + a (-((k + 1 : ℕ) : ℤ))) := by
  induction N with
  | zero =>
    have hempty : (Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ)).filter (fun n : ℤ ↦ n ≠ 0) = ∅ := by
      ext n
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.mem_filter,
        Finset.mem_singleton, Finset.notMem_empty, iff_false]
      exact fun ⟨h1, h2⟩ ↦ h2 h1
    simp [hempty]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have heq : (Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)).filter (fun n : ℤ ↦ n ≠ 0) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ))
          ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0))) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ))
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      omega
    have h2 : -((N + 1 : ℕ) : ℤ) ∉
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [heq, Finset.sum_insert h1, Finset.sum_insert h2]
    abel

private lemma tendsto_z_div_mul_sub_cobounded_zero (w : ℂ) :
    Tendsto (fun z : ℂ ↦ z * (1 / (z * (z - w)))) (Bornology.cobounded ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.hasBasis_cobounded_norm.eventually_iff]
  refine ⟨‖w‖ + ε⁻¹ + 1, trivial, fun z hz ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hz
  have hε_pos : 0 < ε⁻¹ := inv_pos.mpr hε
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; linarith [norm_nonneg w]
  have hzw_norm : ε⁻¹ < ‖z - w‖ := by linarith [norm_sub_norm_le z w]
  have hsimp : z * (1 / (z * (z - w))) = (z - w)⁻¹ := by
    field_simp [hz0, norm_pos_iff.mp (hε_pos.trans hzw_norm)]
  rw [dist_zero_right, hsimp, norm_inv]
  exact inv_lt_of_inv_lt₀ hε hzw_norm

/-- **Mittag–Leffler cosecant partial-fraction expansion (`HasSum` over `ℕ+`).** For every
$w \in \mathbb{C} \setminus \mathbb{Z}$, the paired series
$\sum_{n = 1}^\infty (-1)^n \bigl(\frac{1}{w - n} + \frac{1}{w + n}\bigr)$ converges absolutely to
$\frac{\pi}{\sin(\pi w)} - \frac{1}{w}$. -/
theorem hasSum_neg_one_pow_mul_one_div_sub_add_one_div_add {w : ℂ} (hw : ∀ n : ℤ, w ≠ (n : ℂ)) :
    HasSum (fun n : ℕ+ ↦ (-1 : ℂ) ^ (n : ℕ) * (1 / (w - (n : ℂ)) + 1 / (w + (n : ℂ))))
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) - 1 / w) := by
  classical
  have hw0 : w ≠ 0 := by simpa using hw 0
  set S : Finset ℂ := {0, w}
  set g : ℂ → ℂ := fun z ↦ 1 / (z * (z - w))
  have hg_diff : DifferentiableOn ℂ g ((↑S : Set ℂ)ᶜ) := by
    refine DifferentiableOn.div (differentiableOn_const 1)
      (differentiableOn_id.mul (differentiableOn_id.sub (differentiableOn_const w))) ?_
    intro z hz
    simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_compl_iff, mem_insert_iff,
      mem_singleton_iff, not_or] at hz
    exact mul_ne_zero hz.1 (sub_ne_zero.mpr hz.2)
  have hg_mero : ∀ s ∈ S, MeromorphicAt g s := fun s _ ↦
    MeromorphicAt.fun_div analyticAt_const.meromorphicAt
      (MeromorphicAt.fun_mul analyticAt_id.meromorphicAt
        (AnalyticAt.fun_sub analyticAt_id analyticAt_const).meromorphicAt)
  have hlim := tendsto_sum_Icc_neg_one_zpow_sdiff_eq_neg_sum_residue_csc
    hg_diff hg_mero (tendsto_z_div_mul_sub_cobounded_zero w)
  have h0w : (0 : ℂ) ≠ w := hw0.symm
  have hsumS : ∑ s ∈ S, residue
      (fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * g z) s =
      -1 / w ^ 2 + (Real.pi : ℂ) / (w * Complex.sin ((Real.pi : ℂ) * w)) := by
    rw [Finset.sum_pair h0w, residue_csc_div_mul_sub_zero hw0, residue_csc_div_mul_sub_at hw]
  rw [hsumS] at hlim
  have hfilt : ∀ N : ℕ,
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ (n : ℂ) ∉ S) =
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0) := by
    intro N
    refine Finset.filter_congr fun n _ ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Int.cast_eq_zero]
    exact ⟨fun h hn0 ↦ h (Or.inl hn0), fun hn0 h ↦ h.elim hn0 fun hnw ↦ hw n hnw.symm⟩
  simp_rw [hfilt] at hlim
  -- Multiply partial sums by -w to get the paired range sums!
  have hscaled := hlim.const_mul (-w)
  have hrange_eq : ∀ N : ℕ,
      -w * ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0),
        (-1 : ℂ) ^ n * g (n : ℂ) =
      ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ (k + 1) * (1 / (w - ((k + 1 : ℕ) : ℂ)) + 1 / (w + ((k + 1 : ℕ) : ℂ))) := by
    intro N
    rw [sum_Icc_filter_ne_zero_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hsub1 : ((k + 1 : ℕ) : ℂ) - w ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hw (k + 1 : ℕ) (by simpa using h.symm)
    have hsub2 : -((k + 1 : ℕ) : ℂ) - w ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hw (-((k + 1 : ℕ) : ℤ)) (by
        rw [Int.cast_neg, Int.cast_natCast]
        exact h.symm)
    have hsub3 : w - ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hsub1 (by linear_combination -h)
    have hsub4 : w + ((k + 1 : ℕ) : ℂ) ≠ 0 := fun h ↦ hsub2 (by linear_combination -h)
    have hm1 : (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (k + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    simp only [g, zpow_natCast, Int.cast_neg, Int.cast_natCast, hm1]
    field_simp [hk0, hsub1, hsub2, hsub3, hsub4]
    ring
  have hw_ic : w ∈ integerComplement :=
    mem_integerComplement_iff.mpr fun ⟨n, hn⟩ ↦ hw n hn.symm
  have hrhs : -w * -(-1 / w ^ 2 + (Real.pi : ℂ) / (w * Complex.sin ((Real.pi : ℂ) * w))) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) - 1 / w := by
    have hsinw : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := sin_pi_mul_ne_zero hw_ic
    field_simp [hw0, hsinw]
    ring
  rw [hrhs] at hscaled
  simp_rw [hrange_eq] at hscaled
  -- Establish Summable for the paired sequence on ℕ, then conclude HasSum on ℕ+!
  set term : ℕ → ℂ := fun k ↦
    (-1 : ℂ) ^ (k + 1) * (1 / (w - ((k + 1 : ℕ) : ℂ)) + 1 / (w + ((k + 1 : ℕ) : ℂ)))
  have hterm_sum : Summable term := by
    have hcot := summable_cotTerm hw_ic
    refine Summable.of_norm (hcot.norm.congr fun k ↦ ?_)
    simp only [term, cotTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Nat.cast_add, Nat.cast_one]
  exact (hasSum_pnat_iff_hasSum_succ
    (f := fun k : ℕ ↦ (-1 : ℂ) ^ k * (1 / (w - (k : ℂ)) + 1 / (w + (k : ℂ))))).mpr
    ((hterm_sum.hasSum_iff_tendsto_nat).mpr hscaled)

/-- Combined-denominator form of the Mittag–Leffler cosecant expansion (`HasSum` over `ℕ+`): for
$w \in \mathbb{C} \setminus \mathbb{Z}$,
$\sum_{n = 1}^\infty \frac{(-1)^n\,2 w}{w^2 - n^2} = \frac{\pi}{\sin(\pi w)} - \frac{1}{w}$. -/
theorem hasSum_neg_one_pow_mul_two_mul_div_sq_sub_sq {w : ℂ} (hw : ∀ n : ℤ, w ≠ (n : ℂ)) :
    HasSum (fun n : ℕ+ ↦ (-1 : ℂ) ^ (n : ℕ) * (2 * w) / (w ^ 2 - (n : ℂ) ^ 2))
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) - 1 / w) := by
  refine (hasSum_neg_one_pow_mul_one_div_sub_add_one_div_add hw).congr_fun fun n ↦ ?_
  have h1 : w - (n : ℂ) ≠ 0 := sub_ne_zero.mpr (hw (n : ℕ))
  have h2 : w + (n : ℂ) ≠ 0 := by
    intro h
    exact hw (-(n : ℤ)) (by push_cast; linear_combination h)
  have h3 : w ^ 2 - (n : ℂ) ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero h2 h1
  field_simp [h1, h2, h3]
  ring

/-- `tsum` partial-fraction identity for $\frac{\pi}{\sin(\pi w)}$ ($w \notin \mathbb{Z}$):
$\frac{\pi}{\sin(\pi w)} = \frac{1}{w} + \sum_{n = 1}^\infty (-1)^n \bigl(\frac{1}{w - n} +
\frac{1}{w + n}\bigr)$. -/
theorem pi_div_sin_pi_mul_eq_inv_add_tsum {w : ℂ} (hw : ∀ n : ℤ, w ≠ (n : ℂ)) :
    (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) =
      1 / w + ∑' n : ℕ+, (-1 : ℂ) ^ (n : ℕ) * (1 / (w - (n : ℂ)) + 1 / (w + (n : ℂ))) := by
  rw [(hasSum_neg_one_pow_mul_one_div_sub_add_one_div_add hw).tsum_eq]
  ring

/-- Combined-denominator `tsum` identity for $\frac{\pi}{\sin(\pi w)}$ ($w \notin \mathbb{Z}$):
$\frac{\pi}{\sin(\pi w)} = \frac{1}{w} + \sum_{n = 1}^\infty \frac{(-1)^n\,2 w}{w^2 - n^2}$. -/
theorem pi_div_sin_pi_mul_eq_inv_add_tsum_two_mul_div_sq_sub_sq {w : ℂ}
    (hw : ∀ n : ℤ, w ≠ (n : ℂ)) :
    (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) =
      1 / w + ∑' n : ℕ+, (-1 : ℂ) ^ (n : ℕ) * (2 * w) / (w ^ 2 - (n : ℂ) ^ 2) := by
  rw [(hasSum_neg_one_pow_mul_two_mul_div_sq_sub_sq hw).tsum_eq]
  ring

/-- **Symmetric conditional convergence of the ungrouped cosecant partial-fraction series.** For
every $w \in \mathbb{C} \setminus \mathbb{Z}$, the symmetric partial sums
$\sum_{n = -N}^N \frac{(-1)^n}{w - n}$ converge as $N \to \infty$ to $\frac{\pi}{\sin(\pi w)}$. -/
theorem tendsto_sum_Icc_neg_one_zpow_div_sub_pi_div_sin {w : ℂ} (hw : ∀ n : ℤ, w ≠ (n : ℂ)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℂ) ^ n / (w - (n : ℂ)))
      atTop (𝓝 ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w))) := by
  have hp := (hasSum_pnat_iff_hasSum_succ
    (f := fun k : ℕ ↦ (-1 : ℂ) ^ k * (1 / (w - (k : ℂ)) + 1 / (w + (k : ℂ))))).mp
    (hasSum_neg_one_pow_mul_one_div_sub_add_one_div_add hw)
  have hlim := (hp.tendsto_sum_nat).const_add (1 / w)
  have hrhs : 1 / w + ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) - 1 / w) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) := by ring
  rw [hrhs] at hlim
  refine hlim.congr fun N ↦ ?_
  classical
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsplit := Finset.add_sum_erase (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun n : ℤ ↦ (-1 : ℂ) ^ n / (w - (n : ℂ))) h0_mem
  have herase : (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 =
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0) := by
    ext n
    simp [Finset.mem_erase, and_comm]
  rw [← hsplit, herase, sum_Icc_filter_ne_zero_eq_sum_range]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm1 : (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (k + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    simp only [zpow_natCast, Int.cast_neg, Int.cast_natCast, hm1, sub_neg_eq_add]
    ring

/-- **Failure of unconditional summability on `ℤ` for the ungrouped cosecant series.** For every
$w \in \mathbb{C}$, the bilateral family $n \mapsto \frac{(-1)^n}{w - n}$ is not unconditionally
summable on $\mathbb{Z}$, witnessing that symmetric truncation over $\mathcal{Q}_N$ is essential
when $f(z) = O(\|z\|^{-1})$ lacks quadratic decay. -/
theorem not_summable_int_neg_one_zpow_div_sub (w : ℂ) :
    ¬ Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n / (w - (n : ℂ))) := by
  intro h
  have hnat : Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ (n : ℤ) / (w - (n : ℂ))‖) :=
    (h.comp_injective Nat.cast_injective).norm
  set K : ℕ := Nat.ceil ‖w‖ + 1
  have hshift : Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ ((n + K : ℕ) : ℤ) / (w - ((n + K : ℕ) : ℂ))‖) :=
    (summable_nat_add_iff K).mpr hnat
  have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (2 * K : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hshift
    rw [norm_div, zpow_natCast, norm_pow, norm_neg, norm_one, one_pow]
    have hpos : 0 < ‖w - ((n + K : ℕ) : ℂ)‖ := by
      have hwK : ‖w‖ < (K : ℝ) := by
        calc ‖w‖ ≤ Nat.ceil ‖w‖ := Nat.le_ceil ‖w‖
          _ < (Nat.ceil ‖w‖ : ℝ) + 1 := lt_add_one _
          _ = (K : ℝ) := by push_cast [K]; rfl
      have htri := norm_sub_norm_le ((n + K : ℕ) : ℂ) w
      rw [norm_sub_rev, Complex.norm_natCast, Nat.cast_add] at htri
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine one_div_le_one_div_of_le hpos ?_
    calc ‖w - ((n + K : ℕ) : ℂ)‖ ≤ ‖w‖ + ‖((n + K : ℕ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖w‖ + ((n : ℝ) + K) := by rw [Complex.norm_natCast, Nat.cast_add]
      _ ≤ (K : ℝ) + ((n : ℝ) + K) := by
        have : ‖w‖ ≤ K := (Nat.le_ceil ‖w‖).trans (by exact_mod_cast Nat.le_succ _)
        linarith
      _ = (n : ℝ) + (2 * K : ℝ) := by ring
  have hnot := (Real.summable_one_div_nat_add_rpow (2 * K : ℝ) 1).not.mpr (lt_irrefl 1)
  refine hnot (hharm.congr fun n ↦ ?_)
  have hnn : 0 ≤ (n : ℝ) + (2 * K : ℝ) := by positivity
  rw [abs_of_nonneg hnn, Real.rpow_one]

/-! ### Closed-form rational series evaluations -/

private lemma cot_pi_mul_ofReal_mul_I (a : ℝ) :
    Complex.cot ((Real.pi : ℂ) * ((a : ℂ) * I)) =
      -I * ((Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a) : ℝ) : ℂ) := by
  have h1 : (Real.pi : ℂ) * ((a : ℂ) * I) = ((Real.pi * a : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h1, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
    ← ofReal_cosh, ← ofReal_sinh, ofReal_div]
  by_cases hsh : Real.sinh (Real.pi * a) = 0
  · simp [hsh]
  · have hshC : (Real.sinh (Real.pi * a) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsh
    rw [div_mul_eq_div_div, div_I]
    ring

private lemma sin_pi_mul_ofReal_mul_I (a : ℝ) :
    Complex.sin ((Real.pi : ℂ) * ((a : ℂ) * I)) = I * (Real.sinh (Real.pi * a) : ℂ) := by
  have h1 : (Real.pi : ℂ) * ((a : ℂ) * I) = ((Real.pi * a : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h1, Complex.sin_mul_I, ← ofReal_sinh, mul_comm]

private lemma norm_sq_mul_inv_sq_add_sq_eventually_le (a : ℝ) :
    ∃ M : ℝ, ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ‖z ^ 2 * (1 / (z ^ 2 + (a : ℂ) ^ 2))‖ ≤ M := by
  refine ⟨2, ?_⟩
  rw [Filter.hasBasis_cobounded_norm.eventually_iff]
  refine ⟨√2 * |a| + 1, trivial, fun z hz ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hz
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha_nn : 0 ≤ √2 * |a| := by positivity
  have hz_gt : √2 * |a| < ‖z‖ := by linarith
  have hz_sq : 2 * |a| ^ 2 < ‖z‖ ^ 2 := by nlinarith
  have ha_norm : ‖(a : ℂ) ^ 2‖ = |a| ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖z‖ ^ 2 - |a| ^ 2 ≤ ‖z ^ 2 + (a : ℂ) ^ 2‖ := by
    have h := norm_sub_norm_le (z ^ 2) (-(a : ℂ) ^ 2)
    simpa [sub_neg_eq_add, norm_pow, ha_norm] using h
  have hden_pos : 0 < ‖z ^ 2 + (a : ℂ) ^ 2‖ := by linarith [sq_nonneg |a|]
  rw [mul_one_div, norm_div, norm_pow, div_le_iff₀ hden_pos]
  nlinarith

private lemma tendsto_z_div_sq_add_sq_cobounded_zero (a : ℝ) :
    Tendsto (fun z : ℂ ↦ z * (1 / (z ^ 2 + (a : ℂ) ^ 2))) (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨M, hM⟩ := norm_sq_mul_inv_sq_add_sq_eventually_le a
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hM
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.hasBasis_cobounded_norm.eventually_iff]
  set M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by positivity
  refine ⟨max R (M' / ε) + 1, trivial, fun z hz ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hz
  have hMz : M' / ε < ‖z‖ := by linarith [le_max_right R (M' / ε)]
  have hz_pos : 0 < ‖z‖ := (div_pos hM' hε).trans hMz
  have hb : ‖z‖ * ‖z * (1 / (z ^ 2 + (a : ℂ) ^ 2))‖ < M' := by
    have := hR (by linarith [le_max_left R (M' / ε)] : R ≤ ‖z‖)
    rw [← norm_mul, show z * (z * (1 / (z ^ 2 + (a : ℂ) ^ 2))) =
      z ^ 2 * (1 / (z ^ 2 + (a : ℂ) ^ 2)) by ring]
    linarith [le_max_left M 0]
  rw [dist_zero_right]
  exact ((lt_div_iff₀ hz_pos).mpr (by linarith)).trans
    ((div_lt_div_of_pos_left hM' (div_pos hM' hε) hMz).trans_eq (div_div_cancel₀ hM'.ne'))

private lemma sq_add_sq_eq_zero_iff {z : ℂ} {a : ℝ} :
    z ^ 2 + (a : ℂ) ^ 2 = 0 ↔ z = (a : ℂ) * I ∨ z = -((a : ℂ) * I) := by
  have hfac : z ^ 2 + (a : ℂ) ^ 2 = (z - (a : ℂ) * I) * (z + (a : ℂ) * I) := by
    linear_combination (a : ℂ) ^ 2 * I_sq
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma differentiableOn_and_meromorphicAt_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ((a : ℂ) * I) ≠ -((a : ℂ) * I) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ 1 / (z ^ 2 + (a : ℂ) ^ 2))
        ((↑({(a : ℂ) * I, -((a : ℂ) * I)} : Finset ℂ) : Set ℂ)ᶜ) ∧
      (∀ s ∈ ({(a : ℂ) * I, -((a : ℂ) * I)} : Finset ℂ),
        MeromorphicAt (fun z : ℂ ↦ 1 / (z ^ 2 + (a : ℂ) ^ 2)) s) ∧
      (∀ n : ℤ, (n : ℂ) ∉ ({(a : ℂ) * I, -((a : ℂ) * I)} : Finset ℂ)) := by
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact mul_ne_zero two_ne_zero (mul_ne_zero haC I_ne_zero) (by linear_combination h)
  · refine DifferentiableOn.div (differentiableOn_const 1)
      ((differentiableOn_id.pow 2).add (differentiableOn_const _)) fun z hz h0 ↦ ?_
    rcases sq_add_sq_eq_zero_iff.mp h0 with rfl | rfl
    · exact hz (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    · exact hz (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  · exact fun s _ ↦ MeromorphicAt.fun_div analyticAt_const.meromorphicAt
      (MeromorphicAt.add (analyticAt_id.pow 2).meromorphicAt analyticAt_const.meromorphicAt)
  · intro n hn
    have him : ((n : ℂ)).im = 0 := intCast_im n
    rcases Finset.mem_insert.mp hn with h | h
    · rw [h] at him; simp only [mul_I_im, ofReal_re] at him; linarith
    · rw [Finset.mem_singleton.mp h] at him
      simp only [neg_im, mul_I_im, ofReal_re] at him; linarith

private lemma residue_neg_symm_at_neg {G : ℂ → ℂ} {s : ℂ}
    (hodd : (fun z : ℂ ↦ G (-1 * z)) = fun z : ℂ ↦ -G z) :
    residue G (-s) = residue G s := by
  have h := residue_comp_const_mul G (-1) s
  have hs : (-1 : ℂ) * s = -s := by ring
  rw [hodd, hs, inv_neg, inv_one, neg_one_mul] at h
  have hneg : residue (fun z ↦ -G z) s = -residue G s := by
    simpa using residue_const_mul (f := G) (z₀ := s) (-1)
  rw [hneg] at h
  exact neg_injective h.symm

/-- **Closed-form evaluation of $\sum_{n \in \mathbb{Z}} \frac{1}{n^2 + a^2}$ (`HasSum`).** For
every real $a > 0$, the bilateral rational series $\sum_{n \in \mathbb{Z}} \frac{1}{n^2 + a^2}$ has
sum $\frac{\pi \coth(\pi a)}{a} = \frac{\pi \cosh(\pi a)}{a \sinh(\pi a)}$. -/
theorem hasSum_int_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ ↦ (1 : ℝ) / ((n : ℝ) ^ 2 + a ^ 2))
      (Real.pi * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) / a) := by
  classical
  set s₁ : ℂ := (a : ℂ) * I
  set S : Finset ℂ := {s₁, -s₁}
  set f : ℂ → ℂ := fun z ↦ 1 / (z ^ 2 + (a : ℂ) ^ 2)
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  obtain ⟨hs_ne, hf_diff, hf_mero, hS_int⟩ := differentiableOn_and_meromorphicAt_inv_sq_add_sq ha
  have hsumC : Summable (fun n : ℤ ↦ f (n : ℂ)) :=
    summable_int_of_norm_sq_mul_le (norm_sq_mul_inv_sq_add_sq_eventually_le a)
  have htsum := tsum_int_eq_neg_sum_residue_cot hf_diff hf_mero hS_int
    (tendsto_z_div_sq_add_sq_cobounded_zero a) hsumC
  -- Compute the residues at s₁ = a * I and s₂ = -(a * I)
  have hres1 : residue (fun z ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * f z) s₁ =
      -((Real.pi * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) / (2 * a) : ℝ) : ℂ) := by
    have hsin1 : Complex.sin ((Real.pi : ℂ) * s₁) ≠ 0 := by
      rw [sin_pi_mul_ofReal_mul_I]
      exact mul_ne_zero I_ne_zero
        (ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ha)).ne')
    have hcos_an : AnalyticAt ℂ (fun z ↦ Complex.cos ((Real.pi : ℂ) * z)) s₁ :=
      Complex.analyticAt_cos.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
    have hsin_an : AnalyticAt ℂ (fun z ↦ Complex.sin ((Real.pi : ℂ) * z)) s₁ :=
      Complex.analyticAt_sin.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
    have hg : AnalyticAt ℂ (fun z ↦ (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) /
        Complex.sin ((Real.pi : ℂ) * z)) s₁ :=
      AnalyticAt.fun_div (AnalyticAt.fun_mul analyticAt_const hcos_an) hsin_an hsin1
    have hh : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 + (a : ℂ) ^ 2) s₁ :=
      AnalyticAt.add (analyticAt_id.pow 2) analyticAt_const
    have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2 + (a : ℂ) ^ 2) (2 * s₁) s₁ := by
      simpa using (hasDerivAt_pow 2 s₁).add_const ((a : ℂ) ^ 2)
    have hd_ne : deriv (fun z : ℂ ↦ z ^ 2 + (a : ℂ) ^ 2) s₁ ≠ 0 := by
      rw [hd.deriv]
      exact mul_ne_zero two_ne_zero (mul_ne_zero haC I_ne_zero)
    have h0 : s₁ ^ 2 + (a : ℂ) ^ 2 = 0 := sq_add_sq_eq_zero_iff.mpr (Or.inl rfl)
    have hrew : (fun z ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * f z) =
        fun z ↦ ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) /
          Complex.sin ((Real.pi : ℂ) * z)) / (z ^ 2 + (a : ℂ) ^ 2) := by
      ext z
      simp only [f, Complex.cot_eq_cos_div_sin]
      ring
    rw [hrew, residue_div_of_zero_deriv_ne_zero hg hh h0 hd_ne, hd.deriv]
    have hcot : (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s₁) /
        Complex.sin ((Real.pi : ℂ) * s₁) =
        (Real.pi : ℂ) * (-I * ((Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a) : ℝ) : ℂ)) := by
      rw [← cot_pi_mul_ofReal_mul_I a, Complex.cot_eq_cos_div_sin, mul_div_assoc]
    rw [hcot]
    simp only [s₁]
    push_cast
    field_simp [haC, I_ne_zero]
  have hres2 : residue (fun z ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * f z) (-s₁) =
      residue (fun z ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * f z) s₁ :=
    residue_neg_symm_at_neg (by
      ext z; simp only [f, mul_neg, Complex.cot_neg, even_two.neg_pow, one_mul, neg_mul])
  rw [Finset.sum_pair hs_ne, hres2, hres1] at htsum
  have hL : ∑' n : ℤ, f (n : ℂ) =
      ((Real.pi * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) / a : ℝ) : ℂ) := by
    rw [htsum]
    push_cast
    field_simp [haC]
    ring
  exact Complex.hasSum_ofReal.mp ((hL ▸ hsumC.hasSum).congr_fun fun n ↦ by simp [f])

/-- Closed-form `tsum` evaluation of $\sum_{n \in \mathbb{Z}} \frac{1}{n^2 + a^2}$ ($a > 0$). -/
theorem tsum_int_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, (1 : ℝ) / ((n : ℝ) ^ 2 + a ^ 2)) =
      Real.pi * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) / a :=
  (hasSum_int_inv_sq_add_sq ha).tsum_eq

/-- **Closed-form evaluation of $\sum_{n \in \mathbb{Z}} \frac{(-1)^n}{n^2 + a^2}$ (`HasSum`).**
For every real $a > 0$, the alternating bilateral rational series
$\sum_{n \in \mathbb{Z}} \frac{(-1)^n}{n^2 + a^2}$ has sum $\frac{\pi}{a \sinh(\pi a)}$. -/
theorem hasSum_int_neg_one_zpow_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + a ^ 2))
      (Real.pi / (a * Real.sinh (Real.pi * a))) := by
  classical
  set s₁ : ℂ := (a : ℂ) * I
  set S : Finset ℂ := {s₁, -s₁}
  set f : ℂ → ℂ := fun z ↦ 1 / (z ^ 2 + (a : ℂ) ^ 2)
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hsh : Real.sinh (Real.pi * a) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ha)).ne'
  have hshC : (Real.sinh (Real.pi * a) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsh
  obtain ⟨hs_ne, hf_diff, hf_mero, hS_int⟩ := differentiableOn_and_meromorphicAt_inv_sq_add_sq ha
  have hsumC : Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * f (n : ℂ)) :=
    summable_int_neg_one_zpow_mul_of_norm_sq_mul_le (norm_sq_mul_inv_sq_add_sq_eventually_le a)
  have htsum := tsum_int_neg_one_zpow_eq_neg_sum_residue_csc hf_diff hf_mero hS_int
    (tendsto_z_div_sq_add_sq_cobounded_zero a) hsumC
  have hres1 : residue (fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * f z) s₁ =
      -((Real.pi / (2 * a * Real.sinh (Real.pi * a)) : ℝ) : ℂ) := by
    have hsin1 : Complex.sin ((Real.pi : ℂ) * s₁) ≠ 0 := by
      rw [sin_pi_mul_ofReal_mul_I]
      exact mul_ne_zero I_ne_zero hshC
    have hsin_an : AnalyticAt ℂ (fun z ↦ Complex.sin ((Real.pi : ℂ) * z)) s₁ :=
      Complex.analyticAt_sin.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
    have hg : AnalyticAt ℂ (fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) s₁ :=
      AnalyticAt.fun_div analyticAt_const hsin_an hsin1
    have hh : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 + (a : ℂ) ^ 2) s₁ :=
      AnalyticAt.add (analyticAt_id.pow 2) analyticAt_const
    have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2 + (a : ℂ) ^ 2) (2 * s₁) s₁ := by
      simpa using (hasDerivAt_pow 2 s₁).add_const ((a : ℂ) ^ 2)
    have hd_ne : deriv (fun z : ℂ ↦ z ^ 2 + (a : ℂ) ^ 2) s₁ ≠ 0 := by
      rw [hd.deriv]
      exact mul_ne_zero two_ne_zero (mul_ne_zero haC I_ne_zero)
    have h0 : s₁ ^ 2 + (a : ℂ) ^ 2 = 0 := sq_add_sq_eq_zero_iff.mpr (Or.inl rfl)
    have hrew : (fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * f z) =
        fun z ↦ ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) / (z ^ 2 + (a : ℂ) ^ 2) := by
      ext z
      simp only [f]
      ring
    rw [hrew, residue_div_of_zero_deriv_ne_zero hg hh h0 hd_ne, hd.deriv]
    simp only [s₁]
    rw [sin_pi_mul_ofReal_mul_I a, ofReal_div, ofReal_mul, ofReal_mul, ofReal_ofNat]
    rw [div_div, ← div_neg]
    congr 1
    linear_combination (2 * (a : ℂ) * (Real.sinh (Real.pi * a) : ℂ)) * I_sq
  have hres2 : residue (fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * f z) (-s₁) =
      residue (fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * f z) s₁ :=
    residue_neg_symm_at_neg (by
      ext z
      simp only [f, mul_neg, Complex.sin_neg, div_neg, even_two.neg_pow, one_mul, neg_mul])
  rw [Finset.sum_pair hs_ne, hres2, hres1] at htsum
  have hL : ∑' n : ℤ, (-1 : ℂ) ^ n * f (n : ℂ) =
      ((Real.pi / (a * Real.sinh (Real.pi * a)) : ℝ) : ℂ) := by
    rw [htsum]
    push_cast
    field_simp [haC, hshC]
    ring
  exact Complex.hasSum_ofReal.mp ((hL ▸ hsumC.hasSum).congr_fun fun n ↦ by simp [f, div_eq_mul_inv])

/-- Closed-form `tsum` evaluation of $\sum_{n \in \mathbb{Z}} \frac{(-1)^n}{n^2 + a^2}$
($a > 0$). -/
theorem tsum_int_neg_one_zpow_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + a ^ 2)) =
      Real.pi / (a * Real.sinh (Real.pi * a)) :=
  (hasSum_int_neg_one_zpow_div_sq_add_sq ha).tsum_eq

end TauCeti.Contour
