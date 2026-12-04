module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.HelfferSjostrand
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finite-Regularity Helffer–Sjöstrand Representation and Stieltjes Pairings

This module extends the Helffer–Sjöstrand almost-analytic calculus to finite-regularity compactly
supported functions `ContDiff ℝ (q + 1) f` (`q ≥ 1`), proves sharp `O(|y|^q)` derivative-separated
`∂̄` bounds, joint continuity of the finite-regularity extension and its `∂̄`-derivative, upper-half
conjugation symmetry reduction, finite-regularity rectangle and resolvent recovery, Stieltjes
transform pairings for finite and signed Borel measures on `ℝ`, and dual `(C_c^{q+1}(a, b))'`
operator-norm bounds.

## Main declarations

* `Distribution.exists_smooth_plateau_cutoff_finReg`: even smooth vertical cutoff `ψ` on `(-1, 1)`
  with `ψ = 1` on `[-1/2, 1/2]` and globally bounded derivative.
* `Distribution.dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport`,
  `Distribution.dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport_cutoff`: support vanishing of
  `dbarAlmostAnalyticExt f ψ q`.
* `Distribution.dbarAlmostAnalyticExt_conj_y`, `Distribution.norm_dbarAlmostAnalyticExt_le_finReg`:
  conjugation symmetry and `O(|y|^q)` derivative-separated norm bounds for finite-regularity `f`.
* `Distribution.continuous_dbarAlmostAnalyticExt_finReg`,
  `Distribution.continuous_almostAnalyticExt_finReg`: continuity of the finite-regularity
  almost-analytic extension and its `∂̄`-derivative.
* `Distribution.helfferSjostrand_holomorphic_rectangle_finReg`,
  `Distribution.helfferSjostrand_conj_integral`,
  `Distribution.helfferSjostrand_resolvent_eq_finReg`,
  `Distribution.helfferSjostrand_eq_finReg`: finite-regularity rectangle 1D-FTC identity,
  conjugation-symmetric upper-half-plane reduction, and upper-half-plane and full-plane
  Helffer–Sjöstrand resolvent recovery for `C^{q+1}` test functions (`q ≥ 1`).
* `Distribution.stieltjes_pairing_eq_helfferSjostrand`,
  `Distribution.stieltjes_pairing_eq_helfferSjostrand_re`,
  `Distribution.signed_stieltjes_pairing_eq_helfferSjostrand`,
  `Distribution.norm_helfferSjostrand_pairing_le`: Stieltjes pairings for finite and signed
  measures and `(C_c^{q+1}(a, b))'` operator-norm bounds.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open ProbabilityTheory (almostAnalyticExt dbarAlmostAnalyticExt almostAnalyticExt_def
  dbarAlmostAnalyticExt_def)
open scoped BigOperators ComplexConjugate ContDiff NNReal

namespace Distribution

/-! ### Finite-regularity cutoff and almost-analytic bounds -/

section CutoffAndBounds

private lemma deriv_eq_zero_of_eq_one_on_Icc {ψ : ℝ → ℝ} {r : ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hr : 0 < r) (hψ_one : ∀ y ∈ Icc (-r) r, ψ y = 1) {y : ℝ} (hy : y ∈ Icc (-r) r) :
    deriv ψ y = 0 := by
  have hu := uniqueDiffOn_Icc (by linarith : -r < r) y hy
  exact ((hψ.differentiable (by simp) y).hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans
    (((hasDerivWithinAt_const y (Icc (-r) r) (1 : ℝ)).congr (fun t ht ↦ hψ_one t ht)
      (hψ_one y hy)).derivWithin hu)

private lemma eventuallyEq_zero_of_notMem_tsupport {f : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport f) :
    f =ᶠ[𝓝 x] 0 :=
  (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hx)
    fun _ ht ↦ ht).mono fun _ ht ↦ image_eq_zero_of_notMem_tsupport ht

/-- Existence of an even smooth cutoff `ψ : ℝ → ℝ` equal to `1` on `[-1/2, 1/2]`, supported in
`(-1, 1)`, taking values in `[0, 1]`, and with globally bounded derivative. -/
theorem exists_smooth_plateau_cutoff_finReg :
    ∃ (ψ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ ψ ∧ (∀ y, ψ (-y) = ψ y) ∧
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧ (∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1) ∧
      tsupport ψ ⊆ Ioo (-1) 1 ∧ 0 ≤ C ∧ ∀ y, ‖deriv ψ y‖ ≤ C := by
  let d : ℝ := (3 / 4 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2
  have hd : 0 < d := by norm_num [d]
  let ψ : ℝ → ℝ := fun y ↦ Real.smoothTransition (((3 / 4 : ℝ) ^ 2 - y ^ 2) / d)
  have hψ_sm : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const d)
  have hψ_supp : tsupport ψ ⊆ Ioo (-1) 1 := (closure_minimal (fun y hy ↦ by
    by_contra hnot; apply hy; apply Real.smoothTransition.zero_of_nonpos
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    exact div_nonpos_of_nonpos_of_nonneg (by rcases hnot with h | h <;> nlinarith) hd.le)
    (isClosed_Icc (a := -(3 / 4 : ℝ)) (b := 3 / 4))).trans
    fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdsupp : HasCompactSupport (deriv ψ) :=
    HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun y hy ↦ by
      rw [(eventuallyEq_zero_of_notMem_tsupport fun h ↦
        hy ⟨(hψ_supp h).1.le, (hψ_supp h).2.le⟩).deriv_eq]; simp
  obtain ⟨B, hB⟩ := (hψ_sm.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hdsupp.comp_left norm_zero)
  refine ⟨ψ, max B 0, hψ_sm, fun y ↦ by simp [ψ],
    fun y ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun y hy ↦ ?_,
    hψ_supp, le_max_right _ _, fun y ↦ (hB (mem_range_self y)).trans (le_max_left _ _)⟩
  apply Real.smoothTransition.one_of_one_le; rw [le_div_iff₀ hd, one_mul]
  nlinarith [abs_le.mpr hy, abs_nonneg y, sq_abs y,
    show d = (3 / 4 : ℝ) ^ 2 - (1 / 2) ^ 2 from rfl]

/-- If `x ∉ tsupport f`, then `dbarAlmostAnalyticExt f ψ q x y = 0`. -/
theorem dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport {f ψ : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport f) (q : ℕ) (y : ℝ) : dbarAlmostAnalyticExt f ψ q x y = 0 := by
  have hder : ∀ k : ℕ, iteratedDeriv k f x = 0 := fun k ↦ by
    rw [(eventuallyEq_zero_of_notMem_tsupport hx).iteratedDeriv_eq k, iteratedDeriv_const_zero]
  rw [dbarAlmostAnalyticExt_def, hder (q + 1)]; simp [hder]

/-- If `y ∉ tsupport ψ`, then `dbarAlmostAnalyticExt f ψ q x y = 0`. -/
theorem dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport_cutoff {f ψ : ℝ → ℝ} {y : ℝ}
    (hy : y ∉ tsupport ψ) (q : ℕ) (x : ℝ) : dbarAlmostAnalyticExt f ψ q x y = 0 := by
  have hdψy : deriv ψ y = 0 := by rw [(eventuallyEq_zero_of_notMem_tsupport hy).deriv_eq]; simp
  rw [dbarAlmostAnalyticExt_def, image_eq_zero_of_notMem_tsupport hy, hdψy]; simp

/-- Conjugation symmetry of `dbarAlmostAnalyticExt f ψ q x y` under `y ↦ -y` when `ψ` is even and
differentiable. -/
theorem dbarAlmostAnalyticExt_conj_y {f ψ : ℝ → ℝ}
    (hψ_even : ∀ y, ψ (-y) = ψ y) (hψ : Differentiable ℝ ψ) (q : ℕ) (x y : ℝ) :
    dbarAlmostAnalyticExt f ψ q x (-y) = star (dbarAlmostAnalyticExt f ψ q x y) := by
  have hd_neg : deriv ψ (-y) = -deriv ψ y := by
    have h1 := (hψ (-y)).hasDerivAt.comp y (hasDerivAt_id y).neg
    rw [show ψ ∘ Neg.neg = ψ from funext hψ_even] at h1; linarith [h1.deriv]
  rw [dbarAlmostAnalyticExt_def, dbarAlmostAnalyticExt_def, hψ_even y, hd_neg]
  simp only [RCLike.star_def, map_add, map_mul, map_div₀, map_sum, map_pow, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_natCast, Complex.ofReal_neg, neg_mul, mul_neg]

/-- Sharp norm estimate on `dbarAlmostAnalyticExt f ψ q x y` separating `|y| ≤ 1/2` from
`1/2 < |y| < 1` and vanishing outside `(-1, 1)`. -/
theorem norm_dbarAlmostAnalyticExt_le_finReg {f ψ : ℝ → ℝ} {C_ψ : ℝ}
    (hψ_diff : ContDiff ℝ 1 ψ) (hψ_rng : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hψ_one : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1)
    (hψ_supp : tsupport ψ ⊆ Ioo (-1) 1) (hψ_deriv : ∀ y, ‖deriv ψ y‖ ≤ C_ψ)
    (q : ℕ) (x y : ℝ) :
    ‖dbarAlmostAnalyticExt f ψ q x y‖ ≤
      (if |y| ≤ 1 / 2 then |y| ^ q / (Nat.factorial q : ℝ) * ‖iteratedDeriv (q + 1) f x‖
      else if |y| < 1 then
        |y| ^ q / (Nat.factorial q : ℝ) * ‖iteratedDeriv (q + 1) f x‖ +
          C_ψ * ∑ k ∈ Finset.range (q + 1),
            ‖iteratedDeriv k f x‖ * |y| ^ k / (Nat.factorial k : ℝ)
      else 0) := by
  have ht1 : ‖(ψ y : ℂ) * (((iteratedDeriv (q + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ q /
      (Nat.factorial q : ℂ))‖ ≤ |y| ^ q / (Nat.factorial q : ℝ) * ‖iteratedDeriv (q + 1) f x‖ := by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_natCast, Real.norm_eq_abs y, Real.norm_eq_abs (ψ y), abs_of_nonneg (hψ_rng y).1]
    exact (mul_le_mul_of_nonneg_right (hψ_rng y).2 (by positivity)).trans_eq (by ring)
  split_ifs with hy1 hy2
  · rw [dbarAlmostAnalyticExt_def,
      deriv_eq_zero_of_eq_one_on_Icc hψ_diff (by norm_num) hψ_one (abs_le.mp hy1)]
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero] using ht1
  · rw [dbarAlmostAnalyticExt_def]; refine (norm_add_le _ _).trans (add_le_add ht1 ?_)
    rw [mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real]
    have hC := (norm_nonneg _).trans (hψ_deriv y)
    refine (mul_le_mul (hψ_deriv y) (norm_sum_le _ _) (norm_nonneg _) hC).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        simp [norm_pow, Complex.norm_I]) hC)
  · rw [dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport_cutoff
      fun h ↦ hy2 (abs_lt.mpr (hψ_supp h)), norm_zero]

end CutoffAndBounds

/-! ### Finite-regularity Helffer–Sjöstrand recovery, Stieltjes pairing, and dual norm bound -/

section HelfferSjostrandFinReg

private lemma continuous_ofReal_add_mul_I :
    Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop

private lemma dbar_mul_eq_zero_outside {f χ : ℝ → ℝ} (H : ℝ → ℝ → ℂ) {a b : ℝ} {q : ℕ}
    (hf_supp : tsupport f ⊆ Ioo a b) (hχ_supp : tsupport χ ⊆ Ioo (-1) 1)
    {x y : ℝ} (hxy : x ∉ Ioo a b ∨ y ∉ Ioo (-1 : ℝ) 1) :
    dbarAlmostAnalyticExt f χ q x y * H x y = 0 := by
  rcases hxy with hx | hy
  · simp [dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport fun h ↦ hx (hf_supp h)]
  · simp [dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport_cutoff fun h ↦ hy (hχ_supp h)]

private lemma norm_iteratedDeriv_le_of_iteratedFDeriv {u : ℝ → ℝ} {k : ℕ} {δ x : ℝ}
    (hu : ‖iteratedFDeriv ℝ k u x‖ ≤ δ) : ‖iteratedDeriv k u x‖ ≤ δ := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have h := (iteratedFDeriv ℝ k u x).le_opNorm (fun _ : Fin k ↦ (1 : ℝ))
  simp only [Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one] at h; exact h.trans hu

private lemma taylorSum_sub {g f : ℝ → ℝ} {q : ℕ}
    (hg : ContDiff ℝ (q + 1 : ℕ∞) g) (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (x y : ℝ) :
    ∑ k ∈ Finset.range (q + 1), ((iteratedDeriv k (g - f) x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
        (Nat.factorial k : ℂ) =
      ∑ k ∈ Finset.range (q + 1), ((iteratedDeriv k g x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
          (Nat.factorial k : ℂ) -
        ∑ k ∈ Finset.range (q + 1), ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
          (Nat.factorial k : ℂ) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ q + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ q)
  rw [iteratedDeriv_sub (hg.of_le (by exact_mod_cast hle)).contDiffAt
    (hf.of_le (by exact_mod_cast hle)).contDiffAt]; push_cast; ring

private lemma dbarAlmostAnalyticExt_sub {g f χ : ℝ → ℝ} {q : ℕ}
    (hg : ContDiff ℝ (q + 1 : ℕ∞) g) (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (x y : ℝ) :
    dbarAlmostAnalyticExt (g - f) χ q x y =
      dbarAlmostAnalyticExt g χ q x y - dbarAlmostAnalyticExt f χ q x y := by
  simp only [dbarAlmostAnalyticExt_def, add_sub_add_comm]; congr 1
  · rw [← mul_sub, iteratedDeriv_sub hg.contDiffAt hf.contDiffAt]; push_cast; ring
  · rw [← mul_sub, taylorSum_sub hg hf]

private lemma norm_taylorSum_le {u : ℝ → ℝ} {q : ℕ} {δ R x y : ℝ} (hy : |y| ≤ R)
    (hu : ∀ k ≤ q + 1, ‖iteratedFDeriv ℝ k u x‖ ≤ δ) :
    ‖∑ k ∈ Finset.range (q + 1), ((iteratedDeriv k u x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
        (Nat.factorial k : ℂ)‖ ≤
      (∑ k ∈ Finset.range (q + 1), R ^ k / (Nat.factorial k : ℝ)) * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hu 0 (Nat.zero_le _))
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hd := norm_iteratedDeriv_le_of_iteratedFDeriv
    (hu k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ q)))
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_natCast, Real.norm_eq_abs y]
  exact (div_le_div_of_nonneg_right (mul_le_mul hd (pow_le_pow_left₀ (abs_nonneg _) hy k)
    (by positivity) hδ) (by positivity)).trans_eq (by ring)

private lemma norm_dbarAlmostAnalyticExt_le_of_bound {u χ : ℝ → ℝ} {q : ℕ} {Mχ Mdχ δ R x y : ℝ}
    (hMχ : |χ y| ≤ Mχ) (hMdχ : |deriv χ y| ≤ Mdχ) (hMχ_nn : 0 ≤ Mχ) (hMdχ_nn : 0 ≤ Mdχ)
    (hy : |y| ≤ R) (hu : ∀ k ≤ q + 1, ‖iteratedFDeriv ℝ k u x‖ ≤ δ) :
    ‖dbarAlmostAnalyticExt u χ q x y‖ ≤
      (Mχ * R ^ q / (Nat.factorial q : ℝ) +
        Mdχ * ∑ k ∈ Finset.range (q + 1), R ^ k / (Nat.factorial k : ℝ)) * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hu 0 (Nat.zero_le _))
  have hd := norm_iteratedDeriv_le_of_iteratedFDeriv (hu (q + 1) le_rfl)
  have ht1 : ‖(χ y : ℂ) * (((iteratedDeriv (q + 1) u x : ℝ) : ℂ) * ((y : ℂ) * I) ^ q /
      (Nat.factorial q : ℂ))‖ ≤ Mχ * R ^ q / (Nat.factorial q : ℝ) * δ := by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_natCast, Real.norm_eq_abs y, Real.norm_eq_abs (χ y)]
    refine (mul_le_mul hMχ (div_le_div_of_nonneg_right (mul_le_mul hd
      (pow_le_pow_left₀ (abs_nonneg _) hy q) (by positivity) hδ) (by positivity))
      (by positivity) hMχ_nn).trans_eq (by ring)
  have ht2 : ‖I * ((deriv χ y : ℝ) : ℂ) * ∑ k ∈ Finset.range (q + 1),
      ((iteratedDeriv k u x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)‖ ≤
      Mdχ * (∑ k ∈ Finset.range (q + 1), R ^ k / (Nat.factorial k : ℝ)) * δ := by
    rw [mul_assoc I, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_mul hMdχ (norm_taylorSum_le hy hu) (norm_nonneg _) hMdχ_nn).trans_eq (by ring)
  rw [dbarAlmostAnalyticExt_def, add_mul]; exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

private lemma tsupport_eq_empty_of_not_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : tsupport f ⊆ Ioo a b) (hab : ¬ a ≤ b) : tsupport f = ∅ ∧ ∀ x, f x = 0 := by
  have hts : tsupport f = ∅ := eq_empty_of_subset_empty
    (hf.trans (Ioo_eq_empty (by linarith)).subset)
  exact ⟨hts, fun x ↦ image_eq_zero_of_notMem_tsupport (by simp [hts])⟩

private lemma hasCompactSupport_of_tsupport_subset_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf_supp : tsupport f ⊆ Ioo a b) : HasCompactSupport f := by
  by_cases hab : a ≤ b
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hf_supp.trans Ioo_subset_Icc_self)
  · simp [HasCompactSupport, (tsupport_eq_empty_of_not_le hf_supp hab).1]

private lemma mollify_compact_contDiff {f : ℝ → ℝ} {a b : ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b) :
    ∃ (g : ℕ → ℝ → ℝ) (K : Set ℝ), IsCompact K ∧ K ⊆ Ioo a b ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ tsupport (g n) ⊆ K) ∧
      ∀ k : ℕ, k ≤ q + 1 →
        TendstoUniformly (fun n ↦ iteratedFDeriv ℝ k (g n)) (iteratedFDeriv ℝ k f) atTop := by
  obtain ⟨g, K, hK, hKIoo, hg, hlim⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv
      (hasCompactSupport_of_tsupport_subset_Ioo hf_supp) isOpen_Ioo hf_supp
  exact ⟨g, K, hK, hKIoo, hg, fun k hk ↦ hlim k (by exact_mod_cast hk)⟩

private lemma exists_mollify_approx_of_pos {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {q : ℕ}
    (hlim : ∀ k : ℕ, k ≤ q + 1 →
      TendstoUniformly (fun n ↦ iteratedFDeriv ℝ k (g n)) (iteratedFDeriv ℝ k f) atTop)
    {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ∀ k ≤ q + 1, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k (g n) x - iteratedFDeriv ℝ k f x‖ ≤ ε := by
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr fun k : Fin (q + 2) ↦
    Metric.tendstoUniformly_iff.mp (hlim k.1 (Nat.lt_succ_iff.mp k.2)) ε hε).exists
  exact ⟨n, fun k hk x ↦ by
    rw [← dist_eq_norm, dist_comm]; exact (hn ⟨k, Nat.lt_succ_of_le hk⟩ x).le⟩

/-- Joint continuity on `ℝ × ℝ` of `(x, y) ↦ dbarAlmostAnalyticExt f χ q x y` for
`ContDiff ℝ (q + 1) f` and `ContDiff ℝ 1 χ`. -/
theorem continuous_dbarAlmostAnalyticExt_finReg {f χ : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hχ : ContDiff ℝ 1 χ) :
    Continuous (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f χ q p.1 p.2) := by
  have hcf : ∀ k ≤ q + 1, Continuous (iteratedDeriv k f) := fun k hk ↦
    hf.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hχc := hχ.continuous; have hχd := hχ.continuous_deriv le_rfl
  simp_rw [dbarAlmostAnalyticExt_def]
  refine Continuous.add (by have := hcf (q + 1) le_rfl; fun_prop)
    ((continuous_const.mul (Complex.continuous_ofReal.comp (hχd.comp continuous_snd))).mul
      (continuous_finsetSum _ fun k hk ↦ ?_))
  have := hcf k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ q)); fun_prop

/-- Continuity in `x` of `x ↦ almostAnalyticExt f χ q x y₀` for fixed `y₀ : ℝ` when
`ContDiff ℝ (q + 1) f`. -/
theorem continuous_almostAnalyticExt_finReg {f χ : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (y₀ : ℝ) :
    Continuous (fun x : ℝ ↦ almostAnalyticExt f χ q x y₀) := by
  refine continuous_const.mul (continuous_finsetSum _ fun k hk ↦ ?_)
  have := hf.continuous_iteratedDeriv k (by exact_mod_cast
    ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ q))); fun_prop

private lemma intervalIntegrable_outer_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → ℝ → E} {a b y₁ y₂ : ℝ} (hab : a ≤ b) (hy : y₁ ≤ y₂)
    (hφ : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Icc a b ×ˢ Icc y₁ y₂)) :
    IntervalIntegrable (fun y ↦ ∫ x in a..b, φ x y) volume y₁ y₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  have hint := (hφ.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ)))
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint
  simpa only [IntegrableOn, ← intervalIntegral.integral_of_le hab] using hint.integral_prod_right

private lemma eq_of_norm_sub_le_mul_eps {E : Type*} [NormedAddCommGroup E] {C : ℝ}
    {u v : E} (hC : 0 ≤ C) (h : ∀ ε > 0, ‖u - v‖ ≤ C * ε) : u = v := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  calc ‖u - v‖ ≤ C * (δ / (C + 1)) := h _ (div_pos hδ (by linarith))
    _ ≤ (C + 1) * (δ / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 0 + δ := by rw [zero_add, mul_div_cancel₀ _ (by linarith)]

private lemma norm_intervalIntegral_sub_le_of_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ ψ : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hφ : IntervalIntegrable φ volume a b) (hψ : IntervalIntegrable ψ volume a b)
    (hbd : ∀ x ∈ Ioc a b, ‖φ x - ψ x‖ ≤ C) :
    ‖(∫ x in a..b, φ x) - (∫ x in a..b, ψ x)‖ ≤ (b - a) * C := by
  rw [← intervalIntegral.integral_sub hφ hψ]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
    hbd x (by rwa [uIoc_of_le hab] at hx)).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm])

private lemma exists_cutoff_deriv_bounds {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (y₁ y₂ : ℝ) :
    ∃ Mχ Mdχ : ℝ, 0 ≤ Mχ ∧ 0 ≤ Mdχ ∧ ∀ y ∈ Icc y₁ y₂, |χ y| ≤ Mχ ∧ |deriv χ y| ≤ Mdχ := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨Md0, hMd0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hχ.continuous_deriv le_rfl).continuousOn
  exact ⟨max M0 0, max Md0 0, le_max_right _ _, le_max_right _ _, fun y hy ↦
    ⟨(hM0 y hy).trans (le_max_left _ _), (hMd0 y hy).trans (le_max_left _ _)⟩⟩

/-- Finite-regularity rectangle 1D-FTC identity for `ContDiff ℝ (q + 1) f`. -/
theorem helfferSjostrand_holomorphic_rectangle_finReg {f χ : ℝ → ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    {a b y₁ y₂ : ℝ} {q : ℕ} (hab : a ≤ b) (hy : y₁ ≤ y₂)
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b)
    (hχ : ContDiff ℝ ∞ χ) (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hrect : ∀ x ∈ Icc a b, ∀ y ∈ Icc y₁ y₂, (x : ℂ) + (y : ℂ) * I ∈ U) :
    ∫ y in y₁..y₂, ∫ x in a..b,
        dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I) =
      I * ∫ x in a..b,
        (almostAnalyticExt f χ q x y₂ * F ((x : ℂ) + (y₂ : ℂ) * I) -
          almostAnalyticExt f χ q x y₁ * F ((x : ℂ) + (y₁ : ℂ) * I)) := by
  obtain ⟨g, _, _, hKIoo, hg, hlim⟩ := mollify_compact_contDiff hf hf_supp
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Icc a b ×ˢ Icc y₁ y₂) :=
    hF.continuousOn.comp continuous_ofReal_add_mul_I.continuousOn fun p hp ↦ hrect p.1 hp.1 p.2 hp.2
  obtain ⟨MF0, hMF0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
  obtain ⟨Mχ, Mdχ, hMχ_nn, hMdχ_nn, hχ_bd⟩ := exists_cutoff_deriv_bounds (hχ.of_le (by simp)) y₁ y₂
  let MF := max MF0 0; let R_y := max |y₁| |y₂|
  have hy_bd : ∀ y ∈ Icc y₁ y₂, |y| ≤ R_y := fun y hy' ↦ abs_le.mpr
    ⟨by linarith [neg_le_abs y₁, le_max_left |y₁| |y₂|, hy'.1],
     by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|, hy'.2]⟩
  let C_dbar := Mχ * R_y ^ q / (Nat.factorial q : ℝ) +
    Mdχ * ∑ k ∈ Finset.range (q + 1), R_y ^ k / (Nat.factorial k : ℝ)
  let C_a := Mχ * ∑ k ∈ Finset.range (q + 1), R_y ^ k / (Nat.factorial k : ℝ)
  let L : (ℝ → ℝ) → ℂ := fun u ↦
    ∫ y in y₁..y₂, ∫ x in a..b, dbarAlmostAnalyticExt u χ q x y * F ((x : ℂ) + (y : ℂ) * I)
  let R : (ℝ → ℝ) → ℂ := fun u ↦ I * ∫ x in a..b,
    (almostAnalyticExt u χ q x y₂ * F ((x : ℂ) + (y₂ : ℂ) * I) -
      almostAnalyticExt u χ q x y₁ * F ((x : ℂ) + (y₁ : ℂ) * I))
  change L f = R f
  refine eq_of_norm_sub_le_mul_eps
    (C := (y₂ - y₁) * (b - a) * (MF * C_dbar) + 2 * (b - a) * (MF * C_a))
    (by have := sub_nonneg.mpr hab; have := sub_nonneg.mpr hy; positivity) fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_mollify_approx_of_pos hlim hε
  have hg_cd : ContDiff ℝ (q + 1 : ℕ∞) (g n) := (hg n).1.of_le (by simp)
  have hrect_n : L (g n) = R (g n) := ProbabilityTheory.helfferSjostrand_holomorphic_rectangle
    hab hy (hg n).1 hχ (fun h ↦ (hKIoo ((hg n).2 h)).1.ne rfl)
    (fun h ↦ (hKIoo ((hg n).2 h)).2.ne rfl) hU hF hrect q
  have hcont_d : ∀ u, ContDiff ℝ (q + 1 : ℕ∞) u → ContinuousOn (fun p : ℝ × ℝ ↦
      dbarAlmostAnalyticExt u χ q p.1 p.2 * F ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Icc a b ×ˢ Icc y₁ y₂) := fun u hu ↦
    (continuous_dbarAlmostAnalyticExt_finReg hu (hχ.of_le (by simp))).continuousOn.mul hF_cont
  have hcont_a : ∀ u y₀, ContDiff ℝ (q + 1 : ℕ∞) u → y₀ ∈ Icc y₁ y₂ → ContinuousOn (fun x ↦
      almostAnalyticExt u χ q x y₀ * F ((x : ℂ) + (y₀ : ℂ) * I)) (Icc a b) := fun u y₀ hu hy₀ ↦
    (continuous_almostAnalyticExt_finReg hu y₀).continuousOn.mul
      (hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, hy₀⟩)
  have hsub : ∀ k ≤ q + 1, ∀ x, ‖iteratedFDeriv ℝ k (g n - f) x‖ ≤ ε := fun k hk x ↦ by
    rw [iteratedFDeriv_sub (hg_cd.of_le (by exact_mod_cast hk))
      (hf.of_le (by exact_mod_cast hk))]; exact hn k hk x
  have hL_out : ‖L f - L (g n)‖ ≤ (y₂ - y₁) * ((b - a) * (MF * (C_dbar * ε))) :=
    norm_intervalIntegral_sub_le_of_bound hy (intervalIntegrable_outer_of_continuousOn hab hy
      (hcont_d f hf)) (intervalIntegrable_outer_of_continuousOn hab hy (hcont_d (g n) hg_cd))
      fun y hy' ↦ norm_intervalIntegral_sub_le_of_bound hab
        (((hcont_d f hf).comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦
          ⟨hx, Ioc_subset_Icc_self hy'⟩).intervalIntegrable_of_Icc hab)
        (((hcont_d (g n) hg_cd).comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hy'⟩).intervalIntegrable_of_Icc hab) fun x hx ↦ by
        rw [← sub_mul, norm_mul, ← neg_sub, norm_neg, ← dbarAlmostAnalyticExt_sub hg_cd hf]
        exact (mul_le_mul (norm_dbarAlmostAnalyticExt_le_of_bound
          (hχ_bd y (Ioc_subset_Icc_self hy')).1 (hχ_bd y (Ioc_subset_Icc_self hy')).2
          hMχ_nn hMdχ_nn (hy_bd y (Ioc_subset_Icc_self hy')) (fun k hk ↦ hsub k hk x))
          ((hMF0 (x, y) ⟨Ioc_subset_Icc_self hx, Ioc_subset_Icc_self hy'⟩).trans (le_max_left _ _))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hR_y₀ : ∀ y₀ ∈ Icc y₁ y₂, ‖(∫ x in a..b,
        almostAnalyticExt (g n) χ q x y₀ * F ((x : ℂ) + (y₀ : ℂ) * I)) -
      (∫ x in a..b, almostAnalyticExt f χ q x y₀ * F ((x : ℂ) + (y₀ : ℂ) * I))‖ ≤
      (b - a) * (MF * (C_a * ε)) := fun y₀ hy₀ ↦ norm_intervalIntegral_sub_le_of_bound hab
    ((hcont_a (g n) y₀ hg_cd hy₀).intervalIntegrable_of_Icc hab)
    ((hcont_a f y₀ hf hy₀).intervalIntegrable_of_Icc hab) fun x hx ↦ by
      have ha : ‖almostAnalyticExt (g n - f) χ q x y₀‖ ≤ C_a * ε := by
        rw [almostAnalyticExt_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hχ_bd y₀ hy₀).1 (norm_taylorSum_le (hy_bd y₀ hy₀)
          (fun k hk ↦ hsub k hk x)) (norm_nonneg _) hMχ_nn).trans_eq (by dsimp only [C_a]; ring)
      rw [← sub_mul, norm_mul, ← show almostAnalyticExt (g n - f) χ q x y₀ =
        almostAnalyticExt (g n) χ q x y₀ - almostAnalyticExt f χ q x y₀ by
        simp only [almostAnalyticExt_def, ← mul_sub, taylorSum_sub hg_cd hf]]
      exact (mul_le_mul ha ((hMF0 (x, y₀) ⟨Ioc_subset_Icc_self hx, hy₀⟩).trans
        (le_max_left _ _)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hR_out : ‖R (g n) - R f‖ ≤ 2 * (b - a) * (MF * C_a) * ε := by
    have hsp : ∀ u (hu : ContDiff ℝ (q + 1 : ℕ∞) u), R u =
        I * ((∫ x in a..b, almostAnalyticExt u χ q x y₂ * F ((x : ℂ) + (y₂ : ℂ) * I)) -
          ∫ x in a..b, almostAnalyticExt u χ q x y₁ * F ((x : ℂ) + (y₁ : ℂ) * I)) :=
      fun u hu ↦ by simp only [R, intervalIntegral.integral_sub
        ((hcont_a u y₂ hu (right_mem_Icc.mpr hy)).intervalIntegrable_of_Icc hab)
        ((hcont_a u y₁ hu (left_mem_Icc.mpr hy)).intervalIntegrable_of_Icc hab)]
    rw [hsp (g n) hg_cd, hsp f hf, ← mul_sub, norm_mul, Complex.norm_I, one_mul, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by
      linarith [hR_y₀ y₂ (right_mem_Icc.mpr hy), hR_y₀ y₁ (left_mem_Icc.mpr hy)])
  rw [show L f - R f = (L f - L (g n)) + (R (g n) - R f) by rw [← hrect_n]; ring]
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_dbar_mul_le {u χ : ℝ → ℝ} {H : ℂ} {η₀ Mχ Mdχ B_H δ x y : ℝ}
    {q : ℕ} (hη₀ : 0 < η₀) (hq : 1 ≤ q) (hχ : ContDiff ℝ 1 χ)
    (hχ_one : ∀ t ∈ Icc (-(η₀ / 2)) (η₀ / 2), χ t = 1)
    (hMχ_nn : 0 ≤ Mχ) (hMdχ_nn : 0 ≤ Mdχ) (hB_nn : 0 ≤ B_H) (hδ : 0 ≤ δ)
    (hy : y ∈ Ioc 0 η₀) (hχy : |χ y| ≤ Mχ) (hdχy : |deriv χ y| ≤ Mdχ)
    (hH : y * ‖H‖ ≤ B_H) (hu : ∀ k ≤ q + 1, ‖iteratedFDeriv ℝ k u x‖ ≤ δ) :
    ‖dbarAlmostAnalyticExt u χ q x y * H‖ ≤
      max (Mχ * (η₀ / 2) ^ (q - 1) / (Nat.factorial q : ℝ))
        ((Mχ * η₀ ^ q / (Nat.factorial q : ℝ) +
          Mdχ * ∑ k ∈ Finset.range (q + 1), η₀ ^ k / (Nat.factorial k : ℝ)) / (η₀ / 2)) *
        B_H * δ := by
  rw [norm_mul]; have hH_inv : ‖H‖ ≤ B_H / y := by rwa [le_div_iff₀ hy.1, mul_comm]
  by_cases hy2 : y ≤ η₀ / 2
  · have hdbar : ‖dbarAlmostAnalyticExt u χ q x y‖ ≤ Mχ * y ^ q / (Nat.factorial q : ℝ) * δ :=
      (norm_dbarAlmostAnalyticExt_le_of_bound hχy (by rw [deriv_eq_zero_of_eq_one_on_Icc hχ
        (half_pos hη₀) hχ_one ⟨by linarith [hy.1], hy2⟩, abs_zero]) hMχ_nn (le_refl 0)
        (by rw [abs_of_pos hy.1]) hu).trans_eq (by ring)
    have hpow : y ^ q / (Nat.factorial q : ℝ) * (B_H / y) =
        y ^ (q - 1) / (Nat.factorial q : ℝ) * B_H := by
      cases q with | zero => omega | succ m => simp [pow_succ]; field_simp [hy.1.ne']
    calc ‖dbarAlmostAnalyticExt u χ q x y‖ * ‖H‖
        ≤ (Mχ * y ^ q / (Nat.factorial q : ℝ) * δ) * (B_H / y) :=
          mul_le_mul hdbar hH_inv (norm_nonneg _) (by have := hy.1; positivity)
      _ = Mχ * y ^ (q - 1) / (Nat.factorial q : ℝ) * B_H * δ := by
          linear_combination (Mχ * δ) * hpow
      _ ≤ Mχ * (η₀ / 2) ^ (q - 1) / (Nat.factorial q : ℝ) * B_H * δ := by gcongr; exact hy.1.le
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · push Not at hy2
    refine (mul_le_mul (norm_dbarAlmostAnalyticExt_le_of_bound (R := η₀) hχy hdχy hMχ_nn hMdχ_nn
      (by rw [abs_of_pos hy.1]; exact hy.2) hu) (hH_inv.trans
      (div_le_div_of_nonneg_left hB_nn (half_pos hη₀) hy2.le)) (norm_nonneg _)
      (by have := hη₀; positivity)).trans ?_
    calc _ = ((Mχ * η₀ ^ q / (Nat.factorial q : ℝ) +
          Mdχ * ∑ k ∈ Finset.range (q + 1), η₀ ^ k / (Nat.factorial k : ℝ)) / (η₀ / 2)) *
          B_H * δ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

private lemma integrableOn_of_continuousOn_bound {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [SecondCountableTopologyEither α E] {S : Set α} (hS : IsOpen S) (hS_fin : μ S < ⊤)
    {φ : α → E} (hφ : ContinuousOn φ S) {M : ℝ} (hbd : ∀ x ∈ S, ‖φ x‖ ≤ M) : IntegrableOn φ S μ :=
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS_fin⟩
  Integrable.of_bound (hφ.aestronglyMeasurable hS.measurableSet) M
    ((ae_restrict_mem hS.measurableSet).mono hbd)

private lemma volume_strip_lt_top (a b : ℝ) :
    volume (Ioo a b ×ˢ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1)) < ⊤ :=
  lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl
    (union_subset (Ioo_subset_Ioo_right (by norm_num)) (Ioo_subset_Ioo_left (by norm_num))))) (by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)

private lemma dbar_mul_bounded_integrable {u χ : ℝ → ℝ} {H : ℝ → ℝ → ℂ} {a b η₀ B_H : ℝ}
    {q : ℕ} (hab : a ≤ b) (hη₀ : 0 < η₀) (hq : 1 ≤ q)
    (hu : ContDiff ℝ (q + 1 : ℕ∞) u) (hχ : ContDiff ℝ 1 χ)
    (hχ_one : ∀ y ∈ Icc (-(η₀ / 2)) (η₀ / 2), χ y = 1)
    (hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc a b ×ˢ Ioc 0 η₀))
    (hH_bd : ∀ x ∈ Icc a b, ∀ y ∈ Ioc 0 η₀, y * ‖H x y‖ ≤ B_H) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Ioc 0 η₀, ‖dbarAlmostAnalyticExt u χ q x y * H x y‖ ≤ M) ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt u χ q p.1 p.2 * H p.1 p.2)
        (Ioo a b ×ˢ Ioo 0 η₀) ∧
      IntervalIntegrable (fun y ↦ ∫ x in a..b,
        (dbarAlmostAnalyticExt u χ q x y * H x y).re) volume 0 η₀ ∧
      Tendsto (fun ε ↦ ∫ y in ε..η₀, ∫ x in a..b,
        (dbarAlmostAnalyticExt u χ q x y * H x y).re) (𝓝[>] 0)
        (𝓝 (∫ y in (0 : ℝ)..η₀, ∫ x in a..b,
          (dbarAlmostAnalyticExt u χ q x y * H x y).re)) := by
  choose m hm using fun k : Fin (q + 2) ↦ isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuous_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.mp k.2)).continuousOn
  let δ := ∑ k : Fin (q + 2), max (m k) 0
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hδ_bd : ∀ k ≤ q + 1, ∀ x ∈ Icc a b, ‖iteratedFDeriv ℝ k u x‖ ≤ δ := fun k hk x hx ↦
    ((hm ⟨k, Nat.lt_succ_of_le hk⟩ x hx).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (m j) 0) (Finset.mem_univ _))
  obtain ⟨Mχ, Mdχ, hMχ_nn, hMdχ_nn, hχ_bd⟩ := exists_cutoff_deriv_bounds hχ 0 η₀
  let M := max (Mχ * (η₀ / 2) ^ (q - 1) / (Nat.factorial q : ℝ))
    ((Mχ * η₀ ^ q / (Nat.factorial q : ℝ) +
      Mdχ * ∑ k ∈ Finset.range (q + 1), η₀ ^ k / (Nat.factorial k : ℝ)) / (η₀ / 2)) *
    max B_H 0 * δ
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (le_trans (by positivity) (le_max_left _ _))
    (le_max_right _ _)) hδ_nn
  have hbd : ∀ x ∈ Icc a b, ∀ y ∈ Ioc 0 η₀, ‖dbarAlmostAnalyticExt u χ q x y * H x y‖ ≤ M :=
    fun x hx y hy ↦ norm_dbar_mul_le hη₀ hq hχ hχ_one hMχ_nn hMdχ_nn (le_max_right _ _) hδ_nn hy
      (hχ_bd y ⟨hy.1.le, hy.2⟩).1 (hχ_bd y ⟨hy.1.le, hy.2⟩).2
      ((hH_bd x hx y hy).trans (le_max_left _ _)) (fun k hk ↦ hδ_bd k hk x hx)
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦
      dbarAlmostAnalyticExt u χ q p.1 p.2 * H p.1 p.2) (Ioo a b ×ˢ Ioo 0 η₀) :=
    integrableOn_of_continuousOn_bound (isOpen_Ioo.prod isOpen_Ioo) (by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
      ((continuous_dbarAlmostAnalyticExt_finReg hu hχ).continuousOn.mul
        (hH_cont.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Ioc_self)))
      fun p hp ↦ hbd p.1 (Ioo_subset_Icc_self hp.1) p.2 (Ioo_subset_Ioc_self hp.2)
  let G : ℝ → ℝ := fun y ↦ ∫ x in a..b, (dbarAlmostAnalyticExt u χ q x y * H x y).re
  have hG_int : IntervalIntegrable G volume 0 η₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη₀.le]
    have hsw : IntegrableOn (fun p : ℝ × ℝ ↦ (dbarAlmostAnalyticExt u χ q p.2 p.1 * H p.2 p.1).re)
        (Ioo 0 η₀ ×ˢ Ioo a b) (volume.prod volume) :=
      (by rw [IntegrableOn, ← Measure.volume_eq_prod ℝ ℝ]
          exact Complex.reCLM.integrable_comp hint_prod : IntegrableOn
        (fun p : ℝ × ℝ ↦ (dbarAlmostAnalyticExt u χ q p.1 p.2 * H p.1 p.2).re)
        (Ioo a b ×ˢ Ioo 0 η₀) (volume.prod volume)).swap
    rw [IntegrableOn, ← Measure.prod_restrict] at hsw
    have hIoo : IntegrableOn G (Ioo 0 η₀) volume :=
      hsw.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun y _ ↦ by
        dsimp only [G]; rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo])
    exact hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hG_lim : Tendsto (fun ε ↦ ∫ y in ε..η₀, G y) (𝓝[>] 0) (𝓝 (∫ y in (0 : ℝ)..η₀, G y)) := by
    have hIcc : IntegrableOn G (uIcc (0 : ℝ) η₀) := by
      rw [uIcc_of_le hη₀.le]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hη₀.le).mp hG_int).congr_set_ae
        Ioc_ae_eq_Icc.symm
    have hlim0 : Tendsto (fun ε ↦ ∫ y in (0 : ℝ)..ε, G y) (𝓝[>] 0) (𝓝 0) := by
      have hcont := (intervalIntegral.continuousOn_primitive_interval hIcc).continuousWithinAt
        (by rw [uIcc_of_le hη₀.le]; exact left_mem_Icc.mpr hη₀.le)
      rw [uIcc_of_le hη₀.le] at hcont
      simpa using (hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)).mono_left
        (nhdsWithin_Ioc_eq_nhdsGT hη₀).symm.le
    refine ((tendsto_const_nhds.sub hlim0).congr' (Filter.eventually_of_mem (Ioc_mem_nhdsGT hη₀)
      fun ε hε ↦ intervalIntegral.integral_interval_sub_left hG_int (hG_int.mono_set
        (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hη₀.le]; exact ⟨hε.1.le, hε.2⟩))))).trans (by simp)
  exact ⟨M, hM, hbd, hint_prod, hG_int, hG_lim⟩

private lemma dbar_mul_integrable_of_strip {F : ℝ → ℝ → ℂ} {a b : ℝ}
    (hF_supp : ∀ x y, (x ∉ Ioo a b ∨ y ∉ Ioo (-1 : ℝ) 1) → F x y = 0)
    (hF_int : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Ioo a b ×ˢ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1))) :
    Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2) ∧
      ∫ p : ℝ × ℝ, F p.1 p.2 =
        ∫ p in Ioo a b ×ˢ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1), F p.1 p.2 := by
  let S : Set (ℝ × ℝ) := Ioo a b ×ˢ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1)
  have hS : MeasurableSet S := (isOpen_Ioo.prod (isOpen_Ioo.union isOpen_Ioo)).measurableSet
  have hae : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    have hnull : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
      rw [show {p : ℝ × ℝ | p.2 = 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) by ext; simp,
        Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]
    simpa [ae_iff] using hnull
  have hzero : ∀ᵐ p : ℝ × ℝ ∂volume.restrict Sᶜ, F p.1 p.2 = 0 := by
    rw [ae_restrict_iff' hS.compl]; filter_upwards [hae] with ⟨x, y⟩ hy0 hc
    by_cases hx : x ∈ Ioo a b
    · exact hF_supp x y (Or.inr fun hy' ↦ hc ⟨hx, lt_or_gt_of_ne hy0 |>.elim
        (fun h ↦ Or.inl ⟨hy'.1, h⟩) (fun h ↦ Or.inr ⟨h, hy'.2⟩)⟩)
    · exact hF_supp x y (Or.inl hx)
  have hcompl : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2) Sᶜ :=
    integrableOn_zero.congr_fun_ae (hzero.mono fun _ h ↦ h.symm)
  refine ⟨by rw [← integrableOn_univ, ← union_compl_self S]; exact hF_int.union hcompl, ?_⟩
  rw [← setIntegral_univ, ← union_compl_self S,
    setIntegral_union disjoint_compl_right hS.compl hF_int hcompl,
    integral_eq_zero_of_ae hzero, add_zero]

/-- Conjugation-symmetric upper-half-plane reduction of the Helffer–Sjöstrand pairing against a
kernel `H : ℝ → ℝ → ℂ` satisfying `H x (-y) = star (H x y)`, continuity on `[a, b] × (0, 1]`,
and `y * ‖H x y‖ ≤ B_H`. Gives global integrability on `ℝ × ℝ`, the real upper-half-plane
integral identity, and convergence of the `ε → 0⁺` truncated integrals. -/
theorem helfferSjostrand_conj_integral {f ψ : ℝ → ℝ} {H : ℝ → ℝ → ℂ} {a b B_H : ℝ} {q : ℕ}
    (hab : a ≤ b) (hq : 1 ≤ q) (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b)
    (hψ : ContDiff ℝ ∞ ψ) (hψ_even : ∀ y, ψ (-y) = ψ y)
    (hψ_one : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1) (hψ_supp : tsupport ψ ⊆ Ioo (-1) 1)
    (hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc a b ×ˢ Ioc 0 1))
    (hH_bd : ∀ x ∈ Icc a b, ∀ y ∈ Ioc 0 1, y * ‖H x y‖ ≤ B_H)
    (hH_conj : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo (0 : ℝ) 1, H x (-y) = star (H x y)) :
    Integrable (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f ψ q p.1 p.2 * H p.1 p.2) ∧
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ × ℝ,
          dbarAlmostAnalyticExt f ψ q p.1 p.2 * H p.1 p.2 =
        ((Real.pi⁻¹ * ∫ y in (0 : ℝ)..1, ∫ x in a..b,
          (dbarAlmostAnalyticExt f ψ q x y * H x y).re : ℝ) : ℂ) ∧
      Tendsto (fun ε ↦ ∫ y in ε..1, ∫ x in a..b,
        (dbarAlmostAnalyticExt f ψ q x y * H x y).re) (𝓝[>] 0)
        (𝓝 (∫ y in (0 : ℝ)..1, ∫ x in a..b, (dbarAlmostAnalyticExt f ψ q x y * H x y).re)) := by
  obtain ⟨_, _, _, hint_pos, _, hlim_y⟩ := dbar_mul_bounded_integrable hab zero_lt_one hq hf
    (hψ.of_le (by simp)) (by simpa [one_div] using hψ_one) hH_cont hH_bd
  let F : ℝ → ℝ → ℂ := fun x y ↦ dbarAlmostAnalyticExt f ψ q x y * H x y
  have hF_conj : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo (0 : ℝ) 1, F x (-y) = star (F x y) := fun x hx y hy ↦ by
    simp only [F, dbarAlmostAnalyticExt_conj_y hψ_even (hψ.differentiable (by simp)) q x y,
      hH_conj x hx y hy, RCLike.star_def, map_mul]
  let S_pos := Ioo a b ×ˢ Ioo (0 : ℝ) 1; let S_neg := Ioo a b ×ˢ Ioo (-1 : ℝ) 0
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
  have hmp : MeasurePreserving φ volume volume := ⟨measurable_fst.prodMk measurable_snd.neg, by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).map_eq⟩
  have hφ_emb : MeasurableEmbedding φ :=
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)).isClosedEmbedding.measurableEmbedding
  have hpre : φ ⁻¹' S_neg = S_pos := by
    ext ⟨x, y⟩; simp only [mem_preimage, φ, S_neg, S_pos, mem_prod, mem_Ioo]
    exact ⟨fun ⟨hx, _, _⟩ ↦ ⟨hx, by linarith, by linarith⟩,
      fun ⟨hx, _, _⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩
  have hS_neg_int : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2) S_neg := by
    rw [← hmp.integrableOn_comp_preimage hφ_emb, hpre]
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_pos).congr
      (ae_restrict_of_forall_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet
        fun p hp ↦ (hF_conj p.1 hp.1 p.2 hp.2).symm)
  have hS_neg_eq : ∫ p in S_neg, F p.1 p.2 = star (∫ p in S_pos, F p.1 p.2) := by
    have h1 := hmp.setIntegral_preimage_emb hφ_emb (fun p : ℝ × ℝ ↦ F p.1 p.2) S_neg
    rw [hpre] at h1; rw [← h1, setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet
      fun p hp ↦ hF_conj p.1 hp.1 p.2 hp.2]
    simpa [RCLike.star_def] using integral_conj (f := fun p : ℝ × ℝ ↦ F p.1 p.2)
      (μ := volume.restrict S_pos)
  have hSunion : Ioo a b ×ˢ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) = S_neg ∪ S_pos := Set.prod_union
  obtain ⟨hInt, hEq⟩ := dbar_mul_integrable_of_strip (fun _ _ ↦ dbar_mul_eq_zero_outside H
    hf_supp hψ_supp) (by rw [hSunion]; exact hS_neg_int.union hint_pos)
  have hre_eq : (∫ p in S_pos, F p.1 p.2).re = ∫ y in (0 : ℝ)..1, ∫ x in a..b, (F x y).re := by
    have hcomm := Complex.reCLM.integral_comp_comm hint_pos
    simp only [Complex.reCLM_apply] at hcomm; rw [← hcomm]
    have hre_sw : IntegrableOn (fun p : ℝ × ℝ ↦ (F p.swap.1 p.swap.2).re) (Ioo 0 1 ×ˢ Ioo a b)
        (volume.prod volume) :=
      (by rw [IntegrableOn, ← Measure.volume_eq_prod ℝ ℝ]
          exact Complex.reCLM.integrable_comp hint_pos : IntegrableOn
        (fun p : ℝ × ℝ ↦ (F p.1 p.2).re) S_pos (volume.prod volume)).swap
    rw [Measure.volume_eq_prod ℝ ℝ,
      (setIntegral_prod_swap (Ioo a b) (Ioo 0 1) (fun p : ℝ × ℝ ↦ (F p.1 p.2).re)).symm,
      setIntegral_prod _ hre_sw, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
      change ∫ x in Ioo a b, (F x y).re = _
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine ⟨hInt, ?_, hlim_y⟩
  rw [hEq, hSunion, setIntegral_union (Set.disjoint_left.mpr fun ⟨_, _⟩ hn hp ↦ by
      linarith [hn.2.2, hp.2.1]) (isOpen_Ioo.prod isOpen_Ioo).measurableSet hS_neg_int
    hint_pos, hS_neg_eq, add_comm, RCLike.star_def, Complex.add_conj, hre_eq]
  dsimp only [F]; push_cast; field_simp [Real.pi_ne_zero]

/-- Finite-regularity Helffer–Sjöstrand resolvent recovery on the upper half-plane. -/
theorem helfferSjostrand_resolvent_eq_finReg {f χ : ℝ → ℝ} {a b η₀ : ℝ}
    (hab : a ≤ b) (hη₀ : 0 < η₀) {q : ℕ} (hq : 1 ≤ q)
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b)
    (hχ : ContDiff ℝ ∞ χ) (hχ_one : ∀ y ∈ Icc (-(η₀ / 2)) (η₀ / 2), χ y = 1)
    (hχη₀ : χ η₀ = 0) (lam : ℝ) :
    Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in a..b,
        (dbarAlmostAnalyticExt f χ q x y * ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re =
      f lam := by
  obtain ⟨g, _, _, hKIoo, hg, hlim⟩ := mollify_compact_contDiff hf hf_supp
  let H : ℝ → ℝ → ℂ := fun x y ↦ ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc a b ×ˢ Ioc 0 η₀) :=
    ContinuousOn.inv₀ (continuousOn_const.sub continuous_ofReal_add_mul_I.continuousOn)
      fun _ hp h0 ↦ hp.2.1.ne' (by simpa using congrArg Complex.im h0)
  have hH_bd : ∀ x ∈ Icc a b, ∀ y ∈ Ioc 0 η₀, y * ‖H x y‖ ≤ 1 := fun x _ y hy ↦ by
    have hn : ‖H x y‖ ≤ |y|⁻¹ := by
      simpa [H, resolvent] using Complex.norm_resolvent_real_le
        ((x : ℂ) + (y : ℂ) * I) lam (by simp [hy.1.ne'])
    rw [abs_of_pos hy.1] at hn
    exact (mul_le_mul_of_nonneg_left hn hy.1.le).trans_eq (mul_inv_cancel₀ hy.1.ne')
  obtain ⟨Mχ, Mdχ, hMχ_nn, hMdχ_nn, hχ_bd⟩ := exists_cutoff_deriv_bounds (hχ.of_le (by simp)) 0 η₀
  let B_d := max (Mχ * (η₀ / 2) ^ (q - 1) / (Nat.factorial q : ℝ))
    ((Mχ * η₀ ^ q / (Nat.factorial q : ℝ) +
      Mdχ * ∑ k ∈ Finset.range (q + 1), η₀ ^ k / (Nat.factorial k : ℝ)) / (η₀ / 2))
  have hB_nn : 0 ≤ B_d := le_trans (by positivity) (le_max_left _ _)
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  refine eq_of_norm_sub_le_mul_eps (C := Real.pi⁻¹ * η₀ * (b - a) * B_d + 1)
    (by positivity) fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_mollify_approx_of_pos hlim hε
  have hg_cd : ContDiff ℝ (q + 1 : ℕ∞) (g n) := (hg n).1.of_le (by simp)
  have hrec := ProbabilityTheory.helfferSjostrand_resolvent_eq hab hη₀ (hg n).1
    ((hg n).2.trans hKIoo) hχ hχ_one hχη₀ hq lam
  obtain ⟨_, _, _, _, hint_n, _⟩ := dbar_mul_bounded_integrable hab hη₀ hq hg_cd
    (hχ.of_le (by simp)) hχ_one hH_cont hH_bd
  obtain ⟨_, _, _, _, hint_f, _⟩ := dbar_mul_bounded_integrable hab hη₀ hq hf
    (hχ.of_le (by simp)) hχ_one hH_cont hH_bd
  have hcont_in : ∀ u y, ContDiff ℝ (q + 1 : ℕ∞) u → y ∈ Ioc 0 η₀ →
      IntervalIntegrable (fun x ↦ (dbarAlmostAnalyticExt u χ q x y * H x y).re) volume a b :=
    fun u y hu hy ↦ (Complex.continuous_re.continuousOn.comp
      (((continuous_dbarAlmostAnalyticExt_finReg hu (hχ.of_le (by simp))).comp
        (continuous_id.prodMk continuous_const)).continuousOn.mul
        (hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ ⟨hx, hy⟩)) (mapsTo_univ _ _)).intervalIntegrable_of_Icc hab
  have hLHS_diff : ‖(Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in a..b,
        (dbarAlmostAnalyticExt f χ q x y * H x y).re) -
      (Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in a..b,
        (dbarAlmostAnalyticExt (g n) χ q x y * H x y).re)‖ ≤
      Real.pi⁻¹ * η₀ * (b - a) * B_d * ε := by
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    refine (mul_le_mul_of_nonneg_left (norm_intervalIntegral_sub_le_of_bound
      (C := (b - a) * (B_d * ε)) hη₀.le hint_f hint_n fun y hy ↦
        norm_intervalIntegral_sub_le_of_bound (C := B_d * ε) hab (hcont_in f y hf hy)
          (hcont_in (g n) y hg_cd hy) fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_sub_comm, show (dbarAlmostAnalyticExt (g n) χ q x y *
              H x y).re - (dbarAlmostAnalyticExt f χ q x y * H x y).re =
              (dbarAlmostAnalyticExt (g n - f) χ q x y * H x y).re by
              rw [dbarAlmostAnalyticExt_sub hg_cd hf]; simp [sub_mul]]
            refine (Complex.abs_re_le_norm _).trans ?_
            simpa only [mul_one] using norm_dbar_mul_le hη₀ hq (hχ.of_le (by simp)) hχ_one
              hMχ_nn hMdχ_nn zero_le_one hε.le hy (hχ_bd y ⟨hy.1.le, hy.2⟩).1
              (hχ_bd y ⟨hy.1.le, hy.2⟩).2 (hH_bd x (Ioc_subset_Icc_self hx) y hy)
              (fun k hk ↦ by rw [iteratedFDeriv_sub (hg_cd.of_le (by exact_mod_cast hk))
                (hf.of_le (by exact_mod_cast hk))]; exact hn k hk x))
      (inv_nonneg.mpr Real.pi_pos.le)).trans_eq (by ring)
  have hRHS_diff : |g n lam - f lam| ≤ ε := by
    simpa [iteratedFDeriv_zero_apply, Real.norm_eq_abs] using
      ((iteratedFDeriv ℝ 0 (g n) lam - iteratedFDeriv ℝ 0 f lam).le_opNorm 0).trans
        (by simpa using hn 0 (Nat.zero_le _) lam)
  rw [Real.norm_eq_abs] at hLHS_diff ⊢
  rw [show (Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in a..b,
      (dbarAlmostAnalyticExt f χ q x y * H x y).re) - f lam =
    ((Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in a..b,
      (dbarAlmostAnalyticExt f χ q x y * H x y).re) -
      (Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in a..b,
      (dbarAlmostAnalyticExt (g n) χ q x y * H x y).re)) + (g n lam - f lam) by rw [hrec]; ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Full-plane Helffer–Sjöstrand representation for `ContDiff ℝ (q + 1) f` (`1 ≤ q`) with
`tsupport f ⊆ Ioo a b` and even smooth plateau cutoff `ψ`. -/
theorem helfferSjostrand_eq_finReg {f ψ : ℝ → ℝ} {a b : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b)
    (hψ : ContDiff ℝ ∞ ψ) (hψ_even : ∀ y, ψ (-y) = ψ y)
    (hψ_one : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1)
    (hψ_supp : tsupport ψ ⊆ Ioo (-1) 1) (lam : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f ψ q p.1 p.2 /
        ((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * I))) ∧
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ × ℝ,
          dbarAlmostAnalyticExt f ψ q p.1 p.2 / ((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
        (f lam : ℂ) := by
  by_cases hab : a ≤ b
  · let H : ℝ → ℝ → ℂ := fun x y ↦ ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹
    obtain ⟨hInt, hEq, _⟩ := helfferSjostrand_conj_integral (H := H) (B_H := 1) hab hq hf hf_supp
      hψ hψ_even hψ_one hψ_supp (ContinuousOn.inv₀ (continuousOn_const.sub
        continuous_ofReal_add_mul_I.continuousOn) fun _ hp h0 ↦
          hp.2.1.ne' (by simpa using congrArg Complex.im h0))
      (fun x _ y hy ↦ by
        have hn : ‖H x y‖ ≤ |y|⁻¹ := by
          simpa [H, resolvent] using Complex.norm_resolvent_real_le
            ((x : ℂ) + (y : ℂ) * I) lam (by simp [hy.1.ne'])
        rw [abs_of_pos hy.1] at hn
        exact (mul_le_mul_of_nonneg_left hn hy.1.le).trans_eq (mul_inv_cancel₀ hy.1.ne'))
      (fun x _ y _ ↦ by simp [H, RCLike.star_def, Complex.ofReal_neg, neg_mul, mul_neg])
    have hrec := helfferSjostrand_resolvent_eq_finReg hab zero_lt_one hq hf hf_supp hψ
      (by simpa [one_div] using hψ_one)
      (image_eq_zero_of_notMem_tsupport fun h ↦ (hψ_supp h).2.ne rfl) lam
    simpa only [div_eq_mul_inv, H] using And.intro hInt (hEq.trans (by rw [hrec]))
  · obtain ⟨hts, hf0⟩ := tsupport_eq_empty_of_not_le hf_supp hab
    simp_rw [fun p : ℝ × ℝ ↦ show dbarAlmostAnalyticExt f ψ q p.1 p.2 /
      ((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * I)) = 0 by
      rw [dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport (by simp [hts]), zero_div], hf0]; simp

/-- Stieltjes transform pairing formula for any finite measure `μ : Measure ℝ`. -/
theorem stieltjes_pairing_eq_helfferSjostrand {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f ψ : ℝ → ℝ} {a b : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b)
    (hψ : ContDiff ℝ ∞ ψ) (hψ_even : ∀ y, ψ (-y) = ψ y)
    (hψ_one : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1)
    (hψ_supp : tsupport ψ ⊆ Ioo (-1) 1) :
    Integrable (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f ψ q p.1 p.2 *
        resolventTransform μ ((p.1 : ℂ) + (p.2 : ℂ) * I)) ∧
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ × ℝ, dbarAlmostAnalyticExt f ψ q p.1 p.2 *
          resolventTransform μ ((p.1 : ℂ) + (p.2 : ℂ) * I) =
        ((∫ t, f t ∂μ : ℝ) : ℂ) := by
  by_cases hab : a ≤ b
  · let F : (ℝ × ℝ) → ℝ → ℂ := fun p t ↦
      dbarAlmostAnalyticExt f ψ q p.1 p.2 * resolvent ((p.1 : ℂ) + (p.2 : ℂ) * I) t
    let S : Set (ℝ × ℝ) := Ioo a b ×ˢ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1)
    have hS_open : IsOpen S := isOpen_Ioo.prod (isOpen_Ioo.union isOpen_Ioo)
    obtain ⟨M₀, _, hM₀_bd, _, _, _⟩ := dbar_mul_bounded_integrable (H := fun _ y ↦ (y : ℂ)⁻¹)
      hab zero_lt_one hq hf (hψ.of_le (by simp)) (by simpa [one_div] using hψ_one)
      (ContinuousOn.inv₀ (Complex.continuous_ofReal.comp continuous_snd).continuousOn
        fun _ hp h0 ↦ hp.2.1.ne' (Complex.ofReal_eq_zero.mp h0))
      (fun _ _ y hy ↦ by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1,
          mul_inv_cancel₀ hy.1.ne'])
    have hF_bd : ∀ p ∈ S, ∀ t : ℝ, ‖F p t‖ ≤ M₀ := fun ⟨x, y⟩ ⟨hx, hy⟩ t ↦ by
      have hy_ne : y ≠ 0 := by rcases hy with h | h <;> linarith [h.1, h.2]
      have hres : ‖resolvent ((x : ℂ) + (y : ℂ) * I) t‖ ≤ |y|⁻¹ := by
        simpa [Complex.add_im] using Complex.norm_resolvent_real_le
          ((x : ℂ) + (y : ℂ) * I) t (by simp [hy_ne])
      have hdbar_bd : ‖dbarAlmostAnalyticExt f ψ q x y‖ * |y|⁻¹ ≤ M₀ := by
        rcases hy with hy | hy
        · have hy' : -y ∈ Ioc 0 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          have hconj := dbarAlmostAnalyticExt_conj_y (f := f) hψ_even
            (hψ.differentiable (by simp)) q x (-y)
          rw [neg_neg] at hconj
          have h2 := hM₀_bd x (Ioo_subset_Icc_self hx) (-y) hy'
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy'.1] at h2
          rwa [hconj, RCLike.star_def, Complex.norm_conj, abs_of_neg hy.2]
        · have h2 := hM₀_bd x (Ioo_subset_Icc_self hx) y (Ioo_subset_Ioc_self hy)
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1] at h2
          rwa [abs_of_pos hy.1]
      exact (norm_mul _ _).le.trans
        ((mul_le_mul_of_nonneg_left hres (norm_nonneg _)).trans hdbar_bd)
    have hF_cont : ContinuousOn (Function.uncurry F) (S ×ˢ (univ : Set ℝ)) := by
      rw [show Function.uncurry F = fun q' : (ℝ × ℝ) × ℝ ↦
        dbarAlmostAnalyticExt f ψ q q'.1.1 q'.1.2 *
          ((q'.2 : ℂ) - ((q'.1.1 : ℂ) + (q'.1.2 : ℂ) * I))⁻¹ from funext fun ⟨⟨_, _⟩, _⟩ ↦ by
            simp [F, resolvent]]
      exact ((continuous_dbarAlmostAnalyticExt_finReg hf (hψ.of_le (by simp))).comp
        continuous_fst).continuousOn.mul (ContinuousOn.inv₀
        ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.sub
          (continuous_ofReal_add_mul_I.comp continuous_fst).continuousOn)
        fun ⟨⟨_, y⟩, _⟩ ⟨⟨_, hy⟩, _⟩ h0 ↦ by
          have him : -y = 0 := by simpa using congrArg Complex.im h0
          rcases hy with h | h <;> linarith [h.1, h.2, him])
    have hF_on : IntegrableOn (Function.uncurry F) (S ×ˢ (univ : Set ℝ)) (volume.prod μ) :=
      integrableOn_of_continuousOn_bound (hS_open.prod isOpen_univ) (by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (volume_strip_lt_top a b) (measure_lt_top μ univ))
        hF_cont fun q' hq' ↦ hF_bd q'.1 hq'.1 q'.2
    have hF_zero : ∀ᵐ q' : (ℝ × ℝ) × ℝ ∂(volume.prod μ).restrict (S ×ˢ (univ : Set ℝ))ᶜ,
        Function.uncurry F q' = 0 := by
      have hzero_ae : ∀ᵐ q' : (ℝ × ℝ) × ℝ ∂volume.prod μ, q'.1.2 ≠ 0 := by
        have hnull0 : (volume.prod μ) {q' : (ℝ × ℝ) × ℝ | q'.1.2 = 0} = 0 := by
          rw [show {q' : (ℝ × ℝ) × ℝ | q'.1.2 = 0} =
            ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ×ˢ (univ : Set ℝ) by ext; simp,
            Measure.prod_prod, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
            Real.volume_singleton, mul_zero, zero_mul]
        simpa [ae_iff] using hnull0
      rw [ae_restrict_iff' (hS_open.prod isOpen_univ).measurableSet.compl]
      filter_upwards [hzero_ae] with ⟨⟨x, y⟩, t⟩ hy0 hc
      refine dbar_mul_eq_zero_outside (fun x y ↦ resolvent ((x : ℂ) + (y : ℂ) * I) t)
        hf_supp hψ_supp (if hx : x ∈ Ioo a b then Or.inr fun hy' ↦ hc ⟨⟨hx, lt_or_gt_of_ne hy0
          |>.elim (fun h ↦ Or.inl ⟨hy'.1, h⟩) (fun h ↦ Or.inr ⟨h, hy'.2⟩)⟩, mem_univ _⟩
          else Or.inl hx)
    have hF_int : Integrable (Function.uncurry F) (volume.prod μ) := by
      rw [← integrableOn_univ, ← union_compl_self (S ×ˢ (univ : Set ℝ))]
      exact hF_on.union (integrableOn_zero.congr_fun_ae (hF_zero.mono fun _ h ↦ h.symm))
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hR : ∫ t, ∫ p : ℝ × ℝ, F p t ∂volume ∂μ =
        (2 * Real.pi : ℂ) * ((∫ t, f t ∂μ : ℝ) : ℂ) := by
      have h_in : ∀ t : ℝ, ∫ p : ℝ × ℝ, F p t = (2 * Real.pi : ℂ) * (f t : ℂ) := fun t ↦ by
        obtain ⟨_, hrec⟩ := helfferSjostrand_eq_finReg hq hf hf_supp hψ hψ_even hψ_one hψ_supp t
        rw [show (fun p : ℝ × ℝ ↦ F p t) = fun p ↦
          dbarAlmostAnalyticExt f ψ q p.1 p.2 / ((t : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * I)) from
            funext fun _ ↦ by simp [F, resolvent, div_eq_mul_inv],
          ← hrec, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
      simp_rw [h_in, integral_const_mul]
      simpa using Complex.ofRealCLM.integral_comp_comm
        (hf.continuous.integrable_of_hasCompactSupport (μ := μ)
          (hasCompactSupport_of_tsupport_subset_Ioo hf_supp))
    refine ⟨hF_int.integral_prod_left.congr (.of_forall fun p ↦ by
        simp [F, integral_const_mul, resolventTransform_apply]), ?_⟩
    rw [show ∫ p : ℝ × ℝ, dbarAlmostAnalyticExt f ψ q p.1 p.2 *
        resolventTransform μ ((p.1 : ℂ) + (p.2 : ℂ) * I) = ∫ p : ℝ × ℝ, ∫ t, F p t ∂μ from
        integral_congr_ae (.of_forall fun p ↦ by
          simp [F, integral_const_mul, resolventTransform_apply]),
      integral_integral_swap hF_int, hR, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
  · obtain ⟨hts, hf0⟩ := tsupport_eq_empty_of_not_le hf_supp hab
    simp_rw [fun p : ℝ × ℝ ↦ show dbarAlmostAnalyticExt f ψ q p.1 p.2 *
      resolventTransform μ ((p.1 : ℂ) + (p.2 : ℂ) * I) = 0 by
      rw [dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport (by simp [hts]), zero_mul], hf0]; simp

/-- Real upper-half-plane Stieltjes pairing formula for any finite measure `μ : Measure ℝ`. -/
theorem stieltjes_pairing_eq_helfferSjostrand_re {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f ψ : ℝ → ℝ} {a b : ℝ} {q : ℕ} (hab : a ≤ b) (hq : 1 ≤ q)
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b)
    (hψ : ContDiff ℝ ∞ ψ) (hψ_even : ∀ y, ψ (-y) = ψ y)
    (hψ_one : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1)
    (hψ_supp : tsupport ψ ⊆ Ioo (-1) 1) :
    Real.pi⁻¹ * ∫ y in (0 : ℝ)..1, ∫ x in a..b,
        (dbarAlmostAnalyticExt f ψ q x y * resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).re =
      ∫ t, f t ∂μ := by
  let H : ℝ → ℝ → ℂ := fun x y ↦ resolventTransform μ ((x : ℂ) + (y : ℂ) * I)
  obtain ⟨_, hEq, _⟩ := helfferSjostrand_conj_integral (H := H) (B_H := μ.real univ) hab hq hf
    hf_supp hψ hψ_even hψ_one hψ_supp
    (analyticOn_resolventTransform.continuousOn.comp continuous_ofReal_add_mul_I.continuousOn
      fun _ hp ⟨_, _, hteq⟩ ↦ hp.2.1.ne' (by simpa using (congrArg Complex.im hteq).symm))
    (fun x _ y hy ↦ by
      have h1 := norm_resolventTransform_le (μ := μ)
        (z := (x : ℂ) + (y : ℂ) * I) (by simp [hy.1.ne'])
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add, abs_of_pos hy.1] at h1
      exact (mul_le_mul_of_nonneg_left h1 hy.1.le).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ hy.1.ne', one_mul]))
    (fun x _ y _ ↦ by
      have hz : ((x : ℂ) + (-y : ℝ) * I) = conj ((x : ℂ) + (y : ℂ) * I) := by simp
      simpa only [H, hz, RCLike.star_def] using Measure.resolventTransform_conj μ _)
  obtain ⟨_, hfull⟩ := stieltjes_pairing_eq_helfferSjostrand (μ := μ) hq hf hf_supp hψ hψ_even
    hψ_one hψ_supp
  exact Complex.ofReal_injective (hEq.symm.trans hfull)

/-- Stieltjes pairing formula for a signed measure `s : SignedMeasure ℝ` via its Jordan
decomposition `(s₊, s₋)`. -/
theorem signed_stieltjes_pairing_eq_helfferSjostrand (s : SignedMeasure ℝ)
    {f ψ : ℝ → ℝ} {a b : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b)
    (hψ : ContDiff ℝ ∞ ψ) (hψ_even : ∀ y, ψ (-y) = ψ y)
    (hψ_one : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1)
    (hψ_supp : tsupport ψ ⊆ Ioo (-1) 1) :
    Integrable (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f ψ q p.1 p.2 *
        (resolventTransform s.toJordanDecomposition.posPart ((p.1 : ℂ) + (p.2 : ℂ) * I) -
          resolventTransform s.toJordanDecomposition.negPart ((p.1 : ℂ) + (p.2 : ℂ) * I))) ∧
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ × ℝ, dbarAlmostAnalyticExt f ψ q p.1 p.2 *
            (resolventTransform s.toJordanDecomposition.posPart ((p.1 : ℂ) + (p.2 : ℂ) * I) -
              resolventTransform s.toJordanDecomposition.negPart ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
        ((∫ t, f t ∂s.toJordanDecomposition.posPart -
            ∫ t, f t ∂s.toJordanDecomposition.negPart : ℝ) : ℂ) := by
  have := s.toJordanDecomposition.posPart_finite; have := s.toJordanDecomposition.negPart_finite
  obtain ⟨hp_int, hp_eq⟩ := stieltjes_pairing_eq_helfferSjostrand
    (μ := s.toJordanDecomposition.posPart) hq hf hf_supp hψ hψ_even hψ_one hψ_supp
  obtain ⟨hn_int, hn_eq⟩ := stieltjes_pairing_eq_helfferSjostrand
    (μ := s.toJordanDecomposition.negPart) hq hf hf_supp hψ hψ_even hψ_one hψ_supp
  simp_rw [mul_sub]; refine ⟨hp_int.sub hn_int, ?_⟩
  rw [integral_sub hp_int hn_int, mul_sub, hp_eq, hn_eq, Complex.ofReal_sub]

/-- Dual `(C_c^{q+1}(a, b))'` operator-norm bound for the Helffer–Sjöstrand pairing against a
holomorphic kernel `H` on `ℂ \ ℝ` satisfying `‖H(x + i y)‖ ≤ K / |y|^q`. -/
theorem norm_helfferSjostrand_pairing_le {f ψ : ℝ → ℝ} {H : ℂ → ℂ} {C_ψ K a b : ℝ} {q : ℕ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b)
    (hψ_diff : ContDiff ℝ 1 ψ) (hψ_rng : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hψ_one : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1)
    (hψ_supp : tsupport ψ ⊆ Ioo (-1) 1) (hψ_deriv : ∀ y, ‖deriv ψ y‖ ≤ C_ψ)
    (hH_holo : DifferentiableOn ℂ H {z : ℂ | z.im ≠ 0})
    (hH_bd : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo (-1 : ℝ) 1, y ≠ 0 →
      ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ K / |y| ^ q) :
    Integrable (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f ψ q p.1 p.2 *
        H ((p.1 : ℂ) + (p.2 : ℂ) * I)) ∧
      ‖∫ p : ℝ × ℝ, dbarAlmostAnalyticExt f ψ q p.1 p.2 * H ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ≤
        2 * (1 + C_ψ) * 2 ^ q * K * (b - a) *
          ∑ k ∈ Finset.range (q + 2), sSup ((fun x ↦ ‖iteratedDeriv k f x‖) '' Icc a b) := by
  have hC_nn : 0 ≤ C_ψ := (norm_nonneg (deriv ψ 0)).trans (hψ_deriv 0)
  let N : ℝ := ∑ k ∈ Finset.range (q + 2), sSup ((fun x ↦ ‖iteratedDeriv k f x‖) '' Icc a b)
  have hsup : ∀ k ≤ q + 1, ∀ x ∈ Icc a b,
      ‖iteratedDeriv k f x‖ ≤ sSup ((fun t ↦ ‖iteratedDeriv k f t‖) '' Icc a b) :=
    fun k hk x hx ↦ le_csSup ((isCompact_Icc.image
      (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).norm).bddAbove) ⟨x, hx, rfl⟩
  have hsup_nn : ∀ k ≤ q + 1, 0 ≤ sSup ((fun t ↦ ‖iteratedDeriv k f t‖) '' Icc a b) :=
    fun k hk ↦ (norm_nonneg (iteratedDeriv k f a)).trans (hsup k hk a (left_mem_Icc.mpr hab))
  have hN_nn : 0 ≤ N := Finset.sum_nonneg fun k hk ↦
    hsup_nn k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hk_N : ∀ k ≤ q + 1, ∀ x ∈ Icc a b, ‖iteratedDeriv k f x‖ ≤ N := fun k hk x hx ↦
    (hsup k hk x hx).trans (Finset.single_le_sum (fun j hj ↦
      hsup_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  let M : ℝ := (1 + C_ψ) * 2 ^ q * K * N; have hM_nn : 0 ≤ M := by positivity
  let S : Set (ℝ × ℝ) := Ioo a b ×ˢ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1)
  have hS_open : IsOpen S := isOpen_Ioo.prod (isOpen_Ioo.union isOpen_Ioo)
  have hpt : ∀ p ∈ S, ‖dbarAlmostAnalyticExt f ψ q p.1 p.2 *
      H ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ≤ M := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy_abs : |y| < 1 := abs_lt.mpr (by rcases hy with h | h <;>
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    have hy_ne : y ≠ 0 := by rcases hy with h | h <;> linarith [h.1, h.2]
    have hy_pos : 0 < |y| := abs_pos.mpr hy_ne
    have hH := hH_bd x hx y (abs_lt.mp hy_abs) hy_ne
    have hdbar := norm_dbarAlmostAnalyticExt_le_finReg (f := f) hψ_diff hψ_rng hψ_one hψ_supp
      hψ_deriv q x y
    have hf_bd := hk_N (q + 1) le_rfl x (Ioo_subset_Icc_self hx)
    rw [norm_mul]
    by_cases hy12 : |y| ≤ 1 / 2
    · simp only [hy12, ↓reduceIte] at hdbar
      have h12 : (1 : ℝ) ≤ (1 + C_ψ) * 2 ^ q := by
        have : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num); nlinarith
      calc ‖dbarAlmostAnalyticExt f ψ q x y‖ * ‖H ((x : ℂ) + (y : ℂ) * I)‖
          ≤ (|y| ^ q / (Nat.factorial q : ℝ) * ‖iteratedDeriv (q + 1) f x‖) * (K / |y| ^ q) :=
            mul_le_mul hdbar hH (norm_nonneg _) (by positivity)
        _ = K * (‖iteratedDeriv (q + 1) f x‖ / (Nat.factorial q : ℝ)) := by
            field_simp [pow_ne_zero q hy_pos.ne']
        _ ≤ K * N := by gcongr; exact (div_le_self (norm_nonneg _)
            (by exact_mod_cast Nat.factorial_pos q)).trans hf_bd
        _ ≤ M := by nlinarith [mul_le_mul_of_nonneg_right h12 (mul_nonneg hK hN_nn)]
    · simp only [hy12, ↓reduceIte, hy_abs] at hdbar
      have hinv_pow : 1 / |y| ^ q ≤ 2 ^ q := by
        rw [div_le_iff₀ (pow_pos hy_pos q)]
        calc (1 : ℝ) = (1 / 2 : ℝ) ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
          _ ≤ 2 ^ q * |y| ^ q := by rw [mul_comm]; gcongr; exact (not_le.mp hy12).le
      have hsum_le : ∑ k ∈ Finset.range (q + 1),
          ‖iteratedDeriv k f x‖ * |y| ^ k / (Nat.factorial k : ℝ) ≤ N :=
        (Finset.sum_le_sum fun k hk ↦
          ((div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)).trans
            (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hy_pos.le hy_abs.le))).trans
            (hsup k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ q))
              x (Ioo_subset_Icc_self hx))).trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.le_succ (q + 1))) fun j hj _ ↦
                  hsup_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      have hdbar2 : ‖dbarAlmostAnalyticExt f ψ q x y‖ ≤ (1 + C_ψ) * N := by
        have ht1 : |y| ^ q / (Nat.factorial q : ℝ) * ‖iteratedDeriv (q + 1) f x‖ ≤ N :=
          (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one
            (by exact_mod_cast Nat.factorial_pos q)).mpr ((pow_le_one₀ hy_pos.le
              hy_abs.le).trans (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos q))))).trans
            hf_bd
        exact (hdbar.trans (add_le_add ht1 (mul_le_mul_of_nonneg_left hsum_le hC_nn))).trans_eq
          (by ring)
      calc ‖dbarAlmostAnalyticExt f ψ q x y‖ * ‖H ((x : ℂ) + (y : ℂ) * I)‖
          ≤ ((1 + C_ψ) * N) * (K * (1 / |y| ^ q)) :=
            mul_le_mul hdbar2 (hH.trans_eq (div_eq_mul_one_div K _)) (norm_nonneg _) (by positivity)
        _ ≤ ((1 + C_ψ) * N) * (K * 2 ^ q) := by gcongr
        _ = M := by ring
  have hS_fin := volume_strip_lt_top a b
  have hS_int := integrableOn_of_continuousOn_bound hS_open hS_fin
    ((continuous_dbarAlmostAnalyticExt_finReg hf hψ_diff).continuousOn.mul
      (hH_holo.continuousOn.comp continuous_ofReal_add_mul_I.continuousOn fun ⟨_, y⟩ ⟨_, hy⟩ ↦
        by rcases hy with h | h <;> simp [h.1.ne', h.2.ne])) hpt
  obtain ⟨hInt, hEq⟩ := dbar_mul_integrable_of_strip (F := fun x y ↦
      dbarAlmostAnalyticExt f ψ q x y * H ((x : ℂ) + (y : ℂ) * I))
    (fun _ _ ↦ dbar_mul_eq_zero_outside (fun x y ↦ H ((x : ℂ) + (y : ℂ) * I)) hf_supp hψ_supp)
    hS_int
  have hvol : volume.real S ≤ 2 * (b - a) := by
    refine ENNReal.toReal_le_of_le_ofReal (by linarith [sub_nonneg.mpr hab])
      ((measure_mono (Set.prod_mono Subset.rfl (union_subset
        (Ioo_subset_Ioo_right (by norm_num)) (Ioo_subset_Ioo_left (by norm_num))))).trans ?_)
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  refine ⟨hInt, ?_⟩
  calc ‖∫ p : ℝ × ℝ, dbarAlmostAnalyticExt f ψ q p.1 p.2 * H ((p.1 : ℂ) + (p.2 : ℂ) * I)‖
      = ‖∫ p in S, dbarAlmostAnalyticExt f ψ q p.1 p.2 * H ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ := by
          rw [hEq]
    _ ≤ ∫ _ in S, M := norm_integral_le_of_norm_le
        (integrableOn_const (hs := hS_fin.ne)) ((ae_restrict_mem hS_open.measurableSet).mono hpt)
    _ = volume.real S * M := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (2 * (b - a)) * M := mul_le_mul_of_nonneg_right hvol hM_nn
    _ = 2 * (1 + C_ψ) * 2 ^ q * K * (b - a) * N := by ring

end HelfferSjostrandFinReg

end Distribution
