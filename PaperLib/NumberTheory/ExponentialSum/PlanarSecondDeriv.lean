module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic

import PaperLib.NumberTheory.ExponentialSum.PlanarWeyl
import PaperLib.NumberTheory.ExponentialSum.PlanarNonstationary

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smoothed Two-Dimensional Second-Derivative Test

This module proves the smoothed two-dimensional van der Corput second-derivative test on boxes
of side length $r \ge 1$ via 2D Fejér–Weyl differencing, 2D Poisson summation, and 1D
non-stationary-phase integration by parts.

## Main results

* `PaperLib.ExponentialSum.norm_sum_exp_le_twoDim_secondDeriv`: smoothed 2D second-derivative
  test on boxes $[a, a + r] \times [c, c + r]$ with $r \ge 1$.

## References

* E. C. Titchmarsh, *On Epstein's Zeta-Function (I)*, Proc. London Math. Soc. (2) **36** (1934),
  485–500.
* S.-H. Min, *On the order of $\zeta(1/2 + it)$*, Trans. Amer. Math. Soc. **65** (1949), 448–472.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, LMS Lecture Note
  Series **126**, Cambridge Univ. Press (1991), Ch. 6.
-/

public section
noncomputable section

open scoped BigOperators Real ComplexConjugate Topology
open Complex MeasureTheory Set

namespace PaperLib.ExponentialSum

/-! ### Section 1: Hessian Cramer bounds and shift derivative helpers -/


private lemma cramer_hessian_lower_bound {a b d v₁ v₂ M det_min : ℝ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hd : |d| ≤ M) (hdet : det_min ≤ |a * d - b ^ 2|) :
    det_min * max |v₁| |v₂| ≤ 2 * M * max |a * v₁ + b * v₂| |b * v₁ + d * v₂| := by
  set y₁ := a * v₁ + b * v₂
  set y₂ := b * v₁ + d * v₂
  set ym := max |y₁| |y₂|
  have hy₁ : |y₁| ≤ ym := le_max_left _ _
  have hy₂ : |y₂| ≤ ym := le_max_right _ _
  have hv₁ : |a * d - b ^ 2| * |v₁| ≤ 2 * M * ym := by
    have hid : (a * d - b ^ 2) * v₁ = d * y₁ - b * y₂ := by simp only [y₁, y₂]; ring
    calc |a * d - b ^ 2| * |v₁| = |(a * d - b ^ 2) * v₁| := (abs_mul _ _).symm
      _ = |d * y₁ - b * y₂| := by rw [hid]
      _ ≤ |d * y₁| + |b * y₂| := abs_sub _ _
      _ = |d| * |y₁| + |b| * |y₂| := by rw [abs_mul, abs_mul]
      _ ≤ M * ym + M * ym := add_le_add
            (mul_le_mul hd hy₁ (abs_nonneg _) hM) (mul_le_mul hb hy₂ (abs_nonneg _) hM)
      _ = 2 * M * ym := by ring
  have hv₂ : |a * d - b ^ 2| * |v₂| ≤ 2 * M * ym := by
    have hid : (a * d - b ^ 2) * v₂ = a * y₂ - b * y₁ := by simp only [y₁, y₂]; ring
    calc |a * d - b ^ 2| * |v₂| = |(a * d - b ^ 2) * v₂| := (abs_mul _ _).symm
      _ = |a * y₂ - b * y₁| := by rw [hid]
      _ ≤ |a * y₂| + |b * y₁| := abs_sub _ _
      _ = |a| * |y₂| + |b| * |y₁| := by rw [abs_mul, abs_mul]
      _ ≤ M * ym + M * ym := add_le_add
            (mul_le_mul ha hy₂ (abs_nonneg _) hM) (mul_le_mul hb hy₁ (abs_nonneg _) hM)
      _ = 2 * M * ym := by ring
  have hmax : |a * d - b ^ 2| * max |v₁| |v₂| ≤ 2 * M * ym := by
    rcases le_max_iff.mp (le_refl (max |v₁| |v₂|)) with _ | _ <;>
      rcases max_cases |v₁| |v₂| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  exact (mul_le_mul_of_nonneg_right hdet (le_max_iff.mpr (Or.inl (abs_nonneg _)))).trans hmax

private lemma norm_iteratedFDeriv_sub_le_of_convex {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {j : ℕ} (hf : ContDiffOn ℝ (j + 1) f U)
    {M : ℝ} (hbd : ∀ q ∈ U, ‖iteratedFDeriv ℝ (j + 1) f q‖ ≤ M)
    {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U) :
    ‖iteratedFDeriv ℝ j f q - iteratedFDeriv ℝ j f p‖ ≤ M * ‖q - p‖ := by
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x := fun x hx ↦
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self j)
  have hfbd : ∀ x ∈ U, ‖fderiv ℝ (iteratedFDeriv ℝ j f) x‖ ≤ M := fun x hx ↦ by
    have hnorm : ‖fderiv ℝ (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ ℝ × ℝ) ℝ).symm.norm_map
        _).symm
    rw [hnorm]
    exact hbd x hx
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hfbd hUc hp hq


private lemma fderiv_diff_approx_hessian {g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hg : ContDiffOn ℝ 3 g U)
    {M₃ : ℝ} (hbd3 : ∀ q ∈ U, ‖iteratedFDeriv ℝ 3 g q‖ ≤ M₃)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) {k : ℝ × ℝ} (hpk : p₀ + k ∈ U) :
    ‖fderiv ℝ g (p₀ + k) - fderiv ℝ g p₀ - fderiv ℝ (fderiv ℝ g) p₀ k‖ ≤ M₃ * ‖k‖ ^ 2 := by
  let ψ : ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun s ↦
    fderiv ℝ g (p₀ + s • k) - s • fderiv ℝ (fderiv ℝ g) p₀ k
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p₀ + s • k ∈ U := fun s hs ↦ by
    have hcv := hUc.add_smul_sub_mem hp₀ hpk hs
    simpa only [add_sub_cancel_left] using hcv
  have hψ_d : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (fderiv ℝ (fderiv ℝ g) (p₀ + s • k) k - fderiv ℝ (fderiv ℝ g) p₀ k) s := by
    intro s hs
    have hcd : ContDiffAt ℝ 3 g (p₀ + s • k) := hg.contDiffAt (hU.mem_nhds (hseg s hs))
    have hfd_d : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (p₀ + s • k)) (p₀ + s • k) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ p₀ + t • k) k s := by
      convert ((hasDerivAt_id s).smul_const k).const_add p₀ using 1 <;> simp
    have hsub2 : HasDerivAt (fun t : ℝ ↦ t • fderiv ℝ (fderiv ℝ g) p₀ k)
        (fderiv ℝ (fderiv ℝ g) p₀ k) s := by
      convert (hasDerivAt_id s).smul_const (fderiv ℝ (fderiv ℝ g) p₀ k) using 1 <;> simp
    exact (hfd_d.comp_hasDerivAt s hline).sub hsub2
  have hbd_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ g) (p₀ + s • k) k - fderiv ℝ (fderiv ℝ g) p₀ k‖ ≤ M₃ * ‖k‖ ^ 2 := by
    intro s hs
    have hlin :
        fderiv ℝ (fderiv ℝ g) (p₀ + s • k) k - fderiv ℝ (fderiv ℝ g) p₀ k =
          (fderiv ℝ (fderiv ℝ g) (p₀ + s • k) - fderiv ℝ (fderiv ℝ g) p₀) k := by simp
    rw [hlin]
    have hdiff_2 : ‖fderiv ℝ (fderiv ℝ g) (p₀ + s • k) - fderiv ℝ (fderiv ℝ g) p₀‖ ≤
        M₃ * ‖(p₀ + s • k) - p₀‖ := by
      have hmvt := norm_iteratedFDeriv_sub_le_of_convex (j := 2) hU hUc hg hbd3 hp₀ (hseg s hs)
      refine le_trans ?_ hmvt
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hev :
          ((fderiv ℝ (fderiv ℝ g) (p₀ + s • k) - fderiv ℝ (fderiv ℝ g) p₀) u) v =
            (iteratedFDeriv ℝ 2 g (p₀ + s • k) - iteratedFDeriv ℝ 2 g p₀) ![u, v] := by
        simp only [sub_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hev]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring_nf; exact le_rfl
    have hM₃_nn : 0 ≤ M₃ := le_trans (norm_nonneg _) (hbd3 p₀ hp₀)
    have hsn : ‖(p₀ + s • k) - p₀‖ ≤ ‖k‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg k) hs.2
    calc ‖(fderiv ℝ (fderiv ℝ g) (p₀ + s • k) - fderiv ℝ (fderiv ℝ g) p₀) k‖
        ≤ ‖fderiv ℝ (fderiv ℝ g) (p₀ + s • k) - fderiv ℝ (fderiv ℝ g) p₀‖ * ‖k‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₃ * ‖(p₀ + s • k) - p₀‖) * ‖k‖ := by gcongr
      _ ≤ (M₃ * ‖k‖) * ‖k‖ := by gcongr
      _ = M₃ * ‖k‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Icc (0 : ℝ) 1)
    (fun s hs ↦ (hψ_d s hs).differentiableAt)
    (fun s hs ↦ by rw [(hψ_d s hs).deriv]; exact hbd_deriv s hs)
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hrearr :
      fderiv ℝ g (p₀ + k) - fderiv ℝ g p₀ - fderiv ℝ (fderiv ℝ g) p₀ k =
        fderiv ℝ g (p₀ + k) - fderiv ℝ (fderiv ℝ g) p₀ k - fderiv ℝ g p₀ := by abel
  rw [hrearr]
  simpa [ψ] using hmvt


private lemma iteratedFDeriv_sub_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {U : Set E}
    (hU : IsOpen U) :
    ∀ (j : ℕ), ContDiffOn ℝ j f U → ContDiffOn ℝ j g U → ∀ p ∈ U,
      iteratedFDeriv ℝ j (fun q ↦ f q - g q) p =
        iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j g p := by
  intro j
  induction j with
  | zero =>
    intro _ _ p _
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro hf hg p hp
    have hf_k : ContDiffOn ℝ k f U := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hg_k : ContDiffOn ℝ k g U := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hev : iteratedFDeriv ℝ k (fun q ↦ f q - g q) =ᶠ[𝓝 p]
        fun q ↦ iteratedFDeriv ℝ k f q - iteratedFDeriv ℝ k g q :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ ih hf_k hg_k q hq
    have hfd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) p :=
      (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
    have hfd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) p :=
      (hg.contDiffAt (hU.mem_nhds hp)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
      iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply]
    have hsub : fderiv ℝ (fun q ↦ iteratedFDeriv ℝ k f q - iteratedFDeriv ℝ k g q) p =
        fderiv ℝ (iteratedFDeriv ℝ k f) p - fderiv ℝ (iteratedFDeriv ℝ k g) p :=
      (hfd1.hasFDerivAt.sub hfd2.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, hsub]
    ext m
    simp [continuousMultilinearCurryLeftEquiv_symm_apply]


private lemma abs_iteratedDeriv_shift_mul_le {f₁ f₂ : ℝ → ℝ} {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r)
    {j : ℕ} (hj : j ≤ 3) (hf₁ : ContDiff ℝ j f₁) (hf₂ : ContDiff ℝ j f₂)
    (h1 : ∀ i ≤ j, ∀ x, |iteratedDeriv i f₁ x| ≤ B / r ^ i)
    (h2 : ∀ i ≤ j, ∀ x, |iteratedDeriv i f₂ x| ≤ B / r ^ i) (δ x : ℝ) :
    |iteratedDeriv j (fun t ↦ f₁ (t + δ) * f₂ t) x| ≤ 8 * B ^ 2 / r ^ j := by
  let g₁ : ℝ → ℝ := fun t ↦ f₁ (t + δ)
  have hg₁ : ContDiff ℝ j g₁ := hf₁.comp (contDiff_id.add contDiff_const)
  rw [show (fun t ↦ f₁ (t + δ) * f₂ t) = g₁ * f₂ from rfl,
    iteratedDeriv_mul hg₁.contDiffAt hf₂.contDiffAt]
  have h2j : (2 : ℝ) ^ j ≤ 8 :=
    (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
  have hterm : ∀ i ∈ Finset.range (j + 1),
      |↑(j.choose i) * iteratedDeriv i g₁ x * iteratedDeriv (j - i) f₂ x| ≤
        ↑(j.choose i) * (B ^ 2 / r ^ j) := fun i hi ↦ by
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have ha : |iteratedDeriv i g₁ x| ≤ B / r ^ i := by
      rw [congr_fun (iteratedDeriv_comp_add_const i f₁ δ) x]
      exact h1 i hij (x + δ)
    have hb : |iteratedDeriv (j - i) f₂ x| ≤ B / r ^ (j - i) := h2 (j - i) (by omega) x
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc ↑(j.choose i) * |iteratedDeriv i g₁ x| * |iteratedDeriv (j - i) f₂ x|
        ≤ ↑(j.choose i) * (B / r ^ i) * (B / r ^ (j - i)) := by gcongr
      _ = ↑(j.choose i) * (B ^ 2 / r ^ j) := by
          have hpow : r ^ i * r ^ (j - i) = r ^ j := by rw [← pow_add, Nat.add_sub_of_le hij]
          field_simp [hr.ne']; rw [← hpow]; ring
  calc |∑ i ∈ Finset.range (j + 1),
          ↑(j.choose i) * iteratedDeriv i g₁ x * iteratedDeriv (j - i) f₂ x|
      ≤ ∑ i ∈ Finset.range (j + 1),
          |↑(j.choose i) * iteratedDeriv i g₁ x * iteratedDeriv (j - i) f₂ x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), ↑(j.choose i) * (B ^ 2 / r ^ j) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (B ^ 2 / r ^ j) := by rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ j * (B ^ 2 / r ^ j) := by
        have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hsum]
    _ ≤ 8 * (B ^ 2 / r ^ j) := by gcongr
    _ = 8 * B ^ 2 / r ^ j := by ring


private lemma twoDim_secondDeriv_shift_bounds {c₁ C₁ C₂ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {a c r R_scale lam B_w : ℝ} (hr : 20 ≤ r)
    (hR : r ≤ min (1 / 2) (c₁ / (2 * C₁) / (24 * C₂)) * R_scale)
    (hlam_pos : 0 < lam) (hBw : 0 ≤ B_w)
    {w g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hBU : Icc (a - r / 2) (a + 3 * r / 2) ×ˢ Icc (c - r / 2) (c + 3 * r / 2) ⊆ U)
    (hw_cd : ContDiff ℝ 3 w)
    (hw_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → w (x, y) = 0)
    (hw_bd : ∀ j ≤ 3, ∀ x y,
      |iteratedDeriv j (fun t ↦ w (t, y)) x| ≤ B_w / r ^ j ∧
      |iteratedDeriv j (fun s ↦ w (x, s)) y| ≤ B_w / r ^ j)
    (hg_cd : ContDiffOn ℝ 5 g U)
    (hg_d2 : ∀ p ∈ U, ‖iteratedFDeriv ℝ 2 g p‖ ≤ C₁ * lam)
    (hg_det : ∀ p ∈ U, c₁ * lam ^ 2 ≤
      |iteratedDeriv 2 (fun t ↦ g (t, p.2)) p.1 *
        iteratedDeriv 2 (fun s ↦ g (p.1, s)) p.2 -
        (deriv (fun s ↦ deriv (fun t ↦ g (t, s)) p.1) p.2) ^ 2|)
    (hg_dj : ∀ j, 3 ≤ j → j ≤ 5 → ∀ p ∈ U, ‖iteratedFDeriv ℝ j g p‖ ≤ C₂ * lam / R_scale ^ (j - 2))
    {A₁ B₁ A₂ B₂ : ℤ} (hA₁ : (A₁ : ℝ) ≤ a) (hB₁ : a + r ≤ (B₁ : ℝ))
    (hA₂ : (A₂ : ℝ) ≤ c) (hB₂ : c + r ≤ (B₂ : ℝ))
    {K : ℕ} (hK_lam : (K : ℝ) ≤ min (1 / 8) (1 / (8 * (C₁ + 1))) / lam)
    (hK_r : (K : ℝ) ≤ r / 10)
    {k : ℤ × ℤ} (hk0 : k ≠ (0, 0)) (hk1 : k.1.natAbs ≤ 2 * K) (hk2 : k.2.natAbs ≤ 2 * K) :
    ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
        (w (m + k.1, n + k.2) * w (m, n) : ℂ) *
          cexp (2 * π * I * ((g (m + k.1, n + k.2) - g (m, n)) : ℂ))‖ ≤
      24 * ((1 + 20 * (4 / 3 * (2 * min (1 / 8) (1 / (8 * (C₁ + 1))) * C₂)) +
          60 * (4 / 3 * (2 * min (1 / 8) (1 / (8 * (C₁ + 1))) * C₂)) ^ 2 +
          30 * (4 / 3 * (2 * min (1 / 8) (1 / (8 * (C₁ + 1))) * C₂)) ^ 3) /
          (2 * π) ^ 3 * (4 / 3) ^ 3) * (8 * B_w ^ 2 / r) +
        max 1 ((1 + 20 * (2 * C₂ * min (1 / 2) (c₁ / (2 * C₁) / (24 * C₂)) / (c₁ / (2 * C₁))) +
            60 * (2 * C₂ * min (1 / 2) (c₁ / (2 * C₁) / (24 * C₂)) / (c₁ / (2 * C₁))) ^ 2 +
            30 * (2 * C₂ * min (1 / 2) (c₁ / (2 * C₁) / (24 * C₂)) / (c₁ / (2 * C₁))) ^ 3) /
          (2 * π) ^ 3) * (8 * B_w ^ 2 * r ^ 2 *
            min 1 (((r * (c₁ / (2 * C₁) / 2 * lam) *
              (max k.1.natAbs k.2.natAbs : ℝ)) ^ 3)⁻¹)) := by
  let c_min : ℝ := c₁ / (2 * C₁)
  let c_box : ℝ := min (1 / 2) (c_min / (24 * C₂))
  let c₀ : ℝ := min (1 / 8) (1 / (8 * (C₁ + 1)))
  have hc_min : 0 < c_min := by positivity
  have hc_box : 0 < c_box := by positivity
  have hc_box_half : c_box ≤ 1 / 2 := min_le_left _ _
  have hc_box_cmin : c_box ≤ c_min / (24 * C₂) := min_le_right _ _
  have hc₀_pos : 0 < c₀ := by positivity
  have hr_pos : 0 < r := by linarith
  have hr_ge1 : 1 ≤ r := by linarith
  have hR_pos : 0 < R_scale := by
    have : 0 < c_box * R_scale := by linarith
    exact pos_of_mul_pos_right this hc_box.le
  have hr_le_R : r ≤ R_scale := by
    have h1 : c_box * R_scale ≤ (1 / 2) * R_scale :=
      mul_le_mul_of_nonneg_right hc_box_half hR_pos.le
    linarith
  let kv : ℝ × ℝ := ((k.1 : ℝ), (k.2 : ℝ))
  let mk : ℝ := (max k.1.natAbs k.2.natAbs : ℝ)
  have hmk_pos : 1 ≤ mk := by
    have h1 : 1 ≤ max k.1.natAbs k.2.natAbs := by
      by_contra h
      have h0 : max k.1.natAbs k.2.natAbs = 0 := by omega
      exact hk0 (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
    dsimp only [mk]; exact_mod_cast h1
  have hmk_le_2K : mk ≤ 2 * (K : ℝ) := by
    have h1 : max k.1.natAbs k.2.natAbs ≤ 2 * K := max_le hk1 hk2
    dsimp only [mk]; exact_mod_cast h1
  have hkv_norm : ‖kv‖ = mk := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have ha1 : |(k.1 : ℝ)| = (k.1.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have ha2 : |(k.2 : ℝ)| = (k.2.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    dsimp only [mk]; rw [ha1, ha2, ← Nat.cast_max]
  have hkv_le_r : mk ≤ r / 5 := by linarith
  have hkv_le_lam : mk ≤ 2 * c₀ / lam := by
    calc mk ≤ 2 * (K : ℝ) := hmk_le_2K
      _ ≤ 2 * (c₀ / lam) := by gcongr
      _ = 2 * c₀ / lam := by ring
  let W : ℝ × ℝ → ℝ := fun p ↦ w (p.1 + kv.1, p.2 + kv.2) * w p
  let φ : ℝ × ℝ → ℝ := fun p ↦ g (p + kv) - g p
  let Uk : Set (ℝ × ℝ) := U ∩ (fun p ↦ p + kv) ⁻¹' U
  have hUk_open : IsOpen Uk := hU.inter (hU.preimage (continuous_id.add continuous_const))
  let Box : Set (ℝ × ℝ) := Icc a (a + r) ×ˢ Icc c (c + r)
  have hBox_U : ∀ p ∈ Box, p ∈ U ∧ p + kv ∈ U := fun p hp ↦ by
    have h1 : p ∈ Icc (a - r / 2) (a + 3 * r / 2) ×ˢ Icc (c - r / 2) (c + 3 * r / 2) :=
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hkv1 : |kv.1| ≤ r / 5 := by
      have : |kv.1| ≤ ‖kv‖ := le_max_left _ _
      linarith [hkv_norm]
    have hkv2 : |kv.2| ≤ r / 5 := by
      have : |kv.2| ≤ ‖kv‖ := le_max_right _ _
      linarith [hkv_norm]
    have h2 : p + kv ∈ Icc (a - r / 2) (a + 3 * r / 2) ×ˢ Icc (c - r / 2) (c + 3 * r / 2) := by
      rcases abs_le.mp hkv1 with ⟨hk1a, hk1b⟩
      rcases abs_le.mp hkv2 with ⟨hk2a, hk2b⟩
      simp only [Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    exact ⟨hBU h1, hBU h2⟩
  have hBUk : Box ⊆ Uk := fun p hp ↦ hBox_U p hp
  have hW_cd : ContDiff ℝ 3 W :=
    (hw_cd.comp ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))).mul
      hw_cd
  have hW_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → W (x, y) = 0 := fun x y hxy ↦ by
    simp [W, hw_supp x y hxy]
  have hW_bd : ∀ j ≤ 3, ∀ x y,
      |iteratedDeriv j (fun t ↦ W (t, y)) x| ≤ 8 * B_w ^ 2 / r ^ j ∧
      |iteratedDeriv j (fun s ↦ W (x, s)) y| ≤ 8 * B_w ^ 2 / r ^ j := fun j hj x y ↦
    ⟨abs_iteratedDeriv_shift_mul_le hBw hr_pos hj
        ((hw_cd.of_le (by exact_mod_cast hj)).comp (contDiff_id.prodMk contDiff_const))
        ((hw_cd.of_le (by exact_mod_cast hj)).comp (contDiff_id.prodMk contDiff_const))
        (fun i hi t ↦ (hw_bd i (by omega) t (y + kv.2)).1)
        (fun i hi t ↦ (hw_bd i (by omega) t y).1) kv.1 x,
     abs_iteratedDeriv_shift_mul_le hBw hr_pos hj
        ((hw_cd.of_le (by exact_mod_cast hj)).comp (contDiff_const.prodMk contDiff_id))
        ((hw_cd.of_le (by exact_mod_cast hj)).comp (contDiff_const.prodMk contDiff_id))
        (fun i hi s ↦ (hw_bd i (by omega) (x + kv.1) s).2)
        (fun i hi s ↦ (hw_bd i (by omega) x s).2) kv.2 y⟩
  have hφ_cd : ContDiffOn ℝ 4 φ Uk := by
    have hg4 : ContDiffOn ℝ 4 g U := hg_cd.of_le (by norm_num)
    have hshift : ContDiffOn ℝ 4 (fun p ↦ g (p + kv)) Uk :=
      hg4.comp (contDiff_id.add contDiff_const).contDiffOn fun p hp ↦ hp.2
    exact hshift.sub (hg4.mono Set.inter_subset_left)
  have hφ_iter : ∀ j ≤ 4, ∀ p ∈ Uk,
      iteratedFDeriv ℝ j φ p = iteratedFDeriv ℝ j g (p + kv) - iteratedFDeriv ℝ j g p := by
    intro j hj p hp
    have hg_j : ContDiffOn ℝ j g U := hg_cd.of_le (by exact_mod_cast (by omega : j ≤ 5))
    have hshift_j : ContDiffOn ℝ j (fun q ↦ g (q + kv)) Uk :=
      hg_j.comp (contDiff_id.add contDiff_const).contDiffOn fun q hq ↦ hq.2
    rw [iteratedFDeriv_sub_of_contDiffOn hUk_open j hshift_j (hg_j.mono Set.inter_subset_left) p hp,
      iteratedFDeriv_comp_add_right]
  have hφ_d1 : ∀ p ∈ Box, ‖fderiv ℝ φ p‖ ≤ 1 / 4 := by
    intro p hp
    have hsub : ‖fderiv ℝ φ p‖ ≤ ‖iteratedFDeriv ℝ 1 φ p‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [show fderiv ℝ φ p v = iteratedFDeriv ℝ 1 φ p (fun _ ↦ v) by rw [iteratedFDeriv_one_apply]]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp [Finset.prod_const]
    have hdiff : ‖iteratedFDeriv ℝ 1 φ p‖ ≤ C₁ * lam * ‖kv‖ := by
      rw [hφ_iter 1 (by omega) p (hBUk hp)]
      simpa using norm_iteratedFDeriv_sub_le_of_convex (j := 1) hU hUc (hg_cd.of_le (by norm_num))
        hg_d2 (hBox_U p hp).1 (hBox_U p hp).2
    refine hsub.trans (hdiff.trans ?_)
    rw [hkv_norm]
    calc C₁ * lam * mk ≤ C₁ * lam * (2 * c₀ / lam) := by gcongr
      _ = 2 * C₁ * c₀ := by field_simp [hlam_pos.ne']
      _ ≤ 2 * C₁ * (1 / (8 * (C₁ + 1))) := by gcongr; exact min_le_right _ _
      _ ≤ 1 / 4 := by
          rw [show 2 * C₁ * (1 / (8 * (C₁ + 1))) = (2 * C₁) / (8 * (C₁ + 1)) by ring,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hφ_dj_gen : ∀ j, 2 ≤ j → j ≤ 4 → ∀ p ∈ Box,
      ‖iteratedFDeriv ℝ j φ p‖ ≤ (C₂ * lam / R_scale ^ (j - 1)) * mk := by
    intro j hj2 hj4 p hp
    rw [hφ_iter j hj4 p (hBUk hp)]
    have hmvt := norm_iteratedFDeriv_sub_le_of_convex (j := j) hU hUc
      (hg_cd.of_le (by exact_mod_cast (by omega : j + 1 ≤ 5)))
      (fun q hq ↦ by simpa [Nat.add_sub_cancel] using hg_dj (j + 1) (by omega) (by omega) q hq)
      (hBox_U p hp).1 (hBox_U p hp).2
    simpa [add_sub_cancel_left, hkv_norm] using hmvt
  have hφ_d_off : ∀ j, 2 ≤ j → j ≤ 4 → ∀ p ∈ Box,
      ‖iteratedFDeriv ℝ j φ p‖ ≤ (2 * c₀ * C₂) / r ^ (j - 1) := by
    intro j hj2 hj4 p hp
    refine (hφ_dj_gen j hj2 hj4 p hp).trans ?_
    have hR_le : 1 / R_scale ^ (j - 1) ≤ 1 / r ^ (j - 1) :=
      one_div_le_one_div_of_le (pow_pos hr_pos _) (pow_le_pow_left₀ hr_pos.le hr_le_R _)
    calc (C₂ * lam / R_scale ^ (j - 1)) * mk
        = C₂ * lam * (1 / R_scale ^ (j - 1)) * mk := by ring
      _ ≤ C₂ * lam * (1 / r ^ (j - 1)) * mk := by gcongr
      _ = (C₂ * lam / r ^ (j - 1)) * mk := by ring
      _ ≤ (C₂ * lam / r ^ (j - 1)) * (2 * c₀ / lam) := by gcongr
      _ = (2 * c₀ * C₂) / r ^ (j - 1) := by field_simp [hlam_pos.ne']
  let Λk : ℝ := c_min / 2 * lam * mk
  have hΛk_pos : 0 < Λk := by positivity
  have hφ_d0 : ∀ j, 2 ≤ j → j ≤ 4 → ∀ p ∈ Box,
      ‖iteratedFDeriv ℝ j φ p‖ ≤ (2 * C₂ * c_box / c_min) * Λk / r ^ (j - 1) := by
    intro j hj2 hj4 p hp
    refine (hφ_dj_gen j hj2 hj4 p hp).trans ?_
    have h1R : 1 / R_scale ≤ c_box / r := by
      rw [div_le_div_iff₀ hR_pos hr_pos]; linarith
    have hRpow : 1 / R_scale ^ (j - 1) ≤ c_box / r ^ (j - 1) := by
      have hsplit_pow : 1 / R_scale ^ (j - 1) = (1 / R_scale) * (1 / R_scale ^ (j - 2)) := by
        have : j - 1 = 1 + (j - 2) := by omega
        rw [this, pow_add, pow_one]; ring
      have hpow2 : 1 / R_scale ^ (j - 2) ≤ 1 / r ^ (j - 2) :=
        one_div_le_one_div_of_le (pow_pos hr_pos _) (pow_le_pow_left₀ hr_pos.le hr_le_R _)
      calc 1 / R_scale ^ (j - 1) = (1 / R_scale) * (1 / R_scale ^ (j - 2)) := hsplit_pow
        _ ≤ (c_box / r) * (1 / r ^ (j - 2)) := by gcongr
        _ = c_box / r ^ (j - 1) := by
            have : j - 1 = 1 + (j - 2) := by omega
            rw [this, pow_add, pow_one]; ring
    calc (C₂ * lam / R_scale ^ (j - 1)) * mk
        ≤ (C₂ * lam * (c_box / r ^ (j - 1))) * mk := by
            rw [div_eq_mul_one_div]; gcongr
      _ = (2 * C₂ * c_box / c_min) * Λk / r ^ (j - 1) := by
            simp only [Λk]; field_simp [hc_min.ne']
  have hφ_lb :
      (∀ p ∈ Box, Λk ≤ |deriv (fun t ↦ φ (t, p.2)) p.1|) ∨
      (∀ p ∈ Box, Λk ≤ |deriv (fun s ↦ φ (p.1, s)) p.2|) := by
    let p₀ : ℝ × ℝ := (a + r / 2, c + r / 2)
    have hp₀_box : p₀ ∈ Box := by
      dsimp only [p₀, Box]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hp₀_U : p₀ ∈ U := (hBox_U p₀ hp₀_box).1
    have hp₀k_U : p₀ + kv ∈ U := (hBox_U p₀ hp₀_box).2
    have hapx : ‖fderiv ℝ g (p₀ + kv) - fderiv ℝ g p₀ - fderiv ℝ (fderiv ℝ g) p₀ kv‖ ≤
        (C₂ * lam / R_scale) * mk ^ 2 := by
      have h := fderiv_diff_approx_hessian hU hUc (hg_cd.of_le (by norm_num))
        (fun q hq ↦ hg_dj 3 (by norm_num) (by norm_num) q hq) hp₀_U hp₀k_U
      simpa [hkv_norm] using h
    have hapx_bd : (C₂ * lam / R_scale) * mk ^ 2 ≤ (c_min / 120) * lam * mk := by
      have h1R : 1 / R_scale ≤ c_box / r := by rw [div_le_div_iff₀ hR_pos hr_pos]; linarith
      calc (C₂ * lam / R_scale) * mk ^ 2
          ≤ (C₂ * lam * (c_box / r)) * (mk * (r / 5)) := by
              rw [div_eq_mul_one_div, sq]; gcongr
        _ = (C₂ * c_box / 5) * lam * mk := by field_simp [hr_pos.ne']
        _ ≤ (C₂ * (c_min / (24 * C₂)) / 5) * lam * mk := by gcongr
        _ = (c_min / 120) * lam * mk := by field_simp [hC₂.ne']; ring
    have h_var : ∀ p ∈ Box, ‖fderiv ℝ φ p - fderiv ℝ φ p₀‖ ≤ (c_min / 48) * lam * mk := by
      intro p hp
      have hsub : ‖fderiv ℝ φ p - fderiv ℝ φ p₀‖ ≤
        ‖iteratedFDeriv ℝ 1 φ p - iteratedFDeriv ℝ 1 φ p₀‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        rw [sub_apply,
          show fderiv ℝ φ p v = iteratedFDeriv ℝ 1 φ p (fun _ ↦ v) by
            rw [iteratedFDeriv_one_apply],
          show fderiv ℝ φ p₀ v = iteratedFDeriv ℝ 1 φ p₀ (fun _ ↦ v) by
            rw [iteratedFDeriv_one_apply]]
        have heq : (iteratedFDeriv ℝ 1 φ p) (fun _ ↦ v) - (iteratedFDeriv ℝ 1 φ p₀) (fun _ ↦ v) =
            (iteratedFDeriv ℝ 1 φ p - iteratedFDeriv ℝ 1 φ p₀) (fun _ ↦ v) := rfl
        rw [heq]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        simp [Finset.prod_const]
      have hBox_open_sub : ∃ V, IsOpen V ∧ Convex ℝ V ∧ Box ⊆ V ∧ V ⊆ Uk :=
        ⟨Ioo (a - r / 4) (a + 5 * r / 4) ×ˢ Ioo (c - r / 4) (c + 5 * r / 4),
          isOpen_Ioo.prod isOpen_Ioo, (convex_Ioo _ _).prod (convex_Ioo _ _),
          fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
            ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩,
          fun q hq ↦ by
            have hkv1 : |kv.1| ≤ r / 5 := by
              rw [← Real.norm_eq_abs]
              exact (le_max_left _ _).trans (by rw [← Prod.norm_def, hkv_norm]; exact hkv_le_r)
            have hkv2 : |kv.2| ≤ r / 5 := by
              rw [← Real.norm_eq_abs]
              exact (le_max_right _ _).trans (by rw [← Prod.norm_def, hkv_norm]; exact hkv_le_r)
            rcases abs_le.mp hkv1 with ⟨_, _⟩
            rcases abs_le.mp hkv2 with ⟨_, _⟩
            refine ⟨hBU ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
              ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩, hBU ?_⟩
            simp only [Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add]
            exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
              ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩⟩
      rcases hBox_open_sub with ⟨V, hVo, hVc, hBV, hVUk⟩
      have hM₂ : ∀ q ∈ V, ‖iteratedFDeriv ℝ 2 φ q‖ ≤ (C₂ * c_box * lam / r) * mk := fun q hq ↦ by
        rw [hφ_iter 2 (by omega) q (hVUk hq)]
        have hqU : q ∈ U ∧ q + kv ∈ U := hVUk hq
        have hmvt := norm_iteratedFDeriv_sub_le_of_convex (j :=
          2) hU hUc (hg_cd.of_le (by norm_num))
          (fun z hz ↦ hg_dj 3 (by norm_num) (by norm_num) z hz) hqU.1 hqU.2
        have h1R : 1 / R_scale ≤ c_box / r := by rw [div_le_div_iff₀ hR_pos hr_pos]; linarith
        simp only [Nat.reduceSub, pow_one] at hmvt
        refine hmvt.trans ?_
        rw [add_sub_cancel_left, hkv_norm]
        calc (C₂ * lam / R_scale) * mk ≤ (C₂ * lam * (c_box / r)) * mk := by
              rw [div_eq_mul_one_div]; gcongr
          _ = (C₂ * c_box * lam / r) * mk := by ring
      have hmvt_V := norm_iteratedFDeriv_sub_le_of_convex (j := 1) hVo hVc
        ((hφ_cd.mono hVUk).of_le (by norm_num)) hM₂ (hBV hp₀_box) (hBV hp)
      have hdist : ‖p - p₀‖ ≤ r / 2 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [Prod.fst_sub, Prod.snd_sub, p₀]
        exact max_le (abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
          (abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
      refine hsub.trans (hmvt_V.trans ?_)
      calc ((C₂ * c_box * lam / r) * mk) * ‖p - p₀‖
          ≤ ((C₂ * c_box * lam / r) * mk) * (r / 2) := by gcongr
        _ = (C₂ * c_box / 2) * lam * mk := by field_simp [hr_pos.ne']
        _ ≤ (C₂ * (c_min / (24 * C₂)) / 2) * lam * mk := by gcongr
        _ = (c_min / 48) * lam * mk := by field_simp [hC₂.ne']; ring
    have h_hess : c_min * lam * mk ≤
        max |fderiv ℝ (fderiv ℝ g) p₀ kv ((1 : ℝ), (0 : ℝ))|
          |fderiv ℝ (fderiv ℝ g) p₀ kv ((0 : ℝ), (1 : ℝ))| := by
      let ha := iteratedDeriv 2 (fun t ↦ g (t, p₀.2)) p₀.1
      let hb := deriv (fun s ↦ deriv (fun t ↦ g (t, s)) p₀.1) p₀.2
      let hd := iteratedDeriv 2 (fun s ↦ g (p₀.1, s)) p₀.2
      have hcd2 : ContDiffOn ℝ 2 g U := hg_cd.of_le (by norm_num)
      have hha_eq : ha = fderiv ℝ (fderiv ℝ g) p₀ ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
        dsimp only [ha]
        rw [iteratedDeriv_slice_fst_eq hU hcd2 (j := 2) le_rfl hp₀_U, iteratedFDeriv_two_apply]
      have hhd_eq : hd = fderiv ℝ (fderiv ℝ g) p₀ ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
        dsimp only [hd]
        rw [iteratedDeriv_slice_snd_eq hU hcd2 (j := 2) le_rfl hp₀_U, iteratedFDeriv_two_apply]
      have hhb_eq : hb = fderiv ℝ (fderiv ℝ g) p₀ ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
        hessian_mixed_eq hU hcd2 hp₀_U
      have hsym : fderiv ℝ (fderiv ℝ g) p₀ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) = hb := by
        rw [hhb_eq]
        exact ((hg_cd.contDiffAt (hU.mem_nhds hp₀_U)).isSymmSndFDerivAt (by norm_num)).eq _ _
      have hkv_decomp : kv = kv.1 • ((1 : ℝ), (0 : ℝ)) + kv.2 • ((0 : ℝ), (1 : ℝ)) :=
        Prod.ext (by simp) (by simp)
      have hv1 : fderiv ℝ (fderiv ℝ g) p₀ kv ((1 : ℝ), (0 : ℝ)) = ha * kv.1 + hb * kv.2 := by
        conv_lhs => rw [hkv_decomp, map_add, map_smul, map_smul]
        simp only [add_apply, smul_apply, smul_eq_mul, ← hha_eq, ← hhb_eq]
        ring
      have hv2 : fderiv ℝ (fderiv ℝ g) p₀ kv ((0 : ℝ), (1 : ℝ)) = hb * kv.1 + hd * kv.2 := by
        conv_lhs => rw [hkv_decomp, map_add, map_smul, map_smul]
        simp only [add_apply, smul_apply, smul_eq_mul, hsym, ← hhd_eq]
        ring
      rw [hv1, hv2]
      have hba : |ha| ≤ C₁ * lam :=
        (norm_iteratedDeriv_slice_fst_le hU hcd2 (j := 2) le_rfl hp₀_U).trans (hg_d2 p₀ hp₀_U)
      have hbd_d : |hd| ≤ C₁ * lam :=
        (norm_iteratedDeriv_slice_snd_le hU hcd2 (j := 2) le_rfl hp₀_U).trans (hg_d2 p₀ hp₀_U)
      have hbb : |hb| ≤ C₁ * lam := by
        rw [hhb_eq, ← Real.norm_eq_abs]
        have h2 : fderiv ℝ (fderiv ℝ g) p₀ ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
            iteratedFDeriv ℝ 2 g p₀ ![((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))] := by
          simp [iteratedFDeriv_two_apply]
        rw [h2]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        have hnorm : (∏ i : Fin 2, ‖![((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))] i‖) = 1 := by
          rw [Fin.prod_univ_two]; simp [Prod.norm_def]
        rw [hnorm, mul_one]
        exact hg_d2 p₀ hp₀_U
      have hcr := cramer_hessian_lower_bound (v₁ := kv.1) (v₂ := kv.2)
        (by positivity) hba hbb hbd_d (hg_det p₀ hp₀_U)
      have hmax_kv : max |kv.1| |kv.2| = mk := by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Prod.norm_def, hkv_norm]
      rw [hmax_kv] at hcr
      calc c_min * lam * mk = (c₁ * lam ^ 2 * mk) / (2 * C₁ * lam) := by
            simp only [c_min]; field_simp [hC₁.ne', hlam_pos.ne']
        _ ≤ (2 * (C₁ * lam) * max |ha * kv.1 + hb * kv.2| |hb * kv.1 + hd * kv.2|) /
              (2 * C₁ * lam) := by gcongr
        _ = max |ha * kv.1 + hb * kv.2| |hb * kv.1 + hd * kv.2| := by
            field_simp [hC₁.ne', hlam_pos.ne']
    have hfd_p₀ : fderiv ℝ φ p₀ = fderiv ℝ g (p₀ + kv) - fderiv ℝ g p₀ := by
      have hd1 : DifferentiableAt ℝ (fun q ↦ g (q + kv)) p₀ := by
        have h := (hg_cd.contDiffAt (hU.mem_nhds hp₀k_U)).differentiableAt (by norm_num)
        exact h.comp p₀ (differentiableAt_id.add (differentiableAt_const _))
      have hd2 : DifferentiableAt ℝ g p₀ :=
        (hg_cd.contDiffAt (hU.mem_nhds hp₀_U)).differentiableAt (by norm_num)
      rw [show φ = (fun q ↦ g (q + kv)) - g from rfl, fderiv_sub hd1 hd2,
        fderiv_comp_add_right]
    have h_op_diff : ∀ p ∈ Box,
        ‖fderiv ℝ φ p - fderiv ℝ (fderiv ℝ g) p₀ kv‖ ≤ (c_min / 30) * lam * mk := by
      intro p hp
      have h12 : ‖fderiv ℝ φ p - fderiv ℝ (fderiv ℝ g) p₀ kv‖ ≤
          ‖fderiv ℝ φ p - fderiv ℝ φ p₀‖ + ‖fderiv ℝ φ p₀ - fderiv ℝ (fderiv ℝ g) p₀ kv‖ := by
        calc _ = ‖(fderiv ℝ φ p - fderiv ℝ φ p₀) +
                  (fderiv ℝ φ p₀ - fderiv ℝ (fderiv ℝ g) p₀ kv)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h2' : ‖fderiv ℝ φ p₀ - fderiv ℝ (fderiv ℝ g) p₀ kv‖ ≤ (c_min / 120) * lam * mk := by
        rw [hfd_p₀]; exact hapx.trans hapx_bd
      calc ‖fderiv ℝ φ p - fderiv ℝ (fderiv ℝ g) p₀ kv‖
          ≤ ‖fderiv ℝ φ p - fderiv ℝ φ p₀‖ + ‖fderiv ℝ φ p₀ - fderiv ℝ (fderiv ℝ g) p₀ kv‖ := h12
        _ ≤ (c_min / 48) * lam * mk + (c_min / 120) * lam * mk := add_le_add (h_var p hp) h2'
        _ = (7 / 240) * (c_min * lam * mk) := by ring
        _ ≤ (1 / 30) * (c_min * lam * mk) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (c_min / 30) * lam * mk := by ring
    have hbound : (c_min / 2) * lam * mk ≤ (c_min * lam * mk) - (c_min / 30) * lam * mk := by
      rw [show (c_min / 2) * lam * mk = (1 / 2) * (c_min * lam * mk) by ring,
        show c_min * lam * mk - (c_min / 30) * lam * mk = (29 / 30) * (c_min * lam * mk) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rcases le_max_iff.mp h_hess with h1 | h2
    · left
      intro p hp
      rw [fderiv_slice_fst_eq hUk_open (hφ_cd.of_le (by norm_num)) (hBUk hp)]
      have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by rw [Prod.norm_def]; norm_num
      have hdiff : |fderiv ℝ φ p ((1 : ℝ), (0 : ℝ)) -
          fderiv ℝ (fderiv ℝ g) p₀ kv ((1 : ℝ), (0 : ℝ))| ≤ (c_min / 30) * lam * mk := by
        calc _ = ‖(fderiv ℝ φ p - fderiv ℝ (fderiv ℝ g) p₀ kv) ((1 : ℝ), (0 : ℝ))‖ := by
                rw [Real.norm_eq_abs, sub_apply]
          _ ≤ ‖fderiv ℝ φ p - fderiv ℝ (fderiv ℝ g) p₀ kv‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((c_min / 30) * lam * mk) * 1 := by
                rw [h10]; exact mul_le_mul_of_nonneg_right (h_op_diff p hp) zero_le_one
          _ = (c_min / 30) * lam * mk := mul_one _
      have htri := abs_sub_abs_le_abs_sub (fderiv ℝ (fderiv ℝ g) p₀ kv ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ φ p ((1 : ℝ), (0 : ℝ)))
      rw [abs_sub_comm] at htri
      simp only [Λk]; linarith
    · right
      intro p hp
      rw [fderiv_slice_snd_eq hUk_open (hφ_cd.of_le (by norm_num)) (hBUk hp)]
      have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by rw [Prod.norm_def]; norm_num
      have hdiff : |fderiv ℝ φ p ((0 : ℝ), (1 : ℝ)) -
          fderiv ℝ (fderiv ℝ g) p₀ kv ((0 : ℝ), (1 : ℝ))| ≤ (c_min / 30) * lam * mk := by
        calc _ = ‖(fderiv ℝ φ p - fderiv ℝ (fderiv ℝ g) p₀ kv) ((0 : ℝ), (1 : ℝ))‖ := by
                rw [Real.norm_eq_abs, sub_apply]
          _ ≤ ‖fderiv ℝ φ p - fderiv ℝ (fderiv ℝ g) p₀ kv‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((c_min / 30) * lam * mk) * 1 := by
                rw [h01]; exact mul_le_mul_of_nonneg_right (h_op_diff p hp) zero_le_one
          _ = (c_min / 30) * lam * mk := mul_one _
      have htri := abs_sub_abs_le_abs_sub (fderiv ℝ (fderiv ℝ g) p₀ kv ((0 : ℝ), (1 : ℝ)))
        (fderiv ℝ φ p ((0 : ℝ), (1 : ℝ)))
      rw [abs_sub_comm] at htri
      simp only [Λk]; linarith
  have hmain := twoDim_smoothed_phase_nonstationary_sum_bound (W := W) (φ := φ)
    hr_ge1 (by positivity) (by positivity) hΛk_pos (by positivity)
    hUk_open hBUk hW_cd hW_supp hW_bd hφ_cd hφ_d1 hφ_d_off hφ_lb hφ_d0 hA₁ hB₁ hA₂ hB₂
  refine (le_of_eq (by
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp [W, φ, kv])).trans (hmain.trans ?_)
  refine add_le_add (le_of_eq (by simp [c₀])) ?_
  set C₀ : ℝ :=
    (1 + 20 * (2 * C₂ * c_box / c_min) + 60 * (2 * C₂ * c_box / c_min) ^ 2 +
      30 * (2 * C₂ * c_box / c_min) ^ 3) / (2 * π) ^ 3
  have h1_le : 1 ≤ max 1 C₀ := le_max_left _ _
  have hC₀_le : C₀ ≤ max 1 C₀ := le_max_right _ _
  calc min (r ^ 2 * (8 * B_w ^ 2)) (C₀ * (8 * B_w ^ 2 / (r * Λk ^ 3)))
      ≤ min (max 1 C₀ * (8 * B_w ^ 2 * r ^ 2))
          (max 1 C₀ * (8 * B_w ^ 2 / (r * Λk ^ 3))) := by
        refine le_min ?_ ?_
        · exact (min_le_left _ _).trans
            (le_mul_of_one_le_left (by positivity) h1_le |>.trans_eq' (by ring))
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hC₀_le (by positivity))
    _ = max 1 C₀ * min (8 * B_w ^ 2 * r ^ 2) (8 * B_w ^ 2 / (r * Λk ^ 3)) :=
        (mul_min_of_nonneg _ _ (by positivity)).symm
    _ = max 1 C₀ * (8 * B_w ^ 2 * r ^ 2 *
          min 1 (((r * (c₁ / (2 * C₁) / 2 * lam) *
            (max k.1.natAbs k.2.natAbs : ℝ)) ^ 3)⁻¹)) := by
        congr 1
        have hr2_nn : 0 ≤ 8 * B_w ^ 2 * r ^ 2 := by positivity
        rw [mul_min_of_nonneg _ _ hr2_nn, mul_one]
        congr 1
        simp only [Λk, c_min, mk]
        field_simp [hr_pos.ne', hlam_pos.ne', hmk_pos]

private lemma twoDim_secondDeriv_alg_comb {c₀ C_off C₀ c_min r K lam : ℝ}
    (hc₀ : 0 < c₀) (hC_off : 0 ≤ C_off) (hC₀ : 0 ≤ C₀) (hc_min : 0 < c_min)
    (hr : 1 ≤ r) (hK : 0 < K) (hlam : 0 < lam)
    (hr2_K2 : r ^ 2 / K ^ 2 ≤ (4 / c₀ ^ 2 + 400) * (r ^ 2 * lam ^ 2 + 1)) :
    9 * ((3 * r) ^ 2 / K ^ 2) *
        (16 * r ^ 2 + 25 * K ^ 2 * (C_off * 8 / r) + C₀ * 8 * 36 / (c_min / 2) ^ 2 / lam ^ 2) ≤
      9 * (9 * ((4 / c₀ ^ 2 + 400) * (16 * 8 + 25 * (C_off * 8) +
        2 * C₀ * 8 * 36 / (c_min / 2) ^ 2))) * (r ^ 2 * lam + r + 1 / lam) ^ 2 := by
  set S : ℝ := r ^ 2 * lam + r + 1 / lam
  set D : ℝ := C₀ * 8 * 36 / (c_min / 2) ^ 2
  set A : ℝ := 4 / c₀ ^ 2 + 400
  have hD_nn : 0 ≤ D := by positivity
  have hA_ge1 : 1 ≤ A := by simp only [A]; linarith [show 0 ≤ 4 / c₀ ^ 2 by positivity]
  have h1 :
      9 * ((3 * r) ^ 2 / K ^ 2) *
          (16 * r ^ 2 + 25 * K ^ 2 * (C_off * 8 / r) + D / lam ^ 2) =
        81 * ((r ^ 2 / K ^ 2) * (16 * r ^ 2 + D / lam ^ 2) + 25 * (C_off * 8) * r) := by
    field_simp [hK.ne', show r ≠ 0 by linarith]; ring
  have hid : (r ^ 2 * lam ^ 2 + 1) * (r ^ 2 + 1 / lam ^ 2) =
      (r ^ 2 * lam) ^ 2 + 2 * r ^ 2 + (1 / lam) ^ 2 := by
    field_simp [hlam.ne']; ring
  have hle_S : (r ^ 2 * lam) ^ 2 + 2 * r ^ 2 + (1 / lam) ^ 2 ≤ 2 * S ^ 2 := by
    have hsq : (r ^ 2 * lam) ^ 2 + r ^ 2 + (1 / lam) ^ 2 ≤ S ^ 2 := by
      simp only [S]
      nlinarith [show 0 ≤ r ^ 2 * lam by positivity, show 0 ≤ r by linarith,
        show 0 ≤ 1 / lam by positivity]
    have hnn : 0 ≤ (r ^ 2 * lam) ^ 2 + (1 / lam) ^ 2 := by positivity
    linarith
  have h3 : (r ^ 2 * lam ^ 2 + 1) * (16 * r ^ 2 + D / lam ^ 2) ≤ (32 + 2 * D) * S ^ 2 := by
    have ha : (r ^ 2 * lam ^ 2 + 1) * (16 * r ^ 2) ≤
        16 * ((r ^ 2 * lam ^ 2 + 1) * (r ^ 2 + 1 / lam ^ 2)) := by
      nlinarith [show 0 ≤ (r ^ 2 * lam ^ 2 + 1) * (1 / lam ^ 2) by positivity]
    have hb : (r ^ 2 * lam ^ 2 + 1) * (D / lam ^ 2) ≤
        D * ((r ^ 2 * lam ^ 2 + 1) * (r ^ 2 + 1 / lam ^ 2)) := by
      rw [show (r ^ 2 * lam ^ 2 + 1) * (D / lam ^ 2) =
          D * ((r ^ 2 * lam ^ 2 + 1) * (1 / lam ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)) hD_nn
    calc (r ^ 2 * lam ^ 2 + 1) * (16 * r ^ 2 + D / lam ^ 2)
        ≤ (16 + D) * ((r ^ 2 * lam ^ 2 + 1) * (r ^ 2 + 1 / lam ^ 2)) := by linarith
      _ = (16 + D) * ((r ^ 2 * lam) ^ 2 + 2 * r ^ 2 + (1 / lam) ^ 2) := by rw [hid]
      _ ≤ (16 + D) * (2 * S ^ 2) := mul_le_mul_of_nonneg_left hle_S (by positivity)
      _ = (32 + 2 * D) * S ^ 2 := by ring
  have hr_S : r ≤ S ^ 2 := by
    have hr1 : r ≤ r ^ 2 := by nlinarith
    have hr2 : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith)
      (by simp only [S]; linarith [show 0 ≤ r ^ 2 * lam by positivity,
        show 0 ≤ 1 / lam by positivity]) 2
    linarith
  have h23 :
      (r ^ 2 / K ^ 2) * (16 * r ^ 2 + D / lam ^ 2) + 25 * (C_off * 8) * r ≤
        A * (16 * 8 + 25 * (C_off * 8) + 2 * D) * S ^ 2 := by
    have hp1 : (r ^ 2 / K ^ 2) * (16 * r ^ 2 + D / lam ^ 2) ≤ A * (32 + 2 * D) * S ^ 2 := by
      calc (r ^ 2 / K ^ 2) * (16 * r ^ 2 + D / lam ^ 2)
          ≤ (A * (r ^ 2 * lam ^ 2 + 1)) * (16 * r ^ 2 + D / lam ^ 2) :=
            mul_le_mul_of_nonneg_right hr2_K2 (by positivity)
        _ = A * ((r ^ 2 * lam ^ 2 + 1) * (16 * r ^ 2 + D / lam ^ 2)) := by ring
        _ ≤ A * ((32 + 2 * D) * S ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = A * (32 + 2 * D) * S ^ 2 := by ring
    have hp2 : 25 * (C_off * 8) * r ≤ A * (25 * (C_off * 8)) * S ^ 2 := by
      calc 25 * (C_off * 8) * r ≤ 25 * (C_off * 8) * S ^ 2 :=
            mul_le_mul_of_nonneg_left hr_S (by positivity)
        _ ≤ A * (25 * (C_off * 8)) * S ^ 2 := by
            have : 25 * (C_off * 8) ≤ A * (25 * (C_off * 8)) :=
              le_mul_of_one_le_left (by positivity) hA_ge1
            exact mul_le_mul_of_nonneg_right this (by positivity)
    have hp3 : A * (32 + 2 * D) * S ^ 2 ≤ A * (16 * 8 + 2 * D) * S ^ 2 := by
      have : 32 + 2 * D ≤ 16 * 8 + 2 * D := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
        (by positivity)
    calc (r ^ 2 / K ^ 2) * (16 * r ^ 2 + D / lam ^ 2) + 25 * (C_off * 8) * r
        ≤ A * (32 + 2 * D) * S ^ 2 + A * (25 * (C_off * 8)) * S ^ 2 := add_le_add hp1 hp2
      _ ≤ A * (16 * 8 + 2 * D) * S ^ 2 + A * (25 * (C_off * 8)) * S ^ 2 := by gcongr
      _ = A * (16 * 8 + 25 * (C_off * 8) + 2 * D) * S ^ 2 := by ring
  rw [h1]
  calc 81 * ((r ^ 2 / K ^ 2) * (16 * r ^ 2 + D / lam ^ 2) + 25 * (C_off * 8) * r)
      ≤ 81 * (A * (16 * 8 + 25 * (C_off * 8) + 2 * D) * S ^ 2) :=
        mul_le_mul_of_nonneg_left h23 (by norm_num)
    _ = 9 * (9 * ((4 / c₀ ^ 2 + 400) * (16 * 8 + 25 * (C_off * 8) +
          2 * C₀ * 8 * 36 / (c_min / 2) ^ 2))) * S ^ 2 := by dsimp only [A, D]; ring

/-- **Smoothed 2D van der Corput second-derivative test**: on a box `[a, a + r] × [c, c + r]` of
side length `r ≥ 1` with `r ≤ c_box · R_scale`, a `C³` weight `w` supported in the box with
`x`- and `y`-derivatives up to order `3` bounded by `B_w / r ^ j`, and a `C⁵` phase `g` on a
convex open neighborhood with Hessian norm `≤ C₁ · lam`, Hessian determinant `≥ c₁ · lam²`, and
higher derivatives (`j = 3, 4, 5`) bounded by `C₂ · lam / R_scale ^ (j - 2)`, the exponential sum
over `[M₁, M₂] × [N₁, N₂]` satisfies
`‖∑_{m, n} w(m, n) e(g(m, n))‖ ≤ C_bd · B_w · (r² · lam + r + 1 / lam)`. -/
theorem norm_sum_exp_le_twoDim_secondDeriv {c₁ C₁ C₂ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C_bd : ℝ, 0 < C_bd ∧ ∀ (a c r R_scale lam B_w : ℝ),
      1 ≤ r →
      r ≤ min (1 / 2) (c₁ / (2 * C₁) / (24 * C₂)) * R_scale →
      0 < lam → lam ≤ 1 →
      0 ≤ B_w →
      ∀ (w g : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)),
        IsOpen U → Convex ℝ U →
        Icc (a - r / 2) (a + 3 * r / 2) ×ˢ Icc (c - r / 2) (c + 3 * r / 2) ⊆ U →
        ContDiff ℝ 3 w →
        (∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → w (x, y) = 0) →
        (∀ j ≤ 3, ∀ x y,
          |iteratedDeriv j (fun t ↦ w (t, y)) x| ≤ B_w / r ^ j ∧
          |iteratedDeriv j (fun s ↦ w (x, s)) y| ≤ B_w / r ^ j) →
        ContDiffOn ℝ 5 g U →
        (∀ p ∈ U, ‖iteratedFDeriv ℝ 2 g p‖ ≤ C₁ * lam) →
        (∀ p ∈ U, c₁ * lam ^ 2 ≤
          |iteratedDeriv 2 (fun t ↦ g (t, p.2)) p.1 *
            iteratedDeriv 2 (fun s ↦ g (p.1, s)) p.2 -
            (deriv (fun s ↦ deriv (fun t ↦ g (t, s)) p.1) p.2) ^ 2|) →
        (∀ j, 3 ≤ j → j ≤ 5 → ∀ p ∈ U, ‖iteratedFDeriv ℝ j g p‖ ≤ C₂ * lam / R_scale ^ (j - 2)) →
        ∀ (M₁ M₂ N₁ N₂ : ℤ),
          (M₁ : ℝ) ≤ a → a + r ≤ (M₂ : ℝ) →
          (N₁ : ℝ) ≤ c → c + r ≤ (N₂ : ℝ) →
          ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ))‖ ≤
            C_bd * B_w * (r ^ 2 * lam + r + 1 / lam) := by
  let c_min : ℝ := c₁ / (2 * C₁)
  let c_box : ℝ := min (1 / 2) (c_min / (24 * C₂))
  let c₀ : ℝ := min (1 / 8) (1 / (8 * (C₁ + 1)))
  let C_off : ℝ :=
    24 * ((1 + 20 * (4 / 3 * (2 * c₀ * C₂)) + 60 * (4 / 3 * (2 * c₀ * C₂)) ^ 2 +
      30 * (4 / 3 * (2 * c₀ * C₂)) ^ 3) / (2 * π) ^ 3 * (4 / 3) ^ 3)
  let C₀ : ℝ :=
    max 1 ((1 + 20 * (2 * C₂ * c_box / c_min) + 60 * (2 * C₂ * c_box / c_min) ^ 2 +
      30 * (2 * C₂ * c_box / c_min) ^ 3) / (2 * π) ^ 3)
  let C_sq : ℝ :=
    max ((320 + 16 / c₀) ^ 2)
      (9 * (9 * ((4 / c₀ ^ 2 + 400) * (16 * 8 + 25 * (C_off * 8) +
        2 * C₀ * 8 * 36 / (c_min / 2) ^ 2))))
  let C_bd : ℝ := Real.sqrt C_sq + 1
  refine ⟨C_bd, by positivity, ?_⟩
  intro a c r R_scale lam B_w hr hR hlam_pos hlam_le hBw w g U hU hUc hBU
    hw_cd hw_supp hw_bd hg_cd hg_d2 hg_det hg_dj M₁ M₂ N₁ N₂ hM₁ hM₂ hN₁ hN₂
  have hc_min : 0 < c_min := by positivity
  have hc₀ : 0 < c₀ := by positivity
  have hC_sq_pos : 0 < C_sq := by positivity
  have hC_bd_sq : Real.sqrt C_sq ≤ C_bd := by linarith
  let A₁ : ℤ := Int.floor a
  let B₁ : ℤ := Int.ceil (a + r)
  let A₂ : ℤ := Int.floor c
  let B₂ : ℤ := Int.ceil (c + r)
  have hA₁ : (A₁ : ℝ) ≤ a := Int.floor_le a
  have hB₁ : a + r ≤ (B₁ : ℝ) := Int.le_ceil (a + r)
  have hA₂ : (A₂ : ℝ) ≤ c := Int.floor_le c
  have hB₂ : c + r ≤ (B₂ : ℝ) := Int.le_ceil (c + r)
  have hA₁_ge : M₁ ≤ A₁ := Int.le_floor.mpr hM₁
  have hB₁_le : B₁ ≤ M₂ := Int.ceil_le.mpr hM₂
  have hA₂_ge : N₁ ≤ A₂ := Int.le_floor.mpr hN₁
  have hB₂_le : B₂ ≤ N₂ := Int.ceil_le.mpr hN₂
  have hsum_eq :
      ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
          (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ)) =
        ∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
          (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ)) := by
    have hsub1 : Finset.Icc A₁ B₁ ⊆ Finset.Icc M₁ M₂ := Finset.Icc_subset_Icc hA₁_ge hB₁_le
    have hsub2 : Finset.Icc A₂ B₂ ⊆ Finset.Icc N₁ N₂ := Finset.Icc_subset_Icc hA₂_ge hB₂_le
    rw [← Finset.sum_subset hsub1]
    · refine Finset.sum_congr rfl fun m _hm ↦ ?_
      rw [← Finset.sum_subset hsub2]
      intro n _ hn_not
      have hnot : (n : ℝ) ∉ Icc c (c + r) := fun hmem ↦ by
        apply hn_not; simp only [Finset.mem_Icc]
        exact ⟨Int.cast_le.mp (hA₂.trans hmem.1), Int.cast_le.mp (hmem.2.trans (Int.le_ceil _))⟩
      rw [hw_supp m n (Or.inr hnot)]
      simp only [Complex.ofReal_zero, zero_mul]
    · intro m _ hm_not
      have hnot : (m : ℝ) ∉ Icc a (a + r) := fun hmem ↦ by
        apply hm_not; simp only [Finset.mem_Icc]
        exact ⟨Int.cast_le.mp (hA₁.trans hmem.1), Int.cast_le.mp (hmem.2.trans (Int.le_ceil _))⟩
      exact Finset.sum_eq_zero fun n _ ↦ by
        rw [hw_supp m n (Or.inl hnot)]; simp only [Complex.ofReal_zero, zero_mul]
  rw [hsum_eq]
  have hlen1 : (B₁ : ℝ) - (A₁ : ℝ) ≤ 3 * r := by
    have h1 : (B₁ : ℝ) < a + r + 1 := Int.ceil_lt_add_one (a + r)
    have h2 : a - 1 < (A₁ : ℝ) := Int.sub_one_lt_floor a
    linarith
  have hlen2 : (B₂ : ℝ) - (A₂ : ℝ) ≤ 3 * r := by
    have h1 : (B₂ : ℝ) < c + r + 1 := Int.ceil_lt_add_one (c + r)
    have h2 : c - 1 < (A₂ : ℝ) := Int.sub_one_lt_floor c
    linarith
  have hA₁B₁ : A₁ ≤ B₁ := by exact_mod_cast (by linarith : (A₁ : ℝ) ≤ (B₁ : ℝ))
  have hA₂B₂ : A₂ ≤ B₂ := by exact_mod_cast (by linarith : (A₂ : ℝ) ≤ (B₂ : ℝ))
  have hcard1 : ((Finset.Icc A₁ B₁).card : ℝ) ≤ 4 * r := by
    rw [Int.card_Icc]
    have h1 : (B₁ + 1 - A₁).toNat = B₁ + 1 - A₁ := by omega
    have : ((B₁ + 1 - A₁).toNat : ℝ) = (B₁ : ℝ) + 1 - (A₁ : ℝ) := by exact_mod_cast h1
    rw [this]; linarith
  have hcard2 : ((Finset.Icc A₂ B₂).card : ℝ) ≤ 4 * r := by
    rw [Int.card_Icc]
    have h1 : (B₂ + 1 - A₂).toNat = B₂ + 1 - A₂ := by omega
    have : ((B₂ + 1 - A₂).toNat : ℝ) = (B₂ : ℝ) + 1 - (A₂ : ℝ) := by exact_mod_cast h1
    rw [this]; linarith
  have htriv :
      ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
          (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ))‖ ≤ 16 * r ^ 2 * B_w := by
    calc _ ≤ ∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
              ‖(w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _m ∈ Finset.Icc A₁ B₁, ∑ _n ∈ Finset.Icc A₂ B₂, B_w := by
            refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
            have hW0 : |w (m, n)| ≤ B_w := by
              simpa [iteratedDeriv_zero] using (hw_bd 0 (by omega) m n).1
            have hexp : ‖cexp (2 * π * I * (g (m, n) : ℂ))‖ = 1 := by
              rw [show (2 : ℂ) * π * I * (g (m, n) : ℂ) =
                ((2 * π * g (m, n) : ℝ) : ℂ) * I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact hW0
      _ = ((Finset.Icc A₁ B₁).card : ℝ) * (((Finset.Icc A₂ B₂).card : ℝ) * B_w) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * r) * ((4 * r) * B_w) := by gcongr
      _ = 16 * r ^ 2 * B_w := by ring
  have hsq_le : ∀ X : ℝ, 0 ≤ X →
      X ≤ C_bd * B_w * (r ^ 2 * lam + r + 1 / lam) → X ≤ C_bd * B_w * (r ^ 2 * lam + r + 1 / lam) :=
    fun _ _ h ↦ h
  by_cases hcond : r < 20 ∨ c₀ < lam
  · have hC320 : 320 + 16 / c₀ ≤ C_bd := by
      have hle : 320 + 16 / c₀ ≤ Real.sqrt C_sq := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 320 + 16 / c₀)]
        exact Real.sqrt_le_sqrt (le_max_left _ _)
      linarith
    refine htriv.trans ?_
    rcases hcond with hr20 | hlam_gt
    · calc 16 * r ^ 2 * B_w ≤ 16 * (20 * r) * B_w := by
              have : r ^ 2 ≤ 20 * r := by nlinarith
              gcongr
        _ = 320 * B_w * r := by ring
        _ ≤ (320 + 16 / c₀) * B_w * (r ^ 2 * lam + r + 1 / lam) := by
              have hle1 : 320 ≤ 320 + 16 / c₀ := by linarith [show 0 ≤ 16 / c₀ by positivity]
              have hle2 : r ≤ r ^ 2 * lam + r + 1 / lam := by
                linarith [show 0 ≤ r ^ 2 * lam by positivity, show 0 ≤ 1 / lam by positivity]
              gcongr
        _ ≤ C_bd * B_w * (r ^ 2 * lam + r + 1 / lam) := by gcongr
    · calc 16 * r ^ 2 * B_w = (16 / lam) * B_w * (r ^ 2 * lam) := by field_simp [hlam_pos.ne']
        _ ≤ (16 / c₀) * B_w * (r ^ 2 * lam) := by gcongr
        _ ≤ (320 + 16 / c₀) * B_w * (r ^ 2 * lam + r + 1 / lam) := by
              have hle1 : 16 / c₀ ≤ 320 + 16 / c₀ := by linarith
              have hle2 : r ^ 2 * lam ≤ r ^ 2 * lam + r + 1 / lam := by
                linarith [show 0 ≤ r by linarith, show 0 ≤ 1 / lam by positivity]
              gcongr
        _ ≤ C_bd * B_w * (r ^ 2 * lam + r + 1 / lam) := by gcongr
  · push Not at hcond
    rcases hcond with ⟨hr20, hlam_le⟩
    let K : ℕ := min (Nat.floor (c₀ / lam)) (Nat.floor (r / 10))
    have hK_lam : (K : ℝ) ≤ c₀ / lam :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
    have hK_r : (K : ℝ) ≤ r / 10 :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    have hK_pos : 1 ≤ K := by
      refine le_min (Nat.le_floor ?_) (Nat.le_floor ?_)
      · exact_mod_cast (one_le_div hlam_pos).mpr hlam_le
      · exact_mod_cast (by linarith : (1 : ℝ) ≤ r / 10)
    have hK_le_L : (K : ℝ) ≤ 3 * r := by linarith
    have hK_lb :
        (1 / 2) * (c₀ / lam) ≤ (K : ℝ) ∨ (1 / 2) * (r / 10) ≤ (K : ℝ) := by
      have floor_half : ∀ x : ℝ, 1 ≤ x → x / 2 ≤ (Nat.floor x : ℝ) := fun x hx ↦ by
        have h1 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by
          exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
        linarith
      rcases min_cases (Nat.floor (c₀ / lam)) (Nat.floor (r / 10)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · left; dsimp only [K]; rw [hmin]
        have := floor_half (c₀ / lam) ((one_le_div hlam_pos).mpr hlam_le)
        linarith
      · right; dsimp only [K]; rw [hmin]
        have := floor_half (r / 10) (by linarith)
        linarith
    have hr2_K2 :
        r ^ 2 / (K : ℝ) ^ 2 ≤ (4 / c₀ ^ 2 + 400) * (r ^ 2 * lam ^ 2 + 1) := by
      rcases hK_lb with hKl | hKr
      · have h1 : r ^ 2 / (K : ℝ) ^ 2 ≤ (4 / c₀ ^ 2) * (r ^ 2 * lam ^ 2) := by
          have hsq : ((1 / 2) * (c₀ / lam)) ^ 2 ≤ (K : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hKl 2
          calc r ^ 2 / (K : ℝ) ^ 2 ≤ r ^ 2 / (((1 / 2) * (c₀ / lam)) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
            _ = (4 / c₀ ^ 2) * (r ^ 2 * lam ^ 2) := by field_simp [hc₀.ne', hlam_pos.ne']; ring
        have h2 : (4 / c₀ ^ 2) * (r ^ 2 * lam ^ 2) ≤
            (4 / c₀ ^ 2 + 400) * (r ^ 2 * lam ^ 2 + 1) := by
          have : 0 ≤ 400 * (r ^ 2 * lam ^ 2) + (4 / c₀ ^ 2 + 400) := by positivity
          linarith
        linarith
      · have h1 : r ^ 2 / (K : ℝ) ^ 2 ≤ 400 := by
          have hsq : ((1 / 2) * (r / 10)) ^ 2 ≤ (K : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hKr 2
          calc r ^ 2 / (K : ℝ) ^ 2 ≤ r ^ 2 / (((1 / 2) * (r / 10)) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
            _ = 400 := by field_simp [show r ≠ 0 by linarith]; ring
        have h2 : (400 : ℝ) ≤ (4 / c₀ ^ 2 + 400) * (r ^ 2 * lam ^ 2 + 1) := by
          have : 0 ≤ (4 / c₀ ^ 2 + 400) * (r ^ 2 * lam ^ 2) + 4 / c₀ ^ 2 := by positivity
          linarith
        linarith
    let F : ℤ × ℤ → ℂ := fun p ↦ (w (p.1, p.2) : ℂ) * cexp (2 * π * I * (g (p.1, p.2) : ℂ))
    have hF_supp : ∀ p ∉ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, F p = 0 := fun ⟨m, n⟩ hmn ↦ by
      have hnot : (m : ℝ) ∉ Icc a (a + r) ∨ (n : ℝ) ∉ Icc c (c + r) := by
        by_contra h
        push Not at h
        apply hmn
        simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨Int.cast_le.mp (hA₁.trans h.1.1), Int.cast_le.mp (h.1.2.trans (Int.le_ceil _))⟩,
          ⟨Int.cast_le.mp (hA₂.trans h.2.1), Int.cast_le.mp (h.2.2.trans (Int.le_ceil _))⟩⟩
      simp [F, hw_supp m n hnot]
    have hfw_raw := norm_sum_sq_le_fejer_weyl_twoDim hA₁B₁ hA₂B₂ hK_pos hlen1 hlen2 hK_le_L
      F hF_supp
    have hfw :
        ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
            (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ))‖ ^ 2 ≤
          9 * ((3 * r) ^ 2 / (K : ℝ) ^ 2) *
            (∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, ‖(w (p.1, p.2) : ℂ)‖ ^ 2 +
              ∑ h ∈ (Finset.Icc (-(2 * K : ℤ)) (2 * K) ×ˢ
                Finset.Icc (-(2 * K : ℤ)) (2 * K)) \ {(0, 0)},
                ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
                    ((w (m + h.1, n + h.2) : ℂ) * starRingEnd ℂ (w (m, n) : ℂ)) *
                      cexp (2 * π * I * ((g (m + h.1, n + h.2) - g (m, n)) : ℂ))‖) := by
      refine (le_of_eq ?_).trans (hfw_raw.trans (le_of_eq ?_))
      · rw [Finset.sum_product]
      · congr 2
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hexp : ‖cexp (2 * π * I * (g (p.1, p.2) : ℂ))‖ = 1 := by
            rw [show (2 : ℂ) * π * I * (g (p.1, p.2) : ℂ) =
              ((2 * π * g (p.1, p.2) : ℝ) : ℂ) * I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          simp [F, hexp]
        · refine Finset.sum_congr rfl fun h _ ↦ ?_
          congr 1
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          have hconj : starRingEnd ℂ (cexp (2 * π * I * (g (m, n) : ℂ))) =
              cexp (-2 * π * I * (g (m, n) : ℂ)) := by
            rw [← Complex.exp_conj]
            congr 1
            simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
            ring
          simp only [F, Prod.fst_add, Prod.snd_add, Int.cast_add, star_mul',
            Complex.star_def, hconj]
          rw [mul_mul_mul_comm, ← Complex.exp_add]
          congr 2; ring
    have hdiag :
        ∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, ‖(w (p.1, p.2) : ℂ)‖ ^ 2 ≤
          16 * r ^ 2 * B_w ^ 2 := by
      calc _ ≤ ∑ _p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, B_w ^ 2 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hW0 : |w (p.1, p.2)| ≤ B_w := by
                simpa [iteratedDeriv_zero] using (hw_bd 0 (by omega) p.1 p.2).1
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hW0 2
        _ = ((Finset.Icc A₁ B₁).card : ℝ) * (((Finset.Icc A₂ B₂).card : ℝ) * B_w ^ 2) := by
              simp [Finset.card_product, nsmul_eq_mul, mul_assoc]
        _ ≤ (4 * r) * ((4 * r) * B_w ^ 2) := by gcongr
        _ = 16 * r ^ 2 * B_w ^ 2 := by ring
    let Bbox : Finset (ℤ × ℤ) :=
      (Finset.Icc (-(2 * K : ℤ)) (2 * K) ×ˢ Finset.Icc (-(2 * K : ℤ)) (2 * K)) \ {(0, 0)}
    have hoff_sum :
        ∑ k ∈ Bbox,
          ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
              ((w (m + k.1, n + k.2) : ℂ) * starRingEnd ℂ (w (m, n) : ℂ)) *
                cexp (2 * π * I * ((g (m + k.1, n + k.2) - g (m, n)) : ℂ))‖ ≤
          (25 * K ^ 2 * (C_off * 8 * B_w ^ 2 / r)) +
            C₀ * 8 * B_w ^ 2 * r ^ 2 * (36 / (r * (c_min / 2 * lam)) ^ 2) := by
      have hterm : ∀ k ∈ Bbox,
          ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
              ((w (m + k.1, n + k.2) : ℂ) * starRingEnd ℂ (w (m, n) : ℂ)) *
                cexp (2 * π * I * ((g (m + k.1, n + k.2) - g (m, n)) : ℂ))‖ ≤
            C_off * 8 * B_w ^ 2 / r +
              C₀ * 8 * B_w ^ 2 * r ^ 2 *
                min 1 (((r * (c_min / 2 * lam) * (max k.1.natAbs k.2.natAbs : ℝ)) ^ 3)⁻¹) := by
        intro k hk
        simp only [Bbox, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_product, Finset.mem_Icc]
          at hk
        have hk1 : k.1.natAbs ≤ 2 * K := by omega
        have hk2 : k.2.natAbs ≤ 2 * K := by omega
        have hsh := twoDim_secondDeriv_shift_bounds hc₁ hC₁ hC₂ hr20 hR hlam_pos hBw
          hU hUc hBU hw_cd hw_supp hw_bd hg_cd hg_d2 hg_det hg_dj hA₁ hB₁ hA₂ hB₂
          hK_lam hK_r hk.2 hk1 hk2
        refine (le_of_eq ?_).trans (hsh.trans (le_of_eq ?_))
        · congr 1; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          simp [Complex.conj_ofReal]
        · simp only [C_off, C₀, c₀, c_box, c_min]; ring
      have hbox_card : (Bbox.card : ℝ) ≤ 25 * (K : ℝ) ^ 2 := by
        have hsub : Bbox ⊆ Finset.Icc (-(2 * K : ℤ)) (2 * K) ×ˢ Finset.Icc (-(2 * K : ℤ)) (2 * K) :=
          Finset.sdiff_subset
        have h1 : Bbox.card ≤ (4 * K + 1) ^ 2 := by
          refine (Finset.card_le_card hsub).trans ?_
          rw [Finset.card_product, Int.card_Icc]
          have : (2 * (K : ℤ) + 1 - -(2 * (K : ℤ))).toNat = 4 * K + 1 := by omega
          rw [this, sq]
        have h2 : (4 * (K : ℝ) + 1) ^ 2 ≤ 25 * (K : ℝ) ^ 2 := by
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
          rw [show (25 : ℝ) * (K : ℝ) ^ 2 = (5 * (K : ℝ)) ^ 2 by ring]
          exact pow_le_pow_left₀ (by positivity) (by linarith only [hK1]) 2
        exact le_trans (by exact_mod_cast h1) h2
      have hmin_sum := sum_min_one_inv_cube_twoDim_le (α := r * (c_min / 2 * lam))
        (by positivity) (2 * K)
      calc _ ≤ ∑ k ∈ Bbox, (C_off * 8 * B_w ^ 2 / r + C₀ * 8 * B_w ^ 2 * r ^ 2 *
                min 1 (((r * (c_min / 2 * lam) * (max k.1.natAbs k.2.natAbs : ℝ)) ^ 3)⁻¹)) :=
            Finset.sum_le_sum hterm
        _ = (Bbox.card : ℝ) * (C_off * 8 * B_w ^ 2 / r) +
              (C₀ * 8 * B_w ^ 2 * r ^ 2) * ∑ k ∈ Bbox,
                min 1 (((r * (c_min / 2 * lam) * (max k.1.natAbs k.2.natAbs : ℝ)) ^ 3)⁻¹) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ (25 * (K : ℝ) ^ 2) * (C_off * 8 * B_w ^ 2 / r) +
              (C₀ * 8 * B_w ^ 2 * r ^ 2) * (36 / (r * (c_min / 2 * lam)) ^ 2) := by
            have hc1 : 0 ≤ C_off * 8 * B_w ^ 2 / r := by positivity
            have hc2 : 0 ≤ C₀ * 8 * B_w ^ 2 * r ^ 2 := by positivity
            exact add_le_add (mul_le_mul_of_nonneg_right hbox_card hc1)
              (mul_le_mul_of_nonneg_left (by simpa [Bbox] using hmin_sum) hc2)
        _ = _ := by ring
    have hsq_all :
        ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
            (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ))‖ ^ 2 ≤
          C_bd ^ 2 * B_w ^ 2 * (r ^ 2 * lam + r + 1 / lam) ^ 2 := by
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have hr_ne : r ≠ 0 := by linarith
      have hsum_all :
          ∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, ‖(w (p.1, p.2) : ℂ)‖ ^ 2 +
            ∑ k ∈ Bbox,
              ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
                  ((w (m + k.1, n + k.2) : ℂ) * starRingEnd ℂ (w (m, n) : ℂ)) *
                    cexp (2 * π * I * ((g (m + k.1, n + k.2) - g (m, n)) : ℂ))‖ ≤
            (16 * r ^ 2 + 25 * (K : ℝ) ^ 2 * (C_off * 8 / r) +
              C₀ * 8 * 36 / (c_min / 2) ^ 2 / lam ^ 2) * B_w ^ 2 := by
        refine (add_le_add hdiag hoff_sum).trans_eq ?_
        field_simp [hr_ne, hc_min.ne', hlam_pos.ne']; ring
      have halg := twoDim_secondDeriv_alg_comb (C_off := C_off) (C₀ := C₀) hc₀ (by positivity)
        (by positivity) hc_min hr hK_pos_r hlam_pos hr2_K2
      have hC_sq_ge :
          9 * (9 * ((4 / c₀ ^ 2 + 400) * (16 * 8 + 25 * (C_off * 8) +
            2 * C₀ * 8 * 36 / (c_min / 2) ^ 2))) ≤ C_sq := le_max_right _ _
      have hC_sq_le_bd : C_sq ≤ C_bd ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hC_bd_sq 2
        rwa [Real.sq_sqrt hC_sq_pos.le] at hsq
      calc ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
              (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ))‖ ^ 2
          ≤ 9 * ((3 * r) ^ 2 / (K : ℝ) ^ 2) *
              ((16 * r ^ 2 + 25 * (K : ℝ) ^ 2 * (C_off * 8 / r) +
                C₀ * 8 * 36 / (c_min / 2) ^ 2 / lam ^ 2) * B_w ^ 2) :=
            hfw.trans (mul_le_mul_of_nonneg_left hsum_all (by positivity))
        _ = (9 * ((3 * r) ^ 2 / (K : ℝ) ^ 2) *
              (16 * r ^ 2 + 25 * (K : ℝ) ^ 2 * (C_off * 8 / r) +
                C₀ * 8 * 36 / (c_min / 2) ^ 2 / lam ^ 2)) * B_w ^ 2 := by ring
        _ ≤ (9 * (9 * ((4 / c₀ ^ 2 + 400) * (16 * 8 + 25 * (C_off * 8) +
                2 * C₀ * 8 * 36 / (c_min / 2) ^ 2))) * (r ^ 2 * lam + r + 1 / lam) ^ 2) *
              B_w ^ 2 := mul_le_mul_of_nonneg_right halg (by positivity)
        _ ≤ (C_sq * (r ^ 2 * lam + r + 1 / lam) ^ 2) * B_w ^ 2 := by gcongr
        _ ≤ (C_bd ^ 2 * (r ^ 2 * lam + r + 1 / lam) ^ 2) * B_w ^ 2 := by gcongr
        _ = C_bd ^ 2 * B_w ^ 2 * (r ^ 2 * lam + r + 1 / lam) ^ 2 := by ring
    have hsq_all' :
        ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
            (w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ))‖ ^ 2 ≤
          (C_bd * B_w * (r ^ 2 * lam + r + 1 / lam)) ^ 2 := hsq_all.trans_eq (by ring)
    have hsqrt := Real.sqrt_le_sqrt hsq_all'
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

end PaperLib.ExponentialSum
