module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat

/-!
# Borel's Theorem, Whitney's Even Smooth Factorization, and Smooth Square Roots

This module develops four classical results in real $C^\infty$ analysis:

1. **Borel's theorem in 1D** (`ContDiff.exists_contDiff_iteratedDeriv_zero`): every sequence
   `a : ℕ → ℝ` is realized as `k ↦ iteratedDeriv k f 0` for a global `C^∞` function `f : ℝ → ℝ`.
2. **Whitney's even smooth function theorem** (`ContDiff.exists_contDiff_comp_sq_of_even`,
   `ContDiff.exists_contDiffOn_comp_sq_of_even_Ioo`): every even `C^∞` function on `ℝ` (or on
   `(-r, r)`) factors smoothly as `u t = g (t ^ 2)` with `g` smooth on `ℝ` (resp. `(-∞, r ^ 2)`).
3. **`O(n)`-invariant smooth factorization**
   (`ContDiff.exists_contDiff_comp_norm_sq_of_orthogonal_invariant`,
   `ContDiff.exists_contDiffOn_comp_norm_sq_of_orthogonal_invariant_ball`): for `1 ≤ n`, every
   `O(n)`-invariant smooth function on `EuclideanSpace ℝ (Fin n)` (or on `Metric.ball 0 r`) factors
   smoothly through `x ↦ ‖x‖ ^ 2`, with nontrivial positive and negative invariance witnesses.
4. **Bony–Broglia–Colombini–Pernazza counterexample** (`ContDiff.nonnegNoSmoothSqrt`): the
   nonnegative `C^∞` function `exp (-1 / t) * (sin (π / t) ^ 2 + exp (-1 / t ^ 2))` for `t > 0`
   (and `0` for `t ≤ 0`), whose square root `Real.sqrt ∘ nonnegNoSmoothSqrt` is not `C^2` (hence
   not `C^∞`).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Nat Polynomial

namespace ContDiff

/-! ### 1. Borel's Theorem in One Dimension -/

section Borel1D

private noncomputable def borelBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * t) * Real.smoothTransition (2 + 2 * t)

private lemma contDiff_borelBump : ContDiff ℝ ∞ borelBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

private lemma borelBump_eq_one_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : borelBump t = 1 := by
  have h1 := abs_le.mp ht
  simp [borelBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 2 * t),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + 2 * t)]

private lemma borelBump_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : borelBump t = 0 := by
  rcases le_abs.mp ht with h | h
  · simp [borelBump, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * t ≤ 0)]
  · simp [borelBump, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + 2 * t ≤ 0)]

private lemma exists_bound_iteratedDeriv_borelBump (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedDeriv m borelBump t‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_borelBump.continuous_iteratedDeriv m (by simp)).norm.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : |t| ≤ 1
  · exact (by simpa [Real.norm_eq_abs, abs_norm] using hM₀ t (abs_le.mp ht) :
      ‖iteratedDeriv m borelBump t‖ ≤ M₀).trans (le_max_left _ _)
  · have hev : borelBump =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.mp ht)) fun x hx ↦
        borelBump_eq_zero_of_one_le_abs hx.le
    rw [hev.iteratedDeriv_eq m]; simp

private lemma exists_common_bound_borelBump (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ k, ∀ t : ℝ, ‖iteratedDeriv i borelBump t‖ ≤ M := by
  choose M hM0 hM using exists_bound_iteratedDeriv_borelBump
  exact ⟨1 + ∑ i ∈ Finset.range (k + 1), M i,
    by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k + 1)) ↦ hM0 j], fun i hi t ↦ by
      linarith [hM i t,
        Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]⟩

private lemma iteratedDeriv_borel_term_bound (a : ℝ) (k : ℕ) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ i ≤ k, ∀ t : ℝ, ‖iteratedDeriv i borelBump t‖ ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {j : ℕ} (hj : j < k) (t : ℝ) :
    ‖iteratedDeriv j (fun x : ℝ ↦ (a / (k ! : ℝ)) * x ^ k * borelBump (x / ε)) t‖ ≤
      |a| * (2 : ℝ) ^ k * M * ε := by
  let g : ℝ → ℝ := fun x ↦ (a / (k ! : ℝ)) * x ^ k
  let h : ℝ → ℝ := fun x ↦ borelBump (x / ε)
  change ‖iteratedDeriv j (fun x ↦ g x * h x) t‖ ≤ _
  by_cases hstrict : ε < |t|
  · have hev : (fun x ↦ g x * h x) =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hstrict] with x hx
      have hx1 : 1 ≤ |x / ε| := by rw [abs_div, abs_of_pos hε0, one_le_div hε0]; exact hx.le
      simp [h, borelBump_eq_zero_of_one_le_abs hx1]
    rw [hev.iteratedDeriv_eq j]; simp only [iteratedDeriv_const_zero, norm_zero]; positivity
  · have htle : |t| ≤ ε := not_lt.mp hstrict
    have hcont_g : ContDiff ℝ ∞ g := contDiff_const.mul (contDiff_id.pow k)
    have hcont_h : ContDiff ℝ ∞ h := contDiff_borelBump.comp (contDiff_id.div_const ε)
    rw [iteratedDeriv_fun_mul (hcont_g.contDiffAt.of_le (by simp))
      (hcont_h.contDiffAt.of_le (by simp))]
    have hstep : ∀ i ∈ Finset.range (j + 1),
        ‖(j.choose i : ℝ) * iteratedDeriv i g t * iteratedDeriv (j - i) h t‖ ≤
          (j.choose i : ℝ) * |a| * M * ε := fun i hi ↦ by
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hik : i ≤ k := hij.trans hj.le
      have hg_eq : iteratedDeriv i g t =
          (a / (k ! : ℝ)) * (k.descFactorial i : ℝ) * t ^ (k - i) := by
        change iteratedDeriv i (fun x ↦ (a / (k ! : ℝ)) * x ^ k) t = _
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, mul_assoc]
      have hh_eq : iteratedDeriv (j - i) h t =
          (ε⁻¹) ^ (j - i) * iteratedDeriv (j - i) borelBump (t / ε) := by
        have hfun : h = fun x ↦ borelBump (ε⁻¹ * x) := funext fun x ↦ by simp [h, div_eq_inv_mul]
        rw [hfun, iteratedDeriv_comp_const_mul (contDiff_borelBump.of_le (by simp)) ε⁻¹]
        simp [div_eq_inv_mul]
      have hdesc : (k.descFactorial i : ℝ) ≤ (k ! : ℝ) := by
        exact_mod_cast (Nat.one_mul _).symm.trans_le
          ((Nat.mul_le_mul_right _ (Nat.factorial_pos (k - i))).trans_eq
            (Nat.factorial_mul_descFactorial hik))
      have hkf_pos : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hfrac : |a / (k ! : ℝ)| * (k.descFactorial i : ℝ) ≤ |a| := by
        rw [abs_div, abs_of_pos hkf_pos, div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_of_le_one_right (abs_nonneg a) ((div_le_one hkf_pos).mpr hdesc)
      have hpow_le : |t| ^ (k - i) * (ε⁻¹) ^ (j - i) ≤ ε :=
        calc |t| ^ (k - i) * (ε⁻¹) ^ (j - i)
            ≤ ε ^ (k - i) * (ε⁻¹) ^ (j - i) := by gcongr
          _ = ε ^ ((k - i) - (j - i)) := by
              rw [inv_pow, show ε ^ (k - i) = ε ^ ((k - i) - (j - i)) * ε ^ (j - i) by
                rw [← pow_add, Nat.sub_add_cancel (by omega)],
                mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hε0.ne'), mul_one]
          _ ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by omega)
          _ = ε := pow_one ε
      have hnorm_b := hM (j - i) ((Nat.sub_le j i).trans hj.le) (t / ε)
      rw [hg_eq, hh_eq]
      calc ‖(j.choose i : ℝ) * ((a / (k ! : ℝ)) * (k.descFactorial i : ℝ) * t ^ (k - i)) *
              ((ε⁻¹) ^ (j - i) * iteratedDeriv (j - i) borelBump (t / ε))‖
          = (j.choose i : ℝ) * (|a / (k ! : ℝ)| * (k.descFactorial i : ℝ)) *
              (|t| ^ (k - i) * (ε⁻¹) ^ (j - i)) * ‖iteratedDeriv (j - i) borelBump (t / ε)‖ := by
            simp only [norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast,
              abs_of_pos (inv_pos.mpr hε0)]; ring
        _ ≤ (j.choose i : ℝ) * |a| * ε * M := by gcongr
        _ = (j.choose i : ℝ) * |a| * M * ε := by ring
    calc ‖∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * iteratedDeriv i g t * iteratedDeriv (j - i) h t‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |a| * M * ε :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hstep)
      _ = (2 : ℝ) ^ j * |a| * M * ε := by
          simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
            Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ k * |a| * M * ε := by gcongr; exact one_le_two
      _ = |a| * (2 : ℝ) ^ k * M * ε := by ring

/-- **Borel's theorem in one dimension.** Every sequence `a : ℕ → ℝ` is realized as the sequence of
iterated derivatives at `0` of a global `C^∞` function `f : ℝ → ℝ`. -/
theorem exists_contDiff_iteratedDeriv_zero (a : ℕ → ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ k : ℕ, iteratedDeriv k f 0 = a k := by
  choose M hM1 hM using exists_common_bound_borelBump
  have hM0 : ∀ k, 0 ≤ M k := fun k ↦ by linarith [hM1 k]
  let ε : ℕ → ℝ := fun k ↦ (1 + |a k| * (4 : ℝ) ^ k * M k)⁻¹
  have hden_ge : ∀ k, 1 ≤ 1 + |a k| * (4 : ℝ) ^ k * M k := fun k ↦ by
    linarith [mul_nonneg (by positivity : 0 ≤ |a k| * (4 : ℝ) ^ k) (hM0 k)]
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ inv_pos.mpr (by linarith [hden_ge k])
  let term : ℕ → ℝ → ℝ := fun k t ↦ (a k / (k ! : ℝ)) * t ^ k * borelBump (t / ε k)
  have hterm_smooth : ∀ k, ContDiff ℝ ∞ (term k) := fun k ↦
    (contDiff_const.mul (contDiff_id.pow k)).mul
      (contDiff_borelBump.comp (contDiff_id.div_const (ε k)))
  have hterm_bound : ∀ j k, j < k → ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (term k) t‖ ≤ (1 / 2 : ℝ) ^ k := fun j k hjk t ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (iteratedDeriv_borel_term_bound (a k) k (M k) (hM1 k) (hM k)
      (hε_pos k) (inv_le_one_of_one_le₀ (hden_ge k)) hjk t).trans ?_
    rw [show ε k = (1 + |a k| * (4 : ℝ) ^ k * M k)⁻¹ from rfl, one_div, inv_pow,
      mul_inv_le_iff₀ (by linarith [hden_ge k])]
    have h2 : |a k| * (2 : ℝ) ^ k * M k ≤ ((2 : ℝ) ^ k)⁻¹ * (|a k| * (4 : ℝ) ^ k * M k) := by
      rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
      field_simp [show ((2 : ℝ) ^ k) ≠ 0 by positivity]; linarith
    nlinarith [show 0 ≤ ((2 : ℝ) ^ k)⁻¹ by positivity]
  have hterm_zero : ∀ j k, iteratedDeriv j (term k) 0 = if j = k then a k else 0 := fun j k ↦ by
    have hev : term k =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ (a k / (k ! : ℝ)) * t ^ k) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |(0 : ℝ)| < ε k / 2 by simpa using half_pos (hε_pos k))] with x hx
      have hx' : |x / ε k| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (hε_pos k), div_le_iff₀ (hε_pos k)]
        linarith [show |x| < ε k / 2 from hx]
      simp [term, borelBump_eq_one_of_abs_le_half hx']
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs with hjk
    · field_simp [show (k ! : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k]
    · simp
  have hsum_geom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail_smooth : ∀ s : ℕ, ContDiff ℝ ∞ (fun t ↦ ∑' k : ℕ, term (k + s) t) := fun s ↦ by
    refine contDiff_tsum_of_eventually (fun k ↦ hterm_smooth (k + s))
      (fun _ _ ↦ hsum_geom.comp_injective (add_left_injective s)) fun j _ ↦ ?_
    rw [Filter.eventually_cofinite]
    exact (Set.finite_le_nat j).subset fun k hk ↦ by
      by_contra hlt; exact hk (hterm_bound j (k + s) (by have : j < k := not_le.mp hlt; omega))
  refine ⟨fun t ↦ ∑' k, term k t, by simpa using htail_smooth 0, fun m ↦ ?_⟩
  let tail : ℝ → ℝ := fun t ↦ ∑' k : ℕ, term (k + (m + 1)) t
  have hsplit : (fun t ↦ ∑' k, term k t) =
      fun t ↦ (∑ k ∈ Finset.range (m + 1), term k t) + tail t := funext fun t ↦ by
    have hsumm : Summable fun k ↦ term k t := by
      refine Summable.of_norm_bounded_eventually hsum_geom ?_
      rw [Filter.eventually_cofinite]
      exact (Set.finite_le_nat 0).subset fun k hk ↦ by
        by_contra hlt; exact hk (by simpa using hterm_bound 0 k (not_le.mp hlt) t)
    exact (hsumm.sum_add_tsum_nat_add (m + 1)).symm
  have htail_deriv : iteratedDeriv m tail 0 = 0 := by
    have hfd := iteratedFDeriv_tsum (f := fun k t ↦ term (k + (m + 1)) t) (N := (m : ℕ∞))
      (v := fun _ k ↦ (1 / 2 : ℝ) ^ (k + (m + 1)))
      (fun k ↦ (hterm_smooth (k + (m + 1))).of_le (by simp))
      (fun _ _ ↦ hsum_geom.comp_injective (add_left_injective (m + 1)))
      (fun j k x hj ↦ hterm_bound j (k + (m + 1))
        (by have := WithTop.coe_le_coe.mp hj; omega) x) (k := m) le_rfl
    have hEval : iteratedDeriv m tail 0 = ∑' k : ℕ, iteratedDeriv m (term (k + (m + 1))) 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, hfd]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) ℝ (fun _ ↦ 1)).map_tsum
        (.of_norm_bounded (hsum_geom.comp_injective (add_left_injective (m + 1))) fun k ↦
          hterm_bound m (k + (m + 1)) (by omega) 0)
    have hzero : ∀ k : ℕ, iteratedDeriv m (term (k + (m + 1))) 0 = 0 := fun k ↦ by
      rw [hterm_zero m (k + (m + 1)), ite_eq_right_iff]; intro h; omega
    simp [hEval, hzero]
  rw [hsplit, iteratedDeriv_fun_add
    ((ContDiff.sum fun k _ ↦ hterm_smooth k).contDiffAt.of_le (by simp))
    ((htail_smooth (m + 1)).contDiffAt.of_le (by simp)),
    htail_deriv, add_zero,
    iteratedDeriv_fun_sum fun k _ ↦ (hterm_smooth k).contDiffAt.of_le (by simp)]
  simp only [hterm_zero]
  rw [Finset.sum_ite_eq (Finset.range (m + 1)) m a,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h]

end Borel1D

/-! ### 2. Whitney's Even Smooth Function Theorem -/

section WhitneyEven

private lemma iteratedDeriv_odd_eq_zero_of_even_nhds {u : ℝ → ℝ}
    (heven : ∀ᶠ t in 𝓝 (0 : ℝ), u (-t) = u t) (k : ℕ) :
    iteratedDeriv (2 * k + 1) u 0 = 0 := by
  have hev : (fun t ↦ u (-t)) =ᶠ[𝓝 (0 : ℝ)] u := heven
  have h1 := hev.iteratedDeriv_eq (2 * k + 1)
  rw [iteratedDeriv_comp_neg, neg_zero, show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add, pow_mul],
    neg_smul, one_smul] at h1
  linarith

private lemma iteratedDeriv_iteratedDeriv_eq (f : ℝ → ℝ) (i j : ℕ) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
  induction i with
  | zero => simp
  | succ i ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma iteratedDeriv_mul_pow_comp_sq_zero :
    ∀ n m : ℕ, ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      iteratedDeriv n (fun t : ℝ ↦ t ^ m * f (t ^ 2)) 0 =
        if m ≤ n ∧ Even (n - m) then
          ((n ! : ℝ) / (((n - m) / 2)! : ℝ)) * iteratedDeriv ((n - m) / 2) f 0
        else 0 := by
  intro n
  induction n with
  | zero => intro m f _; cases m <;> simp
  | succ n ih =>
    intro m f hf
    have hderiv_f : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hderiv_eq : deriv (fun t : ℝ ↦ t ^ m * f (t ^ 2)) = fun t : ℝ ↦
        (m : ℝ) * (t ^ (m - 1) * f (t ^ 2)) + 2 * (t ^ (m + 1) * deriv f (t ^ 2)) :=
      funext fun t ↦ by
        have hcomp : HasDerivAt (fun x : ℝ ↦ f (x ^ 2)) (deriv f (t ^ 2) * (2 * t)) t :=
          ((hf.differentiable (by simp) (t ^ 2)).hasDerivAt).comp t
            (by simpa [pow_one] using hasDerivAt_pow 2 t)
        have hmul : HasDerivAt (fun x : ℝ ↦ x ^ m * f (x ^ 2)) _ t := (hasDerivAt_pow m t).mul hcomp
        rw [hmul.deriv]; cases m <;> simp [pow_succ] <;> ring
    have hf1 : ContDiff ℝ ∞ (fun t : ℝ ↦ (m : ℝ) * (t ^ (m - 1) * f (t ^ 2))) :=
      contDiff_const.mul ((contDiff_id.pow (m - 1)).mul (hf.comp (contDiff_id.pow 2)))
    have hf2 : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * (t ^ (m + 1) * deriv f (t ^ 2))) :=
      contDiff_const.mul ((contDiff_id.pow (m + 1)).mul (hderiv_f.comp (contDiff_id.pow 2)))
    rw [iteratedDeriv_succ', hderiv_eq,
      iteratedDeriv_fun_add (hf1.contDiffAt.of_le (by simp)) (hf2.contDiffAt.of_le (by simp)),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      ih (m - 1) f hf, ih (m + 1) (deriv f) hderiv_f]
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.zero_le, Nat.sub_zero, true_and]
      rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, ⟨j, by omega⟩⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨j + 1, by omega⟩ h),
          show (n - 1) / 2 = j by omega, show (n + 1) / 2 = j + 1 by omega,
          ← iteratedDeriv_succ', Nat.factorial_succ, Nat.factorial_succ j,
          Nat.cast_mul, Nat.cast_mul,
          show ((n + 1 : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : n + 1 = _)]
        field_simp [show (j ! : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero j,
          show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      · rw [ite_eq_right_iff.mpr (fun ⟨_, ⟨r, hr⟩⟩ ↦ by omega),
          ite_eq_right_iff.mpr (fun ⟨r, hr⟩ ↦ by omega), mul_zero]
    | succ m =>
      simp only [Nat.add_sub_cancel]
      by_cases hcond : m + 1 ≤ n + 1 ∧ Even (n + 1 - (m + 1))
      · rcases hcond with ⟨hle, ⟨k, hk⟩⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, ⟨k, by omega⟩⟩ h)]
        cases k with
        | zero =>
          have hnm : n = m := by omega
          rw [ite_eq_right_iff.mpr (fun ⟨h1, _⟩ ↦ by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hle, ⟨0, hk⟩⟩ h), mul_zero, add_zero]
          subst hnm; simp [Nat.factorial_succ]; ring
        | succ k =>
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, ⟨k, by omega⟩⟩ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hle, ⟨k + 1, hk⟩⟩ h),
            show (n - m) / 2 = k + 1 by omega, show (n - (m + 1 + 1)) / 2 = k by omega,
            show (n + 1 - (m + 1)) / 2 = k + 1 by omega,
            ← iteratedDeriv_succ', Nat.factorial_succ n, Nat.factorial_succ k,
            Nat.cast_mul, Nat.cast_mul,
            show ((n + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) by
              exact_mod_cast (by omega : n + 1 = _)]
          field_simp [show (k ! : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k,
            show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      · rw [ite_eq_right_iff.mpr (fun ⟨_, ⟨r, hr⟩⟩ ↦ absurd ⟨by omega, ⟨r, by omega⟩⟩ hcond),
          ite_eq_right_iff.mpr (fun ⟨_, ⟨r, hr⟩⟩ ↦ absurd ⟨by omega, ⟨r + 1, by omega⟩⟩ hcond),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        ring

private lemma contDiffAt_iteratedDeriv_of_contDiffOn {v : ℝ → ℝ} {R : ℝ}
    (hv : ContDiffOn ℝ ∞ v (Ioo (-R) R)) (j : ℕ) {z : ℝ} (hz : z ∈ Ioo (-R) R) :
    ContDiffAt ℝ ∞ (iteratedDeriv j v) z := by
  have hfd := (hv.contDiffAt (isOpen_Ioo.mem_nhds hz)).iteratedFDeriv_right (m := ∞) (i := j)
    (by simp)
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ) ℝ
    (fun _ ↦ 1)).contDiff.contDiffAt).comp z hfd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (iteratedDeriv_eq_iteratedFDeriv).symm)

private lemma flat_norm_iteratedDeriv_le {v : ℝ → ℝ} {R : ℝ}
    (hv : ContDiffOn ℝ ∞ v (Ioo (-R) R)) (hflat : ∀ k : ℕ, iteratedDeriv k v 0 = 0)
    (j N : ℕ) {a : ℝ} (ha0 : 0 < a) (haR : a < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-a) a, ‖iteratedDeriv j v t‖ ≤ M * |t| ^ (N + 1) := by
  have hsub : Icc (-a) a ⊆ Ioo (-R) R := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn fun z hz ↦
    (((contDiffAt_iteratedDeriv_of_contDiffOn hv j (hsub hz)).iteratedFDeriv_right
      (m := 0) (i := N + 1) (by simp)).continuousAt.norm).continuousWithinAt
  refine ⟨max M₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hzero : ∀ i, 1 ≤ i → i ≤ N → iteratedFDeriv ℝ i (iteratedDeriv j v) 0 = 0 := fun i _ _ ↦ by
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero,
      iteratedDeriv_iteratedDeriv_eq]; exact hflat (i + j)
  simpa [hflat j, sub_zero, Real.norm_eq_abs] using
    TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero (M := max M₀ 0)
      (fun z hz ↦ (contDiffAt_iteratedDeriv_of_contDiffOn hv j (hsub hz)).of_le (by simp))
      (convex_Icc (-a) a) ⟨by linarith, ha0.le⟩ ht
      (fun z hz ↦ (show ‖iteratedFDeriv ℝ (N + 1) (iteratedDeriv j v) z‖ ≤ M₀ by
        simpa [Real.norm_eq_abs, abs_norm] using hM₀ z hz).trans (le_max_left M₀ 0)) hzero

private lemma tendsto_flat_pow_inv_sqrt {v : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : ContDiffOn ℝ ∞ v (Ioo (-R) R)) (hflat : ∀ k : ℕ, iteratedDeriv k v 0 = 0) (j m : ℕ) :
    Tendsto (fun s : ℝ ↦ if 0 < s then (Real.sqrt s)⁻¹ ^ m * iteratedDeriv j v (Real.sqrt s) else 0)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  have ha0 : 0 < R / 2 := half_pos hR
  obtain ⟨M, hM0, hM⟩ := flat_norm_iteratedDeriv_le hv hflat j m ha0 (half_lt_self hR)
  have hbound : ∀ᶠ s in 𝓝 (0 : ℝ),
      ‖if 0 < s then (Real.sqrt s)⁻¹ ^ m * iteratedDeriv j v (Real.sqrt s) else 0‖ ≤
        M * Real.sqrt |s| := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (by simpa using sq_pos_of_pos ha0)] with s hs
    split_ifs with hpos
    · have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hpos
      have hs' : s < (R / 2) ^ 2 := by
        have h1 : |s| < (R / 2) ^ 2 := hs
        rwa [abs_of_pos hpos] at h1
      have hvbound := hM (Real.sqrt s) ⟨by linarith, ((Real.sqrt_lt' ha0).mpr hs').le⟩
      rw [abs_of_pos hsqrt_pos] at hvbound
      rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos),
        abs_of_pos hpos]
      calc (Real.sqrt s)⁻¹ ^ m * ‖iteratedDeriv j v (Real.sqrt s)‖
          ≤ (Real.sqrt s)⁻¹ ^ m * (M * Real.sqrt s ^ (m + 1)) := by gcongr
        _ = M * (((Real.sqrt s)⁻¹ ^ m * Real.sqrt s ^ m) * Real.sqrt s) := by rw [pow_succ]; ring
        _ = M * Real.sqrt s := by
            rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hsqrt_pos.ne'), one_mul]
    · simp only [norm_zero]; exact mul_nonneg hM0 (Real.sqrt_nonneg _)
  have hcont : Continuous (fun s : ℝ ↦ M * Real.sqrt |s|) :=
    continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
  exact squeeze_zero_norm' hbound (by simpa using hcont.tendsto 0)

private lemma hasDerivAt_flat_pow_inv_sqrt {v : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : ContDiffOn ℝ ∞ v (Ioo (-R) R)) (hflat : ∀ k : ℕ, iteratedDeriv k v 0 = 0)
    (j m : ℕ) {s : ℝ} (hs : s < R ^ 2) :
    HasDerivAt
      (fun x : ℝ ↦ if 0 < x then (Real.sqrt x)⁻¹ ^ m * iteratedDeriv j v (Real.sqrt x) else 0)
      ((-(m : ℝ) / 2) *
          (if 0 < s then (Real.sqrt s)⁻¹ ^ (m + 2) * iteratedDeriv j v (Real.sqrt s) else 0) +
        (1 / 2 : ℝ) *
          (if 0 < s then (Real.sqrt s)⁻¹ ^ (m + 1) * iteratedDeriv (j + 1) v (Real.sqrt s)
            else 0))
      s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hpos
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le)), mul_zero, add_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (gt_mem_nhds hlt) fun x hx ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx.le)))
  · simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_flat_pow_inv_sqrt hR hv hflat j (m + 2)).mono_left inf_le_left).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x _ ↦ by
        simp only [slope_def_field, sub_zero, lt_irrefl, ↓reduceIte]
        split_ifs with hpos
        · have hinv_eq : x⁻¹ = (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hpos.le]
          rw [pow_add, pow_two, div_eq_inv_mul, hinv_eq]; ring
        · simp)
  · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hpos
    have hdj_diff : HasDerivAt (iteratedDeriv j v) (iteratedDeriv (j + 1) v (Real.sqrt s))
        (Real.sqrt s) := by
      rw [iteratedDeriv_succ]
      exact ((contDiffAt_iteratedDeriv_of_contDiffOn hv j
        ⟨by linarith, (Real.sqrt_lt' hR).mpr hs⟩).differentiableAt (by simp)).hasDerivAt
    have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hpos.ne'
    have hinv_d : HasDerivAt (fun x ↦ (Real.sqrt x)⁻¹ ^ m)
        ((m : ℝ) * (Real.sqrt s)⁻¹ ^ (m - 1) * (-(1 / (2 * Real.sqrt s)) / (Real.sqrt s) ^ 2)) s :=
      by simpa [Function.comp_def] using
        (hasDerivAt_pow m ((Real.sqrt s)⁻¹)).comp s (hsqrt_d.inv hsq_pos.ne')
    refine ((hinv_d.mul (hdj_diff.comp s hsqrt_d)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (lt_mem_nhds hpos) fun x hx ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hx h)).congr_deriv ?_
    cases m with
    | zero => simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add, pow_one]
              field_simp [hsq_pos.ne']; ring
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, Function.comp_apply]; field_simp [hsq_pos.ne']

private lemma contDiffOn_flat_pow_inv_sqrt {v : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : ContDiffOn ℝ ∞ v (Ioo (-R) R)) (hflat : ∀ k : ℕ, iteratedDeriv k v 0 = 0) (N : ℕ) :
    ∀ j m : ℕ, ContDiffOn ℝ (N : ℕ∞)
      (fun s : ℝ ↦ if 0 < s then (Real.sqrt s)⁻¹ ^ m * iteratedDeriv j v (Real.sqrt s) else 0)
      (Iio (R ^ 2)) := by
  induction N with
  | zero =>
    exact fun j m ↦ contDiffOn_zero.mpr fun s hs ↦
      (hasDerivAt_flat_pow_inv_sqrt hR hv hflat j m hs).continuousAt.continuousWithinAt
  | succ N ih =>
    intro j m
    rw [show (((N + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((N : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun s hs ↦ (hasDerivAt_flat_pow_inv_sqrt hR hv hflat j m hs).differentiableAt
      |>.differentiableWithinAt, by simp, ((contDiffOn_const.mul (ih j (m + 2))).add
        (contDiffOn_const.mul (ih (j + 1) (m + 1)))).congr fun s hs ↦
          (hasDerivAt_flat_pow_inv_sqrt hR hv hflat j m hs).deriv⟩

private lemma flat_even_comp_sqrt_contDiffOn {v : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : ContDiffOn ℝ ∞ v (Ioo (-R) R)) (hflat : ∀ k : ℕ, iteratedDeriv k v 0 = 0) :
    ContDiffOn ℝ ∞ (fun s : ℝ ↦ if 0 < s then v (Real.sqrt s) else 0) (Iio (R ^ 2)) :=
  contDiffOn_iff_forall_nat_le.mpr fun N _ ↦ by
    simpa using contDiffOn_flat_pow_inv_sqrt hR hv hflat N 0 0

private lemma whitney_remainder_flat {u g₀ : ℝ → ℝ} (hu_at : ContDiffAt ℝ ∞ u 0)
    (heven : ∀ᶠ t in 𝓝 (0 : ℝ), u (-t) = u t) (hg₀_smooth : ContDiff ℝ ∞ g₀)
    (hg₀_deriv : ∀ k : ℕ, iteratedDeriv k g₀ 0 =
      ((k ! : ℝ) / ((2 * k)! : ℝ)) * iteratedDeriv (2 * k) u 0) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ u t - g₀ (t ^ 2)) 0 = 0 := by
  have hg0sq_at : ContDiffAt ℝ ∞ (fun t : ℝ ↦ g₀ (t ^ 2)) 0 :=
    (hg₀_smooth.comp (contDiff_id.pow 2)).contDiffAt
  have hcomp : iteratedDeriv n (fun t : ℝ ↦ g₀ (t ^ 2)) 0 =
      if Even n then ((n ! : ℝ) / ((n / 2)! : ℝ)) * iteratedDeriv (n / 2) g₀ 0 else 0 := by
    simpa using iteratedDeriv_mul_pow_comp_sq_zero n 0 g₀ hg₀_smooth
  rw [iteratedDeriv_fun_sub (hu_at.of_le (by simp)) (hg0sq_at.of_le (by simp)), hcomp]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h,
      show k + k = 2 * k from (two_mul k).symm, Nat.mul_div_right k (by norm_num : 0 < 2),
      hg₀_deriv k]
    field_simp [show ((2 * k)! : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero (2 * k),
      show (k ! : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), sub_zero]
    exact iteratedDeriv_odd_eq_zero_of_even_nhds heven k

private lemma whitney_eval_sq {u g₀ : ℝ → ℝ} {t : ℝ} (heven : u (-t) = u t) (h0 : u 0 = g₀ 0) :
    u t = g₀ (t ^ 2) +
      if 0 < t ^ 2 then u (Real.sqrt (t ^ 2)) - g₀ (Real.sqrt (t ^ 2) ^ 2) else 0 := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (sq_pos_of_ne_zero hlt.ne) h,
      Real.sqrt_sq_eq_abs, abs_of_neg hlt, neg_sq, heven]; ring
  · simp [h0]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (sq_pos_of_pos hgt) h, Real.sqrt_sq hgt.le]; ring

/-- **Whitney's even smooth function theorem (open-interval form).** If `u` is `C^∞` and even on
`(-r, r)` with `0 < r`, then there exists `g : ℝ → ℝ` which is `C^∞` on `(-∞, r ^ 2)` such that
`u t = g (t ^ 2)` for every `t ∈ (-r, r)`. -/
theorem exists_contDiffOn_comp_sq_of_even_Ioo {u : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : ContDiffOn ℝ ∞ u (Ioo (-r) r)) (heven : ∀ t ∈ Ioo (-r) r, u (-t) = u t) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Iio (r ^ 2)) ∧ ∀ t ∈ Ioo (-r) r, u t = g (t ^ 2) := by
  obtain ⟨g₀, hg₀_smooth, hg₀_deriv⟩ := exists_contDiff_iteratedDeriv_zero
    fun k ↦ ((k ! : ℝ) / ((2 * k)! : ℝ)) * iteratedDeriv (2 * k) u 0
  let v : ℝ → ℝ := fun t ↦ u t - g₀ (t ^ 2)
  have h0mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hv_flat := whitney_remainder_flat (hu.contDiffAt (isOpen_Ioo.mem_nhds h0mem))
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0mem) heven) hg₀_smooth hg₀_deriv
  refine ⟨fun s ↦ g₀ s + if 0 < s then v (Real.sqrt s) else 0,
    hg₀_smooth.contDiffOn.add (flat_even_comp_sqrt_contDiffOn hr
      (hu.sub (hg₀_smooth.comp (contDiff_id.pow 2)).contDiffOn) hv_flat), fun t ht ↦
      whitney_eval_sq (heven t ht)
        (sub_eq_zero.mp (by simpa [v, iteratedDeriv_zero] using hv_flat 0))⟩

/-- **Whitney's even smooth function theorem (global form).** If `u : ℝ → ℝ` is globally `C^∞` and
even (`∀ t, u (-t) = u t`), then there exists a global `C^∞` function `g : ℝ → ℝ` such that
`u t = g (t ^ 2)` for every `t : ℝ`. -/
theorem exists_contDiff_comp_sq_of_even {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (heven : ∀ t : ℝ, u (-t) = u t) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t : ℝ, u t = g (t ^ 2) := by
  obtain ⟨g₀, hg₀_smooth, hg₀_deriv⟩ := exists_contDiff_iteratedDeriv_zero
    fun k ↦ ((k ! : ℝ) / ((2 * k)! : ℝ)) * iteratedDeriv (2 * k) u 0
  let v : ℝ → ℝ := fun t ↦ u t - g₀ (t ^ 2)
  have hv_smooth : ContDiff ℝ ∞ v := hu.sub (hg₀_smooth.comp (contDiff_id.pow 2))
  have hv_flat := whitney_remainder_flat hu.contDiffAt (Filter.Eventually.of_forall heven)
    hg₀_smooth hg₀_deriv
  have hh_smooth : ContDiff ℝ ∞ (fun s : ℝ ↦ if 0 < s then v (Real.sqrt s) else 0) :=
    contDiff_iff_contDiffAt.mpr fun s ↦ by
      let R : ℝ := max 1 (|s| + 1)
      have h1 : 1 ≤ R := le_max_left _ _
      have h2 : |s| + 1 ≤ R := le_max_right _ _
      exact (flat_even_comp_sqrt_contDiffOn (lt_of_lt_of_le zero_lt_one h1) hv_smooth.contDiffOn
        hv_flat).contDiffAt (isOpen_Iio.mem_nhds (show s < R ^ 2 by nlinarith [le_abs_self s]))
  exact ⟨fun s ↦ g₀ s + if 0 < s then v (Real.sqrt s) else 0, hg₀_smooth.add hh_smooth, fun t ↦
    whitney_eval_sq (heven t) (sub_eq_zero.mp (by simpa [v, iteratedDeriv_zero] using hv_flat 0))⟩

end WhitneyEven

/-! ### 3. `O(n)`-Invariant Smooth Function Factorization -/

section OrthogonalInvariant

private lemma orthogonal_eval_eq_norm_smul {n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hinv : ∀ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), F (T x) = F x) :
    F x = F (‖x‖ • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hnorm_eq : ‖x‖ = ‖‖x‖ • e₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), show ‖e₀‖ = 1 by simp [e₀], mul_one]
  rw [← hinv (ℝ ∙ (x - ‖x‖ • e₀))ᗮ.reflection, Submodule.reflection_sub hnorm_eq]

/-- **Global `O(n)`-invariant smooth factorization.** For `1 ≤ n`, every `C^∞` function on
`EuclideanSpace ℝ (Fin n)` invariant under linear isometry equivalences factors smoothly through
`x ↦ ‖x‖ ^ 2`. -/
theorem exists_contDiff_comp_norm_sq_of_orthogonal_invariant {n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hinv : ∀ (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (x : EuclideanSpace ℝ (Fin n)), F (T x) = F x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x : EuclideanSpace ℝ (Fin n), F x = g (‖x‖ ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  obtain ⟨g, hg_smooth, hg_eq⟩ := exists_contDiff_comp_sq_of_even
    (hF.comp (contDiff_id.smul contDiff_const))
    fun t ↦ by simpa [neg_smul] using hinv (LinearIsometryEquiv.neg ℝ) (t • e₀)
  exact ⟨g, hg_smooth, fun x ↦ (orthogonal_eval_eq_norm_smul hn (fun T ↦ hinv T x)).trans
    (hg_eq ‖x‖)⟩

/-- **Local open-ball `O(n)`-invariant smooth factorization.** For `1 ≤ n` and `0 < r`, every `C^∞`
function on `Metric.ball 0 r` invariant under linear isometry equivalences factors smoothly through
`x ↦ ‖x‖ ^ 2` via a `C^∞` function on `(-∞, r ^ 2)`. -/
theorem exists_contDiffOn_comp_norm_sq_of_orthogonal_invariant_ball {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 r))
    (hinv : ∀ (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 r → F (T x) = F x) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Iio (r ^ 2)) ∧
      ∀ x ∈ Metric.ball 0 r, F x = g (‖x‖ ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hmaps : MapsTo (fun t : ℝ ↦ t • e₀) (Ioo (-r) r) (Metric.ball 0 r) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      show ‖e₀‖ = 1 by simp [e₀], mul_one]
    exact abs_lt.mpr ht
  obtain ⟨g, hg_smooth, hg_eq⟩ := exists_contDiffOn_comp_sq_of_even_Ioo hr
    (hF.comp (contDiff_id.smul contDiff_const).contDiffOn hmaps)
    fun t ht ↦ by simpa [neg_smul] using hinv (LinearIsometryEquiv.neg ℝ) (t • e₀) (hmaps ht)
  refine ⟨g, hg_smooth, fun x hx ↦ (orthogonal_eval_eq_norm_smul hn (fun T ↦ hinv T x hx)).trans
    (hg_eq ‖x‖ ⟨by linarith [norm_nonneg x], by simpa [Metric.mem_ball] using hx⟩)⟩

/-- Positive witness for `O(n)`-invariant smooth functions: `x ↦ ‖x‖ ^ 2` is smooth and invariant
under every linear isometry equivalence of `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_sq_orthogonal_invariant (n : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ∧
      ∀ (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (x : EuclideanSpace ℝ (Fin n)), ‖T x‖ ^ 2 = ‖x‖ ^ 2 :=
  ⟨contDiff_norm_sq ℝ, fun T x ↦ by rw [T.norm_map]⟩

/-- Negative witness for `O(n)`-invariance when `1 ≤ n`: the first coordinate functional
`x ↦ x ⟨0, hn⟩` is smooth but fails to be invariant under negation. -/
theorem exists_not_orthogonal_invariant {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ F ∧
      ¬ (∀ (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (x : EuclideanSpace ℝ (Fin n)), F (T x) = F x) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (⟨0, hn⟩ : Fin n)
  refine ⟨L, L.contDiff, fun h ↦ ?_⟩
  have hneg := h (LinearIsometryEquiv.neg ℝ) (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
  simp [L] at hneg; linarith

end OrthogonalInvariant

/-! ### 4. Bony–Broglia–Colombini–Pernazza Nonnegative Smooth Function Without Smooth Square Root -/

section NonnegNoSmoothSqrt

/-- The Bony–Broglia–Colombini–Pernazza nonnegative smooth function whose nonnegative square root
is not of class `C^2`. -/
noncomputable def nonnegNoSmoothSqrt (t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-1 / t) * (Real.sin (Real.pi / t) ^ 2 + Real.exp (-1 / t ^ 2)) else 0

/-- Definitional unfolding of `ContDiff.nonnegNoSmoothSqrt`. -/
theorem nonnegNoSmoothSqrt_def (t : ℝ) :
    nonnegNoSmoothSqrt t =
      if 0 < t then Real.exp (-1 / t) * (Real.sin (Real.pi / t) ^ 2 + Real.exp (-1 / t ^ 2))
      else 0 := rfl

/-- Evaluation of `ContDiff.nonnegNoSmoothSqrt` on strictly positive inputs. -/
@[simp, grind =] theorem nonnegNoSmoothSqrt_pos_apply {t : ℝ} (ht : 0 < t) :
    nonnegNoSmoothSqrt t =
      Real.exp (-1 / t) * (Real.sin (Real.pi / t) ^ 2 + Real.exp (-1 / t ^ 2)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- `ContDiff.nonnegNoSmoothSqrt` vanishes on `(-∞, 0]`. -/
@[simp, grind =] theorem nonnegNoSmoothSqrt_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    nonnegNoSmoothSqrt t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- `ContDiff.nonnegNoSmoothSqrt` is everywhere nonnegative. -/
theorem nonnegNoSmoothSqrt_nonneg (t : ℝ) : 0 ≤ nonnegNoSmoothSqrt t := by
  rw [nonnegNoSmoothSqrt_def]; split_ifs <;> positivity

private noncomputable def oscGlue (p q : ℝ[X]) (t : ℝ) : ℝ :=
  (p.eval t⁻¹ * Real.sin (2 * Real.pi / t) + q.eval t⁻¹ * Real.cos (2 * Real.pi / t)) *
    expNegInvGlue t

private lemma tendsto_oscGlue_zero (p q : ℝ[X]) : Tendsto (oscGlue p q) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hbound : ∀ t : ℝ, ‖oscGlue p q t‖ ≤
      ‖p.eval t⁻¹ * expNegInvGlue t‖ + ‖q.eval t⁻¹ * expNegInvGlue t‖ := fun t ↦ by
    rw [show oscGlue p q t = Real.sin (2 * Real.pi / t) * (p.eval t⁻¹ * expNegInvGlue t) +
        Real.cos (2 * Real.pi / t) * (q.eval t⁻¹ * expNegInvGlue t) by simp only [oscGlue]; ring]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
      (by rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)))
  exact squeeze_zero_norm hbound (by
    simpa using (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).norm.add
      (expNegInvGlue.tendsto_polynomial_inv_mul_zero q).norm)

private lemma hasDerivAt_oscGlue (p q : ℝ[X]) (t : ℝ) :
    HasDerivAt (oscGlue p q)
      (oscGlue
        (Polynomial.X ^ 2 * (p - Polynomial.derivative p) +
          Polynomial.C (2 * Real.pi) * Polynomial.X ^ 2 * q)
        (Polynomial.X ^ 2 * (q - Polynomial.derivative q) -
          Polynomial.C (2 * Real.pi) * Polynomial.X ^ 2 * p) t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hpos
  · simp only [oscGlue, expNegInvGlue.zero_of_nonpos hlt.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (gt_mem_nhds hlt) fun x hx ↦ by
        simp [oscGlue, expNegInvGlue.zero_of_nonpos hx.le])
  · simp only [oscGlue, expNegInvGlue.zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_oscGlue_zero (p * Polynomial.X) (q * Polynomial.X)).mono_left
      inf_le_left).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x _ ↦ by
        simp only [slope_def_field, sub_zero, oscGlue, Polynomial.eval_mul, Polynomial.eval_X,
          expNegInvGlue.zero, mul_zero, div_eq_mul_inv]; ring)
  · have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv hpos.ne'
    have harg : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi / x) (-(2 * Real.pi) * (t ^ 2)⁻¹) t := by
      rw [show (fun x : ℝ ↦ 2 * Real.pi / x) = fun x : ℝ ↦ (2 * Real.pi) * x⁻¹ from
        funext fun _ ↦ div_eq_mul_inv _ _]
      simpa [mul_neg] using hinv.const_mul (2 * Real.pi)
    refine (((((p.hasDerivAt t⁻¹).comp t hinv).mul ((Real.hasDerivAt_sin _).comp t harg)).add
      (((q.hasDerivAt t⁻¹).comp t hinv).mul ((Real.hasDerivAt_cos _).comp t harg))).mul
      (by simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t)).congr_deriv ?_
    simp only [oscGlue, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, inv_pow]; ring

private lemma contDiff_oscGlue {n : ℕ∞} (p q : ℝ[X]) : ContDiff ℝ n (oscGlue p q) := by
  apply contDiff_all_iff_nat.mpr (fun m ↦ ?_) n
  induction m generalizing p q with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_oscGlue p q t).continuousAt)
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_oscGlue p q t).differentiableAt, by simp, ?_⟩
    rw [show deriv (oscGlue p q) = oscGlue _ _ from funext fun t ↦ (hasDerivAt_oscGlue p q t).deriv]
    exact ih _ _

/-- `ContDiff.nonnegNoSmoothSqrt` is globally `C^∞`. -/
theorem contDiff_nonnegNoSmoothSqrt : ContDiff ℝ ∞ nonnegNoSmoothSqrt := by
  have heq : nonnegNoSmoothSqrt = fun t : ℝ ↦
      (1 / 2 : ℝ) * expNegInvGlue t + oscGlue 0 (Polynomial.C (-(1 / 2 : ℝ))) t +
        expNegInvGlue t * expNegInvGlue (t ^ 2) := funext fun t ↦ by
    by_cases ht : 0 < t
    · rw [nonnegNoSmoothSqrt_pos_apply ht]
      have he1 : expNegInvGlue t = Real.exp (-1 / t) := by
        simp [expNegInvGlue, not_le.mpr ht, div_eq_mul_inv]
      have he2 : expNegInvGlue (t ^ 2) = Real.exp (-1 / t ^ 2) := by
        simp [expNegInvGlue, not_le.mpr (sq_pos_of_pos ht), div_eq_mul_inv]
      have hsin2 : Real.sin (Real.pi / t) ^ 2 = (1 - Real.cos (2 * Real.pi / t)) / 2 := by
        rw [show 2 * Real.pi / t = 2 * (Real.pi / t) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (Real.pi / t)]
      simp only [oscGlue, Polynomial.eval_zero, zero_mul, zero_add, Polynomial.eval_C, he1, he2]
      rw [hsin2]; ring
    · have hle : t ≤ 0 := not_lt.mp ht
      simp [nonnegNoSmoothSqrt_eq_zero_of_nonpos hle, oscGlue, expNegInvGlue.zero_of_nonpos hle]
  rw [heq]
  exact ((contDiff_const.mul expNegInvGlue.contDiff).add (contDiff_oscGlue _ _)).add
    (expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_id.pow 2)))

private lemma hasDerivAt_const_div {c t : ℝ} (hne : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c / x) (-(c / t ^ 2)) t := by
  rw [show (fun x : ℝ ↦ c / x) = fun x : ℝ ↦ c * x⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
  simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hne).const_mul c

private lemma hasDerivAt_exp_neg_inv {t : ℝ} (hne : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-1 / x)) (Real.exp (-1 / t) * (t ^ 2)⁻¹) t :=
  ((hasDerivAt_const_div (c := -1) hne).congr_deriv (by rw [neg_div, neg_neg, one_div])).exp

private lemma hasDerivAt_sin_pi_div_sq {t : ℝ} (hne : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / x) ^ 2)
      (-(Real.pi / t ^ 2) * Real.sin (2 * Real.pi / t)) t := by
  refine ((hasDerivAt_pow 2 (Real.sin (Real.pi / t))).comp t
    ((Real.hasDerivAt_sin _).comp t (hasDerivAt_const_div hne))).congr_deriv ?_
  rw [show 2 * Real.pi / t = 2 * (Real.pi / t) by ring, Real.sin_two_mul]
  simp only [Nat.cast_ofNat]; ring

private lemma hasDerivAt_inv_sq {t : ℝ} (hne : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-2 / t ^ 3) t :=
  ((by simpa [pow_one] using hasDerivAt_pow 2 t :
    HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t).inv (pow_ne_zero 2 hne)).congr_deriv
      (by field_simp [hne])

private lemma hasDerivAt_exp_neg_inv_sq {t : ℝ} (hne : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-1 / x ^ 2)) ((2 / t ^ 3) * Real.exp (-1 / t ^ 2)) t := by
  have harg : HasDerivAt (fun x : ℝ ↦ -1 / x ^ 2) (2 / t ^ 3) t := by
    rw [show (fun x : ℝ ↦ -1 / x ^ 2) = fun x : ℝ ↦ -((x ^ 2)⁻¹) from
      funext fun _ ↦ by rw [neg_div, one_div]]
    exact (hasDerivAt_inv_sq hne).fun_neg.congr_deriv (by ring)
  simpa [mul_comm] using harg.exp

private lemma hasDerivAt_nonnegNoSmoothSqrt_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt nonnegNoSmoothSqrt
      (Real.exp (-1 / t) *
        ((t ^ 2)⁻¹ * (Real.sin (Real.pi / t) ^ 2 + Real.exp (-1 / t ^ 2)) +
          (-(Real.pi / t ^ 2) * Real.sin (2 * Real.pi / t) +
            (2 / t ^ 3) * Real.exp (-1 / t ^ 2)))) t := by
  have hne : t ≠ 0 := ht.ne'
  refine (((hasDerivAt_exp_neg_inv hne).mul
    ((hasDerivAt_sin_pi_div_sq hne).add (hasDerivAt_exp_neg_inv_sq hne))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (lt_mem_nhds ht) fun x hx ↦
        nonnegNoSmoothSqrt_pos_apply hx)).congr_deriv (by simp only [Pi.add_apply]; ring)

private lemma deriv_nonnegNoSmoothSqrt_at_inv_nat {k : ℕ} (hk : 1 ≤ k) :
    deriv nonnegNoSmoothSqrt ((k : ℝ)⁻¹) =
      ((k : ℝ) ^ 2 + 2 * (k : ℝ) ^ 3) * Real.exp (-((k : ℝ) + (k : ℝ) ^ 2)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [(hasDerivAt_nonnegNoSmoothSqrt_pos (inv_pos.mpr hkpos)).deriv,
    show Real.pi / (k : ℝ)⁻¹ = (k : ℝ) * Real.pi by rw [div_inv_eq_mul, mul_comm],
    show 2 * Real.pi / (k : ℝ)⁻¹ = ((2 * k : ℕ) : ℝ) * Real.pi by
      rw [div_inv_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring,
    Real.sin_nat_mul_pi k, Real.sin_nat_mul_pi (2 * k),
    show (((k : ℝ)⁻¹) ^ 2)⁻¹ = (k : ℝ) ^ 2 by rw [inv_pow, inv_inv],
    show 2 / ((k : ℝ)⁻¹) ^ 3 = 2 * (k : ℝ) ^ 3 by rw [inv_pow, div_inv_eq_mul]]
  have hexp : Real.exp (-1 / (k : ℝ)⁻¹) * Real.exp (-1 / ((k : ℝ)⁻¹) ^ 2) =
      Real.exp (-((k : ℝ) + (k : ℝ) ^ 2)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hkpos.ne']; ring
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero]
  rw [← hexp]; ring

private lemma iteratedDeriv_two_nonnegNoSmoothSqrt_at_inv_nat {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv 2 nonnegNoSmoothSqrt ((k : ℝ)⁻¹) =
      2 * Real.pi ^ 2 * (k : ℝ) ^ 4 * Real.exp (-(k : ℝ)) +
        (4 * (k : ℝ) ^ 6 + 4 * (k : ℝ) ^ 5 - 5 * (k : ℝ) ^ 4 - 2 * (k : ℝ) ^ 3) *
          Real.exp (-((k : ℝ) + (k : ℝ) ^ 2)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  set t : ℝ := (k : ℝ)⁻¹
  have htpos : 0 < t := inv_pos.mpr hkpos
  have hne : t ≠ 0 := htpos.ne'
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  let B : ℝ → ℝ := fun x ↦ (x ^ 2)⁻¹ * (Real.sin (Real.pi / x) ^ 2 + Real.exp (-1 / x ^ 2)) +
      (-(Real.pi / x ^ 2) * Real.sin (2 * Real.pi / x) + (2 / x ^ 3) * Real.exp (-1 / x ^ 2))
  have hev : deriv nonnegNoSmoothSqrt =ᶠ[𝓝 t] fun x ↦ Real.exp (-1 / x) * B x :=
    Filter.eventually_of_mem (lt_mem_nhds htpos) fun x hx ↦
      (hasDerivAt_nonnegNoSmoothSqrt_pos hx).deriv
  have hinv3 : HasDerivAt (fun x : ℝ ↦ 2 / x ^ 3) (-6 / t ^ 4) t := by
    rw [show (fun x : ℝ ↦ 2 / x ^ 3) = fun x : ℝ ↦ 2 * (x ^ 3)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact (((by simpa using hasDerivAt_pow 3 t :
      HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t).inv (pow_ne_zero 3 hne)).const_mul 2
      |>.congr_deriv (by field_simp [hne]; ring))
  have hneg_pi_inv2 : HasDerivAt (fun x : ℝ ↦ -(Real.pi / x ^ 2)) (2 * Real.pi / t ^ 3) t := by
    rw [show (fun x : ℝ ↦ -(Real.pi / x ^ 2)) = fun x : ℝ ↦ (-Real.pi) * (x ^ 2)⁻¹ from
      funext fun _ ↦ by rw [div_eq_mul_inv, neg_mul]]
    exact ((hasDerivAt_inv_sq hne).const_mul (-Real.pi)).congr_deriv (by ring)
  have hsin2pi : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi / x))
      (-(2 * Real.pi / t ^ 2) * Real.cos (2 * Real.pi / t)) t :=
    ((Real.hasDerivAt_sin (2 * Real.pi / t)).comp t (hasDerivAt_const_div hne)).congr_deriv
      (by ring)
  have hB : HasDerivAt B _ t :=
    ((hasDerivAt_inv_sq hne).mul ((hasDerivAt_sin_pi_div_sq hne).add
      (hasDerivAt_exp_neg_inv_sq hne))).add
      ((hneg_pi_inv2.mul hsin2pi).add (hinv3.mul (hasDerivAt_exp_neg_inv_sq hne)))
  rw [(((hasDerivAt_exp_neg_inv hne).mul hB).congr_of_eventuallyEq hev).deriv]
  have h2pi : 2 * Real.pi / t = ((2 * k : ℕ) : ℝ) * Real.pi := by
    simp [t, div_inv_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hcos2pi : Real.cos (2 * Real.pi / t) = 1 := by
    rw [h2pi, Real.cos_nat_mul_pi (2 * k)]; simp [pow_mul]
  have hsinpi : Real.sin (Real.pi / t) = 0 := by
    rw [show Real.pi / t = (k : ℝ) * Real.pi by simp [t, div_inv_eq_mul, mul_comm],
      Real.sin_nat_mul_pi]
  have hsin2pi0 : Real.sin (2 * Real.pi / t) = 0 := by rw [h2pi, Real.sin_nat_mul_pi]
  have hexp_mul : Real.exp (-(k : ℝ)) * Real.exp (-((k : ℝ) ^ 2)) =
      Real.exp (-((k : ℝ) + (k : ℝ) ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
  simp only [B, Pi.add_apply, hsinpi, hsin2pi0, hcos2pi,
    show Real.exp (-1 / t) = Real.exp (-(k : ℝ)) by simp [t],
    show Real.exp (-1 / t ^ 2) = Real.exp (-((k : ℝ) ^ 2)) by simp [t, inv_pow]]
  simp only [t, inv_pow, div_inv_eq_mul, inv_inv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, mul_zero, mul_one]
  rw [← hexp_mul]; ring

/-- The nonnegative square root of `ContDiff.nonnegNoSmoothSqrt` is not of class `C^2`. -/
theorem not_contDiff_two_sqrt_nonnegNoSmoothSqrt :
    ¬ ContDiff ℝ 2 (Real.sqrt ∘ nonnegNoSmoothSqrt) := by
  intro hg
  set g : ℝ → ℝ := Real.sqrt ∘ nonnegNoSmoothSqrt
  have hsq : ∀ t : ℝ, g t ^ 2 = nonnegNoSmoothSqrt t := fun t ↦
    Real.sq_sqrt (nonnegNoSmoothSqrt_nonneg t)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg'_diff : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp hg).2.2.differentiable (by norm_num)
  have hkey : ∀ t : ℝ, 0 < t → iteratedDeriv 2 g t = (iteratedDeriv 2 nonnegNoSmoothSqrt t -
      (deriv nonnegNoSmoothSqrt t) ^ 2 / (2 * nonnegNoSmoothSqrt t)) / (2 * g t) := fun t ht ↦ by
    have hf_pos : 0 < nonnegNoSmoothSqrt t := by rw [nonnegNoSmoothSqrt_pos_apply ht]; positivity
    have hg_pos : 0 < g t := Real.sqrt_pos.mpr hf_pos
    have hd1 : ∀ x : ℝ, 2 * g x * deriv g x = deriv nonnegNoSmoothSqrt x := fun x ↦ by
      have h1 : HasDerivAt (fun y ↦ g y ^ 2) (2 * g x * deriv g x) x :=
        (((hg_diff x).hasDerivAt).pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      rw [show (fun y ↦ g y ^ 2) = nonnegNoSmoothSqrt from funext hsq] at h1
      exact h1.deriv.symm
    have hd2 : 2 * (deriv g t) ^ 2 + 2 * g t * iteratedDeriv 2 g t =
        iteratedDeriv 2 nonnegNoSmoothSqrt t := by
      have h1 : HasDerivAt (fun y ↦ 2 * g y * deriv g y)
          (2 * (deriv g t) ^ 2 + 2 * g t * deriv (deriv g) t) t :=
        (((hg_diff t).hasDerivAt.const_mul 2).mul (hg'_diff t).hasDerivAt).congr_deriv (by ring)
      rw [show (fun y ↦ 2 * g y * deriv g y) = deriv nonnegNoSmoothSqrt from funext hd1] at h1
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      exact h1.deriv.symm
    have h2gne : 2 * g t ≠ 0 := by positivity
    have h2fne : 2 * nonnegNoSmoothSqrt t ≠ 0 := by positivity
    rw [show deriv g t = deriv nonnegNoSmoothSqrt t / (2 * g t) by
      have := hd1 t; field_simp [h2gne]; linarith,
      show 2 * (deriv nonnegNoSmoothSqrt t / (2 * g t)) ^ 2 =
        deriv nonnegNoSmoothSqrt t ^ 2 / (2 * nonnegNoSmoothSqrt t) by
          rw [← hsq t]; field_simp [h2gne]] at hd2
    have hmul := congrArg (· * (2 * nonnegNoSmoothSqrt t))
      (show 2 * g t * iteratedDeriv 2 g t = iteratedDeriv 2 nonnegNoSmoothSqrt t -
        deriv nonnegNoSmoothSqrt t ^ 2 / (2 * nonnegNoSmoothSqrt t) by linarith)
    field_simp [h2gne, h2fne] at hmul ⊢; linarith
  have hlower : ∀ k : ℕ, 2 ≤ k →
      Real.pi ^ 2 * (k : ℝ) ^ 4 * Real.exp ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2) ≤
        iteratedDeriv 2 g ((k : ℝ)⁻¹) := fun k hk ↦ by
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have htpos : 0 < (k : ℝ)⁻¹ := inv_pos.mpr hkpos
    set E : ℝ := Real.exp (-((k : ℝ) + (k : ℝ) ^ 2))
    set Eh : ℝ := Real.exp (-((k : ℝ) + (k : ℝ) ^ 2) / 2)
    have hE_pos : 0 < E := Real.exp_pos _
    have hEh_pos : 0 < Eh := Real.exp_pos _
    have hf_val : nonnegNoSmoothSqrt ((k : ℝ)⁻¹) = E := by
      rw [nonnegNoSmoothSqrt_pos_apply htpos,
        show Real.pi / (k : ℝ)⁻¹ = (k : ℝ) * Real.pi by rw [div_inv_eq_mul, mul_comm],
        Real.sin_nat_mul_pi k]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [← Real.exp_add]; congr 1; field_simp [hkpos.ne']; ring
    have hg_val : g ((k : ℝ)⁻¹) = Eh := by
      change Real.sqrt (nonnegNoSmoothSqrt ((k : ℝ)⁻¹)) = _; rw [hf_val, ← Real.exp_half]
    have hkey_k := hkey ((k : ℝ)⁻¹) htpos
    rw [iteratedDeriv_two_nonnegNoSmoothSqrt_at_inv_nat (by omega),
      deriv_nonnegNoSmoothSqrt_at_inv_nat (by omega), hf_val, hg_val] at hkey_k
    have hdiv1 : Real.exp (-(k : ℝ)) / Eh = Real.exp ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hdiv2 : E / Eh = Eh := by rw [← Real.exp_sub]; congr 1; ring
    have hnum : (4 * (k : ℝ) ^ 6 + 4 * (k : ℝ) ^ 5 - 5 * (k : ℝ) ^ 4 - 2 * (k : ℝ) ^ 3) * E -
        (((k : ℝ) ^ 2 + 2 * (k : ℝ) ^ 3) * E) ^ 2 / (2 * E) =
          (2 * (k : ℝ) ^ 6 + 2 * (k : ℝ) ^ 5 - 11 / 2 * (k : ℝ) ^ 4 - 2 * (k : ℝ) ^ 3) * E := by
      field_simp [hE_pos.ne']; ring
    rw [hkey_k, add_sub_assoc, hnum, add_div,
      show 2 * Real.pi ^ 2 * (k : ℝ) ^ 4 * Real.exp (-(k : ℝ)) / (2 * Eh) =
        Real.pi ^ 2 * (k : ℝ) ^ 4 * (Real.exp (-(k : ℝ)) / Eh) by ring, hdiv1,
      show (2 * (k : ℝ) ^ 6 + 2 * (k : ℝ) ^ 5 - 11 / 2 * (k : ℝ) ^ 4 - 2 * (k : ℝ) ^ 3) * E /
        (2 * Eh) = ((k : ℝ) ^ 6 + (k : ℝ) ^ 5 - 11 / 4 * (k : ℝ) ^ 4 - (k : ℝ) ^ 3) * (E / Eh)
          by ring, hdiv2]
    have hpoly : 0 ≤ (k : ℝ) ^ 6 + (k : ℝ) ^ 5 - 11 / 4 * (k : ℝ) ^ 4 - (k : ℝ) ^ 3 := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hsqk : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hcubk : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
      rw [show (k : ℝ) ^ 6 + (k : ℝ) ^ 5 - 11 / 4 * (k : ℝ) ^ 4 - (k : ℝ) ^ 3 =
        (k : ℝ) ^ 3 * ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 11 / 4 * (k : ℝ) - 1) by ring]
      exact mul_nonneg (by positivity) (by nlinarith)
    linarith [mul_nonneg hpoly hEh_pos.le]
  have htend :
      Tendsto (fun k : ℕ ↦ iteratedDeriv 2 g ((k : ℝ)⁻¹)) atTop (𝓝 (iteratedDeriv 2 g 0)) :=
    ((hg.continuous_iteratedDeriv 2 le_rfl).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (lt_add_one (iteratedDeriv 2 g 0))))
  let k : ℕ := max (max N 2) (Nat.ceil (|iteratedDeriv 2 g 0| + 1))
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right N 2).trans (le_max_left _ _)
  have hk_bound : |iteratedDeriv 2 g 0| + 1 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (max N 2) _)
  have hlt := hN k ((le_max_left N 2).trans (le_max_left _ _))
  have hlow := hlower k ((le_max_right N 2).trans (le_max_left _ _))
  have hexp_ge : (1 : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2) := by
    nlinarith [Real.add_one_le_exp ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2)]
  have hpi2_ge : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hk4 : (k : ℝ) ≤ 4 * (k : ℝ) ^ 4 := by
    have hsqk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
      rw [show (k : ℝ) ^ 4 = ((k : ℝ) ^ 2) ^ 2 by ring]; nlinarith
    linarith
  have h1 : 4 * (k : ℝ) ^ 4 ≤
      Real.pi ^ 2 * (k : ℝ) ^ 4 * Real.exp ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2) :=
    calc 4 * (k : ℝ) ^ 4 = (4 * (k : ℝ) ^ 4) * 1 := by ring
      _ ≤ (Real.pi ^ 2 * (k : ℝ) ^ 4) * Real.exp ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2) := by gcongr
  linarith [le_abs_self (iteratedDeriv 2 g 0)]

/-- The nonnegative square root of `ContDiff.nonnegNoSmoothSqrt` is not of class `C^∞`. -/
theorem not_contDiff_infty_sqrt_nonnegNoSmoothSqrt :
    ¬ ContDiff ℝ ∞ (Real.sqrt ∘ nonnegNoSmoothSqrt) :=
  fun h ↦ not_contDiff_two_sqrt_nonnegNoSmoothSqrt (h.of_le (by simp))

end NonnegNoSmoothSqrt

end ContDiff
