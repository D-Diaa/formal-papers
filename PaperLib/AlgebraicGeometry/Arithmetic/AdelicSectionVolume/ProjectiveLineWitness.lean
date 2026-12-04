/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ArithmeticVolumeHomogeneity
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.BirationalInvariance
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Projective Line Witnesses for Adelic Section Volume

Concrete geometric realizations of `AdelicGradedSectionRing` on $\mathbb{P}^1_{\mathbb{Z}}$ with
the Weil and Fubini–Study sup-metrics on $\mathcal{O}_{\mathbb{P}^1_{\mathbb{Z}}}(a, \lambda)$,
together with a non-surjective birational conductor-multiplier subring witness. All proofs use
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

open Filter Topology Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLib.AlgebraicGeometry.AdelicSectionVolume

/-! ### Degree-Bounded Integral Polynomials $H^0(\mathbb{P}^1_{\mathbb{Z}}, \mathcal{O}(m))$ -/

section PolyDegLe

/-- The $\mathbb{Z}$-lattice $H^0(\mathbb{P}^1_{\mathbb{Z}}, \mathcal{O}(m))$ of integral
polynomials of degree at most $m$. -/
def polyDegLe (m : ℕ) : Submodule ℤ (Polynomial ℤ) where
  carrier := {p : Polynomial ℤ | p.natDegree ≤ m}
  zero_mem' := by simp
  add_mem' := fun {p q} hp hq ↦ le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)
  smul_mem' := fun c {p} hp ↦ le_trans (Polynomial.natDegree_smul_le c p) hp

theorem polyDegLe_def (m : ℕ) :
    (polyDegLe m : Set (Polynomial ℤ)) = {p : Polynomial ℤ | p.natDegree ≤ m} := by rfl

@[simp, grind =] theorem mem_polyDegLe_iff (m : ℕ) (p : Polynomial ℤ) :
    p ∈ polyDegLe m ↔ p.natDegree ≤ m := by rfl

private lemma polyDegLe_mul_mem {m n : ℕ} {p q : Polynomial ℤ}
    (hp : p ∈ polyDegLe m) (hq : q ∈ polyDegLe n) : p * q ∈ polyDegLe (m + n) :=
  le_trans Polynomial.natDegree_mul_le (add_le_add hp hq)

private lemma one_le_sqrt_succ (m : ℕ) : (1 : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)

private lemma polyDegLe_as_sum (m : ℕ) {p : Polynomial ℤ} (hp : p ∈ polyDegLe m) :
    ∑ i : Fin (m + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (i : ℕ) = p := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C (p.coeff i) * Polynomial.X ^ i) (m + 1)]
  exact (Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private lemma polyDegLe_aeval_sum (m : ℕ) {p : Polynomial ℤ} (hp : p ∈ polyDegLe m) (z : ℂ) :
    Polynomial.aeval z p = ∑ i : Fin (m + 1), (p.coeff i : ℂ) * z ^ (i : ℕ) := by
  conv_lhs => rw [← polyDegLe_as_sum m hp]
  simp [map_sum, map_mul, map_pow]

private lemma coeff_sum_C_mul_X_pow {m : ℕ} (f : Fin (m + 1) → ℤ) (j : ℕ) :
    (∑ i : Fin (m + 1), Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin (m + 1), if j = (i : ℕ) then f i else 0 := by
  have h := map_sum (Polynomial.lcoeff ℤ j)
    (fun i : Fin (m + 1) ↦ Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) Finset.univ
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at h; exact h

/-- The standard monomial $\mathbb{Z}$-basis $\{1, X, \dots, X^m\}$ of `polyDegLe m`. -/
noncomputable def polyDegLeBasis (m : ℕ) : Module.Basis (Fin (m + 1)) ℤ (polyDegLe m) :=
  Module.Basis.ofRepr
    { toFun := fun p ↦ Finsupp.equivFunOnFinite.symm (fun i : Fin (m + 1) ↦ p.1.coeff i)
      invFun := fun f ↦
        ⟨∑ i : Fin (m + 1), Polynomial.C (f i) * Polynomial.X ^ (i : ℕ),
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
            le_trans (Polynomial.natDegree_C_mul_le _ _)
              (le_trans (Polynomial.natDegree_X_pow_le _) (Nat.lt_succ_iff.mp i.2))⟩
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp
      left_inv := fun p ↦ Subtype.ext (polyDegLe_as_sum m p.2)
      right_inv := fun f ↦ by
        ext j
        change (∑ i : Fin (m + 1), Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff j = f j
        rw [coeff_sum_C_mul_X_pow, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hij
        · intro hj; exact absurd (Finset.mem_univ j) hj }

@[simp, grind =] theorem polyDegLeBasis_repr_apply (m : ℕ) (p : polyDegLe m) (i : Fin (m + 1)) :
    (polyDegLeBasis m).repr p i = p.1.coeff i := by rfl

@[simp] theorem polyDegLeBasis_apply (m : ℕ) (i : Fin (m + 1)) :
    ((polyDegLeBasis m i : polyDegLe m) : Polynomial ℤ) = Polynomial.X ^ (i : ℕ) := by
  change (∑ j : Fin (m + 1),
    Polynomial.C (Finsupp.single i (1 : ℤ) j) * Polynomial.X ^ (j : ℕ)) = Polynomial.X ^ (i : ℕ)
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [Finsupp.single_eq_of_ne hji]; simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

end PolyDegLe

/-! ### Real Parseval Identity on Circles $|z| = r$ -/

section Parseval

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsi : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      rw [show (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j by ext x; simp]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsi,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_cos_int_mul_two_pi (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) =
      if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ :=
      fun θ _ ↦ by
        have h1 : HasDerivAt (fun t ↦ (n : ℝ) * t) (n : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
        simpa [mul_div_cancel_right₀ _ hn'] using
          ((Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ h1).div_const (n : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]; simp

private lemma continuous_aeval_circle_sq (m : ℕ) {p : Polynomial ℤ} (hp : p ∈ polyDegLe m) (r : ℝ) :
    Continuous fun θ : ℝ ↦
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) p‖ ^ 2 := by
  have : (fun θ : ℝ ↦ Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) p) =
      fun θ : ℝ ↦ ∑ j : Fin (m + 1),
        (p.coeff j : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (j : ℕ) := by
    ext θ; exact polyDegLe_aeval_sum m hp _
  exact (Continuous.norm (this ▸ by fun_prop)).pow 2

/-- Real Parseval identity on the circle $|z| = r$ for integral polynomials of degree at most $m$.
-/
theorem parseval_circle_poly (m : ℕ) {p : Polynomial ℤ} (hp : p ∈ polyDegLe m) (r : ℝ) :
    ∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 * r ^ (2 * (j : ℕ)) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) p‖ ^ 2 := by
  let a : Fin (m + 1) → ℝ := fun j ↦ (p.coeff j : ℝ) * r ^ (j : ℕ)
  have hpoint : ∀ θ : ℝ,
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) p‖ ^ 2 =
        ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
          a j * a k * Real.cos (((((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) : ℝ) * θ) := fun θ ↦ by
    have heval : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) p =
        ∑ j : Fin (m + 1), (a j : ℂ) *
          (((Real.cos (((j : ℕ) : ℝ) * θ) : ℝ) : ℂ) +
            ((Real.sin (((j : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
      rw [polyDegLe_aeval_sum m hp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← Complex.exp_nat_mul,
        show ((j : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          ((((j : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [a, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow, mul_assoc]
    have hre : (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) p).re =
        ∑ j : Fin (m + 1), a j * Real.cos (((j : ℕ) : ℝ) * θ) := by
      rw [heval, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    have him : (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) p).im =
        ∑ j : Fin (m + 1), a j * Real.sin (((j : ℕ) : ℝ) * θ) := by
      rw [heval, Complex.im_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, zero_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him,
      Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (((((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) : ℝ) * θ) =
      ((j : ℕ) : ℝ) * θ - ((k : ℕ) : ℝ) * θ by push_cast; ring, Real.cos_sub]; ring
  simp_rw [hpoint]; rw [intervalIntegral_finset_sum]
  · have hinner : ∀ j : Fin (m + 1), (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin (m + 1),
        a j * a k * Real.cos (((((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) : ℝ) * θ)) =
        a j * a j * (2 * Real.pi) := fun j ↦ by
      rw [intervalIntegral_finset_sum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_cos_int_mul_two_pi]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          have hne : ((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) ≠ 0 := fun h ↦ hkj (Fin.ext (by omega))
          simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _; exact (by fun_prop : Continuous fun θ : ℝ ↦ a j * a k *
          Real.cos (((((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) : ℝ) * θ)).intervalIntegrable _ _
    simp_rw [hinner, ← Finset.sum_mul]
    rw [mul_comm _ (2 * Real.pi), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [a]; rw [pow_mul', ← mul_pow]; ring
  · intro j _; exact (by fun_prop : Continuous fun θ : ℝ ↦ ∑ k : Fin (m + 1), a j * a k *
      Real.cos (((((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) : ℝ) * θ)).intervalIntegrable _ _

end Parseval

/-! ### Shared Asymptotic, Box-Count, and Veronese–Twist Helpers -/

section SharedHelpers

private lemma tendsto_log_nat_div_self :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
  (by simpa [pow_one, one_mul, add_zero] using
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_linear_rank_geom (a : ℕ) :
    Tendsto (fun m : ℕ ↦ (((a * m + 1 : ℕ) : ℝ) * ((1 : ℕ).factorial : ℝ)) / ((m : ℝ) ^ 1))
      atTop (𝓝 (a : ℝ)) := by
  have h0 : Tendsto (fun m : ℕ ↦ (a : ℝ) + (1 : ℝ) / (m : ℝ)) atTop (𝓝 (a : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (a : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one, Nat.cast_add, Nat.cast_mul]
  field_simp [hm_ne]

private lemma tendsto_linear_const_div_sq (C : ℝ) :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * C / ((m : ℝ) ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun m : ℕ ↦ C * ((1 : ℝ) / (m : ℝ) + (1 : ℝ) / (m : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa [div_pow, one_pow] using (h0.add (h0.pow 2)).const_mul C
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_add, Nat.cast_one]; field_simp [hm_ne]

private lemma tendsto_lin_log_mul_div_sq {C : ℝ} (hC : 1 ≤ C) :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.log (C * (m : ℝ)) / ((m : ℝ) ^ 2))
      atTop (𝓝 0) := by
  have hhi : Tendsto (fun m : ℕ ↦ 2 * (Real.log C / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      tendsto_log_nat_div_self).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith)))
      (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (C * (m : ℝ)) :=
      Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show m + 1 ≤ 2 * m by omega)
    calc ((m + 1 : ℕ) : ℝ) * Real.log (C * (m : ℝ)) / ((m : ℝ) ^ 2)
        ≤ 2 * (m : ℝ) * Real.log (C * (m : ℝ)) / ((m : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 hlog_nn) (by positivity)
      _ = 2 * (Real.log C / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ)) := by
          rw [Real.log_mul (by linarith) (ne_of_gt hm_pos)]; field_simp [ne_of_gt hm_pos]

private lemma hasControlledDistortion_of_unit_sqrt {A : Type*} [CommRing A]
    (R : AdelicGradedSectionRing A) (hrank : ∀ m : ℕ, R.rank m = m + 1)
    (hdist : ∀ m : ℕ, R.distortion m = Real.sqrt ((m + 1 : ℕ) : ℝ)) :
    HasControlledDistortion 1 R := by
  rw [hasControlledDistortion_def]
  refine ⟨⟨2, fun m hm ↦ by rw [hrank m, pow_one]; exact_mod_cast (by omega : m + 1 ≤ 2 * m)⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_lin_log_mul_div_sq (C := 6) (by norm_num)) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with m _
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (le_trans (by linarith [R.one_le_distortion m]) (Nat.le_ceil _))))
      (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    rw [hrank m, hdist m]
    have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
      le_trans (Real.sqrt_le_sqrt (by nlinarith)) (le_of_eq (Real.sqrt_sq (by linarith)))
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show m + 1 ≤ 2 * m by omega)
    have hceil : (Nat.ceil (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) : ℝ) ≤ 6 * (m : ℝ) := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ))
      nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_of_lt_of_le (by positivity) (Nat.le_ceil _)) hceil)
      (Nat.cast_nonneg _)) (by positivity)

private lemma ennreal_ofReal_div_sq {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal (x * ((1 + 1).factorial : ℝ) / ((m : ℝ) ^ 2)) =
      ENNReal.ofReal x * ((1 + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ 2) := by
  rw [ENNReal.ofReal_div_of_pos (pow_pos (Nat.cast_pos.mpr (by omega)) 2), ENNReal.ofReal_mul hx,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

private lemma hermitianSmallSectionLogCount_diag_le {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd_pos : ∀ j, 0 < d j) (hd_le1 : ∀ j, d j ≤ 1)
    {S : Set (Polynomial ℤ)} (hS_pos : 1 ≤ S.ncard)
    (hS_sub : ∀ p ∈ S, p ∈ polyDegLe m ∧ ∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 * d j ≤ 1) :
    Real.log (S.ncard : ℝ) ≤
      -(1 / 2 : ℝ) * Real.log (Matrix.diagonal d).det + ((m + 1 : ℕ) : ℝ) * Real.log 3 := by
  classical
  let R : Fin (m + 1) → ℝ := fun j ↦ Real.sqrt (d j)⁻¹
  let M : Fin (m + 1) → ℕ := fun j ↦ Nat.floor (R j)
  let box : Finset (Fin (m + 1) → ℤ) :=
    Fintype.piFinset fun j : Fin (m + 1) ↦ Finset.Icc (-(M j : ℤ)) (M j : ℤ)
  let φ : (Fin (m + 1) → ℤ) → Polynomial ℤ :=
    fun z ↦ ∑ j : Fin (m + 1), Polynomial.C (z j) * Polynomial.X ^ (j : ℕ)
  have hsub : S ⊆ (box.image φ : Set (Polynomial ℤ)) := fun p hp ↦ by
    obtain ⟨hp_mem, hsq⟩ := hS_sub p hp
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun j ↦ p.coeff j, ?_,
      polyDegLe_as_sum m hp_mem⟩)
    rw [Fintype.mem_piFinset]; intro j
    have hterm : (p.coeff j : ℝ) ^ 2 * d j ≤ 1 := le_trans
      (Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ (p.coeff i : ℝ) ^ 2 * d i)
        (fun i _ ↦ mul_nonneg (sq_nonneg _) (le_of_lt (hd_pos i))) (Finset.mem_univ j)) hsq
    have hsq_j : (p.coeff j : ℝ) ^ 2 ≤ (d j)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hterm (le_of_lt (inv_pos.mpr (hd_pos j)))
      rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt (hd_pos j)), mul_one, one_mul] at this
    have habs : ((p.coeff j).natAbs : ℝ) ≤ R j := by
      have h1 : |(p.coeff j : ℝ)| ≤ R j := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_j
      rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h1
    exact Finset.mem_Icc.mpr (abs_le.mp (show |p.coeff j| ≤ (M j : ℤ) by
      rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_floor habs))
  have hcard : S.ncard ≤ ∏ j : Fin (m + 1), (2 * M j + 1) := calc
    S.ncard ≤ (box.image φ : Set (Polynomial ℤ)).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (box.image φ).card := Set.ncard_coe_finset _
    _ ≤ box.card := Finset.card_image_le
    _ = ∏ j : Fin (m + 1), (Finset.Icc (-(M j : ℤ)) (M j : ℤ)).card := by
      simp [box, Fintype.card_piFinset]
    _ = ∏ j : Fin (m + 1), (2 * M j + 1) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [Int.card_Icc]; omega
  have hreal : (S.ncard : ℝ) ≤ ∏ j : Fin (m + 1), (3 * R j) := calc
    (S.ncard : ℝ) ≤ ((∏ j : Fin (m + 1), (2 * M j + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ∏ j : Fin (m + 1), (2 * (M j : ℝ) + 1) := by push_cast; rfl
    _ ≤ ∏ j : Fin (m + 1), (3 * R j) := by
      gcongr with j _
      have hRj : (1 : ℝ) ≤ R j := by
        rw [Real.le_sqrt zero_le_one (inv_nonneg.mpr (le_of_lt (hd_pos j)))]
        simpa using (one_le_inv₀ (hd_pos j)).mpr (hd_le1 j)
      linarith [Nat.floor_le (Real.sqrt_nonneg (d j)⁻¹)]
  calc Real.log (S.ncard : ℝ) ≤ Real.log (∏ j : Fin (m + 1), (3 * R j)) :=
        Real.log_le_log (by exact_mod_cast hS_pos) hreal
    _ = ∑ j : Fin (m + 1), Real.log (3 * R j) := Real.log_prod fun j _ ↦
        ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr (inv_pos.mpr (hd_pos j))))
    _ = -(1 / 2 : ℝ) * Real.log (Matrix.diagonal d).det + ((m + 1 : ℕ) : ℝ) * Real.log 3 := by
        rw [Matrix.det_diagonal, Real.log_prod fun j _ ↦ ne_of_gt (hd_pos j)]
        have hterm : ∀ j : Fin (m + 1),
            Real.log (3 * R j) = Real.log 3 - (1 / 2 : ℝ) * Real.log (d j) := fun j ↦ by
          rw [Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (inv_pos.mpr (hd_pos j)))),
            Real.log_sqrt (le_of_lt (inv_pos.mpr (hd_pos j))), Real.log_inv]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring

private lemma ennrealArakelovVol_le_of_hermitian_box {A : Type*} [CommRing A]
    (R : AdelicGradedSectionRing A) (hdist : HasControlledDistortion 1 R) {v : ℝ}
    (hchi : Tendsto (fun m : ℕ ↦
      R.arakelovEulerChar m * ((1 + 1).factorial : ℝ) / ((m : ℝ) ^ 2)) atTop (𝓝 v))
    (hlog : ∀ m : ℕ, R.hermitianSmallSectionLogCount m ≤
      R.arakelovEulerChar m + ((m + 1 : ℕ) : ℝ) * Real.log 3) :
    ennrealArakelovVol 1 R ≤ ENNReal.ofReal v := by
  rw [ennrealArakelovVol_eq_ennrealHermitianVol hdist, ennrealHermitianVol_def]
  let g : ℕ → ℝ := fun m ↦
    R.arakelovEulerChar m * ((1 + 1).factorial : ℝ) / ((m : ℝ) ^ 2) +
      ((m + 1 : ℕ) : ℝ) * (Real.log 3 * ((1 + 1).factorial : ℝ)) / ((m : ℝ) ^ 2)
  have hg : Tendsto g atTop (𝓝 v) := by
    have h := hchi.add (tendsto_linear_const_div_sq (Real.log 3 * ((1 + 1).factorial : ℝ)))
    rw [add_zero] at h; exact h
  have hpt : (fun m : ℕ ↦ ENNReal.ofReal (R.hermitianSmallSectionLogCount m) *
      ((1 + 1).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (1 + 1))) ≤ᶠ[atTop]
      fun m : ℕ ↦ ENNReal.ofReal (g m) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [← ennreal_ofReal_div_sq (R.hermitianSmallSectionLogCount_nonneg m) hm]
    apply ENNReal.ofReal_le_ofReal
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hlog m) (Nat.cast_nonneg (1 + 1).factorial))
      (pow_nonneg (Nat.cast_nonneg m) 2)
    rw [add_mul, add_div, mul_assoc] at h1; exact h1
  exact le_trans (Filter.limsup_le_limsup hpt)
    (le_of_eq ((ENNReal.continuous_ofReal.tendsto v).comp hg).limsup_eq)

private lemma arakelovVol_veronese_twistMetric_eq {A : Type*} [CommRing A] [NoZeroDivisors A]
    (R : AdelicGradedSectionRing A) {a : ℕ} (ha : 1 ≤ a) {lam : ℝ}
    (hcond : ennrealArakelovVol 1 (R.twistMetric (lam / a)) = 0 ∨
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ s ∈ (R.twistMetric (lam / a)).smallSections r, s ≠ 0) :
    arakelovVol 1 ((R.veronese a).twistMetric lam) =
      (a : ℝ) ^ 2 * arakelovVol 1 (R.twistMetric (lam / a)) := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsmall : ∀ m : ℕ, ((R.veronese a).twistMetric lam).smallSections m =
      ((R.twistMetric (lam / a)).veronese a).smallSections m := fun m ↦ by
    ext s
    simp only [AdelicGradedSectionRing.mem_smallSections_iff,
      AdelicGradedSectionRing.twistMetric_sections, AdelicGradedSectionRing.twistMetric_supNorm,
      AdelicGradedSectionRing.veronese_sections, AdelicGradedSectionRing.veronese_supNorm]
    rw [show -((a * m : ℕ) : ℝ) * (lam / (a : ℝ)) = -(m : ℝ) * lam by push_cast; field_simp [ha_ne]]
  have heq : arakelovVol 1 ((R.veronese a).twistMetric lam) =
      arakelovVol 1 ((R.twistMetric (lam / a)).veronese a) := by
    simp only [arakelovVol_def, ennrealArakelovVol_def,
      AdelicGradedSectionRing.smallSectionLogCount_def, hsmall]
  rw [heq]; exact arakelovVol_veronese 1 (R.twistMetric (lam / a)) (by omega) hcond

end SharedHelpers

/-! ### Canonical Weil Sup-Metric on $\mathcal{O}_{\mathbb{P}^1_{\mathbb{Z}}}(a, \lambda)$ -/

section WeilMetric

/-- The canonical Weil supremum norm $\|p\|_{\mathrm{Weil}} = \sup_{|z| \le 1} |p(z)|$. -/
noncomputable def weilSupNorm (p : Polynomial ℤ) : ℝ :=
  sSup {x : ℝ | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ x = ‖Polynomial.aeval z p‖}

theorem weilSupNorm_def (p : Polynomial ℤ) :
    weilSupNorm p = sSup {x : ℝ | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ x = ‖Polynomial.aeval z p‖} := by rfl

private lemma weilSupNorm_bddAbove (p : Polynomial ℤ) :
    BddAbove {x : ℝ | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ x = ‖Polynomial.aeval z p‖} := by
  refine ⟨∑ i : Fin (p.natDegree + 1), |(p.coeff i : ℝ)|, ?_⟩
  rintro x ⟨z, hz, rfl⟩; rw [polyDegLe_aeval_sum p.natDegree (le_refl p.natDegree)]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

theorem norm_aeval_le_weilSupNorm (p : Polynomial ℤ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Polynomial.aeval z p‖ ≤ weilSupNorm p :=
  le_csSup (weilSupNorm_bddAbove p) ⟨z, hz, rfl⟩

theorem weilSupNorm_le (p : Polynomial ℤ) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Polynomial.aeval z p‖ ≤ B) : weilSupNorm p ≤ B :=
  csSup_le ⟨‖Polynomial.aeval (0 : ℂ) p‖, 0, by simp, rfl⟩
    (by rintro _ ⟨z, hz, rfl⟩; exact hB z hz)

@[simp] theorem weilSupNorm_nonneg (p : Polynomial ℤ) : 0 ≤ weilSupNorm p :=
  le_trans (norm_nonneg _) (norm_aeval_le_weilSupNorm p (z := 0) (by simp))

@[simp] theorem weilSupNorm_zero : weilSupNorm 0 = 0 :=
  le_antisymm (weilSupNorm_le 0 fun _ _ ↦ by simp) (weilSupNorm_nonneg 0)

@[simp] theorem weilSupNorm_one : weilSupNorm 1 = 1 :=
  le_antisymm (weilSupNorm_le 1 fun _ _ ↦ by simp)
    (by simpa using norm_aeval_le_weilSupNorm 1 (z := 0) (by simp))

theorem weilSupNorm_zsmul (k : ℤ) (p : Polynomial ℤ) :
    weilSupNorm (k • p) = |(k : ℝ)| * weilSupNorm p := by
  have hnorm : ∀ z : ℂ, ‖Polynomial.aeval z (k • p)‖ = |(k : ℝ)| * ‖Polynomial.aeval z p‖ :=
    fun z ↦ by rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  apply le_antisymm
  · exact weilSupNorm_le _ fun z hz ↦ by
      rw [hnorm]; exact mul_le_mul_of_nonneg_left (norm_aeval_le_weilSupNorm p hz) (abs_nonneg _)
  · by_cases hk : k = 0
    · subst hk; simp
    · have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
      rw [← le_div_iff₀' hk_pos]
      exact weilSupNorm_le p fun z hz ↦ by
        rw [le_div_iff₀' hk_pos, ← hnorm z]; exact norm_aeval_le_weilSupNorm (k • p) hz

theorem weilSupNorm_add_le (p q : Polynomial ℤ) :
    weilSupNorm (p + q) ≤ weilSupNorm p + weilSupNorm q :=
  weilSupNorm_le _ fun z hz ↦ by
    rw [map_add]; exact le_trans (norm_add_le _ _)
      (add_le_add (norm_aeval_le_weilSupNorm p hz) (norm_aeval_le_weilSupNorm q hz))

theorem weilSupNorm_mul_le (p q : Polynomial ℤ) :
    weilSupNorm (p * q) ≤ weilSupNorm p * weilSupNorm q :=
  weilSupNorm_le _ fun z hz ↦ by
    rw [map_mul, norm_mul]; exact mul_le_mul (norm_aeval_le_weilSupNorm p hz)
      (norm_aeval_le_weilSupNorm q hz) (norm_nonneg _) (weilSupNorm_nonneg p)

private lemma polyDegLe_hermitianNorm_one_sq (m : ℕ) {p : Polynomial ℤ} (hp : p ∈ polyDegLe m) :
    hermitianNormOfGram (polyDegLeBasis m) 1 ⟨p, hp⟩ ^ 2 =
      ∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [hermitianNormOfGram_sq (polyDegLeBasis m) Matrix.PosDef.one]
  simp [dotProduct, Matrix.one_mulVec, basisCoordReal_apply, sq]

private lemma polyDegLe_hermitianNorm_one_le_weilSupNorm (m : ℕ) {p : Polynomial ℤ}
    (hp : p ∈ polyDegLe m) :
    hermitianNormOfGram (polyDegLeBasis m) 1 ⟨p, hp⟩ ≤ weilSupNorm p := by
  have hsq : hermitianNormOfGram (polyDegLeBasis m) 1 ⟨p, hp⟩ ^ 2 ≤ weilSupNorm p ^ 2 := by
    rw [polyDegLe_hermitianNorm_one_sq m hp]
    have hparseval := parseval_circle_poly m hp 1
    simp only [one_pow, mul_one, Complex.ofReal_one, one_mul] at hparseval
    have hcont : Continuous fun θ : ℝ ↦
        ‖Polynomial.aeval (Complex.exp ((θ : ℂ) * Complex.I)) p‖ ^ 2 := by
      simpa using continuous_aeval_circle_sq m hp 1
    have hle := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (by positivity) (hcont.intervalIntegrable _ _) intervalIntegrable_const fun θ _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_aeval_le_weilSupNorm p (by rw [Complex.norm_exp_ofReal_mul_I])) 2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle; rw [hparseval]
    calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * weilSupNorm p ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = weilSupNorm p ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  nlinarith [hermitianNormOfGram_nonneg (polyDegLeBasis m) 1 ⟨p, hp⟩, weilSupNorm_nonneg p]

private lemma weilSupNorm_le_sqrt_mul_hermitianNorm_one (m : ℕ) {p : Polynomial ℤ}
    (hp : p ∈ polyDegLe m) :
    weilSupNorm p ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) *
      hermitianNormOfGram (polyDegLeBasis m) 1 ⟨p, hp⟩ := by
  refine weilSupNorm_le p fun z hz ↦ ?_
  have htri : ‖Polynomial.aeval z p‖ ≤ ∑ j : Fin (m + 1), |(p.coeff j : ℝ)| := by
    rw [polyDegLe_aeval_sum m hp]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  have hcs : (∑ j : Fin (m + 1), |(p.coeff j : ℝ)|) ^ 2 ≤
      ((m + 1 : ℕ) : ℝ) * ∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 := by
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |(p.coeff j : ℝ)|)
  have hsq : ‖Polynomial.aeval z p‖ ^ 2 ≤
      (Real.sqrt ((m + 1 : ℕ) : ℝ) * hermitianNormOfGram (polyDegLeBasis m) 1 ⟨p, hp⟩) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), polyDegLe_hermitianNorm_one_sq m hp]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
  nlinarith [norm_nonneg (Polynomial.aeval z p),
    mul_nonneg (Real.sqrt_nonneg ((m + 1 : ℕ) : ℝ))
      (hermitianNormOfGram_nonneg (polyDegLeBasis m) 1 ⟨p, hp⟩)]

/-- The canonical Weil-metrized section ring of $\mathcal{O}_{\mathbb{P}^1_{\mathbb{Z}}}(1)$
inside $\mathbb{Z}[X]$ with identity Gram matrix and distortion $\sqrt{m+1}$. -/
noncomputable def projLineWeilRing : AdelicGradedSectionRing (Polynomial ℤ) where
  sections := polyDegLe
  one_mem := by simp
  mul_mem := polyDegLe_mul_mem
  rank m := m + 1
  basis := polyDegLeBasis
  supNorm _ := weilSupNorm
  supNorm_nonneg _ := weilSupNorm_nonneg
  supNorm_zero _ := weilSupNorm_zero
  supNorm_zsmul _ k _ _ := weilSupNorm_zsmul k _
  supNorm_add_le _ _ _ _ _ := weilSupNorm_add_le _ _
  supNorm_mul_le _ _ := weilSupNorm_mul_le _ _
  supNorm_one_le := by simp
  gram _ := 1
  gram_posDef _ := by have : StarOrderedRing ℝ := RCLike.toStarOrderedRing; exact Matrix.PosDef.one
  distortion m := Real.sqrt ((m + 1 : ℕ) : ℝ)
  one_le_distortion := one_le_sqrt_succ
  hermitianNorm_le_distortion_mul_supNorm m _ hp :=
    le_trans (polyDegLe_hermitianNorm_one_le_weilSupNorm m hp)
      (le_mul_of_one_le_left (weilSupNorm_nonneg _) (one_le_sqrt_succ m))
  supNorm_le_distortion_mul_hermitianNorm m _ hp :=
    weilSupNorm_le_sqrt_mul_hermitianNorm_one m hp

/-- The Weil-metrized line bundle $\overline{\mathcal{O}}_{\mathrm{Weil}}(a, \lambda)$ on
$\mathbb{P}^1_{\mathbb{Z}}$. -/
noncomputable def projLineWeilBundle (a : ℕ) (lam : ℝ) : AdelicGradedSectionRing (Polynomial ℤ) :=
  (projLineWeilRing.veronese a).twistMetric lam

theorem projLineWeilBundle_def (a : ℕ) (lam : ℝ) :
    projLineWeilBundle a lam = (projLineWeilRing.veronese a).twistMetric lam := by rfl

theorem hasControlledDistortion_projLineWeilRing :
    HasControlledDistortion 1 projLineWeilRing :=
  hasControlledDistortion_of_unit_sqrt projLineWeilRing
    (fun m ↦ by simp [projLineWeilRing]) (fun m ↦ by simp [projLineWeilRing])

theorem erealArakelovChiVol_projLineWeilRing : erealArakelovChiVol 1 projLineWeilRing = 0 := by
  have h0 : ∀ m : ℕ, projLineWeilRing.arakelovEulerChar m = 0 := fun m ↦ by
    simp [AdelicGradedSectionRing.arakelovEulerChar_def, projLineWeilRing]
  simpa using erealArakelovChiVol_eq_of_tendsto (d := 1) (R := projLineWeilRing) (v := 0)
    (by simp [h0])

theorem arakelovChiVol_projLineWeilRing : arakelovChiVol 1 projLineWeilRing = 0 := by
  rw [arakelovChiVol_def, erealArakelovChiVol_projLineWeilRing]; simp

private lemma ennrealArakelovVol_projLineWeilRing : ennrealArakelovVol 1 projLineWeilRing = 0 := by
  have h0 : ∀ m : ℕ, projLineWeilRing.arakelovEulerChar m = 0 := fun m ↦ by
    simp [AdelicGradedSectionRing.arakelovEulerChar_def, projLineWeilRing]
  have hle := ennrealArakelovVol_le_of_hermitian_box projLineWeilRing
    hasControlledDistortion_projLineWeilRing (v := 0) (by simp [h0]) fun m ↦ by
      have hbox := hermitianSmallSectionLogCount_diag_le (m := m) (fun _ ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) (fun _ ↦ le_refl 1)
        (projLineWeilRing.one_le_ncard_hermitianSmallSections m) fun p hp ↦ by
          obtain ⟨hp_mem, hnorm⟩ := (projLineWeilRing.mem_hermitianSmallSections_iff m p).mp hp
          refine ⟨hp_mem, ?_⟩; rw [AdelicGradedSectionRing.hermitianNorm_def] at hnorm
          have hsq := pow_le_pow_left₀ (hermitianNormOfGram_nonneg _ _ _) hnorm 2
          simpa [projLineWeilRing, polyDegLe_hermitianNorm_one_sq m hp_mem] using hsq
      simpa [AdelicGradedSectionRing.hermitianSmallSectionLogCount_def, h0] using hbox
  exact le_antisymm (by simpa [ENNReal.ofReal_zero] using hle) zero_le

theorem arakelovVol_projLineWeilRing : arakelovVol 1 projLineWeilRing = 0 := by
  rw [arakelovVol_def, ennrealArakelovVol_projLineWeilRing, ENNReal.toReal_zero]

private lemma ennrealArakelovVol_projLineWeilBundle_ne_top {a : ℕ} (ha : 1 ≤ a) (lam : ℝ) :
    ennrealArakelovVol 1 (projLineWeilBundle a lam) ≠ ⊤ := by
  have hv0 : ennrealArakelovVol 1 (projLineWeilRing.veronese a) = 0 :=
    le_antisymm (by simpa [ennrealArakelovVol_projLineWeilRing] using
      ennrealArakelovVol_veronese_le 1 projLineWeilRing (by omega : 0 < a)) zero_le
  have hgeom : ennrealGeomVol 1 (projLineWeilRing.veronese a) = ENNReal.ofReal (a : ℝ) :=
    ennrealGeomVol_eq_of_tendsto (d := 1)
      (by simpa [projLineWeilRing] using tendsto_linear_rank_geom a)
  have hle := ennrealArakelovVol_twistMetric_le 1 (projLineWeilRing.veronese a) (le_max_right lam 0)
  rw [hv0, zero_add, hgeom] at hle
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (le_trans (ennrealArakelovVol_twistMetric_mono 1 _ (le_max_left lam 0)) hle)

private lemma ennrealArakelovVol_projLineWeilBundle_neg {a : ℕ} (lam : ℝ) (hlam : lam < 0) :
    ennrealArakelovVol 1 (projLineWeilBundle a lam) = 0 := by
  have hsmall : ∀ m : ℕ, 1 ≤ m → (projLineWeilBundle a lam).smallSections m = {0} := fun m hm ↦ by
    ext p
    simp only [AdelicGradedSectionRing.mem_smallSections_iff, Set.mem_singleton_iff,
      projLineWeilBundle_def, AdelicGradedSectionRing.twistMetric_sections,
      AdelicGradedSectionRing.twistMetric_supNorm, AdelicGradedSectionRing.veronese_sections,
      AdelicGradedSectionRing.veronese_supNorm]
    constructor
    · rintro ⟨hp_mem, hnorm⟩
      have hp_mem' : p ∈ polyDegLe (a * m) := hp_mem
      have hnorm' : Real.exp (-(m : ℝ) * lam) * weilSupNorm p ≤ 1 := hnorm
      by_contra hp0
      have ⟨j₀, hj₀⟩ : ∃ j : Fin (a * m + 1), p.coeff j ≠ 0 := by
        by_contra hall; push Not at hall
        exact hp0 (by rw [← polyDegLe_as_sum (a * m) hp_mem']; exact
          Finset.sum_eq_zero fun j _ ↦ by simp [hall j])
      have h1_le_herm : (1 : ℝ) ≤ hermitianNormOfGram (polyDegLeBasis (a * m)) 1 ⟨p, hp_mem'⟩ := by
        have h1 : (1 : ℝ) ≤ |(p.coeff j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hj₀
        have hsq : (1 : ℝ) ≤ ∑ j : Fin (a * m + 1), (p.coeff j : ℝ) ^ 2 := le_trans
          (by nlinarith [sq_abs (p.coeff j₀ : ℝ)])
          (Finset.single_le_sum (f := fun j : Fin (a * m + 1) ↦ (p.coeff j : ℝ) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
        rw [← polyDegLe_hermitianNorm_one_sq (a * m) hp_mem'] at hsq
        nlinarith [hermitianNormOfGram_nonneg (polyDegLeBasis (a * m)) 1 ⟨p, hp_mem'⟩]
      have h1_weil :=
        le_trans h1_le_herm (polyDegLe_hermitianNorm_one_le_weilSupNorm (a * m) hp_mem')
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp : 1 < Real.exp (-(m : ℝ) * lam) := Real.one_lt_exp_iff.mpr (by nlinarith)
      nlinarith
    · rintro rfl; exact ⟨Submodule.zero_mem _, by simp [projLineWeilRing]⟩
  simpa [ENNReal.ofReal_zero] using ennrealArakelovVol_eq_of_tendsto (d := 1)
    (R := projLineWeilBundle a lam) (v := 0) (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      simp [AdelicGradedSectionRing.smallSectionLogCount_def, hsmall m hm]))

/-- Exact arithmetic volume of $\overline{\mathcal{O}}_{\mathrm{Weil}}(a, \lambda)$:
$\widehat{\mathrm{vol}}(1, \overline{\mathcal{O}}_{\mathrm{Weil}}(a, \lambda)) =
  2 a \max(\lambda, 0)$. -/
theorem arakelovVol_projLineWeilBundle {a : ℕ} (ha : 1 ≤ a) (lam : ℝ) :
    arakelovVol 1 (projLineWeilBundle a lam) = 2 * (a : ℝ) * max lam 0 := by
  by_cases hlam : 0 ≤ lam
  · rw [max_eq_left hlam, projLineWeilBundle_def]
    have hlam_div : 0 ≤ lam / (a : ℝ) := div_nonneg hlam (Nat.cast_nonneg a)
    have hsec : ∀ r : ℕ, ∃ s ∈ (projLineWeilRing.twistMetric (lam / a)).smallSections r, s ≠ 0 :=
      fun r ↦ ⟨1, (AdelicGradedSectionRing.mem_smallSections_iff _ _ _).mpr
        ⟨by simp [projLineWeilRing], by
          simp only [AdelicGradedSectionRing.twistMetric_supNorm, projLineWeilRing, weilSupNorm_one,
            mul_one]
          exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])⟩, one_ne_zero⟩
    rw [arakelovVol_veronese_twistMetric_eq projLineWeilRing ha (Or.inr ⟨0, fun r _ ↦ hsec r⟩),
      arakelovVol_twistMetric_eq_of_chiVol_eq (d := 1) (R := projLineWeilRing) (g := 1)
        zero_le_one (by simpa [projLineWeilRing] using tendsto_linear_rank_geom 1)
        hasControlledDistortion_projLineWeilRing
        (Eventually.of_forall fun m ↦ by simp [projLineWeilRing])
        (by rw [ennrealArakelovVol_projLineWeilRing]; exact ENNReal.zero_ne_top)
        (by rw [erealArakelovChiVol_projLineWeilRing]; exact EReal.zero_ne_bot)
        (by rw [arakelovChiVol_projLineWeilRing, arakelovVol_projLineWeilRing]) hlam_div,
      arakelovVol_projLineWeilRing]
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [ha_ne]; ring
  · push Not at hlam
    rw [max_eq_right (le_of_lt hlam), mul_zero, arakelovVol_def,
      ennrealArakelovVol_projLineWeilBundle_neg lam hlam, ENNReal.toReal_zero]

theorem isArithmeticallyBig_projLineWeilBundle {a : ℕ} (ha : 1 ≤ a) {lam : ℝ} (hlam : 0 < lam) :
    IsArithmeticallyBig 1 (projLineWeilBundle a lam) := by
  rw [isArithmeticallyBig_iff_arakelovVol_pos]
  refine ⟨ennrealArakelovVol_projLineWeilBundle_ne_top ha lam, ?_⟩
  rw [arakelovVol_projLineWeilBundle ha lam, max_eq_left (le_of_lt hlam)]
  have : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega); positivity

theorem arakelovVol_projLineWeilBundle_quadratic_scaling {a k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    arakelovVol 1 ((projLineWeilBundle a lam).veronese k) =
      (k : ℝ) ^ 2 * arakelovVol 1 (projLineWeilBundle a lam) := by
  by_cases hlam : 0 ≤ lam
  · have hsec : ∀ r : ℕ, ∃ s ∈ (projLineWeilBundle a lam).smallSections r, s ≠ 0 := fun r ↦
      ⟨1, (AdelicGradedSectionRing.mem_smallSections_iff _ _ _).mpr
        ⟨by simp [projLineWeilBundle_def, projLineWeilRing], by
          simp only [projLineWeilBundle_def, AdelicGradedSectionRing.twistMetric_supNorm,
            AdelicGradedSectionRing.veronese_supNorm, projLineWeilRing, weilSupNorm_one, mul_one]
          exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])⟩, one_ne_zero⟩
    exact arakelovVol_veronese 1 (projLineWeilBundle a lam) (by omega)
      (Or.inr ⟨0, fun r _ ↦ hsec r⟩)
  · push Not at hlam
    exact arakelovVol_veronese 1 (projLineWeilBundle a lam) (by omega)
      (Or.inl (ennrealArakelovVol_projLineWeilBundle_neg lam hlam))

theorem arakelovVol_projLineWeilBundle_twist {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    arakelovVol 1 ((projLineWeilBundle 1 lam).twistMetric c) =
      arakelovVol 1 (projLineWeilBundle 1 lam) + 2 * c := by
  have heq : arakelovVol 1 ((projLineWeilBundle 1 lam).twistMetric c) =
      arakelovVol 1 (projLineWeilBundle 1 (lam + c)) := by
    simp only [arakelovVol_def, ennrealArakelovVol_def,
      AdelicGradedSectionRing.smallSectionLogCount_def, projLineWeilBundle_def]
    congr 2; ext m; rw [(projLineWeilRing.veronese 1).twistMetric_twistMetric_smallSections lam c m]
  rw [heq, arakelovVol_projLineWeilBundle (le_refl 1) (lam + c),
    arakelovVol_projLineWeilBundle (le_refl 1) lam,
    max_eq_left (add_nonneg hlam hc), max_eq_left hlam]; ring

end WeilMetric

/-! ### Canonical Fubini–Study Sup-Metric on $\mathcal{O}_{\mathbb{P}^1_{\mathbb{Z}}}(a,
  \lambda)$ -/

section FubiniStudyMetric

private lemma hasDerivAt_neg_one_sub_pow_div (k : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -((1 - x) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) ((1 - u) ^ k) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  convert ((h1.pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)).neg using 1
  simp only [Nat.add_sub_cancel]; field_simp [hk1]

/-- Elementary Beta integral on $[0, 1]$:
$\int_0^1 u^j (1 - u)^{m - j} \, du = \frac{1}{(m + 1)\binom{m}{j}}$ for all $j \le m$. -/
theorem beta_integral_unit (m : ℕ) :
    ∀ {j : ℕ}, j ≤ m →
      ∫ u in (0 : ℝ)..1, u ^ j * (1 - u) ^ (m - j) =
        (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ))⁻¹ := by
  intro j; induction j with
  | zero =>
    intro _
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_neg_one_sub_pow_div m u)
      (((continuous_const.sub continuous_id).pow m).intervalIntegrable _ _)]; simp [one_div]
  | succ j ih =>
    intro hj; set k : ℕ := m - (j + 1); have hmj : m - j = k + 1 := by omega
    let u : ℝ → ℝ := fun x ↦ x ^ (j + 1)
    let u' : ℝ → ℝ := fun x ↦ ((j + 1 : ℕ) : ℝ) * x ^ j
    let v : ℝ → ℝ := fun x ↦ -((1 - x) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
    let v' : ℝ → ℝ := fun x ↦ (1 - x) ^ k
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1) (u := u) (u' := u') (v := v) (v' := v')
      (fun x _ ↦ by simpa [u, u'] using hasDerivAt_pow (j + 1) x)
      (fun x _ ↦ hasDerivAt_neg_one_sub_pow_div k x)
      ((continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _)
      (((continuous_const.sub continuous_id).pow k).intervalIntegrable _ _)
    have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by simp [u, v]
    have hrhs : ∫ t in (0 : ℝ)..1, u' t * v t =
        -(((j + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ (m - j) := by
      rw [show (fun t : ℝ ↦ u' t * v t) = fun t : ℝ ↦
        -(((j + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (t ^ j * (1 - t) ^ (m - j)) by
        ext t; simp only [u', v, hmj]; ring, intervalIntegral.integral_const_mul]
    rw [hbdry, zero_sub, hrhs, neg_mul, neg_neg, ih (by omega)] at hibp
    have hchooseR : (m.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (m.choose j : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [← hmj]; exact_mod_cast (by simpa [mul_comm] using Nat.choose_succ_right_eq m j)
    have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h3 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have h4 : (m.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
    have h5 : (m.choose (j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hj))
    rw [show ∫ t in (0 : ℝ)..1, t ^ (j + 1) * (1 - t) ^ k = _ from hibp]
    field_simp [h1, h2, h3, h4, h5]; linarith

private lemma fsWeight_pos (m : ℕ) (z : ℂ) : 0 < (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2) :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma fsWeight_sq (m : ℕ) (z : ℂ) :
    ((1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2)) ^ 2 = (1 + ‖z‖ ^ 2) ^ m := by
  rw [← Real.rpow_natCast ((1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2)) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2),
    show (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- The Fubini–Study supremum norm $\|p\|_{\mathrm{FS}, m} =
\sup_{z \in \mathbb{C}} |p(z)| / (1 + |z|^2)^{m/2}$ for $\deg p \le m$ (and $0$ otherwise). -/
noncomputable def fubiniStudySupNorm (m : ℕ) (p : Polynomial ℤ) : ℝ :=
  if p.natDegree ≤ m then
    sSup {x : ℝ | ∃ z : ℂ, x = ‖Polynomial.aeval z p‖ / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2)}
  else 0

theorem fubiniStudySupNorm_def (m : ℕ) (p : Polynomial ℤ) :
    fubiniStudySupNorm m p =
      if p.natDegree ≤ m then
        sSup {x : ℝ | ∃ z : ℂ, x = ‖Polynomial.aeval z p‖ / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2)}
      else 0 := by rfl

private lemma fubiniStudySupNorm_bddAbove {m : ℕ} {p : Polynomial ℤ} (hp : p.natDegree ≤ m) :
    BddAbove {x : ℝ | ∃ z : ℂ, x = ‖Polynomial.aeval z p‖ / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2)} := by
  refine ⟨∑ j : Fin (m + 1), |(p.coeff j : ℝ)|, ?_⟩
  rintro x ⟨z, rfl⟩; rw [div_le_iff₀ (fsWeight_pos m z), polyDegLe_aeval_sum m hp, Finset.sum_mul]
  have hR1 : (1 : ℝ) ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith [sq_nonneg ‖z‖]
  have hzR : ‖z‖ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
    rw [Real.le_sqrt (norm_nonneg z) (by positivity)]; linarith
  have hRm : Real.sqrt (1 + ‖z‖ ^ 2) ^ m = (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_intCast, ← hRm]
  exact mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ (norm_nonneg z) hzR _)
    (pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp j.2))) (abs_nonneg _)

private lemma div_fsWeight_le_fubiniStudySupNorm {m : ℕ} {p : Polynomial ℤ} (hp : p.natDegree ≤ m)
    (z : ℂ) : ‖Polynomial.aeval z p‖ / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2) ≤ fubiniStudySupNorm m p := by
  rw [fubiniStudySupNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  exact le_csSup (fubiniStudySupNorm_bddAbove hp) ⟨z, rfl⟩

private lemma fubiniStudySupNorm_le {m : ℕ} {p : Polynomial ℤ} (hp : p.natDegree ≤ m) {B : ℝ}
    (hB : ∀ z : ℂ, ‖Polynomial.aeval z p‖ / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2) ≤ B) :
    fubiniStudySupNorm m p ≤ B := by
  rw [fubiniStudySupNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  exact csSup_le ⟨_, 0, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact hB z)

@[simp] theorem fubiniStudySupNorm_nonneg (m : ℕ) (p : Polynomial ℤ) :
    0 ≤ fubiniStudySupNorm m p := by
  by_cases hp : p.natDegree ≤ m
  · exact le_trans (div_nonneg (norm_nonneg _) (le_of_lt (fsWeight_pos m 0)))
      (div_fsWeight_le_fubiniStudySupNorm hp 0)
  · simp [fubiniStudySupNorm_def, hp]

@[simp] theorem fubiniStudySupNorm_zero (m : ℕ) : fubiniStudySupNorm m 0 = 0 :=
  le_antisymm (fubiniStudySupNorm_le (by simp) fun _ ↦ by simp) (fubiniStudySupNorm_nonneg m 0)

theorem fubiniStudySupNorm_zsmul {m : ℕ} (k : ℤ) {p : Polynomial ℤ} (hp : p ∈ polyDegLe m) :
    fubiniStudySupNorm m (k • p) = |(k : ℝ)| * fubiniStudySupNorm m p := by
  have hkp : (k • p).natDegree ≤ m := le_trans (Polynomial.natDegree_smul_le k p) hp
  have hnorm : ∀ z : ℂ, ‖Polynomial.aeval z (k • p)‖ / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2) =
      |(k : ℝ)| * (‖Polynomial.aeval z p‖ / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2)) := fun z ↦ by
    rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul, Complex.norm_intCast, mul_div_assoc]
  apply le_antisymm
  · exact fubiniStudySupNorm_le hkp fun z ↦ by
      rw [hnorm]; exact mul_le_mul_of_nonneg_left
        (div_fsWeight_le_fubiniStudySupNorm hp z) (abs_nonneg _)
  · by_cases hk : k = 0
    · subst hk; simp
    · have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
      rw [← le_div_iff₀' hk_pos]
      exact fubiniStudySupNorm_le hp fun z ↦ by
        rw [le_div_iff₀' hk_pos, ← hnorm z]; exact div_fsWeight_le_fubiniStudySupNorm hkp z

theorem fubiniStudySupNorm_add_le {m : ℕ} {p q : Polynomial ℤ}
    (hp : p ∈ polyDegLe m) (hq : q ∈ polyDegLe m) :
    fubiniStudySupNorm m (p + q) ≤ fubiniStudySupNorm m p + fubiniStudySupNorm m q := by
  refine fubiniStudySupNorm_le
    (le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)) fun z ↦ ?_
  rw [map_add]
  calc ‖Polynomial.aeval z p + Polynomial.aeval z q‖ / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2)
      ≤ (‖Polynomial.aeval z p‖ + ‖Polynomial.aeval z q‖) / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2) :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (le_of_lt (fsWeight_pos m z))
    _ = _ := add_div _ _ _
    _ ≤ _ := add_le_add (div_fsWeight_le_fubiniStudySupNorm hp z)
          (div_fsWeight_le_fubiniStudySupNorm hq z)

theorem fubiniStudySupNorm_mul_le {m n : ℕ} {p q : Polynomial ℤ}
    (hp : p ∈ polyDegLe m) (hq : q ∈ polyDegLe n) :
    fubiniStudySupNorm (m + n) (p * q) ≤ fubiniStudySupNorm m p * fubiniStudySupNorm n q := by
  refine fubiniStudySupNorm_le (polyDegLe_mul_mem hp hq) fun z ↦ ?_
  have hadd : (1 + ‖z‖ ^ 2) ^ (((m + n : ℕ) : ℝ) / 2) =
      (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2) * (1 + ‖z‖ ^ 2) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2)]; congr 1; push_cast; ring
  rw [map_mul, norm_mul, hadd, mul_div_mul_comm]
  exact mul_le_mul (div_fsWeight_le_fubiniStudySupNorm hp z)
    (div_fsWeight_le_fubiniStudySupNorm hq z)
    (div_nonneg (norm_nonneg _) (le_of_lt (fsWeight_pos n z))) (fubiniStudySupNorm_nonneg m p)

private noncomputable def fubiniStudyGram (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (fun j : Fin (m + 1) ↦ (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ))⁻¹)

private lemma fubiniStudyGram_posDef (m : ℕ) : (fubiniStudyGram m).PosDef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [fubiniStudyGram, Matrix.posDef_diagonal_iff]
  intro j; have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have h2 : (0 : ℝ) < (Nat.choose m j : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)); positivity

private lemma fubiniStudy_hermitianNorm_sq (m : ℕ) {p : Polynomial ℤ} (hp : p ∈ polyDegLe m) :
    hermitianNormOfGram (polyDegLeBasis m) (fubiniStudyGram m) ⟨p, hp⟩ ^ 2 =
      ∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ))⁻¹ := by
  rw [hermitianNormOfGram_sq (polyDegLeBasis m) (fubiniStudyGram_posDef m)]
  simp only [fubiniStudyGram, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial,
    basisCoordReal_apply, polyDegLeBasis_repr_apply, sq]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fubiniStudySupNorm_le_sqrt_mul_hermitian (m : ℕ) {p : Polynomial ℤ}
    (hp : p ∈ polyDegLe m) :
    fubiniStudySupNorm m p ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) *
      hermitianNormOfGram (polyDegLeBasis m) (fubiniStudyGram m) ⟨p, hp⟩ := by
  refine fubiniStudySupNorm_le hp fun z ↦ ?_
  have htri : ‖Polynomial.aeval z p‖ ≤
      ∑ j : Fin (m + 1), (|(p.coeff j : ℝ)| / Real.sqrt (Nat.choose m j : ℝ)) *
        (Real.sqrt (Nat.choose m j : ℝ) * ‖z‖ ^ (j : ℕ)) := by
    rw [polyDegLe_aeval_sum m hp]
    refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    have hc : (0 : ℝ) < Real.sqrt (Nat.choose m j : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)))
    rw [norm_mul, norm_pow, Complex.norm_intCast]; field_simp [ne_of_gt hc]
  have hsum1 : ∑ j : Fin (m + 1), (|(p.coeff j : ℝ)| / Real.sqrt (Nat.choose m j : ℝ)) ^ 2 =
      ((m + 1 : ℕ) : ℝ) *
        hermitianNormOfGram (polyDegLeBasis m) (fubiniStudyGram m) ⟨p, hp⟩ ^ 2 := by
    rw [fubiniStudy_hermitianNorm_sq m hp, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hc : (Nat.choose m j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)))
    rw [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp [hm1, hc]
  have hsum2 : ∑ j : Fin (m + 1), (Real.sqrt (Nat.choose m j : ℝ) * ‖z‖ ^ (j : ℕ)) ^ 2 =
      (1 + ‖z‖ ^ 2) ^ m := by
    rw [add_comm (1 : ℝ) (‖z‖ ^ 2), add_pow (‖z‖ ^ 2) 1 m, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow, mul_one, ← pow_mul, ← pow_mul,
        mul_comm 2 (j : ℕ), mul_comm]
  have hsq : (‖Polynomial.aeval z p‖ / (1 + ‖z‖ ^ 2) ^ ((m : ℝ) / 2)) ^ 2 ≤
      (Real.sqrt ((m + 1 : ℕ) : ℝ) *
        hermitianNormOfGram (polyDegLeBasis m) (fubiniStudyGram m) ⟨p, hp⟩) ^ 2 := by
    rw [div_pow, fsWeight_sq m z, div_le_iff₀ (by positivity), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ‖Polynomial.aeval z p‖ ^ 2 ≤ _ := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = _ := by rw [hsum1, hsum2]
  nlinarith [div_nonneg (norm_nonneg (Polynomial.aeval z p)) (le_of_lt (fsWeight_pos m z)),
    mul_nonneg (Real.sqrt_nonneg ((m + 1 : ℕ) : ℝ))
      (hermitianNormOfGram_nonneg (polyDegLeBasis m) (fubiniStudyGram m) ⟨p, hp⟩)]

private lemma fubiniStudy_hermitian_le_supNorm (m : ℕ) {p : Polynomial ℤ}
    (hp : p ∈ polyDegLe m) :
    hermitianNormOfGram (polyDegLeBasis m) (fubiniStudyGram m) ⟨p, hp⟩ ≤
      fubiniStudySupNorm m p := by
  have hpt_open : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 * (u ^ (j : ℕ) * (1 - u) ^ (m - j)) ≤
        fubiniStudySupNorm m p ^ 2 := by
    intro u ⟨hu0, hu1⟩; have h1mu : 0 < 1 - u := by linarith
    set r : ℝ := Real.sqrt (u / (1 - u)); have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = u / (1 - u) := Real.sq_sqrt (div_nonneg (le_of_lt hu0) (le_of_lt h1mu))
    have h1r : 1 + r ^ 2 = (1 - u)⁻¹ := by rw [hr_sq]; field_simp [ne_of_gt h1mu]; ring
    have hmul_lhs :
        (∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 * r ^ (2 * (j : ℕ))) * (1 - u) ^ m =
          ∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 * (u ^ (j : ℕ) * (1 - u) ^ (m - j)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_mul, hr_sq, div_pow, show (1 - u) ^ m = (1 - u) ^ (j : ℕ) * (1 - u) ^ (m - j) by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)]]
      field_simp [ne_of_gt h1mu]
    rw [← hmul_lhs, parseval_circle_poly m hp r]
    have hle_int := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ))
      (b := 2 * Real.pi) (by positivity)
        ((continuous_aeval_circle_sq m hp r).intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ ↦ by
        let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hz : ‖z‖ = r := by simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr_nn]
        have hsq := pow_le_pow_left₀
          (div_nonneg (norm_nonneg _) (le_of_lt (fsWeight_pos m z)))
          (div_fsWeight_le_fubiniStudySupNorm hp z) 2
        rwa [div_pow, fsWeight_sq m z, hz, h1r, inv_pow,
          div_le_iff₀ (inv_pos.mpr (pow_pos h1mu m))] at hsq
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
    calc (2 * Real.pi)⁻¹ * _ * (1 - u) ^ m
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (fubiniStudySupNorm m p ^ 2 * ((1 - u) ^ m)⁻¹)) *
            (1 - u) ^ m := by gcongr
      _ = fubiniStudySupNorm m p ^ 2 := by
          field_simp [ne_of_gt Real.pi_pos, ne_of_gt (pow_pos h1mu m)]
  have hpt_closed : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 * (u ^ (j : ℕ) * (1 - u) ^ (m - j)) ≤
        fubiniStudySupNorm m p ^ 2 := by
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ {u : ℝ | ∑ j : Fin (m + 1),
        (p.coeff j : ℝ) ^ 2 * (u ^ (j : ℕ) * (1 - u) ^ (m - j)) ≤
          fubiniStudySupNorm m p ^ 2} := by
      rw [← closure_Ioo (zero_ne_one (α := ℝ))]
      exact closure_minimal hpt_open (isClosed_le (by fun_prop) continuous_const)
    exact fun u hu ↦ hsub hu
  have hsq : hermitianNormOfGram (polyDegLeBasis m) (fubiniStudyGram m) ⟨p, hp⟩ ^ 2 ≤
      fubiniStudySupNorm m p ^ 2 := by
    rw [fubiniStudy_hermitianNorm_sq m hp]
    have hint_eq : ∫ u in (0 : ℝ)..1,
          ∑ j : Fin (m + 1), (p.coeff j : ℝ) ^ 2 * (u ^ (j : ℕ) * (1 - u) ^ (m - j)) =
        ∑ j : Fin (m + 1),
          (p.coeff j : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ))⁻¹ := by
      rw [intervalIntegral_finset_sum]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [intervalIntegral.integral_const_mul, beta_integral_unit m (Nat.lt_succ_iff.mp j.2)]
      · intro j _; exact (by fun_prop : Continuous fun u : ℝ ↦
          (p.coeff j : ℝ) ^ 2 * (u ^ (j : ℕ) * (1 - u) ^ (m - j))).intervalIntegrable _ _
    rw [← hint_eq]
    simpa using intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one
      ((by fun_prop : Continuous fun u : ℝ ↦ ∑ j : Fin (m + 1),
        (p.coeff j : ℝ) ^ 2 * (u ^ (j : ℕ) * (1 - u) ^ (m - j))).intervalIntegrable _ _)
      intervalIntegrable_const hpt_closed
  nlinarith [hermitianNormOfGram_nonneg (polyDegLeBasis m) (fubiniStudyGram m) ⟨p, hp⟩,
    fubiniStudySupNorm_nonneg m p]

/-- The canonical Fubini–Study metrized section ring of
$\mathcal{O}_{\mathbb{P}^1_{\mathbb{Z}}}(1)$ inside $\mathbb{Z}[X]$. -/
noncomputable def projLineFubiniStudyRing : AdelicGradedSectionRing (Polynomial ℤ) where
  sections := polyDegLe
  one_mem := by simp
  mul_mem := polyDegLe_mul_mem
  rank m := m + 1
  basis := polyDegLeBasis
  supNorm := fubiniStudySupNorm
  supNorm_nonneg := fubiniStudySupNorm_nonneg
  supNorm_zero := fubiniStudySupNorm_zero
  supNorm_zsmul _ k _ hp := fubiniStudySupNorm_zsmul k hp
  supNorm_add_le _ _ _ hp hq := fubiniStudySupNorm_add_le hp hq
  supNorm_mul_le hp hq := fubiniStudySupNorm_mul_le hp hq
  supNorm_one_le := fubiniStudySupNorm_le (by simp) fun _ ↦ by simp
  gram := fubiniStudyGram
  gram_posDef := fubiniStudyGram_posDef
  distortion m := Real.sqrt ((m + 1 : ℕ) : ℝ)
  one_le_distortion := one_le_sqrt_succ
  hermitianNorm_le_distortion_mul_supNorm m _ hp :=
    le_trans (fubiniStudy_hermitian_le_supNorm m hp)
      (le_mul_of_one_le_left (fubiniStudySupNorm_nonneg m _) (one_le_sqrt_succ m))
  supNorm_le_distortion_mul_hermitianNorm m _ hp :=
    fubiniStudySupNorm_le_sqrt_mul_hermitian m hp

/-- The Fubini–Study metrized line bundle $\overline{\mathcal{O}}_{\mathrm{FS}}(a, \lambda)$ on
$\mathbb{P}^1_{\mathbb{Z}}$. -/
noncomputable def projLineFubiniStudyBundle (a : ℕ) (lam : ℝ) :
    AdelicGradedSectionRing (Polynomial ℤ) :=
  (projLineFubiniStudyRing.veronese a).twistMetric lam

theorem projLineFubiniStudyBundle_def (a : ℕ) (lam : ℝ) :
    projLineFubiniStudyBundle a lam = (projLineFubiniStudyRing.veronese a).twistMetric lam := by rfl

theorem hasControlledDistortion_projLineFubiniStudyRing :
    HasControlledDistortion 1 projLineFubiniStudyRing :=
  hasControlledDistortion_of_unit_sqrt projLineFubiniStudyRing
    (fun m ↦ by simp [projLineFubiniStudyRing]) (fun m ↦ by simp [projLineFubiniStudyRing])

/-! #### Asymptotics of $\sum_{j=0}^m \log \binom{m}{j}$ and Fubini–Study Volume -/

private lemma log_factorial_eq_sum (k : ℕ) :
    Real.log (Nat.factorial k : ℝ) = ∑ i ∈ Finset.Icc 1 k, Real.log (i : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), ih,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), add_comm]

private lemma sum_log_factorial_range (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Real.log (Nat.factorial j : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ)) -
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, log_factorial_eq_sum (m + 1),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]; push_cast; ring

private lemma sum_log_choose_identity (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Real.log (Nat.choose m j : ℝ) =
      2 * (∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ)) -
        ((m + 1 : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ)) := by
  have hterm : ∀ j ∈ Finset.range (m + 1), Real.log (Nat.choose m j : ℝ) =
      Real.log (Nat.factorial m : ℝ) - Real.log (Nat.factorial j : ℝ) -
        Real.log (Nat.factorial (m - j) : ℝ) := fun j hj ↦ by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (Nat.choose m j : ℝ) * ((Nat.factorial j : ℝ) * (Nat.factorial (m - j) : ℝ)) =
        (Nat.factorial m : ℝ) := by
      exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hjm)
    have hlog := congrArg Real.log hmul
    rw [Real.log_mul (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hjm)))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at hlog; linarith
  have hsymm : ∑ j ∈ Finset.range (m + 1), Real.log (Nat.factorial (m - j) : ℝ) =
      ∑ j ∈ Finset.range (m + 1), Real.log (Nat.factorial j : ℝ) := by
    simpa using Finset.sum_range_reflect (fun j ↦ Real.log (Nat.factorial j : ℝ)) (m + 1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsymm, log_factorial_eq_sum m,
    sum_log_factorial_range m]; ring

private lemma sum_Icc_bounds_of_deriv {F f : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, 1 ≤ x → HasDerivAt F (f x) x)
    (hmono : ∀ x y : ℝ, 1 ≤ x → x ≤ y → f x ≤ f y) (hf1 : f 1 = 0) {m : ℕ} (hm : 1 ≤ m) :
    F (m : ℝ) - F 1 ≤ ∑ k ∈ Finset.Icc 1 m, f (k : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 m, f (k : ℝ) ≤ F (m : ℝ) - F 1 + f (m : ℝ) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [hf1]
    · obtain ⟨hlo, hhi⟩ := ih (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f
        (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
        (fun x hx ↦ (hderiv x (le_trans hn1 hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hderiv x (le_trans hn1 (le_of_lt hx.1)))
      rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
      have hs1 := hslope ▸ hmono _ _ hn1 (le_of_lt hc.1)
      have hs2 := hslope ▸ hmono _ _ (le_trans hn1 (le_of_lt hc.1)) (le_of_lt hc.2)
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
      constructor <;> linarith

private lemma tendsto_sum_log_choose_div_sq :
    Tendsto (fun m : ℕ ↦
      (∑ j ∈ Finset.range (m + 1), Real.log (Nat.choose m j : ℝ)) / ((m : ℝ) ^ 2))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hB1 : ∀ {m : ℕ}, 1 ≤ m →
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 ≤ ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) ≤
        (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 + Real.log (m : ℝ) := fun {m} hm ↦ by
    simpa [sub_neg_eq_add] using sum_Icc_bounds_of_deriv (F := fun x ↦ x * Real.log x - x)
      (f := Real.log) (fun x hx ↦ by
        have hx0 : x ≠ 0 := by linarith
        have h1 := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)).sub (hasDerivAt_id x)
        change HasDerivAt (fun t ↦ t * Real.log t - t) (1 * Real.log x + x * x⁻¹ - 1) x at h1
        rwa [one_mul, mul_inv_cancel₀ hx0, add_sub_cancel_right] at h1)
      (fun x y hx hxy ↦ Real.log_le_log (by linarith) hxy) Real.log_one hm
  have hB2 : ∀ {m : ℕ}, 1 ≤ m →
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * Real.log (m : ℝ) - (1 / 4 : ℝ) * (m : ℝ) ^ 2 + 1 / 4 ≤
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ) ≤
        (1 / 2 : ℝ) * (m : ℝ) ^ 2 * Real.log (m : ℝ) - (1 / 4 : ℝ) * (m : ℝ) ^ 2 + 1 / 4 +
          (m : ℝ) * Real.log (m : ℝ) := fun {m} hm ↦ by
    have h := sum_Icc_bounds_of_deriv
      (F := fun x ↦ (1 / 2 : ℝ) * x ^ 2 * Real.log x - (1 / 4 : ℝ) * x ^ 2)
      (f := fun x ↦ x * Real.log x) (fun x hx ↦ by
        have hx0 : x ≠ 0 := by linarith
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x x := by
          convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1; ring
        have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 2) ((1 / 2 : ℝ) * x) x := by
          convert (hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ) using 1; ring
        convert (h1.mul (Real.hasDerivAt_log hx0)).sub h2 using 1; field_simp [hx0]; ring)
      (fun x y hx hxy ↦ mul_le_mul hxy (Real.log_le_log (by linarith) hxy)
        (Real.log_nonneg hx) (by linarith)) (by simp) hm
    simp only [one_pow, Real.log_one, mul_zero, mul_one, zero_sub, sub_neg_eq_add] at h
    exact h
  have hthi : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) + Real.log (m : ℝ) / (m : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by simpa using tendsto_const_nhds.add tendsto_log_nat_div_self
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub ((tendsto_log_nat_div_self.const_mul 3).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) :
      Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) - (3 * (Real.log (m : ℝ) / (m : ℝ)) + (1 / 2 : ℝ) / (m : ℝ)))
        atTop (𝓝 (1 / 2 : ℝ))) hthi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    obtain ⟨_, h1_hi⟩ := hB1 hm; obtain ⟨h2_lo, _⟩ := hB2 hm
    rw [sum_log_choose_identity m]
    have hnum : (1 / 2 : ℝ) * (m : ℝ) ^ 2 - (2 * (m : ℝ) + 1) * Real.log (m : ℝ) - 1 / 2 ≤
        2 * (∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ)) -
          ((m + 1 : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ)) := by
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]; nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg (le_of_lt hm_pos) 2)
    have hsimp : ((1 / 2 : ℝ) * (m : ℝ) ^ 2 - (2 * (m : ℝ) + 1) * Real.log (m : ℝ) - 1 / 2) /
        ((m : ℝ) ^ 2) = 1 / 2 - (2 * (Real.log (m : ℝ) / (m : ℝ)) +
          Real.log (m : ℝ) / (m : ℝ) ^ 2 + (1 / 2 : ℝ) / (m : ℝ) ^ 2) := by
      field_simp [ne_of_gt hm_pos]; ring
    have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
    have := div_le_div_of_nonneg_left hlogm_nn hm_pos hm_sq
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2) hm_pos hm_sq
    linarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨h1_lo, _⟩ := hB1 hm; obtain ⟨_, h2_hi⟩ := hB2 hm
    rw [sum_log_choose_identity m]
    have hnum : 2 * (∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ)) -
        ((m + 1 : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ)) ≤
          (1 / 2 : ℝ) * (m : ℝ) ^ 2 + (m : ℝ) * Real.log (m : ℝ) := by
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]; nlinarith
    calc _ ≤ ((1 / 2 : ℝ) * (m : ℝ) ^ 2 + (m : ℝ) * Real.log (m : ℝ)) / ((m : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / 2 + Real.log (m : ℝ) / (m : ℝ) := by field_simp [ne_of_gt hm_pos]

private lemma arakelovEulerChar_projLineFubiniStudyRing (m : ℕ) :
    projLineFubiniStudyRing.arakelovEulerChar m =
      (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) +
        ∑ j ∈ Finset.range (m + 1), Real.log (Nat.choose m j : ℝ)) := by
  rw [AdelicGradedSectionRing.arakelovEulerChar_def]
  change -(1 / 2 : ℝ) * Real.log (fubiniStudyGram m).det = _
  rw [fubiniStudyGram, Matrix.det_diagonal, Real.log_prod fun j _ ↦
    inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)))))]
  have hterm : ∀ j : Fin (m + 1), Real.log ((((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ))⁻¹) =
      -(Real.log ((m + 1 : ℕ) : ℝ) + Real.log (Nat.choose m j : ℝ)) := fun j ↦ by
    rw [Real.log_inv, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (Nat.lt_succ_iff.mp j.2))))]
  simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Real.log (Nat.choose m j : ℝ)) (m + 1)]; ring

private lemma tendsto_arakelovEulerChar_projLineFubiniStudyRing :
    Tendsto (fun m : ℕ ↦
      projLineFubiniStudyRing.arakelovEulerChar m * ((1 + 1).factorial : ℝ) / ((m : ℝ) ^ 2))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h1 : Tendsto (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / ((m : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_lin_log_mul_div_sq (C := 2) (by norm_num))
      (Eventually.of_forall fun m ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)))) (by positivity))
      (by
        filter_upwards [eventually_ge_atTop 1] with m hm
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos m))
            (by exact_mod_cast (show m + 1 ≤ 2 * m by omega))) (Nat.cast_nonneg _))
          (by positivity))
  refine (by simpa using h1.add tendsto_sum_log_choose_div_sq : Tendsto (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / ((m : ℝ) ^ 2) +
        (∑ j ∈ Finset.range (m + 1), Real.log (Nat.choose m j : ℝ)) / ((m : ℝ) ^ 2))
      atTop (𝓝 (1 / 2 : ℝ))).congr fun m ↦ ?_
  rw [arakelovEulerChar_projLineFubiniStudyRing m]
  have hfac : ((1 + 1).factorial : ℝ) = 2 := by norm_num
  rw [hfac]; ring

theorem erealArakelovChiVol_projLineFubiniStudyRing :
    erealArakelovChiVol 1 projLineFubiniStudyRing = ((1 / 2 : ℝ) : EReal) :=
  erealArakelovChiVol_eq_of_tendsto (d := 1) tendsto_arakelovEulerChar_projLineFubiniStudyRing

theorem arakelovChiVol_projLineFubiniStudyRing :
    arakelovChiVol 1 projLineFubiniStudyRing = 1 / 2 :=
  arakelovChiVol_eq_of_tendsto (d := 1) tendsto_arakelovEulerChar_projLineFubiniStudyRing

private lemma ennrealArakelovVol_projLineFubiniStudyRing_le :
    ennrealArakelovVol 1 projLineFubiniStudyRing ≤ ENNReal.ofReal (1 / 2 : ℝ) :=
  ennrealArakelovVol_le_of_hermitian_box projLineFubiniStudyRing
    hasControlledDistortion_projLineFubiniStudyRing
    tendsto_arakelovEulerChar_projLineFubiniStudyRing fun m ↦ by
      have hbox := hermitianSmallSectionLogCount_diag_le (m := m)
        (fun j : Fin (m + 1) ↦ (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ))⁻¹)
        (fun j ↦ inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m))
          (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)))))
        (fun j ↦ inv_le_one_of_one_le₀ (by
          exact_mod_cast Nat.mul_pos (Nat.succ_pos m) (Nat.choose_pos (Nat.lt_succ_iff.mp j.2))))
        (projLineFubiniStudyRing.one_le_ncard_hermitianSmallSections m) fun p hp ↦ by
          obtain ⟨hp_mem, hnorm⟩ :=
            (projLineFubiniStudyRing.mem_hermitianSmallSections_iff m p).mp hp
          refine ⟨hp_mem, ?_⟩; rw [AdelicGradedSectionRing.hermitianNorm_def] at hnorm
          have hsq := pow_le_pow_left₀ (hermitianNormOfGram_nonneg _ _ _) hnorm 2
          simpa [projLineFubiniStudyRing, fubiniStudy_hermitianNorm_sq m hp_mem] using hsq
      simpa [AdelicGradedSectionRing.hermitianSmallSectionLogCount_def,
        AdelicGradedSectionRing.arakelovEulerChar_def, projLineFubiniStudyRing, fubiniStudyGram]
        using hbox

/-- Exact arithmetic volume of $\overline{\mathcal{O}}_{\mathrm{FS}}(1)$ on
$\mathbb{P}^1_{\mathbb{Z}}$: $\widehat{\mathrm{vol}}(1, \overline{\mathcal{O}}_{\mathrm{FS}}(1))
= \frac{1}{2}$. -/
theorem arakelovVol_projLineFubiniStudyRing :
    arakelovVol 1 projLineFubiniStudyRing = 1 / 2 := by
  have hfin : ennrealArakelovVol 1 projLineFubiniStudyRing ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ennrealArakelovVol_projLineFubiniStudyRing_le
  refine le_antisymm ?_ ?_
  · rw [arakelovVol_def]
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ennrealArakelovVol_projLineFubiniStudyRing_le
  · rw [← arakelovChiVol_projLineFubiniStudyRing]
    exact arakelovChiVol_le_arakelovVol hasControlledDistortion_projLineFubiniStudyRing
      (Eventually.of_forall fun m ↦ by simp [projLineFubiniStudyRing]) hfin
      (by rw [erealArakelovChiVol_projLineFubiniStudyRing]; exact EReal.coe_ne_bot _)

theorem isArithmeticallyBig_projLineFubiniStudyRing :
    IsArithmeticallyBig 1 projLineFubiniStudyRing := by
  rw [isArithmeticallyBig_iff_arakelovVol_pos]
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ennrealArakelovVol_projLineFubiniStudyRing_le,
    by rw [arakelovVol_projLineFubiniStudyRing]; norm_num⟩

theorem arakelovVol_projLineFubiniStudy_twist {c : ℝ} (hc : 0 ≤ c) :
    arakelovVol 1 (projLineFubiniStudyRing.twistMetric c) = 1 / 2 + 2 * c := by
  have heq := arakelovVol_twistMetric_eq_of_chiVol_eq (d := 1) (R := projLineFubiniStudyRing)
    (g := 1) zero_le_one (by simpa [projLineFubiniStudyRing] using tendsto_linear_rank_geom 1)
    hasControlledDistortion_projLineFubiniStudyRing
    (Eventually.of_forall fun m ↦ by simp [projLineFubiniStudyRing])
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ennrealArakelovVol_projLineFubiniStudyRing_le)
    (by rw [erealArakelovChiVol_projLineFubiniStudyRing]; exact EReal.coe_ne_bot _)
    (by rw [arakelovChiVol_projLineFubiniStudyRing, arakelovVol_projLineFubiniStudyRing]) hc
  rw [heq, arakelovVol_projLineFubiniStudyRing]; ring

/-- Exact arithmetic volume of $\overline{\mathcal{O}}_{\mathrm{FS}}(a, \lambda)$ for $a \ge 1$ and
$\lambda \ge 0$:
$\widehat{\mathrm{vol}}(1, \overline{\mathcal{O}}_{\mathrm{FS}}(a, \lambda)) =
  \frac{a^2}{2} + 2 a \lambda$. -/
theorem arakelovVol_projLineFubiniStudyBundle {a : ℕ} (ha : 1 ≤ a) {lam : ℝ} (hlam : 0 ≤ lam) :
    arakelovVol 1 (projLineFubiniStudyBundle a lam) = (a : ℝ) ^ 2 / 2 + 2 * (a : ℝ) * lam := by
  rw [projLineFubiniStudyBundle_def]
  have hsec : ∀ r : ℕ,
      ∃ s ∈ (projLineFubiniStudyRing.twistMetric (lam / a)).smallSections r, s ≠ 0 := fun r ↦ by
    refine ⟨1, (AdelicGradedSectionRing.mem_smallSections_iff _ _ _).mpr
      ⟨by simp [projLineFubiniStudyRing], ?_⟩, one_ne_zero⟩
    simp only [AdelicGradedSectionRing.twistMetric_supNorm, projLineFubiniStudyRing]
    have h1 : fubiniStudySupNorm r 1 ≤ 1 := fubiniStudySupNorm_le (by simp) fun z ↦ by
      rw [map_one, norm_one]
      exact div_le_one_of_le₀
        (Real.one_le_rpow (by linarith [sq_nonneg ‖z‖]) (by positivity)) (by positivity)
    have hexp : Real.exp (-(r : ℝ) * (lam / (a : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg r))
          (div_nonneg hlam (Nat.cast_nonneg a)))
    nlinarith [fubiniStudySupNorm_nonneg r 1, Real.exp_pos (-(r : ℝ) * (lam / (a : ℝ)))]
  rw [arakelovVol_veronese_twistMetric_eq projLineFubiniStudyRing ha (Or.inr ⟨0, fun r _ ↦ hsec r⟩),
    arakelovVol_projLineFubiniStudy_twist (div_nonneg hlam (Nat.cast_nonneg a))]
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [ha_ne]

end FubiniStudyMetric

/-! ### Non-Surjective Birational Conductor-Multiplier Witness -/

section ConductorWitness

private def polyDegLeEvenTail (m : ℕ) : Submodule ℤ (Polynomial ℤ) where
  carrier := {p : Polynomial ℤ | p.natDegree ≤ m ∧ ∀ j : ℕ, 1 ≤ j → (2 : ℤ) ∣ p.coeff j}
  zero_mem' := ⟨by simp, fun _ _ ↦ by simp⟩
  add_mem' := fun {p q} hp hq ↦ ⟨le_trans (Polynomial.natDegree_add_le p q) (max_le hp.1 hq.1),
    fun j hj ↦ by rw [Polynomial.coeff_add]; exact dvd_add (hp.2 j hj) (hq.2 j hj)⟩
  smul_mem' := fun c {p} hp ↦ ⟨le_trans (Polynomial.natDegree_smul_le c p) hp.1, fun j hj ↦ by
    rw [zsmul_eq_mul, show (c : Polynomial ℤ) = Polynomial.C c by simp, Polynomial.coeff_C_mul]
    exact dvd_mul_of_dvd_right (hp.2 j hj) c⟩

private lemma polyDegLeEvenTail_mul_mem {m n : ℕ} {p q : Polynomial ℤ}
    (hp : p ∈ polyDegLeEvenTail m) (hq : q ∈ polyDegLeEvenTail n) :
    p * q ∈ polyDegLeEvenTail (m + n) := by
  refine ⟨polyDegLe_mul_mem hp.1 hq.1, fun j hj ↦ ?_⟩
  rw [Polynomial.coeff_mul]; refine Finset.dvd_sum fun x hx ↦ ?_
  have hsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
  by_cases hx1 : 1 ≤ x.1
  · exact dvd_mul_of_dvd_left (hp.2 x.1 hx1) _
  · exact dvd_mul_of_dvd_right (hq.2 x.2 (by omega)) _

private noncomputable def polyDegLeEvenTailBasis (m : ℕ) :
    Module.Basis (Fin (m + 1)) ℤ (polyDegLeEvenTail m) :=
  Module.Basis.ofRepr
    { toFun := fun p ↦ Finsupp.equivFunOnFinite.symm
        (fun i : Fin (m + 1) ↦ if (i : ℕ) = 0 then p.1.coeff 0 else p.1.coeff i / 2)
      invFun := fun f ↦
        ⟨∑ i : Fin (m + 1), Polynomial.C (if (i : ℕ) = 0 then f i else 2 * f i) *
            Polynomial.X ^ (i : ℕ),
          ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
            le_trans (Polynomial.natDegree_C_mul_le _ _)
              (le_trans (Polynomial.natDegree_X_pow_le _) (Nat.lt_succ_iff.mp i.2)),
            fun j hj ↦ by
              rw [coeff_sum_C_mul_X_pow]; refine Finset.dvd_sum fun i _ ↦ ?_
              split_ifs <;> [omega; exact dvd_mul_right 2 _; exact dvd_zero 2]⟩⟩
      map_add' := fun p q ↦ by
        ext i; dsimp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_equivFunOnFinite_symm]
        simp only [Submodule.coe_add, Polynomial.coeff_add]
        split_ifs with hi <;> [rfl; exact Int.add_ediv_of_dvd_left (p.2.2 i (by omega))]
      map_smul' := fun c p ↦ by
        ext i; dsimp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_equivFunOnFinite_symm]
        have hsc : ∀ k : ℕ, (c • p.1).coeff k = c * p.1.coeff k := fun k ↦ by
          have hc : (c : Polynomial ℤ) = Polynomial.C c := by simp
          rw [zsmul_eq_mul, hc, Polynomial.coeff_C_mul]
        simp only [Submodule.coe_smul, hsc, smul_eq_mul]
        split_ifs with hi <;> [rfl; exact Int.mul_ediv_assoc c (p.2.2 i (by omega))]
      left_inv := fun p ↦ by
        apply Subtype.ext; dsimp only; simp only [Finsupp.coe_equivFunOnFinite_symm]
        conv_rhs => rw [← polyDegLe_as_sum m p.2.1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi <;> [simp [hi]; rw [Int.mul_ediv_cancel' (p.2.2 i (by omega))]]
      right_inv := fun f ↦ by
        ext j; dsimp only [Finsupp.coe_equivFunOnFinite_symm]
        have hcoeff : ∀ k : Fin (m + 1),
            (∑ i : Fin (m + 1), Polynomial.C (if (i : ℕ) = 0 then f i else 2 * f i) *
              Polynomial.X ^ (i : ℕ)).coeff k = if (k : ℕ) = 0 then f k else 2 * f k := fun k ↦ by
          rw [coeff_sum_C_mul_X_pow, Finset.sum_eq_single k]
          · simp
          · exact fun i _ hik ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hik
          · exact fun hk ↦ absurd (Finset.mem_univ k) hk
        split_ifs with hj
        · have hj0 : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj
          subst hj0; simpa using hcoeff ⟨0, Nat.succ_pos m⟩
        · rw [hcoeff j, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
            Int.mul_ediv_cancel_left _ (by norm_num)] }

private lemma polyDegLeEvenTailBasis_repr_apply (m : ℕ) (p : polyDegLeEvenTail m)
    (i : Fin (m + 1)) : (polyDegLeEvenTailBasis m).repr p i =
      if (i : ℕ) = 0 then p.1.coeff 0 else p.1.coeff i / 2 := by rfl

private noncomputable def evenTailBaseGram (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (fun j : Fin (m + 1) ↦ if (j : ℕ) = 0 then (1 : ℝ) else 4)

private lemma evenTailBase_hermitianNorm_eq (m : ℕ) {p : Polynomial ℤ}
    (hp : p ∈ polyDegLeEvenTail m) :
    hermitianNormOfGram (polyDegLeEvenTailBasis m) (evenTailBaseGram m) ⟨p, hp⟩ =
      hermitianNormOfGram (polyDegLeBasis m) 1 ⟨p, hp.1⟩ := by
  rw [hermitianNormOfGram_def, hermitianNormOfGram_def]; congr 1
  simp only [evenTailBaseGram, dotProduct, Matrix.mulVec_diagonal, Matrix.one_mulVec, Pi.star_apply,
    star_trivial, basisCoordReal_apply, polyDegLeEvenTailBasis_repr_apply,
    polyDegLeBasis_repr_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · simp [hj]
  · have hdvdR : (2 : ℝ) * ((p.coeff j / 2 : ℤ) : ℝ) = (p.coeff j : ℝ) := by
      exact_mod_cast Int.mul_ediv_cancel' (hp.2 j (by omega))
    rw [← hdvdR]; ring

private noncomputable def projLineEvenTailBase : AdelicGradedSectionRing (Polynomial ℤ) where
  sections := polyDegLeEvenTail
  one_mem := ⟨by simp, fun j hj ↦ by
    rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ by omega]; exact dvd_zero 2⟩
  mul_mem := polyDegLeEvenTail_mul_mem
  rank m := m + 1
  basis := polyDegLeEvenTailBasis
  supNorm _ := weilSupNorm
  supNorm_nonneg _ := weilSupNorm_nonneg
  supNorm_zero _ := weilSupNorm_zero
  supNorm_zsmul _ k _ _ := weilSupNorm_zsmul k _
  supNorm_add_le _ _ _ _ _ := weilSupNorm_add_le _ _
  supNorm_mul_le _ _ := weilSupNorm_mul_le _ _
  supNorm_one_le := by simp
  gram := evenTailBaseGram
  gram_posDef m := by
    have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    rw [evenTailBaseGram, Matrix.posDef_diagonal_iff]; intro j; split_ifs <;> norm_num
  distortion m := Real.sqrt ((m + 1 : ℕ) : ℝ)
  one_le_distortion := one_le_sqrt_succ
  hermitianNorm_le_distortion_mul_supNorm m _ hp := by
    rw [evenTailBase_hermitianNorm_eq m hp]
    exact le_trans (polyDegLe_hermitianNorm_one_le_weilSupNorm m hp.1)
      (le_mul_of_one_le_left (weilSupNorm_nonneg _) (one_le_sqrt_succ m))
  supNorm_le_distortion_mul_hermitianNorm m _ hp := by
    rw [evenTailBase_hermitianNorm_eq m hp]
    exact weilSupNorm_le_sqrt_mul_hermitianNorm_one m hp.1

/-- Non-surjective graded subring of `projLineWeilBundle 1 lam` consisting of degree-$\le m$
integral polynomials whose non-constant coefficients are even. -/
noncomputable def projLineEvenTailRing (lam : ℝ) : AdelicGradedSectionRing (Polynomial ℤ) :=
  projLineEvenTailBase.twistMetric lam

private lemma projLineEvenTailRing_def (lam : ℝ) :
    projLineEvenTailRing lam = projLineEvenTailBase.twistMetric lam := by rfl

theorem mem_projLineEvenTailRing_sections_iff (lam : ℝ) (m : ℕ) (p : Polynomial ℤ) :
    p ∈ (projLineEvenTailRing lam).sections m ↔
      p.natDegree ≤ m ∧ ∀ j : ℕ, 1 ≤ j → (2 : ℤ) ∣ p.coeff j := by
  rw [projLineEvenTailRing_def, AdelicGradedSectionRing.twistMetric_sections]; rfl

@[simp] theorem projLineEvenTailRing_supNorm (lam : ℝ) (m : ℕ) (p : Polynomial ℤ) :
    (projLineEvenTailRing lam).supNorm m p = Real.exp (-(m : ℝ) * lam) * weilSupNorm p := by
  rw [projLineEvenTailRing_def, AdelicGradedSectionRing.twistMetric_supNorm]; rfl

@[simp] theorem projLineEvenTailRing_rank (lam : ℝ) (m : ℕ) :
    (projLineEvenTailRing lam).rank m = m + 1 := by
  rw [projLineEvenTailRing_def, AdelicGradedSectionRing.twistMetric_rank]; rfl

/-- Isometric graded inclusion `projLineEvenTailRing lam ↪ projLineWeilBundle 1 lam` modeling a
non-surjective birational pullback morphism with conductor multiplier $c = 2$. -/
noncomputable def conductorSubringPullback (lam : ℝ) :
    BirationalPullbackMorphism (projLineEvenTailRing lam) (projLineWeilBundle 1 lam) where
  ringHom := RingHom.id (Polynomial ℤ)
  injective := Function.injective_id
  maps_sections m p hp := by
    rw [mem_projLineEvenTailRing_sections_iff] at hp
    simpa [projLineWeilBundle_def, projLineWeilRing] using hp.1
  norm_eq m p _ := by simp [projLineWeilBundle_def, projLineWeilRing]

@[simp] theorem conductorSubringPullback_ringHom (lam : ℝ) :
    (conductorSubringPullback lam).ringHom = RingHom.id (Polynomial ℤ) := by rfl

theorem conductorSubringPullback_not_surjective (lam : ℝ) :
    ∃ s ∈ (projLineWeilBundle 1 lam).sections 1,
      ∀ t ∈ (projLineEvenTailRing lam).sections 1,
        (conductorSubringPullback lam).ringHom t ≠ s := by
  refine ⟨Polynomial.X, by simp [projLineWeilBundle_def, projLineWeilRing], fun t ht heq ↦ ?_⟩
  rw [conductorSubringPullback_ringHom, RingHom.id_apply] at heq; subst heq
  simpa using ((mem_projLineEvenTailRing_sections_iff lam 1 _).mp ht).2 1 (le_refl 1)

theorem hasConductorMultiplier_conductorSubringPullback (lam : ℝ) :
    HasConductorMultiplier (conductorSubringPullback lam) := by
  rw [hasConductorMultiplier_iff]
  refine ⟨0, (2 : Polynomial ℤ), by simp [projLineWeilBundle_def, projLineWeilRing],
    fun x y hxy ↦ mul_left_cancel₀ (by norm_num : (2 : Polynomial ℤ) ≠ 0) hxy, fun m s hs ↦ ?_⟩
  refine ⟨2 * s, ?_, by simp⟩
  rw [mem_projLineEvenTailRing_sections_iff]
  have hs' : s.natDegree ≤ m := by simpa [projLineWeilBundle_def, projLineWeilRing] using hs
  have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
  refine ⟨?_, fun j _ ↦ by rw [h2, Polynomial.coeff_C_mul]; exact dvd_mul_right 2 _⟩
  rw [Nat.add_zero, h2]; exact le_trans (Polynomial.natDegree_C_mul_le _ _) hs'

/-- By conductor-multiplier birational invariance, the non-surjective subring
`projLineEvenTailRing lam` has the same arithmetic volume $2 \max(\lambda, 0)$ as
`projLineWeilBundle 1 lam`. -/
theorem arakelovVol_projLineEvenTailRing (lam : ℝ) :
    arakelovVol 1 (projLineEvenTailRing lam) = 2 * max lam 0 := by
  have hgeom : ennrealGeomVol 1 (projLineEvenTailRing lam) ≠ ⊤ := by
    rw [ennrealGeomVol_eq_of_tendsto (d := 1) (by simpa using tendsto_linear_rank_geom 1)]
    exact ENNReal.ofReal_ne_top
  rw [← arakelovVol_eq_of_conductorMultiplier 1 (conductorSubringPullback lam)
    (hasConductorMultiplier_conductorSubringPullback lam) hgeom,
    arakelovVol_projLineWeilBundle (le_refl 1) lam]; simp

end ConductorWitness

end PaperLib.AlgebraicGeometry.AdelicSectionVolume
