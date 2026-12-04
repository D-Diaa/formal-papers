module

public import PaperLib.Analysis.Sobolev.PeriodicBox.BackwardHeat
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourth-Order Biharmonic Semigroup, Smoothing Estimates, and Duhamel Differentiation

1. Fourth-order spectral symbol `biharmonicRate` and nonzero-mode gap `biharmonicGap`.
2. Biharmonic semigroup `biharmonicSemigroup` and real restriction `biharmonicSemigroupReal`.
3. Laplacian-absorbed smoothing operator `laplacianBiharmonicSemigroup` and its real restriction.
4. Global smoothing kernel integral bound `integral_smoothingKernel_le`.
5. Time differentiation of orbits and Duhamel integrals in Sobolev spaces.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PeriodicBox

section PrivateHelpers

variable {d : ℕ} {L : Fin d → ℝ}

private lemma hasSum_sq_normWeight_mul_norm_coeff {s : ℝ} (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]

private lemma norm_le_of_forall_le {r s C : ℝ} {u : PeriodicBoxSobolev L r}
    {v : PeriodicBoxSobolev L s} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L s k * ‖v.coeff k‖ ≤ C * (normWeight L r k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow]
  refine hasSum_le (fun k ↦ ?_) (hasSum_sq_normWeight_mul_norm_coeff v)
    ((hasSum_sq_normWeight_mul_norm_coeff u).mul_left (C ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)) (h k) 2

private def realMultiplierEnd (L : Fin d → ℝ) (s : ℝ) (m : (Fin d → ℤ) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hm : ∀ k, |m k| ≤ C) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ (m k : ℂ) * u.coeff k, (u.memℓp.const_smul C).mono' fun k ↦ by
        simp only [Pi.smul_apply, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (normWeight_nonneg L s k), abs_of_nonneg hC, mul_left_comm]
        exact mul_le_mul_of_nonneg_right (hm k)
          (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))⟩
      map_add' := fun u v ↦ by ext k; simp only [add_coeff]; ring
      map_smul' := fun c u ↦ by ext k; simp only [smul_coeff, RingHom.id_apply]; ring }
    C fun u ↦ norm_le_of_forall_le hC fun k ↦ by
      change normWeight L s k * ‖(m k : ℂ) * u.coeff k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (hm k) (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))

private lemma realMultiplierEnd_coeff {s : ℝ} {m : (Fin d → ℤ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, |m k| ≤ C) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (realMultiplierEnd L s m C hC hm u).coeff k = (m k : ℂ) * u.coeff k := rfl

private lemma norm_realMultiplierEnd_le {s : ℝ} {m : (Fin d → ℤ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, |m k| ≤ C) (u : PeriodicBoxSobolev L s) :
    ‖realMultiplierEnd L s m C hC hm u‖ ≤ C * ‖u‖ :=
  ((realMultiplierEnd L s m C hC hm).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg u))

private def restrictRealEnd {s : ℝ} (T : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s)
    (hT : ∀ u, T (conj u) = conj (T u)) : realSubmodule L s →L[ℝ] realSubmodule L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨T u.1, by rw [mem_realSubmodule, ← hT, mem_realSubmodule.1 u.2]⟩
      map_add' := fun u v ↦ Subtype.ext (T.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext <| by
        change T (c • u.1) = c • T u.1; rw [← Complex.coe_smul, ← Complex.coe_smul, T.map_smul] }
    ‖T‖ fun u ↦ T.le_opNorm u.1

private lemma hasDerivAt_ofReal_exp_mul (c t : ℝ) (z : ℂ) :
    HasDerivAt (fun τ : ℝ ↦ (Real.exp (τ * c) : ℂ) * z)
      ((c : ℂ) * (Real.exp (t * c) : ℂ) * z) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ * c) c t := by simpa using (hasDerivAt_id t).mul_const c
  have hexp : HasDerivAt (fun τ : ℝ ↦ (Real.exp (τ * c) : ℂ))
      ((Real.exp (t * c) * c : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin.exp
  convert hexp.mul_const z using 1; push_cast; ring

private lemma sq_normWeight_slope_exp_le {L : Fin d → ℝ} {s c B t h : ℝ} (hh : h ≠ 0)
    (hbd : ∀ τ ∈ Set.uIcc t (t + h), |c * Real.exp (τ * c)| ≤ B)
    (ht_bd : |c * Real.exp (t * c)| ≤ B) (z : ℂ) (k : Fin d → ℤ) :
    (normWeight L s k * ‖(h : ℂ)⁻¹ * ((Real.exp ((t + h) * c) : ℂ) * z -
        (Real.exp (t * c) : ℂ) * z) - (c : ℂ) * (Real.exp (t * c) : ℂ) * z‖) ^ 2 ≤
      (2 * B * (normWeight L s k * ‖z‖)) ^ 2 := by
  have hder : ∀ τ ∈ Set.uIcc t (t + h),
      HasDerivAt (fun x : ℝ ↦ Real.exp (x * c)) (c * Real.exp (τ * c)) τ := fun τ _ ↦ by
    simpa [_root_.mul_comm] using ((hasDerivAt_id τ).mul_const c).exp
  have hmvt : |Real.exp ((t + h) * c) - Real.exp (t * c)| ≤ B * |h| := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
        (fun τ hτ ↦ (hder τ hτ).differentiableAt)
        (fun τ hτ ↦ by rw [(hder τ hτ).deriv, Real.norm_eq_abs]; exact hbd τ hτ)
        Set.left_mem_uIcc Set.right_mem_uIcc
  have hq1 : ‖(h : ℂ)⁻¹ * ((Real.exp ((t + h) * c) : ℂ) * z -
      (Real.exp (t * c) : ℂ) * z)‖ ≤ B * ‖z‖ := by
    rw [← _root_.sub_mul, ← Complex.ofReal_sub, ← _root_.mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmvt (by positivity))
      (norm_nonneg _)).trans_eq (by field_simp [abs_ne_zero.mpr hh])
  have hq2 : ‖(c : ℂ) * (Real.exp (t * c) : ℂ) * z‖ ≤ B * ‖z‖ := by
    rw [← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht_bd (norm_nonneg z)
  have hdiff : ‖(h : ℂ)⁻¹ * ((Real.exp ((t + h) * c) : ℂ) * z - (Real.exp (t * c) : ℂ) * z) -
      (c : ℂ) * (Real.exp (t * c) : ℂ) * z‖ ≤ 2 * B * ‖z‖ :=
    (norm_sub_le _ _).trans ((add_le_add hq1 hq2).trans_eq (by ring))
  exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))
    ((mul_le_mul_of_nonneg_left hdiff (normWeight_nonneg L s k)).trans_eq (by ring)) 2

private lemma sq_normWeight_diff_le {L : Fin d → ℝ} {s B a b : ℝ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (z : ℂ) (k : Fin d → ℤ) :
    (normWeight L s k * ‖(a : ℂ) * z - (b : ℂ) * z‖) ^ 2 ≤
      (2 * B) ^ 2 * (normWeight L s k * ‖z‖) ^ 2 := by
  rw [← _root_.sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdiff : |a - b| ≤ 2 * B := (abs_sub a b).trans (by linarith)
  have hle : normWeight L s k * (|a - b| * ‖z‖) ≤ 2 * B * (normWeight L s k * ‖z‖) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg z))
      (normWeight_nonneg L s k)).trans_eq (by ring)
  exact (pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (by positivity)) hle 2).trans_eq
    (by ring)

end PrivateHelpers

/-! ### 1. Fourth-Order Spectral Symbol and Spectral Gap -/

section SpectralSymbol

variable {d : ℕ}

/-- The fourth-order dissipative spectral symbol `c₀ * freqSq L k + γ * freqSq L k ^ 2`. -/
def biharmonicRate (L : Fin d → ℝ) (c₀ γ : ℝ) (k : Fin d → ℤ) : ℝ :=
  c₀ * freqSq L k + γ * freqSq L k ^ 2

theorem biharmonicRate_def (L : Fin d → ℝ) (c₀ γ : ℝ) (k : Fin d → ℤ) :
    biharmonicRate L c₀ γ k = c₀ * freqSq L k + γ * freqSq L k ^ 2 := by rfl

@[simp] theorem biharmonicRate_zero (L : Fin d → ℝ) (c₀ γ : ℝ) :
    biharmonicRate L c₀ γ 0 = 0 := by simp [biharmonicRate_def]

@[simp] theorem biharmonicRate_neg (L : Fin d → ℝ) (c₀ γ : ℝ) (k : Fin d → ℤ) :
    biharmonicRate L c₀ γ (-k) = biharmonicRate L c₀ γ k := by simp [biharmonicRate_def]

/-- Nonnegativity of `biharmonicRate L c₀ γ k` when `0 ≤ c₀` and `0 ≤ γ`. -/
theorem biharmonicRate_nonneg (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    (k : Fin d → ℤ) : 0 ≤ biharmonicRate L c₀ γ k := by
  rw [biharmonicRate_def]
  exact add_nonneg (mul_nonneg hc₀ (freqSq_nonneg L k)) (mul_nonneg hγ (sq_nonneg _))

/-- Fundamental nonzero-mode spectral gap `c₀ * (2π / maxLen L)² + γ * (2π / maxLen L)⁴`. -/
def biharmonicGap (L : Fin d → ℝ) (c₀ γ : ℝ) : ℝ :=
  c₀ * (2 * Real.pi / maxLen L) ^ 2 + γ * (2 * Real.pi / maxLen L) ^ 4

theorem biharmonicGap_def (L : Fin d → ℝ) (c₀ γ : ℝ) :
    biharmonicGap L c₀ γ =
      c₀ * (2 * Real.pi / maxLen L) ^ 2 + γ * (2 * Real.pi / maxLen L) ^ 4 := by rfl

/-- Nonnegativity of `biharmonicGap L c₀ γ` when `0 ≤ c₀` and `0 ≤ γ`. -/
theorem biharmonicGap_nonneg (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ) :
    0 ≤ biharmonicGap L c₀ γ := by rw [biharmonicGap_def]; positivity

/-- Strict positivity of `biharmonicGap L c₀ γ` when `0 < d`, `0 ≤ c₀`, and `0 < γ`. -/
theorem biharmonicGap_pos (L : Fin d → ℝ) (hd : 0 < d) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 < γ) : 0 < biharmonicGap L c₀ γ := by
  have hL := maxLen_pos L hd; have hpi := Real.pi_pos; rw [biharmonicGap_def]; positivity

/-- Spectral gap lower bound: for every nonzero Fourier mode `k ≠ 0`,
`biharmonicGap L c₀ γ ≤ biharmonicRate L c₀ γ k`. -/
theorem biharmonicGap_le_biharmonicRate (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    biharmonicGap L c₀ γ ≤ biharmonicRate L c₀ γ k := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
  have hL : 0 < maxLen L := (safeLen_pos (L j)).trans_le (le_maxLen L j)
  have hkj : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hfreq : 2 * Real.pi / maxLen L ≤ |freq L k j| := by
    rw [freq_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos (safeLen_pos (L j))]
    exact ((div_le_div_of_nonneg_left (by positivity) (safeLen_pos (L j))
      (le_maxLen L j)).trans_eq (by ring)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkj (by positivity))
        (safeLen_pos (L j)).le)
  have hsq : (2 * Real.pi / maxLen L) ^ 2 ≤ freqSq L k := by
    rw [freqSq_def]
    exact ((pow_le_pow_left₀ (by positivity) hfreq 2).trans_eq (sq_abs _)).trans
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i)) (Finset.mem_univ j))
  have hpow4 : (2 * Real.pi / maxLen L) ^ 4 ≤ freqSq L k ^ 2 :=
    (show (2 * Real.pi / maxLen L) ^ 4 = ((2 * Real.pi / maxLen L) ^ 2) ^ 2 by ring) ▸
      pow_le_pow_left₀ (by positivity) hsq 2
  rw [biharmonicGap_def, biharmonicRate_def]; gcongr

end SpectralSymbol

/-! ### 2. Biharmonic Semigroup and Real-Valued Restriction -/

section Semigroup

variable {d : ℕ}

private lemma biharmonicSemigroup_mult_le_one (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (t : ℝ) (k : Fin d → ℤ) :
    |Real.exp (-max t 0 * biharmonicRate L c₀ γ k)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (le_max_right _ _))
    (biharmonicRate_nonneg L hc₀ hγ k)

/-- The fourth-order dissipative semigroup `exp(-max t 0 * (c₀ (-Δ) + γ (-Δ)²))` on
`PeriodicBoxSobolev L s` (`c₀ ≥ 0`, `γ ≥ 0`). -/
def biharmonicSemigroup (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ) (s t : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  realMultiplierEnd L s (fun k ↦ Real.exp (-max t 0 * biharmonicRate L c₀ γ k)) 1 zero_le_one
    (biharmonicSemigroup_mult_le_one L hc₀ hγ t)

theorem biharmonicSemigroup_def (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    (s t : ℝ) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (biharmonicSemigroup L hc₀ hγ s t u).coeff k =
      (Real.exp (-max t 0 * biharmonicRate L c₀ γ k) : ℂ) * u.coeff k := by rfl

@[simp] theorem biharmonicSemigroup_coeff {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {s t : ℝ} (ht : 0 ≤ t) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (biharmonicSemigroup L hc₀ hγ s t u).coeff k =
      (Real.exp (-t * biharmonicRate L c₀ γ k) : ℂ) * u.coeff k := by
  rw [biharmonicSemigroup_def, max_eq_left ht]

@[simp] theorem biharmonicSemigroup_coeff_zero {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (s t : ℝ) (u : PeriodicBoxSobolev L s) :
    (biharmonicSemigroup L hc₀ hγ s t u).coeff 0 = u.coeff 0 := by simp [biharmonicSemigroup_def]

/-- Contraction bound `‖biharmonicSemigroup L hc₀ hγ s t u‖ ≤ ‖u‖`. -/
theorem norm_biharmonicSemigroup_le {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    (s t : ℝ) (u : PeriodicBoxSobolev L s) : ‖biharmonicSemigroup L hc₀ hγ s t u‖ ≤ ‖u‖ :=
  (norm_realMultiplierEnd_le zero_le_one (biharmonicSemigroup_mult_le_one L hc₀ hγ t) u).trans_eq
    (one_mul _)

@[simp] theorem biharmonicSemigroup_zero {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    biharmonicSemigroup L hc₀ hγ s 0 u = u := by ext k; simp

/-- Semigroup composition law for `biharmonicSemigroup` when `0 ≤ t₁` and `0 ≤ t₂`. -/
theorem biharmonicSemigroup_add {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    (s : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (u : PeriodicBoxSobolev L s) :
    biharmonicSemigroup L hc₀ hγ s (t₁ + t₂) u =
      biharmonicSemigroup L hc₀ hγ s t₁ (biharmonicSemigroup L hc₀ hγ s t₂ u) := by
  ext k; rw [biharmonicSemigroup_coeff hc₀ hγ (add_nonneg ht₁ ht₂),
    biharmonicSemigroup_coeff hc₀ hγ ht₁, biharmonicSemigroup_coeff hc₀ hγ ht₂,
    ← _root_.mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring

/-- `biharmonicSemigroup` commutes with canonical Sobolev inclusions `Hˢ → Hʳ` (`r ≤ s`). -/
theorem biharmonicSemigroup_comm_inclusion {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {r s : ℝ} (hrs : r ≤ s) (t : ℝ) (u : PeriodicBoxSobolev L s) :
    inclusion hrs (biharmonicSemigroup L hc₀ hγ s t u) =
      biharmonicSemigroup L hc₀ hγ r t (inclusion hrs u) := by ext k; simp [biharmonicSemigroup_def]

/-- `biharmonicSemigroup` commutes with Fourier conjugation. -/
theorem biharmonicSemigroup_conj {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    (s t : ℝ) (u : PeriodicBoxSobolev L s) :
    biharmonicSemigroup L hc₀ hγ s t (conj u) = conj (biharmonicSemigroup L hc₀ hγ s t u) := by
  ext k; simp only [biharmonicSemigroup_def, conj_coeff, _root_.map_mul, Complex.conj_ofReal,
    biharmonicRate_neg]

/-- `biharmonicSemigroup` commutes with `-Δ : Hˢ⁺² → Hˢ`. -/
theorem biharmonicSemigroup_comm_negLaplacian {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (s t : ℝ) (u : PeriodicBoxSobolev L (s + 2)) :
    negLaplacian L s (biharmonicSemigroup L hc₀ hγ (s + 2) t u) =
      biharmonicSemigroup L hc₀ hγ s t (negLaplacian L s u) := by
  ext k; simp [biharmonicSemigroup_def, mul_left_comm]

/-- Strong continuity of `t ↦ biharmonicSemigroup L hc₀ hγ s t u` on `ℝ`. -/
theorem continuous_biharmonicSemigroup_apply (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    Continuous fun t : ℝ ↦ biharmonicSemigroup L hc₀ hγ s t u := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ (2 * 1) ^ 2 * (normWeight L s k * ‖u.coeff k‖) ^ 2)
    ((hasSum_sq_normWeight_mul_norm_coeff u).summable.mul_left ((2 * 1) ^ 2))
    (fun k ↦ ?_) (Eventually.of_forall fun t k ↦ ?_)
  · simp only [biharmonicSemigroup_def]; exact Continuous.continuousAt (by fun_prop)
  · simp only [biharmonicSemigroup_def]
    exact sq_normWeight_diff_le (biharmonicSemigroup_mult_le_one L hc₀ hγ t k)
      (biharmonicSemigroup_mult_le_one L hc₀ hγ t₀ k) (u.coeff k) k

/-- Exponential spectral-gap decay on zero-mean elements (`u.coeff 0 = 0`):
`‖biharmonicSemigroup L hc₀ hγ s t u‖ ≤ exp(-biharmonicGap L c₀ γ * t) * ‖u‖` for `t ≥ 0`. -/
theorem norm_biharmonicSemigroup_le_exp_of_coeff_zero {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {s t : ℝ} (ht : 0 ≤ t) (u : PeriodicBoxSobolev L s) (hu0 : u.coeff 0 = 0) :
    ‖biharmonicSemigroup L hc₀ hγ s t u‖ ≤ Real.exp (-biharmonicGap L c₀ γ * t) * ‖u‖ := by
  refine norm_le_of_forall_le (Real.exp_pos _).le fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp [hu0]
  · rw [biharmonicSemigroup_coeff hc₀ hγ ht, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
    have hgap := biharmonicGap_le_biharmonicRate L hc₀ hγ hk
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith))
      (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))

/-- Real-valued restriction of `biharmonicSemigroup` to `realSubmodule L s`. -/
def biharmonicSemigroupReal (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    (s t : ℝ) : realSubmodule L s →L[ℝ] realSubmodule L s :=
  restrictRealEnd (biharmonicSemigroup L hc₀ hγ s t) (biharmonicSemigroup_conj hc₀ hγ s t)

@[simp] theorem coe_biharmonicSemigroupReal (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (s t : ℝ) (u : realSubmodule L s) :
    ((biharmonicSemigroupReal L hc₀ hγ s t u : realSubmodule L s) : PeriodicBoxSobolev L s) =
      biharmonicSemigroup L hc₀ hγ s t (u : PeriodicBoxSobolev L s) := by rfl

/-- Contraction bound `‖biharmonicSemigroupReal L hc₀ hγ s t u‖ ≤ ‖u‖`. -/
theorem norm_biharmonicSemigroupReal_le {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (s t : ℝ) (u : realSubmodule L s) :
    ‖biharmonicSemigroupReal L hc₀ hγ s t u‖ ≤ ‖u‖ :=
  norm_biharmonicSemigroup_le hc₀ hγ s t (u : PeriodicBoxSobolev L s)

@[simp] theorem biharmonicSemigroupReal_zero {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (s : ℝ) (u : realSubmodule L s) :
    biharmonicSemigroupReal L hc₀ hγ s 0 u = u := Subtype.ext (by simp)

/-- Semigroup composition law for `biharmonicSemigroupReal` when `0 ≤ t₁` and `0 ≤ t₂`. -/
theorem biharmonicSemigroupReal_add {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    (s : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (u : realSubmodule L s) :
    biharmonicSemigroupReal L hc₀ hγ s (t₁ + t₂) u =
      biharmonicSemigroupReal L hc₀ hγ s t₁ (biharmonicSemigroupReal L hc₀ hγ s t₂ u) :=
  Subtype.ext (by simp [biharmonicSemigroup_add hc₀ hγ s ht₁ ht₂])

/-- Compatibility of `biharmonicSemigroupReal` with `inclusionReal`. -/
theorem biharmonicSemigroupReal_comm_inclusionReal {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {r s : ℝ} (hrs : r ≤ s) (t : ℝ) (u : realSubmodule L s) :
    inclusionReal L hrs (biharmonicSemigroupReal L hc₀ hγ s t u) =
      biharmonicSemigroupReal L hc₀ hγ r t (inclusionReal L hrs u) :=
  Subtype.ext (by simp [biharmonicSemigroup_comm_inclusion])

/-- Strong continuity of `t ↦ biharmonicSemigroupReal L hc₀ hγ s t u` on `ℝ`. -/
theorem continuous_biharmonicSemigroupReal_apply (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (s : ℝ) (u : realSubmodule L s) :
    Continuous fun t : ℝ ↦ biharmonicSemigroupReal L hc₀ hγ s t u :=
  (continuous_biharmonicSemigroup_apply L hc₀ hγ s (u : PeriodicBoxSobolev L s)).subtype_mk _

/-- Exponential spectral-gap decay on zero-mean elements in `realSubmodule L s`. -/
theorem norm_biharmonicSemigroupReal_le_exp_of_coeff_zero {L : Fin d → ℝ} {c₀ γ : ℝ}
    (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ) {s t : ℝ} (ht : 0 ≤ t) (u : realSubmodule L s)
    (hu0 : (u : PeriodicBoxSobolev L s).coeff 0 = 0) :
    ‖biharmonicSemigroupReal L hc₀ hγ s t u‖ ≤ Real.exp (-biharmonicGap L c₀ γ * t) * ‖u‖ :=
  norm_biharmonicSemigroup_le_exp_of_coeff_zero hc₀ hγ ht (u : PeriodicBoxSobolev L s) hu0

end Semigroup

/-! ### 3. Laplacian-Absorbed Biharmonic Smoothing Operator -/

section LaplacianSmoothing

variable {d : ℕ}

private lemma freqSq_mul_exp_neg_biharmonicRate_le (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) {t : ℝ} (ht : 0 < t) (k : Fin d → ℤ) :
    freqSq L k * Real.exp (-t * biharmonicRate L c₀ γ k) ≤
      (γ * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(biharmonicGap L c₀ γ / 2) * t) := by
  have hgt : 0 < γ * t := mul_pos hγpos ht
  by_cases hk : k = 0
  · subst hk; simp only [freqSq_zero, MulZeroClass.zero_mul]; positivity
  · set q := freqSq L k; have hq_nn : 0 ≤ q := freqSq_nonneg L k
    have hexp_split : Real.exp (-t * biharmonicRate L c₀ γ k) ≤
        Real.exp (-(γ * t / 2) * q ^ 2) * Real.exp (-(biharmonicRate L c₀ γ k / 2) * t) := by
      rw [← Real.exp_add, biharmonicRate_def]
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc₀ hq_nn])
    have hgap : Real.exp (-(biharmonicRate L c₀ γ k / 2) * t) ≤
        Real.exp (-(biharmonicGap L c₀ γ / 2) * t) :=
      Real.exp_le_exp.2 (by have := biharmonicGap_le_biharmonicRate L hc₀ hγpos.le hk; nlinarith)
    have hpoly : q * Real.exp (-(γ * t / 2) * q ^ 2) ≤ (γ * t) ^ (-(1 / 2 : ℝ)) := by
      have hy : γ * t * q ^ 2 * Real.exp (-(γ * t * q ^ 2)) ≤ 1 := by
        rw [Real.exp_neg]
        exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (γ * t * q ^ 2)])
          (inv_nonneg.2 (Real.exp_pos _).le)).trans_eq (mul_inv_cancel₀ (Real.exp_pos _).ne')
      have hpow_rhs : ((γ * t) ^ (-(1 / 2 : ℝ))) ^ 2 = (γ * t)⁻¹ := by
        rw [← Real.rpow_natCast ((γ * t) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hgt.le]
        norm_num [Real.rpow_neg hgt.le]
      refine (pow_le_pow_iff_left₀ (mul_nonneg hq_nn (Real.exp_pos _).le)
        (Real.rpow_nonneg hgt.le _) two_ne_zero).1 ?_
      rw [hpow_rhs, mul_pow, ← Real.exp_nat_mul]
      exact ((mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hgt.le)).trans_eq'
        (by field_simp [hgt.ne']; ring_nf)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_left hexp_split hq_nn).trans
      ((_root_.mul_assoc q _ _).symm ▸ mul_le_mul hpoly hgap (Real.exp_pos _).le
        (Real.rpow_nonneg hgt.le _))

private def laplacianBiharmonicBound (c₀ γ : ℝ) (L : Fin d → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then (γ * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(biharmonicGap L c₀ γ / 2) * t) else 0

private lemma laplacianBiharmonicBound_nonneg (c₀ γ : ℝ) (hγpos : 0 < γ) (L : Fin d → ℝ)
    (t : ℝ) : 0 ≤ laplacianBiharmonicBound c₀ γ L t := by
  dsimp only [laplacianBiharmonicBound]; split_ifs with ht
  · exact mul_nonneg (Real.rpow_nonneg (mul_pos hγpos ht).le _) (Real.exp_pos _).le
  · exact le_rfl

private lemma laplacianBiharmonic_mult_bound (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) (t : ℝ) (k : Fin d → ℤ) :
    |if 0 < t then -(freqSq L k * Real.exp (-t * biharmonicRate L c₀ γ k)) else 0| ≤
      laplacianBiharmonicBound c₀ γ L t := by
  dsimp only [laplacianBiharmonicBound]; split_ifs with ht
  · rw [abs_neg, abs_of_nonneg (mul_nonneg (freqSq_nonneg L k) (Real.exp_pos _).le)]
    exact freqSq_mul_exp_neg_biharmonicRate_le L hc₀ hγpos ht k
  · simp

/-- Laplacian-absorbed smoothing operator `Δ exp(-t(c₀ (-Δ) + γ (-Δ)²))` for `t > 0`
(extended by `0` for `t ≤ 0`) on `PeriodicBoxSobolev L s`. -/
def laplacianBiharmonicSemigroup (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγpos : 0 < γ)
    (s t : ℝ) : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  realMultiplierEnd L s
    (fun k ↦ if 0 < t then -(freqSq L k * Real.exp (-t * biharmonicRate L c₀ γ k)) else 0)
    (laplacianBiharmonicBound c₀ γ L t) (laplacianBiharmonicBound_nonneg c₀ γ hγpos L t)
    (laplacianBiharmonic_mult_bound L hc₀ hγpos t)

theorem laplacianBiharmonicSemigroup_def (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) (s t : ℝ) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (laplacianBiharmonicSemigroup L hc₀ hγpos s t u).coeff k =
      if 0 < t then
        -((freqSq L k * Real.exp (-t * biharmonicRate L c₀ γ k) : ℝ) : ℂ) * u.coeff k
      else 0 := by
  rw [laplacianBiharmonicSemigroup, realMultiplierEnd_coeff]
  split_ifs <;> simp only [Complex.ofReal_neg, Complex.ofReal_zero, MulZeroClass.zero_mul]

@[simp] theorem laplacianBiharmonicSemigroup_coeff {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) {s t : ℝ} (ht : 0 < t) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (laplacianBiharmonicSemigroup L hc₀ hγpos s t u).coeff k =
      -((freqSq L k * Real.exp (-t * biharmonicRate L c₀ γ k) : ℝ) : ℂ) * u.coeff k := by
  rw [laplacianBiharmonicSemigroup_def]; exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim

@[simp] theorem laplacianBiharmonicSemigroup_coeff_zero {L : Fin d → ℝ} {c₀ γ : ℝ}
    (hc₀ : 0 ≤ c₀) (hγpos : 0 < γ) (s t : ℝ) (u : PeriodicBoxSobolev L s) :
    (laplacianBiharmonicSemigroup L hc₀ hγpos s t u).coeff 0 = 0 := by
  rw [laplacianBiharmonicSemigroup_def]; split_ifs <;> simp

/-- `laplacianBiharmonicSemigroup` commutes with Fourier conjugation. -/
theorem laplacianBiharmonicSemigroup_conj {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) (s t : ℝ) (u : PeriodicBoxSobolev L s) :
    laplacianBiharmonicSemigroup L hc₀ hγpos s t (conj u) =
      conj (laplacianBiharmonicSemigroup L hc₀ hγpos s t u) := by
  ext k; simp only [laplacianBiharmonicSemigroup_def, conj_coeff, freqSq_neg, biharmonicRate_neg]
  split_ifs <;> simp only [_root_.map_mul, map_neg, Complex.conj_ofReal, map_zero]

/-- Parabolic smoothing estimate for `laplacianBiharmonicSemigroup` when `0 < t`:
`‖laplacianBiharmonicSemigroup L hc₀ hγpos s t u‖ ≤
  (γ * t)^(-1/2) * exp(-(biharmonicGap / 2) t) * ‖u‖`. -/
theorem norm_laplacianBiharmonicSemigroup_le {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) {s t : ℝ} (ht : 0 < t) (u : PeriodicBoxSobolev L s) :
    ‖laplacianBiharmonicSemigroup L hc₀ hγpos s t u‖ ≤
      (γ * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(biharmonicGap L c₀ γ / 2) * t) * ‖u‖ := by
  refine (norm_realMultiplierEnd_le (laplacianBiharmonicBound_nonneg c₀ γ hγpos L t)
    (laplacianBiharmonic_mult_bound L hc₀ hγpos t) u).trans_eq ?_
  dsimp only [laplacianBiharmonicBound]; rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- Compatibility of `laplacianBiharmonicSemigroup` on `Hˢ⁺²` with
`-biharmonicSemigroup ∘ negLaplacian` on `Hˢ` for `0 < t`. -/
theorem inclusion_laplacianBiharmonicSemigroup_eq {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) {s t : ℝ} (ht : 0 < t) (u : PeriodicBoxSobolev L (s + 2)) :
    inclusion (by linarith : s ≤ s + 2)
        (laplacianBiharmonicSemigroup L hc₀ hγpos (s + 2) t u) =
      -(biharmonicSemigroup L hc₀ hγpos.le s t (negLaplacian L s u)) := by
  ext k; rw [inclusion_coeff, laplacianBiharmonicSemigroup_coeff hc₀ hγpos ht, neg_coeff,
    biharmonicSemigroup_coeff hc₀ hγpos.le ht.le, negLaplacian_coeff]; push_cast; ring

/-- Strong continuity of `t ↦ laplacianBiharmonicSemigroup L hc₀ hγpos s t u` on `(0, ∞)`. -/
theorem continuousOn_laplacianBiharmonicSemigroup_apply (L : Fin d → ℝ) {c₀ γ : ℝ}
    (hc₀ : 0 ≤ c₀) (hγpos : 0 < γ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    ContinuousOn (fun t : ℝ ↦ laplacianBiharmonicSemigroup L hc₀ hγpos s t u) (Ioi 0) := by
  intro t₀ (ht₀ : 0 < t₀); refine ContinuousAt.continuousWithinAt ?_
  let B : ℝ := (γ * (t₀ / 2)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(biharmonicGap L c₀ γ / 2) * (t₀ / 2))
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ (2 * B) ^ 2 * (normWeight L s k * ‖u.coeff k‖) ^ 2)
    ((hasSum_sq_normWeight_mul_norm_coeff u).summable.mul_left ((2 * B) ^ 2)) (fun k ↦ ?_) ?_
  · have heq : (fun t : ℝ ↦ (laplacianBiharmonicSemigroup L hc₀ hγpos s t u).coeff k) =ᶠ[𝓝 t₀]
        fun t : ℝ ↦
          -((freqSq L k * Real.exp (-t * biharmonicRate L c₀ γ k) : ℝ) : ℂ) * u.coeff k := by
      filter_upwards [eventually_gt_nhds ht₀] with t ht
      rw [laplacianBiharmonicSemigroup_coeff hc₀ hγpos ht]
    exact Continuous.continuousAt (by fun_prop) |>.congr heq.symm
  · filter_upwards [eventually_gt_nhds (half_lt_self ht₀)] with t ht k
    rw [laplacianBiharmonicSemigroup_coeff hc₀ hγpos ((half_pos ht₀).trans ht),
      laplacianBiharmonicSemigroup_coeff hc₀ hγpos ht₀]
    have hbd (τ : ℝ) (hτ : t₀ / 2 < τ) :
        |-(freqSq L k * Real.exp (-τ * biharmonicRate L c₀ γ k))| ≤ B := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg (freqSq_nonneg L k) (Real.exp_pos _).le)]
      have hexp : Real.exp (-τ * biharmonicRate L c₀ γ k) ≤
          Real.exp (-(t₀ / 2) * biharmonicRate L c₀ γ k) :=
        Real.exp_le_exp.2 (by have := biharmonicRate_nonneg L hc₀ hγpos.le k; nlinarith)
      exact (mul_le_mul_of_nonneg_left hexp (freqSq_nonneg L k)).trans
        (freqSq_mul_exp_neg_biharmonicRate_le L hc₀ hγpos (half_pos ht₀) k)
    simp_rw [← Complex.ofReal_neg]
    exact sq_normWeight_diff_le (s := s) (hbd t ht) (hbd t₀ (half_lt_self ht₀)) (u.coeff k) k

/-- Real-valued restriction of `laplacianBiharmonicSemigroup` to `realSubmodule L s`. -/
def laplacianBiharmonicSemigroupReal (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) (s t : ℝ) : realSubmodule L s →L[ℝ] realSubmodule L s :=
  restrictRealEnd (laplacianBiharmonicSemigroup L hc₀ hγpos s t)
    (laplacianBiharmonicSemigroup_conj hc₀ hγpos s t)

@[simp] theorem coe_laplacianBiharmonicSemigroupReal (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) (s t : ℝ) (u : realSubmodule L s) :
    ((laplacianBiharmonicSemigroupReal L hc₀ hγpos s t u : realSubmodule L s) :
        PeriodicBoxSobolev L s) =
      laplacianBiharmonicSemigroup L hc₀ hγpos s t (u : PeriodicBoxSobolev L s) := by rfl

theorem laplacianBiharmonicSemigroupReal_coeff_zero {L : Fin d → ℝ} {c₀ γ : ℝ}
    (hc₀ : 0 ≤ c₀) (hγpos : 0 < γ) (s t : ℝ) (u : realSubmodule L s) :
    ((laplacianBiharmonicSemigroupReal L hc₀ hγpos s t u : realSubmodule L s) :
        PeriodicBoxSobolev L s).coeff 0 = 0 := by simp

/-- Parabolic smoothing estimate for `laplacianBiharmonicSemigroupReal` when `0 < t`. -/
theorem norm_laplacianBiharmonicSemigroupReal_le {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγpos : 0 < γ) {s t : ℝ} (ht : 0 < t) (u : realSubmodule L s) :
    ‖laplacianBiharmonicSemigroupReal L hc₀ hγpos s t u‖ ≤
      (γ * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(biharmonicGap L c₀ γ / 2) * t) * ‖u‖ :=
  norm_laplacianBiharmonicSemigroup_le hc₀ hγpos ht (u : PeriodicBoxSobolev L s)

/-- Strong continuity of `t ↦ laplacianBiharmonicSemigroupReal L hc₀ hγpos s t u` on `(0, ∞)`. -/
theorem continuousOn_laplacianBiharmonicSemigroupReal_apply (L : Fin d → ℝ) {c₀ γ : ℝ}
    (hc₀ : 0 ≤ c₀) (hγpos : 0 < γ) (s : ℝ) (u : realSubmodule L s) :
    ContinuousOn (fun t : ℝ ↦ laplacianBiharmonicSemigroupReal L hc₀ hγpos s t u) (Ioi 0) :=
  continuousOn_iff_continuous_domRestrict.2
    ((continuousOn_iff_continuous_domRestrict.1
      (continuousOn_laplacianBiharmonicSemigroup_apply L hc₀ hγpos s
        (u : PeriodicBoxSobolev L s))).subtype_mk _)

end LaplacianSmoothing

/-! ### 4. Global Smoothing Kernel Integral Bound -/

section KernelIntegral

/-- Interval integrability of `τ ↦ (γ * τ)^(-1/2) * exp(-(lam / 2) * τ)` on `0..t` (`0 ≤ t`). -/
theorem intervalIntegrable_smoothingKernel {γ lam t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ : ℝ ↦ (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ))
      volume 0 t := by
  have hr : IntervalIntegrable (fun τ : ℝ ↦ γ ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ))) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  refine (hr.mul_continuousOn
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(lam / 2) * τ)).continuousOn).congr
    fun τ hτ ↦ ?_
  rw [Set.uIoc_of_le ht] at hτ; rw [← Real.mul_rpow hγ.le hτ.1.le]

private lemma integral_smoothingKernel_le_of_le {γ lam a : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (ha0 : 0 ≤ a) (ha : a ≤ 2 / lam) :
    ∫ τ in (0 : ℝ)..a, (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ) ≤
      2 * Real.sqrt 2 / Real.sqrt (γ * lam) := by
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ γ ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ)))
      volume 0 a := (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hle_int : ∫ τ in (0 : ℝ)..a, (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ) ≤
      ∫ τ in (0 : ℝ)..a, γ ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on ha0
      (intervalIntegrable_smoothingKernel (lam := lam) hγ ha0) hint2 fun τ hτ ↦ ?_
    rw [Real.mul_rpow hγ.le hτ.1]
    exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hγ.le _) (Real.rpow_nonneg hτ.1 _))
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1))
  have heval : (∫ τ in (0 : ℝ)..a, γ ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ))) =
      2 * Real.sqrt a / Real.sqrt γ := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      show (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 by norm_num, sub_zero,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow]
    field_simp [Real.sqrt_pos.2 hγ]
  refine hle_int.trans (heval.trans_le ?_)
  calc 2 * Real.sqrt a / Real.sqrt γ
      ≤ 2 * Real.sqrt (2 / lam) / Real.sqrt γ := by gcongr
    _ = 2 * Real.sqrt 2 / Real.sqrt (γ * lam) := by
        rw [Real.sqrt_div two_pos.le, Real.sqrt_mul hγ.le]
        field_simp [Real.sqrt_pos.2 hγ, Real.sqrt_pos.2 hlam]

private lemma integral_smoothingKernel_tail_le {γ lam t : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (ht : 2 / lam ≤ t) :
    ∫ τ in (2 / lam)..t, (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ) ≤
      Real.sqrt 2 / Real.sqrt (γ * lam) := by
  have hc : 0 < 2 / lam := div_pos two_pos hlam
  have hint1 : IntervalIntegrable
      (fun τ : ℝ ↦ (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ)) volume (2 / lam) t :=
    (intervalIntegrable_smoothingKernel hγ (hc.le.trans ht)).mono_set
      (by rw [Set.uIcc_of_le ht, Set.uIcc_of_le (hc.le.trans ht)]
          exact Set.Icc_subset_Icc_left hc.le)
  have hint2 : IntervalIntegrable
      (fun τ : ℝ ↦ (γ * (2 / lam)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ))
      volume (2 / lam) t :=
    ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(lam / 2) * τ)).intervalIntegrable
      _ _).const_mul _
  have hle_int : ∫ τ in (2 / lam)..t,
        (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ) ≤
      ∫ τ in (2 / lam)..t, (γ * (2 / lam)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ) :=
    intervalIntegral.integral_mono_on ht hint1 hint2 fun τ hτ ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (mul_pos hγ hc) (mul_le_mul_of_nonneg_left hτ.1 hγ.le)
        (by norm_num)) (Real.exp_pos _).le
  have hexp_int : (∫ τ in (2 / lam)..t, Real.exp (-(lam / 2) * τ)) ≤ 2 / lam := by
    have hch := intervalIntegral.integral_comp_mul_left (f := Real.exp) (a := 2 / lam) (b := t)
      (show -(lam / 2) ≠ 0 by linarith)
    simp only [smul_eq_mul, integral_exp] at hch
    rw [hch, show -(lam / 2) * (2 / lam) = -1 by field_simp [hlam.ne']]
    have hexp1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have hexpt : 0 < Real.exp (-(lam / 2) * t) := Real.exp_pos _
    calc (-(lam / 2))⁻¹ * (Real.exp (-(lam / 2) * t) - Real.exp (-1))
        = (2 / lam) * (Real.exp (-1) - Real.exp (-(lam / 2) * t)) := by
            field_simp [hlam.ne']; ring
      _ ≤ (2 / lam) * 1 := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = 2 / lam := mul_one _
  rw [intervalIntegral.integral_const_mul] at hle_int
  refine hle_int.trans ((mul_le_mul_of_nonneg_left hexp_int
    (Real.rpow_nonneg (mul_pos hγ hc).le _)).trans_eq ?_)
  rw [Real.rpow_neg (mul_pos hγ hc).le, ← Real.sqrt_eq_rpow,
    show γ * (2 / lam) = 2 * γ / lam by ring, Real.sqrt_div (by positivity),
    Real.sqrt_mul two_pos.le, Real.sqrt_mul hγ.le]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have hsl : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  field_simp [(Real.sqrt_pos.2 two_pos).ne', (Real.sqrt_pos.2 hγ).ne',
    (Real.sqrt_pos.2 hlam).ne']
  nlinarith [hs2, hsl]

/-- Global time-uniform integral bound for the parabolic smoothing kernel:
`∫ τ in 0..t, (γ * τ)^(-1/2) * exp(-(lam / 2) * τ) ≤ 3 √2 / √(γ lam)` for all `t ≥ 0`. -/
theorem integral_smoothingKernel_le {γ lam t : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ) ≤
      3 * Real.sqrt 2 / Real.sqrt (γ * lam) := by
  rcases le_total t (2 / lam) with hle | hgt
  · exact (integral_smoothingKernel_le_of_le hγ hlam ht hle).trans (by gcongr; norm_num)
  · have hc : 0 ≤ 2 / lam := div_nonneg zero_le_two hlam.le
    have hint_a := intervalIntegrable_smoothingKernel (lam := lam) hγ hc
    have hint_b : IntervalIntegrable
        (fun τ : ℝ ↦ (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ)) volume (2 / lam) t :=
      (intervalIntegrable_smoothingKernel hγ ht).mono_set
        (by rw [Set.uIcc_of_le hgt, Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc_left hc)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_a hint_b]
    calc (∫ τ in (0 : ℝ)..(2 / lam), (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ)) +
          ∫ τ in (2 / lam)..t, (γ * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam / 2) * τ)
        ≤ 2 * Real.sqrt 2 / Real.sqrt (γ * lam) + Real.sqrt 2 / Real.sqrt (γ * lam) :=
          add_le_add (integral_smoothingKernel_le_of_le hγ hlam hc le_rfl)
            (integral_smoothingKernel_tail_le hγ hlam hgt)
      _ = 3 * Real.sqrt 2 / Real.sqrt (γ * lam) := by ring

end KernelIntegral

/-! ### 5. Time Differentiation in Sobolev Spaces -/

section Differentiation

variable {d : ℕ}

private lemma biharmonicRate_le_max_mul_sobolevWeight (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (k : Fin d → ℤ) : biharmonicRate L c₀ γ k ≤ max c₀ γ * sobolevWeight L 4 k := by
  have hq : 0 ≤ freqSq L k := freqSq_nonneg L k
  have hm : 0 ≤ max c₀ γ := le_max_of_le_left hc₀
  rw [biharmonicRate_def, sobolevWeight_def, show (4 : ℝ) / 2 = (2 : ℕ) by norm_num,
    Real.rpow_natCast]
  exact (show c₀ * freqSq L k + γ * freqSq L k ^ 2 ≤ max c₀ γ * (freqSq L k + freqSq L k ^ 2) by
    nlinarith [le_max_left c₀ γ, le_max_right c₀ γ]).trans
    (mul_le_mul_of_nonneg_left (by nlinarith) hm)

/-- Time differentiability of `τ ↦ biharmonicSemigroup L hc₀ hγ (r + 4) τ u` in `H^r`
for `0 < t`. -/
theorem hasDerivAt_inclusion_biharmonicSemigroup {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {r t : ℝ} (ht : 0 < t) (u : PeriodicBoxSobolev L (r + 4)) :
    HasDerivAt
      (fun τ : ℝ ↦
        inclusion (by linarith : r ≤ r + 4) (biharmonicSemigroup L hc₀ hγ (r + 4) τ u))
      (-(c₀ : ℂ) • inclusion (by linarith : r ≤ r + 2)
        (negLaplacian L (r + 2)
          (inclusion (by linarith : r + 2 + 2 ≤ r + 4)
            (biharmonicSemigroup L hc₀ hγ (r + 4) t u))) -
        (γ : ℂ) • negLaplacian L r
          (negLaplacian L (r + 2)
            (inclusion (by linarith : r + 2 + 2 ≤ r + 4)
              (biharmonicSemigroup L hc₀ hγ (r + 4) t u)))) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set v := biharmonicSemigroup L hc₀ hγ (r + 4) t u; let M : ℝ := max c₀ γ
  have hM : 0 ≤ M := le_max_of_le_left hc₀
  have hcoeff_rhs (k : Fin d → ℤ) :
      (-(c₀ : ℂ) • inclusion (by linarith : r ≤ r + 2)
          (negLaplacian L (r + 2) (inclusion (by linarith : r + 2 + 2 ≤ r + 4) v)) -
        (γ : ℂ) • negLaplacian L r
          (negLaplacian L (r + 2) (inclusion (by linarith : r + 2 + 2 ≤ r + 4) v))).coeff k =
        (-(biharmonicRate L c₀ γ k : ℝ) : ℂ) * v.coeff k := by
    simp only [sub_coeff, smul_coeff, inclusion_coeff, negLaplacian_coeff, biharmonicRate_def]
    push_cast; ring
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ (2 * M) ^ 2 * (normWeight L (r + 4) k * ‖u.coeff k‖) ^ 2)
    ((hasSum_sq_normWeight_mul_norm_coeff u).summable.mul_left ((2 * M) ^ 2)) (fun k ↦ ?_) ?_
  · have heq : (fun τ : ℝ ↦ (inclusion (by linarith : r ≤ r + 4)
        (biharmonicSemigroup L hc₀ hγ (r + 4) τ u)).coeff k) =ᶠ[𝓝 t]
        fun τ : ℝ ↦ (Real.exp (τ * -biharmonicRate L c₀ γ k) : ℂ) * u.coeff k := by
      filter_upwards [eventually_gt_nhds ht] with τ hτ
      rw [inclusion_coeff, biharmonicSemigroup_coeff hc₀ hγ hτ.le, neg_mul, mul_neg]
    have hder := (hasDerivAt_ofReal_exp_mul (-biharmonicRate L c₀ γ k) t
      (u.coeff k)).congr_of_eventuallyEq heq
    have hrhs : ((-(biharmonicRate L c₀ γ k) : ℝ) : ℂ) *
        (Real.exp (t * -biharmonicRate L c₀ γ k) : ℂ) * u.coeff k =
        (-(biharmonicRate L c₀ γ k : ℝ) : ℂ) * v.coeff k := by
      simp only [v, biharmonicSemigroup_coeff hc₀ hγ ht.le, mul_neg, neg_mul,
        Complex.ofReal_neg, _root_.mul_assoc]
    rw [hcoeff_rhs k, ← hrhs]
    exact (hasDerivAt_iff_tendsto_slope_zero.1 hder).congr fun h ↦ by
      simp only [real_smul_coeff, sub_coeff, inclusion_coeff]; rfl
  · have hopen : {h : ℝ | -t < h} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_const continuous_id).mem_nhds (by linarith : -t < 0)
    have hmem : {h : ℝ | h ≠ 0 ∧ 0 ≤ t + h} ∈ 𝓝[≠] (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with h h1 h2
      exact ⟨h1, by linarith⟩
    filter_upwards [hmem] with h ⟨hh, hth⟩ k
    rw [real_smul_coeff, sub_coeff, inclusion_coeff, inclusion_coeff,
      biharmonicSemigroup_coeff hc₀ hγ hth, biharmonicSemigroup_coeff hc₀ hγ ht.le, hcoeff_rhs k,
      biharmonicSemigroup_coeff hc₀ hγ ht.le]
    have hrate_nn := biharmonicRate_nonneg L hc₀ hγ k
    have hbd : ∀ τ ∈ Set.uIcc t (t + h),
        |-biharmonicRate L c₀ γ k * Real.exp (τ * -biharmonicRate L c₀ γ k)| ≤
          biharmonicRate L c₀ γ k := fun τ hτ ↦ by
      have hτ0 : 0 ≤ τ := by rcases Set.mem_uIcc.1 hτ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      rw [abs_mul, abs_neg, abs_of_nonneg hrate_nn, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right hrate_nn (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonneg_of_nonpos hτ0 (neg_nonpos.2 hrate_nn)))
    have hsq := sq_normWeight_slope_exp_le (L := L) (s := r) hh hbd
      (hbd t Set.left_mem_uIcc) (u.coeff k) k
    have hrewrite : ((h⁻¹ : ℝ) : ℂ) *
        ((Real.exp (-(t + h) * biharmonicRate L c₀ γ k) : ℂ) * u.coeff k -
          (Real.exp (-t * biharmonicRate L c₀ γ k) : ℂ) * u.coeff k) -
        (-(biharmonicRate L c₀ γ k : ℝ) : ℂ) *
          ((Real.exp (-t * biharmonicRate L c₀ γ k) : ℂ) * u.coeff k) =
        (h : ℂ)⁻¹ * ((Real.exp ((t + h) * -biharmonicRate L c₀ γ k) : ℂ) * u.coeff k -
          (Real.exp (t * -biharmonicRate L c₀ γ k) : ℂ) * u.coeff k) -
        ((-(biharmonicRate L c₀ γ k) : ℝ) : ℂ) *
          (Real.exp (t * -biharmonicRate L c₀ γ k) : ℂ) * u.coeff k := by
      simp only [neg_mul, mul_neg]; push_cast; ring
    have hw4 : normWeight L r k * biharmonicRate L c₀ γ k ≤ M * normWeight L (r + 4) k := by
      have hsub : normWeight L (r + 4) k = normWeight L r k * sobolevWeight L 4 k := by
        rw [normWeight_def, normWeight_def, _root_.mul_assoc, ← sobolevWeight_add]
      rw [hsub, _root_.mul_left_comm]
      exact mul_le_mul_of_nonneg_left (biharmonicRate_le_max_mul_sobolevWeight L hc₀ k)
        (normWeight_nonneg L r k)
    rw [hrewrite]; refine hsq.trans ?_
    have hbase : 2 * biharmonicRate L c₀ γ k * (normWeight L r k * ‖u.coeff k‖) ≤
        2 * M * (normWeight L (r + 4) k * ‖u.coeff k‖) := by
      calc 2 * biharmonicRate L c₀ γ k * (normWeight L r k * ‖u.coeff k‖)
          = 2 * ((normWeight L r k * biharmonicRate L c₀ γ k) * ‖u.coeff k‖) := by ring
        _ ≤ 2 * ((M * normWeight L (r + 4) k) * ‖u.coeff k‖) := by gcongr
        _ = 2 * M * (normWeight L (r + 4) k * ‖u.coeff k‖) := by ring
    exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hrate_nn)
      (mul_nonneg (normWeight_nonneg L r k) (norm_nonneg _))) hbase 2).trans_eq (by ring)

private def biharmonicGenCLM (L : Fin d → ℝ) (c₀ γ r : ℝ) :
    PeriodicBoxSobolev L (r + 4) →L[ℂ] PeriodicBoxSobolev L r :=
  -(c₀ : ℂ) • ((inclusion (by linarith : r ≤ r + 2)).comp
      ((negLaplacian L (r + 2)).comp (inclusion (by linarith : r + 2 + 2 ≤ r + 4)))) -
    (γ : ℂ) • ((negLaplacian L r).comp
      ((negLaplacian L (r + 2)).comp (inclusion (by linarith : r + 2 + 2 ≤ r + 4))))

private lemma continuous_biharmonicSemigroup_uncurry (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) (s : ℝ) :
    Continuous fun p : ℝ × PeriodicBoxSobolev L s ↦ biharmonicSemigroup L hc₀ hγ s p.1 p.2 := by
  rw [Metric.continuous_iff]; intro ⟨τ₀, u₀⟩ ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1
    (continuous_biharmonicSemigroup_apply L hc₀ hγ s u₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun ⟨τ, u⟩ h ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 : dist (biharmonicSemigroup L hc₀ hγ s τ u)
      (biharmonicSemigroup L hc₀ hγ s τ u₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    exact (norm_biharmonicSemigroup_le hc₀ hγ s τ (u - u₀)).trans_lt
      (by simpa only [dist_eq_norm] using h.2.trans_le (min_le_right _ _))
  exact (dist_triangle _ (biharmonicSemigroup L hc₀ hγ s τ u₀) _).trans_lt
    (by linarith [hcont (h.1.trans_le (min_le_left _ _))])

private lemma continuousOn_biharmonicSemigroup_sub (L : Fin d → ℝ) {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {r : ℝ} {h : ℝ → PeriodicBoxSobolev L (r + 4)}
    (hh : ContinuousOn h (Ici 0)) (ξ : ℝ) {S : Set ℝ} (hS : S ⊆ Ici 0) :
    ContinuousOn (fun s ↦ biharmonicSemigroup L hc₀ hγ (r + 4) (ξ - s) (h s)) S :=
  (continuous_biharmonicSemigroup_uncurry L hc₀ hγ (r + 4)).comp_continuousOn
    ((continuousOn_const.sub continuousOn_id).prodMk (hh.mono hS))

private lemma intervalIntegrable_inclusion_biharmonic {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {r : ℝ} {h : ℝ → PeriodicBoxSobolev L (r + 4)}
    (hh : ContinuousOn h (Ici 0)) (ξ : ℝ) {a b : ℝ} (ha : a ∈ Icc 0 ξ) (hb : b ∈ Icc 0 ξ) :
    IntervalIntegrable (fun s ↦ inclusion (by linarith : r ≤ r + 4)
      (biharmonicSemigroup L hc₀ hγ (r + 4) (ξ - s) (h s))) volume a b :=
  ((inclusion (by linarith : r ≤ r + 4)).continuous.comp_continuousOn
    (continuousOn_biharmonicSemigroup_sub L hc₀ hγ hh ξ
      fun _ hs ↦ (Set.uIcc_subset_Icc ha hb hs).1)).intervalIntegrable

private lemma norm_biharmonicSemigroup_sub_le {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {r σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (w : PeriodicBoxSobolev L (r + 4)) :
    ‖inclusion (by linarith : r ≤ r + 4)
        (biharmonicSemigroup L hc₀ hγ (r + 4) σ₁ w -
          biharmonicSemigroup L hc₀ hγ (r + 4) σ₂ w)‖ ≤
      ‖biharmonicGenCLM L c₀ γ r‖ * ‖w‖ * |σ₁ - σ₂| := by
  let φ : ℝ → PeriodicBoxSobolev L r := fun ξ ↦
    inclusion (by linarith : r ≤ r + 4) (biharmonicSemigroup L hc₀ hγ (r + 4) ξ w)
  have hder : ∀ ξ ∈ Set.uIcc σ₁ σ₂,
      HasDerivWithinAt φ (biharmonicGenCLM L c₀ γ r (biharmonicSemigroup L hc₀ hγ (r + 4) ξ w))
        (Set.uIcc σ₁ σ₂) ξ := fun ξ hξ ↦
    (hasDerivAt_inclusion_biharmonicSemigroup hc₀ hγ
      (by rcases Set.mem_uIcc.1 hξ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith) w).hasDerivWithinAt
  have hbd : ∀ ξ ∈ Set.uIcc σ₁ σ₂,
      ‖biharmonicGenCLM L c₀ γ r (biharmonicSemigroup L hc₀ hγ (r + 4) ξ w)‖ ≤
        ‖biharmonicGenCLM L c₀ γ r‖ * ‖w‖ := fun ξ _ ↦
    (biharmonicGenCLM L c₀ γ r).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_left (norm_biharmonicSemigroup_le hc₀ hγ (r + 4) ξ w) (norm_nonneg _))
  simpa only [φ, map_sub, Real.norm_eq_abs] using
    (convex_uIcc σ₁ σ₂).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
      Set.right_mem_uIcc Set.left_mem_uIcc

private lemma tendsto_boundary_avg_biharmonic {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀)
    (hγ : 0 ≤ γ) {r : ℝ} {h : ℝ → PeriodicBoxSobolev L (r + 4)} (hh : ContinuousOn h (Ici 0))
    {t : ℝ} (ht : 0 < t) {l : Filter ℝ} {a b c : ℝ → ℝ}
    (hab : ∀ᶠ τ in l, a τ < b τ ∧ ∀ s ∈ Icc (a τ) (b τ), 0 ≤ s ∧ 0 ≤ c τ - s)
    (ha : Tendsto a l (𝓝 t)) (hb : Tendsto b l (𝓝 t)) (hc : Tendsto c l (𝓝 t)) :
    Tendsto (fun τ ↦ (b τ - a τ)⁻¹ • ∫ s in a τ..b τ,
      inclusion (by linarith : r ≤ r + 4)
        (biharmonicSemigroup L hc₀ hγ (r + 4) (c τ - s) (h s))) l
      (𝓝 (inclusion (by linarith : r ≤ r + 4) (h t))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let ι4 := inclusion (L := L) (by linarith : r ≤ r + 4)
  obtain ⟨δ₁, hδ₁, hh_bd⟩ := Metric.continuousAt_iff.1
    ((hh t ht.le).continuousAt (Ici_mem_nhds ht)) (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hT_bd⟩ := Metric.continuousAt_iff.1
    (continuous_biharmonicSemigroup_apply L hc₀ hγ (r + 4) (h t)).continuousAt (ε / 4)
    (by positivity)
  filter_upwards [hab, ha (Metric.ball_mem_nhds t hδ₁), hb (Metric.ball_mem_nhds t hδ₁),
    hc (Metric.ball_mem_nhds t (half_pos hδ₂)), ha (Metric.ball_mem_nhds t (half_pos hδ₂)),
    hb (Metric.ball_mem_nhds t (half_pos hδ₂))] with τ ⟨hlt, hs_nn⟩ ha1 hb1 hc2 ha2 hb2
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at ha1 hb1 hc2 ha2 hb2
  have hpos : 0 < b τ - a τ := sub_pos.2 hlt
  have hconst : ι4 (h t) = (b τ - a τ)⁻¹ • ∫ _s in a τ..b τ, ι4 (h t) := by
    rw [intervalIntegral.integral_const, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hint : IntervalIntegrable (fun s ↦ ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (c τ - s) (h s)))
      volume (a τ) (b τ) :=
    (ι4.continuous.comp_continuousOn (continuousOn_biharmonicSemigroup_sub L hc₀ hγ hh (c τ)
      fun s hs ↦ (hs_nn s (Set.uIcc_of_le hlt.le ▸ hs)).1)).intervalIntegrable
  rw [dist_eq_norm, hconst, ← smul_sub,
    ← intervalIntegral.integral_sub hint intervalIntegrable_const, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have hnorm : ‖∫ s in a τ..b τ,
      (ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (c τ - s) (h s)) - ι4 (h t))‖ ≤
      (ε / 2) * |b τ - a τ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le hlt.le] at hs
    have hst1 : dist s t < δ₁ :=
      Real.dist_eq s t ▸ abs_lt.2 ⟨by linarith [abs_lt.1 ha1, hs.1], by linarith [abs_lt.1 hb1,
        hs.2]⟩
    have hcs2 : dist (c τ - s) 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.2 ⟨by linarith [abs_lt.1 hc2, abs_lt.1 hb2, hs.2],
        by linarith [abs_lt.1 hc2, abs_lt.1 ha2, hs.1]⟩
    have hp1 : ‖ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (c τ - s) (h s - h t))‖ ≤ ε / 4 :=
      (norm_inclusion_le _ _).trans ((norm_biharmonicSemigroup_le hc₀ hγ (r + 4) (c τ - s)
        (h s - h t)).trans (by rw [← dist_eq_norm]; exact (hh_bd hst1).le))
    have hp2 : ‖ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (c τ - s) (h t) - h t)‖ ≤ ε / 4 :=
      (norm_inclusion_le _ _).trans
        (by simpa only [biharmonicSemigroup_zero, dist_eq_norm] using (hT_bd hcs2).le)
    rw [show ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (c τ - s) (h s)) - ι4 (h t) =
        ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (c τ - s) (h s - h t)) +
          ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (c τ - s) (h t) - h t) by
      simp only [map_sub]; abel]
    exact (norm_add_le _ _).trans (by linarith)
  calc (b τ - a τ)⁻¹ * ‖∫ s in a τ..b τ, _‖
      ≤ (b τ - a τ)⁻¹ * ((ε / 2) * |b τ - a τ|) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ε / 2 := by rw [abs_of_nonneg hpos.le]; field_simp [hpos.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_duhamel_bulk {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    {r : ℝ} {h : ℝ → PeriodicBoxSobolev L (r + 4)} (hh : ContinuousOn h (Ici 0))
    {t : ℝ} (ht : 0 < t) {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ 𝓝[≠] t) :
    Tendsto (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..t, (Ioc 0 (min τ t)).indicator
        (fun s ↦ (τ - t)⁻¹ • (inclusion (by linarith : r ≤ r + 4)
          (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s) -
            biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)))) s)
      l (𝓝 (∫ s in (0 : ℝ)..t, biharmonicGenCLM L c₀ γ r
        (biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)))) := by
  let ι4 := inclusion (L := L) (by linarith : r ≤ r + 4); let G := biharmonicGenCLM L c₀ γ r
  have hmeas : ∀ τ : ℝ, AEStronglyMeasurable ((Ioc 0 (min τ t)).indicator
      (fun s ↦ (τ - t)⁻¹ • (ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s) -
        biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s))))) (volume.restrict (Ioc 0 t)) := by
    intro τ
    have hsub : ContinuousOn (fun s ↦ ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s) -
        biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s))) (Ioc 0 t) := by
      simp_rw [map_sub]
      exact (ι4.continuous.comp_continuousOn
        (continuousOn_biharmonicSemigroup_sub L hc₀ hγ hh τ fun _ (hs : _ ∈ Ioc 0 t) ↦ hs.1.le)).sub
        (ι4.continuous.comp_continuousOn
          (continuousOn_biharmonicSemigroup_sub L hc₀ hγ hh t fun _ (hs : _ ∈ Ioc 0 t) ↦ hs.1.le))
    exact ((hsub.aestronglyMeasurable measurableSet_Ioc).const_smul _).indicator measurableSet_Ioc
  have hbd_int : Integrable (fun s ↦ ‖G‖ * ‖h s‖) (volume.restrict (Ioc 0 t)) :=
    ((continuousOn_const.mul (hh.mono Icc_subset_Ici_self).norm).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le ht.le]; simp_rw [intervalIntegral.integral_of_le ht.le]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖G‖ * ‖h s‖)
    (Eventually.of_forall hmeas) ?_ hbd_int ?_
  · filter_upwards [hl self_mem_nhdsWithin] with τ (hτt : τ ≠ t)
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    have hae : ∀ᵐ s : ℝ ∂volume, s ≠ min τ t :=
      ae_iff.2 (by rw [show {s : ℝ | ¬ s ≠ min τ t} = {min τ t} by ext; simp, measure_singleton])
    filter_upwards [hae] with s hsm hs
    by_cases hs_mem : s ∈ Ioc 0 (min τ t)
    · have hlt_m : s < min τ t := lt_of_le_of_ne hs_mem.2 hsm
      have hmv := norm_biharmonicSemigroup_sub_le hc₀ hγ
        (sub_pos.2 (hlt_m.trans_le (min_le_left _ _)))
        (sub_pos.2 (hlt_m.trans_le (min_le_right _ _))) (h s)
      rw [show (τ - s) - (t - s) = τ - t by ring] at hmv
      rw [Set.indicator_of_mem hs_mem, norm_smul, norm_inv, Real.norm_eq_abs]
      calc |τ - t|⁻¹ * ‖ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s) -
              biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s))‖
          ≤ |τ - t|⁻¹ * (‖G‖ * ‖h s‖ * |τ - t|) := mul_le_mul_of_nonneg_left hmv (by positivity)
        _ = ‖G‖ * ‖h s‖ := by field_simp [abs_ne_zero.mpr (sub_ne_zero.2 hτt)]
    · rw [Set.indicator_of_notMem hs_mem, norm_zero]
      exact mul_nonneg (norm_nonneg G) (norm_nonneg (h s))
  · refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    have hae : ∀ᵐ s : ℝ ∂volume, s ≠ t :=
      ae_iff.2 (by rw [show {s : ℝ | ¬ s ≠ t} = {t} by ext; simp, measure_singleton])
    filter_upwards [hae] with s hst_ne hs
    have hst : s < t := lt_of_le_of_ne hs.2 hst_ne
    have hder := (hasDerivAt_inclusion_biharmonicSemigroup hc₀ hγ (sub_pos.2 hst)
      (h s)).tendsto_slope_zero
    have hsub_lim : Tendsto (fun τ : ℝ ↦ τ - t) l (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)).mono_left
          (hl.trans nhdsWithin_le_nhds))
        ((Eventually.mono self_mem_nhdsWithin fun τ (hτ : τ ≠ t) ↦
          sub_ne_zero.2 hτ).filter_mono hl)
    have hmin_lim : Tendsto (fun τ : ℝ ↦ min τ t) l (𝓝 t) :=
      ((continuous_id.min continuous_const).tendsto' t t (min_self t)).mono_left
        (hl.trans nhdsWithin_le_nhds)
    refine (hder.comp hsub_lim).congr' ?_
    filter_upwards [hmin_lim (eventually_gt_nhds hst)] with τ hlt_m
    have hmem : s ∈ Ioc 0 (min τ t) := ⟨hs.1, hlt_m.le⟩
    simp only [Function.comp_def, Set.indicator_of_mem hmem, map_sub]
    rw [show t - s + (τ - t) = τ - s by ring]

private lemma duhamel_bulk_eq {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    {r : ℝ} (h : ℝ → PeriodicBoxSobolev L (r + 4)) (τ t m : ℝ) (hm0 : 0 ≤ m) (hmt : m ≤ t)
    (hint1 : IntervalIntegrable (fun s ↦ inclusion (by linarith : r ≤ r + 4)
      (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s))) volume 0 m)
    (hint2 : IntervalIntegrable (fun s ↦ inclusion (by linarith : r ≤ r + 4)
      (biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s))) volume 0 m) :
    (∫ s in (0 : ℝ)..t, (Ioc 0 m).indicator
      (fun s ↦ (τ - t)⁻¹ • (inclusion (by linarith : r ≤ r + 4)
        (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s) -
          biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)))) s) =
      (τ - t)⁻¹ • ((∫ s in (0 : ℝ)..m, inclusion (by linarith : r ≤ r + 4)
        (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s))) -
        ∫ s in (0 : ℝ)..m, inclusion (by linarith : r ≤ r + 4)
          (biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s))) := by
  rw [show (fun s ↦ (τ - t)⁻¹ • (inclusion (by linarith : r ≤ r + 4)
      (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s) -
        biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)))) =
      fun s ↦ (τ - t)⁻¹ • inclusion (by linarith : r ≤ r + 4)
        (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s)) -
        (τ - t)⁻¹ • inclusion (by linarith : r ≤ r + 4)
          (biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)) by
    funext s; rw [map_sub, smul_sub]]
  rw [intervalIntegral.integral_of_le (hm0.trans hmt),
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.2 (Ioc_subset_Ioc_right hmt), ← intervalIntegral.integral_of_le hm0,
    intervalIntegral.integral_sub
      (show IntervalIntegrable (fun s ↦ (τ - t)⁻¹ • inclusion (by linarith : r ≤ r + 4)
        (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s))) volume 0 m from
        hint1.smul (τ - t)⁻¹)
      (show IntervalIntegrable (fun s ↦ (τ - t)⁻¹ • inclusion (by linarith : r ≤ r + 4)
        (biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s))) volume 0 m from
        hint2.smul (τ - t)⁻¹),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, ← smul_sub]

/-- Time differentiation of the biharmonic Duhamel integral for continuous forcing `h` in
`H^{r + 4}` at any `t > 0`. -/
theorem hasDerivAt_duhamel_biharmonic {L : Fin d → ℝ} {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 0 ≤ γ)
    {r : ℝ} {h : ℝ → PeriodicBoxSobolev L (r + 4)} (hh : ContinuousOn h (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ,
        inclusion (by linarith : r ≤ r + 4)
          (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s)))
      (inclusion (by linarith : r ≤ r + 4) (h t) -
        (c₀ : ℂ) • inclusion (by linarith : r ≤ r + 2)
          (negLaplacian L (r + 2)
            (inclusion (by linarith : r + 2 + 2 ≤ r + 4)
              (∫ s in (0 : ℝ)..t, biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)))) -
        (γ : ℂ) • negLaplacian L r
          (negLaplacian L (r + 2)
            (inclusion (by linarith : r + 2 + 2 ≤ r + 4)
              (∫ s in (0 : ℝ)..t, biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s))))) t := by
  let ι4 := inclusion (L := L) (by linarith : r ≤ r + 4); let G := biharmonicGenCLM L c₀ γ r
  let I : ℝ → PeriodicBoxSobolev L r := fun τ ↦
    ∫ s in (0 : ℝ)..τ, ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s))
  let J : PeriodicBoxSobolev L (r + 4) :=
    ∫ s in (0 : ℝ)..t, biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)
  have hint_J : IntervalIntegrable
      (fun s ↦ biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)) volume 0 t :=
    (continuousOn_biharmonicSemigroup_sub L hc₀ hγ hh t
      fun _ hs ↦ (Set.uIcc_subset_Icc ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ hs).1).intervalIntegrable
  have hAJ : G J = ∫ s in (0 : ℝ)..t, G (biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)) :=
    (G.intervalIntegral_comp_comm hint_J).symm
  have hrhs : inclusion (by linarith : r ≤ r + 4) (h t) -
      (c₀ : ℂ) • inclusion (by linarith : r ≤ r + 2)
        (negLaplacian L (r + 2) (inclusion (by linarith : r + 2 + 2 ≤ r + 4) J)) -
      (γ : ℂ) • negLaplacian L r
        (negLaplacian L (r + 2) (inclusion (by linarith : r + 2 + 2 ≤ r + 4) J)) =
      ι4 (h t) + G J := by
    ext k
    simp only [ι4, G, biharmonicGenCLM, sub_coeff, smul_coeff, inclusion_coeff, negLaplacian_coeff,
      FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      Pi.sub_apply, Pi.smul_apply, Function.comp_apply, add_coeff]
    ring
  rw [hasDerivAt_iff_tendsto_slope_left_right, hrhs, funext (slope_def_module I t)]
  refine ⟨?_, ?_⟩
  · have hbulk := tendsto_duhamel_bulk hc₀ hγ hh ht (nhdsLT_le_nhdsNE t)
    rw [← hAJ] at hbulk
    have hbnd : Tendsto (fun τ : ℝ ↦ (t - τ)⁻¹ • ∫ s in τ..t,
        ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s))) (𝓝[<] t) (𝓝 (ι4 (h t))) := by
      refine tendsto_boundary_avg_biharmonic hc₀ hγ hh ht (a := fun τ ↦ τ) (b := fun _ ↦ t)
        (c := fun _ ↦ t) ?_ continuous_id.continuousWithinAt tendsto_const_nhds tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (eventually_gt_nhds (half_lt_self ht))] with τ (hτt : τ < t) (hτ0 : t / 2 < τ)
      exact ⟨hτt, fun s hs ↦ ⟨by linarith [hs.1], sub_nonneg.2 hs.2⟩⟩
    have heq : (fun τ : ℝ ↦ (τ - t)⁻¹ • (I τ - I t)) =ᶠ[𝓝[<] t]
        fun τ : ℝ ↦ (∫ s in (0 : ℝ)..t, (Ioc 0 (min τ t)).indicator
          (fun s ↦ (τ - t)⁻¹ • (ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s) -
            biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)))) s) +
          (t - τ)⁻¹ • ∫ s in τ..t, ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (eventually_gt_nhds (half_lt_self ht))] with τ (hτt : τ < t) (hτ0 : t / 2 < τ)
      have hτ_pos : 0 < τ := (half_pos ht).trans hτ0
      have hint1 := intervalIntegrable_inclusion_biharmonic hc₀ hγ hh τ ⟨le_rfl, hτ_pos.le⟩
        ⟨hτ_pos.le, le_rfl⟩
      have hint2 := intervalIntegrable_inclusion_biharmonic hc₀ hγ hh t ⟨le_rfl, ht.le⟩
        ⟨hτ_pos.le, hτt.le⟩
      have hint3 := intervalIntegrable_inclusion_biharmonic hc₀ hγ hh t ⟨hτ_pos.le, hτt.le⟩
        ⟨ht.le, le_rfl⟩
      rw [min_eq_left hτt.le, duhamel_bulk_eq hc₀ hγ h τ t τ hτ_pos.le hτt.le hint1 hint2]
      dsimp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint2 hint3, sub_add_eq_sub_sub,
        smul_sub, sub_eq_add_neg ((τ - t)⁻¹ • _), ← neg_smul,
        show -(τ - t)⁻¹ = (t - τ)⁻¹ by rw [← inv_neg]; congr 1; ring]
    rw [add_comm (ι4 (h t)) (G J)]
    exact (hbulk.add hbnd).congr' heq.symm
  · have hbulk := tendsto_duhamel_bulk hc₀ hγ hh ht (nhdsGT_le_nhdsNE t)
    rw [← hAJ] at hbulk
    have hbnd : Tendsto (fun τ : ℝ ↦ (τ - t)⁻¹ • ∫ s in t..τ,
        ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s))) (𝓝[>] t) (𝓝 (ι4 (h t))) := by
      refine tendsto_boundary_avg_biharmonic hc₀ hγ hh ht (a := fun _ ↦ t) (b := fun τ ↦ τ)
        (c := fun τ ↦ τ) ?_ tendsto_const_nhds continuous_id.continuousWithinAt
        continuous_id.continuousWithinAt
      filter_upwards [self_mem_nhdsWithin] with τ (htτ : t < τ)
      exact ⟨htτ, fun s hs ↦ ⟨ht.le.trans hs.1, sub_nonneg.2 hs.2⟩⟩
    have heq : (fun τ : ℝ ↦ (τ - t)⁻¹ • (I τ - I t)) =ᶠ[𝓝[>] t]
        fun τ : ℝ ↦ (∫ s in (0 : ℝ)..t, (Ioc 0 (min τ t)).indicator
          (fun s ↦ (τ - t)⁻¹ • (ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s) -
            biharmonicSemigroup L hc₀ hγ (r + 4) (t - s) (h s)))) s) +
          (τ - t)⁻¹ • ∫ s in t..τ, ι4 (biharmonicSemigroup L hc₀ hγ (r + 4) (τ - s) (h s)) := by
      filter_upwards [self_mem_nhdsWithin] with τ (htτ : t < τ)
      have hτ_pos : 0 < τ := ht.trans htτ
      have hint1 := intervalIntegrable_inclusion_biharmonic hc₀ hγ hh τ ⟨le_rfl, hτ_pos.le⟩
        ⟨ht.le, htτ.le⟩
      have hint2 := intervalIntegrable_inclusion_biharmonic hc₀ hγ hh τ ⟨ht.le, htτ.le⟩
        ⟨hτ_pos.le, le_rfl⟩
      rw [min_eq_right htτ.le,
        duhamel_bulk_eq hc₀ hγ h τ t t ht.le le_rfl hint1
          (intervalIntegrable_inclusion_biharmonic hc₀ hγ hh t ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩)]
      dsimp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_right_comm,
        smul_add]
    rw [add_comm (ι4 (h t)) (G J)]
    exact (hbulk.add hbnd).congr' heq.symm

end Differentiation

end PeriodicBox
