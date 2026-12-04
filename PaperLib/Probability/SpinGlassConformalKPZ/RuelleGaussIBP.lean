module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleProdTree

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Gaussian Integration by Parts for Ruelle Trees and Truncated Covariance Inequalities

Proves Gaussian integration by parts `ruelleGauss_ibp_logWeightedSumExp` and its `N`-spin
product version `ruelleGauss_pi_ibp_logWeightedSumExp` for `ruelleGaussMeasure k B`, together
with the truncated mixed $p$-spin identity `pSpinCovSeries_sub_deriv_add_theta_eq_zero` and
non-convex negative-part lower bound `neg_cov_mul_max_le_pSpinCovSeries_βTrunc_sub_tangent`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

section RuelleGaussIBP

private lemma sum_ite_lt_succ_sub_castSucc' {k : ℕ} (f : Fin (k + 1) → ℝ) (c : Fin (k + 1)) :
    ∑ p : Fin k, (if (p : ℕ) < (c : ℕ) then f p.succ - f p.castSucc else 0) = f c - f 0 := by
  refine Fin.induction (by simp) (fun j ih ↦ ?_) c
  have hsplit : ∀ p : Fin k,
      (if (p : ℕ) < (j.succ : ℕ) then f p.succ - f p.castSucc else 0) =
        (if (p : ℕ) < (j.castSucc : ℕ) then f p.succ - f p.castSucc else 0) +
          (if p = j then f j.succ - f j.castSucc else 0) := fun p ↦ by
    have hj_lt : (p : ℕ) < (j : ℕ) + 1 ↔ (p : ℕ) < (j : ℕ) ∨ p = j := by
      rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
    by_cases h1 : (p : ℕ) < (j : ℕ)
    · have hne : p ≠ j := fun h ↦ absurd (congrArg Fin.val h) h1.ne
      simp [h1, Nat.lt_succ_of_lt h1, hne]
    · by_cases h2 : p = j
      · subst h2; simp
      · have hnot : ¬ (p : ℕ) < (j : ℕ) + 1 := fun h ↦ by
          rcases hj_lt.mp h with hlt | heq <;> contradiction
        simp [h1, h2, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Shared-ancestor variance sum `∑_{r < meetDepth α β} (a r)^2` for `leafField a · α`. -/
noncomputable def leafCov {k : ℕ} {B : Fin k → ℕ} (a : Fin k → ℝ)
    (α β : RuelleLeaf k B) : ℝ :=
  ∑ r : Fin k, if (r : ℕ) < (meetDepth α β : ℕ) then a r ^ 2 else 0

@[simp]
lemma leafCov_zero {B : Fin 0 → ℕ} (a : Fin 0 → ℝ) (α β : RuelleLeaf 0 B) :
    leafCov a α β = 0 := by
  simp [leafCov]

lemma leafCov_succ {k : ℕ} {B : Fin (k + 1) → ℕ} (a : Fin (k + 1) → ℝ)
    (α β : RuelleLeaf (k + 1) B) :
    leafCov a α β =
      if α.1 = β.1 then
        a 0 ^ 2 + leafCov (fun r ↦ a r.succ) α.2 β.2
      else 0 := by
  dsimp only [leafCov]
  rw [Fin.sum_univ_succ]
  by_cases h : α.1 = β.1
  · have hmd : (meetDepth α β : ℕ) = (meetDepth α.2 β.2 : ℕ) + 1 := by
      simp [meetDepth_succ, h]
    simp only [h, ↓reduceIte, hmd, Fin.val_zero, Nat.zero_lt_succ, Fin.val_succ,
      Nat.add_lt_add_iff_right]
  · have hmd : (meetDepth α β : ℕ) = 0 := by
      simp [meetDepth_succ, h]
    simp only [h, ↓reduceIte, hmd, Nat.not_lt_zero, Finset.sum_const_zero, add_zero]

lemma leafCov_self_eq_sum_sq {k : ℕ} {B : Fin k → ℕ}
    (a : Fin k → ℝ) (α : RuelleLeaf k B) :
    leafCov a α α = ∑ r : Fin k, a r ^ 2 := by
  dsimp only [leafCov]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [r.isLt]

lemma leafCov_pspinInc_eq {β : ℕ → ℝ} {K k : ℕ} {q : Fin (k + 1) → ℝ} (hq : Monotone q)
    (hq0 : 0 ≤ q 0) {B : Fin k → ℕ} (α γ : RuelleLeaf k B) :
    leafCov (pspinInc β K q) α γ =
      pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)) -
        pSpinCovDeriv (βTrunc K β) (q 0) := by
  dsimp only [leafCov]
  have hterm (r : Fin k) :
      (if (r : ℕ) < (meetDepth α γ : ℕ) then pspinInc β K q r ^ 2 else 0) =
        if (r : ℕ) < (meetDepth α γ : ℕ) then
          pSpinCovDeriv (βTrunc K β) (q r.succ) - pSpinCovDeriv (βTrunc K β) (q r.castSucc)
        else 0 := by
    split_ifs with hlt
    · have hnn : 0 ≤ pSpinCovDeriv (βTrunc K β) (q r.succ) -
          pSpinCovDeriv (βTrunc K β) (q r.castSucc) :=
        sub_nonneg.mpr (pSpinCovDeriv_βTrunc_mono β K (hq0.trans (hq (Fin.zero_le _)))
          (hq (Fin.castSucc_le_succ r)))
      rw [pspinInc_def]
      exact Real.sq_sqrt hnn
    · rfl
  simp_rw [hterm]
  exact sum_ite_lt_succ_sub_castSucc'
    (fun c ↦ pSpinCovDeriv (βTrunc K β) (q c)) (meetDepth α γ)

lemma leafCov_pspinRadInc_eq {β : ℕ → ℝ} {K k : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : Monotone q) (hq0 : 0 ≤ q 0) {B : Fin k → ℕ} (α γ : RuelleLeaf k B) :
    leafCov (pspinRadInc β K q) α γ =
      pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)) -
        pSpinCovTheta (βTrunc K β) (q 0) := by
  dsimp only [leafCov]
  have hterm (r : Fin k) :
      (if (r : ℕ) < (meetDepth α γ : ℕ) then pspinRadInc β K q r ^ 2 else 0) =
        if (r : ℕ) < (meetDepth α γ : ℕ) then
          pSpinCovTheta (βTrunc K β) (q r.succ) - pSpinCovTheta (βTrunc K β) (q r.castSucc)
        else 0 := by
    split_ifs with hlt
    · have hnn : 0 ≤ pSpinCovTheta (βTrunc K β) (q r.succ) -
          pSpinCovTheta (βTrunc K β) (q r.castSucc) :=
        sub_nonneg.mpr (pSpinCovTheta_βTrunc_mono β K (hq0.trans (hq (Fin.zero_le _)))
          (hq (Fin.castSucc_le_succ r)))
      rw [pspinRadInc_def]
      exact Real.sq_sqrt hnn
    · rfl
  simp_rw [hterm]
  exact sum_ite_lt_succ_sub_castSucc'
    (fun c ↦ pSpinCovTheta (βTrunc K β) (q c)) (meetDepth α γ)

/-- Partition function for a generic linear-Gaussian Gibbs model on `RuelleGaussState k B`
with optional nonnegative offset `C₀`. -/
noncomputable def ruelleGaussZ {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    {S : Type*} [Fintype S] (c : S → ℝ) (C₀ : ℝ) (b d : S → ℝ)
    (α_of : S → RuelleLeaf k B) (ωG : RuelleGaussState k B) : ℝ :=
  C₀ + ∑ s : S, c s * Real.exp (b s + d s * leafField a ωG (α_of s))

/-- Gibbs weights associated to `ruelleGaussZ`. -/
noncomputable def ruelleGaussW {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    {S : Type*} [Fintype S] (c : S → ℝ) (C₀ : ℝ) (b d : S → ℝ)
    (α_of : S → RuelleLeaf k B) (ωG : RuelleGaussState k B) (s : S) : ℝ :=
  c s * Real.exp (b s + d s * leafField a ωG (α_of s)) / ruelleGaussZ B a c C₀ b d α_of ωG

lemma ruelleGaussZ_pos {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    {S : Type*} [Fintype S] {c : S → ℝ} (hc : ∀ s, 0 ≤ c s)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hne : 0 < C₀ ∨ ∃ s, 0 < c s)
    (b d : S → ℝ) (α_of : S → RuelleLeaf k B) (ωG : RuelleGaussState k B) :
    0 < ruelleGaussZ B a c C₀ b d α_of ωG := by
  dsimp only [ruelleGaussZ]
  rcases hne with hC | ⟨s₀, hs₀⟩
  · linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦
      mul_nonneg (hc s) (Real.exp_pos (b s + d s * leafField a ωG (α_of s))).le]
  · have hterm : 0 < c s₀ * Real.exp (b s₀ + d s₀ * leafField a ωG (α_of s₀)) :=
      mul_pos hs₀ (Real.exp_pos _)
    have hsum := Finset.single_le_sum
      (f := fun s : S ↦ c s * Real.exp (b s + d s * leafField a ωG (α_of s)))
      (fun s _ ↦ mul_nonneg (hc s) (Real.exp_pos _).le) (Finset.mem_univ s₀)
    linarith

lemma ruelleGaussW_nonneg {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    {S : Type*} [Fintype S] {c : S → ℝ} (hc : ∀ s, 0 ≤ c s)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hne : 0 < C₀ ∨ ∃ s, 0 < c s)
    (b d : S → ℝ) (α_of : S → RuelleLeaf k B) (ωG : RuelleGaussState k B) (s : S) :
    0 ≤ ruelleGaussW B a c C₀ b d α_of ωG s :=
  div_nonneg (mul_nonneg (hc s) (Real.exp_pos _).le)
    (ruelleGaussZ_pos B a hc hC₀ hne b d α_of ωG).le

lemma sum_ruelleGaussW_le_one {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    {S : Type*} [Fintype S] {c : S → ℝ} (hc : ∀ s, 0 ≤ c s)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hne : 0 < C₀ ∨ ∃ s, 0 < c s)
    (b d : S → ℝ) (α_of : S → RuelleLeaf k B) (ωG : RuelleGaussState k B) :
    ∑ s : S, ruelleGaussW B a c C₀ b d α_of ωG s ≤ 1 := by
  have hZ := ruelleGaussZ_pos B a hc hC₀ hne b d α_of ωG
  simp_rw [ruelleGaussW, ← Finset.sum_div]
  rw [div_le_one hZ]
  dsimp only [ruelleGaussZ]
  linarith

private lemma measurable_ruelleGaussW {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    {S : Type*} [Fintype S] (c : S → ℝ) (C₀ : ℝ) (b d : S → ℝ)
    (α_of : S → RuelleLeaf k B) (s : S) :
    Measurable (fun ωG : RuelleGaussState k B ↦ ruelleGaussW B a c C₀ b d α_of ωG s) := by
  have hterm (t : S) : Measurable (fun ωG : RuelleGaussState k B ↦
      c t * Real.exp (b t + d t * leafField a ωG (α_of t))) :=
    measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.add (measurable_const.mul (measurable_leafField B a (α_of t)))))
  exact (hterm s).div (measurable_const.add (Finset.measurable_sum Finset.univ fun t _ ↦ hterm t))

private lemma gaussianReal_ibp_single_coord
    {S : Type*} [Fintype S] {c : S → ℝ} (hc : ∀ s, 0 ≤ c s)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hne : 0 < C₀ ∨ ∃ s, 0 < c s) (b d : S → ℝ) :
    let Z : ℝ → ℝ := fun y ↦ C₀ + ∑ s : S, c s * Real.exp (b s + d s * y)
    let W : ℝ → S → ℝ := fun y s ↦ c s * Real.exp (b s + d s * y) / Z y
    ∫ y : ℝ, (∑ s : S, W y s * d s * y) ∂gaussianReal 0 1 =
      ∫ y : ℝ, (∑ s : S, W y s * d s ^ 2 - ∑ s : S, ∑ t : S, W y s * W y t * d s * d t)
        ∂gaussianReal 0 1 := by
  intro Z W
  have hZ_pos (y : ℝ) : 0 < Z y := by
    dsimp only [Z]
    rcases hne with hC | ⟨s₀, hs₀⟩
    · linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦
        mul_nonneg (hc s) (Real.exp_pos (b s + d s * y)).le]
    · have h1 := mul_pos hs₀ (Real.exp_pos (b s₀ + d s₀ * y))
      have h2 := Finset.single_le_sum (f := fun s : S ↦ c s * Real.exp (b s + d s * y))
        (fun s _ ↦ mul_nonneg (hc s) (Real.exp_pos _).le) (Finset.mem_univ s₀)
      linarith
  have hW_nn (y : ℝ) (s : S) : 0 ≤ W y s :=
    div_nonneg (mul_nonneg (hc s) (Real.exp_pos _).le) (hZ_pos y).le
  have hW_sum (y : ℝ) : ∑ s : S, W y s ≤ 1 := by
    simp_rw [W, ← Finset.sum_div]
    rw [div_le_one (hZ_pos y)]
    dsimp only [Z]
    linarith
  let φ : ℝ → ℝ := fun y ↦ ∑ s : S, W y s * d s
  let D : ℝ := ∑ s : S, |d s|
  have hφ_bd (y : ℝ) : |φ y| ≤ D := by
    calc |φ y| ≤ ∑ s : S, |W y s * d s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, W y s * |d s| :=
          Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (hW_nn y s)]
      _ ≤ ∑ s : S, W y s * D := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hW_nn y s)
          exact Finset.single_le_sum (f := fun t : S ↦ |d t|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
      _ = (∑ s : S, W y s) * D := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * D :=
          mul_le_mul_of_nonneg_right (hW_sum y) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = D := one_mul _
  have hderiv_Z (y : ℝ) : HasDerivAt Z (∑ t : S, c t * Real.exp (b t + d t * y) * d t) y := by
    refine HasDerivAt.const_add C₀ (HasDerivAt.fun_sum fun t _ ↦ ?_)
    have hl : HasDerivAt (fun x : ℝ ↦ b t + d t * x) (d t) y := by
      simpa using ((hasDerivAt_id y).const_mul (d t)).const_add (b t)
    simpa [mul_assoc] using (hl.exp).const_mul (c t)
  have hderiv_W (y : ℝ) (s : S) :
      HasDerivAt (fun x ↦ W x s) (W y s * (d s - ∑ t : S, W y t * d t)) y := by
    have hnum : HasDerivAt (fun x : ℝ ↦ c s * Real.exp (b s + d s * x))
        (c s * Real.exp (b s + d s * y) * d s) y := by
      have hl : HasDerivAt (fun x : ℝ ↦ b s + d s * x) (d s) y := by
        simpa using ((hasDerivAt_id y).const_mul (d s)).const_add (b s)
      simpa [mul_assoc] using (hl.exp).const_mul (c s)
    have hq := hnum.div (hderiv_Z y) (hZ_pos y).ne'
    refine hq.congr_deriv ?_
    have hZ_ne := (hZ_pos y).ne'
    have hsum_t : (∑ t : S, c t * Real.exp (b t + d t * y) * d t) / Z y =
        ∑ t : S, W y t * d t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [W]; ring
    dsimp only [W]
    rw [← hsum_t]
    field_simp [hZ_ne]
  have hderiv_φ (y : ℝ) : HasDerivAt φ
      (∑ s : S, W y s * d s ^ 2 - ∑ s : S, ∑ t : S, W y s * W y t * d s * d t) y := by
    have hs := HasDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) ↦ (hderiv_W y s).mul_const (d s)
    refine hs.congr_deriv ?_
    have hterm (s : S) : W y s * (d s - ∑ t : S, W y t * d t) * d s =
        W y s * d s ^ 2 - ∑ t : S, W y s * W y t * d s * d t := by
      rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun t _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib]
  have hφ_diff : Differentiable ℝ φ := fun y ↦ (hderiv_φ y).differentiableAt
  have hderiv_eq : deriv φ = fun y ↦
      ∑ s : S, W y s * d s ^ 2 - ∑ s : S, ∑ t : S, W y s * W y t * d s * d t :=
    funext fun y ↦ (hderiv_φ y).deriv
  have hint_yφ : Integrable (fun y : ℝ ↦ y * φ y) (gaussianReal 0 1) := by
    have hy_int : Integrable (fun y : ℝ ↦ |y|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable one_le_two).norm
    refine (hy_int.const_mul D).mono'
      (continuous_id.mul hφ_diff.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hφ_bd y) (abs_nonneg y)
  have hint_dφ : Integrable (deriv φ) (gaussianReal 0 1) := by
    have hcont : Continuous (deriv φ) := by
      rw [hderiv_eq]
      have hWc (s : S) : Continuous (fun y ↦ W y s) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.add (continuous_const.mul continuous_id)))).div
          (continuous_const.add (continuous_finsetSum Finset.univ fun t _ ↦
            continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.add (continuous_const.mul continuous_id)))))
          fun y ↦ (hZ_pos y).ne'
      exact (continuous_finsetSum Finset.univ fun s _ ↦ (hWc s).mul continuous_const).sub
        (continuous_finsetSum Finset.univ fun s _ ↦ continuous_finsetSum Finset.univ fun t _ ↦
          (((hWc s).mul (hWc t)).mul continuous_const).mul continuous_const)
    have hD2 : ∀ y : ℝ, |deriv φ y| ≤ ∑ s : S, d s ^ 2 + D ^ 2 := fun y ↦ by
      rw [hderiv_eq]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · calc |∑ s : S, W y s * d s ^ 2|
            ≤ ∑ s : S, |W y s * d s ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s : S, W y s * d s ^ 2 := Finset.sum_congr rfl fun s _ ↦
              abs_of_nonneg (mul_nonneg (hW_nn y s) (sq_nonneg _))
          _ ≤ ∑ s : S, 1 * d s ^ 2 := Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_right
                ((Finset.single_le_sum (fun t _ ↦ hW_nn y t)
                  (Finset.mem_univ s)).trans (hW_sum y))
                (sq_nonneg _)
          _ = ∑ s : S, d s ^ 2 := by simp
      · calc |∑ s : S, ∑ t : S, W y s * W y t * d s * d t|
            ≤ ∑ s : S, ∑ t : S, |W y s * W y t * d s * d t| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ = ∑ s : S, ∑ t : S, W y s * W y t * |d s| * |d t| := by
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn y s), abs_of_nonneg (hW_nn y t)]
          _ ≤ ∑ s : S, ∑ t : S, |d s| * |d t| := by
              refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
              have hWs1 := (Finset.single_le_sum (fun u _ ↦ hW_nn y u)
                (Finset.mem_univ s)).trans (hW_sum y)
              have hWt1 := (Finset.single_le_sum (fun u _ ↦ hW_nn y u)
                (Finset.mem_univ t)).trans (hW_sum y)
              have h1 : W y s * W y t ≤ 1 :=
                (mul_le_mul_of_nonneg_right hWs1 (hW_nn y t)).trans (by simpa using hWt1)
              calc W y s * W y t * |d s| * |d t|
                  = (W y s * W y t) * (|d s| * |d t|) := by ring
                _ ≤ 1 * (|d s| * |d t|) := mul_le_mul_of_nonneg_right h1
                    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                _ = |d s| * |d t| := one_mul _
          _ = D ^ 2 := by
              dsimp only [D]; rw [sq, Finset.sum_mul_sum]
    exact Integrable.of_bound hcont.aestronglyMeasurable (∑ s : S, d s ^ 2 + D ^ 2)
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hD2 y)
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff
    hint_yφ hint_dφ
  rw [hderiv_eq] at hibp
  have heq_y : (fun y : ℝ ↦ ∑ s : S, W y s * d s * y) = fun y ↦ y * φ y := by
    ext y; dsimp only [φ]; rw [← Finset.sum_mul]; ring
  rw [heq_y]
  exact hibp

private noncomputable def piSplitCoord {ι : Type*} [DecidableEq ι]
    {E : Type*} [MeasurableSpace E] (j : ι) :
    (ι → E) ≃ᵐ E × ({i : ι // i ≠ j} → E) where
  toFun f := (f j, fun i ↦ f i.1)
  invFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    ext i
    dsimp only
    split_ifs with h
    · exact congrArg f h.symm
    · rfl
  right_inv p := by
    ext x
    · simp
    · dsimp only
      simp [x.2]
  measurable_toFun :=
    (measurable_pi_apply j).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    change Measurable fun p : E × ({k : ι // k ≠ j} → E) ↦
      if h' : i = j then p.1 else p.2 ⟨i, h'⟩
    by_cases h : i = j
    · have heq : (fun p : E × ({k : ι // k ≠ j} → E) ↦
          if h' : i = j then p.1 else p.2 ⟨i, h'⟩) = Prod.fst :=
        funext fun p ↦ by simp [h]
      rw [heq]; exact measurable_fst
    · have heq : (fun p : E × ({k : ι // k ≠ j} → E) ↦
          if h' : i = j then p.1 else p.2 ⟨i, h'⟩) =
          fun p ↦ p.2 (⟨i, h⟩ : {k : ι // k ≠ j}) :=
        funext fun p ↦ by simp [h]
      rw [heq]
      exact (measurable_pi_apply (⟨i, h⟩ : {k : ι // k ≠ j})).comp measurable_snd

private lemma measurePreserving_piSplitCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [MeasurableSpace E] (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (j : ι) :
    MeasurePreserving (piSplitCoord (E := E) j) (Measure.pi fun _ : ι ↦ μ₀)
      (μ₀.prod (Measure.pi fun _ : {i : ι // i ≠ j} ↦ μ₀)) := by
  let eqv := piSplitCoord (E := E) j
  let ν := μ₀.prod (Measure.pi fun _ : {i : ι // i ≠ j} ↦ μ₀)
  have hmap : Measure.pi (fun _ : ι ↦ μ₀) = ν.map eqv.symm := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply eqv.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eqv.symm ⁻¹' (Set.univ.pi s) =
        s j ×ˢ Set.univ.pi (fun i : {i : ι // i ≠ j} ↦ s i.1) := by
      ext ⟨x, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h
        refine ⟨?_, fun i ↦ ?_⟩
        · have hj := h j
          simpa [eqv, piSplitCoord] using hj
        · have hi := h i.1
          simpa [eqv, piSplitCoord, i.2] using hi
      · rintro ⟨hx, hr⟩ i
        by_cases hi : i = j
        · simpa [eqv, piSplitCoord, hi] using hx
        · simpa [eqv, piSplitCoord, hi] using hr ⟨i, hi⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    have hprod : ∏ i : ι, μ₀ (s i) =
        μ₀ (s j) * ∏ i : {i : ι // i ≠ j}, μ₀ (s i.1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ μ₀ (s i)) (Finset.mem_univ j)]
      congr 1
      exact Finset.prod_subtype (Finset.univ.erase j) (fun _ ↦ by simp) (fun i ↦ μ₀ (s i))
    exact hprod.symm
  refine ⟨eqv.measurable, ?_⟩
  rw [hmap, Measure.map_map eqv.measurable eqv.symm.measurable]
  simp [ν]

private lemma piSplitCoord_symm_self {ι : Type*} [DecidableEq ι]
    {E : Type*} [MeasurableSpace E] (j : ι) (x : E) (r : {i : ι // i ≠ j} → E) :
    (piSplitCoord (E := E) j).symm (x, r) j = x := by
  simp [piSplitCoord]

private lemma piSplitCoord_symm_ne {ι : Type*} [DecidableEq ι]
    {E : Type*} [MeasurableSpace E] (j : ι) (x : E) (r : {i : ι // i ≠ j} → E)
    {i : ι} (hi : i ≠ j) :
    (piSplitCoord (E := E) j).symm (x, r) i = r ⟨i, hi⟩ := by
  simp [piSplitCoord, hi]

private lemma ruelleGauss_integrable_of_bound (k : ℕ) (B : Fin k → ℕ)
    {f : RuelleGaussState k B → ℝ} (hf : AEStronglyMeasurable f (ruelleGaussMeasure k B))
    (M : ℝ) (hM : ∀ ω, ‖f ω‖ ≤ M) :
    Integrable f (ruelleGaussMeasure k B) :=
  Integrable.of_bound hf M (ae_of_all _ hM)

private lemma ruelleGauss_ibp_aux :
    ∀ {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
      (S : Type*) (_instS : Fintype S) (c : S → ℝ) (_hc : ∀ s, 0 ≤ c s)
      (C₀ : ℝ) (_hC₀ : 0 ≤ C₀) (_hne : 0 < C₀ ∨ ∃ s, 0 < c s)
      (b d : S → ℝ) (α_of : S → RuelleLeaf k B),
      (∫ ωG : RuelleGaussState k B,
          (∑ s : S, ruelleGaussW B a c C₀ b d α_of ωG s * d s * leafField a ωG (α_of s))
          ∂ruelleGaussMeasure k B) =
        ∫ ωG : RuelleGaussState k B,
          (∑ s : S, ruelleGaussW B a c C₀ b d α_of ωG s * d s ^ 2 *
              leafCov a (α_of s) (α_of s) -
            ∑ s : S, ∑ t : S, ruelleGaussW B a c C₀ b d α_of ωG s *
              ruelleGaussW B a c C₀ b d α_of ωG t * d s * d t * leafCov a (α_of s) (α_of t))
          ∂ruelleGaussMeasure k B
  | 0, B, a, S, instS, c, _, C₀, _, _, b, d, α_of => by
    simp [leafField_zero, leafCov_zero]
  | k + 1, B, a, S, instS, c, hc, C₀, hC₀, hne, b, d, α_of => by
    classical
    let B' : Fin k → ℕ := B ∘ Fin.succ
    let a' : Fin k → ℝ := fun r ↦ a r.succ
    let W := ruelleGaussW B a c C₀ b d α_of
    have hW_nn := ruelleGaussW_nonneg B a hc hC₀ hne b d α_of
    have hW_sum := sum_ruelleGaussW_le_one B a hc hC₀ hne b d α_of
    have hW_le_one (ωG : RuelleGaussState (k + 1) B) (s : S) : W ωG s ≤ 1 :=
      (Finset.single_le_sum (fun t _ ↦ hW_nn ωG t) (Finset.mem_univ s)).trans (hW_sum ωG)
    have hmeasW (s : S) : Measurable (fun ωG ↦ W ωG s) :=
      measurable_ruelleGaussW B a c C₀ b d α_of s
    let μ₀ : Measure (ℝ × RuelleGaussState k B') :=
      (gaussianReal 0 1).prod (ruelleGaussMeasure k B')
    have hsplit_lhs :
        (∫ ωG, (∑ s : S, W ωG s * d s * leafField a ωG (α_of s))
            ∂ruelleGaussMeasure (k + 1) B) =
          ∑ j : Fin (B 0),
            ((∫ ωG, (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                W ωG s * d s * (a 0 * (ωG j).1)) ∂ruelleGaussMeasure (k + 1) B) +
              (∫ ωG, (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                W ωG s * d s * leafField a' (ωG j).2 (α_of s).2)
                ∂ruelleGaussMeasure (k + 1) B)) := by
      have hL1 (j : Fin (B 0)) : Integrable (fun ωG ↦
          ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            W ωG s * d s * (a 0 * (ωG j).1)) (ruelleGaussMeasure (k + 1) B) := by
        refine integrable_finsetSum _ fun s _ ↦ ?_
        have h1 : Integrable (fun ωG : RuelleGaussState (k + 1) B ↦ (ωG j).1)
            (ruelleGaussMeasure (k + 1) B) := by
          have hmp_ev := measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) j
          have hm1 : MemLp (fun p : ℝ × RuelleGaussState k B' ↦ p.1) 2 μ₀ :=
            (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
              measurePreserving_fst
          exact (hm1.comp_measurePreserving hmp_ev).integrable one_le_two
        refine (h1.norm.const_mul |d s * a 0|).mono'
          (((hmeasW s).mul measurable_const).mul
            (measurable_const.mul (measurable_fst.comp
              (measurable_pi_apply j)))).aestronglyMeasurable
          (ae_of_all _ fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn ωG s),
          show W ωG s * |d s| * (|a 0| * |(ωG j).1|) =
            W ωG s * (|d s * a 0| * |(ωG j).1|) by rw [abs_mul]; ring]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hW_le_one ωG s)
      have hL2 (j : Fin (B 0)) : Integrable (fun ωG ↦
          ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            W ωG s * d s * leafField a' (ωG j).2 (α_of s).2) (ruelleGaussMeasure (k + 1) B) := by
        refine integrable_finsetSum _ fun s _ ↦ ?_
        have h2 : Integrable (fun ωG : RuelleGaussState (k + 1) B ↦
            leafField a' (ωG j).2 (α_of s).2) (ruelleGaussMeasure (k + 1) B) := by
          have hmp_ev := measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) j
          have hg := (hasGaussianLaw_leafField (V := Unit) (B := B') a'
            (fun _ ↦ (α_of s).2)).eval ()
          have hm2 := hg.memLp_two.comp_measurePreserving
            (measurePreserving_snd (μ := gaussianReal 0 1) (ν := ruelleGaussMeasure k B'))
          exact (hm2.comp_measurePreserving hmp_ev).integrable one_le_two
        refine (h2.norm.const_mul |d s|).mono'
          (((hmeasW s).mul measurable_const).mul
            ((measurable_leafField B' a' (α_of s).2).comp
              (measurable_snd.comp (measurable_pi_apply j)))).aestronglyMeasurable
          (ae_of_all _ fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hW_nn ωG s), mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hW_le_one ωG s)
      have hL12 (j : Fin (B 0)) : Integrable (fun ωG ↦
          (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
              W ωG s * d s * (a 0 * (ωG j).1)) +
            (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
              W ωG s * d s * leafField a' (ωG j).2 (α_of s).2))
          (ruelleGaussMeasure (k + 1) B) :=
        (hL1 j).add (hL2 j)
      have hpt : (fun ωG : RuelleGaussState (k + 1) B ↦
          ∑ s : S, W ωG s * d s * leafField a ωG (α_of s)) = fun ωG ↦
          ∑ j : Fin (B 0),
            ((∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                W ωG s * d s * (a 0 * (ωG j).1)) +
              (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                W ωG s * d s * leafField a' (ωG j).2 (α_of s).2)) := by
        ext ωG
        have hsum_j : ∑ s : S, W ωG s * d s * leafField a ωG (α_of s) =
            ∑ j : Fin (B 0), ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
              W ωG s * d s * leafField a ωG (α_of s) := by
          rw [← Finset.sum_fiberwise Finset.univ (fun s : S ↦ (α_of s).1)]
        rw [hsum_j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hα : (α_of s).1 = j := (Finset.mem_filter.mp hs).2
        rw [leafField_succ, hα]; ring
      rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ hL12 j]
      refine Finset.sum_congr rfl fun j _ ↦ integral_add (hL1 j) (hL2 j)
    let μrest (j : Fin (B 0)) :
        Measure ({i : Fin (B 0) // i ≠ j} → ℝ × RuelleGaussState k B') :=
      Measure.pi fun _ ↦ μ₀
    have hsplit_j (j : Fin (B 0)) :
        ((∫ ωG, (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            W ωG s * d s * (a 0 * (ωG j).1)) ∂ruelleGaussMeasure (k + 1) B) +
          (∫ ωG, (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            W ωG s * d s * leafField a' (ωG j).2 (α_of s).2) ∂ruelleGaussMeasure (k + 1) B)) =
          ∫ ωG,
            (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
              ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
                  W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t))
            ∂ruelleGaussMeasure (k + 1) B := by
      let eqv := piSplitCoord (E := ℝ × RuelleGaussState k B') j
      have hmp : MeasurePreserving eqv (ruelleGaussMeasure (k + 1) B) (μ₀.prod (μrest j)) :=
        measurePreserving_piSplitCoord μ₀ j
      let S_j := {s : S // (α_of s).1 = j}
      let f1 : (ℝ × RuelleGaussState k B') ×
          ({i : Fin (B 0) // i ≠ j} → ℝ × RuelleGaussState k B') → ℝ := fun p ↦
        ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
          W (eqv.symm p) s * d s * (a 0 * p.1.1)
      let f2 : (ℝ × RuelleGaussState k B') ×
          ({i : Fin (B 0) // i ≠ j} → ℝ × RuelleGaussState k B') → ℝ := fun p ↦
        ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
          W (eqv.symm p) s * d s * leafField a' p.1.2 (α_of s).2
      let fR : (ℝ × RuelleGaussState k B') ×
          ({i : Fin (B 0) // i ≠ j} → ℝ × RuelleGaussState k B') → ℝ := fun p ↦
        ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
          W (eqv.symm p) s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
        ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
          ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
            W (eqv.symm p) s * W (eqv.symm p) t * d s * d t * leafCov a (α_of s) (α_of t)
      have heq_f1 : (fun ωG : RuelleGaussState (k + 1) B ↦
          ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            W ωG s * d s * (a 0 * (ωG j).1)) = fun ωG ↦ f1 (eqv ωG) := by
        ext ωG; simp only [f1, eqv.symm_apply_apply]; rfl
      have heq_f2 : (fun ωG : RuelleGaussState (k + 1) B ↦
          ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            W ωG s * d s * leafField a' (ωG j).2 (α_of s).2) = fun ωG ↦ f2 (eqv ωG) := by
        ext ωG; simp only [f2, eqv.symm_apply_apply]; rfl
      have heq_fR : (fun ωG : RuelleGaussState (k + 1) B ↦
          ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
          ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
              W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t)) =
          fun ωG ↦ fR (eqv ωG) := by
        ext ωG; simp only [fR, eqv.symm_apply_apply]
      have hf1_int : Integrable f1 (μ₀.prod (μrest j)) := by
        have h1 : Integrable (fun ωG ↦
            ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
              W ωG s * d s * (a 0 * (ωG j).1)) (ruelleGaussMeasure (k + 1) B) := by
          refine integrable_finsetSum _ fun s _ ↦ ?_
          have h1' : Integrable (fun ωG : RuelleGaussState (k + 1) B ↦ (ωG j).1)
              (ruelleGaussMeasure (k + 1) B) := by
            have hmp_ev := measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) j
            have hm1 : MemLp (fun p : ℝ × RuelleGaussState k B' ↦ p.1) 2 μ₀ :=
              (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
                measurePreserving_fst
            exact (hm1.comp_measurePreserving hmp_ev).integrable one_le_two
          refine (h1'.norm.const_mul |d s * a 0|).mono'
            (((hmeasW s).mul measurable_const).mul
              (measurable_const.mul (measurable_fst.comp
                (measurable_pi_apply j)))).aestronglyMeasurable
            (ae_of_all _ fun ωG ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn ωG s),
            show W ωG s * |d s| * (|a 0| * |(ωG j).1|) =
              W ωG s * (|d s * a 0| * |(ωG j).1|) by rw [abs_mul]; ring]
          exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hW_le_one ωG s)
        rw [heq_f1] at h1
        exact (hmp.integrable_comp_emb eqv.measurableEmbedding).mp h1
      have hf2_int : Integrable f2 (μ₀.prod (μrest j)) := by
        have h2 : Integrable (fun ωG ↦
            ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
              W ωG s * d s * leafField a' (ωG j).2 (α_of s).2)
            (ruelleGaussMeasure (k + 1) B) := by
          refine integrable_finsetSum _ fun s _ ↦ ?_
          have h2' : Integrable (fun ωG : RuelleGaussState (k + 1) B ↦
              leafField a' (ωG j).2 (α_of s).2) (ruelleGaussMeasure (k + 1) B) := by
            have hmp_ev := measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) j
            have hg := (hasGaussianLaw_leafField (V := Unit) (B := B') a'
              (fun _ ↦ (α_of s).2)).eval ()
            have hm2 := hg.memLp_two.comp_measurePreserving
              (measurePreserving_snd (μ := gaussianReal 0 1) (ν := ruelleGaussMeasure k B'))
            exact (hm2.comp_measurePreserving hmp_ev).integrable one_le_two
          refine (h2'.norm.const_mul |d s|).mono'
            (((hmeasW s).mul measurable_const).mul
              ((measurable_leafField B' a' (α_of s).2).comp
                (measurable_snd.comp (measurable_pi_apply j)))).aestronglyMeasurable
            (ae_of_all _ fun ωG ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hW_nn ωG s), mul_assoc]
          exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hW_le_one ωG s)
        rw [heq_f2] at h2
        exact (hmp.integrable_comp_emb eqv.measurableEmbedding).mp h2
      have hfR_int : Integrable fR (μ₀.prod (μrest j)) := by
        have hR : Integrable (fun ωG : RuelleGaussState (k + 1) B ↦
            ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
              W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
            ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
              ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
                W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t))
            (ruelleGaussMeasure (k + 1) B) := by
          have hmR : Measurable (fun ωG : RuelleGaussState (k + 1) B ↦
              ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
              ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
                  W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t)) :=
            (Finset.measurable_sum _ fun s _ ↦ ((hmeasW s).mul measurable_const).mul
              measurable_const).sub (Finset.measurable_sum _ fun s _ ↦ Finset.measurable_sum _
                fun t _ ↦ ((((hmeasW s).mul (hmeasW t)).mul measurable_const).mul
                  measurable_const).mul measurable_const)
          let M : ℝ := (∑ s : S, d s ^ 2 * |leafCov a (α_of s) (α_of s)|) +
            ∑ s : S, ∑ t : S, |d s| * |d t| * |leafCov a (α_of s) (α_of t)|
          refine ruelleGauss_integrable_of_bound (k + 1) B hmR.aestronglyMeasurable M fun ωG ↦ ?_
          rw [Real.norm_eq_abs]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · calc |∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                  W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s)|
                ≤ ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                    |W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ s : S, |W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s)| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ ↦ abs_nonneg _)
              _ ≤ ∑ s : S, d s ^ 2 * |leafCov a (α_of s) (α_of s)| := by
                  refine Finset.sum_le_sum fun s _ ↦ ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn ωG s), abs_of_nonneg (sq_nonneg _),
                    mul_assoc]
                  exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (abs_nonneg _))
                    (hW_le_one ωG s)
          · calc |∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                  ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
                    W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t)|
                ≤ ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                    ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
                      |W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t)| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _)
              _ ≤ ∑ s : S, ∑ t : S,
                    |W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t)| :=
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
                    (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _))
              _ ≤ ∑ s : S, ∑ t : S, |d s| * |d t| * |leafCov a (α_of s) (α_of t)| := by
                  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
                  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn ωG s),
                    abs_of_nonneg (hW_nn ωG t)]
                  have h1 : W ωG s * W ωG t ≤ 1 :=
                    (mul_le_mul_of_nonneg_right (hW_le_one ωG s) (hW_nn ωG t)).trans
                      (by simpa using hW_le_one ωG t)
                  calc W ωG s * W ωG t * |d s| * |d t| * |leafCov a (α_of s) (α_of t)|
                      = (W ωG s * W ωG t) *
                          (|d s| * |d t| * |leafCov a (α_of s) (α_of t)|) := by ring
                    _ ≤ 1 * (|d s| * |d t| * |leafCov a (α_of s) (α_of t)|) :=
                        mul_le_mul_of_nonneg_right h1 (by positivity)
                    _ = |d s| * |d t| * |leafCov a (α_of s) (α_of t)| := one_mul _
        rw [heq_fR] at hR
        exact (hmp.integrable_comp_emb eqv.measurableEmbedding).mp hR
      rw [heq_f1, heq_f2, heq_fR]
      rw [hmp.integral_comp', hmp.integral_comp', hmp.integral_comp']
      rw [integral_prod_symm _ hf1_int, integral_prod_symm _ hf2_int,
        integral_prod_symm _ hfR_int,
        ← integral_add hf1_int.integral_prod_right hf2_int.integral_prod_right]
      refine integral_congr_ae (ae_of_all _ fun ωrest ↦ ?_)
      let otherTerm : S → ℝ := fun s ↦
        if h : (α_of s).1 = j then 0
        else c s * Real.exp (b s + d s * (a 0 * (ωrest ⟨(α_of s).1, h⟩).1 +
          leafField a' (ωrest ⟨(α_of s).1, h⟩).2 (α_of s).2))
      let C_other : ℝ := C₀ + ∑ s : S, otherTerm s
      have hother_nn (s : S) : 0 ≤ otherTerm s := by
        dsimp only [otherTerm]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hc s) (Real.exp_pos _).le
      have hC_other_nn : 0 ≤ C_other :=
        add_nonneg hC₀ (Finset.sum_nonneg fun s _ ↦ hother_nn s)
      let c_j : S_j → ℝ := fun s ↦ c s.1
      have hc_j (s : S_j) : 0 ≤ c_j s := hc s.1
      have hne_j : 0 < C_other ∨ ∃ s : S_j, 0 < c_j s := by
        rcases hne with hC | ⟨s₀, hs₀⟩
        · exact Or.inl (lt_of_lt_of_le hC (le_add_of_nonneg_right
            (Finset.sum_nonneg fun s _ ↦ hother_nn s)))
        · by_cases hsj : (α_of s₀).1 = j
          · exact Or.inr ⟨⟨s₀, hsj⟩, hs₀⟩
          · refine Or.inl ?_
            have hpos : 0 < otherTerm s₀ := by
              dsimp only [otherTerm]
              simp only [hsj, ↓reduceDIte]
              exact mul_pos hs₀ (Real.exp_pos _)
            have hle := Finset.single_le_sum (fun s _ ↦ hother_nn s) (Finset.mem_univ s₀)
            linarith
      have hZ_split (y : ℝ) (ωG' : RuelleGaussState k B') :
          ruelleGaussZ B a c C₀ b d α_of (eqv.symm ((y, ωG'), ωrest)) =
            C_other + ∑ s : S_j, c_j s * Real.exp (b s.1 + d s.1 * (a 0 * y +
              leafField a' ωG' (α_of s.1).2)) := by
        dsimp only [ruelleGaussZ, C_other]
        have hsum_s :
            (∑ s : S, c s * Real.exp (b s + d s *
              leafField a (eqv.symm ((y, ωG'), ωrest)) (α_of s))) =
            (∑ s : S, otherTerm s) +
              ∑ s : S_j, c_j s * Real.exp (b s.1 + d s.1 * (a 0 * y +
                leafField a' ωG' (α_of s.1).2)) := by
          have hsub : (∑ s : S_j, c_j s * Real.exp (b s.1 + d s.1 * (a 0 * y +
                leafField a' ωG' (α_of s.1).2))) =
              ∑ s : S, if (α_of s).1 = j then
                c s * Real.exp (b s + d s * (a 0 * y + leafField a' ωG' (α_of s).2)) else 0 := by
            have hs_eq : (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                c s * Real.exp (b s + d s * (a 0 * y + leafField a' ωG' (α_of s).2))) =
                ∑ s : S_j, c_j s * Real.exp (b s.1 + d s.1 * (a 0 * y +
                  leafField a' ωG' (α_of s.1).2)) :=
              Finset.sum_subtype (Finset.univ.filter fun s : S ↦ (α_of s).1 = j)
                (fun s ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
                (fun s ↦ c s * Real.exp (b s + d s * (a 0 * y + leafField a' ωG' (α_of s).2)))
            rw [← hs_eq, Finset.sum_filter]
          rw [hsub, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [leafField_succ]
          by_cases hs : (α_of s).1 = j
          · simp only [otherTerm, hs, ↓reduceDIte, zero_add, ↓reduceIte]
            rw [piSplitCoord_symm_self j (y, ωG') ωrest]
          · simp only [otherTerm, hs, ↓reduceDIte, ↓reduceIte, add_zero]
            have hcoord : eqv.symm ((y, ωG'), ωrest) (α_of s).1 = ωrest ⟨(α_of s).1, hs⟩ :=
              piSplitCoord_symm_ne j (y, ωG') ωrest hs
            rw [hcoord]
        rw [hsum_s]; ring
      have hW_split (y : ℝ) (ωG' : RuelleGaussState k B') (s : S_j) :
          W (eqv.symm ((y, ωG'), ωrest)) s.1 =
            c_j s * Real.exp (b s.1 + d s.1 * (a 0 * y + leafField a' ωG' (α_of s.1).2)) /
              (C_other + ∑ t : S_j, c_j t * Real.exp (b t.1 + d t.1 * (a 0 * y +
                leafField a' ωG' (α_of t.1).2))) := by
        dsimp only [W, ruelleGaussW]
        rw [hZ_split y ωG', leafField_succ]
        have hcoord : eqv.symm ((y, ωG'), ωrest) (α_of s.1).1 = (y, ωG') := by
          rw [s.2]; exact piSplitCoord_symm_self j (y, ωG') ωrest
        rw [hcoord]
      have hsum_Sj {F : S → ℝ} :
          (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j), F s) =
            ∑ s : S_j, F s.1 :=
        Finset.sum_subtype (Finset.univ.filter fun s : S ↦ (α_of s).1 = j)
          (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) F
      have hsum_Sj2 {F : S → S → ℝ} :
          (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j), F s t) =
            ∑ s : S_j, ∑ t : S_j, F s.1 t.1 := by
        rw [hsum_Sj]
        refine Finset.sum_congr rfl fun s _ ↦ hsum_Sj
      have hf1_eq (p : ℝ × RuelleGaussState k B') :
          f1 (p, ωrest) = ∑ s : S_j,
            (c_j s * Real.exp ((b s.1 + d s.1 * leafField a' p.2 (α_of s.1).2) +
              (d s.1 * a 0) * p.1) /
              (C_other + ∑ t : S_j, c_j t * Real.exp
                ((b t.1 + d t.1 * leafField a' p.2 (α_of t.1).2) +
                  (d t.1 * a 0) * p.1))) * (d s.1 * a 0) * p.1 := by
        dsimp only [f1]
        rw [hsum_Sj]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hW_split p.1 p.2 s]
        simp_rw [show ∀ t : S_j, b t.1 + d t.1 * (a 0 * p.1 + leafField a' p.2 (α_of t.1).2) =
          (b t.1 + d t.1 * leafField a' p.2 (α_of t.1).2) + (d t.1 * a 0) * p.1 by
          intro t; ring]
        ring
      have hf2_eq (p : ℝ × RuelleGaussState k B') :
          f2 (p, ωrest) = ∑ s : S_j,
            ruelleGaussW B' a' c_j C_other (fun t ↦ b t.1 + d t.1 * (a 0 * p.1))
              (fun t ↦ d t.1) (fun t ↦ (α_of t.1).2) p.2 s *
              d s.1 * leafField a' p.2 (α_of s.1).2 := by
        dsimp only [f2]
        rw [hsum_Sj]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hW_split p.1 p.2 s]
        dsimp only [ruelleGaussW, ruelleGaussZ]
        simp_rw [show ∀ t : S_j, b t.1 + d t.1 * (a 0 * p.1 + leafField a' p.2 (α_of t.1).2) =
          (b t.1 + d t.1 * (a 0 * p.1)) + d t.1 * leafField a' p.2 (α_of t.1).2 by
          intro t; ring]
      let fR1 : ℝ × RuelleGaussState k B' → ℝ := fun p ↦
        ∑ s : S_j, W (eqv.symm (p, ωrest)) s.1 * (d s.1 * a 0) ^ 2 -
        ∑ s : S_j, ∑ t : S_j, W (eqv.symm (p, ωrest)) s.1 * W (eqv.symm (p, ωrest)) t.1 *
          (d s.1 * a 0) * (d t.1 * a 0)
      let fR2 : ℝ × RuelleGaussState k B' → ℝ := fun p ↦
        ∑ s : S_j, W (eqv.symm (p, ωrest)) s.1 * d s.1 ^ 2 *
          leafCov a' (α_of s.1).2 (α_of s.1).2 -
        ∑ s : S_j, ∑ t : S_j, W (eqv.symm (p, ωrest)) s.1 * W (eqv.symm (p, ωrest)) t.1 *
          d s.1 * d t.1 * leafCov a' (α_of s.1).2 (α_of t.1).2
      have hfR_eq (p : ℝ × RuelleGaussState k B') : fR (p, ωrest) = fR1 p + fR2 p := by
        dsimp only [fR, fR1, fR2]
        rw [hsum_Sj, hsum_Sj2]
        have h1 : (∑ s : S_j, W (eqv.symm (p, ωrest)) s.1 * d s.1 ^ 2 *
              leafCov a (α_of s.1) (α_of s.1)) =
            (∑ s : S_j, W (eqv.symm (p, ωrest)) s.1 * (d s.1 * a 0) ^ 2) +
              (∑ s : S_j, W (eqv.symm (p, ωrest)) s.1 * d s.1 ^ 2 *
                leafCov a' (α_of s.1).2 (α_of s.1).2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [leafCov_succ]; simp only [↓reduceIte]
          change _ = _ + W (eqv.symm (p, ωrest)) s.1 * d s.1 ^ 2 *
            leafCov (fun r ↦ a r.succ) (α_of s.1).2 (α_of s.1).2
          ring
        have h2 : (∑ s : S_j, ∑ t : S_j, W (eqv.symm (p, ωrest)) s.1 *
              W (eqv.symm (p, ωrest)) t.1 * d s.1 * d t.1 *
              leafCov a (α_of s.1) (α_of t.1)) =
            (∑ s : S_j, ∑ t : S_j, W (eqv.symm (p, ωrest)) s.1 *
              W (eqv.symm (p, ωrest)) t.1 * (d s.1 * a 0) * (d t.1 * a 0)) +
              (∑ s : S_j, ∑ t : S_j, W (eqv.symm (p, ωrest)) s.1 *
                W (eqv.symm (p, ωrest)) t.1 * d s.1 * d t.1 *
                leafCov a' (α_of s.1).2 (α_of t.1).2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [leafCov_succ]; simp only [s.2.trans t.2.symm, ↓reduceIte]
          change _ = _ + W (eqv.symm (p, ωrest)) s.1 * W (eqv.symm (p, ωrest)) t.1 *
            d s.1 * d t.1 * leafCov (fun r ↦ a r.succ) (α_of s.1).2 (α_of t.1).2
          ring
        rw [h1, h2]; ring
      have hf1_pt_int :
          Integrable (fun p : ℝ × RuelleGaussState k B' ↦ f1 (p, ωrest)) μ₀ := by
        have hm : Measurable (fun p : ℝ × RuelleGaussState k B' ↦ f1 (p, ωrest)) := by
          refine Finset.measurable_sum _ fun s _ ↦ ?_
          have hWs :
              Measurable (fun p : ℝ × RuelleGaussState k B' ↦ W (eqv.symm (p, ωrest)) s) :=
            (hmeasW s).comp (eqv.symm.measurable.comp (measurable_id.prodMk measurable_const))
          exact ((hWs.mul measurable_const).mul (measurable_const.mul measurable_fst))
        have hy : Integrable (fun p : ℝ × RuelleGaussState k B' ↦ |p.1|) μ₀ :=
          ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
            measurePreserving_fst).integrable one_le_two |>.norm
        refine (hy.const_mul (∑ s : S, |d s * a 0|)).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _) |>.trans (Finset.sum_le_sum
          fun s _ ↦ ?_))
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn _ s),
          show W (eqv.symm (p, ωrest)) s * |d s| * (|a 0| * |p.1|) =
            W (eqv.symm (p, ωrest)) s * (|d s * a 0| * |p.1|) by rw [abs_mul]; ring]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hW_le_one _ s)
      have hf2_pt_int :
          Integrable (fun p : ℝ × RuelleGaussState k B' ↦ f2 (p, ωrest)) μ₀ := by
        have hm : Measurable (fun p : ℝ × RuelleGaussState k B' ↦ f2 (p, ωrest)) := by
          refine Finset.measurable_sum _ fun s _ ↦ ?_
          have hWs :
              Measurable (fun p : ℝ × RuelleGaussState k B' ↦ W (eqv.symm (p, ωrest)) s) :=
            (hmeasW s).comp (eqv.symm.measurable.comp (measurable_id.prodMk measurable_const))
          exact ((hWs.mul measurable_const).mul
            ((measurable_leafField B' a' (α_of s).2).comp measurable_snd))
        have hlf (s : S) : Integrable (fun p : ℝ × RuelleGaussState k B' ↦
            |d s| * |leafField a' p.2 (α_of s).2|) μ₀ := by
          have hg := (hasGaussianLaw_leafField (V := Unit) (B := B') a'
            (fun _ ↦ (α_of s).2)).eval ()
          have h2 := (hg.memLp_two.comp_measurePreserving (measurePreserving_snd
            (μ := gaussianReal 0 1) (ν := ruelleGaussMeasure k B'))).integrable one_le_two
          exact h2.norm.const_mul |d s|
        refine (integrable_finsetSum Finset.univ fun s _ ↦ hlf s).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _) |>.trans (Finset.sum_le_sum
          fun s _ ↦ ?_))
        rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn _ s), mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hW_le_one _ s)
      have hfR1_int : Integrable fR1 μ₀ := by
        have hm : Measurable fR1 := by
          have hWs (s : S_j) : Measurable (fun p : ℝ × RuelleGaussState k B' ↦
              W (eqv.symm (p, ωrest)) s.1) :=
            (hmeasW s.1).comp (eqv.symm.measurable.comp (measurable_id.prodMk measurable_const))
          exact (Finset.measurable_sum _ fun s _ ↦ (hWs s).mul measurable_const).sub
            (Finset.measurable_sum _ fun s _ ↦ Finset.measurable_sum _ fun t _ ↦
              (((hWs s).mul (hWs t)).mul measurable_const).mul measurable_const)
        let M1 : ℝ := (∑ s : S_j, (d s.1 * a 0) ^ 2) +
          ∑ s : S_j, ∑ t : S_j, |d s.1 * a 0| * |d t.1 * a 0|
        refine Integrable.of_bound hm.aestronglyMeasurable M1 (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hW_nn _ s.1), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_left (sq_nonneg _) (hW_le_one _ s.1)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn _ s.1), abs_of_nonneg (hW_nn _ t.1)]
          have h1 : W (eqv.symm (p, ωrest)) s.1 * W (eqv.symm (p, ωrest)) t.1 ≤ 1 :=
            (mul_le_mul_of_nonneg_right (hW_le_one _ s.1) (hW_nn _ t.1)).trans
              (by simpa using hW_le_one _ t.1)
          calc W (eqv.symm (p, ωrest)) s.1 * W (eqv.symm (p, ωrest)) t.1 *
                |d s.1 * a 0| * |d t.1 * a 0|
              = (W (eqv.symm (p, ωrest)) s.1 * W (eqv.symm (p, ωrest)) t.1) *
                  (|d s.1 * a 0| * |d t.1 * a 0|) := by ring
            _ ≤ 1 * (|d s.1 * a 0| * |d t.1 * a 0|) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = |d s.1 * a 0| * |d t.1 * a 0| := one_mul _
      have hfR2_int : Integrable fR2 μ₀ := by
        have hm : Measurable fR2 := by
          have hWs (s : S_j) : Measurable (fun p : ℝ × RuelleGaussState k B' ↦
              W (eqv.symm (p, ωrest)) s.1) :=
            (hmeasW s.1).comp (eqv.symm.measurable.comp (measurable_id.prodMk measurable_const))
          exact (Finset.measurable_sum _ fun s _ ↦ ((hWs s).mul measurable_const).mul
            measurable_const).sub (Finset.measurable_sum _ fun s _ ↦ Finset.measurable_sum _
              fun t _ ↦ ((((hWs s).mul (hWs t)).mul measurable_const).mul
                measurable_const).mul measurable_const)
        let M2 : ℝ := (∑ s : S_j, d s.1 ^ 2 * |leafCov a' (α_of s.1).2 (α_of s.1).2|) +
          ∑ s : S_j, ∑ t : S_j, |d s.1| * |d t.1| * |leafCov a' (α_of s.1).2 (α_of t.1).2|
        refine Integrable.of_bound hm.aestronglyMeasurable M2 (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn _ s.1), abs_of_nonneg (sq_nonneg _), mul_assoc]
          exact mul_le_of_le_one_left (by positivity) (hW_le_one _ s.1)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn _ s.1),
            abs_of_nonneg (hW_nn _ t.1)]
          have h1 : W (eqv.symm (p, ωrest)) s.1 * W (eqv.symm (p, ωrest)) t.1 ≤ 1 :=
            (mul_le_mul_of_nonneg_right (hW_le_one _ s.1) (hW_nn _ t.1)).trans
              (by simpa using hW_le_one _ t.1)
          calc W (eqv.symm (p, ωrest)) s.1 * W (eqv.symm (p, ωrest)) t.1 *
                |d s.1| * |d t.1| * |leafCov a' (α_of s.1).2 (α_of t.1).2|
              = (W (eqv.symm (p, ωrest)) s.1 * W (eqv.symm (p, ωrest)) t.1) *
                  (|d s.1| * |d t.1| * |leafCov a' (α_of s.1).2 (α_of t.1).2|) := by ring
            _ ≤ 1 * (|d s.1| * |d t.1| * |leafCov a' (α_of s.1).2 (α_of t.1).2|) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = |d s.1| * |d t.1| * |leafCov a' (α_of s.1).2 (α_of t.1).2| := one_mul _
      have hint1 : (∫ p : ℝ × RuelleGaussState k B', f1 (p, ωrest) ∂μ₀) =
          ∫ p : ℝ × RuelleGaussState k B', fR1 p ∂μ₀ := by
        rw [integral_prod_symm _ hf1_pt_int, integral_prod_symm _ hfR1_int]
        refine integral_congr_ae (ae_of_all _ fun ωG' ↦ ?_)
        have hstep := gaussianReal_ibp_single_coord hc_j hC_other_nn hne_j
          (fun s : S_j ↦ b s.1 + d s.1 * leafField a' ωG' (α_of s.1).2)
          (fun s : S_j ↦ d s.1 * a 0)
        calc ∫ y, f1 ((y, ωG'), ωrest) ∂gaussianReal 0 1
            = ∫ y, (∑ s : S_j,
                (c_j s * Real.exp ((b s.1 + d s.1 * leafField a' ωG' (α_of s.1).2) +
                  (d s.1 * a 0) * y) /
                (C_other + ∑ t : S_j, c_j t * Real.exp
                  ((b t.1 + d t.1 * leafField a' ωG' (α_of t.1).2) + (d t.1 * a 0) * y))) *
                (d s.1 * a 0) * y) ∂gaussianReal 0 1 := by
              congr 1; ext y; exact hf1_eq (y, ωG')
          _ = ∫ y, fR1 (y, ωG') ∂gaussianReal 0 1 := by
              rw [hstep]
              congr 1; ext y
              dsimp only [fR1]
              congr 1
              · refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [hW_split y ωG' s]
                simp_rw [show ∀ t : S_j,
                  b t.1 + d t.1 * (a 0 * y + leafField a' ωG' (α_of t.1).2) =
                    (b t.1 + d t.1 * leafField a' ωG' (α_of t.1).2) + (d t.1 * a 0) * y by
                  intro t; ring]
              · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
                rw [hW_split y ωG' s, hW_split y ωG' t]
                simp_rw [show ∀ u : S_j,
                  b u.1 + d u.1 * (a 0 * y + leafField a' ωG' (α_of u.1).2) =
                    (b u.1 + d u.1 * leafField a' ωG' (α_of u.1).2) + (d u.1 * a 0) * y by
                  intro u; ring]
      have hint2 : (∫ p : ℝ × RuelleGaussState k B', f2 (p, ωrest) ∂μ₀) =
          ∫ p : ℝ × RuelleGaussState k B', fR2 p ∂μ₀ := by
        rw [integral_prod _ hf2_pt_int, integral_prod _ hfR2_int]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have hstep := ruelleGauss_ibp_aux B' a' S_j inferInstance c_j hc_j C_other hC_other_nn
          hne_j (fun s : S_j ↦ b s.1 + d s.1 * (a 0 * y)) (fun s : S_j ↦ d s.1)
          (fun s : S_j ↦ (α_of s.1).2)
        calc ∫ ωG', f2 ((y, ωG'), ωrest) ∂ruelleGaussMeasure k B'
            = ∫ ωG', (∑ s : S_j,
                ruelleGaussW B' a' c_j C_other (fun t ↦ b t.1 + d t.1 * (a 0 * y))
                  (fun t ↦ d t.1) (fun t ↦ (α_of t.1).2) ωG' s *
                  d s.1 * leafField a' ωG' (α_of s.1).2) ∂ruelleGaussMeasure k B' := by
              congr 1; ext ωG'; exact hf2_eq (y, ωG')
          _ = ∫ ωG', fR2 (y, ωG') ∂ruelleGaussMeasure k B' := by
              rw [hstep]
              congr 1; ext ωG'
              dsimp only [fR2]
              congr 1
              · refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [hW_split y ωG' s]
                dsimp only [ruelleGaussW, ruelleGaussZ]
                simp_rw [show ∀ t : S_j,
                  b t.1 + d t.1 * (a 0 * y) + d t.1 * leafField a' ωG' (α_of t.1).2 =
                    b t.1 + d t.1 * (a 0 * y + leafField a' ωG' (α_of t.1).2) by
                  intro t; ring]
              · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
                rw [hW_split y ωG' s, hW_split y ωG' t]
                dsimp only [ruelleGaussW, ruelleGaussZ]
                simp_rw [show ∀ u : S_j,
                  b u.1 + d u.1 * (a 0 * y) + d u.1 * leafField a' ωG' (α_of u.1).2 =
                    b u.1 + d u.1 * (a 0 * y + leafField a' ωG' (α_of u.1).2) by
                  intro u; ring]
      dsimp only
      rw [hint1, hint2, ← integral_add hfR1_int hfR2_int]
      congr 1; ext p; exact (hfR_eq p).symm
    have hsplit_rhs :
        (∑ j : Fin (B 0),
          ∫ ωG,
            (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
              ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
                  W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t))
            ∂ruelleGaussMeasure (k + 1) B) =
          ∫ ωG,
            (∑ s : S, W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
              ∑ s : S, ∑ t : S, W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t))
            ∂ruelleGaussMeasure (k + 1) B := by
      have hRj (j : Fin (B 0)) : Integrable (fun ωG : RuelleGaussState (k + 1) B ↦
          ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
          ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
            ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
              W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t))
          (ruelleGaussMeasure (k + 1) B) := by
        have hm : Measurable (fun ωG : RuelleGaussState (k + 1) B ↦
            ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
              W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
            ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
              ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
                W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t)) :=
          (Finset.measurable_sum _ fun s _ ↦ ((hmeasW s).mul measurable_const).mul
            measurable_const).sub (Finset.measurable_sum _ fun s _ ↦ Finset.measurable_sum _
              fun t _ ↦ ((((hmeasW s).mul (hmeasW t)).mul measurable_const).mul
                measurable_const).mul measurable_const)
        let M : ℝ := (∑ s : S, d s ^ 2 * |leafCov a (α_of s) (α_of s)|) +
          ∑ s : S, ∑ t : S, |d s| * |d t| * |leafCov a (α_of s) (α_of t)|
        refine ruelleGauss_integrable_of_bound (k + 1) B hm.aestronglyMeasurable M fun ωG ↦ ?_
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ abs_nonneg _)).trans (Finset.sum_le_sum fun s _ ↦ ?_))
          rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn ωG s), abs_of_nonneg (sq_nonneg _), mul_assoc]
          exact mul_le_of_le_one_left (by positivity) (hW_le_one ωG s)
        · refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
            Finset.abs_sum_le_sum_abs _ _)).trans
            (((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
              (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _))).trans
              (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_))
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn ωG s),
            abs_of_nonneg (hW_nn ωG t)]
          have h1 : W ωG s * W ωG t ≤ 1 :=
            (mul_le_mul_of_nonneg_right (hW_le_one ωG s) (hW_nn ωG t)).trans
              (by simpa using hW_le_one ωG t)
          calc W ωG s * W ωG t * |d s| * |d t| * |leafCov a (α_of s) (α_of t)|
              = (W ωG s * W ωG t) * (|d s| * |d t| * |leafCov a (α_of s) (α_of t)|) := by ring
            _ ≤ 1 * (|d s| * |d t| * |leafCov a (α_of s) (α_of t)|) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = |d s| * |d t| * |leafCov a (α_of s) (α_of t)| := one_mul _
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hRj j]
      congr 1; ext ωG
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_fiberwise Finset.univ (fun s : S ↦ (α_of s).1)]
      · rw [← Finset.sum_fiberwise Finset.univ (fun s : S ↦ (α_of s).1)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsj : (α_of s).1 = j := (Finset.mem_filter.mp hs).2
        rw [← Finset.sum_fiberwise Finset.univ (fun t : S ↦ (α_of t).1)]
        symm
        refine Finset.sum_eq_single j (fun j' _ hj' ↦ ?_)
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have htj : (α_of t).1 = j' := (Finset.mem_filter.mp ht).2
        have hne_st : (α_of s).1 ≠ (α_of t).1 := by rw [hsj, htj]; exact hj'.symm
        rw [leafCov_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_st), mul_zero]
    rw [hsplit_lhs]
    calc (∑ j : Fin (B 0), _)
        = ∑ j : Fin (B 0), ∫ ωG,
            (∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                W ωG s * d s ^ 2 * leafCov a (α_of s) (α_of s) -
              ∑ s ∈ Finset.univ.filter (fun s : S ↦ (α_of s).1 = j),
                ∑ t ∈ Finset.univ.filter (fun t : S ↦ (α_of t).1 = j),
                  W ωG s * W ωG t * d s * d t * leafCov a (α_of s) (α_of t))
            ∂ruelleGaussMeasure (k + 1) B :=
          Finset.sum_congr rfl fun j _ ↦ hsplit_j j
      _ = _ := hsplit_rhs

/-- Gaussian integration by parts on `ruelleGaussMeasure k B` for linear-Gaussian Gibbs
models. -/
theorem ruelleGauss_ibp_logWeightedSumExp
    {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    {S : Type*} [Fintype S] {c : S → ℝ} (hc : ∀ s, 0 ≤ c s)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hne : 0 < C₀ ∨ ∃ s, 0 < c s)
    (b d : S → ℝ) (α_of : S → RuelleLeaf k B) :
    (∫ ωG : RuelleGaussState k B,
        (∑ s : S, ruelleGaussW B a c C₀ b d α_of ωG s * d s * leafField a ωG (α_of s))
        ∂ruelleGaussMeasure k B) =
      ∫ ωG : RuelleGaussState k B,
        (∑ s : S, ruelleGaussW B a c C₀ b d α_of ωG s * d s ^ 2 *
            leafCov a (α_of s) (α_of s) -
          ∑ s : S, ∑ t : S, ruelleGaussW B a c C₀ b d α_of ωG s *
            ruelleGaussW B a c C₀ b d α_of ωG t * d s * d t * leafCov a (α_of s) (α_of t))
        ∂ruelleGaussMeasure k B :=
  ruelleGauss_ibp_aux B a S inferInstance c hc C₀ hC₀ hne b d α_of

/-- Product-measure Gaussian integration by parts on `Fin N → RuelleGaussState k B`. -/
theorem ruelleGauss_pi_ibp_logWeightedSumExp
    {N k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    {S : Type*} [Fintype S] {c : S → ℝ} (hc : ∀ s, 0 ≤ c s)
    (hne : ∃ s, 0 < c s) (b : S → ℝ) (d : Fin N → S → ℝ)
    (α_of : Fin N → S → RuelleLeaf k B) :
    let μ : Measure (Fin N → RuelleGaussState k B) := Measure.pi fun _ ↦ ruelleGaussMeasure k B
    let Z : (Fin N → RuelleGaussState k B) → ℝ := fun ω ↦
      ∑ s : S, c s * Real.exp (b s + ∑ i : Fin N, d i s * leafField a (ω i) (α_of i s))
    let W : (Fin N → RuelleGaussState k B) → S → ℝ := fun ω s ↦
      c s * Real.exp (b s + ∑ i : Fin N, d i s * leafField a (ω i) (α_of i s)) / Z ω
    (∫ ω, (∑ s : S, W ω s * ∑ i : Fin N, d i s * leafField a (ω i) (α_of i s)) ∂μ) =
      ∫ ω,
        (∑ s : S, W ω s * ∑ i : Fin N, d i s ^ 2 * leafCov a (α_of i s) (α_of i s) -
          ∑ s : S, ∑ t : S, W ω s * W ω t *
            ∑ i : Fin N, d i s * d i t * leafCov a (α_of i s) (α_of i t)) ∂μ := by
  classical
  intro μ Z W
  obtain ⟨s₀, hs₀⟩ := hne
  have hZ_pos (ω : Fin N → RuelleGaussState k B) : 0 < Z ω := by
    have h1 := mul_pos hs₀
      (Real.exp_pos (b s₀ + ∑ i : Fin N, d i s₀ * leafField a (ω i) (α_of i s₀)))
    have h2 := Finset.single_le_sum (f := fun s : S ↦ c s * Real.exp
      (b s + ∑ i : Fin N, d i s * leafField a (ω i) (α_of i s)))
      (fun s _ ↦ mul_nonneg (hc s) (Real.exp_pos _).le) (Finset.mem_univ s₀)
    linarith
  have hW_nn (ω : Fin N → RuelleGaussState k B) (s : S) : 0 ≤ W ω s :=
    div_nonneg (mul_nonneg (hc s) (Real.exp_pos _).le) (hZ_pos ω).le
  have hW_sum (ω : Fin N → RuelleGaussState k B) : ∑ s : S, W ω s = 1 := by
    simp_rw [W, ← Finset.sum_div]
    exact div_self (hZ_pos ω).ne'
  have hW_le_one (ω : Fin N → RuelleGaussState k B) (s : S) : W ω s ≤ 1 :=
    (Finset.single_le_sum (fun t _ ↦ hW_nn ω t) (Finset.mem_univ s)).trans_eq (hW_sum ω)
  have hmeasW (s : S) : Measurable (fun ω ↦ W ω s) := by
    have hterm (t : S) : Measurable (fun ω : Fin N → RuelleGaussState k B ↦
        c t * Real.exp (b t + ∑ i : Fin N, d i t * leafField a (ω i) (α_of i t))) :=
      measurable_const.mul (Real.measurable_exp.comp (measurable_const.add (Finset.measurable_sum _
        fun i _ ↦ measurable_const.mul ((measurable_leafField B a (α_of i t)).comp
          (measurable_pi_apply i)))))
    exact (hterm s).div (Finset.measurable_sum _ fun t _ ↦ hterm t)
  have hL_int (i : Fin N) : Integrable (fun ω : Fin N → RuelleGaussState k B ↦
      ∑ s : S, W ω s * (d i s * leafField a (ω i) (α_of i s)))
      (Measure.pi fun _ ↦ ruelleGaussMeasure k B) := by
    refine integrable_finsetSum _ fun s _ ↦ ?_
    have h1 : Integrable (fun ω : Fin N → RuelleGaussState k B ↦
        leafField a (ω i) (α_of i s)) (Measure.pi fun _ ↦ ruelleGaussMeasure k B) := by
      have hmp_ev := measurePreserving_eval (fun _ : Fin N ↦ ruelleGaussMeasure k B) i
      have hg := (hasGaussianLaw_leafField (V := Unit) (B := B) a
        (fun _ ↦ α_of i s)).eval ()
      exact (hg.memLp_two.comp_measurePreserving hmp_ev).integrable one_le_two
    refine (h1.norm.const_mul |d i s|).mono'
      (((hmeasW s).mul (measurable_const.mul ((measurable_leafField B a (α_of i s)).comp
        (measurable_pi_apply i)))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    simp_rw [Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn ω s)]
    exact mul_le_of_le_one_left (by positivity) (hW_le_one ω s)
  have hR_int (i : Fin N) : Integrable (fun ω : Fin N → RuelleGaussState k B ↦
      ∑ s : S, W ω s * d i s ^ 2 * leafCov a (α_of i s) (α_of i s) -
      ∑ s : S, ∑ t : S, W ω s * W ω t * d i s * d i t * leafCov a (α_of i s) (α_of i t))
      (Measure.pi fun _ ↦ ruelleGaussMeasure k B) := by
    have hm : Measurable (fun ω : Fin N → RuelleGaussState k B ↦
        ∑ s : S, W ω s * d i s ^ 2 * leafCov a (α_of i s) (α_of i s) -
        ∑ s : S, ∑ t : S, W ω s * W ω t * d i s * d i t *
          leafCov a (α_of i s) (α_of i t)) :=
      (Finset.measurable_sum _ fun s _ ↦ ((hmeasW s).mul measurable_const).mul
        measurable_const).sub (Finset.measurable_sum _ fun s _ ↦ Finset.measurable_sum _
          fun t _ ↦ ((((hmeasW s).mul (hmeasW t)).mul measurable_const).mul
            measurable_const).mul measurable_const)
    let M : ℝ := (∑ s : S, d i s ^ 2 * |leafCov a (α_of i s) (α_of i s)|) +
      ∑ s : S, ∑ t : S, |d i s| * |d i t| * |leafCov a (α_of i s) (α_of i t)|
    refine Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn ω s), abs_of_nonneg (sq_nonneg _), mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (hW_le_one ω s)
    · refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
        Finset.abs_sum_le_sum_abs _ _)).trans (Finset.sum_le_sum fun s _ ↦
        Finset.sum_le_sum fun t _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn ω s),
        abs_of_nonneg (hW_nn ω t)]
      have h1 : W ω s * W ω t ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hW_le_one ω s) (hW_nn ω t)).trans
          (by simpa using hW_le_one ω t)
      calc W ω s * W ω t * |d i s| * |d i t| * |leafCov a (α_of i s) (α_of i t)|
          = (W ω s * W ω t) * (|d i s| * |d i t| * |leafCov a (α_of i s) (α_of i t)|) := by ring
        _ ≤ 1 * (|d i s| * |d i t| * |leafCov a (α_of i s) (α_of i t)|) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = |d i s| * |d i t| * |leafCov a (α_of i s) (α_of i t)| := one_mul _
  have hcoord (i : Fin N) :
      (∫ ω, (∑ s : S, W ω s * (d i s * leafField a (ω i) (α_of i s))) ∂μ) =
        ∫ ω,
          (∑ s : S, W ω s * d i s ^ 2 * leafCov a (α_of i s) (α_of i s) -
            ∑ s : S, ∑ t : S, W ω s * W ω t * d i s * d i t *
              leafCov a (α_of i s) (α_of i t)) ∂μ := by
    let eqv := piSplitCoord (E := RuelleGaussState k B) i
    let μG := ruelleGaussMeasure k B
    let μrest : Measure ({j : Fin N // j ≠ i} → RuelleGaussState k B) :=
      Measure.pi fun _ ↦ μG
    have hmp : MeasurePreserving eqv μ (μG.prod μrest) := measurePreserving_piSplitCoord μG i
    let fL : RuelleGaussState k B × ({j : Fin N // j ≠ i} → RuelleGaussState k B) → ℝ :=
      fun p ↦ ∑ s : S, W (eqv.symm p) s * (d i s * leafField a p.1 (α_of i s))
    let fR : RuelleGaussState k B × ({j : Fin N // j ≠ i} → RuelleGaussState k B) → ℝ :=
      fun p ↦ ∑ s : S, W (eqv.symm p) s * d i s ^ 2 * leafCov a (α_of i s) (α_of i s) -
        ∑ s : S, ∑ t : S, W (eqv.symm p) s * W (eqv.symm p) t * d i s * d i t *
          leafCov a (α_of i s) (α_of i t)
    have heqL : (fun ω : Fin N → RuelleGaussState k B ↦
        ∑ s : S, W ω s * (d i s * leafField a (ω i) (α_of i s))) =
        fun ω ↦ fL (eqv ω) := by
      ext ω; simp only [fL, eqv.symm_apply_apply]; rfl
    have heqR : (fun ω : Fin N → RuelleGaussState k B ↦
        ∑ s : S, W ω s * d i s ^ 2 * leafCov a (α_of i s) (α_of i s) -
        ∑ s : S, ∑ t : S, W ω s * W ω t * d i s * d i t *
          leafCov a (α_of i s) (α_of i t)) =
        fun ω ↦ fR (eqv ω) := by
      ext ω; simp only [fR, eqv.symm_apply_apply]
    rw [heqL, heqR, hmp.integral_comp eqv.measurableEmbedding fL,
      hmp.integral_comp eqv.measurableEmbedding fR]
    have hfL_int : Integrable fL (μG.prod μrest) := by
      have hli : Integrable (fun ω ↦ fL (eqv ω)) μ := by rw [← heqL]; exact hL_int i
      exact (hmp.integrable_comp_emb eqv.measurableEmbedding).mp hli
    have hfR_int : Integrable fR (μG.prod μrest) := by
      have hri : Integrable (fun ω ↦ fR (eqv ω)) μ := by rw [← heqR]; exact hR_int i
      exact (hmp.integrable_comp_emb eqv.measurableEmbedding).mp hri
    rw [integral_prod_symm _ hfL_int, integral_prod_symm _ hfR_int]
    refine integral_congr_ae (ae_of_all _ fun ωrest ↦ ?_)
    let b_i : S → ℝ := fun s ↦ b s +
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i),
        if h : j = i then 0 else d j s * leafField a (ωrest ⟨j, h⟩) (α_of j s)
    have hW_eq (ωG : RuelleGaussState k B) (s : S) :
        W (eqv.symm (ωG, ωrest)) s = ruelleGaussW B a c 0 b_i (d i) (α_of i) ωG s := by
      have hexp (t : S) :
          b t + ∑ j : Fin N, d j t * leafField a (eqv.symm (ωG, ωrest) j) (α_of j t) =
            b_i t + d i t * leafField a ωG (α_of i t) := by
        have hsum_j :
            (∑ j : Fin N, d j t * leafField a (eqv.symm (ωG, ωrest) j) (α_of j t)) =
            d i t * leafField a ωG (α_of i t) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i),
                if h : j = i then 0 else d j t * leafField a (ωrest ⟨j, h⟩) (α_of j t) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          rw [piSplitCoord_symm_self i ωG ωrest]
          congr 1
          have hfil : Finset.univ.erase i = Finset.univ.filter (fun j : Fin N ↦ j ≠ i) := by
            ext j; simp [Finset.mem_erase, ne_comm]
          rw [hfil]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_filter.mp hj).2
          rw [piSplitCoord_symm_ne i ωG ωrest hji]
          simp [hji]
        rw [hsum_j]; dsimp only [b_i]; ring
      dsimp only [W, Z, ruelleGaussW, ruelleGaussZ]
      simp_rw [hexp, zero_add]
    have hibp := ruelleGauss_ibp_logWeightedSumExp
      B a hc le_rfl (Or.inr ⟨s₀, hs₀⟩) b_i (d i) (α_of i)
    calc ∫ ωG, fL (ωG, ωrest) ∂μG
        = ∫ ωG, (∑ s : S, ruelleGaussW B a c 0 b_i (d i) (α_of i) ωG s * d i s *
            leafField a ωG (α_of i s)) ∂μG := by
          congr 1; ext ωG; dsimp only [fL]
          refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hW_eq ωG s]; ring
      _ = _ := hibp
      _ = ∫ ωG, fR (ωG, ωrest) ∂μG := by
          congr 1; ext ωG; dsimp only [fR]
          congr 1
          · refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hW_eq ωG s]
          · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hW_eq ωG s, hW_eq ωG t]
  calc ∫ ω, (∑ s : S, W ω s * ∑ i : Fin N, d i s * leafField a (ω i) (α_of i s)) ∂μ
      = ∑ i : Fin N,
          ∫ ω, (∑ s : S, W ω s * (d i s * leafField a (ω i) (α_of i s))) ∂μ := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hL_int i]
        congr 1; ext ω
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i : Fin N, ∫ ω,
          (∑ s : S, W ω s * d i s ^ 2 * leafCov a (α_of i s) (α_of i s) -
            ∑ s : S, ∑ t : S, W ω s * W ω t * d i s * d i t *
              leafCov a (α_of i s) (α_of i t)) ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = _ := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hR_int i]
        congr 1; ext ω
        rw [Finset.sum_sub_distrib]
        congr 1
        · simp_rw [Finset.mul_sum, ← mul_assoc]
          exact Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp_rw [Finset.mul_sum, ← mul_assoc]

end RuelleGaussIBP

section TruncatedCovBounds

/-- Identity `ξ_K(r) - r * ξ'_K(r) + θ_K(r) = 0` for the truncated mixed $p$-spin covariance. -/
lemma pSpinCovSeries_sub_deriv_add_theta_eq_zero (β : ℕ → ℝ) (K : ℕ) (r : ℝ) :
    pSpinCovSeries (βTrunc K β) r - r * pSpinCovDeriv (βTrunc K β) r +
      pSpinCovTheta (βTrunc K β) r = 0 := by
  rw [pSpinCovTheta_def]
  ring

private lemma monomial_sub_tangent_nonneg_of_nonneg {p : ℕ} (hp : 2 ≤ p)
    {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    0 ≤ r ^ p - q ^ p - (p : ℝ) * q ^ (p - 1) * (r - q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hpow : r ^ (m + 2) - q ^ (m + 2) =
      (r - q) * ∑ j ∈ Finset.range (m + 2), r ^ j * q ^ (m + 1 - j) := by
    have hmul := geom_sum₂_mul r q (m + 2)
    have hsum : ∑ i ∈ Finset.range (m + 2), r ^ i * q ^ (m + 2 - 1 - i) =
        ∑ j ∈ Finset.range (m + 2), r ^ j * q ^ (m + 1 - j) := rfl
    rw [hsum] at hmul
    linarith [mul_comm (r - q) (∑ j ∈ Finset.range (m + 2), r ^ j * q ^ (m + 1 - j))]
  have htan : ((m + 2 : ℕ) : ℝ) * q ^ (m + 1) * (r - q) =
      (r - q) * ∑ j ∈ Finset.range (m + 2), q ^ (m + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [show m + 2 - 1 = m + 1 by omega, hpow, htan, ← mul_sub, ← Finset.sum_sub_distrib]
  rcases le_total q r with hqr | hrq
  · refine mul_nonneg (sub_nonneg.mpr hqr) (Finset.sum_nonneg fun j hj ↦ ?_)
    have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hq_eq : q ^ (m + 1) = q ^ j * q ^ (m + 1 - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [hq_eq, sub_nonneg]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqr j) (pow_nonneg hq _)
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hrq) (Finset.sum_nonpos fun j hj ↦ ?_)
    have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hq_eq : q ^ (m + 1) = q ^ j * q ^ (m + 1 - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [hq_eq, sub_nonpos]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrq j) (pow_nonneg hq _)

private lemma neg_max_le_monomial_sub_tangent {p : ℕ} (hp : 2 ≤ p)
    {r q : ℝ} (hr1 : -1 ≤ r) (hq0 : 0 ≤ q) :
    -max 0 (-r) ≤ r ^ p - q ^ p - (p : ℝ) * q ^ (p - 1) * (r - q) := by
  by_cases hr : 0 ≤ r
  · rw [max_eq_left (neg_nonpos.mpr hr), neg_zero]
    exact monomial_sub_tangent_nonneg_of_nonneg hp hr hq0
  · push Not at hr
    rw [max_eq_right (neg_nonneg.mpr hr.le), neg_neg]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
    have h1 : 0 ≤ ((m + 1 : ℕ) : ℝ) * q ^ (m + 2) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)
    have h2 : 0 ≤ ((m + 2 : ℕ) : ℝ) * q ^ (m + 1) * (-r) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (neg_nonneg.mpr hr.le)
    have hrp : r ≤ r ^ (m + 2) := by
      have hnr_nn : 0 ≤ -r := neg_nonneg.mpr hr.le
      have hnr_le : -r ≤ 1 := by linarith
      have hpow_le : (-r) ^ (m + 2) ≤ -r := by
        have h := pow_le_pow_of_le_one hnr_nn hnr_le (by omega : 1 ≤ m + 2)
        simpa using h
      have habs : |r ^ (m + 2)| ≤ -r := by
        rw [abs_pow, abs_of_neg hr]
        exact hpow_le
      have hle : r ≤ -|r ^ (m + 2)| := by linarith
      exact hle.trans (neg_abs_le (r ^ (m + 2)))
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    have hid : r ^ (m + 2) - q ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * q ^ (m + 1) * (r - q) =
        r ^ (m + 2) + ((m + 1 : ℕ) : ℝ) * q ^ (m + 2) +
          ((m + 2 : ℕ) : ℝ) * q ^ (m + 1) * (-r) := by
      push_cast; ring
    linarith

/-- Lower bound for the Guerra derivative remainder on `[-1, 1] × [0, 1]` without assuming global
convexity of `ξ_K`. -/
lemma neg_cov_mul_max_le_pSpinCovSeries_βTrunc_sub_tangent (β : ℕ → ℝ) (K : ℕ)
    {r q : ℝ} (hr1 : -1 ≤ r) (_hr2 : r ≤ 1) (hq0 : 0 ≤ q) :
    -(pSpinCovSeries (βTrunc K β) 1 * max 0 (-r)) ≤
      pSpinCovSeries (βTrunc K β) r - pSpinCovSeries (βTrunc K β) q -
        pSpinCovDeriv (βTrunc K β) q * (r - q) := by
  have hsum_cov (x : ℝ) :
      pSpinCovSeries (βTrunc K β) x = ∑ k : Fin K, (β (k.1 + 2)) ^ 2 * x ^ (k.1 + 2) := by
    rw [pSpinCovSeries_def]
    have hzero : ∀ k ∉ Finset.range K,
        (βTrunc K β (k + 2)) ^ 2 * x ^ (k + 2) = 0 := fun k hk ↦ by
      have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
      simp [βTrunc_def, hk']
    have hts : (∑' k : ℕ, (βTrunc K β (k + 2)) ^ 2 * x ^ (k + 2)) =
        ∑ k ∈ Finset.range K, (βTrunc K β (k + 2)) ^ 2 * x ^ (k + 2) :=
      tsum_eq_sum hzero
    rw [hts, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (β (k + 2)) ^ 2 * x ^ (k + 2)) K]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  have hsum_der (x : ℝ) :
      pSpinCovDeriv (βTrunc K β) x =
        ∑ k : Fin K, ((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 * x ^ (k.1 + 1) := by
    rw [pSpinCovDeriv_def]
    have hzero : ∀ k ∉ Finset.range K,
        ((k + 2 : ℕ) : ℝ) * (βTrunc K β (k + 2)) ^ 2 * x ^ (k + 1) = 0 := fun k hk ↦ by
      have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
      simp [βTrunc_def, hk']
    have hts : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (βTrunc K β (k + 2)) ^ 2 * x ^ (k + 1)) =
        ∑ k ∈ Finset.range K,
          ((k + 2 : ℕ) : ℝ) * (βTrunc K β (k + 2)) ^ 2 * x ^ (k + 1) :=
      tsum_eq_sum hzero
    rw [hts, Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * x ^ (k + 1)) K]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  rw [hsum_cov 1, hsum_cov r, hsum_cov q, hsum_der q]
  simp_rw [one_pow, mul_one]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hterm := neg_max_le_monomial_sub_tangent (p := k.1 + 2) (by omega) hr1 hq0
  have hsub : k.1 + 2 - 1 = k.1 + 1 := by omega
  rw [hsub] at hterm
  have hm := mul_le_mul_of_nonneg_left hterm (sq_nonneg (β (k.1 + 2)))
  calc -(β (k.1 + 2) ^ 2 * max 0 (-r))
      = β (k.1 + 2) ^ 2 * -max 0 (-r) := by ring
    _ ≤ β (k.1 + 2) ^ 2 * (r ^ (k.1 + 2) - q ^ (k.1 + 2) -
          ((k.1 + 2 : ℕ) : ℝ) * q ^ (k.1 + 1) * (r - q)) := hm
    _ = β (k.1 + 2) ^ 2 * r ^ (k.1 + 2) - β (k.1 + 2) ^ 2 * q ^ (k.1 + 2) -
          ((k.1 + 2 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * q ^ (k.1 + 1) * (r - q) := by ring

end TruncatedCovBounds

end ProbabilityTheory
