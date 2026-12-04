module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BivariatePolynomial
public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellBishop
public import TauCeti.Analysis.Complex.LeviForm

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Homogeneous Strictly Plurisubharmonic Perturbation without Harmonic Lines

Constructs a `C^2` (and `C^∞` away from `0`) real-homogeneous plurisubharmonic perturbation `G`
of degree `2 * k` (`1 ≤ k`) strictly below a given smooth `2 * k`-homogeneous plurisubharmonic
function `P : ℂ^{m+1} → ℝ` without harmonic complex lines through `0`, with uniform radial gap
`G z' + η_G * ‖z'‖ ^ (2 * k) ≤ P z'` and strict Levi lower bound
`c_G * ‖z'‖ ^ (2 * k - 2) * ‖v'‖ ^ 2 ≤ (TauCeti.leviForm G z' v' v').re`.

This implements Part I of Noell's homogeneous bumping theorem via backward induction along the
Levi-degeneracy stratification (`NoellStratify`) using the Bishop-disc obstruction (`NoellBishop`).

## Main declarations

* `Complex.exists_strictly_psh_homogeneous_perturbation`: Part I of Noell's homogeneous PSH
  bumping theorem, yielding both the strictly PSH homogeneous perturbation `G` and
  `IsBumpableHomogeneousPSH (m + 1) k P`.
-/

open Set Metric Filter Topology Matrix
open scoped BigOperators ContDiff NNReal ENNReal ComplexConjugate

namespace Complex

public section

private lemma inv_norm_smul_scale {n : ℕ} {t : ℝ} (ht : 0 < t)
    (w : EuclideanSpace ℂ (Fin n)) :
    ‖t • w‖⁻¹ • (t • w) = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
  congr 1
  field_simp

/-- Lower bound on `Re L_{h_δ}` on the unit sphere, factored out to keep proof contexts small. -/
private lemma stratum_h_levi_lb {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → EuclideanSpace ℂ (Fin n) → ℝ)
    (hg_sm : ∀ j, ContDiffOn ℝ ∞ (g j) ({0}ᶜ))
    {M_d C_c : ℝ} (hMd1 : 1 ≤ M_d)
    (B₂ : ι → ℝ) (hB₂_nn : ∀ j, 0 ≤ B₂ j)
    (hB₂ : ∀ j, ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖fderiv ℝ (fderiv ℝ (g j)) z‖ ≤ B₂ j)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hd_le : (∑ j : ι, (g j z) ^ 2) ≤ M_d) (v : EuclideanSpace ℂ (Fin n)) :
    let d_f : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ∑ j : ι, (g j w) ^ 2
    let S_f : ℝ := ∑ j : ι, ((fderiv ℝ (g j) z v) ^ 2 + (fderiv ℝ (g j) z (Complex.I • v)) ^ 2)
    let C_g2 : ℝ := ∑ j : ι, (1 / 2) * B₂ j
    ((fderiv ℝ d_f z v) ^ 2 + (fderiv ℝ d_f z (Complex.I • v)) ^ 2 ≤ 4 * (δ + d_f z) * S_f) ∧
    ((3 / 16 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) * S_f -
        (3 / 2 : ℝ) * (2 * M_d) ^ (1 / 4 : ℝ) * C_g2 * ‖v‖ ^ 2 ≤
      (TauCeti.leviForm (fun w ↦ (δ + d_f w) ^ (3 / 4 : ℝ) - C_c) z v v).re) := by
  classical
  dsimp only
  let d_f : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ∑ j : ι, (g j w) ^ 2
  let S_f : ℝ := ∑ j : ι, ((fderiv ℝ (g j) z v) ^ 2 + (fderiv ℝ (g j) z (Complex.I • v)) ^ 2)
  let C_g2 : ℝ := ∑ j : ι, (1 / 2) * B₂ j
  have hopen : IsOpen ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ) := isOpen_compl_singleton
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz
  have hd_sm : ContDiffOn ℝ ∞ d_f ({0}ᶜ) := ContDiffOn.sum fun j _ ↦ (hg_sm j).pow 2
  have hd_at : ContDiffAt ℝ 2 d_f z := (hd_sm.contDiffAt (hopen.mem_nhds hz_ne)).of_le (by simp)
  have hd_nn : 0 ≤ d_f z := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hpos_d : 0 < δ + d_f z := by linarith
  have hle_2Md : δ + d_f z ≤ 2 * M_d := by linarith
  have hLd_eq : (TauCeti.leviForm d_f z v v).re =
      (1 / 2) * S_f + 2 * ∑ j : ι, g j z * (TauCeti.leviForm (g j) z v v).re := by
    have hfn_sum : d_f = ∑ j : ι, (fun w ↦ (g j w) ^ 2) := by ext w; simp [d_f]
    rw [hfn_sum, TauCeti.leviForm_sum Finset.univ fun j _ ↦
      (((hg_sm j).pow 2).contDiffAt (hopen.mem_nhds hz_ne)).of_le (by simp)]
    simp only [LinearMap.sum_apply, Complex.re_sum]
    have hterm : ∀ j : ι, (TauCeti.leviForm (fun w ↦ (g j w) ^ 2) z v v).re =
        2 * g j z * (TauCeti.leviForm (g j) z v v).re +
          (1 / 2) * ((fderiv ℝ (g j) z v) ^ 2 + (fderiv ℝ (g j) z (Complex.I • v)) ^ 2) :=
      fun j ↦ by
        have hsq : (fun w ↦ (g j w) ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ g j := rfl
        have hsq_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) (g j z) := (contDiff_id.pow 2).contDiffAt
        rw [hsq, re_leviForm_scalar_comp_apply (φ := fun t : ℝ ↦ t ^ 2) (f := g j) hsq_c2
          (((hg_sm j).contDiffAt (hopen.mem_nhds hz_ne)).of_le (by simp))]
        have hd1 : deriv (fun t : ℝ ↦ t ^ 2) (g j z) = 2 * g j z := by simp
        have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) (g j z) = 2 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have h1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := funext fun t ↦ by simp
          rw [h1]
          have h2 := ((hasDerivAt_id (g j z)).const_mul (2 : ℝ)).deriv
          rwa [mul_one] at h2
        rw [hd1, hd2]; ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, S_f]
    have hassoc : ∀ j : ι, 2 * g j z * (TauCeti.leviForm (g j) z v v).re =
        2 * (g j z * (TauCeti.leviForm (g j) z v v).re) := fun j ↦ by ring
    simp_rw [hassoc, ← Finset.mul_sum]
    ring
  have hDd_eq : ∀ w, fderiv ℝ d_f z w = ∑ j : ι, 2 * g j z * fderiv ℝ (g j) z w := fun w ↦ by
    have hfd : HasFDerivAt d_f (∑ j : ι, (2 * g j z) • fderiv ℝ (g j) z) z := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hj_fd :=
        (((hg_sm j).contDiffAt (hopen.mem_nhds hz_ne)).differentiableAt (by simp)).hasFDerivAt
      have hmul := hj_fd.mul hj_fd
      have hfn : (fun w ↦ (g j w) ^ 2) = fun w ↦ g j w * g j w := funext fun w ↦ sq (g j w)
      have hder : (2 * g j z) • fderiv ℝ (g j) z =
          g j z • fderiv ℝ (g j) z + g j z • fderiv ℝ (g j) z := by
        ext u; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      rw [hfn, hder]
      exact hmul
    rw [hfd.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  have hDd_sq : (fderiv ℝ d_f z v) ^ 2 + (fderiv ℝ d_f z (Complex.I • v)) ^ 2 ≤
      4 * (δ + d_f z) * S_f := by
    have hcs1 : (fderiv ℝ d_f z v) ^ 2 ≤ 4 * d_f z * ∑ j : ι, (fderiv ℝ (g j) z v) ^ 2 := by
      rw [hDd_eq v]
      have hfactor : (∑ j : ι, 2 * g j z * fderiv ℝ (g j) z v) =
          2 * ∑ j : ι, g j z * fderiv ℝ (g j) z v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor, mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun j ↦ g j z) (fun j ↦ fderiv ℝ (g j) z v)
      linarith
    have hcs2 : (fderiv ℝ d_f z (Complex.I • v)) ^ 2 ≤
        4 * d_f z * ∑ j : ι, (fderiv ℝ (g j) z (Complex.I • v)) ^ 2 := by
      rw [hDd_eq (Complex.I • v)]
      have hfactor : (∑ j : ι, 2 * g j z * fderiv ℝ (g j) z (Complex.I • v)) =
          2 * ∑ j : ι, g j z * fderiv ℝ (g j) z (Complex.I • v) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor, mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun j ↦ g j z) (fun j ↦ fderiv ℝ (g j) z (Complex.I • v))
      linarith
    have hSf_nn : 0 ≤ S_f := Finset.sum_nonneg fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    calc (fderiv ℝ d_f z v) ^ 2 + (fderiv ℝ d_f z (Complex.I • v)) ^ 2
        ≤ 4 * d_f z * S_f := by simp only [S_f, Finset.sum_add_distrib, mul_add]; linarith
      _ ≤ 4 * (δ + d_f z) * S_f := by nlinarith
  refine ⟨hDd_sq, ?_⟩
  obtain ⟨hφ_c2, hφ_d1, hφ_d2⟩ := phi_delta_derivs hδ (C_c := C_c) hd_nn
  have hcomp : (fun w ↦ (δ + d_f w) ^ (3 / 4 : ℝ) - C_c) =
      (fun s : ℝ ↦ (δ + s) ^ (3 / 4 : ℝ) - C_c) ∘ d_f := rfl
  rw [hcomp, re_leviForm_scalar_comp_apply hφ_c2 hd_at, hφ_d1, hφ_d2, hLd_eq]
  have hpow_comb : (δ + d_f z) ^ (-5 / 4 : ℝ) * (δ + d_f z) = (δ + d_f z) ^ (-1 / 4 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (δ + d_f z)]
    rw [← Real.rpow_add hpos_d]; norm_num
  have hneg_bd : -(3 / 64 : ℝ) * (δ + d_f z) ^ (-5 / 4 : ℝ) *
      ((fderiv ℝ d_f z v) ^ 2 + (fderiv ℝ d_f z (Complex.I • v)) ^ 2) ≥
      -(3 / 16 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) * S_f := by
    have h1 : (δ + d_f z) ^ (-5 / 4 : ℝ) *
        ((fderiv ℝ d_f z v) ^ 2 + (fderiv ℝ d_f z (Complex.I • v)) ^ 2) ≤
        4 * (δ + d_f z) ^ (-1 / 4 : ℝ) * S_f := by
      calc (δ + d_f z) ^ (-5 / 4 : ℝ) *
            ((fderiv ℝ d_f z v) ^ 2 + (fderiv ℝ d_f z (Complex.I • v)) ^ 2)
          ≤ (δ + d_f z) ^ (-5 / 4 : ℝ) * (4 * (δ + d_f z) * S_f) :=
            mul_le_mul_of_nonneg_left hDd_sq (Real.rpow_nonneg hpos_d.le _)
        _ = 4 * ((δ + d_f z) ^ (-5 / 4 : ℝ) * (δ + d_f z)) * S_f := by ring
        _ = 4 * (δ + d_f z) ^ (-1 / 4 : ℝ) * S_f := by rw [hpow_comb]
    linarith
  have herr_bd : |(3 / 2 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) *
      ∑ j : ι, g j z * (TauCeti.leviForm (g j) z v v).re| ≤
      (3 / 2 : ℝ) * (2 * M_d) ^ (1 / 4 : ℝ) * C_g2 * ‖v‖ ^ 2 := by
    have hsum_abs : |∑ j : ι, g j z * (TauCeti.leviForm (g j) z v v).re| ≤
        (δ + d_f z) ^ (1 / 2 : ℝ) * C_g2 * ‖v‖ ^ 2 := by
      calc |∑ j : ι, g j z * (TauCeti.leviForm (g j) z v v).re|
          ≤ ∑ j : ι, |g j z * (TauCeti.leviForm (g j) z v v).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : ι, (δ + d_f z) ^ (1 / 2 : ℝ) * ((1 / 2) * B₂ j * ‖v‖ ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hgj : |g j z| ≤ (δ + d_f z) ^ (1 / 2 : ℝ) := by
              have hsq_le : (g j z) ^ 2 ≤ δ + d_f z := by
                have hle : (g j z) ^ 2 ≤ d_f z :=
                  Finset.single_le_sum (fun i _ ↦ sq_nonneg (g i z)) (Finset.mem_univ j)
                linarith
              calc |g j z| = Real.sqrt ((g j z) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ Real.sqrt (δ + d_f z) := Real.sqrt_le_sqrt hsq_le
                _ = (δ + d_f z) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
            have hLg : |(TauCeti.leviForm (g j) z v v).re| ≤ (1 / 2) * B₂ j * ‖v‖ ^ 2 :=
              (abs_re_leviForm_le_half_norm (g j) z v).trans (by
                have := hB₂ j z hz; gcongr)
            exact mul_le_mul hgj hLg (abs_nonneg _) (Real.rpow_nonneg hpos_d.le _)
        _ = (δ + d_f z) ^ (1 / 2 : ℝ) * C_g2 * ‖v‖ ^ 2 := by
            simp only [C_g2, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    have hCg2_nn : 0 ≤ C_g2 := Finset.sum_nonneg fun j _ ↦ mul_nonneg (by norm_num) (hB₂_nn j)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ))]
    calc (3 / 2 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) *
          |∑ j : ι, g j z * (TauCeti.leviForm (g j) z v v).re|
        ≤ (3 / 2 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) *
            ((δ + d_f z) ^ (1 / 2 : ℝ) * C_g2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = (3 / 2 : ℝ) * ((δ + d_f z) ^ (-1 / 4 : ℝ) * (δ + d_f z) ^ (1 / 2 : ℝ)) *
            C_g2 * ‖v‖ ^ 2 := by ring
      _ = (3 / 2 : ℝ) * (δ + d_f z) ^ (1 / 4 : ℝ) * C_g2 * ‖v‖ ^ 2 := by
          rw [← Real.rpow_add hpos_d]; norm_num
      _ ≤ (3 / 2 : ℝ) * (2 * M_d) ^ (1 / 4 : ℝ) * C_g2 * ‖v‖ ^ 2 := by
          have := Real.rpow_le_rpow hpos_d.le hle_2Md (by norm_num : (0 : ℝ) ≤ 1 / 4)
          gcongr
  have herr_lo := (abs_le.mp herr_bd).1
  linarith

/-- Uniform stratum-level perturbation family `ϕ_δ` for a finite list of defining polynomials,
with explicit universal two-sided sphere bounds `A_lo ≤ -(ϕ δ z) ≤ (20 / 3) * A_lo` (independent of
`δ ∈ (0, 1]`). -/
theorem exists_stratum_perturbation_family_bounded {n k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial (Fin (2 * n)) ℝ) :
    let g : ι → EuclideanSpace ℂ (Fin n) → ℝ :=
      fun j w ↦ MvPolynomial.eval (realCoordsCLE n (‖w‖⁻¹ • w)) (f j)
    let d_f : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ∑ j : ι, (g j w) ^ 2
    let S_f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ :=
      fun z v ↦ ∑ j : ι, ((fderiv ℝ (g j) z v) ^ 2 + (fderiv ℝ (g j) z (Complex.I • v)) ^ 2)
    ∃ (C_glob A_lo : ℝ) (ϕ : ℝ → EuclideanSpace ℂ (Fin n) → ℝ),
      0 ≤ C_glob ∧ 0 < A_lo ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ContDiffOn ℝ ∞ (ϕ δ) ({0}ᶜ) ∧
        IsRealHomogeneous n (2 * k : ℝ) (ϕ δ) ∧
        (∀ w, ϕ δ w ≤ 0) ∧
        (∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          A_lo ≤ -(ϕ δ z) ∧ -(ϕ δ z) ≤ (20 / 3 : ℝ) * A_lo) ∧
        (∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ v,
          (3 / 16 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) * S_f z v - C_glob * ‖v‖ ^ 2 ≤
            (TauCeti.leviForm (ϕ δ) z v v).re)) := by
  classical
  dsimp only
  let g : ι → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun j w ↦ MvPolynomial.eval (realCoordsCLE n (‖w‖⁻¹ • w)) (f j)
  let d_f : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ∑ j : ι, (g j w) ^ 2
  let S_f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun z v ↦ ∑ j : ι, ((fderiv ℝ (g j) z v) ^ 2 + (fderiv ℝ (g j) z (Complex.I • v)) ^ 2)
  have hopen : IsOpen ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ) := isOpen_compl_singleton
  have hS_sub : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ ({0}ᶜ) := fun u hu h0 ↦ by
    subst h0; simp at hu
  have hSph_cpct : IsCompact (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1
  have hg_sm : ∀ j : ι, ContDiffOn ℝ ∞ (g j) ({0}ᶜ) := fun j ↦
    (contDiff_eval_mvPoly (f j)).comp_contDiffOn
      ((realCoordsCLE n).toContinuousLinearMap.contDiff.comp_contDiffOn
        (contDiffOn_inv_norm_smul n))
  have hd_sm : ContDiffOn ℝ ∞ d_f ({0}ᶜ) := ContDiffOn.sum fun j _ ↦ (hg_sm j).pow 2
  have hd_nn : ∀ w, 0 ≤ d_f w := fun w ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hd_hom0 : ∀ t : ℝ, 0 < t → ∀ w, d_f (t • w) = d_f w := fun t ht w ↦
    Finset.sum_congr rfl fun j _ ↦ by simp only [g, inv_norm_smul_scale ht]
  obtain ⟨M₀, hM₀⟩ := hSph_cpct.exists_bound_of_continuousOn (hd_sm.continuousOn.mono hS_sub)
  let M_d : ℝ := max M₀ 1
  have hMd1 : 1 ≤ M_d := le_max_right _ _
  have hMd_pos : 0 < M_d := by linarith
  have h2Md_nn : 0 ≤ 2 * M_d := by linarith
  have hd_le_Md : ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1, d_f z ≤ M_d := fun z hz ↦
    (le_abs_self (d_f z)).trans ((Real.norm_eq_abs _ ▸ hM₀ z hz).trans (le_max_left _ _))
  have hC1_ex : ∀ j : ι, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ‖fderiv ℝ (g j) z‖ ≤ B := fun j ↦ by
    have hcont : ContinuousOn (fderiv ℝ (g j)) ({0}ᶜ) :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen hopen (n := (0 : ℕ))).mp
        ((hg_sm j).of_le (by simp))).2.2.continuousOn
    obtain ⟨B, hB⟩ := hSph_cpct.exists_bound_of_continuousOn (hcont.mono hS_sub)
    exact ⟨max B 0, le_max_right _ _, fun z hz ↦ (hB z hz).trans (le_max_left _ _)⟩
  have hC2_ex : ∀ j : ι, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ‖fderiv ℝ (fderiv ℝ (g j)) z‖ ≤ B := fun j ↦ by
    have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ (g j)) ({0}ᶜ) :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen hopen (n := (1 : ℕ))).mp
        ((hg_sm j).of_le (by simp))).2.2
    have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ (g j))) ({0}ᶜ) :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen hopen (n := (0 : ℕ))).mp hfd_c1).2.2.continuousOn
    obtain ⟨B, hB⟩ := hSph_cpct.exists_bound_of_continuousOn (hcont.mono hS_sub)
    exact ⟨max B 0, le_max_right _ _, fun z hz ↦ (hB z hz).trans (le_max_left _ _)⟩
  choose B₁ hB₁_nn hB₁ using hC1_ex
  choose B₂ hB₂_nn hB₂ using hC2_ex
  let C_g1 : ℝ := ∑ j : ι, 2 * (B₁ j) ^ 2
  let C_g2 : ℝ := ∑ j : ι, (1 / 2) * B₂ j
  have hCg1_nn : 0 ≤ C_g1 := Finset.sum_nonneg fun j _ ↦ by positivity
  have hCg2_nn : 0 ≤ C_g2 := Finset.sum_nonneg fun j _ ↦ mul_nonneg (by norm_num) (hB₂_nn j)
  let C_c : ℝ := 2 * M_d ^ (3 / 4 : ℝ)
  have hCc_nn : 0 ≤ C_c := by positivity
  let h_fn : ℝ → EuclideanSpace ℂ (Fin n) → ℝ := fun δ w ↦ (δ + d_f w) ^ (3 / 4 : ℝ) - C_c
  let ϕ : ℝ → EuclideanSpace ℂ (Fin n) → ℝ := fun δ w ↦ ‖w‖ ^ (2 * k) * h_fn δ w
  let C_glob : ℝ :=
    (3 / 2 : ℝ) * (2 * M_d) ^ (1 / 4 : ℝ) * C_g2 +
      C_c * (k : ℝ) ^ 2 +
      2 * (k : ℝ) ^ 2 +
      (9 / 16 : ℝ) * (2 * M_d) ^ (1 / 2 : ℝ) * C_g1
  have hCglob_nn : 0 ≤ C_glob := by positivity
  have h2k_ne : 2 * k ≠ 0 := by omega
  have h2k_cast : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast; rfl
  let A_lo : ℝ := (3 / 10 : ℝ) * M_d ^ (3 / 4 : ℝ)
  have hAlo_pos : 0 < A_lo := mul_pos (by norm_num) (Real.rpow_pos_of_pos hMd_pos _)
  refine ⟨C_glob, A_lo, ϕ, hCglob_nn, hAlo_pos, fun δ hδ hδ1 ↦ ?_⟩
  have hh_sm : ContDiffOn ℝ ∞ (h_fn δ) ({0}ᶜ) := by
    have hpow : ContDiffOn ℝ ∞ (fun w ↦ (δ + d_f w) ^ (3 / 4 : ℝ)) ({0}ᶜ) := fun w hw ↦ by
      have hne : δ + d_f w ≠ 0 := by linarith [hd_nn w]
      exact ((Real.contDiffAt_rpow_const_of_ne (p := (3 / 4 : ℝ)) hne).comp w
        (contDiffAt_const.add (hd_sm.contDiffAt (hopen.mem_nhds hw)))).contDiffWithinAt
    exact hpow.sub contDiffOn_const
  have hnorm_sm : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ (2 * k)) := by
    have hcomp : (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ (2 * k)) =
        (fun t : ℝ ↦ t ^ k) ∘ (fun w ↦ ‖w‖ ^ 2) := by ext w; simp [← pow_mul]
    rw [hcomp]
    exact (contDiff_id.pow k).comp (contDiff_norm_sq_euclidean n)
  have hϕ_sm : ContDiffOn ℝ ∞ (ϕ δ) ({0}ᶜ) := hnorm_sm.contDiffOn.mul hh_sm
  have hϕ_hom : IsRealHomogeneous n (2 * k : ℝ) (ϕ δ) := fun t ht w ↦ by
    dsimp only [ϕ]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [zero_smul, norm_zero, zero_pow h2k_ne, zero_mul, Real.zero_rpow (by positivity),
        zero_mul]
    · have hh_t : h_fn δ (t • w) = h_fn δ w := by simp only [h_fn, hd_hom0 t ht_pos w]
      rw [norm_smul, Real.norm_of_nonneg ht, mul_pow, hh_t, h2k_cast, Real.rpow_natCast]
      ring
  have h2_rpow_le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 17 / 10 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num : (0 : ℝ) ≤ 17 / 10) ?_
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hh_nonpos_sph : ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      -C_c ≤ h_fn δ z ∧ h_fn δ z ≤ -A_lo := fun z hz ↦ by
    have hle1 : δ + d_f z ≤ 2 * M_d := by linarith [hd_le_Md z hz]
    have hpow_le : (δ + d_f z) ^ (3 / 4 : ℝ) ≤ (17 / 10 : ℝ) * M_d ^ (3 / 4 : ℝ) := by
      calc (δ + d_f z) ^ (3 / 4 : ℝ) ≤ (2 * M_d) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by linarith [hd_nn z]) hle1 (by norm_num)
        _ = (2 : ℝ) ^ (3 / 4 : ℝ) * M_d ^ (3 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) hMd_pos.le
        _ ≤ (17 / 10 : ℝ) * M_d ^ (3 / 4 : ℝ) := by gcongr
    have hpow_nn : 0 ≤ (δ + d_f z) ^ (3 / 4 : ℝ) :=
      Real.rpow_nonneg (by linarith [hd_nn z]) _
    exact ⟨by simp only [h_fn]; linarith, by simp only [h_fn, C_c, A_lo]; linarith⟩
  have hϕ_nonpos : ∀ w, ϕ δ w ≤ 0 := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; simp only [ϕ, norm_zero, zero_pow h2k_ne, zero_mul, le_refl]
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hu : (‖w‖⁻¹ • w) ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hheq : h_fn δ w = h_fn δ (‖w‖⁻¹ • w) := by
        simp only [h_fn, hd_hom0 ‖w‖⁻¹ (inv_pos.mpr hpos) w]
      rw [show ϕ δ w = ‖w‖ ^ (2 * k) * h_fn δ (‖w‖⁻¹ • w) by simp only [ϕ, hheq]]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hpos.le _)
        ((hh_nonpos_sph _ hu).2.trans (by linarith))
  have hϕ_sph_bds : ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      A_lo ≤ -(ϕ δ z) ∧ -(ϕ δ z) ≤ (20 / 3 : ℝ) * A_lo := fun z hz ↦ by
    have hnorm1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hpeq : ϕ δ z = h_fn δ z := by simp only [ϕ, hnorm1, one_pow, one_mul]
    rw [hpeq]
    have hbd := hh_nonpos_sph z hz
    have hCc_eq : C_c = (20 / 3 : ℝ) * A_lo := by dsimp only [C_c, A_lo]; ring
    exact ⟨by linarith, by linarith⟩
  refine ⟨hϕ_sm, hϕ_hom, hϕ_nonpos, hϕ_sph_bds, fun z hz v ↦ ?_⟩
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hz_ne : z ≠ 0 := hS_sub hz
  have hd_at : ContDiffAt ℝ 2 d_f z := (hd_sm.contDiffAt (hopen.mem_nhds hz_ne)).of_le (by simp)
  have hh_at : ContDiffAt ℝ 2 (h_fn δ) z :=
    (hh_sm.contDiffAt (hopen.mem_nhds hz_ne)).of_le (by simp)
  have hnorm_at : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ (2 * k)) z :=
    (hnorm_sm.of_le (by simp)).contDiffAt
  have hpos_d : 0 < δ + d_f z := by linarith [hd_nn z]
  have hle_2Md : δ + d_f z ≤ 2 * M_d := by linarith [hd_le_Md z hz]
  obtain ⟨hDd_sq, hLh_ge⟩ := stratum_h_levi_lb g hg_sm hMd1 B₂ hB₂_nn hB₂ hδ hδ1 hz
    (hd_le_Md z hz) v (C_c := C_c)
  have hSf_le : S_f z v ≤ C_g1 * ‖v‖ ^ 2 := by
    simp only [S_f, C_g1, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : |fderiv ℝ (g j) z v| ≤ B₁ j * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (g j) z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hB₁ j z hz) (norm_nonneg v))
    have h2 : |fderiv ℝ (g j) z (Complex.I • v)| ≤ B₁ j * ‖v‖ := by
      have hIv : ‖Complex.I • v‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (g j) z).le_opNorm _).trans (by
        rw [hIv]; exact mul_le_mul_of_nonneg_right (hB₁ j z hz) (norm_nonneg v))
    have h1s : (fderiv ℝ (g j) z v) ^ 2 ≤ (B₁ j * ‖v‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2s : (fderiv ℝ (g j) z (Complex.I • v)) ^ 2 ≤ (B₁ j * ‖v‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith [show (B₁ j * ‖v‖) ^ 2 = (B₁ j) ^ 2 * ‖v‖ ^ 2 by ring]
  have hterm2 : -C_c * (k : ℝ) ^ 2 * ‖v‖ ^ 2 ≤
      h_fn δ z * (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin n) ↦
        ‖w‖ ^ (2 * k)) z v v).re := by
    have hbn := re_leviForm_norm_even_pow_bounds
      ((contDiff_norm_sq_euclidean n).of_le (by simp)) hk z v
    have hLnorm_le :
        (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ (2 * k)) z v v).re ≤
          (k : ℝ) ^ 2 * ‖v‖ ^ 2 := by simpa [hz_norm] using hbn.2
    have hLnorm_nn : 0 ≤
        (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ (2 * k)) z v v).re :=
      le_trans (by positivity) hbn.1
    have h1 :
        -C_c * (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ (2 * k)) z v v).re ≤
          h_fn δ z * (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin n) ↦
            ‖w‖ ^ (2 * k)) z v v).re :=
      mul_le_mul_of_nonneg_right (hh_nonpos_sph z hz).1 hLnorm_nn
    nlinarith
  have hDn_bd : ∀ w, |fderiv ℝ (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖u‖ ^ (2 * k)) z w| ≤
      2 * (k : ℝ) * ‖w‖ := fun w ↦ by
    rw [(hasFDerivAt_norm_even_pow_complex hk z).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
      smul_eq_mul, hz_norm, one_pow, mul_one, abs_mul]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (Nat.cast_nonneg k)]
    calc 2 * (k : ℝ) * |(inner ℂ z w).re|
        ≤ 2 * (k : ℝ) * ‖inner ℂ z w‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ ≤ 2 * (k : ℝ) * (‖z‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm z w) (by positivity)
      _ = 2 * (k : ℝ) * ‖w‖ := by rw [hz_norm, one_mul]
  obtain ⟨hφ_c2, hφ_d1, _⟩ := phi_delta_derivs hδ (C_c := C_c) (hd_nn z)
  have hDh_eq : ∀ w, fderiv ℝ (h_fn δ) z w =
      (3 / 4 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) * fderiv ℝ d_f z w := fun w ↦ by
    have hcomp : h_fn δ = (fun s : ℝ ↦ (δ + s) ^ (3 / 4 : ℝ) - C_c) ∘ d_f := rfl
    have hfd_d := (hd_at.differentiableAt (by norm_num)).hasFDerivAt
    have hfd_φ : HasDerivAt (fun s : ℝ ↦ (δ + s) ^ (3 / 4 : ℝ) - C_c)
        ((3 / 4 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ)) (d_f z) := by
      rw [← hφ_d1]; exact (hφ_c2.differentiableAt (by norm_num)).hasDerivAt
    rw [hcomp, (hfd_φ.comp_hasFDerivAt z hfd_d).fderiv]
    simp only [smul_apply, smul_eq_mul]
  have hDh_sq : (fderiv ℝ (h_fn δ) z v) ^ 2 + (fderiv ℝ (h_fn δ) z (Complex.I • v)) ^ 2 ≤
      (9 / 4 : ℝ) * (2 * M_d) ^ (1 / 2 : ℝ) * C_g1 * ‖v‖ ^ 2 := by
    rw [hDh_eq v, hDh_eq (Complex.I • v)]
    have hsq_rpow : ((δ + d_f z) ^ (-1 / 4 : ℝ)) ^ 2 = (δ + d_f z) ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos_d.le]; norm_num
    have hcomb : (δ + d_f z) ^ (-1 / 2 : ℝ) * (δ + d_f z) = (δ + d_f z) ^ (1 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (δ + d_f z)]
      rw [← Real.rpow_add hpos_d]; norm_num
    calc ((3 / 4 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) * fderiv ℝ d_f z v) ^ 2 +
          ((3 / 4 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) * fderiv ℝ d_f z (Complex.I • v)) ^ 2
        = (9 / 16 : ℝ) * ((δ + d_f z) ^ (-1 / 4 : ℝ)) ^ 2 *
            ((fderiv ℝ d_f z v) ^ 2 + (fderiv ℝ d_f z (Complex.I • v)) ^ 2) := by ring
      _ = (9 / 16 : ℝ) * (δ + d_f z) ^ (-1 / 2 : ℝ) *
            ((fderiv ℝ d_f z v) ^ 2 + (fderiv ℝ d_f z (Complex.I • v)) ^ 2) := by rw [hsq_rpow]
      _ ≤ (9 / 16 : ℝ) * (δ + d_f z) ^ (-1 / 2 : ℝ) * (4 * (δ + d_f z) * S_f z v) :=
          mul_le_mul_of_nonneg_left hDd_sq (by positivity)
      _ = (9 / 4 : ℝ) * ((δ + d_f z) ^ (-1 / 2 : ℝ) * (δ + d_f z)) * S_f z v := by ring
      _ = (9 / 4 : ℝ) * (δ + d_f z) ^ (1 / 2 : ℝ) * S_f z v := by rw [hcomb]
      _ ≤ (9 / 4 : ℝ) * (2 * M_d) ^ (1 / 2 : ℝ) * (C_g1 * ‖v‖ ^ 2) := by
          have h1 := Real.rpow_le_rpow hpos_d.le hle_2Md (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have hSf_nn : 0 ≤ S_f z v := Finset.sum_nonneg fun j _ ↦
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          have h2 : (9 / 4 : ℝ) * (δ + d_f z) ^ (1 / 2 : ℝ) * S_f z v ≤
              (9 / 4 : ℝ) * (2 * M_d) ^ (1 / 2 : ℝ) * S_f z v := by gcongr
          have h3 : (9 / 4 : ℝ) * (2 * M_d) ^ (1 / 2 : ℝ) * S_f z v ≤
              (9 / 4 : ℝ) * (2 * M_d) ^ (1 / 2 : ℝ) * (C_g1 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hSf_le (by positivity)
          exact h2.trans h3
      _ = (9 / 4 : ℝ) * (2 * M_d) ^ (1 / 2 : ℝ) * C_g1 * ‖v‖ ^ 2 := by ring
  let a₁ := fderiv ℝ (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖u‖ ^ (2 * k)) z v
  let a₂ := fderiv ℝ (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖u‖ ^ (2 * k)) z (Complex.I • v)
  let b₁ := fderiv ℝ (h_fn δ) z v
  let b₂ := fderiv ℝ (h_fn δ) z (Complex.I • v)
  have hDn_sq : a₁ ^ 2 + a₂ ^ 2 ≤ 8 * (k : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    have h1 : a₁ ^ 2 ≤ (2 * (k : ℝ) * ‖v‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hDn_bd v) 2
    have h2 : a₂ ^ 2 ≤ (2 * (k : ℝ) * ‖v‖) ^ 2 := by
      have hIv : ‖Complex.I • v‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hIv] using hDn_bd (Complex.I • v)) 2
    linarith [show (2 * (k : ℝ) * ‖v‖) ^ 2 = 4 * (k : ℝ) ^ 2 * ‖v‖ ^ 2 by ring]
  have hcross : -((2 * (k : ℝ) ^ 2 + (9 / 16 : ℝ) * (2 * M_d) ^ (1 / 2 : ℝ) * C_g1) * ‖v‖ ^ 2) ≤
      (1 / 2) * (a₁ * b₁ + a₂ * b₂) := by
    have h1 : 0 ≤ (a₁ + b₁) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (a₂ + b₂) ^ 2 := sq_nonneg _
    have h3 : b₁ ^ 2 + b₂ ^ 2 ≤ (9 / 4 : ℝ) * (2 * M_d) ^ (1 / 2 : ℝ) * C_g1 * ‖v‖ ^ 2 := hDh_sq
    linarith
  have hmul_levi := re_leviForm_mul_apply hnorm_at hh_at v
  rw [hz_norm, one_pow, one_mul] at hmul_levi
  have hphi_eq : (TauCeti.leviForm (ϕ δ) z v v).re =
      (TauCeti.leviForm (h_fn δ) z v v).re +
        h_fn δ z * (TauCeti.leviForm (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖u‖ ^ (2 * k)) z v v).re +
        (1 / 2) * (a₁ * b₁ + a₂ * b₂) := hmul_levi
  rw [hphi_eq]
  have hLh : (3 / 16 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) * S_f z v -
      (3 / 2 : ℝ) * (2 * M_d) ^ (1 / 4 : ℝ) * C_g2 * ‖v‖ ^ 2 ≤
      (TauCeti.leviForm (h_fn δ) z v v).re := hLh_ge
  dsimp only [C_glob]
  linarith

private lemma exists_stratum_perturbation_family {n k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial (Fin (2 * n)) ℝ) :
    let g : ι → EuclideanSpace ℂ (Fin n) → ℝ :=
      fun j w ↦ MvPolynomial.eval (realCoordsCLE n (‖w‖⁻¹ • w)) (f j)
    let d_f : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ∑ j : ι, (g j w) ^ 2
    let S_f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ :=
      fun z v ↦ ∑ j : ι, ((fderiv ℝ (g j) z v) ^ 2 + (fderiv ℝ (g j) z (Complex.I • v)) ^ 2)
    ∃ (C_glob : ℝ) (ϕ : ℝ → EuclideanSpace ℂ (Fin n) → ℝ),
      0 ≤ C_glob ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ContDiffOn ℝ ∞ (ϕ δ) ({0}ᶜ) ∧
        IsRealHomogeneous n (2 * k : ℝ) (ϕ δ) ∧
        (∀ w, ϕ δ w ≤ 0) ∧
        (∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ v,
          (3 / 16 : ℝ) * (δ + d_f z) ^ (-1 / 4 : ℝ) * S_f z v - C_glob * ‖v‖ ^ 2 ≤
            (TauCeti.leviForm (ϕ δ) z v v).re)) := by
  obtain ⟨C_glob, _, ϕ, hC, _, hprops⟩ := exists_stratum_perturbation_family_bounded hk f
  exact ⟨C_glob, ϕ, hC, fun δ hδ hδ1 ↦
    let ⟨h1, h2, h3, _, h5⟩ := hprops δ hδ hδ1; ⟨h1, h2, h3, h5⟩⟩

private lemma exists_strictly_psh_hom_deg_two {m : ℕ}
    {P : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z' ↦ (P z' : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous (m + 1) (2 * (1 : ℕ) : ℝ) P)
    (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine (m + 1) P v) :
    ∃ (G : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (η_G c_G : ℝ),
      0 < η_G ∧ 0 < c_G ∧ ContDiff ℝ 2 G ∧ ContDiffOn ℝ ∞ G ({0}ᶜ) ∧
      IsRealHomogeneous (m + 1) (2 * (1 : ℕ) : ℝ) G ∧
      IsPlurisubharmonicOn (fun z' ↦ (G z' : EReal)) univ ∧
      (∀ z', G z' + η_G * ‖z'‖ ^ (2 * 1) ≤ P z') ∧
      (∀ z' v', c_G * ‖z'‖ ^ (2 * 1 - 2) * ‖v'‖ ^ 2 ≤ (TauCeti.leviForm G z' v' v').re) := by
  have hP_c2 : ContDiff ℝ 2 P := hP_sm.of_le (by simp)
  have hP_hom2 : IsRealHomogeneous (m + 1) ((2 : ℕ) : ℝ) P := by simpa using hP_hom
  have hL_const : ∀ z v, (TauCeti.leviForm P z v v).re = (TauCeti.leviForm P 0 v v).re := by
    intro z v
    by_cases hz : z = 0
    · subst hz; rfl
    · have hcont : Continuous (fun t : ℝ ↦ (TauCeti.leviForm P (t • z) v v).re) :=
        continuousOn_univ.mp ((re_leviForm_continuous_pair isOpen_univ hP_c2.contDiffOn).comp
          (((continuous_id (X := ℝ)).smul continuous_const).prodMk continuous_const).continuousOn
          (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩))
      have hlim1 : Tendsto (fun t : ℝ ↦ (TauCeti.leviForm P (t • z) v v).re) (𝓝[>] (0 : ℝ))
          (𝓝 ((TauCeti.leviForm P 0 v v).re)) := by
        have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa only [zero_smul] using h0
      have hev : (fun t : ℝ ↦ (TauCeti.leviForm P (t • z) v v).re) =ᶠ[𝓝[>] (0 : ℝ)]
          fun _ ↦ (TauCeti.leviForm P z v v).re := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [mem_Ioi] at ht
        simpa using re_leviForm_hom_smul (n := m + 1) (d := 2) le_rfl hP_c2.contDiffOn hP_hom2
          ht hz v
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim1
  have hL_nn : ∀ z v, 0 ≤ (TauCeti.leviForm P z v v).re := fun z v ↦
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hP_c2.contDiffOn).1
      hP_psh z (mem_univ z) v
  have hL_pos : ∀ v ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
      0 < (TauCeti.leviForm P 0 v v).re := by
    intro v hv
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv; norm_num at hv
    by_contra hle
    have h0 : (TauCeti.leviForm P 0 v v).re = 0 := le_antisymm (not_lt.mp hle) (hL_nn 0 v)
    have hharm : IsHarmonicOnComplexLine (m + 1) P v := by
      have hline_sm : ContDiff ℝ 2 (fun ζ : ℂ ↦ P (ζ • v)) :=
        hP_c2.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v).restrictScalars ℝ).contDiff
      have hL_line : ∀ ζ w : ℂ, (TauCeti.leviForm (fun ξ : ℂ ↦ P (ξ • v)) ζ w w).re = 0 := by
        intro ζ w
        let L : ℂ →L[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
        have hcomp : (fun ξ : ℂ ↦ P (ξ • v)) = P ∘ L := rfl
        rw [hcomp, TauCeti.leviForm_comp_apply (g := L) hP_c2.contDiffAt L.contDiff.contDiffAt,
          L.fderiv]
        have hLw : L w = w • v := by simp [L]
        rw [hLw, LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul,
          hL_const, h0, mul_zero]
      refine ⟨hv_ne,
        (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hline_sm.contDiffOn).2
          fun ζ _ w ↦ (hL_line ζ w).ge,
        (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hline_sm.neg.contDiffOn).2
          fun ζ _ w ↦ ?_⟩
      change 0 ≤ (TauCeti.leviForm (-(fun ξ : ℂ ↦ P (ξ • v))) ζ w w).re
      rw [TauCeti.leviForm_neg, LinearMap.neg_apply, LinearMap.neg_apply, Complex.neg_re,
        hL_line ζ w, neg_zero]
    exact hno_harm v hharm
  have hS_ne : (sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 (1 : ℂ), by simp⟩
  have hL0_cont : Continuous (fun v : EuclideanSpace ℂ (Fin (m + 1)) ↦
      (TauCeti.leviForm P 0 v v).re) :=
    continuousOn_univ.mp ((re_leviForm_continuous_pair isOpen_univ hP_c2.contDiffOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩))
  obtain ⟨v₀, hv₀_sph, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1).exists_isMinOn hS_ne
      hL0_cont.continuousOn
  let c₀ : ℝ := (TauCeti.leviForm P 0 v₀ v₀).re
  have hc₀_pos : 0 < c₀ := hL_pos v₀ hv₀_sph
  have hP_lb : ∀ z v, c₀ * ‖v‖ ^ 2 ≤ (TauCeti.leviForm P z v v).re := fun z v ↦ by
    rw [hL_const z v]
    by_cases hv : v = 0
    · subst hv; simp
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℂ (Fin (m + 1)) := ‖v‖⁻¹ • v
      have hu : u ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • u := by
        rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hscale : (TauCeti.leviForm P 0 v v).re = ‖v‖ ^ 2 * (TauCeti.leviForm P 0 u u).re := by
        conv_lhs => rw [hv_eq]
        rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
          Complex.re_ofReal_mul]
      rw [hscale]
      have hmin : c₀ ≤ (TauCeti.leviForm P 0 u u).re := isMinOn_iff.mp hv₀_min u hu
      nlinarith [sq_nonneg ‖v‖]
  let G : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z ↦ P z - (c₀ / 2) * ‖z‖ ^ 2
  have hG_sm : ContDiff ℝ ∞ G := hP_sm.sub (contDiff_const.mul (contDiff_norm_sq_euclidean (m + 1)))
  have hG_hom : IsRealHomogeneous (m + 1) (2 * (1 : ℕ) : ℝ) G := fun t ht z ↦ by
    dsimp only [G]
    rw [hP_hom t ht z, norm_smul, Real.norm_of_nonneg ht, mul_pow]
    have htr : t ^ (2 * (1 : ℕ) : ℝ) = t ^ 2 := by norm_num
    rw [htr]; ring
  have hG_levi : ∀ z v, (c₀ / 2) * ‖v‖ ^ 2 ≤ (TauCeti.leviForm G z v v).re := fun z v ↦ by
    have hG_eq : G = P + (-(c₀ / 2)) • (fun w : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖w‖ ^ 2) := by
      ext w; simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hnorm_sc : ContDiffAt ℝ 2
        ((-(c₀ / 2)) • (fun w : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖w‖ ^ 2)) z :=
      (((contDiff_norm_sq_euclidean (m + 1)).of_le (by simp)).const_smul (-(c₀ / 2))).contDiffAt
    have hLsq : (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖w‖ ^ 2) z v v).re =
        ‖v‖ ^ 2 := by
      rw [TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [hG_eq, TauCeti.leviForm_add hP_c2.contDiffAt hnorm_sc,
      LinearMap.add_apply, LinearMap.add_apply, Complex.add_re, TauCeti.leviForm_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, hLsq]
    linarith [hP_lb z v]
  have hG_psh : IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) univ :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
      (hG_sm.of_le (by simp)).contDiffOn).2 fun z _ v ↦ le_trans (by positivity) (hG_levi z v)
  refine ⟨G, c₀ / 2, c₀ / 2, by linarith, by linarith, hG_sm.of_le (by simp), hG_sm.contDiffOn,
    hG_hom, hG_psh, fun z ↦ ?_, fun z v ↦ ?_⟩
  · dsimp only [G]; norm_num
  · simpa using hG_levi z v

/-- Continuity on a set of a finite sum of real-valued functions. -/
private lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {U : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s _ ih =>
    have h := (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    exact h.congr fun x _ ↦ by simp [Finset.sum_cons]

/-- Backward induction step across a single Levi-degeneracy stratum `st : LeviStratum (m + 1) Q`
outside an excluded open set `E`, carrying the universal two-sided sphere bound
`A ≤ -(ψ z) ≤ (20 / 3) * A`. -/
private theorem stratum_induction_step {m k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z' ↦ (P z' : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) P)
    {E U_ok : Set (EuclideanSpace ℂ (Fin (m + 1)))}
    (hE_open : IsOpen E) (hUok_open : IsOpen U_ok)
    (hSph_sub_Uok : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 \ E ⊆ U_ok)
    (hno_curve : ∀ (f : ℂ → EuclideanSpace ℂ (Fin (m + 1))) (h : ℂ → ℂ),
      AnalyticOnNhd ℂ f (ball 0 1) → AnalyticOnNhd ℂ h (ball 0 1) →
      (∀ ζ ∈ ball 0 1, P (f ζ) = (h ζ).re) → f 0 ∈ U_ok →
      ∀ ζ ∈ ball 0 1, f ζ = f 0)
    {Q : MvPolynomial (Fin (2 * (m + 1))) ℝ}
    (hPQ : ∀ z : EuclideanSpace ℂ (Fin (m + 1)),
      P z = MvPolynomial.eval (realCoordsCLE (m + 1) z) Q)
    (st : LeviStratum (m + 1) Q)
    {U₁ : Set (EuclideanSpace ℂ (Fin (m + 1)))} {c₁ C₁ A₁ : ℝ}
    {ψ₁ : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hU₁_open : IsOpen U₁) (hY_next : (realCoordsCLE (m + 1)) ⁻¹' st.YNext \ E ⊆ U₁)
    (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hA₁ : 0 ≤ A₁)
    (hψ₁_sm : ContDiffOn ℝ ∞ ψ₁ ({0}ᶜ))
    (hψ₁_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) ψ₁)
    (hψ₁_np : ∀ z, ψ₁ z ≤ 0)
    (hψ₁_bd : ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
      A₁ ≤ -(ψ₁ z) ∧ -(ψ₁ z) ≤ (20 / 3 : ℝ) * A₁)
    (hψ₁_lb : ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1, ∀ v,
      -C₁ * ‖v‖ ^ 2 ≤ (TauCeti.leviForm ψ₁ z v v).re)
    (hψ₁_good : ∀ z ∈ U₁ ∩ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1, ∀ v,
      c₁ * ‖v‖ ^ 2 ≤ (TauCeti.leviForm P z v v).re + (TauCeti.leviForm ψ₁ z v v).re) :
    ∃ (U : Set (EuclideanSpace ℂ (Fin (m + 1)))) (c C A : ℝ)
      (ψ : EuclideanSpace ℂ (Fin (m + 1)) → ℝ),
      IsOpen U ∧ (realCoordsCLE (m + 1)) ⁻¹' st.Y \ E ⊆ U ∧ 0 < c ∧ 0 ≤ C ∧ 0 ≤ A ∧
      ContDiffOn ℝ ∞ ψ ({0}ᶜ) ∧ IsRealHomogeneous (m + 1) (2 * k : ℝ) ψ ∧
      (∀ z, ψ z ≤ 0) ∧
      (∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
        A ≤ -(ψ z) ∧ -(ψ z) ≤ (20 / 3 : ℝ) * A) ∧
      (∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1, ∀ v,
        -C * ‖v‖ ^ 2 ≤ (TauCeti.leviForm ψ z v v).re) ∧
      (∀ z ∈ U ∩ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1, ∀ v,
        c * ‖v‖ ^ 2 ≤ (TauCeti.leviForm P z v v).re + (TauCeti.leviForm ψ z v v).re) := by
  let Sph : Set (EuclideanSpace ℂ (Fin (m + 1))) := sphere 0 1
  have hSph_cpct : IsCompact Sph := isCompact_sphere 0 1
  have hSph_ne : Sph.Nonempty := ⟨EuclideanSpace.single 0 (1 : ℂ), by simp [Sph]⟩
  have hSph_sub : Sph ⊆ ({0}ᶜ) := fun z hz h0 ↦ by subst h0; simp [Sph] at hz
  have hopen : IsOpen ({(0 : EuclideanSpace ℂ (Fin (m + 1)))}ᶜ) := isOpen_compl_singleton
  have hP_c2 : ContDiff ℝ 2 P := hP_sm.of_le (by simp)
  have hP_levi_nn : ∀ z v, 0 ≤ (TauCeti.leviForm P z v v).re := fun z v ↦
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hP_c2.contDiffOn).1 hP_psh z
      (mem_univ z) v
  let Y_pre : Set (EuclideanSpace ℂ (Fin (m + 1))) := (realCoordsCLE (m + 1)) ⁻¹' st.Y
  have hY_cl : IsClosed Y_pre := st.hY_closed.preimage (realCoordsCLE (m + 1)).continuous
  have hY_sub_sph : Y_pre ⊆ Sph := fun z hz ↦ by
    have hsum := st.hsphere _ hz
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖z‖ ^ 2 = 1 := by rw [norm_sq_eq_sum_realCoords_sq, hsum]
    nlinarith [norm_nonneg z]
  let K : Set (EuclideanSpace ℂ (Fin (m + 1))) := Y_pre \ (U₁ ∪ E)
  by_cases hK_emp : K = ∅
  · refine ⟨U₁, c₁, C₁, A₁, ψ₁, hU₁_open, ?_, hc₁, hC₁, hA₁, hψ₁_sm, hψ₁_hom, hψ₁_np,
      hψ₁_bd, hψ₁_lb, hψ₁_good⟩
    intro z hz
    have hsub := sdiff_eq_empty.mp hK_emp hz.1
    exact hsub.resolve_right hz.2
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_emp
  have hK_cpct : IsCompact K := hSph_cpct.of_isClosed_subset
    (hY_cl.sdiff (hU₁_open.union hE_open)) (sdiff_subset.trans hY_sub_sph)
  let g : {j : Fin (2 * (m + 1)) // j ∈ st.SDep} → EuclideanSpace ℂ (Fin (m + 1)) → ℝ :=
    fun j w ↦ MvPolynomial.eval (realCoordsCLE (m + 1) (‖w‖⁻¹ • w)) (st.f j)
  let d_l : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun w ↦ ∑ j, (g j w) ^ 2
  let S_l : EuclideanSpace ℂ (Fin (m + 1)) → EuclideanSpace ℂ (Fin (m + 1)) → ℝ :=
    fun z v ↦ ∑ j, ((fderiv ℝ (g j) z v) ^ 2 + (fderiv ℝ (g j) z (Complex.I • v)) ^ 2)
  obtain ⟨C_glob, A_lo, ϕ, hCglob_nn, hAlo_pos, hϕ_props⟩ :=
    exists_stratum_perturbation_family_bounded hk st.f
  have hsum_pos : ∀ p ∈ K ×ˢ Sph, 0 < (TauCeti.leviForm P p.1 p.2 p.2).re + S_l p.1 p.2 := by
    rintro ⟨z, v⟩ ⟨hzK, hvS⟩
    have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (hY_sub_sph hzK.1)
    have hv_ne : v ≠ 0 := hSph_sub hvS
    have h1 : 0 ≤ (TauCeti.leviForm P z v v).re := hP_levi_nn z v
    have h2 : 0 ≤ S_l z v := Finset.sum_nonneg fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_contra hle
    have htot0 : (TauCeti.leviForm P z v v).re + S_l z v = 0 :=
      le_antisymm (not_lt.mp hle) (add_nonneg h1 h2)
    have hLP0 : (TauCeti.leviForm P z v v).re = 0 := by linarith
    have hSl0 : S_l z v = 0 := by linarith
    have hz_not_U₁ : z ∉ U₁ := fun h ↦ hzK.2 (Or.inl h)
    have hz_not_E : z ∉ E := fun h ↦ hzK.2 (Or.inr h)
    have hx_in : realCoordsCLE (m + 1) z ∈ st.Y \ st.YNext :=
      ⟨hzK.1, fun hx_next ↦ hz_not_U₁ (hY_next ⟨hx_next, hz_not_E⟩)⟩
    have hz_Uok : (realCoordsCLE (m + 1)).symm (realCoordsCLE (m + 1) z) ∈ U_ok := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hSph_sub_Uok ⟨hY_sub_sph hzK.1, hz_not_E⟩
    have hHQ : ((leviRealMatrixPoly Q).map (MvPolynomial.eval (realCoordsCLE (m + 1) z))) *ᵥ
        realCoordsCLE (m + 1) v = 0 :=
      (leviForm_re_eq_zero_iff_mulVec_eq_zero hP_psh hP_sm hPQ z v).mp hLP0
    have hterm0 : ∀ j, (fderiv ℝ (g j) z v) ^ 2 + (fderiv ℝ (g j) z (Complex.I • v)) ^ 2 = 0 :=
      fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hSl0 j (Finset.mem_univ j)
    have hcone1 : ((coneGradMatrix st.f).map (MvPolynomial.eval (realCoordsCLE (m + 1) z))) *ᵥ
        realCoordsCLE (m + 1) v = 0 := by
      ext j
      rw [Pi.zero_apply, ← fderiv_sphereEval_eq_coneGradMatrix st.f j hz_norm v]
      have hj := hterm0 j
      dsimp only [g] at hj
      nlinarith [sq_nonneg (fderiv ℝ (g j) z v), sq_nonneg (fderiv ℝ (g j) z (Complex.I • v))]
    have hcone2 : ((coneGradMatrix st.f).map (MvPolynomial.eval (realCoordsCLE (m + 1) z))) *ᵥ
        (realJ (m + 1) *ᵥ realCoordsCLE (m + 1) v) = 0 := by
      ext j
      rw [Pi.zero_apply, realJ_mulVec v,
        ← fderiv_sphereEval_eq_coneGradMatrix st.f j hz_norm (Complex.I • v)]
      have hj := hterm0 j
      dsimp only [g] at hj
      nlinarith [sq_nonneg (fderiv ℝ (g j) z v), sq_nonneg (fderiv ℝ (g j) z (Complex.I • v))]
    have hBH : ((matrixBH Q st.f).map (MvPolynomial.eval (realCoordsCLE (m + 1) z))) *ᵥ
        realCoordsCLE (m + 1) v = 0 :=
      (matrixBH_mulVec_eq_zero_iff Q st.f _ _).mpr ⟨hcone1, hcone2, hHQ⟩
    have hu0 : realCoordsCLE (m + 1) v = 0 :=
      kernel_matrixBH_eq_zero_of_no_curve hk hP_psh hP_sm hP_hom hPQ st hx_in hUok_open hz_Uok
        hno_curve _ hBH
    exact hv_ne ((realCoordsCLE (m + 1)).injective (by rw [hu0, map_zero]))
  have hSl_cont : ContinuousOn (fun p : EuclideanSpace ℂ (Fin (m + 1)) ×
      EuclideanSpace ℂ (Fin (m + 1)) ↦ S_l p.1 p.2) (({0}ᶜ) ×ˢ univ) := by
    refine continuousOn_finset_sum' Finset.univ (U := ({0}ᶜ) ×ˢ univ) fun j _ ↦ ?_
    have hgj_sm : ContDiffOn ℝ ∞ (g j) ({0}ᶜ) :=
      (contDiff_eval_mvPoly (st.f j)).comp_contDiffOn
        ((realCoordsCLE (m + 1)).toContinuousLinearMap.contDiff.comp_contDiffOn
          (contDiffOn_inv_norm_smul (m + 1)))
    have hfd_cont : ContinuousOn (fderiv ℝ (g j)) ({0}ᶜ) :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen hopen (n := (0 : ℕ))).mp
        (hgj_sm.of_le (by simp))).2.2.continuousOn
    have hev : ∀ (c : ℂ), ContinuousOn (fun p : EuclideanSpace ℂ (Fin (m + 1)) ×
        EuclideanSpace ℂ (Fin (m + 1)) ↦ fderiv ℝ (g j) p.1 (c • p.2)) (({0}ᶜ) ×ˢ univ) :=
      fun c ↦ isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hfd_cont.comp (s := ({0}ᶜ) ×ˢ univ) continuous_fst.continuousOn
            (fun _ hp ↦ hp.1)).prodMk
          (continuous_snd.const_smul c).continuousOn)
    have hev1 : ContinuousOn (fun p : EuclideanSpace ℂ (Fin (m + 1)) ×
        EuclideanSpace ℂ (Fin (m + 1)) ↦ fderiv ℝ (g j) p.1 p.2) (({0}ᶜ) ×ˢ univ) := by
      simpa using hev 1
    exact (hev1.pow 2).add ((hev Complex.I).pow 2)
  have hF_cont : ContinuousOn (fun p : EuclideanSpace ℂ (Fin (m + 1)) ×
      EuclideanSpace ℂ (Fin (m + 1)) ↦
      (TauCeti.leviForm P p.1 p.2 p.2).re + S_l p.1 p.2) (({0}ᶜ) ×ˢ univ) :=
    ((re_leviForm_continuous_pair isOpen_univ hP_c2.contDiffOn).mono
      (prod_mono (subset_univ _) Subset.rfl)).add hSl_cont
  have hKS_sub : K ×ˢ Sph ⊆ ({0}ᶜ) ×ˢ univ :=
    prod_mono (sdiff_subset.trans (hY_sub_sph.trans hSph_sub)) (subset_univ _)
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (hK_cpct.prod hSph_cpct).exists_isMinOn
    (hK_ne.prod hSph_ne) (hF_cont.mono hKS_sub)
  let c_K : ℝ := ((TauCeti.leviForm P p₀.1 p₀.2 p₀.2).re + S_l p₀.1 p₀.2) / 2
  have hcK_pos : 0 < c_K := half_pos (hsum_pos p₀ hp₀_mem)
  have hW_open : IsOpen ((({0}ᶜ) ×ˢ univ) ∩
      {p : EuclideanSpace ℂ (Fin (m + 1)) × EuclideanSpace ℂ (Fin (m + 1)) |
        c_K < (TauCeti.leviForm P p.1 p.2 p.2).re + S_l p.1 p.2}) :=
    hF_cont.isOpen_inter_preimage (hopen.prod isOpen_univ) isOpen_Ioi
  have hKS_sub_W : K ×ˢ Sph ⊆ (({0}ᶜ) ×ˢ univ) ∩
      {p | c_K < (TauCeti.leviForm P p.1 p.2 p.2).re + S_l p.1 p.2} := fun p hp ↦ by
    refine ⟨hKS_sub hp, ?_⟩
    have hm : (TauCeti.leviForm P p₀.1 p₀.2 p₀.2).re + S_l p₀.1 p₀.2 ≤
        (TauCeti.leviForm P p.1 p.2 p.2).re + S_l p.1 p.2 := isMinOn_iff.mp hp₀_min p hp
    have hpos0 : 0 < (TauCeti.leviForm P p₀.1 p₀.2 p₀.2).re + S_l p₀.1 p₀.2 := hsum_pos p₀ hp₀_mem
    change c_K < (TauCeti.leviForm P p.1 p.2 p.2).re + S_l p.1 p.2
    dsimp only [c_K]; linarith
  obtain ⟨V₀', W_S, hV₀'_open, _, hK_sub_V₀', hS_sub_WS, hprod_sub⟩ :=
    generalized_tube_lemma hK_cpct hSph_cpct hW_open hKS_sub_W
  let V₀ : Set (EuclideanSpace ℂ (Fin (m + 1))) := V₀' ∩ ({0}ᶜ)
  have hV₀_open : IsOpen V₀ := hV₀'_open.inter hopen
  have hK_sub_V₀ : K ⊆ V₀ := fun z hz ↦ ⟨hK_sub_V₀' hz, hSph_sub (hY_sub_sph hz.1)⟩
  have hV₀_lb : ∀ z ∈ V₀, ∀ v,
      c_K * ‖v‖ ^ 2 ≤ (TauCeti.leviForm P z v v).re + S_l z v := fun z hz v ↦ by
    by_cases hv : v = 0
    · subst hv; simp [S_l]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℂ (Fin (m + 1)) := ‖v‖⁻¹ • v
      have hu : u ∈ Sph := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hv_eq : v = ‖v‖ • u := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hP_sc : (TauCeti.leviForm P z v v).re = ‖v‖ ^ 2 * (TauCeti.leviForm P z u u).re := by
        conv_lhs => rw [show v = ((‖v‖ : ℝ) : ℂ) • u by simpa [Complex.coe_smul] using hv_eq]
        rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
          Complex.re_ofReal_mul]
      have hS_sc : S_l z v = ‖v‖ ^ 2 * S_l z u := by
        simp only [S_l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : fderiv ℝ (g j) z v = ‖v‖ * fderiv ℝ (g j) z u := by
          conv_lhs => rw [hv_eq]; rw [map_smul, smul_eq_mul]
        have h2 : fderiv ℝ (g j) z (Complex.I • v) = ‖v‖ * fderiv ℝ (g j) z (Complex.I • u) := by
          conv_lhs => rw [hv_eq, smul_comm, map_smul, smul_eq_mul]
        rw [h1, h2]; ring
      have hzu : (z, u) ∈ V₀' ×ˢ W_S := ⟨hz.1, hS_sub_WS hu⟩
      have hlt : c_K < (TauCeti.leviForm P z u u).re + S_l z u := (hprod_sub hzu).2
      rw [hP_sc, hS_sc]
      nlinarith [sq_nonneg ‖v‖]
  let s : ℝ := min (1 / 2) (c_K / (8 * (C₁ + 1)))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hcK_pos (by linarith))
  have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
  have hsC₁ : s * C₁ ≤ c_K / 8 := by
    calc s * C₁ ≤ (c_K / (8 * (C₁ + 1))) * C₁ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hC₁
      _ ≤ (c_K / (8 * (C₁ + 1))) * (C₁ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hcK_pos.le (by linarith))
      _ = c_K / 8 := by field_simp
  let η : ℝ := min (s * c₁ / (2 * (C_glob + 1))) (c_K / (8 * (C_glob + 1)))
  have hη_pos : 0 < η :=
    lt_min (div_pos (mul_pos hs_pos hc₁) (by linarith)) (div_pos hcK_pos (by linarith))
  have hη_bd1 : η * C_glob ≤ s * c₁ / 2 := by
    calc η * C_glob ≤ (s * c₁ / (2 * (C_glob + 1))) * C_glob :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hCglob_nn
      _ ≤ (s * c₁ / (2 * (C_glob + 1))) * (C_glob + 1) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (mul_pos hs_pos hc₁).le (by linarith))
      _ = s * c₁ / 2 := by field_simp
  have hη_bd2 : η * C_glob ≤ c_K / 8 := by
    calc η * C_glob ≤ (c_K / (8 * (C_glob + 1))) * C_glob :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hCglob_nn
      _ ≤ (c_K / (8 * (C_glob + 1))) * (C_glob + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hcK_pos.le (by linarith))
      _ = c_K / 8 := by field_simp
  let δ : ℝ := min 1 ((3 * η / 8) ^ 4 / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  obtain ⟨hϕ_sm, hϕ_hom, hϕ_np, hϕ_bd, hϕ_lb⟩ := hϕ_props δ hδ_pos hδ_le1
  have hd_cont : ContinuousOn d_l ({0}ᶜ) :=
    continuousOn_finset_sum' Finset.univ fun j _ ↦
      (((contDiff_eval_mvPoly (st.f j)).comp_contDiffOn
        ((realCoordsCLE (m + 1)).toContinuousLinearMap.contDiff.comp_contDiffOn
          (contDiffOn_inv_norm_smul (m + 1)))).continuousOn).pow 2
  let V_δ : Set (EuclideanSpace ℂ (Fin (m + 1))) := V₀ ∩ {z | d_l z < δ}
  have hVδ_open : IsOpen V_δ :=
    (hd_cont.mono (inter_subset_right : V₀ ⊆ ({0}ᶜ))).isOpen_inter_preimage hV₀_open isOpen_Iio
  let ψ_new : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z ↦ s * ψ₁ z + η * ϕ δ z
  have hψ_new_sm : ContDiffOn ℝ ∞ ψ_new ({0}ᶜ) :=
    (contDiffOn_const.mul hψ₁_sm).add (contDiffOn_const.mul hϕ_sm)
  have hψ_new_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) ψ_new :=
    (hψ₁_hom.const_mul s).add (hϕ_hom.const_mul η)
  have hψ_new_np : ∀ z, ψ_new z ≤ 0 := fun z ↦
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs_pos.le (hψ₁_np z))
      (mul_nonpos_of_nonneg_of_nonpos hη_pos.le (hϕ_np z))
  have hL_new : ∀ z ∈ Sph, ∀ v,
      (TauCeti.leviForm ψ_new z v v).re =
        s * (TauCeti.leviForm ψ₁ z v v).re + η * (TauCeti.leviForm (ϕ δ) z v v).re := by
    intro z hz v
    have hψ₁_at : ContDiffAt ℝ 2 ψ₁ z :=
      (hψ₁_sm.contDiffAt (hopen.mem_nhds (hSph_sub hz))).of_le (by simp)
    have hϕ_at : ContDiffAt ℝ 2 (ϕ δ) z :=
      (hϕ_sm.contDiffAt (hopen.mem_nhds (hSph_sub hz))).of_le (by simp)
    have heq : ψ_new = s • ψ₁ + η • ϕ δ := rfl
    have hsc1 : ContDiffAt ℝ 2 (s • ψ₁) z := hψ₁_at.const_smul s
    have hsc2 : ContDiffAt ℝ 2 (η • ϕ δ) z := hϕ_at.const_smul η
    rw [heq, TauCeti.leviForm_add hsc1 hsc2,
      LinearMap.add_apply, LinearMap.add_apply, Complex.add_re,
      TauCeti.leviForm_smul, TauCeti.leviForm_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine ⟨V_δ ∪ U₁, min (s * c₁ / 2) (c_K / 4), s * C₁ + η * C_glob, s * A₁ + η * A_lo, ψ_new,
    hVδ_open.union hU₁_open, ?_, lt_min (by positivity) (by positivity), by positivity,
    by positivity, hψ_new_sm, hψ_new_hom, hψ_new_np, ?_, fun z hz v ↦ ?_, fun z hz v ↦ ?_⟩
  · intro z hz
    by_cases hzU : z ∈ U₁
    · exact Or.inr hzU
    · refine Or.inl ⟨hK_sub_V₀ ⟨hz.1, fun h ↦ h.elim hzU hz.2⟩, ?_⟩
      have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (hY_sub_sph hz.1)
      have hd0 : d_l z = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hgj0 : g j z = 0 := by
          simp only [g, hz_norm, inv_one, one_smul]
          exact st.hf_zero j _ hz.1
        rw [hgj0, zero_pow two_ne_zero]
      rw [mem_ofPred_eq, hd0]
      exact hδ_pos
  · intro z hz
    have h1 := hψ₁_bd z hz
    have h2 := hϕ_bd z hz
    dsimp only [ψ_new]
    constructor <;> nlinarith
  · rw [hL_new z hz v]
    have h1 := hψ₁_lb z hz v
    have h2 := hϕ_lb z hz v
    have hSf_nn : 0 ≤ S_l z v := Finset.sum_nonneg fun j _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hd_nn : 0 ≤ d_l z := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hpos_term : 0 ≤ (3 / 16 : ℝ) * (δ + d_l z) ^ (-1 / 4 : ℝ) * S_l z v :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) hSf_nn
    nlinarith
  · rw [hL_new z hz.2 v]
    have hSf_nn : 0 ≤ S_l z v := Finset.sum_nonneg fun j _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hd_nn : 0 ≤ d_l z := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rcases hz.1 with hzV | hzU
    · have hlt : δ + d_l z < (3 * η / 8) ^ 4 := by
        have h1 : δ ≤ (3 * η / 8) ^ 4 / 2 := min_le_right _ _
        have h2 : d_l z < δ := hzV.2
        linarith
      have hrpow_ge : (3 * η / 8)⁻¹ ≤ (δ + d_l z) ^ (-1 / 4 : ℝ) := by
        have hle_pos : (δ + d_l z) ^ (1 / 4 : ℝ) ≤ 3 * η / 8 := by
          calc (δ + d_l z) ^ (1 / 4 : ℝ) ≤ ((3 * η / 8) ^ 4) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by linarith) hlt.le (by norm_num)
            _ = ((3 * η / 8) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
                rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            _ = 3 * η / 8 := by rw [← Real.rpow_mul (by positivity)]; norm_num
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) hle_pos
        rwa [← Real.rpow_neg (by linarith : 0 ≤ δ + d_l z),
          show -(1 / 4 : ℝ) = -1 / 4 by ring] at hinv
      have hcoeff : (1 / 2 : ℝ) ≤ η * ((3 / 16 : ℝ) * (δ + d_l z) ^ (-1 / 4 : ℝ)) := by
        calc (1 / 2 : ℝ) = η * ((3 / 16 : ℝ) * (3 * η / 8)⁻¹) := by field_simp; ring
          _ ≤ η * ((3 / 16 : ℝ) * (δ + d_l z) ^ (-1 / 4 : ℝ)) := by gcongr
      have h1 := hψ₁_lb z hz.2 v
      have h2 := hϕ_lb z hz.2 v
      have h3 := hV₀_lb z hzV.1 v
      have h4 : (1 / 2 : ℝ) * S_l z v ≤
          η * ((3 / 16 : ℝ) * (δ + d_l z) ^ (-1 / 4 : ℝ) * S_l z v) := by
        have := mul_le_mul_of_nonneg_right hcoeff hSf_nn
        linarith
      have hLP_nn := hP_levi_nn z v
      have hmin_le : min (s * c₁ / 2) (c_K / 4) ≤ c_K / 4 := min_le_right _ _
      nlinarith [sq_nonneg ‖v‖]
    · have h1 := hψ₁_good z ⟨hzU, hz.2⟩ v
      have h2 := hϕ_lb z hz.2 v
      have hpos_term : 0 ≤ (3 / 16 : ℝ) * (δ + d_l z) ^ (-1 / 4 : ℝ) * S_l z v :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) hSf_nn
      have hLP_nn := hP_levi_nn z v
      have hmin_le : min (s * c₁ / 2) (c_K / 4) ≤ s * c₁ / 2 := min_le_left _ _
      nlinarith [sq_nonneg ‖v‖]

/-- Localized Noell perturbation theorem with universal two-sided sphere bounds: given an open
excluded set `E` and an open set `U_ok ⊇ S^{2m+1} \ E` through which no nonconstant harmonic
holomorphic disc passes, there exists a `2 * k`-homogeneous perturbation `G` smooth on `{0}ᶜ`
satisfying `A_G ≤ P z - G z ≤ (20 / 3) * A_G` on the unit sphere (universal ratio `20 / 3`
independent of `E`!) and strict Levi positivity on `S^{2m+1} \ E`. -/
theorem exists_local_psh_perturbation_bounded {m k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z' ↦ (P z' : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) P)
    {E U_ok : Set (EuclideanSpace ℂ (Fin (m + 1)))}
    (hE_open : IsOpen E) (hUok_open : IsOpen U_ok)
    (hSph_sub_Uok : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 \ E ⊆ U_ok)
    (hno_curve : ∀ (f : ℂ → EuclideanSpace ℂ (Fin (m + 1))) (h : ℂ → ℂ),
      AnalyticOnNhd ℂ f (ball 0 1) → AnalyticOnNhd ℂ h (ball 0 1) →
      (∀ ζ ∈ ball 0 1, P (f ζ) = (h ζ).re) → f 0 ∈ U_ok →
      ∀ ζ ∈ ball 0 1, f ζ = f 0) :
    ∃ (G : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (A_G c_G : ℝ),
      0 < A_G ∧ 0 < c_G ∧ ContDiffOn ℝ ∞ G ({0}ᶜ) ∧
      IsRealHomogeneous (m + 1) (2 * k : ℝ) G ∧
      (∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
        A_G ≤ P z - G z ∧ P z - G z ≤ (20 / 3 : ℝ) * A_G) ∧
      (∀ z, G z + A_G * ‖z‖ ^ (2 * k) ≤ P z) ∧
      (∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 \ E, ∀ v,
        c_G * ‖v‖ ^ 2 ≤ (TauCeti.leviForm G z v v).re) := by
  have hP_c2 : ContDiff ℝ 2 P := hP_sm.of_le (by simp)
  have hP_hom_nat : IsRealHomogeneous (m + 1) ((2 * k : ℕ) : ℝ) P := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hP_hom
  obtain ⟨Q, _, hPQ⟩ := exists_mvPoly_of_contDiff_isRealHomogeneous hP_sm hP_hom_nat
  obtain ⟨L, S_str, Y, hY0, hYlast, hYcl, hS_eq⟩ := exists_levi_stratification Q
  let Sph : Set (EuclideanSpace ℂ (Fin (m + 1))) := sphere 0 1
  have hSph_cpct : IsCompact Sph := isCompact_sphere 0 1
  have hSph_ne : Sph.Nonempty := ⟨EuclideanSpace.single 0 (1 : ℂ), by simp [Sph]⟩
  have hSph_sub : Sph ⊆ ({0}ᶜ) := fun u hu h0 ↦ by subst h0; simp [Sph] at hu
  have hopen : IsOpen ({(0 : EuclideanSpace ℂ (Fin (m + 1)))}ᶜ) := isOpen_compl_singleton
  have hP_levi_nn : ∀ z v, 0 ≤ (TauCeti.leviForm P z v v).re := fun z v ↦
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hP_c2.contDiffOn).1
      hP_psh z (mem_univ z) v
  let Y' : Fin (L + 1) → Set (EuclideanSpace ℂ (Fin (m + 1))) :=
    fun j ↦ (realCoordsCLE (m + 1)) ⁻¹' (Y j)
  have hind : ∀ r : ℕ, r ≤ L →
      ∃ (U : Set (EuclideanSpace ℂ (Fin (m + 1)))) (c C A : ℝ)
        (ψ : EuclideanSpace ℂ (Fin (m + 1)) → ℝ),
        IsOpen U ∧ Y' ⟨L - r, by omega⟩ \ E ⊆ U ∧ 0 < c ∧ 0 ≤ C ∧ 0 ≤ A ∧
        ContDiffOn ℝ ∞ ψ ({0}ᶜ) ∧ IsRealHomogeneous (m + 1) (2 * k : ℝ) ψ ∧
        (∀ z, ψ z ≤ 0) ∧
        (∀ z ∈ Sph, A ≤ -(ψ z) ∧ -(ψ z) ≤ (20 / 3 : ℝ) * A) ∧
        (∀ z ∈ Sph, ∀ v, -C * ‖v‖ ^ 2 ≤ (TauCeti.leviForm ψ z v v).re) ∧
        (∀ z ∈ U ∩ Sph, ∀ v,
          c * ‖v‖ ^ 2 ≤ (TauCeti.leviForm P z v v).re + (TauCeti.leviForm ψ z v v).re) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨∅, 1, 0, 0, fun _ ↦ 0, isOpen_empty, ?_, zero_lt_one, le_rfl, le_rfl,
        contDiffOn_const, fun t _ _ ↦ by simp, fun _ ↦ le_rfl,
        fun _ _ ↦ by norm_num, fun z _ v ↦ by simp, fun _ h ↦ h.1.elim⟩
      have hlast : (⟨L - 0, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp)
      rw [hlast]
      simp [Y', hYlast]
    | succ r ih =>
      intro hr1
      obtain ⟨U₁, c₁, C₁, A₁, ψ₁, hU₁_open, hY₁_sub, hc₁, hC₁, hA₁, hψ₁_sm, hψ₁_hom, hψ₁_np,
        hψ₁_bd, hψ₁_lb, hψ₁_good⟩ := ih (by omega)
      let l : Fin L := ⟨L - (r + 1), by omega⟩
      have hl_cast : l.castSucc = ⟨L - (r + 1), by omega⟩ := rfl
      have hl_succ : l.succ = ⟨L - r, by omega⟩ := Fin.ext (by dsimp [l]; omega)
      have hY_next_sub : (realCoordsCLE (m + 1)) ⁻¹' (S_str l).YNext \ E ⊆ U₁ := by
        rw [(hS_eq l).2, hl_succ]; exact hY₁_sub
      obtain ⟨U, c, C, A, ψ, hU_open, hY_sub, hc, hC, hA, hψ_sm, hψ_hom, hψ_np, hψ_bd,
        hψ_lb, hψ_good⟩ :=
        stratum_induction_step hk hP_psh hP_sm hP_hom hE_open hUok_open hSph_sub_Uok hno_curve
          hPQ (S_str l) hU₁_open hY_next_sub hc₁ hC₁ hA₁ hψ₁_sm hψ₁_hom hψ₁_np hψ₁_bd hψ₁_lb
          hψ₁_good
      refine ⟨U, c, C, A, ψ, hU_open, ?_, hc, hC, hA, hψ_sm, hψ_hom, hψ_np, hψ_bd,
        hψ_lb, hψ_good⟩
      rw [← hl_cast]
      simpa only [Y', (hS_eq l).1] using hY_sub
  obtain ⟨U₀, c₀, C₀, A₀, ψ₀, hU₀_open, hY₀_sub, hc₀, hC₀, hA₀, hψ₀_sm, hψ₀_hom, hψ₀_np,
    hψ₀_bd, hψ₀_lb, hψ₀_good⟩ := hind L le_rfl
  have hY0_fin : (⟨L - L, by omega⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp)
  rw [hY0_fin] at hY₀_sub
  let K_out : Set (EuclideanSpace ℂ (Fin (m + 1))) := Sph \ (U₀ ∪ E)
  have hc_out_ex : ∃ c_out : ℝ, 0 < c_out ∧
      ∀ z ∈ K_out, ∀ v, c_out * ‖v‖ ^ 2 ≤ (TauCeti.leviForm P z v v).re := by
    by_cases hK : K_out = ∅
    · exact ⟨1, zero_lt_one, fun z hz ↦ by rw [hK] at hz; exact hz.elim⟩
    have hK_ne : K_out.Nonempty := Set.nonempty_iff_ne_empty.mpr hK
    have hK_cpct : IsCompact K_out := hSph_cpct.diff (hU₀_open.union hE_open)
    have hpos_out : ∀ p ∈ K_out ×ˢ Sph, 0 < (TauCeti.leviForm P p.1 p.2 p.2).re := by
      rintro ⟨z, v⟩ ⟨hzK, hvS⟩
      have hv_ne : v ≠ 0 := hSph_sub hvS
      have hdet_ne : ((leviRealMatrixPoly Q).map
          (MvPolynomial.eval (realCoordsCLE (m + 1) z))).det ≠ 0 := by
        intro hdet0
        have hz_sph : ∑ i : Fin (2 * (m + 1)), (realCoordsCLE (m + 1) z i) ^ 2 = 1 := by
          rw [← norm_sq_eq_sum_realCoords_sq, mem_sphere_zero_iff_norm.mp hzK.1, one_pow]
        have hzY0 : z ∈ Y' 0 := by
          simp only [Y', mem_preimage, hY0, mem_ofPred_eq]
          exact ⟨hz_sph, hdet0⟩
        exact hzK.2 (Or.inl (hY₀_sub ⟨hzY0, fun hE ↦ hzK.2 (Or.inr hE)⟩))
      by_contra hle
      have h0 : (TauCeti.leviForm P z v v).re = 0 :=
        le_antisymm (not_lt.mp hle) (hP_levi_nn z v)
      have hmul0 := (leviForm_re_eq_zero_iff_mulVec_eq_zero hP_psh hP_sm hPQ z v).mp h0
      have h1 := congrArg ((((leviRealMatrixPoly Q).map
        (MvPolynomial.eval (realCoordsCLE (m + 1) z))).adjugate) *ᵥ ·) hmul0
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
        Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      have hu0 : realCoordsCLE (m + 1) v = 0 := (smul_eq_zero.mp h1).resolve_left hdet_ne
      exact hv_ne ((realCoordsCLE (m + 1)).injective (by rw [hu0, map_zero]))
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (hK_cpct.prod hSph_cpct).exists_isMinOn (hK_ne.prod hSph_ne)
      ((re_leviForm_continuous_pair isOpen_univ hP_c2.contDiffOn).mono
        (prod_mono (subset_univ _) (subset_univ _)))
    refine ⟨(TauCeti.leviForm P p₀.1 p₀.2 p₀.2).re, hpos_out p₀ hp₀_mem, fun z hz v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℂ (Fin (m + 1)) := ‖v‖⁻¹ • v
      have hu : u ∈ Sph := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hscale : (TauCeti.leviForm P z v v).re = ‖v‖ ^ 2 * (TauCeti.leviForm P z u u).re := by
        have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • u := by
          rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        conv_lhs => rw [hv_eq]
        rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
          Complex.re_ofReal_mul]
      rw [hscale]
      have hmin := isMinOn_iff.mp hp₀_min (z, u) ⟨hz, hu⟩
      nlinarith [sq_nonneg ‖v‖]
  obtain ⟨c_out, hc_out_pos, hc_out⟩ := hc_out_ex
  let s₀ : ℝ := min (1 / 2) (c_out / (2 * (C₀ + 1)))
  have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (div_pos hc_out_pos (by linarith))
  have hs₀_le : s₀ ≤ 1 / 2 := min_le_left _ _
  have hs₀C₀ : s₀ * C₀ ≤ c_out / 2 := by
    calc s₀ * C₀ ≤ (c_out / (2 * (C₀ + 1))) * C₀ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hC₀
      _ ≤ (c_out / (2 * (C₀ + 1))) * (C₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc_out_pos.le (by linarith))
      _ = c_out / 2 := by field_simp
  let H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z ↦ P z + s₀ * ψ₀ z
  let c_H : ℝ := min (s₀ * c₀) (c_out / 2)
  have hcH_pos : 0 < c_H := lt_min (mul_pos hs₀_pos hc₀) (half_pos hc_out_pos)
  have hH_sph : ∀ z ∈ Sph \ E, ∀ v, c_H * ‖v‖ ^ 2 ≤ (TauCeti.leviForm H z v v).re := by
    intro z hz v
    have hψ₀_at : ContDiffAt ℝ 2 ψ₀ z :=
      (hψ₀_sm.contDiffAt (hopen.mem_nhds (hSph_sub hz.1))).of_le (by simp)
    have hLH : (TauCeti.leviForm H z v v).re =
        (TauCeti.leviForm P z v v).re + s₀ * (TauCeti.leviForm ψ₀ z v v).re := by
      have heq : H = P + s₀ • ψ₀ := rfl
      have hsc_at : ContDiffAt ℝ 2 (s₀ • ψ₀) z := hψ₀_at.const_smul s₀
      rw [heq, TauCeti.leviForm_add hP_c2.contDiffAt hsc_at,
        LinearMap.add_apply, LinearMap.add_apply, Complex.add_re, TauCeti.leviForm_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hLH]
    by_cases hzU : z ∈ U₀
    · have h1 := hψ₀_good z ⟨hzU, hz.1⟩ v
      have h2 := hP_levi_nn z v
      have hmin : c_H ≤ s₀ * c₀ := min_le_left _ _
      nlinarith [sq_nonneg ‖v‖]
    · have h1 := hc_out z ⟨hz.1, fun h ↦ h.elim hzU hz.2⟩ v
      have h2 := hψ₀_lb z hz.1 v
      have hmin : c_H ≤ c_out / 2 := min_le_right _ _
      nlinarith [sq_nonneg ‖v‖]
  let η_H : ℝ := c_H / (2 * ((k : ℝ) ^ 2 + 1))
  have hηH_pos : 0 < η_H := div_pos hcH_pos (by positivity)
  let G : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z ↦ H z - η_H * ‖z‖ ^ (2 * k)
  let A_G : ℝ := s₀ * A₀ + η_H
  have hAG_pos : 0 < A_G := by positivity
  have hnorm_sm : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖w‖ ^ (2 * k)) := by
    have hcomp : (fun w : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖w‖ ^ (2 * k)) =
        (fun t : ℝ ↦ t ^ k) ∘ (fun w ↦ ‖w‖ ^ 2) := by ext w; simp [← pow_mul]
    rw [hcomp]
    exact (contDiff_id.pow k).comp (contDiff_norm_sq_euclidean (m + 1))
  have hG_inf : ContDiffOn ℝ ∞ G ({0}ᶜ) :=
    (hP_sm.contDiffOn.add (contDiffOn_const.mul hψ₀_sm)).sub
      (contDiffOn_const.mul hnorm_sm.contDiffOn)
  have hG_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) G := by
    have hnorm_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ)
        (fun w : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖w‖ ^ (2 * k)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using isRealHomogeneous_norm_pow (m + 1) (2 * k)
    have hH_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) H :=
      hP_hom.add (hψ₀_hom.const_mul s₀)
    have hG_eq : G = fun w ↦ H w + (-η_H) * ‖w‖ ^ (2 * k) := by ext w; simp [G]; ring
    rw [hG_eq]
    exact hH_hom.add (hnorm_hom.const_mul (-η_H))
  have hG_bd : ∀ z ∈ Sph, A_G ≤ P z - G z ∧ P z - G z ≤ (20 / 3 : ℝ) * A_G := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hdiff : P z - G z = s₀ * (-(ψ₀ z)) + η_H := by
      simp only [G, H, hz1, one_pow, mul_one]; ring
    rw [hdiff]
    have h1 := hψ₀_bd z hz
    dsimp only [A_G]
    constructor <;> nlinarith
  have hG_gap : ∀ z, G z + A_G * ‖z‖ ^ (2 * k) ≤ P z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz
      have hP0 : P 0 = 0 := hP_hom.map_zero (by positivity)
      have hG0 : G 0 = 0 := hG_hom.map_zero (by positivity)
      rw [hP0, hG0, norm_zero, zero_pow (by omega), mul_zero, add_zero]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : EuclideanSpace ℂ (Fin (m + 1)) := ‖z‖⁻¹ • z
      have hu : u ∈ Sph := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hzeq : z = ‖z‖ • u := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hsc : ∀ (f : EuclideanSpace ℂ (Fin (m + 1)) → ℝ),
          IsRealHomogeneous (m + 1) (2 * k : ℝ) f → f z = ‖z‖ ^ (2 * k) * f u := by
        intro f hf
        conv_lhs => rw [hzeq]
        rw [hf ‖z‖ hpos.le u, show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl,
          Real.rpow_natCast]
      rw [hsc P hP_hom, hsc G hG_hom]
      have h1 := (hG_bd u hu).1
      nlinarith [pow_nonneg hpos.le (2 * k)]
  have hG_sph : ∀ z ∈ Sph \ E, ∀ v,
      (c_H / 2) * ‖v‖ ^ 2 ≤ (TauCeti.leviForm G z v v).re := fun z hz v ↦ by
    have hH_at : ContDiffAt ℝ 2 H z :=
      ((hP_sm.contDiffOn.add (contDiffOn_const.mul hψ₀_sm)).contDiffAt
        (hopen.mem_nhds (hSph_sub hz.1))).of_le (by simp)
    have hG_eq : G = H + (-η_H) • (fun w : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖w‖ ^ (2 * k)) := by
      ext w; simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hnorm_sc : ContDiffAt ℝ 2
        ((-η_H) • (fun w : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖w‖ ^ (2 * k))) z :=
      ((hnorm_sm.of_le (by simp)).const_smul (-η_H)).contDiffAt
    rw [hG_eq, TauCeti.leviForm_add hH_at hnorm_sc,
      LinearMap.add_apply, LinearMap.add_apply, Complex.add_re, TauCeti.leviForm_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    have hbn := (re_leviForm_norm_even_pow_bounds
      ((contDiff_norm_sq_euclidean (m + 1)).of_le (by simp)) hk z v).2
    rw [mem_sphere_zero_iff_norm.mp hz.1, one_pow, mul_one] at hbn
    have hηk : η_H * (k : ℝ) ^ 2 ≤ c_H / 2 := by
      calc η_H * (k : ℝ) ^ 2 ≤ η_H * ((k : ℝ) ^ 2 + 1) := by nlinarith
        _ = c_H / 2 := by dsimp only [η_H]; field_simp
    have h1 := hH_sph z hz v
    nlinarith [sq_nonneg ‖v‖]
  exact ⟨G, A_G, c_H / 2, hAG_pos, half_pos hcH_pos, hG_inf, hG_hom, hG_bd, hG_gap, hG_sph⟩

/-- Part I of Noell's homogeneous PSH bumping theorem: every smooth `2 * k`-homogeneous
plurisubharmonic function `P : ℂ^{m+1} → ℝ` (`1 ≤ k`) without harmonic complex lines admits a
`C^2` (and `C^∞` on `{0}ᶜ`) `2 * k`-homogeneous plurisubharmonic perturbation `G` with uniform
radial gap `G z' + η_G * ‖z'‖ ^ (2 * k) ≤ P z'`, strict Levi lower bound
`c_G * ‖z'‖ ^ (2 * k - 2) * ‖v'‖ ^ 2 ≤ (TauCeti.leviForm G z' v' v').re`, and consequently
`IsBumpableHomogeneousPSH (m + 1) k P`. -/
theorem exists_strictly_psh_homogeneous_perturbation {m k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z' ↦ (P z' : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) P)
    (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine (m + 1) P v) :
    ∃ (G : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (η_G c_G : ℝ),
      0 < η_G ∧ 0 < c_G ∧ ContDiff ℝ 2 G ∧ ContDiffOn ℝ ∞ G ({0}ᶜ) ∧
      IsRealHomogeneous (m + 1) (2 * k : ℝ) G ∧
      IsPlurisubharmonicOn (fun z' ↦ (G z' : EReal)) univ ∧
      (∀ z', G z' + η_G * ‖z'‖ ^ (2 * k) ≤ P z') ∧
      (∀ z' v', c_G * ‖z'‖ ^ (2 * k - 2) * ‖v'‖ ^ 2 ≤ (TauCeti.leviForm G z' v' v').re) ∧
      IsBumpableHomogeneousPSH (m + 1) k P := by
  suffices hmain : ∃ (G : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (η_G c_G : ℝ),
      0 < η_G ∧ 0 < c_G ∧ ContDiff ℝ 2 G ∧ ContDiffOn ℝ ∞ G ({0}ᶜ) ∧
      IsRealHomogeneous (m + 1) (2 * k : ℝ) G ∧
      IsPlurisubharmonicOn (fun z' ↦ (G z' : EReal)) univ ∧
      (∀ z', G z' + η_G * ‖z'‖ ^ (2 * k) ≤ P z') ∧
      (∀ z' v', c_G * ‖z'‖ ^ (2 * k - 2) * ‖v'‖ ^ 2 ≤ (TauCeti.leviForm G z' v' v').re) by
    obtain ⟨G, η_G, c_G, hη, hc, hG_c2, hG_inf, hG_hom, hG_psh, hgap, hlevi⟩ := hmain
    obtain ⟨M_P, _, hMP_nn, _, hMP, _⟩ :=
      bounds_of_contDiff_two_hom hk (hP_sm.of_le (by simp)) hP_hom
    let ε : ℝ := η_G / (2 * (M_P + 1))
    have hε_pos : 0 < ε := div_pos hη (by linarith)
    have hfrac : η_G * M_P / (2 * (M_P + 1)) ≤ η_G / 2 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (M_P + 1)) two_pos]
      nlinarith
    have hεP : ∀ z, ε * |P z| ≤ (η_G / 2) * ‖z‖ ^ (2 * k) := fun z ↦ by
      calc ε * |P z| ≤ ε * (M_P * ‖z‖ ^ (2 * k)) := mul_le_mul_of_nonneg_left (hMP z) hε_pos.le
        _ = (η_G * M_P / (2 * (M_P + 1))) * ‖z‖ ^ (2 * k) := by dsimp only [ε]; ring
        _ ≤ (η_G / 2) * ‖z‖ ^ (2 * k) :=
            mul_le_mul_of_nonneg_right hfrac (pow_nonneg (norm_nonneg z) _)
    have hbump : IsBumpableHomogeneousPSH (m + 1) k P :=
      ⟨G, ε, hε_pos, hG_c2.continuous, hG_inf.mono fun _ h ↦ h.1, hG_hom, hG_psh,
        fun z ↦ by
          have h1 := hgap z
          have h2 := hεP z
          have h3 : 0 ≤ η_G * ‖z‖ ^ (2 * k) := by positivity
          linarith,
        fun z hz _ ↦ by
          have hpos : 0 < η_G * ‖z‖ ^ (2 * k) := mul_pos hη (pow_pos (norm_pos_iff.mpr hz) (2 * k))
          linarith [hgap z, hεP z]⟩
    exact ⟨G, η_G, c_G, hη, hc, hG_c2, hG_inf, hG_hom, hG_psh, hgap, hlevi, hbump⟩
  by_cases hk1 : k = 1
  · subst hk1
    exact exists_strictly_psh_hom_deg_two hP_psh hP_sm hP_hom hno_harm
  have hk2 : 2 ≤ k := by omega
  obtain ⟨G, A_G, c_G, hAG, hcG, hG_inf, hG_hom, _, hG_gap, hG_sph⟩ :=
    exists_local_psh_perturbation_bounded hk hP_psh hP_sm hP_hom isOpen_empty isOpen_univ
      (subset_univ _) fun _ _ hf hh hPf _ ↦
        no_harmonic_holomorphic_curve hk hP_sm hP_hom hno_harm zero_lt_one hf hh hPf
  have hG_hom_nat : IsRealHomogeneous (m + 1) ((2 * k : ℕ) : ℝ) G := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hG_hom
  have hG_c2 : ContDiff ℝ 2 G := contDiff_two_of_hom (by omega) hG_inf hG_hom_nat
  let Sph : Set (EuclideanSpace ℂ (Fin (m + 1))) := sphere 0 1
  have hSph_sub : Sph ⊆ ({0}ᶜ) := fun u hu h0 ↦ by subst h0; simp [Sph] at hu
  have hG_levi_all : ∀ z v,
      c_G * ‖z‖ ^ (2 * k - 2) * ‖v‖ ^ 2 ≤ (TauCeti.leviForm G z v v).re := fun z v ↦ by
    by_cases hz : z = 0
    · subst hz
      rw [norm_zero, zero_pow (by omega), mul_zero, zero_mul]
      have hcont : Continuous (fun w : EuclideanSpace ℂ (Fin (m + 1)) ↦
          (TauCeti.leviForm G w v v).re) :=
        continuousOn_univ.mp ((re_leviForm_continuous_pair isOpen_univ hG_c2.contDiffOn).comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩))
      have hseq : Tendsto (fun t : ℝ ↦ (TauCeti.leviForm G
          (t • EuclideanSpace.single 0 (1 : ℂ)) v v).re)
          (𝓝[>] (0 : ℝ)) (𝓝 ((TauCeti.leviForm G 0 v v).re)) := by
        have h1 : Continuous (fun t : ℝ ↦ (TauCeti.leviForm G
            (t • EuclideanSpace.single 0 (1 : ℂ)) v v).re) :=
          hcont.comp (continuous_id.smul continuous_const)
        have h0 := (h1.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa only [zero_smul] using h0
      refine ge_of_tendsto hseq ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Ioi] at ht
      have hu : (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin (m + 1))) ∈ Sph := by
        simp [Sph]
      rw [re_leviForm_hom_smul (by omega) hG_c2.contDiffOn hG_hom_nat ht (hSph_sub hu) v]
      exact mul_nonneg (pow_nonneg ht.le _)
        (le_trans (by positivity) (hG_sph _ ⟨hu, Set.notMem_empty _⟩ v))
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hu : (‖z‖⁻¹ • z) ∈ Sph := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hzeq : z = ‖z‖ • (‖z‖⁻¹ • z) := by
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      conv_rhs => rw [hzeq]
      rw [re_leviForm_hom_smul (by omega) hG_c2.contDiffOn hG_hom_nat hpos (hSph_sub hu) v]
      have h1 := hG_sph _ ⟨hu, Set.notMem_empty _⟩ v
      have h2 : 0 ≤ ‖z‖ ^ (2 * k - 2) := pow_nonneg hpos.le _
      nlinarith
  have hG_psh : IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) univ :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hG_c2.contDiffOn).2
      fun z _ v ↦ le_trans (by positivity) (hG_levi_all z v)
  exact ⟨G, A_G, c_G, hAG, hcG, hG_c2, hG_inf, hG_hom, hG_psh, hG_gap, hG_levi_all⟩

end

end Complex
