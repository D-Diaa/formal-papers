module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiSymbol

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel

/-!
# Derivative and Hörmander Estimates for the Oscillatory Bogovskii Kernel

This module establishes the off-diagonal smoothness, measurability, uniform gradient bound
$$\|\nabla \partial_{z_k} F_{j,v}(z)\| \le C_K (1 + \|v\|)^2 \|z\|^{-4} \qquad (z \ne 0),$$
and the resulting uniform Hörmander integral estimate on $\mathbb{R}^3$ for the rescaled derivative
kernel $(1 + \|v\|)^{-2} \partial_{z_k} F_{j,v}(x - y)$.

## Main declarations

* `TauCeti.PDE.bogovskiiDerivKernel`: the off-diagonal derivative kernel
  $K_{j,k,v}(z) = \partial_{z_k} F_{j,v}(z)$.
* `TauCeti.PDE.contDiffAt_bogovskiiOscKernel`: smoothness of $F_{j,v}$ away from the origin.
* `TauCeti.PDE.measurable_bogovskiiDerivKernel`: measurability of $K_{j,k,v}$.
* `TauCeti.PDE.stronglyMeasurable_bogovskiiDerivKernel_clm`: strong measurability of the kernel
  viewed as a multiplication operator $(x, y) \mapsto (c \mapsto K_{j,k,v}(x - y) c)$.
* `TauCeti.PDE.exists_hormander_bogovskiiDerivKernel`: uniform Hörmander estimate for the rescaled
  oscillatory derivative kernel.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real InnerProductSpace

/-! ### Off-Diagonal Derivative Kernel and Regularity -/

/-- Explicit off-diagonal derivative kernel $K_{j,k,v}(z) = \partial_{z_k} F_{j,v}(z)$. -/
def bogovskiiDerivKernel (ψ : ℝ → ℝ) (j k : Fin 3) (v : Euclid3) (z : Euclid3) : ℂ :=
  partialDerivComplex k (bogovskiiOscKernel ψ j v) z

/-- Pointwise evaluation of `bogovskiiDerivKernel`. -/
lemma bogovskiiDerivKernel_apply (ψ : ℝ → ℝ) (j k : Fin 3) (v z : Euclid3) :
    bogovskiiDerivKernel ψ j k v z =
      partialDerivComplex k (bogovskiiOscKernel ψ j v) z := rfl

/-- The oscillatory kernel $F_{j,v}$ is $C^\infty$ at every nonzero point $z \in \mathbb{R}^3$. -/
lemma contDiffAt_bogovskiiOscKernel {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (j : Fin 3)
    (v : Euclid3) {z : Euclid3} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (bogovskiiOscKernel ψ j v) z := by
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ ‖x‖) z :=
    contDiffAt_norm ℝ hz
  have hpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h1 : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ ψ ‖x‖) z := hψ.contDiffAt.comp z hnorm
  have h2 : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ x j / ‖x‖ ^ 3) z :=
    ((PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffAt).div (hnorm.pow 3)
      (pow_ne_zero 3 hpos)
  have h3 : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ ⟪x, v⟫_ℝ / ‖x‖) z :=
    ((innerSL ℝ v).contDiff.contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ real_inner_comm v x)).div hnorm hpos
  rw [funext (bogovskiiOscKernel_apply ψ j v)]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (h1.mul h2)).mul
    (Complex.contDiff_exp.contDiffAt.comp z
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z h3)))

/-- Measurability of the derivative kernel $K_{j,k,v}$ on $\mathbb{R}^3$. -/
lemma measurable_bogovskiiDerivKernel {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (j k : Fin 3) (v : Euclid3) :
    Measurable (bogovskiiDerivKernel ψ j k v) := by
  have hcontOn : ContinuousOn (bogovskiiDerivKernel ψ j k v) ({0}ᶜ : Set Euclid3) := by
    intro z hz
    have hcd := contDiffAt_bogovskiiOscKernel hψ j v (Set.mem_compl_singleton_iff.mp hz)
    have hf : ContinuousAt (fderiv ℝ (bogovskiiOscKernel ψ j v)) z :=
      (hcd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt
    exact (((ContinuousLinearMap.apply ℝ ℂ
      (EuclideanSpace.single k 1)).continuous.continuousAt.comp hf)).continuousWithinAt
  exact measurable_of_measurable_on_compl_singleton 0
    (continuousOn_iff_continuous_domRestrict.mp hcontOn).measurable

/-- Strong measurability of the multiplication-operator kernel
$(x, y) \mapsto (c \mapsto K_{j,k,v}(x - y) c)$. -/
lemma stronglyMeasurable_bogovskiiDerivKernel_clm {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (j k : Fin 3) (v : Euclid3) :
    StronglyMeasurable (Function.uncurry fun x y : Euclid3 ↦
      (ContinuousLinearMap.lsmul ℝ ℂ
        (bogovskiiDerivKernel ψ j k v (x - y)) : ℂ →L[ℝ] ℂ)) := by
  have hmeasK := measurable_bogovskiiDerivKernel hψ j k v
  have hmul : Continuous (fun c : ℂ ↦
      (ContinuousLinearMap.lsmul ℝ ℂ c : ℂ →L[ℝ] ℂ)) :=
    (ContinuousLinearMap.lsmul ℝ ℂ).continuous
  exact (hmul.measurable.comp
    (hmeasK.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable

/-! ### Auxiliary Derivative Bounds -/

private lemma hasFDerivAt_norm_euclid {z : Euclid3} (hz : z ≠ 0) :
    HasFDerivAt (fun x : Euclid3 ↦ ‖x‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖z‖ ^ 2))) (‖z‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')
  have h2 := h1.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have heq : (Real.sqrt ∘ fun x : Euclid3 ↦ ‖x‖ ^ 2) = fun x ↦ ‖x‖ := by
    ext x; exact Real.sqrt_sq (norm_nonneg x)
  rw [heq] at h2
  convert h2 using 1
  rw [Real.sqrt_sq hpos.le]
  ext w
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma fderiv_norm_euclid_apply {z : Euclid3} (hz : z ≠ 0) (w : Euclid3) :
    fderiv ℝ (fun x : Euclid3 ↦ ‖x‖) z w = ⟪z, w⟫_ℝ / ‖z‖ := by
  rw [(hasFDerivAt_norm_euclid hz).fderiv]
  simp [div_eq_inv_mul]

private lemma hasFDerivAt_norm_zpow (m : ℤ) {z : Euclid3} (hz : z ≠ 0) :
    HasFDerivAt (fun x : Euclid3 ↦ ‖x‖ ^ m)
      ((m * ‖z‖ ^ (m - 1)) • (fderiv ℝ (fun x : Euclid3 ↦ ‖x‖) z)) z := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ m) (m * ‖z‖ ^ (m - 1)) ‖z‖ :=
    hasDerivAt_zpow m ‖z‖ (Or.inl (norm_ne_zero_iff.mpr hz))
  have h2 :
      HasFDerivAt (fun x : Euclid3 ↦ ‖x‖) (fderiv ℝ (fun x : Euclid3 ↦ ‖x‖) z) z :=
    (hasFDerivAt_norm_euclid hz).differentiableAt.hasFDerivAt
  exact h1.comp_hasFDerivAt z h2

private lemma exists_radial_cutoff_deriv_bounds {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : HasCompactSupport ψ) {R : ℝ} (hR : 0 < R)
    (hψ1 : ∀ r : ℝ, |r| ≤ R → ψ r = 1) :
    ∃ C_A : ℝ, 0 < C_A ∧
      (∀ z : Euclid3, |ψ ‖z‖| ≤ C_A) ∧
      (∀ z : Euclid3, z ≠ 0 →
        ‖fderiv ℝ (fun x : Euclid3 ↦ ψ ‖x‖) z‖ ≤ C_A * ‖z‖⁻¹) ∧
      (∀ z : Euclid3, z ≠ 0 →
        ‖fderiv ℝ (fderiv ℝ (fun x : Euclid3 ↦ ψ ‖x‖)) z‖ ≤
          C_A * (‖z‖ ^ 2)⁻¹) := by
  let A : Euclid3 → ℝ := fun z ↦ ψ ‖z‖
  have hA_smooth : ContDiff ℝ ∞ A := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < R
    · refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with y hy
      exact hψ1 ‖y‖ (by rw [abs_of_nonneg (norm_nonneg y)]; exact (mem_ball_zero_iff.mp hy).le)
    · exact hψ.contDiffAt.comp z (contDiffAt_norm ℝ (by
        intro h0; subst h0; simp at hz; linarith))
  obtain ⟨R₂, hR₂pos, hR₂sub⟩ : ∃ R₂ > 0, tsupport ψ ⊆ ball 0 R₂ := by
    obtain ⟨R₂, hR₂⟩ := hψs.isBounded.subset_ball (0 : ℝ)
    exact ⟨max R₂ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hR₂.trans (ball_subset_ball (le_max_left _ _))⟩
  have hA_tsub : tsupport A ⊆ closedBall 0 R₂ :=
    closure_minimal (fun y hy ↦ by
      rw [Function.mem_support] at hy
      by_contra hny
      exact hy (image_eq_zero_of_notMem_tsupport (f := ψ) fun hmy ↦ by
        have := hR₂sub hmy
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)] at this
        exact hny (mem_closedBall_zero_iff.mpr this.le))) isClosed_closedBall
  have hA_supp : HasCompactSupport A :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₂)
      (subset_tsupport A |>.trans hA_tsub)
  obtain ⟨M₀, hM₀⟩ :=
    hA_smooth.continuous.norm.bddAbove_range_of_hasCompactSupport hA_supp.norm
  obtain ⟨M₁, hM₁⟩ :=
    (hA_smooth.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
      (hA_supp.fderiv ℝ).norm
  have hA1_smooth : ContDiff ℝ ∞ (fderiv ℝ A) := hA_smooth.fderiv_right (by simp)
  obtain ⟨M₂, hM₂⟩ :=
    (hA1_smooth.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
      ((hA_supp.fderiv ℝ).fderiv ℝ).norm
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg (A 0)).trans (hM₀ ⟨0, rfl⟩)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ ⟨0, rfl⟩)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ ⟨0, rfl⟩)
  let C_A : ℝ := max 1 (max M₀ (max (M₁ * R₂) (M₂ * R₂ ^ 2)))
  refine ⟨C_A, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h : ‖A z‖ ≤ M₀ := hM₀ ⟨z, rfl⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  · by_cases hzR : ‖z‖ ≤ R₂
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have h1 : ‖fderiv ℝ A z‖ ≤ M₁ := hM₁ ⟨z, rfl⟩
      have h2 : (1 : ℝ) ≤ R₂ * ‖z‖⁻¹ := (le_mul_inv_iff₀ hpos).mpr (by linarith)
      calc ‖fderiv ℝ A z‖ = ‖fderiv ℝ A z‖ * 1 := (mul_one _).symm
        _ ≤ M₁ * (R₂ * ‖z‖⁻¹) := mul_le_mul h1 h2 zero_le_one hM₁0
        _ = (M₁ * R₂) * ‖z‖⁻¹ := by ring
        _ ≤ C_A * ‖z‖⁻¹ := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)
    · have hnot : z ∉ tsupport A := fun hm ↦ hzR (mem_closedBall_zero_iff.mp (hA_tsub hm))
      rw [fderiv_of_notMem_tsupport ℝ hnot, norm_zero]
      positivity
  · by_cases hzR : ‖z‖ ≤ R₂
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have h1 : ‖fderiv ℝ (fderiv ℝ A) z‖ ≤ M₂ := hM₂ ⟨z, rfl⟩
      have h2 : (1 : ℝ) ≤ R₂ ^ 2 * (‖z‖ ^ 2)⁻¹ :=
        (le_mul_inv_iff₀ (pow_pos hpos 2)).mpr (by
          rw [one_mul]; exact pow_le_pow_left₀ hpos.le hzR 2)
      calc ‖fderiv ℝ (fderiv ℝ A) z‖
          = ‖fderiv ℝ (fderiv ℝ A) z‖ * 1 := (mul_one _).symm
        _ ≤ M₂ * (R₂ ^ 2 * (‖z‖ ^ 2)⁻¹) := mul_le_mul h1 h2 zero_le_one hM₂0
        _ = (M₂ * R₂ ^ 2) * (‖z‖ ^ 2)⁻¹ := by ring
        _ ≤ C_A * (‖z‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
            (by positivity)
    · have hnot : z ∉ tsupport (fderiv ℝ A) := fun hm ↦
        hzR (mem_closedBall_zero_iff.mp ((tsupport_fderiv_subset ℝ).trans hA_tsub hm))
      rw [fderiv_of_notMem_tsupport ℝ hnot, norm_zero]
      positivity

private lemma hom_coord_deriv_bounds (j : Fin 3) {z : Euclid3} (hz : z ≠ 0) :
    |z j / ‖z‖ ^ 3| ≤ ‖z‖⁻¹ ^ 2 ∧
    ‖fderiv ℝ (fun x : Euclid3 ↦ x j / ‖x‖ ^ 3) z‖ ≤ 4 * ‖z‖⁻¹ ^ 3 ∧
    ‖fderiv ℝ (fderiv ℝ (fun x : Euclid3 ↦ x j / ‖x‖ ^ 3)) z‖ ≤
      24 * ‖z‖⁻¹ ^ 4 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let pj : Euclid3 →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) j
  have h0 : |z j / ‖z‖ ^ 3| ≤ ‖z‖⁻¹ ^ 2 := by
    have hj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    rw [abs_div, abs_pow, abs_of_pos hpos, inv_pow, div_le_iff₀ (pow_pos hpos 3)]
    calc |z j| ≤ ‖z‖ := hj
      _ = (‖z‖ ^ 2)⁻¹ * ‖z‖ ^ 3 := by field_simp
  have hB_eq : (fun x : Euclid3 ↦ x j / ‖x‖ ^ 3) = fun x ↦ x j * ‖x‖ ^ (-3 : ℤ) := by
    ext x; rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hD1_at : ∀ x : Euclid3, x ≠ 0 →
      fderiv ℝ (fun y : Euclid3 ↦ y j / ‖y‖ ^ 3) x =
        ‖x‖ ^ (-3 : ℤ) • pj - (3 * x j * ‖x‖ ^ (-5 : ℤ)) • (innerSL ℝ x) := by
    intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hB_eq]
    have hprod := pj.hasFDerivAt.mul (hasFDerivAt_norm_zpow (-3) hx)
    rw [show (fun y : Euclid3 ↦ y j * ‖y‖ ^ (-3 : ℤ)) =
        (fun y : Euclid3 ↦ pj y) * (fun y : Euclid3 ↦ ‖y‖ ^ (-3 : ℤ)) from rfl,
      hprod.fderiv]
    ext w
    simp only [add_apply, sub_apply,
      smul_apply, pj, PiLp.proj_apply, innerSL_apply_apply,
      fderiv_norm_euclid_apply hx w, smul_eq_mul]
    have : ‖x‖ ^ (-3 - 1 : ℤ) = ‖x‖ ^ (-4 : ℤ) := by norm_num
    have h5 : ‖x‖ ^ (-5 : ℤ) = ‖x‖ ^ (-4 : ℤ) / ‖x‖ := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hxpos.ne']; norm_num
    rw [this, h5]; ring
  have h1_bd :
      ‖fderiv ℝ (fun y : Euclid3 ↦ y j / ‖y‖ ^ 3) z‖ ≤ 4 * ‖z‖⁻¹ ^ 3 := by
    rw [hD1_at z hz]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (zpow_pos hpos _), zpow_neg, zpow_ofNat, ← inv_pow]
    have hproj : ‖pj‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simpa [pj] using PiLp.norm_apply_le w j
    have hinner : ‖innerSL ℝ z‖ = ‖z‖ := by simp [innerSL_apply_norm]
    have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    have ht1 : ‖z‖⁻¹ ^ 3 * ‖pj‖ ≤ ‖z‖⁻¹ ^ 3 :=
      mul_le_of_le_one_right (by positivity) hproj
    have ht2 : |3 * z j * ‖z‖ ^ (-5 : ℤ)| * ‖innerSL ℝ z‖ ≤ 3 * ‖z‖⁻¹ ^ 3 := by
      rw [hinner, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (zpow_pos hpos _), zpow_neg, zpow_ofNat]
      calc 3 * |z j| * (‖z‖ ^ 5)⁻¹ * ‖z‖
          ≤ 3 * ‖z‖ * (‖z‖ ^ 5)⁻¹ * ‖z‖ := by gcongr
        _ = 3 * ‖z‖⁻¹ ^ 3 := by field_simp
    linarith
  have h2_bd :
      ‖fderiv ℝ (fderiv ℝ (fun y : Euclid3 ↦ y j / ‖y‖ ^ 3)) z‖ ≤
        24 * ‖z‖⁻¹ ^ 4 := by
    have hev : fderiv ℝ (fun y : Euclid3 ↦ y j / ‖y‖ ^ 3) =ᶠ[𝓝 z]
        fun x ↦ ‖x‖ ^ (-3 : ℤ) • pj -
          (3 * x j * ‖x‖ ^ (-5 : ℤ)) • (innerSL ℝ x) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hz)]
        with x hx using hD1_at x (Set.mem_compl_singleton_iff.mp hx)
    rw [hev.fderiv_eq]
    have hd_p1 := (hasFDerivAt_norm_zpow (-3) hz).smul_const pj
    have hmul5 := pj.hasFDerivAt.mul (hasFDerivAt_norm_zpow (-5) hz)
    have hd_coeff : HasFDerivAt (fun x : Euclid3 ↦ 3 * x j * ‖x‖ ^ (-5 : ℤ))
        ((3 : ℝ) • (z j • (((-5 : ℤ) * ‖z‖ ^ (-5 - 1 : ℤ)) •
            fderiv ℝ (fun x : Euclid3 ↦ ‖x‖) z) +
          ‖z‖ ^ (-5 : ℤ) • pj)) z := by
      convert hmul5.const_mul 3 using 1
      · ext x; simp [pj]; ring
      · simp [pj]
    have hd_p2 := hd_coeff.smul (innerSL ℝ).hasFDerivAt
    have hd_sub := hd_p1.sub hd_p2
    let F1 : Euclid3 → Euclid3 →L[ℝ] ℝ :=
      fun x ↦ ‖x‖ ^ (-3 : ℤ) • pj - (3 * x j * ‖x‖ ^ (-5 : ℤ)) • (innerSL ℝ x)
    have hF1_eq : F1 = (fun x : Euclid3 ↦ ‖x‖ ^ (-3 : ℤ) • pj) -
        ((fun x : Euclid3 ↦ 3 * x j * ‖x‖ ^ (-5 : ℤ)) • ⇑(innerSL ℝ)) := rfl
    change ‖fderiv ℝ F1 z‖ ≤ 24 * ‖z‖⁻¹ ^ 4
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have h_eval : fderiv ℝ F1 z w u =
          (-3 * ‖z‖ ^ (-5 : ℤ) * ⟪z, w⟫_ℝ) * u j -
          (3 * w j * ‖z‖ ^ (-5 : ℤ) -
            15 * z j * ‖z‖ ^ (-7 : ℤ) * ⟪z, w⟫_ℝ) * ⟪z, u⟫_ℝ -
          (3 * z j * ‖z‖ ^ (-5 : ℤ)) * ⟪w, u⟫_ℝ := by
      rw [hF1_eq, hd_sub.fderiv]
      have h_in : ∀ a b : Euclid3, ((innerSL ℝ) a) b = ⟪a, b⟫_ℝ := fun _ _ ↦ rfl
      simp only [sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, pj, PiLp.proj_apply,
        h_in, fderiv_norm_euclid_apply hz w, smul_eq_mul]
      have h4 : ‖z‖ ^ (-3 - 1 : ℤ) = ‖z‖ ^ (-5 : ℤ) * ‖z‖ := by
        rw [← zpow_add_one₀ hpos.ne']; norm_num
      have h6 : ‖z‖ ^ (-5 - 1 : ℤ) = ‖z‖ ^ (-7 : ℤ) * ‖z‖ := by
        rw [← zpow_add_one₀ hpos.ne']; norm_num
      rw [h4, h6]
      field_simp [hpos.ne']
      ring
    rw [h_eval, Real.norm_eq_abs]
    have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    have hwj : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
    have huj : |u j| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
    have hzw : |⟪z, w⟫_ℝ| ≤ ‖z‖ * ‖w‖ := abs_real_inner_le_norm z w
    have hzu : |⟪z, u⟫_ℝ| ≤ ‖z‖ * ‖u‖ := abs_real_inner_le_norm z u
    have hwu : |⟪w, u⟫_ℝ| ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
    have hp5 : 0 < ‖z‖ ^ (-5 : ℤ) := zpow_pos hpos _
    have hp7 : 0 < ‖z‖ ^ (-7 : ℤ) := zpow_pos hpos _
    have ha1 :
        |(-3 * ‖z‖ ^ (-5 : ℤ) * ⟪z, w⟫_ℝ) * u j| ≤ 3 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos hp5, zpow_neg, zpow_ofNat]
      calc 3 * (‖z‖ ^ 5)⁻¹ * |⟪z, w⟫_ℝ| * |u j|
          ≤ 3 * (‖z‖ ^ 5)⁻¹ * (‖z‖ * ‖w‖) * ‖u‖ := by gcongr
        _ = 3 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ := by field_simp
    have ha2 :
        |(3 * w j * ‖z‖ ^ (-5 : ℤ) -
          15 * z j * ‖z‖ ^ (-7 : ℤ) * ⟪z, w⟫_ℝ) * ⟪z, u⟫_ℝ| ≤
          18 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ := by
      rw [abs_mul]
      have hpart :
          |3 * w j * ‖z‖ ^ (-5 : ℤ) - 15 * z j * ‖z‖ ^ (-7 : ℤ) * ⟪z, w⟫_ℝ| ≤
            18 * (‖z‖ ^ 5)⁻¹ * ‖w‖ := by
        refine (abs_sub _ _).trans ?_
        have hp1 : |3 * w j * ‖z‖ ^ (-5 : ℤ)| ≤ 3 * (‖z‖ ^ 5)⁻¹ * ‖w‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hp5,
            zpow_neg, zpow_ofNat]
          calc 3 * |w j| * (‖z‖ ^ 5)⁻¹ ≤ 3 * ‖w‖ * (‖z‖ ^ 5)⁻¹ := by gcongr
            _ = 3 * (‖z‖ ^ 5)⁻¹ * ‖w‖ := by ring
        have hp2 :
            |15 * z j * ‖z‖ ^ (-7 : ℤ) * ⟪z, w⟫_ℝ| ≤ 15 * (‖z‖ ^ 5)⁻¹ * ‖w‖ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15),
            abs_of_pos hp7, zpow_neg, zpow_ofNat]
          calc 15 * |z j| * (‖z‖ ^ 7)⁻¹ * |⟪z, w⟫_ℝ|
              ≤ 15 * ‖z‖ * (‖z‖ ^ 7)⁻¹ * (‖z‖ * ‖w‖) := by gcongr
            _ = 15 * (‖z‖ ^ 5)⁻¹ * ‖w‖ := by field_simp
        linarith
      calc |3 * w j * ‖z‖ ^ (-5 : ℤ) -
            15 * z j * ‖z‖ ^ (-7 : ℤ) * ⟪z, w⟫_ℝ| * |⟪z, u⟫_ℝ|
          ≤ (18 * (‖z‖ ^ 5)⁻¹ * ‖w‖) * (‖z‖ * ‖u‖) := by gcongr
        _ = 18 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ := by field_simp
    have ha3 :
        |(3 * z j * ‖z‖ ^ (-5 : ℤ)) * ⟪w, u⟫_ℝ| ≤ 3 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos hp5, zpow_neg, zpow_ofNat]
      calc 3 * |z j| * (‖z‖ ^ 5)⁻¹ * |⟪w, u⟫_ℝ|
          ≤ 3 * ‖z‖ * (‖z‖ ^ 5)⁻¹ * (‖w‖ * ‖u‖) := by gcongr
        _ = 3 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ := by field_simp
    have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      linarith [abs_sub (a - b) c, abs_sub a b]
    calc _ ≤ _ := htri _ _ _
      _ ≤ 3 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ + 18 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ +
          3 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ := by linarith
      _ = 24 * ‖z‖⁻¹ ^ 4 * ‖w‖ * ‖u‖ := by ring
  exact ⟨h0, h1_bd, h2_bd⟩

private lemma osc_phase_deriv_bounds (v : Euclid3) {z : Euclid3} (hz : z ≠ 0) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((⟪z, v⟫_ℝ / ‖z‖ : ℝ) : ℂ))‖ = 1 ∧
    ‖fderiv ℝ (fun x : Euclid3 ↦
      Complex.exp (2 * Real.pi * Complex.I * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ))) z‖ ≤
      4 * Real.pi * ‖v‖ * ‖z‖⁻¹ ∧
    ‖fderiv ℝ (fderiv ℝ (fun x : Euclid3 ↦
      Complex.exp (2 * Real.pi * Complex.I * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ)))) z‖ ≤
      (16 * Real.pi + 16 * Real.pi ^ 2) * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 2 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let φ : Euclid3 → ℝ := fun x ↦ ⟪x, v⟫_ℝ / ‖x‖
  let Cv : Euclid3 → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((φ x : ℝ) : ℂ))
  have hφ_eq : φ = fun x ↦ ⟪x, v⟫_ℝ * ‖x‖ ^ (-1 : ℤ) := by
    ext x; simp [φ, div_eq_mul_inv]
  have hinner_fderiv (x : Euclid3) :
      HasFDerivAt (fun y : Euclid3 ↦ ⟪y, v⟫_ℝ) (innerSL ℝ v) x :=
    ((innerSL ℝ v).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ real_inner_comm v y)
  have hDφ_at : ∀ x : Euclid3, x ≠ 0 →
      fderiv ℝ φ x =
        ‖x‖ ^ (-1 : ℤ) • innerSL ℝ v -
          (⟪x, v⟫_ℝ * ‖x‖ ^ (-3 : ℤ)) • innerSL ℝ x := by
    intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hφ_eq]
    have hprod := (hinner_fderiv x).mul (hasFDerivAt_norm_zpow (-1) hx)
    rw [show (fun y : Euclid3 ↦ ⟪y, v⟫_ℝ * ‖y‖ ^ (-1 : ℤ)) =
        (fun y : Euclid3 ↦ ⟪y, v⟫_ℝ) * (fun y : Euclid3 ↦ ‖y‖ ^ (-1 : ℤ)) from rfl,
      hprod.fderiv]
    ext w
    simp only [add_apply, sub_apply,
      smul_apply, innerSL_apply_apply, fderiv_norm_euclid_apply hx w, smul_eq_mul]
    have h2' : ‖x‖ ^ (-1 - 1 : ℤ) = ‖x‖ ^ (-3 : ℤ) * ‖x‖ := by
      rw [← zpow_add_one₀ hxpos.ne']; norm_num
    rw [h2']
    field_simp [hxpos.ne']
    ring
  have hDφ_bd : ‖fderiv ℝ φ z‖ ≤ 2 * ‖v‖ * ‖z‖⁻¹ := by
    rw [hDφ_at z hz]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (zpow_pos hpos _), zpow_neg_one, innerSL_apply_norm, innerSL_apply_norm,
      abs_mul, abs_of_pos (zpow_pos hpos _), zpow_neg, zpow_ofNat]
    have hzv : |⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
    calc ‖z‖⁻¹ * ‖v‖ + |⟪z, v⟫_ℝ| * (‖z‖ ^ 3)⁻¹ * ‖z‖
        ≤ ‖z‖⁻¹ * ‖v‖ + (‖z‖ * ‖v‖) * (‖z‖ ^ 3)⁻¹ * ‖z‖ := by gcongr
      _ = 2 * ‖v‖ * ‖z‖⁻¹ := by field_simp; ring
  have hD2φ_bd : ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ 8 * ‖v‖ * ‖z‖⁻¹ ^ 2 := by
    have hev : fderiv ℝ φ =ᶠ[𝓝 z] fun x ↦
        ‖x‖ ^ (-1 : ℤ) • innerSL ℝ v -
          (⟪x, v⟫_ℝ * ‖x‖ ^ (-3 : ℤ)) • innerSL ℝ x := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hz)]
        with x hx using hDφ_at x (Set.mem_compl_singleton_iff.mp hx)
    rw [hev.fderiv_eq]
    have hd1 := (hasFDerivAt_norm_zpow (-1) hz).smul_const (innerSL ℝ v)
    have hd2 :=
      ((hinner_fderiv z).mul (hasFDerivAt_norm_zpow (-3) hz)).smul (innerSL ℝ).hasFDerivAt
    have hd_sub := hd1.sub hd2
    let F2 : Euclid3 → Euclid3 →L[ℝ] ℝ :=
      fun x ↦ ‖x‖ ^ (-1 : ℤ) • innerSL ℝ v - (⟪x, v⟫_ℝ * ‖x‖ ^ (-3 : ℤ)) • innerSL ℝ x
    have hF2_eq : F2 = (fun x : Euclid3 ↦ ‖x‖ ^ (-1 : ℤ) • innerSL ℝ v) -
        ((fun x : Euclid3 ↦ ⟪x, v⟫_ℝ) * (fun x : Euclid3 ↦ ‖x‖ ^ (-3 : ℤ))) •
          ⇑(innerSL ℝ) := rfl
    change ‖fderiv ℝ F2 z‖ ≤ 8 * ‖v‖ * ‖z‖⁻¹ ^ 2
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have h_eval : fderiv ℝ F2 z w u =
        -(‖z‖ ^ (-3 : ℤ) * ⟪z, w⟫_ℝ * ⟪v, u⟫_ℝ) -
        (‖z‖ ^ (-3 : ℤ) * ⟪v, w⟫_ℝ -
          3 * ⟪z, v⟫_ℝ * ‖z‖ ^ (-5 : ℤ) * ⟪z, w⟫_ℝ) * ⟪z, u⟫_ℝ -
        (⟪z, v⟫_ℝ * ‖z‖ ^ (-3 : ℤ)) * ⟪w, u⟫_ℝ := by
      rw [hF2_eq, hd_sub.fderiv]
      have h_in : ∀ a b : Euclid3, ((innerSL ℝ) a) b = ⟪a, b⟫_ℝ := fun _ _ ↦ rfl
      simp only [sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, Pi.mul_apply,
        h_in, fderiv_norm_euclid_apply hz w, smul_eq_mul]
      have h2' : ‖z‖ ^ (-1 - 1 : ℤ) = ‖z‖ ^ (-3 : ℤ) * ‖z‖ := by
        rw [← zpow_add_one₀ hpos.ne']; norm_num
      have h4' : ‖z‖ ^ (-3 - 1 : ℤ) = ‖z‖ ^ (-5 : ℤ) * ‖z‖ := by
        rw [← zpow_add_one₀ hpos.ne']; norm_num
      rw [h2', h4', real_inner_comm v z]
      field_simp [hpos.ne']
      ring
    rw [h_eval, Real.norm_eq_abs]
    have hzv : |⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
    have hzw : |⟪z, w⟫_ℝ| ≤ ‖z‖ * ‖w‖ := abs_real_inner_le_norm z w
    have hzu : |⟪z, u⟫_ℝ| ≤ ‖z‖ * ‖u‖ := abs_real_inner_le_norm z u
    have hvw : |⟪v, w⟫_ℝ| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
    have hvu : |⟪v, u⟫_ℝ| ≤ ‖v‖ * ‖u‖ := abs_real_inner_le_norm v u
    have hwu : |⟪w, u⟫_ℝ| ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
    have hp3 : 0 < ‖z‖ ^ (-3 : ℤ) := zpow_pos hpos _
    have hp5 : 0 < ‖z‖ ^ (-5 : ℤ) := zpow_pos hpos _
    have ha1 :
        |-(‖z‖ ^ (-3 : ℤ) * ⟪z, w⟫_ℝ * ⟪v, u⟫_ℝ)| ≤
          ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hp3, zpow_neg, zpow_ofNat]
      calc (‖z‖ ^ 3)⁻¹ * |⟪z, w⟫_ℝ| * |⟪v, u⟫_ℝ|
          ≤ (‖z‖ ^ 3)⁻¹ * (‖z‖ * ‖w‖) * (‖v‖ * ‖u‖) := by gcongr
        _ = ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by field_simp
    have ha2 :
        |(‖z‖ ^ (-3 : ℤ) * ⟪v, w⟫_ℝ -
          3 * ⟪z, v⟫_ℝ * ‖z‖ ^ (-5 : ℤ) * ⟪z, w⟫_ℝ) * ⟪z, u⟫_ℝ| ≤
          4 * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by
      rw [abs_mul]
      have hp :
          |‖z‖ ^ (-3 : ℤ) * ⟪v, w⟫_ℝ -
            3 * ⟪z, v⟫_ℝ * ‖z‖ ^ (-5 : ℤ) * ⟪z, w⟫_ℝ| ≤
            4 * ‖v‖ * (‖z‖ ^ 3)⁻¹ * ‖w‖ := by
        refine (abs_sub _ _).trans ?_
        have h1 :
            |‖z‖ ^ (-3 : ℤ) * ⟪v, w⟫_ℝ| ≤ ‖v‖ * (‖z‖ ^ 3)⁻¹ * ‖w‖ := by
          rw [abs_mul, abs_of_pos hp3, zpow_neg, zpow_ofNat]
          calc (‖z‖ ^ 3)⁻¹ * |⟪v, w⟫_ℝ|
              ≤ (‖z‖ ^ 3)⁻¹ * (‖v‖ * ‖w‖) := by gcongr
            _ = ‖v‖ * (‖z‖ ^ 3)⁻¹ * ‖w‖ := by ring
        have h2 :
            |3 * ⟪z, v⟫_ℝ * ‖z‖ ^ (-5 : ℤ) * ⟪z, w⟫_ℝ| ≤
              3 * ‖v‖ * (‖z‖ ^ 3)⁻¹ * ‖w‖ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos hp5, zpow_neg, zpow_ofNat]
          calc 3 * |⟪z, v⟫_ℝ| * (‖z‖ ^ 5)⁻¹ * |⟪z, w⟫_ℝ|
              ≤ 3 * (‖z‖ * ‖v‖) * (‖z‖ ^ 5)⁻¹ * (‖z‖ * ‖w‖) := by gcongr
            _ = 3 * ‖v‖ * (‖z‖ ^ 3)⁻¹ * ‖w‖ := by field_simp
        linarith
      calc _ ≤ (4 * ‖v‖ * (‖z‖ ^ 3)⁻¹ * ‖w‖) * (‖z‖ * ‖u‖) := by gcongr
        _ = 4 * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by field_simp
    have ha3 :
        |(⟪z, v⟫_ℝ * ‖z‖ ^ (-3 : ℤ)) * ⟪w, u⟫_ℝ| ≤
          ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by
      rw [abs_mul, abs_mul, abs_of_pos hp3, zpow_neg, zpow_ofNat]
      calc |⟪z, v⟫_ℝ| * (‖z‖ ^ 3)⁻¹ * |⟪w, u⟫_ℝ|
          ≤ (‖z‖ * ‖v‖) * (‖z‖ ^ 3)⁻¹ * (‖w‖ * ‖u‖) := by gcongr
        _ = ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by field_simp
    have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      linarith [abs_sub (a - b) c, abs_sub a b]
    calc _ ≤ _ := htri _ _ _
      _ ≤ ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ +
          4 * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ +
          ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by linarith
      _ = 6 * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by ring
      _ ≤ 8 * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by
          have : 0 ≤ ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by positivity
          linarith
  have hDC_at : ∀ x : Euclid3, x ≠ 0 →
      fderiv ℝ Cv x =
        (2 * Real.pi * Complex.I * Cv x) •
          (Complex.ofRealCLM.comp (fderiv ℝ φ x)) := by
    intro x hx
    have hφ_diff : DifferentiableAt ℝ φ x := by
      rw [hφ_eq]
      exact ((hinner_fderiv x).mul (hasFDerivAt_norm_zpow (-1) hx)).differentiableAt
    have harg : HasFDerivAt (fun y : Euclid3 ↦ 2 * Real.pi * Complex.I * ((φ y : ℝ) : ℂ))
        ((2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))) x := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp x hφ_diff.hasFDerivAt
      simpa [ContinuousLinearMap.smul_comp] using h1.const_mul (2 * Real.pi * Complex.I)
    have hcexp :=
      ((Complex.hasDerivAt_exp (2 * Real.pi * Complex.I * ((φ x : ℝ) : ℂ))).hasFDerivAt
        |>.restrictScalars ℝ).comp x harg
    rw [show Cv = Complex.exp ∘
        (fun y ↦ 2 * Real.pi * Complex.I * ((φ y : ℝ) : ℂ)) from rfl,
      hcexp.fderiv]
    ext w
    simp; ring
  have hC1_bd : ‖fderiv ℝ Cv z‖ ≤ 4 * Real.pi * ‖v‖ * ‖z‖⁻¹ := by
    rw [hDC_at z hz]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    have hCv1 : ‖Cv z‖ = 1 := norm_exp_two_pi_I_mul_real _
    rw [hCv1, mul_one]
    have hfw : |fderiv ℝ φ z w| ≤ 2 * ‖v‖ * ‖z‖⁻¹ * ‖w‖ := by
      calc |fderiv ℝ φ z w| = ‖fderiv ℝ φ z w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ φ z‖ * ‖w‖ := (fderiv ℝ φ z).le_opNorm w
        _ ≤ 2 * ‖v‖ * ‖z‖⁻¹ * ‖w‖ := by gcongr
    calc 2 * Real.pi * |fderiv ℝ φ z w|
        ≤ 2 * Real.pi * (2 * ‖v‖ * ‖z‖⁻¹ * ‖w‖) := by gcongr
      _ = 4 * Real.pi * ‖v‖ * ‖z‖⁻¹ * ‖w‖ := by ring
  have hC2_bd : ‖fderiv ℝ (fderiv ℝ Cv) z‖ ≤
      (16 * Real.pi + 16 * Real.pi ^ 2) * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 2 := by
    have hev : fderiv ℝ Cv =ᶠ[𝓝 z] fun x ↦
        (2 * Real.pi * Complex.I * Cv x) • (Complex.ofRealCLM.comp (fderiv ℝ φ x)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hz)]
        with x hx using hDC_at x (Set.mem_compl_singleton_iff.mp hx)
    rw [hev.fderiv_eq]
    have hφ_cd : ContDiffAt ℝ ∞ φ z :=
      ((innerSL ℝ v).contDiff.contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ real_inner_comm v x)).div (contDiffAt_norm ℝ hz)
        (norm_ne_zero_iff.mpr hz)
    have hCv_diff : DifferentiableAt ℝ Cv z :=
      (Complex.contDiff_exp.contDiffAt.comp z
        (contDiffAt_const.mul
          (Complex.ofRealCLM.contDiff.contDiffAt.comp z hφ_cd))).differentiableAt (by simp)
    have hd_scalar : DifferentiableAt ℝ (fun x ↦ 2 * Real.pi * Complex.I * Cv x) z :=
      hCv_diff.const_mul _
    have hd_clm : DifferentiableAt ℝ (fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ φ x)) z :=
      (ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM).differentiableAt.comp z
        ((hφ_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp))
    have hd_smul := hd_scalar.hasFDerivAt.smul hd_clm.hasFDerivAt
    rw [show (fun x ↦ (2 * Real.pi * Complex.I * Cv x) •
          (Complex.ofRealCLM.comp (fderiv ℝ φ x))) =
        (fun x ↦ 2 * Real.pi * Complex.I * Cv x) •
          (fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ φ x)) from rfl, hd_smul.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have h_eval :
        (((2 * Real.pi * Complex.I * Cv z) •
            fderiv ℝ (fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ φ x)) z +
          (fderiv ℝ (fun x ↦ 2 * Real.pi * Complex.I * Cv x) z).smulRight
            (Complex.ofRealCLM.comp (fderiv ℝ φ z))) w u) =
        (2 * Real.pi * Complex.I) * (fderiv ℝ Cv z w) * ((fderiv ℝ φ z u : ℝ) : ℂ) +
        (2 * Real.pi * Complex.I * Cv z) * ((fderiv ℝ (fderiv ℝ φ) z w u : ℝ) : ℂ) := by
      have hf_sc : fderiv ℝ (fun x ↦ 2 * Real.pi * Complex.I * Cv x) z w =
          (2 * Real.pi * Complex.I) * fderiv ℝ Cv z w := by
        rw [fderiv_const_mul hCv_diff]; rfl
      have hf_clm : fderiv ℝ (fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ φ x)) z w u =
          ((fderiv ℝ (fderiv ℝ φ) z w u : ℝ) : ℂ) := by
        have hcomp :=
          (ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp z
            ((hφ_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt
              (by simp)).hasFDerivAt
        rw [show (fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ φ x)) =
            ⇑(ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM) ∘
              fderiv ℝ φ from rfl,
          hcomp.fderiv]
        rfl
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, hf_sc, hf_clm, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      ring
    rw [h_eval]
    refine (norm_add_le _ _).trans ?_
    have ht1 :
        ‖(2 * Real.pi * Complex.I) * (fderiv ℝ Cv z w) * ((fderiv ℝ φ z u : ℝ) : ℂ)‖ ≤
          16 * Real.pi ^ 2 * ‖v‖ ^ 2 * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have h1 : ‖fderiv ℝ Cv z w‖ ≤ 4 * Real.pi * ‖v‖ * ‖z‖⁻¹ * ‖w‖ :=
        ((fderiv ℝ Cv z).le_opNorm w).trans (by gcongr)
      have h2 : ‖fderiv ℝ φ z u‖ ≤ 2 * ‖v‖ * ‖z‖⁻¹ * ‖u‖ :=
        ((fderiv ℝ φ z).le_opNorm u).trans (by gcongr)
      rw [Real.norm_eq_abs] at h2
      calc 2 * Real.pi * ‖fderiv ℝ Cv z w‖ * |fderiv ℝ φ z u|
          ≤ 2 * Real.pi * (4 * Real.pi * ‖v‖ * ‖z‖⁻¹ * ‖w‖) *
              (2 * ‖v‖ * ‖z‖⁻¹ * ‖u‖) := by gcongr
        _ = 16 * Real.pi ^ 2 * ‖v‖ ^ 2 * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by ring
    have ht2 :
        ‖(2 * Real.pi * Complex.I * Cv z) * ((fderiv ℝ (fderiv ℝ φ) z w u : ℝ) : ℂ)‖ ≤
          16 * Real.pi * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by
      have hCv1 : ‖Cv z‖ = 1 := norm_exp_two_pi_I_mul_real _
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one,
        hCv1, mul_one]
      have h2 :
          |fderiv ℝ (fderiv ℝ φ) z w u| ≤ 8 * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by
        calc |fderiv ℝ (fderiv ℝ φ) z w u| = ‖fderiv ℝ (fderiv ℝ φ) z w u‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fderiv ℝ φ) z w‖ * ‖u‖ :=
                (fderiv ℝ (fderiv ℝ φ) z w).le_opNorm u
          _ ≤ (‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖w‖) * ‖u‖ := by
              gcongr; exact (fderiv ℝ (fderiv ℝ φ) z).le_opNorm w
          _ ≤ 8 * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by gcongr
      calc 2 * Real.pi * |fderiv ℝ (fderiv ℝ φ) z w u|
          ≤ 2 * Real.pi * (8 * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖) := by gcongr
        _ = 16 * Real.pi * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by ring
    have hv1 : ‖v‖ ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
    have hv2 : ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
    calc _ ≤ 16 * Real.pi ^ 2 * ‖v‖ ^ 2 * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ +
            16 * Real.pi * ‖v‖ * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := add_le_add ht1 ht2
      _ ≤ 16 * Real.pi ^ 2 * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ +
          16 * Real.pi * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by gcongr
      _ = (16 * Real.pi + 16 * Real.pi ^ 2) *
            (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 2 * ‖w‖ * ‖u‖ := by ring
  exact ⟨norm_exp_two_pi_I_mul_real _, hC1_bd, hC2_bd⟩

private lemma norm_fderiv_twice_mul_le {f g : Euclid3 → ℂ} {z : Euclid3}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    ‖fderiv ℝ (fderiv ℝ (fun x ↦ f x * g x)) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖g z‖ +
        2 * ‖fderiv ℝ f z‖ * ‖fderiv ℝ g z‖ +
        ‖f z‖ * ‖fderiv ℝ (fderiv ℝ g) z‖ := by
  have h2_ne_inf : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by decide
  have hf_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x := by
    filter_upwards [hf.eventually h2_ne_inf, hg.eventually h2_ne_inf] with x hfx hgx
    exact ⟨hfx.differentiableAt (by norm_num), hgx.differentiableAt (by norm_num)⟩
  have hev : fderiv ℝ (fun x ↦ f x * g x) =ᶠ[𝓝 z]
      fun x ↦ g x • fderiv ℝ f x + f x • fderiv ℝ g x := by
    filter_upwards [hf_ev] with x ⟨hfx, hgx⟩
    rw [fderiv_fun_mul hfx hgx]
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hev.fderiv_eq]
  have hfd_f : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_g : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf0 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hg0 : DifferentiableAt ℝ g z := hg.differentiableAt (by norm_num)
  have hsum :=
    (hg0.hasFDerivAt.smul hfd_f.hasFDerivAt).add (hf0.hasFDerivAt.smul hfd_g.hasFDerivAt)
  rw [show (fun x ↦ g x • fderiv ℝ f x + f x • fderiv ℝ g x) =
      g • fderiv ℝ f + f • fderiv ℝ g from rfl, hsum.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  have htri4 :
      ∀ a b c d : ℂ, ‖(a + b) + (c + d)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦
    (norm_add_le _ _).trans (by linarith [norm_add_le a b, norm_add_le c d])
  calc ‖((g z * fderiv ℝ (fderiv ℝ f) z w u + fderiv ℝ g z w * fderiv ℝ f z u) +
          (f z * fderiv ℝ (fderiv ℝ g) z w u + fderiv ℝ f z w * fderiv ℝ g z u))‖
      ≤ ‖g z * fderiv ℝ (fderiv ℝ f) z w u‖ + ‖fderiv ℝ g z w * fderiv ℝ f z u‖ +
        ‖f z * fderiv ℝ (fderiv ℝ g) z w u‖ +
        ‖fderiv ℝ f z w * fderiv ℝ g z u‖ := htri4 _ _ _ _
    _ ≤ ‖g z‖ * (‖fderiv ℝ (fderiv ℝ f) z‖ * ‖w‖ * ‖u‖) +
        (‖fderiv ℝ g z‖ * ‖w‖) * (‖fderiv ℝ f z‖ * ‖u‖) +
        ‖f z‖ * (‖fderiv ℝ (fderiv ℝ g) z‖ * ‖w‖ * ‖u‖) +
        (‖fderiv ℝ f z‖ * ‖w‖) * (‖fderiv ℝ g z‖ * ‖u‖) := by
        simp only [norm_mul]
        gcongr
        · exact ((fderiv ℝ (fderiv ℝ f) z w).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) z).le_opNorm w) (norm_nonneg u))
        · exact (fderiv ℝ g z).le_opNorm w
        · exact (fderiv ℝ f z).le_opNorm u
        · exact ((fderiv ℝ (fderiv ℝ g) z w).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) z).le_opNorm w) (norm_nonneg u))
        · exact (fderiv ℝ f z).le_opNorm w
        · exact (fderiv ℝ g z).le_opNorm u
    _ = (‖fderiv ℝ (fderiv ℝ f) z‖ * ‖g z‖ +
          2 * ‖fderiv ℝ f z‖ * ‖fderiv ℝ g z‖ +
          ‖f z‖ * ‖fderiv ℝ (fderiv ℝ g) z‖) * ‖w‖ * ‖u‖ := by ring

private lemma norm_fderiv_ofReal_eq {f : Euclid3 → ℝ} {z : Euclid3}
    (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (fun x ↦ (f x : ℂ)) z‖ = ‖fderiv ℝ f z‖ := by
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [show (fun x ↦ (f x : ℂ)) = ⇑Complex.ofRealCLM ∘ f from rfl, hcomp.fderiv]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      simpa [Complex.norm_real] using (fderiv ℝ f z).le_opNorm w
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      have := (Complex.ofRealCLM.comp (fderiv ℝ f z)).le_opNorm w
      simpa [Complex.norm_real] using this

private lemma norm_fderiv_twice_ofReal_eq {f : Euclid3 → ℝ} {z : Euclid3}
    (hf : ContDiffAt ℝ 2 f z) :
    ‖fderiv ℝ (fderiv ℝ (fun x ↦ (f x : ℂ))) z‖ =
      ‖fderiv ℝ (fderiv ℝ f) z‖ := by
  have h2_ne_inf : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by decide
  have hf_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x := by
    filter_upwards [hf.eventually h2_ne_inf] with x hx
    exact hx.differentiableAt (by norm_num)
  have hev : fderiv ℝ (fun x ↦ (f x : ℂ)) =ᶠ[𝓝 z]
      fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ f x) := by
    filter_upwards [hf_ev] with x hx
    exact (Complex.ofRealCLM.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  rw [hev.fderiv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp := (ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp z
    hfd.hasFDerivAt
  rw [show (fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ f x)) =
      ⇑(ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM) ∘
        fderiv ℝ f from rfl,
    hcomp.fderiv]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    change ‖((fderiv ℝ (fderiv ℝ f) z w u : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact ((fderiv ℝ (fderiv ℝ f) z w).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) z).le_opNorm w) (norm_nonneg u))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have h1 := ((ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM).comp
      (fderiv ℝ (fderiv ℝ f) z) w).le_opNorm u
    have h2 := ((ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM).comp
      (fderiv ℝ (fderiv ℝ f) z)).le_opNorm w
    change ‖fderiv ℝ (fderiv ℝ f) z w u‖ ≤ _
    have h3 :
        ‖((fderiv ℝ (fderiv ℝ f) z w u : ℝ) : ℂ)‖ =
          ‖fderiv ℝ (fderiv ℝ f) z w u‖ :=
      Complex.norm_real _
    rw [← h3]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))

/-! ### Uniform Gradient Bound and Hörmander Estimate -/

private theorem exists_norm_fderiv_bogovskiiDerivKernel_le {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) {R : ℝ} (hR : 0 < R)
    (hψ1 : ∀ r : ℝ, |r| ≤ R → ψ r = 1) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ (j k : Fin 3) (v z : Euclid3), z ≠ 0 →
      ‖fderiv ℝ (bogovskiiDerivKernel ψ j k v) z‖ ≤
        C_K * (1 + ‖v‖) ^ 2 * ‖z‖ ^ (-4 : ℝ) := by
  obtain ⟨C_A, hC_Apos, hA0, hA1, hA2⟩ := exists_radial_cutoff_deriv_bounds hψ hψs hR hψ1
  let M_C : ℝ := 16 * Real.pi + 16 * Real.pi ^ 2
  let C_K : ℝ := C_A * (24 + 8 + 24 + 2 * (4 * Real.pi) * (1 + 4) + M_C)
  refine ⟨C_K, by positivity, fun j k v z hz ↦ ?_⟩
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hle_D2 : ‖fderiv ℝ (bogovskiiDerivKernel ψ j k v) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z‖ := by
    have hcd := contDiffAt_bogovskiiOscKernel hψ j v hz
    have hd : DifferentiableAt ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z :=
      (hcd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (bogovskiiDerivKernel ψ j k v)
        ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k 1)).comp
          (fderiv ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z)) z := by
      change HasFDerivAt
        (⇑(ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k 1)) ∘
          fderiv ℝ (bogovskiiOscKernel ψ j v)) _ z
      exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k 1)).hasFDerivAt.comp z
        hd.hasFDerivAt
    rw [hcomp.fderiv]
    have hek : ‖(EuclideanSpace.single k (1 : ℝ) : Euclid3)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 k
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    calc ‖fderiv ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z w (EuclideanSpace.single k 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z w‖ *
            ‖(EuclideanSpace.single k (1 : ℝ) : Euclid3)‖ :=
          (fderiv ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z w).le_opNorm _
      _ = ‖fderiv ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z w‖ := by rw [hek, mul_one]
      _ ≤ ‖fderiv ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z‖ * ‖w‖ :=
          (fderiv ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z).le_opNorm w
  have h2_le_inf : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by decide
  let A_c : Euclid3 → ℂ := fun x ↦ (ψ ‖x‖ : ℂ)
  let B_c : Euclid3 → ℂ := fun x ↦ ((x j / ‖x‖ ^ 3 : ℝ) : ℂ)
  let AB : Euclid3 → ℂ := fun x ↦ A_c x * B_c x
  let Cv : Euclid3 → ℂ := fun x ↦
    Complex.exp (2 * Real.pi * Complex.I * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ))
  have hA_cd : ContDiffAt ℝ 2 (fun x : Euclid3 ↦ ψ ‖x‖) z :=
    (hψ.contDiffAt.comp z (contDiffAt_norm ℝ hz)).of_le h2_le_inf
  have hB_cd : ContDiffAt ℝ 2 (fun x : Euclid3 ↦ x j / ‖x‖ ^ 3) z :=
    ((((PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffAt).div
      ((contDiffAt_norm ℝ hz).pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz)))).of_le h2_le_inf
  have hAc_cd : ContDiffAt ℝ 2 A_c z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.of_le h2_le_inf).comp z hA_cd
  have hBc_cd : ContDiffAt ℝ 2 B_c z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.of_le h2_le_inf).comp z hB_cd
  have hCv_cd : ContDiffAt ℝ 2 Cv z := by
    have hφ_cd : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ ⟪x, v⟫_ℝ / ‖x‖) z :=
      ((innerSL ℝ v).contDiff.contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ real_inner_comm v x)).div (contDiffAt_norm ℝ hz)
        (norm_ne_zero_iff.mpr hz)
    exact (Complex.contDiff_exp.contDiffAt.comp z
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hφ_cd))).of_le h2_le_inf
  obtain ⟨hB0, hB1, hB2⟩ := hom_coord_deriv_bounds j hz
  obtain ⟨hC0, hC1, hC2⟩ := osc_phase_deriv_bounds v hz
  have hAc0 : ‖A_c z‖ ≤ C_A := by simpa [A_c, Complex.norm_real, Real.norm_eq_abs] using hA0 z
  have hAc1 : ‖fderiv ℝ A_c z‖ ≤ C_A * ‖z‖⁻¹ := by
    rw [norm_fderiv_ofReal_eq (hA_cd.differentiableAt (by norm_num))]; exact hA1 z hz
  have hAc2 : ‖fderiv ℝ (fderiv ℝ A_c) z‖ ≤ C_A * ‖z‖⁻¹ ^ 2 := by
    rw [norm_fderiv_twice_ofReal_eq hA_cd, inv_pow]; exact hA2 z hz
  have hBc0 : ‖B_c z‖ ≤ ‖z‖⁻¹ ^ 2 := by
    simpa [B_c, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hpos] using hB0
  have hBc1 : ‖fderiv ℝ B_c z‖ ≤ 4 * ‖z‖⁻¹ ^ 3 := by
    rw [norm_fderiv_ofReal_eq (hB_cd.differentiableAt (by norm_num))]; exact hB1
  have hBc2 : ‖fderiv ℝ (fderiv ℝ B_c) z‖ ≤ 24 * ‖z‖⁻¹ ^ 4 := by
    rw [norm_fderiv_twice_ofReal_eq hB_cd]; exact hB2
  have hAB0 : ‖AB z‖ ≤ C_A * ‖z‖⁻¹ ^ 2 := by
    rw [show AB z = A_c z * B_c z from rfl, norm_mul]
    exact mul_le_mul hAc0 hBc0 (norm_nonneg _) hC_Apos.le
  have hAB1 : ‖fderiv ℝ AB z‖ ≤ C_A * 5 * ‖z‖⁻¹ ^ 3 := by
    rw [show AB = fun x ↦ A_c x * B_c x from rfl,
      fderiv_fun_mul (hAc_cd.differentiableAt (by norm_num))
        (hBc_cd.differentiableAt (by norm_num))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    calc ‖A_c z‖ * ‖fderiv ℝ B_c z‖ + ‖B_c z‖ * ‖fderiv ℝ A_c z‖
        ≤ C_A * (4 * ‖z‖⁻¹ ^ 3) + ‖z‖⁻¹ ^ 2 * (C_A * ‖z‖⁻¹) := by gcongr
      _ = C_A * 5 * ‖z‖⁻¹ ^ 3 := by ring
  have hAB2 : ‖fderiv ℝ (fderiv ℝ AB) z‖ ≤ C_A * 33 * ‖z‖⁻¹ ^ 4 := by
    refine (norm_fderiv_twice_mul_le hAc_cd hBc_cd).trans ?_
    calc ‖fderiv ℝ (fderiv ℝ A_c) z‖ * ‖B_c z‖ +
          2 * ‖fderiv ℝ A_c z‖ * ‖fderiv ℝ B_c z‖ +
          ‖A_c z‖ * ‖fderiv ℝ (fderiv ℝ B_c) z‖
        ≤ (C_A * ‖z‖⁻¹ ^ 2) * ‖z‖⁻¹ ^ 2 +
          2 * (C_A * ‖z‖⁻¹) * (4 * ‖z‖⁻¹ ^ 3) +
          C_A * (24 * ‖z‖⁻¹ ^ 4) := by gcongr
      _ = C_A * 33 * ‖z‖⁻¹ ^ 4 := by ring
  have hFeq : bogovskiiOscKernel ψ j v = fun x ↦ AB x * Cv x := by
    ext x
    rw [bogovskiiOscKernel_apply]
    simp only [AB, A_c, B_c, Cv, Complex.ofReal_mul]
  have hrpow4 : ‖z‖⁻¹ ^ 4 = ‖z‖ ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_pow]
  have h1v : (1 : ℝ) ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
  have hv_le : ‖v‖ ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
  calc ‖fderiv ℝ (bogovskiiDerivKernel ψ j k v) z‖
      ≤ ‖fderiv ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z‖ := hle_D2
    _ = ‖fderiv ℝ (fderiv ℝ (fun x ↦ AB x * Cv x)) z‖ := by rw [hFeq]
    _ ≤ ‖fderiv ℝ (fderiv ℝ AB) z‖ * ‖Cv z‖ +
        2 * ‖fderiv ℝ AB z‖ * ‖fderiv ℝ Cv z‖ +
        ‖AB z‖ * ‖fderiv ℝ (fderiv ℝ Cv) z‖ :=
          norm_fderiv_twice_mul_le (hAc_cd.mul hBc_cd) hCv_cd
    _ ≤ (C_A * 33 * ‖z‖⁻¹ ^ 4) * 1 +
        2 * (C_A * 5 * ‖z‖⁻¹ ^ 3) * (4 * Real.pi * ‖v‖ * ‖z‖⁻¹) +
        (C_A * ‖z‖⁻¹ ^ 2) * (M_C * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 2) := by
        rw [hC0]; gcongr
    _ ≤ (C_A * 33 * (1 + ‖v‖) ^ 2 + C_A * (2 * (4 * Real.pi) * 5) * (1 + ‖v‖) ^ 2 +
        C_A * M_C * (1 + ‖v‖) ^ 2) * ‖z‖⁻¹ ^ 4 := by
        have h_a :
            (C_A * 33 * ‖z‖⁻¹ ^ 4) * 1 ≤
              C_A * 33 * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 4 := by
          nlinarith [mul_nonneg (mul_nonneg hC_Apos.le (by norm_num : (0 : ℝ) ≤ 33))
            (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) 4)]
        have h_b : 2 * (C_A * 5 * ‖z‖⁻¹ ^ 3) * (4 * Real.pi * ‖v‖ * ‖z‖⁻¹) ≤
            C_A * (2 * (4 * Real.pi) * 5) * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 4 := by
          have heq : 2 * (C_A * 5 * ‖z‖⁻¹ ^ 3) * (4 * Real.pi * ‖v‖ * ‖z‖⁻¹) =
              (C_A * (2 * (4 * Real.pi) * 5) * ‖z‖⁻¹ ^ 4) * ‖v‖ := by ring
          rw [heq]
          have : C_A * (2 * (4 * Real.pi) * 5) * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 4 =
              (C_A * (2 * (4 * Real.pi) * 5) * ‖z‖⁻¹ ^ 4) * (1 + ‖v‖) ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hv_le (by positivity)
        have h_c : (C_A * ‖z‖⁻¹ ^ 2) * (M_C * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 2) =
            C_A * M_C * (1 + ‖v‖) ^ 2 * ‖z‖⁻¹ ^ 4 := by ring
        linarith
    _ ≤ C_K * (1 + ‖v‖) ^ 2 * ‖z‖ ^ (-4 : ℝ) := by
        rw [hrpow4]
        have : C_A * 33 * (1 + ‖v‖) ^ 2 +
            C_A * (2 * (4 * Real.pi) * 5) * (1 + ‖v‖) ^ 2 +
            C_A * M_C * (1 + ‖v‖) ^ 2 ≤ C_K * (1 + ‖v‖) ^ 2 := by
          simp only [C_K]
          nlinarith [hC_Apos, Real.pi_pos, sq_nonneg (1 + ‖v‖)]
        exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (norm_nonneg z) _)

/-- Uniform Hörmander estimate for the rescaled kernel
$(1 + \|v\|)^{-2} K_{j,k,v}(x - y)$ on $\mathbb{R}^3$. -/
theorem exists_hormander_bogovskiiDerivKernel {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : HasCompactSupport ψ) {R : ℝ} (hR : 0 < R)
    (hψ1 : ∀ r : ℝ, |r| ≤ R → ψ r = 1) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (j k : Fin 3) (v y y' : Euclid3),
      ∫⁻ x in {x : Euclid3 | 2 * dist y y' < dist x y'},
        ‖((1 + ‖v‖) ^ (-2 : ℝ)) • (ContinuousLinearMap.lsmul ℝ ℂ
          (bogovskiiDerivKernel ψ j k v (x - y)) : ℂ →L[ℝ] ℂ) -
         ((1 + ‖v‖) ^ (-2 : ℝ)) • (ContinuousLinearMap.lsmul ℝ ℂ
          (bogovskiiDerivKernel ψ j k v (x - y')) : ℂ →L[ℝ] ℂ)‖ₑ ≤ B := by
  obtain ⟨C_K, hC_Kpos, hgrad⟩ := exists_norm_fderiv_bogovskiiDerivKernel_le hψ hψs hR hψ1
  let A_vol : ℝ≥0∞ := volume (closedBall (0 : Euclid3) 1)
  have hA_ne : A_vol ≠ ⊤ := measure_closedBall_lt_top.ne
  let C_sm : ℝ≥0 := ⟨16 * C_K, by positivity⟩
  refine ⟨C_sm * A_vol * ENNReal.ofReal (2 ^ (3 : ℝ) / (2 ^ (1 : ℝ) - 1)),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hA_ne) ENNReal.ofReal_ne_top,
    fun j k v y y' ↦ ?_⟩
  have hμ : ∀ r : ℝ, 0 < r →
      (volume : Measure Euclid3) (closedBall y' r) ≤
        A_vol * ENNReal.ofReal (r ^ (3 : ℝ)) := by
    intro r hr
    rw [Measure.addHaar_closedBall (volume : Measure Euclid3) y' hr.le,
      finrank_euclideanSpace_fin, mul_comm, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ENNReal.ofReal_pow hr.le]
    gcongr
    exact measure_mono ball_subset_closedBall
  let K_op : Euclid3 → Euclid3 → (ℂ →L[ℝ] ℂ) := fun x w ↦
    ((1 + ‖v‖) ^ (-2 : ℝ)) •
      (ContinuousLinearMap.lsmul ℝ ℂ
        (bogovskiiDerivKernel ψ j k v (x - w)) : ℂ →L[ℝ] ℂ)
  refine TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow (K := K_op)
    hμ zero_lt_one fun x hx ↦ ?_
  have hxy'_pos : 0 < ‖x - y'‖ := by
    rw [dist_eq_norm, dist_eq_norm] at hx
    linarith [norm_nonneg (y - y')]
  set r₀ : ℝ := ‖x - y'‖ / 2
  have hr₀_pos : 0 < r₀ := half_pos hxy'_pos
  have hball_ne0 : ∀ z ∈ ball (x - y') r₀, z ≠ 0 ∧ r₀ ≤ ‖z‖ := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hnorm : r₀ ≤ ‖z‖ := by
      have htri : ‖x - y'‖ ≤ ‖z - (x - y')‖ + ‖z‖ := by
        calc ‖x - y'‖ = ‖z - (z - (x - y'))‖ := by congr 1; abel
          _ ≤ ‖z‖ + ‖z - (x - y')‖ := norm_sub_le _ _
          _ = ‖z - (x - y')‖ + ‖z‖ := add_comm _ _
      dsimp only [r₀] at hz ⊢
      linarith
    exact ⟨norm_pos_iff.mp (hr₀_pos.trans_le hnorm), hnorm⟩
  have hdiff : ∀ z ∈ ball (x - y') r₀,
      DifferentiableWithinAt ℝ (bogovskiiDerivKernel ψ j k v) (ball (x - y') r₀) z := by
    intro z hz
    have hcd := contDiffAt_bogovskiiOscKernel hψ j v (hball_ne0 z hz).1
    have hd : DifferentiableAt ℝ (fderiv ℝ (bogovskiiOscKernel ψ j v)) z :=
      (hcd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℂ
      (EuclideanSpace.single k 1)).differentiableAt.comp z hd).differentiableWithinAt
  have hderiv_le : ∀ z ∈ ball (x - y') r₀,
      ‖fderivWithin ℝ (bogovskiiDerivKernel ψ j k v) (ball (x - y') r₀) z‖ ≤
        16 * C_K * (1 + ‖v‖) ^ 2 * ‖x - y'‖ ^ (-4 : ℝ) := by
    intro z hz
    rw [fderivWithin_of_isOpen isOpen_ball hz]
    obtain ⟨hz0, hzr⟩ := hball_ne0 z hz
    refine (hgrad j k v z hz0).trans ?_
    have hrpow : ‖z‖ ^ (-4 : ℝ) ≤ r₀ ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr₀_pos hzr (by norm_num)
    have hr₀_pow : r₀ ^ (-4 : ℝ) = 16 * ‖x - y'‖ ^ (-4 : ℝ) := by
      simp only [r₀, Real.rpow_neg hr₀_pos.le, Real.rpow_neg hxy'_pos.le,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp; ring
    calc C_K * (1 + ‖v‖) ^ 2 * ‖z‖ ^ (-4 : ℝ)
        ≤ C_K * (1 + ‖v‖) ^ 2 * r₀ ^ (-4 : ℝ) := by gcongr
      _ = 16 * C_K * (1 + ‖v‖) ^ 2 * ‖x - y'‖ ^ (-4 : ℝ) := by rw [hr₀_pow]; ring
  have hmem1 : x - y' ∈ ball (x - y') r₀ := mem_ball_self hr₀_pos
  have hmem2 : x - y ∈ ball (x - y') r₀ := by
    rw [mem_ball, dist_eq_norm, show (x - y) - (x - y') = -(y - y') by abel, norm_neg]
    rw [dist_eq_norm, dist_eq_norm] at hx
    dsimp only [r₀]
    linarith
  have hmvt := (convex_ball (x - y') r₀).norm_image_sub_le_of_norm_fderivWithin_le
    hdiff hderiv_le hmem1 hmem2
  rw [show (x - y) - (x - y') = -(y - y') by abel, norm_neg] at hmvt
  have hscale_norm :
      ‖K_op x y - K_op x y'‖ ≤
        (1 + ‖v‖) ^ (-2 : ℝ) * ‖bogovskiiDerivKernel ψ j k v (x - y) -
          bogovskiiDerivKernel ψ j k v (x - y')‖ := by
    dsimp only [K_op]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c ↦ by
      simp only [sub_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        ← sub_mul, norm_mul, le_refl]
  refine hscale_norm.trans ?_
  have hcancel :
      (1 + ‖v‖) ^ (-2 : ℝ) *
          (16 * C_K * (1 + ‖v‖) ^ 2 * ‖x - y'‖ ^ (-4 : ℝ) * ‖y - y'‖) =
        16 * C_K * (dist y y' ^ (1 : ℝ) * dist x y' ^ (-((3 : ℝ) + 1))) := by
    have hvpos : (0 : ℝ) < 1 + ‖v‖ := by positivity
    rw [Real.rpow_neg hvpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_one, dist_eq_norm, dist_eq_norm, show -((3 : ℝ) + 1) = (-4 : ℝ) by norm_num]
    field_simp [hvpos.ne']
  calc (1 + ‖v‖) ^ (-2 : ℝ) * ‖bogovskiiDerivKernel ψ j k v (x - y) -
          bogovskiiDerivKernel ψ j k v (x - y')‖
      ≤ (1 + ‖v‖) ^ (-2 : ℝ) *
          (16 * C_K * (1 + ‖v‖) ^ 2 * ‖x - y'‖ ^ (-4 : ℝ) * ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left hmvt (Real.rpow_nonneg (by positivity) _)
    _ = (C_sm : ℝ) * (dist y y' ^ (1 : ℝ) * dist x y' ^ (-((3 : ℝ) + 1))) := hcancel

end TauCeti.PDE
