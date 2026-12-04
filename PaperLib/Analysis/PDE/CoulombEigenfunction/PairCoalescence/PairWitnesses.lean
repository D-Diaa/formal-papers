/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.HardyCaccioppoli

import PaperLib.Analysis.PDE.CoulombEigenfunction.PairRepresentation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Pair-Coalescence Positive and Negative Cusp Witnesses

This module provides explicit non-vacuity and sharpness witnesses for the pair-coalescence
analytic representation and Kato cusp theory of many-body Coulomb eigenfunctions, proved under
standard Lean axioms:

1. `CoulombEigenfunction.not_isWeakCoulombEigenfunction_gaussian`: for any $N$-electron system
   with distinct electron indices $j \ne k$, the smooth Gaussian
   $\psi(\mathbf{x}) = e^{-\|\mathbf{x}\|^2}$ cannot be a weak Coulomb eigenfunction for any
   nuclear configuration, nuclear charges, or energy (Kato cusp obstruction).
2. `CoulombEigenfunction.exists_local_pairRepresentation_cusp_witness`: on the unit ball
   $B(0, 1) \subseteq \mathbb{R}^{3+3}$, the explicit non-smooth $W^{1,2}$ cusp function
   $u_0(x) = \exp((\sqrt{2}/4)\|\mathrm{proj}_3 x\|)$ weakly solves
   $-\Delta u + ((\sqrt{2})^{-1}/\|\mathrm{proj}_3 x\| + 1/8) u = 0$, and its local real-analytic
   pair representation $u_0(x) = \xi(x) + \|\mathrm{proj}_3 x\|\,\eta(x)$ near $0$ satisfies both
   $\xi(0) = 1 \ne 0$ and $\eta(0) = \sqrt{2}/4 \ne 0$.

## References

* T. Kato, *On the eigenfunctions of many-particle systems in quantum mechanics*,
  Comm. Pure Appl. Math. 10 (1957), 151–177.
* S. Fournais, M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof, and T. Østergaard Sørensen,
  *Analytic structure of many-body Coulombic wave functions*,
  Comm. Math. Phys. 289 (2009), 291–310, Theorem 1.4.
-/

@[expose] public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Positive and Negative Cusp Witnesses -/

section Witnesses

/-- **Negative global $L^2$ cusp witness (Kato obstruction)**: for any $N$-electron system with
distinct electron indices `j ≠ k`, the smooth rapidly decaying Gaussian
$\psi(\mathbf{x}) = e^{-\|\mathbf{x}\|^2}$ is not a weak Coulomb eigenfunction for any nuclear
configuration `R`, nuclear charges `Z`, or energy `E`. -/
theorem not_isWeakCoulombEigenfunction_gaussian {N M : ℕ} {j k : Fin N} (hjk : j ≠ k)
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (E : ℝ) :
    ¬ IsWeakCoulombEigenfunction R Z E (fun x : Config N ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)) := by
  intro hψ
  let ψ : Config N → ℂ := fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)
  have hψ_an : AnalyticOnNhd ℝ ψ (pairRegularSet R j k) := fun x _ ↦ by
    have hsq : AnalyticAt ℝ (fun y : Config N ↦ -‖y‖ ^ 2) x := by
      have heq : (fun y : Config N ↦ -‖y‖ ^ 2) =
          fun y ↦ -(∑ i : Fin N, ∑ c : Fin 3, (y i c) ^ 2) := funext fun y ↦ by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3))]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (y i)
      rw [heq]
      exact (Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun c _ ↦ by
        let L : Config N →L[ℝ] ℝ :=
          (EuclideanSpace.proj c).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i)
        have heq_y : (fun y : Config N ↦ y i c ^ 2) = fun y ↦ L y * L y := by
          ext y; simp [L, sq]
        rw [heq_y]
        exact (L.analyticAt x).mul (L.analyticAt x)).neg
    exact (Complex.ofRealCLM.analyticAt _).comp hsq.rexp'
  obtain ⟨x₀, hx₀⟩ := (isPathConnected_pairDiagonalSet R hjk).nonempty
  have hx₀' := (mem_pairDiagonalSet (R := R) j k x₀).mp hx₀
  have hcusp := pairRepresentation_kato_cusp hψ hjk (isOpen_pairRegularSet R j k) subset_rfl
    hψ_an (analyticOnNhd_const (v := (0 : ℂ)))
    (EventuallyEq.of_eq (funext fun x ↦ by simp [ψ])) x₀
    ⟨hx₀'.1, (mem_pairCoincidenceSet j k x₀).mpr hx₀'.2⟩
  simp only [mul_zero, ψ] at hcusp
  have hne : (Real.exp (-‖x₀‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  exact hne hcusp.symm

/-- **Positive local pair-cusp witness**: on $\Omega = B(0, 1) \subseteq \mathbb{R}^{3+3}$, the
explicit non-smooth cusp function $u_0(x) = \exp((\sqrt{2}/4)\|\mathrm{proj}_3 x\|)$ defines a
$W^{1,2}(\Omega)$ weak solution of
$-\Delta u + ((\sqrt{2})^{-1}/\|\mathrm{proj}_3 x\| + 1/8) u = 0$, and its local real-analytic
representation $u_0(x) = \xi(x) + \|\mathrm{proj}_3 x\|\,\eta(x)$ from
`exists_local_pairRepresentation_euc3d_real` satisfies both $\xi(0) = 1 \ne 0$ and
$\eta(0) = \sqrt{2}/4 \ne 0$. -/
theorem exists_local_pairRepresentation_cusp_witness :
    let Omega : Opens (EuclideanSpace ℝ (Fin (3 + 3))) := ⟨ball 0 1, isOpen_ball⟩
    let c : ℝ := (Real.sqrt 2)⁻¹
    let W : EuclideanSpace ℝ (Fin (3 + 3)) → ℝ := fun _ ↦ (1 / 8 : ℝ)
    let u₀ : EuclideanSpace ℝ (Fin (3 + 3)) → ℝ :=
      fun x ↦ Real.exp ((Real.sqrt 2 / 4) * ‖proj3 x‖)
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + 3)))) Omega 2,
      (W1p.value u =ᵐ[volume.restrict (Omega : Set _)] u₀) ∧
      (∀ φ : 𝓓(Omega, ℝ),
        (∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
          (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value u x * φ x) = 0) ∧
      ∃ r > 0, ball (pair3d (d := 3) (0 : EuclideanSpace ℝ (Fin 3)) 0) r ⊆ (Omega : Set _) ∧
        ∃ ξ η : EuclideanSpace ℝ (Fin (3 + 3)) → ℝ,
          AnalyticOnNhd ℝ ξ (ball 0 r) ∧ AnalyticOnNhd ℝ η (ball 0 r) ∧
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (3 + 3))) r,
            u₀ x = ξ x + ‖proj3 x‖ * η x) ∧
          ξ 0 = 1 ∧ η 0 = Real.sqrt 2 / 4 := by
  intro Omega c W u₀
  let α : ℝ := Real.sqrt 2 / 4
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα2 : α ^ 2 = 1 / 8 := by
    dsimp [α]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2α : 2 * α = c := by
    dsimp [α, c]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    field_simp [h2ne]; linarith
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun _ ↦ by dsimp [ε]; positivity
  have hε_le1 : ∀ n, ε n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε0 : Tendsto (fun n ↦ (ε n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa [ε, zero_pow two_ne_zero] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
  let q3 : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n r ↦ ‖r‖ ^ 2 + (ε n) ^ 2
  let F3 : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n r ↦ Real.exp (α * Real.sqrt (q3 n r))
  let f : ℕ → EuclideanSpace ℝ (Fin (3 + 3)) → ℝ := fun n x ↦ F3 n (proj3 x)
  have hq3_pos : ∀ n r, 0 < q3 n r := fun n r ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))
  have hq3_cd : ∀ n, ContDiff ℝ ∞ (q3 n) := fun n ↦ by
    have h1 : ContDiff ℝ ∞ (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r‖ ^ 2) := by
      have hid : ContDiff ℝ ∞ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
        ContinuousLinearMap.contDiff _
      simpa only [real_inner_self_eq_norm_sq, ContinuousLinearMap.id_apply] using hid.inner ℝ hid
    exact h1.add contDiff_const
  have hF3_cd : ∀ n, ContDiff ℝ ∞ (F3 n) := fun n ↦
    (contDiff_const.mul ((hq3_cd n).sqrt fun r ↦ (hq3_pos n r).ne')).exp
  have hf_cd : ∀ n, ContDiff ℝ ∞ (f n) := fun n ↦ by
    rw [show f n = F3 n ∘ proj3CLM 3 from funext fun x ↦ by dsimp [f]; rw [proj3CLM_apply]]
    exact (hF3_cd n).comp (proj3CLM 3).contDiff
  have hf_fderiv : ∀ n x, fderiv ℝ (f n) x =
      ((α * f n x / Real.sqrt (q3 n (proj3 x))) • innerSL ℝ (proj3 x)).comp (proj3CLM 3) :=
    fun n x ↦ by
      have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (3 + 3)) ↦ ‖proj3 x‖ ^ 2)
          ((2 : ℝ) • (innerSL ℝ (proj3 x)).comp (proj3CLM 3)) x := by
        rw [show (fun x : EuclideanSpace ℝ (Fin (3 + 3)) ↦ ‖proj3 x‖ ^ 2) =
            fun y ↦ ‖proj3CLM 3 y‖ ^ 2 from funext fun y ↦ by rw [proj3CLM_apply]]
        have hns :=
          (hasStrictFDerivAt_norm_sq ((proj3CLM 3) x)).hasFDerivAt.comp x (proj3CLM 3).hasFDerivAt
        refine hns.congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.smul_comp, smul_apply, ContinuousLinearMap.comp_apply,
          coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, proj3CLM_apply, smul_eq_mul]
      have h2 : HasFDerivAt (fun x ↦ q3 n (proj3 x))
          ((2 : ℝ) • (innerSL ℝ (proj3 x)).comp (proj3CLM 3)) x := by
        simpa [q3] using h1.add_const ((ε n) ^ 2)
      have h3 : HasFDerivAt (fun x ↦ Real.sqrt (q3 n (proj3 x)))
          ((2 * Real.sqrt (q3 n (proj3 x)))⁻¹ •
            ((2 : ℝ) • (innerSL ℝ (proj3 x)).comp (proj3CLM 3))) x := by
        refine (HasFDerivAt.comp x (Real.hasDerivAt_sqrt
          (hq3_pos n (proj3 x)).ne').hasFDerivAt h2).congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
          ContinuousLinearMap.comp_apply, coe_innerSL_apply, smul_eq_mul]
        ring
      have h4 : HasFDerivAt (f n)
          ((f n x) • (α • ((2 * Real.sqrt (q3 n (proj3 x)))⁻¹ •
            ((2 : ℝ) • (innerSL ℝ (proj3 x)).comp (proj3CLM 3))))) x := by
        have hexp := HasFDerivAt.comp x
          (Real.hasDerivAt_exp (α * Real.sqrt (q3 n (proj3 x)))).hasFDerivAt (h3.const_mul α)
        refine hexp.congr_fderiv ?_
        ext v
        simp only [f, F3, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
          ContinuousLinearMap.comp_apply, coe_innerSL_apply, smul_eq_mul]
        ring
      rw [h4.fderiv]
      ext v
      have hs : Real.sqrt (q3 n (proj3 x)) ≠ 0 := (Real.sqrt_pos.mpr (hq3_pos n (proj3 x))).ne'
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        proj3CLM_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hs]
  have hfn_ball_le : ∀ n, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (3 + 3))) 1,
      f n x ≤ Real.exp (α * Real.sqrt 2) := fun n x hx ↦ by
    have hx_le : ‖x‖ ≤ 1 := by
      rw [mem_ball, dist_zero_right] at hx
      exact hx.le
    have hp1 : ‖proj3 x‖ ≤ 1 := (norm_proj3_le x).trans hx_le
    have hq2 : q3 n (proj3 x) ≤ 2 := by
      dsimp [q3]
      have hp1_sq : ‖proj3 x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (proj3 x)]
      have hε_sq : (ε n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le1 n]
      linarith
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq2) hα_pos.le)
  have hfn_pos : ∀ n x, 0 < f n x := fun _ _ ↦ Real.exp_pos _
  have hsqrt_q : ∀ x : EuclideanSpace ℝ (Fin (3 + 3)),
      Tendsto (fun n ↦ Real.sqrt (q3 n (proj3 x))) atTop (𝓝 ‖proj3 x‖) := fun x ↦ by
    have hq_lim : Tendsto (fun n ↦ q3 n (proj3 x)) atTop (𝓝 (‖proj3 x‖ ^ 2)) := by
      simpa [q3] using (tendsto_const_nhds (x := ‖proj3 x‖ ^ 2)).add hε0
    simpa [Real.sqrt_sq (norm_nonneg (proj3 x))] using hq_lim.sqrt
  have hf_lim : ∀ x : EuclideanSpace ℝ (Fin (3 + 3)),
      Tendsto (fun n ↦ f n x) atTop (𝓝 (u₀ x)) := fun x ↦
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hsqrt_q x))
  let g_weak : EuclideanSpace ℝ (Fin (3 + 3)) → EuclideanSpace ℝ (Fin (3 + 3)) :=
    fun x ↦ if proj3 x = 0 then 0 else
      (α * u₀ x / ‖proj3 x‖) • pair3d (proj3 x) (0 : EuclideanSpace ℝ (Fin 3))
  have hne0_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + 3)) ∂volume.restrict (Omega : Set _),
      proj3 x ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa using volume_proj3_eq_zero 3))
  have hc_proj : Continuous
      (proj3 : EuclideanSpace ℝ (Fin (3 + 3)) → EuclideanSpace ℝ (Fin 3)) := by
    rw [show (proj3 : EuclideanSpace ℝ (Fin (3 + 3)) → EuclideanSpace ℝ (Fin 3)) =
        proj3CLM 3 from funext fun x ↦ by rw [proj3CLM_apply]]
    exact (proj3CLM 3).continuous
  have hc_u₀ : Continuous u₀ := by
    change Continuous (fun x ↦ Real.exp (α * ‖proj3 x‖))
    exact Real.continuous_exp.comp (continuous_const.mul hc_proj.norm)
  have hg_meas : AEStronglyMeasurable g_weak (volume.restrict (Omega : Set _)) := by
    have hm_sc : Measurable (fun x : EuclideanSpace ℝ (Fin (3 + 3)) ↦
        α * u₀ x / ‖proj3 x‖) :=
      (measurable_const.mul hc_u₀.measurable).div hc_proj.measurable.norm
    have hc_pair : Continuous (fun x : EuclideanSpace ℝ (Fin (3 + 3)) ↦
        pair3d (proj3 x) (0 : EuclideanSpace ℝ (Fin 3))) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin (3 + 3)) ↦
            pair3d (proj3 x) (0 : EuclideanSpace ℝ (Fin 3))) =
          fun x ↦ pair3dCLM 3 (proj3 x, 0) :=
        funext fun x ↦ by rw [pair3dCLM_apply]
      rw [heq]
      exact (pair3dCLM 3).continuous.comp (hc_proj.prodMk continuous_const)
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin (3 + 3)) ↦
        (α * u₀ x / ‖proj3 x‖) • pair3d (proj3 x) (0 : EuclideanSpace ℝ (Fin 3))) :=
      hm_sc.smul hc_pair.measurable
    exact (hm1.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr (by
      filter_upwards [hne0_ae] with x hx
      simp [g_weak, hx])
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (3 + 3))))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
  have hu₀_mem : MemLp u₀ 2 (volume.restrict (Omega : Set _)) := by
    refine MemLp.mono' (memLp_const (Real.exp α)) hc_u₀.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hxb
    have hxb' : ‖x‖ < 1 := by simpa [Omega, mem_ball, dist_zero_right] using hxb
    have hp_le : ‖proj3 x‖ ≤ 1 := (norm_proj3_le x).trans hxb'.le
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hα_pos.le hp_le)
  have hg_mem : MemLp g_weak 2 (volume.restrict (Omega : Set _)) := by
    refine MemLp.mono' (memLp_const (α * Real.exp α)) hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hxb
    have hxb' : ‖x‖ < 1 := by simpa [Omega, mem_ball, dist_zero_right] using hxb
    dsimp only [g_weak]
    split_ifs with hx0
    · rw [norm_zero]; positivity
    · have hp_le : ‖proj3 x‖ ≤ 1 := (norm_proj3_le x).trans hxb'.le
      have hu_le : u₀ x ≤ Real.exp α :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right hα_pos.le hp_le)
      have hnp : ‖pair3d (proj3 x) (0 : EuclideanSpace ℝ (Fin 3))‖ = ‖proj3 x‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pair3d_sq]; simp
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hnp,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)]
      exact mul_le_mul_of_nonneg_left hu_le hα_pos.le
  have hu₀_int : IntegrableOn u₀ (Omega : Set _) volume := hu₀_mem.integrable one_le_two
  have hg_int : IntegrableOn g_weak (Omega : Set _) volume := hg_mem.integrable one_le_two
  have hne0_vol : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + 3)), proj3 x ≠ 0 :=
    ae_iff.mpr (by simpa using volume_proj3_eq_zero 3)
  have hg_weak_fderiv : HasWeakFDerivOn volume Omega u₀ fun x ↦ innerSL ℝ (g_weak x) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    refine hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hu₀_int.locallyIntegrableOn, ?_, fun φ ↦ ?_⟩
    · have hg_i : IntegrableOn (fun x ↦ innerSL ℝ (g_weak x) v) (Omega : Set _) volume := by
        have hcomp : IntegrableOn
            (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ v)
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (3 + 3)))) (g_weak x)))
            (Omega : Set _) volume :=
          ((ContinuousLinearMap.apply ℝ ℝ v).comp
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (3 + 3)))).toContinuousLinearMap
            ).integrable_comp hg_int
        exact hcomp
      exact hg_i.locallyIntegrableOn
    · have h_fn : ∀ n, ∫ x, lineDeriv ℝ (φ : _ → ℝ) x v • f n x =
          - ∫ x, φ x • (fderiv ℝ (f n) x v) := fun n ↦ by
        have h2 := (hasWeakLineDerivOn_iff_testFunction.1
          (hasWeakFDerivOn_iff.1 (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
            (Ω := Omega) ((hf_cd n).contDiffOn.of_le (by simp))) v)).2.2.2 φ
        refine h2.trans ?_
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp [innerSL_apply_apply, inner_gradient_left]
      have hld_eq : (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v) =
          fun x ↦ fderiv ℝ (φ : _ → ℝ) x v :=
        funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      have hld_cont : Continuous (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v) := by
        rw [hld_eq]
        exact (φ.contDiff.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.clm_apply
          continuous_const
      have hld_supp : HasCompactSupport (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v) := by
        rw [hld_eq]
        change HasCompactSupport
          ((fun L : EuclideanSpace ℝ (Fin (3 + 3)) →L[ℝ] ℝ ↦ L v) ∘ fderiv ℝ (φ : _ → ℝ))
        exact (φ.hasCompactSupport.fderiv ℝ).comp_left rfl
      have hL : Tendsto (fun n ↦
          ∫ x, lineDeriv ℝ (φ : _ → ℝ) x v • f n x) atTop
          (𝓝 (∫ x, lineDeriv ℝ (φ : _ → ℝ) x v • u₀ x)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ Real.exp (α * Real.sqrt 2) * ‖lineDeriv ℝ (φ : _ → ℝ) x v‖)
          (fun n ↦ (hld_cont.smul (hf_cd n).continuous).aestronglyMeasurable)
          ?_ (fun n ↦ ?_) ?_
        · exact (hld_cont.norm.integrable_of_hasCompactSupport hld_supp.norm).const_mul _
        · refine ae_of_all _ fun x ↦ ?_
          by_cases hxb : x ∈ (Omega : Set _)
          · rw [norm_smul, Real.norm_of_nonneg (hfn_pos n x).le, mul_comm]
            exact mul_le_mul_of_nonneg_right (hfn_ball_le n x hxb) (norm_nonneg _)
          · have h0 : lineDeriv ℝ (φ : _ → ℝ) x v = 0 := by
              rw [funext_iff.mp hld_eq x,
                image_eq_zero_of_notMem_tsupport (fun hx ↦
                  hxb (φ.tsupport_subset (tsupport_fderiv_subset ℝ hx))),
                zero_apply]
            simp [h0]
        · exact ae_of_all _ fun x ↦ tendsto_const_nhds.smul (hf_lim x)
      have hR : Tendsto (fun n ↦ - ∫ x, φ x • (fderiv ℝ (f n) x v)) atTop
          (𝓝 (- ∫ x, φ x • (innerSL ℝ (g_weak x) v))) := by
        refine Tendsto.neg (tendsto_integral_of_dominated_convergence
          (fun x ↦ (α * Real.exp (α * Real.sqrt 2) * ‖v‖) * ‖φ x‖)
          (fun n ↦ (φ.contDiff.continuous.smul
            (((hf_cd n).fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.clm_apply
              continuous_const)).aestronglyMeasurable) ?_ (fun n ↦ ?_) ?_)
        · exact (φ.contDiff.continuous.norm.integrable_of_hasCompactSupport
            φ.hasCompactSupport.norm).const_mul _
        · refine ae_of_all _ fun x ↦ ?_
          by_cases hxb : x ∈ (Omega : Set _)
          · rw [norm_smul, hf_fderiv, ContinuousLinearMap.comp_apply,
              smul_apply, proj3CLM_apply, innerSL_apply_apply,
              smul_eq_mul, mul_comm]
            have hs_pos : 0 < Real.sqrt (q3 n (proj3 x)) := Real.sqrt_pos.mpr (hq3_pos n (proj3 x))
            have hp_le_sq : ‖proj3 x‖ ≤ Real.sqrt (q3 n (proj3 x)) :=
              (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
                (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
            have hcs := abs_real_inner_le_norm (proj3 x) (proj3 v)
            have h1 : |α * f n x / Real.sqrt (q3 n (proj3 x))| ≤ α * Real.exp (α * Real.sqrt 2) /
                Real.sqrt (q3 n (proj3 x)) := by
              rw [abs_of_nonneg (by positivity)]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hfn_ball_le n x hxb)
                hα_pos.le) hs_pos.le
            have hfv : ‖(α * f n x / Real.sqrt (q3 n (proj3 x))) * ⟪proj3 x, proj3 v⟫_ℝ‖ ≤
                α * Real.exp (α * Real.sqrt 2) * ‖v‖ := by
              rw [Real.norm_eq_abs, abs_mul]
              calc |α * f n x / Real.sqrt (q3 n (proj3 x))| * |⟪proj3 x, proj3 v⟫_ℝ|
                  ≤ (α * Real.exp (α * Real.sqrt 2) / Real.sqrt (q3 n (proj3 x))) *
                      (‖proj3 x‖ * ‖proj3 v‖) := by gcongr
                _ ≤ (α * Real.exp (α * Real.sqrt 2) / Real.sqrt (q3 n (proj3 x))) *
                      (Real.sqrt (q3 n (proj3 x)) * ‖v‖) := by
                    gcongr; exact norm_proj3_le v
                _ = α * Real.exp (α * Real.sqrt 2) * ‖v‖ := by field_simp [hs_pos.ne']
            exact mul_le_mul_of_nonneg_right hfv (norm_nonneg _)
          · have h0 : φ x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hx ↦ hxb (φ.tsupport_subset hx)
            simp [h0]
        · filter_upwards [hne0_vol] with x hx0
          refine tendsto_const_nhds.smul ?_
          simp_rw [hf_fderiv, ContinuousLinearMap.comp_apply, smul_apply,
            proj3CLM_apply, innerSL_apply_apply, smul_eq_mul]
          have heq_r : ⟪g_weak x, v⟫_ℝ =
              (α * u₀ x / ‖proj3 x‖) * ⟪proj3 x, proj3 v⟫_ℝ := by
            simp only [g_weak, hx0, ↓reduceIte, real_inner_smul_left]
            congr 1
            rw [inner_eq_proj3_add_projY, proj3_pair3d, projY_pair3d, inner_zero_left, add_zero]
          rw [heq_r]
          exact ((tendsto_const_nhds.mul (hf_lim x)).div (hsqrt_q x)
            (norm_pos_iff.mpr hx0).ne').mul tendsto_const_nhds
      simp_rw [h_fn] at hL
      exact tendsto_nhds_unique hL hR
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu₀_mem
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (3 + 3)))).toContinuousLinearMap
        |>.comp_memLp' hg_mem)
      hg_weak_fderiv
  have hΔ_F3 : ∀ n, ∀ r : EuclideanSpace ℝ (Fin 3),
      Δ (F3 n) r =
        (α ^ 2 * ‖r‖ ^ 2 / q3 n r +
          α * (2 * ‖r‖ ^ 2 + 3 * (ε n) ^ 2) / (q3 n r * Real.sqrt (q3 n r))) * F3 n r :=
    fun n r ↦ by
      let G : ℝ → ℝ := fun t ↦ Real.exp (α * Real.sqrt t)
      have hqr : 0 < q3 n r := hq3_pos n r
      have hs : Real.sqrt (q3 n r) ≠ 0 := (Real.sqrt_pos.mpr hqr).ne'
      have hsq : Real.sqrt (q3 n r) ^ 2 = q3 n r := Real.sq_sqrt hqr.le
      have hG1 : ∀ t > 0, HasDerivAt G (α / (2 * Real.sqrt t) * G t) t := fun t ht ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ α * Real.sqrt s) (α * (2 * Real.sqrt t)⁻¹) t :=
          ((Real.hasDerivAt_sqrt ht.ne').const_mul α).congr_deriv (by ring)
        exact (h1.exp).congr_deriv (by dsimp [G]; ring)
      have hG2 : HasDerivAt (deriv G)
          ((α ^ 2 / (4 * q3 n r) - α / (4 * q3 n r * Real.sqrt (q3 n r))) * G (q3 n r))
          (q3 n r) := by
        have hinv : HasDerivAt (fun y : ℝ ↦ α / (2 * Real.sqrt y))
            (-(α / (4 * q3 n r * Real.sqrt (q3 n r)))) (q3 n r) := by
          have hmul : HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt y)
              (2 * (2 * Real.sqrt (q3 n r))⁻¹) (q3 n r) := by
            simpa only [one_div] using (Real.hasDerivAt_sqrt hqr.ne').const_mul (2 : ℝ)
          have h1 : HasDerivAt (fun y : ℝ ↦ (2 * Real.sqrt y)⁻¹)
              (-((2 * Real.sqrt (q3 n r)) ^ 2)⁻¹ * (2 * (2 * Real.sqrt (q3 n r))⁻¹)) (q3 n r) :=
            (hasDerivAt_inv (by positivity : 2 * Real.sqrt (q3 n r) ≠ 0)).comp (q3 n r) hmul
          exact (h1.const_mul α).congr_deriv (by
            field_simp [hs, hqr.ne']; nlinarith [hsq])
        refine ((hinv.mul (hG1 (q3 n r) hqr)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioi.mem_nhds hqr] with t ht; exact (hG1 t ht).deriv)).congr_deriv
          ?_
        dsimp only [G]
        field_simp [hs, hqr.ne']
        nlinarith [hsq]
      have hq_cd' : ContDiff ℝ 2 (q3 n) := (hq3_cd n).of_le (by simp)
      have hG_cd : ContDiffAt ℝ 2 G (q3 n r) :=
        (contDiffAt_const.mul (contDiffAt_id.sqrt hqr.ne')).exp
      have hgradq : ‖gradient (q3 n) r‖ ^ 2 = 4 * ‖r‖ ^ 2 := by
        have hgr : HasGradientAt (q3 n) ((2 : ℝ) • r) r := hasGradientAt_iff_hasFDerivAt.mpr
          (((hasStrictFDerivAt_norm_sq r).hasFDerivAt.add_const ((ε n) ^ 2)).congr_fderiv
            (by ext v; simp))
        rw [hgr.gradient, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
      have hΔq : Δ (q3 n) r = 6 := by
        have hns : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) := by
          have hid : ContDiff ℝ 2 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
            ContinuousLinearMap.contDiff _
          simpa only [real_inner_self_eq_norm_sq, ContinuousLinearMap.id_apply] using
            hid.inner ℝ hid
        change Δ ((fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) +
          fun _ : EuclideanSpace ℝ (Fin 3) ↦ (ε n) ^ 2) r = 6
        rw [hns.contDiffAt.laplacian_add contDiffAt_const]
        simp only [TauCeti.laplacian_norm_sq, laplacian_const, Pi.zero_apply, add_zero,
          finrank_euclideanSpace_fin, Nat.cast_ofNat]
        norm_num
      change Δ (G ∘ q3 n) r = _
      rw [hG_cd.laplacian_comp hq_cd'.contDiffAt, hgradq, hΔq, (hG1 (q3 n r) hqr).deriv, hG2.deriv]
      dsimp only [q3, F3, G] at hs hsq hqr ⊢; field_simp [hs, hqr.ne']; nlinarith [hsq]
  have hΔ_fn : ∀ n x, Δ (f n) x = Δ (F3 n) (proj3 x) := fun n x ↦ by
    let b3 := EuclideanSpace.basisFun (Fin 3) ℝ
    have hb_eq : Δ (f n) x = ∑ i : Fin (3 + 3), fderiv ℝ (fun y ↦ fderiv ℝ (f n) y
        (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ i)) x
          (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ i) :=
      laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ)
        (((hf_cd n).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
    rw [hb_eq]
    rw [Fin.sum_univ_add (a := 3) (b := 3) fun i ↦ fderiv ℝ (fun y ↦ fderiv ℝ (f n) y
        (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ i)) x
          (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ i)]
    have hR0 : ∑ m : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (f n) y
        (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.natAdd 3 m))) x
        (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.natAdd 3 m)) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        have hconst : (fun y ↦ fderiv ℝ (f n) y
            (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.natAdd 3 m))) = 0 := by
          ext y
          rw [hf_fderiv, ContinuousLinearMap.comp_apply, smul_apply,
            innerSL_apply_apply, smul_eq_mul]
          have hp0 : proj3 (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.natAdd 3 m)) = 0 := by
            ext i
            rw [proj3_apply, EuclideanSpace.basisFun_apply]
            change (EuclideanSpace.single (Fin.natAdd 3 m) (1 : ℝ)) (Fin.castAdd 3 i) = 0
            rw [PiLp.single_apply, ite_eq_right_iff]
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            omega
          change _ * ⟪proj3 y,
            (proj3CLM 3) (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.natAdd 3 m))⟫_ℝ = 0
          rw [proj3CLM_apply, hp0, inner_zero_right, mul_zero]
        rw [hconst]; simp
    have hL : ∑ a : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (f n) y
          (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.castAdd 3 a))) x
          (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.castAdd 3 a)) = Δ (F3 n) (proj3 x) := by
      rw [laplacian_eq_sum_fderiv_fderiv_apply b3
        (((hF3_cd n).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero (proj3 x))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hp_a : proj3 (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.castAdd 3 a)) = b3 a := by
        ext i
        simp only [proj3_apply, b3, EuclideanSpace.basisFun_apply, PiLp.single_apply,
          Fin.castAdd_inj]
      have hfd1 : (fun y ↦ fderiv ℝ (f n) y
            (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.castAdd 3 a))) =
          fun y ↦ fderiv ℝ (F3 n) (proj3 y) (b3 a) := funext fun y ↦ by
        have hc := ((hF3_cd n).differentiable (by simp)
          ((proj3CLM 3) y)).hasFDerivAt.comp y (proj3CLM 3).hasFDerivAt
        have hfeq : f n = F3 n ∘ ⇑(proj3CLM 3) := funext fun z ↦ by
          dsimp [f]; rw [proj3CLM_apply]
        rw [hfeq, hc.fderiv, ContinuousLinearMap.comp_apply]
        change fderiv ℝ (F3 n) ((proj3CLM 3) y)
          ((proj3CLM 3) (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.castAdd 3 a))) = _
        rw [proj3CLM_apply, proj3CLM_apply, hp_a]
      rw [hfd1]
      have hdiff2 : Differentiable ℝ (fun y ↦ fderiv ℝ (F3 n) y (b3 a)) :=
        (((hF3_cd n).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).clm_apply
          (differentiable_const (b3 a))
      have hcomp2 := (hdiff2 ((proj3CLM 3) x)).hasFDerivAt.comp x (proj3CLM 3).hasFDerivAt
      have hfeq2 : (fun y ↦ fderiv ℝ (F3 n) (proj3 y) (b3 a)) =
          (fun r ↦ fderiv ℝ (F3 n) r (b3 a)) ∘ ⇑(proj3CLM 3) := funext fun z ↦ by
        dsimp; rw [proj3CLM_apply]
      rw [hfeq2, hcomp2.fderiv, ContinuousLinearMap.comp_apply]
      change (fderiv ℝ (fun y ↦ fderiv ℝ (F3 n) y (b3 a)) ((proj3CLM 3) x))
        ((proj3CLM 3) (EuclideanSpace.basisFun (Fin (3 + 3)) ℝ (Fin.castAdd 3 a))) = _
      rw [proj3CLM_apply, proj3CLM_apply, hp_a]
    rw [hL, hR0, add_zero]
  have hpde : ∀ φ : 𝓓(Omega, ℝ),
      (∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value u x * φ x) = 0 := fun φ ↦ by
    have h1 : ∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ =
        - ∫ x in Omega, Δ (φ : _ → ℝ) x * u₀ x := by
      have hibp := (W1p.hasWeakFDerivOn u).integral_laplacian_smul_eq_neg_integral_inner
        (μ := volume) φ
      have hgrad_eq : ∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ =
          ∫ x, ⟪∇ (φ : _ → ℝ) x, W1p.gradient u x⟫_ℝ :=
        (φ.setIntegral_inner_gradient_eq_integral_inner_gradient (μ := volume)
          (W1p.gradient u) φ.tsupport_subset).trans
          (integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _))
      have hΔ_supp : ∫ x in Omega, Δ (φ : _ → ℝ) x * u₀ x =
          ∫ x, Δ (φ : _ → ℝ) x • W1p.value u x := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Omega : Set _))
          (f := fun x ↦ Δ (φ : _ → ℝ) x • W1p.value u x) (fun x hx ↦ by
            have hx' : x ∉ tsupport (Δ (φ : _ → ℝ)) := fun h ↦
              hx (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h))
            rw [image_eq_zero_of_notMem_tsupport hx', zero_smul])]
        refine setIntegral_congr_ae Omega.isOpen.measurableSet ?_
        filter_upwards [ae_imp_of_ae_restrict hu_val] with x hx hxo
        rw [hx hxo, smul_eq_mul]
      rw [hgrad_eq, hΔ_supp, hibp, neg_neg]
    have h2 : ∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value u x * φ x =
        ∫ x in Omega, (c / ‖proj3 x‖ + W x) * u₀ x * φ x := by
      refine setIntegral_congr_ae Omega.isOpen.measurableSet ?_
      filter_upwards [ae_imp_of_ae_restrict hu_val] with x hx hxo
      rw [hx hxo]
    have h_green : ∀ n, ∫ x in Omega, Δ (φ : _ → ℝ) x * f n x =
        ∫ x in Omega, Δ (f n) x * φ x := fun n ↦ by
      have hg0 := ((hf_cd n).of_le (by norm_num)).contDiffOn
        |>.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
      have hL_set : ∫ x in (Omega : Set _), Δ (φ : _ → ℝ) x • f n x =
          ∫ x, Δ (φ : _ → ℝ) x • f n x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hx' : x ∉ tsupport (Δ (φ : _ → ℝ)) := fun h ↦
            hx (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h))
          rw [image_eq_zero_of_notMem_tsupport hx', zero_smul]
      have hR_set : ∫ x in (Omega : Set _), (φ : _ → ℝ) x • Δ (f n) x =
          ∫ x, (φ : _ → ℝ) x • Δ (f n) x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), zero_smul]
      rw [← hL_set, ← hR_set] at hg0
      simpa only [smul_eq_mul, mul_comm (φ _)] using hg0
    have hL : Tendsto (fun n ↦ ∫ x in Omega, Δ (φ : _ → ℝ) x * f n x) atTop
        (𝓝 (∫ x in Omega, Δ (φ : _ → ℝ) x * u₀ x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ Real.exp (α * Real.sqrt 2) * ‖Δ (φ : _ → ℝ) x‖)
        (fun n ↦ ((φ.contDiff.of_le (by simp)).continuous_laplacian.mul
          (hf_cd n).continuous).aestronglyMeasurable.restrict) ?_ (fun n ↦ ?_) ?_
      · have hint_lap : Integrable (fun x ↦ ‖Δ (φ : _ → ℝ) x‖) volume :=
          (φ.contDiff.of_le (by simp)).continuous_laplacian.norm.integrable_of_hasCompactSupport
            φ.hasCompactSupport.laplacian.norm
        exact (hint_lap.const_mul _).restrict
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hxb
        rw [norm_mul, Real.norm_of_nonneg (hfn_pos n x).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hfn_ball_le n x hxb) (norm_nonneg _)
      · exact ae_of_all _ fun x ↦ tendsto_const_nhds.mul (hf_lim x)
    have hinv_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (3 + 3)) ↦ 1 / ‖proj3 x‖)
        (Omega : Set _) volume := by
      let e3 := split3dProdCLE 3
      have hmp := measurePreserving_split3dProdCLE 3
      have hpre : (Omega : Set _) ⊆ e3 ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ ball 0 1) :=
        fun x hx ↦ by
          rw [mem_preimage, split3dProdCLE_apply, mem_prod, mem_ball, mem_ball, dist_zero_right,
            dist_zero_right]
          have hx' : ‖x‖ < 1 := by simpa [Omega, mem_ball, dist_zero_right] using hx
          exact ⟨(norm_proj3_le x).trans_lt hx', (norm_projY_le x).trans_lt hx'⟩
      have hloc3 : IntegrableOn (fun r : EuclideanSpace ℝ (Fin 3) ↦ 1 / ‖r‖) (ball 0 1) volume :=
        (locallyIntegrable_inv_norm_sub (0 : EuclideanSpace ℝ (Fin 3))).integrableOn_isCompact
          (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall |>.congr_fun
          (fun r _ ↦ by simp) measurableSet_ball
      have hprod : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          (1 / ‖q.1‖) * (1 : ℝ)) (ball 0 1 ×ˢ ball 0 1) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        rw [IntegrableOn] at hloc3
        have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ))
            (volume.restrict (ball 0 1)) := by
          have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
          exact integrable_const (1 : ℝ)
        exact Integrable.mul_prod hloc3 h1
      have hpull := (hmp.integrableOn_comp_preimage e3.toHomeomorph.measurableEmbedding).mpr hprod
      refine (hpull.mono_set hpre).congr_fun (fun x _ ↦ ?_) measurableSet_ball
      simp only [Function.comp_apply, mul_one]
      rw [show (e3 x).1 = proj3 x from by dsimp [e3]; rw [split3dProdCLE_apply]]
    have hR : Tendsto (fun n ↦ ∫ x in Omega, Δ (f n) x * φ x) atTop
        (𝓝 (∫ x in Omega, (c / ‖proj3 x‖ + W x) * u₀ x * φ x)) := by
      obtain ⟨C_φ, hC_φ⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
        φ.contDiff.continuous.continuousOn
      let B_φ : ℝ := max C_φ 0
      have hB_nn : 0 ≤ B_φ := le_max_right _ _
      have hφ_le : ∀ x, ‖φ x‖ ≤ B_φ := fun x ↦ by
        by_cases hx : x ∈ tsupport (φ : _ → ℝ)
        · exact (hC_φ x hx).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact hB_nn
      let M₀ : ℝ := B_φ * Real.exp (α * Real.sqrt 2)
      let bound : EuclideanSpace ℝ (Fin (3 + 3)) → ℝ :=
        fun x ↦ M₀ * (α ^ 2 + 3 * α * (1 / ‖proj3 x‖))
      have hbound_int : IntegrableOn bound (Omega : Set _) volume := by
        have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (3 + 3)) ↦ α ^ 2)
            (Omega : Set _) volume :=
          integrableOn_const (hs := measure_ball_lt_top.ne)
        exact (hconst.add (hinv_int.const_mul (3 * α))).const_mul M₀
      refine tendsto_integral_of_dominated_convergence bound
        (fun n ↦ (((hf_cd n).of_le (by simp)).continuous_laplacian.mul
          φ.contDiff.continuous).aestronglyMeasurable.restrict)
        hbound_int (fun n ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_ball, hne0_ae] with x hxb hx0
        rw [hΔ_fn, hΔ_F3, norm_mul, norm_mul]
        have hq_pos : 0 < q3 n (proj3 x) := hq3_pos n (proj3 x)
        have hs_pos : 0 < Real.sqrt (q3 n (proj3 x)) := Real.sqrt_pos.mpr hq_pos
        have hr_pos : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx0
        have hr2_le : ‖proj3 x‖ ^ 2 ≤ q3 n (proj3 x) := le_add_of_nonneg_right (sq_nonneg _)
        have hr_le_s : ‖proj3 x‖ ≤ Real.sqrt (q3 n (proj3 x)) :=
          (Real.sqrt_sq hr_pos.le).symm.trans_le (Real.sqrt_le_sqrt hr2_le)
        have h1 : ‖proj3 x‖ ^ 2 / q3 n (proj3 x) ≤ 1 := (div_le_one hq_pos).mpr hr2_le
        have h2 : (2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2) /
            (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x))) ≤ 3 * (1 / ‖proj3 x‖) := by
          have hnum : 2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2 ≤ 3 * q3 n (proj3 x) := by
            dsimp [q3]; nlinarith
          have hdiv1 : (2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2) /
              (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x))) ≤
              (3 * q3 n (proj3 x)) / (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x))) :=
            div_le_div_of_nonneg_right hnum (by positivity)
          have hdiv2 : (3 * q3 n (proj3 x)) / (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x))) =
              3 / Real.sqrt (q3 n (proj3 x)) := by field_simp [hq_pos.ne']
          have hdiv3 : 3 / Real.sqrt (q3 n (proj3 x)) ≤ 3 * (1 / ‖proj3 x‖) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left (by positivity) hr_pos hr_le_s
          exact hdiv1.trans (hdiv2.symm ▸ hdiv3)
        have hcoef_nn : 0 ≤ α ^ 2 * ‖proj3 x‖ ^ 2 / q3 n (proj3 x) +
            α * (2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2) /
              (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x))) := by positivity
        have hcoef_le : ‖α ^ 2 * ‖proj3 x‖ ^ 2 / q3 n (proj3 x) +
            α * (2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2) /
              (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x)))‖ ≤
            α ^ 2 + 3 * α * (1 / ‖proj3 x‖) := by
          rw [Real.norm_of_nonneg hcoef_nn]
          have ha1 : α ^ 2 * ‖proj3 x‖ ^ 2 / q3 n (proj3 x) ≤ α ^ 2 := by
            rw [mul_div_assoc]; exact mul_le_of_le_one_right (sq_nonneg _) h1
          have ha2 : α * (2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2) /
              (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x))) ≤ 3 * α * (1 / ‖proj3 x‖) := by
            rw [mul_div_assoc]
            calc α * ((2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2) /
                  (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x))))
                ≤ α * (3 * (1 / ‖proj3 x‖)) := mul_le_mul_of_nonneg_left h2 hα_pos.le
              _ = 3 * α * (1 / ‖proj3 x‖) := by ring
          linarith
        have hf_norm : ‖F3 n (proj3 x)‖ ≤ Real.exp (α * Real.sqrt 2) := by
          rw [Real.norm_of_nonneg (hfn_pos n x).le]
          exact hfn_ball_le n x hxb
        calc ‖α ^ 2 * ‖proj3 x‖ ^ 2 / q3 n (proj3 x) +
                α * (2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2) /
                  (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x)))‖ *
              ‖F3 n (proj3 x)‖ * ‖φ x‖
            ≤ (α ^ 2 + 3 * α * (1 / ‖proj3 x‖)) * Real.exp (α * Real.sqrt 2) * B_φ := by
              gcongr; exact hφ_le x
          _ = bound x := by dsimp only [bound, M₀]; ring
      · filter_upwards [hne0_ae] with x hx0
        have hr_pos : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx0
        have hq_lim : Tendsto (fun n ↦ q3 n (proj3 x)) atTop (𝓝 (‖proj3 x‖ ^ 2)) := by
          simpa [q3] using tendsto_const_nhds.add hε0
        have h1_lim : Tendsto (fun n ↦ α ^ 2 * ‖proj3 x‖ ^ 2 / q3 n (proj3 x)) atTop
            (𝓝 (α ^ 2)) := by
          have hdiv := (tendsto_const_nhds (x := α ^ 2 * ‖proj3 x‖ ^ 2)).div hq_lim
            (pow_ne_zero 2 hr_pos.ne')
          rwa [mul_div_cancel_right₀ _ (pow_ne_zero 2 hr_pos.ne')] at hdiv
        have h2_lim : Tendsto (fun n ↦ α * (2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2) /
            (q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x)))) atTop (𝓝 (2 * α / ‖proj3 x‖)) := by
          have hnum : Tendsto (fun n ↦ α * (2 * ‖proj3 x‖ ^ 2 + 3 * (ε n) ^ 2)) atTop
              (𝓝 (α * (2 * ‖proj3 x‖ ^ 2))) := by
            simpa using tendsto_const_nhds.mul
              (tendsto_const_nhds.add (tendsto_const_nhds.mul hε0))
          have hden : Tendsto (fun n ↦ q3 n (proj3 x) * Real.sqrt (q3 n (proj3 x))) atTop
              (𝓝 (‖proj3 x‖ ^ 2 * ‖proj3 x‖)) := hq_lim.mul (hsqrt_q x)
          have hlim_eq : α * (2 * ‖proj3 x‖ ^ 2) / (‖proj3 x‖ ^ 2 * ‖proj3 x‖) =
              2 * α / ‖proj3 x‖ := by field_simp [hr_pos.ne']
          have hdiv := (hnum.div hden (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') hr_pos.ne')).congr
            (fun _ ↦ rfl)
          exact hlim_eq ▸ hdiv
        simp_rw [hΔ_fn, hΔ_F3]
        have htot := ((h1_lim.add h2_lim).mul (hf_lim x)).mul (tendsto_const_nhds (x := φ x))
        have heq : (α ^ 2 + 2 * α / ‖proj3 x‖) * u₀ x * φ x =
            (c / ‖proj3 x‖ + W x) * u₀ x * φ x := by
          rw [hα2, h2α]; dsimp [W]; ring
        rw [heq] at htot
        exact htot
    simp_rw [h_green] at hL
    have h_eq := tendsto_nhds_unique hL hR
    linarith
  have hp0_eq : pair3d (0 : EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [← pair3dCLM_apply (d := 3) (0, 0)]
    exact (pair3dCLM 3).map_zero
  have hy₀_mem : pair3d (0 : EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) ∈
      (Omega : Set _) := by
    rw [hp0_eq]; exact mem_ball_self zero_lt_one
  obtain ⟨r, hr, hsub_Om, ξ, η, hξ_an, hη_an, hueq_ae⟩ :=
    exists_local_pairRepresentation_euc3d_real hy₀_mem (analyticAt_const) hpde
  rw [hp0_eq] at hsub_Om hξ_an hη_an hueq_ae
  have hu₀_ae : u₀ =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (3 + 3))) r)]
      fun x ↦ ξ x + ‖proj3 x‖ * η x :=
    EventuallyEq.trans (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub_Om hu_val))
      hueq_ae
  have hcont_u₀ : ContinuousOn u₀ (ball (0 : EuclideanSpace ℝ (Fin (3 + 3))) r) :=
    hc_u₀.continuousOn
  have hcont_rep : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (3 + 3)) ↦ ξ x + ‖proj3 x‖ * η x)
      (ball 0 r) :=
    hξ_an.continuousOn.add (hc_proj.norm.continuousOn.mul hη_an.continuousOn)
  have hpt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (3 + 3))) r, u₀ x = ξ x + ‖proj3 x‖ * η x :=
    Measure.eqOn_open_of_ae_eq hu₀_ae isOpen_ball hcont_u₀ hcont_rep
  have h0_mem : (0 : EuclideanSpace ℝ (Fin (3 + 3))) ∈ ball 0 r := mem_ball_self hr
  have hξ0 : ξ 0 = 1 := by
    have h0 := hpt 0 h0_mem
    have hp0 : proj3 (0 : EuclideanSpace ℝ (Fin (3 + 3))) = 0 := by
      rw [← proj3CLM_apply]; exact (proj3CLM 3).map_zero
    simpa [u₀, hp0] using h0.symm
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0
  let γ : ℝ → EuclideanSpace ℝ (Fin (3 + 3)) := fun t ↦ pair3d (t • e₀) 0
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = |t| := fun t ↦ by
    dsimp only [γ]
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_pair3d_sq]
    simp [norm_smul, he₀_norm]
  have hγ_proj3 : ∀ t : ℝ, proj3 (γ t) = t • e₀ := fun t ↦ proj3_pair3d _ _
  have hγ_ball : ∀ t : ℝ, |t| < r → γ t ∈ ball (0 : EuclideanSpace ℝ (Fin (3 + 3))) r :=
    fun t ht ↦ by simpa [mem_ball, dist_zero_right, hγ_norm] using ht
  let Lγ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (3 + 3)) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (pair3d e₀ 0)
  have hγ_clm : γ = Lγ := funext fun t ↦ by
    dsimp only [γ, Lγ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    change pair3d (t • e₀) 0 = t • pair3d e₀ 0
    rw [← pair3dCLM_apply (d := 3) (t • e₀, (0 : EuclideanSpace ℝ (Fin 3))),
      ← pair3dCLM_apply (d := 3) (e₀, (0 : EuclideanSpace ℝ (Fin 3))),
      ← (pair3dCLM 3).map_smul, Prod.smul_mk, smul_zero]
  have hγ0 : γ 0 = 0 := by simp [γ, hp0_eq]
  let ξ_1d : ℝ → ℝ := ξ ∘ γ
  let η_1d : ℝ → ℝ := η ∘ γ
  have hξ_diff : DifferentiableAt ℝ ξ_1d 0 := by
    have han : AnalyticAt ℝ ξ_1d 0 := by
      rw [show ξ_1d = ξ ∘ Lγ from by simp [ξ_1d, hγ_clm]]
      exact (hξ_an 0 h0_mem).comp_of_eq (Lγ.analyticAt 0) (by simp)
    exact han.differentiableAt
  have hη_diff : DifferentiableAt ℝ η_1d 0 := by
    have han : AnalyticAt ℝ η_1d 0 := by
      rw [show η_1d = η ∘ Lγ from by simp [η_1d, hγ_clm]]
      exact (hη_an 0 h0_mem).comp_of_eq (Lγ.analyticAt 0) (by simp)
    exact han.differentiableAt
  have h_pos_d : deriv ξ_1d 0 + η_1d 0 = α := by
    have hL : HasDerivAt (fun t ↦ ξ_1d t + t * η_1d t) (deriv ξ_1d 0 + η_1d 0) 0 := by
      have hprod := (hasDerivAt_id' (0 : ℝ)).fun_mul hη_diff.hasDerivAt
      simpa using hξ_diff.hasDerivAt.fun_add hprod
    have hR : HasDerivAt (fun t ↦ Real.exp (α * t)) α 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α 0 := by
        simpa using (hasDerivAt_id 0).const_mul α
      simpa using hlin.exp
    have hev : (fun t ↦ ξ_1d t + t * η_1d t) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ Real.exp (α * t) := by
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      have hmem := hγ_ball t (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
      have hpt_t := hpt (γ t) hmem
      have hn : ‖proj3 (γ t)‖ = t := by
        rw [hγ_proj3, norm_smul, Real.norm_of_nonneg ht.1.le, he₀_norm, mul_one]
      dsimp only [ξ_1d, η_1d, Function.comp_apply, u₀] at hpt_t ⊢
      rw [hn] at hpt_t; exact hpt_t.symm
    have hdwL : derivWithin (fun t ↦ ξ_1d t + t * η_1d t) (Ioi 0) 0 = deriv ξ_1d 0 + η_1d 0 :=
      (hL.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi 0)
    have hdwR : derivWithin (fun t ↦ Real.exp (α * t)) (Ioi 0) 0 = α :=
      (hR.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi 0)
    have hev_eq0 : (fun t ↦ ξ_1d t + t * η_1d t) 0 = (fun t ↦ Real.exp (α * t)) 0 := by
      simp [ξ_1d, hγ0, hξ0]
    have hdw : derivWithin (fun t ↦ ξ_1d t + t * η_1d t) (Ioi 0) 0 =
        derivWithin (fun t ↦ Real.exp (α * t)) (Ioi 0) 0 :=
      Filter.EventuallyEq.derivWithin_eq hev hev_eq0
    linarith
  have h_neg_d : deriv ξ_1d 0 - η_1d 0 = -α := by
    have hL : HasDerivAt (fun t ↦ ξ_1d t - t * η_1d t) (deriv ξ_1d 0 - η_1d 0) 0 := by
      have hprod := (hasDerivAt_id' (0 : ℝ)).fun_mul hη_diff.hasDerivAt
      simpa using hξ_diff.hasDerivAt.fun_sub hprod
    have hR : HasDerivAt (fun t ↦ Real.exp (-α * t)) (-α) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) 0 := by
        simpa using (hasDerivAt_id 0).const_mul (-α)
      simpa using hlin.exp
    have hev : (fun t ↦ ξ_1d t - t * η_1d t) =ᶠ[𝓝[<] (0 : ℝ)] fun t ↦ Real.exp (-α * t) := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hr)] with t ht
      have hmem := hγ_ball t (abs_lt.mpr ⟨ht.1, by linarith [ht.2]⟩)
      have hpt_t := hpt (γ t) hmem
      have hn : ‖proj3 (γ t)‖ = -t := by
        rw [hγ_proj3, norm_smul, Real.norm_of_nonpos ht.2.le, he₀_norm, mul_one]
      dsimp only [ξ_1d, η_1d, Function.comp_apply, u₀, α] at hpt_t ⊢
      rw [hn] at hpt_t
      simpa [sub_eq_add_neg, neg_mul] using hpt_t.symm
    have hev_eq0 : (fun t ↦ ξ_1d t - t * η_1d t) 0 = (fun t ↦ Real.exp (-α * t)) 0 := by
      simp [ξ_1d, hγ0, hξ0]
    have hdwL : derivWithin (fun t ↦ ξ_1d t - t * η_1d t) (Iio 0) 0 = deriv ξ_1d 0 - η_1d 0 :=
      (hL.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iio 0)
    have hdwR : derivWithin (fun t ↦ Real.exp (-α * t)) (Iio 0) 0 = -α :=
      (hR.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iio 0)
    have hdw : derivWithin (fun t ↦ ξ_1d t - t * η_1d t) (Iio 0) 0 =
        derivWithin (fun t ↦ Real.exp (-α * t)) (Iio 0) 0 :=
      Filter.EventuallyEq.derivWithin_eq hev hev_eq0
    linarith
  have hη0 : η 0 = Real.sqrt 2 / 4 := by
    have hη1d : η_1d 0 = η 0 := by simp [η_1d, hγ0]
    dsimp only [α] at h_pos_d h_neg_d
    linarith
  refine ⟨u, hu_val, hpde, r, hr, by rw [hp0_eq]; exact hsub_Om, ξ, η, hξ_an, hη_an, hpt, hξ0,
    hη0⟩

end Witnesses

end CoulombEigenfunction
