module

public import PaperLib.Analysis.PDE.BiharmonicStrongVirial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuity and Local Lipschitz Estimates for the Localized Virial Derivative

This module establishes uniform derivative bounds for smooth weights with compactly supported
gradient (`exists_compactSupport_gradient_bounds`), a quantitative splitting Lipschitz estimate for
weighted critical Rellich–Sobolev integrals (`abs_weightedRellich_sub_le`), local Lipschitz
bounds on the quadratic terms of `virialDerivRHS` (`abs_virialQuadDerivRHS_sub_le`), and continuity
of `virialDerivRHS N b φ` on `H^{2}(ℝ^N, ℂ)` (`continuous_virialDerivRHS`) under standard Lean
axioms.

## Main declarations

* `BiharmonicSchrodinger.exists_compactSupport_gradient_bounds`
* `BiharmonicSchrodinger.abs_weightedRellich_sub_le`
* `BiharmonicSchrodinger.abs_virialQuadDerivRHS_sub_le`
* `BiharmonicSchrodinger.continuous_virialDerivRHS`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter Function InnerProductSpace MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set
  TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal Gradient Laplacian Real RealInnerProductSpace
  Topology

section VirialContinuity

private lemma continuous_finset_sum {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert i s, f k x) =
        fun x ↦ f i x + ∑ k ∈ s, f k x := by
      funext x; exact Finset.sum_insert his
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma eventuallyEq_laplacian_zero_of_fderiv {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (hf : fderiv ℝ f =ᶠ[𝓝 x] 0) :
    Δ f =ᶠ[𝓝 x] 0 := by
  filter_upwards [eventually_eventuallyEq_nhds.2 hf] with y hy
  rw [TauCeti.laplacian_eq_traceL, hy.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero,
    Pi.zero_apply]

private lemma eventuallyEq_fderiv_zero_of_eq {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (hf : f =ᶠ[𝓝 x] 0) :
    fderiv ℝ f =ᶠ[𝓝 x] 0 := by
  filter_upwards [eventually_eventuallyEq_nhds.2 hf] with y hy
  rw [hy.fderiv_eq, fderiv_zero]

private lemma exists_bound_and_radius_of_continuous_compactSupport {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin N) → F} (hf : Continuous f)
    (hsupp : HasCompactSupport f) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ (∀ x, ‖f x‖ ≤ C) ∧ (∀ x, R ≤ ‖x‖ → f x = 0) := by
  have hcpt : IsCompact (tsupport f) := hsupp.isCompact
  obtain ⟨R₀, hR₀⟩ := hcpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hzero_out : ∀ x, R ≤ ‖x‖ → f x = 0 := fun x hx ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hx_mem
    have hmem : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀ := hR₀ hx_mem
    rw [mem_closedBall_zero_iff] at hmem
    linarith [le_max_left R₀ 0]
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨B, hB⟩ := hcpt.bddAbove_image hf.norm.continuousOn
    refine ⟨max B 0, R, le_max_right _ _, hR_pos, fun x ↦ ?_, hzero_out⟩
    by_cases hx : x ∈ tsupport f
    · exact (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, R, le_rfl, hR_pos, fun x ↦ ?_, hzero_out⟩
    have hx0 : f x = 0 := image_eq_zero_of_notMem_tsupport (by rw [hne]; exact Set.notMem_empty x)
    rw [hx0, norm_zero]

/-- Uniform derivative bounds and common support radius for a `C⁶` weight `φ` satisfying
`HasCompactSupport (∇ φ)` and `∇ φ 0 = 0`, including the radial ratio bound
`|⟪∇ φ x, x⟫_ℝ / ‖x‖²| ≤ C`. -/
theorem exists_compactSupport_gradient_bounds {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ)) (hgrad0 : ∇ φ 0 = 0) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      (∀ x, |Δ φ x| ≤ C) ∧ (∀ x, R ≤ ‖x‖ → Δ φ x = 0) ∧
      (∀ x, |Δ (Δ φ) x| ≤ C) ∧
      (∀ x, |Δ (Δ (Δ φ)) x| ≤ C) ∧
      (∀ j k : Fin N, ∀ x,
        |fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)| ≤ C) ∧
      (∀ j k : Fin N, ∀ x,
        |fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)| ≤
          C) ∧
      (∀ x, |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| ≤ C) ∧
      (∀ x, R ≤ ‖x‖ → ∇ φ x = 0) := by
  have hΔ_cd4 : ContDiff ℝ 4 (Δ φ) := hφ.laplacian (m := 4) (by norm_num)
  have hΔ2_cd2 : ContDiff ℝ 2 (Δ (Δ φ)) := hΔ_cd4.laplacian (m := 2) (by norm_num)
  have hΔ3_c : Continuous (Δ (Δ (Δ φ))) := (hΔ2_cd2.laplacian (m := 0) (by norm_num)).continuous
  have hgrad_c : Continuous (∇ φ) := by
    have heq : ∇ φ = fun x ↦ (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ φ x) := rfl
    rw [heq]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      ((hφ.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have hnot : ∀ x ∉ tsupport (∇ φ), fderiv ℝ φ =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
    exact TauCeti.gradient_eq_zero_iff.1 (image_eq_zero_of_notMem_tsupport hy)
  have hΔ_supp : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian_of_gradient hsupp
  have hΔ2_supp : HasCompactSupport (Δ (Δ φ)) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ by
      by_contra hxn
      exact hx ((eventuallyEq_laplacian_zero_of_fderiv
        (eventuallyEq_fderiv_zero_of_eq (eventuallyEq_laplacian_zero_of_fderiv
          (hnot x hxn)))).eq_of_nhds)
  have hΔ3_supp : HasCompactSupport (Δ (Δ (Δ φ))) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ by
      by_contra hxn
      exact hx ((eventuallyEq_laplacian_zero_of_fderiv (eventuallyEq_fderiv_zero_of_eq
        (eventuallyEq_laplacian_zero_of_fderiv (eventuallyEq_fderiv_zero_of_eq
          (eventuallyEq_laplacian_zero_of_fderiv (hnot x hxn)))))).eq_of_nhds)
  have hf2_supp : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ by
      by_contra hxn
      exact hx (by rw [(hnot x hxn).fderiv_eq, fderiv_zero, Pi.zero_apply])
  have hf2Δ_supp : HasCompactSupport (fderiv ℝ (fderiv ℝ (Δ φ))) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ by
      by_contra hxn
      exact hx ((eventuallyEq_fderiv_zero_of_eq
        (eventuallyEq_fderiv_zero_of_eq
          (eventuallyEq_laplacian_zero_of_fderiv (hnot x hxn)))).eq_of_nhds)
  obtain ⟨C₀, R₀, hC₀0, hR₀0, hgrad_b, hgrad_out⟩ :=
    exists_bound_and_radius_of_continuous_compactSupport hgrad_c hsupp
  obtain ⟨C₁, R₁, hC₁0, hR₁0, hΔ_b, hΔ_out⟩ :=
    exists_bound_and_radius_of_continuous_compactSupport hΔ_cd4.continuous hΔ_supp
  obtain ⟨C₂, _, hC₂0, _, hΔ2_b, _⟩ :=
    exists_bound_and_radius_of_continuous_compactSupport hΔ2_cd2.continuous hΔ2_supp
  obtain ⟨C₃, _, hC₃0, _, hΔ3_b, _⟩ :=
    exists_bound_and_radius_of_continuous_compactSupport hΔ3_c hΔ3_supp
  obtain ⟨C₄, _, hC₄0, _, hf2_b, _⟩ :=
    exists_bound_and_radius_of_continuous_compactSupport
      (((hφ.of_le (by norm_num)).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)
      hf2_supp
  obtain ⟨C₅, _, hC₅0, _, hf2Δ_b, _⟩ :=
    exists_bound_and_radius_of_continuous_compactSupport
      (((hΔ_cd4.of_le (by norm_num)).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)
      hf2Δ_supp
  have hfd_grad_c : Continuous (fderiv ℝ (∇ φ)) := by
    have heq : ∇ φ = fun x ↦ (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ φ x) := rfl
    have hcd : ContDiff ℝ 1 (∇ φ) := by
      rw [heq]
      exact (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
        ((hφ.of_le (by norm_num)).fderiv_right (m := 1) le_rfl)
    exact hcd.continuous_fderiv one_ne_zero
  have hfd_grad_supp : HasCompactSupport (fderiv ℝ (∇ φ)) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ by
      by_contra hxn
      have h0 : ∇ φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxn] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by rw [h0.fderiv_eq, fderiv_zero, Pi.zero_apply])
  obtain ⟨Cg, _, hCg0, _, hfd_grad_b, _⟩ :=
    exists_bound_and_radius_of_continuous_compactSupport hfd_grad_c hfd_grad_supp
  have hgrad_mvt : ∀ x : EuclideanSpace ℝ (Fin N), ‖∇ φ x‖ ≤ Cg * ‖x‖ := fun x ↦ by
    have hdiff : ∀ y : EuclideanSpace ℝ (Fin N), DifferentiableAt ℝ (∇ φ) y := fun y ↦
      ((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
        ((hφ.of_le (by norm_num)).fderiv_right (m := 1) le_rfl)).differentiable one_ne_zero y
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hdiff y)
      (fun y _ ↦ hfd_grad_b y) (convex_univ) (Set.mem_univ 0) (Set.mem_univ x)
    simpa only [hgrad0, sub_zero] using hm
  have hrad_b : ∀ x : EuclideanSpace ℝ (Fin N), |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| ≤ Cg := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hCg0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      calc |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2|
          = |⟪∇ φ x, x⟫_ℝ| / ‖x‖ ^ 2 := by rw [abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
        _ ≤ (‖∇ φ x‖ * ‖x‖) / ‖x‖ ^ 2 :=
            div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
        _ ≤ (Cg * ‖x‖ * ‖x‖) / ‖x‖ ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hgrad_mvt x) hx_pos.le) (sq_nonneg _)
        _ = Cg := by field_simp [hx_pos.ne']
  let C : ℝ := max (max (max C₁ C₂) (max C₃ C₄)) (max C₅ Cg)
  let R : ℝ := max R₀ R₁
  refine ⟨C, R, ?_, lt_max_of_lt_left hR₀0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · intro x
    refine (Real.norm_eq_abs _ ▸ hΔ_b x).trans ?_
    exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · intro x hx; exact hΔ_out x ((le_max_right R₀ R₁).trans hx)
  · intro x
    refine (Real.norm_eq_abs _ ▸ hΔ2_b x).trans ?_
    exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · intro x
    refine (Real.norm_eq_abs _ ▸ hΔ3_b x).trans ?_
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · intro j k x
    have hnorm : ‖fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)‖ ≤ ‖fderiv ℝ (fderiv ℝ φ) x‖ := by
      calc ‖fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)‖
          ≤ ‖fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)‖ *
              ‖EuclideanSpace.single k (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) *
              ‖EuclideanSpace.single k (1 : ℝ)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ φ) x‖ := by simp [PiLp.norm_single]
    refine (Real.norm_eq_abs _ ▸ hnorm.trans (hf2_b x)).trans ?_
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · intro j k x
    have hnorm : ‖fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)‖ ≤ ‖fderiv ℝ (fderiv ℝ (Δ φ)) x‖ := by
      calc ‖fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)‖ *
              ‖EuclideanSpace.single k (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (Δ φ)) x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) *
              ‖EuclideanSpace.single k (1 : ℝ)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ (Δ φ)) x‖ := by simp [PiLp.norm_single]
    refine (Real.norm_eq_abs _ ▸ hnorm.trans (hf2Δ_b x)).trans ?_
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · intro x
    exact (hrad_b x).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  · intro x hx; exact hgrad_out x ((le_max_left R₀ R₁).trans hx)

private lemma integrable_weighted_l2_pairing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (a b : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun x : E ↦ Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : E ↦
      Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)) volume :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw).mul (Lp.aestronglyMeasurable a)).mul
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable b))
  have ha2 : Integrable (fun x : E ↦ ‖a x‖ ^ 2) volume :=
    (Lp.memLp a).integrable_norm_pow two_ne_zero
  have hb2 : Integrable (fun x : E ↦ ‖b x‖ ^ 2) volume :=
    (Lp.memLp b).integrable_norm_pow two_ne_zero
  have hC0 : 0 ≤ C := (abs_nonneg (w 0)).trans (hC 0)
  refine ((ha2.add hb2).const_mul (C / 2)).mono' hmeas (.of_forall fun x ↦ ?_)
  have h2ab : ‖a x‖ * ‖b x‖ ≤ (1 / 2 : ℝ) * (‖a x‖ ^ 2 + ‖b x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a x‖ - ‖b x‖)]
  calc ‖Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)‖
      = |w x| * (‖a x‖ * ‖b x‖) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, mul_assoc]
    _ ≤ C * ((1 / 2 : ℝ) * (‖a x‖ ^ 2 + ‖b x‖ ^ 2)) :=
        mul_le_mul (hC x) h2ab (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC0
    _ = C / 2 * (‖a x‖ ^ 2 + ‖b x‖ ^ 2) := by ring

private lemma norm_integral_weighted_l2_pairing_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (a b : Lp ℂ 2 (volume : Measure E)) :
    ‖∫ x : E, Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)‖ ≤ C * ‖a‖ * ‖b‖ := by
  have ha2 : Integrable (fun x : E ↦ ‖a x‖ ^ 2) volume :=
    (Lp.memLp a).integrable_norm_pow two_ne_zero
  have hb2 : Integrable (fun x : E ↦ ‖b x‖ ^ 2) volume :=
    (Lp.memLp b).integrable_norm_pow two_ne_zero
  have hC0 : 0 ≤ C := (abs_nonneg (w 0)).trans (hC 0)
  have hstep : ∀ t : ℝ, 0 < t →
      ‖∫ x : E, Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)‖ ≤
        (C / 2) * (t * ‖a‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2) := fun t ht ↦ by
    have hpt : ∀ x : E, ‖Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)‖ ≤
        (C / 2) * (t * ‖a x‖ ^ 2 + t⁻¹ * ‖b x‖ ^ 2) := fun x ↦ by
      have hsq : 0 ≤ (√t * ‖a x‖ - √(t⁻¹) * ‖b x‖) ^ 2 := sq_nonneg _
      have hrt : √t * √(t⁻¹) = 1 := by
        rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
      have h2ab : 2 * (‖a x‖ * ‖b x‖) ≤ t * ‖a x‖ ^ 2 + t⁻¹ * ‖b x‖ ^ 2 := by
        calc 2 * (‖a x‖ * ‖b x‖)
            = 2 * ((√t * ‖a x‖) * (√(t⁻¹) * ‖b x‖)) := by
              have := hrt; linear_combination -2 * ‖a x‖ * ‖b x‖ * this
          _ ≤ (√t * ‖a x‖) ^ 2 + (√(t⁻¹) * ‖b x‖) ^ 2 := by linarith
          _ = t * ‖a x‖ ^ 2 + t⁻¹ * ‖b x‖ ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (inv_nonneg.2 ht.le)]
      calc ‖Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)‖
          = |w x| * (‖a x‖ * ‖b x‖) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
              mul_assoc]
        _ ≤ C * ((1 / 2 : ℝ) * (t * ‖a x‖ ^ 2 + t⁻¹ * ‖b x‖ ^ 2)) :=
            mul_le_mul (hC x) (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC0
        _ = (C / 2) * (t * ‖a x‖ ^ 2 + t⁻¹ * ‖b x‖ ^ 2) := by ring
    calc ‖∫ x : E, Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)‖
        ≤ ∫ x : E, ‖Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : E, (C / 2) * (t * ‖a x‖ ^ 2 + t⁻¹ * ‖b x‖ ^ 2) :=
          integral_mono (integrable_weighted_l2_pairing hw hC a b).norm
            (((ha2.const_mul t).add (hb2.const_mul t⁻¹)).const_mul (C / 2)) hpt
      _ = (C / 2) * (t * (∫ x : E, ‖a x‖ ^ 2) + t⁻¹ * (∫ x : E, ‖b x‖ ^ 2)) := by
          rw [integral_const_mul, integral_add (ha2.const_mul t) (hb2.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]
      _ = (C / 2) * (t * ‖a‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2) := by
          rw [Lp.integral_norm_sq_eq_norm_sq a, Lp.integral_norm_sq_eq_norm_sq b]
  rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | ha_pos
  · have ha_zero : a = 0 := norm_eq_zero.1 ha0.symm
    have hae : (fun x : E ↦ Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)) =ᵐ[volume]
        fun _ ↦ 0 := by
      filter_upwards [ha_zero ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
      rw [show a x = 0 from hx, mul_zero, zero_mul]
    rw [integral_congr_ae hae, integral_zero, norm_zero, ← ha0, mul_zero, zero_mul]
  · rcases eq_or_lt_of_le (norm_nonneg b) with hb0 | hb_pos
    · have hb_zero : b = 0 := norm_eq_zero.1 hb0.symm
      have hae : (fun x : E ↦ Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)) =ᵐ[volume]
          fun _ ↦ 0 := by
        filter_upwards [hb_zero ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
        rw [show b x = 0 from hx, map_zero, mul_zero]
      rw [integral_congr_ae hae, integral_zero, norm_zero, ← hb0, mul_zero]
    · calc ‖∫ x : E, Complex.ofReal (w x) * a x * starRingEnd ℂ (b x)‖
          ≤ (C / 2) * ((‖b‖ / ‖a‖) * ‖a‖ ^ 2 + (‖b‖ / ‖a‖)⁻¹ * ‖b‖ ^ 2) :=
            hstep (‖b‖ / ‖a‖) (div_pos hb_pos ha_pos)
        _ = C * ‖a‖ * ‖b‖ := by field_simp [ha_pos.ne', hb_pos.ne']; ring

private lemma norm_weighted_l2_pairing_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (T₁ T₂ : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E)) (u v : H^{2}(E, ℂ)) :
    ‖(∫ x : E, Complex.ofReal (w x) * T₁ u x * starRingEnd ℂ (T₂ u x)) -
      (∫ x : E, Complex.ofReal (w x) * T₁ v x * starRingEnd ℂ (T₂ v x))‖ ≤
      C * ‖T₁‖ * ‖T₂‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hint_u := integrable_weighted_l2_pairing hw hC (T₁ u) (T₂ u)
  have hint_v := integrable_weighted_l2_pairing hw hC (T₁ v) (T₂ v)
  have hint_1 := integrable_weighted_l2_pairing hw hC (T₁ (u - v)) (T₂ u)
  have hint_2 := integrable_weighted_l2_pairing hw hC (T₁ v) (T₂ (u - v))
  have h1_ae : (T₁ (u - v) : E → ℂ) =ᵐ[volume] fun x ↦ T₁ u x - T₁ v x := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  have h2_ae : (T₂ (u - v) : E → ℂ) =ᵐ[volume] fun x ↦ T₂ u x - T₂ v x := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  have heq : (∫ x : E, Complex.ofReal (w x) * T₁ u x * starRingEnd ℂ (T₂ u x)) -
      (∫ x : E, Complex.ofReal (w x) * T₁ v x * starRingEnd ℂ (T₂ v x)) =
      (∫ x : E, Complex.ofReal (w x) * T₁ (u - v) x * starRingEnd ℂ (T₂ u x)) +
      (∫ x : E, Complex.ofReal (w x) * T₁ v x * starRingEnd ℂ (T₂ (u - v) x)) := by
    rw [← integral_sub hint_u hint_v, ← integral_add hint_1 hint_2]
    refine integral_congr_ae ?_
    filter_upwards [h1_ae, h2_ae] with x hx1 hx2
    rw [hx1, hx2, map_sub]
    ring
  rw [heq]
  have hn1 := norm_integral_weighted_l2_pairing_le hw hC (T₁ (u - v)) (T₂ u)
  have hn2 := norm_integral_weighted_l2_pairing_le hw hC (T₁ v) (T₂ (u - v))
  have hC0 : 0 ≤ C := (abs_nonneg (w 0)).trans (hC 0)
  have hop1 : ‖T₁ (u - v)‖ ≤ ‖T₁‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm _ _
  have hop2 : ‖T₂ u‖ ≤ ‖T₂‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
  have hop3 : ‖T₁ v‖ ≤ ‖T₁‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
  have hop4 : ‖T₂ (u - v)‖ ≤ ‖T₂‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm _ _
  calc ‖(∫ x : E, Complex.ofReal (w x) * T₁ (u - v) x * starRingEnd ℂ (T₂ u x)) +
          (∫ x : E, Complex.ofReal (w x) * T₁ v x * starRingEnd ℂ (T₂ (u - v) x))‖
      ≤ ‖∫ x : E, Complex.ofReal (w x) * T₁ (u - v) x * starRingEnd ℂ (T₂ u x)‖ +
          ‖∫ x : E, Complex.ofReal (w x) * T₁ v x * starRingEnd ℂ (T₂ (u - v) x)‖ :=
        norm_add_le _ _
    _ ≤ C * ‖T₁ (u - v)‖ * ‖T₂ u‖ + C * ‖T₁ v‖ * ‖T₂ (u - v)‖ := add_le_add hn1 hn2
    _ ≤ C * (‖T₁‖ * ‖u - v‖) * (‖T₂‖ * ‖u‖) +
          C * (‖T₁‖ * ‖v‖) * (‖T₂‖ * ‖u - v‖) := by gcongr
    _ = C * ‖T₁‖ * ‖T₂‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

private lemma continuous_weighted_l2_pairing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (T₁ T₂ : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    Continuous (fun u : H^{2}(E, ℂ) ↦
      ∫ x : E, Complex.ofReal (w x) * T₁ u x * starRingEnd ℂ (T₂ u x)) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := C * ‖T₁‖ * ‖T₂‖ * (2 * ‖v‖ + 1) + 1
  have hC0 : 0 ≤ C := (abs_nonneg (w 0)).trans (hC 0)
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM_pos), fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - v‖ < 1 := hu.trans_le (min_le_left _ _)
  have huM : ‖u - v‖ < ε / M := hu.trans_le (min_le_right _ _)
  have hu_le : ‖u‖ ≤ ‖v‖ + 1 := by
    calc ‖u‖ = ‖v + (u - v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + 1 := by linarith
  have hbd := norm_weighted_l2_pairing_sub_le hw hC T₁ T₂ u v
  have hbd2 : C * ‖T₁‖ * ‖T₂‖ * (‖u‖ + ‖v‖) * ‖u - v‖ ≤ M * ‖u - v‖ := by
    have hsum : ‖u‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 := by linarith
    calc C * ‖T₁‖ * ‖T₂‖ * (‖u‖ + ‖v‖) * ‖u - v‖
        ≤ C * ‖T₁‖ * ‖T₂‖ * (2 * ‖v‖ + 1) * ‖u - v‖ := by gcongr
      _ ≤ M * ‖u - v‖ := by dsimp [M]; nlinarith [norm_nonneg (u - v)]
  calc ‖(∫ x : E, Complex.ofReal (w x) * T₁ u x * starRingEnd ℂ (T₂ u x)) -
          (∫ x : E, Complex.ofReal (w x) * T₁ v x * starRingEnd ℂ (T₂ v x))‖
      ≤ M * ‖u - v‖ := hbd.trans hbd2
    _ < M * (ε / M) := mul_lt_mul_of_pos_left huM hM_pos
    _ = ε := mul_div_cancel₀ _ hM_pos.ne'

private lemma integral_weighted_l2_norm_sq_eq_re {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (T : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E)) (u : H^{2}(E, ℂ)) :
    (∫ x : E, w x * ‖T u x‖ ^ 2) =
      (∫ x : E, Complex.ofReal (w x) * T u x * starRingEnd ℂ (T u x)).re := by
  have hint := integrable_weighted_l2_pairing hw hC (T u) (T u)
  rw [← RCLike.re_eq_complex_re, ← integral_re hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change w x * ‖T u x‖ ^ 2 = (Complex.ofReal (w x) * T u x * starRingEnd ℂ (T u x)).re
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma abs_rpow_sub_rpow_le_sum' {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ p - y ^ p| ≤ p * (x + y) ^ (p - 1) * |x - y| := by
  suffices h : ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ^ p - a ^ p ≤ p * (a + c) ^ (p - 1) * (c - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_sub_comm (x ^ p) (y ^ p),
        abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hx hxy (zero_le_one.trans hp)))]
      exact h x y hx hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hyx),
        abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hy hyx (zero_le_one.trans hp))), add_comm]
      exact h y x hy hyx
  intro a c ha hac
  rcases eq_or_lt_of_le hac with rfl | hlt
  · simp
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [Real.zero_rpow (zero_lt_one.trans_le hp).ne', sub_zero, zero_add, sub_zero]
      calc c ^ p = c ^ ((p - 1) + 1) := by ring_nf
        _ = 1 * (c ^ (p - 1) * c) := by rw [Real.rpow_add_one hlt.ne', one_mul]
        _ ≤ p * (c ^ (p - 1) * c) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg (Real.rpow_nonneg hlt.le _) hlt.le)
        _ = p * c ^ (p - 1) * c := by ring
    · obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ p) hlt
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ha_pos.trans_le ht.1).ne')
        fun t ht ↦ (Real.hasDerivAt_rpow_const
          (Or.inl (ha_pos.trans_le ht.1.le).ne')).differentiableAt.differentiableWithinAt
      rw [(Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hξ.1).ne')).deriv,
        eq_div_iff (sub_pos.2 hlt).ne'] at hderiv
      rw [← hderiv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ha_pos.trans hξ.1).le (by linarith [hξ.2]) (sub_nonneg.2 hp))
        (zero_le_one.trans hp)) (sub_nonneg.2 hlt.le)

private lemma add_rpow_le_two_rpow' {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hm : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  calc (x + y) ^ p
      ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (add_nonneg hx hy) hm hp
    _ = 2 ^ p * (max x y) ^ p := Real.mul_rpow two_pos.le (le_trans hx (le_max_left _ _))
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le _)
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
        · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

private lemma abs_rpow_sub_rpow_le_split {p θ a c : ℝ} (hp : 1 ≤ p)
    (hθ0 : 0 < θ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |a ^ p - c ^ p| ≤ p * θ * 2 ^ p * (a ^ p + c ^ p) + θ ^ (-p) * |a - c| ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  rcases le_or_gt |a - c| (θ * (a + c)) with hle | hgt
  · have h1 := abs_rpow_sub_rpow_le_sum' hp ha hc
    have h2 : p * (a + c) ^ (p - 1) * |a - c| ≤ p * θ * (a + c) ^ p := by
      calc p * (a + c) ^ (p - 1) * |a - c|
          ≤ p * (a + c) ^ (p - 1) * (θ * (a + c)) := by gcongr
        _ = p * θ * ((a + c) ^ (p - 1) * (a + c)) := by ring
        _ = p * θ * (a + c) ^ p := by
            rcases eq_or_lt_of_le (add_nonneg ha hc) with hac0 | hac_pos
            · have : a + c = 0 := hac0.symm
              rw [this, mul_zero, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
            · congr 1
              rw [← Real.rpow_add_one hac_pos.ne']; ring_nf
    have h3 : p * θ * (a + c) ^ p ≤ p * θ * 2 ^ p * (a ^ p + c ^ p) := by
      calc p * θ * (a + c) ^ p
          ≤ p * θ * (2 ^ p * (a ^ p + c ^ p)) :=
            mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow' hp0 ha hc) (by positivity)
        _ = p * θ * 2 ^ p * (a ^ p + c ^ p) := by ring
    exact (h1.trans h2).trans (h3.trans (le_add_of_nonneg_right (by positivity)))
  · have hsum : a + c ≤ θ⁻¹ * |a - c| := by
      calc a + c = θ⁻¹ * (θ * (a + c)) := by field_simp [hθ0.ne']
        _ ≤ θ⁻¹ * |a - c| := mul_le_mul_of_nonneg_left hgt.le (inv_nonneg.2 hθ0.le)
    have hdiff : |a ^ p - c ^ p| ≤ (a + c) ^ p := by
      have ha_le : a ^ p ≤ (a + c) ^ p := Real.rpow_le_rpow ha (le_add_of_nonneg_right hc) hp0
      have hc_le : c ^ p ≤ (a + c) ^ p := Real.rpow_le_rpow hc (le_add_of_nonneg_left ha) hp0
      exact abs_sub_le_iff.2 ⟨by linarith [Real.rpow_nonneg hc p],
        by linarith [Real.rpow_nonneg ha p]⟩
    have hp_le : (a + c) ^ p ≤ θ ^ (-p) * |a - c| ^ p := by
      calc (a + c) ^ p
          ≤ (θ⁻¹ * |a - c|) ^ p := Real.rpow_le_rpow (add_nonneg ha hc) hsum hp0
        _ = (θ⁻¹) ^ p * |a - c| ^ p := Real.mul_rpow (inv_nonneg.2 hθ0.le) (abs_nonneg _)
        _ = θ ^ (-p) * |a - c| ^ p := by rw [Real.inv_rpow hθ0.le, Real.rpow_neg hθ0.le]
    exact (hdiff.trans hp_le).trans (le_add_of_nonneg_left (by positivity))

/-- Splitting quantitative Lipschitz estimate for weighted critical Rellich–Sobolev integrals
on `H^{2}(E, ℂ)`, parameterized by `θ > 0`. -/
theorem abs_weightedRellich_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4)
    {w : E → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {θ : ℝ} (hθ0 : 0 < θ) (u v : H^{2}(E, ℂ)) :
    |(∫ x : E, w x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^
        rellichSobolevExp (Module.finrank ℝ E) b)) -
      (∫ x : E, w x * (‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^
        rellichSobolevExp (Module.finrank ℝ E) b))| ≤
      C * (rellichSobolevExp (Module.finrank ℝ E) b * θ *
          2 ^ rellichSobolevExp (Module.finrank ℝ E) b *
          (rellichSobolevOptimalConst E b * ‖sobolevH2Laplacian u‖ ^
              rellichSobolevExp (Module.finrank ℝ E) b +
            rellichSobolevOptimalConst E b * ‖sobolevH2Laplacian v‖ ^
              rellichSobolevExp (Module.finrank ℝ E) b) +
        θ ^ (-rellichSobolevExp (Module.finrank ℝ E) b) *
          (rellichSobolevOptimalConst E b * ‖sobolevH2Laplacian (u - v)‖ ^
            rellichSobolevExp (Module.finrank ℝ E) b)) := by
  let p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hp2 : 2 ≤ p := two_le_rellichSobolevExp hn hb4
  have hp1 : 1 ≤ p := by linarith
  have hint_u := integrable_weightedRellichSobolev_of_h2 hn hb0 hb4 u
  have hint_v := integrable_weightedRellichSobolev_of_h2 hn hb0 hb4 v
  have hint_uv := integrable_weightedRellichSobolev_of_h2 hn hb0 hb4 (u - v)
  have hint_wu : Integrable (fun x : E ↦
      w x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p)) volume :=
    (hint_u.const_mul C).mono' (hw.mul hint_u.aestronglyMeasurable) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      exact mul_le_mul_of_nonneg_right (hC x) (mul_nonneg
        (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _)))
  have hint_wv : Integrable (fun x : E ↦
      w x * (‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p)) volume :=
    (hint_v.const_mul C).mono' (hw.mul hint_v.aestronglyMeasurable) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      exact mul_le_mul_of_nonneg_right (hC x) (mul_nonneg
        (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _)))
  have hC0 : 0 ≤ C := (abs_nonneg (w 0)).trans (hC 0)
  have hae_sub : (sobolevH2Value (u - v) : E → ℂ) =ᵐ[volume]
      fun x ↦ sobolevH2Value u x - sobolevH2Value v x := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  have hdom : Integrable (fun x : E ↦
      C * (p * θ * 2 ^ p *
          (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p + ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p) +
        θ ^ (-p) * (‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p))) volume :=
    (((hint_u.add hint_v).const_mul (p * θ * 2 ^ p)).add
      (hint_uv.const_mul (θ ^ (-p)))).const_mul C
  have hpt : ∀ᵐ x : E ∂volume,
      |w x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) -
        w x * (‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p)| ≤
      C * (p * θ * 2 ^ p *
          (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p + ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p) +
        θ ^ (-p) * (‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p)) := by
    filter_upwards [hae_sub] with x hx
    have hsplit := abs_rpow_sub_rpow_le_split hp1 hθ0 (norm_nonneg (sobolevH2Value u x))
      (norm_nonneg (sobolevH2Value v x))
    have hdiff_le : |‖sobolevH2Value u x‖ - ‖sobolevH2Value v x‖| ^ p ≤
        ‖sobolevH2Value (u - v) x‖ ^ p := by
      have hnrm : |‖sobolevH2Value u x‖ - ‖sobolevH2Value v x‖| ≤
          ‖sobolevH2Value (u - v) x‖ := by
        rw [hx]; exact abs_norm_sub_norm_le _ _
      exact Real.rpow_le_rpow (abs_nonneg _) hnrm (by linarith)
    calc |w x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) -
            w x * (‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p)|
        = |w x| * (‖x‖ ^ (-b) * |‖sobolevH2Value u x‖ ^ p - ‖sobolevH2Value v x‖ ^ p|) := by
          rw [← mul_sub, abs_mul, ← mul_sub, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      _ ≤ C * (‖x‖ ^ (-b) * (p * θ * 2 ^ p *
            (‖sobolevH2Value u x‖ ^ p + ‖sobolevH2Value v x‖ ^ p) +
            θ ^ (-p) * |‖sobolevH2Value u x‖ - ‖sobolevH2Value v x‖| ^ p)) :=
          mul_le_mul (hC x) (mul_le_mul_of_nonneg_left hsplit
            (Real.rpow_nonneg (norm_nonneg x) _)) (by positivity) hC0
      _ ≤ C * (‖x‖ ^ (-b) * (p * θ * 2 ^ p *
            (‖sobolevH2Value u x‖ ^ p + ‖sobolevH2Value v x‖ ^ p) +
            θ ^ (-p) * ‖sobolevH2Value (u - v) x‖ ^ p)) := by gcongr
      _ = C * (p * θ * 2 ^ p *
            (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p + ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p) +
            θ ^ (-p) * (‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p)) := by ring
  have h1 : |(∫ x : E, w x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p)) -
      (∫ x : E, w x * (‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p))| ≤
      ∫ x : E, C * (p * θ * 2 ^ p *
          (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p + ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p) +
        θ ^ (-p) * (‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p)) := by
    rw [← integral_sub hint_wu hint_wv]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono_ae (hint_wu.sub hint_wv).abs hdom hpt)
  have h2 : (∫ x : E, C * (p * θ * 2 ^ p *
        (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p + ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p) +
      θ ^ (-p) * (‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p))) =
      C * (p * θ * 2 ^ p *
          ((∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) +
            (∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p)) +
        θ ^ (-p) * (∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p)) := by
    have hi_u : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) volume := hint_u
    have hi_v : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p) volume := hint_v
    have hi_uv : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p) volume :=
      hint_uv
    have hi_left : Integrable (fun x : E ↦ p * θ * 2 ^ p *
        (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p + ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p)) volume :=
      (hi_u.add hi_v).const_mul _
    have hi_right : Integrable (fun x : E ↦
        θ ^ (-p) * (‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p)) volume :=
      hi_uv.const_mul _
    rw [integral_const_mul, integral_add hi_left hi_right, integral_const_mul,
      integral_add hi_u hi_v, integral_const_mul]
  have hbu := integral_weightedRellichSobolev_le_optimal_of_h2 hn hb0 hb4 u
  have hbv := integral_weightedRellichSobolev_le_optimal_of_h2 hn hb0 hb4 v
  have hbuv := integral_weightedRellichSobolev_le_optimal_of_h2 hn hb0 hb4 (u - v)
  refine (h1.trans_eq h2).trans ?_
  gcongr

private lemma continuous_weighted_rellich {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4)
    {w : E → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    Continuous (fun u : H^{2}(E, ℂ) ↦
      ∫ x : E, w x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^
        rellichSobolevExp (Module.finrank ℝ E) b)) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [Metric.continuousAt_iff]
  intro ε hε
  let p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  let K : ℝ := rellichSobolevOptimalConst E b
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4
  have hK_pos : 0 < K := rellichSobolevOptimalConst_pos hn hb0 hb4
  have hC0 : 0 ≤ C := (abs_nonneg (w 0)).trans (hC 0)
  let B : ℝ := 2 * K * (4 * Real.pi ^ 2 * (‖v‖ + 1)) ^ p + 1
  have hB_pos : 0 < B := by positivity
  let θ : ℝ := min 1 ((ε / 2) / ((C + 1) * (p * 2 ^ p * B)))
  have hθ_pos : 0 < θ := by
    refine lt_min one_pos (div_pos (half_pos hε) ?_)
    exact mul_pos (by linarith) (mul_pos (mul_pos hp_pos (Real.rpow_pos_of_pos two_pos _)) hB_pos)
  let M : ℝ := (C + 1) * θ ^ (-p) * K * (4 * Real.pi ^ 2) ^ p + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min 1 (((ε / 2) / M) ^ (1 / p))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (div_pos (half_pos hε) hM_pos) _)
  refine ⟨δ, hδ_pos, fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu
  have hu1 : ‖u - v‖ < 1 := hu.trans_le (min_le_left _ _)
  have hu_le : ‖u‖ ≤ ‖v‖ + 1 := by
    calc ‖u‖ = ‖v + (u - v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + 1 := by linarith
  have hlu : ‖sobolevH2Laplacian u‖ ≤ 4 * Real.pi ^ 2 * (‖v‖ + 1) :=
    (norm_sobolevH2Laplacian_le u).trans (mul_le_mul_of_nonneg_left hu_le (by positivity))
  have hlv : ‖sobolevH2Laplacian v‖ ≤ 4 * Real.pi ^ 2 * (‖v‖ + 1) :=
    (norm_sobolevH2Laplacian_le v).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hluv : ‖sobolevH2Laplacian (u - v)‖ ≤ 4 * Real.pi ^ 2 * ‖u - v‖ :=
    norm_sobolevH2Laplacian_le (u - v)
  have hbd := abs_weightedRellich_sub_le hn hb0 hb4 hw hC hθ_pos u v
  have hterm1 : C * (p * θ * 2 ^ p *
      (K * ‖sobolevH2Laplacian u‖ ^ p + K * ‖sobolevH2Laplacian v‖ ^ p)) ≤ ε / 2 := by
    have hsum : K * ‖sobolevH2Laplacian u‖ ^ p + K * ‖sobolevH2Laplacian v‖ ^ p ≤ B := by
      calc K * ‖sobolevH2Laplacian u‖ ^ p + K * ‖sobolevH2Laplacian v‖ ^ p
          ≤ K * (4 * Real.pi ^ 2 * (‖v‖ + 1)) ^ p + K * (4 * Real.pi ^ 2 * (‖v‖ + 1)) ^ p := by
            gcongr
        _ = 2 * K * (4 * Real.pi ^ 2 * (‖v‖ + 1)) ^ p := by ring
        _ ≤ B := by dsimp [B]; linarith
    have hθ_le : θ ≤ (ε / 2) / ((C + 1) * (p * 2 ^ p * B)) := min_le_right _ _
    calc C * (p * θ * 2 ^ p *
            (K * ‖sobolevH2Laplacian u‖ ^ p + K * ‖sobolevH2Laplacian v‖ ^ p))
        ≤ (C + 1) * (p * θ * 2 ^ p * B) := by gcongr; linarith
      _ = θ * ((C + 1) * (p * 2 ^ p * B)) := by ring
      _ ≤ ((ε / 2) / ((C + 1) * (p * 2 ^ p * B))) * ((C + 1) * (p * 2 ^ p * B)) := by
          gcongr
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  have hterm2 : C * (θ ^ (-p) * (K * ‖sobolevH2Laplacian (u - v)‖ ^ p)) < ε / 2 := by
    have hu_pow : ‖u - v‖ ^ p < (ε / 2) / M := by
      have hu_lt : ‖u - v‖ < ((ε / 2) / M) ^ (1 / p) := hu.trans_le (min_le_right _ _)
      calc ‖u - v‖ ^ p
          < (((ε / 2) / M) ^ (1 / p)) ^ p := Real.rpow_lt_rpow (norm_nonneg _) hu_lt hp_pos
        _ = (ε / 2) / M := by
            rw [← Real.rpow_mul (div_nonneg (half_pos hε).le hM_pos.le), one_div_mul_cancel
              hp_pos.ne', Real.rpow_one]
    calc C * (θ ^ (-p) * (K * ‖sobolevH2Laplacian (u - v)‖ ^ p))
        ≤ C * (θ ^ (-p) * (K * (4 * Real.pi ^ 2 * ‖u - v‖) ^ p)) := by gcongr
      _ = C * θ ^ (-p) * K * (4 * Real.pi ^ 2) ^ p * ‖u - v‖ ^ p := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _)]; ring
      _ ≤ M * ‖u - v‖ ^ p := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          dsimp [M]
          have hnn : 0 ≤ θ ^ (-p) * K * (4 * Real.pi ^ 2) ^ p := by positivity
          nlinarith
      _ < M * ((ε / 2) / M) := mul_lt_mul_of_pos_left hu_pow hM_pos
      _ = ε / 2 := mul_div_cancel₀ _ hM_pos.ne'
  rw [Real.dist_eq]
  calc |(∫ x : E, w x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p)) -
          (∫ x : E, w x * (‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p))|
      ≤ C * (p * θ * 2 ^ p *
            (K * ‖sobolevH2Laplacian u‖ ^ p + K * ‖sobolevH2Laplacian v‖ ^ p) +
          θ ^ (-p) * (K * ‖sobolevH2Laplacian (u - v)‖ ^ p)) := hbd
    _ = C * (p * θ * 2 ^ p *
            (K * ‖sobolevH2Laplacian u‖ ^ p + K * ‖sobolevH2Laplacian v‖ ^ p)) +
          C * (θ ^ (-p) * (K * ‖sobolevH2Laplacian (u - v)‖ ^ p)) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hterm1 hterm2
    _ = ε := add_halves ε

/-- Continuity of `virialDerivRHS N b φ` on `H^{2}(EuclideanSpace ℝ (Fin N), ℂ)` whenever
`5 ≤ N`, `0 ≤ b ≤ 4`, `φ ∈ C⁶`, `∇ φ` has compact support, and `∇ φ 0 = 0`. -/
theorem continuous_virialDerivRHS {N : ℕ} (hN : 5 ≤ N) {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    (hgrad0 : ∇ φ 0 = 0) :
    Continuous (virialDerivRHS N b φ) := by
  have hfin : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by simp [hN]
  have hΔ_cd4 : ContDiff ℝ 4 (Δ φ) := hφ.laplacian (m := 4) (by norm_num)
  have hΔ2_cd2 : ContDiff ℝ 2 (Δ (Δ φ)) := hΔ_cd4.laplacian (m := 2) (by norm_num)
  have hΔ3_c : Continuous (Δ (Δ (Δ φ))) := (hΔ2_cd2.laplacian (m := 0) (by norm_num)).continuous
  have hgrad_c : Continuous (∇ φ) := by
    have heq : ∇ φ = fun x ↦ (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ φ x) := rfl
    rw [heq]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      ((hφ.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  obtain ⟨C, R, hC0, hR0, hΔ_b, _, hΔ2_b, hΔ3_b, hf2_b, hf2Δ_b, hrad_b, _⟩ :=
    exists_compactSupport_gradient_bounds hφ hsupp hgrad0
  have ht1 : Continuous (fun u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) ↦
      ∑ j : Fin N, ∑ k : Fin N, ∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          sobolevH2Partial (EuclideanSpace.single j 1) u x *
          starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) u x)) := by
    refine continuous_finset_sum Finset.univ fun j _ ↦
      continuous_finset_sum Finset.univ fun k _ ↦ ?_
    have hc : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) :=
      ((((hΔ_cd4.of_le (by norm_num)).fderiv_right (m := 1) le_rfl).continuous_fderiv
        one_ne_zero |>.clm_apply continuous_const).clm_apply continuous_const)
    exact continuous_weighted_l2_pairing hc.aestronglyMeasurable (hf2Δ_b j k)
      (sobolevH2Partial (EuclideanSpace.single j 1))
      (sobolevH2Partial (EuclideanSpace.single k 1))
  have ht2 : Continuous (fun u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) ↦
      ∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value u x‖ ^ 2) := by
    have heq : (fun u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) ↦
        ∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value u x‖ ^ 2) =
        fun u ↦ (∫ x, Complex.ofReal (Δ (Δ (Δ φ)) x) * sobolevH2Value u x *
          starRingEnd ℂ (sobolevH2Value u x)).re := funext fun u ↦
      integral_weighted_l2_norm_sq_eq_re hΔ3_c.aestronglyMeasurable hΔ3_b sobolevH2Value u
    rw [heq]
    exact Complex.continuous_re.comp (continuous_weighted_l2_pairing hΔ3_c.aestronglyMeasurable
      hΔ3_b sobolevH2Value sobolevH2Value)
  have ht3 : Continuous (fun u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) ↦
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) u x *
          starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) u x)) := by
    refine continuous_finset_sum Finset.univ fun i _ ↦
      continuous_finset_sum Finset.univ fun j _ ↦
        continuous_finset_sum Finset.univ fun k _ ↦ ?_
    have hc : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) :=
      ((((hφ.of_le (by norm_num)).fderiv_right (m := 1) le_rfl).continuous_fderiv
        one_ne_zero |>.clm_apply continuous_const).clm_apply continuous_const)
    exact continuous_weighted_l2_pairing hc.aestronglyMeasurable (hf2_b j k)
      (sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
      (sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
  have ht4 : Continuous (fun u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) ↦
      ∫ x, Δ (Δ φ) x * ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2) := by
    have hsum : ∀ u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ),
        (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
            ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2) =
          ∑ j : Fin N, ∫ x, Δ (Δ φ) x *
            ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2 := fun u ↦ by
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum Finset.univ fun j _ ↦ by
        have hi := (integrable_weighted_l2_pairing hΔ2_cd2.continuous.aestronglyMeasurable hΔ2_b
          (sobolevH2Partial (EuclideanSpace.single j 1) u)
          (sobolevH2Partial (EuclideanSpace.single j 1) u)).re
        refine hi.congr (.of_forall fun x ↦ ?_)
        change (Complex.ofReal (Δ (Δ φ) x) * _ * starRingEnd ℂ _).re =
          Δ (Δ φ) x * ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.ofReal_re]]
    simp_rw [hsum]
    refine continuous_finset_sum Finset.univ fun j _ ↦ ?_
    have heq : (fun u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) ↦
        ∫ x, Δ (Δ φ) x * ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2) =
        fun u ↦ (∫ x, Complex.ofReal (Δ (Δ φ) x) *
          sobolevH2Partial (EuclideanSpace.single j 1) u x *
          starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single j 1) u x)).re := funext fun u ↦
      integral_weighted_l2_norm_sq_eq_re hΔ2_cd2.continuous.aestronglyMeasurable hΔ2_b
        (sobolevH2Partial (EuclideanSpace.single j 1)) u
    rw [heq]
    exact Complex.continuous_re.comp (continuous_weighted_l2_pairing
      hΔ2_cd2.continuous.aestronglyMeasurable hΔ2_b
      (sobolevH2Partial (EuclideanSpace.single j 1))
      (sobolevH2Partial (EuclideanSpace.single j 1)))
  have hfin_eq : rellichSobolevExp (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b =
      rellichSobolevExp N b := by simp
  have ht5 : Continuous (fun u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) ↦
      ∫ x, Δ φ x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b)) := by
    simpa only [hfin_eq] using continuous_weighted_rellich hfin hb0 hb4
      hΔ_cd4.continuous.aestronglyMeasurable hΔ_b
  have hrad_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) volume :=
    ((hgrad_c.inner continuous_id).measurable.div
      (continuous_norm.pow 2).measurable).aestronglyMeasurable
  have ht6 : Continuous (fun u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) ↦
      ∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) *
        (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b)) := by
    simpa only [hfin_eq] using continuous_weighted_rellich hfin hb0 hb4 hrad_meas hrad_b
  have heq_rhs : virialDerivRHS N b φ = fun u ↦
      -4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            sobolevH2Partial (EuclideanSpace.single j 1) u x *
            starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) u x)).re +
      (∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value u x‖ ^ 2) +
      8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) u x *
            starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) u x)).re -
      2 * (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
          ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2) -
      ((8 - 2 * b) / ((N : ℝ) - b)) *
        (∫ x, Δ φ x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b)) -
      ((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) *
        (∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) *
          (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b)) :=
    funext (virialDerivRHS_def N b φ)
  rw [heq_rhs]
  exact (((((continuous_const.mul (Complex.continuous_re.comp ht1)).add ht2).add
    (continuous_const.mul (Complex.continuous_re.comp ht3))).sub
    (continuous_const.mul ht4)).sub (continuous_const.mul ht5)).sub
    (continuous_const.mul ht6)

/-- Local Lipschitz bound on bounded `H^{2}` balls for the four quadratic derivative terms of
`virialDerivRHS` and `virialDerivRHSReg`. -/
theorem abs_virialQuadDerivRHS_sub_le {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ)) (hgrad0 : ∇ φ 0 = 0)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ Lq : ℝ, 0 < Lq ∧ ∀ w₁ w₂ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ),
      ‖w₁‖ ≤ M → ‖w₂‖ ≤ M →
      |(-4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
            Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)) *
              sobolevH2Partial (EuclideanSpace.single j 1) w₁ x *
              starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) w₁ x)).re +
          (∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value w₁ x‖ ^ 2) +
          8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
            Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)) *
              sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) w₁ x *
              starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) w₁ x)).re -
          2 * (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
              ‖sobolevH2Partial (EuclideanSpace.single j 1) w₁ x‖ ^ 2)) -
        (-4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
            Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)) *
              sobolevH2Partial (EuclideanSpace.single j 1) w₂ x *
              starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) w₂ x)).re +
          (∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value w₂ x‖ ^ 2) +
          8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
            Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)) *
              sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) w₂ x *
              starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) w₂ x)).re -
          2 * (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
              ‖sobolevH2Partial (EuclideanSpace.single j 1) w₂ x‖ ^ 2))| ≤ Lq * ‖w₁ - w₂‖ := by
  have hΔ_cd4 : ContDiff ℝ 4 (Δ φ) := hφ.laplacian (m := 4) (by norm_num)
  have hΔ2_cd2 : ContDiff ℝ 2 (Δ (Δ φ)) := hΔ_cd4.laplacian (m := 2) (by norm_num)
  have hΔ3_c : Continuous (Δ (Δ (Δ φ))) := (hΔ2_cd2.laplacian (m := 0) (by norm_num)).continuous
  obtain ⟨C, _, hC0, _, _, _, hΔ2_b, hΔ3_b, hf2_b, hf2Δ_b, _, _⟩ :=
    exists_compactSupport_gradient_bounds hφ hsupp hgrad0
  let S₁ : ℝ := ∑ j : Fin N, ∑ k : Fin N,
    C * ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single j 1)‖ *
      ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single k 1)‖ * (2 * M)
  let S₂ : ℝ := C * ‖sobolevH2Value (E := EuclideanSpace ℝ (Fin N))‖ *
    ‖sobolevH2Value (E := EuclideanSpace ℝ (Fin N))‖ * (2 * M)
  let S₃ : ℝ := ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    C * ‖sobolevH2SecondPartial (E := EuclideanSpace ℝ (Fin N))
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)‖ *
      ‖sobolevH2SecondPartial (E := EuclideanSpace ℝ (Fin N))
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ * (2 * M)
  let S₄ : ℝ := ∑ j : Fin N,
    C * ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single j 1)‖ *
      ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single j 1)‖ * (2 * M)
  refine ⟨4 * S₁ + S₂ + 8 * S₃ + 2 * S₄ + 1, by positivity, fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  have hm : ‖w₁‖ + ‖w₂‖ ≤ 2 * M := by linarith
  have hd1 : |∑ j : Fin N, ∑ k : Fin N, (∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          sobolevH2Partial (EuclideanSpace.single j 1) w₁ x *
          starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) w₁ x)).re -
      ∑ j : Fin N, ∑ k : Fin N, (∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          sobolevH2Partial (EuclideanSpace.single j 1) w₂ x *
          starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) w₂ x)).re| ≤
      S₁ * ‖w₁ - w₂‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hc : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) :=
      ((((hΔ_cd4.of_le (by norm_num)).fderiv_right (m := 1) le_rfl).continuous_fderiv
        one_ne_zero |>.clm_apply continuous_const).clm_apply continuous_const)
    have hb := norm_weighted_l2_pairing_sub_le hc.aestronglyMeasurable (hf2Δ_b j k)
      (sobolevH2Partial (EuclideanSpace.single j 1))
      (sobolevH2Partial (EuclideanSpace.single k 1)) w₁ w₂
    calc |(_ : ℂ).re - (_ : ℂ).re|
        ≤ ‖(∫ x, Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)) * sobolevH2Partial (EuclideanSpace.single j 1) w₁ x *
              starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) w₁ x)) -
            (∫ x, Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)) * sobolevH2Partial (EuclideanSpace.single j 1) w₂ x *
              starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) w₂ x))‖ := by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (_ - _)
      _ ≤ C * ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single j 1)‖ *
            ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single k 1)‖ *
            (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := hb
      _ ≤ C * ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single j 1)‖ *
            ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single k 1)‖ *
            (2 * M) * ‖w₁ - w₂‖ := by gcongr
  have hd2 : |(∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value w₁ x‖ ^ 2) -
      (∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value w₂ x‖ ^ 2)| ≤ S₂ * ‖w₁ - w₂‖ := by
    rw [integral_weighted_l2_norm_sq_eq_re hΔ3_c.aestronglyMeasurable hΔ3_b sobolevH2Value w₁,
      integral_weighted_l2_norm_sq_eq_re hΔ3_c.aestronglyMeasurable hΔ3_b sobolevH2Value w₂]
    have hb := norm_weighted_l2_pairing_sub_le hΔ3_c.aestronglyMeasurable hΔ3_b
      sobolevH2Value sobolevH2Value w₁ w₂
    calc |(_ : ℂ).re - (_ : ℂ).re|
        ≤ ‖(∫ x, Complex.ofReal (Δ (Δ (Δ φ)) x) * sobolevH2Value w₁ x *
              starRingEnd ℂ (sobolevH2Value w₁ x)) -
            (∫ x, Complex.ofReal (Δ (Δ (Δ φ)) x) * sobolevH2Value w₂ x *
              starRingEnd ℂ (sobolevH2Value w₂ x))‖ := by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (_ - _)
      _ ≤ C * ‖sobolevH2Value (E := EuclideanSpace ℝ (Fin N))‖ *
            ‖sobolevH2Value (E := EuclideanSpace ℝ (Fin N))‖ * (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := hb
      _ ≤ S₂ * ‖w₁ - w₂‖ := by dsimp [S₂]; gcongr
  have hd3 : |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) w₁ x *
          starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) w₁ x)).re -
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) w₂ x *
          starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) w₂ x)).re| ≤ S₃ * ‖w₁ - w₂‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hc : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) :=
      ((((hφ.of_le (by norm_num)).fderiv_right (m := 1) le_rfl).continuous_fderiv
        one_ne_zero |>.clm_apply continuous_const).clm_apply continuous_const)
    have hb := norm_weighted_l2_pairing_sub_le hc.aestronglyMeasurable (hf2_b j k)
      (sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
      (sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) w₁ w₂
    calc |(_ : ℂ).re - (_ : ℂ).re|
        ≤ ‖(∫ x, Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)) *
              sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) w₁ x *
              starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) w₁ x)) -
            (∫ x, Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)) *
              sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) w₂ x *
              starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) w₂ x))‖ := by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (_ - _)
      _ ≤ C * ‖sobolevH2SecondPartial (E := EuclideanSpace ℝ (Fin N))
              (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)‖ *
            ‖sobolevH2SecondPartial (E := EuclideanSpace ℝ (Fin N))
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ *
            (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := hb
      _ ≤ _ := by gcongr
  have hd4 : |(∫ x, Δ (Δ φ) x * ∑ j : Fin N,
        ‖sobolevH2Partial (EuclideanSpace.single j 1) w₁ x‖ ^ 2) -
      (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
        ‖sobolevH2Partial (EuclideanSpace.single j 1) w₂ x‖ ^ 2)| ≤ S₄ * ‖w₁ - w₂‖ := by
    have hsplit : ∀ w : H^{2}(EuclideanSpace ℝ (Fin N), ℂ),
        (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
            ‖sobolevH2Partial (EuclideanSpace.single j 1) w x‖ ^ 2) =
          ∑ j : Fin N, (∫ x, Complex.ofReal (Δ (Δ φ) x) *
            sobolevH2Partial (EuclideanSpace.single j 1) w x *
            starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single j 1) w x)).re := fun w ↦ by
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum Finset.univ fun j _ ↦ by
        have hi := (integrable_weighted_l2_pairing hΔ2_cd2.continuous.aestronglyMeasurable hΔ2_b
          (sobolevH2Partial (EuclideanSpace.single j 1) w)
          (sobolevH2Partial (EuclideanSpace.single j 1) w)).re
        refine hi.congr (.of_forall fun x ↦ ?_)
        change (Complex.ofReal (Δ (Δ φ) x) * _ * starRingEnd ℂ _).re =
          Δ (Δ φ) x * ‖sobolevH2Partial (EuclideanSpace.single j 1) w x‖ ^ 2
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.ofReal_re]]
      refine Finset.sum_congr rfl fun j _ ↦
        integral_weighted_l2_norm_sq_eq_re hΔ2_cd2.continuous.aestronglyMeasurable hΔ2_b
          (sobolevH2Partial (EuclideanSpace.single j 1)) w
    rw [hsplit w₁, hsplit w₂, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hb := norm_weighted_l2_pairing_sub_le hΔ2_cd2.continuous.aestronglyMeasurable hΔ2_b
      (sobolevH2Partial (EuclideanSpace.single j 1))
      (sobolevH2Partial (EuclideanSpace.single j 1)) w₁ w₂
    calc |(_ : ℂ).re - (_ : ℂ).re|
        ≤ ‖(∫ x, Complex.ofReal (Δ (Δ φ) x) *
              sobolevH2Partial (EuclideanSpace.single j 1) w₁ x *
              starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single j 1) w₁ x)) -
            (∫ x, Complex.ofReal (Δ (Δ φ) x) *
              sobolevH2Partial (EuclideanSpace.single j 1) w₂ x *
              starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single j 1) w₂ x))‖ := by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (_ - _)
      _ ≤ C * ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single j 1)‖ *
            ‖sobolevH2Partial (E := EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single j 1)‖ *
            (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := hb
      _ ≤ _ := by gcongr
  simp only [Complex.re_sum]
  let A₁ : ℝ := ∑ j : Fin N, ∑ k : Fin N, (∫ x,
    Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)) *
      sobolevH2Partial (EuclideanSpace.single j 1) w₁ x *
      starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) w₁ x)).re
  let A₂ : ℝ := ∑ j : Fin N, ∑ k : Fin N, (∫ x,
    Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)) *
      sobolevH2Partial (EuclideanSpace.single j 1) w₂ x *
      starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) w₂ x)).re
  let B₁ : ℝ := ∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value w₁ x‖ ^ 2
  let B₂ : ℝ := ∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value w₂ x‖ ^ 2
  let C₁ : ℝ := ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (∫ x,
    Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)) *
      sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) w₁ x *
      starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) w₁ x)).re
  let C₂ : ℝ := ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (∫ x,
    Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)) *
      sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) w₂ x *
      starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) w₂ x)).re
  let D₁ : ℝ := ∫ x, Δ (Δ φ) x * ∑ j : Fin N,
    ‖sobolevH2Partial (EuclideanSpace.single j 1) w₁ x‖ ^ 2
  let D₂ : ℝ := ∫ x, Δ (Δ φ) x * ∑ j : Fin N,
    ‖sobolevH2Partial (EuclideanSpace.single j 1) w₂ x‖ ^ 2
  have hd1' : |A₁ - A₂| ≤ S₁ * ‖w₁ - w₂‖ := hd1
  have hd2' : |B₁ - B₂| ≤ S₂ * ‖w₁ - w₂‖ := hd2
  have hd3' : |C₁ - C₂| ≤ S₃ * ‖w₁ - w₂‖ := hd3
  have hd4' : |D₁ - D₂| ≤ S₄ * ‖w₁ - w₂‖ := hd4
  have h4abs : |(-4 * A₁ + B₁ + 8 * C₁ - 2 * D₁) - (-4 * A₂ + B₂ + 8 * C₂ - 2 * D₂)| ≤
      4 * |A₁ - A₂| + |B₁ - B₂| + 8 * |C₁ - C₂| + 2 * |D₁ - D₂| := by
    have hid : (-4 * A₁ + B₁ + 8 * C₁ - 2 * D₁) - (-4 * A₂ + B₂ + 8 * C₂ - 2 * D₂) =
        (-4) * (A₁ - A₂) + (B₁ - B₂) + 8 * (C₁ - C₂) + (-2) * (D₁ - D₂) := by ring
    rw [hid]
    have h_tri : |(-4) * (A₁ - A₂) + (B₁ - B₂) + 8 * (C₁ - C₂) + (-2) * (D₁ - D₂)| ≤
        |(-4) * (A₁ - A₂)| + |B₁ - B₂| + |8 * (C₁ - C₂)| + |(-2) * (D₁ - D₂)| := by
      have t1 := abs_add_le ((-4) * (A₁ - A₂) + (B₁ - B₂) + 8 * (C₁ - C₂)) ((-2) * (D₁ - D₂))
      have t2 := abs_add_le ((-4) * (A₁ - A₂) + (B₁ - B₂)) (8 * (C₁ - C₂))
      have t3 := abs_add_le ((-4) * (A₁ - A₂)) (B₁ - B₂)
      linarith
    calc |(-4) * (A₁ - A₂) + (B₁ - B₂) + 8 * (C₁ - C₂) + (-2) * (D₁ - D₂)|
        ≤ |(-4) * (A₁ - A₂)| + |B₁ - B₂| + |8 * (C₁ - C₂)| + |(-2) * (D₁ - D₂)| := h_tri
      _ = 4 * |A₁ - A₂| + |B₁ - B₂| + 8 * |C₁ - C₂| + 2 * |D₁ - D₂| := by
          simp only [abs_mul]; norm_num
  change |(-4 * A₁ + B₁ + 8 * C₁ - 2 * D₁) - (-4 * A₂ + B₂ + 8 * C₂ - 2 * D₂)| ≤ _
  calc |(-4 * A₁ + B₁ + 8 * C₁ - 2 * D₁) - (-4 * A₂ + B₂ + 8 * C₂ - 2 * D₂)|
      ≤ 4 * |A₁ - A₂| + |B₁ - B₂| + 8 * |C₁ - C₂| + 2 * |D₁ - D₂| := h4abs
    _ ≤ 4 * (S₁ * ‖w₁ - w₂‖) + S₂ * ‖w₁ - w₂‖ + 8 * (S₃ * ‖w₁ - w₂‖) + 2 * (S₄ * ‖w₁ - w₂‖) := by
        gcongr
    _ ≤ (4 * S₁ + S₂ + 8 * S₃ + 2 * S₄ + 1) * ‖w₁ - w₂‖ := by
        nlinarith [norm_nonneg (w₁ - w₂)]

end VirialContinuity

end BiharmonicSchrodinger
