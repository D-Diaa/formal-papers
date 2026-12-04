/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BanachRadonNikodym.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion

import PaperLib.Analysis.Normed.BanachRadonNikodym.TensorDenting
import PaperLib.Analysis.Convex.Straszewicz
import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Structural Inheritance of the Radon–Nikodym Property and Compact Strongly Exposed Hulls

This module develops structural inheritance of the Radon–Nikodym property
(`PaperLib.BanachRadonNikodym.HasRadonNikodymProperty`) and finite-dimensional strongly exposed
closed-convex-hull generation, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Product, closed-subspace, and finite-dimensional inheritance**:
   * `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty.prod`: finite products preserve RNP.
   * `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty.of_closed_submodule` and
     `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty.of_linearIsometry_closedRange`: closed
     subspaces (and linear isometries with closed range) inherit RNP.
   * `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty.of_finiteDimensional`: every
     finite-dimensional real normed space has RNP.
   * `PaperLib.BanachRadonNikodym.lp.not_hasRadonNikodymProperty_infty_nat`: `ℓ∞(ℕ, ℝ)` fails RNP
     because `C₀(ℕ, ℝ)` embeds into it isometrically with closed range.
2. **Completed projective tensor products and compact strongly exposed hulls**:
   * `PaperLib.CompletedProjectiveTensor.hasRadonNikodymProperty_of_finiteDimensional`:
     finite-dimensional completed projective tensor products over `ℝ` have RNP.
   * `PaperLib.BanachRadonNikodym.Convex.closure_convexHull_stronglyExposedPoints_eq_of_isCompact`:
     every compact convex set in a finite-dimensional real normed space is the closed convex hull of
     its strongly exposed points (via Straszewicz's theorem).
   * `PaperLib.BanachRadonNikodym.ZeroAtInftyContinuousMap.` +
     `closure_convexHull_stronglyExposedPoints_closedBall_ne` and
     `PaperLib.BanachRadonNikodym.Set.closure_convexHull_stronglyExposedPoints_Ici_ne`: sharpness
     counterexamples showing necessity of RNP (the unit ball of `C₀(ℕ, ℝ)`) and boundedness
     (`[0, ∞) ⊆ ℝ`).

## Main results

* `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty.prod`
* `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty.of_closed_submodule`,
  `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty.of_linearIsometry_closedRange`
* `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty.of_finiteDimensional`
* `PaperLib.BanachRadonNikodym.lp.not_hasRadonNikodymProperty_infty_nat`
* `PaperLib.CompletedProjectiveTensor.hasRadonNikodymProperty_of_finiteDimensional`
* `PaperLib.BanachRadonNikodym.Convex.closure_convexHull_stronglyExposedPoints_eq_of_isCompact`
* `PaperLib.BanachRadonNikodym.ZeroAtInftyContinuousMap.`
  (`closure_convexHull_stronglyExposedPoints_closedBall_ne`),
  `PaperLib.BanachRadonNikodym.Set.closure_convexHull_stronglyExposedPoints_Ici_ne`

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Math. Surveys Monogr. 15, AMS, 1977,
  `doi:10.1090/surv/015`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., GTM 233, Springer, 2016,
  `doi:10.1007/978-3-319-31557-7`, `ISBN 3-319-31557-9`.
* C. Stegall, *The Radon–Nikodym property in conjugate Banach spaces*, Trans. Amer. Math. Soc. 206
  (1975), `doi:10.1090/s0002-9947-1975-0374381-1`.
* C. Stegall, *The duality between Asplund spaces and spaces with the Radon–Nikodym property*,
  Israel J. Math. 29 (1978), no. 4, 408–412, `doi:10.1007/bf02761178`.
* R. R. Phelps, *Dentability and extreme points in Banach spaces*, J. Funct. Anal. 17 (1974),
  no. 1, 78–90, `doi:10.1016/0022-1236(74)90005-6`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal ZeroAtInfty

namespace PaperLib.BanachRadonNikodym

/-! ### Section 1: Products, Closed Subspaces, Finite Dimensions, and `ℓ∞` -/

/-- Finite products of real Banach spaces with the Radon–Nikodym property have the Radon–Nikodym
property. -/
theorem HasRadonNikodymProperty.prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hE : HasRadonNikodymProperty E) (hF : HasRadonNikodymProperty F) :
    HasRadonNikodymProperty (E × F) := by
  intro Ω _ μ _ G hca hbv hac
  let p₁ : E × F →L[ℝ] E := ContinuousLinearMap.fst ℝ E F
  let p₂ : E × F →L[ℝ] F := ContinuousLinearMap.snd ℝ E F
  obtain ⟨f₁, hf₁, hrep₁⟩ := hE Ω μ (fun s ↦ p₁ (G s))
    (hca.comp_continuousLinearMap p₁) (hbv.comp_continuousLinearMap p₁)
    fun s hs hμs ↦ by simp [hac s hs hμs]
  obtain ⟨f₂, hf₂, hrep₂⟩ := hF Ω μ (fun s ↦ p₂ (G s))
    (hca.comp_continuousLinearMap p₂) (hbv.comp_continuousLinearMap p₂)
    fun s hs hμs ↦ by simp [hac s hs hμs]
  let f : Ω → E × F := fun ω ↦ (f₁ ω, f₂ ω)
  have hf : Integrable f μ := by
    have h1 := (ContinuousLinearMap.inl ℝ E F).integrable_comp hf₁
    have h2 := (ContinuousLinearMap.inr ℝ E F).integrable_comp hf₂
    have heq : (fun ω ↦ (ContinuousLinearMap.inl ℝ E F (f₁ ω)) +
        (ContinuousLinearMap.inr ℝ E F (f₂ ω))) = f := by
      ext ω <;> simp [f]
    exact heq ▸ h1.add h2
  refine ⟨f, hf, fun s hs ↦ ?_⟩
  ext
  · have hcomm := p₁.integral_comp_comm (hf.integrableOn (s := s))
    change p₁ (G s) = p₁ (∫ ω in s, f ω ∂μ)
    rw [← hcomm]
    exact hrep₁ s hs
  · have hcomm := p₂.integral_comp_comm (hf.integrableOn (s := s))
    change p₂ (G s) = p₂ (∫ ω in s, f ω ∂μ)
    rw [← hcomm]
    exact hrep₂ s hs

/-- Closed subspaces inherit the Radon–Nikodym property. -/
theorem HasRadonNikodymProperty.of_closed_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hE : HasRadonNikodymProperty E) (M : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) :
    @HasRadonNikodymProperty M _ _ hM.completeSpace_coe := by
  have : IsClosed (M : Set E) := hM
  intro Ω _ μ _ G hca hbv hac
  let ι : M →L[ℝ] E := M.subtypeL
  obtain ⟨f, hfint, hfrep⟩ := hE Ω μ (fun s ↦ ι (G s))
    (hca.comp_continuousLinearMap ι) (hbv.comp_continuousLinearMap ι)
    fun s hs hμs ↦ by simp [hac s hs hμs]
  let f' : Ω → E := hfint.aestronglyMeasurable.mk f
  have hf_eq : f =ᵐ[μ] f' := hfint.aestronglyMeasurable.ae_eq_mk
  have hf'int : Integrable f' μ := hfint.congr hf_eq
  have hsep := hfint.aestronglyMeasurable.stronglyMeasurable_mk.isSeparable_range
  obtain ⟨D, hD_cnt, hD_dense⟩ := hsep
  let q : E →L[ℝ] E ⧸ M := M.mkQ.mkContinuous 1 fun x ↦ by
    simpa [one_mul] using Submodule.Quotient.norm_mk_le M x
  have hq_norm : ‖q‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hsep_dual : ∀ d ∈ D, d ∉ M → ∃ φ : StrongDual ℝ E,
      ‖φ‖ ≤ 1 ∧ (∀ y ∈ M, φ y = 0) ∧ φ d = ‖q d‖ := fun d _ hdM ↦ by
    have hqd_ne : q d ≠ 0 := fun h0 ↦ hdM ((Submodule.Quotient.mk_eq_zero M).mp h0)
    obtain ⟨ψ, hψ_norm, hψ_d⟩ := exists_dual_vector ℝ (q d) (norm_ne_zero_iff.mpr hqd_ne)
    refine ⟨ψ.comp q, ?_, fun y hy ↦ ?_, ?_⟩
    · calc ‖ψ.comp q‖ ≤ ‖ψ‖ * ‖q‖ := ψ.opNorm_comp_le q
        _ ≤ 1 * 1 := by gcongr; exact hψ_norm.le
        _ = 1 := one_mul 1
    · change ψ (M.mkQ y) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hy, map_zero]
    · exact hψ_d
  have hae_mem : ∀ᵐ ω ∂μ, f' ω ∈ M := by
    have hD_ae : ∀ d : E, ∀ᵐ ω ∂μ, d ∈ D → d ∉ M → ∃ φ : StrongDual ℝ E,
        ‖φ‖ ≤ 1 ∧ (∀ y ∈ M, φ y = 0) ∧ φ d = ‖q d‖ ∧ φ (f' ω) = 0 := fun d ↦ by
      by_cases hd : d ∈ D ∧ d ∉ M
      · obtain ⟨φ, hφ_norm, hφ_M, hφ_d⟩ := hsep_dual d hd.1 hd.2
        have hzero : ∀ᵐ ω ∂μ, φ (f' ω) = 0 := by
          refine (φ.integrable_comp hf'int).ae_eq_of_forall_setIntegral_eq _ 0
            (integrable_zero _ _ _) fun s hs _ ↦ ?_
          simp only [Pi.zero_apply, integral_zero]
          rw [φ.integral_comp_comm (hf'int.integrableOn (s := s))]
          have heq_int : ∫ ω in s, f' ω ∂μ = ∫ ω in s, f ω ∂μ :=
            setIntegral_congr_ae hs (hf_eq.symm.mono fun ω hω _ ↦ hω)
          rw [heq_int, ← hfrep s hs]
          exact hφ_M _ (G s).2
        filter_upwards [hzero] with ω hω _ _ using ⟨φ, hφ_norm, hφ_M, hφ_d, hω⟩
      · refine Eventually.of_forall fun _ hd1 hd2 ↦ False.elim (hd ⟨hd1, hd2⟩)
    have h_all : ∀ᵐ ω ∂μ, ∀ d ∈ D, d ∉ M → ∃ φ : StrongDual ℝ E,
        ‖φ‖ ≤ 1 ∧ (∀ y ∈ M, φ y = 0) ∧ φ d = ‖q d‖ ∧ φ (f' ω) = 0 :=
      (ae_ball_iff hD_cnt).mpr fun d hdD ↦ (hD_ae d).mono fun ω hω ↦ hω hdD
    filter_upwards [h_all] with ω hω
    by_contra hnot
    have hq_pos : 0 < ‖q (f' ω)‖ := norm_pos_iff.mpr fun h0 ↦
      hnot ((Submodule.Quotient.mk_eq_zero M).mp h0)
    have hcl : f' ω ∈ closure D := hD_dense (Set.mem_range_self ω)
    obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp hcl (‖q (f' ω)‖ / 3) (by positivity)
    rw [dist_eq_norm] at hdist
    have hqd_lb : (2 / 3 : ℝ) * ‖q (f' ω)‖ < ‖q d‖ := by
      have hdiff : ‖q (f' ω)‖ - ‖q d‖ ≤ ‖q (f' ω - d)‖ := by
        rw [map_sub]
        exact norm_sub_norm_le _ _
      have hqdiff : ‖q (f' ω - d)‖ ≤ ‖f' ω - d‖ := by
        calc ‖q (f' ω - d)‖ ≤ ‖q‖ * ‖f' ω - d‖ := q.le_opNorm _
          _ ≤ 1 * ‖f' ω - d‖ := mul_le_mul_of_nonneg_right hq_norm (norm_nonneg _)
          _ = ‖f' ω - d‖ := one_mul _
      linarith
    have hdM : d ∉ M := fun hd_in ↦ by
      have h0 : q d = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hd_in
      rw [h0, norm_zero] at hqd_lb
      linarith
    obtain ⟨φ, hφ_norm, _, hφ_d, hφ_f⟩ := hω d hdD hdM
    have hdiff_phi : |φ d - φ (f' ω)| ≤ ‖d - f' ω‖ := by
      rw [← map_sub, ← Real.norm_eq_abs]
      calc ‖φ (d - f' ω)‖ ≤ ‖φ‖ * ‖d - f' ω‖ := φ.le_opNorm _
        _ ≤ 1 * ‖d - f' ω‖ := mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg _)
        _ = ‖d - f' ω‖ := one_mul _
    rw [hφ_f, sub_zero, hφ_d, abs_of_nonneg (norm_nonneg _), norm_sub_rev] at hdiff_phi
    linarith
  have hae_f : ∀ᵐ ω ∂μ, f ω ∈ M := by
    filter_upwards [hf_eq, hae_mem] with ω hω1 hω2
    rwa [hω1]
  classical
  let g : Ω → M := fun ω ↦ if h : f ω ∈ M then ⟨f ω, h⟩ else 0
  have hg_coe : (fun ω ↦ ι (g ω)) =ᵐ[μ] f := by
    filter_upwards [hae_f] with ω hω
    simp [g, hω, ι]
  have hg_aestr : AEStronglyMeasurable g μ := by
    have hae_ι : AEStronglyMeasurable (fun ω ↦ ι (g ω)) μ :=
      hfint.aestronglyMeasurable.congr hg_coe.symm
    have hisom : Isometry ι := AddMonoidHomClass.isometry_of_norm ι fun _ ↦ rfl
    exact hisom.isEmbedding.aestronglyMeasurable_comp_iff.mp hae_ι
  have hg_int : Integrable g μ := by
    refine ⟨hg_aestr, ?_⟩
    have hnorm : (fun ω ↦ ‖f ω‖) =ᵐ[μ] (fun ω ↦ ‖g ω‖) :=
      hg_coe.symm.mono fun ω hω ↦ by
        change ‖f ω‖ = ‖ι (g ω)‖
        rw [hω]
    exact hfint.hasFiniteIntegral.congr' hnorm
  refine ⟨g, hg_int, fun s hs ↦ ?_⟩
  apply M.subtype_injective
  change ι (G s) = ι (∫ ω in s, g ω ∂μ)
  rw [← ι.integral_comp_comm (hg_int.integrableOn (s := s)), hfrep s hs]
  exact setIntegral_congr_ae hs (hg_coe.symm.mono fun ω hω _ ↦ hω)

/-- Linear isometries with closed range reflect the Radon–Nikodym property. -/
theorem HasRadonNikodymProperty.of_linearIsometry_closedRange {M E : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : M →ₗᵢ[ℝ] E) (hclosed : IsClosed (Set.range T))
    (hE : HasRadonNikodymProperty E) :
    HasRadonNikodymProperty M := by
  let W : Submodule ℝ E := LinearMap.range T.toLinearMap
  have hW_closed : IsClosed (W : Set E) := by
    change IsClosed (Set.range T)
    exact hclosed
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hW : HasRadonNikodymProperty W := hE.of_closed_submodule W hW_closed
  let e : M ≃ₗᵢ[ℝ] W :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := T.toLinearMap.rangeRestrict
        norm_map' := fun x ↦ T.norm_map x }
      fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  exact (LinearIsometryEquiv.hasRadonNikodymProperty_iff e).mpr hW

private noncomputable def finSuccProdEquiv (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃L[ℝ] ℝ × (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (v 0, Fin.tail v)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun v ↦ Fin.cons_self_tail v
      right_inv := fun ⟨a, w⟩ ↦ by ext i <;> simp [Fin.tail_cons]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem hasRadonNikodymProperty_fin_fun :
    ∀ n : ℕ, HasRadonNikodymProperty (Fin n → ℝ)
  | 0 => hasRadonNikodymProperty_of_subsingleton (E := Fin 0 → ℝ)
  | n + 1 =>
      (ContinuousLinearEquiv.hasRadonNikodymProperty_iff (finSuccProdEquiv n)).mpr
        (hasRadonNikodymProperty_real.prod (hasRadonNikodymProperty_fin_fun n))

/-- Every finite-dimensional real normed space has the Radon–Nikodym property. -/
theorem HasRadonNikodymProperty.of_finiteDimensional (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasRadonNikodymProperty E := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  exact (ContinuousLinearEquiv.hasRadonNikodymProperty_iff e).mpr
    (hasRadonNikodymProperty_fin_fun _)

/-- `ℓ∞(ℕ, ℝ)` fails the Radon–Nikodym property, because `C₀(ℕ, ℝ)` embeds into it isometrically
with closed range. -/
theorem lp.not_hasRadonNikodymProperty_infty_nat :
    ¬ HasRadonNikodymProperty (_root_.lp (fun _ : ℕ ↦ ℝ) ∞) := by
  intro hRNP
  let T : C₀(ℕ, ℝ) →ₗᵢ[ℝ] _root_.lp (fun _ : ℕ ↦ ℝ) ∞ := ZeroAtInftyContinuousMap.toLpInfty ℝ
  have hclosed : IsClosed (Set.range T) :=
    T.isometry.isUniformInducing.isComplete_range.isClosed
  exact not_hasRadonNikodymProperty_zeroAtInfty_nat
    (hRNP.of_linearIsometry_closedRange T hclosed)

/-! ### Section 2: Finite-Dimensional Tensor Products and Compact Strongly Exposed Hulls -/

/-- Base case of strongly exposed closed-convex-hull generation in finite-dimensional real normed
spaces, proved under standard Lean axioms via Straszewicz's theorem. -/
theorem Convex.closure_convexHull_stronglyExposedPoints_eq_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hconv : Convex ℝ C) (hcomp : IsCompact C) :
    closure (convexHull ℝ (stronglyExposedPoints ℝ C)) = C := by
  have hsub : convexHull ℝ (stronglyExposedPoints ℝ C) ⊆ C :=
    convexHull_min (stronglyExposedPoints_subset ℝ) hconv
  have hexp : C.exposedPoints ℝ ⊆ closure (convexHull ℝ (stronglyExposedPoints ℝ C)) :=
    (IsCompact.exposedPoints_subset_stronglyExposedPoints hcomp).trans
      ((subset_convexHull ℝ _).trans subset_closure)
  exact hconv.closure_eq_of_exposedPoints_subset_closure hcomp (convex_convexHull ℝ _) hsub hexp

/-- Sharpness of `HasRadonNikodymProperty` for strongly exposed closed-convex-hull generation: in
`C₀(ℕ, ℝ)`, the closed unit ball is nonempty, convex, closed, and bounded, yet has no extreme
points and hence no strongly exposed points. -/
theorem ZeroAtInftyContinuousMap.closure_convexHull_stronglyExposedPoints_closedBall_ne :
    closure (convexHull ℝ (stronglyExposedPoints ℝ (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1))) ≠
      Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by
  have hnoncomp : ¬ CompactSpace ℕ := by
    intro hcomp
    obtain ⟨N, -, hN⟩ :=
      hcomp.isCompact_univ.exists_isMaxOn (f := id) ⟨0, mem_univ 0⟩ continuousOn_id
    exact Nat.not_succ_le_self N (hN (mem_univ (N + 1)))
  have hext : (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1).extremePoints ℝ = ∅ :=
    _root_.ZeroAtInftyContinuousMap.extremePoints_closedBall_one_eq_empty hnoncomp
  have hsexp : stronglyExposedPoints ℝ (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) = ∅ :=
    Set.subset_empty_iff.mp
      ((stronglyExposedPoints_subset_extremePoints ℝ).trans hext.subset)
  rw [hsexp, convexHull_empty, closure_empty]
  intro h0
  have hmem : (0 : C₀(ℕ, ℝ)) ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by simp
  rw [← h0] at hmem
  exact hmem

/-- Sharpness of `Bornology.IsBounded` for strongly exposed closed-convex-hull generation: in `ℝ`,
`Set.Ici 0` is nonempty, closed, and convex, yet its only strongly exposed point is `0`, so the
closed convex hull of its strongly exposed points is `{0} ≠ [0, ∞)`. -/
theorem Set.closure_convexHull_stronglyExposedPoints_Ici_ne :
    closure (convexHull ℝ (stronglyExposedPoints ℝ (_root_.Set.Ici (0 : ℝ)))) ≠
      _root_.Set.Ici (0 : ℝ) := by
  have hsub : stronglyExposedPoints ℝ (_root_.Set.Ici (0 : ℝ)) ⊆ {(0 : ℝ)} := by
    rintro x ⟨hx0, l, hmax, hseq⟩
    rw [_root_.Set.mem_singleton_iff]
    have hx_nn : 0 ≤ x := _root_.Set.mem_Ici.mp hx0
    by_contra hxne
    have hlt : 0 < x := lt_of_le_of_ne hx_nn (Ne.symm hxne)
    have hl_le : l (x + 1) ≤ l x := hmax (x + 1) (_root_.Set.mem_Ici.mpr (by linarith))
    have hl1_nonpos : l 1 ≤ 0 := by
      have hadd : l (x + 1) = l x + l 1 := map_add l x 1
      linarith
    have hl0_le : l 0 ≤ l x := hmax 0 le_rfl
    have hl0 : l 0 = 0 := map_zero l
    have hlx_eq : l x = x * l 1 := by
      simpa [smul_eq_mul] using map_smul l x (1 : ℝ)
    have hx_le0 : l x ≤ 0 := by
      have hmul : x * l 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx_nn hl1_nonpos
      linarith
    have hlx0 : l x = 0 := le_antisymm hx_le0 (by linarith)
    have hl1_zero : l 1 = 0 := by
      rw [hlx_eq] at hlx0
      exact (mul_eq_zero.mp hlx0).resolve_left hlt.ne'
    have hconst : Tendsto (fun _ : ℕ ↦ l (x + 1)) atTop (𝓝 (l x)) := by
      have hadd : l (x + 1) = l x := by rw [map_add, hl1_zero, add_zero]
      rw [hadd]
      exact tendsto_const_nhds
    have heq := tendsto_nhds_unique tendsto_const_nhds
      (hseq (fun _ ↦ x + 1) (fun _ ↦ _root_.Set.mem_Ici.mpr (by linarith)) hconst)
    linarith
  have hcl_sub :
      closure (convexHull ℝ (stronglyExposedPoints ℝ (_root_.Set.Ici (0 : ℝ)))) ⊆ {(0 : ℝ)} :=
    closure_minimal (convexHull_min hsub (convex_singleton 0)) isClosed_singleton
  intro heq
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) :=
    hcl_sub (heq.symm ▸ (by simp : (1 : ℝ) ∈ _root_.Set.Ici 0))
  exact one_ne_zero (_root_.Set.mem_singleton_iff.mp h1)

end PaperLib.BanachRadonNikodym

namespace PaperLib.CompletedProjectiveTensor

open scoped PaperLib.CompletedProjectiveTensor

/-- Finite-dimensional completed projective tensor products over `ℝ` have the Radon–Nikodym
property. -/
theorem hasRadonNikodymProperty_of_finiteDimensional (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    PaperLib.BanachRadonNikodym.HasRadonNikodymProperty
      (TauCeti.CompletedProjectiveTensor ℝ E F) :=
  PaperLib.BanachRadonNikodym.HasRadonNikodymProperty.of_finiteDimensional _

end PaperLib.CompletedProjectiveTensor
