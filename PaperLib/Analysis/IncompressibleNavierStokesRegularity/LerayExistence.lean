module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.GalerkinLimit
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.GalerkinSystem
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SolenoidalBasis
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.TestApproximation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.WeakFormulation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Existence of Leray–Hopf Weak Solutions to 3D Incompressible Navier–Stokes

This module assembles the Galerkin approximation pipeline from `SolenoidalBasis`,
`TestApproximation`, `GalerkinSystem`, `GalerkinCompactness`, `GalerkinLimit`, and
`WeakFormulation` to construct a global Leray–Hopf weak solution on $\mathbb{R}^3 \times (0, T)$
for every $T > 0$ and every distributionally divergence-free initial velocity
$u_0 \in L^2(\mathbb{R}^3; \mathbb{R}^3)$.

## Main declarations

* `IncompressibleNavierStokes.leray_global_weak_existence_proof`
-/

@[expose] public section

open MeasureTheory Set Filter Topology EuclideanSpace
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

namespace IncompressibleNavierStokes

/-! ### 3. Main global Leray–Hopf existence proof -/

/-- Construction (under standard Lean axioms) of a global Leray–Hopf weak solution to the 3D
incompressible
Navier–Stokes equations on $\mathbb{R}^3 \times (0, T)$ for any $T > 0$ and any distributionally
divergence-free $u_0 \in L^2(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem leray_global_weak_existence_proof {T : ℝ} (hT : 0 < T) {u₀ : Vec3 → Vec3}
    (hu₀_lp : MemLp u₀ 2 volume) (hu₀_div : IsDistributionalDivFreeOn Set.univ u₀) :
    ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u := by
  -- Step 1: Smooth compactly supported solenoidal orthonormal basis of `L²_σ(ℝ³)`.
  obtain ⟨e, he_prop, he_orth, he_l2, he_dense⟩ := exists_solenoidal_orthonormal_basis
  have he_comp : ∀ w : Vec3 → Vec3, MemLp w 2 volume → IsDistributionalDivFreeOn Set.univ w →
      (∀ k, ∫ x, ⟪w x, e k x⟫ = 0) → w =ᵐ[volume] 0 := by
    intro w hw_lp hw_div hw_orth
    have htend := he_l2 w hw_lp hw_div
    have hconst : (fun m ↦ ∫ x, ‖w x - ∑ k ∈ Finset.range m, (∫ y, ⟪w y, e k y⟫) • e k x‖ ^ 2) =
        fun _ ↦ ∫ x, ‖w x‖ ^ 2 := by
      funext m; simp [hw_orth]
    rw [hconst] at htend
    have hint0 : ∫ x, ‖w x‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      hw_lp.norm.integrable_sq).mp hint0
    filter_upwards [hae0] with x hx
    have hx0 : ‖w x‖ ^ 2 = 0 := hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
  -- Step 2: Finite-dimensional Galerkin ODE solutions.
  obtain ⟨c, hc_zero, hc_cont, hc_init, hc_norm, hc_bdd, hc_energy, hc_grad, hc_mom, hc_equi⟩ :=
    exists_galerkin_solutions hT hu₀_lp he_prop he_orth
  -- Step 3: Diagonal compactness and space-time limit extraction.
  obtain ⟨φ, u, G, hφ_mono, hu_meas, hu_slice_lp, hu0_ae, hu_weak,
      hG_int, hG_meas, hG_weak, hstrong⟩ :=
    exists_galerkin_limit hT hu₀_lp hu₀_div he_prop he_orth he_comp
      hc_zero hc_cont hc_init hc_norm hc_bdd hc_energy hc_grad hc_equi
  let E₀ : ℝ := ∫ x, ‖u₀ x‖ ^ 2
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let μQ : Measure Spacetime3 := volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)
  let u_r : ℕ → Spacetime3 → Vec3 := fun r z ↦
    ∑ k ∈ Finset.range (φ r), c (φ r) k z.2 • e k z.1
  obtain ⟨hu_lpQ, hu_norm_sq⟩ := memLp_u_slab hT hE₀ hu_meas hu_slice_lp
  -- Step 4: Verify all fields of `IsLerayHopfWeakSolution T u₀ u`.
  refine ⟨u, hT, hu₀_lp, hu₀_div, hu_meas,
    fun t ht ↦ (hu_slice_lp t ht).1.locallyIntegrable one_le_two, ?_, ?_,
    E₀, G, hE₀, ?_,
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
      (hG_meas i j).aemeasurable).aestronglyMeasurable,
    hG_int, ?_, ?_⟩
  · -- Weak L² time-continuity on `[0, T]` and initial datum at `t = 0`.
    intro ψ hψ_cd hψ_cs
    have hψ_lp : MemLp ψ 2 volume := hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs
    have hcont_r : ∀ r, ContinuousOn (fun t ↦ ∫ x, ⟪u_r r (x, t), ψ x⟫) (Set.Icc 0 T) := fun r ↦ by
      have hrew : (fun t ↦ ∫ x, ⟪u_r r (x, t), ψ x⟫) =
          fun t ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k t * ∫ x, ⟪e k x, ψ x⟫ := by
        funext t
        have hpt : (fun x ↦ ⟪u_r r (x, t), ψ x⟫) =
            fun x ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k t * ⟪e k x, ψ x⟫ := by
          funext x; dsimp only [u_r]
          rw [sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
        rw [hpt, integral_finsetSum]
        · exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
        · intro k _
          exact (integrable_inner_of_memLp_two
            ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1)
            hψ_lp).const_mul _
      rw [hrew]
      exact (continuous_finsetSum _ fun k _ ↦
        (hc_cont (φ r) k).mul continuous_const).continuousOn
    refine ⟨(hu_weak ψ hψ_lp).continuousOn (.of_forall hcont_r), ?_⟩
    refine integral_congr_ae ?_
    filter_upwards [hu0_ae] with x hx; rw [hx]
  · -- Distributional divergence-free on a.e. `t ∈ (0, T)` (in fact every `t ∈ [0, T]`).
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht
    refine ⟨((hu_slice_lp t htIcc).1.locallyIntegrable one_le_two).locallyIntegrableOn _,
      fun f hf_cd hf_cs _ ↦ ?_⟩
    rw [Measure.restrict_univ]
    have hgrad_lp : MemLp (∇ f) 2 volume :=
      (hf_cd.gradient_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport
        hf_cs.gradient
    have htend := (hu_weak (∇ f) hgrad_lp).tendsto_at htIcc
    have hzero_r : ∀ r, ∫ x, ⟪u_r r (x, t), ∇ f x⟫ = 0 := fun r ↦ by
      have hpt : (fun x ↦ ⟪u_r r (x, t), ∇ f x⟫) =
          fun x ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k t * ⟪e k x, ∇ f x⟫ := by
        funext x; dsimp only [u_r]
        rw [sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
      rw [hpt, integral_finsetSum]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [integral_const_mul]
        have hdiv_k := isDistributionalDivFreeOn_of_spatialDiv_eq_zero (he_prop k).1 (he_prop k).2.2
        have h0k := hdiv_k.2 f hf_cd hf_cs (Set.subset_univ _)
        rw [Measure.restrict_univ] at h0k
        rw [h0k, mul_zero]
      · intro k _
        exact (integrable_inner_of_memLp_two
          ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1)
          hgrad_lp).const_mul _
    change Tendsto (fun r ↦ ∫ x, ⟪u_r r (x, t), ∇ f x⟫) atTop _ at htend
    exact tendsto_nhds_unique htend (by simp_rw [hzero_r]; exact tendsto_const_nhds)
  · -- A.e. slice `L²` bound and weak velocity gradient.
    have hwk := ae_hasWeakVelGradOn_of_galerkin_limit he_prop hc_cont hu_slice_lp hu_weak
      hG_int hG_meas hG_weak
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hwk] with t ht hwk_t
    have hsl := hu_slice_lp t (Ioo_subset_Icc_self ht)
    exact ⟨hsl.1, hsl.2, hwk_t⟩
  · -- Weak Navier–Stokes momentum equation for every solenoidal test `ψ`.
    intro ψ hψ
    obtain ⟨N, hψ_sub, happrox⟩ := exists_separated_approx_of_isSolenoidalTestOnSlab
      he_prop he_dense hψ
    let KN : Set Spacetime3 := Metric.closedBall (0 : Vec3) ((N : ℝ) + 1) ×ˢ Set.Ioo 0 T
    have hKN_meas : MeasurableSet KN :=
      Metric.isClosed_closedBall.measurableSet.prod measurableSet_Ioo
    have hKN_fin : volume KN < ⊤ := by
      have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
      dsimp only [KN]
      rw [hvol, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_Ioo_lt_top
    have hKN_sub : KN ⊆ Set.univ ×ˢ Set.Ioo 0 T := Set.prod_mono (Set.subset_univ _) Subset.rfl
    have hG_lpQ : ∀ i j : Fin 3, MemLp (fun z ↦ G z i j) 2 μQ := fun i j ↦ by
      refine (memLp_two_iff_integrable_sq (hG_meas i j)).mpr ?_
      refine hG_int.mono' ((hG_meas i j).pow 2) (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    have hfinKN : IsFiniteMeasure (volume.restrict KN) := ⟨by simp [hKN_fin]⟩
    have hu_norm_KN : IntegrableOn (fun z ↦ ‖u z‖) KN volume :=
      ((hu_lpQ.mono_measure (Measure.restrict_mono hKN_sub le_rfl)).integrable one_le_two).norm
    have hG_abs_KN : IntegrableOn (fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, |G z i j|) KN volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        (((hG_lpQ i j).mono_measure (Measure.restrict_mono hKN_sub le_rfl)).integrable
          one_le_two).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)
    have hu_sq_KN : IntegrableOn (fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, |u z i| * |u z j|)
        KN volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
        have hmeas : AEStronglyMeasurable (fun z ↦ |u z i| * |u z j|) (volume.restrict KN) :=
          ((continuous_abs.comp (proj i : Vec3 →L[ℝ] ℝ).continuous).comp_aestronglyMeasurable
            (hu_lpQ.mono_measure (Measure.restrict_mono hKN_sub le_rfl)).aestronglyMeasurable).mul
          ((continuous_abs.comp (proj j : Vec3 →L[ℝ] ℝ).continuous).comp_aestronglyMeasurable
            (hu_lpQ.mono_measure (Measure.restrict_mono hKN_sub le_rfl)).aestronglyMeasurable)
        refine (hu_lpQ.norm.integrable_sq.mono_measure
          (Measure.restrict_mono hKN_sub le_rfl)).mono' hmeas (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        have hi : |u z i| ≤ ‖u z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) i
        have hj : |u z j| ≤ ‖u z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) j
        calc |u z i| * |u z j| ≤ ‖u z‖ * ‖u z‖ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
          _ = ‖u z‖ ^ 2 := (sq _).symm
    let C : ℝ := ∫ z in KN,
      (‖u z‖ + (∑ i : Fin 3, ∑ j : Fin 3, |G z i j|) +
        (∑ i : Fin 3, ∑ j : Fin 3, |u z i| * |u z j|))
    have hC_nn : 0 ≤ C := integral_nonneg fun z ↦ add_nonneg
      (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        abs_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (abs_nonneg _) (abs_nonneg _))
    -- Integrability of the momentum integrand for `ψ`.
    obtain ⟨hψ_cd, hψ_cs, _, _⟩ := isSolenoidalTestOnSlab_iff.mp hψ
    have hdt_ψ_lpQ : MemLp (timeDerivSpacetime ψ) 2 μQ := by
      have hcd : ContDiff ℝ ∞ (timeDerivSpacetime ψ) := by
        have heq : timeDerivSpacetime ψ = fun z : Spacetime3 ↦
            fderiv ℝ ψ z (0, (1 : ℝ)) := funext fun z ↦ by
          rw [timeDerivSpacetime_apply]
          have h1 : HasDerivAt (fun s : ℝ ↦ (z.1, s)) (0, (1 : ℝ)) z.2 :=
            (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
          have h2 := ((hψ_cd.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt z.2 h1
          exact h2.deriv
        rw [heq]
        exact (hψ_cd.fderiv_right (by simp)).clm_apply contDiff_const
      have hcs : HasCompactSupport (timeDerivSpacetime ψ) :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs fun z hz ↦ by
          by_contra hnot
          have hnhd : (fun s ↦ ψ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
            (continuous_const.prodMk continuous_id).continuousAt.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnot)
          exact hz (by rw [timeDerivSpacetime_apply, hnhd.deriv_eq]; simp)
      exact (hcd.continuous.memLp_of_hasCompactSupport hcs).restrict (Set.univ ×ˢ Set.Ioo 0 T)
    have hgr_ψ_cd : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun z ↦ spatialVelGrad ψ z i j) := fun i j ↦ by
      have heq : (fun z : Spacetime3 ↦ spatialVelGrad ψ z i j) = fun z ↦
          fderiv ℝ (fun w ↦ ψ w i) z (single j 1, (0 : ℝ)) := funext fun z ↦ by
        rw [spatialVelGrad_apply]
        have heval : ∇ (fun x ↦ ψ (x, z.2) i) z.1 j =
            fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 (single j 1) := by
          have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
            (y := fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1) (x := single j 1)
          rw [show ((InnerProductSpace.toDual ℝ Vec3).symm
            (fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1)) = ∇ (fun x ↦ ψ (x, z.2) i) z.1 from rfl] at h
          rw [← h, EuclideanSpace.inner_single_right]; simp
        rw [heval]
        have h1 : HasFDerivAt (fun x : Vec3 ↦ (x, z.2))
            (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
          (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
        have h2 := (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψ_cd).differentiable
          (by simp) z).hasFDerivAt.comp z.1 h1
        exact (congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) h2.fderiv).trans (by simp; rfl)
      rw [heq]
      exact (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψ_cd).fderiv_right (by simp)).clm_apply
        contDiff_const
    have hgr_ψ_cs : ∀ i j : Fin 3, HasCompactSupport (fun z ↦ spatialVelGrad ψ z i j) :=
      fun i j ↦ HasCompactSupport.of_support_subset_isCompact hψ_cs fun z hz ↦ by
        by_contra hnot
        have hnhd : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
          ((continuous_id.prodMk continuous_const).continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp hnot)).mono fun x hx ↦
              congr_arg (fun v : Vec3 ↦ v i) hx
        have heval : ∇ (fun x ↦ ψ (x, z.2) i) z.1 j =
            fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 (single j 1) := by
          have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
            (y := fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1) (x := single j 1)
          rw [show ((InnerProductSpace.toDual ℝ Vec3).symm
            (fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1)) = ∇ (fun x ↦ ψ (x, z.2) i) z.1 from rfl] at h
          rw [← h, EuclideanSpace.inner_single_right]; simp
        exact hz (by dsimp only; rw [spatialVelGrad_apply, heval, hnhd.fderiv_eq]; simp)
    have hint_ψ : IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z) -
        convPairing (u z) (spatialVelGrad ψ z)) (Set.univ ×ˢ Set.Ioo 0 T) volume := by
      have h1 : IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫)
          (Set.univ ×ˢ Set.Ioo 0 T) volume :=
        (integrable_inner_of_memLp_two hu_lpQ hdt_ψ_lpQ).neg
      have h2 : IntegrableOn (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z))
          (Set.univ ×ˢ Set.Ioo 0 T) volume :=
        integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
          (hG_lpQ i j).integrable_mul
            (((hgr_ψ_cd i j).continuous.memLp_of_hasCompactSupport (p := 2) (hgr_ψ_cs i j)).restrict
              (Set.univ ×ˢ Set.Ioo 0 T))
      have h3 : IntegrableOn (fun z ↦ convPairing (u z) (spatialVelGrad ψ z))
          (Set.univ ×ˢ Set.Ioo 0 T) volume := by
        refine integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ ?_
        obtain ⟨Mij, hMij⟩ := (hgr_ψ_cs i j).exists_bound_of_continuous (hgr_ψ_cd i j).continuous
        have hmeas : AEStronglyMeasurable (fun z ↦ u z i * u z j * spatialVelGrad ψ z i j) μQ :=
          ((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
                hu_lpQ.aestronglyMeasurable).mul
            ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
                hu_lpQ.aestronglyMeasurable)).mul
            (hgr_ψ_cd i j).continuous.aestronglyMeasurable)
        refine (hu_lpQ.norm.integrable_sq.const_mul (max Mij 0)).mono' hmeas (.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hi : |u z i| ≤ ‖u z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) i
        have hj : |u z j| ≤ ‖u z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) j
        have hm : |spatialVelGrad ψ z i j| ≤ max Mij 0 :=
          (show |spatialVelGrad ψ z i j| ≤ Mij by simpa [Real.norm_eq_abs] using hMij z).trans
            (le_max_left _ _)
        calc |u z i| * |u z j| * |spatialVelGrad ψ z i j|
            ≤ (‖u z‖ * ‖u z‖) * max Mij 0 :=
              mul_le_mul (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) hm
                (abs_nonneg _) (by positivity)
          _ = max Mij 0 * ‖u z‖ ^ 2 := by ring
      exact (h1.add h2).sub h3
    -- Show `|∫ momentum ψ| ≤ ε * C` for every `ε > 0`.
    have habs_le : ∀ ε : ℝ, 0 < ε →
        |∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          (-⟪u z, timeDerivSpacetime ψ z⟫ +
            velGradPairing (G z) (spatialVelGrad ψ z) -
            convPairing (u z) (spatialVelGrad ψ z))| ≤ ε * C := fun ε hε ↦ by
      obtain ⟨M, K, η, a, hη_prop, hΨ_supp, _, hΨ_dt, hΨ_gr⟩ := happrox ε hε
      let Ψ : Spacetime3 → Vec3 := fun z ↦
        ∑ m : Fin M, η m z.2 • ∑ k : Fin K, a m k • e k z.1
      have hmode : ∀ (m : Fin M) (k : Fin K),
          IntegrableOn (fun z ↦ -⟪u z, deriv (η m) z.2 • e k z.1⟫ +
              velGradPairing (G z) (fun i j ↦ η m z.2 * ∇ (fun y ↦ e k y i) z.1 j) -
              convPairing (u z) (fun i j ↦ η m z.2 * ∇ (fun y ↦ e k y i) z.1 j))
            (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
          ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
            (-⟪u z, deriv (η m) z.2 • e k z.1⟫ +
              velGradPairing (G z) (fun i j ↦ η m z.2 * ∇ (fun y ↦ e k y i) z.1 j) -
              convPairing (u z) (fun i j ↦ η m z.2 * ∇ (fun y ↦ e k y i) z.1 j)) = 0 :=
        fun m k ↦ weak_momentum_mode_of_galerkin_limit hT he_prop hc_cont hc_norm hc_bdd hc_mom
          hφ_mono hu_lpQ hu_norm_sq hu_weak hG_int hG_meas hG_weak hstrong k
          (hη_prop m).1 (hη_prop m).2.1 (hη_prop m).2.2
      have hΨ_pt : ∀ z : Spacetime3,
          (-⟪u z, timeDerivSpacetime Ψ z⟫ +
            velGradPairing (G z) (spatialVelGrad Ψ z) -
            convPairing (u z) (spatialVelGrad Ψ z)) =
          ∑ m : Fin M, ∑ k : Fin K, a m k *
            (-⟪u z, deriv (η m) z.2 • e k z.1⟫ +
              velGradPairing (G z) (fun i j ↦ η m z.2 * ∇ (fun y ↦ e k y i) z.1 j) -
              convPairing (u z) (fun i j ↦ η m z.2 * ∇ (fun y ↦ e k y i) z.1 j)) := fun z ↦ by
        rw [timeDerivSpacetime_double_sum (fun m ↦ (hη_prop m).1) a e z]
        have hdt_sum : -⟪u z, ∑ m : Fin M, ∑ k : Fin K, a m k • (deriv (η m) z.2 • e k z.1)⟫ =
            ∑ m : Fin M, ∑ k : Fin K, a m k * (-⟪u z, deriv (η m) z.2 • e k z.1⟫) := by
          rw [inner_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [inner_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]; ring
        have hgr_sum : velGradPairing (G z) (spatialVelGrad Ψ z) =
            ∑ m : Fin M, ∑ k : Fin K, a m k *
              velGradPairing (G z) (fun i j ↦ η m z.2 * ∇ (fun y ↦ e k y i) z.1 j) := by
          dsimp only [Ψ]
          simp_rw [velGradPairing_apply,
            spatialVelGrad_double_sum (fun k ↦ (he_prop k).1) z, Finset.mul_sum]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
            (t := (Finset.univ : Finset (Fin M)))]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
            (t := (Finset.univ : Finset (Fin K)))]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
        have hconv_sum : convPairing (u z) (spatialVelGrad Ψ z) =
            ∑ m : Fin M, ∑ k : Fin K, a m k *
              convPairing (u z) (fun i j ↦ η m z.2 * ∇ (fun y ↦ e k y i) z.1 j) := by
          dsimp only [Ψ]
          simp_rw [convPairing_apply,
            spatialVelGrad_double_sum (fun k ↦ (he_prop k).1) z, Finset.mul_sum]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
            (t := (Finset.univ : Finset (Fin M)))]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
            (t := (Finset.univ : Finset (Fin K)))]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hdt_sum, hgr_sum, hconv_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hint_Ψ : IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime Ψ z⟫ +
          velGradPairing (G z) (spatialVelGrad Ψ z) -
          convPairing (u z) (spatialVelGrad Ψ z)) (Set.univ ×ˢ Set.Ioo 0 T) volume := by
        simp_rw [hΨ_pt]
        exact integrable_finsetSum Finset.univ fun m _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ (hmode m k).1.const_mul (a m k)
      have hΨ_zero : ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          (-⟪u z, timeDerivSpacetime Ψ z⟫ +
            velGradPairing (G z) (spatialVelGrad Ψ z) -
            convPairing (u z) (spatialVelGrad Ψ z)) = 0 := by
        simp_rw [hΨ_pt]
        rw [integral_finsetSum Finset.univ fun m _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ (hmode m k).1.const_mul (a m k)]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun k _ ↦ (hmode m k).1.const_mul (a m k)]
        refine Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, (hmode m k).2, mul_zero]
      have hdiff_eq : ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
            (-⟪u z, timeDerivSpacetime ψ z⟫ +
              velGradPairing (G z) (spatialVelGrad ψ z) -
              convPairing (u z) (spatialVelGrad ψ z)) =
          ∫ z in KN,
            ((-⟪u z, timeDerivSpacetime ψ z⟫ +
                velGradPairing (G z) (spatialVelGrad ψ z) -
                convPairing (u z) (spatialVelGrad ψ z)) -
              (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                velGradPairing (G z) (spatialVelGrad Ψ z) -
                convPairing (u z) (spatialVelGrad Ψ z))) := by
        have hsub_int : (∫ z in Set.univ ×ˢ Set.Ioo 0 T,
              (-⟪u z, timeDerivSpacetime ψ z⟫ +
                velGradPairing (G z) (spatialVelGrad ψ z) -
                convPairing (u z) (spatialVelGrad ψ z))) -
            (∫ z in Set.univ ×ˢ Set.Ioo 0 T,
              (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                velGradPairing (G z) (spatialVelGrad Ψ z) -
                convPairing (u z) (spatialVelGrad Ψ z))) =
            ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
              ((-⟪u z, timeDerivSpacetime ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad ψ z) -
                  convPairing (u z) (spatialVelGrad ψ z)) -
                (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad Ψ z) -
                  convPairing (u z) (spatialVelGrad Ψ z))) :=
          (integral_sub hint_ψ hint_Ψ).symm
        calc ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
              (-⟪u z, timeDerivSpacetime ψ z⟫ +
                velGradPairing (G z) (spatialVelGrad ψ z) -
                convPairing (u z) (spatialVelGrad ψ z))
            = (∫ z in Set.univ ×ˢ Set.Ioo 0 T,
                (-⟪u z, timeDerivSpacetime ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad ψ z) -
                  convPairing (u z) (spatialVelGrad ψ z))) -
              (∫ z in Set.univ ×ˢ Set.Ioo 0 T,
                (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad Ψ z) -
                  convPairing (u z) (spatialVelGrad Ψ z))) := by rw [hΨ_zero, sub_zero]
          _ = ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
                ((-⟪u z, timeDerivSpacetime ψ z⟫ +
                    velGradPairing (G z) (spatialVelGrad ψ z) -
                    convPairing (u z) (spatialVelGrad ψ z)) -
                  (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                    velGradPairing (G z) (spatialVelGrad Ψ z) -
                    convPairing (u z) (spatialVelGrad Ψ z))) := hsub_int
          _ = _ := ?_
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (MeasurableSet.univ.prod measurableSet_Ioo) hKN_sub ?_
        rintro z ⟨hzQ, hzKN⟩
        have hx_out : z.1 ∉ Metric.closedBall (0 : Vec3) ((N : ℝ) + 1) := fun hm ↦
          hzKN ⟨hm, hzQ.2⟩
        have hx_u : z.1 ∉ unitBall ((N : ℝ) + 1) := fun hm ↦
          hx_out (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp hm).le)
        have hnot_ψ : z ∉ tsupport ψ := fun hm ↦ hx_u (hψ_sub hm).1
        have hdt_ψ0 : timeDerivSpacetime ψ z = 0 := by
          have hnhd : (fun s ↦ ψ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
            (continuous_const.prodMk continuous_id).continuousAt.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnot_ψ)
          rw [timeDerivSpacetime_apply, hnhd.deriv_eq]; simp
        have hgr_ψ0 : ∀ i j, spatialVelGrad ψ z i j = 0 := fun i j ↦ by
          have hnhd : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
            ((continuous_id.prodMk continuous_const).continuousAt.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnot_ψ)).mono fun x hx ↦
                congr_arg (fun v : Vec3 ↦ v i) hx
          have heval : ∇ (fun x ↦ ψ (x, z.2) i) z.1 j =
              fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 (single j 1) := by
            have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
              (y := fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1) (x := single j 1)
            rw [show ((InnerProductSpace.toDual ℝ Vec3).symm
              (fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1)) = ∇ (fun x ↦ ψ (x, z.2) i) z.1 from rfl] at h
            rw [← h, EuclideanSpace.inner_single_right]; simp
          rw [spatialVelGrad_apply, heval, hnhd.fderiv_eq]; simp
        have hdt_Ψ0 : timeDerivSpacetime Ψ z = 0 := by
          have h0 : (fun s ↦ Ψ (z.1, s)) = 0 := funext fun s ↦ hΨ_supp (z.1, s) fun hm ↦ hx_u hm.1
          rw [timeDerivSpacetime_apply, h0]; simp
        have hgr_Ψ0 : ∀ i j, spatialVelGrad Ψ z i j = 0 := fun i j ↦ by
          have hnhd : (fun x ↦ Ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 := by
            filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx_out] with y hy
            have hyu : y ∉ unitBall ((N : ℝ) + 1) := fun hm ↦
              hy (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp hm).le)
            have h0 : Ψ (y, z.2) = 0 := hΨ_supp (y, z.2) fun hm ↦ hyu hm.1
            simp [h0]
          have heval : ∇ (fun x ↦ Ψ (x, z.2) i) z.1 j =
              fderiv ℝ (fun x ↦ Ψ (x, z.2) i) z.1 (single j 1) := by
            have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
              (y := fderiv ℝ (fun x ↦ Ψ (x, z.2) i) z.1) (x := single j 1)
            rw [show ((InnerProductSpace.toDual ℝ Vec3).symm
              (fderiv ℝ (fun x ↦ Ψ (x, z.2) i) z.1)) = ∇ (fun x ↦ Ψ (x, z.2) i) z.1 from rfl] at h
            rw [← h, EuclideanSpace.inner_single_right]; simp
          rw [spatialVelGrad_apply, heval, hnhd.fderiv_eq]; simp
        simp only [hdt_ψ0, hdt_Ψ0, velGradPairing_apply, convPairing_apply, hgr_ψ0, hgr_Ψ0,
          inner_zero_right, neg_zero, mul_zero, Finset.sum_const_zero, add_zero, sub_self]
      rw [hdiff_eq]
      calc |∫ z in KN,
              ((-⟪u z, timeDerivSpacetime ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad ψ z) -
                  convPairing (u z) (spatialVelGrad ψ z)) -
                (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad Ψ z) -
                  convPairing (u z) (spatialVelGrad Ψ z)))|
          ≤ ∫ z in KN,
              ‖(-⟪u z, timeDerivSpacetime ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad ψ z) -
                  convPairing (u z) (spatialVelGrad ψ z)) -
                (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad Ψ z) -
                  convPairing (u z) (spatialVelGrad Ψ z))‖ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z ↦
              (-⟪u z, timeDerivSpacetime ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad ψ z) -
                  convPairing (u z) (spatialVelGrad ψ z)) -
                (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad Ψ z) -
                  convPairing (u z) (spatialVelGrad Ψ z)))
        _ ≤ ∫ z in KN, ε * (‖u z‖ + (∑ i : Fin 3, ∑ j : Fin 3, |G z i j|) +
              (∑ i : Fin 3, ∑ j : Fin 3, |u z i| * |u z j|)) := by
            have hdiff_int : IntegrableOn (fun z ↦
                (-⟪u z, timeDerivSpacetime ψ z⟫ +
                    velGradPairing (G z) (spatialVelGrad ψ z) -
                    convPairing (u z) (spatialVelGrad ψ z)) -
                  (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                    velGradPairing (G z) (spatialVelGrad Ψ z) -
                    convPairing (u z) (spatialVelGrad Ψ z))) KN volume :=
              (hint_ψ.sub hint_Ψ).mono_set hKN_sub
            have hC_int : IntegrableOn (fun z ↦ ε * (‖u z‖ +
                (∑ i : Fin 3, ∑ j : Fin 3, |G z i j|) +
                (∑ i : Fin 3, ∑ j : Fin 3, |u z i| * |u z j|))) KN volume :=
              ((hu_norm_KN.add hG_abs_KN).add hu_sq_KN).const_mul ε
            refine setIntegral_mono_on hdiff_int.norm hC_int hKN_meas fun z _ ↦ ?_
            rw [Real.norm_eq_abs]
            have h1 : |(-⟪u z, timeDerivSpacetime ψ z⟫) - (-⟪u z, timeDerivSpacetime Ψ z⟫)| ≤
                ‖u z‖ * ε := by
              rw [show -⟪u z, timeDerivSpacetime ψ z⟫ - -⟪u z, timeDerivSpacetime Ψ z⟫ =
                ⟪u z, timeDerivSpacetime Ψ z - timeDerivSpacetime ψ z⟫ from by
                  rw [inner_sub_right]; ring]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hΨ_dt z) (norm_nonneg _))
            have h2 : |velGradPairing (G z) (spatialVelGrad ψ z) -
                  velGradPairing (G z) (spatialVelGrad Ψ z)| ≤
                (∑ i : Fin 3, ∑ j : Fin 3, |G z i j|) * ε := by
              rw [velGradPairing_apply, velGradPairing_apply, ← Finset.sum_sub_distrib,
                Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [← Finset.sum_sub_distrib, Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [← mul_sub, abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hΨ_gr z i j) (abs_nonneg _)
            have h3 : |convPairing (u z) (spatialVelGrad ψ z) -
                  convPairing (u z) (spatialVelGrad Ψ z)| ≤
                (∑ i : Fin 3, ∑ j : Fin 3, |u z i| * |u z j|) * ε := by
              rw [convPairing_apply, convPairing_apply, ← Finset.sum_sub_distrib,
                Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [← Finset.sum_sub_distrib, Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [← mul_sub, abs_mul, abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hΨ_gr z i j)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            have htri : ((-⟪u z, timeDerivSpacetime ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad ψ z) -
                  convPairing (u z) (spatialVelGrad ψ z)) -
                (-⟪u z, timeDerivSpacetime Ψ z⟫ +
                  velGradPairing (G z) (spatialVelGrad Ψ z) -
                  convPairing (u z) (spatialVelGrad Ψ z))) =
              ((-⟪u z, timeDerivSpacetime ψ z⟫) - (-⟪u z, timeDerivSpacetime Ψ z⟫)) +
                (velGradPairing (G z) (spatialVelGrad ψ z) -
                  velGradPairing (G z) (spatialVelGrad Ψ z)) -
                (convPairing (u z) (spatialVelGrad ψ z) -
                  convPairing (u z) (spatialVelGrad Ψ z)) := by ring
            rw [htri]
            have hle := (abs_sub
              (((-⟪u z, timeDerivSpacetime ψ z⟫) - (-⟪u z, timeDerivSpacetime Ψ z⟫)) +
                (velGradPairing (G z) (spatialVelGrad ψ z) -
                  velGradPairing (G z) (spatialVelGrad Ψ z)))
              (convPairing (u z) (spatialVelGrad ψ z) -
                convPairing (u z) (spatialVelGrad Ψ z))).trans
              (add_le_add (abs_add_le _ _) le_rfl)
            linarith
        _ = ε * C := integral_const_mul ε _
    refine ⟨hint_ψ, ?_⟩
    by_contra hne
    have hpos : 0 < |∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        (-⟪u z, timeDerivSpacetime ψ z⟫ +
          velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z))| := abs_pos.mpr hne
    have hle := habs_le
      (|∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        (-⟪u z, timeDerivSpacetime ψ z⟫ +
          velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z))| / (2 * (C + 1)))
      (by positivity)
    have hC1 : 0 < 2 * (C + 1) := by linarith
    have hfrac : C / (2 * (C + 1)) < 1 := (div_lt_one hC1).mpr (by linarith)
    have hmul : |∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          (-⟪u z, timeDerivSpacetime ψ z⟫ +
            velGradPairing (G z) (spatialVelGrad ψ z) -
            convPairing (u z) (spatialVelGrad ψ z))| / (2 * (C + 1)) * C =
        |∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          (-⟪u z, timeDerivSpacetime ψ z⟫ +
            velGradPairing (G z) (spatialVelGrad ψ z) -
            convPairing (u z) (spatialVelGrad ψ z))| * (C / (2 * (C + 1))) := by ring
    rw [hmul] at hle
    nlinarith
  · -- Leray–Hopf energy inequality for every `t ∈ [0, T]` (hence a.e. on `[0, T]`).
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
    have hIoo_sub : Set.Ioo 0 t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2
    have hQt_sub : (Set.univ : Set Vec3) ×ˢ Set.Ioo 0 t ⊆ Set.univ ×ˢ Set.Ioo 0 T :=
      Set.prod_mono Subset.rfl hIoo_sub
    -- Part A: Weak lower semicontinuity of `∫ ‖u(x, t)‖²`.
    have hu_t_lp : MemLp (fun x ↦ u (x, t)) 2 volume := (hu_slice_lp t ht).1
    have hA_tend : Tendsto (fun r ↦ (2 * ∫ x, ⟪u_r r (x, t), u (x, t)⟫) - ∫ x, ‖u (x, t)‖ ^ 2)
        atTop (𝓝 (∫ x, ‖u (x, t)‖ ^ 2)) := by
      have h1 := ((hu_weak (fun x ↦ u (x, t)) hu_t_lp).tendsto_at ht).const_mul 2
      have h2 := h1.sub (tendsto_const_nhds (x := ∫ x, ‖u (x, t)‖ ^ 2))
      have hself : ∫ x, ⟪u (x, t), u (x, t)⟫ = ∫ x, ‖u (x, t)‖ ^ 2 := by
        simp_rw [real_inner_self_eq_norm_sq]
      rw [hself, show (2 * ∫ x, ‖u (x, t)‖ ^ 2) - (∫ x, ‖u (x, t)‖ ^ 2) =
        ∫ x, ‖u (x, t)‖ ^ 2 by ring] at h2
      exact h2
    have hA_le : ∀ r, (2 * ∫ x, ⟪u_r r (x, t), u (x, t)⟫) - ∫ x, ‖u (x, t)‖ ^ 2 ≤
        ∑ k ∈ Finset.range (φ r), c (φ r) k t ^ 2 := fun r ↦ by
      rw [hc_norm (φ r) t]
      have hur_lp : MemLp (fun x ↦ u_r r (x, t)) 2 volume := by
        have hcont : Continuous (fun x ↦ u_r r (x, t)) :=
          continuous_finsetSum _ fun k _ ↦ (he_prop k).1.continuous.const_smul (c (φ r) k t)
        have hcs : HasCompactSupport (fun x ↦ u_r r (x, t)) :=
          HasCompactSupport.of_support_subset_isCompact
            ((Finset.range (φ r)).isCompact_biUnion fun k _ ↦ (he_prop k).2.1) fun x hx ↦ by
              by_contra hnot
              exact hx (Finset.sum_eq_zero fun k hk ↦ by
                rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Set.mem_biUnion hk hm),
                  smul_zero])
        exact hcont.memLp_of_hasCompactSupport hcs
      have hsub : 0 ≤ ∫ x, ‖u_r r (x, t) - u (x, t)‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ x, ‖u_r r (x, t) - u (x, t)‖ ^ 2 =
          (∫ x, ‖u_r r (x, t)‖ ^ 2) - (2 * ∫ x, ⟪u_r r (x, t), u (x, t)⟫) +
            (∫ x, ‖u (x, t)‖ ^ 2) := by
        have hpt : (fun x ↦ ‖u_r r (x, t) - u (x, t)‖ ^ 2) =
            fun x ↦ ‖u_r r (x, t)‖ ^ 2 - 2 * ⟪u_r r (x, t), u (x, t)⟫ + ‖u (x, t)‖ ^ 2 :=
          funext fun x ↦ norm_sub_sq_real (u_r r (x, t)) (u (x, t))
        have h12 : Integrable
            (fun x ↦ ‖u_r r (x, t)‖ ^ 2 - 2 * ⟪u_r r (x, t), u (x, t)⟫) volume :=
          hur_lp.norm.integrable_sq.sub
            ((integrable_inner_of_memLp_two hur_lp hu_t_lp).const_mul 2)
        rw [hpt, integral_add h12 hu_t_lp.norm.integrable_sq,
          integral_sub hur_lp.norm.integrable_sq
            ((integrable_inner_of_memLp_two hur_lp hu_t_lp).const_mul 2),
          integral_const_mul]
      linarith
    -- Part B: Weak lower semicontinuity of `∫_{ℝ³ × (0, t)} velGradNormSq (G z)`.
    let Ht : Spacetime3 → VelGrad3 := fun z i j ↦ if z.2 ∈ Set.Ioo 0 t then G z i j else 0
    have hHt_meas : ∀ i j : Fin 3, AEStronglyMeasurable (fun z ↦ Ht z i j) μQ := fun i j ↦ by
      have hrew : (fun z : Spacetime3 ↦ Ht z i j) =
          ((Set.univ : Set Vec3) ×ˢ Set.Ioo 0 t).indicator fun z ↦ G z i j := by
        funext z
        by_cases hz : z.2 ∈ Set.Ioo 0 t
        · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, Ht, hz, ↓reduceIte]
        · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, Ht, hz, ↓reduceIte]
      rw [hrew]
      exact (hG_meas i j).indicator (MeasurableSet.univ.prod measurableSet_Ioo)
    have hHt_int : IntegrableOn (fun z ↦ velGradNormSq (Ht z))
        (Set.univ ×ˢ Set.Ioo 0 T) volume := by
      have hrew : (fun z : Spacetime3 ↦ velGradNormSq (Ht z)) =
          ((Set.univ : Set Vec3) ×ˢ Set.Ioo 0 t).indicator fun z ↦ velGradNormSq (G z) := by
        funext z
        by_cases hz : z.2 ∈ Set.Ioo 0 t
        · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, velGradNormSq_apply,
            Ht, hz, ↓reduceIte]
        · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, velGradNormSq_apply,
            Ht, hz, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero]
      rw [hrew]
      exact hG_int.indicator (MeasurableSet.univ.prod measurableSet_Ioo)
    have hpair_Gt : ∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (Ht z) =
        ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (G z) := by
      have hrew : (fun z ↦ velGradPairing (G z) (Ht z)) =
          ((Set.univ : Set Vec3) ×ˢ Set.Ioo 0 t).indicator fun z ↦ velGradNormSq (G z) := by
        funext z
        by_cases hz : z.2 ∈ Set.Ioo 0 t
        · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, velGradPairing_apply,
            velGradNormSq_apply, Ht, hz, ↓reduceIte, sq]
        · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, velGradPairing_apply,
            Ht, hz, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [hrew]
      change ∫ z, ((Set.univ : Set Vec3) ×ˢ Set.Ioo 0 t).indicator
        (fun w ↦ velGradNormSq (G w)) z ∂μQ = _
      rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)]
      dsimp only [μQ]
      rw [Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
        Set.inter_eq_left.mpr hQt_sub]
    have hpair_rt : ∀ r, ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          velGradPairing (spatialVelGrad (u_r r) z) (Ht z) =
        ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradPairing (spatialVelGrad (u_r r) z) (G z) :=
      fun r ↦ by
        have hrew : (fun z ↦ velGradPairing (spatialVelGrad (u_r r) z) (Ht z)) =
            ((Set.univ : Set Vec3) ×ˢ Set.Ioo 0 t).indicator
              fun z ↦ velGradPairing (spatialVelGrad (u_r r) z) (G z) := by
          funext z
          by_cases hz : z.2 ∈ Set.Ioo 0 t
          · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, velGradPairing_apply,
              Ht, hz, ↓reduceIte]
          · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, velGradPairing_apply,
              Ht, hz, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [hrew]
        change ∫ z, ((Set.univ : Set Vec3) ×ˢ Set.Ioo 0 t).indicator
          (fun w ↦ velGradPairing (spatialVelGrad (u_r r) w) (G w)) z ∂μQ = _
        rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)]
        dsimp only [μQ]
        rw [Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
          Set.inter_eq_left.mpr hQt_sub]
    have hB_tend : Tendsto (fun r ↦
          (2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradPairing (spatialVelGrad (u_r r) z) (G z)) -
            ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (G z)) atTop
        (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (G z))) := by
      have h1 : Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          velGradPairing (spatialVelGrad (u_r r) z) (Ht z)) atTop
        (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (Ht z))) :=
        hG_weak Ht hHt_meas hHt_int
      simp_rw [hpair_rt, hpair_Gt] at h1
      have h2 := (h1.const_mul 2).sub
        (tendsto_const_nhds (x := ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (G z)))
      rw [show 2 * (∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (G z)) -
          ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (G z) =
        ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (G z) by ring] at h2
      exact h2
    have hB_le : ∀ r,
        (2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradPairing (spatialVelGrad (u_r r) z) (G z)) -
          ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (G z) ≤
        ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (spatialVelGrad (u_r r) z) := fun r ↦ by
      have hlp_r := integrable_velGradNormSq_galerkin_subseq (T := T) he_prop (hc_cont (φ r)) (φ r)
      have hGr_sq : IntegrableOn (fun z ↦ velGradNormSq (spatialVelGrad (u_r r) z))
          (Set.univ ×ˢ Set.Ioo 0 t) volume := by
        have hQ : IntegrableOn (fun z ↦ velGradNormSq (spatialVelGrad (u_r r) z))
            (Set.univ ×ˢ Set.Ioo 0 T) volume := by
          refine hlp_r.norm.integrable_sq.congr (.of_forall fun z ↦ ?_)
          dsimp only
          rw [PiLp.norm_sq_eq_of_L2, velGradNormSq_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          change ‖spatialVelGrad (u_r r) z i j‖ ^ 2 = spatialVelGrad (u_r r) z i j ^ 2
          rw [Real.norm_eq_abs, sq_abs]
        exact hQ.mono_set hQt_sub
      have hpair_int : IntegrableOn (fun z ↦ velGradPairing (spatialVelGrad (u_r r) z) (G z))
          (Set.univ ×ˢ Set.Ioo 0 t) volume := by
        refine integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ ?_
        have h1 : MemLp (fun z ↦ spatialVelGrad (u_r r) z i j) 2 μQ :=
          (memLp_piLp_iff.mp hlp_r) (i, j)
        have h2 : MemLp (fun z ↦ G z i j) 2 μQ := by
          refine (memLp_two_iff_integrable_sq (hG_meas i j)).mpr ?_
          refine hG_int.mono' ((hG_meas i j).pow 2) (.of_forall fun z ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
          exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i))
        exact (h1.integrable_mul h2).mono_measure (Measure.restrict_mono hQt_sub le_rfl)
      rw [← integral_const_mul, ← integral_sub (hpair_int.const_mul 2) (hG_int.mono_set hQt_sub)]
      refine setIntegral_mono_on ((hpair_int.const_mul 2).sub (hG_int.mono_set hQt_sub)) hGr_sq
        (MeasurableSet.univ.prod measurableSet_Ioo) fun z _ ↦ ?_
      exact velGradPairing_lsc_bound (spatialVelGrad (u_r r) z) (G z)
    -- Combine Part A and Part B with `hc_energy` and `hc_bdd`.
    have hAB_tend := hA_tend.add (hB_tend.const_mul 2)
    refine le_of_tendsto hAB_tend (.of_forall fun r ↦ ?_)
    have h1 := hA_le r
    have h2 := hB_le r
    have h3 := hc_energy (φ r) t ht
    have h4 := hc_bdd (φ r) 0 le_rfl
    linarith

end IncompressibleNavierStokes

end
