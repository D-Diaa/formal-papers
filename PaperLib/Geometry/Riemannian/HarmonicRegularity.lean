/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Smooth Elliptic Regularity for the Laplace–Beltrami Operator

Every `C²` solution `h` of the Poisson equation `Δ h = f` on an open subset `U` of a smooth
Riemannian manifold without boundary with `C^∞` right-hand side `f` is `C^∞` on `U`. In
particular, every `C²` harmonic function (`Δ h = 0`) is smooth.

The proof reduces locally in an extended chart at each `p ∈ U` to a uniformly elliptic
divergence-form equation with smooth coefficients
`-∑ᵢⱼ ∂ᵢ (ρ gⁱʲ ∂ⱼ h_c) = -(ρ f_c)`, applies interior `H^{k+2}` regularity and the Sobolev
embedding `W^{d+1+m, 2} ↪ C^m`, and concludes that `h` is `C^m` at `p` for every `m : ℕ`. No
compactness, Hausdorffness, or ambient manifold measure is assumed.

All results are proved under standard Lean axioms.

## Main declarations

- `Manifold.contMDiffOn_top_of_laplaceBeltrami_eq`: `C²` solutions of `Δ h = f` with `C^∞`
  data `f` on an open set `U` are `C^∞` on `U`.
- `Manifold.contMDiffOn_top_of_laplaceBeltrami_eq_zero`: `C²` harmonic functions on an open
  set `U` are `C^∞` on `U`.
- `Manifold.contMDiffAt_top_of_laplaceBeltrami_eq`: germ version of elliptic regularity at a
  point `p`.
- `Manifold.contMDiffAt_top_of_laplaceBeltrami_eq_zero`: germ version for harmonic functions.
- `Manifold.harmonic_quadratic_euclidean_witness`: joint satisfiability witness on
  `EuclideanSpace ℝ (Fin 2)` via `h(x) = x₀² - x₁²`.
-/

public section
noncomputable section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix
  RealInnerProductSpace Topology

namespace Manifold

/-! ### Coordinate model space and divergence-form chart coefficients -/

/-- Canonical continuous linear equivalence identifying `E` with `EuclideanSpace ℝ (Fin d)`
sending `Module.finBasis ℝ E` to `EuclideanSpace.basisFun`. -/
private def modelToEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equiv
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

private lemma modelToEuclidean_finBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (i : Fin (Module.finrank ℝ E)) :
    modelToEuclidean E (Module.finBasis ℝ E i) =
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i := by
  simp [modelToEuclidean]

private lemma modelToEuclidean_symm_basisFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (i : Fin (Module.finrank ℝ E)) :
    (modelToEuclidean E).symm (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i) =
      Module.finBasis ℝ E i := by
  simpa using (congrArg (modelToEuclidean E).symm
    (modelToEuclidean_finBasis (E := E) i)).symm

section LocalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The coordinate divergence-form coefficient `ρ(ξ) • G(ξ)⁻¹` in `modelToEuclidean E` chart
coordinates around `p`. -/
private def chartDivCoeff (p : M)
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  TauCeti.chartVolumeDensity (I := I) p
      ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) •
    chartInvGramMatrix (I := I) p
      ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))

omit [I.Boundaryless] in
/-- The coordinate divergence-form coefficient `a(ξ) = ρ(ξ) • G(ξ)⁻¹` is smooth and
uniformly elliptic on any ball compactly contained in the chart target. -/
private lemma chartCoeff_smooth_and_elliptic (p : M)
    {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ} (hr : 0 < r)
    (hcl : closedBall ξ₀ r ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    (∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ chartDivCoeff (I := I) p ξ i j) (closedBall ξ₀ r)) ∧
      ∃ lam Lam : ℝ, UniformlyEllipticOn (ball ξ₀ r) (chartDivCoeff (I := I) p) lam Lam := by
  let L := modelToEuclidean E
  let a := chartDivCoeff (I := I) p
  change (∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) (closedBall ξ₀ r)) ∧
    ∃ lam Lam : ℝ, UniformlyEllipticOn (ball ξ₀ r) a lam Lam
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  have hmem_base : ∀ ξ ∈ closedBall ξ₀ r,
      (extChartAt I p).symm (L.symm ξ) ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    intro ξ hξ
    have ht : L.symm ξ ∈ (extChartAt I p).target := hcl hξ
    have hs : (extChartAt I p).symm (L.symm ξ) ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target ht
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hs
  have hsymm_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun ξ ↦ (extChartAt I p).symm (L.symm ξ)) (closedBall ξ₀ r) :=
    (contMDiffOn_extChartAt_symm p).comp L.symm.contDiff.contMDiff.contMDiffOn hcl
  have hρ_cd : ContDiffOn ℝ ∞
      (fun ξ ↦ TauCeti.chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ)))
      (closedBall ξ₀ r) :=
    contMDiffOn_iff_contDiffOn.1
      ((TauCeti.contMDiffOn_chartVolumeDensity (I := I) p).comp hsymm_cd hmem_base)
  have hGinv_cd (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun ξ ↦ chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ)) i j)
      (closedBall ξ₀ r) :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chartInvGramMatrix_entry (I := I) p i j).comp hsymm_cd hmem_base)
  have ha_cd (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) (closedBall ξ₀ r) :=
    hρ_cd.mul (hGinv_cd i j)
  refine ⟨ha_cd, ?_⟩
  have ha_cont : ContinuousOn a (closedBall ξ₀ r) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn
  have hsum_cont : ContinuousOn (fun ξ ↦ ∑ i, ∑ j, |a ξ i j|) (closedBall ξ₀ r) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      continuous_abs.comp_continuousOn (ha_cd i j).continuousOn
  obtain ⟨M_up, hM_up⟩ :=
    ((isCompact_closedBall ξ₀ r).image_of_continuousOn hsum_cont).bddAbove
  have hM_bound (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (hξ : ξ ∈ closedBall ξ₀ r) (η ζ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      |η ⬝ᵥ (a ξ *ᵥ ζ)| ≤ max M_up 1 * ‖η‖ * ‖ζ‖ := by
    have hnorm := norm_matrixBilinearForm_le_sum_abs (a ξ)
    have hle : ∑ i, ∑ j, |a ξ i j| ≤ max M_up 1 :=
      (hM_up ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
    have h2 := (matrixBilinearForm (a ξ)).le_opNorm₂ η ζ
    rw [matrixBilinearForm_apply, Real.norm_eq_abs] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hnorm.trans hle) (norm_nonneg η)) (norm_nonneg ζ))
  by_cases hd : Module.finrank ℝ E = 0
  · refine ⟨1, max M_up 1, uniformlyEllipticOn_iff.mpr ⟨one_pos, le_max_right _ _,
      fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    have hv0 : v = 0 := by ext i; exact Fin.elim0 (hd ▸ i)
    simp [hv0]
  · have hpos_d : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    let e0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ ⟨0, hpos_d⟩
    have he0_sphere :
        e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 := by
      simp [e0]
    let K := closedBall ξ₀ r ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1
    have hK_comp : IsCompact K := (isCompact_closedBall ξ₀ r).prod (isCompact_sphere 0 1)
    have hK_ne : K.Nonempty := ⟨(ξ₀, e0), mem_closedBall_self hr.le, he0_sphere⟩
    let Q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun p' ↦ (a p'.1).toQuadraticForm' p'.2
    have hQ_cont : ContinuousOn Q K := by
      have h1 : ContinuousOn (fun p' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
            matrixBilinearForm (a p'.1) p'.2 p'.2) K := by
        have hmat : ContinuousOn (fun p' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ matrixBilinearForm (a p'.1)) K :=
          continuous_matrixBilinearForm.comp_continuousOn
            (ha_cont.comp continuousOn_fst (fun _ h ↦ h.1))
        exact (hmat.clm_apply continuousOn_snd).clm_apply continuousOn_snd
      refine h1.congr fun p' _ ↦ ?_
      simp [Q, matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply]
    obtain ⟨⟨ξ_min, v_min⟩, hmin_mem, hmin⟩ := hK_comp.exists_isMinOn hK_ne hQ_cont
    have hlam_pos : 0 < Q (ξ_min, v_min) := by
      have hρ_pos :
          0 < TauCeti.chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ_min)) :=
        TauCeti.chartVolumeDensity_pos p (hmem_base ξ_min hmin_mem.1)
      have hG_pd :
          (chartGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ_min))).PosDef :=
        posDef_chartGramMatrix p (hmem_base ξ_min hmin_mem.1)
      have hGinv_pd :
          (chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ_min))).PosDef := by
        rw [chartInvGramMatrix_def]
        exact hG_pd.inv
      have hv_ne : v_min ≠ 0 := by
        intro h0
        have := hmin_mem.2
        simp [h0] at this
      have hv_ne' : v_min.ofLp ≠ 0 := fun h0 ↦ hv_ne (WithLp.ofLp_injective 2 h0)
      have hquad : 0 < dotProduct (star v_min.ofLp)
          ((chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ_min))) *ᵥ
            v_min.ofLp) :=
        hGinv_pd.dotProduct_mulVec_pos hv_ne'
      simp only [star_trivial] at hquad
      have hQeq : Q (ξ_min, v_min) =
          TauCeti.chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ_min)) *
            dotProduct v_min.ofLp
              ((chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ_min))) *ᵥ
                v_min.ofLp) := by
        simp [Q, a, chartDivCoeff, L, Matrix.toQuadraticForm'_apply]
      rw [hQeq]
      exact mul_pos hρ_pos hquad
    let lam := min (Q (ξ_min, v_min)) 1
    have hlam : 0 < lam := lt_min hlam_pos one_pos
    refine ⟨lam, max M_up 1, uniformlyEllipticOn_iff.mpr
      ⟨hlam, (min_le_right _ _).trans (le_max_right _ _),
        fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u_unit : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := ‖v‖⁻¹ • v
      have hu_mem : (ξ, u_unit) ∈ K := ⟨ball_subset_closedBall hξ, by
        simp [u_unit, norm_smul, hvn.ne']⟩
      have hle_min : lam ≤ Q (ξ, u_unit) := (min_le_left _ _).trans (hmin hu_mem)
      have hscale : Q (ξ, u_unit) = (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v := by
        simp only [Q, u_unit, Matrix.toQuadraticForm'_apply, WithLp.ofLp_smul,
          Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        field_simp [hvn.ne']
      rw [hscale] at hle_min
      have hmul := mul_le_mul_of_nonneg_right hle_min (sq_nonneg ‖v‖)
      have hcancel :
          (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v * ‖v‖ ^ 2 =
            (a ξ).toQuadraticForm' v := by
        field_simp [hvn.ne']
      linarith

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Express the coordinate flux `a(ξ) *ᵥ ∇ h_c(ξ)` in terms of the chart-local frame
coefficients of `mgradient I h`. -/
private lemma chartDivCoeff_mulVec_gradient_eq (p : M) {U : Set M} (hU : IsOpen U)
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) 2 h U)
    {ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (ht : (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (hyU : (extChartAt I p).symm ((modelToEuclidean E).symm ξ) ∈ U)
    (k : Fin (Module.finrank ℝ E)) :
    let L := modelToEuclidean E
    let y := (extChartAt I p).symm (L.symm ξ)
    (chartDivCoeff (I := I) p ξ *ᵥ
      (∇ (fun ξ' ↦ h ((extChartAt I p).symm (L.symm ξ'))) ξ).ofLp) k =
      TauCeti.chartVolumeDensity (I := I) p y *
        (trivializationAt E (TangentSpace I) p).localFrameCoeff I
          (Module.finBasis ℝ E) k y (mgradient I h y) := by
  intro L y
  have hy_src : y ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target ht
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy_src
  have hh_at : ContMDiffAt I 𝓘(ℝ) 2 h y := hh.contMDiffAt (hU.mem_nhds hyU)
  have hh_diff : MDifferentiableAt I 𝓘(ℝ) h y := hh_at.mdifferentiableAt (by norm_num)
  have hgrad_coord (j : Fin (Module.finrank ℝ E)) :
      ∇ (fun ξ' ↦ h ((extChartAt I p).symm (L.symm ξ'))) ξ j =
        mvfderiv I h y (chartLocalFrame (I := I) p j y) := by
    have hgrad_fderiv :
        ∇ (fun ξ' ↦ h ((extChartAt I p).symm (L.symm ξ'))) ξ j =
          fderiv ℝ (fun ξ' ↦ h ((extChartAt I p).symm (L.symm ξ'))) ξ
            (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j) := by
      have h1 : ⟪∇ (fun ξ' ↦ h ((extChartAt I p).symm (L.symm ξ'))) ξ,
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j⟫_ℝ =
          ∇ (fun ξ' ↦ h ((extChartAt I p).symm (L.symm ξ'))) ξ j := by
        rw [real_inner_comm, EuclideanSpace.basisFun_inner]
      rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
    have hhc : DifferentiableAt ℝ (h ∘ (extChartAt I p).symm) (extChartAt I p y) := by
      have hty : extChartAt I p y ∈ (extChartAt I p).target := by
        dsimp only [y]
        rwa [(extChartAt I p).right_inv ht]
      have hcd_symm : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I p).symm (extChartAt I p y) :=
        ((contMDiffOn_extChartAt_symm p).of_le (n := ∞) (by norm_num)).contMDiffAt
          ((isOpen_extChartAt_target p).mem_nhds hty)
      have hy_ext_src : y ∈ (extChartAt I p).source := (extChartAt I p).map_target ht
      have hh_at' : ContMDiffAt I 𝓘(ℝ) 2 h ((extChartAt I p).symm (extChartAt I p y)) := by
        rwa [(extChartAt I p).left_inv hy_ext_src]
      have hcd : ContDiffAt ℝ 2 (h ∘ (extChartAt I p).symm) (extChartAt I p y) :=
        contMDiffAt_iff_contDiffAt.1 (hh_at'.comp (extChartAt I p y) hcd_symm)
      exact hcd.differentiableAt (by norm_num)
    have hξeq : L.symm ξ = extChartAt I p y := ((extChartAt I p).right_inv ht).symm
    have hcomp := ((hξeq ▸ hhc.hasFDerivAt).comp ξ L.symm.hasFDerivAt).fderiv
    have hfun : (fun ξ' ↦ h ((extChartAt I p).symm (L.symm ξ'))) =
        (h ∘ (extChartAt I p).symm) ∘ L.symm := rfl
    rw [hgrad_fderiv, hfun, hcomp, ContinuousLinearMap.comp_apply, hξeq,
      mvfderiv_chartLocalFrame p hy_src hh_diff j]
    exact congrArg _ (modelToEuclidean_symm_basisFun (E := E) j)
  have hmgrad_exp :
      mgradient I h y =
        ∑ i, ((chartInvGramMatrix (I := I) p y *ᵥ
          (∇ (fun ξ' ↦ h ((extChartAt I p).symm (L.symm ξ'))) ξ).ofLp) i) •
            chartLocalFrame (I := I) p i y := by
    rw [mgradient_def, rieszDual_eq_sum_chartLocalFrame (I := I) p hy_src]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    ext j
    exact (hgrad_coord j).symm
  have hcoeff_eq :
      (trivializationAt E (TangentSpace I) p).localFrameCoeff I
          (Module.finBasis ℝ E) k y (mgradient I h y) =
        (chartInvGramMatrix (I := I) p y *ᵥ
          (∇ (fun ξ' ↦ h ((extChartAt I p).symm (L.symm ξ'))) ξ).ofLp) k := by
    conv_lhs => rw [hmgrad_exp]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, chartLocalFrame_def,
      localFrameCoeff_localFrame (I := I) (Module.finBasis ℝ E) hy_base, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hcoeff_eq]
  simp [chartDivCoeff, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, y, L]

/-- Integrating by parts in extended chart coordinates shows that a `C²` solution of
`Δ h = f` satisfies the divergence-form weak PDE against every test function on `B`. -/
private lemma chart_weak_eq_of_laplaceBeltrami_eq (p : M) {U : Set M} (hU : IsOpen U)
    {h f : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) 2 h U)
    (heq : ∀ x ∈ U, laplaceBeltrami I h x = f x)
    {r : ℝ}
    (hcl : closedBall ((modelToEuclidean E) (extChartAt I p p)) r ⊆
      (modelToEuclidean E).symm ⁻¹' ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U))
    {u_W : TauCeti.W1p volume (⟨ball ((modelToEuclidean E) (extChartAt I p p)) r, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 2}
    (hu_grad : TauCeti.W1p.gradient u_W =ᵐ[volume.restrict
      (ball ((modelToEuclidean E) (extChartAt I p p)) r)]
        ∇ (fun ξ ↦ h ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))))
    (φ : 𝓓((⟨ball ((modelToEuclidean E) (extChartAt I p p)) r, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))), ℝ)) :
    let L := modelToEuclidean E
    let ξ₀ := L (extChartAt I p p)
    let B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball ξ₀ r, isOpen_ball⟩
    let ρ_c : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun ξ ↦ TauCeti.chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ))
    let f_c : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun ξ ↦ f ((extChartAt I p).symm (L.symm ξ))
    energyFormH1 (chartDivCoeff (I := I) p) 0 0 u_W
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ ξ in B, (-(ρ_c ξ * f_c ξ)) * φ ξ := by
  intro L ξ₀ B ρ_c f_c
  let Uc : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    L.symm ⁻¹' ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U)
  have hUc_open : IsOpen Uc := by
    refine IsOpen.preimage L.symm.continuous ?_
    exact (continuousOn_extChartAt_symm p).isOpen_inter_preimage
      (isOpen_extChartAt_target p) hU
  let y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M :=
    fun ξ ↦ (extChartAt I p).symm (L.symm ξ)
  let tr := trivializationAt E (TangentSpace I) p
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by norm_num; infer_instance
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
  have hy_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞ y Uc :=
    (contMDiffOn_extChartAt_symm p).comp L.symm.contDiff.contMDiff.contMDiffOn
      (fun _ hξ ↦ hξ.1)
  let G_k : Fin (Module.finrank ℝ E) → M → ℝ := fun k z ↦
    TauCeti.chartVolumeDensity (I := I) p z *
      tr.localFrameCoeff I (Module.finBasis ℝ E) k z (mgradient I h z)
  let F_k : Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun k ξ ↦ G_k k (y ξ)
  have hy_props : ∀ ξ ∈ Uc, L.symm ξ ∈ (extChartAt I p).target ∧
      y ξ ∈ U ∧ y ξ ∈ (chartAt H p).source ∧ y ξ ∈ tr.baseSet := by
    intro ξ hξ
    have ht : L.symm ξ ∈ (extChartAt I p).target := hξ.1
    have hsrc : y ξ ∈ (chartAt H p).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I p).map_target ht
    have hbase : y ξ ∈ tr.baseSet := by
      simpa [tr, TangentBundle.trivializationAt_baseSet] using hsrc
    exact ⟨ht, hξ.2, hsrc, hbase⟩
  have hmgrad_cd (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hξ : ξ ∈ Uc) :
      ContMDiffAt I I.tangent 1
        (fun z ↦ (⟨z, mgradient I h z⟩ : TangentBundle I M)) (y ξ) := by
    have hh_at : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) h (y ξ) := by
      simpa only [one_add_one_eq_two] using hh.contMDiffAt (hU.mem_nhds (hy_props ξ hξ).2.1)
    exact contMDiffAt_mgradient (I := I) (n := 1) hh_at
  have hGk_cd (k : Fin (Module.finrank ℝ E)) (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (hξ : ξ ∈ Uc) : ContMDiffAt I 𝓘(ℝ) 1 (G_k k) (y ξ) := by
    have hbase := (hy_props ξ hξ).2.2.2
    have hρ_at : ContMDiffAt I 𝓘(ℝ) 1 (TauCeti.chartVolumeDensity (I := I) p) (y ξ) :=
      ((TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 1) p).contMDiffAt
        (tr.open_baseSet.mem_nhds hbase))
    have hcoeff_at : ContMDiffAt I 𝓘(ℝ) 1
        (fun z ↦ tr.localFrameCoeff I (Module.finBasis ℝ E) k z (mgradient I h z)) (y ξ) :=
      contMDiffAt_localFrameCoeff (Module.finBasis ℝ E) hbase (hmgrad_cd ξ hξ) k
    exact hρ_at.mul hcoeff_at
  have hFk_cdOn (k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ 1 (F_k k) Uc := by
    rw [← contMDiffOn_iff_contDiffOn]
    intro ξ hξ
    exact ((hGk_cd k ξ hξ).comp ξ ((hy_cd.contMDiffAt (hUc_open.mem_nhds hξ)).of_le
      (by simp))).contMDiffWithinAt
  have hFk_div (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hξ : ξ ∈ Uc) :
      ∑ k, fderiv ℝ (F_k k) ξ
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) =
        ρ_c ξ * f_c ξ := by
    obtain ⟨ht, hyU, hy_src, hy_base⟩ := hy_props ξ hξ
    have hterm (k : Fin (Module.finrank ℝ E)) :
        fderiv ℝ (F_k k) ξ (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) =
          mvfderiv I (G_k k) (y ξ) (chartLocalFrame (I := I) p k (y ξ)) := by
      have hGk_diff : MDifferentiableAt I 𝓘(ℝ) (G_k k) (y ξ) :=
        (hGk_cd k ξ hξ).mdifferentiableAt one_ne_zero
      have hGkc : DifferentiableAt ℝ (G_k k ∘ (extChartAt I p).symm)
          (extChartAt I p (y ξ)) := by
        have hty : extChartAt I p (y ξ) ∈ (extChartAt I p).target := by
          dsimp only [y]
          rwa [(extChartAt I p).right_inv ht]
        have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I p).symm
            (extChartAt I p (y ξ)) :=
          ((contMDiffOn_extChartAt_symm p).of_le (n := ∞) (by norm_num)).contMDiffAt
            ((isOpen_extChartAt_target p).mem_nhds hty)
        have hy_ext_src : y ξ ∈ (extChartAt I p).source := (extChartAt I p).map_target ht
        have hG_at : ContMDiffAt I 𝓘(ℝ) 1 (G_k k) ((extChartAt I p).symm
            (extChartAt I p (y ξ))) := by
          rw [(extChartAt I p).left_inv hy_ext_src]
          exact hGk_cd k ξ hξ
        exact (contMDiffAt_iff_contDiffAt.1 (hG_at.comp (extChartAt I p (y ξ))
          hsymm_at)).differentiableAt one_ne_zero
      have hξeq : L.symm ξ = extChartAt I p (y ξ) := ((extChartAt I p).right_inv ht).symm
      have hcomp := ((hξeq ▸ hGkc.hasFDerivAt).comp ξ L.symm.hasFDerivAt).fderiv
      have hfun : F_k k = (G_k k ∘ (extChartAt I p).symm) ∘ L.symm := rfl
      rw [hfun, hcomp, ContinuousLinearMap.comp_apply, hξeq,
        mvfderiv_chartLocalFrame p hy_src hGk_diff k]
      exact congrArg _ (modelToEuclidean_symm_basisFun (E := E) k)
    simp_rw [hterm]
    have hmgrad_mdiff : MDiffAt (T% (mgradient I h)) (y ξ) :=
      (hmgrad_cd ξ hξ).mdifferentiableAt one_ne_zero
    have hdiv := TauCeti.chartVolumeDensity_mul_divergence (I := I) p hy_base hmgrad_mdiff
    rw [← laplaceBeltrami_def, heq (y ξ) hyU] at hdiv
    exact hdiv.symm
  -- Integration by parts for `ψ_k ξ := φ ξ * F_k ξ`.
  have hB_sub_Uc : (B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ⊆ Uc :=
    ball_subset_closedBall.trans hcl
  have hsupp_sub_Uc : tsupport (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ⊆ Uc :=
    φ.tsupport_subset.trans hB_sub_Uc
  let A_k : Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun k ξ ↦ ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ k * F_k k ξ
  let C_k : Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun k ξ ↦ φ ξ * fderiv ℝ (F_k k) ξ
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
  have hAk_int (k : Fin (Module.finrank ℝ E)) :
      IntegrableOn (A_k k) (B : Set _) volume := by
    have hcont : Continuous (A_k k) := by
      rw [continuous_iff_continuousAt]
      intro ξ
      by_cases hξ : ξ ∈ Uc
      · have hgrad_φ : Continuous (fun η ↦
            ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) η k) := by
          have hcont_f : Continuous (fun η ↦
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) η
                (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)) :=
            (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
          refine hcont_f.congr fun η ↦ ?_
          have h1 : ⟪∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) η,
              EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k⟫_ℝ =
              ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) η k := by
            rw [real_inner_comm, EuclideanSpace.basisFun_inner]
          rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
        exact (hgrad_φ.continuousAt).mul
          ((hFk_cdOn k).contDiffAt (hUc_open.mem_nhds hξ)).continuousAt
      · have hnot : ξ ∉ tsupport (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :=
          fun h ↦ hξ (hsupp_sub_Uc h)
        have hev : A_k k =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with η hη
          have hφ0 : (φ : EuclideanSpace ℝ _ → ℝ) =ᶠ[𝓝 η] 0 :=
            notMem_tsupport_iff_eventuallyEq.1 hη
          dsimp only [A_k]
          rw [gradient, show fderiv ℝ (φ : EuclideanSpace ℝ _ → ℝ) η = 0 from by
            simpa using hφ0.fderiv_eq]
          simp
        exact continuousAt_const.congr hev.symm
    have hcomp : HasCompactSupport (A_k k) := by
      refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact ?_
      intro ξ hξ
      by_contra hnot
      have hφ0 : (φ : EuclideanSpace ℝ _ → ℝ) =ᶠ[𝓝 ξ] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 hnot
      apply hξ
      dsimp only [A_k]
      rw [gradient, show fderiv ℝ (φ : EuclideanSpace ℝ _ → ℝ) ξ = 0 from by
        simpa using hφ0.fderiv_eq]
      simp
    exact (hcont.integrable_of_hasCompactSupport hcomp).integrableOn
  have hCk_int (k : Fin (Module.finrank ℝ E)) :
      IntegrableOn (C_k k) (B : Set _) volume := by
    have hcont : Continuous (C_k k) := by
      rw [continuous_iff_continuousAt]
      intro ξ
      by_cases hξ : ξ ∈ Uc
      · have hF' : ContinuousAt (fun η ↦ fderiv ℝ (F_k k) η
            (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)) ξ :=
          (((hFk_cdOn k).continuousOn_fderiv_of_isOpen hUc_open le_rfl).clm_apply
            continuousOn_const).continuousAt (hUc_open.mem_nhds hξ)
        exact φ.continuous.continuousAt.mul hF'
      · have hnot : ξ ∉ tsupport (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :=
          fun h ↦ hξ (hsupp_sub_Uc h)
        have hev : C_k k =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with η hη
          dsimp only [C_k]
          rw [hη, Pi.zero_apply, zero_mul]
        exact continuousAt_const.congr hev.symm
    have hcomp : HasCompactSupport (C_k k) := by
      refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact ?_
      intro ξ hξ
      by_contra hnot
      apply hξ
      dsimp only [C_k]
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    exact (hcont.integrable_of_hasCompactSupport hcomp).integrableOn
  have hIBP (k : Fin (Module.finrank ℝ E)) :
      (∫ ξ in B, A_k k ξ) + (∫ ξ in B, C_k k ξ) = 0 := by
    let ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun ξ ↦ φ ξ * F_k k ξ
    have hψ_cd : ContDiff ℝ 1 ψ := by
      rw [contDiff_iff_contDiffAt]
      intro ξ
      by_cases hξ : ξ ∈ Uc
      · exact (φ.contDiff.contDiffAt.of_le (by simp)).mul
          ((hFk_cdOn k).contDiffAt (hUc_open.mem_nhds hξ))
      · have hnot : ξ ∉ tsupport (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :=
          fun h ↦ hξ (hsupp_sub_Uc h)
        have hev : ψ =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with η hη
          dsimp only [ψ]
          rw [hη, Pi.zero_apply, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hψ_comp : HasCompactSupport ψ := φ.hasCompactSupport.mul_right
    have hzero : ∫ ξ, fderiv ℝ ψ ξ
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) = 0 :=
      TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable countable_empty
        hψ_cd.continuous hψ_comp (fun ξ _ ↦ (hψ_cd.differentiable one_ne_zero ξ).hasFDerivAt)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
    have hzero_B : ∫ ξ in B, fderiv ℝ ψ ξ
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact hzero
      · intro ξ hξB
        have hnot : ξ ∉ tsupport (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :=
          fun h ↦ hξB (φ.tsupport_subset h)
        have hev : ψ =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with η hη
          dsimp only [ψ]
          rw [hη, Pi.zero_apply, zero_mul]
        rw [hev.fderiv_eq]
        simp
    have hderiv_on_B : ∀ ξ ∈ (B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
        fderiv ℝ ψ ξ (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) =
          A_k k ξ + C_k k ξ := by
      intro ξ hξB
      have hφ_diff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ _ → ℝ) ξ :=
        φ.contDiff.differentiable (by simp) ξ
      have hF_diff : DifferentiableAt ℝ (F_k k) ξ :=
        ((hFk_cdOn k).contDiffAt (hUc_open.mem_nhds (hB_sub_Uc hξB))).differentiableAt
          one_ne_zero
      have hmul := (hφ_diff.hasFDerivAt.mul hF_diff.hasFDerivAt).fderiv
      have hgrad : ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ k =
          fderiv ℝ (φ : EuclideanSpace ℝ _ → ℝ) ξ
            (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) := by
        have h1 : ⟪∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ,
            EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k⟫_ℝ =
            ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ k := by
          rw [real_inner_comm, EuclideanSpace.basisFun_inner]
        rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
      have hmul_apply := congrArg (fun T : EuclideanSpace ℝ _ →L[ℝ] ℝ ↦
        T (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)) hmul
      simp only [add_apply, smul_apply, smul_eq_mul] at hmul_apply
      rw [show (φ : EuclideanSpace ℝ _ → ℝ) * F_k k = ψ from rfl] at hmul_apply
      dsimp only [A_k, C_k]
      rw [hmul_apply, ← hgrad]
      ring
    rw [setIntegral_congr_fun B.isOpen.measurableSet hderiv_on_B,
      integral_add (hAk_int k) (hCk_int k)] at hzero_B
    exact hzero_B
  have hsum_zero :
      (∑ k, ∫ ξ in B, A_k k ξ) + (∑ k, ∫ ξ in B, C_k k ξ) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ hIBP k
  have hE_eq : energyFormH1 (chartDivCoeff (I := I) p) 0 0 u_W
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
      ∑ k, ∫ ξ in B, A_k k ξ := by
    rw [energyFormH1_zero_zero_eq_setIntegral, ← integral_finsetSum _ fun k _ ↦ hAk_int k]
    have hφ_grad : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[
        volume.restrict (B : Set _)]
        ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ
    refine integral_congr_ae ?_
    filter_upwards [hu_grad, hφ_grad, ae_restrict_mem B.isOpen.measurableSet] with ξ hgu hgφ hξB
    rw [matrixBilinearForm_apply, hgφ, hgu]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact chartDivCoeff_mulVec_gradient_eq p hU hh (hB_sub_Uc hξB).1 (hB_sub_Uc hξB).2 k
  have hRHS_eq :
      (∑ k, ∫ ξ in B, C_k k ξ) = ∫ ξ in B, (ρ_c ξ * f_c ξ) * φ ξ := by
    rw [← integral_finsetSum _ fun k _ ↦ hCk_int k]
    refine setIntegral_congr_fun B.isOpen.measurableSet fun ξ hξB ↦ ?_
    dsimp only [C_k]
    rw [← Finset.mul_sum, hFk_div ξ (hB_sub_Uc hξB), mul_comm]
  rw [← hE_eq, hRHS_eq] at hsum_zero
  calc
    energyFormH1 (chartDivCoeff (I := I) p) 0 0 u_W
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)
        = -(∫ ξ in B, (ρ_c ξ * f_c ξ) * φ ξ) := eq_neg_of_add_eq_zero_left hsum_zero
    _ = ∫ ξ in B, (-(ρ_c ξ * f_c ξ)) * φ ξ := by
        rw [← integral_neg]
        refine setIntegral_congr_fun B.isOpen.measurableSet fun ξ _ ↦ ?_
        ring

/-- Finite-order elliptic regularity at a point: if `h` is `C²` and `f` is `C^(d + 1 + m)` on
an open neighborhood `U` of `p` with `Δ h = f` on `U`, then `h` is `C^m` at `p`. -/
private lemma contMDiffAt_nat_of_laplaceBeltrami_eq {U : Set M} (hU : IsOpen U) {p : M}
    (hpU : p ∈ U) {h f : M → ℝ} (m : ℕ) (hh : ContMDiffOn I 𝓘(ℝ) 2 h U)
    (hf : ContMDiffOn I 𝓘(ℝ) ((Module.finrank ℝ E + 1 + m : ℕ) : ℕ∞ω) f U)
    (heq : ∀ x ∈ U, laplaceBeltrami I h x = f x) :
    ContMDiffAt I 𝓘(ℝ) (m : ℕ∞ω) h p := by
  let d := Module.finrank ℝ E
  let k := d + 1 + m
  let L := modelToEuclidean E
  let ξ₀ := L (extChartAt I p p)
  let Uc : Set (EuclideanSpace ℝ (Fin d)) :=
    L.symm ⁻¹' ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U)
  have hUc_open : IsOpen Uc :=
    IsOpen.preimage L.symm.continuous
      ((continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hU)
  have hξ₀ : ξ₀ ∈ Uc := by
    refine ⟨?_, ?_⟩
    · simp [ξ₀, L.symm_apply_apply]
    · simpa [ξ₀, L.symm_apply_apply, extChartAt_to_inv] using hpU
  obtain ⟨r, hr, hcl⟩ := nhds_basis_closedBall.mem_iff.1 (hUc_open.mem_nhds hξ₀)
  let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball ξ₀ r, isOpen_ball⟩
  let y : EuclideanSpace ℝ (Fin d) → M := fun ξ ↦ (extChartAt I p).symm (L.symm ξ)
  let h_c : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ h (y ξ)
  let f_c : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ f (y ξ)
  let ρ_c : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ TauCeti.chartVolumeDensity (I := I) p (y ξ)
  let a := chartDivCoeff (I := I) p
  have hcl_target : closedBall ξ₀ r ⊆ L.symm ⁻¹' (extChartAt I p).target :=
    fun ξ hξ ↦ (hcl hξ).1
  obtain ⟨ha_cd, lam, Lam, ha_ell⟩ := chartCoeff_smooth_and_elliptic (I := I) p hr hcl_target
  have ha_cd_B : ∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) B :=
    fun i j ↦ (ha_cd i j).mono ball_subset_closedBall
  have hBcl : closure (B : Set _) ⊆ closedBall ξ₀ r := closure_ball_subset_closedBall
  have ha_memLp : MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn
      ((isCompact_closedBall ξ₀ r).of_isClosed_subset isClosed_closure hBcl)
      ((continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
        (ha_cd i j).continuousOn).mono hBcl)
      continuousOn_const continuousOn_const
  have hy_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ∞ y Uc :=
    (contMDiffOn_extChartAt_symm p).comp L.symm.contDiff.contMDiff.contMDiffOn
      (fun _ hξ ↦ hξ.1)
  have hh_c : ContDiffOn ℝ 2 h_c Uc :=
    contMDiffOn_iff_contDiffOn.1 (hh.comp (hy_cd.of_le (by simp)) (fun _ hξ ↦ hξ.2))
  obtain ⟨u_W, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := B) (p := 2) hUc_open (hh_c.of_le (by norm_num))
      (isCompact_closedBall ξ₀ r) ball_subset_closedBall hcl
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  have hρ_cd : ContDiffOn ℝ ∞ ρ_c Uc := by
    refine contMDiffOn_iff_contDiffOn.1
      ((TauCeti.contMDiffOn_chartVolumeDensity (I := I) p).comp hy_cd fun ξ hξ ↦ ?_)
    have hs : y ξ ∈ (extChartAt I p).source := (extChartAt I p).map_target hξ.1
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hs
  have hf_c : ContDiffOn ℝ (k : ℕ∞ω) f_c Uc :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp (hy_cd.of_le (by simp)) (fun _ hξ ↦ hξ.2))
  have hnegρf_cd : ContDiffOn ℝ k (fun ξ ↦ -(ρ_c ξ * f_c ξ)) Uc :=
    ((hρ_cd.of_le (by simp)).mul hf_c).neg
  obtain ⟨F, hF_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := B) (p := 2) k hUc_open hnegρf_cd (isCompact_closedBall ξ₀ r)
    ball_subset_closedBall hcl
  have hweak_test : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 a 0 0 u_W (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ ξ in B, TauCeti.Wkp.value k F ξ * φ ξ := by
    intro φ
    rw [chart_weak_eq_of_laplaceBeltrami_eq p hU hh heq hcl hu_grad φ]
    refine integral_congr_ae ?_
    filter_upwards [hF_ae] with ξ hξF
    rw [hξF]
  have hweak_all : ∀ v : TauCeti.W1p0 volume B 2,
      energyFormH1 a 0 0 u_W (v : TauCeti.W1p volume B 2) =
        ∫ ξ in B, TauCeti.Wkp.value k F ξ * TauCeti.W1p.value (v : TauCeti.W1p volume B 2) ξ :=
    (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction ha_memLp
      (TauCeti.Wkp.value k F) u_W).2 hweak_test
  let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball ξ₀ (r / 2), isOpen_ball⟩
  have hVcl : closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ B :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  have hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isCompact_closedBall ξ₀ (r / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hVB : V ≤ B := subset_closure.trans hVcl
  obtain ⟨U_reg, hU_reg⟩ := ha_ell.exists_value_eq_value_restrictL_of_contDiffOn
    ha_cd_B contDiffOn_const contDiffOn_const k hweak_all hV_comp hVcl
  let U' : TauCeti.Wkp volume V 2 (d + 1 + m) :=
    TauCeti.Wkp.lowerOrder (d + 1 + m) (TauCeti.Wkp.lowerOrder (d + 1 + m + 1) U_reg)
  have hU'_val : TauCeti.Wkp.value (d + 1 + m) U' =
      TauCeti.W1p.value (TauCeti.W1p.restrictL hVB u_W) := by
    change TauCeti.Wkp.value (d + 1 + m) (TauCeti.Wkp.lowerOrder (d + 1 + m)
      (TauCeti.Wkp.lowerOrder (d + 1 + m + 1) U_reg)) = _
    rw [← TauCeti.Wkp.value_succ, ← TauCeti.Wkp.value_succ]
    exact hU_reg
  have hk_dim : finrank ℝ (EuclideanSpace ℝ (Fin d)) < 2 * (d + 1) := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨g, hg_cd, hg_ae⟩ := TauCeti.Wkp.exists_contDiffOn_ae_eq hk_dim m U'
  have hhc_ae_g : h_c =ᵐ[volume.restrict (V : Set _)] g := by
    have h1 := (TauCeti.W1p.value_restrictL_ae hVB u_W).trans
      (ae_restrict_of_ae_restrict_of_subset hVB hu_val)
    rw [← hU'_val] at h1
    exact h1.symm.trans hg_ae
  have hV_sub_Uc : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ Uc :=
    (SetLike.coe_subset_coe.mpr hVB).trans (ball_subset_closedBall.trans hcl)
  have hEq : EqOn h_c g (V : Set _) := Measure.eqOn_open_of_ae_eq hhc_ae_g V.isOpen
    ((hh_c.continuousOn).mono hV_sub_Uc) hg_cd.continuousOn
  have hhc_cd_V : ContDiffOn ℝ m h_c (V : Set _) := hg_cd.congr hEq
  have hhc_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) (m : ℕ∞ω) h_c ξ₀ :=
    contMDiffAt_iff_contDiffAt.2 (hhc_cd_V.contDiffAt (V.isOpen.mem_nhds (mem_ball_self
      (half_pos hr))))
  have hchart_at : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun x ↦ L (extChartAt I p x)) p :=
    (L.contDiff.contMDiff.contMDiffAt (x := extChartAt I p p)).comp p
      (contMDiffAt_extChartAt (I := I))
  have hchart_m : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (m : ℕ∞ω)
      (fun x ↦ L (extChartAt I p x)) p :=
    hchart_at.of_le (by simp : ((m : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hcomp_at : ContMDiffAt I 𝓘(ℝ) (m : ℕ∞ω) (fun x ↦ h_c (L (extChartAt I p x))) p :=
    hhc_at.comp (g := h_c) p hchart_m
  refine hcomp_at.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p] with x hx
  dsimp only [h_c, y]
  rw [L.symm_apply_apply, (extChartAt I p).left_inv hx]

end LocalRegularity

/-! ### Main elliptic regularity theorems -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Germ smooth elliptic regularity for the Laplace–Beltrami operator.**
If `h` is `C²` at `p`, `f` is `C^∞` at `p`, and `Δ h = f` near `p`, then `h` is `C^∞` at `p`. -/
theorem contMDiffAt_top_of_laplaceBeltrami_eq {p : M} {h f : M → ℝ}
    (hh : ContMDiffAt I 𝓘(ℝ) 2 h p) (hf : ContMDiffAt I 𝓘(ℝ) ∞ f p)
    (heq : ∀ᶠ x in 𝓝 p, laplaceBeltrami I h x = f x) :
    ContMDiffAt I 𝓘(ℝ) ∞ h p := by
  rw [contMDiffAt_iff_nat]
  intro m _
  obtain ⟨U₁, hU₁_nhds, hU₁⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hh
  have hf_k : ContMDiffAt I 𝓘(ℝ) ((Module.finrank ℝ E + 1 + m : ℕ) : ℕ∞ω) f p :=
    hf.of_le (by simp)
  have hkne : ((Module.finrank ℝ E + 1 + m : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by
    exact_mod_cast ENat.natCast_ne_top (Module.finrank ℝ E + 1 + m)
  obtain ⟨U₂, hU₂_nhds, hU₂⟩ := (contMDiffAt_iff_contMDiffOn_nhds hkne).1 hf_k
  have hmem : U₁ ∩ U₂ ∩ {x | laplaceBeltrami I h x = f x} ∈ 𝓝 p :=
    Filter.inter_mem (Filter.inter_mem hU₁_nhds hU₂_nhds) heq
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.1 hmem
  exact contMDiffAt_nat_of_laplaceBeltrami_eq hU_open hpU m
    (hU₁.mono (hU_sub.trans (inter_subset_left.trans inter_subset_left)))
    (hU₂.mono (hU_sub.trans (inter_subset_left.trans inter_subset_right)))
    (fun x hx ↦ (hU_sub hx).2)

/-- **Germ smooth regularity for harmonic functions.**
If `h` is `C²` at `p` and `Δ h = 0` near `p`, then `h` is `C^∞` at `p`. -/
theorem contMDiffAt_top_of_laplaceBeltrami_eq_zero {p : M} {h : M → ℝ}
    (hh : ContMDiffAt I 𝓘(ℝ) 2 h p)
    (heq : ∀ᶠ x in 𝓝 p, laplaceBeltrami I h x = 0) :
    ContMDiffAt I 𝓘(ℝ) ∞ h p :=
  contMDiffAt_top_of_laplaceBeltrami_eq hh contMDiffAt_const heq

/-- **Smooth elliptic regularity for the Laplace–Beltrami operator on open sets.**
If `h` is `C²` on an open set `U`, `f` is `C^∞` on `U`, and `Δ h = f` on `U`, then `h` is
`C^∞` on `U`. -/
theorem contMDiffOn_top_of_laplaceBeltrami_eq {U : Set M} (hU : IsOpen U) {h f : M → ℝ}
    (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (heq : ∀ x ∈ U, laplaceBeltrami I h x = f x) :
    ContMDiffOn I 𝓘(ℝ) ∞ h U := fun _ hpU ↦
  (contMDiffAt_top_of_laplaceBeltrami_eq (hh.contMDiffAt (hU.mem_nhds hpU))
    (hf.contMDiffAt (hU.mem_nhds hpU))
    (Filter.eventually_of_mem (hU.mem_nhds hpU) heq)).contMDiffWithinAt

/-- **Smooth regularity for harmonic functions on open sets.**
If `h` is `C²` on an open set `U` and `Δ h = 0` on `U`, then `h` is `C^∞` on `U`. -/
theorem contMDiffOn_top_of_laplaceBeltrami_eq_zero {U : Set M} (hU : IsOpen U) {h : M → ℝ}
    (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) (heq : ∀ x ∈ U, laplaceBeltrami I h x = 0) :
    ContMDiffOn I 𝓘(ℝ) ∞ h U :=
  contMDiffOn_top_of_laplaceBeltrami_eq hU hh contMDiffOn_const heq

end MainTheorems

/-! ### Non-vacuity witness on Euclidean space -/

/-- Joint satisfiability witness for `Manifold.contMDiffOn_top_of_laplaceBeltrami_eq_zero`:
on `EuclideanSpace ℝ (Fin 2)` with its standard flat metric, `h(x) = x₀² - x₁²` is smooth,
satisfies `Δ h = 0` everywhere, and takes the nonzero value `1` at `e₀`. -/
theorem harmonic_quadratic_euclidean_witness :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 - x 1 ^ 2
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2 h Set.univ ∧
      (∀ x, laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) h x = 0) ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ h ∧
      h (EuclideanSpace.single 0 1) = 1 := by
  intro h
  have hcoord (i : Fin 2) :
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have h_cd : ContDiff ℝ ∞ h :=
    ((hcoord 0).pow 2).sub ((hcoord 1).pow 2)
  have h_harm (x : EuclideanSpace ℝ (Fin 2)) :
      laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) h x = 0 := by
    rw [laplaceBeltrami_eq_laplacian (h_cd.of_le (by simp))]
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    have hgrad_h : DifferentiableAt ℝ (fderiv ℝ h) x :=
      ((h_cd.of_le (by simp) : ContDiff ℝ 2 h).contDiffAt.fderiv_right
        (by norm_num)).differentiableAt one_ne_zero
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h e]
    have hiter (j : Fin 2) :
        iteratedFDeriv ℝ 2 h x ![e j, e j] =
          fderiv ℝ (fun y ↦ fderiv ℝ h y (e j)) x (e j) := by
      rw [iteratedFDeriv_two_apply, fderiv_clm_apply hgrad_h (differentiableAt_const _)]
      simp
    simp_rw [hiter]
    have hproj_deriv (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i ^ 2) y =
          (2 * y i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i ^ 2) =
          (fun z ↦ z i) * (fun z ↦ z i) from by funext z; simp [pow_two]]
      simpa [add_smul, two_mul] using (hp.mul hp).fderiv
    have hderiv_sub (y : EuclideanSpace ℝ (Fin 2)) :
        fderiv ℝ h y =
          (2 * y 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
            (2 * y 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      have h0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) y :=
        ((hcoord 0).pow 2).differentiable (by simp) y
      have h1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2) y :=
        ((hcoord 1).pow 2).differentiable (by simp) y
      rw [show h = (fun z ↦ z 0 ^ 2) - (fun z ↦ z 1 ^ 2) from rfl, fderiv_sub h0 h1,
        hproj_deriv 0 y, hproj_deriv 1 y]
    have hdir (j : Fin 2) :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ h y (e j)) =
          fun y ↦ 2 * y 0 * e j 0 - 2 * y 1 * e j 1 := by
      funext y
      simp [hderiv_sub y]
    have hdir_apply (j : Fin 2) :
        fderiv ℝ (fun y ↦ fderiv ℝ h y (e j)) x (e j) =
          2 * (e j 0) ^ 2 - 2 * (e j 1) ^ 2 := by
      rw [hdir j]
      let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        (2 * e j 0) • EuclideanSpace.proj 0
      let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        (2 * e j 1) • EuclideanSpace.proj 1
      have hL : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 * e j 0 - 2 * y 1 * e j 1) =
          ⇑(L0 - L1) := by
        funext y
        simp [L0, L1]
        ring
      rw [hL, ContinuousLinearMap.fderiv]
      simp [L0, L1]
      ring
    simp_rw [hdir_apply, Fin.sum_univ_two]
    simp [e]
  have h_cmd2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2 h Set.univ :=
    (contMDiff_iff_contDiff.2 (h_cd.of_le (by simp))).contMDiffOn
  have h_cmd_inf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ h := by
    rw [contMDiff_iff_contDiff]
    exact h_cd.of_le (by simp)
  have h_val : h (EuclideanSpace.single 0 1) = 1 := by
    simp [h]
  exact ⟨h_cmd2, h_harm, h_cmd_inf, h_val⟩

end Manifold
