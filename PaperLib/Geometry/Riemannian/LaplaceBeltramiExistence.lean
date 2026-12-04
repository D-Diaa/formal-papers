module

public import PaperLib.Geometry.Riemannian.LaplaceBeltramiSpectrum

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Geometry.Riemannian.RellichCompactness
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.EnergyForm.Continuity
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Order.Northcott.Enumeration

/-!
# Existence of a Discrete Spectral Resolution of the Laplace–Beltrami Operator

This module proves unconditionally under standard Lean axioms that every nonempty compact smooth
boundaryless Riemannian manifold of positive dimension admits a complete $L_2$-orthonormal smooth
eigenbasis of the Laplace–Beltrami operator (`LaplaceBeltramiSpectralResolution`).

## Main results

* `PaperLib.Riemannian.exists_laplaceBeltramiSpectralResolution`: existence of a discrete smooth
  spectral resolution `LaplaceBeltramiSpectralResolution I M` on any nonempty compact smooth
  boundaryless Riemannian manifold of positive dimension.

## References

* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, Vol. 115, Academic
  Press, Orlando, FL, 1984, Chapter I, §I.3 and Chapter III, Theorem 1,
  ISBN 978-0-12-170640-3.
* M. E. Taylor, *Partial Differential Equations I: Basic Theory*, 2nd ed., Applied Mathematical
  Sciences, Vol. 115, Springer, New York, 2011, Chapter 5, §5.1–§5.8,
  ISBN 978-1-4419-7054-1.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Riemannian.Tensor Set TauCeti TauCeti.Manifold
  TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  Topology ComplexConjugate

namespace PaperLib.Riemannian

private abbrev ModelEuclid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Coordinate equivalence aligning `Module.finBasis ℝ E` with the standard orthonormal basis of
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
private def basisAlignEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] ModelEuclid E :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

private lemma basisAlignEquiv_apply_finBasis {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : Fin (Module.finrank ℝ E)) :
    basisAlignEquiv E (Module.finBasis ℝ E k) =
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k := by
  simp [basisAlignEquiv]

private lemma basisAlignEquiv_symm_single {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : Fin (Module.finrank ℝ E)) :
    (basisAlignEquiv E).symm (EuclideanSpace.single k 1) = Module.finBasis ℝ E k := by
  rw [← EuclideanSpace.basisFun_apply]
  exact (basisAlignEquiv E).symm_apply_eq.mpr (basisAlignEquiv_apply_finBasis k).symm

/-- Pushing `(Module.finBasis ℝ E).addHaar` forward along `basisAlignEquiv E` produces Lebesgue
`volume` on `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
private lemma map_basisAlignEquiv_addHaar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.map (basisAlignEquiv E) (Module.finBasis ℝ E).addHaar =
      (volume : Measure (ModelEuclid E)) := by
  have hmap : (Module.finBasis ℝ E).map (basisAlignEquiv E).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis := by
    ext k
    simp [basisAlignEquiv_apply_finBasis]
  rw [Module.Basis.map_addHaar, hmap, OrthonormalBasis.addHaar_eq_volume]

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A real positive definite matrix satisfies a uniform quadratic lower bound `λ ‖ξ‖² ≤ ξ ⬝ᵥ A ξ`
for some `λ > 0`. -/
private lemma exists_pos_quadraticForm_lower_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun ξ ↦ ?_⟩
    have hξ : ξ = 0 := Subsingleton.elim _ _
    simp [hξ]
  have hne_sphere : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1
    refine ⟨e, ?_⟩
    simp [e]
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ ⬝ᵥ (A *ᵥ ξ) := by
    have h1 : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ (ξ : Fin n → ℝ) :=
      PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hne_sphere hcont.continuousOn
  have hξ₀_ne : (ξ₀ : Fin n → ℝ) ≠ 0 := by
    intro h0
    have hnorm : ‖ξ₀‖ = 1 := by simpa using hξ₀_mem
    have hξ0 : ξ₀ = 0 := by
      ext i
      exact congrFun h0 i
    simp [hξ0] at hnorm
  have hlam_pos : 0 < ξ₀ ⬝ᵥ (A *ᵥ ξ₀) := by
    let x₀ : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm (ξ₀ : Fin n → ℝ)
    have hx₀_apply : ∀ k : Fin n, x₀ k = ξ₀.ofLp k := fun k ↦
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ξ₀.ofLp) k
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      apply hξ₀_ne
      ext k
      rw [← hx₀_apply k, h0]
      rfl
    have hpos := hA.2 hx₀_ne
    have heq : (x₀.sum fun i xi ↦ x₀.sum fun j xj ↦ star xi * A i j * xj) = ξ₀ ⬝ᵥ (A *ᵥ ξ₀) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hx₀_apply i, hx₀_apply j, star_trivial]
      ring
    linarith
  refine ⟨ξ₀ ⬝ᵥ (A *ᵥ ξ₀), hlam_pos, fun ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let η : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ
  have hη_mem : η ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [η, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hmin : ξ₀ ⬝ᵥ (A *ᵥ ξ₀) ≤ η ⬝ᵥ (A *ᵥ η) := hξ₀_min hη_mem
  have hscale : η ⬝ᵥ (A *ᵥ η) = (‖ξ‖ ^ 2)⁻¹ * (ξ ⬝ᵥ (A *ᵥ ξ)) := by
    have hη_coe : (η : Fin n → ℝ) = ‖ξ‖⁻¹ • (ξ : Fin n → ℝ) := rfl
    rw [hη_coe, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hscale] at hmin
  have hsq_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hmul := mul_le_mul_of_nonneg_right hmin hsq_pos.le
  have hcancel : (‖ξ‖ ^ 2)⁻¹ * (ξ ⬝ᵥ (A *ᵥ ξ)) * ‖ξ‖ ^ 2 = ξ ⬝ᵥ (A *ᵥ ξ) := by
    field_simp [hsq_pos.ne']
  linarith

/-! ### 1. Elliptic interior regularity for weak eigenfunctions -/

omit [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pointwise coordinate formula for `⟪∇u, ∇v_ψ⟫` in the aligned chart around `p`. -/
private lemma inner_mgradient_chart_eq_dotProduct (p : M) {B : Opens (ModelEuclid E)}
    (ψ : 𝓓(B, ℝ)) (u v_ψ : C^∞⟮I, M; ℝ⟯)
    (hv_eq : ∀ z ∈ (extChartAt I p).target,
      v_ψ ((extChartAt I p).symm z) = (ψ : ModelEuclid E → ℝ) (basisAlignEquiv E z))
    {y : ModelEuclid E} (hy_t : (basisAlignEquiv E).symm y ∈ (extChartAt I p).target) :
    ⟪mgradient I u ((extChartAt I p).symm ((basisAlignEquiv E).symm y)),
      mgradient I v_ψ ((extChartAt I p).symm ((basisAlignEquiv E).symm y))⟫_ℝ =
      (∇ (ψ : ModelEuclid E → ℝ) y).ofLp ⬝ᵥ
        (chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) *ᵥ
          (∇ (fun z : ModelEuclid E ↦
            u ((extChartAt I p).symm ((basisAlignEquiv E).symm z))) y).ofLp) := by
  set L := basisAlignEquiv E
  set φ := extChartAt I p
  have hx_src : φ.symm (L.symm y) ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact φ.map_target hy_t
  have hdu : ∀ k : Fin (Module.finrank ℝ E),
      mvfderiv I u (φ.symm (L.symm y)) (chartLocalFrame (I := I) p k (φ.symm (L.symm y))) =
        (∇ (fun z ↦ u (φ.symm (L.symm z))) y) k := by
    intro k
    rw [mvfderiv_chartLocalFrame p hx_src ((u.contMDiff.of_le (by simp)) _ |>.mdifferentiableAt
      one_ne_zero) k, φ.right_inv hy_t]
    have hgrad_k : (∇ (fun z ↦ u (φ.symm (L.symm z))) y) k =
        fderiv ℝ ((u ∘ φ.symm) ∘ L.symm) y (EuclideanSpace.single k 1) := by
      have h1 : (∇ (fun z ↦ u (φ.symm (L.symm z))) y) k =
          ⟪∇ (fun z ↦ u (φ.symm (L.symm z))) y, EuclideanSpace.single k 1⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h1, gradient, InnerProductSpace.toDual_symm_apply]
      rfl
    rw [hgrad_k, L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply]
    dsimp only [L, φ]
    congr 1
    exact (basisAlignEquiv_symm_single (E := E) k).symm
  have hdv : ∀ k : Fin (Module.finrank ℝ E),
      mvfderiv I v_ψ (φ.symm (L.symm y)) (chartLocalFrame (I := I) p k (φ.symm (L.symm y))) =
        (∇ (ψ : ModelEuclid E → ℝ) y) k := by
    intro k
    rw [mvfderiv_chartLocalFrame p hx_src
      ((v_ψ.contMDiff.of_le (by simp)) _ |>.mdifferentiableAt one_ne_zero) k,
      φ.right_inv hy_t]
    have hfeq : (v_ψ ∘ φ.symm) =ᶠ[𝓝 (L.symm y)] (fun z ↦ (ψ : ModelEuclid E → ℝ) (L z)) :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hy_t)
        fun z hz ↦ hv_eq z hz
    rw [hfeq.fderiv_eq]
    have hgrad_k : (∇ (ψ : ModelEuclid E → ℝ) y) k =
        fderiv ℝ (ψ : ModelEuclid E → ℝ) y (EuclideanSpace.single k 1) := by
      have h1 : (∇ (ψ : ModelEuclid E → ℝ) y) k =
          ⟪∇ (ψ : ModelEuclid E → ℝ) y, EuclideanSpace.single k 1⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h1, gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgrad_k]
    have hcomp := (ψ.contDiff.differentiable (by simp) (L (L.symm y))).hasFDerivAt.comp
      (L.symm y) L.hasFDerivAt
    change (fderiv ℝ ((ψ : ModelEuclid E → ℝ) ∘ L) (L.symm y)) ((Module.finBasis ℝ E) k) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, L.apply_symm_apply]
    congr 1
    dsimp only [L]
    exact (basisAlignEquiv_apply_finBasis (E := E) k).trans
      (by simp [EuclideanSpace.basisFun_apply])
  rw [real_inner_comm, inner_mgradient, mgradient_def,
    rieszDual_eq_sum_chartLocalFrame (I := I) p hx_src, map_sum]
  simp only [map_smul, smul_eq_mul, hdu, hdv, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

omit [I.Boundaryless] [T2Space M] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Change of variables reducing the manifold Dirichlet-minus-mass pairing of smooth functions
(where `v_ψ` is supported inside the aligned chart ball `B`) to a Euclidean integral over `B`. -/
private lemma integral_dirichlet_sub_mul_eq_chart_integral
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω B : Opens (ModelEuclid E)} (hBΩ : B ≤ Ω)
    (hΩ_maps : MapsTo (basisAlignEquiv E).symm (Ω : Set (ModelEuclid E)) (extChartAt I p).target)
    (μ : ℝ) (ψ : 𝓓(B, ℝ)) (u v_ψ : C^∞⟮I, M; ℝ⟯)
    (hv_tsupp : tsupport (v_ψ : M → ℝ) ⊆
      (extChartAt I p).symm '' tsupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (basisAlignEquiv E z)))
    (hψ_tsupp : tsupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (basisAlignEquiv E z)) ⊆
      (extChartAt I p).target) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth v_ψ) -
        μ * ⟪SobolevH1.toLp (SobolevH1.ofSmooth u),
          SobolevH1.toLp (SobolevH1.ofSmooth v_ψ)⟫_ℝ =
      ∫ y in (B : Set (ModelEuclid E)),
        chartVolumeDensity (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) *
          (⟪mgradient I u ((extChartAt I p).symm ((basisAlignEquiv E).symm y)),
              mgradient I v_ψ ((extChartAt I p).symm ((basisAlignEquiv E).symm y))⟫_ℝ -
            μ * (u ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) *
              v_ψ ((extChartAt I p).symm ((basisAlignEquiv E).symm y)))) ∂volume := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set L := basisAlignEquiv E
  set φ := extChartAt I p
  set dV := riemannianVolume I M
  set ρ := chartVolumeDensity (I := I) p
  rw [SobolevH1.dirichletForm_ofSmooth, SobolevH1.inner_toLp_ofSmooth]
  have hint_grad : Integrable (fun x ↦ ⟪mgradient I u x, mgradient I v_ψ x⟫_ℝ) dV :=
    (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
      (v_ψ.contMDiff.of_le (by simp))).integrable_of_compactSpace
  have hint_val : Integrable (fun x ↦ μ * (u x * v_ψ x)) dV :=
    (continuous_const.mul ((map_continuous u).mul
      (map_continuous v_ψ))).integrable_of_compactSpace
  rw [← integral_const_mul, ← integral_sub hint_grad hint_val]
  have hLB_open : IsOpen (L.symm '' (B : Set (ModelEuclid E))) :=
    L.symm.toHomeomorph.isOpenMap _ B.isOpen
  have hLB_sub_t : L.symm '' (B : Set (ModelEuclid E)) ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΩ_maps (hBΩ hy)
  set U_B : Set M := φ.source ∩ φ ⁻¹' (L.symm '' (B : Set (ModelEuclid E)))
  have hUB_open : IsOpen U_B := isOpen_extChartAt_preimage' p hLB_open
  have htsupp_v : tsupport (v_ψ : M → ℝ) ⊆ U_B := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hv_tsupp hx
    have hLz : L z ∈ (B : Set (ModelEuclid E)) := by
      have h1 : tsupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (L z)) =
          L ⁻¹' tsupport (ψ : ModelEuclid E → ℝ) :=
        tsupport_comp_eq_preimage (ψ : ModelEuclid E → ℝ) L.toHomeomorph
      rw [h1] at hz
      exact ψ.tsupport_subset hz
    have hzt : z ∈ φ.target := hψ_tsupp hz
    refine ⟨φ.map_target hzt, ?_⟩
    rw [mem_preimage, φ.right_inv hzt]
    exact ⟨L z, hLz, L.symm_apply_apply z⟩
  have hcompl_zero : ∀ x ∉ U_B,
      ⟪mgradient I u x, mgradient I v_ψ x⟫_ℝ - μ * (u x * v_ψ x) = 0 := by
    intro x hx
    have hx_not : x ∉ tsupport (v_ψ : M → ℝ) := fun h ↦ hx (htsupp_v h)
    have hv0 : v_ψ x = 0 := image_eq_zero_of_notMem_tsupport hx_not
    have hgv0 : mgradient I v_ψ x = 0 := by
      have h : mvfderiv I v_ψ x = mvfderiv I (0 : M → ℝ) x :=
        (notMem_tsupport_iff_eventuallyEq.mp hx_not).mvfderiv_eq
      exact mgradient_eq_zero_iff.mpr (h.trans mvfderiv_zero)
    simp [hv0, hgv0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero]
  have hUB_sub_src : U_B ⊆ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact inter_subset_left
  have hUB_img : φ '' U_B = L.symm '' (B : Set (ModelEuclid E)) := by
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.mpr hLB_sub_t]
  rw [setIntegral_riemannianVolume_of_subset hUB_sub_src hUB_open.measurableSet, hUB_img]
  have hmp_L : MeasurePreserving L (Module.finBasis ℝ E).addHaar
      (volume : Measure (ModelEuclid E)) :=
    ⟨L.continuous.measurable, map_basisAlignEquiv_addHaar⟩
  have hpre_B : L ⁻¹' (B : Set (ModelEuclid E)) = L.symm '' (B : Set (ModelEuclid E)) := by
    ext z
    constructor
    · intro hz; exact ⟨L z, hz, L.symm_apply_apply z⟩
    · rintro ⟨y, hy, rfl⟩; simpa [L.apply_symm_apply] using hy
  rw [← hpre_B]
  have hmp_B : MeasurePreserving L
      ((Module.finBasis ℝ E).addHaar.restrict (L ⁻¹' (B : Set (ModelEuclid E))))
      ((volume : Measure (ModelEuclid E)).restrict (B : Set (ModelEuclid E))) :=
    hmp_L.restrict_preimage B.isOpen.measurableSet
  have h := hmp_B.integral_comp L.toHomeomorph.measurableEmbedding
    (fun y : ModelEuclid E ↦ ρ (φ.symm (L.symm y)) *
      (⟪mgradient I u (φ.symm (L.symm y)), mgradient I v_ψ (φ.symm (L.symm y))⟫_ℝ -
        μ * (u (φ.symm (L.symm y)) * v_ψ (φ.symm (L.symm y)))))
  rw [← h]
  refine setIntegral_congr_fun (B.isOpen.preimage L.continuous).measurableSet fun z _ ↦ ?_
  have hz : L.symm (L z) = z := L.symm_apply_apply z
  rw [hz, smul_eq_mul]

/-- Pure algebraic identity simplifying the zero-drift divergence-form integrand for a scaled
diffusion matrix `ρ • G` and mass coefficient `-μ * ρ`. -/
private lemma energyIntegrand_zero_drift_eq {d : ℕ}
    (ρ μ : ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (u_val v_val : ℝ) (u_grad v_grad : EuclideanSpace ℝ (Fin d)) :
    energyIntegrand (ρ • G) (0 : EuclideanSpace ℝ (Fin d)) (-μ * ρ)
        (u_val, u_grad) (v_val, v_grad) =
      ρ * (v_grad.ofLp ⬝ᵥ (G *ᵥ u_grad.ofLp) - μ * (u_val * v_val)) := by
  simp only [energyIntegrand_apply, driftForm_apply, inner_zero_left, zero_mul, add_zero,
    massForm_apply, matrixBilinearForm_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- Pure Euclidean simplification of `energyFormH1 a 0 c (restrictL hBΩ U) (ofTestFunctionₗ ψ)` when
`a y = ρ y • G y`, `c y = -μ * ρ y`, and `U` has a.e. value `u_val` and gradient `u_grad`. -/
private lemma energyFormH1_restrictL_ofTestFunctionₗ_eq {d : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin d))} (hBΩ : B ≤ Ω)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ha_def : ∀ y, a y = ρ y • G y)
    (hc_def : ∀ y, c y = -μ * ρ y)
    (U : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2)
    (u_val : EuclideanSpace ℝ (Fin d) → ℝ)
    (u_grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hU_val : (W1p.value U : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] u_val)
    (hU_grad : (W1p.gradient U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict Ω] u_grad)
    (ψ : 𝓓(B, ℝ)) :
    energyFormH1 a (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) c
        (W1p.restrictL hBΩ U) (W1p.ofTestFunctionₗ volume B 2 ψ) =
      ∫ y in (B : Set (EuclideanSpace ℝ (Fin d))),
        ρ y * ((∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) y).ofLp ⬝ᵥ (G y *ᵥ (u_grad y).ofLp) -
          μ * (u_val y * ψ y)) ∂volume := by
  rw [energyFormH1_def]
  refine setIntegral_congr_ae B.isOpen.measurableSet ?_
  have hu_val : (W1p.value (W1p.restrictL hBΩ U) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))] u_val := by
    filter_upwards [W1p.value_restrictL_ae hBΩ U,
      ae_restrict_of_ae_restrict_of_subset hBΩ hU_val] with y h1 h2
    exact h1.trans h2
  have hu_grad : (W1p.gradient (W1p.restrictL hBΩ U) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))] u_grad := by
    filter_upwards [W1p.gradient_restrictL_ae hBΩ U,
      ae_restrict_of_ae_restrict_of_subset hBΩ hU_grad] with y h1 h2
    exact h1.trans h2
  have hψ_val := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) ψ
  have hψ_grad : (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 ψ) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
        ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := B) (p := 2) ψ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ
  rw [Filter.EventuallyEq, ae_restrict_iff' B.isOpen.measurableSet]
    at hu_val hu_grad hψ_val hψ_grad
  filter_upwards [hu_val, hu_grad, hψ_val, hψ_grad] with y huv hug hψv hψg hyB
  rw [ha_def y, hc_def y, Pi.zero_apply, jetField_apply, jetField_apply,
    huv hyB, hug hyB, hψv hyB, hψg hyB]
  exact energyIntegrand_zero_drift_eq (ρ y) μ (G y) (u_val y) (ψ y) (u_grad y)
    (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) y)

omit [T2Space M] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Smooth-function case of the coordinate divergence-form pairing identity. -/
private lemma dirichletForm_ofSmooth_sub_mul_inner_eq_energyFormH1
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω B : Opens (ModelEuclid E)} (hBΩ : B ≤ Ω)
    (hΩ_maps : MapsTo (basisAlignEquiv E).symm (Ω : Set (ModelEuclid E)) (extChartAt I p).target)
    (T : SobolevH1 I M →L[ℝ] W1p (volume : Measure (ModelEuclid E)) Ω 2)
    (hT_smooth : ∀ u : C^∞⟮I, M; ℝ⟯,
      (W1p.value (T (SobolevH1.ofSmooth u)) : ModelEuclid E → ℝ) =ᵐ[volume.restrict Ω]
          (fun y ↦ u ((extChartAt I p).symm ((basisAlignEquiv E).symm y))) ∧
        (W1p.gradient (T (SobolevH1.ofSmooth u)) : ModelEuclid E → ModelEuclid E) =ᵐ[
          volume.restrict Ω]
          (fun y ↦ ∇ (fun z ↦ u ((extChartAt I p).symm ((basisAlignEquiv E).symm z))) y))
    (μ : ℝ)
    (a : ModelEuclid E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (c : ModelEuclid E → ℝ)
    (ha_def : ∀ y, a y =
      chartVolumeDensity (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) •
        chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)))
    (hc_def : ∀ y, c y =
      -μ * chartVolumeDensity (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)))
    (ψ : 𝓓(B, ℝ)) (v_ψ : C^∞⟮I, M; ℝ⟯)
    (hv_tsupp : tsupport (v_ψ : M → ℝ) ⊆
      (extChartAt I p).symm '' tsupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (basisAlignEquiv E z)))
    (hv_eq : ∀ z ∈ (extChartAt I p).target,
      v_ψ ((extChartAt I p).symm z) = (ψ : ModelEuclid E → ℝ) (basisAlignEquiv E z))
    (hψ_tsupp : tsupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (basisAlignEquiv E z)) ⊆
      (extChartAt I p).target)
    (u : C^∞⟮I, M; ℝ⟯) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth v_ψ) -
        μ * ⟪SobolevH1.toLp (SobolevH1.ofSmooth u),
          SobolevH1.toLp (SobolevH1.ofSmooth v_ψ)⟫_ℝ =
      energyFormH1 a (0 : ModelEuclid E → ModelEuclid E) c
        (W1p.restrictL hBΩ (T (SobolevH1.ofSmooth u))) (W1p.ofTestFunctionₗ volume B 2 ψ) := by
  have hL := integral_dirichlet_sub_mul_eq_chart_integral (I := I) p hBΩ hΩ_maps μ ψ u v_ψ
    hv_tsupp hψ_tsupp
  have hR := energyFormH1_restrictL_ofTestFunctionₗ_eq hBΩ a c
    (fun y ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y))) μ
    (fun y ↦ chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)))
    ha_def hc_def (T (SobolevH1.ofSmooth u)) _ _ (hT_smooth u).1 (hT_smooth u).2 ψ
  have hMid :
      ∫ y in (B : Set (ModelEuclid E)),
          chartVolumeDensity (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) *
            (⟪mgradient I u ((extChartAt I p).symm ((basisAlignEquiv E).symm y)),
                mgradient I v_ψ ((extChartAt I p).symm ((basisAlignEquiv E).symm y))⟫_ℝ -
              μ * (u ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) *
                v_ψ ((extChartAt I p).symm ((basisAlignEquiv E).symm y)))) ∂volume =
      ∫ y in (B : Set (ModelEuclid E)),
          chartVolumeDensity (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) *
            ((∇ (ψ : ModelEuclid E → ℝ) y).ofLp ⬝ᵥ
              (chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) *ᵥ
                (∇ (fun z ↦ u ((extChartAt I p).symm ((basisAlignEquiv E).symm z))) y).ofLp) -
              μ * (u ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) * ψ y)) ∂volume := by
    refine setIntegral_congr_fun B.isOpen.measurableSet fun y hyB ↦ ?_
    have hy_t : (basisAlignEquiv E).symm y ∈ (extChartAt I p).target := hΩ_maps (hBΩ hyB)
    have hv_y : v_ψ ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) = ψ y := by
      simpa [(basisAlignEquiv E).apply_symm_apply] using hv_eq ((basisAlignEquiv E).symm y) hy_t
    rw [inner_mgradient_chart_eq_dotProduct (I := I) p ψ u v_ψ hv_eq hy_t, hv_y]
  exact hL.trans (hMid.trans hR.symm)

omit [T2Space M] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Extension of the coordinate divergence-form pairing identity from smooth functions to all
`z : SobolevH1 I M` by continuity and density. -/
private lemma dirichletForm_sub_mul_inner_eq_energyFormH1
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω B : Opens (ModelEuclid E)} (hBΩ : B ≤ Ω)
    (hΩ_maps : MapsTo (basisAlignEquiv E).symm (Ω : Set (ModelEuclid E)) (extChartAt I p).target)
    (T : SobolevH1 I M →L[ℝ] W1p (volume : Measure (ModelEuclid E)) Ω 2)
    (hT_smooth : ∀ u : C^∞⟮I, M; ℝ⟯,
      (W1p.value (T (SobolevH1.ofSmooth u)) : ModelEuclid E → ℝ) =ᵐ[volume.restrict Ω]
          (fun y ↦ u ((extChartAt I p).symm ((basisAlignEquiv E).symm y))) ∧
        (W1p.gradient (T (SobolevH1.ofSmooth u)) : ModelEuclid E → ModelEuclid E) =ᵐ[
          volume.restrict Ω]
          (fun y ↦ ∇ (fun z ↦ u ((extChartAt I p).symm ((basisAlignEquiv E).symm z))) y))
    (μ : ℝ)
    (a : ModelEuclid E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (c : ModelEuclid E → ℝ)
    (ha_def : ∀ y, a y =
      chartVolumeDensity (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) •
        chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)))
    (hc_def : ∀ y, c y =
      -μ * chartVolumeDensity (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)))
    (hcoeff : MemLp
      (fun y : ModelEuclid E ↦ energyIntegrand (a y) ((0 : ModelEuclid E → ModelEuclid E) y) (c y))
      ⊤ ((volume : Measure (ModelEuclid E)).restrict (B : Set (ModelEuclid E))))
    (ψ : 𝓓(B, ℝ)) (v_ψ : C^∞⟮I, M; ℝ⟯)
    (hv_tsupp : tsupport (v_ψ : M → ℝ) ⊆
      (extChartAt I p).symm '' tsupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (basisAlignEquiv E z)))
    (hv_eq : ∀ z ∈ (extChartAt I p).target,
      v_ψ ((extChartAt I p).symm z) = (ψ : ModelEuclid E → ℝ) (basisAlignEquiv E z))
    (hψ_tsupp : tsupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (basisAlignEquiv E z)) ⊆
      (extChartAt I p).target)
    (z : SobolevH1 I M) :
    SobolevH1.dirichletForm z (SobolevH1.ofSmooth v_ψ) -
        μ * ⟪SobolevH1.toLp z, SobolevH1.toLp (SobolevH1.ofSmooth v_ψ)⟫_ℝ =
      energyFormH1 a (0 : ModelEuclid E → ModelEuclid E) c
        (W1p.restrictL hBΩ (T z)) (W1p.ofTestFunctionₗ volume B 2 ψ) := by
  induction z using SobolevH1.induction_on with
  | hp =>
    have hcL : Continuous fun z : SobolevH1 I M ↦
        SobolevH1.dirichletForm z (SobolevH1.ofSmooth v_ψ) -
          μ * ⟪SobolevH1.toLp z, SobolevH1.toLp (SobolevH1.ofSmooth v_ψ)⟫_ℝ :=
      ((SobolevH1.dirichletForm.flip (SobolevH1.ofSmooth v_ψ)).continuous).sub
        (continuous_const.mul
          (continuous_inner.comp (SobolevH1.toLp.continuous.prodMk continuous_const)))
    have hcR : Continuous fun z : SobolevH1 I M ↦
        energyFormH1 a (0 : ModelEuclid E → ModelEuclid E) c
          (W1p.restrictL hBΩ (T z)) (W1p.ofTestFunctionₗ volume B 2 ψ) := by
      have hR_eq : (fun z : SobolevH1 I M ↦
          energyFormH1 a (0 : ModelEuclid E → ModelEuclid E) c
            (W1p.restrictL hBΩ (T z)) (W1p.ofTestFunctionₗ volume B 2 ψ)) =
          fun z ↦ energyFormH1L (b := (0 : ModelEuclid E → ModelEuclid E)) hcoeff
            (W1p.restrictL hBΩ (T z)) (W1p.ofTestFunctionₗ volume B 2 ψ) :=
        funext fun z ↦
          (energyFormH1L_apply (b := (0 : ModelEuclid E → ModelEuclid E)) hcoeff _ _).symm
      rw [hR_eq]
      exact ((energyFormH1L (b := (0 : ModelEuclid E → ModelEuclid E)) hcoeff).flip
        (W1p.ofTestFunctionₗ volume B 2 ψ)).continuous.comp
        ((W1p.restrictL hBΩ).continuous.comp T.continuous)
    exact isClosed_eq hcL hcR
  | h u =>
    exact dirichletForm_ofSmooth_sub_mul_inner_eq_energyFormH1 p hBΩ hΩ_maps T hT_smooth
      μ a c ha_def hc_def ψ v_ψ hv_tsupp hv_eq hψ_tsupp u

/-- Extending `energyFormH1 a b c u ψ = 0` from smooth compactly supported test functions
`ψ : 𝓓(B, ℝ)` to all `v : W1p0 volume B 2` by continuity and density. -/
private lemma energyFormH1_w1p0_eq_zero_of_test
    {d : ℕ} {B : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun y ↦ energyIntegrand (a y) (b y) (c y)) ⊤
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (B : Set _)))
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) B 2}
    (htest : ∀ ψ : 𝓓(B, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ volume B 2 ψ) = 0)
    (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) B 2) :
    energyFormH1 a b c u (v : W1p volume B 2) = 0 := by
  have hclosed : IsClosed {w : W1p volume B 2 | energyFormH1 a b c u w = 0} := by
    have hset : {w : W1p volume B 2 | energyFormH1 a b c u w = 0} =
        {w : W1p volume B 2 | energyFormH1L hcoeff u w = 0} := by
      ext w
      simp only [Set.mem_ofPred_eq, energyFormH1L_apply hcoeff]
    rw [hset]
    exact isClosed_eq ((energyFormH1L hcoeff u).continuous) continuous_const
  exact w1p0Submodule_subset_of_isClosed hclosed htest v.2

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] in
/-- Existence of a small coordinate ball `B ≤ Ω` around `L (φ p)` on which the divergence-form
coefficients `(a, 0, c)` are smooth, bounded (`MemLp ⊤`), and uniformly elliptic. -/
private lemma exists_elliptic_ball_around_point (p : M) {Ω : Opens (ModelEuclid E)}
    (hΩ_mem : basisAlignEquiv E (extChartAt I p p) ∈ Ω)
    (hΩ_maps : MapsTo (basisAlignEquiv E).symm (Ω : Set (ModelEuclid E)) (extChartAt I p).target)
    (μ : ℝ) :
    let a : ModelEuclid E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun y ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y)) •
        chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((basisAlignEquiv E).symm y))
    let c : ModelEuclid E → ℝ :=
      fun y ↦ -μ * chartVolumeDensity (I := I) p
        ((extChartAt I p).symm ((basisAlignEquiv E).symm y))
    ∃ (B : Opens (ModelEuclid E)) (_ : basisAlignEquiv E (extChartAt I p p) ∈ B) (_ : B ≤ Ω)
      (lam_lo lam_hi : ℝ),
      UniformlyEllipticOn (B : Set (ModelEuclid E)) a lam_lo lam_hi ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun y ↦ a y i j) B) ∧
      ContDiffOn ℝ ∞ c B ∧
      MemLp (fun y ↦ energyIntegrand (a y) ((0 : ModelEuclid E → ModelEuclid E) y) (c y)) ⊤
        ((volume : Measure (ModelEuclid E)).restrict (B : Set (ModelEuclid E))) := by
  have _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : WithTop ℕ∞) M)
  set L := basisAlignEquiv E
  set φ := extChartAt I p
  set ρ := chartVolumeDensity (I := I) p
  set Ginv := chartInvGramMatrix (I := I) p
  let a : ModelEuclid E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y ↦ ρ (φ.symm (L.symm y)) • Ginv (φ.symm (L.symm y))
  let c : ModelEuclid E → ℝ := fun y ↦ -μ * ρ (φ.symm (L.symm y))
  have hsymm_smooth : ContMDiffOn 𝓘(ℝ, ModelEuclid E) I ∞ (fun y ↦ φ.symm (L.symm y)) Ω :=
    (contMDiffOn_extChartAt_symm p).comp L.symm.contDiff.contMDiff.contMDiffOn hΩ_maps
  have hmaps_base : MapsTo (fun y ↦ φ.symm (L.symm y)) (Ω : Set (ModelEuclid E))
      (trivializationAt E (TangentSpace I) p).baseSet := by
    intro y hy
    have hsrc : φ.symm (L.symm y) ∈ φ.source := φ.map_target (hΩ_maps hy)
    simpa [φ, extChartAt_source] using hsrc
  have hρ_smooth : ContDiffOn ℝ ∞ (fun y ↦ ρ (φ.symm (L.symm y))) Ω :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp hsymm_smooth hmaps_base)
  have hGinv_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ Ginv (φ.symm (L.symm y)) i j) Ω := fun i j ↦
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p i j).comp hsymm_smooth hmaps_base)
  have ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ a y i j) Ω := fun i j ↦ by
    simpa [a] using hρ_smooth.mul (hGinv_smooth i j)
  have hc_smooth : ContDiffOn ℝ ∞ c Ω := contDiffOn_const.mul hρ_smooth
  have hy₀_symm : φ.symm (L.symm (L (φ p))) = p := by
    rw [L.symm_apply_apply, φ.left_inv (mem_extChartAt_source p)]
  have ha0_posDef : (a (L (φ p))).PosDef := by
    have hG_pos : (chartGramMatrix (I := I) p p).PosDef :=
      posDef_chartGramMatrix p (FiberBundle.mem_baseSet_trivializationAt' p)
    have hGinv_pos : (Ginv p).PosDef := by
      simpa only [Ginv, chartInvGramMatrix_def] using hG_pos.inv
    have hρp : 0 < ρ p := chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
    have ha0_eq : a (L (φ p)) = ρ p • Ginv p := by simp only [a, hy₀_symm]
    rw [ha0_eq]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      have hH : Ginv p j i = Ginv p i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hGinv_pos.isHermitian i) j
      simp [Matrix.conjTranspose_apply, hH]
    · have hsum : x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * (ρ p • Ginv p) i j * xj) =
          ρ p * x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * Ginv p i j * xj) := by
        simp only [Matrix.smul_apply, smul_eq_mul, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ by ring
      rw [hsum]
      exact mul_pos hρp (hGinv_pos.2 hx)
  obtain ⟨lam₀, hlam₀_pos, hlam₀_lb⟩ := exists_pos_quadraticForm_lower_bound ha0_posDef
  have ha_contOn : ContinuousOn a Ω :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_smooth i j).continuousOn
  have ha_contAt : ContinuousAt (fun y ↦ matrixBilinearForm (a y - a (L (φ p)))) (L (φ p)) := by
    have h1 : ContinuousAt a (L (φ p)) := ha_contOn.continuousAt (Ω.isOpen.mem_nhds hΩ_mem)
    exact (continuous_matrixBilinearForm.comp
      (continuous_id.sub continuous_const)).continuousAt.comp h1
  have hpert_nhds : {y : ModelEuclid E | ‖matrixBilinearForm (a y - a (L (φ p)))‖ ≤ lam₀ / 2} ∈
      𝓝 (L (φ p)) := by
    have h0 : ‖matrixBilinearForm (a (L (φ p)) - a (L (φ p)))‖ < lam₀ / 2 := by
      have hm0 : matrixBilinearForm (0 : Matrix (Fin (Module.finrank ℝ E))
          (Fin (Module.finrank ℝ E)) ℝ) = 0 := by
        ext η ξ; simp [matrixBilinearForm_apply]
      rw [sub_self, hm0, norm_zero]
      exact half_pos hlam₀_pos
    exact (ha_contAt.norm.eventually (gt_mem_nhds h0)).mono fun _ hy ↦ hy.le
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (Ω.isOpen.mem_nhds hΩ_mem) hpert_nhds)
  set B : Opens (ModelEuclid E) := ⟨ball (L (φ p)) r, isOpen_ball⟩
  have hB_mem : L (φ p) ∈ B := mem_ball_self hr_pos
  have hclB_cb : closure (B : Set (ModelEuclid E)) ⊆ closedBall (L (φ p)) r :=
    closure_ball_subset_closedBall
  have hclB_compact : IsCompact (closure (B : Set (ModelEuclid E))) :=
    (isCompact_closedBall (L (φ p)) r).of_isClosed_subset isClosed_closure hclB_cb
  have hclB_Ω : closure (B : Set (ModelEuclid E)) ⊆ (Ω : Set (ModelEuclid E)) :=
    fun y hy ↦ (hr_sub (hclB_cb hy)).1
  have hBΩ : B ≤ Ω := subset_closure.trans hclB_Ω
  have ha_ellip : UniformlyEllipticOn (B : Set (ModelEuclid E)) a
      (lam₀ - lam₀ / 2) (max lam₀ ‖matrixBilinearForm (a (L (φ p)))‖ + lam₀ / 2) := by
    have hconst := uniformlyEllipticOn_const (B : Set (ModelEuclid E)) hlam₀_pos hlam₀_lb
    have hadd := hconst.add_bounded (b := fun y ↦ a y - a (L (φ p)))
      (half_pos hlam₀_pos).le (half_lt_self hlam₀_pos) fun y hy η ξ ↦ by
        have hbd : ‖matrixBilinearForm (a y - a (L (φ p)))‖ ≤ lam₀ / 2 :=
          (hr_sub (ball_subset_closedBall hy)).2
        have hle := (matrixBilinearForm (a y - a (L (φ p)))).le_of_opNorm₂_le_of_le hbd
          (le_refl ‖η‖) (le_refl ‖ξ‖)
        rwa [Real.norm_eq_abs, matrixBilinearForm_apply] at hle
    exact hadd.congr fun y _ ↦ by simp [add_sub_cancel]
  have hcoeff : MemLp
      (fun y ↦ energyIntegrand (a y) ((0 : ModelEuclid E → ModelEuclid E) y) (c y)) ⊤
      ((volume : Measure (ModelEuclid E)).restrict (B : Set (ModelEuclid E))) :=
    memLp_energyIntegrand_of_continuousOn hclB_compact (ha_contOn.mono hclB_Ω)
      continuousOn_const (hc_smooth.continuousOn.mono hclB_Ω)
  exact ⟨B, hB_mem, hBΩ, _, _, ha_ellip, fun i j ↦ (ha_smooth i j).mono hBΩ,
    hc_smooth.mono hBΩ, hcoeff⟩

omit [I.Boundaryless] [T2Space M] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pull a smooth coordinate representative `g` on `B` back to an open neighborhood `U` of `p`
with `toLp w =ᵐ[dV.restrict U] f`. -/
private lemma pullback_smooth_ae_eq_chart_ball
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {B : Opens (ModelEuclid E)} (hB_mem : basisAlignEquiv E (extChartAt I p p) ∈ B)
    (hB_maps : MapsTo (basisAlignEquiv E).symm (B : Set (ModelEuclid E)) (extChartAt I p).target)
    {w : SobolevH1 I M} {g : ModelEuclid E → ℝ} (hg_smooth : ContDiffOn ℝ ∞ g B)
    (hval_ae : (fun y ↦ SobolevH1.toLp w ((extChartAt I p).symm ((basisAlignEquiv E).symm y))) =ᵐ[
      (volume : Measure (ModelEuclid E)).restrict (B : Set (ModelEuclid E))] g) :
    ∃ (U : Set M), IsOpen U ∧ p ∈ U ∧
      ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f U ∧
        (SobolevH1.toLp w : M → ℝ) =ᵐ[(riemannianVolume I M).restrict U] f := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set L := basisAlignEquiv E
  set φ := extChartAt I p
  set dV := riemannianVolume I M
  set ρ := chartVolumeDensity (I := I) p
  have hLB_open : IsOpen (L.symm '' (B : Set (ModelEuclid E))) :=
    L.symm.toHomeomorph.isOpenMap _ B.isOpen
  have hLB_sub_t : L.symm '' (B : Set (ModelEuclid E)) ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hB_maps hy
  set U : Set M := φ.source ∩ φ ⁻¹' (L.symm '' (B : Set (ModelEuclid E)))
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' p hLB_open
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, ⟨L (φ p), hB_mem, L.symm_apply_apply (φ p)⟩⟩
  let f : M → ℝ := fun x ↦ g (L (φ x))
  have hf_smooth : ContMDiffOn I 𝓘(ℝ) ∞ f U := by
    have hLφ : ContMDiffOn I 𝓘(ℝ, ModelEuclid E) ∞ (fun x ↦ L (φ x)) U :=
      L.contDiff.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt (I := I) (x := p)).mono (by
          intro x hx
          simpa [φ, extChartAt_source] using hx.1))
    have hmaps_B : MapsTo (fun x ↦ L (φ x)) U (B : Set (ModelEuclid E)) := by
      rintro x ⟨_, ⟨y, hy, hzy⟩⟩
      simpa [← hzy, L.apply_symm_apply] using hy
    exact hg_smooth.contMDiffOn.comp hLφ hmaps_B
  have hwf_ae : (SobolevH1.toLp w : M → ℝ) =ᵐ[dV.restrict U] f := by
    have hmp_L : MeasurePreserving L (Module.finBasis ℝ E).addHaar
        (volume : Measure (ModelEuclid E)) :=
      ⟨L.continuous.measurable, map_basisAlignEquiv_addHaar⟩
    have hpre_B : L ⁻¹' (B : Set (ModelEuclid E)) = L.symm '' (B : Set (ModelEuclid E)) := by
      ext z
      constructor
      · intro hz; exact ⟨L z, hz, L.symm_apply_apply z⟩
      · rintro ⟨y, hy, rfl⟩; simpa [L.apply_symm_apply] using hy
    have hlint_zero : ∫⁻ x in U, ‖SobolevH1.toLp w x - f x‖ₑ ∂dV = 0 := by
      rw [setLIntegral_riemannianVolume_inter_preimage p hLB_open hLB_sub_t, ← hpre_B]
      have hmp_B : MeasurePreserving L
          ((Module.finBasis ℝ E).addHaar.restrict (L ⁻¹' (B : Set (ModelEuclid E))))
          ((volume : Measure (ModelEuclid E)).restrict (B : Set (ModelEuclid E))) :=
        hmp_L.restrict_preimage B.isOpen.measurableSet
      have hcomp_eq := hmp_B.lintegral_comp_emb L.toHomeomorph.measurableEmbedding
        (fun y : ModelEuclid E ↦
          ENNReal.ofReal (ρ (φ.symm (L.symm y))) *
            ‖SobolevH1.toLp w (φ.symm (L.symm y)) - g y‖ₑ)
      have hrewrite : ∫⁻ z in L ⁻¹' (B : Set (ModelEuclid E)),
            ENNReal.ofReal (ρ (φ.symm z)) * ‖SobolevH1.toLp w (φ.symm z) - f (φ.symm z)‖ₑ
              ∂(Module.finBasis ℝ E).addHaar =
          ∫⁻ y in (B : Set (ModelEuclid E)),
            ENNReal.ofReal (ρ (φ.symm (L.symm y))) *
              ‖SobolevH1.toLp w (φ.symm (L.symm y)) - g y‖ₑ ∂volume := by
        rw [← hcomp_eq]
        refine setLIntegral_congr_fun (B.isOpen.preimage L.continuous).measurableSet fun z hz ↦ ?_
        have hzt : z ∈ φ.target := by simpa only [L.symm_apply_apply] using hB_maps hz
        simp only [f, L.symm_apply_apply, φ.right_inv hzt]
      have h0_ae : (fun y : ModelEuclid E ↦
            ENNReal.ofReal (ρ (φ.symm (L.symm y))) *
              ‖SobolevH1.toLp w (φ.symm (L.symm y)) - g y‖ₑ) =ᵐ[
          (volume : Measure (ModelEuclid E)).restrict (B : Set (ModelEuclid E))]
          fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [hval_ae] with y hy
        simp [hy]
      rw [hrewrite, lintegral_congr_ae h0_ae, lintegral_zero]
    have hmeas : AEMeasurable (fun x ↦ ‖SobolevH1.toLp w x - f x‖ₑ) (dV.restrict U) :=
      ((Lp.aestronglyMeasurable (SobolevH1.toLp w)).restrict.sub
        (hf_smooth.continuousOn.aestronglyMeasurable hU_open.measurableSet)).eNorm
    have h0 := (lintegral_eq_zero_iff' hmeas).mp hlint_zero
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp (by simpa using hx)
  exact ⟨U, hU_open, hpU, f, hf_smooth, hwf_ae⟩

omit [Nonempty M] in
/-- Local divergence-form identity: for a weak eigenfunction `w ∈ H¹(M)` satisfying
`D(w, v) = μ ⟪toLp w, toLp v⟫`, reading `w` in aligned coordinates around `p` yields a weak
solution of `-div(a ∇u) + c u = 0` on a small coordinate ball `B` where `a` is smooth and uniformly
elliptic and `c` is smooth. -/
private lemma exists_local_smooth_ae_eq_of_weak_eigenfunction
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {w : SobolevH1 I M} {μ : ℝ}
    (hw : ∀ v : SobolevH1 I M, SobolevH1.dirichletForm w v =
      μ * ⟪SobolevH1.toLp w, SobolevH1.toLp v⟫_ℝ) (p : M) :
    ∃ (U : Set M), IsOpen U ∧ p ∈ U ∧
      ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f U ∧
        (SobolevH1.toLp w : M → ℝ) =ᵐ[(riemannianVolume I M).restrict U] f := by
  set L := basisAlignEquiv E
  set φ := extChartAt I p
  obtain ⟨Ω, hΩ_mem, hΩ_maps, T, hT_smooth, hT_val⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p L
  let a : ModelEuclid E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y ↦ chartVolumeDensity (I := I) p (φ.symm (L.symm y)) •
      chartInvGramMatrix (I := I) p (φ.symm (L.symm y))
  let c : ModelEuclid E → ℝ := fun y ↦ -μ * chartVolumeDensity (I := I) p (φ.symm (L.symm y))
  obtain ⟨B, hB_mem, hBΩ, _, _, ha_ellip, ha_smooth, hc_smooth, hcoeff⟩ :=
    exists_elliptic_ball_around_point (I := I) (M := M) p hΩ_mem hΩ_maps μ
  -- Step 1: Verify the weak equation `energyFormH1 a 0 c ... = 0` on test functions.
  have hweak_test : ∀ ψ : 𝓓(B, ℝ),
      energyFormH1 a (0 : ModelEuclid E → ModelEuclid E) c
        (W1p.restrictL hBΩ (T w)) (W1p.ofTestFunctionₗ volume B 2 ψ) = 0 := by
    intro ψ
    have hψ_cont : ContDiff ℝ ∞ (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (L z)) :=
      ψ.contDiff.comp L.contDiff
    have hψ_cs : HasCompactSupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (L z)) :=
      ψ.hasCompactSupport.comp_homeomorph L.toHomeomorph
    have hψ_tsupp : tsupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (L z)) ⊆ φ.target := by
      have h1 : tsupport (fun z : E ↦ (ψ : ModelEuclid E → ℝ) (L z)) =
          L ⁻¹' tsupport (ψ : ModelEuclid E → ℝ) :=
        tsupport_comp_eq_preimage (ψ : ModelEuclid E → ℝ) L.toHomeomorph
      rw [h1]
      intro z hz
      have hLz : L z ∈ (B : Set (ModelEuclid E)) := ψ.tsupport_subset hz
      have hLzΩ : L z ∈ (Ω : Set (ModelEuclid E)) := hBΩ hLz
      simpa only [L.symm_apply_apply] using hΩ_maps hLzΩ
    obtain ⟨v_fun, hv_smooth, -, hv_tsupp, hv_eq⟩ :=
      exists_contMDiff_comp_extChartAt_symm_eq (I := I) hψ_cont hψ_cs hψ_tsupp
    let v_ψ : C^∞⟮I, M; ℝ⟯ := ⟨v_fun, hv_smooth⟩
    have hfunc := dirichletForm_sub_mul_inner_eq_energyFormH1 (I := I) (M := M)
      p hBΩ hΩ_maps T hT_smooth μ a c (fun _ ↦ rfl) (fun _ ↦ rfl) hcoeff
      ψ v_ψ hv_tsupp hv_eq hψ_tsupp w
    rw [← hfunc, hw (SobolevH1.ofSmooth v_ψ), sub_self]
  -- Step 2: Extend by density from `𝓓(B, ℝ)` to all `v ∈ H¹₀(B)`.
  have hweak_w1p0 : ∀ v : W1p0 volume B 2,
      energyFormH1 a (0 : ModelEuclid E → ModelEuclid E) c
          (W1p.restrictL hBΩ (T w)) (v : W1p volume B 2) =
        ∫ y in B, (0 : ModelEuclid E → ℝ) y * W1p.value (v : W1p volume B 2) y := by
    intro v
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    exact energyFormH1_w1p0_eq_zero_of_test hcoeff hweak_test v
  -- Step 3: Apply interior elliptic smoothness `exists_contDiffOn_ae_eq_of_contDiffOn`.
  obtain ⟨g, hg_smooth, hg_ae⟩ := ha_ellip.exists_contDiffOn_ae_eq_of_contDiffOn
    ha_smooth contDiffOn_const hc_smooth (f := (0 : ModelEuclid E → ℝ))
    (fun y hy ↦ ⟨B, hy, fun k ↦
      ⟨0, by rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _⟩⟩)
    hweak_w1p0
  -- Step 4: Pull smooth representative `g` back to `U := φ.source ∩ φ⁻¹(L⁻¹(B))`.
  have hval_ae : (fun y ↦ SobolevH1.toLp w (φ.symm (L.symm y))) =ᵐ[
      (volume : Measure (ModelEuclid E)).restrict (B : Set (ModelEuclid E))] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBΩ (hT_val w),
      W1p.value_restrictL_ae hBΩ (T w), hg_ae] with y h1 h2 h3
    exact (h1.symm.trans h2.symm).trans h3
  exact pullback_smooth_ae_eq_chart_ball (I := I) p hB_mem (hΩ_maps.mono_left hBΩ) hg_smooth hval_ae

omit [Nonempty M] in
/-- Global elliptic regularity and classical eigenfunction equation for every weak eigenfunction
`w ∈ H¹(M)` of the Dirichlet form. -/
private lemma exists_smooth_eigenfunction_of_weak
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {w : SobolevH1 I M} {μ : ℝ}
    (hw : ∀ v : SobolevH1 I M, SobolevH1.dirichletForm w v =
      μ * ⟪SobolevH1.toLp w, SobolevH1.toLp v⟫_ℝ) :
    ∃ φ : C^∞⟮I, M; ℝ⟯,
      (SobolevH1.toLp w : M → ℝ) =ᵐ[riemannianVolume I M] φ ∧
        ∀ x : M, laplaceBeltrami I φ x = -μ * φ x := by
  set dV := riemannianVolume I M
  choose U hU_open hpU f hf_smooth hwf_ae using
    exists_local_smooth_ae_eq_of_weak_eigenfunction (I := I) (M := M) hw
  -- Glue local smooth representatives: `f p` and `f q` agree on `U p ∩ U q` by `IsOpenPosMeasure`.
  have hglue : ∀ p q : M, EqOn (f p) (f q) (U p ∩ U q) := by
    intro p q
    have hae_inter : f p =ᵐ[dV.restrict (U p ∩ U q)] f q := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (inter_subset_left (s := U p) (t := U q)) (hwf_ae p),
        ae_restrict_of_ae_restrict_of_subset
          (inter_subset_right (s := U p) (t := U q)) (hwf_ae q)] with x hx1 hx2
      exact hx1.symm.trans hx2
    exact Measure.eqOn_open_of_ae_eq hae_inter ((hU_open p).inter (hU_open q))
      ((hf_smooth p).continuousOn.mono inter_subset_left)
      ((hf_smooth q).continuousOn.mono inter_subset_right)
  let φ_fun : M → ℝ := fun x ↦ f x x
  have hφ_eqOn : ∀ p : M, EqOn φ_fun (f p) (U p) := fun p x hx ↦
    hglue x p ⟨hpU x, hx⟩
  have hφ_smooth : ContMDiff I 𝓘(ℝ) ∞ φ_fun := by
    intro x
    have hev : φ_fun =ᶠ[𝓝 x] f x :=
      Filter.eventually_of_mem ((hU_open x).mem_nhds (hpU x)) (hφ_eqOn x)
    exact ((hf_smooth x).contMDiffAt ((hU_open x).mem_nhds (hpU x))).congr_of_eventuallyEq hev
  let φ : C^∞⟮I, M; ℝ⟯ := ⟨φ_fun, hφ_smooth⟩
  -- Global `a.e.` equality `toLp w =ᵐ[dV] φ` via a finite subcover of compact `M`.
  have hφ_ae : (SobolevH1.toLp w : M → ℝ) =ᵐ[dV] φ := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
      fun x _ ↦ mem_iUnion.mpr ⟨x, hpU x⟩
    have hloc : ∀ p ∈ t, ∀ᵐ x ∂dV, x ∈ U p → SobolevH1.toLp w x = φ x := by
      intro p _
      have h1 := (ae_restrict_iff' (hU_open p).measurableSet).mp (hwf_ae p)
      filter_upwards [h1] with x hx hxp
      exact (hx hxp).trans (hφ_eqOn p hxp).symm
    have hall : ∀ᵐ x ∂dV, ∀ p ∈ t, x ∈ U p → SobolevH1.toLp w x = φ x :=
      (ae_ball_iff t.countable_toSet).mpr hloc
    filter_upwards [hall] with x hx
    obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact hx p hpt hxp
  -- Identify `w = ofSmooth φ` via injectivity of `SobolevH1.toLp`.
  have hw_eq : w = SobolevH1.ofSmooth φ := by
    apply SobolevH1.toLp_injective
    apply Lp.ext
    exact hφ_ae.trans (SobolevH1.toLp_ofSmooth_ae_eq φ).symm
  -- Test against smooth `ψ := -(smoothLaplaceBeltrami I M φ) - μ • φ` to prove `-Δφ = μ φ`.
  let ψ : C^∞⟮I, M; ℝ⟯ := -(smoothLaplaceBeltrami I M φ) - μ • φ
  have hψ_apply : ∀ x : M, ψ x = -laplaceBeltrami I φ x - μ * φ x := fun x ↦ by
    simp [ψ, smoothLaplaceBeltrami_apply]
  have hint_sq_zero : ∫ x, ψ x ^ 2 ∂dV = 0 := by
    have h1 : SobolevH1.dirichletForm (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth ψ) =
        μ * ∫ x, φ x * ψ x ∂dV := by
      rw [← hw_eq, hw (SobolevH1.ofSmooth ψ), hw_eq, SobolevH1.inner_toLp_ofSmooth]
    have h2 : SobolevH1.dirichletForm (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth ψ) =
        ∫ x, ψ x * -laplaceBeltrami I φ x ∂dV := by
      rw [SobolevH1.dirichletForm_comm, SobolevH1.dirichletForm_ofSmooth_right]
      refine integral_congr_ae ?_
      filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq ψ] with x hx
      rw [hx]
    have hint1 : Integrable (fun x ↦ ψ x * -laplaceBeltrami I φ x) dV :=
      ((map_continuous ψ).mul
        (continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp))).neg).integrable_of_compactSpace
    have hint2 : Integrable (fun x ↦ μ * (φ x * ψ x)) dV :=
      (continuous_const.mul ((map_continuous φ).mul (map_continuous ψ))).integrable_of_compactSpace
    have hsub : ∫ x, (ψ x * -laplaceBeltrami I φ x - μ * (φ x * ψ x)) ∂dV = 0 := by
      rw [integral_sub hint1 hint2, integral_const_mul, ← h1, ← h2, sub_self]
    have hpt : (fun x ↦ ψ x ^ 2) = fun x ↦ ψ x * -laplaceBeltrami I φ x - μ * (φ x * ψ x) := by
      ext x
      rw [hψ_apply]
      ring
    rw [hpt]
    exact hsub
  have hψ_ae0 : (fun x ↦ ψ x ^ 2) =ᵐ[dV] 0 := by
    have hcont : Continuous fun x ↦ ψ x ^ 2 := (map_continuous ψ).pow 2
    exact (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (ψ x))
      hcont.integrable_of_compactSpace).mp hint_sq_zero
  have hψ_zero : ∀ x : M, ψ x = 0 := by
    have heq : EqOn (fun x ↦ ψ x ^ 2) 0 (univ : Set M) :=
      Measure.eqOn_open_of_ae_eq (by simpa [Measure.restrict_univ] using hψ_ae0) isOpen_univ
        ((map_continuous ψ).pow 2).continuousOn continuousOn_const
    intro x
    exact sq_eq_zero_iff.mp (heq (mem_univ x))
  refine ⟨φ, hφ_ae, fun x ↦ ?_⟩
  have hx := hψ_zero x
  rw [hψ_apply] at hx
  linarith

/-! ### 3. Assembly of `LaplaceBeltramiSpectralResolution` -/

/-- **Existence of a discrete smooth spectral resolution of the Laplace–Beltrami operator**
under standard Lean axioms: every nonempty compact smooth boundaryless Riemannian manifold of
positive dimension admits a complete $L_2$-orthonormal smooth eigenbasis
`LaplaceBeltramiSpectralResolution I M`. -/
theorem exists_laplaceBeltramiSpectralResolution (hd : 0 < Module.finrank ℝ E) :
    Nonempty (LaplaceBeltramiSpectralResolution I M) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  set dV := riemannianVolume I M
  set V := riemannianTotalVolume I M
  set μ_norm := normalizedRiemannianVolume I M
  have hV_pos : 0 < V := riemannianTotalVolume_pos (I := I) (M := M)
  have hdV_univ_ne0 : dV Set.univ ≠ 0 := by
    rw [← ofReal_riemannianTotalVolume (I := I) (M := M)]
    exact (ENNReal.ofReal_pos.mpr hV_pos).ne'
  have hdV_univ_ne_top : dV Set.univ ≠ ⊤ := measure_ne_top dV Set.univ
  have _ : μ_norm.IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul dV (ENNReal.inv_ne_zero.mpr hdV_univ_ne_top)
  -- Step 1: Variational eigenbasis of `⟪·, ·⟫_{H¹}` relative to `toLp : H¹(M) →L[ℝ] L²(dV)`.
  let B_form : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ := innerSL ℝ
  have hB_coerc : IsCoercive B_form :=
    ⟨1, zero_lt_one, fun w ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]; linarith⟩
  have hB_symm : ∀ u v : SobolevH1 I M, B_form u v = B_form v u := fun u v ↦ real_inner_comm v u
  have hJ_comp : IsCompactOperator (SobolevH1.toLp (I := I) (M := M)) :=
    isCompactOperator_sobolevH1_toLp
  have hJ_dense : DenseRange (SobolevH1.toLp (I := I) (M := M)) :=
    denseRange_sobolevH1_toLp
  obtain ⟨s, b_s, κ, u_s, hb_s, hκ_pos, _, hJu_s, heq_s, -⟩ :=
    hB_coerc.exists_hilbertBasis_forall_apply_eq_smul_inner hJ_comp hJ_dense hB_symm
  -- Step 2: `s` is infinite and `{x : s | κ x ≤ C}` is finite for every `C`, so reindex by `ℕ`.
  have _ : Infinite s := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have hfin_lp : FiniteDimensional ℝ (Lp ℝ 2 dV) := by
      have _ : Fintype s := Fintype.ofFinite s
      let f_lin : Lp ℝ 2 dV →ₗ[ℝ] (s → ℝ) :=
        { toFun := fun x i ↦ b_s.repr x i
          map_add' := fun x y ↦ by ext i; simp
          map_smul' := fun c x ↦ by ext i; simp }
      have hf_inj : Function.Injective f_lin := fun x y hxy ↦ by
        apply b_s.repr.injective
        ext i
        exact congrFun hxy i
      exact Module.Finite.of_injective f_lin hf_inj
    exact not_finiteDimensional_L2_riemannianVolume (I := I) (M := M) hd hfin_lp
  have hfin_κ : ∀ C : ℝ, {x : s | κ x ≤ C}.Finite :=
    hB_coerc.finite_setOf_le_of_orthonormal hJ_comp
      (by rw [← hb_s]; exact b_s.orthonormal) hκ_pos hJu_s heq_s
  obtain ⟨e, he_mono⟩ := exists_equiv_monotone_comp_of_finite_setOf_le κ hfin_κ
  have he_tendsto : Tendsto (κ ∘ e) atTop atTop :=
    tendsto_comp_atTop_of_finite_setOf_le hfin_κ e.injective
  have hB_orth : Orthonormal ℝ (fun k : ℕ ↦ b_s (e k)) :=
    b_s.orthonormal.comp e e.injective
  have hB_bot : (Submodule.span ℝ (Set.range (fun k : ℕ ↦ b_s (e k))))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    apply b_s.repr.injective
    ext x
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b_s.repr_apply_apply]
    have hx_mem : b_s x ∈ Set.range (fun k : ℕ ↦ b_s (e k)) := ⟨e.symm x, by simp⟩
    exact (Submodule.mem_orthogonal _ f).mp hf (b_s x) (Submodule.subset_span hx_mem)
  let B_real : HilbertBasis ℕ ℝ (Lp ℝ 2 dV) :=
    HilbertBasis.mkOfOrthogonalEqBot hB_orth hB_bot
  let w_seq : ℕ → SobolevH1 I M := fun k ↦ u_s (e k)
  let lam : ℕ → ℝ := fun k ↦ κ (e k) - 1
  have hB_real_eq : ∀ k : ℕ, SobolevH1.toLp (w_seq k) = B_real k := fun k ↦ by
    have h1 : B_real k = b_s (e k) :=
      congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hB_orth hB_bot) k
    rw [h1, hb_s]
    exact hJu_s (e k)
  have hw_weak : ∀ (k : ℕ) (v : SobolevH1 I M),
      SobolevH1.dirichletForm (w_seq k) v =
        lam k * ⟪SobolevH1.toLp (w_seq k), SobolevH1.toLp v⟫_ℝ := fun k v ↦ by
    rw [SobolevH1.dirichletForm_apply]
    have h := heq_s (e k) v
    dsimp only [B_form] at h
    rw [innerSL_apply_apply] at h
    dsimp only [w_seq, lam]
    rw [h]
    ring
  have hlam_nonneg : ∀ k : ℕ, 0 ≤ lam k := fun k ↦ by
    have h0 := SobolevH1.dirichletForm_self_nonneg (w_seq k)
    rw [hw_weak k (w_seq k), real_inner_self_eq_norm_sq, hB_real_eq k, B_real.orthonormal.1 k,
      one_pow, mul_one] at h0
    exact h0
  have hlam_mono : Monotone lam := fun i j hij ↦ sub_le_sub_right (he_mono hij) 1
  have hlam_tendsto : Tendsto lam atTop atTop :=
    he_tendsto.atTop_add tendsto_const_nhds
  have hlam_zero : lam 0 = 0 := by
    apply le_antisymm _ (hlam_nonneg 0)
    by_contra hpos
    push Not at hpos
    have horth_one : ∀ k : ℕ,
        ⟪B_real k, SobolevH1.toLp (SobolevH1.ofSmooth (1 : C^∞⟮I, M; ℝ⟯))⟫_ℝ = 0 := by
      intro k
      have hk_pos : 0 < lam k := hpos.trans_le (hlam_mono (Nat.zero_le k))
      have h := hw_weak k (SobolevH1.ofSmooth (1 : C^∞⟮I, M; ℝ⟯))
      rw [SobolevH1.dirichletForm_ofSmooth_one, hB_real_eq k] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hk_pos.ne'
    have hone_zero : SobolevH1.toLp (SobolevH1.ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) = 0 := by
      apply B_real.repr.injective
      ext k
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, B_real.repr_apply_apply, horth_one k]
    have hnorm1 : ‖SobolevH1.toLp (SobolevH1.ofSmooth (1 : C^∞⟮I, M; ℝ⟯))‖ ^ 2 = V := by
      rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth]
      simpa [V] using integral_const_riemannianVolume (I := I) (M := M) (1 : ℝ)
    rw [hone_zero, norm_zero, zero_pow two_ne_zero] at hnorm1
    linarith
  -- Step 3: Smooth classical real eigenfunctions `φ_seq k : C^∞⟮I, M; ℝ⟯` via elliptic regularity.
  choose φ_seq hφ_ae hφ_eig using fun k : ℕ ↦
    exists_smooth_eigenfunction_of_weak (I := I) (M := M) (hw_weak k)
  -- Step 4: Scale by `√V` and complexify to obtain `eigenfun : ℕ → M → ℂ` for `μ_norm`.
  let eigenfun : ℕ → M → ℂ := fun k x ↦ ((Real.sqrt V * φ_seq k x : ℝ) : ℂ)
  have heigenfun_mem : ∀ k : ℕ, eigenfun k ∈ laplaceBeltramiEigenspace I M (lam k) := by
    intro k
    have hdiff : ContMDiff I 𝓘(ℝ, ℂ) 2 (eigenfun k) :=
      (Complex.ofRealCLM.contDiff.contMDiff.of_le le_top).comp
        (((ContinuousLinearMap.lsmul ℝ ℝ (Real.sqrt V)).contDiff.contMDiff.of_le le_top).comp
          ((φ_seq k).contMDiff.of_le (by simp)))
    refine ⟨hdiff, fun x ↦ ?_⟩
    have hscale : (fun y ↦ Real.sqrt V * φ_seq k y) = Real.sqrt V • (φ_seq k : M → ℝ) := rfl
    change complexLaplaceBeltrami I (fun y ↦ ((Real.sqrt V * φ_seq k y : ℝ) : ℂ)) x = _
    rw [complexLaplaceBeltrami_ofReal, hscale,
      laplaceBeltrami_smul (I := I) (Real.sqrt V) ((φ_seq k).contMDiff.of_le (by simp)),
      hφ_eig k x]
    simp only [eigenfun]
    push_cast
    ring
  have hmemLp_eig : ∀ k : ℕ, MemLp (eigenfun k) 2 μ_norm := by
    intro k
    have hcont : Continuous (eigenfun k) :=
      (heigenfun_mem k).1.continuous
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (mem_univ x))
  let v_norm : ℕ → Lp ℂ 2 μ_norm := fun k ↦ (hmemLp_eig k).toLp (eigenfun k)
  -- Helper relating integrals against `μ_norm` and `dV`.
  have hμ_inv_real : ((dV Set.univ)⁻¹).toReal = V⁻¹ := by
    rw [← ofReal_riemannianTotalVolume (I := I) (M := M), ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hV_pos.le]
  have hint_μ_eq : ∀ g : M → ℂ, ∫ x, g x ∂μ_norm = V⁻¹ • ∫ x, g x ∂dV := fun g ↦ by
    change ∫ x, g x ∂((dV Set.univ)⁻¹ • dV) = V⁻¹ • ∫ x, g x ∂dV
    rw [integral_smul_measure, hμ_inv_real]
  have hint_ofReal_dV : ∀ (g : M → ℝ), Integrable g dV →
      ∫ x, (g x : ℂ) ∂dV = ((∫ x, g x ∂dV : ℝ) : ℂ) := fun g hg ↦ by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hg
  -- Orthonormality of `v_norm` in `Lp ℂ 2 μ_norm`.
  have horth_norm : Orthonormal ℂ v_norm := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪v_norm j x, v_norm k x⟫_ℂ) =ᵐ[μ_norm]
        fun x ↦ (((Real.sqrt V) ^ 2 * (φ_seq j x * φ_seq k x) : ℝ) : ℂ) := by
      filter_upwards [(hmemLp_eig j).coeFn_toLp, (hmemLp_eig k).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply]
      dsimp only [eigenfun]
      rw [Complex.conj_ofReal]
      push_cast
      ring
    rw [integral_congr_ae hae, hint_μ_eq, Complex.real_smul]
    have hreal : ∫ x, (((Real.sqrt V) ^ 2 * (φ_seq j x * φ_seq k x) : ℝ) : ℂ) ∂dV =
        ((V * ∫ x, φ_seq j x * φ_seq k x ∂dV : ℝ) : ℂ) := by
      rw [hint_ofReal_dV (fun x ↦ (Real.sqrt V) ^ 2 * (φ_seq j x * φ_seq k x))
        ((continuous_const.mul ((map_continuous (φ_seq j)).mul
          (map_continuous (φ_seq k)))).integrable_of_compactSpace),
        Real.sq_sqrt hV_pos.le, integral_const_mul]
    rw [hreal, ← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]
    have hinner_real : ∫ x, φ_seq j x * φ_seq k x ∂dV = if j = k then 1 else 0 := by
      have hB : ⟪B_real j, B_real k⟫_ℝ = if j = k then 1 else 0 :=
        orthonormal_iff_ite.mp B_real.orthonormal j k
      rw [← hB, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ_ae j, hφ_ae k] with x hx1 hx2
      rw [← hB_real_eq j, ← hB_real_eq k, hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner_real]
    split_ifs <;> simp
  -- Completeness of `v_norm` in `Lp ℂ 2 μ_norm` by splitting into real and imaginary parts.
  have hspan_orth_bot : (Submodule.span ℂ (Set.range v_norm))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have horth_f : ∀ k : ℕ, ⟪v_norm k, f⟫_ℂ = 0 := fun k ↦
      (Submodule.mem_orthogonal _ f).mp hf (v_norm k) (Submodule.subset_span ⟨k, rfl⟩)
    -- Map `Re f` and `Im f` from `Lp ℝ 2 μ_norm` into `Lp ℝ 2 dV`.
    have hdV_eq_smul : dV = ENNReal.ofReal V • μ_norm := by
      change dV = ENNReal.ofReal V • ((dV Set.univ)⁻¹ • dV)
      rw [smul_smul, ofReal_riemannianTotalVolume (I := I) (M := M),
        ENNReal.mul_inv_cancel hdV_univ_ne0 hdV_univ_ne_top, one_smul]
    have hf_re_mem : MemLp (fun x ↦ (f x).re) 2 dV := by
      rw [hdV_eq_smul]
      exact (Complex.reCLM.comp_memLp f).smul_measure ENNReal.ofReal_ne_top
    have hf_im_mem : MemLp (fun x ↦ (f x).im) 2 dV := by
      rw [hdV_eq_smul]
      exact (Complex.imCLM.comp_memLp f).smul_measure ENNReal.ofReal_ne_top
    have hre_orth : ∀ k : ℕ, ⟪B_real k, hf_re_mem.toLp (fun x ↦ (f x).re)⟫_ℝ = 0 ∧
        ⟪B_real k, hf_im_mem.toLp (fun x ↦ (f x).im)⟫_ℝ = 0 := by
      intro k
      have hk := horth_f k
      rw [L2.inner_def] at hk
      have hae : (fun x ↦ ⟪v_norm k x, f x⟫_ℂ) =ᵐ[μ_norm]
          fun x ↦ ((Real.sqrt V * φ_seq k x : ℝ) : ℂ) * f x := by
        filter_upwards [(hmemLp_eig k).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, mul_comm]
        dsimp only [eigenfun]
        rw [Complex.conj_ofReal]
      rw [integral_congr_ae hae, hint_μ_eq, Complex.real_smul] at hk
      have hint_c : Integrable (fun x ↦ ((Real.sqrt V * φ_seq k x : ℝ) : ℂ) * f x) dV := by
        have hmem1 : MemLp (fun x ↦ ((Real.sqrt V * φ_seq k x : ℝ) : ℂ)) 2 dV := by
          have hcont : Continuous fun x ↦ ((Real.sqrt V * φ_seq k x : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp (continuous_const.mul (map_continuous (φ_seq k)))
          obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
          exact MemLp.of_bound hcont.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (mem_univ x))
        have hmem2 : MemLp (f : M → ℂ) 2 dV := by
          rw [hdV_eq_smul]
          exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
        exact hmem1.integrable_mul hmem2
      have hzero_int : ∫ x, ((Real.sqrt V * φ_seq k x : ℝ) : ℂ) * f x ∂dV = 0 :=
        (mul_eq_zero.mp hk).resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero hV_pos.ne'))
      have hre0 : ∫ x, (Real.sqrt V * φ_seq k x) * (f x).re ∂dV = 0 := by
        have h := congrArg Complex.re hzero_int
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c] at h
        simpa [Complex.mul_re] using h
      have him0 : ∫ x, (Real.sqrt V * φ_seq k x) * (f x).im ∂dV = 0 := by
        have h := congrArg Complex.im hzero_int
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c] at h
        simpa [Complex.mul_im] using h
      have hsqrt_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
      constructor
      · rw [L2.inner_def]
        have hae_r : (fun x ↦ ⟪B_real k x, hf_re_mem.toLp (fun x ↦ (f x).re) x⟫_ℝ) =ᵐ[dV]
            fun x ↦ φ_seq k x * (f x).re := by
          filter_upwards [hφ_ae k, hf_re_mem.coeFn_toLp] with x hx1 hx2
          rw [← hB_real_eq k, hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [integral_congr_ae hae_r]
        have hfac : Real.sqrt V * ∫ x, φ_seq k x * (f x).re ∂dV = 0 := by
          rw [← integral_const_mul]
          simpa [mul_assoc] using hre0
        exact (mul_eq_zero.mp hfac).resolve_left hsqrt_ne
      · rw [L2.inner_def]
        have hae_i : (fun x ↦ ⟪B_real k x, hf_im_mem.toLp (fun x ↦ (f x).im) x⟫_ℝ) =ᵐ[dV]
            fun x ↦ φ_seq k x * (f x).im := by
          filter_upwards [hφ_ae k, hf_im_mem.coeFn_toLp] with x hx1 hx2
          rw [← hB_real_eq k, hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [integral_congr_ae hae_i]
        have hfac : Real.sqrt V * ∫ x, φ_seq k x * (f x).im ∂dV = 0 := by
          rw [← integral_const_mul]
          simpa [mul_assoc] using him0
        exact (mul_eq_zero.mp hfac).resolve_left hsqrt_ne
    have hre_zero : hf_re_mem.toLp (fun x ↦ (f x).re) = 0 := by
      apply B_real.repr.injective
      ext k
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, B_real.repr_apply_apply, (hre_orth k).1]
    have him_zero : hf_im_mem.toLp (fun x ↦ (f x).im) = 0 := by
      apply B_real.repr.injective
      ext k
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, B_real.repr_apply_apply, (hre_orth k).2]
    have hf_ae0_dV : (f : M → ℂ) =ᵐ[dV] 0 := by
      have h1 : (fun x ↦ (f x).re) =ᵐ[dV] 0 :=
        hf_re_mem.coeFn_toLp.symm.trans (hre_zero ▸ Lp.coeFn_zero ℝ 2 dV)
      have h2 : (fun x ↦ (f x).im) =ᵐ[dV] 0 :=
        hf_im_mem.coeFn_toLp.symm.trans (him_zero ▸ Lp.coeFn_zero ℝ 2 dV)
      filter_upwards [h1, h2] with x hx1 hx2
      exact Complex.ext hx1 hx2
    have hf_ae0_μ : (f : M → ℂ) =ᵐ[μ_norm] 0 :=
      Measure.ae_smul_measure hf_ae0_dV _
    exact Lp.ext (hf_ae0_μ.trans (Lp.coeFn_zero ℂ 2 μ_norm).symm)
  let B_complex : HilbertBasis ℕ ℂ (Lp ℂ 2 μ_norm) :=
    HilbertBasis.mkOfOrthogonalEqBot horth_norm hspan_orth_bot
  have hB_complex_ae : ∀ k : ℕ, (B_complex k : M → ℂ) =ᵐ[μ_norm] eigenfun k := fun k ↦ by
    have h1 : B_complex k = v_norm k := by simp [B_complex]
    rw [h1]
    exact (hmemLp_eig k).coeFn_toLp
  -- Step 5: Smooth eigenspace completeness via Green's second identity and Hilbert-basis expansion.
  have heigenspace_complete : ∀ r : ℝ,
      laplaceBeltramiEigenspace I M r ≤
        Submodule.span ℂ {u : M → ℂ | ∃ k : ℕ, lam k = r ∧ eigenfun k = u} := by
    intro r u hu
    have hu_diff : ContMDiff I 𝓘(ℝ, ℂ) 2 u := hu.1
    have hu_re_diff : ContMDiff I 𝓘(ℝ) 2 (fun x ↦ (u x).re) :=
      (Complex.reCLM.contDiff.contMDiff.of_le le_top).comp hu_diff
    have hu_im_diff : ContMDiff I 𝓘(ℝ) 2 (fun x ↦ (u x).im) :=
      (Complex.imCLM.contDiff.contMDiff.of_le le_top).comp hu_diff
    have hu_re_eig : ∀ x : M, laplaceBeltrami I (fun y ↦ (u y).re) x = -r * (u x).re := fun x ↦ by
      have h := congrArg Complex.re (hu.2 x)
      simpa [complexLaplaceBeltrami_re] using h
    have hu_im_eig : ∀ x : M, laplaceBeltrami I (fun y ↦ (u y).im) x = -r * (u x).im := fun x ↦ by
      have h := congrArg Complex.im (hu.2 x)
      simpa [complexLaplaceBeltrami_im] using h
    have hu_memLp : MemLp u 2 μ_norm := by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu_diff.continuous.continuousOn
      exact MemLp.of_bound hu_diff.continuous.aestronglyMeasurable C
        (ae_of_all _ fun x ↦ hC x (mem_univ x))
    let u_Lp : Lp ℂ 2 μ_norm := hu_memLp.toLp u
    -- Orthogonality of `u_Lp` to every `B_complex k` with `lam k ≠ r`.
    have horth_ne : ∀ k : ℕ, lam k ≠ r → B_complex.repr u_Lp k = 0 := by
      intro k hk_ne
      rw [B_complex.repr_apply_apply]
      have hgreen_re : ∫ x, φ_seq k x * (u x).re ∂dV = 0 := by
        have h := integral_mul_laplaceBeltrami_right_eq_left (I := I)
          ((φ_seq k).contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hu_re_diff
        simp only [hu_re_eig, hφ_eig k] at h
        have h1 : (fun x ↦ φ_seq k x * (-r * (u x).re)) = fun x ↦ -r * (φ_seq k x * (u x).re) := by
          ext x; ring
        have h2 : (fun x ↦ -lam k * φ_seq k x * (u x).re) =
            fun x ↦ -lam k * (φ_seq k x * (u x).re) := by
          ext x; ring
        rw [h1, h2, integral_const_mul, integral_const_mul] at h
        have hdiff : (lam k - r) * ∫ x, φ_seq k x * (u x).re ∂dV = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hk_ne)
      have hgreen_im : ∫ x, φ_seq k x * (u x).im ∂dV = 0 := by
        have h := integral_mul_laplaceBeltrami_right_eq_left (I := I)
          ((φ_seq k).contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hu_im_diff
        simp only [hu_im_eig, hφ_eig k] at h
        have h1 : (fun x ↦ φ_seq k x * (-r * (u x).im)) = fun x ↦ -r * (φ_seq k x * (u x).im) := by
          ext x; ring
        have h2 : (fun x ↦ -lam k * φ_seq k x * (u x).im) =
            fun x ↦ -lam k * (φ_seq k x * (u x).im) := by
          ext x; ring
        rw [h1, h2, integral_const_mul, integral_const_mul] at h
        have hdiff : (lam k - r) * ∫ x, φ_seq k x * (u x).im ∂dV = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hk_ne)
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪B_complex k x, u_Lp x⟫_ℂ) =ᵐ[μ_norm]
          fun x ↦ ((Real.sqrt V * (φ_seq k x * (u x).re) : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt V * (φ_seq k x * (u x).im) : ℝ) : ℂ) := by
        filter_upwards [hB_complex_ae k, hu_memLp.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply]
        dsimp only [eigenfun]
        rw [Complex.conj_ofReal]
        apply Complex.ext <;> simp <;> ring
      rw [integral_congr_ae hae, hint_μ_eq, Complex.real_smul]
      have hint1 : Integrable (fun x ↦ ((Real.sqrt V * (φ_seq k x * (u x).re) : ℝ) : ℂ)) dV :=
        (Complex.continuous_ofReal.comp (continuous_const.mul ((map_continuous (φ_seq k)).mul
          hu_re_diff.continuous))).integrable_of_compactSpace
      have hint2 : Integrable
          (fun x ↦ Complex.I * ((Real.sqrt V * (φ_seq k x * (u x).im) : ℝ) : ℂ)) dV :=
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul
          ((map_continuous (φ_seq k)).mul hu_im_diff.continuous)))).integrable_of_compactSpace
      rw [integral_add hint1 hint2, integral_const_mul,
        hint_ofReal_dV (fun x ↦ Real.sqrt V * (φ_seq k x * (u x).re))
          ((continuous_const.mul ((map_continuous (φ_seq k)).mul
            hu_re_diff.continuous)).integrable_of_compactSpace),
        hint_ofReal_dV (fun x ↦ Real.sqrt V * (φ_seq k x * (u x).im))
          ((continuous_const.mul ((map_continuous (φ_seq k)).mul
            hu_im_diff.continuous)).integrable_of_compactSpace)]
      simp [integral_const_mul, hgreen_re, hgreen_im]
    -- Finitely many indices satisfy `lam k = r`.
    have hfin_r : {k : ℕ | lam k = r}.Finite := by
      have hbd : ∀ᶠ k : ℕ in atTop, r + 1 ≤ lam k :=
        hlam_tendsto.eventually (Filter.eventually_ge_atTop (r + 1))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbd
      exact (Set.finite_lt_nat N).subset fun k (hk : lam k = r) ↦ by
        by_contra hge
        have := hN k (not_lt.mp hge)
        linarith
    let F_r : Finset ℕ := hfin_r.toFinset
    let c_u : ℕ → ℂ := fun k ↦ B_complex.repr u_Lp k
    have hu_Lp_eq : u_Lp = ∑ k ∈ F_r, c_u k • B_complex k := by
      rw [← (B_complex.hasSum_repr u_Lp).tsum_eq]
      exact tsum_eq_sum fun k hk ↦ by
        have hne : lam k ≠ r := fun heq ↦ hk (hfin_r.mem_toFinset.mpr heq)
        simp [horth_ne k hne]
    -- Translate `u_Lp = ∑ k ∈ F_r, c_u k • B_complex k` to pointwise equality everywhere on `M`.
    have hsum_ae : (u_Lp : M → ℂ) =ᵐ[μ_norm]
        fun x ↦ ∑ k ∈ F_r, c_u k * eigenfun k x := by
      rw [hu_Lp_eq]
      clear hu_Lp_eq
      induction F_r using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℂ 2 μ_norm] with x hx
        simp
      | @insert k₀ s hk₀ ih =>
        rw [Finset.sum_insert hk₀]
        filter_upwards [Lp.coeFn_add (c_u k₀ • B_complex k₀) (∑ k ∈ s, c_u k • B_complex k),
          Lp.coeFn_smul (c_u k₀) (B_complex k₀), hB_complex_ae k₀, ih] with x hadd hsmul hB hih
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hB, smul_eq_mul, hih, Finset.sum_insert hk₀]
    have hu_ae_sum : u =ᵐ[μ_norm] fun x ↦ ∑ k ∈ F_r, c_u k * eigenfun k x :=
      hu_memLp.coeFn_toLp.symm.trans hsum_ae
    have hcont_sum : Continuous fun x ↦ ∑ k ∈ F_r, c_u k * eigenfun k x := by
      have := fun k : ℕ ↦ (heigenfun_mem k).1.continuous
      fun_prop
    have hu_eq : u = ∑ k ∈ F_r, c_u k • eigenfun k := by
      have heq_on := Measure.eqOn_open_of_ae_eq
        (by simpa [Measure.restrict_univ] using hu_ae_sum) isOpen_univ
        hu_diff.continuous.continuousOn hcont_sum.continuousOn
      ext x
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heq_on (mem_univ x)
    rw [hu_eq]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨k, hfin_r.mem_toFinset.mp hk, rfl⟩
  exact ⟨{
    eigenfun := eigenfun
    eigenval := lam
    eigenval_zero := hlam_zero
    eigenval_mono := hlam_mono
    tendsto_eigenval_atTop := hlam_tendsto
    mem_and_complete_eigenspace := ⟨heigenfun_mem, heigenspace_complete⟩
    hilbertBasis := ⟨B_complex, hB_complex_ae⟩
  }⟩

end Existence

end PaperLib.Riemannian
