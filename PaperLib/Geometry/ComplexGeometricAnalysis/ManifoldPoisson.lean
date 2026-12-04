/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

import Mathlib.MeasureTheory.Integral.CompactlySupported
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Smooth Poisson Solver and Chart Divergence Infrastructure on Closed Riemannian Manifolds

This module provides (under standard Lean axioms) elliptic PDE and chart coordinate infrastructure
on
compact
connected smooth Riemannian manifolds `(M, g)` without boundary:

1. **Chart divergence-form bridge**: `finBasisToEuclidean`, `chartInv`, `chartDivCoeff`,
   volume coordinate change (`setIntegral_riemannianVolume_eq_coord`,
   `integral_riemannianVolume_eq_coord`), test-function lifting (`exists_smooth_lift_testFunction`),
   and Dirichlet-form matching (`integral_inner_mgradient_eq_energyFormH1`).
2. **Classical smooth Poisson solver** (`existsUnique_smooth_laplaceBeltrami_eq`): given any smooth
   zero-mean function `f : C^∞⟮I, M; ℝ⟯`, there exists a unique smooth zero-mean function
   `w : C^∞⟮I, M; ℝ⟯` solving `laplaceBeltrami I w = f`.
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory Metric Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions Gradient Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti.Manifold

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

section CoordinateEquiv

/-- The canonical continuous linear equivalence from a finite-dimensional real normed space `E` to
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` sending `Module.finBasis ℝ E` to the standard
orthonormal basis. -/
def finBasisToEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

@[simp]
theorem finBasisToEuclidean_finBasis (i : Fin (Module.finrank ℝ E)) :
    finBasisToEuclidean E (Module.finBasis ℝ E i) =
      EuclideanSpace.single i (1 : ℝ) := by
  simp [finBasisToEuclidean, EuclideanSpace.basisFun_apply]

@[simp]
theorem finBasisToEuclidean_symm_single (i : Fin (Module.finrank ℝ E)) :
    (finBasisToEuclidean E).symm (EuclideanSpace.single i (1 : ℝ)) =
      Module.finBasis ℝ E i := by
  simpa only [finBasisToEuclidean_finBasis] using
    (finBasisToEuclidean E).symm_apply_apply (Module.finBasis ℝ E i)

end CoordinateEquiv

section EllipticityCompact

/-- A continuous field of positive-definite real symmetric matrices on a compact set `K` is
uniformly elliptic on `K`. -/
theorem exists_uniformlyEllipticOn_of_continuousOn_posDef {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {K : Set X} (hK : IsCompact K)
    {a : X → Matrix ι ι ℝ} (ha : ContinuousOn a K)
    (hpos : ∀ x ∈ K, (a x).PosDef) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn K a lam Lam := by
  by_cases hKempty : K = ∅
  · subst hKempty
    exact ⟨1, 1, TauCeti.PDE.uniformlyEllipticOn_iff.2
      ⟨zero_lt_one, le_rfl, fun _ hx ↦ False.elim hx⟩⟩
  by_cases hι : IsEmpty ι
  · refine ⟨1, 1, TauCeti.PDE.uniformlyEllipticOn_iff.2
      ⟨zero_lt_one, le_rfl, fun x _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
    · have hξ : ξ = 0 := Subsingleton.elim _ _
      simp [hξ]
    · have hξ : ξ = 0 := Subsingleton.elim _ _
      simp [hξ]
  have hneK : K.Nonempty := Set.nonempty_iff_ne_empty.2 hKempty
  have : Nonempty ι := not_isEmpty_iff.1 hι
  have hS_ne : (sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
    simp
  have hS_comp : IsCompact (sphere (0 : EuclideanSpace ℝ ι) 1) := isCompact_sphere 0 1
  have hKS_comp : IsCompact (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) := hK.prod hS_comp
  have hKS_ne : (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty := hneK.prod hS_ne
  let q : X × EuclideanSpace ℝ ι → ℝ := fun p ↦ (a p.1).toQuadraticForm' p.2
  have hq_cont : ContinuousOn q (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) := by
    have hq_eq : q = fun p ↦ ∑ i, ∑ j, p.2 i * (a p.1 i j * p.2 j) := by
      ext ⟨x, ξ⟩
      simp [q, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hq_eq]
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hp2 : ContinuousOn (fun p : X × EuclideanSpace ℝ ι ↦ p.2 i)
        (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) :=
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
    have hp2j : ContinuousOn (fun p : X × EuclideanSpace ℝ ι ↦ p.2 j)
        (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) :=
      ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
    have haij : ContinuousOn (fun p : X × EuclideanSpace ℝ ι ↦ a p.1 i j)
        (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) :=
      ((continuous_apply_apply i j).comp_continuousOn (ha.comp continuousOn_fst mapsTo_fst_prod))
    exact hp2.mul (haij.mul hp2j)
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := hKS_comp.exists_isMinOn hKS_ne hq_cont
  have hlam_pos : 0 < q pmin := by
    have hne0 : (pmin.2 : ι → ℝ) ≠ 0 := by
      intro h0
      have h1 : ‖pmin.2‖ = 1 := by simpa using hpmin_mem.2
      have h2 : pmin.2 = 0 := by
        ext i
        exact congrFun h0 i
      rw [h2, norm_zero] at h1
      norm_num at h1
    simpa [q, Matrix.toQuadraticForm'_apply, star_trivial] using
      (hpos pmin.1 hpmin_mem.1).dotProduct_mulVec_pos hne0
  let b : X × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ |p.2.1 ⬝ᵥ (a p.1 *ᵥ p.2.2)|
  have hb_cont : ContinuousOn b
      (K ×ˢ (sphere (0 : EuclideanSpace ℝ ι) 1 ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1)) := by
    have hb_eq : b = fun p ↦ |∑ i, ∑ j, p.2.1 i * (a p.1 i j * p.2.2 j)| := by
      ext ⟨x, η, ξ⟩
      simp [b, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hb_eq]
    refine ContinuousOn.abs (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ ?_)
    let S₂ := K ×ˢ (sphere (0 : EuclideanSpace ℝ ι) 1 ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1)
    have h1 : ContinuousOn (fun p : X × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2.1 i) S₂ :=
      ((EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_snd)).continuousOn
    have h2 : ContinuousOn (fun p : X × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2.2 j) S₂ :=
      ((EuclideanSpace.proj j).continuous.comp (continuous_snd.comp continuous_snd)).continuousOn
    have h3 : ContinuousOn (fun p : X × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ a p.1 i j) S₂ :=
      (continuous_apply_apply i j).comp_continuousOn (ha.comp continuousOn_fst mapsTo_fst_prod)
    exact h1.mul (h3.mul h2)
  obtain ⟨pmax, _, hpmax⟩ :=
    (hK.prod (hS_comp.prod hS_comp)).exists_isMaxOn (hneK.prod (hS_ne.prod hS_ne)) hb_cont
  refine ⟨q pmin, max (q pmin) (b pmax), TauCeti.PDE.uniformlyEllipticOn_iff.2
    ⟨hlam_pos, le_max_left _ _, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
  · by_cases hξ : ξ = 0
    · simp [hξ]
    · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      set u : EuclideanSpace ℝ ι := ‖ξ‖⁻¹ • ξ
      have hu : u ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
      have hmin : q pmin ≤ q (x, u) := hpmin ⟨hx, hu⟩
      have hscale : q (x, u) = (‖ξ‖ ^ 2)⁻¹ * (a x).toQuadraticForm' ξ := by
        simp [q, u, Matrix.toQuadraticForm'_apply, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul]
        ring
      rw [hscale, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hnorm)] at hmin
      exact hmin
  · by_cases hη : η = 0
    · simp [hη]
    · by_cases hξ : ξ = 0
      · simp [hξ]
      · have hη_pos : 0 < ‖η‖ := norm_pos_iff.2 hη
        have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
        set u : EuclideanSpace ℝ ι := ‖η‖⁻¹ • η
        set v : EuclideanSpace ℝ ι := ‖ξ‖⁻¹ • ξ
        have hu : u ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hη_pos.ne']
        have hv : v ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
          simp [v, norm_smul, inv_mul_cancel₀ hξ_pos.ne']
        have hmax : b (x, u, v) ≤ b pmax := hpmax ⟨hx, hu, hv⟩
        have hscale : b (x, u, v) = |η ⬝ᵥ (a x *ᵥ ξ)| / (‖η‖ * ‖ξ‖) := by
          simp only [b, u, v, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
            smul_dotProduct, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hη_pos, abs_of_pos hξ_pos]
          field_simp
        rw [hscale, div_le_iff₀ (mul_pos hη_pos hξ_pos)] at hmax
        calc |η ⬝ᵥ (a x *ᵥ ξ)| ≤ b pmax * (‖η‖ * ‖ξ‖) := hmax
          _ ≤ max (q pmin) (b pmax) * (‖η‖ * ‖ξ‖) := by
              gcongr; exact le_max_right _ _
          _ = max (q pmin) (b pmax) * ‖η‖ * ‖ξ‖ := by ring

end EllipticityCompact

section LocalChartBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The inverse chart map `EuclideanSpace ℝ (Fin d) → M` at `p`, composed with
`(finBasisToEuclidean E).symm`. -/
def chartInv (p : M) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : M :=
  (extChartAt I p).symm ((finBasisToEuclidean E).symm y)

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
lemma chartInv_apply (p : M) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartInv (I := I) p y = (extChartAt I p).symm ((finBasisToEuclidean E).symm y) := by
  unfold chartInv; rfl

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
lemma chartInv_eq (p : M) :
    chartInv (I := I) p = (extChartAt I p).symm ∘ (finBasisToEuclidean E).symm :=
  funext fun y ↦ chartInv_apply p y

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
lemma continuousOn_chartInv {p : M} {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : MapsTo (finBasisToEuclidean E).symm s (extChartAt I p).target) :
    ContinuousOn (chartInv (I := I) p) s := by
  rw [chartInv_eq]
  exact (continuousOn_extChartAt_symm p).comp (finBasisToEuclidean E).symm.continuous.continuousOn
    hs

omit [I.Boundaryless] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
lemma contMDiffOn_chartInv {p : M} {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : MapsTo (finBasisToEuclidean E).symm s (extChartAt I p).target) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (chartInv (I := I) p) s := by
  rw [chartInv_eq]
  exact (contMDiffOn_extChartAt_symm (I := I) p).comp
    (finBasisToEuclidean E).symm.contDiff.contMDiff.contMDiffOn hs

/-- The divergence-form coefficient matrix `a(y) = ρ(x) G⁻¹(x)` in the Euclidean coordinates
`finBasisToEuclidean E ∘ extChartAt I p`. -/
def chartDivCoeff (p : M) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  chartVolumeDensity (I := I) p (chartInv (I := I) p y) •
    chartInvGramMatrix (I := I) p (chartInv (I := I) p y)

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
lemma chartInv_mem_source {p : M} {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (finBasisToEuclidean E).symm y ∈ (extChartAt I p).target) :
    chartInv (I := I) p y ∈ (chartAt H p).source := by
  rw [← extChartAt_source (I := I)]
  exact (extChartAt I p).map_target hy

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
lemma extChartAt_chartInv {p : M} {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (finBasisToEuclidean E).symm y ∈ (extChartAt I p).target) :
    extChartAt I p (chartInv (I := I) p y) = (finBasisToEuclidean E).symm y :=
  (extChartAt I p).right_inv hy

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- In the coordinate chart via `finBasisToEuclidean E`, the `i`-th entry of the Euclidean gradient
of `u ∘ chartInv p` equals `du (chartLocalFrame p i)`. -/
private lemma gradient_comp_chartInv_apply {p : M} {u : M → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (finBasisToEuclidean E).symm y ∈ (extChartAt I p).target)
    (hu : MDifferentiableAt I 𝓘(ℝ) u (chartInv (I := I) p y))
    (i : Fin (Module.finrank ℝ E)) :
    (∇ (u ∘ chartInv (I := I) p) y) i =
      mvfderiv I u (chartInv (I := I) p y)
        (chartLocalFrame (I := I) p i (chartInv (I := I) p y)) := by
  have hgrad : (∇ (u ∘ chartInv (I := I) p) y) i =
      fderiv ℝ (u ∘ chartInv (I := I) p) y (EuclideanSpace.single i (1 : ℝ)) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  rw [hgrad]
  have hcomp : u ∘ chartInv (I := I) p =
      (u ∘ (extChartAt I p).symm) ∘ (finBasisToEuclidean E).symm := rfl
  rw [hcomp, (finBasisToEuclidean E).symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, finBasisToEuclidean_symm_single]
  have hsrc : chartInv (I := I) p y ∈ (chartAt H p).source := chartInv_mem_source hy
  rw [mvfderiv_chartLocalFrame (I := I) p hsrc hu i, extChartAt_chartInv hy]

omit [T2Space M] in
/-- Pointwise inner product of Riemannian gradients in Euclidean chart coordinates. -/
private lemma inner_mgradient_eq_matrixBilinearForm {p : M} {u v : M → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (finBasisToEuclidean E).symm y ∈ (extChartAt I p).target)
    (hu : MDifferentiableAt I 𝓘(ℝ) u (chartInv (I := I) p y))
    (hv : MDifferentiableAt I 𝓘(ℝ) v (chartInv (I := I) p y)) :
    inner ℝ (mgradient I u (chartInv (I := I) p y)) (mgradient I v (chartInv (I := I) p y)) =
      TauCeti.PDE.matrixBilinearForm
        (chartInvGramMatrix (I := I) p (chartInv (I := I) p y))
        (∇ (v ∘ chartInv (I := I) p) y) (∇ (u ∘ chartInv (I := I) p) y) := by
  have hsrc : chartInv (I := I) p y ∈ (chartAt H p).source := chartInv_mem_source hy
  rw [TauCeti.PDE.matrixBilinearForm_apply, inner_mgradient_right, mgradient_def,
    rieszDual_eq_sum_chartLocalFrame (I := I) p hsrc, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradient_comp_chartInv_apply hy hv i, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gradient_comp_chartInv_apply hy hu j]

omit [I.Boundaryless] [T2Space M] in
/-- Smoothness of the coordinate divergence-form coefficient entries on an open coordinate domain
inside the chart target. -/
lemma contDiffOn_chartDivCoeff_entry
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt I p).target)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun y ↦ chartDivCoeff (I := I) p y i j) Ω := by
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    have h : (∞ : WithTop ℕ∞) + 1 = ∞ := by norm_cast
    simpa only [h] using (inferInstance : IsManifold I ∞ M)
  have hinv : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (chartInv (I := I) p) Ω :=
    (contMDiffOn_extChartAt_symm (I := I) p).comp
      (finBasisToEuclidean E).symm.contDiff.contMDiff.contMDiffOn hΩ
  have hmaps_base : MapsTo (chartInv (I := I) p) Ω
      (trivializationAt E (TangentSpace I) p).baseSet := fun y hy ↦ by
    simpa only [TangentBundle.trivializationAt_baseSet] using chartInv_mem_source (hΩ hy)
  have hρ : ContDiffOn ℝ ∞
      (fun y ↦ chartVolumeDensity (I := I) p (chartInv (I := I) p y)) Ω :=
    ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp hinv hmaps_base).contDiffOn
  have hG : ContDiffOn ℝ ∞
      (fun y ↦ chartInvGramMatrix (I := I) p (chartInv (I := I) p y) i j) Ω :=
    ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p i j).comp
      hinv hmaps_base).contDiffOn
  simpa only [chartDivCoeff, Matrix.smul_apply, smul_eq_mul] using hρ.mul hG

omit [I.Boundaryless] [T2Space M] in
lemma continuousOn_chartDivCoeff
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt I p).target) :
    ContinuousOn (chartDivCoeff (I := I) p) Ω :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
    (contDiffOn_chartDivCoeff_entry (I := I) p hΩ i j).continuousOn

omit [I.Boundaryless] [T2Space M] in
/-- Positive definiteness of `chartDivCoeff p y` inside the chart target. -/
lemma posDef_chartDivCoeff (p : M) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (finBasisToEuclidean E).symm y ∈ (extChartAt I p).target) :
    (chartDivCoeff (I := I) p y).PosDef := by
  have hbase : chartInv (I := I) p y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using chartInv_mem_source hy
  have hρ : 0 < chartVolumeDensity (I := I) p (chartInv (I := I) p y) :=
    chartVolumeDensity_pos p hbase
  have hG : (chartGramMatrix (I := I) p (chartInv (I := I) p y)).PosDef :=
    posDef_chartGramMatrix p hbase
  have hGinv : (chartInvGramMatrix (I := I) p (chartInv (I := I) p y)).PosDef := by
    rw [chartInvGramMatrix_def]
    exact hG.inv
  exact hGinv.smul hρ

private lemma map_volume_finBasisToEuclidean_symm [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map
      (finBasisToEuclidean E).symm = (Module.finBasis ℝ E).addHaar := by
  rw [← (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).addHaar_eq_volume,
    Module.Basis.map_addHaar _ (finBasisToEuclidean E).symm]
  congr 1
  ext i
  simp [finBasisToEuclidean_symm_single]

omit [I.Boundaryless] [T2Space M] in
/-- Integrating a manifold function over the chart preimage of an open Euclidean set `Ω` equals
the Euclidean integral of `ρ * (g ∘ chartInv p)` over `Ω`. -/
lemma setIntegral_riemannianVolume_eq_coord [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt I p).target)
    (g : M → ℝ) :
    ∫ x in (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((finBasisToEuclidean E).symm '' (Ω : Set _)),
        g x ∂riemannianVolume I M =
      ∫ y in Ω, chartVolumeDensity (I := I) p (chartInv (I := I) p y) *
        g (chartInv (I := I) p y) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  set U : Set E := (finBasisToEuclidean E).symm '' (Ω : Set _)
  have hU_open : IsOpen U := (finBasisToEuclidean E).symm.toHomeomorph.isOpenMap _ Ω.isOpen
  have hUt : U ⊆ (extChartAt I p).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΩ hy
  set V : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' U
  have hV_open : IsOpen V := isOpen_extChartAt_preimage' p hU_open
  have hV_sub : V ⊆ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact inter_subset_left
  have hV_img : extChartAt I p '' V = U := by
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.2 hUt]
  rw [setIntegral_riemannianVolume_of_subset hV_sub hV_open.measurableSet, hV_img]
  have hU_pre : (finBasisToEuclidean E).symm ⁻¹' U = (Ω : Set _) :=
    (finBasisToEuclidean E).symm.injective.preimage_image _
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵐ E :=
    (finBasisToEuclidean E).symm.toHomeomorph.toMeasurableEquiv
  have he : (e : _ → E) = (finBasisToEuclidean E).symm := rfl
  have hmeas_eq :
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict Ω).map e =
      (Module.finBasis ℝ E).addHaar.restrict U := by
    have h1 := (e.restrict_map
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) U).symm
    rw [he, hU_pre] at h1
    rw [he, h1, map_volume_finBasisToEuclidean_symm]
  have hchg := integral_map_equiv e
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict Ω)
    (fun z : E ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm z) *
      g ((extChartAt I p).symm z))
  rw [hmeas_eq, he] at hchg
  simpa only [smul_eq_mul, chartInv] using hchg

omit [I.Boundaryless] [T2Space M] in
/-- Lower Lebesgue integral version of `setIntegral_riemannianVolume_eq_coord`. -/
lemma setLIntegral_riemannianVolume_eq_coord [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt I p).target)
    (g : M → ENNReal) :
    ∫⁻ x in (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((finBasisToEuclidean E).symm '' (Ω : Set _)),
        g x ∂riemannianVolume I M =
      ∫⁻ y in Ω, ENNReal.ofReal (chartVolumeDensity (I := I) p (chartInv (I := I) p y)) *
        g (chartInv (I := I) p y) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  set U : Set E := (finBasisToEuclidean E).symm '' (Ω : Set _)
  have hU_open : IsOpen U := (finBasisToEuclidean E).symm.toHomeomorph.isOpenMap _ Ω.isOpen
  have hUt : U ⊆ (extChartAt I p).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΩ hy
  rw [setLIntegral_riemannianVolume_inter_preimage p hU_open hUt]
  have hU_pre : (finBasisToEuclidean E).symm ⁻¹' U = (Ω : Set _) :=
    (finBasisToEuclidean E).symm.injective.preimage_image _
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵐ E :=
    (finBasisToEuclidean E).symm.toHomeomorph.toMeasurableEquiv
  have he : (e : _ → E) = (finBasisToEuclidean E).symm := rfl
  have hmeas_eq :
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict Ω).map e =
      (Module.finBasis ℝ E).addHaar.restrict U := by
    have h1 := (e.restrict_map
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) U).symm
    rw [he, hU_pre] at h1
    rw [he, h1, map_volume_finBasisToEuclidean_symm]
  have hchg := lintegral_map_equiv
    (fun z : E ↦ ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm z)) *
      g ((extChartAt I p).symm z))
    e (μ := (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict Ω)
  rw [hmeas_eq, he] at hchg
  simpa only [chartInv] using hchg

omit [I.Boundaryless] [T2Space M] in
/-- Integrating a manifold function supported inside `chartInv p '' Ω` against `riemannianVolume`
equals the Euclidean integral of `ρ * (g ∘ chartInv p)` over `Ω`. -/
lemma integral_riemannianVolume_eq_coord [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt I p).target)
    {g : M → ℝ}
    (hg_supp : Function.support g ⊆
      (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((finBasisToEuclidean E).symm '' (Ω : Set _))) :
    ∫ x, g x ∂riemannianVolume I M =
      ∫ y in Ω, chartVolumeDensity (I := I) p (chartInv (I := I) p y) *
        g (chartInv (I := I) p y) := by
  have hint_eq : ∫ x, g x ∂riemannianVolume I M =
      ∫ x in (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((finBasisToEuclidean E).symm '' (Ω : Set _)),
        g x ∂riemannianVolume I M :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.1 fun h ↦ hx (hg_supp h)).symm
  rw [hint_eq]
  exact setIntegral_riemannianVolume_eq_coord (I := I) p hΩ g

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Lifting a Euclidean test function `φ : 𝓓(Ω, ℝ)` on a coordinate open set `Ω` to a smooth
function on `M` whose closed support lies inside `chartInv p '' Ω`. -/
lemma exists_smooth_lift_testFunction (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt I p).target)
    (φ : 𝓓(Ω, ℝ)) :
    ∃ ψ : C^∞⟮I, M; ℝ⟯,
      tsupport (ψ : M → ℝ) ⊆
        (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((finBasisToEuclidean E).symm '' (Ω : Set _)) ∧
      (∀ y ∈ Ω, ψ (chartInv (I := I) p y) = φ y) ∧
      (∀ y ∈ Ω, ∇ (ψ ∘ chartInv (I := I) p) y = ∇ (φ : _ → ℝ) y) := by
  let L := finBasisToEuclidean E
  set w : E → ℝ := fun z ↦ φ (L z)
  have hw_smooth : ContDiff ℝ ∞ w :=
    φ.contDiff.comp L.contDiff
  have hw_tsupp : tsupport w ⊆ L.symm '' tsupport (φ : _ → ℝ) := by
    have hsupp : Function.support w = L.symm '' Function.support (φ : _ → ℝ) := by
      ext z
      simp only [Function.mem_support, w, mem_image]
      constructor
      · intro hz
        exact ⟨L z, hz, L.symm_apply_apply z⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    have hL : (L.symm : _ → E) = L.symm.toHomeomorph := rfl
    rw [tsupport, hsupp, hL, ← L.symm.toHomeomorph.image_closure]
    rfl
  have hw_comp : HasCompactSupport w := by
    rw [hasCompactSupport_def]
    exact (φ.hasCompactSupport.isCompact.image L.symm.continuous).of_isClosed_subset
      (isClosed_tsupport w) hw_tsupp
  have hw_sub : tsupport w ⊆ (extChartAt I p).target := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hw_tsupp hz
    exact hΩ (φ.tsupport_subset hy)
  obtain ⟨u, hu_smooth, _, hu_tsupp, hu_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := ∞) hw_smooth hw_comp hw_sub
  refine ⟨⟨u, hu_smooth⟩, ?_, ?_, ?_⟩
  · intro x hxt
    obtain ⟨z, hz, rfl⟩ := hu_tsupp hxt
    obtain ⟨y, hy, rfl⟩ := hw_tsupp hz
    have hyt : L.symm y ∈ (extChartAt I p).target := hΩ (φ.tsupport_subset hy)
    refine ⟨(extChartAt I p).map_target hyt, ?_⟩
    rw [mem_preimage, (extChartAt I p).right_inv hyt]
    exact ⟨y, φ.tsupport_subset hy, rfl⟩
  · intro y hy
    change u ((extChartAt I p).symm (L.symm y)) = φ y
    rw [hu_eq (L.symm y) (hΩ hy)]
    simp [w]
  · intro y hy
    have hev : (fun z ↦ u (chartInv (I := I) p z)) =ᶠ[𝓝 y] (φ : _ → ℝ) := by
      filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
      change u ((extChartAt I p).symm (L.symm z)) = φ z
      rw [hu_eq (L.symm z) (hΩ hz)]
      simp [w]
    exact hev.gradient_eq

omit [T2Space M] in
/-- For a `C¹` function `u` on `M` represented by `U ∈ H¹(Ω)` in coordinates and a test function
`φ : 𝓓(Ω, ℝ)` with smooth lift `ψ`, `∫ ⟪∇u, ∇ψ⟫ dV` equals the coordinate energy form
`energyFormH1 (chartDivCoeff p) 0 0 U φ`. -/
lemma integral_inner_mgradient_eq_energyFormH1 [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt I p).target)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (U : TauCeti.W1p volume Ω 2)
    (hUg : TauCeti.W1p.gradient U =ᵐ[volume.restrict (Ω : Set _)] ∇ (u ∘ chartInv (I := I) p))
    (φ : 𝓓(Ω, ℝ)) (ψ : C^∞⟮I, M; ℝ⟯)
    (hψ_tsupp : tsupport (ψ : M → ℝ) ⊆
      (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((finBasisToEuclidean E).symm '' (Ω : Set _)))
    (hψ_grad : ∀ y ∈ Ω, ∇ (ψ ∘ chartInv (I := I) p) y = ∇ (φ : _ → ℝ) y) :
    ∫ x, inner ℝ (mgradient I u x) (mgradient I ψ x) ∂riemannianVolume I M =
      TauCeti.PDE.energyFormH1 (chartDivCoeff (I := I) p) 0 0 U
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) := by
  have hsupp : Function.support (fun x ↦ inner ℝ (mgradient I u x) (mgradient I ψ x)) ⊆
      (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((finBasisToEuclidean E).symm '' (Ω : Set _)) := by
    intro x hx
    have hgrad_ne : mgradient I ψ x ≠ 0 := fun h0 ↦ hx (by simp [h0])
    have hts : x ∈ tsupport (ψ : M → ℝ) := by
      by_contra hnt
      exact hgrad_ne (mgradient_eq_zero_iff.2
        ((notMem_tsupport_iff_eventuallyEq.1 hnt).mvfderiv_eq.trans mvfderiv_zero))
    exact hψ_tsupp hts
  rw [integral_riemannianVolume_eq_coord (I := I) p hΩ hsupp,
    TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [hUg, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
    ae_restrict_mem Ω.isOpen.measurableSet] with y hUy hφy hy
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hUy, hφy, ← hψ_grad y hy,
    inner_mgradient_eq_matrixBilinearForm (I := I) (hΩ hy)
      (hu.mdifferentiable one_ne_zero _)
      ((ψ.contMDiff.of_le (natCast_le_infty 1)).mdifferentiable one_ne_zero _)]
  simp only [chartDivCoeff, TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

end LocalChartBridge

section SmoothPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [PreconnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma dirichletForm_eq_energyFormH1_chart
    (p : M) {Ω B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB_le : B ≤ Ω)
    (hΩt : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt I p).target)
    (T : SobolevH1 I M →L[ℝ] TauCeti.W1p volume Ω 2)
    (hTsmooth : ∀ u : C^∞⟮I, M; ℝ⟯,
      TauCeti.W1p.value (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
        (u ∘ chartInv (I := I) p) ∧
      TauCeti.W1p.gradient (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
        ∇ (u ∘ chartInv (I := I) p))
    (hcoeffB : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (chartDivCoeff (I := I) p y) 0 0)
      ⊤ (volume.restrict (B : Set _)))
    (φ : 𝓓(B, ℝ)) (ψ : C^∞⟮I, M; ℝ⟯)
    (hψ_tsupp : tsupport (ψ : M → ℝ) ⊆
      (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((finBasisToEuclidean E).symm '' (B : Set _)))
    (hψ_grad : ∀ y ∈ B, ∇ (ψ ∘ chartInv (I := I) p) y = ∇ (φ : _ → ℝ) y)
    (u : SobolevH1 I M) :
    SobolevH1.dirichletForm u (SobolevH1.ofSmooth ψ) =
      TauCeti.PDE.energyFormH1 (chartDivCoeff (I := I) p) 0 0
        ((TauCeti.W1p.restrictL hB_le).comp T u)
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) := by
  let TB : SobolevH1 I M →L[ℝ] TauCeti.W1p volume B 2 := (TauCeti.W1p.restrictL hB_le).comp T
  induction u using SobolevH1.induction_on with
  | hp =>
    have hcont1 : Continuous (fun z : SobolevH1 I M ↦
        SobolevH1.dirichletForm z (SobolevH1.ofSmooth ψ)) :=
      (SobolevH1.dirichletForm.flip (SobolevH1.ofSmooth ψ)).continuous
    have hcont2 : Continuous (fun z : SobolevH1 I M ↦
        TauCeti.PDE.energyFormH1 (chartDivCoeff (I := I) p) 0 0 (TB z)
          (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)) := by
      have heq : (fun z : SobolevH1 I M ↦
          TauCeti.PDE.energyFormH1 (chartDivCoeff (I := I) p) 0 0 (TB z)
            (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)) =
          fun z ↦ TauCeti.PDE.energyFormH1L hcoeffB (TB z)
            (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) := by
        ext z; exact (TauCeti.PDE.energyFormH1L_apply hcoeffB _ _).symm
      rw [heq]
      exact ((TauCeti.PDE.energyFormH1L hcoeffB).flip
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)).continuous.comp TB.continuous
    exact isClosed_eq hcont1 hcont2
  | h u =>
    rw [SobolevH1.dirichletForm_ofSmooth]
    have hUg : TauCeti.W1p.gradient (TB (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (B : Set _)]
        ∇ ((u : M → ℝ) ∘ chartInv (I := I) p) := by
      filter_upwards [TauCeti.W1p.gradient_restrictL_ae hB_le (T (SobolevH1.ofSmooth u)),
        ae_restrict_of_ae_restrict_of_subset hB_le (hTsmooth u).2] with y h1 h2
      exact h1.trans h2
    exact integral_inner_mgradient_eq_energyFormH1 (I := I) p
      (fun y hy ↦ hΩt (hB_le hy)) (u.contMDiff.of_le (natCast_le_infty 1))
      (TB (SobolevH1.ofSmooth u)) hUg φ ψ hψ_tsupp hψ_grad

omit [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_smooth_rep_on_preimage_of_chart_rep
    (p : M) {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hpB : finBasisToEuclidean E (extChartAt I p p) ∈ B)
    (hBt : MapsTo (finBasisToEuclidean E).symm B (extChartAt I p).target)
    (w : SobolevH1 I M) (g_loc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (hg_smooth : ContDiffOn ℝ ∞ g_loc B)
    (hae_B : (fun y ↦ SobolevH1.toLp w (chartInv (I := I) p y)) =ᵐ[volume.restrict (B : Set _)]
      g_loc) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ f_loc : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f_loc U ∧
      SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict U] f_loc := by
  let L := finBasisToEuclidean E
  set U : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L.symm '' (B : Set _))
  have hU_open : IsOpen U :=
    isOpen_extChartAt_preimage' p (L.symm.toHomeomorph.isOpenMap _ B.isOpen)
  have hpU : p ∈ U := ⟨mem_extChartAt_source (I := I) p, L (extChartAt I p p), hpB,
    L.symm_apply_apply _⟩
  set f_loc : M → ℝ := fun x ↦ g_loc (L (extChartAt I p x))
  have hf_smooth : ContMDiffOn I 𝓘(ℝ) ∞ f_loc U := by
    have hmaps : MapsTo (fun x ↦ L (extChartAt I p x)) U B := by
      rintro x ⟨_, y, hyB, hy_eq⟩
      dsimp only
      rw [← hy_eq, L.apply_symm_apply]
      exact hyB
    have hLchart : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
        (fun x ↦ L (extChartAt I p x)) U :=
      L.contDiff.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt (I := I) (n := ∞)).mono
          (by rw [← extChartAt_source (I := I)]; exact inter_subset_left))
    exact hg_smooth.contMDiffOn.comp hLchart hmaps
  have hae_U : SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict U] f_loc := by
    have hlint : ∫⁻ x in U, edist (SobolevH1.toLp w x) (f_loc x) ∂riemannianVolume I M = 0 := by
      have hmul := setLIntegral_riemannianVolume_eq_coord (I := I) p hBt
        (fun x ↦ edist (SobolevH1.toLp w x) (f_loc x))
      have hae_zero :
          (fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := I) p (chartInv (I := I) p y)) *
            edist (SobolevH1.toLp w (chartInv (I := I) p y)) (f_loc (chartInv (I := I) p y)))
            =ᵐ[volume.restrict (B : Set _)] 0 := by
        filter_upwards [hae_B, ae_restrict_mem B.isOpen.measurableSet] with y hy hyB
        have hfloc : f_loc (chartInv (I := I) p y) = g_loc y := by
          simp only [f_loc, chartInv, (extChartAt I p).right_inv (hBt hyB)]
          exact congrArg g_loc (L.apply_symm_apply y)
        simp [hfloc, hy]
      exact hmul.trans (by rw [lintegral_congr_ae hae_zero]; simp)
    have hae_meas : AEMeasurable (fun x ↦ edist (SobolevH1.toLp w x) (f_loc x))
        ((riemannianVolume I M).restrict U) :=
      (Lp.aestronglyMeasurable (SobolevH1.toLp w)).restrict.edist
        (hf_smooth.continuousOn.aestronglyMeasurable hU_open.measurableSet)
    filter_upwards [(lintegral_eq_zero_iff' hae_meas).1 hlint] with x hx
    exact edist_eq_zero.1 hx
  exact ⟨U, hU_open, hpU, f_loc, hf_smooth, hae_U⟩

omit [PreconnectedSpace M] in
private lemma exists_chart_smooth_rep_on_ball
    (g : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw_eq : ∀ v : SobolevH1 I M, SobolevH1.dirichletForm w v =
      ∫ x, g x * SobolevH1.toLp v x ∂riemannianVolume I M)
    (p : M) (Ω B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_le : B ≤ Ω) (K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hK_comp : IsCompact K) (hBK : (B : Set _) ⊆ K) (hKΩ : K ⊆ Ω)
    (hΩt : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt I p).target)
    (T : SobolevH1 I M →L[ℝ] TauCeti.W1p volume Ω 2)
    (hTsmooth : ∀ u : C^∞⟮I, M; ℝ⟯,
      TauCeti.W1p.value (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
        (u ∘ chartInv (I := I) p) ∧
      TauCeti.W1p.gradient (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
        ∇ (u ∘ chartInv (I := I) p)) :
    ∃ g_loc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      ContDiffOn ℝ ∞ g_loc B ∧
      (TauCeti.W1p.value (TauCeti.W1p.restrictL (le_refl B)
        ((TauCeti.W1p.restrictL hB_le).comp T w)) : _ → ℝ) =ᵐ[volume.restrict (B : Set _)]
        g_loc := by
  let L := finBasisToEuclidean E
  have hKt : MapsTo L.symm K (extChartAt I p).target := fun y hy ↦ hΩt (hKΩ hy)
  have hcl_eq : closure (B : Set _) ⊆ K := closure_minimal hBK hK_comp.isClosed
  have hcl_comp : IsCompact (closure (B : Set _)) :=
    hK_comp.of_isClosed_subset isClosed_closure hcl_eq
  have ha_cont : ContinuousOn (chartDivCoeff (I := I) p) (closure (B : Set _)) :=
    (continuousOn_chartDivCoeff (I := I) p hKt).mono hcl_eq
  have hcoeffB : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (chartDivCoeff (I := I) p y) 0 0)
      ⊤ (volume.restrict (B : Set _)) :=
    TauCeti.PDE.memLp_energyIntegrand_of_continuousOn hcl_comp ha_cont continuousOn_const
      continuousOn_const
  obtain ⟨lam, Lam, hell_cl⟩ := exists_uniformlyEllipticOn_of_continuousOn_posDef
    hK_comp (continuousOn_chartDivCoeff (I := I) p hKt)
    fun y hy ↦ posDef_chartDivCoeff (I := I) p (hKt hy)
  have hell : TauCeti.PDE.UniformlyEllipticOn (B : Set _) (chartDivCoeff (I := I) p) lam Lam :=
    hell_cl.mono_set hBK
  let fB : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y ↦ chartVolumeDensity (I := I) p (chartInv (I := I) p y) * g (chartInv (I := I) p y)
  have hinv_smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (chartInv (I := I) p) Ω :=
    (contMDiffOn_extChartAt_symm (I := I) p).comp L.symm.contDiff.contMDiff.contMDiffOn hΩt
  have hfB_smooth : ContDiffOn ℝ ∞ fB Ω := by
    let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
      have h : (∞ : WithTop ℕ∞) + 1 = ∞ := by norm_cast
      simpa only [h] using (inferInstance : IsManifold I ∞ M)
    have hmaps_base : MapsTo (chartInv (I := I) p) Ω
        (trivializationAt E (TangentSpace I) p).baseSet := fun y hy ↦ by
      simpa only [TangentBundle.trivializationAt_baseSet] using chartInv_mem_source (hΩt hy)
    have hρ : ContDiffOn ℝ ∞ (fun y ↦ chartVolumeDensity (I := I) p (chartInv (I := I) p y)) Ω :=
      ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp hinv_smooth hmaps_base).contDiffOn
    have hg : ContDiffOn ℝ ∞ (fun y ↦ g (chartInv (I := I) p y)) Ω :=
      (g.contMDiff.comp_contMDiffOn hinv_smooth).contDiffOn
    exact hρ.mul hg
  have htest : ∀ φ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 (chartDivCoeff (I := I) p) 0 0
        ((TauCeti.W1p.restrictL hB_le).comp T w)
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) = ∫ y in B, fB y * φ y := by
    intro φ
    obtain ⟨ψ, hψ_tsupp, hψ_eq, hψ_grad⟩ :=
      exists_smooth_lift_testFunction (I := I) p (fun y hy ↦ hΩt (hB_le hy)) φ
    rw [← dirichletForm_eq_energyFormH1_chart p hB_le hΩt T hTsmooth hcoeffB φ ψ hψ_tsupp hψ_grad w,
      hw_eq (SobolevH1.ofSmooth ψ)]
    have hEq_toLp : ∫ x, g x * SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂riemannianVolume I M =
        ∫ x, g x * ψ x ∂riemannianVolume I M :=
      integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq ψ).mono fun x hx ↦ congrArg (g x * ·) hx)
    rw [hEq_toLp]
    have hsupp_gψ : Function.support (fun x ↦ g x * ψ x) ⊆
        (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L.symm '' (B : Set _)) := by
      intro x hx
      have hψx : ψ x ≠ 0 := fun h0 ↦ hx (by simp [h0])
      exact hψ_tsupp (subset_tsupport (ψ : M → ℝ) hψx)
    rw [integral_riemannianVolume_eq_coord (I := I) p (fun y hy ↦ hΩt (hB_le hy)) hsupp_gψ]
    refine setIntegral_congr_fun B.isOpen.measurableSet fun y hy ↦ ?_
    simp only [fB, hψ_eq y hy]
    ring
  have hfB_mem : MemLp fB 2 (volume.restrict (B : Set _)) :=
    (hfB_smooth.continuousOn.mono hKΩ).memLp_restrict_of_subset_isCompact
      hK_comp B.isOpen.measurableSet hBK 2
  have hweakB : ∀ v : TauCeti.W1p0 volume B 2,
      TauCeti.PDE.energyFormH1 (chartDivCoeff (I := I) p) 0 0
        (TauCeti.W1p.restrictL (le_refl B) ((TauCeti.W1p.restrictL hB_le).comp T w))
        (v : TauCeti.W1p volume B 2) =
      ∫ y in B, fB y * TauCeti.W1p.value (v : TauCeti.W1p volume B 2) y :=
    fun v ↦ TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral (le_refl B) hcoeffB
      htest hfB_mem v
  have hfB_wkp : ∀ y ∈ (B : Set _), ∃ V : Opens _, y ∈ V ∧ ∀ k, ∃ F : TauCeti.Wkp volume V 2 k,
      (TauCeti.Wkp.value k F : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] fB := by
    intro y hy
    refine ⟨B, hy, fun k ↦ ?_⟩
    exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Ω.isOpen
      (hfB_smooth.of_le (natCast_le_infty k)) hK_comp hBK hKΩ
  exact hell.exists_contDiffOn_ae_eq_of_contDiffOn
    (fun i j ↦ contDiffOn_chartDivCoeff_entry (I := I) p (fun y hy ↦ hΩt (hB_le hy)) i j)
    contDiffOn_const contDiffOn_const hfB_wkp hweakB

omit [PreconnectedSpace M] in
private lemma exists_local_smooth_rep_of_weak_poisson
    (g : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw_eq : ∀ v : SobolevH1 I M, SobolevH1.dirichletForm w v =
      ∫ x, g x * SobolevH1.toLp v x ∂riemannianVolume I M)
    (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ f_loc : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f_loc U ∧
      SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict U] f_loc := by
  let L := finBasisToEuclidean E
  obtain ⟨Ω, hpΩ, hΩt, T, hTsmooth, hTval⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p L
  obtain ⟨r, hr_pos, hclB_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hpΩ)
  let y₀ := L (extChartAt I p p)
  let B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball y₀ r, isOpen_ball⟩
  have hB_le : B ≤ Ω := ball_subset_closedBall.trans hclB_sub
  obtain ⟨g_loc, hg_smooth, hg_ae⟩ := exists_chart_smooth_rep_on_ball g w hw_eq p Ω B hB_le
    (closedBall y₀ r) (isCompact_closedBall y₀ r) ball_subset_closedBall hclB_sub hΩt T hTsmooth
  have hae_B : (fun y ↦ SobolevH1.toLp w (chartInv (I := I) p y)) =ᵐ[volume.restrict (B : Set _)]
      g_loc := by
    filter_upwards [hg_ae,
      TauCeti.W1p.value_restrictL_ae (le_refl B) ((TauCeti.W1p.restrictL hB_le).comp T w),
      TauCeti.W1p.value_restrictL_ae hB_le (T w),
      ae_restrict_of_ae_restrict_of_subset hB_le (hTval w)] with y h1 h2 h3 h4
    rw [ContinuousLinearMap.comp_apply] at h1 h2
    rw [chartInv_apply, ← h4, ← h3, ← h2, h1]
  exact exists_smooth_rep_on_preimage_of_chart_rep p (mem_ball_self hr_pos)
    (fun y hy ↦ hΩt (hB_le hy)) w g_loc hg_smooth hae_B

/-- **Smooth classical Poisson solver on a closed connected Riemannian manifold.** For every smooth
function `f : C^∞⟮I, M; ℝ⟯` of integral zero, there is a unique smooth function `w : C^∞⟮I, M; ℝ⟯`
of integral zero solving `laplaceBeltrami I w = f`. -/
theorem existsUnique_smooth_laplaceBeltrami_eq
    (f : C^∞⟮I, M; ℝ⟯) (hf : ∫ x, f x ∂riemannianVolume I M = 0) :
    ∃! w : C^∞⟮I, M; ℝ⟯,
      (∫ x, w x ∂riemannianVolume I M = 0) ∧ ∀ x : M, laplaceBeltrami I w x = f x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (natCast_le_infty 1)
  -- Apply weak Poisson solver to `-f`, since `dirichletForm` corresponds to `-laplaceBeltrami`.
  set g : C^∞⟮I, M; ℝ⟯ := -f
  have hg_zero : ∫ x, g x ∂riemannianVolume I M = 0 := by
    change ∫ x, -(f x) ∂riemannianVolume I M = 0
    rw [integral_neg, hf, neg_zero]
  set gLp : Lp ℝ 2 (riemannianVolume I M) :=
    ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (g : C(M, ℝ))
  have hgLp_ae : (gLp : M → ℝ) =ᵐ[riemannianVolume I M] g :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M) (g : C(M, ℝ))
  have hgLp_int : ∫ x, gLp x ∂riemannianVolume I M = 0 := by
    rw [integral_congr_ae hgLp_ae, hg_zero]
  obtain ⟨w, ⟨hw0, hw_eq⟩, _⟩ := SobolevH1.existsUnique_dirichletForm_eq gLp hgLp_int
  have hw_eq' : ∀ v : SobolevH1 I M, SobolevH1.dirichletForm w v =
      ∫ x, g x * SobolevH1.toLp v x ∂riemannianVolume I M := fun v ↦ by
    rw [hw_eq v]
    exact integral_congr_ae (hgLp_ae.mono fun x hx ↦ congrArg (· * SobolevH1.toLp v x) hx)
  -- Obtain a smooth local representative at every point `p : M` and glue across overlaps.
  choose U hU_open hpU floc hfloc_smooth hfloc_ae using
    exists_local_smooth_rep_of_weak_poisson (I := I) g w hw_eq'
  have hoverlap : ∀ p q : M, ∀ x ∈ U p ∩ U q, floc p x = floc q x := by
    intro p q x hx
    have hopen : IsOpen (U p ∩ U q) := (hU_open p).inter (hU_open q)
    have hae1 : SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] floc p :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hfloc_ae p)
    have hae2 : SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] floc q :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hfloc_ae q)
    have hae : floc p =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] floc q :=
      hae1.symm.trans hae2
    by_contra hne
    have hcont : ContinuousOn (fun y ↦ floc p y - floc q y) (U p ∩ U q) :=
      ((hfloc_smooth p).continuousOn.mono inter_subset_left).sub
        ((hfloc_smooth q).continuousOn.mono inter_subset_right)
    have hsub_open : IsOpen {y ∈ U p ∩ U q | floc p y - floc q y ≠ 0} :=
      hcont.isOpen_inter_preimage hopen isOpen_ne
    have hsub_ne : {y ∈ U p ∩ U q | floc p y - floc q y ≠ 0}.Nonempty :=
      ⟨x, hx, sub_ne_zero.2 hne⟩
    have hpos : (0 : ENNReal) < riemannianVolume I M {y ∈ U p ∩ U q | floc p y - floc q y ≠ 0} :=
      hsub_open.measure_pos (riemannianVolume I M) hsub_ne
    have hzero : riemannianVolume I M {y ∈ U p ∩ U q | floc p y - floc q y ≠ 0} = 0 := by
      have h1 : (riemannianVolume I M).restrict (U p ∩ U q)
          {y | floc p y ≠ floc q y} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae
      rw [Measure.restrict_apply' hopen.measurableSet] at h1
      have hset : {y ∈ U p ∩ U q | floc p y - floc q y ≠ 0} =
          {y | floc p y ≠ floc q y} ∩ (U p ∩ U q) := by
        ext y; simp [sub_ne_zero, and_comm]
      rwa [hset]
    exact hpos.ne' hzero
  set Wfun : M → ℝ := fun x ↦ floc x x
  have hW_eqOn : ∀ p : M, EqOn Wfun (floc p) (U p) := fun p x hx ↦
    hoverlap x p x ⟨hpU x, hx⟩
  have hW_smooth : ContMDiff I 𝓘(ℝ) ∞ Wfun := fun p ↦
    ((hfloc_smooth p).congr (hW_eqOn p)).contMDiffAt ((hU_open p).mem_nhds (hpU p))
  set W : C^∞⟮I, M; ℝ⟯ := ⟨Wfun, hW_smooth⟩
  -- Global a.e. equality `toLp w =ᵐ W`, using a finite open cover of compact `M`.
  have hW_ae : SobolevH1.toLp w =ᵐ[riemannianVolume I M] W := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩)
    have hnull : ∀ p ∈ s,
        riemannianVolume I M ({x | SobolevH1.toLp w x ≠ W x} ∩ U p) = 0 := by
      intro p _
      have hae_p : SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict (U p)] W := by
        filter_upwards [hfloc_ae p, ae_restrict_mem (hU_open p).measurableSet] with x hx hxU
        exact hx.trans (hW_eqOn p hxU).symm
      have h1 : (riemannianVolume I M).restrict (U p)
          {x | SobolevH1.toLp w x ≠ W x} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae_p
      rwa [Measure.restrict_apply' (hU_open p).measurableSet] at h1
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := ⋃ p ∈ s, ({x | SobolevH1.toLp w x ≠ W x} ∩ U p)) ?_ ?_
    · intro x hx
      obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.1 (hs (mem_univ x))
      exact mem_iUnion₂.2 ⟨p, hp, hx, hxU⟩
    · exact measure_biUnion_null_iff (Finset.countable_toSet s) |>.2 hnull
  -- Hence `ofSmooth W = w` in `H¹(M)`, which turns the weak equation into `ΔW = f` pointwise.
  have hW_eq_w : SobolevH1.ofSmooth W = w :=
    SobolevH1.toLp_injective (Lp.ext ((SobolevH1.toLp_ofSmooth_ae_eq W).trans hW_ae.symm))
  have hW_int : ∫ x, W x ∂riemannianVolume I M = 0 := by
    rw [← integral_congr_ae hW_ae, hw0]
  have hΔW_smooth : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I W) := by
    have h2 : (∞ : WithTop ℕ∞) + 2 = ∞ := by norm_cast
    let _ : IsManifold I ((∞ : WithTop ℕ∞) + 2) M := by
      simpa only [h2] using (inferInstance : IsManifold I ∞ M)
    exact contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl
      (by simpa only [h2] using W.contMDiff)
  have hW_pde : ∀ x : M, laplaceBeltrami I W x = f x := by
    set err : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ laplaceBeltrami I W x - f x, hΔW_smooth.sub f.contMDiff⟩
    have herr_orth : ∫ x, (laplaceBeltrami I W x - f x) * err x ∂riemannianVolume I M = 0 := by
      have h1 := hw_eq' (SobolevH1.ofSmooth err)
      rw [← hW_eq_w, SobolevH1.dirichletForm_ofSmooth,
        integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq err).mono
          fun x hx ↦ congrArg (g x * ·) hx)] at h1
      have hgreen := integral_mul_laplaceBeltrami
        (err.contMDiff.of_le (natCast_le_infty 1))
        (HasCompactSupport.of_compactSpace _)
        (W.contMDiff.of_le (natCast_le_infty 2))
      have h1' : ∫ x, (-laplaceBeltrami I W x) * err x ∂riemannianVolume I M =
          ∫ x, g x * err x ∂riemannianVolume I M := by
        have hswap : ∫ x, inner ℝ (mgradient I W x) (mgradient I err x) ∂riemannianVolume I M =
            ∫ x, inner ℝ (mgradient I err x) (mgradient I W x) ∂riemannianVolume I M :=
          integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
        rw [hswap] at h1
        have hneg : ∫ x, (-laplaceBeltrami I W x) * err x ∂riemannianVolume I M =
            -(∫ x, err x * laplaceBeltrami I W x ∂riemannianVolume I M) := by
          rw [← integral_neg]
          refine integral_congr_ae (.of_forall fun x ↦ by ring)
        rw [hneg, hgreen, neg_neg, h1]
      have hint1 : Integrable (fun x ↦ laplaceBeltrami I W x * err x) (riemannianVolume I M) :=
        (hΔW_smooth.continuous.mul err.contMDiff.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun x ↦ f x * err x) (riemannianVolume I M) :=
        (f.contMDiff.continuous.mul err.contMDiff.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub_eq : ∫ x, (laplaceBeltrami I W x - f x) * err x ∂riemannianVolume I M =
          ∫ x, laplaceBeltrami I W x * err x ∂riemannianVolume I M -
            ∫ x, f x * err x ∂riemannianVolume I M := by
        simpa only [sub_mul] using integral_sub hint1 hint2
      have hneg1 : ∫ x, (-laplaceBeltrami I W x) * err x ∂riemannianVolume I M =
          -(∫ x, laplaceBeltrami I W x * err x ∂riemannianVolume I M) := by
        rw [← integral_neg]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
      have hneg2 : ∫ x, g x * err x ∂riemannianVolume I M =
          -(∫ x, f x * err x ∂riemannianVolume I M) := by
        rw [← integral_neg]; exact integral_congr_ae (.of_forall fun x ↦ by simp [g])
      rw [hneg1, hneg2] at h1'
      linarith
    have hsq_cont : Continuous (fun x ↦ (laplaceBeltrami I W x - f x) ^ 2) :=
      (hΔW_smooth.continuous.sub f.contMDiff.continuous).pow 2
    have hsq_zero : ∫ x, (laplaceBeltrami I W x - f x) ^ 2 ∂riemannianVolume I M = 0 := by
      have hsq : ∀ x, (laplaceBeltrami I W x - f x) * err x = (laplaceBeltrami I W x - f x) ^ 2 :=
        fun x ↦ (sq _).symm
      simpa only [hsq] using herr_orth
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
      (hsq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hsq_zero
    intro x
    have h0 := congrFun ((hsq_cont.ae_eq_iff_eq _ continuous_zero).1 hae) x
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 h0)
  -- Uniqueness: difference of two solutions is harmonic, hence constant, hence 0 by mean zero.
  refine ⟨W, ⟨hW_int, hW_pde⟩, fun W' ⟨hW'_int, hW'_pde⟩ ↦ ?_⟩
  ext x
  have hΔdiff : ∀ y, laplaceBeltrami I (fun z ↦ W' z - W z) y = 0 := fun y ↦ by
    change laplaceBeltrami I (⇑W' - ⇑W) y = 0
    rw [laplaceBeltrami_sub I (W'.contMDiff.of_le (natCast_le_infty 2))
        (W.contMDiff.of_le (natCast_le_infty 2)),
      hW'_pde y, hW_pde y, sub_self]
  have hconst : ∀ y, W' y - W y = W' x - W x := fun y ↦
    apply_eq_of_laplaceBeltrami_eq_zero
      ((W'.contMDiff.sub W.contMDiff).of_le (natCast_le_infty 2))
      hΔdiff y x
  have hint_diff : ∫ y, (W' y - W y) ∂riemannianVolume I M = 0 := by
    rw [integral_sub
        (W'.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (W.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      hW'_int, hW_int, sub_self]
  have hvol_pos : 0 < (riemannianVolume I M).real univ := by
    have hpos : (0 : ENNReal) < riemannianVolume I M univ :=
      isOpen_univ.measure_pos _ ⟨x, mem_univ x⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hmul : (riemannianVolume I M).real univ * (W' x - W x) = 0 := by
    simpa [hconst, smul_eq_mul] using hint_diff
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hvol_pos.ne')

end SmoothPoisson

end TauCeti.Manifold
