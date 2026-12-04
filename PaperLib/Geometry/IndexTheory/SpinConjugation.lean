/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalLaplacian
public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.SynchronousGauge
public import PaperLib.Geometry.IndexTheory.SpinWeitzenbock

import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.BundleSmoothness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Synchronous-Gauge Conjugated Spin Laplacian and Gaussian Heat Conjugation

Packages radial parallel transport `spinParallel` on `SpinSpace P`, defines the conjugated spin
Laplacian `spinConjLaplacian` in geodesic normal coordinates centred at `x₀`, and proves the
exact Gaussian heat-operator conjugation identity `spinLaplacian_gaussian_mul` for
`(∂_t + D²)(p_t • j^{-1/2} • τ(y) u(t, y))`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinCov isMetricCompatible_spinCov
  spinLaplacianFun spinLaplacianFun_smul_on)

section SynchronousHeatConjugation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- Radial parallel transport on `SpinSpace P` along `exp_{x₀}(t • v)`. -/
def spinParallel (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (x₀ : M) (v : TangentSpace I x₀) :
    SpinSpace P x₀ ≃ₗᵢ[ℝ] SpinSpace P (riemannianExp I M x₀ v) :=
  radialParallelBundle (spinCov P S) (isMetricCompatible_spinCov P S) x₀ v

theorem spinParallel_def (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (x₀ : M) (v : TangentSpace I x₀) :
    spinParallel P S x₀ v =
      radialParallelBundle (spinCov P S) (isMetricCompatible_spinCov P S) x₀ v :=
  rfl

/-- Conjugated spin Laplacian on `EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀`
given by
`(L_spin u)(y) = j(y)^{1/2} τ(y)⁻¹ D²(j^{-1/2} τ(log_E ·) u(log_E ·))(exp_{x₀} y)`. -/
def spinConjLaplacian (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (x₀ : M) (r : ℝ) (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (u : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀)
    (y : EuclideanSpace ℝ (Fin (4 * (k + 1)))) : SpinSpace P x₀ :=
  let v := ∑ j, y j • b j
  let q := normalMap I M x₀ b y
  let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
    fun z ↦ b.repr (riemannianLog I M x₀ (Metric.ball 0 r) z)
  Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v) •
    (spinParallel P S x₀ v).symm
      (spinLaplacianFun P S (fun z ↦
        normalVolInvSqrt x₀ (Metric.ball 0 r) b z •
          radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
            (u (logE z)) z) q)

theorem spinConjLaplacian_def (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (x₀ : M) (r : ℝ) (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (u : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀)
    (y : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    spinConjLaplacian P S x₀ r b u y =
      let v := ∑ j, y j • b j
      let q := normalMap I M x₀ b y
      let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
        fun z ↦ b.repr (riemannianLog I M x₀ (Metric.ball 0 r) z)
      Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v) •
        (spinParallel P S x₀ v).symm
          (spinLaplacianFun P S (fun z ↦
            normalVolInvSqrt x₀ (Metric.ball 0 r) b z •
              radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
                (u (logE z)) z) q) :=
  rfl

private theorem contMDiffOn_spinParallel_comp (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀}
    (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 r)) :
    let V := riemannianExp I M x₀ '' Metric.ball 0 r
    let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
      fun z ↦ b.repr (riemannianLog I M x₀ (Metric.ball 0 r) z)
    ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
        (radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
          (u (logE z)) z)) V := by
  intro V logE
  let _ : FiniteDimensional ℝ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x₀
  let b₀ := stdOrthonormalBasis ℝ (SpinSpace P x₀)
  let d := Module.finrank ℝ (SpinSpace P x₀)
  have hlogE_cd : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) ∞ logE V :=
    b.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn_riemannianLog
  have hlogE_mem : ∀ z ∈ V, logE z ∈ Metric.ball 0 r := fun z hz ↦ by
    simpa only [logE, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using
      riemannianLog_mem hz
  have hsum_cd : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
        (∑ a : Fin d, ⟪b₀ a, u (logE z)⟫_ℝ •
          radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
            (b₀ a) z)) V := by
    refine ContMDiffOn.sum_section fun a _ z hz ↦ ?_
    have h_cd : ContMDiffOn I 𝓘(ℝ, SpinSpace P x₀) ∞ (u ∘ logE) V :=
      hu.contMDiffOn.comp hlogE_cd hlogE_mem
    have hc : ContMDiffWithinAt I 𝓘(ℝ) ∞ (fun w ↦ ⟪b₀ a, u (logE w)⟫_ℝ) V z :=
      ((innerSL ℝ (b₀ a)).contDiff.contMDiff.contMDiffAt).comp_contMDiffWithinAt z (h_cd z hz)
    have hrp := (contMDiffOn_radialParallelBundle_section (spinCov P S)
      (isMetricCompatible_spinCov P S) h hcov_ball (b₀ a)) z hz
    exact hc.smul_section hrp
  refine hsum_cd.congr fun z hz ↦ ?_
  have hrep : u (logE z) = ∑ a : Fin d, ⟪b₀ a, u (logE z)⟫_ℝ • b₀ a := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (b₀.sum_repr (u (logE z))).symm
  congr 1
  obtain ⟨v, hv, rfl⟩ := hz
  simp_rw [radialParallelSection_riemannianExp (spinCov P S)
    (isMetricCompatible_spinCov P S) h _ hv]
  conv_lhs => rw [hrep, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _

private theorem spinConjugation_halg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a₁ a₂ a₃ p k₁ k₂ : ℝ) (x₁ x₂ x₃ x₄ : V) :
    (a₁ * p) • x₁ + k₁ • x₂ +
        (k₁ • x₃ - ((a₂ * p) • x₁ - k₂ • x₄) - (a₃ * p) • x₁) =
      ((a₁ - a₂ - a₃) * p) • x₁ + (k₁ • x₂ + k₂ • x₄ + k₁ • x₃) := by
  module

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
private theorem normalHeatGaussian_mgradient {x₀ : M} {r₁ : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball (0 : TangentSpace I x₀) r₁))
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {t : ℝ} {z : M}
    (hz : z ∈ riemannianExp I M x₀ '' Metric.ball (0 : TangentSpace I x₀) r₁) :
    TauCeti.Manifold.mgradient I
        (normalHeatGaussian (k + 1) x₀ (Metric.ball (0 : TangentSpace I x₀) r₁) t) z =
      (-(normalHeatGaussian (k + 1) x₀ (Metric.ball (0 : TangentSpace I x₀) r₁) t z /
          (2 * t))) •
        normalRadialField x₀ (Metric.ball (0 : TangentSpace I x₀) r₁) b z := by
  let _ := ‹IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)›
  let U := Metric.ball (0 : TangentSpace I x₀) r₁
  obtain ⟨v', hv', rfl⟩ := hz
  have hρ_md : MDifferentiableAt I 𝓘(ℝ) (normalDistSq x₀ U) (riemannianExp I M x₀ v') :=
    ((contMDiffOn_normalDistSq h).contMDiffAt
      (h.isOpen_image.mem_nhds (mem_image_of_mem _ hv'))).mdifferentiableAt (by simp)
  let g : ℝ → ℝ :=
    fun s ↦ ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * Real.exp (-s / (4 * t))
  have hg : HasDerivAt g (-(g (normalDistSq x₀ U (riemannianExp I M x₀ v')) / (4 * t)))
      (normalDistSq x₀ U (riemannianExp I M x₀ v')) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s / (4 * t)) (-1 / (4 * t))
        (normalDistSq x₀ U (riemannianExp I M x₀ v')) :=
      (hasDerivAt_id _).neg.div_const (4 * t)
    refine ((h1.exp).const_mul ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹).congr_deriv ?_
    simp only [g]; ring
  have hφ_eq : normalHeatGaussian (k + 1) x₀ U t = fun z' ↦ g (normalDistSq x₀ U z') := by
    funext z'; simp only [normalHeatGaussian_def, g]
  refine ext_inner_right ℝ fun ξ ↦ ?_
  rw [TauCeti.Manifold.inner_mgradient, hφ_eq]
  have hcomp := mvfderiv_comp_apply_of_differentiableAt (φ := g) (g := normalDistSq x₀ U)
    hg.differentiableAt hρ_md ξ
  rw [Function.comp_def, hg.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul] at hcomp
  rw [hcomp, ← TauCeti.Manifold.inner_mgradient, mgradient_normalDistSq h b hv',
    real_inner_smul_left, real_inner_smul_left]
  simp only [g]; ring

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
private theorem normalHeatGaussian_laplaceBeltrami {x₀ : M} {r₁ : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball (0 : TangentSpace I x₀) r₁))
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {t : ℝ} (ht : 0 < t) {v : TangentSpace I x₀}
    (hvU : v ∈ Metric.ball (0 : TangentSpace I x₀) r₁) :
    let U := Metric.ball (0 : TangentSpace I x₀) r₁
    let φ := normalHeatGaussian (k + 1) x₀ U t
    let q := riemannianExp I M x₀ v
    TauCeti.Manifold.laplaceBeltrami I φ q =
      -(2 * ((k + 1 : ℕ) : ℝ) / t) * φ q + (normalDistSq x₀ U q / (4 * t ^ 2)) * φ q -
        (φ q / (2 * t)) *
          (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) v v /
            riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro U φ q
  let V := riemannianExp I M x₀ '' U
  have hqv : q ∈ V := ⟨v, hvU, rfl⟩
  have hφ_cd : ContMDiffOn I 𝓘(ℝ) ∞ φ V := contMDiffOn_normalHeatGaussian (k + 1) h t
  have hlogq : riemannianLog I M x₀ U q = v := h.riemannianLog_riemannianExp hvU
  have hρ_eq : normalDistSq x₀ U q = ‖v‖ ^ 2 := by rw [normalDistSq_def, hlogq]
  have hrad_eq_sum : ∀ z ∈ V, normalRadialField x₀ U b z =
      ∑ i : Fin (4 * (k + 1)),
        ⟪b i, riemannianLog I M x₀ U z⟫_ℝ • normalCoordinateField I M x₀ U (b i) z := by
    rintro z ⟨v', hv', rfl⟩
    rw [normalRadialField_riemannianExp h b hv', h.riemannianLog_riemannianExp hv']
    let L := mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v'
    have h1 : L v' = ∑ i : Fin (4 * (k + 1)), ⟪b i, v'⟫_ℝ • L (b i) :=
      (congrArg L (b.sum_repr' v').symm).trans
        ((map_sum L _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_smul L _ _))
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [L]
      rw [h.normalCoordinateField_riemannianExp hv' (b i)])
  have hrad_cd : ContMDiffOn I I.tangent ∞ (T% (normalRadialField x₀ U b)) V := by
    have hsum_cd : ContMDiffOn I I.tangent ∞
        (fun w' ↦ TotalSpace.mk' E w' (∑ i : Fin (4 * (k + 1)),
          ⟪b i, riemannianLog I M x₀ U w'⟫_ℝ •
            normalCoordinateField I M x₀ U (b i) w')) V := by
      intro z hz
      refine (ContMDiffAt.sum_section fun i _ ↦ ?_).contMDiffWithinAt
      have hc : ContMDiffAt I 𝓘(ℝ) ∞
          (fun y' ↦ ⟪b i, riemannianLog I M x₀ U y'⟫_ℝ) z :=
        ((innerSL ℝ (b i)).contDiff.contMDiff.contMDiffAt).comp z
          (h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hz))
      exact hc.smul_section ((h.contMDiffOn_normalCoordinateField (b i)).contMDiffAt
        (h.isOpen_image.mem_nhds hz))
    exact hsum_cd.congr fun z hz ↦ congrArg (TotalSpace.mk' E z) (hrad_eq_sum z hz)
  have hrad_md : MDiffAt (T% (normalRadialField x₀ U b)) q :=
    (hrad_cd.contMDiffAt (h.isOpen_image.mem_nhds hqv)).mdifferentiableAt (by simp)
  have hsc_md : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ -(φ z / (2 * t))) q :=
    (((hφ_cd.div_const (2 * t)).neg).contMDiffAt
      (h.isOpen_image.mem_nhds hqv)).mdifferentiableAt (by simp)
  have hev : (fun z ↦ (TauCeti.Manifold.mgradient I φ z : E)) =ᶠ[𝓝 q]
      fun z ↦ (((fun z' ↦ -(φ z' / (2 * t))) • normalRadialField x₀ U b) z : E) :=
    Filter.eventually_of_mem (h.isOpen_image.mem_nhds hqv)
      fun z hz ↦ normalHeatGaussian_mgradient h b hz
  have hevT : (T% (TauCeti.Manifold.mgradient I φ)) =ᶠ[𝓝 q]
      (T% ((fun z' ↦ -(φ z' / (2 * t))) • normalRadialField x₀ U b)) :=
    hev.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz
  have hprod_md :
      MDiffAt (T% ((fun z' ↦ -(φ z' / (2 * t))) • normalRadialField x₀ U b)) q :=
    hsc_md.smul_section hrad_md
  have hcov_eq := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq (hprod_md.congr_of_eventuallyEq hevT)
      hprod_md Filter.univ_mem hev
  have hdiv_rad : divergence I (normalRadialField x₀ U b) q =
      ((4 * (k + 1) : ℕ) : ℝ) +
        fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) v v /
          riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v :=
    divergence_normalRadialField h b hvU
  have hrad_q : normalRadialField x₀ U b q =
      mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v v :=
    normalRadialField_riemannianExp h b hvU
  rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.divergence_def, hcov_eq,
    ← TauCeti.Manifold.divergence_def,
    TauCeti.Manifold.divergence_smul_function I _ _ q hsc_md hrad_md, hdiv_rad]
  have hmvf_sc : mvfderiv I (fun z ↦ -(φ z / (2 * t))) q (normalRadialField x₀ U b q) =
      -(1 / (2 * t)) * mvfderiv I φ q (normalRadialField x₀ U b q) := by
    have hfn : (fun z ↦ -(φ z / (2 * t))) = (-(1 / (2 * t))) • φ := by
      funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hfn, mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  have hgauss :
      ⟪mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v v,
        mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v v⟫_ℝ =
        ⟪v, v⟫_ℝ :=
    inner_mfderiv_riemannianExp_radial (h.subset_expDomain hvU)
  rw [hmvf_sc, ← TauCeti.Manifold.inner_mgradient,
    normalHeatGaussian_mgradient h b hqv, real_inner_smul_left, hrad_q]
  erw [hgauss]
  rw [real_inner_self_eq_norm_sq, ← hρ_eq]
  push_cast
  field_simp [ht.ne']
  ring

/-- Radial covariant-derivative pullback identity along the synchronous radial gauge. -/
private theorem spinConjugation_cov_pull
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r₁ : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r₁))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r₁,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {u₀ : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀}
    {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hy : y ∈ Metric.ball 0 r₁)
    (hrad_exp : normalRadialField x₀ (Metric.ball (0 : TangentSpace I x₀) r₁) b
        (normalMap I M x₀ b y) =
      ∑ i : Fin (4 * (k + 1)), y i •
        normalCoordinateField I M x₀ (Metric.ball 0 r₁) (b i) (normalMap I M x₀ b y))
    (hψw_cd : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
        (normalVolInvSqrt x₀ (Metric.ball 0 r₁) b z •
          radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r₁
            (u₀ (b.repr (riemannianLog I M x₀ (Metric.ball 0 r₁) z))) z))
      (riemannianExp I M x₀ '' Metric.ball 0 r₁)) :
    let U := Metric.ball (0 : TangentSpace I x₀) r₁
    let q := normalMap I M x₀ b y
    let τ := spinParallel P S x₀ (∑ j, y j • b j)
    let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
      fun z ↦ b.repr (riemannianLog I M x₀ U z)
    let ψ : M → ℝ := normalVolInvSqrt x₀ U b
    let w : Π z : M, SpinSpace P z := fun z ↦
      radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r₁ (u₀ (logE z)) z
    let s : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀ := fun z ↦
      (spinParallel P S x₀ (∑ j, z j • b j)).symm
        (ψ (normalMap I M x₀ b z) • w (normalMap I M x₀ b z))
    τ.symm (spinCov P S (fun z ↦ ψ z • w z) q (normalRadialField x₀ U b q)) =
      fderiv ℝ s y y := by
  intro U q τ logE ψ w s
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  rw [hrad_exp]
  have hp := fun i ↦ synchronousConnForm_cov_pullback (spinCov P S)
    (isMetricCompatible_spinCov P S) h hcov_ball b hψw_cd hy i
  dsimp only [normalMap_def] at hp
  have hgoal_pull :
      (radialParallelBundle (spinCov P S) (isMetricCompatible_spinCov P S)
        x₀ (∑ j, y j • b j)).symm
        (spinCov P S (ψ • w) (riemannianExp I M x₀ (∑ j, y j • b j))
          (∑ i : Fin (4 * (k + 1)),
            y i • normalCoordinateField I M x₀ (Metric.ball 0 r₁) (b i)
              (riemannianExp I M x₀ (∑ j, y j • b j)))) =
        fderiv ℝ s y y := by
    rw [map_sum, map_sum]
    have hterm_sum :
        (∑ i : Fin (4 * (k + 1)),
          (radialParallelBundle (spinCov P S) (isMetricCompatible_spinCov P S)
            x₀ (∑ j, y j • b j)).symm
            (spinCov P S (ψ • w) (riemannianExp I M x₀ (∑ j, y j • b j))
              (y i • normalCoordinateField I M x₀ (Metric.ball 0 r₁) (b i)
                (riemannianExp I M x₀ (∑ j, y j • b j))))) =
        ∑ i : Fin (4 * (k + 1)),
          (y i • fderiv ℝ s y (EuclideanSpace.single i 1) +
            y i • synchronousConnForm (spinCov P S)
              (isMetricCompatible_spinCov P S) x₀ r₁ b i y (s y)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul]
      erw [hp i, smul_add]
      rfl
    rw [hterm_sum, Finset.sum_add_distrib]
    have hconn_zero : (∑ i : Fin (4 * (k + 1)), y i •
        synchronousConnForm (spinCov P S)
          (isMetricCompatible_spinCov P S) x₀ r₁ b i y (s y)) = 0 := by
      have hz := sum_smul_synchronousConnForm_eq_zero (spinCov P S)
        (isMetricCompatible_spinCov P S) h hcov_ball b hy
      have h1 : (∑ i : Fin (4 * (k + 1)), y i •
          synchronousConnForm (spinCov P S)
            (isMetricCompatible_spinCov P S) x₀ r₁ b i y) (s y) =
          ∑ i : Fin (4 * (k + 1)), y i •
            synchronousConnForm (spinCov P S)
              (isMetricCompatible_spinCov P S) x₀ r₁ b i y (s y) := by
        rw [sum_apply]
        rfl
      rw [← h1, hz, zero_apply]
    rw [hconn_zero, add_zero]
    have hsum_single :
        (∑ i : Fin (4 * (k + 1)), y i • EuclideanSpace.single i (1 : ℝ)) = y := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ i : Fin (4 * (k + 1)), y i • fderiv ℝ s y (EuclideanSpace.single i 1)
        = ∑ i : Fin (4 * (k + 1)), fderiv ℝ s y (y i • EuclideanSpace.single i 1) :=
          Finset.sum_congr rfl fun i _ ↦ (map_smul (fderiv ℝ s y) (y i) _).symm
      _ = fderiv ℝ s y (∑ i : Fin (4 * (k + 1)), y i • EuclideanSpace.single i 1) :=
          (map_sum _ _ _).symm
      _ = fderiv ℝ s y y := by rw [hsum_single]
  exact hgoal_pull

/-- **Exact Gaussian heat-operator conjugation identity for the chiral Spin Dirac Laplacian**:
on a `4(k+1)`-dimensional compact manifold, for `t > 0` and smooth `u` on `Metric.ball 0 r₁`,
`∂_t(p_t • j^{-1/2} • τ(y) u(t, y)) + D²(p_t • j^{-1/2} • τ u)(exp_{x₀} y)` equals
`p_t • j^{-1/2} • τ(y) (∂_t u + t⁻¹ D_y u + L_spin u)`. -/
theorem spinLaplacian_gaussian_mul (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r₁))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r₁,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {u : ℝ → EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀}
    {t : ℝ} (ht : 0 < t)
    {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hy : y ∈ Metric.ball 0 r₁)
    (hu_space : ContDiffOn ℝ ∞ (u t) (Metric.ball 0 r₁))
    {u' : SpinSpace P x₀} (hu_time : HasDerivAt (fun s ↦ u s y) u' t) :
    let U := Metric.ball (0 : TangentSpace I x₀) r₁
    let v : TangentSpace I x₀ := ∑ j, y j • b j
    let q := normalMap I M x₀ b y
    let τ := spinParallel P S x₀ v
    let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
      fun z ↦ b.repr (riemannianLog I M x₀ U z)
    let dt : SpinSpace P q :=
      (normalHeatGaussian (k + 1) x₀ U t q *
          (-(2 * ((k + 1 : ℕ) : ℝ)) / t + normalDistSq x₀ U q / (4 * t ^ 2))) •
        (normalVolInvSqrt x₀ U b q • τ (u t y)) +
      normalHeatGaussian (k + 1) x₀ U t q • (normalVolInvSqrt x₀ U b q • τ u')
    HasDerivAt
        (fun s ↦ normalHeatGaussian (k + 1) x₀ U s q •
          normalVolInvSqrt x₀ U b q • τ (u s y)) dt t ∧
    dt + spinLaplacianFun P S (fun z ↦ normalHeatGaussian (k + 1) x₀ U t z •
        normalVolInvSqrt x₀ U b z •
          radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r₁
            (u t (logE z)) z) q =
      normalHeatGaussian (k + 1) x₀ U t q • normalVolInvSqrt x₀ U b q •
        τ (u' + t⁻¹ • fderiv ℝ (u t) y y + spinConjLaplacian P S x₀ r₁ b (u t) y) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ := hr₁
  intro U v q τ logE dt
  have hτ_cd : HasDerivAt (fun s ↦ τ (u s y)) (τ u') t :=
    τ.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu_time
  have hdt : HasDerivAt
      (fun s ↦ normalHeatGaussian (k + 1) x₀ U s q •
        normalVolInvSqrt x₀ U b q • τ (u s y)) dt t := by
    have h1 := hasDerivAt_normalHeatGaussian (k + 1) x₀ U ht q
    have h2 := hτ_cd.const_smul (normalVolInvSqrt x₀ U b q)
    exact (h1.smul h2).congr_deriv (add_comm _ _)
  refine ⟨hdt, ?_⟩
  let V := riemannianExp I M x₀ '' U
  have hvU : v ∈ U := by
    simpa only [U, v, b.sum_repr_symm y, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map] using hy
  have hqv : q ∈ V := ⟨v, hvU, rfl⟩
  have hq_exp : q = riemannianExp I M x₀ v := by
    dsimp only [q, v]
    rw [normalMap_eq_riemannianExp_repr_symm, b.sum_repr_symm]
  have hτ_add (x₁ x₂ : SpinSpace P q) : τ.symm (x₁ + x₂) = τ.symm x₁ + τ.symm x₂ :=
    map_add τ.symm x₁ x₂
  have hτ_sub (x₁ x₂ : SpinSpace P q) : τ.symm (x₁ - x₂) = τ.symm x₁ - τ.symm x₂ :=
    map_sub τ.symm x₁ x₂
  have hτ_smul (c : ℝ) (x : SpinSpace P q) : τ.symm (c • x) = c • τ.symm x :=
    map_smul τ.symm c x
  have hlogq : riemannianLog I M x₀ U q = v := by
    rw [hq_exp, h.riemannianLog_riemannianExp hvU]
  have hlogEq : logE q = y := by
    dsimp only [logE]
    rw [hlogq, show v = b.repr.symm y from b.sum_repr_symm y,
      LinearIsometryEquiv.apply_symm_apply]
  have hj_pos : 0 < riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v :=
    riemannianJacobian_riemannianExp_pos h b hvU
  have hj_eq : normalVolDensity x₀ U b q =
      riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v := by
    rw [normalVolDensity_def, hlogq]
  have hρ_eq : normalDistSq x₀ U q = ‖v‖ ^ 2 := by rw [normalDistSq_def, hlogq]
  let φ : M → ℝ := normalHeatGaussian (k + 1) x₀ U t
  let ψ : M → ℝ := normalVolInvSqrt x₀ U b
  let w : Π z : M, SpinSpace P z := fun z ↦
    radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r₁ (u t (logE z)) z
  have hφ_cd : ContMDiffOn I 𝓘(ℝ) ∞ φ V := contMDiffOn_normalHeatGaussian (k + 1) h t
  have hψ_cd : ContMDiffOn I 𝓘(ℝ) ∞ ψ V := contMDiffOn_normalVolInvSqrt h b
  have hw_cd : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (w z)) V :=
    contMDiffOn_spinParallel_comp P S h hcov_ball b hu_space
  have hprod := spinLaplacianFun_smul_on P S h.isOpen_image hφ_cd (hψ_cd.smul_section hw_cd) hqv
  have hφ_grad : TauCeti.Manifold.mgradient I φ q =
      (-(φ q / (2 * t))) • normalRadialField x₀ U b q :=
    normalHeatGaussian_mgradient h b hqv
  have hrad_eq_sum : normalRadialField x₀ U b q =
      ∑ i : Fin (4 * (k + 1)),
        ⟪b i, riemannianLog I M x₀ U q⟫_ℝ • normalCoordinateField I M x₀ U (b i) q := by
    rw [hq_exp, normalRadialField_riemannianExp h b hvU, h.riemannianLog_riemannianExp hvU]
    let L := mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v
    have h1 : L v = ∑ i : Fin (4 * (k + 1)), ⟪b i, v⟫_ℝ • L (b i) :=
      (congrArg L (b.sum_repr' v).symm).trans
        ((map_sum L _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_smul L _ _))
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [L]
      rw [h.normalCoordinateField_riemannianExp hvU (b i)])
  have hφ_lap : TauCeti.Manifold.laplaceBeltrami I φ q =
      -(2 * ((k + 1 : ℕ) : ℝ) / t) * φ q + (normalDistSq x₀ U q / (4 * t ^ 2)) * φ q -
        (φ q / (2 * t)) *
          (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) v v /
            riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v) := by
    simpa only [hq_exp] using normalHeatGaussian_laplaceBeltrami h b ht hvU
  -- Cross term computed in the synchronous gauge.
  have hrad_exp : normalRadialField x₀ U b q =
      ∑ i : Fin (4 * (k + 1)), y i • normalCoordinateField I M x₀ U (b i) q := by
    rw [hrad_eq_sum, hlogq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ⟪b i, v⟫_ℝ = y i := by
      have hv' : v = b.repr.symm y := b.sum_repr_symm y
      rw [hv', ← b.repr_apply_apply]
      exact congrArg (fun z : EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ z i)
        (b.repr.apply_symm_apply y)
    rw [hcoord]
  let s : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀ := fun z ↦
    (spinParallel P S x₀ (∑ j, z j • b j)).symm
      (ψ (normalMap I M x₀ b z) • w (normalMap I M x₀ b z))
  let g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → ℝ := fun z ↦
    (Real.sqrt (riemannianJacobian (I := I) b.toBasis
      (riemannianExp I M x₀) (b.repr.symm z)))⁻¹
  have hs_ev : s =ᶠ[𝓝 y] fun z ↦ g z • u t z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    have hz' : b.repr.symm z ∈ U := by
      simpa only [U, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hz
    have hlogz : riemannianLog I M x₀ U (normalMap I M x₀ b z) = ∑ j, z j • b j := by
      rw [normalMap_eq_riemannianExp_repr_symm, h.riemannianLog_riemannianExp hz',
        ← b.sum_repr_symm z]
    have hlogEz : logE (normalMap I M x₀ b z) = z := by
      dsimp only [logE]
      rw [hlogz, show (∑ j, z j • b j) = b.repr.symm z from b.sum_repr_symm z,
        LinearIsometryEquiv.apply_symm_apply]
    have hwz :
        w (normalMap I M x₀ b z) = spinParallel P S x₀ (∑ j, z j • b j) (u t z) := by
      dsimp only [w]
      rw [hlogEz]
      exact radialParallelSection_normalMap (spinCov P S) (isMetricCompatible_spinCov P S)
        h b (u t z) hz
    have hψz : ψ (normalMap I M x₀ b z) = g z := by
      simp only [ψ, normalVolInvSqrt_def, normalVolDensity_def, hlogz, ← b.sum_repr_symm z, g]
    have h1 : ψ (normalMap I M x₀ b z) • w (normalMap I M x₀ b z) =
        g z • spinParallel P S x₀ (∑ j, z j • b j) (u t z) := by
      rw [hψz, hwz]; rfl
    exact (congrArg (spinParallel P S x₀ (∑ j, z j • b j)).symm
      (h1.trans (map_smul _ _ _).symm)).trans (LinearIsometryEquiv.symm_apply_apply _ _)
  have hg_cd : ContDiffOn ℝ ∞ (fun z ↦
      riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) (b.repr.symm z))
      (Metric.ball 0 r₁) :=
    (contDiffOn_riemannianJacobian_riemannianExp h b).comp
      b.repr.symm.toContinuousLinearEquiv.contDiff.contDiffOn
      fun z hz ↦ by
        simpa only [U, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hz
  have hj_at : DifferentiableAt ℝ
      (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) v :=
    ((contDiffOn_riemannianJacobian_riemannianExp h b).contDiffAt
      (Metric.isOpen_ball.mem_nhds hvU)).differentiableAt (by simp)
  have hgj_at : DifferentiableAt ℝ (fun z ↦
      riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) (b.repr.symm z)) y :=
    (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hj_repr : riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) (b.repr.symm y) =
      riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v := by
    rw [← b.sum_repr_symm y]
  have hsqrt_pos :
      0 < Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v) :=
    Real.sqrt_pos.mpr hj_pos
  have hd_invsqrt : HasDerivAt (fun x : ℝ ↦ (Real.sqrt x)⁻¹)
      (-(1 / 2 : ℝ) * (Real.sqrt (riemannianJacobian (I := I) b.toBasis
        (riemannianExp I M x₀) v))⁻¹ /
          riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v)
      (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) (b.repr.symm y)) := by
    rw [hj_repr]
    have h1 := (Real.hasDerivAt_sqrt hj_pos.ne').inv hsqrt_pos.ne'
    refine h1.congr_deriv ?_
    have hsq := Real.sq_sqrt hj_pos.le
    field_simp [hsqrt_pos.ne', hj_pos.ne']
    rw [hsq]
  have hg_deriv := hd_invsqrt.hasFDerivAt.comp y hgj_at.hasFDerivAt
  have hg_at : DifferentiableAt ℝ g y := hg_deriv.differentiableAt
  have hg_fderiv : fderiv ℝ g y y = -(1 / 2 : ℝ) * ψ q *
      (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) v v /
        riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v) := by
    have hc := hg_deriv.fderiv
    have hcomp_lin : fderiv ℝ (fun z ↦
        riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) (b.repr.symm z)) y y =
        fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) v v := by
      have hj_at' : DifferentiableAt ℝ
          (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) (b.repr.symm y) := by
        rw [← b.sum_repr_symm y]; exact hj_at
      have h1 := (hj_at'.hasFDerivAt.comp y
        b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
      change fderiv ℝ (fun z ↦
          riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) (b.repr.symm z)) y =
        _ at h1
      rw [h1]
      simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, ← b.sum_repr_symm y]
      rfl
    have hψq : (Real.sqrt (riemannianJacobian (I := I) b.toBasis
        (riemannianExp I M x₀) v))⁻¹ = ψ q := by
      simp only [ψ, normalVolInvSqrt_def, hj_eq]
    change fderiv ℝ g y = _ at hc
    rw [hc]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, hcomp_lin, hψq]
    ring
  have hu_at : DifferentiableAt ℝ (u t) y :=
    (hu_space.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hs_fderiv : fderiv ℝ s y y =
      (-(1 / 2 : ℝ) * ψ q *
        (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) v v /
          riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v)) • u t y +
      ψ q • fderiv ℝ (u t) y y := by
    have hgu : (fun z ↦ g z • u t z) = g • u t := rfl
    rw [hs_ev.fderiv_eq, hgu, (hg_at.hasFDerivAt.smul hu_at.hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, hg_fderiv]
    have hgy : g y = ψ q := by
      simp only [g, ← b.sum_repr_symm y, ψ, normalVolInvSqrt_def, hj_eq]
      rfl
    rw [hgy]
    abel
  have hcov_pull :
      τ.symm (spinCov P S (fun z ↦ ψ z • w z) q (normalRadialField x₀ U b q)) =
      fderiv ℝ s y y :=
    spinConjugation_cov_pull P S h hcov_ball b hy hrad_exp (hψ_cd.smul_section hw_cd)
  have hcross_symm :
      τ.symm ((2 : ℝ) • spinCov P S (fun z ↦ ψ z • w z) q
        (TauCeti.Manifold.mgradient I φ q)) =
      (φ q / (2 * t) *
          (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) v v /
            riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v)) •
        (ψ q • u t y) -
      (φ q * ψ q * t⁻¹) • fderiv ℝ (u t) y y := by
    rw [hτ_smul, hφ_grad, map_smul, hτ_smul, hcov_pull, hs_fderiv, smul_add, smul_smul,
      smul_smul, smul_add, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 1
    · rw [smul_smul]; congr 1; field_simp [ht.ne']
    · congr 1; field_simp [ht.ne']
  have hwq_symm : τ.symm (w q) = u t y := by
    dsimp only [w]
    rw [hlogEq]
    have hm := radialParallelSection_normalMap (spinCov P S) (isMetricCompatible_spinCov P S)
      h b (u t y) hy
    exact (congrArg τ.symm hm).trans (LinearIsometryEquiv.symm_apply_apply _ _)
  have hconj_symm :
      τ.symm (φ q • spinLaplacianFun P S (fun z ↦ ψ z • w z) q) =
      (φ q * ψ q) • spinConjLaplacian P S x₀ r₁ b (u t) y := by
    have hlap_eq :
        spinConjLaplacian P S x₀ r₁ b (u t) y =
          Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v) •
            τ.symm (spinLaplacianFun P S (fun z ↦ ψ z • w z) q) := rfl
    have hψj :
        ψ q * Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v) =
        1 := by
      simp only [ψ, normalVolInvSqrt_def, hj_eq]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hj_pos).ne'
    have hgen (a b c : ℝ) (hbc : b * c = 1) (z : SpinSpace P x₀) :
        a • z = (a * b) • c • z := by
      rw [← mul_smul, mul_assoc, hbc, mul_one]
    rw [hτ_smul, hlap_eq]
    exact hgen (φ q) (ψ q) _ hψj _
  have hτ_dt : τ.symm dt =
      (φ q * (-(2 * ((k + 1 : ℕ) : ℝ)) / t + normalDistSq x₀ U q / (4 * t ^ 2))) •
        (ψ q • u t y) +
        φ q • (ψ q • u') := by
    dsimp only [dt, q, normalMap_def, v, τ]
    rw [map_add, map_smul, map_smul, map_smul, map_smul,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  have hgoal_eq :
      spinLaplacianFun P S (fun z ↦ φ z • ψ z • w z) q =
        φ q • spinLaplacianFun P S (fun z ↦ ψ z • w z) q -
          (2 : ℝ) • spinCov P S (fun z ↦ ψ z • w z) q (TauCeti.Manifold.mgradient I φ q) -
          TauCeti.Manifold.laplaceBeltrami I φ q • (ψ q • w q) :=
    hprod
  have hlhs_symm :
      τ.symm (dt + spinLaplacianFun P S (fun z ↦ φ z • ψ z • w z) q) =
      (φ q * ψ q) • (u' + t⁻¹ • fderiv ℝ (u t) y y +
        spinConjLaplacian P S x₀ r₁ b (u t) y) := by
    have hτ_lap :
        τ.symm (TauCeti.Manifold.laplaceBeltrami I φ q • (ψ q • w q)) =
          TauCeti.Manifold.laplaceBeltrami I φ q • (ψ q • τ.symm (w q)) := by
      rw [hτ_smul]
      exact congrArg (TauCeti.Manifold.laplaceBeltrami I φ q • ·) (hτ_smul (ψ q) (w q))
    rw [hτ_add, hgoal_eq, hτ_sub, hτ_sub, hτ_dt, hconj_symm, hcross_symm,
      hτ_lap, hwq_symm, hφ_lap]
    let df := fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀)) v v /
      riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v
    let c₁ : ℝ :=
      φ q * (-(2 * ((k + 1 : ℕ) : ℝ)) / t + normalDistSq x₀ U q / (4 * t ^ 2))
    let c₂ : ℝ := φ q / (2 * t) * df
    let c₃ : ℝ := -(2 * ((k + 1 : ℕ) : ℝ) / t) * φ q +
      (normalDistSq x₀ U q / (4 * t ^ 2)) * φ q - (φ q / (2 * t)) * df
    have hcancel : (c₁ - c₂ - c₃) * ψ q = 0 := by
      dsimp only [c₁, c₂, c₃, df]
      ring
    change (c₁ • (ψ q • u t y) + φ q • (ψ q • u')) +
        ((φ q * ψ q) • spinConjLaplacian P S x₀ r₁ b (u t) y -
          (c₂ • (ψ q • u t y) - (φ q * ψ q * t⁻¹) • fderiv ℝ (u t) y y) -
          c₃ • (ψ q • u t y)) =
      (φ q * ψ q) •
        (u' + t⁻¹ • fderiv ℝ (u t) y y + spinConjLaplacian P S x₀ r₁ b (u t) y)
    rw [smul_smul, smul_smul, smul_smul, smul_smul,
      spinConjugation_halg c₁ c₂ c₃ (ψ q) (φ q * ψ q) (φ q * ψ q * t⁻¹),
      hcancel, zero_smul, zero_add, smul_add, smul_add, smul_smul, mul_assoc]
  have hfin (a b : ℝ) (z : SpinSpace P x₀) : τ ((a * b) • z) = a • b • τ z := by
    rw [map_smul, mul_smul]
  exact ((τ.apply_symm_apply _).symm).trans ((congrArg τ hlhs_symm).trans (hfin _ _ _))

end SynchronousHeatConjugation

end IndexTheory
