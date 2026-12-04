module

public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Analysis.Approximation.SamplingWidths
public import PaperLib.Analysis.InnerProductSpace.MercerKernel
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Homogeneous
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Laplace–Beltrami Eigenspaces and Giné's Addition Theorem on Homogeneous Manifolds

This module defines the probability-normalized Riemannian volume measure, the complex-linear
Laplace–Beltrami operator, smooth Laplace–Beltrami eigenspaces, and spectral resolutions on compact
Riemannian manifolds, and proves non-negativity of eigenvalues and Giné's addition theorem on
compact homogeneous Riemannian manifolds under standard Lean axioms.

## Main definitions

* `PaperLib.Riemannian.normalizedRiemannianVolume`: probability-normalized Riemannian volume measure
  on a compact Riemannian manifold.
* `PaperLib.Riemannian.complexLaplaceBeltrami`: complex-linear Laplace–Beltrami operator acting
  componentwise on `M → ℂ`.
* `PaperLib.Riemannian.laplaceBeltramiEigenspace`: submodule of $C^2$ complex eigenfunctions
  satisfying $-\Delta u = \lambda u$.
* `PaperLib.Riemannian.LaplaceBeltramiSpectralResolution`: complete $L_2$-orthonormal eigenbasis of
  $-\Delta$ with non-decreasing eigenvalues tending to $+\infty$ and complete eigenspace spans.

## Main results

* `PaperLib.Riemannian.isProbabilityMeasure_normalizedRiemannianVolume` and
  `PaperLib.Riemannian.measurePreserving_isom_normalizedRiemannianVolume`: normalization and
  isometry invariance of `normalizedRiemannianVolume`.
* `PaperLib.Riemannian.eigenvalue_nonneg_of_ne_zero`: every eigenvalue admitting a nonzero $C^2$
  eigenfunction on a compact boundaryless Riemannian manifold satisfies $0 \le \lambda$.
* `PaperLib.Riemannian.gine_addition_sum_norm_sq_eq_card`: Giné's addition theorem showing that any
  $L_2$-orthonormal basis $b_1, \dots, b_N$ of a finite-dimensional `Isom`-invariant continuous
  function space on a compact homogeneous Riemannian manifold satisfies
  $\sum_{k=1}^N |b_k(x)|^2 = N$ everywhere on $M$.
* `PaperLib.Riemannian.LaplaceBeltramiSpectralResolution.eSupChristoffel_sq_le_shell`: Christoffel
  bound $\Lambda_{\sup}(V_m)^2 \le N$ whenever $m \le N$ and $\lambda_{N-1} < \lambda_N$ on a
  compact homogeneous Riemannian manifold.

## References

* E. Giné M., *The addition formula for the eigenfunctions of the Laplacian*, Adv. Math. **18**
  (1975), 102–107, `doi:10.1016/0001-8708(75)90003-1`.
* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, Vol. 115, Academic
  Press, Orlando, FL, 1984, ISBN 978-0-12-170640-3.
-/

public section

noncomputable section

open Bundle MeasureTheory Filter Set PaperLib.Approximation
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Manifold ContDiff Matrix

namespace PaperLib.Riemannian

/-! ### 1. Probability-normalized Riemannian volume and isometry invariance -/

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Probability-normalized Riemannian volume measure $\mu = \mathrm{Vol}(M)^{-1} \mathrm{vol}_M$ on
a compact Riemannian manifold `M`. -/
@[expose]
def normalizedRiemannianVolume : Measure M :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  (TauCeti.riemannianVolume I M Set.univ)⁻¹ • TauCeti.riemannianVolume I M

/-- On a nonempty compact Riemannian manifold, `normalizedRiemannianVolume I M` is a probability
measure. -/
instance isProbabilityMeasure_normalizedRiemannianVolume [Nonempty M] :
    IsProbabilityMeasure (normalizedRiemannianVolume I M) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  refine ⟨?_⟩
  rw [normalizedRiemannianVolume, smul_apply, smul_eq_mul]
  have hpos : 0 < TauCeti.riemannianTotalVolume I M :=
    TauCeti.riemannianTotalVolume_pos (I := I) (M := M)
  have hne0 : TauCeti.riemannianVolume I M Set.univ ≠ 0 := by
    rw [← TauCeti.ofReal_riemannianTotalVolume]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have htop : TauCeti.riemannianVolume I M Set.univ ≠ ⊤ := measure_ne_top _ _
  exact ENNReal.inv_mul_cancel hne0 htop

/-- Every Riemannian self-isometry `Φ : TauCeti.Isom I M` preserves `normalizedRiemannianVolume`. -/
theorem measurePreserving_isom_normalizedRiemannianVolume (Φ : TauCeti.Isom I M) :
    MeasurePreserving Φ (normalizedRiemannianVolume I M) (normalizedRiemannianVolume I M) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have hmp : MeasurePreserving Φ.toDiffeomorph.toHomeomorph
      (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume I M) :=
    Φ.toDiffeomorph.toHomeomorph.measurePreserving_riemannianVolume fun x v w ↦
      Φ.inner_mfderiv x v w
  exact hmp.smul_measure _

end Volume

/-! ### 2. Complex Laplace–Beltrami operator and smooth eigenspaces -/

section Eigenspaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Complex-linear Laplace–Beltrami operator $\Delta_{\mathbb{C}} f = \Delta(\mathrm{Re}\,f) +
i\,\Delta(\mathrm{Im}\,f)$ acting on complex-valued functions `f : M → ℂ`. -/
@[expose]
def complexLaplaceBeltrami (f : M → ℂ) (x : M) : ℂ :=
  (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x : ℂ) +
    Complex.I * (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x : ℂ)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_re {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) :
    ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (u y).re) :=
  (Complex.reCLM.contDiff.contMDiff.of_le le_top).comp hu

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_im {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) :
    ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (u y).im) :=
  (Complex.imCLM.contDiff.contMDiff.of_le le_top).comp hu

/-- Real part of `complexLaplaceBeltrami I f x`. -/
theorem complexLaplaceBeltrami_re (f : M → ℂ) (x : M) :
    (complexLaplaceBeltrami I f x).re =
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x := by
  simp [complexLaplaceBeltrami]

/-- Imaginary part of `complexLaplaceBeltrami I f x`. -/
theorem complexLaplaceBeltrami_im (f : M → ℂ) (x : M) :
    (complexLaplaceBeltrami I f x).im =
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x := by
  simp [complexLaplaceBeltrami]

/-- `complexLaplaceBeltrami` vanishes on the zero function. -/
theorem complexLaplaceBeltrami_zero (x : M) :
    complexLaplaceBeltrami I (0 : M → ℂ) x = 0 := by
  simp [complexLaplaceBeltrami]

/-- Action of `complexLaplaceBeltrami` on a real-valued function embedded into `ℂ`. -/
theorem complexLaplaceBeltrami_ofReal (f : M → ℝ) (x : M) :
    complexLaplaceBeltrami I (fun y ↦ (f y : ℂ)) x =
      (TauCeti.Manifold.laplaceBeltrami I f x : ℂ) := by
  simp [complexLaplaceBeltrami]

/-- Additivity of `complexLaplaceBeltrami` on $C^2$ complex-valued functions. -/
theorem complexLaplaceBeltrami_add {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 2 v) (x : M) :
    complexLaplaceBeltrami I (u + v) x =
      complexLaplaceBeltrami I u x + complexLaplaceBeltrami I v x := by
  have hre : (fun y ↦ ((u + v) y).re) = (fun y ↦ (u y).re) + (fun y ↦ (v y).re) := by
    ext y; simp
  have him : (fun y ↦ ((u + v) y).im) = (fun y ↦ (u y).im) + (fun y ↦ (v y).im) := by
    ext y; simp
  simp only [complexLaplaceBeltrami, hre, him,
    TauCeti.Manifold.laplaceBeltrami_add I (contMDiff_re I hu) (contMDiff_re I hv) x,
    TauCeti.Manifold.laplaceBeltrami_add I (contMDiff_im I hu) (contMDiff_im I hv) x,
    Complex.ofReal_add]
  ring

/-- Naturality of `complexLaplaceBeltrami` under Riemannian self-isometries `Φ : TauCeti.Isom I M`:
`Δ (u ∘ Φ) x = Δ u (Φ x)` for every $C^2$ function `u : M → ℂ`. -/
theorem complexLaplaceBeltrami_comp_isom (Φ : TauCeti.Isom I M) {u : M → ℂ}
    (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (x : M) :
    complexLaplaceBeltrami I (u ∘ Φ) x = complexLaplaceBeltrami I u (Φ x) := by
  have hloc := Φ.isLocalRiemannianIsometry
  have hre := hloc.laplaceBeltrami_comp (x := x) ((contMDiff_re I hu).contMDiffAt)
  have him := hloc.laplaceBeltrami_comp (x := x) ((contMDiff_im I hu).contMDiffAt)
  simp only [complexLaplaceBeltrami]
  rw [← hre, ← him]
  rfl

variable (M) in
/-- Smooth eigenspace of $-\Delta$ on `M` with eigenvalue `eigval : ℝ`, consisting of $C^2$
functions `u : M → ℂ` satisfying `complexLaplaceBeltrami I u x = -(eigval * u x)` everywhere. -/
@[expose]
def laplaceBeltramiEigenspace (eigval : ℝ) : Submodule ℂ (M → ℂ) where
  carrier := {u : M → ℂ | ContMDiff I 𝓘(ℝ, ℂ) 2 u ∧
    ∀ x : M, complexLaplaceBeltrami I u x = -((eigval : ℂ) * u x)}
  zero_mem' := by
    refine ⟨contMDiff_const, fun x ↦ ?_⟩
    have hz : (fun _ : M ↦ (0 : ℝ)) = 0 := rfl
    have h0 : TauCeti.Manifold.laplaceBeltrami I (0 : M → ℝ) x = 0 := by
      have h := TauCeti.Manifold.laplaceBeltrami_add I
        (f := (0 : M → ℝ)) (g := (0 : M → ℝ)) contMDiff_const contMDiff_const x
      rw [zero_add] at h
      linear_combination -h
    simp [complexLaplaceBeltrami, hz, h0]
  add_mem' := by
    intro u v hu hv
    rcases hu with ⟨hu_diff, hu_eig⟩
    rcases hv with ⟨hv_diff, hv_eig⟩
    refine ⟨hu_diff.add hv_diff, fun x ↦ ?_⟩
    have hre_add : (fun y ↦ ((u + v) y).re) = (fun y ↦ (u y).re) + (fun y ↦ (v y).re) := by
      ext y; simp
    have him_add : (fun y ↦ ((u + v) y).im) = (fun y ↦ (u y).im) + (fun y ↦ (v y).im) := by
      ext y; simp
    simp only [complexLaplaceBeltrami, hre_add, him_add,
      TauCeti.Manifold.laplaceBeltrami_add I (contMDiff_re I hu_diff) (contMDiff_re I hv_diff),
      TauCeti.Manifold.laplaceBeltrami_add I (contMDiff_im I hu_diff) (contMDiff_im I hv_diff),
      Complex.ofReal_add]
    have hux := hu_eig x
    have hvx := hv_eig x
    simp only [complexLaplaceBeltrami] at hux hvx
    rw [Pi.add_apply]
    linear_combination hux + hvx
  smul_mem' := by
    intro c u hu
    rcases hu with ⟨hu_diff, hu_eig⟩
    have hsmul_diff : ContMDiff I 𝓘(ℝ, ℂ) 2 (c • u) :=
      ((ContinuousLinearMap.lsmul ℝ ℂ c).contDiff.contMDiff.of_le le_top).comp hu_diff
    refine ⟨hsmul_diff, fun x ↦ ?_⟩
    have hre_smul : (fun y ↦ ((c • u) y).re) =
        c.re • (fun y ↦ (u y).re) - c.im • (fun y ↦ (u y).im) := by
      ext y; simp [Complex.mul_re]
    have him_smul : (fun y ↦ ((c • u) y).im) =
        c.re • (fun y ↦ (u y).im) + c.im • (fun y ↦ (u y).re) := by
      ext y; simp [Complex.mul_im]
    have hre_u := contMDiff_re I hu_diff
    have him_u := contMDiff_im I hu_diff
    have hc1 : ContMDiff I 𝓘(ℝ) 2 (c.re • fun y ↦ (u y).re) :=
      ((ContinuousLinearMap.lsmul ℝ ℝ c.re).contDiff.contMDiff.of_le le_top).comp hre_u
    have hc2 : ContMDiff I 𝓘(ℝ) 2 (c.im • fun y ↦ (u y).im) :=
      ((ContinuousLinearMap.lsmul ℝ ℝ c.im).contDiff.contMDiff.of_le le_top).comp him_u
    have hc3 : ContMDiff I 𝓘(ℝ) 2 (c.re • fun y ↦ (u y).im) :=
      ((ContinuousLinearMap.lsmul ℝ ℝ c.re).contDiff.contMDiff.of_le le_top).comp him_u
    have hc4 : ContMDiff I 𝓘(ℝ) 2 (c.im • fun y ↦ (u y).re) :=
      ((ContinuousLinearMap.lsmul ℝ ℝ c.im).contDiff.contMDiff.of_le le_top).comp hre_u
    simp only [complexLaplaceBeltrami, hre_smul, him_smul,
      TauCeti.Manifold.laplaceBeltrami_sub I hc1 hc2,
      TauCeti.Manifold.laplaceBeltrami_add I hc3 hc4,
      TauCeti.Manifold.laplaceBeltrami_smul I _ hre_u,
      TauCeti.Manifold.laplaceBeltrami_smul I _ him_u,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    have hux := hu_eig x
    simp only [complexLaplaceBeltrami] at hux
    have hc_decomp : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
      apply Complex.ext <;> simp
    rw [Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [hc_decomp]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (c.re : ℂ) * hux + Complex.I * (c.im : ℂ) * hux -
      ((c.im : ℂ) * (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (u y).im) x : ℂ)) * hI2

private lemma mem_laplaceBeltramiEigenspace_iff {eigval : ℝ} {u : M → ℂ} :
    u ∈ laplaceBeltramiEigenspace I M eigval ↔
      ContMDiff I 𝓘(ℝ, ℂ) 2 u ∧
        ∀ x : M, complexLaplaceBeltrami I u x = -((eigval : ℂ) * u x) := by
  simp [laplaceBeltramiEigenspace]

/-- Every eigenspace `laplaceBeltramiEigenspace I M eigval` is invariant under pullback by
Riemannian self-isometries `Φ : TauCeti.Isom I M`. -/
theorem isom_comp_mem_laplaceBeltramiEigenspace (Φ : TauCeti.Isom I M) {eigval : ℝ} {u : M → ℂ}
    (hu : u ∈ laplaceBeltramiEigenspace I M eigval) :
    (u ∘ Φ) ∈ laplaceBeltramiEigenspace I M eigval := by
  obtain ⟨hu1, hu2⟩ := (mem_laplaceBeltramiEigenspace_iff I).mp hu
  refine (mem_laplaceBeltramiEigenspace_iff I).mpr
    ⟨hu1.comp (Φ.toDiffeomorph.contMDiff.of_le (by simp)), fun x ↦ ?_⟩
  rw [complexLaplaceBeltrami_comp_isom I Φ hu1 x, hu2 (Φ x)]
  rfl

/-- **Non-negativity of Laplace–Beltrami eigenvalues** (sharpness check under standard Lean axioms):
on a compact boundaryless Riemannian manifold, every eigenvalue admitting a nonzero $C^2$
eigenfunction satisfies $0 \le \lambda$. -/
theorem eigenvalue_nonneg_of_ne_zero [I.Boundaryless] [CompactSpace M] {eigval : ℝ} {u : M → ℂ}
    (hu : u ∈ laplaceBeltramiEigenspace I M eigval) (hne : u ≠ 0) :
    0 ≤ eigval := by
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp hne
  have _instNE : Nonempty M := ⟨x₁⟩
  let v : M → ℂ := conj (u x₁) • u
  have hv : v ∈ laplaceBeltramiEigenspace I M eigval :=
    (laplaceBeltramiEigenspace I M eigval).smul_mem (conj (u x₁)) hu
  obtain ⟨hv1, hv2⟩ := (mem_laplaceBeltramiEigenspace_iff I).mp hv
  let f : M → ℝ := fun y ↦ (v y).re
  have hf_diff : ContMDiff I 𝓘(ℝ) 2 f := contMDiff_re I hv1
  have hfx₁ : 0 < f x₁ := by
    have hpos : 0 < ‖u x₁‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx₁)
    have heq : f x₁ = ‖u x₁‖ ^ 2 := by
      have hc : conj (u x₁) * u x₁ = ((‖u x₁‖ ^ 2 : ℝ) : ℂ) :=
        (RCLike.conj_mul (u x₁)).trans (Complex.ofReal_pow ‖u x₁‖ 2).symm
      dsimp only [f, v, Pi.smul_apply, smul_eq_mul]
      rw [hc, Complex.ofReal_re]
    linarith
  obtain ⟨x₀, hx₀_max, hx₀_lap⟩ :=
    TauCeti.Manifold.exists_forall_ge_and_laplaceBeltrami_nonpos (I := I) hf_diff
  have hfx₀_pos : 0 < f x₀ := lt_of_lt_of_le hfx₁ (hx₀_max x₁)
  have heig_re : TauCeti.Manifold.laplaceBeltrami I f x₀ = -eigval * f x₀ := by
    have hre := congrArg Complex.re (hv2 x₀)
    simpa [complexLaplaceBeltrami, f] using hre
  rw [heig_re] at hx₀_lap
  nlinarith

end Eigenspaces

/-! ### 3. Giné's addition theorem and spectral resolutions -/

section GineAddition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma continuous_memLp_normalized [Nonempty M] {f : M → ℂ} (hf : Continuous f) :
    MemLp f 2 (normalizedRiemannianVolume I M) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

private lemma orthonormal_norm_sum_smul_sq_riem {ι V : Type*} [Fintype ι]
    [SeminormedAddCommGroup V] [InnerProductSpace ℂ V] {v : ι → V}
    (hv : Orthonormal ℂ v) (c : ι → ℂ) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  have h := congrArg RCLike.re (hv.inner_sum c c Finset.univ)
  rw [inner_self_eq_norm_sq, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [RCLike.conj_mul, ← Complex.ofReal_pow]

/-- **Giné's Addition Theorem** (E. Giné M., *Adv. Math.* **18** (1975), Theorem 3.2):
let `M` be a nonempty compact homogeneous Riemannian manifold, let `W : Submodule ℂ (M → ℂ)` be
invariant under pullback by `TauCeti.Isom I M`, and let `b : Fin N → M → ℂ` be a continuous
$L_2(\mu)$-orthonormal spanning tuple for `W` with respect to `μ = normalizedRiemannianVolume I M`.
Then $\sum_{k=1}^N |b_k(x)|^2 = N$ holds at **every** point $x \in M$. -/
theorem gine_addition_sum_norm_sq_eq_card [Nonempty M]
    [MulAction.IsPretransitive (TauCeti.Isom I M) M]
    {W : Submodule ℂ (M → ℂ)}
    (hW_inv : ∀ (Φ : TauCeti.Isom I M) {u : M → ℂ}, u ∈ W → (u ∘ Φ) ∈ W)
    {N : ℕ} {b : Fin N → M → ℂ} (hb_cont : ∀ k : Fin N, Continuous (b k))
    (hb_span : Submodule.span ℂ (Set.range b) = W)
    (hb_mem : ∀ k : Fin N, MemLp (b k) 2 (normalizedRiemannianVolume I M))
    (hb_orth : Orthonormal ℂ fun k : Fin N ↦ (hb_mem k).toLp (b k))
    (x : M) :
    (∑ k : Fin N, ‖b k x‖ ^ 2) = (N : ℝ) := by
  classical
  set μ := normalizedRiemannianVolume I M
  let x₀ : M := Classical.arbitrary M
  -- Step 1: Show `g y := ∑ k, ‖b k y‖ ^ 2` equals `g x₀` for every `y : M`
  have hconst : ∀ y : M, (∑ k : Fin N, ‖b k y‖ ^ 2) = ∑ k : Fin N, ‖b k x₀‖ ^ 2 := by
    intro y
    obtain ⟨Φ, hΦ⟩ := MulAction.exists_smul_eq (TauCeti.Isom I M) x₀ y
    rw [TauCeti.RiemannianIsometry.smul_def] at hΦ
    let b' : Fin N → M → ℂ := fun j ↦ b j ∘ Φ
    have hb'_W : ∀ j : Fin N, b' j ∈ Submodule.span ℂ (Set.range b) := by
      intro j
      rw [hb_span]
      exact hW_inv Φ (hb_span ▸ Submodule.subset_span ⟨j, rfl⟩)
    -- Expand each `b' j` as `∑ k : Fin N, A j k • b k`
    have hex_A : ∀ j : Fin N, ∃ c : Fin N → ℂ, b' j = ∑ k : Fin N, c k • b k := by
      intro j
      have hm := hb'_W j
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      obtain ⟨c, hc⟩ := hm
      exact ⟨fun k ↦ c k, hc.symm.trans
        (Finsupp.sum_fintype c (fun k a ↦ a • b k) (fun _ ↦ zero_smul _ _))⟩
    choose A hA using hex_A
    have hmp := measurePreserving_isom_normalizedRiemannianVolume I M Φ
    have hb'_mem : ∀ j : Fin N, MemLp (b' j) 2 μ :=
      fun j ↦ continuous_memLp_normalized I ((hb_cont j).comp Φ.toDiffeomorph.continuous)
    -- Compute `⟪toLp (b' j₁), toLp (b' j₂)⟫_ℂ` in two ways to prove `A * Aᴴ = 1`
    have htoLp_b' : ∀ j : Fin N,
        (hb'_mem j).toLp (b' j) = ∑ k : Fin N, A j k • (hb_mem k).toLp (b k) := by
      intro j
      apply Lp.ext
      have h1 := (hb'_mem j).coeFn_toLp
      have hsum_ae : ((∑ k : Fin N, A j k • (hb_mem k).toLp (b k) : Lp ℂ 2 μ) : M → ℂ) =ᵐ[μ]
          fun z ↦ ∑ k : Fin N, A j k * b k z := by
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℂ 2 μ] with _ hz
          exact hz
        | @insert k₀ s hk₀ ih =>
          rw [Finset.sum_insert hk₀]
          filter_upwards [Lp.coeFn_add (A j k₀ • (hb_mem k₀).toLp (b k₀))
            (∑ k ∈ s, A j k • (hb_mem k).toLp (b k)),
            Lp.coeFn_smul (A j k₀) ((hb_mem k₀).toLp (b k₀)),
            (hb_mem k₀).coeFn_toLp, ih] with z hz_add hz_smul hz_b hz_ih
          rw [hz_add, Pi.add_apply, hz_smul, Pi.smul_apply, hz_b, smul_eq_mul, hz_ih,
            Finset.sum_insert hk₀]
      filter_upwards [h1, hsum_ae] with z hz1 hz2
      rw [hz1, hA j, hz2, Finset.sum_apply]
      simp [Pi.smul_apply, smul_eq_mul]
    have horth_b' : Orthonormal ℂ fun j : Fin N ↦ (hb'_mem j).toLp (b' j) := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      rw [L2.inner_def]
      have hae1 : (fun z ↦ ⟪(hb'_mem j₁).toLp (b' j₁) z, (hb'_mem j₂).toLp (b' j₂) z⟫_ℂ) =ᵐ[μ]
          fun z ↦ ⟪b j₁ (Φ z), b j₂ (Φ z)⟫_ℂ := by
        filter_upwards [(hb'_mem j₁).coeFn_toLp, (hb'_mem j₂).coeFn_toLp] with z hz1 hz2
        rw [hz1, hz2]
        rfl
      have hae2 : (fun z ↦ ⟪(hb_mem j₁).toLp (b j₁) z, (hb_mem j₂).toLp (b j₂) z⟫_ℂ) =ᵐ[μ]
          fun z ↦ ⟪b j₁ z, b j₂ z⟫_ℂ := by
        filter_upwards [(hb_mem j₁).coeFn_toLp, (hb_mem j₂).coeFn_toLp] with z hz1 hz2
        rw [hz1, hz2]
      rw [integral_congr_ae hae1]
      have hcomp : ∫ z, ⟪b j₁ (Φ z), b j₂ (Φ z)⟫_ℂ ∂μ = ∫ z, ⟪b j₁ z, b j₂ z⟫_ℂ ∂μ :=
        hmp.integral_comp Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
          (fun z ↦ ⟪b j₁ z, b j₂ z⟫_ℂ)
      rw [hcomp, ← integral_congr_ae hae2, ← L2.inner_def]
      exact orthonormal_iff_ite.mp hb_orth j₁ j₂
    let M_mat : Matrix (Fin N) (Fin N) ℂ := Matrix.of A
    have hMMh : M_mat * M_matᴴ = 1 := by
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner := hb_orth.inner_sum (A j₂) (A j₁) Finset.univ
      rw [← htoLp_b' j₂, ← htoLp_b' j₁, orthonormal_iff_ite.mp horth_b' j₂ j₁] at hinner
      have hsum_eq : (∑ k : Fin N, M_mat j₁ k * M_matᴴ k j₂) =
          ∑ k : Fin N, conj (A j₂ k) * A j₁ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [M_mat, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
        ring
      rw [hsum_eq, ← hinner]
      by_cases h : j₁ = j₂ <;> simp [h, eq_comm]
    have hMhM : M_matᴴ * M_mat = 1 := mul_eq_one_comm.mp hMMh
    have hcol : ∀ k₁ k₂ : Fin N,
        (∑ j : Fin N, conj (A j k₁) * A j k₂) = if k₁ = k₂ then 1 else 0 := by
      intro k₁ k₂
      have hentry := congrFun (congrFun hMhM k₁) k₂
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      simpa only [M_mat, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def] using hentry
    -- Evaluate `∑ j, ‖b j y‖ ^ 2 = ∑ j, ‖b' j x₀‖ ^ 2` via `hcol`
    have hcomplex_eq : ((∑ j : Fin N, ‖b j y‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k : Fin N, ‖b k x₀‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      have hnorm_conj : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = conj z * z := fun z ↦
        (RCLike.conj_mul z).symm
      simp_rw [hnorm_conj, ← hΦ]
      have hb'_eval : ∀ j : Fin N, b j (Φ x₀) = ∑ k : Fin N, A j k * b k x₀ := by
        intro j
        have hev := congrFun (hA j) x₀
        simpa [b', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hev
      simp_rw [hb'_eval, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext k₁
        rw [Finset.sum_comm]
      have hreord : (∑ k₁ : Fin N, ∑ k₂ : Fin N, ∑ x_1 : Fin N,
          conj (A x_1 k₁ * b k₁ x₀) * (A x_1 k₂ * b k₂ x₀)) =
          ∑ k₁ : Fin N, ∑ k₂ : Fin N,
            (∑ j : Fin N, conj (A j k₁) * A j k₂) * (conj (b k₁ x₀) * b k₂ x₀) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_mul]
        ring
      rw [hreord]
      simp only [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Complex.ofReal_injective hcomplex_eq
  -- Step 2: Integrate `hconst` over the probability measure `μ`
  have hint_b : ∀ k : Fin N, ∫ y, ‖b k y‖ ^ 2 ∂μ = 1 := by
    intro k
    have hk1 : ‖(hb_mem k).toLp (b k)‖ ^ 2 = 1 := by rw [hb_orth.1 k, one_pow]
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μ)
      ((hb_mem k).toLp (b k)) ((hb_mem k).toLp (b k))
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq, hk1, ← integral_re (L2.integrable_inner _ _)] at hre
    have hae : (fun y ↦ RCLike.re ⟪(hb_mem k).toLp (b k) y, (hb_mem k).toLp (b k) y⟫_ℂ) =ᵐ[μ]
        fun y ↦ ‖b k y‖ ^ 2 := by
      filter_upwards [(hb_mem k).coeFn_toLp] with y hy
      rw [hy]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (b k y)
    rw [← integral_congr_ae hae]
    exact hre.symm
  have hint_sum : ∫ y, (∑ k : Fin N, ‖b k y‖ ^ 2) ∂μ = (N : ℝ) := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ by
      have hc : Continuous (fun y ↦ ‖b k y‖ ^ 2) := (hb_cont k).norm.pow 2
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact Integrable.of_bound hc.aestronglyMeasurable C
        (Eventually.of_forall fun y ↦ hC y (Set.mem_univ y))]
    simp [hint_b]
  have hint_const : ∫ y, (∑ k : Fin N, ‖b k y‖ ^ 2) ∂μ = ∑ k : Fin N, ‖b k x₀‖ ^ 2 := by
    simp_rw [hconst]
    simp [μ]
  rw [hconst x, ← hint_const, hint_sum]

end GineAddition

/-- **Spectral resolution of the Laplace–Beltrami operator** on a compact Riemannian manifold:
a $C^2$ eigenbasis `(eigenfun k)` of $-\Delta$ with non-decreasing eigenvalues
`0 = eigenval 0 ≤ eigenval 1 ≤ … → +∞`, forming a complete `HilbertBasis` of
$L_2(\mu_{\mathrm{norm}})$ and spanning each smooth eigenspace `laplaceBeltramiEigenspace`. -/
structure LaplaceBeltramiSpectralResolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] where
  /-- Sequence of smooth complex eigenfunctions $(\varphi_k)_{k \in \mathbb{N}}$. -/
  eigenfun : ℕ → M → ℂ
  /-- Sequence of Laplace–Beltrami eigenvalues $0 = \lambda_0 \le \lambda_1 \le \dots$. -/
  eigenval : ℕ → ℝ
  /-- Zero ground-state eigenvalue $\lambda_0 = 0$. -/
  eigenval_zero : eigenval 0 = 0
  /-- Non-decreasing ordering of eigenvalues. -/
  eigenval_mono : Monotone eigenval
  /-- Divergence $\lambda_k \to +\infty$ as $k \to \infty$. -/
  tendsto_eigenval_atTop : Tendsto eigenval atTop atTop
  /-- Membership of each `eigenfun k` in `laplaceBeltramiEigenspace I M (eigenval k)` and
  completeness on every smooth eigenspace. -/
  mem_and_complete_eigenspace :
    (∀ k : ℕ, eigenfun k ∈ laplaceBeltramiEigenspace I M (eigenval k)) ∧
      ∀ r : ℝ, laplaceBeltramiEigenspace I M r ≤
        Submodule.span ℂ {u : M → ℂ | ∃ k : ℕ, eigenval k = r ∧ eigenfun k = u}
  /-- Orthonormal basis of $L_2(\mu_{\mathrm{norm}})$ realized a.e. by `eigenfun`. -/
  hilbertBasis :
    Σ' B : HilbertBasis ℕ ℂ (Lp ℂ 2 (normalizedRiemannianVolume I M)),
      ∀ k : ℕ, (B k : M → ℂ) =ᵐ[normalizedRiemannianVolume I M] eigenfun k

namespace LaplaceBeltramiSpectralResolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  (S : LaplaceBeltramiSpectralResolution I M)

/-- Each `S.eigenfun k` belongs to `laplaceBeltramiEigenspace I M (S.eigenval k)`. -/
theorem mem_eigenspace (k : ℕ) :
    S.eigenfun k ∈ laplaceBeltramiEigenspace I M (S.eigenval k) :=
  S.mem_and_complete_eigenspace.1 k

/-- Each `S.eigenfun k` is continuous on `M`. -/
@[fun_prop]
theorem continuous_eigenfun (k : ℕ) : Continuous (S.eigenfun k) :=
  ((mem_laplaceBeltramiEigenspace_iff I).mp (S.mem_eigenspace k)).1.continuous

/-- Each `S.eigenfun k` belongs to $L_2(\mu_{\mathrm{norm}})$ when `M` is nonempty. -/
theorem memLp_eigenfun [Nonempty M] (k : ℕ) :
    MemLp (S.eigenfun k) 2 (normalizedRiemannianVolume I M) :=
  continuous_memLp_normalized I (S.continuous_eigenfun k)

/-- The sequence `(S.eigenfun k)` is orthonormal in $L_2(\mu_{\mathrm{norm}})$. -/
theorem orthonormal_eigenfun [Nonempty M] :
    Orthonormal ℂ fun k : ℕ ↦ (S.memLp_eigenfun k).toLp (S.eigenfun k) := by
  have heq : (fun k : ℕ ↦ (S.memLp_eigenfun k).toLp (S.eigenfun k)) = S.hilbertBasis.1 := by
    ext1 k
    apply Lp.ext
    filter_upwards [(S.memLp_eigenfun k).coeFn_toLp, S.hilbertBasis.2 k] with x hx1 hx2
    rw [hx1, hx2]
  rw [heq]
  exact S.hilbertBasis.1.orthonormal

/-- Whenever `0 < N → S.eigenval (N - 1) < S.eigenval N`, the spectral shell subspace
`span {eigenfun 0, …, eigenfun (N - 1)}` is invariant under pullback by `TauCeti.Isom I M`. -/
theorem isomInvariant_shell_span {N : ℕ} (hgap : 0 < N → S.eigenval (N - 1) < S.eigenval N)
    (Φ : TauCeti.Isom I M) {u : M → ℂ}
    (hu : u ∈ Submodule.span ℂ (Set.range fun k : Fin N ↦ S.eigenfun k.1)) :
    (u ∘ Φ) ∈ Submodule.span ℂ (Set.range fun k : Fin N ↦ S.eigenfun k.1) := by
  set V_N := Submodule.span ℂ (Set.range fun k : Fin N ↦ S.eigenfun k.1)
  let pull : (M → ℂ) →ₗ[ℂ] (M → ℂ) :=
    { toFun := fun g ↦ g ∘ Φ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  suffices hsub : V_N.map pull ≤ V_N from hsub ⟨u, hu, rfl⟩
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  have hj_pos : 0 < N := Nat.zero_lt_of_lt hj
  have hmem_eig : S.eigenfun j ∘ Φ ∈ laplaceBeltramiEigenspace I M (S.eigenval j) :=
    isom_comp_mem_laplaceBeltramiEigenspace I Φ (S.mem_eigenspace j)
  have hspan := S.mem_and_complete_eigenspace.2 (S.eigenval j) hmem_eig
  refine Submodule.span_mono ?_ hspan
  rintro _ ⟨k, hk_val, rfl⟩
  have hk_lt : k < N := by
    by_contra hge
    have hle1 : S.eigenval N ≤ S.eigenval k := S.eigenval_mono (not_lt.mp hge)
    have hle2 : S.eigenval j ≤ S.eigenval (N - 1) := S.eigenval_mono (by omega)
    linarith [hgap hj_pos]
  exact ⟨⟨k, hk_lt⟩, rfl⟩

/-- **Shell Christoffel bound on compact homogeneous manifolds**: if `m ≤ N` and
`0 < N → S.eigenval (N - 1) < S.eigenval N`, then on a nonempty compact homogeneous Riemannian
manifold both `eSupChristoffel` and `eChristoffel` of `span {eigenfun 0, …, eigenfun (m - 1)}`
satisfy $\Lambda_m^2 \le N$. -/
theorem eSupChristoffel_sq_le_shell [Nonempty M]
    [MulAction.IsPretransitive (TauCeti.Isom I M) M]
    {m N : ℕ} (hmN : m ≤ N) (hgap : 0 < N → S.eigenval (N - 1) < S.eigenval N) :
    eSupChristoffel (Submodule.span ℂ (Set.range fun k : Fin m ↦ S.eigenfun k.1))
      (normalizedRiemannianVolume I M) ^ 2 ≤ (N : ℝ≥0∞) := by
  set μ := normalizedRiemannianVolume I M
  set V_m := Submodule.span ℂ (Set.range fun k : Fin m ↦ S.eigenfun k.1)
  have horth_N : Orthonormal ℂ fun k : Fin N ↦ (S.memLp_eigenfun k.1).toLp (S.eigenfun k.1) :=
    S.orthonormal_eigenfun.comp (fun k : Fin N ↦ k.1) (fun _ _ h ↦ Fin.ext h)
  have hgine : ∀ x : M, (∑ k : Fin N, ‖S.eigenfun k.1 x‖ ^ 2) = (N : ℝ) :=
    gine_addition_sum_norm_sq_eq_card I (S.isomInvariant_shell_span hgap)
      (fun k ↦ S.continuous_eigenfun k.1) rfl (fun k ↦ S.memLp_eigenfun k.1) horth_N
  have hle_sqrt : eSupChristoffel V_m μ ≤ ENNReal.ofReal (Real.sqrt N) := by
    refine iSup₂_le fun f hf ↦ ?_
    split_ifs with hf0
    · positivity
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hf
    obtain ⟨c, rfl⟩ := hf
    have hf_eq : (c.sum fun k a ↦ a • S.eigenfun k.1) =
        fun x ↦ ∑ k : Fin m, c k * S.eigenfun k.1 x :=
      (Finsupp.sum_fintype c (fun k a ↦ a • S.eigenfun k.1) (fun _ ↦ zero_smul _ _)).trans
        (by ext x; simp [Finset.sum_apply])
    rw [hf_eq] at hf0 ⊢
    have horth_m : Orthonormal ℂ fun k : Fin m ↦ (S.memLp_eigenfun k.1).toLp (S.eigenfun k.1) :=
      S.orthonormal_eigenfun.comp (fun k : Fin m ↦ k.1) (fun _ _ h ↦ Fin.ext h)
    have hlp_f : MemLp (fun x ↦ ∑ k : Fin m, c k * S.eigenfun k.1 x) 2 μ :=
      memLp_finsetSum Finset.univ fun k _ ↦ (S.memLp_eigenfun k.1).const_mul (c k)
    have htoLp : hlp_f.toLp (fun x ↦ ∑ k : Fin m, c k * S.eigenfun k.1 x) =
        ∑ k : Fin m, c k • (S.memLp_eigenfun k.1).toLp (S.eigenfun k.1) := by
      apply Lp.ext
      have h1 := hlp_f.coeFn_toLp
      have hsum_ae : ((∑ k : Fin m, c k • (S.memLp_eigenfun k.1).toLp (S.eigenfun k.1) :
          Lp ℂ 2 μ) : M → ℂ) =ᵐ[μ] fun x ↦ ∑ k : Fin m, c k * S.eigenfun k.1 x := by
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℂ 2 μ] with _ hx
          exact hx
        | @insert k₀ s hk₀ ih =>
          rw [Finset.sum_insert hk₀]
          filter_upwards [Lp.coeFn_add (c k₀ • (S.memLp_eigenfun k₀.1).toLp (S.eigenfun k₀.1))
            (∑ k ∈ s, c k • (S.memLp_eigenfun k.1).toLp (S.eigenfun k.1)),
            Lp.coeFn_smul (c k₀) ((S.memLp_eigenfun k₀.1).toLp (S.eigenfun k₀.1)),
            (S.memLp_eigenfun k₀.1).coeFn_toLp, ih] with x hx1 hx2 hx3 hx4
          rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, hx3, smul_eq_mul, hx4, Finset.sum_insert hk₀]
      filter_upwards [h1, hsum_ae] with x hx1 hx2
      rw [hx1, hx2]
    have heLp2 : eLpNorm (fun x ↦ ∑ k : Fin m, c k * S.eigenfun k.1 x) 2 μ =
        ENNReal.ofReal (Real.sqrt (∑ k : Fin m, ‖c k‖ ^ 2)) := by
      rw [← Lp.eNorm_toLp hlp_f, ← ofReal_norm, ← Real.sqrt_sq (norm_nonneg _), htoLp,
        orthonormal_norm_sum_smul_sq_riem horth_m]
    have hsup_le : (⨆ x : M, ‖∑ k : Fin m, c k * S.eigenfun k.1 x‖ₑ) ≤
        eLpNorm (fun x ↦ ∑ k : Fin m, c k * S.eigenfun k.1 x) 2 μ *
          ENNReal.ofReal (Real.sqrt N) := by
      rw [heLp2]
      refine iSup_le fun x ↦ ?_
      have hsub_sum : ∑ k : Fin m, ‖S.eigenfun k.1 x‖ ^ 2 ≤ (N : ℝ) := by
        rw [← hgine x]
        let emb : Fin m ↪ Fin N := Fin.castLEEmb hmN
        have hmap_eq : ∑ k : Fin m, ‖S.eigenfun k.1 x‖ ^ 2 =
            ∑ k ∈ Finset.univ.map emb, ‖S.eigenfun k.1 x‖ ^ 2 := by
          rw [Finset.sum_map]; rfl
        rw [hmap_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ sq_nonneg _)
      have hcs : ‖∑ k : Fin m, c k * S.eigenfun k.1 x‖ ^ 2 ≤
          (∑ k : Fin m, ‖c k‖ ^ 2) * (N : ℝ) := by
        calc
          ‖∑ k : Fin m, c k * S.eigenfun k.1 x‖ ^ 2
              ≤ (∑ k : Fin m, ‖c k * S.eigenfun k.1 x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ = (∑ k : Fin m, ‖c k‖ * ‖S.eigenfun k.1 x‖) ^ 2 := by simp_rw [norm_mul]
          _ ≤ (∑ k : Fin m, ‖c k‖ ^ 2) * (∑ k : Fin m, ‖S.eigenfun k.1 x‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ ≤ (∑ k : Fin m, ‖c k‖ ^ 2) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hsub_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsqrt_cs : ‖∑ k : Fin m, c k * S.eigenfun k.1 x‖ ≤
          Real.sqrt (∑ k : Fin m, ‖c k‖ ^ 2) * Real.sqrt N := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le hcs
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hsqrt_cs
    exact ENNReal.div_le_of_le_mul' hsup_le
  calc
    eSupChristoffel V_m μ ^ 2 ≤ ENNReal.ofReal (Real.sqrt N) ^ 2 :=
      pow_le_pow_left' hle_sqrt 2
    _ = (N : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg N),
        ENNReal.ofReal_natCast]

end LaplaceBeltramiSpectralResolution

end PaperLib.Riemannian
