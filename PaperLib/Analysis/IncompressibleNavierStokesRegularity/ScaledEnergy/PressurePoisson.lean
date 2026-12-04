/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TestFunction.FourierSeries
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.HessianMultiplier
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Slicewise Pressure Poisson Equation and $L^2$ Riesz–Hessian Decomposition

This module derives the distributional pressure Poisson equation on almost every time slice of a
suitable weak solution $(u, \pi)$ on an arbitrary open space-time cylinder
$\Omega \times (t_1, t_2) \subseteq \mathbb{R}^3 \times \mathbb{R}$ and constructs the slicewise
$L^2$ Riesz–Hessian pressure splitting $p = \pi_1 + h$ on arbitrary open sets
$\Omega \subseteq \mathbb{R}^3$ (and Euclidean balls $B_\rho(x_0)$) with $h$ weakly harmonic and
$\|\pi_1\|_{L^2(\mathbb{R}^3)} \le 9 \|w\|_{L^4(\Omega)}^2$. All results are proved under standard
Lean axioms.

1. **Test-gradient pairing against momentum**: testing `IsDistributionalMomentumOn` on
   $\Omega \times (t_1, t_2)$ with $\psi(x, t) = \eta(t) \nabla \varphi(x)$ eliminates the
   time-derivative and viscous terms via divergence-freeness and weak-gradient integration by
   parts, yielding the distributional pressure Poisson identity on almost every time slice
   $t \in (t_1, t_2)$ for a fixed spatial test function $\varphi \in \mathcal{D}(B_\rho(x_0))$.
2. **Countable Fourier-series upgrade**: exhausting $B_\rho(x_0) \subseteq \Omega$ by concentric
   compact balls $\overline{B}_{r_n}(x_0)$ and expanding complex test functions in modulated
   cutoffs along dual lattices (`ContDiffMapSupportedIn.hasSum_fourier_smul_modulate`) upgrades
   the slicewise identity to a single full-measure set of times in $(t_1, t_2)$ holding
   simultaneously for all $\varphi \in \mathcal{D}(B_\rho(x_0))$.
3. **Slicewise $L^2$ Riesz–Hessian splitting**: applying self-adjoint $L^2$ Fourier multipliers
   `Lp.fourierMultiplierCLM` with symbols `TauCeti.hessianSymbolLp` to
   $\mathbf{1}_{\Omega} w_i w_j \in L^2(\mathbb{R}^3)$ constructs $\pi_1 \in L^2(\mathbb{R}^3)$
   whose distributional Laplacian on $\Omega$ matches $-\sum_{i,j} \partial_i \partial_j (w_i w_j)$,
   so $p - \pi_1$ is weakly harmonic on $\Omega$ (`TauCeti.WeaklyHarmonicOn`).

## Main declarations

* `PaperLib.IncompressibleNavierStokes.ae_slice_pressure_poisson_ball`: simultaneous slicewise
  distributional pressure Poisson equation on any ball $B_\rho(x_0) \subseteq \Omega$ for almost
  every $t \in (t_1, t_2)$ of a suitable weak solution on $\Omega \times (t_1, t_2)$.
* `PaperLib.IncompressibleNavierStokes.exists_pressure_decomp_on`: slicewise $L^2$ Riesz–Hessian
  pressure splitting $p = \pi_1 + h$ on any open set $\Omega \subseteq \mathbb{R}^3$.
* `PaperLib.IncompressibleNavierStokes.exists_pressure_decomp_ball`: specialization of the $L^2$
  Riesz–Hessian pressure splitting to an arbitrary Euclidean ball $B_\rho(x_0)$.

## References

* H. Weyl, *The method of orthogonal projection in potential theory*, Duke Math. J. **7** (1940),
  411–444, doi:10.1215/s0012-7094-40-00725-6.
* A. P. Calderón and A. Zygmund, *On the existence of certain singular integrals*, Acta Math.
  **88** (1952), 85–139, doi:10.1007/bf02392130.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1971, doi:10.1515/9781400883882.
* L. Caffarelli, R. Kohn, and L. Nirenberg, *Partial regularity of suitable weak solutions of the
  Navier–Stokes equations*, Comm. Pure Appl. Math. **35** (1982), 771–831,
  doi:10.1002/cpa.3160350604.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014,
  doi:10.1007/978-1-4939-1194-3.
* G. Seregin, *Lecture Notes on Regularity Theory for the Navier–Stokes Equations*, World
  Scientific, 2014, doi:10.1142/9314.
-/

public section
noncomputable section

open IncompressibleNavierStokes
open EuclideanSpace MeasureTheory Metric Set Filter InnerProductSpace TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform Gradient Laplacian LineDeriv
  RealInnerProductSpace SchwartzMap Topology

namespace PaperLib.IncompressibleNavierStokes

/-! ### Elementary dominance and test-function derivative helpers -/

private lemma abs_le_one_add_rpow_three_halves {a : ℝ} (ha : 0 ≤ a) :
    a ≤ 1 + a ^ (3 / 2 : ℝ) := by
  rcases le_or_gt a 1 with h1 | h1
  · linarith [Real.rpow_nonneg ha (3 / 2 : ℝ)]
  · have hle : a ^ (1 : ℝ) ≤ a ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
    rw [Real.rpow_one] at hle
    linarith

private lemma abs_le_one_add_sq (a : ℝ) : a ≤ 1 + a ^ 2 := by
  nlinarith [sq_nonneg (a - 1)]

private lemma abs_coord_mul_coord_le_norm_sq (v : Vec3) (i j : Fin 3) :
    |v i * v j| ≤ ‖v‖ ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v j) (abs_nonneg _) (norm_nonneg _)

private lemma abs_velGrad_entry_le_one_add_normSq (G : VelGrad3) (i j : Fin 3) :
    |G i j| ≤ 1 + velGradNormSq G := by
  have hsq : |G i j| ^ 2 ≤ velGradNormSq G := by
    rw [sq_abs, velGradNormSq_apply]
    refine (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  linarith [abs_le_one_add_sq |G i j|]

private lemma exists_nonneg_bound_of_hasCompactSupport {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] {f : X → F} (hc : Continuous f) (hcs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private lemma volume_restrict_prod_Ioo (Ω : Set Vec3) (t₁ t₂ : ℝ) :
    (volume : Measure Spacetime3).restrict (Ω ×ˢ Ioo t₁ t₂) =
      (volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

private lemma ae_integrable_slice_of_integrable_prod {f : Spacetime3 → ℝ}
    {μ : Measure Vec3} [SFinite μ] {ν : Measure ℝ} [SFinite ν]
    (hf : Integrable f (μ.prod ν)) :
    ∀ᵐ t ∂ν, Integrable (fun x ↦ f (x, t)) μ :=
  ((integrable_prod_iff' hf.aestronglyMeasurable).mp hf).1

private lemma ae_all_of_countable {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [Countable ι] {p : ι → α → Prop} (h : ∀ i, ∀ᵐ x ∂μ, p i x) :
    ∀ᵐ x ∂μ, ∀ i, p i x :=
  ae_all_iff.mpr h

private lemma setIntegral_mul_eq_integral_of_tsupport_subset {Ω : Set Vec3}
    {φ f : Vec3 → ℝ} (hsupp : tsupport φ ⊆ Ω) :
    (∫ x in Ω, φ x * f x) = ∫ x, φ x * f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm), zero_mul]

private lemma integrable_mul_spatialSupport_of_integrableOn {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {t₁ t₂ : ℝ} {x₀ : Vec3} {ρ : ℝ} {f g : Spacetime3 → ℝ}
    (hf : IntegrableOn f (ball x₀ ρ ×ˢ Ioo t₁ t₂) volume)
    (hg_cont : Continuous g) (hg_supp : ∀ z, z.1 ∉ ball x₀ ρ → g z = 0)
    (hg_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖g z‖ ≤ C) :
    IntegrableOn (fun z ↦ g z * f z) (Ω ×ˢ Ioo t₁ t₂) volume := by
  obtain ⟨C, _, hgC⟩ := hg_bdd
  have hQ : MeasurableSet (ball x₀ ρ ×ˢ Ioo t₁ t₂) :=
    measurableSet_ball.prod measurableSet_Ioo
  have hf_ind : Integrable
      ((ball x₀ ρ ×ˢ Ioo t₁ t₂).indicator (fun z ↦ C * |f z|))
      (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) :=
    (IntegrableOn.integrable_indicator (hf.abs.const_mul C) hQ).integrableOn
  have hm : AEStronglyMeasurable (fun z ↦ g z * f z)
      (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) := by
    have hfm : AEStronglyMeasurable ((ball x₀ ρ ×ˢ Ioo t₁ t₂).indicator f)
        (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) :=
      (hf.integrable_indicator hQ).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    refine (hg_cont.aestronglyMeasurable.mul hfm).congr
      ((ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioo)).mono fun z hz ↦ ?_)
    simp only [Pi.mul_apply]
    by_cases hx : z.1 ∈ ball x₀ ρ
    · have hzQ : z ∈ ball x₀ ρ ×ˢ Ioo t₁ t₂ := ⟨hx, hz.2⟩
      rw [indicator_of_mem hzQ]
    · have hzQ : z ∉ ball x₀ ρ ×ˢ Ioo t₁ t₂ := fun h ↦ hx h.1
      simp [indicator_of_notMem hzQ, hg_supp z hx]
  refine hf_ind.mono' hm ((ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioo)).mono
    fun z hz ↦ ?_)
  by_cases hx : z.1 ∈ ball x₀ ρ
  · have hzQ : z ∈ ball x₀ ρ ×ˢ Ioo t₁ t₂ := ⟨hx, hz.2⟩
    rw [indicator_of_mem hzQ, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hgC z) (abs_nonneg _)
  · have hzQ : z ∉ ball x₀ ρ ×ˢ Ioo t₁ t₂ := fun h ↦ hx h.1
    rw [indicator_of_notMem hzQ, hg_supp z hx, zero_mul, norm_zero]

private lemma testFun_sum_apply {U : Opens Vec3} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓓(U, ℝ)) (x : Vec3) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma gradient_testFun_apply {U : Opens Vec3} (φ : 𝓓(U, ℝ)) (x : Vec3) (i : Fin 3) :
    ∇ (φ : Vec3 → ℝ) x i = ∂_{(single i (1 : ℝ) : Vec3)} φ x := by
  have h1 : ∇ (φ : Vec3 → ℝ) x i = ⟪∇ (φ : Vec3 → ℝ) x, single i (1 : ℝ)⟫ := by
    rw [PiLp.inner_apply]; simp
  rw [h1, inner_gradient_left, TestFunction.lineDerivOp_apply_eq_fderiv]

private lemma testFun_laplacian_eq_sum {U : Opens Vec3} (φ : 𝓓(U, ℝ)) (x : Vec3) :
    Δ (φ : Vec3 → ℝ) x =
      ∑ i : Fin 3,
        ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x := by
  rw [← TestFunction.laplacianCLM_apply φ x,
    LineDeriv.laplacianCLM_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) φ,
    testFun_sum_apply]
  simp only [EuclideanSpace.basisFun_apply]

private lemma contDiff_gradient_testFun {U : Opens Vec3} (φ : 𝓓(U, ℝ)) :
    ContDiff ℝ ∞ (∇ (φ : Vec3 → ℝ)) :=
  (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (φ.contDiff.fderiv_right (by simp))

private lemma hasCompactSupport_gradient_testFun {U : Opens Vec3} (φ : 𝓓(U, ℝ)) :
    HasCompactSupport (∇ (φ : Vec3 → ℝ)) :=
  φ.hasCompactSupport.mono' fun _ hx ↦
    by_contra fun h ↦ hx (TauCeti.gradient_of_notMem_tsupport h)

/-! ### Product test vector field `ψ(x, t) = η(t) • ∇ φ(x)` -/

private def prodGradTest {t₁ t₂ : ℝ} {x₀ : Vec3} {ρ : ℝ}
    (η : 𝓓(⟨Ioo t₁ t₂, isOpen_Ioo⟩, ℝ))
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) : Spacetime3 → Vec3 :=
  fun z ↦ η z.2 • ∇ (φ : Vec3 → ℝ) z.1

private lemma prodGradTest_admissible {Ω : Set Vec3} {t₁ t₂ : ℝ} {x₀ : Vec3} {ρ : ℝ}
    (hball : ball x₀ ρ ⊆ Ω)
    (η : 𝓓(⟨Ioo t₁ t₂, isOpen_Ioo⟩, ℝ))
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) :
    ContDiff ℝ ∞ (prodGradTest η φ) ∧ HasCompactSupport (prodGradTest η φ) ∧
      tsupport (prodGradTest η φ) ⊆ Ω ×ˢ Ioo t₁ t₂ := by
  have hcd : ContDiff ℝ ∞ (prodGradTest η φ) :=
    (η.contDiff.comp contDiff_snd).smul ((contDiff_gradient_testFun φ).comp contDiff_fst)
  have hsupp_sub : Function.support (prodGradTest η φ) ⊆
      tsupport (φ : Vec3 → ℝ) ×ˢ tsupport (η : ℝ → ℝ) := by
    intro z hz
    simp only [Function.mem_support, prodGradTest, ne_eq, smul_eq_zero, not_or] at hz
    refine ⟨?_, subset_closure hz.1⟩
    by_contra hnot
    exact hz.2 (TauCeti.gradient_of_notMem_tsupport hnot)
  have hK : IsCompact (tsupport (φ : Vec3 → ℝ) ×ˢ tsupport (η : ℝ → ℝ)) :=
    φ.hasCompactSupport.prod η.hasCompactSupport
  have htsupp : tsupport (prodGradTest η φ) ⊆
      tsupport (φ : Vec3 → ℝ) ×ˢ tsupport (η : ℝ → ℝ) :=
    closure_minimal hsupp_sub hK.isClosed
  refine ⟨hcd, HasCompactSupport.of_support_subset_isCompact hK hsupp_sub, htsupp.trans ?_⟩
  exact prod_mono (φ.tsupport_subset.trans hball) η.tsupport_subset

private lemma prodGradTest_timeDeriv {t₁ t₂ : ℝ} {x₀ : Vec3} {ρ : ℝ}
    (η : 𝓓(⟨Ioo t₁ t₂, isOpen_Ioo⟩, ℝ))
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (z : Spacetime3) :
    timeDerivSpacetime (prodGradTest η φ) z =
      deriv (η : ℝ → ℝ) z.2 • ∇ (φ : Vec3 → ℝ) z.1 := by
  rw [timeDerivSpacetime_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ η s • ∇ (φ : Vec3 → ℝ) z.1)
      (deriv (η : ℝ → ℝ) z.2 • ∇ (φ : Vec3 → ℝ) z.1) z.2 :=
    (η.contDiff.differentiable (by simp) z.2).hasDerivAt.smul_const _
  exact hd.deriv

private lemma prodGradTest_spatialVelGrad {t₁ t₂ : ℝ} {x₀ : Vec3} {ρ : ℝ}
    (η : 𝓓(⟨Ioo t₁ t₂, isOpen_Ioo⟩, ℝ))
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (z : Spacetime3) (i j : Fin 3) :
    spatialVelGrad (prodGradTest η φ) z i j =
      η z.2 * ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) z.1 := by
  rw [spatialVelGrad_apply]
  let dφ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) := ∂_{(single i (1 : ℝ) : Vec3)} φ
  have hfun : (fun x : Vec3 ↦ prodGradTest η φ (x, z.2) i) = fun x ↦ η z.2 * dφ x := by
    funext x
    simp only [prodGradTest, PiLp.smul_apply, smul_eq_mul, gradient_testFun_apply, dφ]
  rw [hfun]
  have hgrad : ∇ (fun x : Vec3 ↦ η z.2 * dφ x) z.1 j =
      fderiv ℝ (fun x : Vec3 ↦ η z.2 * dφ x) z.1 (single j (1 : ℝ)) := by
    rw [← inner_gradient_left, PiLp.inner_apply]; simp
  rw [hgrad]
  have hd : HasFDerivAt (fun x : Vec3 ↦ η z.2 * dφ x)
      (η z.2 • fderiv ℝ (dφ : Vec3 → ℝ) z.1) z.1 :=
    (dφ.contDiff.differentiable (by simp) z.1).hasFDerivAt.const_mul _
  rw [hd.fderiv, smul_apply, smul_eq_mul]
  exact congr_arg (η z.2 * ·) (TestFunction.lineDerivOp_apply_eq_fderiv dφ _ z.1).symm

private lemma prodGradTest_spatialDiv {t₁ t₂ : ℝ} {x₀ : Vec3} {ρ : ℝ}
    (η : 𝓓(⟨Ioo t₁ t₂, isOpen_Ioo⟩, ℝ))
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (z : Spacetime3) :
    spatialDiv (fun x ↦ prodGradTest η φ (x, z.2)) z.1 =
      η z.2 * Δ (φ : Vec3 → ℝ) z.1 := by
  rw [spatialDiv_apply, testFun_laplacian_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let dφ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) := ∂_{(single i (1 : ℝ) : Vec3)} φ
  have hfun : (fun y : Vec3 ↦ prodGradTest η φ (y, z.2) i) = fun y ↦ η z.2 * dφ y := by
    funext y
    simp only [prodGradTest, PiLp.smul_apply, smul_eq_mul, gradient_testFun_apply, dφ]
  rw [hfun]
  have hd : HasFDerivAt (fun y : Vec3 ↦ η z.2 * dφ y)
      (η z.2 • fderiv ℝ (dφ : Vec3 → ℝ) z.1) z.1 :=
    (dφ.contDiff.differentiable (by simp) z.1).hasFDerivAt.const_mul _
  rw [hd.fderiv, smul_apply, smul_eq_mul]
  exact congr_arg (η z.2 * ·) (TestFunction.lineDerivOp_apply_eq_fderiv dφ _ z.1).symm

private lemma viscous_slice_integral_eq_zero {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {x₀ : Vec3} {ρ : ℝ} (hball : ball x₀ ρ ⊆ Ω)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3}
    (hw : HasWeakVelGradOn Ω w G) (hdiv : IsDistributionalDivFreeOn Ω w)
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ x, G x i j *
        ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x = 0 := by
  have hF := (hasWeakVelGradOn_iff_hasWeakFDerivOn hΩ).mp hw
  let Δφ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
    LineDeriv.laplacianCLM ℝ Vec3 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) φ
  have hstep : ∀ i j : Fin 3,
      (∫ x, G x i j *
          ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x) =
        -∫ x, ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)}
          (∂_{(single i (1 : ℝ) : Vec3)} φ)) x * w x i := by
    intro i j
    let ψ_ij : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
      ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ)
    have hld := (hF i).hasWeakLineDerivOn (single j (1 : ℝ))
    have hibp := (TauCeti.hasWeakLineDerivOn_iff hld.locallyIntegrableOn
      hld.locallyIntegrableOn_deriv).mp hld (ψ_ij : Vec3 → ℝ) ψ_ij.contDiff
      ψ_ij.hasCompactSupport (ψ_ij.tsupport_subset.trans hball)
    have hinner : ∀ x, innerSL ℝ (WithLp.toLp 2 (G x i)) (single j (1 : ℝ)) = G x i j := by
      intro x; rw [innerSL_apply_apply, PiLp.inner_apply]; simp
    have hld_eq : ∀ x, lineDeriv ℝ (ψ_ij : Vec3 → ℝ) x (single j (1 : ℝ)) =
        ∂_{(single j (1 : ℝ) : Vec3)} ψ_ij x := fun x ↦
      (TestFunction.lineDerivOp_apply ψ_ij (single j (1 : ℝ)) x).symm
    simp_rw [smul_eq_mul, hinner, hld_eq] at hibp
    have hcomm : (∫ x, G x i j * ψ_ij x) = ∫ x, ψ_ij x * G x i j :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    change (∫ x, G x i j * ψ_ij x) = -∫ x, ∂_{(single j (1 : ℝ) : Vec3)} ψ_ij x * w x i
    rw [hcomm]
    linarith
  have hsum_j : ∀ i : Fin 3,
      (∑ j : Fin 3, ∫ x, G x i j *
          ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x) =
        -∫ x, ∂_{(single i (1 : ℝ) : Vec3)} Δφ x * w x i := by
    intro i
    simp_rw [hstep i, Finset.sum_neg_distrib]
    congr 1
    have hint_j : ∀ j : Fin 3, Integrable
        (fun x ↦ ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)}
          (∂_{(single i (1 : ℝ) : Vec3)} φ)) x * w x i) volume := by
      intro j
      let ψ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
        ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)}
          (∂_{(single i (1 : ℝ) : Vec3)} φ))
      let g : 𝓓(⟨Ω, hΩ⟩, ℝ) :=
        ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hball⟩
      change Integrable (fun x ↦ g x • w x i) volume
      exact g.integrable_smul (hF i).locallyIntegrableOn
    rw [← integral_finsetSum _ fun j _ ↦ hint_j j]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    have hlap := LineDeriv.laplacianCLM_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)
      (∂_{(single i (1 : ℝ) : Vec3)} φ)
    have hcomm := TestFunction.lineDerivOp_laplacianCLM φ (single i (1 : ℝ))
    have hpt := congr_arg (fun ψ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) ↦ ψ x)
      (hlap.symm.trans hcomm.symm)
    simpa only [testFun_sum_apply, EuclideanSpace.basisFun_apply] using hpt
  simp_rw [hsum_j, Finset.sum_neg_distrib]
  have hint_i : ∀ i : Fin 3, Integrable
      (fun x ↦ ∂_{(single i (1 : ℝ) : Vec3)} Δφ x * w x i) volume := by
    intro i
    let ψ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
      ∂_{(single i (1 : ℝ) : Vec3)} Δφ
    let g : 𝓓(⟨Ω, hΩ⟩, ℝ) :=
      ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hball⟩
    change Integrable (fun x ↦ g x • w x i) volume
    exact g.integrable_smul (hF i).locallyIntegrableOn
  rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
  have hinner_eq : ∀ x,
      (∑ i : Fin 3, ∂_{(single i (1 : ℝ) : Vec3)} Δφ x * w x i) =
        ⟪w x, ∇ (Δφ : Vec3 → ℝ) x⟫ := by
    intro x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradient_testFun_apply, RCLike.inner_apply, conj_trivial]
  have hdiv_zero := hdiv.2 Δφ Δφ.contDiff Δφ.hasCompactSupport (Δφ.tsupport_subset.trans hball)
  have hdiv_eq : (∫ x in Ω, ⟪w x, ∇ (Δφ : Vec3 → ℝ) x⟫) =
      ∫ x, ⟪w x, ∇ (Δφ : Vec3 → ℝ) x⟫ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : ∇ (Δφ : Vec3 → ℝ) x = 0 :=
        TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hball (Δφ.tsupport_subset hm))
      rw [h0, inner_zero_right]
  rw [hdiv_eq] at hdiv_zero
  rw [integral_congr_ae (Eventually.of_forall hinner_eq), hdiv_zero, neg_zero]

/-! ### Slicewise pressure Poisson equation for a single spatial test function -/

private lemma ae_zero_of_forall_testFun_integral_eq_zero {t₁ t₂ : ℝ} {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Ioo t₁ t₂) volume)
    (H : ∀ η : 𝓓(⟨Ioo t₁ t₂, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo t₁ t₂, η t * g t = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), g t = 0 := by
  let U : Opens ℝ := ⟨Ioo t₁ t₂, isOpen_Ioo⟩
  have hnonneg : ∀ f : ℝ → ℝ, LocallyIntegrableOn f (Ioo t₁ t₂) volume →
      (∀ η : 𝓓(U, ℝ), ∫ t in Ioo t₁ t₂, η t * f t = 0) →
      ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), 0 ≤ f t := by
    intro f hf Hf
    have hloc : LocallyIntegrable (fun t : U ↦ f t.1) (Measure.comap Subtype.val volume) :=
      (locallyIntegrable_comap measurableSet_Ioo).mpr hf
    have hpos := TauCeti.ae_nonneg_of_forall_integral_mul_nonneg (Ω := U) hloc fun η _ ↦ by
      have hsub := integral_subtype_comap (μ := volume) (s := Ioo t₁ t₂)
        measurableSet_Ioo (fun t ↦ η t * f t)
      change 0 ≤ ∫ (t : ↑(Ioo t₁ t₂)), η t * f t ∂Measure.comap Subtype.val volume
      rw [hsub, Hf η]
    rwa [ae_restrict_iff_subtype measurableSet_Ioo]
  have h1 := hnonneg g hg H
  have h2 := hnonneg (fun t ↦ -g t) hg.neg fun η ↦ by
    have hmul : (fun t ↦ η t * -g t) = fun t ↦ -(η t * g t) := funext fun _ ↦ mul_neg _ _
    rw [hmul, integral_neg, H η, neg_zero]
  filter_upwards [h1, h2] with t hge hle
  linarith

private lemma integrableOn_norm_sq_of_suitable {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (Ω ×ˢ Ioo t₁ t₂) volume := by
  obtain ⟨_, _, hu_m, _, _, _, _, _, E₀, _, _, hslice, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hprod := volume_restrict_prod_Ioo Ω t₁ t₂
  have hu2_m : AEStronglyMeasurable (fun z ↦ ‖u z‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂))) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable (hprod ▸ hu_m)
  have : IsFiniteMeasure (volume.restrict (Ioo t₁ t₂)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  rw [IntegrableOn, hprod, integrable_prod_iff' hu2_m]
  refine ⟨hslice.mono fun t ht ↦ ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq_norm ht.1.aestronglyMeasurable).mp ht.1
  · refine (integrable_const E₀).mono' hu2_m.norm.prod_swap.integral_prod_right'
      (hslice.mono fun t ht ↦ ?_)
    have hnn : 0 ≤ ∫ x in Ω, ‖u (x, t)‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)),
      Real.norm_of_nonneg hnn]
    exact ht.2.1

private lemma integrableOn_pi_ball_prod_of_suitable {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π)
    {x₀ : Vec3} {ρ : ℝ} (hball : ball x₀ ρ ⊆ Ω) :
    IntegrableOn π (ball x₀ ρ ×ˢ Ioo t₁ t₂) volume := by
  obtain ⟨_, _, _, hπ_m, hπ_int, _, _, _, _⟩ := isSuitableWeakSolutionOn_iff.mp hsw
  have hsub : ball x₀ ρ ×ˢ Ioo t₁ t₂ ⊆ Ω ×ˢ Ioo t₁ t₂ :=
    prod_mono hball Subset.rfl
  have hfin : volume (ball x₀ ρ ×ˢ Ioo t₁ t₂) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioo_lt_top
  refine ((integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).add (hπ_int.mono_set hsub)).mono'
    (hπ_m.mono_measure (Measure.restrict_mono hsub le_rfl)) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_one_add_rpow_three_halves (abs_nonneg _)

private lemma ae_slice_pressure_poisson_single {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π)
    {x₀ : Vec3} {ρ : ℝ} (hball : ball x₀ ρ ⊆ Ω)
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) :
    ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (u (x, t) i * u (x, t) j) = 0 := by
  obtain ⟨hΩ, _, hu_m, _, _, _, _, hdiv, _, H, _, hslice, hH_m, hH_int, hmom, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hprod := volume_restrict_prod_Ioo Ω t₁ t₂
  have hu2_int : IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (Ω ×ˢ Ioo t₁ t₂) volume :=
    integrableOn_norm_sq_of_suitable hsw
  have hπ_ball : IntegrableOn π (ball x₀ ρ ×ˢ Ioo t₁ t₂) volume :=
    integrableOn_pi_ball_prod_of_suitable hsw hball
  have hsubB : ball x₀ ρ ×ˢ Ioo t₁ t₂ ⊆ Ω ×ˢ Ioo t₁ t₂ :=
    prod_mono hball Subset.rfl
  have hfinB : volume (ball x₀ ρ ×ˢ Ioo t₁ t₂) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioo_lt_top
  have hu_ball : IntegrableOn (fun z ↦ ‖u z‖)
      (ball x₀ ρ ×ˢ Ioo t₁ t₂) volume := by
    have hdom := (integrableOn_const (C := (1 : ℝ)) (hs := hfinB.ne)).add (hu2_int.mono_set hsubB)
    refine hdom.mono' (hu_m.mono_measure (Measure.restrict_mono hsubB le_rfl)).norm
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact abs_le_one_add_sq ‖u z‖
  have hH_entry : ∀ i j : Fin 3, IntegrableOn (fun z ↦ H z i j)
      (ball x₀ ρ ×ˢ Ioo t₁ t₂) volume := fun i j ↦ by
    have hm_ij : AEStronglyMeasurable (fun z ↦ H z i j)
        (volume.restrict (ball x₀ ρ ×ˢ Ioo t₁ t₂)) :=
      ((continuous_apply j).comp
        (continuous_apply i : Continuous fun M : VelGrad3 ↦ M i)).comp_aestronglyMeasurable
        (hH_m.mono_measure (Measure.restrict_mono hsubB le_rfl))
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := hfinB.ne)).add
      (hH_int.mono_set hsubB)).mono' hm_ij (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_velGrad_entry_le_one_add_normSq (H z) i j
  have hu_prod : ∀ i j : Fin 3,
      IntegrableOn (fun z ↦ u z i * u z j)
        (ball x₀ ρ ×ˢ Ioo t₁ t₂) volume := fun i j ↦ by
    have hm_ij : AEStronglyMeasurable (fun z ↦ u z i * u z j)
        (volume.restrict (ball x₀ ρ ×ˢ Ioo t₁ t₂)) := by
      have hm := hu_m.mono_measure (Measure.restrict_mono hsubB le_rfl)
      exact ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm).mul
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm)
    refine (hu2_int.mono_set hsubB).mono' hm_ij (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_coord_mul_coord_le_norm_sq (u z) i j
  let Δφ_tf : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
    LineDeriv.laplacianCLM ℝ Vec3 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) φ
  have hΔφ_coe : ∀ x, Δφ_tf x = Δ (φ : Vec3 → ℝ) x := TestFunction.laplacianCLM_apply φ
  have hπ_slice_eq : ∀ t, (∫ x in Ω, Δ (φ : Vec3 → ℝ) x * π (x, t)) =
      ∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t) := fun t ↦ by
    have hsupp : tsupport (Δ (φ : Vec3 → ℝ)) ⊆ Ω := by
      have heq : Δ (φ : Vec3 → ℝ) = (Δφ_tf : Vec3 → ℝ) := funext fun x ↦ (hΔφ_coe x).symm
      rw [heq]
      exact Δφ_tf.tsupport_subset.trans hball
    exact setIntegral_mul_eq_integral_of_tsupport_subset hsupp
  have hconv_slice_eq : ∀ i j : Fin 3, ∀ t,
      (∫ x in Ω, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
          (u (x, t) i * u (x, t) j)) =
        ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
          (u (x, t) i * u (x, t) j) := fun i j t ↦
    setIntegral_mul_eq_integral_of_tsupport_subset
      ((∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)).tsupport_subset.trans
        hball)
  have hπ_int_prod : Integrable (fun z ↦ Δ (φ : Vec3 → ℝ) z.1 * π z)
      ((volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂))) := by
    rw [← hprod]
    obtain ⟨C, hC, hC_le⟩ := exists_nonneg_bound_of_hasCompactSupport
      Δφ_tf.continuous Δφ_tf.hasCompactSupport
    exact integrable_mul_spatialSupport_of_integrableOn hΩ hπ_ball
      ((Δφ_tf.continuous.comp continuous_fst).congr fun z ↦ hΔφ_coe z.1)
      (fun z hx ↦ by
        rw [← hΔφ_coe z.1]
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Δφ_tf.tsupport_subset hm))
      ⟨C, hC, fun z ↦ by simpa [hΔφ_coe] using hC_le z.1⟩
  have hconv_int_prod : ∀ i j : Fin 3,
      Integrable (fun z ↦
          ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) z.1 *
            (u z i * u z j))
        ((volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂))) := fun i j ↦ by
    rw [← hprod]
    let dφ := ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)
    obtain ⟨C, hC, hC_le⟩ := exists_nonneg_bound_of_hasCompactSupport
      dφ.continuous dφ.hasCompactSupport
    exact integrable_mul_spatialSupport_of_integrableOn hΩ (hu_prod i j)
      (dφ.continuous.comp continuous_fst)
      (fun z hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx (dφ.tsupport_subset hm))
      ⟨C, hC, fun z ↦ hC_le z.1⟩
  let g : ℝ → ℝ := fun t ↦ (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
    ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
        (u (x, t) i * u (x, t) j)
  have hg_int : Integrable g (volume.restrict (Ioo t₁ t₂)) :=
    (hπ_int_prod.integral_prod_right.congr (Eventually.of_forall hπ_slice_eq)).add
      (integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦
          (hconv_int_prod i j).integral_prod_right.congr
            (Eventually.of_forall (hconv_slice_eq i j)))
  refine ae_zero_of_forall_testFun_integral_eq_zero
    (IntegrableOn.locallyIntegrableOn hg_int) fun η ↦ ?_
  obtain ⟨hψ_cd, hψ_cs, hψ_sub⟩ := prodGradTest_admissible hball η φ
  have hmom_eq := (hmom (prodGradTest η φ) hψ_cd hψ_cs hψ_sub).2
  obtain ⟨Cη, hCη, hη_le⟩ := exists_nonneg_bound_of_hasCompactSupport
    η.continuous η.hasCompactSupport
  have hη'_cont : Continuous (deriv (η : ℝ → ℝ)) := η.contDiff.continuous_deriv (by simp)
  have hη'_cs : HasCompactSupport (deriv (η : ℝ → ℝ)) := η.hasCompactSupport.deriv
  obtain ⟨Cη', hCη', hη'_le⟩ := exists_nonneg_bound_of_hasCompactSupport hη'_cont hη'_cs
  obtain ⟨Cgrad, hCgrad, hgrad_le⟩ := exists_nonneg_bound_of_hasCompactSupport
    (contDiff_gradient_testFun φ).continuous (hasCompactSupport_gradient_testFun φ)
  have hT1_eq : ∀ z, -⟪u z, timeDerivSpacetime (prodGradTest η φ) z⟫ =
      -(deriv (η : ℝ → ℝ) z.2 * ⟪u z, ∇ (φ : Vec3 → ℝ) z.1⟫) := fun z ↦ by
    rw [prodGradTest_timeDeriv, inner_smul_right]
  have hT1_prod : Integrable (fun z ↦ -⟪u z, timeDerivSpacetime (prodGradTest η φ) z⟫)
      ((volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂))) := by
    rw [← hprod]
    have hm1 : AEStronglyMeasurable
        (fun z ↦ -⟪u z, timeDerivSpacetime (prodGradTest η φ) z⟫)
        (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) := by
      have hm_eq : AEStronglyMeasurable
          (fun z ↦ -(deriv (η : ℝ → ℝ) z.2 * ⟪u z, ∇ (φ : Vec3 → ℝ) z.1⟫))
          (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) :=
        ((hη'_cont.comp continuous_snd).aestronglyMeasurable.mul
          (hu_m.inner ((contDiff_gradient_testFun φ).continuous.comp
            continuous_fst).aestronglyMeasurable)).neg
      exact hm_eq.congr (Eventually.of_forall fun z ↦ (hT1_eq z).symm)
    have hind : Integrable
        ((ball x₀ ρ ×ˢ Ioo t₁ t₂).indicator
          (fun z ↦ (Cη' * Cgrad) * ‖u z‖))
        (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) :=
      (IntegrableOn.integrable_indicator (hu_ball.const_mul (Cη' * Cgrad))
        (measurableSet_ball.prod measurableSet_Ioo)).integrableOn
    refine hind.mono' hm1 ((ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioo)).mono
      fun z hz ↦ ?_)
    rw [hT1_eq z]
    by_cases hx : z.1 ∈ ball x₀ ρ
    · have hzQ : z ∈ ball x₀ ρ ×ˢ Ioo t₁ t₂ := ⟨hx, hz.2⟩
      rw [indicator_of_mem hzQ, norm_neg, Real.norm_eq_abs, abs_mul]
      have hη'z : |deriv (η : ℝ → ℝ) z.2| ≤ Cη' := by
        simpa [Real.norm_eq_abs] using hη'_le z.2
      have hcs : |⟪u z, ∇ (φ : Vec3 → ℝ) z.1⟫| ≤ ‖u z‖ * Cgrad :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hgrad_le z.1) (norm_nonneg _))
      calc |deriv (η : ℝ → ℝ) z.2| * |⟪u z, ∇ (φ : Vec3 → ℝ) z.1⟫|
          ≤ Cη' * (‖u z‖ * Cgrad) := mul_le_mul hη'z hcs (abs_nonneg _) hCη'
        _ = (Cη' * Cgrad) * ‖u z‖ := by ring
    · have h0 : ∇ (φ : Vec3 → ℝ) z.1 = 0 :=
        TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
      have hzQ : z ∉ ball x₀ ρ ×ˢ Ioo t₁ t₂ := fun h ↦ hx h.1
      rw [indicator_of_notMem hzQ, h0, inner_zero_right, mul_zero, neg_zero, norm_zero]
  have hT2_ij : ∀ i j : Fin 3,
      Integrable (fun z ↦ H z i j * spatialVelGrad (prodGradTest η φ) z i j)
        ((volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂))) := fun i j ↦ by
    rw [← hprod]
    let dφ := ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ)
    obtain ⟨Cd, hCd, hCd_le⟩ := exists_nonneg_bound_of_hasCompactSupport
      dφ.continuous dφ.hasCompactSupport
    have hint := integrable_mul_spatialSupport_of_integrableOn hΩ (hH_entry i j)
      ((η.continuous.comp continuous_snd).mul (dφ.continuous.comp continuous_fst))
      (fun z hx ↦ by
        simp only [Pi.mul_apply, Function.comp_apply,
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (dφ.tsupport_subset hm)), mul_zero])
      ⟨Cη * Cd, mul_nonneg hCη hCd, fun z ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
        exact mul_le_mul (hη_le z.2) (hCd_le z.1) (norm_nonneg _) hCη⟩
    refine hint.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [prodGradTest_spatialVelGrad, mul_comm]
  have hT2_prod : Integrable
      (fun z ↦ velGradPairing (H z) (spatialVelGrad (prodGradTest η φ) z))
      ((volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂))) := by
    simp_rw [velGradPairing_apply]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hT2_ij i j
  have hT3_ij : ∀ i j : Fin 3,
      Integrable (fun z ↦ u z i * u z j * spatialVelGrad (prodGradTest η φ) z i j)
        ((volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂))) := fun i j ↦ by
    rw [← hprod]
    let dφ := ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ)
    obtain ⟨Cd, hCd, hCd_le⟩ := exists_nonneg_bound_of_hasCompactSupport
      dφ.continuous dφ.hasCompactSupport
    have hint := integrable_mul_spatialSupport_of_integrableOn hΩ (hu_prod i j)
      ((η.continuous.comp continuous_snd).mul (dφ.continuous.comp continuous_fst))
      (fun z hx ↦ by
        simp only [Pi.mul_apply, Function.comp_apply,
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (dφ.tsupport_subset hm)), mul_zero])
      ⟨Cη * Cd, mul_nonneg hCη hCd, fun z ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
        exact mul_le_mul (hη_le z.2) (hCd_le z.1) (norm_nonneg _) hCη⟩
    refine hint.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [prodGradTest_spatialVelGrad, mul_comm]
  have hT3_prod : Integrable
      (fun z ↦ convPairing (u z) (spatialVelGrad (prodGradTest η φ) z))
      ((volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂))) := by
    simp_rw [convPairing_apply]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hT3_ij i j
  have hT4_prod : Integrable
      (fun z ↦ π z * spatialDiv (fun x ↦ prodGradTest η φ (x, z.2)) z.1)
      ((volume.restrict Ω).prod (volume.restrict (Ioo t₁ t₂))) := by
    rw [← hprod]
    obtain ⟨CΔ, hCΔ, hCΔ_le⟩ := exists_nonneg_bound_of_hasCompactSupport
      Δφ_tf.continuous Δφ_tf.hasCompactSupport
    have hint := integrable_mul_spatialSupport_of_integrableOn hΩ hπ_ball
      ((η.continuous.comp continuous_snd).mul
        ((Δφ_tf.continuous.comp continuous_fst).congr fun z ↦ hΔφ_coe z.1))
      (fun z hx ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, ← hΔφ_coe z.1,
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (Δφ_tf.tsupport_subset hm)), mul_zero])
      ⟨Cη * CΔ, mul_nonneg hCη hCΔ, fun z ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
        exact mul_le_mul (hη_le z.2) (by simpa [hΔφ_coe] using hCΔ_le z.1)
          (norm_nonneg _) hCη⟩
    refine hint.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [prodGradTest_spatialDiv, mul_comm]
  have hT1_zero : ∫ z in Ω ×ˢ Ioo t₁ t₂,
      -⟪u z, timeDerivSpacetime (prodGradTest η φ) z⟫ = 0 := by
    rw [hprod, integral_prod_symm _ hT1_prod]
    refine integral_eq_zero_of_ae (hdiv.mono fun t ht ↦ ?_)
    simp_rw [hT1_eq, integral_neg, integral_const_mul]
    have hdiv0 := ht.2 φ φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hball)
    rw [hdiv0, mul_zero, neg_zero, Pi.zero_apply]
  have hT2_zero : ∫ z in Ω ×ˢ Ioo t₁ t₂,
      velGradPairing (H z) (spatialVelGrad (prodGradTest η φ) z) = 0 := by
    rw [hprod, integral_prod_symm _ hT2_prod]
    have hall : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), ∀ i j : Fin 3,
        Integrable (fun x ↦ H (x, t) i j *
          spatialVelGrad (prodGradTest η φ) (x, t) i j) (volume.restrict Ω) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
        ae_integrable_slice_of_integrable_prod (hT2_ij i j)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hslice, hdiv, hall] with t hst hdt hint_t
    simp_rw [velGradPairing_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_t i j]
    have hpull : ∀ i : Fin 3,
        (∫ x in Ω, ∑ j : Fin 3, H (x, t) i j * spatialVelGrad (prodGradTest η φ) (x, t) i j) =
          η t * ∑ j : Fin 3, ∫ x, H (x, t) i j *
            ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x := by
      intro i
      rw [integral_finsetSum _ fun j _ ↦ hint_t i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hset : (∫ x in Ω, H (x, t) i j *
            ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x) =
          ∫ x, H (x, t) i j *
            ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          let dφ := ∂_{(single j (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ)
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hball (dφ.tsupport_subset hm)),
            mul_zero]
      rw [← hset, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [prodGradTest_spatialVelGrad]
      ring
    simp_rw [hpull, ← Finset.mul_sum]
    rw [viscous_slice_integral_eq_zero hΩ hball hst.2.2 hdt φ, mul_zero, Pi.zero_apply]
  have hsplit : (∫ z in Ω ×ˢ Ioo t₁ t₂,
      (-⟪u z, timeDerivSpacetime (prodGradTest η φ) z⟫ +
        velGradPairing (H z) (spatialVelGrad (prodGradTest η φ) z) -
        convPairing (u z) (spatialVelGrad (prodGradTest η φ) z) -
        π z * spatialDiv (fun x ↦ prodGradTest η φ (x, z.2)) z.1)) =
      (∫ z in Ω ×ˢ Ioo t₁ t₂,
        -⟪u z, timeDerivSpacetime (prodGradTest η φ) z⟫) +
        (∫ z in Ω ×ˢ Ioo t₁ t₂,
          velGradPairing (H z) (spatialVelGrad (prodGradTest η φ) z)) -
        (∫ z in Ω ×ˢ Ioo t₁ t₂,
          convPairing (u z) (spatialVelGrad (prodGradTest η φ) z)) -
        (∫ z in Ω ×ˢ Ioo t₁ t₂,
          π z * spatialDiv (fun x ↦ prodGradTest η φ (x, z.2)) z.1) := by
    have h1 : IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime (prodGradTest η φ) z⟫)
        (Ω ×ˢ Ioo t₁ t₂) volume := by rwa [IntegrableOn, hprod]
    have h2 : IntegrableOn (fun z ↦ velGradPairing (H z) (spatialVelGrad (prodGradTest η φ) z))
        (Ω ×ˢ Ioo t₁ t₂) volume := by rwa [IntegrableOn, hprod]
    have h3 : IntegrableOn (fun z ↦ convPairing (u z) (spatialVelGrad (prodGradTest η φ) z))
        (Ω ×ˢ Ioo t₁ t₂) volume := by rwa [IntegrableOn, hprod]
    have h4 : IntegrableOn
        (fun z ↦ π z * spatialDiv (fun x ↦ prodGradTest η φ (x, z.2)) z.1)
        (Ω ×ˢ Ioo t₁ t₂) volume := by rwa [IntegrableOn, hprod]
    have h12 : IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime (prodGradTest η φ) z⟫ +
        velGradPairing (H z) (spatialVelGrad (prodGradTest η φ) z))
        (Ω ×ˢ Ioo t₁ t₂) volume := h1.add h2
    have h123 : IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime (prodGradTest η φ) z⟫ +
        velGradPairing (H z) (spatialVelGrad (prodGradTest η φ) z) -
        convPairing (u z) (spatialVelGrad (prodGradTest η φ) z))
        (Ω ×ˢ Ioo t₁ t₂) volume := h12.sub h3
    rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2]
  have hT4_slice : ∀ t,
      (∫ x in Ω, π (x, t) * spatialDiv (fun y ↦ prodGradTest η φ (y, t)) x) =
        η t * ∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t) := fun t ↦ by
    rw [← hπ_slice_eq t, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [prodGradTest_spatialDiv η φ (x, t)]
    ring
  have hT3_slice : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      (∫ x in Ω, convPairing (u (x, t)) (spatialVelGrad (prodGradTest η φ) (x, t))) =
        η t * ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (u (x, t) i * u (x, t) j) := by
    have hall3 : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), ∀ i j : Fin 3,
        Integrable (fun x ↦ u (x, t) i * u (x, t) j *
          spatialVelGrad (prodGradTest η φ) (x, t) i j) (volume.restrict Ω) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
        ae_integrable_slice_of_integrable_prod (hT3_ij i j)
    refine hall3.mono fun t ht ↦ ?_
    simp_rw [convPairing_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ht i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ ht i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hconv_slice_eq i j t, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [prodGradTest_spatialVelGrad, TestFunction.lineDerivOp_comm φ]
    ring
  have hT4_eq : (∫ z in Ω ×ˢ Ioo t₁ t₂,
      π z * spatialDiv (fun x ↦ prodGradTest η φ (x, z.2)) z.1) =
      ∫ t in Ioo t₁ t₂, η t * ∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t) := by
    rw [hprod, integral_prod_symm _ hT4_prod]
    exact integral_congr_ae (Eventually.of_forall hT4_slice)
  have hT3_eq : (∫ z in Ω ×ˢ Ioo t₁ t₂,
      convPairing (u z) (spatialVelGrad (prodGradTest η φ) z)) =
      ∫ t in Ioo t₁ t₂, η t * ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
          (u (x, t) i * u (x, t) j) := by
    rw [hprod, integral_prod_symm _ hT3_prod]
    exact integral_congr_ae hT3_slice
  have hT4_t : Integrable (fun t ↦ η t * ∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t))
      (volume.restrict (Ioo t₁ t₂)) :=
    hT4_prod.integral_prod_right.congr (Eventually.of_forall hT4_slice)
  have hT3_t : Integrable (fun t ↦ η t * ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
        (u (x, t) i * u (x, t) j)) (volume.restrict (Ioo t₁ t₂)) :=
    hT3_prod.integral_prod_right.congr hT3_slice
  have hmul_eq : (fun t ↦ η t * g t) = fun t ↦
      (η t * ∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
        (η t * ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (u (x, t) i * u (x, t) j)) := funext fun t ↦ mul_add _ _ _
  rw [hmul_eq, integral_add hT4_t hT3_t, ← hT4_eq, ← hT3_eq]
  linarith [hmom_eq, hsplit, hT1_zero, hT2_zero]

/-! ### Countable Fourier-series upgrade on concentric balls -/

private def evalVec3CLM (v : Vec3) : (Vec3 →L[ℝ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ L v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖v‖ (fun L ↦ by simpa [mul_comm] using L.le_opNorm v)

private def dirDerivSupportedCLM (K : Compacts Vec3) (v : Vec3) :
    𝓓_{K}(Vec3, ℂ) →L[ℂ] 𝓓_{K}(Vec3, ℂ) :=
  (ContDiffMapSupportedIn.postcompCLM (evalVec3CLM v)).comp
    (ContDiffMapSupportedIn.fderivCLM ℂ ⊤ ⊤)

private lemma dirDerivSupportedCLM_apply (K : Compacts Vec3) (v : Vec3)
    (ψ : 𝓓_{K}(Vec3, ℂ)) (x : Vec3) :
    dirDerivSupportedCLM K v ψ x = fderiv ℝ (ψ : Vec3 → ℂ) x v := by
  simp only [dirDerivSupportedCLM, ContinuousLinearMap.comp_apply,
    ContDiffMapSupportedIn.postcompCLM_apply, Function.comp_apply,
    ContDiffMapSupportedIn.fderivCLM_apply_of_le ℂ ψ (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)]
  rfl

private def clmPartTestFun {x₀ : Vec3} {ρ : ℝ} {K : Compacts Vec3} (L : ℂ →L[ℝ] ℝ)
    (hK : (K : Set Vec3) ⊆ ball x₀ ρ) (ψ : 𝓓_{K}(Vec3, ℂ)) :
    𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
  ⟨fun x ↦ L (ψ x),
    L.contDiff.comp ψ.contDiff,
    ψ.hasCompactSupport.comp_left L.map_zero,
    (tsupport_comp_subset L.map_zero (ψ : Vec3 → ℂ)).trans (ψ.tsupport_subset.trans hK)⟩

private lemma lineDerivOp_clmPartTestFun {x₀ : Vec3} {ρ : ℝ} {K : Compacts Vec3} (L : ℂ →L[ℝ] ℝ)
    (hK : (K : Set Vec3) ⊆ ball x₀ ρ) (ψ : 𝓓_{K}(Vec3, ℂ)) (v : Vec3) (x : Vec3) :
    ∂_{v} (clmPartTestFun L hK ψ) x = L (dirDerivSupportedCLM K v ψ x) := by
  have hd : HasFDerivAt (fun y ↦ L (ψ y)) (L.comp (fderiv ℝ (ψ : Vec3 → ℂ) x)) x :=
    L.hasFDerivAt.comp x (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, dirDerivSupportedCLM_apply]
  exact congr_arg (fun f : Vec3 →L[ℝ] ℝ ↦ f v) hd.fderiv

private lemma lineDerivOp_lineDerivOp_clmPartTestFun {x₀ : Vec3} {ρ : ℝ} {K : Compacts Vec3}
    (L : ℂ →L[ℝ] ℝ) (hK : (K : Set Vec3) ⊆ ball x₀ ρ) (ψ : 𝓓_{K}(Vec3, ℂ))
    (v u : Vec3) (x : Vec3) :
    ∂_{v} (∂_{u} (clmPartTestFun L hK ψ)) x =
      L (dirDerivSupportedCLM K v (dirDerivSupportedCLM K u ψ) x) := by
  let du : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) := ∂_{u} (clmPartTestFun L hK ψ)
  have hfun : (du : Vec3 → ℝ) = fun y ↦ L (dirDerivSupportedCLM K u ψ y) :=
    funext fun y ↦ lineDerivOp_clmPartTestFun L hK ψ u y
  have hd : HasFDerivAt (fun y ↦ L (dirDerivSupportedCLM K u ψ y))
      (L.comp (fderiv ℝ (dirDerivSupportedCLM K u ψ : Vec3 → ℂ) x)) x :=
    L.hasFDerivAt.comp x
      ((dirDerivSupportedCLM K u ψ).contDiff.differentiable (by simp) x).hasFDerivAt
  change ∂_{v} du x = L (dirDerivSupportedCLM K v (dirDerivSupportedCLM K u ψ) x)
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, hfun, dirDerivSupportedCLM_apply]
  exact congr_arg (fun f : Vec3 →L[ℝ] ℝ ↦ f v) hd.fderiv

private def complexPoissonCLM (K : Compacts Vec3) (w : Vec3 → Vec3) (p : Vec3 → ℝ) :
    𝓓_{K}(Vec3, ℂ) →L[ℂ] ℂ :=
  (∑ i : Fin 3,
    (ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume
      (fun x ↦ (p x : ℂ))).comp
      ((dirDerivSupportedCLM K (single i (1 : ℝ))).comp
        (dirDerivSupportedCLM K (single i (1 : ℝ))))) +
  ∑ i : Fin 3, ∑ j : Fin 3,
    (ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume
      (fun x ↦ ((w x i * w x j : ℝ) : ℂ))).comp
      ((dirDerivSupportedCLM K (single i (1 : ℝ))).comp
        (dirDerivSupportedCLM K (single j (1 : ℝ))))

private lemma clm_complexPoissonCLM_eq {x₀ : Vec3} {ρ : ℝ} {K : Compacts Vec3} (L : ℂ →L[ℝ] ℝ)
    (hK : (K : Set Vec3) ⊆ ball x₀ ρ) {w : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hp : IntegrableOn p K volume)
    (hw : ∀ i j : Fin 3, IntegrableOn (fun x ↦ w x i * w x j) K volume)
    (ψ : 𝓓_{K}(Vec3, ℂ)) :
    L (complexPoissonCLM K w p ψ) =
      (∫ x, Δ (clmPartTestFun L hK ψ : Vec3 → ℝ) x * p x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)}
            (clmPartTestFun L hK ψ)) x * (w x i * w x j) := by
  have hpC : IntegrableOn (fun x ↦ (p x : ℂ)) K volume :=
    Complex.ofRealCLM.integrable_comp hp
  have hterm : ∀ {f : Vec3 → ℝ} (hf : IntegrableOn f K volume) (η : 𝓓_{K}(Vec3, ℂ)),
      L (ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume
          (fun x ↦ (f x : ℂ)) η) =
        ∫ x, L (η x) * f x := fun {f} hf η ↦ by
    have hfC : IntegrableOn (fun x ↦ (f x : ℂ)) K volume := Complex.ofRealCLM.integrable_comp hf
    rw [ContDiffMapSupportedIn.integralAgainstBilinCLM_eq_integral hfC,
      ← L.integral_comp_comm (η.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hfC)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsmul : (ContinuousLinearMap.mul ℂ ℂ) (η x) (f x : ℂ) = f x • η x := by
      simp [Complex.real_smul, mul_comm]
    rw [hsmul, L.map_smul, smul_eq_mul, mul_comm]
  simp only [complexPoissonCLM, add_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.comp_apply, map_add, map_sum]
  congr 1
  · have hlap_int : ∀ i : Fin 3,
        Integrable (fun x ↦ ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)}
          (clmPartTestFun L hK ψ)) x * p x) volume := fun i ↦ by
      have hint := ((dirDerivSupportedCLM K (single i (1 : ℝ))
        (dirDerivSupportedCLM K (single i (1 : ℝ)) ψ)).integrable_bilin
        (ContinuousLinearMap.mul ℂ ℂ) hpC)
      refine (L.integrable_comp hint).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hsmul : (ContinuousLinearMap.mul ℂ ℂ)
          (dirDerivSupportedCLM K (single i (1 : ℝ))
            (dirDerivSupportedCLM K (single i (1 : ℝ)) ψ) x) (p x : ℂ) =
          p x • dirDerivSupportedCLM K (single i (1 : ℝ))
            (dirDerivSupportedCLM K (single i (1 : ℝ)) ψ) x := by
        simp [Complex.real_smul, mul_comm]
      rw [hsmul, L.map_smul, smul_eq_mul, mul_comm, lineDerivOp_lineDerivOp_clmPartTestFun]
    have hcongr : ∀ i : Fin 3,
        L (ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume
          (fun x ↦ (p x : ℂ))
          (dirDerivSupportedCLM K (single i (1 : ℝ))
            (dirDerivSupportedCLM K (single i (1 : ℝ)) ψ))) =
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)}
            (clmPartTestFun L hK ψ)) x * p x := fun i ↦ by
      rw [hterm hp]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [lineDerivOp_lineDerivOp_clmPartTestFun]
    simp_rw [hcongr]
    rw [← integral_finsetSum _ fun i _ ↦ hlap_int i]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [testFun_laplacian_eq_sum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm (hw i j)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [lineDerivOp_lineDerivOp_clmPartTestFun]

private lemma ae_slice_pi_integrableOn_ball {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π)
    {x₀ : Vec3} {ρ : ℝ} (hball : ball x₀ ρ ⊆ Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      IntegrableOn (fun x ↦ π (x, t)) (ball x₀ ρ) volume := by
  have hprod_ball :
      (volume : Measure Spacetime3).restrict (ball x₀ ρ ×ˢ Ioo t₁ t₂) =
        (volume.restrict (ball x₀ ρ)).prod (volume.restrict (Ioo t₁ t₂)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hπ_ball := integrableOn_pi_ball_prod_of_suitable hsw hball
  rw [IntegrableOn, hprod_ball] at hπ_ball
  exact ae_integrable_slice_of_integrable_prod hπ_ball

private lemma ae_slice_vel_prod_integrableOn_ball {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π)
    {x₀ : Vec3} {ρ : ℝ} (hball : ball x₀ ρ ⊆ Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      ∀ i j : Fin 3,
        IntegrableOn (fun x ↦ u (x, t) i * u (x, t) j) (ball x₀ ρ) volume := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hslice, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  filter_upwards [hslice] with t ht i j
  have hu2 : IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2) Ω volume :=
    (memLp_two_iff_integrable_sq_norm ht.1.aestronglyMeasurable).mp ht.1
  have hmi : AEStronglyMeasurable (fun x ↦ u (x, t) i * u (x, t) j)
      (volume.restrict (ball x₀ ρ)) := by
    have hm : AEStronglyMeasurable (fun x ↦ u (x, t)) (volume.restrict (ball x₀ ρ)) :=
      ht.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hball le_rfl)
    exact ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm).mul
      ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm)
  refine (hu2.mono_set hball).mono' hmi (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_coord_mul_coord_le_norm_sq (u (x, t)) i j

private lemma ae_slice_pressure_poisson_on_compact {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π)
    {x₀ : Vec3} {ρ : ℝ} (hball : ball x₀ ρ ⊆ Ω)
    (K₀ K : Compacts Vec3) (hK : (K : Set Vec3) ⊆ ball x₀ ρ)
    (χ : 𝓓_{K}(Vec3, ℂ)) (hχ : EqOn χ 1 K₀)
    (L : Submodule ℤ Vec3) [DiscreteTopology L] [IsZLattice ℝ L]
    (hKL : ∀ x ∈ K, ∀ ℓ : L, x + ℓ ∈ K → ℓ = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      ∀ φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ),
        tsupport (φ : Vec3 → ℝ) ⊆ K₀ →
        (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
              (u (x, t) i * u (x, t) j) = 0 := by
  have hCount : Countable (ZLattice.dual L) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hre : ∀ m : ZLattice.dual L, ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      (∫ x, Δ (clmPartTestFun Complex.reCLM hK (χ.modulate m) : Vec3 → ℝ) x * π (x, t)) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)}
            (clmPartTestFun Complex.reCLM hK (χ.modulate m))) x *
            (u (x, t) i * u (x, t) j) = 0 := fun m ↦
    ae_slice_pressure_poisson_single hsw hball (clmPartTestFun Complex.reCLM hK (χ.modulate m))
  have him : ∀ m : ZLattice.dual L, ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      (∫ x, Δ (clmPartTestFun Complex.imCLM hK (χ.modulate m) : Vec3 → ℝ) x * π (x, t)) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)}
            (clmPartTestFun Complex.imCLM hK (χ.modulate m))) x *
            (u (x, t) i * u (x, t) j) = 0 := fun m ↦
    ae_slice_pressure_poisson_single hsw hball (clmPartTestFun Complex.imCLM hK (χ.modulate m))
  have hπ_slice := ae_slice_pi_integrableOn_ball hsw hball
  have hu_slice := ae_slice_vel_prod_integrableOn_ball hsw hball
  have hall_re := @ae_all_of_countable _ _ _ _ hCount _ hre
  have hall_im := @ae_all_of_countable _ _ _ _ hCount _ him
  filter_upwards [hπ_slice, hu_slice, hall_re, hall_im] with t hπt hut hret himt
  intro φ hφK₀
  have hsuppC : Function.support (fun x ↦ (φ x : ℂ)) ⊆ K := fun x hx ↦ by
    have h1 : x ∈ tsupport (φ : Vec3 → ℝ) := subset_tsupport _ fun h0 ↦ hx (by simp [h0])
    have h2 : x ∈ (K₀ : Set Vec3) := hφK₀ h1
    by_contra hxK
    have hχ0 := χ.zero_on_compl hxK
    have hχ1 := hχ h2
    rw [Pi.zero_apply] at hχ0
    rw [Pi.one_apply] at hχ1
    exact one_ne_zero (hχ1.symm.trans hχ0)
  let φC : 𝓓_{K}(Vec3, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset (Complex.ofRealCLM.contDiff.comp φ.contDiff) hsuppC
  have hχφ : EqOn χ 1 (Function.support (φC : Vec3 → ℂ)) := fun x hx ↦ by
    apply hχ
    apply hφK₀
    apply subset_tsupport
    intro h0
    apply hx
    change (φ x : ℂ) = 0
    simp [h0]
  let P : 𝓓_{K}(Vec3, ℂ) →L[ℂ] ℂ :=
    complexPoissonCLM K (fun x ↦ u (x, t)) (fun x ↦ π (x, t))
  have hT_mod : ∀ m : ZLattice.dual L, P (χ.modulate m) = 0 := fun m ↦ by
    apply Complex.ext
    · rw [Complex.zero_re, ← Complex.reCLM_apply]
      rw [clm_complexPoissonCLM_eq Complex.reCLM hK (hπt.mono_set hK)
        (fun i j ↦ (hut i j).mono_set hK), hret m]
    · rw [Complex.zero_im, ← Complex.imCLM_apply]
      rw [clm_complexPoissonCLM_eq Complex.imCLM hK (hπt.mono_set hK)
        (fun i j ↦ (hut i j).mono_set hK), himt m]
  have hhasSum := ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L φC χ hKL hχφ
  have hmap := hhasSum.map P P.continuous
  let coeff : ZLattice.dual L → ℂ := fun m ↦
    (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (φC : Vec3 → ℂ) m
  have hterms_zero :
      (fun m : ZLattice.dual L ↦ P (coeff m • χ.modulate m)) = 0 := by
    funext m
    rw [map_smul, hT_mod m, smul_zero, Pi.zero_apply]
  change HasSum (fun m : ZLattice.dual L ↦ P (coeff m • χ.modulate m)) _ at hmap
  rw [hterms_zero] at hmap
  have hT_zero : P φC = 0 := hmap.unique hasSum_zero
  have hre_zero := congr_arg Complex.reCLM hT_zero
  rw [map_zero, clm_complexPoissonCLM_eq Complex.reCLM hK (hπt.mono_set hK)
    (fun i j ↦ (hut i j).mono_set hK)] at hre_zero
  have hφ_eq : clmPartTestFun Complex.reCLM hK φC = φ := by
    ext x
    change ((φ x : ℂ)).re = φ x
    exact Complex.ofReal_re (φ x)
  rwa [hφ_eq] at hre_zero

/-- **Slicewise distributional pressure Poisson equation on balls**: for any suitable weak solution
$(u, \pi)$ of the 3D incompressible Navier–Stokes equations on an open space-time cylinder
$\Omega \times (t_1, t_2)$ and any Euclidean ball $B_\rho(x_0) \subseteq \Omega$ with $\rho > 0$,
for almost every $t \in (t_1, t_2)$, the slice pressure $\pi(\cdot, t)$ is locally integrable on
$B_\rho(x_0)$ and satisfies
$\int \Delta \varphi(x)\, \pi(x, t)\, dx + \sum_{i,j} \int \partial_i \partial_j \varphi(x)\,
u_i(x, t) u_j(x, t)\, dx = 0$
simultaneously for all $\varphi \in \mathcal{D}(B_\rho(x_0), \mathbb{R})$. -/
theorem ae_slice_pressure_poisson_ball {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π)
    {x₀ : Vec3} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball x₀ ρ ⊆ Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      LocallyIntegrableOn (fun x ↦ π (x, t)) (ball x₀ ρ) volume ∧
      ∀ φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ),
        (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
              (u (x, t) i * u (x, t) j) = 0 := by
  let r : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * ρ
  let s : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 3)) * ρ
  let K₀ : ℕ → Compacts Vec3 :=
    fun n ↦ ⟨closedBall x₀ (r n), isCompact_closedBall x₀ (r n)⟩
  let K : ℕ → Compacts Vec3 :=
    fun n ↦ ⟨closedBall x₀ (s n), isCompact_closedBall x₀ (s n)⟩
  have hrs : ∀ n, r n < s n := fun n ↦ by
    dsimp only [r, s]
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : (n : ℝ) + 2 < (n : ℝ) + 3 := by linarith
    have hinv : 1 / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
      one_div_lt_one_div_of_lt h1 h2
    exact mul_lt_mul_of_pos_right (by linarith) hρ
  have hsρ : ∀ n, s n < ρ := fun n ↦ by
    dsimp only [s]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    nlinarith
  have hK_sub : ∀ n, (K n : Set Vec3) ⊆ ball x₀ ρ := fun n ↦
    closedBall_subset_ball (hsρ n)
  have hK₀_int : ∀ n, (K₀ n : Set Vec3) ⊆ interior (K n : Set Vec3) := fun n ↦
    (closedBall_subset_ball (hrs n)).trans
      (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall)
  have hstep : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      ∀ φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ),
        tsupport (φ : Vec3 → ℝ) ⊆ K₀ n →
        (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
              (u (x, t) i * u (x, t) j) = 0 := fun n ↦ by
    obtain ⟨χ, hχ⟩ := ContDiffMapSupportedIn.exists_eqOn_one_of_subset_interior (hK₀_int n)
    obtain ⟨L, hD, hZ, hKL⟩ :=
      ZLattice.exists_forall_add_mem_eq_zero_of_isBounded (K n).isCompact.isBounded
    exact @ae_slice_pressure_poisson_on_compact Ω t₁ t₂ u π hsw x₀ ρ hball
      (K₀ n) (K n) (hK_sub n) χ hχ L hD hZ
      (fun x hx ℓ hadd ↦ Subtype.ext (hKL x hx ℓ.1 ℓ.2 hadd))
  filter_upwards [ae_slice_pi_integrableOn_ball hsw hball, ae_all_iff.mpr hstep] with t hπt hall
  refine ⟨hπt.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hcover : tsupport (φ : Vec3 → ℝ) ⊆ ⋃ n : ℕ, ball x₀ (r n) := by
    intro x hx
    have hxρ : dist x x₀ < ρ := mem_ball.mp (φ.tsupport_subset hx)
    have hdiff : 0 < ρ - dist x x₀ := sub_pos.mpr hxρ
    obtain ⟨n, hn⟩ := exists_nat_gt (ρ / (ρ - dist x x₀))
    refine mem_iUnion.mpr ⟨n, mem_ball.mpr ?_⟩
    have hn2 : ρ / (ρ - dist x x₀) < (n : ℝ) + 2 := by linarith
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv : 1 / ((n : ℝ) + 2) < (ρ - dist x x₀) / ρ := by
      rw [div_lt_div_iff₀ hpos2 hρ, one_mul]
      have hmul := (div_lt_iff₀ hdiff).mp hn2
      linarith
    have hrn : dist x x₀ < (1 - 1 / ((n : ℝ) + 2)) * ρ := by
      have hmul := (lt_div_iff₀ hρ).mp hinv
      nlinarith
    exact hrn
  obtain ⟨S, hS⟩ := φ.hasCompactSupport.elim_finite_subcover
    (fun n : ℕ ↦ ball x₀ (r n)) (fun _ ↦ isOpen_ball) hcover
  let N : ℕ := S.sup id
  have hsub : tsupport (φ : Vec3 → ℝ) ⊆ K₀ N := by
    intro x hx
    obtain ⟨n, hnS, hxn⟩ := mem_iUnion₂.mp (hS hx)
    have hnN : n ≤ N := Finset.le_sup (f := id) hnS
    have hr_le : r n ≤ r N := by
      dsimp only [r]
      have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h2 : (n : ℝ) + 2 ≤ (N : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hnN 2
      have hinv : 1 / ((N : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
        one_div_le_one_div_of_le h1 h2
      exact mul_le_mul_of_nonneg_right (by linarith) hρ.le
    exact closedBall_subset_closedBall hr_le (ball_subset_closedBall hxn)
  exact hall N φ hsub

/-! ### Slicewise $L^2$ Riesz–Hessian pressure decomposition -/

private lemma schwartz_ofReal_lineDerivOp {U : Opens Vec3}
    (φ : 𝓓(U, ℝ)) (v : Vec3) (x : Vec3) :
    ∂_{v} ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)) x = (∂_{v} φ x : ℂ) := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hcoe : (φS : Vec3 → ℂ) = fun y ↦ (φ y : ℂ) :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hd : HasFDerivAt (fun y ↦ (φ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (φ : Vec3 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hcoe, hd.fderiv, ContinuousLinearMap.comp_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  rfl

private lemma schwartz_ofReal_lineDerivOp_lineDerivOp {U : Opens Vec3}
    (φ : 𝓓(U, ℝ)) (v u : Vec3) (x : Vec3) :
    ∂_{v} (∂_{u} ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff))) x = (∂_{v} (∂_{u} φ) x : ℂ) := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let dφS : 𝓢(Vec3, ℂ) := ∂_{u} φS
  let duφ : 𝓓(U, ℝ) := ∂_{u} φ
  have hfun : (dφS : Vec3 → ℂ) = fun y ↦ (duφ y : ℂ) :=
    funext fun y ↦ schwartz_ofReal_lineDerivOp φ u y
  have hd : HasFDerivAt (fun y ↦ (duφ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (duφ : Vec3 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (duφ.contDiff.differentiable (by simp) x).hasFDerivAt
  change ∂_{v} dφS x = (∂_{v} duφ x : ℂ)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun, hd.fderiv, ContinuousLinearMap.comp_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  rfl

private lemma schwartz_ofReal_laplacian {U : Opens Vec3}
    (φ : 𝓓(U, ℝ)) (x : Vec3) :
    Δ ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)) x = (Δ (φ : Vec3 → ℝ) x : ℂ) := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hcoe : (φS : Vec3 → ℂ) = fun y ↦ Complex.ofRealCLM (φ y) :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  rw [SchwartzMap.laplacian_apply, hcoe]
  exact ((φ.contDiff.of_le (by simp)).contDiffAt).laplacian_CLM_comp_left
    (l := Complex.ofRealCLM)

private lemma norm_sq_L2_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure Vec3)) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  have h1 : (inner ℂ g g).re = ‖g‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) g
  rw [← h1, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (g x)

/-- **Slicewise $L^2$ Riesz–Hessian pressure decomposition on open sets**: if
$\Omega \subseteq \mathbb{R}^3$ is open, $w \in L^4(\Omega; \mathbb{R}^3)$, and
$p \in L^1_{\mathrm{loc}}(\Omega)$ satisfies the distributional pressure Poisson equation
$\int \Delta\varphi\, p + \sum_{i,j} \int \partial_i\partial_j\varphi\, (w_i w_j) = 0$ for all
$\varphi \in \mathcal{D}(\Omega, \mathbb{R})$, then there exists $\pi_1 \in L^2(\mathbb{R}^3)$ such
that $\int_{\mathbb{R}^3} |\pi_1|^2 \le 81 \int_\Omega \|w\|^4$ and $p - \pi_1$ is weakly harmonic
on $\Omega$. -/
theorem exists_pressure_decomp_on {Ω : Set Vec3} (hΩ : IsOpen Ω) {w : Vec3 → Vec3}
    {p : Vec3 → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict Ω))
    (hw4 : IntegrableOn (fun x ↦ ‖w x‖ ^ 4) Ω volume)
    (hp_loc : LocallyIntegrableOn p Ω volume)
    (hpois : ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      (∫ x, Δ (φ : Vec3 → ℝ) x * p x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (w x i * w x j) = 0) :
    ∃ π₁ : Vec3 → ℝ, MemLp π₁ 2 volume ∧
      (∫ x, |π₁ x| ^ 2) ≤ 81 * ∫ x in Ω, ‖w x‖ ^ 4 ∧
      TauCeti.WeaklyHarmonicOn volume ⟨Ω, hΩ⟩ (fun x ↦ p x - π₁ x) := by
  let f : Fin 3 → Fin 3 → Vec3 → ℂ := fun i j ↦
    Ω.indicator (fun x ↦ ((w x i * w x j : ℝ) : ℂ))
  have hf_lp : ∀ i j : Fin 3, MemLp (f i j) 2 volume := fun i j ↦ by
    have hm : AEStronglyMeasurable (f i j) volume := by
      have hm0 : AEStronglyMeasurable (fun x ↦ ((w x i * w x j : ℝ) : ℂ))
          (volume.restrict Ω) :=
        Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
          (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m).mul
            ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m))
      exact (aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr hm0
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    have hdom : Integrable (Ω.indicator (fun x ↦ ‖w x‖ ^ 4)) volume :=
      hw4.integrable_indicator hΩ.measurableSet
    refine hdom.mono' (hm.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
      have hfx : ‖f i j x‖ = |w x i * w x j| := by
        simp [f, indicator_of_mem hx]
      rw [hfx]
      have hle := abs_coord_mul_coord_le_norm_sq (w x) i j
      calc |w x i * w x j| ^ 2 ≤ (‖w x‖ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = ‖w x‖ ^ 4 := by ring
    · simp [f, indicator_of_notMem hx]
  let F : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure Vec3) :=
    fun i j ↦ (hf_lp i j).toLp (f i j)
  let T : Fin 3 → Fin 3 →
      Lp ℂ 2 (volume : Measure Vec3) →L[ℂ] Lp ℂ 2 (volume : Measure Vec3) := fun i j ↦
    Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ)))
  let p₁Lp : Lp ℂ 2 (volume : Measure Vec3) := -∑ i : Fin 3, ∑ j : Fin 3, T i j (F i j)
  let π₁ : Vec3 → ℝ := fun x ↦ (p₁Lp x).re
  have hπ₁_lp : MemLp π₁ 2 volume := Complex.reCLM.comp_memLp p₁Lp
  have hF_norm : ∀ i j : Fin 3,
      ‖F i j‖ ≤ Real.sqrt (∫ x in Ω, ‖w x‖ ^ 4) := by
    intro i j
    have hsq : ‖F i j‖ ^ 2 ≤ ∫ x in Ω, ‖w x‖ ^ 4 := by
      rw [norm_sq_L2_eq_integral_norm_sq]
      have hcongr : (∫ x, ‖F i j x‖ ^ 2) = ∫ x, ‖f i j x‖ ^ 2 :=
        integral_congr_ae ((hf_lp i j).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hcongr]
      have hdom : Integrable (Ω.indicator (fun x ↦ ‖w x‖ ^ 4)) volume :=
        hw4.integrable_indicator hΩ.measurableSet
      have hle : (∫ x, ‖f i j x‖ ^ 2) ≤
          ∫ x, Ω.indicator (fun x ↦ ‖w x‖ ^ 4) x := by
        refine integral_mono_ae
          ((memLp_two_iff_integrable_sq_norm (hf_lp i j).aestronglyMeasurable).mp (hf_lp i j))
          hdom (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : x ∈ Ω
        · rw [indicator_of_mem hx]
          have hfx : ‖f i j x‖ = |w x i * w x j| := by simp [f, indicator_of_mem hx]
          rw [hfx]
          calc |w x i * w x j| ^ 2 ≤ (‖w x‖ ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_coord_mul_coord_le_norm_sq (w x) i j) 2
            _ = ‖w x‖ ^ 4 := by ring
        · simp [f, indicator_of_notMem hx]
      rwa [integral_indicator hΩ.measurableSet] at hle
    exact Real.le_sqrt_of_sq_le hsq
  have hp₁_norm :
      ‖p₁Lp‖ ≤ 9 * Real.sqrt (∫ x in Ω, ‖w x‖ ^ 4) := by
    have h1 : ‖p₁Lp‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖T i j (F i j)‖ := by
      rw [norm_neg]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    have h2 : ∀ i j : Fin 3,
        ‖T i j (F i j)‖ ≤
          Real.sqrt (∫ x in Ω, ‖w x‖ ^ 4) := fun i j ↦ by
      let m := TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ))
      have hle1 := Lp.norm_fourierMultiplierCLM_apply_le m (F i j)
      have hsym : ‖m‖ ≤ 1 := by
        refine (TauCeti.norm_hessianSymbolLp_le _ _).trans ?_
        simp
      calc ‖T i j (F i j)‖
          ≤ ‖m‖ * ‖F i j‖ := hle1
        _ ≤ 1 * ‖F i j‖ := mul_le_mul_of_nonneg_right hsym (norm_nonneg _)
        _ = ‖F i j‖ := one_mul _
        _ ≤ Real.sqrt (∫ x in Ω, ‖w x‖ ^ 4) := hF_norm i j
    calc ‖p₁Lp‖
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖T i j (F i j)‖ := h1
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
            Real.sqrt (∫ x in Ω, ‖w x‖ ^ 4) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h2 i j
      _ = 9 * Real.sqrt (∫ x in Ω, ‖w x‖ ^ 4) := by
          simp [Finset.sum_const]; ring
  have hπ₁_l2 : (∫ x, |π₁ x| ^ 2) ≤ 81 * ∫ x in Ω, ‖w x‖ ^ 4 := by
    have hle_norm : (∫ x, |π₁ x| ^ 2) ≤ ∫ x, ‖p₁Lp x‖ ^ 2 := by
      refine integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm hπ₁_lp.aestronglyMeasurable).mp hπ₁_lp)
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p₁Lp)).mp (Lp.memLp p₁Lp))
        (Eventually.of_forall fun x ↦ ?_)
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (p₁Lp x)) 2
    rw [← norm_sq_L2_eq_integral_norm_sq p₁Lp] at hle_norm
    have hnn : 0 ≤ ∫ x in Ω, ‖w x‖ ^ 4 :=
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
    calc (∫ x, |π₁ x| ^ 2) ≤ ‖p₁Lp‖ ^ 2 := hle_norm
      _ ≤ (9 * Real.sqrt (∫ x in Ω, ‖w x‖ ^ 4)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hp₁_norm 2
      _ = 81 * ∫ x in Ω, ‖w x‖ ^ 4 := by
          rw [mul_pow, Real.sq_sqrt hnn]; ring
  refine ⟨π₁, hπ₁_lp, hπ₁_l2, TauCeti.weaklyHarmonicOn_iff.mpr ⟨?_, fun φ ↦ ?_⟩⟩
  · exact hp_loc.sub
      ((hπ₁_lp.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω)
  · let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)
    have hΔφ_eq : (∫ x, Δ (φ : Vec3 → ℝ) x * π₁ x) =
        (inner ℂ ((Δ φS).toLp 2) p₁Lp).re := by
      rw [L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ p₁Lp)]
      refine integral_congr_ae (((Δ φS).coeFn_toLp 2 volume).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, schwartz_ofReal_laplacian φ x, Complex.reCLM_apply, RCLike.inner_apply]
      simp [π₁, mul_comm]
    have hpair_ij : ∀ i j : Fin 3,
        (inner ℂ ((Δ φS).toLp 2) (T i j (F i j))).re =
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (w x i * w x j) := fun i j ↦ by
      let dφS := ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φS)
      have hadj : inner ℂ ((Δ φS).toLp 2) (T i j (F i j)) =
          inner ℂ (dφS.toLp 2) (F i j) := by
        rw [← ContinuousLinearMap.adjoint_inner_left (T i j), Lp.adjoint_fourierMultiplierCLM,
          TauCeti.star_hessianSymbolLp,
          ← SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM φS]
      rw [hadj, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ (F i j))]
      refine integral_congr_ae
        (((dφS.coeFn_toLp 2 volume).and (hf_lp i j).coeFn_toLp).mono fun x ⟨h1, h2⟩ ↦ ?_)
      dsimp only
      rw [h1, h2, schwartz_ofReal_lineDerivOp_lineDerivOp φ _ _ x, Complex.reCLM_apply,
        RCLike.inner_apply]
      by_cases hx : x ∈ Ω
      · simp [f, indicator_of_mem hx, mul_comm]
      · let dφ := ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)
        have hd0 : dφ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (dφ.tsupport_subset hm)
        simp [f, indicator_of_notMem hx, dφ, hd0]
    have hπ₁_int_eq : (∫ x, Δ (φ : Vec3 → ℝ) x * π₁ x) =
        -∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (w x i * w x j) := by
      rw [hΔφ_eq]
      simp only [p₁Lp, inner_neg_right, inner_sum, Complex.neg_re, Complex.re_sum, hpair_ij]
    let Δφ_tf : 𝓓(⟨Ω, hΩ⟩, ℝ) :=
      LineDeriv.laplacianCLM ℝ Vec3 𝓓(⟨Ω, hΩ⟩, ℝ) φ
    have hp_int : Integrable (fun x ↦ Δ (φ : Vec3 → ℝ) x * p x) volume := by
      simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
        Δφ_tf.integrable_smul hp_loc
    have hπ₁_int : Integrable (fun x ↦ Δ (φ : Vec3 → ℝ) x * π₁ x) volume := by
      simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
        Δφ_tf.integrable_smul
          ((hπ₁_lp.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω)
    have hsub_eq : (fun x ↦ Δ (φ : Vec3 → ℝ) x • (p x - π₁ x)) =
        fun x ↦ Δ (φ : Vec3 → ℝ) x * p x - Δ (φ : Vec3 → ℝ) x * π₁ x :=
      funext fun x ↦ by rw [smul_eq_mul, mul_sub]
    rw [hsub_eq, integral_sub hp_int hπ₁_int, hπ₁_int_eq]
    linarith [hpois φ]

/-- **Slicewise $L^2$ Riesz–Hessian pressure decomposition on Euclidean balls**: specialization of
`exists_pressure_decomp_on` to an arbitrary open ball $B_\rho(x_0) \subseteq \mathbb{R}^3$. -/
theorem exists_pressure_decomp_ball {x₀ : Vec3} {ρ : ℝ} {w : Vec3 → Vec3}
    {p : Vec3 → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (ball x₀ ρ)))
    (hw4 : IntegrableOn (fun x ↦ ‖w x‖ ^ 4) (ball x₀ ρ) volume)
    (hp_loc : LocallyIntegrableOn p (ball x₀ ρ) volume)
    (hpois : ∀ φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ),
      (∫ x, Δ (φ : Vec3 → ℝ) x * p x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (w x i * w x j) = 0) :
    ∃ π₁ : Vec3 → ℝ, MemLp π₁ 2 volume ∧
      (∫ x, |π₁ x| ^ 2) ≤ 81 * ∫ x in ball x₀ ρ, ‖w x‖ ^ 4 ∧
      TauCeti.WeaklyHarmonicOn volume ⟨ball x₀ ρ, isOpen_ball⟩
        (fun x ↦ p x - π₁ x) :=
  exists_pressure_decomp_on isOpen_ball hw_m hw4 hp_loc hpois

end PaperLib.IncompressibleNavierStokes
end
