/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.PDE.ParabolicRegularity.ConstantCoeffCaccioppoli
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Spacetime Mollification, Weak Drift-Diffusion Regularity, and Poisson Ball Estimates

This module establishes spacetime mollification, classical-to-distributional equivalence, and
quantitative Lipschitz recovery for `L^2` distributional solutions of linear constant-coefficient
parabolic drift-diffusion systems
$$\partial_t U - \Delta_x U - \sum_{\ell=1}^{3} A_\ell (\partial_{e_\ell} U) = 0$$
on spacetime cylinders $B_R(0) \times (a, b) \subset \mathbb{R}^3 \times \mathbb{R}$, together with
classical Poisson interior $C^1$ recovery estimates on three-dimensional balls and a harmonic
boundary-blowup sharpness counterexample. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.PDE.Parabolic.spacetimeBump`: canonical smooth radial bump on $\mathbb{R}^3 \times
  \mathbb{R}$ with inner radius $\varepsilon / 2$ and outer radius $\varepsilon$.
* `PaperLib.PDE.Parabolic.spacetimeMollify`: canonical $L^1$-normalized smooth spacetime
  mollification on $\mathbb{R}^3 \times \mathbb{R}$.

## Main results

* `PaperLib.PDE.Parabolic.rIn_spacetimeBump`, `PaperLib.PDE.Parabolic.rOut_spacetimeBump`,
  `PaperLib.PDE.Parabolic.spacetimeMollify_apply`: radius and pointwise integral evaluation lemmas
  for `spacetimeBump` and `spacetimeMollify`.
* `PaperLib.PDE.Parabolic.classical_constCoeffDrift_implies_weak`: classical smooth solutions solve
  the distributional adjoint drift-diffusion equation.
* `PaperLib.PDE.Parabolic.exists_mollified_and_lipschitz_of_weak_constCoeffDrift`:
  uniform-in-$\varepsilon$ $C^2_x$ and $C^1_t$ bounds for spacetime mollifications and existence
  of a quantitative Lipschitz almost-everywhere representative for $L^2$ distributional solutions.
* `PaperLib.PDE.Parabolic.exists_ball_c1_bound_of_laplacian_eq`: interior $C^1$ recovery estimate
  for $-\Delta u = f$ on 3D balls via Newtonian potential decomposition and harmonic interior $L^1$
  estimates.
* `PaperLib.PDE.Parabolic.not_exists_unshrunk_ball_c1_bound_of_harmonic`: harmonic boundary-blowup
  sharpness theorem showing interior shrinking $r < R$ is necessary.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, Providence, RI, 2010, Ch. 2 & Appendix C.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001, Ch. 2 & Ch. 4.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Springer, Berlin, Ch. I, Ch. III, & Ch. IV,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), 2nd ed.,
  Applied Mathematical Sciences 115, Springer, New York, Ch. 3, Ch. 4, & Ch. 6,
  doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1, MR2744150.

## Tags

parabolic regularity, drift-diffusion, spacetime mollification, weak solutions, Poisson equation,
Newtonian potential, interior estimates
-/

public section

noncomputable section

namespace PaperLib.PDE.Parabolic

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Convolution Distributions ENNReal NNReal

/-! ### Section 1: Spacetime Slice Calculus and Test-Pairing Helpers -/

section SliceHelpers

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private abbrev e3 (i : Fin 3) : Vec3 := EuclideanSpace.single i (1 : ℝ)

private lemma e3_eq_basisFun (i : Fin 3) : e3 i = EuclideanSpace.basisFun (Fin 3) ℝ i := by
  simp [e3, EuclideanSpace.basisFun_apply]

private lemma norm_e3 (i : Fin 3) : ‖e3 i‖ = 1 := by simp [e3]

private lemma fderiv_slice_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Vec3 × ℝ → F} {x : Vec3} {t : ℝ} (hU : DifferentiableAt ℝ U (x, t)) (v : Vec3) :
    fderiv ℝ (fun y ↦ U (y, t)) x v = fderiv ℝ U (x, t) (v, 0) := by
  have hslice : HasFDerivAt (fun y : Vec3 ↦ (y, t)) (inl ℝ Vec3 ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact congrArg (· v) (hU.hasFDerivAt.comp x hslice).fderiv

private lemma deriv_slice_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Vec3 × ℝ → F} {x : Vec3} {t : ℝ} (hU : DifferentiableAt ℝ U (x, t)) :
    deriv (fun s ↦ U (x, s)) t = fderiv ℝ U (x, t) (0, 1) := by
  have hslice : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact (hU.hasFDerivAt.comp_hasDerivAt t hslice).deriv

private lemma laplacian_slice_eq_sum_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Vec3 × ℝ)} (hΩ : IsOpen Ω) {U : Vec3 × ℝ → F} (hU : ContDiffOn ℝ 2 U Ω)
    {z : Vec3 × ℝ} (hz : z ∈ Ω) :
    Δ (fun y ↦ U (y, z.2)) z.1 =
      ∑ i : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ U w (e3 i, 0)) z (e3 i, 0) := by
  have hsc : ContDiffAt ℝ 2 (fun y : Vec3 ↦ U (y, z.2)) z.1 :=
    (hU.contDiffAt (hΩ.mem_nhds hz)).comp z.1 (contDiffAt_id.prodMk contDiffAt_const)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
    ((hsc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e3_eq_basisFun]
  have heq : (fun y ↦ fderiv ℝ (fun y' ↦ U (y', z.2)) y (e3 i)) =ᶠ[𝓝 z.1]
      fun y ↦ fderiv ℝ U (y, z.2) (e3 i, 0) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
      (hΩ.mem_nhds hz)] with y hy
    exact fderiv_slice_fst ((hU.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)) (e3 i)
  rw [heq.fderiv_eq]
  exact fderiv_slice_fst ((((hU.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)) (e3 i)

private lemma contDiffOn_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {U : E → F} (hU : ContDiffOn ℝ ∞ U Ω) (w : E) :
    ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ U z w) Ω :=
  (hU.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

private lemma clm_opNorm_le_sum_e3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec3 →L[ℝ] F) : ‖L‖ ≤ ∑ i : Fin 3, ‖L (e3 i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = ∑ i : Fin 3, (v i) • e3 i := by
    simpa only [e3_eq_basisFun, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm
  conv_lhs => rw [hv, map_sum]
  calc ‖∑ i : Fin 3, L ((v i) • e3 i)‖
      ≤ ∑ i : Fin 3, ‖v‖ * ‖L (e3 i)‖ :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i : Fin 3, ‖L (e3 i)‖) * ‖v‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma integrable_test_fderiv_smul {m : ℕ} {Ωo : TopologicalSpace.Opens (Vec3 × ℝ)}
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hU_loc : LocallyIntegrableOn U Ωo volume)
    (φ : 𝓓(Ωo, ℝ)) (v : Vec3 × ℝ) :
    Integrable (fun z ↦ fderiv ℝ (φ : Vec3 × ℝ → ℝ) z v • U z) :=
  (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hU_loc φ v).congr
    (ae_of_all _ fun z ↦
      congrArg (· • U z) (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv)

private lemma integrable_test_deriv_snd_smul {m : ℕ} {Ωo : TopologicalSpace.Opens (Vec3 × ℝ)}
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hU_loc : LocallyIntegrableOn U Ωo volume)
    (φ : 𝓓(Ωo, ℝ)) :
    Integrable (fun z ↦ deriv (fun s ↦ (φ : Vec3 × ℝ → ℝ) (z.1, s)) z.2 • U z) :=
  (integrable_test_fderiv_smul hU_loc φ (0, 1)).congr (ae_of_all _ fun z ↦
    congrArg (· • U z) (deriv_slice_snd (φ.contDiff.differentiable (by simp) z)).symm)

private lemma integrable_test_fderiv_fderiv_smul {m : ℕ} {Ωo : TopologicalSpace.Opens (Vec3 × ℝ)}
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hU_loc : LocallyIntegrableOn U Ωo volume)
    (φ : 𝓓(Ωo, ℝ)) (i : Fin 3) :
    Integrable (fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ (φ : Vec3 × ℝ → ℝ) w (e3 i, 0)) z (e3 i, 0) • U z) := by
  have h := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hU_loc
    (TestFunction.lineDerivCLM ℝ (e3 i, 0) φ) (e3 i, 0)
  rw [TestFunction.coe_lineDerivCLM] at h
  exact h.congr (ae_of_all _ fun z ↦ congrArg (· • U z)
    (TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv φ (e3 i, 0) (e3 i, 0) z))

private lemma integrable_test_laplacian_fst_smul {m : ℕ} {Ωo : TopologicalSpace.Opens (Vec3 × ℝ)}
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hU_loc : LocallyIntegrableOn U Ωo volume)
    (φ : 𝓓(Ωo, ℝ)) :
    Integrable (fun z ↦ Δ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 • U z) :=
  (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_test_fderiv_fderiv_smul hU_loc φ i).congr (ae_of_all _ fun z ↦ by
      dsimp only
      rw [laplacian_slice_eq_sum_fderiv isOpen_univ
        (φ.contDiff.of_le (by simp)).contDiffOn (mem_univ z), Finset.sum_smul])

private lemma integrable_test_drift_smul {m : ℕ} {Ωo : TopologicalSpace.Opens (Vec3 × ℝ)}
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hU_loc : LocallyIntegrableOn U Ωo volume)
    (A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (φ : 𝓓(Ωo, ℝ)) (ℓ : Fin 3) :
    Integrable (fun z ↦
      fderiv ℝ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 (e3 ℓ) • A ℓ (U z)) :=
  ((A ℓ).integrable_comp (integrable_test_fderiv_smul hU_loc φ (e3 ℓ, 0))).congr
    (ae_of_all _ fun z ↦ by
      change A ℓ (fderiv ℝ (φ : Vec3 × ℝ → ℝ) z (e3 ℓ, 0) • U z) = _
      rw [map_smul, ← fderiv_slice_fst (φ.contDiff.differentiable (by simp) z) (e3 ℓ)])

private lemma integral_weakDriftPairing_eq {m : ℕ} {Ωo : TopologicalSpace.Opens (Vec3 × ℝ)}
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hU_loc : LocallyIntegrableOn U Ωo volume)
    (A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (φ : 𝓓(Ωo, ℝ)) :
    ∫ z, ((deriv (fun s ↦ (φ : Vec3 × ℝ → ℝ) (z.1, s)) z.2 +
        Δ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1) • U z -
      ∑ ℓ : Fin 3,
        fderiv ℝ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 (e3 ℓ) • A ℓ (U z)) =
      ((∫ z, deriv (fun s ↦ (φ : Vec3 × ℝ → ℝ) (z.1, s)) z.2 • U z) +
        (∫ z, Δ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 • U z)) -
        ∑ ℓ : Fin 3,
          ∫ z, fderiv ℝ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 (e3 ℓ) • A ℓ (U z) := by
  have ht := integrable_test_deriv_snd_smul hU_loc φ
  have hlap := integrable_test_laplacian_fst_smul hU_loc φ
  have hdr : ∀ ℓ : Fin 3, Integrable
      (fun z ↦ fderiv ℝ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 (e3 ℓ) • A ℓ (U z)) :=
    fun ℓ ↦ integrable_test_drift_smul hU_loc A φ ℓ
  simp_rw [add_smul]
  have hs1 := integral_sub (ht.add hlap) (integrable_finsetSum Finset.univ fun ℓ _ ↦ hdr ℓ)
  have hs2 := integral_add ht hlap
  dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2
  rw [hs1, hs2, integral_finsetSum Finset.univ fun ℓ _ ↦ hdr ℓ]

end SliceHelpers

/-! ### Section 2: Spacetime Mollification and Lipschitz Representative for Weak Solutions -/

section Mollification

private local instance instIsAddHaarMeasureProd :
    (volume : Measure (Vec3 × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure Vec3) (volume : Measure ℝ)

/-- Canonical smooth spacetime bump on `ℝ³ × ℝ` with inner radius `ε / 2` and outer radius `ε`. -/
@[expose] def spacetimeBump (ε : ℝ) (hε : 0 < ε) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin 3) × ℝ) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

/-- Explicit constructor formula for `spacetimeBump`. -/
theorem spacetimeBump_def (ε : ℝ) (hε : 0 < ε) :
    spacetimeBump ε hε = ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ := rfl

/-- Inner radius of `spacetimeBump ε hε`. -/
@[simp, grind =]
theorem rIn_spacetimeBump (ε : ℝ) (hε : 0 < ε) : (spacetimeBump ε hε).rIn = ε / 2 := rfl

/-- Outer radius of `spacetimeBump ε hε`. -/
@[simp, grind =]
theorem rOut_spacetimeBump (ε : ℝ) (hε : 0 < ε) : (spacetimeBump ε hε).rOut = ε := rfl

/-- Canonical normalized smooth spacetime mollification `(spacetimeBump ε hε).normed volume ⋆ U`
on `ℝ³ × ℝ`. -/
@[expose] def spacetimeMollify {m : ℕ} (ε : ℝ) (hε : 0 < ε)
    (U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin m) :=
  (spacetimeBump ε hε).normed volume ⋆[lsmul ℝ ℝ, volume] U

/-- Unfolding identity for `spacetimeMollify`. -/
theorem spacetimeMollify_def {m : ℕ} (ε : ℝ) (hε : 0 < ε)
    (U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin m)) :
    spacetimeMollify ε hε U = (spacetimeBump ε hε).normed volume ⋆[lsmul ℝ ℝ, volume] U := rfl

/-- Pointwise integral evaluation of `spacetimeMollify`. -/
@[simp, grind =]
theorem spacetimeMollify_apply {m : ℕ} (ε : ℝ) (hε : 0 < ε)
    (U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spacetimeMollify ε hε U z = ∫ y, (spacetimeBump ε hε).normed volume (z - y) • U y := by
  rw [spacetimeMollify_def, convolution_lsmul_swap]

/-- **Classical-to-distributional implication.**
Every smooth classical solution of `∂_t U - Δ_x U - ∑ ℓ, A ℓ (∂_{e_ℓ} U) = 0` on
`ball 0 R ×ˢ Ioo a b` satisfies the distributional adjoint equation against all smooth compactly
supported test functions `φ ∈ 𝓓(ball 0 R ×ˢ Ioo a b, ℝ)`. -/
theorem classical_constCoeffDrift_implies_weak {m : ℕ} {R a b : ℝ}
    (A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    {U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hU : ContDiffOn ℝ ∞ U (ball 0 R ×ˢ Ioo a b))
    (hPDE : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Ioo a b,
      deriv (fun s ↦ U (z.1, s)) z.2 - Δ (fun y ↦ U (y, z.2)) z.1 -
        ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (EuclideanSpace.single ℓ 1)) = 0) :
    ∀ φ : 𝓓(⟨ball 0 R ×ˢ Ioo a b, isOpen_ball.prod isOpen_Ioo⟩, ℝ),
      ∫ z, ((deriv (fun s ↦ φ (z.1, s)) z.2 +
          Δ (fun y ↦ (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (y, z.2)) z.1) • U z -
        ∑ ℓ : Fin 3,
          fderiv ℝ (fun y ↦ (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (y, z.2)) z.1
            (EuclideanSpace.single ℓ 1) • A ℓ (U z)) = 0 := by
  intro φ
  let Ωo : TopologicalSpace.Opens (Vec3 × ℝ) := ⟨ball 0 R ×ˢ Ioo a b, isOpen_ball.prod isOpen_Ioo⟩
  have hΩ : IsOpen (Ωo : Set (Vec3 × ℝ)) := Ωo.isOpen
  have hU_loc : LocallyIntegrableOn U Ωo volume :=
    hU.continuousOn.locallyIntegrableOn hΩ.measurableSet
  have hφd : ∀ z, DifferentiableAt ℝ (φ : Vec3 × ℝ → ℝ) z :=
    fun z ↦ φ.contDiff.differentiable (by simp) z
  -- Step 1: First-order and second-order integration by parts against `φ`.
  have hw_dir : ∀ v : Vec3 × ℝ, ∫ z, fderiv ℝ (φ : Vec3 × ℝ → ℝ) z v • U z =
      -∫ z, (φ : Vec3 × ℝ → ℝ) z • fderiv ℝ U z v := fun v ↦ by
    have hUw_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ U z v) Ωo volume :=
      (contDiffOn_fderiv_apply hΩ hU v).continuousOn.locallyIntegrableOn hΩ.measurableSet
    have hw : TauCeti.HasWeakLineDerivOn volume Ωo U (fun z ↦ fderiv ℝ U z v) v :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hU_loc hUw_loc fun z hz ↦
        ((hU.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v
    exact (integral_congr_ae (ae_of_all _ fun z ↦
      congrArg (· • U z) (hφd z).lineDeriv_eq_fderiv.symm)).trans
      (hw.integral_lineDeriv_smul_eq_neg_integral_smul φ)
  have hibp_t : ∫ z : Vec3 × ℝ, deriv (fun s ↦ (φ : Vec3 × ℝ → ℝ) (z.1, s)) z.2 • U z =
      -∫ z : Vec3 × ℝ, (φ : Vec3 × ℝ → ℝ) z • fderiv ℝ U z (0, 1) :=
    (integral_congr_ae (ae_of_all _ fun z ↦
      congrArg (· • U z) (deriv_slice_snd (hφd z)))).trans (hw_dir (0, 1))
  have hint_U2 : ∀ i : Fin 3, Integrable
      (fun z : Vec3 × ℝ ↦ (φ : Vec3 × ℝ → ℝ) z •
        fderiv ℝ (fun w ↦ fderiv ℝ U w (e3 i, 0)) z (e3 i, 0)) :=
    fun i ↦ φ.integrable_smul (((contDiffOn_fderiv_apply hΩ (contDiffOn_fderiv_apply hΩ hU
      (e3 i, 0)) (e3 i, 0)).continuousOn).locallyIntegrableOn hΩ.measurableSet)
  have hibp_lap : ∫ z : Vec3 × ℝ, Δ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 • U z =
      ∫ z : Vec3 × ℝ, (φ : Vec3 × ℝ → ℝ) z •
        ∑ i : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ U w (e3 i, 0)) z (e3 i, 0) := by
    have hΔφ : ∀ z, Δ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 =
        ∑ i : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ (φ : Vec3 × ℝ → ℝ) w (e3 i, 0)) z (e3 i, 0) :=
      fun z ↦ laplacian_slice_eq_sum_fderiv isOpen_univ
        ((φ.contDiff.of_le (by simp)).contDiffOn) (mem_univ z)
    calc ∫ z : Vec3 × ℝ, Δ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 • U z
        = ∑ i : Fin 3, ∫ z : Vec3 × ℝ,
            fderiv ℝ (fun w ↦ fderiv ℝ (φ : Vec3 × ℝ → ℝ) w (e3 i, 0)) z (e3 i, 0) • U z := by
          simp_rw [hΔφ, Finset.sum_smul]
          exact integral_finsetSum _ fun i _ ↦ integrable_test_fderiv_fderiv_smul hU_loc φ i
      _ = ∑ i : Fin 3, ∫ z : Vec3 × ℝ,
            (φ : Vec3 × ℝ → ℝ) z • fderiv ℝ (fun w ↦ fderiv ℝ U w (e3 i, 0)) z (e3 i, 0) :=
          Finset.sum_congr rfl fun i _ ↦
            (hU.of_le (by simp)).integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv φ
              (e3 i, 0)
      _ = ∫ z : Vec3 × ℝ, (φ : Vec3 × ℝ → ℝ) z •
            ∑ i : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ U w (e3 i, 0)) z (e3 i, 0) := by
          rw [← integral_finsetSum _ fun i _ ↦ hint_U2 i]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ Finset.smul_sum.symm)
  have hint_U1 : ∀ ℓ : Fin 3,
      Integrable (fun z : Vec3 × ℝ ↦ (φ : Vec3 × ℝ → ℝ) z • fderiv ℝ U z (e3 ℓ, 0)) := fun ℓ ↦
    φ.integrable_smul ((contDiffOn_fderiv_apply hΩ hU (e3 ℓ, 0)).continuousOn.locallyIntegrableOn
      hΩ.measurableSet)
  have hibp_dr : ∀ ℓ : Fin 3,
      ∫ z : Vec3 × ℝ, fderiv ℝ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 (e3 ℓ) • A ℓ (U z) =
        -∫ z : Vec3 × ℝ, (φ : Vec3 × ℝ → ℝ) z • A ℓ (fderiv ℝ U z (e3 ℓ, 0)) := fun ℓ ↦ by
    have h1 := congrArg (A ℓ) (hw_dir (e3 ℓ, 0))
    rw [map_neg, ← (A ℓ).integral_comp_comm (integrable_test_fderiv_smul hU_loc φ (e3 ℓ, 0)),
      ← (A ℓ).integral_comp_comm (hint_U1 ℓ)] at h1
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans
      (h1.trans (neg_inj.2 (integral_congr_ae (ae_of_all _ fun z ↦ ?_))))
    · change fderiv ℝ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 (e3 ℓ) • A ℓ (U z) =
        A ℓ (fderiv ℝ (φ : Vec3 × ℝ → ℝ) z (e3 ℓ, 0) • U z)
      rw [fderiv_slice_fst (hφd z) (e3 ℓ), map_smul]
    · exact map_smul (A ℓ) (φ z) (fderiv ℝ U z (e3 ℓ, 0))
  -- Step 2: Combine the integrated terms and apply the classical PDE on `tsupport φ ⊆ Ω`.
  have hint_rhs1 : Integrable (fun z : Vec3 × ℝ ↦ (φ : Vec3 × ℝ → ℝ) z • fderiv ℝ U z (0, 1)) :=
    φ.integrable_smul ((contDiffOn_fderiv_apply hΩ hU (0, 1)).continuousOn.locallyIntegrableOn
      hΩ.measurableSet)
  have hint_rhs2 : Integrable (fun z : Vec3 × ℝ ↦ (φ : Vec3 × ℝ → ℝ) z •
      ∑ i : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ U w (e3 i, 0)) z (e3 i, 0)) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_U2 i).congr
      (ae_of_all _ fun _ ↦ Finset.smul_sum.symm)
  have hint_rhs3 : ∀ ℓ : Fin 3,
      Integrable (fun z : Vec3 × ℝ ↦ (φ : Vec3 × ℝ → ℝ) z • A ℓ (fderiv ℝ U z (e3 ℓ, 0))) :=
    fun ℓ ↦ ((A ℓ).integrable_comp (hint_U1 ℓ)).congr (ae_of_all _ fun z ↦ map_smul (A ℓ) (φ z) _)
  have hs3 := integral_add hint_rhs1.neg hint_rhs2
  have hs4 := integral_add (hint_rhs1.neg.add hint_rhs2)
    (integrable_finsetSum Finset.univ fun ℓ _ ↦ hint_rhs3 ℓ)
  dsimp only [Pi.add_apply, Pi.neg_apply] at hs3 hs4
  rw [integral_weakDriftPairing_eq hU_loc A φ, hibp_t, hibp_lap,
    Finset.sum_congr rfl fun ℓ _ ↦ hibp_dr ℓ, Finset.sum_neg_distrib, sub_neg_eq_add,
    ← integral_finsetSum Finset.univ fun ℓ _ ↦ hint_rhs3 ℓ, ← integral_neg, ← hs3, ← hs4]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ tsupport (φ : Vec3 × ℝ → ℝ)
  · have hzΩ : z ∈ ball (0 : Vec3) R ×ˢ Ioo a b := φ.tsupport_subset hz
    have hd : DifferentiableAt ℝ U z :=
      (hU.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by simp)
    have hp := hPDE z hzΩ
    rw [deriv_slice_snd hd, laplacian_slice_eq_sum_fderiv hΩ (hU.of_le (by simp)) hzΩ] at hp
    simp_rw [fderiv_slice_fst hd] at hp
    dsimp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    rw [← Finset.smul_sum, ← smul_neg, ← smul_add, ← smul_add,
      show -fderiv ℝ U z (0, 1) +
        (∑ i : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ U w (e3 i, 0)) z (e3 i, 0)) +
        ∑ ℓ : Fin 3, A ℓ (fderiv ℝ U z (e3 ℓ, 0)) =
        -(fderiv ℝ U z (0, 1) -
          (∑ i : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ U w (e3 i, 0)) z (e3 i, 0)) -
          ∑ ℓ : Fin 3, A ℓ (fderiv ℝ U z (e3 ℓ, 0))) by abel,
      hp, neg_zero, smul_zero]
  · simp [image_eq_zero_of_notMem_tsupport hz]

private lemma mollify_l2_and_pde {m : ℕ} {R a b ε : ℝ} (hε : 0 < ε)
    {A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))}
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)}
    (hU_meas : AEStronglyMeasurable U (volume.restrict (ball 0 R ×ˢ Ioo a b)))
    (hU_int : IntegrableOn (fun z ↦ ‖U z‖ ^ 2) (ball 0 R ×ˢ Ioo a b))
    (hWeak : ∀ φ : 𝓓(⟨ball 0 R ×ˢ Ioo a b, isOpen_ball.prod isOpen_Ioo⟩, ℝ),
      ∫ z, ((deriv (fun s ↦ φ (z.1, s)) z.2 +
          Δ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1) • U z -
        ∑ ℓ : Fin 3,
          fderiv ℝ (fun y ↦ (φ : Vec3 × ℝ → ℝ) (y, z.2)) z.1 (e3 ℓ) • A ℓ (U z)) = 0) :
    let U₀ := (ball (0 : Vec3) R ×ˢ Ioo a b).indicator U
    LocallyIntegrable U₀ volume ∧
      ContDiff ℝ ∞ (spacetimeMollify ε hε U₀) ∧
      Integrable (fun z ↦ ‖spacetimeMollify ε hε U₀ z‖ ^ 2) volume ∧
      (∫ z, ‖spacetimeMollify ε hε U₀ z‖ ^ 2 ≤ ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2) ∧
      (∀ z ∈ ball (0 : Vec3) (R - ε) ×ˢ Ioo (a + ε) (b - ε),
        deriv (fun s ↦ spacetimeMollify ε hε U₀ (z.1, s)) z.2 -
          Δ (fun y ↦ spacetimeMollify ε hε U₀ (y, z.2)) z.1 -
          ∑ ℓ : Fin 3,
            A ℓ (fderiv ℝ (fun y ↦ spacetimeMollify ε hε U₀ (y, z.2)) z.1 (e3 ℓ)) = 0) := by
  set Ω : Set (Vec3 × ℝ) := ball 0 R ×ˢ Ioo a b
  have hΩ_open : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  let Ωo : TopologicalSpace.Opens (Vec3 × ℝ) := ⟨Ω, hΩ_open⟩
  set U₀ : Vec3 × ℝ → EuclideanSpace ℝ (Fin m) := Ω.indicator U
  -- Step 1: Verify `U₀ ∈ L^2` and Young's `L^2` contraction for `U_ε = spacetimeMollify ε hε U₀`.
  have hU₀_meas : AEStronglyMeasurable U₀ volume :=
    (aestronglyMeasurable_indicator_iff hΩ_open.measurableSet).2 hU_meas
  have hU₀_sq : Integrable (fun z ↦ ‖U₀ z‖ ^ 2) volume :=
    (hU_int.integrable_indicator hΩ_open.measurableSet).congr
      (ae_of_all _ fun z ↦ by by_cases hz : z ∈ Ω <;> simp [U₀, hz])
  have hU₀_mem : MemLp U₀ 2 volume := (memLp_two_iff_integrable_sq_norm hU₀_meas).2 hU₀_sq
  have hU₀_loc : LocallyIntegrable U₀ volume := hU₀_mem.locallyIntegrable (by norm_num)
  set bp := spacetimeBump ε hε
  set ρ : Vec3 × ℝ → ℝ := bp.normed volume
  have hρ_cd : ContDiff ℝ ∞ ρ := bp.contDiff_normed
  have hρ_cpt : HasCompactSupport ρ := bp.hasCompactSupport_normed
  set Uε := spacetimeMollify ε hε U₀
  have hUε_cd : ContDiff ℝ ∞ Uε := hρ_cpt.contDiff_convolution_left (lsmul ℝ ℝ) hρ_cd hU₀_loc
  have hel_le : eLpNorm Uε 2 volume ≤ eLpNorm U₀ 2 volume :=
    TauCeti.eLpNorm_normed_convolution_le (by simp) bp hU₀_mem
  have hUε_mem : MemLp Uε 2 volume := lt_of_le_of_lt hel_le hU₀_mem.eLpNorm_lt_top
  have hUε_sq : Integrable (fun z ↦ ‖Uε z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hUε_cd.continuous.aestronglyMeasurable).1 hUε_mem
  have hl2_le : ∫ z, ‖Uε z‖ ^ 2 ≤ ∫ z in Ω, ‖U z‖ ^ 2 := by
    have hpow := ENNReal.rpow_le_rpow hel_le (by norm_num : (0 : ℝ) ≤ (2 : ℝ≥0))
    have hp2 : (2 : ℝ≥0) ≠ 0 := by norm_num
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) hp2
      hUε_cd.continuous.aestronglyMeasurable
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) hp2 hU₀_meas
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at hpow h1 h2
    rw [h1, h2] at hpow
    have heq_lint : ∀ (f : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)),
        (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ)) = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) := fun f ↦
      lintegral_congr fun z ↦ by
        rw [← ofReal_norm, ENNReal.rpow_two, sq, sq, ← ENNReal.ofReal_mul (norm_nonneg _)]
    rw [heq_lint Uε, heq_lint U₀,
      ← ofReal_integral_eq_lintegral_ofReal hUε_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hU₀_sq (ae_of_all _ fun _ ↦ sq_nonneg _)] at hpow
    refine ((ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun _ ↦ sq_nonneg _)).1 hpow).trans_eq ?_
    rw [← integral_indicator hΩ_open.measurableSet]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by by_cases hz : z ∈ Ω <;> simp [U₀, hz])
  -- Step 2: Differentiate `U_ε` against the shifted test kernel `ψ_z(y) = ρ(z - y)` on `Ω`.
  refine ⟨hU₀_loc, hUε_cd, hUε_sq, hl2_le, fun z hz ↦ ?_⟩
  have hcb_sub : closedBall z ε ⊆ Ω := fun y hy ↦ by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq] at hy
    exact ⟨mem_ball_zero_iff.2 (by linarith [norm_sub_norm_le y.1 z.1, mem_ball_zero_iff.1 hz.1,
      hy.1]), by linarith [(abs_le.1 hy.2).1, hz.2.1], by linarith [(abs_le.1 hy.2).2, hz.2.2]⟩
  set ψf : Vec3 × ℝ → ℝ := fun y ↦ ρ (z - y)
  have hψf_cd : ContDiff ℝ ∞ ψf := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hψ_ts : tsupport ψf ⊆ closedBall z ε := closure_minimal (fun y hy ↦ by
    have hsup : z - y ∈ Function.support ρ := hy
    rw [bp.support_normed_eq, rOut_spacetimeBump, mem_ball_zero_iff] at hsup
    rw [mem_closedBall, dist_eq_norm']; exact hsup.le) isClosed_closedBall
  let ψ : 𝓓(Ωo, ℝ) := ⟨ψf, hψf_cd, (isCompact_closedBall z ε).of_isClosed_subset
    (isClosed_tsupport _) hψ_ts, hψ_ts.trans hcb_sub⟩
  have hψ_coe : (ψ : Vec3 × ℝ → ℝ) = ψf := rfl
  have hsub_fd : ∀ y : Vec3 × ℝ,
      HasFDerivAt (fun w : Vec3 × ℝ ↦ z - w) (-ContinuousLinearMap.id ℝ (Vec3 × ℝ)) y :=
    fun y ↦ ((hasFDerivAt_const z y).sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
  have hfderiv_ψ : ∀ y v, fderiv ℝ ψf y v = -fderiv ℝ ρ (z - y) v := fun y v ↦ by
    have hd : HasFDerivAt ψf ((fderiv ℝ ρ (z - y)).comp (-ContinuousLinearMap.id ℝ (Vec3 × ℝ))) y :=
      ((hρ_cd.differentiable (by simp) (z - y)).hasFDerivAt).comp y (hsub_fd y)
    rw [hd.fderiv]; simp
  have hfderiv2_ψ : ∀ y v, fderiv ℝ (fun w ↦ fderiv ℝ ψf w v) y v =
      fderiv ℝ (fun w ↦ fderiv ℝ ρ w v) (z - y) v := fun y v ↦ by
    have h1 : (fun w ↦ fderiv ℝ ψf w v) = fun w ↦ -fderiv ℝ ρ (z - w) v :=
      funext fun w ↦ hfderiv_ψ w v
    have hρv : ContDiff ℝ ∞ (fun w ↦ fderiv ℝ ρ w v) :=
      (hρ_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hd : HasFDerivAt (fun w ↦ -fderiv ℝ ρ (z - w) v)
        (-((fderiv ℝ (fun w ↦ fderiv ℝ ρ w v) (z - y)).comp
          (-ContinuousLinearMap.id ℝ (Vec3 × ℝ)))) y :=
      (((hρv.differentiable (by simp) (z - y)).hasFDerivAt).comp y (hsub_fd y)).neg
    rw [h1, hd.fderiv]; simp
  have hconv_d1 : ∀ v : Vec3 × ℝ, fderiv ℝ Uε z v = -∫ y, fderiv ℝ ψf y v • U y := fun v ↦ by
    have hflip : Uε = U₀ ⋆[(lsmul ℝ ℝ).flip, volume] ρ := by rw [convolution_flip]; rfl
    rw [hflip, hρ_cpt.fderiv_convolution_right_apply (lsmul ℝ ℝ).flip hU₀_loc
      (hρ_cd.of_le (by simp)) z v, convolution_def]
    simp only [flip_apply, lsmul_apply]; rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [hfderiv_ψ y v, neg_smul, neg_neg]
    by_cases hy : y ∈ closedBall z ε
    · simp [U₀, indicator_of_mem (hcb_sub hy)]
    · have hnot : z - y ∉ tsupport ρ := fun h ↦ hy (by
        rw [bp.tsupport_normed_eq, rOut_spacetimeBump, mem_closedBall_zero_iff] at h
        rwa [mem_closedBall, dist_eq_norm'])
      rw [fderiv_of_notMem_tsupport ℝ hnot]; simp
  have hconv_d2 : ∀ v : Vec3 × ℝ, fderiv ℝ (fun w ↦ fderiv ℝ Uε w v) z v =
      ∫ y, fderiv ℝ (fun w ↦ fderiv ℝ ψf w v) y v • U y := fun v ↦ by
    have hflip : Uε = U₀ ⋆[(lsmul ℝ ℝ).flip, volume] ρ := by rw [convolution_flip]; rfl
    rw [hflip, hρ_cpt.fderiv_fderiv_convolution_right_apply (lsmul ℝ ℝ).flip hU₀_loc
      (hρ_cd.of_le (by simp)) z v v, convolution_def]
    simp only [flip_apply, lsmul_apply]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [hfderiv2_ψ y v]
    by_cases hy : y ∈ closedBall z ε
    · simp [U₀, indicator_of_mem (hcb_sub hy)]
    · have hnot : z - y ∉ tsupport (fun w ↦ fderiv ℝ ρ w v) := fun h ↦ hy (by
        have h' := tsupport_fderiv_apply_subset ℝ v h
        rw [bp.tsupport_normed_eq, rOut_spacetimeBump, mem_closedBall_zero_iff] at h'
        rwa [mem_closedBall, dist_eq_norm'])
      rw [fderiv_of_notMem_tsupport ℝ hnot]; simp
  -- Step 3: Express the classical PDE at `z` as minus the distributional pairing against `ψ`.
  have hdUε : DifferentiableAt ℝ Uε z := hUε_cd.differentiable (by simp) z
  have hψd : ∀ y, DifferentiableAt ℝ ψf y := fun y ↦ hψf_cd.differentiable (by simp) y
  have hU_loc : LocallyIntegrableOn U Ω volume := by
    have h1 : MemLp U 2 (volume.restrict Ω) := (memLp_two_iff_integrable_sq_norm hU_meas).2 hU_int
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_ball_lt_top (by simp [Real.volume_Ioo])⟩
    exact IntegrableOn.locallyIntegrableOn (h1.integrable (by norm_num))
  have hdt_eq : deriv (fun s ↦ Uε (z.1, s)) z.2 =
      -∫ y, deriv (fun s ↦ ψf (y.1, s)) y.2 • U y := by
    rw [deriv_slice_snd hdUε, hconv_d1 (0, 1)]; simp_rw [fun y ↦ deriv_slice_snd (hψd y)]
  have hlap_eq : Δ (fun y ↦ Uε (y, z.2)) z.1 = ∫ y, Δ (fun y' ↦ ψf (y', y.2)) y.1 • U y := by
    rw [laplacian_slice_eq_sum_fderiv isOpen_univ
      ((hUε_cd.of_le (by simp)).contDiffOn) (mem_univ z)]
    simp_rw [hconv_d2]
    rw [← integral_finsetSum _ fun i _ ↦ by
      simpa only [hψ_coe] using integrable_test_fderiv_fderiv_smul hU_loc ψ i]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← Finset.sum_smul, ← laplacian_slice_eq_sum_fderiv isOpen_univ
      ((hψf_cd.of_le (by simp)).contDiffOn) (mem_univ y)]
  have hdr_eq : ∀ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ Uε (y, z.2)) z.1 (e3 ℓ)) =
      -∫ y, fderiv ℝ (fun y' ↦ ψf (y', y.2)) y.1 (e3 ℓ) • A ℓ (U y) := fun ℓ ↦ by
    have hi_ψ1 : Integrable (fun y ↦ fderiv ℝ ψf y (e3 ℓ, 0) • U y) := by
      simpa only [hψ_coe] using integrable_test_fderiv_smul hU_loc ψ (e3 ℓ, 0)
    rw [fderiv_slice_fst hdUε (e3 ℓ), hconv_d1 (e3 ℓ, 0), map_neg,
      ← (A ℓ).integral_comp_comm hi_ψ1]
    refine neg_inj.2 (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    change A ℓ (fderiv ℝ ψf y (e3 ℓ, 0) • U y) = _
    rw [map_smul, ← fderiv_slice_fst (hψd y) (e3 ℓ)]
  have hw := hWeak ψ
  rw [integral_weakDriftPairing_eq hU_loc A ψ] at hw
  simp_rw [hψ_coe] at hw
  rw [hdt_eq, hlap_eq, Finset.sum_congr rfl fun ℓ _ ↦ hdr_eq ℓ, Finset.sum_neg_distrib,
    sub_neg_eq_add, show (-∫ y, deriv (fun s ↦ ψf (y.1, s)) y.2 • U y) -
      (∫ y, Δ (fun y' ↦ ψf (y', y.2)) y.1 • U y) +
      ∑ ℓ : Fin 3, ∫ y, fderiv ℝ (fun y' ↦ ψf (y', y.2)) y.1 (e3 ℓ) • A ℓ (U y) =
      -(((∫ y, deriv (fun s ↦ ψf (y.1, s)) y.2 • U y) +
          (∫ y, Δ (fun y' ↦ ψf (y', y.2)) y.1 • U y)) -
        ∑ ℓ : Fin 3, ∫ y, fderiv ℝ (fun y' ↦ ψf (y', y.2)) y.1 (e3 ℓ) • A ℓ (U y)) by abel,
    hw, neg_zero]

private lemma lipschitzOnWith_cylinder_of_slice_bounds {m : ℕ} {K : Set (Vec3 × ℝ)}
    (hK_conv : Convex ℝ K) {f : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ ∞ f)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ z ∈ K,
      ‖fderiv ℝ (fun y ↦ f (y, z.2)) z.1‖ + ‖deriv (fun s ↦ f (z.1, s)) z.2‖ ≤ L) :
    LipschitzOnWith L.toNNReal f K := by
  refine hK_conv.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun z _ ↦ hf.differentiable (by simp) z) fun z hz ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL]
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun w ↦ ?_
  have hw_eq : w = (w.1, 0) + w.2 • ((0 : Vec3), (1 : ℝ)) := by ext <;> simp
  have hd := hf.differentiable (by simp) z
  have hmap : fderiv ℝ f z w =
      fderiv ℝ (fun y ↦ f (y, z.2)) z.1 w.1 + w.2 • deriv (fun s ↦ f (z.1, s)) z.2 := by
    conv_lhs => rw [hw_eq]
    rw [map_add, map_smul, ← fderiv_slice_fst hd w.1, ← deriv_slice_snd hd]
  rw [hmap]
  have hw1 : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
  have hw2 : |w.2| ≤ ‖w‖ := le_max_right _ _
  calc ‖fderiv ℝ (fun y ↦ f (y, z.2)) z.1 w.1 + w.2 • deriv (fun s ↦ f (z.1, s)) z.2‖
      ≤ ‖fderiv ℝ (fun y ↦ f (y, z.2)) z.1‖ * ‖w.1‖ +
          |w.2| * ‖deriv (fun s ↦ f (z.1, s)) z.2‖ :=
        (norm_add_le _ _).trans (add_le_add ((fderiv ℝ _ z.1).le_opNorm w.1)
          (by rw [norm_smul, Real.norm_eq_abs]))
    _ ≤ (‖fderiv ℝ (fun y ↦ f (y, z.2)) z.1‖ +
          ‖deriv (fun s ↦ f (z.1, s)) z.2‖) * ‖w‖ := by
        nlinarith [norm_nonneg (fderiv ℝ (fun y ↦ f (y, z.2)) z.1),
          norm_nonneg (deriv (fun s ↦ f (z.1, s)) z.2)]
    _ ≤ L * ‖w‖ := mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg w)

/-- **Spacetime mollification and interior Lipschitz recovery for distributional solutions.**
For any `0 < r < R`, `a < a' ≤ b' < b`, and `M ≥ 0`, there exists `C > 0` (independent of `U` and
`A`) such that for every `L²` distributional solution `U` of
`∂_t U - Δ_x U - ∑ ℓ, A ℓ (∂_{e_ℓ} U) = 0` on `ball 0 R ×ˢ Ioo a b` with `∀ ℓ, ‖A ℓ‖ ≤ M`:
1. For every `0 < ε < min ((R - r) / 2) (min ((a' - a) / 2) ((b - b') / 2))`, the mollification
   `U_ε = spacetimeMollify ε hε ((ball 0 R ×ˢ Ioo a b).indicator U)` is smooth, solves the
   classical PDE on `ball 0 (R - ε) ×ˢ Ioo (a + ε) (b - ε)`, satisfies `‖U_ε‖_{L^2} ≤ ‖U‖_{L^2}`,
   and obeys the uniform interior `C^2_x / C^1_t` bound `≤ C * ‖U‖_{L^2}` on
   `closedBall 0 r ×ˢ Icc a' b'`.
2. There exists a representative `V` agreeing almost everywhere with `U` on `ball 0 r ×ˢ Ioo a' b'`
   such that on `closedBall 0 r ×ˢ Icc a' b'`, both `‖V z‖ ≤ C * ‖U‖_{L^2}` and the Lipschitz
   bound `‖V z - V w‖ ≤ C * ‖U‖_{L^2} * dist z w` hold. -/
theorem exists_mollified_and_lipschitz_of_weak_constCoeffDrift {m : ℕ} {r R a a' b' b M : ℝ}
    (hr : 0 < r) (hrR : r < R) (haa' : a < a') (ha'b' : a' ≤ b') (hb'b : b' < b) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ ℓ, ‖A ℓ‖ ≤ M) →
      ∀ (U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin m)),
        AEStronglyMeasurable U (volume.restrict (ball 0 R ×ˢ Ioo a b)) →
        IntegrableOn (fun z ↦ ‖U z‖ ^ 2) (ball 0 R ×ˢ Ioo a b) →
        (∀ φ : 𝓓(⟨ball 0 R ×ˢ Ioo a b, isOpen_ball.prod isOpen_Ioo⟩, ℝ),
          ∫ z, ((deriv (fun s ↦ φ (z.1, s)) z.2 +
              Δ (fun y ↦ (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (y, z.2)) z.1) • U z -
            ∑ ℓ : Fin 3,
              fderiv ℝ (fun y ↦ (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (y, z.2)) z.1
                (EuclideanSpace.single ℓ 1) • A ℓ (U z)) = 0) →
        (∀ (ε : ℝ) (hε : 0 < ε),
          ε < min ((R - r) / 2) (min ((a' - a) / 2) ((b - b') / 2)) →
          let Uε := spacetimeMollify ε hε ((ball 0 R ×ˢ Ioo a b).indicator U)
          ContDiff ℝ ∞ Uε ∧
            Integrable (fun z ↦ ‖Uε z‖ ^ 2) volume ∧
            (∫ z, ‖Uε z‖ ^ 2 ≤ ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2) ∧
            (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (R - ε) ×ˢ Ioo (a + ε) (b - ε),
              deriv (fun s ↦ Uε (z.1, s)) z.2 - Δ (fun y ↦ Uε (y, z.2)) z.1 -
                ∑ ℓ : Fin 3,
                  A ℓ (fderiv ℝ (fun y ↦ Uε (y, z.2)) z.1 (EuclideanSpace.single ℓ 1)) = 0) ∧
            (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, ∀ t ∈ Icc a' b',
              ‖Uε (x, t)‖ + ‖fderiv ℝ (fun y ↦ Uε (y, t)) x‖ +
                ‖iteratedFDeriv ℝ 2 (fun y ↦ Uε (y, t)) x‖ + ‖deriv (fun s ↦ Uε (x, s)) t‖ ≤
                C * (∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2) ^ (1 / 2 : ℝ))) ∧
        (∃ V : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin m),
          (V =ᵐ[volume.restrict (ball 0 r ×ˢ Ioo a' b')] U) ∧
          (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r ×ˢ Icc a' b',
            ‖V z‖ ≤ C * (∫ y in ball 0 R ×ˢ Ioo a b, ‖U y‖ ^ 2) ^ (1 / 2 : ℝ)) ∧
          (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r ×ˢ Icc a' b',
            ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r ×ˢ Icc a' b',
              ‖V z - V w‖ ≤
                C * (∫ y in ball 0 R ×ˢ Ioo a b, ‖U y‖ ^ 2) ^ (1 / 2 : ℝ) * dist z w)) := by
  -- Step 1: Obtain the iterated Caccioppoli constant `C₀` on the intermediate cylinder.
  set Rm : ℝ := (r + R) / 2; set am : ℝ := (a + a') / 2; set bm : ℝ := (b' + b) / 2
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := PDE.Parabolic.exists_classical_constCoeffDrift_c2_bound (m := m)
    (r := r) (R := Rm) (a := am) (a' := a') (b' := b') (b := bm)
    hr (by dsimp [Rm]; linarith) (by dsimp [am]; linarith) ha'b' (by dsimp [bm]; linarith) hM
  refine ⟨2 * C₀, by positivity, fun A hA U hU_meas hU_int hWeak ↦ ?_⟩
  set Ω : Set (Vec3 × ℝ) := ball 0 R ×ˢ Ioo a b
  have hΩ_open : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  set U₀ : Vec3 × ℝ → EuclideanSpace ℝ (Fin m) := Ω.indicator U
  set N_U : ℝ := (∫ z in Ω, ‖U z‖ ^ 2) ^ (1 / 2 : ℝ)
  have hNU_nn : 0 ≤ N_U :=
    Real.rpow_nonneg (setIntegral_nonneg hΩ_open.measurableSet fun _ _ ↦ sq_nonneg _) _
  set ε_max : ℝ := min ((R - r) / 2) (min ((a' - a) / 2) ((b - b') / 2))
  have hε_max_pos : 0 < ε_max := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  -- Step 2: Prove uniform `C²_x / C¹_t` bounds on `U_ε` for all small `ε > 0`.
  have hmoll_all : ∀ (ε : ℝ) (hε : 0 < ε), ε < ε_max →
      let Uε := spacetimeMollify ε hε U₀
      ContDiff ℝ ∞ Uε ∧
        Integrable (fun z ↦ ‖Uε z‖ ^ 2) volume ∧
        (∫ z, ‖Uε z‖ ^ 2 ≤ ∫ z in Ω, ‖U z‖ ^ 2) ∧
        (∀ z ∈ ball (0 : Vec3) (R - ε) ×ˢ Ioo (a + ε) (b - ε),
          deriv (fun s ↦ Uε (z.1, s)) z.2 - Δ (fun y ↦ Uε (y, z.2)) z.1 -
            ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ Uε (y, z.2)) z.1 (e3 ℓ)) = 0) ∧
        (∀ x ∈ closedBall (0 : Vec3) r, ∀ t ∈ Icc a' b',
          ‖Uε (x, t)‖ + ‖fderiv ℝ (fun y ↦ Uε (y, t)) x‖ +
            ‖iteratedFDeriv ℝ 2 (fun y ↦ Uε (y, t)) x‖ + ‖deriv (fun s ↦ Uε (x, s)) t‖ ≤
            (2 * C₀) * N_U) := by
    intro ε hε hε_lt
    have hε1 : ε < (R - r) / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε2 : ε < (a' - a) / 2 :=
      lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hε3 : ε < (b - b') / 2 :=
      lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨-, hcd, hsq, hl2, hpde⟩ := mollify_l2_and_pde hε hU_meas hU_int hWeak
    have hsub_cyl : ball (0 : Vec3) Rm ×ˢ Ioo am bm ⊆ ball 0 (R - ε) ×ˢ Ioo (a + ε) (b - ε) :=
      prod_mono (ball_subset_ball (by dsimp [Rm]; linarith))
        (Ioo_subset_Ioo (by dsimp [am]; linarith) (by dsimp [bm]; linarith))
    refine ⟨hcd, hsq, hl2, hpde, fun x hx t ht ↦ ?_⟩
    have hc2 := hC₀ A hA (spacetimeMollify ε hε U₀) hcd.contDiffOn hsq.integrableOn
      (fun z hz ↦ hpde z (hsub_cyl hz)) x hx t ht
    have hle_int : ∫ z in ball 0 Rm ×ˢ Ioo am bm, ‖spacetimeMollify ε hε U₀ z‖ ^ 2 ≤
        ∫ z in Ω, ‖U z‖ ^ 2 :=
      (setIntegral_le_integral hsq (ae_of_all _ fun _ ↦ sq_nonneg _)).trans hl2
    have hrpow := Real.rpow_le_rpow
      (setIntegral_nonneg (isOpen_ball.prod isOpen_Ioo).measurableSet fun _ _ ↦ sq_nonneg _)
      hle_int (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (hc2.trans (mul_le_mul_of_nonneg_left hrpow hC₀_pos.le)).trans
      (by nlinarith [hC₀_pos, hNU_nn])
  refine ⟨hmoll_all, ?_⟩
  -- Step 3: Extract a uniformly convergent subsequence via Arzelà–Ascoli and match `U` a.e.
  set ε₀ : ℝ := ε_max / 2
  have hε₀ : 0 < ε₀ := half_pos hε_max_pos
  set K : Set (Vec3 × ℝ) := closedBall 0 r ×ˢ Icc a' b'
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 r).prod isCompact_Icc
  have hK_conv : Convex ℝ K := (convex_closedBall 0 r).prod (convex_Icc a' b')
  have hεn_pos : ∀ n : ℕ, 0 < ε₀ / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hεn_lt : ∀ n : ℕ, ε₀ / ((n : ℝ) + 1) < ε_max := fun n ↦
    lt_of_le_of_lt (div_le_self hε₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (half_lt_self hε_max_pos)
  have hsh_eq : ∀ n : ℕ,
      (ContDiffBump.shrinking (c := (0 : Vec3 × ℝ)) hε₀ n).normed volume ⋆[lsmul ℝ ℝ, volume] U₀ =
        spacetimeMollify (ε₀ / ((n : ℝ) + 1)) (hεn_pos n) U₀ := fun n ↦ by
    have hbump : (ContDiffBump.shrinking (c := (0 : Vec3 × ℝ)) hε₀ n) =
        spacetimeBump (ε₀ / ((n : ℝ) + 1)) (hεn_pos n) := by
      cases hs : ContDiffBump.shrinking (c := (0 : Vec3 × ℝ)) hε₀ n with
      | mk rIn' rOut' h1 h2 =>
        have hr1 : rIn' = (ε₀ / ((n : ℝ) + 1)) / 2 := by
          have h := (congrArg ContDiffBump.rIn hs).symm
          rw [ContDiffBump.rIn_shrinking] at h
          exact h.trans (div_mul_eq_div_div_swap ε₀ 2 ((n : ℝ) + 1))
        have hr2 : rOut' = ε₀ / ((n : ℝ) + 1) := by
          have h := (congrArg ContDiffBump.rOut hs).symm
          rwa [ContDiffBump.rOut_shrinking] at h
        subst hr1; subst hr2; rfl
    rw [hbump, spacetimeMollify_def]
  set fn : ℕ → Vec3 × ℝ → EuclideanSpace ℝ (Fin m) :=
    fun n ↦ spacetimeMollify (ε₀ / ((n : ℝ) + 1)) (hεn_pos n) U₀
  set L_lip : ℝ≥0 := ((2 * C₀) * N_U).toNNReal
  have hL_coe : (L_lip : ℝ) = (2 * C₀) * N_U := Real.coe_toNNReal _ (by positivity)
  have hfn_val : ∀ n, ∀ z ∈ K, ‖fn n z‖ ≤ (2 * C₀) * N_U := fun n z hz ↦ by
    have h := (hmoll_all _ (hεn_pos n) (hεn_lt n)).2.2.2.2 z.1 hz.1 z.2 hz.2
    linarith [norm_nonneg (fderiv ℝ (fun y ↦ fn n (y, z.2)) z.1),
      norm_nonneg (iteratedFDeriv ℝ 2 (fun y ↦ fn n (y, z.2)) z.1),
      norm_nonneg (deriv (fun s ↦ fn n (z.1, s)) z.2)]
  have hfn_lip : ∀ n, LipschitzOnWith L_lip (fn n) K := fun n ↦
    lipschitzOnWith_cylinder_of_slice_bounds hK_conv (hmoll_all _ (hεn_pos n) (hεn_lt n)).1
      (by positivity) fun z hz ↦ by
        have hc2 := (hmoll_all _ (hεn_pos n) (hεn_lt n)).2.2.2.2 z.1 hz.1 z.2 hz.2
        linarith [norm_nonneg (fn n z),
          norm_nonneg (iteratedFDeriv ℝ 2 (fun y ↦ fn n (y, z.2)) z.1)]
  let Fn : ℕ → C(K, EuclideanSpace ℝ (Fin m)) := fun n ↦
    ⟨fun z ↦ fn n z.1,
      ((hmoll_all _ (hεn_pos n) (hεn_lt n)).1.continuous).comp continuous_subtype_val⟩
  have hFn_equi : Equicontinuous fun n ↦ ⇑(Fn n) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun d ↦ (L_lip : ℝ) * d) ?_ _ fun x y n ↦
      (hfn_lip n).dist_le_mul x.1 x.2 y.1 y.2
    have hcont : Continuous fun d : ℝ ↦ (L_lip : ℝ) * d := continuous_const.mul continuous_id'
    simpa [mul_zero] using hcont.tendsto 0
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_cpt
  obtain ⟨g_lim, -, ψ_sub, hψ_mono, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hFn_equi fun z ↦
      ⟨closedBall 0 ((2 * C₀) * N_U), isCompact_closedBall _ _,
        fun n ↦ mem_closedBall_zero_iff.2 (hfn_val n z.1 z.2)⟩).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hunif := ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  have hU₀_loc : LocallyIntegrable U₀ volume := (mollify_l2_and_pde hε₀ hU_meas hU_int hWeak).1
  have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : Vec3 × ℝ)) hε₀)
    (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hε₀ n).le) hU₀_loc
  classical
  set V : Vec3 × ℝ → EuclideanSpace ℝ (Fin m) := fun z ↦ if hz : z ∈ K then g_lim ⟨z, hz⟩ else 0
  have hpt_tendsto : ∀ z (hz : z ∈ K),
      Tendsto (fun k ↦ fn (ψ_sub k) z) atTop (𝓝 (V z)) := fun z hz ↦ by
    simp only [V, hz, ↓reduceDIte]; exact hunif.tendsto_at ⟨z, hz⟩
  refine ⟨V, ?_, fun z hz ↦ le_of_tendsto ((hpt_tendsto z hz).norm)
    (Eventually.of_forall fun k ↦ hfn_val (ψ_sub k) z hz), fun z hz w hw ↦ ?_⟩
  · have hQ_sub_K : ball (0 : Vec3) r ×ˢ Ioo a' b' ⊆ K :=
      prod_mono ball_subset_closedBall Ioo_subset_Icc_self
    have hQ_sub_Ω : ball (0 : Vec3) r ×ˢ Ioo a' b' ⊆ Ω :=
      prod_mono (ball_subset_ball hrR.le) (Ioo_subset_Ioo haa'.le hb'b.le)
    filter_upwards [ae_restrict_of_ae hae_conv,
      ae_restrict_mem (isOpen_ball.prod isOpen_Ioo).measurableSet] with z hz_ae hzQ
    have hsub_ae : Tendsto (fun k ↦ fn (ψ_sub k) z) atTop (𝓝 (U₀ z)) :=
      (hz_ae.congr fun i ↦ congrFun (hsh_eq i) z).comp hψ_mono.tendsto_atTop
    have heq := tendsto_nhds_unique (hpt_tendsto z (hQ_sub_K hzQ)) hsub_ae
    rwa [show U₀ z = U z from indicator_of_mem (hQ_sub_Ω hzQ) U] at heq
  · refine le_of_tendsto (((hpt_tendsto z hz).sub (hpt_tendsto w hw)).norm)
      (Eventually.of_forall fun k ↦ ?_)
    have hlip := (hfn_lip (ψ_sub k)).dist_le_mul z hz w hw
    rwa [dist_eq_norm, hL_coe] at hlip

end Mollification

/-! ### Section 3: Classical Poisson Interior $C^1$ Recovery on 3D Balls -/

section PoissonRecovery

private lemma norm_newtonianKernel_convolution_le_of_tsupport_subset {R₁ R' R M_w : ℝ}
    (hR_sum : R₁ + R' ≤ 2 * R)
    (hG_int : IntegrableOn (TauCeti.newtonianKernel 3) (closedBall (0 : Vec3) (2 * R)) volume)
    {w : Vec3 → Vec3} (hw_ts : tsupport w ⊆ closedBall (0 : Vec3) R')
    (hw_le : ∀ y, ‖w y‖ ≤ M_w) :
    ∀ y ∈ closedBall (0 : Vec3) R₁,
      ‖(TauCeti.newtonianKernel 3 ⋆ w) y‖ ≤
        (∫ z in closedBall (0 : Vec3) (2 * R), ‖TauCeti.newtonianKernel 3 z‖) * M_w := by
  intro y hy
  have hsupp_sub : ∀ z, TauCeti.newtonianKernel 3 z • w (y - z) ≠ 0 →
      z ∈ closedBall (0 : Vec3) (2 * R) := fun z hne ↦ by
    have hw_nz : w (y - z) ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hyz : ‖y - z‖ ≤ R' := mem_closedBall_zero_iff.1 (hw_ts (subset_tsupport w hw_nz))
    have hy_n : ‖y‖ ≤ R₁ := mem_closedBall_zero_iff.1 hy
    have h1 := norm_sub_norm_le z y
    rw [norm_sub_rev] at h1
    rw [mem_closedBall_zero_iff]
    linarith
  rw [convolution_def]
  simp only [lsmul_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    fun z hz ↦ by_contra fun hne ↦ hz (hsupp_sub z hne)]
  exact (norm_integral_le_of_norm_le (hG_int.norm.mul_const M_w)
    (ae_of_all _ fun z ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hw_le (y - z)) (norm_nonneg _))).trans_eq
    (integral_mul_const _ _)

/-- **Classical Poisson interior $C^1$ recovery estimate on 3D balls.**
For `0 < r < R`, there exists `C > 0` (depending only on `r` and `R`) such that for every `C²`
map `u : ℝ³ → ℝ³` integrable on `ball 0 R` solving `-Δ u = f` on `ball 0 R` with `f` of class `C²`
satisfying `‖f‖ ≤ K` and `‖Df‖ ≤ K` on `closedBall 0 ((r + R) / 2)` (`K ≥ 0`), one has
`‖u x‖ + ‖fderiv ℝ u x‖ ≤ C * ((∫ y in ball 0 R, ‖u y‖) + K)` for all `x ∈ closedBall 0 r`.

The derivative bound `‖fderiv ℝ f y‖ ≤ K` is included so that the gradient of the localized
Newtonian potential can be estimated directly by differentiating under the convolution integral
against the locally integrable Newtonian kernel, avoiding singular-integral estimates. -/
theorem exists_ball_c1_bound_of_laplacian_eq {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C > 0, ∀ (u f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (K : ℝ),
      ContDiffOn ℝ 2 u (ball 0 R) →
      IntegrableOn u (ball 0 R) →
      ContDiffOn ℝ 2 f (ball 0 R) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R, -Δ u x = f x) →
      0 ≤ K →
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) ((r + R) / 2),
        ‖f y‖ ≤ K ∧ ‖fderiv ℝ f y‖ ≤ K) →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
        ‖u x‖ + ‖fderiv ℝ u x‖ ≤ C * ((∫ y in ball 0 R, ‖u y‖) + K) := by
  -- Step 1: Fix radii `0 < r < R₁ < R' < R`, smooth cutoff `χ`, and global constants.
  set R₁ : ℝ := (2 * r + R) / 3; set R' : ℝ := (r + R) / 2
  have hrR₁ : r < R₁ := by dsimp [R₁]; linarith
  have hR₁R' : R₁ < R' := by dsimp [R₁, R']; linarith
  have hR'R : R' < R := by dsimp [R']; linarith
  have hR₁R : R₁ < R := lt_trans hR₁R' hR'R
  have hR₁R'_sum : R₁ + R' ≤ 2 * R := by dsimp [R₁, R']; linarith
  let bx : ContDiffBump (0 : Vec3) := ⟨R₁, R', lt_trans hr hrR₁, hR₁R'⟩
  set χ : Vec3 → ℝ := ⇑bx
  have hχ_cd : ContDiff ℝ ∞ χ := bx.contDiff
  have hχ_cpt : HasCompactSupport χ := bx.hasCompactSupport
  obtain ⟨Mχ, hMχ⟩ := (hχ_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχ_cpt.fderiv ℝ)
  set Cχ : ℝ := max Mχ 0 + 1
  have hCχ_pos : 0 < Cχ := by have : 0 ≤ max Mχ 0 := le_max_right _ _; positivity
  have hG_loc : LocallyIntegrable (TauCeti.newtonianKernel 3) volume :=
    TauCeti.locallyIntegrable_newtonianKernel 3
  have hG_int : IntegrableOn (TauCeti.newtonianKernel 3) (closedBall 0 (2 * R)) volume :=
    hG_loc.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))
  set IG : ℝ := ∫ z in closedBall (0 : Vec3) (2 * R), ‖TauCeti.newtonianKernel 3 z‖
  have hIG_nn : 0 ≤ IG := setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ norm_nonneg _
  obtain ⟨Ch_nn, hCh⟩ := TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
    (E := Vec3) (F := Vec3) (μ := volume) 0 hrR₁
  set Ch : ℝ := (Ch_nn : ℝ); have hCh_nn : 0 ≤ Ch := Ch_nn.coe_nonneg
  set V₁ : ℝ := volume.real (ball (0 : Vec3) R₁); have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  set C_tot : ℝ := 2 * Ch + (1 + 2 * Ch * V₁ + 3 * Cχ) * IG + 1
  refine ⟨C_tot, by dsimp [C_tot]; positivity, fun u f K hu hu_int hf hpde hK hfK x hx ↦ ?_⟩
  -- Step 2: Construct Newtonian potential `v = Γ₃ ⋆ (χ • f)` and verify `u - v` is harmonic.
  set g : Vec3 → Vec3 := fun y ↦ χ y • f y
  have hχ_ts_R' : tsupport χ ⊆ closedBall 0 R' := bx.tsupport_eq.subset
  have hχ_ts_open : tsupport χ ⊆ ball 0 R := hχ_ts_R'.trans (closedBall_subset_ball hR'R)
  have hg_cd : ContDiff ℝ 2 g :=
    hf.contDiff_smul_of_tsupport_subset isOpen_ball (hχ_cd.of_le (by simp)).contDiffOn hχ_ts_open
  have hg_cpt : HasCompactSupport g := hχ_cpt.smul_right
  have hg_ts : tsupport g ⊆ closedBall 0 R' := (tsupport_smul_subset_left χ f).trans hχ_ts_R'
  set v : Vec3 → Vec3 := TauCeti.newtonianKernel 3 ⋆ g
  have hv_cd : ContDiff ℝ 2 v := TauCeti.contDiff_newtonianKernel_convolution hg_cd hg_cpt
  have hv_lap : Δ v = -g :=
    TauCeti.laplacian_newtonianKernel_convolution (n := 3) (by decide) (by decide) hg_cd hg_cpt
  have hh_harm : HarmonicOnNhd (u - v) (ball 0 R₁) := by
    have hsub : ball (0 : Vec3) R₁ ⊆ ball 0 R := ball_subset_ball hR₁R.le
    refine fun y hy ↦ ⟨(hu.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).sub hv_cd.contDiffAt, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    have hu_z : ContDiffAt ℝ 2 u z := hu.contDiffAt (isOpen_ball.mem_nhds (hsub hz))
    have hχ1 : χ z = 1 := bx.one_of_mem_closedBall (ball_subset_closedBall hz)
    rw [hu_z.laplacian_sub hv_cd.contDiffAt, neg_eq_iff_eq_neg.1 (hpde z (hsub hz)),
      congrFun hv_lap z]
    simp [g, hχ1]
  -- Step 3: Bound `v` and `Dv` via convolution, then combine with harmonic interior `L¹` control.
  have hg_norm : ∀ y, ‖g y‖ ≤ K := fun y ↦ by
    by_cases hy : y ∈ tsupport χ
    · rw [norm_smul, Real.norm_of_nonneg bx.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) bx.le_one).trans (hfK y (hχ_ts_R' hy)).1
    · simp [g, image_eq_zero_of_notMem_tsupport hy, hK]
  have hv_le : ∀ y ∈ closedBall (0 : Vec3) R₁, ‖v y‖ ≤ IG * K :=
    norm_newtonianKernel_convolution_le_of_tsupport_subset hR₁R'_sum hG_int hg_ts hg_norm
  have hdv_le : ∀ y ∈ closedBall (0 : Vec3) r, ‖fderiv ℝ v y‖ ≤ (3 * Cχ * IG) * K := fun y hy ↦ by
    refine (clm_opNorm_le_sum_e3 _).trans ?_
    calc ∑ i : Fin 3, ‖fderiv ℝ v y (e3 i)‖
        ≤ ∑ _ : Fin 3, IG * (Cχ * K) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hg_cpt.fderiv_convolution_right_apply (lsmul ℝ ℝ) hG_loc (hg_cd.of_le (by norm_num))]
          refine norm_newtonianKernel_convolution_le_of_tsupport_subset hR₁R'_sum hG_int
            ((tsupport_fderiv_apply_subset ℝ (e3 i)).trans hg_ts) (fun z ↦ ?_)
            y (closedBall_subset_closedBall hrR₁.le hy)
          by_cases hz : z ∈ tsupport χ
          · have hfz : DifferentiableAt ℝ f z :=
              (hf.contDiffAt (isOpen_ball.mem_nhds (hχ_ts_open hz))).differentiableAt (by norm_num)
            have hprod : HasFDerivAt g (χ z • fderiv ℝ f z + (fderiv ℝ χ z).smulRight (f z)) z :=
              ((hχ_cd.differentiable (by simp) z).hasFDerivAt).smul hfz.hasFDerivAt
            rw [hprod.fderiv]; simp only [add_apply, smulRight_apply, smul_apply]
            have hdχ : ‖fderiv ℝ χ z (e3 i)‖ ≤ max Mχ 0 :=
              ((fderiv ℝ χ z).le_opNorm (e3 i)).trans
                (by rw [norm_e3, mul_one]; exact (hMχ z).trans (le_max_left _ _))
            have h1 : ‖fderiv ℝ χ z (e3 i) • f z‖ ≤ max Mχ 0 * K := by
              rw [norm_smul]
              exact mul_le_mul hdχ (hfK z (hχ_ts_R' hz)).1 (norm_nonneg _) (le_max_right _ _)
            have h2 : ‖χ z • fderiv ℝ f z (e3 i)‖ ≤ K := by
              rw [norm_smul, Real.norm_of_nonneg bx.nonneg]
              exact (mul_le_of_le_one_left (norm_nonneg _) bx.le_one).trans
                (((fderiv ℝ f z).le_opNorm (e3 i)).trans
                  (by rw [norm_e3, mul_one]; exact (hfK z (hχ_ts_R' hz)).2))
            exact (norm_add_le _ _).trans (by dsimp [Cχ]; linarith)
          · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz ((tsupport_smul_subset_left χ f) h)),
              zero_apply, norm_zero]; positivity
      _ = (3 * Cχ * IG) * K := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
  have hu_int_R₁ : IntegrableOn u (ball 0 R₁) := hu_int.mono_set (ball_subset_ball hR₁R.le)
  have hv_int_R₁ : IntegrableOn v (ball 0 R₁) :=
    (hv_cd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₁)).mono_set
      ball_subset_closedBall
  have hh_est := hCh hh_harm (hu_int_R₁.sub hv_int_R₁) x hx
  have hint_sub_le : ∫ z in ball 0 R₁, ‖(u - v) z‖ ≤ (∫ y in ball 0 R, ‖u y‖) + V₁ * (IG * K) := by
    have h1 : ∫ z in ball 0 R₁, ‖(u - v) z‖ ≤
        (∫ z in ball 0 R₁, ‖u z‖) + ∫ z in ball 0 R₁, ‖v z‖ := by
      rw [← integral_add hu_int_R₁.norm hv_int_R₁.norm]
      exact setIntegral_mono_on (hu_int_R₁.sub hv_int_R₁).norm (hu_int_R₁.norm.add hv_int_R₁.norm)
        measurableSet_ball fun z _ ↦ norm_sub_le (u z) (v z)
    have h2 : ∫ z in ball 0 R₁, ‖u z‖ ≤ ∫ y in ball 0 R, ‖u y‖ :=
      setIntegral_mono_set hu_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Eventually.of_forall (ball_subset_ball hR₁R.le))
    have h3 : ∫ z in ball 0 R₁, ‖v z‖ ≤ V₁ * (IG * K) :=
      (setIntegral_mono_on hv_int_R₁.norm (integrableOn_const measure_ball_ne_top)
        measurableSet_ball fun z hz ↦ hv_le z (ball_subset_closedBall hz)).trans_eq
        (by rw [setIntegral_const, smul_eq_mul])
    linarith
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hx))).differentiableAt
      (by norm_num)
  have hv_diff : DifferentiableAt ℝ v x := hv_cd.differentiable (by norm_num) x
  have hu_x_le : ‖u x‖ ≤ Ch * ((∫ y in ball 0 R, ‖u y‖) + V₁ * (IG * K)) + IG * K := by
    rw [show u x = (u - v) x + v x by simp]
    exact (norm_add_le _ _).trans (add_le_add
      (hh_est.1.trans (mul_le_mul_of_nonneg_left hint_sub_le hCh_nn))
      (hv_le x (closedBall_subset_closedBall hrR₁.le hx)))
  have hdu_x_le : ‖fderiv ℝ u x‖ ≤
      Ch * ((∫ y in ball 0 R, ‖u y‖) + V₁ * (IG * K)) + (3 * Cχ * IG) * K := by
    rw [show fderiv ℝ u x = fderiv ℝ (u - v) x + fderiv ℝ v x by
      rw [fderiv_sub hu_diff hv_diff]; abel]
    exact (norm_add_le _ _).trans (add_le_add
      (hh_est.2.trans (mul_le_mul_of_nonneg_left hint_sub_le hCh_nn)) (hdv_le x hx))
  set IU : ℝ := ∫ y in ball 0 R, ‖u y‖
  have hIU_nn : 0 ≤ IU := setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
  calc ‖u x‖ + ‖fderiv ℝ u x‖
      ≤ 2 * Ch * IU + ((1 + 2 * Ch * V₁ + 3 * Cχ) * IG) * K := by linarith
    _ ≤ C_tot * (IU + K) := by
        dsimp only [C_tot]; have : 0 ≤ (1 + 2 * Ch * V₁ + 3 * Cχ) * IG := by positivity
        nlinarith

end PoissonRecovery

/-! ### Section 4: Heat-Sine Illustration and Interior Shrinking Sharpness -/

/- Positive heat-sine illustration: `U(x, t) = exp(-t) • single 0 (sin (x 0))` solves the
constant-coefficient parabolic equation `∂_t U - Δ_x U = 0` (`A = 0`) both classically and
distributionally on `ball 0 1 ×ˢ Ioo 0 1`, with strictly positive `L²` norm and spatial
derivative norm. -/
example :
    let U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ Real.exp (-z.2) • EuclideanSpace.single 0 (Real.sin (z.1 0))
    ContDiffOn ℝ ∞ U (ball 0 1 ×ˢ Ioo 0 1) ∧
      IntegrableOn (fun z ↦ ‖U z‖ ^ 2) (ball 0 1 ×ˢ Ioo 0 1) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Ioo (0 : ℝ) 1,
        deriv (fun s ↦ U (z.1, s)) z.2 - Δ (fun y ↦ U (y, z.2)) z.1 -
          ∑ ℓ : Fin 3, (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
            (fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (EuclideanSpace.single ℓ 1)) = 0) ∧
      (∀ φ : 𝓓(⟨ball 0 1 ×ˢ Ioo 0 1, isOpen_ball.prod isOpen_Ioo⟩, ℝ),
        ∫ z, ((deriv (fun s ↦ φ (z.1, s)) z.2 +
            Δ (fun y ↦ (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (y, z.2)) z.1) • U z -
          ∑ ℓ : Fin 3,
            fderiv ℝ (fun y ↦ (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (y, z.2)) z.1
              (EuclideanSpace.single ℓ 1) •
              (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (U z)) = 0) ∧
      (0 < ∫ z in ball 0 1 ×ˢ Ioo 0 1, ‖U z‖ ^ 2) ∧
      (0 < ‖fderiv ℝ (fun y ↦ U (y, (1 / 2 : ℝ))) 0‖) := by
  let L₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))
  have hL₁_apply : ∀ c : ℝ, L₁ c = EuclideanSpace.single 0 c := fun c ↦ by
    ext i; fin_cases i; simp [L₁]
  let P₀ : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  set U : Vec3 × ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ Real.exp (-z.2) • EuclideanSpace.single 0 (Real.sin (z.1 0))
  have hU_eq : U = fun z ↦ L₁ (Real.exp (-z.2) * Real.sin (P₀ z.1)) := by
    funext z; rw [← smul_eq_mul, map_smul, hL₁_apply]; rfl
  have hU_cd : ContDiff ℝ ∞ U := by
    rw [hU_eq]
    exact L₁.contDiff.comp ((Real.contDiff_exp.comp contDiff_snd.neg).mul
      (Real.contDiff_sin.comp (P₀.contDiff.comp contDiff_fst)))
  have hU_int : IntegrableOn (fun z ↦ ‖U z‖ ^ 2) (ball 0 1 ×ˢ Ioo 0 1) :=
    ((hU_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : Vec3) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
      (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  have hfd_sin : ∀ x : Vec3, HasFDerivAt (fun y : Vec3 ↦ Real.sin (P₀ y))
      (Real.cos (P₀ x) • P₀) x := fun x ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (P₀ x)).comp_hasFDerivAt x P₀.hasFDerivAt
  have hfd_cos : ∀ x : Vec3, HasFDerivAt (fun y : Vec3 ↦ Real.cos (P₀ y))
      ((-Real.sin (P₀ x)) • P₀) x := fun x ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (P₀ x)).comp_hasFDerivAt x P₀.hasFDerivAt
  have hPDE : ∀ z ∈ ball (0 : Vec3) 1 ×ˢ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ U (z.1, s)) z.2 - Δ (fun y ↦ U (y, z.2)) z.1 -
        ∑ ℓ : Fin 3, (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
          (fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (EuclideanSpace.single ℓ 1)) = 0 := by
    intro z _
    have hdt : deriv (fun s ↦ U (z.1, s)) z.2 = L₁ (-Real.exp (-z.2) * Real.sin (P₀ z.1)) := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * Real.sin (P₀ z.1))
          (-Real.exp (-z.2) * Real.sin (P₀ z.1)) z.2 := by
        simpa using (((Real.hasDerivAt_exp (-z.2)).comp z.2 (hasDerivAt_id' z.2).neg).mul_const
          (Real.sin (P₀ z.1)))
      simpa only [Function.comp_def, hU_eq, neg_mul, map_neg] using
        (L₁.hasFDerivAt.comp_hasDerivAt z.2 hd1).deriv
    have hsin_cd2 : ContDiff ℝ 2 (fun y : Vec3 ↦ Real.sin (P₀ y)) :=
      (Real.contDiff_sin (n := 2)).comp P₀.contDiff
    have hlap_sin : Δ (fun y : Vec3 ↦ Real.sin (P₀ y)) z.1 = -Real.sin (P₀ z.1) := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        ((hsin_cd2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z.1)]
      have hdir : ∀ i : Fin 3,
          fderiv ℝ (fun y : Vec3 ↦ fderiv ℝ (fun y' : Vec3 ↦ Real.sin (P₀ y')) y
            (EuclideanSpace.basisFun (Fin 3) ℝ i)) z.1 (EuclideanSpace.basisFun (Fin 3) ℝ i) =
          if i = 0 then -Real.sin (P₀ z.1) else 0 := fun i ↦ by
        have hfun : (fun y : Vec3 ↦ fderiv ℝ (fun y' : Vec3 ↦ Real.sin (P₀ y')) y
            (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
            fun y ↦ Real.cos (P₀ y) * P₀ (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
          funext y; rw [(hfd_sin y).fderiv]; simp
        rw [hfun, ((hfd_cos z.1).mul_const (P₀ (EuclideanSpace.basisFun (Fin 3) ℝ i))).fderiv]
        fin_cases i <;> simp [P₀, EuclideanSpace.basisFun_apply]
      simp_rw [hdir]; simp
    have hlap : Δ (fun y ↦ U (y, z.2)) z.1 = L₁ (-Real.exp (-z.2) * Real.sin (P₀ z.1)) := by
      let L_exp : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := Real.exp (-z.2) • L₁
      have hslice_L : (fun y : Vec3 ↦ U (y, z.2)) = L_exp ∘ fun y ↦ Real.sin (P₀ y) := by
        funext y; rw [hU_eq]; simp [L_exp, ← smul_eq_mul, map_smul]
      rw [hslice_L, hsin_cd2.contDiffAt.laplacian_CLM_comp_left (l := L_exp),
        Function.comp_apply, hlap_sin]
      simp [L_exp, ← smul_eq_mul, map_smul]
    simp [hdt, hlap]
  have hWeak := classical_constCoeffDrift_implies_weak _ hU_cd.contDiffOn hPDE
  have hpos_l2 : 0 < ∫ z in ball (0 : Vec3) 1 ×ˢ Ioo (0 : ℝ) 1, ‖U z‖ ^ 2 := by
    set z₀ : Vec3 × ℝ := ((1 / 2 : ℝ) • e3 0, (1 / 2 : ℝ))
    have hz₀_mem : z₀ ∈ ball (0 : Vec3) 1 ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨mem_ball_zero_iff.2 (by rw [norm_smul, norm_e3, mul_one]; norm_num),
        by norm_num, by norm_num⟩
    have hsin_ne : Real.sin (2⁻¹ : ℝ) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])).ne'
    have hz₀_pos : 0 < ‖U z₀‖ ^ 2 := sq_pos_of_pos <| norm_pos_iff.2 <| by
      simp only [U, z₀, ne_eq, smul_eq_zero, (Real.exp_pos _).ne', false_or]
      exact fun h0 ↦ hsin_ne
        (by simpa [e3] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0)
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hU_int).2 <| by
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1
          (((hU_cd.continuous.norm.pow 2).isOpen_preimage (Ioi 0) isOpen_Ioi).inter
            (isOpen_ball.prod isOpen_Ioo)) z₀ ⟨hz₀_pos, hz₀_mem⟩
        exact lt_of_lt_of_le (measure_ball_pos volume z₀ hδ)
          (measure_mono fun y hy ↦ ⟨ne_of_gt (hsub hy).1, (hsub hy).2⟩)
  have hpos_c1 : 0 < ‖fderiv ℝ (fun y : Vec3 ↦ U (y, (1 / 2 : ℝ))) 0‖ := by
    have hd0 : HasFDerivAt (fun y : Vec3 ↦ Real.exp (-(1 / 2 : ℝ)) * Real.sin (P₀ y))
        ((Real.exp (-(1 / 2 : ℝ)) * Real.cos (P₀ 0)) • P₀) 0 :=
      ((hfd_sin 0).const_mul (Real.exp (-(1 / 2 : ℝ)))).congr_fderiv (by ext v; simp)
    have hd : HasFDerivAt (fun y : Vec3 ↦ U (y, (1 / 2 : ℝ)))
        (L₁.comp ((Real.exp (-(1 / 2 : ℝ)) * Real.cos (P₀ 0)) • P₀)) 0 := by
      rw [show (fun y : Vec3 ↦ U (y, (1 / 2 : ℝ))) =
        fun y ↦ L₁ (Real.exp (-(1 / 2 : ℝ)) * Real.sin (P₀ y)) by funext y; rw [hU_eq]]
      exact L₁.hasFDerivAt.comp (0 : Vec3) hd0
    rw [hd.fderiv]
    set L_der := L₁.comp ((Real.exp (-(1 / 2 : ℝ)) * Real.cos (P₀ 0)) • P₀)
    have hval : L_der (e3 0) = EuclideanSpace.single 0 (Real.exp (-(1 / 2 : ℝ))) := by
      have hp0 : P₀ 0 = 0 := map_zero P₀
      have hp1 : P₀ (e3 0) = 1 := by simp [P₀, e3]
      simp only [L_der, ContinuousLinearMap.comp_apply, smul_apply, hp0, hp1, Real.cos_zero,
        smul_eq_mul, mul_one, hL₁_apply]
    have hpos_val : 0 < ‖L_der (e3 0)‖ := norm_pos_iff.2 fun h0 ↦
      (Real.exp_pos (-(1 / 2 : ℝ))).ne'
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hval.symm.trans h0))
    have hle := L_der.le_opNorm (e3 0); rw [norm_e3, mul_one] at hle
    exact lt_of_lt_of_le hpos_val hle
  exact ⟨hU_cd.contDiffOn, hU_int, hPDE, hWeak, hpos_l2, hpos_c1⟩

/-- **Sharpness of interior shrinking ($r < R$) for Poisson / harmonic $C^1$ bounds.**
On `ball 0 R` (`R > 0`), there is NO finite constant `C > 0` bounding `‖fderiv ℝ u x‖` uniformly
for all `x ∈ ball 0 R` by `C * ∫ y in ball 0 R, ‖u y‖` across harmonic polynomials `u` (`-Δ u = 0`).
Tested via the harmonic family `u_k(x) = Re ((x_0 + i x_1)^k) / R^k • e_0`. -/
theorem not_exists_unshrunk_ball_c1_bound_of_harmonic {R : ℝ} (hR : 0 < R) :
    ¬ ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ 2 u (ball 0 R) →
      IntegrableOn u (ball 0 R) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R, -Δ u x = 0) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        ‖fderiv ℝ u x‖ ≤ C * ∫ y in ball 0 R, ‖u y‖ := by
  -- Step 1: Set up the harmonic polynomial family `u_k(x) = Re((x₀ + i x₁)^k) / R^k • e₀`.
  rintro ⟨C, hC_pos, hC⟩
  let P₀ : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₁ : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let Φ : Vec3 →L[ℝ] ℂ := Complex.ofRealCLM.comp P₀ + (Complex.I • Complex.ofRealCLM.comp P₁)
  let E₀ : ℝ →L[ℝ] Vec3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (e3 0)
  have hΦ_apply : ∀ x : Vec3, Φ x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := fun x ↦ by
    simp [Φ, P₀, P₁]
  have hΦ_norm : ∀ x : Vec3, ‖Φ x‖ ≤ ‖x‖ := fun x ↦ by
    have hsq : ‖Φ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hΦ_apply, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (x 2)]
    nlinarith [norm_nonneg (Φ x), norm_nonneg x]
  set V_R : ℝ := volume.real (ball (0 : Vec3) R)
  have hVR_pos : 0 < V_R := Metric.measureReal_ball_pos volume 0 hR
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * R * C * V_R + 1)
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp only [Nat.cast_zero] at hk; linarith [show 0 < 2 * R * C * V_R + 1 by positivity]
    · omega
  set u : Vec3 → Vec3 := fun x ↦ E₀ (((Φ x ^ k).re) / R ^ k)
  have hpow_cd : ContDiff ℝ ∞ (fun x : Vec3 ↦ Φ x ^ k) := Φ.contDiff.pow k
  have hu_cd : ContDiff ℝ ∞ u :=
    E₀.contDiff.comp ((Complex.reCLM.contDiff.comp hpow_cd).div_const (R ^ k))
  have hu_int : IntegrableOn u (ball 0 R) :=
    ((hu_cd.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall)
  -- Step 2: Verify `Δ u_k = 0` on `B_R(0)` and bound `∫_{B_R(0)} ‖u_k‖ ≤ |B_R(0)|`.
  have hfd_pow : ∀ (m : ℕ) (x : Vec3),
      HasFDerivAt (fun y : Vec3 ↦ Φ y ^ m) (((m : ℂ) * Φ x ^ (m - 1)) • Φ) x := fun m x ↦
    (((hasDerivAt_pow m (Φ x)).hasFDerivAt.restrictScalars ℝ).comp x Φ.hasFDerivAt).congr_fderiv
      (by ext v; simp [mul_comm])
  have hlap_pow : ∀ x : Vec3, Δ (fun y : Vec3 ↦ Φ y ^ k) x = 0 := fun x ↦ by
    have hcd2 : ContDiff ℝ 2 (fun y : Vec3 ↦ Φ y ^ k) := hpow_cd.of_le (by simp)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
      ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)]
    have hdir : ∀ i : Fin 3,
        fderiv ℝ (fun y : Vec3 ↦ fderiv ℝ (fun y' : Vec3 ↦ Φ y' ^ k) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * Φ x ^ (k - 2)) *
          (Φ (EuclideanSpace.basisFun (Fin 3) ℝ i)) ^ 2 := fun i ↦ by
      have h1 : (fun y : Vec3 ↦ fderiv ℝ (fun y' : Vec3 ↦ Φ y' ^ k) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
          fun y ↦ ((k : ℂ) * Φ y ^ (k - 1)) * Φ (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
        funext y; rw [(hfd_pow k y).fderiv]; simp [mul_assoc]
      rw [h1]
      let hmulL : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ (k : ℂ)
        (Φ (EuclideanSpace.basisFun (Fin 3) ℝ i))
      have hd2 : HasFDerivAt
          (fun y : Vec3 ↦ ((k : ℂ) * Φ y ^ (k - 1)) * Φ (EuclideanSpace.basisFun (Fin 3) ℝ i))
          ((((k : ℂ) * (((k - 1 : ℕ) : ℂ) * Φ x ^ (k - 1 - 1))) *
            Φ (EuclideanSpace.basisFun (Fin 3) ℝ i)) • Φ) x :=
        (hmulL.hasFDerivAt.comp x (hfd_pow (k - 1) x)).congr_fderiv (by
          ext v; simp only [hmulL, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.mulLeftRight_apply, smul_apply, smul_eq_mul]; ring)
      rw [hd2.fderiv]; simp only [smul_apply, smul_eq_mul, Nat.sub_sub]; ring
    simp_rw [hdir, Fin.sum_univ_three]
    have hb : ∀ j : Fin 3, Φ (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        if j = 0 then 1 else if j = 1 then Complex.I else 0 := fun j ↦ by
      fin_cases j <;> simp [hΦ_apply, EuclideanSpace.basisFun_apply]
    simp only [hb, ↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq, Complex.I_sq]; ring
  let L_out : ℂ →L[ℝ] Vec3 := ((R ^ k)⁻¹ • E₀).comp Complex.reCLM
  have hu_L : u = L_out ∘ fun x ↦ Φ x ^ k := by
    funext x; simp [u, L_out, div_eq_mul_inv, mul_comm, ← map_smul]
  have hu_harm : ∀ x ∈ ball (0 : Vec3) R, -Δ u x = 0 := fun x _ ↦ by
    rw [hu_L, ((hpow_cd.of_le (by simp)).contDiffAt).laplacian_CLM_comp_left (l := L_out),
      Function.comp_apply, hlap_pow x, map_zero, neg_zero]
  have hu_l1 : ∫ y in ball 0 R, ‖u y‖ ≤ V_R :=
    (setIntegral_mono_on (g := fun _ ↦ (1 : ℝ)) hu_int.norm
      (integrableOn_const measure_ball_ne_top) measurableSet_ball fun y hy ↦ by
        have hnorm_u : ‖u y‖ = |((Φ y ^ k).re)| / R ^ k := by
          simp only [u, E₀, smulRight_apply, id_apply, norm_smul, norm_e3, mul_one,
            Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hR k)]
        rw [hnorm_u, div_le_one (pow_pos hR k)]
        exact (Complex.abs_re_le_norm _).trans ((norm_pow _ k).le.trans
          (pow_le_pow_left₀ (norm_nonneg _) ((hΦ_norm y).trans (mem_ball_zero_iff.1 hy).le)
            k))).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_one])
  -- Step 3: Evaluate `‖D u_k(x₀)‖` at `x₀ = 2^{-1/k} R e₀` to contradict the putative bound.
  set t₀ : ℝ := ((1 : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by norm_num) _
  have ht₀_lt : t₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  set x₀ : Vec3 := (t₀ * R) • e3 0
  have hx₀_mem : x₀ ∈ ball (0 : Vec3) R := mem_ball_zero_iff.2 (by
    rw [norm_smul, norm_e3, mul_one, Real.norm_of_nonneg (by positivity)]; nlinarith)
  have hpow_t₀ : (1 : ℝ) / 2 ≤ t₀ ^ (k - 1) := by
    have h1 : t₀ ^ k = (1 : ℝ) / 2 := by
      rw [← Real.rpow_natCast, show t₀ = ((1 : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ)) from rfl,
        ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0),
        Real.rpow_one]
    have hle : t₀ ^ k ≤ t₀ ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg ht₀_pos.le _) ht₀_lt.le
    linarith
  have hd_u : HasFDerivAt u (L_out.comp (((k : ℂ) * Φ x₀ ^ (k - 1)) • Φ)) x₀ := by
    rw [hu_L]; exact L_out.hasFDerivAt.comp x₀ (hfd_pow k x₀)
  have hval_e0 : fderiv ℝ u x₀ (e3 0) = (((k : ℝ) * t₀ ^ (k - 1)) / R) • e3 0 := by
    rw [hd_u.fderiv]
    have hΦ_x₀ : Φ x₀ = ((t₀ * R : ℝ) : ℂ) := by simp [x₀, hΦ_apply, e3]
    have hb0 : Φ (e3 0) = 1 := by simp [hΦ_apply, e3]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hΦ_x₀, hb0, smul_eq_mul, mul_one,
      L_out, E₀, smulRight_apply, id_apply]
    have hre : (((k : ℂ) * ((t₀ * R : ℝ) : ℂ) ^ (k - 1))).re = (k : ℝ) * (t₀ * R) ^ (k - 1) := by
      norm_cast
    simp only [Complex.reCLM_apply, hre, smul_smul]; congr 1
    have hk_eq : R ^ k = R ^ (k - 1) * R := by conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
    rw [mul_pow, hk_eq]; field_simp [hR.ne', (pow_pos hR (k - 1)).ne']
  have hnorm_du : ((k : ℝ) / (2 * R)) ≤ ‖fderiv ℝ u x₀‖ := by
    have hle := (fderiv ℝ u x₀).le_opNorm (e3 0)
    rw [norm_e3, mul_one, hval_e0, norm_smul, norm_e3, mul_one,
      Real.norm_of_nonneg (by positivity)] at hle
    refine (?_ : (k : ℝ) / (2 * R) ≤ ((k : ℝ) * t₀ ^ (k - 1)) / R).trans hle
    calc (k : ℝ) / (2 * R) = ((k : ℝ) * ((1 : ℝ) / 2)) / R := by ring
      _ ≤ ((k : ℝ) * t₀ ^ (k - 1)) / R :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_t₀ (Nat.cast_nonneg k)) hR.le
  have hub := (hC u ((hu_cd.of_le (by simp)).contDiffOn) hu_int hu_harm x₀ hx₀_mem).trans
    (mul_le_mul_of_nonneg_left hu_l1 hC_pos.le)
  have hcontra := hnorm_du.trans hub
  rw [div_le_iff₀ (by positivity)] at hcontra
  linarith

end PaperLib.PDE.Parabolic
