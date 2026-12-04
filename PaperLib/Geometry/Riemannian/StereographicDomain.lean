/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import PaperLib.Analysis.PDE.WeightedDirichletSpectrum
import PaperLib.Geometry.Riemannian.DomainPoisson
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Equatorial Stereographic Dirichlet Spectral Resolution on Smooth Spherical Domains

- `lem:sdd:exterior-pole` -> `SphericalDirichlet.exists_exterior_pole_of_defining`,
  `SphericalDirichlet.not_exists_exterior_pole_univ`
- `def:sdd:stereo-weights` -> `SphericalDirichlet.stereoConformalFactor`,
  `SphericalDirichlet.stereoWeightRho`, `SphericalDirichlet.stereoWeightSigma`
- `lem:sdd:mgradient-pullback` -> `SphericalDirichlet.inner_mgradient_equatorialStereoInv`
- `thm:sdd:stereographic-eigenbasis` ->
  `SphericalDirichlet.exists_stereographic_dirichlet_eigenbasis`

Given a smooth connected open domain `Ω ⊆ Sⁿ` (`1 ≤ n`, `n = d + 1` in ambient dimension `n + 1`)
with nonempty boundary and smooth local defining functions whose round gradients are nonzero along
`frontier Ω`, this module constructs a complete `L²(Ω, vol_{Sⁿ})`-orthonormal Dirichlet
Laplace–Beltrami eigenbasis with strictly positive ground state and simple principal eigenvalue:

1. **Exterior stereographic pole** (`SphericalDirichlet.exists_exterior_pole_of_defining`): if
   `closure Ω = Sⁿ`, then any defining function at `q ∈ frontier Ω` vanishes at `q` and is
   nonnegative near `q`, forcing `∇_{Sⁿ} ψ(q) = 0`; hence there exists `z ∈ Sⁿ \ closure Ω`.
2. **Conformal metric, volume, and gradient pullback** (`SphericalDirichlet.stereoWeightSigma`,
   `SphericalDirichlet.stereoWeightRho`, `SphericalDirichlet.inner_mgradient_equatorialStereoInv`):
   pulling back `Ω` along `Φ = equatorialStereoInv n z : ℝⁿ → Sⁿ \ {z}` produces a nonempty bounded
   open Euclidean domain `Ω̃ = Φ ⁻¹' Ω` with smooth defining functions and converts the round
   Dirichlet problem `Δ_{Sⁿ} m = -λ m` into the weighted divergence-form eigenvalue problem
   `-div(σ ∇u) = λ ρ u` with `ρ(y) = (2 / (1 + ‖y‖²))ⁿ` and `σ(y) = ρ(y) · (2 / (1 + ‖y‖²))⁻²`.
3. **Smooth pushforward, Green's identity, and Parseval completeness**: combining
   `EllipticPDE.exists_weighted_dirichlet_eigenbasis`,
   `EllipticPDE.exists_contDiffOn_and_abs_le_of_weighted_eigen`, and
   `EllipticPDE.tendsto_zero_frontier_of_defining` with Green's first identity on `Sⁿ`
   (`TauCeti.Manifold.integral_mul_laplaceBeltrami`) yields `m_j ∈ C^∞(Ω) ∩ C⁰(closure Ω)` solving
   `Δ_{Sⁿ} m_j = -λ_j m_j` pointwise on `Ω`, `L²(Ω)`-orthonormality, and Parseval's identity.
4. **Principal positivity and simplicity**
   (`SphericalDirichlet.exists_stereographic_dirichlet_eigenbasis`): applying
   `EllipticPDE.posPart_isPrincipalEigenfunction` and the strong minimum principle
   `TauCeti.Manifold.eq_zero_of_isPreconnected_of_nonneg_of_laplaceBeltrami_le` on connected `Ω`
   shows that every nonzero `λ₀`-eigenfunction has strict constant sign on `Ω`, yielding `0 < m₀`
   on `Ω` (after sign normalization) and `λ₀ < λ₁` by `L²(Ω)`-orthogonality.
-/

public section

noncomputable section

open Bornology Bundle EllipticPDE Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module Set TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal Topology

namespace SphericalDirichlet

private lemma ite_of_true {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_of_false {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma eq_of_continuousOn_of_ae_eq {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U)
    {h₁ h₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh₁ : ContinuousOn h₁ U) (hh₂ : ContinuousOn h₂ U)
    (hae : ∀ᵐ y ∂volume.restrict U, h₁ y = h₂ y) :
    ∀ y ∈ U, h₁ y = h₂ y := by
  intro y₀ hy₀
  by_contra hne
  let S : Set (EuclideanSpace ℝ (Fin (d + 1))) := {y ∈ U | h₁ y - h₂ y ≠ 0}
  have hS_open : IsOpen S := (hh₁.sub hh₂).isOpen_inter_preimage hU isOpen_ne
  have hpos : 0 < volume S := hS_open.measure_pos volume ⟨y₀, hy₀, sub_ne_zero.mpr hne⟩
  have hsub : S ⊆ U := fun _ hy ↦ hy.1
  have hsub_ne : S ⊆ {x | ¬ h₁ x = h₂ x} := fun _ hy h0 ↦ hy.2 (sub_eq_zero.mpr h0)
  have hzero : volume S = 0 :=
    (Measure.restrict_eq_self volume hsub).symm.trans
      (measure_mono_null hsub_ne (ae_iff.mp hae))
  exact hpos.ne' hzero

/-! ### Section 1: Existence of an Exterior Pole and Stereographic Conformal Weights -/

section ExteriorPoleAndWeights

/-- Every open domain `Ω ⊆ Sⁿ` (`1 ≤ n`) with nonempty boundary and smooth local defining functions
having nonvanishing round gradient omits at least one point `z ∈ Sⁿ` from `closure Ω`. -/
theorem exists_exterior_pole_of_defining
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] {Ω : Set (sphere (0 : E) 1)}
    (hopen : IsOpen Ω) (hfront : (frontier Ω).Nonempty)
    (hdef : ∀ q ∈ frontier Ω, ∃ U : Set (sphere (0 : E) 1), IsOpen U ∧ q ∈ U ∧
      ∃ ψ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ ∧
        mgradient (𝓡 n) ψ q ≠ 0 ∧ ∀ p ∈ U, p ∈ Ω ↔ 0 < ψ p) :
    ∃ z : sphere (0 : E) 1, z ∉ closure Ω := by
  by_contra! hcl
  obtain ⟨q, hq⟩ := hfront
  obtain ⟨U, hU_open, hqU, ψ, hψ, hgrad_ne, hiff⟩ := hdef q hq
  have hq_not_Ω : q ∉ Ω := by
    have hint : interior Ω = Ω := hopen.interior_eq
    exact fun hqΩ ↦ hq.2 (hint.symm ▸ hqΩ)
  have hψq_le : ψ q ≤ 0 := not_lt.mp ((hiff q hqU).not.mp hq_not_Ω)
  have hψ_nn : ∀ p ∈ U, 0 ≤ ψ p := fun p hpU ↦ by
    by_contra hneg
    have hlt : ψ p < 0 := not_le.mp hneg
    have hV_open : IsOpen (U ∩ ψ ⁻¹' Iio 0) :=
      hU_open.inter (isOpen_Iio.preimage hψ.continuous)
    obtain ⟨x, ⟨hxU, hx_lt⟩, hxΩ⟩ :=
      _root_.mem_closure_iff.mp (hcl p) (U ∩ ψ ⁻¹' Iio 0) hV_open ⟨hpU, hlt⟩
    exact lt_irrefl (0 : ℝ) (((hiff x hxU).mp hxΩ).trans hx_lt)
  have hψq0 : ψ q = 0 := le_antisymm hψq_le (hψ_nn q hqU)
  have hmin : IsLocalMin ψ q := by
    filter_upwards [hU_open.mem_nhds hqU] with p hpU
    rw [hψq0]
    exact hψ_nn p hpU
  exact hgrad_ne (mgradient_eq_zero_iff.mpr
    (mem_criticalPoints.mp (hmin.mem_criticalPoints (I := 𝓡 n))))

/-- Conformal factor `ω(y) = 2 / (1 + ‖y‖²)` of equatorial stereographic coordinates. -/
def stereoConformalFactor (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  2 / (1 + ‖y‖ ^ 2)

/-- Stereographic volume density `ρ(y) = (2 / (1 + ‖y‖²))^{d+1}` on `ℝ^{d+1}`. -/
def stereoWeightRho (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  stereoConformalFactor d y ^ (d + 1)

/-- Stereographic Dirichlet energy weight `σ(y) = ρ(y) · ω(y)⁻²` on `ℝ^{d+1}`. -/
def stereoWeightSigma (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  stereoConformalFactor d y ^ (d + 1) * (stereoConformalFactor d y ^ 2)⁻¹

/-- Origin value `ω_d(0) = 2` of `SphericalDirichlet.stereoConformalFactor`. -/
@[simp]
theorem stereoConformalFactor_zero (d : ℕ) :
    stereoConformalFactor d 0 = 2 := by
  simp [stereoConformalFactor]

private lemma stereoConformalFactor_pos (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    0 < stereoConformalFactor d y := by
  dsimp only [stereoConformalFactor]
  positivity

private lemma contDiff_stereoConformalFactor (d : ℕ) :
    ContDiff ℝ ∞ (stereoConformalFactor d) :=
  contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun _ ↦ by positivity

private lemma contDiff_stereoWeightRho (d : ℕ) :
    ContDiff ℝ ∞ (stereoWeightRho d) :=
  (contDiff_stereoConformalFactor d).pow (d + 1)

private lemma contDiff_stereoWeightSigma (d : ℕ) :
    ContDiff ℝ ∞ (stereoWeightSigma d) := by
  have hsq :
      ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ stereoConformalFactor d y ^ 2) :=
    (contDiff_stereoConformalFactor d).pow 2
  have hne : ∀ y, stereoConformalFactor d y ^ 2 ≠ 0 :=
    fun y ↦ pow_ne_zero 2 (stereoConformalFactor_pos d y).ne'
  exact (contDiff_stereoWeightRho d).mul (hsq.inv hne)

private lemma stereoWeightRho_pos (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    0 < stereoWeightRho d y :=
  pow_pos (stereoConformalFactor_pos d y) (d + 1)

private lemma stereoWeightSigma_pos (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    0 < stereoWeightSigma d y := by
  dsimp only [stereoWeightSigma]
  exact mul_pos (pow_pos (stereoConformalFactor_pos d y) _)
    (inv_pos.mpr (pow_pos (stereoConformalFactor_pos d y) 2))

private lemma exists_pos_bounds_on_bounded {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hS : IsBounded S)
    {w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ y, 0 < w y) :
    ∃ w_min w_max : ℝ, 0 < w_min ∧ w_min ≤ w_max ∧
      ∀ y ∈ S, w_min ≤ w y ∧ w y ≤ w_max := by
  obtain ⟨R, hR0, hsub⟩ := hS.subset_ball_lt 0 0
  let K : Set (EuclideanSpace ℝ (Fin (d + 1))) := closedBall 0 R
  have hK_cp : IsCompact K := isCompact_closedBall 0 R
  have h0K : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ K := mem_closedBall_self hR0.le
  obtain ⟨y_min, _, hy_min⟩ := hK_cp.exists_isMinOn ⟨0, h0K⟩ hw_cont.continuousOn
  obtain ⟨y_max, _, hy_max⟩ := hK_cp.exists_isMaxOn ⟨0, h0K⟩ hw_cont.continuousOn
  refine ⟨w y_min, w y_max, hw_pos y_min, (hy_min h0K).trans (hy_max h0K), fun y hyS ↦ ?_⟩
  have hyK : y ∈ K := ball_subset_closedBall (hsub hyS)
  exact ⟨hy_min hyK, hy_max hyK⟩

end ExteriorPoleAndWeights

/-! ### Section 2: Conformal Differential, Gradient Pullback, and Set Integration -/

section ConformalPullback

private lemma exists_mfderiv_equatorialStereoInv_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
    [Fact (finrank ℝ E = n + 1)] (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n))
    (v : TangentSpace (𝓡 n) (equatorialStereoInv n z y)) :
    ∃ a : EuclideanSpace ℝ (Fin n),
      mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y a = v := by
  have hne : equatorialStereoInv n z y ≠ z := equatorialStereoInv_ne n z y
  have hΨ_diff : MDifferentiableAt (𝓡 n) (𝓡 n) (equatorialStereo n z)
      (equatorialStereoInv n z y) :=
    ((contMDiffOn_equatorialStereo n z).mdifferentiableOn (by simp)).mdifferentiableAt
      (isOpen_compl_singleton.mem_nhds hne)
  have hΦ_y : MDifferentiableAt (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y :=
    (contMDiff_equatorialStereoInv n z).mdifferentiable (by simp) y
  have hΦ_diff : MDifferentiableAt (𝓡 n) (𝓡 n) (equatorialStereoInv n z)
      (equatorialStereo n z (equatorialStereoInv n z y)) := by
    rwa [equatorialStereo_equatorialStereoInv]
  have hev : (equatorialStereoInv n z ∘ equatorialStereo n z) =ᶠ[𝓝 (equatorialStereoInv n z y)]
      id := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with p hp
    exact equatorialStereoInv_equatorialStereo n hp
  let a₀ : EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) (equatorialStereo n z) (equatorialStereoInv n z y) v
  refine ⟨a₀, ?_⟩
  have hcomp := (mfderiv_comp (equatorialStereoInv n z y) hΦ_diff hΨ_diff).symm.trans
    (hev.mfderiv_eq.trans (mfderiv_id (I := 𝓡 n)))
  have happ : mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z)
      (equatorialStereo n z (equatorialStereoInv n z y)) a₀ = v :=
    congrArg (fun L ↦ L v) hcomp
  exact (congrArg (fun x ↦ mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) x a₀)
    (equatorialStereo_equatorialStereoInv n z y)).symm.trans happ

private lemma fderiv_comp_equatorialStereoInv_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (finrank ℝ E = n + 1)] (z : sphere (0 : E) 1)
    {F : sphere (0 : E) 1 → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hF : MDifferentiableAt (𝓡 n) 𝓘(ℝ) F (equatorialStereoInv n z y))
    (a : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (F ∘ equatorialStereoInv n z) y a =
      ⟪mgradient (𝓡 n) F (equatorialStereoInv n z y),
        mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y a⟫_ℝ := by
  have hΦ : MDifferentiableAt (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y :=
    (contMDiff_equatorialStereoInv n z).mdifferentiable (by simp) y
  have h1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (F ∘ equatorialStereoInv n z) y a =
      fderiv ℝ (F ∘ equatorialStereoInv n z) y a :=
    mvfderiv_eq_fderiv_apply (F ∘ equatorialStereoInv n z) y a
  have h2 : mvfderiv (𝓡 n) (F ∘ equatorialStereoInv n z) y a =
      mvfderiv (𝓡 n) F (equatorialStereoInv n z y)
        (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y a) :=
    congrArg (fun L ↦ L a) (mvfderiv_comp (I := 𝓡 n) y hF hΦ)
  exact h1.symm.trans (h2.trans (inner_mgradient _).symm)

/-- **Conformal pullback of round gradients in equatorial stereographic coordinates.**
For scalar functions `F₁, F₂ : Sⁿ → ℝ` differentiable at `Φ(y) = equatorialStereoInv n z y`,
`⟪∇_{Sⁿ} F₁(Φ y), ∇_{Sⁿ} F₂(Φ y)⟫ = ((2 / (1 + ‖y‖²))²)⁻¹ ⟪∇(F₁ ∘ Φ)(y), ∇(F₂ ∘ Φ)(y)⟫`. -/
theorem inner_mgradient_equatorialStereoInv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (finrank ℝ E = n + 1)] (z : sphere (0 : E) 1)
    {F₁ F₂ : sphere (0 : E) 1 → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hF₁ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) F₁ (equatorialStereoInv n z y))
    (hF₂ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) F₂ (equatorialStereoInv n z y)) :
    ⟪mgradient (𝓡 n) F₁ (equatorialStereoInv n z y),
      mgradient (𝓡 n) F₂ (equatorialStereoInv n z y)⟫_ℝ =
      ((2 / (1 + ‖y‖ ^ 2)) ^ 2)⁻¹ *
        ⟪∇ (F₁ ∘ equatorialStereoInv n z) y, ∇ (F₂ ∘ equatorialStereoInv n z) y⟫_ℝ := by
  let ω_sq : ℝ := (2 / (1 + ‖y‖ ^ 2)) ^ 2
  have hω_ne : ω_sq ≠ 0 := by dsimp only [ω_sq]; positivity
  have hgrad_eq : ∀ {F : sphere (0 : E) 1 → ℝ},
      MDifferentiableAt (𝓡 n) 𝓘(ℝ) F (equatorialStereoInv n z y) →
      mgradient (𝓡 n) F (equatorialStereoInv n z y) =
        ω_sq⁻¹ • mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y
          (∇ (F ∘ equatorialStereoInv n z) y) := by
    intro F hF
    refine ext_inner_right ℝ fun v ↦ ?_
    obtain ⟨a, rfl⟩ := exists_mfderiv_equatorialStereoInv_eq n z y v
    have hconf := inner_mfderiv_equatorialStereoInv n z y (∇ (F ∘ equatorialStereoInv n z) y) a
    calc ⟪mgradient (𝓡 n) F (equatorialStereoInv n z y),
            mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y a⟫_ℝ
        = fderiv ℝ (F ∘ equatorialStereoInv n z) y a :=
          (fderiv_comp_equatorialStereoInv_apply n z hF a).symm
      _ = ⟪∇ (F ∘ equatorialStereoInv n z) y, a⟫_ℝ := by
          rw [_root_.gradient, InnerProductSpace.toDual_symm_apply]
      _ = ω_sq⁻¹ * (ω_sq * ⟪∇ (F ∘ equatorialStereoInv n z) y, a⟫_ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hω_ne, one_mul]
      _ = ω_sq⁻¹ * ⟪mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y
            (∇ (F ∘ equatorialStereoInv n z) y),
            mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y a⟫_ℝ :=
          congrArg (ω_sq⁻¹ * ·) hconf.symm
      _ = ⟪ω_sq⁻¹ • mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y
            (∇ (F ∘ equatorialStereoInv n z) y),
            mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y a⟫_ℝ :=
          (real_inner_smul_left _ _ _).symm
  have hconf12 := inner_mfderiv_equatorialStereoInv n z y
    (∇ (F₁ ∘ equatorialStereoInv n z) y) (∇ (F₂ ∘ equatorialStereoInv n z) y)
  rw [hgrad_eq hF₁, hgrad_eq hF₂, real_inner_smul_left, real_inner_smul_right]
  refine (congrArg (fun t ↦ ω_sq⁻¹ * (ω_sq⁻¹ * t)) hconf12).trans ?_
  dsimp only [ω_sq]
  field_simp

private lemma fderiv_comp_equatorialStereoInv_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (finrank ℝ E = n + 1)] (z : sphere (0 : E) 1)
    {ψ : sphere (0 : E) 1 → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hψ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) ψ (equatorialStereoInv n z y))
    (hgrad : mgradient (𝓡 n) ψ (equatorialStereoInv n z y) ≠ 0) :
    fderiv ℝ (ψ ∘ equatorialStereoInv n z) y ≠ 0 := by
  intro h0
  refine hgrad (ext_inner_right ℝ fun v ↦ ?_)
  obtain ⟨a, rfl⟩ := exists_mfderiv_equatorialStereoInv_eq n z y v
  have ha0 : fderiv ℝ (ψ ∘ equatorialStereoInv n z) y a = 0 := by rw [h0]; rfl
  rw [inner_zero_left, ← fderiv_comp_equatorialStereoInv_apply n z hψ a, ha0]

private lemma setIntegral_sphere_eq_equatorialStereo
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d : ℕ) [Fact (finrank ℝ E = (d + 1) + 1)]
    (z : sphere (0 : E) 1) {Ω : Set (sphere (0 : E) 1)} (hopen : IsOpen Ω)
    (h : sphere (0 : E) 1 → ℝ) :
    ∫ p in Ω, h p ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1) =
      ∫ y in equatorialStereoInv (d + 1) z ⁻¹' Ω,
        stereoWeightRho d y * h (equatorialStereoInv (d + 1) z y) ∂volume := by
  classical
  let Φ := equatorialStereoInv (d + 1) z
  have hpre_meas : MeasurableSet (Φ ⁻¹' Ω) :=
    (hopen.preimage (continuous_equatorialStereoInv (d + 1) z)).measurableSet
  rw [← integral_indicator hopen.measurableSet,
    integral_riemannianVolume_sphere_eq_equatorialStereo (d + 1) (Nat.le_add_left 1 d) z,
    ← integral_indicator hpre_meas]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Φ ⁻¹' Ω
  · have hy' : Φ y ∈ Ω := hy
    simp [Φ, stereoWeightRho, stereoConformalFactor, indicator_of_mem, hy, hy', smul_eq_mul]
  · have hy' : Φ y ∉ Ω := hy
    simp [Φ, indicator_of_notMem, hy, hy', smul_eq_mul]

private lemma integrableOn_sphere_iff_equatorialStereo
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d : ℕ) [Fact (finrank ℝ E = (d + 1) + 1)]
    (z : sphere (0 : E) 1) {Ω : Set (sphere (0 : E) 1)} (hopen : IsOpen Ω)
    {h : sphere (0 : E) 1 → ℝ} :
    IntegrableOn h Ω (riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)) ↔
      IntegrableOn (fun y ↦ stereoWeightRho d y * h (equatorialStereoInv (d + 1) z y))
        (equatorialStereoInv (d + 1) z ⁻¹' Ω) volume := by
  classical
  let Φ := equatorialStereoInv (d + 1) z
  have hpre_meas : MeasurableSet (Φ ⁻¹' Ω) :=
    (hopen.preimage (continuous_equatorialStereoInv (d + 1) z)).measurableSet
  rw [← integrable_indicator_iff hopen.measurableSet,
    integrable_riemannianVolume_sphere_iff_equatorialStereo (d + 1) (Nat.le_add_left 1 d) z,
    ← integrable_indicator_iff hpre_meas]
  refine integrable_congr (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Φ ⁻¹' Ω
  · have hy' : Φ y ∈ Ω := hy
    simp [Φ, stereoWeightRho, stereoConformalFactor, indicator_of_mem, hy, hy', smul_eq_mul]
  · have hy' : Φ y ∉ Ω := hy
    simp [Φ, indicator_of_notMem, hy, hy', smul_eq_mul]

private lemma aestronglyMeasurable_comp_equatorialStereoInv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d : ℕ) [Fact (finrank ℝ E = (d + 1) + 1)]
    (z : sphere (0 : E) 1) {Ω : Set (sphere (0 : E) 1)} (hopen : IsOpen Ω)
    {f : sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f ((riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)).restrict Ω)) :
    AEStronglyMeasurable (fun y ↦ f (equatorialStereoInv (d + 1) z y))
      (volume.restrict (equatorialStereoInv (d + 1) z ⁻¹' Ω)) := by
  classical
  let Φ := equatorialStereoInv (d + 1) z
  let volS := riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)
  have hΦ_meas : Measurable Φ := (measurableEmbedding_equatorialStereoInv (d + 1) z).measurable
  have hpre_meas : MeasurableSet (Φ ⁻¹' Ω) := hopen.measurableSet.preimage hΦ_meas
  let f₀ : sphere (0 : E) 1 → ℝ := hf.mk f
  have hf₀_meas : Measurable (fun y ↦ f₀ (Φ y)) := hf.measurable_mk.comp hΦ_meas
  refine hf₀_meas.aestronglyMeasurable.congr ?_
  have haeS : ∀ᵐ p ∂volS, p ∈ Ω → f₀ p = f p :=
    (ae_restrict_iff' hopen.measurableSet).mp hf.ae_eq_mk.symm
  let N : Set (sphere (0 : E) 1) := {p | ¬ (p ∈ Ω → f₀ p = f p)}
  have hN_null : volS N = 0 := ae_iff.mp haeS
  have hlinM : ∫⁻ y, ENNReal.ofReal (stereoWeightRho d y) *
      (toMeasurable volS N).indicator 1 (Φ y) ∂volume = 0 := by
    change ∫⁻ y, ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ (d + 1)) *
      (toMeasurable volS N).indicator 1 (Φ y) ∂volume = 0
    rw [← lintegral_riemannianVolume_sphere_eq_equatorialStereo (d + 1) (Nat.le_add_left 1 d) z,
      lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable, hN_null]
  have hae_y : ∀ᵐ y ∂volume,
      ENNReal.ofReal (stereoWeightRho d y) * (toMeasurable volS N).indicator 1 (Φ y) = 0 :=
    (lintegral_eq_zero_iff (by
      refine Measurable.mul ((contDiff_stereoWeightRho d).continuous.measurable.ennreal_ofReal) ?_
      exact (measurable_one.indicator (measurableSet_toMeasurable _ _)).comp hΦ_meas)).mp hlinM
  change ∀ᵐ y ∂volume.restrict (Φ ⁻¹' Ω), f₀ (Φ y) = f (Φ y)
  rw [ae_restrict_iff' hpre_meas]
  filter_upwards [hae_y] with y hy hyΩ
  have hρ_ne : ENNReal.ofReal (stereoWeightRho d y) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (stereoWeightRho_pos d y)).ne'
  have hind0 : (toMeasurable volS N).indicator (1 : sphere (0 : E) 1 → ℝ≥0∞) (Φ y) = 0 :=
    (mul_eq_zero.mp hy).resolve_left hρ_ne
  have hnotMem : Φ y ∉ toMeasurable volS N := fun hm ↦ by
    simp [indicator_of_mem hm] at hind0
  have hnotN : Φ y ∉ N := fun hm ↦ hnotMem (subset_toMeasurable volS N hm)
  exact (not_not.mp hnotN) hyΩ

end ConformalPullback

/-! ### Section 3: Smooth Cutoff Pushforward and Pointwise Laplace–Beltrami Eigenvalue Identity -/

section SmoothPushforwardPDE

private def pushforwardCutoff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ)
    [Fact (finrank ℝ E = (d + 1) + 1)] (z : sphere (0 : E) 1)
    (b : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (p : sphere (0 : E) 1) : ℝ :=
  by classical exact if p = z then 0 else b (equatorialStereo (d + 1) z p)

private lemma pushforwardCutoff_comp_equatorialStereoInv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ)
    [Fact (finrank ℝ E = (d + 1) + 1)] (z : sphere (0 : E) 1)
    (b : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    pushforwardCutoff d z b (equatorialStereoInv (d + 1) z y) = b y := by
  classical
  dsimp only [pushforwardCutoff]
  rw [ite_of_false (equatorialStereoInv_ne (d + 1) z y), equatorialStereo_equatorialStereoInv]

private lemma contMDiff_pushforwardCutoff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ)
    [Fact (finrank ℝ E = (d + 1) + 1)] (z : sphere (0 : E) 1)
    {b : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) :
    ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (pushforwardCutoff d z b) := by
  classical
  intro p
  let Φ := equatorialStereoInv (d + 1) z
  let Ψ := equatorialStereo (d + 1) z
  rcases eq_or_ne p z with hpz | hpz
  · let K_S : Set (sphere (0 : E) 1) := Φ '' tsupport b
    have hKS_closed : IsClosed K_S :=
      (hbc.isCompact.image (continuous_equatorialStereoInv (d + 1) z)).isClosed
    have hp_not_KS : p ∉ K_S := by
      rintro ⟨y, -, hyp⟩
      exact equatorialStereoInv_ne (d + 1) z y (hyp.trans hpz)
    have hzero_ev : pushforwardCutoff d z b =ᶠ[𝓝 p] 0 := by
      filter_upwards [hKS_closed.isOpen_compl.mem_nhds hp_not_KS] with q hq
      dsimp only [pushforwardCutoff, Pi.zero_apply]
      split_ifs with hqz
      · rfl
      · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hq ⟨Ψ q, hmem, ?_⟩
        exact equatorialStereoInv_equatorialStereo (d + 1) hqz
    exact contMDiffAt_const.congr_of_eventuallyEq hzero_ev
  · have hΨ_at : ContMDiffAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ Ψ p :=
      ((contMDiffOn_equatorialStereo (d + 1) z).of_le le_top).contMDiffAt
        (isOpen_compl_singleton.mem_nhds hpz)
    have hbΨ : ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ) ∞ (b ∘ Ψ) p :=
      hb.contMDiff.contMDiffAt.comp p hΨ_at
    refine hbΨ.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hpz] with q hqz
    have hqz' : q ≠ z := hqz
    dsimp only [pushforwardCutoff, Function.comp_apply]
    exact ite_of_false hqz' _ _

private lemma energyFormH1_testFunction_eq_integral
    {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {u : W1p volume Omega 2} {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ g Omega)
    (hg_ae :
      (W1p.value u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g)
    (phi : 𝓓(Omega, ℝ)) :
    energyFormH1 (scalarEllipticMatrix (stereoWeightSigma d)) 0 0 u
        (W1p.ofTestFunctionₗ volume Omega 2 phi) =
      ∫ y in Omega, stereoWeightSigma d y * ⟪∇ (phi : _ → ℝ) y, ∇ g y⟫_ℝ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hgrad_u : (W1p.gradient u : EuclideanSpace ℝ (Fin (d + 1)) → _) =ᵐ[μ] ∇ g := by
    have hderiv := ((W1p.hasWeakFDerivOn u).congr_ae hg_ae).ae_eq
      (hasWeakFDerivOn_gradient_of_contDiffOn (hg_cd.of_le (by simp)))
    exact hderiv.mono fun _ hx ↦ innerSL_inj.mp hx
  have hgrad_phi :
      (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 phi) :
        EuclideanSpace ℝ (Fin (d + 1)) → _) =ᵐ[μ] ∇ (phi : _ → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 phi
  rw [energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [hgrad_u, hgrad_phi] with y hgu hgphi
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    Pi.zero_apply, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_scalarEllipticMatrix,
    hgu, hgphi, real_inner_comm]

/-- Pointwise spherical PDE `Δ_{S^{d+1}} m(p₀) = -λ_j m(p₀)` at any interior point `p₀ ∈ Ω` for
the stereographic pushforward `m` of a smooth representative `g` of a weak eigenfunction `w`. -/
private lemma laplaceBeltrami_pushforward_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} [Fact (finrank ℝ E = (d + 1) + 1)]
    {Ω : Set (sphere (0 : E) 1)} (hopen : IsOpen Ω)
    {z : sphere (0 : E) 1} (hz : z ∉ closure Ω)
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega_eq : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      equatorialStereoInv (d + 1) z ⁻¹' Ω)
    {lam_j : ℝ} {w : W1p0 volume Omega 2}
    (hw_int : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix (stereoWeightSigma d)) 0 0 w.1 v.1 =
        ∫ y in Omega, (lam_j * stereoWeightRho d y * W1p.value w.1 y) * W1p.value v.1 y)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hg_cd : ContDiffOn ℝ ∞ g Omega)
    (hg_ae :
      (W1p.value w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g)
    {m : sphere (0 : E) 1 → ℝ}
    (hm_def : ∀ p,
      m p = (by classical exact if p ∈ Ω then g (equatorialStereo (d + 1) z p) else 0))
    (hm_smooth : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) ∞ m Ω)
    {p₀ : sphere (0 : E) 1} (hp₀ : p₀ ∈ Ω) :
    laplaceBeltrami (𝓡 (d + 1)) m p₀ = -lam_j * m p₀ := by
  classical
  let Φ := equatorialStereoInv (d + 1) z
  let Ψ := equatorialStereo (d + 1) z
  let volS := riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)
  have hp₀z : p₀ ≠ z := fun heq ↦ hz (heq ▸ subset_closure hp₀)
  let y₀ : EuclideanSpace ℝ (Fin (d + 1)) := Ψ p₀
  have hΦy₀ : equatorialStereoInv (d + 1) z y₀ = p₀ :=
    equatorialStereoInv_equatorialStereo (d + 1) hp₀z
  have hy₀_Ω : y₀ ∈ (Omega : Set _) := by
    rw [hOmega_eq, mem_preimage, hΦy₀]
    exact hp₀
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.mem_nhds_iff.mp (Omega.isOpen.mem_nhds hy₀_Ω)
  let r₀ : ℝ := R₀ / 3
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hcb_sub : closedBall y₀ (2 * r₀) ⊆ (Omega : Set _) :=
    (closedBall_subset_ball (by dsimp only [r₀]; linarith)).trans hR₀_sub
  have hB₀_sub : ball y₀ r₀ ⊆ (Omega : Set _) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hcb_sub
  let b_bump : ContDiffBump y₀ := ⟨r₀, 2 * r₀, hr₀_pos, by linarith⟩
  let bg : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y ↦ b_bump y * g y
  have hbg_supp : HasCompactSupport bg := b_bump.hasCompactSupport.mul_right
  have hbg_cd : ContDiff ℝ ∞ bg := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyΩ : y ∈ (Omega : Set _)
    · exact b_bump.contDiff.contDiffAt.mul (hg_cd.contDiffAt (Omega.isOpen.mem_nhds hyΩ))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hy_not_cb : y ∉ closedBall y₀ (2 * r₀) := fun hm ↦ hyΩ (hcb_sub hm)
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy_not_cb] with y' hy'
      have hb0 : b_bump y' = 0 := b_bump.zero_of_le_dist (not_le.mp hy').le
      dsimp only [bg]
      rw [hb0, zero_mul]
  let M : sphere (0 : E) 1 → ℝ := pushforwardCutoff d z bg
  have hM_cd : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ M :=
    contMDiff_pushforwardCutoff d z hbg_cd hbg_supp
  have hM_eq_m_ev : ∀ y ∈ ball y₀ r₀, M =ᶠ[𝓝 (Φ y)] m := fun y hy ↦ by
    have hΦyz : Φ y ≠ z := equatorialStereoInv_ne (d + 1) z y
    have hΨ_cont : ContinuousAt Ψ (Φ y) :=
      (continuousOn_equatorialStereo (d + 1) z).continuousAt
        (isOpen_compl_singleton.mem_nhds hΦyz)
    have hpre : Ψ ⁻¹' ball y₀ r₀ ∈ 𝓝 (Φ y) :=
      hΨ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [Ψ, Φ] using hy))
    filter_upwards [isOpen_compl_singleton.mem_nhds hΦyz, hpre] with q hqz hqB
    have hq_Omega : Ψ q ∈ (Omega : Set _) := hB₀_sub hqB
    have hq_Ω : q ∈ Ω := by
      have h1 : equatorialStereoInv (d + 1) z (Ψ q) ∈ Ω := by
        rwa [hOmega_eq, mem_preimage] at hq_Omega
      rwa [equatorialStereoInv_equatorialStereo (d + 1) hqz] at h1
    have hb1 : b_bump (Ψ q) = 1 := b_bump.one_of_mem_closedBall (ball_subset_closedBall hqB)
    have hqz' : q ≠ z := hqz
    dsimp only [M, pushforwardCutoff, bg, Ψ]
    rw [ite_of_false hqz', hm_def q, ite_of_true hq_Ω, hb1, one_mul]
  have hgrad_MΦ : ∀ y ∈ ball y₀ r₀, ∇ (M ∘ Φ) y = ∇ g y := fun y hy ↦ by
    have hev : (M ∘ Φ) =ᶠ[𝓝 y] g := by
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
      have hb1 : b_bump y' = 1 := b_bump.one_of_mem_closedBall (ball_subset_closedBall hy')
      dsimp only [M, Φ, Function.comp_apply]
      rw [pushforwardCutoff_comp_equatorialStereoInv]
      dsimp only [bg]
      rw [hb1, one_mul]
    rw [_root_.gradient, _root_.gradient, hev.fderiv_eq]
  have hgrad_M_sec : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent (0 + 1)
      (fun q ↦
        (⟨q, mgradient (𝓡 (d + 1)) M q⟩ : TangentBundle (𝓡 (d + 1)) (sphere (0 : E) 1))) :=
    (contMDiff_mgradient (n := ∞) hM_cd).of_le (by simp)
  have hlapM_cont : Continuous (laplaceBeltrami (𝓡 (d + 1)) M) := by
    have hfun : laplaceBeltrami (𝓡 (d + 1)) M =
        divergence (𝓡 (d + 1)) (mgradient (𝓡 (d + 1)) M) :=
      funext fun _ ↦ laplaceBeltrami_def _ _ _
    rw [hfun]
    exact (contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      hgrad_M_sec).continuous
  let H : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun y ↦ stereoWeightRho d y * (laplaceBeltrami (𝓡 (d + 1)) M (Φ y) + lam_j * g y)
  have hH_cont : ContinuousOn H (ball y₀ r₀) :=
    (contDiff_stereoWeightRho d).continuous.continuousOn.mul
      ((hlapM_cont.comp (continuous_equatorialStereoInv (d + 1) z)).continuousOn.add
        (continuousOn_const.mul (hg_cd.continuousOn.mono hB₀_sub)))
  have hH_ae : ∀ᵐ y ∂volume, y ∈ ball y₀ r₀ → H y = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hH_cont.locallyIntegrableOn isOpen_ball.measurableSet) fun c hc hcc hcs ↦ ?_
    let χ : sphere (0 : E) 1 → ℝ := pushforwardCutoff d z c
    have hχ_cd : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ χ := contMDiff_pushforwardCutoff d z hc hcc
    have hgreen := integral_mul_laplaceBeltrami (hχ_cd.of_le (by simp))
      (HasCompactSupport.of_compactSpace χ) (hM_cd.of_le (by simp))
    have hlhs : ∫ p, χ p * laplaceBeltrami (𝓡 (d + 1)) M p ∂volS =
        ∫ y, stereoWeightRho d y * (c y * laplaceBeltrami (𝓡 (d + 1)) M (Φ y)) ∂volume := by
      rw [integral_riemannianVolume_sphere_eq_equatorialStereo (d + 1) (Nat.le_add_left 1 d) z]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [χ, Φ, pushforwardCutoff_comp_equatorialStereoInv, stereoWeightRho,
        stereoConformalFactor, smul_eq_mul]
    have hrhs : -∫ p, ⟪mgradient (𝓡 (d + 1)) χ p, mgradient (𝓡 (d + 1)) M p⟫_ℝ ∂volS =
        -∫ y in Omega, stereoWeightSigma d y * ⟪∇ c y, ∇ g y⟫_ℝ ∂volume := by
      congr 1
      rw [integral_riemannianVolume_sphere_eq_equatorialStereo (d + 1) (Nat.le_add_left 1 d) z,
        ← integral_indicator Omega.isOpen.measurableSet]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hχ_diff : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ) χ (Φ y) :=
        (hχ_cd (Φ y)).mdifferentiableAt (by simp)
      have hM_diff : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ) M (Φ y) :=
        (hM_cd (Φ y)).mdifferentiableAt (by simp)
      have hcomp_χ : χ ∘ equatorialStereoInv (d + 1) z = c :=
        funext (pushforwardCutoff_comp_equatorialStereoInv d z c)
      dsimp only [Φ, smul_eq_mul]
      rw [inner_mgradient_equatorialStereoInv (d + 1) z hχ_diff hM_diff, hcomp_χ]
      by_cases hy_supp : y ∈ tsupport c
      · have hyB : y ∈ ball y₀ r₀ := hcs hy_supp
        have hyΩ : y ∈ (Omega : Set _) := hB₀_sub hyB
        rw [indicator_of_mem hyΩ, hgrad_MΦ y hyB]
        dsimp only [stereoWeightSigma, stereoConformalFactor]
        ring
      · rw [gradient_of_notMem_tsupport hy_supp, inner_zero_left, mul_zero, mul_zero]
        by_cases hyΩ : y ∈ (Omega : Set _)
        · rw [indicator_of_mem hyΩ, gradient_of_notMem_tsupport hy_supp, inner_zero_left, mul_zero]
        · rw [indicator_of_notMem hyΩ]
    let phi : 𝓓(Omega, ℝ) := ⟨c, hc, hcc, hcs.trans hB₀_sub⟩
    let v_c : W1p0 volume Omega 2 :=
      ⟨W1p.ofTestFunctionₗ volume Omega 2 phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    have hweak : ∫ y in Omega, stereoWeightSigma d y * ⟪∇ c y, ∇ g y⟫_ℝ ∂volume =
        ∫ y, c y * (stereoWeightRho d y * (lam_j * g y)) ∂volume := by
      change ∫ y in Omega, stereoWeightSigma d y * ⟪∇ (phi : _ → ℝ) y, ∇ g y⟫_ℝ ∂volume = _
      rw [← energyFormH1_testFunction_eq_integral hg_cd hg_ae phi, hw_int v_c,
        ← integral_indicator Omega.isOpen.measurableSet]
      have hval_vc : (W1p.value v_c.1 : _ → ℝ) =ᵐ[volume.restrict (Omega : Set _)] c :=
        W1p.value_ofTestFunctionₗ_ae phi
      have hae_Ω : ∀ᵐ y ∂volume, y ∈ (Omega : Set _) →
          (lam_j * stereoWeightRho d y * W1p.value w.1 y) * W1p.value v_c.1 y =
            c y * (stereoWeightRho d y * (lam_j * g y)) := by
        rw [← ae_restrict_iff' Omega.isOpen.measurableSet]
        filter_upwards [hg_ae, hval_vc] with y hgy hvcy
        rw [hgy, hvcy]
        ring
      refine integral_congr_ae (hae_Ω.mono fun y hy ↦ ?_)
      by_cases hyΩ : y ∈ (Omega : Set _)
      · rw [indicator_of_mem hyΩ, hy hyΩ]
      · have hc0 : c y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hyΩ (hB₀_sub (hcs hm))
        rw [indicator_of_notMem hyΩ]
        dsimp only
        rw [hc0, zero_mul]
    have hsum_eq : ∫ y, stereoWeightRho d y * (c y * laplaceBeltrami (𝓡 (d + 1)) M (Φ y)) ∂volume +
        ∫ y, c y * (stereoWeightRho d y * (lam_j * g y)) ∂volume = 0 := by
      linarith [hgreen, hlhs, hrhs, hweak]
    have hint1 : Integrable
        (fun y ↦ stereoWeightRho d y * (c y * laplaceBeltrami (𝓡 (d + 1)) M (Φ y))) volume :=
      (((contDiff_stereoWeightRho d).continuous.mul
        (hc.continuous.mul (hlapM_cont.comp (continuous_equatorialStereoInv (d + 1) z)))
        ).integrable_of_hasCompactSupport (hcc.mul_right.mul_left))
    have hint2 : Integrable (fun y ↦ c y * (stereoWeightRho d y * (lam_j * g y))) volume := by
      have hcont_prod : Continuous (fun y ↦ c y * (stereoWeightRho d y * (lam_j * g y))) := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hyΩ : y ∈ (Omega : Set _)
        · exact hc.continuous.continuousAt.mul
            ((contDiff_stereoWeightRho d).continuous.continuousAt.mul
              (continuousAt_const.mul
                (hg_cd.continuousOn.continuousAt (Omega.isOpen.mem_nhds hyΩ))))
        · refine (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) y).congr_of_eventuallyEq ?_
          have hnot : y ∉ tsupport c := fun hm ↦ hyΩ (hB₀_sub (hcs hm))
          filter_upwards [(isClosed_tsupport c).isOpen_compl.mem_nhds hnot] with y' hy'
          rw [image_eq_zero_of_notMem_tsupport hy', zero_mul]
      exact hcont_prod.integrable_of_hasCompactSupport hcc.mul_right
    rw [← integral_add hint1 hint2] at hsum_eq
    refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hsum_eq
    dsimp only [H, smul_eq_mul]
    ring
  have hHy₀ : H y₀ = 0 :=
    eq_of_continuousOn_of_ae_eq isOpen_ball hH_cont continuousOn_const
      ((ae_restrict_iff' isOpen_ball.measurableSet).mpr hH_ae) y₀ (mem_ball_self hr₀_pos)
  have hlap_M : laplaceBeltrami (𝓡 (d + 1)) M p₀ + lam_j * g y₀ = 0 := by
    have hmul0 : stereoWeightRho d y₀ * (laplaceBeltrami (𝓡 (d + 1)) M p₀ + lam_j * g y₀) = 0 := by
      simpa only [H, Φ, hΦy₀] using hHy₀
    exact (mul_eq_zero.mp hmul0).resolve_left (stereoWeightRho_pos d y₀).ne'
  have hlap_eq : laplaceBeltrami (𝓡 (d + 1)) m p₀ = laplaceBeltrami (𝓡 (d + 1)) M p₀ := by
    have hev0 : M =ᶠ[𝓝 p₀] m := by
      simpa only [Φ, hΦy₀] using hM_eq_m_ev y₀ (mem_ball_self hr₀_pos)
    exact (laplaceBeltrami_congr_of_eventuallyEq hev0
      ((hM_cd.of_le (by simp)).contMDiffAt)
      ((hm_smooth.of_le (by simp)).contMDiffAt (hopen.mem_nhds hp₀))).symm
  have hm_p₀ : m p₀ = g y₀ := (hm_def p₀).trans (ite_of_true hp₀ _ _)
  rw [hlap_eq, hm_p₀]
  linarith [hlap_M]

/-- Smoothness, boundary continuity, and pointwise spherical PDE `Δ_{S^{d+1}} m = -λ m` on `Ω` for
the stereographic pushforward of any weak eigenfunction `w ∈ W^{1,2}_0(Ω̃)`. -/
private lemma exists_smooth_pushforward_of_weighted_eigen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} [Fact (finrank ℝ E = (d + 1) + 1)]
    {Ω : Set (sphere (0 : E) 1)} (hopen : IsOpen Ω)
    (hdef : ∀ q ∈ frontier Ω, ∃ U : Set (sphere (0 : E) 1), IsOpen U ∧ q ∈ U ∧
      ∃ ψ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ ψ ∧
        mgradient (𝓡 (d + 1)) ψ q ≠ 0 ∧ ∀ p ∈ U, p ∈ Ω ↔ 0 < ψ p)
    {z : sphere (0 : E) 1} (hz : z ∉ closure Ω)
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega_eq : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      equatorialStereoInv (d + 1) z ⁻¹' Ω)
    (hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {lam_σ Lam_σ ρ_max : ℝ}
    (hlam_σ : 0 < lam_σ) (hle_σ : lam_σ ≤ Lam_σ) (hρ_max : 0 ≤ ρ_max)
    (hσ_bds : ∀ y ∈ Omega, lam_σ ≤ stereoWeightSigma d y ∧ stereoWeightSigma d y ≤ Lam_σ)
    (hρ_ub : ∀ y ∈ Omega, stereoWeightRho d y ≤ ρ_max)
    {lam_j : ℝ} (hlam_nn : 0 ≤ lam_j) {w : W1p0 volume Omega 2}
    (hw_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix (stereoWeightSigma d)) 0 0 w.1 v.1 =
        lam_j *
          ⟪weightedValueL (stereoWeightRho d) (contDiff_stereoWeightRho d).continuous
              ρ_max hρ_max hρ_ub w,
            weightedValueL (stereoWeightRho d) (contDiff_stereoWeightRho d).continuous
              ρ_max hρ_max hρ_ub v⟫_ℝ) :
    ∃ (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (m : sphere (0 : E) 1 → ℝ),
      ContDiffOn ℝ ∞ g Omega ∧
      ((W1p.value w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
        g) ∧
      (∀ p, m p = (by classical exact if p ∈ Ω then g (equatorialStereo (d + 1) z p) else 0)) ∧
      ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) ∞ m Ω ∧
      ContinuousOn m (closure Ω) ∧
      (∀ p ∉ Ω, m p = 0) ∧
      (∀ p ∈ Ω, laplaceBeltrami (𝓡 (d + 1)) m p = -lam_j * m p) := by
  classical
  let Φ := equatorialStereoInv (d + 1) z
  let Ψ := equatorialStereo (d + 1) z
  let σ := stereoWeightSigma d
  let ρ := stereoWeightRho d
  have hσ_cd : ContDiff ℝ ∞ σ := contDiff_stereoWeightSigma d
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_stereoWeightRho d
  have hρ_nn : ∀ y ∈ Omega, 0 ≤ ρ y := fun y _ ↦ (stereoWeightRho_pos d y).le
  have hw_int : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix σ) 0 0 w.1 v.1 =
        ∫ y in Omega, (lam_j * ρ y * W1p.value w.1 y) * W1p.value v.1 y := fun v ↦ by
    rw [hw_eq v, inner_weightedValueL_eq_setIntegral ρ hρ_cd.continuous ρ_max hρ_max hρ_nn hρ_ub,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  obtain ⟨g, B_g, hB_nn, hg_cd, hg_ae, hg_le⟩ :=
    exists_contDiffOn_and_abs_le_of_weighted_eigen hOmega_bdd hσ_cd hρ_cd hlam_σ hle_σ hρ_max
      hσ_bds (fun y hy ↦ by rw [abs_of_nonneg (hρ_nn y hy)]; exact hρ_ub y hy) hw_int
  have hg_front : ∀ ξ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      Tendsto g (𝓝[(Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))] ξ) (𝓝 0) := by
    intro ξ hξ
    have hΦξ_front : Φ ξ ∈ frontier Ω := by
      refine ⟨?_, ?_⟩
      · have hcl_ξ : ξ ∈ closure (Φ ⁻¹' Ω) := hOmega_eq ▸ hξ.1
        have h1 : Φ ξ ∈ Φ '' closure (Φ ⁻¹' Ω) := ⟨ξ, hcl_ξ, rfl⟩
        exact closure_mono (image_preimage_subset Φ Ω)
          (image_closure_subset_closure_image (continuous_equatorialStereoInv (d + 1) z) h1)
      · have hnot : ξ ∉ (Omega : Set _) := by
          rw [← Omega.isOpen.interior_eq]
          exact hξ.2
        rw [hOmega_eq, mem_preimage] at hnot
        exact fun hmem ↦ hnot (hopen.interior_eq.symm ▸ hmem)
    obtain ⟨U, hU_open, hξU, ψ, hψ_cd, hgrad_ne, hiff⟩ := hdef (Φ ξ) hΦξ_front
    let U_euc : Set (EuclideanSpace ℝ (Fin (d + 1))) := Φ ⁻¹' U
    have hUeuc_open : IsOpen U_euc := hU_open.preimage (continuous_equatorialStereoInv (d + 1) z)
    have hψ_euc : ContDiffOn ℝ ∞ (ψ ∘ Φ) U_euc :=
      (hψ_cd.comp ((contMDiff_equatorialStereoInv (d + 1) z).of_le le_top)).contDiff.contDiffOn
    have hfderiv_ne : fderiv ℝ (ψ ∘ Φ) ξ ≠ 0 :=
      fderiv_comp_equatorialStereoInv_ne_zero (d + 1) z
        (hψ_cd.contMDiffAt.mdifferentiableAt (by simp)) hgrad_ne
    have hgrad_euc_ne : ∇ (ψ ∘ Φ) ξ ≠ 0 :=
      (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.map_ne_zero_iff.mpr hfderiv_ne
    have hU_def_euc :
        U_euc ∩ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
          {y ∈ U_euc | 0 < (ψ ∘ Φ) y} := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, hOmega_eq, mem_preimage, Function.comp_apply]
      exact ⟨fun ⟨hyU, hyΩ⟩ ↦ ⟨hyU, (hiff (Φ y) hyU).mp hyΩ⟩,
        fun ⟨hyU, hpos⟩ ↦ ⟨hyU, (hiff (Φ y) hyU).mpr hpos⟩⟩
    let f_rhs : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y ↦ lam_j * ρ y * W1p.value w.1 y
    have hf_meas : AEStronglyMeasurable f_rhs (volume.restrict (Omega : Set _)) :=
      (continuous_const.mul hρ_cd.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    have hF₀_nn : 0 ≤ lam_j * ρ_max * B_g := mul_nonneg (mul_nonneg hlam_nn hρ_max) hB_nn
    have hf_le : ∀ᵐ y ∂volume.restrict (Omega : Set _),
        |f_rhs y| ≤ lam_j * ρ_max * B_g := by
      filter_upwards [hg_ae, ae_restrict_mem Omega.isOpen.measurableSet] with y hy hyΩ
      dsimp only [f_rhs]
      rw [hy, abs_mul, abs_mul, abs_of_nonneg hlam_nn, abs_of_nonneg (hρ_nn y hyΩ)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hρ_ub y hyΩ) hlam_nn)
        (hg_le y hyΩ) (abs_nonneg _) (mul_nonneg hlam_nn hρ_max)
    exact tendsto_zero_frontier_of_defining hOmega_bdd hσ_cd hlam_σ hle_σ hσ_bds hF₀_nn hB_nn
      hf_meas hf_le hw_int hg_cd.continuousOn hg_ae hg_le hξ hUeuc_open hξU hψ_euc hU_def_euc
      hgrad_euc_ne
  let m : sphere (0 : E) 1 → ℝ := fun p ↦ if p ∈ Ω then g (Ψ p) else 0
  have hm_notMem : ∀ p ∉ Ω, m p = 0 := fun p hp ↦ ite_of_false hp _ _
  have hΩ_ne_z : ∀ p ∈ closure Ω, p ≠ z := fun p hp hpz ↦ hz (hpz ▸ hp)
  have hm_smooth : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) ∞ m Ω := by
    intro p hpΩ
    have hpz : p ≠ z := hΩ_ne_z p (subset_closure hpΩ)
    have hΨp : Ψ p ∈ (Omega : Set _) := by
      rw [hOmega_eq, mem_preimage]
      dsimp only [Ψ]
      rwa [equatorialStereoInv_equatorialStereo (d + 1) hpz]
    have hg_at : ContDiffAt ℝ ∞ g (Ψ p) := hg_cd.contDiffAt (Omega.isOpen.mem_nhds hΨp)
    have hΨ_at : ContMDiffAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ Ψ p :=
      ((contMDiffOn_equatorialStereo (d + 1) z).of_le le_top).contMDiffAt
        (isOpen_compl_singleton.mem_nhds hpz)
    refine ((hg_at.contMDiffAt.comp p hΨ_at).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hopen.mem_nhds hpΩ] with q hqΩ
    dsimp only [m, Function.comp_apply]
    exact ite_of_true hqΩ _ _
  have hm_cont_cl : ContinuousOn m (closure Ω) := by
    intro p hp_cl
    by_cases hpΩ : p ∈ Ω
    · exact ((hm_smooth.contMDiffAt (hopen.mem_nhds hpΩ)).continuousAt).continuousWithinAt
    · rw [ContinuousWithinAt, hm_notMem p hpΩ]
      have hpz : p ≠ z := hΩ_ne_z p hp_cl
      have hΨ_cont : ContinuousAt Ψ p :=
        (continuousOn_equatorialStereo (d + 1) z).continuousAt
          (isOpen_compl_singleton.mem_nhds hpz)
      have hΨp_not : Ψ p ∉ (Omega : Set _) := by
        rw [hOmega_eq, mem_preimage]
        dsimp only [Ψ]
        rwa [equatorialStereoInv_equatorialStereo (d + 1) hpz]
      have hmaps : MapsTo Ψ Ω (Omega : Set _) := fun q hqΩ ↦ by
        rw [hOmega_eq, mem_preimage]
        dsimp only [Ψ]
        rwa [equatorialStereoInv_equatorialStereo (d + 1) (hΩ_ne_z q (subset_closure hqΩ))]
      have hp_cl_Ω : Ψ p ∈ closure (Omega : Set _) := by
        rw [_root_.mem_closure_iff]
        intro W hW hpW
        obtain ⟨O, hO_sub, hO_open, hpO⟩ :=
          _root_.mem_nhds_iff.mp (hΨ_cont.preimage_mem_nhds (hW.mem_nhds hpW))
        obtain ⟨q, hqO, hqΩ⟩ := _root_.mem_closure_iff.mp hp_cl O hO_open hpO
        exact ⟨Ψ q, hO_sub hqO, hmaps hqΩ⟩
      have hΨp_front : Ψ p ∈ frontier (Omega : Set _) :=
        ⟨hp_cl_Ω, fun hin ↦ hΨp_not (Omega.isOpen.interior_eq ▸ hin)⟩
      have htend_Ψ : Tendsto Ψ (𝓝[Ω] p) (𝓝[(Omega : Set _)] (Ψ p)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hΨ_cont.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall hmaps⟩
      have htend_g := (hg_front (Ψ p) hΨp_front).comp htend_Ψ
      intro V hV0
      obtain ⟨W, hW_open, hpW, hW_sub⟩ := mem_nhdsWithin.mp (htend_g hV0)
      refine mem_nhdsWithin.mpr ⟨W, hW_open, hpW, fun q ⟨hqW, _⟩ ↦ ?_⟩
      change m q ∈ V
      dsimp only [m]
      by_cases hqΩ : q ∈ Ω
      · rw [ite_of_true hqΩ]
        exact hW_sub ⟨hqW, hqΩ⟩
      · rw [ite_of_false hqΩ]
        exact mem_of_mem_nhds hV0
  exact ⟨g, m, hg_cd, hg_ae, fun _ ↦ rfl, hm_smooth, hm_cont_cl, hm_notMem,
    fun p₀ hp₀ ↦ laplaceBeltrami_pushforward_eq hopen hz hOmega_eq hw_int hg_cd hg_ae
      (fun _ ↦ rfl) hm_smooth hp₀⟩

end SmoothPushforwardPDE

/-! ### Section 4: Principal Eigenfunction Strict Constant Sign and Spectral Resolution -/

section PrincipalAndEigenbasis

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma neg_mul_inner_eq_mul_inner_map_neg {H K : Type*}
    [AddCommGroup H] [Module ℝ H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (J : H →ₗ[ℝ] K) (c : ℝ) (x y : H) :
    -(c * ⟪J x, J y⟫_ℝ) = c * ⟪J (-x), J y⟫_ℝ := by
  rw [map_neg, inner_neg_left, mul_neg]

private lemma map_ne_zero_of_eq_unit {H K : Type*} [NormedAddCommGroup K]
    {x : H} {f : H → K} {b : K} (hfb : f x = b) (hb : ‖b‖ = 1) : f x ≠ 0 :=
  fun h0 ↦ zero_ne_one ((norm_zero (E := K)).symm.trans ((congrArg norm h0).symm.trans
    ((congrArg norm hfb).trans hb)))

/-- Every smooth pushforward `m_w` on connected `Ω` of a `λ₀`-eigenfunction `w ∈ W^{1,2}_0(Ω̃)` with
`‖J w‖ ≠ 0` is either strictly positive throughout `Ω` or strictly negative throughout `Ω`. -/
private lemma strict_sign_of_principal_eigenfunction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} [Fact (finrank ℝ E = (d + 1) + 1)]
    {Ω : Set (sphere (0 : E) 1)} (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hdef : ∀ q ∈ frontier Ω, ∃ U : Set (sphere (0 : E) 1), IsOpen U ∧ q ∈ U ∧
      ∃ ψ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ ψ ∧
        mgradient (𝓡 (d + 1)) ψ q ≠ 0 ∧ ∀ p ∈ U, p ∈ Ω ↔ 0 < ψ p)
    {z : sphere (0 : E) 1} (hz : z ∉ closure Ω)
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega_eq : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      equatorialStereoInv (d + 1) z ⁻¹' Ω)
    (hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {lam_σ Lam_σ ρ_max lam₀ : ℝ}
    (hlam_σ : 0 < lam_σ) (hle_σ : lam_σ ≤ Lam_σ) (hρ_max : 0 ≤ ρ_max) (hlam₀ : 0 < lam₀)
    (hσ_bds : ∀ y ∈ Omega, lam_σ ≤ stereoWeightSigma d y ∧ stereoWeightSigma d y ≤ Lam_σ)
    (hρ_ub : ∀ y ∈ Omega, stereoWeightRho d y ≤ ρ_max)
    (hray : ∀ v : W1p0 volume Omega 2,
      lam₀ *
        ‖weightedValueL (stereoWeightRho d) (contDiff_stereoWeightRho d).continuous
            ρ_max hρ_max hρ_ub v‖ ^ 2 ≤
        energyFormH1 (scalarEllipticMatrix (stereoWeightSigma d)) 0 0 v.1 v.1)
    {w : W1p0 volume Omega 2}
    (hw_ne : weightedValueL (stereoWeightRho d) (contDiff_stereoWeightRho d).continuous
      ρ_max hρ_max hρ_ub w ≠ 0)
    (hw_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix (stereoWeightSigma d)) 0 0 w.1 v.1 =
        lam₀ *
          ⟪weightedValueL (stereoWeightRho d) (contDiff_stereoWeightRho d).continuous
              ρ_max hρ_max hρ_ub w,
            weightedValueL (stereoWeightRho d) (contDiff_stereoWeightRho d).continuous
              ρ_max hρ_max hρ_ub v⟫_ℝ)
    {g_w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {m_w : sphere (0 : E) 1 → ℝ}
    (hg_w_cd : ContDiffOn ℝ ∞ g_w Omega)
    (hg_w_ae :
      (W1p.value w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g_w)
    (hm_w_def : ∀ p,
      m_w p = (by classical exact if p ∈ Ω then g_w (equatorialStereo (d + 1) z p) else 0)) :
    (∀ p ∈ Ω, 0 < m_w p) ∨ (∀ p ∈ Ω, m_w p < 0) := by
  classical
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let J := weightedValueL (stereoWeightRho d) (contDiff_stereoWeightRho d).continuous
    ρ_max hρ_max hρ_ub
  let w_pos : W1p0 volume Omega 2 :=
    ⟨W1p.posPart ENNReal.ofNat_ne_top w.1, W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top w.2⟩
  let w_neg : W1p0 volume Omega 2 :=
    ⟨W1p.posPart ENNReal.ofNat_ne_top (-w).1,
      W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top (-w).2⟩
  have hw_pos_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix (stereoWeightSigma d)) 0 0 w_pos.1 v.1 =
        lam₀ * ⟪J w_pos, J v⟫_ℝ :=
    posPart_isPrincipalEigenfunction (contDiff_stereoWeightSigma d).continuous
      (contDiff_stereoWeightRho d).continuous hlam_σ hle_σ hρ_max hσ_bds hρ_ub hray hw_eq
  have hneg_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix (stereoWeightSigma d)) 0 0 (-w).1 v.1 =
        lam₀ * ⟪J (-w), J v⟫_ℝ := fun v ↦
    (energyFormH1_neg_left (mu := volume) (Omega := Omega)
      (a := scalarEllipticMatrix (stereoWeightSigma d)) (b := 0) (c := 0) w.1 v.1).trans
      ((congrArg Neg.neg (hw_eq v)).trans (neg_mul_inner_eq_mul_inner_map_neg J.toLinearMap
        lam₀ w v))
  have hw_neg_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix (stereoWeightSigma d)) 0 0 w_neg.1 v.1 =
        lam₀ * ⟪J w_neg, J v⟫_ℝ :=
    posPart_isPrincipalEigenfunction (contDiff_stereoWeightSigma d).continuous
      (contDiff_stereoWeightRho d).continuous hlam_σ hle_σ hρ_max hσ_bds hρ_ub hray hneg_eq
  obtain ⟨g_pos, m_pos, hg_pos_cd, hg_pos_ae, hm_pos_def, hm_pos_sm, _, _, hm_pos_lap⟩ :=
    exists_smooth_pushforward_of_weighted_eigen hopen hdef hz hOmega_eq hOmega_bdd
      hlam_σ hle_σ hρ_max hσ_bds hρ_ub hlam₀.le hw_pos_eq
  obtain ⟨g_neg, m_neg, hg_neg_cd, hg_neg_ae, hm_neg_def, hm_neg_sm, _, _, hm_neg_lap⟩ :=
    exists_smooth_pushforward_of_weighted_eigen hopen hdef hz hOmega_eq hOmega_bdd
      hlam_σ hle_σ hρ_max hσ_bds hρ_ub hlam₀.le hw_neg_eq
  have hg_pos_pt : ∀ y ∈ (Omega : Set _), g_pos y = max (g_w y) 0 := by
    refine eq_of_continuousOn_of_ae_eq Omega.isOpen hg_pos_cd.continuousOn
      (hg_w_cd.continuousOn.sup continuousOn_const) ?_
    have hvp : (W1p.value w_pos.1 : _ → ℝ) =ᵐ[μ] fun y ↦ max (W1p.value w.1 y) 0 := by
      dsimp only [w_pos]
      rw [W1p.value_posPart]
      exact Lp.coeFn_posPart (W1p.value w.1)
    filter_upwards [hg_pos_ae, hvp, hg_w_ae] with y hgp hv hwv
    exact hgp.symm.trans (hv.trans (congrArg (max · 0) hwv))
  have hg_neg_pt : ∀ y ∈ (Omega : Set _), g_neg y = max (-g_w y) 0 := by
    refine eq_of_continuousOn_of_ae_eq Omega.isOpen hg_neg_cd.continuousOn
      (hg_w_cd.continuousOn.neg.sup continuousOn_const) ?_
    have hvn : (W1p.value w_neg.1 : _ → ℝ) =ᵐ[μ] fun y ↦ max (W1p.value (-w).1 y) 0 := by
      dsimp only [w_neg]
      rw [W1p.value_posPart]
      exact Lp.coeFn_posPart (W1p.value (-w).1)
    filter_upwards [hg_neg_ae, hvn, W1p.value_neg_ae w.1, hg_w_ae] with y hgn hv hnegv hwv
    exact hgn.symm.trans (hv.trans (congrArg (max · 0)
      (hnegv.trans ((Pi.neg_apply _ y).trans (congrArg Neg.neg hwv)))))
  have hΨ_mem : ∀ p ∈ Ω, equatorialStereo (d + 1) z p ∈ (Omega : Set _) := fun p hp ↦ by
    have hpz : p ≠ z := fun heq ↦ hz (heq ▸ subset_closure hp)
    rw [hOmega_eq, mem_preimage, equatorialStereoInv_equatorialStereo (d + 1) hpz]
    exact hp
  have hm_pos_pt : ∀ p ∈ Ω, m_pos p = max (m_w p) 0 := fun p hp ↦ by
    rw [hm_pos_def, hm_w_def, ite_of_true hp, ite_of_true hp, hg_pos_pt _ (hΨ_mem p hp)]
  have hm_neg_pt : ∀ p ∈ Ω, m_neg p = max (-m_w p) 0 := fun p hp ↦ by
    rw [hm_neg_def, hm_w_def, ite_of_true hp, ite_of_true hp, hg_neg_pt _ (hΨ_mem p hp)]
  have hdim_S : 1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by simp
  have hpos_dich : (∀ p ∈ Ω, m_pos p = 0) ∨ (∀ p ∈ Ω, 0 < m_pos p) := by
    by_cases hex : ∃ p₀ ∈ Ω, m_pos p₀ = 0
    · left
      exact eq_zero_of_isPreconnected_of_nonneg_of_laplaceBeltrami_le hdim_S hopen
        hconn.isPreconnected (hm_pos_sm.of_le (by simp))
        (fun p hp ↦ by rw [hm_pos_pt p hp]; exact le_max_right _ _)
        (fun p hp ↦ by
          rw [hm_pos_lap p hp, hm_pos_pt p hp]
          nlinarith [le_max_right (m_w p) 0]) hex
    · right
      intro p hp
      have hnn : 0 ≤ m_pos p := by rw [hm_pos_pt p hp]; exact le_max_right _ _
      exact lt_of_le_of_ne hnn fun h0 ↦ hex ⟨p, hp, h0.symm⟩
  have hneg_dich : (∀ p ∈ Ω, m_neg p = 0) ∨ (∀ p ∈ Ω, 0 < m_neg p) := by
    by_cases hex : ∃ p₀ ∈ Ω, m_neg p₀ = 0
    · left
      exact eq_zero_of_isPreconnected_of_nonneg_of_laplaceBeltrami_le hdim_S hopen
        hconn.isPreconnected (hm_neg_sm.of_le (by simp))
        (fun p hp ↦ by rw [hm_neg_pt p hp]; exact le_max_right _ _)
        (fun p hp ↦ by
          rw [hm_neg_lap p hp, hm_neg_pt p hp]
          nlinarith [le_max_right (-m_w p) 0]) hex
    · right
      intro p hp
      have hnn : 0 ≤ m_neg p := by rw [hm_neg_pt p hp]; exact le_max_right _ _
      exact lt_of_le_of_ne hnn fun h0 ↦ hex ⟨p, hp, h0.symm⟩
  obtain ⟨p₁, hp₁⟩ := hconn.nonempty
  rcases hpos_dich with hpos0 | hpos_gt
  · rcases hneg_dich with hneg0 | hneg_gt
    · exfalso
      refine hw_ne (Lp.ext ?_)
      have hg0 : ∀ y ∈ (Omega : Set _), g_w y = 0 := fun y hy ↦ by
        have hΦy : equatorialStereoInv (d + 1) z y ∈ Ω := by rwa [hOmega_eq, mem_preimage] at hy
        have hmw_Φ : m_w (equatorialStereoInv (d + 1) z y) = g_w y := by
          rw [hm_w_def, ite_of_true hΦy, equatorialStereo_equatorialStereoInv]
        have hp_le : m_w (equatorialStereoInv (d + 1) z y) ≤ 0 := by
          have h1 := hpos0 _ hΦy
          rw [hm_pos_pt _ hΦy] at h1
          exact max_eq_right_iff.mp h1
        have hn_le : -m_w (equatorialStereoInv (d + 1) z y) ≤ 0 := by
          have h2 := hneg0 _ hΦy
          rw [hm_neg_pt _ hΦy] at h2
          exact max_eq_right_iff.mp h2
        linarith
      have hpt {r t a b : ℝ} (ha : a = r * t) (ht : t = 0) (hb : b = 0) : a = b := by
        rw [ha, ht, hb, mul_zero]
      filter_upwards [coeFn_weightedValueL (stereoWeightRho d)
          (contDiff_stereoWeightRho d).continuous ρ_max hρ_max hρ_ub w,
        hg_w_ae, ae_restrict_mem Omega.isOpen.measurableSet,
        Lp.coeFn_zero ℝ 2 μ] with y hJw hgw hyΩ hz0
      exact hpt hJw (hgw.trans (hg0 y hyΩ)) (hz0.trans (Pi.zero_apply y))
    · right
      intro p hp
      have hgt := hneg_gt p hp
      rw [hm_neg_pt p hp] at hgt
      by_contra hge
      have hle : -m_w p ≤ 0 := by linarith [not_lt.mp hge]
      rw [max_eq_right hle] at hgt
      exact lt_irrefl 0 hgt
  · rcases hneg_dich with hneg0 | hneg_gt
    · left
      intro p hp
      have hgt := hpos_gt p hp
      rw [hm_pos_pt p hp] at hgt
      by_contra hle
      rw [max_eq_right (not_lt.mp hle)] at hgt
      exact lt_irrefl 0 hgt
    · exfalso
      have h1 := hpos_gt p₁ hp₁
      have h2 := hneg_gt p₁ hp₁
      rw [hm_pos_pt p₁ hp₁] at h1
      rw [hm_neg_pt p₁ hp₁] at h2
      rcases le_or_gt (m_w p₁) 0 with hle | hgt
      · rw [max_eq_right hle] at h1; exact lt_irrefl 0 h1
      · rw [max_eq_right (by linarith : -m_w p₁ ≤ 0)] at h2; exact lt_irrefl 0 h2

/-- **Dirichlet Laplace–Beltrami spectral resolution via equatorial stereographic projection.**
Every open connected domain `Ω ⊆ Sⁿ` (`1 ≤ n`) with nonempty boundary and smooth local defining
functions having nonvanishing round gradient admits a complete `L²(Ω, vol_{Sⁿ})`-orthonormal
eigenbasis `(lam, m)` with `0 < lam 0 < lam 1 ≤ lam 2 ≤ ⋯ → +∞` and `m 0 > 0` on `Ω`. -/
theorem exists_stereographic_dirichlet_eigenbasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {Ω : Set (sphere (0 : E) 1)}
    (hn : 1 ≤ n) (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hfront : (frontier Ω).Nonempty)
    (hdef : ∀ q ∈ frontier Ω, ∃ U : Set (sphere (0 : E) 1), IsOpen U ∧ q ∈ U ∧
      ∃ ψ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ ∧
        mgradient (𝓡 n) ψ q ≠ 0 ∧ ∀ p ∈ U, p ∈ Ω ↔ 0 < ψ p) :
    ∃ (lam : ℕ → ℝ) (m : ℕ → sphere (0 : E) 1 → ℝ),
      0 < lam 0 ∧ lam 0 < lam 1 ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ j : ℕ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (m j) Ω) ∧
      (∀ j : ℕ, ContinuousOn (m j) (closure Ω)) ∧
      (∀ j : ℕ, ∀ p ∉ Ω, m j p = 0) ∧
      (∀ p ∈ Ω, 0 < m 0 p) ∧
      (∀ j : ℕ, ∀ p ∈ Ω, laplaceBeltrami (𝓡 n) (m j) p = -lam j * m j p) ∧
      (∀ i j : ℕ,
        ∫ p in Ω, m i p * m j p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
          if i = j then 1 else 0) ∧
      (∀ f : sphere (0 : E) 1 → ℝ,
        MemLp f 2 ((riemannianVolume (𝓡 n) (sphere (0 : E) 1)).restrict Ω) →
          HasSum (fun j : ℕ ↦
            (∫ p in Ω, f p * m j p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ 2)
            (∫ p in Ω, f p ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))) := by
  classical
  rcases n with _ | d
  · exact absurd hn (by omega)
  refine (exists_exterior_pole_of_defining hopen hfront hdef).elim fun z hz ↦ ?_
  let Φ := equatorialStereoInv (d + 1) z
  let Ψ := equatorialStereo (d + 1) z
  let Omega : Opens (EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨Φ ⁻¹' Ω, hopen.preimage (continuous_equatorialStereoInv (d + 1) z)⟩
  have hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hconn.nonempty
    have hp₀z : p₀ ≠ z := fun heq ↦ hz (heq ▸ subset_closure hp₀)
    refine ⟨Ψ p₀, ?_⟩
    change equatorialStereoInv (d + 1) z (equatorialStereo (d + 1) z p₀) ∈ Ω
    rwa [equatorialStereoInv_equatorialStereo (d + 1) hp₀z]
  have hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hcl_cp : IsCompact (closure Ω) := isClosed_closure.isCompact
    have hcl_sub : closure Ω ⊆ {z}ᶜ := fun p hp hpz ↦ hz (hpz ▸ hp)
    have himg_cp : IsCompact (Ψ '' closure Ω) :=
      hcl_cp.image_of_continuousOn ((continuousOn_equatorialStereo (d + 1) z).mono hcl_sub)
    refine himg_cp.isBounded.subset fun y hy ↦ ?_
    exact ⟨Φ y, subset_closure hy, equatorialStereo_equatorialStereoInv (d + 1) z y⟩
  refine (exists_pos_bounds_on_bounded hOmega_bdd (contDiff_stereoWeightSigma d).continuous
    (stereoWeightSigma_pos d)).elim fun lam_σ hσ1 ↦ hσ1.elim fun Lam_σ hσ2 ↦ ?_
  let hlam_σ := hσ2.1
  let hle_σ := hσ2.2.1
  let hσ_bds := hσ2.2.2
  refine (exists_pos_bounds_on_bounded hOmega_bdd (contDiff_stereoWeightRho d).continuous
    (stereoWeightRho_pos d)).elim fun ρ_min hρ1 ↦ hρ1.elim fun ρ_max hρ2 ↦ ?_
  let hρ_min := hρ2.1
  let hle_ρ := hρ2.2.1
  let hρ_bds := hρ2.2.2
  have hρ_max_nn : 0 ≤ ρ_max := hρ_min.le.trans hle_ρ
  let J := weightedValueL (Omega := Omega) (stereoWeightRho d)
    (contDiff_stereoWeightRho d).continuous ρ_max hρ_max_nn (fun y hy ↦ (hρ_bds y hy).2)
  refine (exists_weighted_dirichlet_eigenbasis hOmega_bdd hOmega_ne
    (contDiff_stereoWeightSigma d).continuous (contDiff_stereoWeightRho d).continuous
    hlam_σ hle_σ hρ_min hle_ρ hσ_bds hρ_bds).elim fun basis he1 ↦
    he1.elim fun lam he2 ↦ he2.elim fun u he3 ↦ ?_
  let hlam0_pos := he3.1
  let hlam_mono := he3.2.1
  let hlam_tend := he3.2.2.1
  let hJu := he3.2.2.2.1
  let hu_eq := he3.2.2.2.2.1
  let hray := he3.2.2.2.2.2
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ hlam0_pos.trans_le (hlam_mono (Nat.zero_le j))
  have hex_gm : ∀ j : ℕ, ∃ (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (m : sphere (0 : E) 1 → ℝ),
      ContDiffOn ℝ ∞ g Omega ∧
      (W1p.value (u j).1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))] g ∧
      (∀ p, m p = if p ∈ Ω then g (Ψ p) else 0) ∧
      ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) ∞ m Ω ∧
      ContinuousOn m (closure Ω) ∧
      (∀ p ∉ Ω, m p = 0) ∧
      (∀ p ∈ Ω, laplaceBeltrami (𝓡 (d + 1)) m p = -lam j * m p) :=
    fun j ↦ exists_smooth_pushforward_of_weighted_eigen hopen hdef hz rfl hOmega_bdd
      hlam_σ hle_σ hρ_max_nn hσ_bds (fun y hy ↦ (hρ_bds y hy).2) (hlam_pos j).le (hu_eq j)
  choose g_raw m_raw hg_cd hg_ae hm_def hm_sm hm_cont hm_notMem hm_lap using hex_gm
  have hortho_raw : ∀ i j : ℕ,
      ∫ p in Ω, m_raw i p * m_raw j p ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1) =
        if i = j then 1 else 0 := fun i j ↦ by
    refine (setIntegral_sphere_eq_equatorialStereo d z hopen _).trans ?_
    have hint_eq : ∫ y in Φ ⁻¹' Ω, stereoWeightRho d y * (m_raw i (Φ y) * m_raw j (Φ y)) ∂volume =
        ⟪J (u i), J (u j)⟫_ℝ := by
      refine (integral_congr_ae ?_).trans
        (inner_weightedValueL_eq_setIntegral (Omega := Omega) (stereoWeightRho d)
          (contDiff_stereoWeightRho d).continuous ρ_max hρ_max_nn
          (fun y _ ↦ (stereoWeightRho_pos d y).le) (fun y hy ↦ (hρ_bds y hy).2) (u i) (u j)).symm
      filter_upwards [hg_ae i, hg_ae j, ae_restrict_mem Omega.isOpen.measurableSet]
        with y hgi hgj hyΩ
      have hΦy : Φ y ∈ Ω := hyΩ
      have hmi : m_raw i (Φ y) = g_raw i y := by
        rw [hm_def i (Φ y), ite_of_true hΦy]
        exact congrArg (g_raw i) (equatorialStereo_equatorialStereoInv (d + 1) z y)
      have hmj : m_raw j (Φ y) = g_raw j y := by
        rw [hm_def j (Φ y), ite_of_true hΦy]
        exact congrArg (g_raw j) (equatorialStereo_equatorialStereoInv (d + 1) z y)
      exact congrArg (stereoWeightRho d y * ·)
        (congrArg₂ (· * ·) (hmi.trans hgi.symm) (hmj.trans hgj.symm))
    exact hint_eq.trans
      ((congrArg₂ (⟪·, ·⟫_ℝ) (hJu i) (hJu j)).trans (orthonormal_iff_ite.mp basis.orthonormal i j))
  have hJu0_ne : J (u 0) ≠ 0 := map_ne_zero_of_eq_unit (hJu 0) (basis.orthonormal.1 0)
  have hsign0 := strict_sign_of_principal_eigenfunction hopen hconn hdef hz rfl hOmega_bdd
    hlam_σ hle_σ hρ_max_nn hlam0_pos hσ_bds (fun y hy ↦ (hρ_bds y hy).2) hray hJu0_ne (hu_eq 0)
    (hg_cd 0) (hg_ae 0) (hm_def 0)
  have hlam0_lt_1 : lam 0 < lam 1 := by
    refine lt_of_le_of_ne (hlam_mono (Nat.zero_le 1)) fun heq01 ↦ ?_
    have hJu1_ne : J (u 1) ≠ 0 := map_ne_zero_of_eq_unit (hJu 1) (basis.orthonormal.1 1)
    have hu1_eq0 : ∀ v : W1p0 volume Omega 2,
        energyFormH1 (scalarEllipticMatrix (stereoWeightSigma d)) 0 0 (u 1).1 v.1 =
          lam 0 * ⟪J (u 1), J v⟫_ℝ := fun v ↦
      (hu_eq 1 v).trans (congrArg (· * ⟪J (u 1), J v⟫_ℝ) heq01.symm)
    have hsign1 := strict_sign_of_principal_eigenfunction hopen hconn hdef hz rfl hOmega_bdd
      hlam_σ hle_σ hρ_max_nn hlam0_pos hσ_bds (fun y hy ↦ (hρ_bds y hy).2) hray hJu1_ne hu1_eq0
      (hg_cd 1) (hg_ae 1) (hm_def 1)
    have horth01 : ∫ p in Ω, m_raw 0 p * m_raw 1 p
        ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1) = 0 :=
      (hortho_raw 0 1).trans (ite_of_false (by decide : (0 : ℕ) ≠ 1) 1 0)
    have hint_prod : IntegrableOn (fun p ↦ m_raw 0 p * m_raw 1 p) Ω
        (riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)) := by
      rw [integrableOn_sphere_iff_equatorialStereo d z hopen]
      have hint_L2 : Integrable (fun y ↦ (J (u 0) : _ → ℝ) y * (J (u 1) : _ → ℝ) y)
          (volume.restrict (Omega : Set _)) :=
        (Lp.memLp (J (u 0))).integrable_mul (Lp.memLp (J (u 1)))
      refine hint_L2.congr ?_
      have hpt {r g0 g1 m0 m1 a0 a1 : ℝ} (hr : 0 ≤ r) (ha0 : a0 = Real.sqrt r * g0)
          (ha1 : a1 = Real.sqrt r * g1) (hm0 : m0 = g0) (hm1 : m1 = g1) :
          a0 * a1 = r * (m0 * m1) := by
        rw [ha0, ha1, hm0, hm1]
        calc (Real.sqrt r * g0) * (Real.sqrt r * g1)
            = (Real.sqrt r * Real.sqrt r) * (g0 * g1) := by ring
          _ = r * (g0 * g1) := by rw [Real.mul_self_sqrt hr]
      filter_upwards [coeFn_weightedValueL (Omega := Omega) (stereoWeightRho d)
          (contDiff_stereoWeightRho d).continuous ρ_max hρ_max_nn
          (fun y hy ↦ (hρ_bds y hy).2) (u 0),
        coeFn_weightedValueL (Omega := Omega) (stereoWeightRho d)
          (contDiff_stereoWeightRho d).continuous ρ_max hρ_max_nn
          (fun y hy ↦ (hρ_bds y hy).2) (u 1),
        hg_ae 0, hg_ae 1, ae_restrict_mem Omega.isOpen.measurableSet]
        with y hJ0 hJ1 hg0 hg1 hyΩ
      have hΦy : Φ y ∈ Ω := hyΩ
      have hm0y : m_raw 0 (Φ y) = g_raw 0 y :=
        (hm_def 0 (Φ y)).trans ((ite_of_true hΦy _ _).trans
          (congrArg (g_raw 0) (equatorialStereo_equatorialStereoInv (d + 1) z y)))
      have hm1y : m_raw 1 (Φ y) = g_raw 1 y :=
        (hm_def 1 (Φ y)).trans ((ite_of_true hΦy _ _).trans
          (congrArg (g_raw 1) (equatorialStereo_equatorialStereoInv (d + 1) z y)))
      exact hpt (stereoWeightRho_pos d y).le (hJ0.trans (congrArg _ hg0))
        (hJ1.trans (congrArg _ hg1)) hm0y hm1y
    have hpos_int_of_pos : ∀ {F : sphere (0 : E) 1 → ℝ},
        IntegrableOn F Ω (riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)) →
        (∀ p ∈ Ω, 0 < F p) →
        0 < ∫ p in Ω, F p ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1) := by
      intro F hFi hFp
      rw [setIntegral_sphere_eq_equatorialStereo d z hopen]
      have hFi_euc := (integrableOn_sphere_iff_equatorialStereo d z hopen).mp hFi
      change 0 < ∫ y in (Omega : Set _), stereoWeightRho d y * F (Φ y) ∂volume
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun y hy ↦
          mul_nonneg (stereoWeightRho_pos d y).le (hFp (Φ y) hy).le) hFi_euc]
      have hsub : (Omega : Set _) ⊆ Function.support (fun y ↦ stereoWeightRho d y * F (Φ y)) :=
        fun y hy ↦ mul_ne_zero (stereoWeightRho_pos d y).ne' (hFp (Φ y) hy).ne'
      exact (Omega.isOpen.measure_pos volume hOmega_ne).trans_le
        (measure_mono (subset_inter hsub Subset.rfl))
    rcases hsign0 with h0_pos | h0_neg <;> rcases hsign1 with h1_pos | h1_neg
    · exact (hpos_int_of_pos hint_prod
        (fun p hp ↦ mul_pos (h0_pos p hp) (h1_pos p hp))).ne' horth01
    · have hneg_int := hpos_int_of_pos (F := fun p ↦ -(m_raw 0 p * m_raw 1 p)) hint_prod.neg
        (fun p hp ↦ neg_pos.mpr (mul_neg_of_pos_of_neg (h0_pos p hp) (h1_neg p hp)))
      rw [integral_neg] at hneg_int
      linarith
    · have hneg_int := hpos_int_of_pos (F := fun p ↦ -(m_raw 0 p * m_raw 1 p)) hint_prod.neg
        (fun p hp ↦ neg_pos.mpr (mul_neg_of_neg_of_pos (h0_neg p hp) (h1_pos p hp)))
      rw [integral_neg] at hneg_int
      linarith
    · exact (hpos_int_of_pos hint_prod
        (fun p hp ↦ mul_pos_of_neg_of_neg (h0_neg p hp) (h1_neg p hp))).ne' horth01
  let sgn : ℕ → ℝ := fun j ↦
    if j = 0 then (if ∀ p ∈ Ω, 0 < m_raw 0 p then 1 else -1) else 1
  have hsgn_sq : ∀ j, sgn j * sgn j = 1 := fun j ↦ by
    dsimp only [sgn]
    split_ifs <;> norm_num
  have hsgn_cases : ∀ j, sgn j = 1 ∨ sgn j = -1 := fun j ↦ by
    dsimp only [sgn]
    split_ifs <;> simp
  let m : ℕ → sphere (0 : E) 1 → ℝ := fun j p ↦ sgn j * m_raw j p
  refine ⟨lam, m, hlam0_pos, hlam0_lt_1, hlam_mono, hlam_tend,
    fun j ↦ contMDiffOn_const.mul (hm_sm j),
    fun j ↦ continuousOn_const.mul (hm_cont j),
    fun j p hp ↦ by dsimp only [m]; rw [hm_notMem j p hp, mul_zero],
    fun p hp ↦ ?_,
    fun j p hp ↦ ?_,
    fun i j ↦ ?_,
    fun f hf ↦ ?_⟩
  · dsimp only [m, sgn]
    rw [ite_of_true (rfl : (0 : ℕ) = 0)]
    split_ifs with h0pos
    · rw [one_mul]; exact h0pos p hp
    · rcases hsign0 with hpos | hneg
      · exact (h0pos hpos).elim
      · linarith [hneg p hp]
  · have hdim_S : 1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by simp
    have hsm_at : ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ) 2 (m_raw j) p :=
      ((hm_sm j).of_le (by simp)).contMDiffAt (hopen.mem_nhds hp)
    rcases hsgn_cases j with hs1 | hsm1
    · have hfun : m j = m_raw j := by ext q; dsimp only [m]; rw [hs1, one_mul]
      rw [hfun, hm_lap j p hp]
    · have hfun : m j = fun q ↦ (0 : ℝ) - m_raw j q := by
        ext q; dsimp only [m]; rw [hsm1]; ring
      rw [hfun, laplaceBeltrami_sub_at hdim_S contMDiffAt_const hsm_at,
        laplaceBeltrami_const, hm_lap j p hp]
      dsimp only
      ring
  · have hpull : (fun p ↦ m i p * m j p) = fun p ↦ (sgn i * sgn j) * (m_raw i p * m_raw j p) := by
      ext p; dsimp only [m]; ring
    rw [hpull, integral_const_mul, hortho_raw i j]
    split_ifs with hij
    · subst hij; rw [hsgn_sq i, mul_one]
    · rw [mul_zero]
  · let f_euc : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
      fun y ↦ Real.sqrt (stereoWeightRho d y) * f (Φ y)
    have hf_meas : AEStronglyMeasurable f_euc (volume.restrict (Omega : Set _)) :=
      ((Real.continuous_sqrt.comp (contDiff_stereoWeightRho d).continuous).aestronglyMeasurable
        ).mul (aestronglyMeasurable_comp_equatorialStereoInv d z hopen hf.aestronglyMeasurable)
    have hf_sq_int_S : IntegrableOn (fun p ↦ f p ^ 2) Ω
        (riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)) := hf.integrable_sq
    have hf_sq_int_E : Integrable (fun y ↦ f_euc y ^ 2) (volume.restrict (Omega : Set _)) := by
      have h1 := (integrableOn_sphere_iff_equatorialStereo d z hopen).mp hf_sq_int_S
      refine h1.congr ?_
      filter_upwards with y
      dsimp only [f_euc]
      rw [mul_pow, Real.sq_sqrt (stereoWeightRho_pos d y).le]
    have hf_memLp : MemLp f_euc 2 (volume.restrict (Omega : Set _)) :=
      (memLp_two_iff_integrable_sq hf_meas).mpr hf_sq_int_E
    let F_lp : Lp ℝ 2 (volume.restrict (Omega : Set _)) := hf_memLp.toLp f_euc
    have hparseval := basis.hasSum_inner_mul_inner F_lp F_lp
    have hcoef : ∀ j : ℕ,
        (∫ p in Ω, f p * m j p ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)) ^ 2 =
          ⟪F_lp, basis j⟫_ℝ * ⟪basis j, F_lp⟫_ℝ := fun j ↦ by
      have hinner_j : ⟪F_lp, basis j⟫_ℝ =
          ∫ p in Ω, f p * m_raw j p ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1) := by
        refine (congrArg (⟪F_lp, ·⟫_ℝ) (hJu j).symm).trans
          ((L2.inner_def F_lp (J (u j))).trans
            ((integral_congr_ae ?_).trans
              (setIntegral_sphere_eq_equatorialStereo d z hopen _).symm))
        have hpt {r fv gv mv a b : ℝ} (hr : 0 ≤ r) (ha : a = Real.sqrt r * fv)
            (hb : b = Real.sqrt r * gv) (hm : mv = gv) : ⟪a, b⟫_ℝ = r * (fv * mv) := by
          rw [ha, hb, hm, real_inner_comm, RCLike.inner_apply, conj_trivial]
          calc (Real.sqrt r * fv) * (Real.sqrt r * gv)
              = (Real.sqrt r * Real.sqrt r) * (fv * gv) := by ring
            _ = r * (fv * gv) := by rw [Real.mul_self_sqrt hr]
        filter_upwards [hf_memLp.coeFn_toLp,
          coeFn_weightedValueL (Omega := Omega) (stereoWeightRho d)
            (contDiff_stereoWeightRho d).continuous ρ_max hρ_max_nn (fun y hy ↦ (hρ_bds y hy).2)
            (u j),
          hg_ae j, ae_restrict_mem Omega.isOpen.measurableSet] with y hFy hJy hgj hyΩ
        have hΦy : Φ y ∈ Ω := hyΩ
        have hmjy : m_raw j (Φ y) = g_raw j y :=
          (hm_def j (Φ y)).trans ((ite_of_true hΦy _ _).trans
            (congrArg (g_raw j) (equatorialStereo_equatorialStereoInv (d + 1) z y)))
        exact hpt (stereoWeightRho_pos d y).le hFy (hJy.trans (congrArg _ hgj)) hmjy
      have hm_int : ∫ p in Ω, f p * m j p ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1) =
          sgn j * ∫ p in Ω, f p * m_raw j p ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1) := by
        have hpull : (fun p ↦ f p * m j p) = fun p ↦ sgn j * (f p * m_raw j p) := by
          ext p; dsimp only [m]; ring
        rw [hpull, integral_const_mul]
      have hcomm : ⟪basis j, F_lp⟫_ℝ = ⟪F_lp, basis j⟫_ℝ := real_inner_comm F_lp (basis j)
      symm
      calc ⟪F_lp, basis j⟫_ℝ * ⟪basis j, F_lp⟫_ℝ
          = ⟪F_lp, basis j⟫_ℝ * ⟪F_lp, basis j⟫_ℝ := congrArg (⟪F_lp, basis j⟫_ℝ * ·) hcomm
        _ = (sgn j * sgn j) *
              (∫ p in Ω, f p * m_raw j p ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)) ^ 2 := by
              rw [hinner_j, hsgn_sq j]; ring
        _ = (∫ p in Ω, f p * m j p ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1)) ^ 2 := by
              rw [hm_int]; ring
    have hnorm_F : ⟪F_lp, F_lp⟫_ℝ =
        ∫ p in Ω, f p ^ 2 ∂riemannianVolume (𝓡 (d + 1)) (sphere (0 : E) 1) := by
      have hpt {r fv a : ℝ} (hr : 0 ≤ r) (ha : a = Real.sqrt r * fv) : ⟪a, a⟫_ℝ = r * fv ^ 2 := by
        rw [ha, RCLike.inner_apply, conj_trivial]
        calc (Real.sqrt r * fv) * (Real.sqrt r * fv)
            = (Real.sqrt r * Real.sqrt r) * fv ^ 2 := by ring
          _ = r * fv ^ 2 := by rw [Real.mul_self_sqrt hr]
      refine (L2.inner_def F_lp F_lp).trans
        ((integral_congr_ae ?_).trans (setIntegral_sphere_eq_equatorialStereo d z hopen _).symm)
      filter_upwards [hf_memLp.coeFn_toLp] with y hFy
      exact hpt (stereoWeightRho_pos d y).le hFy
    rw [← hnorm_F]
    exact hparseval.congr_fun hcoef

end PrincipalAndEigenbasis

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete witness for `stereoWeightSigma` and `stereoWeightRho` at the origin `0 ∈ ℝ²` (`d = 1`,
corresponding to `S²`): `ρ(0) = 4` and `σ(0) = 1`. -/
theorem stereoWeights_zero_dim_two :
    stereoWeightRho 1 (0 : EuclideanSpace ℝ (Fin (1 + 1))) = 4 ∧
      stereoWeightSigma 1 (0 : EuclideanSpace ℝ (Fin (1 + 1))) = 1 := by
  norm_num [stereoWeightRho, stereoWeightSigma]

/-- Sharpness witness for `exists_exterior_pole_of_defining`: when `Ω = Set.univ` (violating
`frontier_nonempty`), no point of `Sⁿ` lies outside `closure Set.univ`. -/
theorem not_exists_exterior_pole_univ
    {E : Type*} [NormedAddCommGroup E] :
    ¬ ∃ z : sphere (0 : E) 1, z ∉ closure (univ : Set (sphere (0 : E) 1)) := by
  simp

end Witnesses

end SphericalDirichlet

end
