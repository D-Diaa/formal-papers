module

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Variational Multiscale Orthogonal Decomposition and Heterogeneous Multiscale Equivalence

This module develops the abstract Hilbert-space and Gelfand-triple framework for variational
multiscale (VMS) orthogonal decompositions, localized orthogonal decomposition (LOD) reconstruction
operators, and heterogeneous multiscale method (HMM) constrained energy minimization.

Given a Hilbert space `V`, a pivot Hilbert space `H` with a continuous linear injection
`ι : V →L[ℝ] H`, a symmetric coercive continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ`, and a
closed coarse subspace `V_h : Submodule ℝ V` whose image under `ι` is complete in `H`, the
`H`-orthogonal projection `coarseL2Proj : V →L[ℝ] V_h` induces the direct-sum splitting
`V = V_h ⊕ V_f` with fine-scale detail space `V_f = ker coarseL2Proj`. Minimizing the Dirichlet
energy `J(v) = (1 / 2) * a v v - ℓ v` subject to `coarseL2Proj v = v_h` yields the inhomogeneous
HMM reconstruction `hmmReconstruct hB ι hι V_h ℓ v_h`, while minimizing the homogeneous quadratic
energy `(1 / 2) * a v v` yields the linear LOD reconstruction `lodReconstruct hB ι hι V_h v_h`.
Because `hmmReconstruct` differs from `lodReconstruct` by the `v_h`-independent fine-scale Riesz
element `fineScaleRiesz hB ι hι V_h ℓ ∈ V_f` and `lodReconstruct v_h` is `a`-orthogonal to `V_f`,
the quadratic energy decouples identically and both reconstruction schemes produce the exact
same coarse Galerkin solution.

## Main declarations

* `FiniteElement.coarseL2Proj`: continuous linear `H`-orthogonal projection `V →L[ℝ] V_h`.
* `FiniteElement.fineScaleSubmodule`: closed fine-scale kernel `ker (coarseL2Proj ...)`.
* `FiniteElement.fineScaleCorrector`: fine-scale `a`-orthogonal corrector `V →L[ℝ] V_f`.
* `FiniteElement.lodReconstruct`: homogeneous LOD reconstruction `V_h →L[ℝ] V` mapping `v_h` to
  `v_h + fineScaleCorrector v_h`.
* `FiniteElement.idealMultiscaleSpace`: closed ideal multiscale range
  `LinearMap.range lodReconstruct`.
* `FiniteElement.fineScaleRiesz`: fine-scale Lax–Milgram Riesz lift `StrongDual ℝ V →L[ℝ] V_f`.
* `FiniteElement.hmmReconstruct`: constrained Dirichlet-energy reconstruction `v_h ↦ R(v_h)`.
* `FiniteElement.hmmMacroEnergy`: macroscopic HMM energy `v_h ↦ J(R(v_h))`.
* `FiniteElement.hmmReconstruct_eq_lodReconstruct_add`: additive splitting
  `R(v_h) = R_h(v_h) + R_f(ℓ)`.
* `FiniteElement.hmmMacroEnergy_eq_lod_add_fineScale`: exact energy decoupling
  `J(R(v_h)) = J(R_h(v_h)) + J(R_f(ℓ))`.
* `FiniteElement.hmmMacroEnergy_minimizer_iff_lod_minimizer`: equivalence of macroscopic minimizers.
* `FiniteElement.energyNorm_solutionOfFunctional_sub_galerkinSolution_le_of_fineScale_bound`:
  energy-norm convergence bound `√(a(u - u_h^ms, u - u_h^ms)) ≤ C_P * (h / √α) * ‖f‖`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace FiniteElement

universe u v

section CoarseProjection

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bounded linear inclusion `V_h →L[ℝ] V_h.map ι.toLinearMap` induced by `ι : V →L[ℝ] H`. -/
def coarseImageMap (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) :
    V_h →L[ℝ] V_h.map ι.toLinearMap :=
  (ι.comp V_h.subtypeL).codRestrict (V_h.map ι.toLinearMap) fun x ↦ ⟨x.1, x.2, rfl⟩

/-- Linear equivalence between `V_h` and `V_h.map ι.toLinearMap` induced by an injective
continuous linear embedding `ι : V →L[ℝ] H`. -/
def coarseImageLinearEquiv (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) : V_h ≃ₗ[ℝ] V_h.map ι.toLinearMap :=
  LinearEquiv.ofBijective (coarseImageMap ι V_h).toLinearMap
    ⟨fun x y hxy ↦ Subtype.ext (hι (congrArg Subtype.val hxy)),
     by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- Continuous linear equivalence between a complete coarse subspace `V_h` and its complete image
`V_h.map ι.toLinearMap` in the pivot space `H`, obtained via the bounded inverse theorem. -/
def coarseImageContinuousLinearEquiv (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    V_h ≃L[ℝ] V_h.map ι.toLinearMap :=
  (coarseImageLinearEquiv ι hι V_h).toContinuousLinearEquivOfContinuous
    (coarseImageMap ι V_h).continuous

/-- The continuous linear `H`-orthogonal projection `P_0 : V →L[ℝ] V_h` onto a closed coarse
subspace `V_h` whose image in the pivot Hilbert space `H` is complete. -/
def coarseL2Proj (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    V →L[ℝ] V_h :=
  (coarseImageContinuousLinearEquiv ι hι V_h).symm.toContinuousLinearMap.comp
    ((V_h.map ι.toLinearMap).orthogonalProjectionOnto.comp ι)

/-- Definitional unfolding of `FiniteElement.coarseL2Proj`. -/
theorem coarseL2Proj_def (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] (w : V) :
    coarseL2Proj ι hι V_h w =
      (coarseImageContinuousLinearEquiv ι hι V_h).symm
        ((V_h.map ι.toLinearMap).orthogonalProjectionOnto (ι w)) :=
  rfl

/-- Applying `ι` to `coarseL2Proj ι hι V_h w` recovers the `H`-orthogonal projection of `ι w`
onto `V_h.map ι.toLinearMap`. -/
@[simp, grind =]
theorem apply_coarseL2Proj_eq_starProjection (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] (w : V) :
    ι (coarseL2Proj ι hι V_h w : V) = (V_h.map ι.toLinearMap).starProjection (ι w) := by
  have h := (coarseImageContinuousLinearEquiv ι hι V_h).apply_symm_apply
    ((V_h.map ι.toLinearMap).orthogonalProjectionOnto (ι w))
  exact congrArg Subtype.val h

/-- Galerkin orthogonality defining `coarseL2Proj`: `⟪ι (P_0 w), ι z⟫_ℝ = ⟪ι w, ι z⟫_ℝ` for all
`z ∈ V_h`. -/
theorem inner_ι_coarseL2Proj_eq (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (w : V) {z : V} (hz : z ∈ V_h) :
    ⟪ι (coarseL2Proj ι hι V_h w : V), ι z⟫_ℝ = ⟪ι w, ι z⟫_ℝ := by
  rw [apply_coarseL2Proj_eq_starProjection]
  have horth : ι w - (V_h.map ι.toLinearMap).starProjection (ι w) ∈
      (V_h.map ι.toLinearMap)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (ι w)
  have hinner : ⟪ι w - (V_h.map ι.toLinearMap).starProjection (ι w), ι z⟫_ℝ = 0 :=
    (V_h.map ι.toLinearMap).inner_left_of_mem_orthogonal ⟨z, hz, rfl⟩ horth
  rw [inner_sub_left, sub_eq_zero] at hinner
  exact hinner.symm

/-- On elements `z ∈ V_h`, `coarseL2Proj` acts as the identity `⟨z, hz⟩`. -/
@[simp, grind =]
theorem coarseL2Proj_of_mem (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    {z : V} (hz : z ∈ V_h) :
    coarseL2Proj ι hι V_h z = ⟨z, hz⟩ := by
  apply Subtype.ext
  apply hι
  rw [apply_coarseL2Proj_eq_starProjection]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨z, hz, rfl⟩

/-- Idempotence of `coarseL2Proj`. -/
@[grind =]
theorem coarseL2Proj_idem (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] (w : V) :
    coarseL2Proj ι hι V_h (coarseL2Proj ι hι V_h w : V) = coarseL2Proj ι hι V_h w :=
  coarseL2Proj_of_mem ι hι V_h (coarseL2Proj ι hι V_h w).2

/-- The fine-scale detail subspace `V_f = ker (coarseL2Proj ι hι V_h)` of `V`. -/
def fineScaleSubmodule (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    Submodule ℝ V :=
  LinearMap.ker (coarseL2Proj ι hι V_h).toLinearMap

/-- Definitional unfolding of `FiniteElement.fineScaleSubmodule`. -/
theorem fineScaleSubmodule_def (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    fineScaleSubmodule ι hι V_h = LinearMap.ker (coarseL2Proj ι hι V_h).toLinearMap :=
  rfl

/-- `fineScaleSubmodule` is complete as the kernel of a continuous linear map into a Hausdorff
space. -/
instance completeSpace_fineScaleSubmodule (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V] [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)] :
    CompleteSpace (fineScaleSubmodule ι hι V_h) :=
  (isClosed_eq (coarseL2Proj ι hι V_h).continuous continuous_const).completeSpace_coe

/-- Characterization of `fineScaleSubmodule`: `w ∈ V_f` if and only if `ι w` is `H`-orthogonal to
`ι z` for every `z ∈ V_h`. -/
theorem mem_fineScaleSubmodule_iff (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] (w : V) :
    w ∈ fineScaleSubmodule ι hι V_h ↔ ∀ z ∈ V_h, ⟪ι w, ι z⟫_ℝ = 0 := by
  rw [fineScaleSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hw z hz
    rw [← inner_ι_coarseL2Proj_eq ι hι V_h w hz, hw, Submodule.coe_zero, map_zero, inner_zero_left]
  · intro horth
    apply Subtype.ext
    apply hι
    rw [Submodule.coe_zero, map_zero, apply_coarseL2Proj_eq_starProjection,
      ← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
    rintro _ ⟨z, hz, rfl⟩
    rw [real_inner_comm]
    exact horth z hz

/-- Every element `w ∈ fineScaleSubmodule` satisfies `coarseL2Proj ... w = 0`. -/
@[simp, grind =]
theorem coarseL2Proj_of_mem_fineScaleSubmodule (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    {w : V} (hw : w ∈ fineScaleSubmodule ι hι V_h) :
    coarseL2Proj ι hι V_h w = 0 :=
  hw

/-- The fine-scale residual `w - (coarseL2Proj ... w : V)` always lies in `fineScaleSubmodule`. -/
theorem sub_coarseL2Proj_mem_fineScaleSubmodule (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] (w : V) :
    w - (coarseL2Proj ι hι V_h w : V) ∈ fineScaleSubmodule ι hι V_h := by
  rw [fineScaleSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    map_sub, coarseL2Proj_idem, sub_self]

/-- Direct-sum intersection `V_h ⊓ V_f = ⊥`. -/
theorem disjoint_coarse_fineScaleSubmodule (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    Disjoint V_h (fineScaleSubmodule ι hι V_h) := by
  rw [Submodule.disjoint_def]
  intro x hxVh hxVf
  have h1 : coarseL2Proj ι hι V_h x = ⟨x, hxVh⟩ := coarseL2Proj_of_mem ι hι V_h hxVh
  have h2 : coarseL2Proj ι hι V_h x = 0 := hxVf
  exact congrArg Subtype.val (h1.symm.trans h2)

/-- Direct-sum span `V_h ⊔ V_f = ⊤`. -/
theorem sup_coarse_fineScaleSubmodule (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    V_h ⊔ fineScaleSubmodule ι hι V_h = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hdecomp : (coarseL2Proj ι hι V_h w : V) + (w - (coarseL2Proj ι hι V_h w : V)) = w :=
    add_sub_cancel _ _
  rw [← hdecomp]
  exact Submodule.add_mem_sup (coarseL2Proj ι hι V_h w).2
    (sub_coarseL2Proj_mem_fineScaleSubmodule ι hι V_h w)

end CoarseProjection

section MultiscaleOperators

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- The ideal fine-scale corrector operator `C_f : V →L[ℝ] V_f`, sending `w : V` to the unique
element `C_f w ∈ V_f` satisfying `a (C_f w) z = -a w z` for all `z ∈ V_f`. -/
def fineScaleCorrector (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    V →L[ℝ] fineScaleSubmodule ι hι V_h :=
  -((h_a.restrictSubmodule (fineScaleSubmodule ι hι V_h)).solutionOfFunctional.comp
    (((ContinuousLinearMap.compL ℝ (fineScaleSubmodule ι hι V_h) V ℝ).flip
      (fineScaleSubmodule ι hι V_h).subtypeL).comp a))

/-- Definitional unfolding of `FiniteElement.fineScaleCorrector`. -/
theorem fineScaleCorrector_def (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] (w : V) :
    fineScaleCorrector h_a ι hι V_h w =
      -((h_a.restrictSubmodule (fineScaleSubmodule ι hι V_h)).solutionOfFunctional
          ((a w).comp (fineScaleSubmodule ι hι V_h).subtypeL)) :=
  rfl

/-- Variational characterization of `fineScaleCorrector`: `a (C_f w) z = -a w z` for all
`z ∈ V_f`. -/
@[simp, grind =]
theorem apply_fineScaleCorrector_eq (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (w : V) {z : V} (hz : z ∈ fineScaleSubmodule ι hι V_h) :
    a (fineScaleCorrector h_a ι hι V_h w : V) z = -a w z := by
  rw [fineScaleCorrector_def, Submodule.coe_neg, map_neg, neg_apply]
  have h := (h_a.restrictSubmodule (fineScaleSubmodule ι hι V_h)).apply_solutionOfFunctional_eq
    ((a w).comp (fineScaleSubmodule ι hι V_h).subtypeL) ⟨z, hz⟩
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.comp_apply] using congrArg Neg.neg h

/-- Uniqueness of the fine-scale corrector in `V_f`. -/
theorem eq_fineScaleCorrector (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    {w : V} {φ : fineScaleSubmodule ι hι V_h}
    (hφ : ∀ z ∈ fineScaleSubmodule ι hι V_h, a (φ : V) z = -a w z) :
    φ = fineScaleCorrector h_a ι hι V_h w := by
  rw [fineScaleCorrector_def]
  have h := (h_a.restrictSubmodule (fineScaleSubmodule ι hι V_h)).eq_solutionOfFunctional
    (ℓ := (a w).comp (fineScaleSubmodule ι hι V_h).subtypeL) (u := -φ)
    (fun z ↦ by
      change a (-φ : V) z.1 = a w z.1
      rw [map_neg, neg_apply, hφ z.1 z.2, neg_neg])
  have hneg := congrArg Neg.neg h
  simpa only [neg_neg] using hneg

/-- The homogeneous LOD reconstruction operator `R_h : V_h →L[ℝ] V`, mapping `v_h : V_h` to
`v_h + C_f v_h`. -/
def lodReconstruct (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    V_h →L[ℝ] V :=
  V_h.subtypeL + (fineScaleSubmodule ι hι V_h).subtypeL.comp
    ((fineScaleCorrector h_a ι hι V_h).comp V_h.subtypeL)

/-- Definitional unfolding of `FiniteElement.lodReconstruct`. -/
theorem lodReconstruct_def (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] (v_h : V_h) :
    lodReconstruct h_a ι hι V_h v_h =
      (v_h : V) + (fineScaleCorrector h_a ι hι V_h (v_h : V) : V) :=
  rfl

/-- Applying `coarseL2Proj` to `lodReconstruct ... v_h` recovers `v_h`. -/
@[simp, grind =]
theorem coarseL2Proj_lodReconstruct (h_a : IsCoercive a) (ι : V →L[ℝ] H)
    (hι : Function.Injective ι) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)] (v_h : V_h) :
    coarseL2Proj ι hι V_h (lodReconstruct h_a ι hι V_h v_h) = v_h := by
  rw [lodReconstruct_def, map_add, coarseL2Proj_of_mem ι hι V_h v_h.2,
    coarseL2Proj_of_mem_fineScaleSubmodule ι hι V_h (fineScaleCorrector h_a ι hι V_h (v_h : V)).2,
    add_zero]

/-- `lodReconstruct ... v_h` is `a`-orthogonal to every fine-scale test function `z ∈ V_f`. -/
@[simp, grind =]
theorem apply_lodReconstruct_eq_zero (h_a : IsCoercive a) (ι : V →L[ℝ] H)
    (hι : Function.Injective ι) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)] (v_h : V_h)
    {z : V} (hz : z ∈ fineScaleSubmodule ι hι V_h) :
    a (lodReconstruct h_a ι hι V_h v_h) z = 0 := by
  rw [lodReconstruct_def, map_add, add_apply,
    apply_fineScaleCorrector_eq h_a ι hι V_h (v_h : V) hz, add_neg_cancel]

/-- Injectivity of `lodReconstruct`. -/
theorem lodReconstruct_injective (h_a : IsCoercive a) (ι : V →L[ℝ] H)
    (hι : Function.Injective ι) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)] :
    Function.Injective (lodReconstruct h_a ι hι V_h) := by
  intro x y hxy
  have h := congrArg (coarseL2Proj ι hι V_h) hxy
  simpa only [coarseL2Proj_lodReconstruct] using h

/-- `lodReconstruct h_a ι hι V_h v_h` uniquely minimizes the homogeneous quadratic energy
`a.dirichletEnergy 0` over `{v : V | coarseL2Proj ι hι V_h v = v_h}`. -/
theorem lodReconstruct_eq_dirichletEnergy_zero_minimizer (h_a : IsCoercive a)
    (hSymm : ∀ x y : V, a x y = a y x) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (v_h : V_h) {v : V} (hv : coarseL2Proj ι hι V_h v = v_h) :
    a.dirichletEnergy 0 (lodReconstruct h_a ι hι V_h v_h) ≤ a.dirichletEnergy 0 v ∧
      (a.dirichletEnergy 0 v = a.dirichletEnergy 0 (lodReconstruct h_a ι hι V_h v_h) ↔
        v = lodReconstruct h_a ι hι V_h v_h) := by
  set u₀ := lodReconstruct h_a ι hι V_h v_h
  have hdiff_mem : v - u₀ ∈ fineScaleSubmodule ι hι V_h := by
    rw [fineScaleSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      map_sub, hv, coarseL2Proj_lodReconstruct, sub_self]
  have horth : a u₀ (v - u₀) = 0 := apply_lodReconstruct_eq_zero h_a ι hι V_h v_h hdiff_mem
  have hexpand : a v v = a u₀ u₀ + a (v - u₀) (v - u₀) := by
    have hv_eq : v = u₀ + (v - u₀) := (add_sub_cancel u₀ v).symm
    conv_lhs => rw [hv_eq]
    simp only [map_add, add_apply, horth, hSymm (v - u₀) u₀]
    ring
  have hnonneg : 0 ≤ a (v - u₀) (v - u₀) := h_a.apply_self_nonneg (v - u₀)
  refine ⟨?_, ?_⟩
  · simp only [ContinuousLinearMap.dirichletEnergy_zero_left, hexpand]
    linarith
  · simp only [ContinuousLinearMap.dirichletEnergy_zero_left, hexpand]
    constructor
    · intro heq
      have hzero : a (v - u₀) (v - u₀) = 0 := by linarith
      obtain ⟨α, hα, hcoer⟩ := h_a
      have hnorm : α * ‖v - u₀‖ * ‖v - u₀‖ ≤ 0 := hzero ▸ hcoer (v - u₀)
      have hsq : ‖v - u₀‖ ^ 2 ≤ 0 := by
        have : α * ‖v - u₀‖ ^ 2 ≤ 0 := by
          linarith [show α * ‖v - u₀‖ ^ 2 = α * ‖v - u₀‖ * ‖v - u₀‖ by ring]
        exact nonpos_of_mul_nonpos_right this hα
      have hn0 : ‖v - u₀‖ = 0 := by nlinarith [norm_nonneg (v - u₀)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
    · rintro rfl
      simp

/-- The ideal multiscale subspace `V_h^{ms} = LinearMap.range (lodReconstruct h_a ι hι V_h)` of
`V`. -/
def idealMultiscaleSpace (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    Submodule ℝ V :=
  LinearMap.range (lodReconstruct h_a ι hι V_h).toLinearMap

/-- Definitional unfolding of `FiniteElement.idealMultiscaleSpace`. -/
theorem idealMultiscaleSpace_def (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    idealMultiscaleSpace h_a ι hι V_h =
      LinearMap.range (lodReconstruct h_a ι hι V_h).toLinearMap :=
  rfl

/-- Every `lodReconstruct h_a ι hι V_h v_h` belongs to `idealMultiscaleSpace h_a ι hι V_h`. -/
@[simp]
theorem lodReconstruct_mem_idealMultiscaleSpace (h_a : IsCoercive a) (ι : V →L[ℝ] H)
    (hι : Function.Injective ι) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)] (v_h : V_h) :
    lodReconstruct h_a ι hι V_h v_h ∈ idealMultiscaleSpace h_a ι hι V_h :=
  ⟨v_h, rfl⟩

/-- `idealMultiscaleSpace` is complete because `lodReconstruct` has bounded left inverse
`coarseL2Proj`. -/
instance completeSpace_idealMultiscaleSpace (h_a : IsCoercive a) (ι : V →L[ℝ] H)
    (hι : Function.Injective ι) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)] :
    CompleteSpace (idealMultiscaleSpace h_a ι hι V_h) := by
  have hclosed : IsClosed (idealMultiscaleSpace h_a ι hι V_h : Set V) := by
    have heq : (idealMultiscaleSpace h_a ι hι V_h : Set V) =
        {w : V | lodReconstruct h_a ι hι V_h (coarseL2Proj ι hι V_h w) = w} := by
      ext w
      constructor
      · rintro ⟨v_h, rfl⟩
        change lodReconstruct h_a ι hι V_h
          (coarseL2Proj ι hι V_h (lodReconstruct h_a ι hι V_h v_h)) =
          lodReconstruct h_a ι hι V_h v_h
        rw [coarseL2Proj_lodReconstruct]
      · intro hw
        exact ⟨coarseL2Proj ι hι V_h w, hw⟩
    rw [heq]
    exact isClosed_eq
      ((lodReconstruct h_a ι hι V_h).continuous.comp (coarseL2Proj ι hι V_h).continuous)
      continuous_id
  exact hclosed.completeSpace_coe

/-- Every element of `idealMultiscaleSpace` is `a`-orthogonal to `fineScaleSubmodule`. -/
theorem apply_idealMultiscaleSpace_fineScale_eq_zero (h_a : IsCoercive a) (ι : V →L[ℝ] H)
    (hι : Function.Injective ι) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)]
    {u_ms : V} (hu : u_ms ∈ idealMultiscaleSpace h_a ι hι V_h)
    {w : V} (hw : w ∈ fineScaleSubmodule ι hι V_h) :
    a u_ms w = 0 := by
  rcases hu with ⟨v_h, rfl⟩
  exact apply_lodReconstruct_eq_zero h_a ι hι V_h v_h hw

/-- The fine-scale Lax–Milgram Riesz lift `R_f : StrongDual ℝ V →L[ℝ] V_f`, sending a forcing
functional `ℓ` to the unique `R_f(ℓ) ∈ V_f` satisfying `a (R_f(ℓ)) w = ℓ w` for all `w ∈ V_f`. -/
def fineScaleRiesz (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] :
    StrongDual ℝ V →L[ℝ] fineScaleSubmodule ι hι V_h :=
  (h_a.restrictSubmodule (fineScaleSubmodule ι hι V_h)).solutionOfFunctional.comp
    ((ContinuousLinearMap.compL ℝ (fineScaleSubmodule ι hι V_h) V ℝ).flip
      (fineScaleSubmodule ι hι V_h).subtypeL)

/-- Definitional unfolding of `FiniteElement.fineScaleRiesz`. -/
theorem fineScaleRiesz_def (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) :
    fineScaleRiesz h_a ι hι V_h ℓ =
      (h_a.restrictSubmodule (fineScaleSubmodule ι hι V_h)).solutionOfFunctional
        (ℓ.comp (fineScaleSubmodule ι hι V_h).subtypeL) :=
  rfl

/-- Variational characterization of `fineScaleRiesz`: `a (R_f(ℓ)) w = ℓ w` for all `w ∈ V_f`. -/
@[simp, grind =]
theorem apply_fineScaleRiesz_eq (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) {w : V} (hw : w ∈ fineScaleSubmodule ι hι V_h) :
    a (fineScaleRiesz h_a ι hι V_h ℓ : V) w = ℓ w := by
  rw [fineScaleRiesz_def]
  have h := (h_a.restrictSubmodule (fineScaleSubmodule ι hι V_h)).apply_solutionOfFunctional_eq
    (ℓ.comp (fineScaleSubmodule ι hι V_h).subtypeL) ⟨w, hw⟩
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.comp_apply] using h

/-- Uniqueness of `fineScaleRiesz` in `V_f`. -/
theorem eq_fineScaleRiesz (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    {ℓ : StrongDual ℝ V} {r_f : fineScaleSubmodule ι hι V_h}
    (hr : ∀ w ∈ fineScaleSubmodule ι hι V_h, a (r_f : V) w = ℓ w) :
    r_f = fineScaleRiesz h_a ι hι V_h ℓ := by
  rw [fineScaleRiesz_def]
  exact (h_a.restrictSubmodule (fineScaleSubmodule ι hι V_h)).eq_solutionOfFunctional
    (ℓ := ℓ.comp (fineScaleSubmodule ι hι V_h).subtypeL) (u := r_f)
    (fun w ↦ hr w.1 w.2)

/-- The inhomogeneous HMM reconstruction operator `R : V_h → V` associated with forcing
`ℓ : StrongDual ℝ V`, defined by `R(v_h) = lodReconstruct v_h + fineScaleRiesz ℓ`. -/
def hmmReconstruct (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) (v_h : V_h) : V :=
  lodReconstruct h_a ι hι V_h v_h + (fineScaleRiesz h_a ι hι V_h ℓ : V)

/-- Definitional unfolding of `FiniteElement.hmmReconstruct`. -/
theorem hmmReconstruct_def (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) (v_h : V_h) :
    hmmReconstruct h_a ι hι V_h ℓ v_h =
      lodReconstruct h_a ι hι V_h v_h + (fineScaleRiesz h_a ι hι V_h ℓ : V) :=
  rfl

/-- Additive decomposition `R(v_h) = R_h(v_h) + R_f(ℓ)` between the HMM and LOD reconstruction
operators. -/
theorem hmmReconstruct_eq_lodReconstruct_add (h_a : IsCoercive a) (ι : V →L[ℝ] H)
    (hι : Function.Injective ι) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)] (ℓ : StrongDual ℝ V) (v_h : V_h) :
    hmmReconstruct h_a ι hι V_h ℓ v_h =
      lodReconstruct h_a ι hι V_h v_h + (fineScaleRiesz h_a ι hι V_h ℓ : V) :=
  rfl

/-- Applying `coarseL2Proj` to `hmmReconstruct h_a ι hι V_h ℓ v_h` yields `v_h`. -/
@[simp, grind =]
theorem coarseL2Proj_hmmReconstruct (h_a : IsCoercive a) (ι : V →L[ℝ] H)
    (hι : Function.Injective ι) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)] (ℓ : StrongDual ℝ V) (v_h : V_h) :
    coarseL2Proj ι hι V_h (hmmReconstruct h_a ι hι V_h ℓ v_h) = v_h := by
  rw [hmmReconstruct_def, map_add, coarseL2Proj_lodReconstruct,
    coarseL2Proj_of_mem_fineScaleSubmodule ι hι V_h (fineScaleRiesz h_a ι hι V_h ℓ).2, add_zero]

/-- Fine-scale Euler–Lagrange equation for `hmmReconstruct`: `a (R(v_h)) w = ℓ w` for every
`w ∈ V_f`. -/
@[simp, grind =]
theorem apply_hmmReconstruct_eq (h_a : IsCoercive a) (ι : V →L[ℝ] H)
    (hι : Function.Injective ι) (V_h : Submodule ℝ V) [CompleteSpace V_h]
    [CompleteSpace (V_h.map ι.toLinearMap)] (ℓ : StrongDual ℝ V) (v_h : V_h)
    {w : V} (hw : w ∈ fineScaleSubmodule ι hι V_h) :
    a (hmmReconstruct h_a ι hι V_h ℓ v_h) w = ℓ w := by
  rw [hmmReconstruct_def, map_add, add_apply,
    apply_lodReconstruct_eq_zero h_a ι hι V_h v_h hw,
    apply_fineScaleRiesz_eq h_a ι hι V_h ℓ hw, zero_add]

/-- Constrained energy minimization characterization of `hmmReconstruct`:
`R(v_h)` uniquely minimizes `a.dirichletEnergy ℓ` over `{v : V | coarseL2Proj ι hι V_h v = v_h}`. -/
theorem hmmReconstruct_eq_dirichletEnergy_minimizer (h_a : IsCoercive a)
    (hSymm : ∀ x y : V, a x y = a y x) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) (v_h : V_h) {v : V} (hv : coarseL2Proj ι hι V_h v = v_h) :
    a.dirichletEnergy ℓ (hmmReconstruct h_a ι hι V_h ℓ v_h) ≤ a.dirichletEnergy ℓ v ∧
      (a.dirichletEnergy ℓ v = a.dirichletEnergy ℓ (hmmReconstruct h_a ι hι V_h ℓ v_h) ↔
        v = hmmReconstruct h_a ι hι V_h ℓ v_h) := by
  set u := hmmReconstruct h_a ι hι V_h ℓ v_h
  have hdiff_mem : v - u ∈ fineScaleSubmodule ι hι V_h := by
    rw [fineScaleSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      map_sub, hv, coarseL2Proj_hmmReconstruct, sub_self]
  have horth : a u (v - u) = ℓ (v - u) := apply_hmmReconstruct_eq h_a ι hι V_h ℓ v_h hdiff_mem
  have hexpand : a.dirichletEnergy ℓ v =
      a.dirichletEnergy ℓ u + (1 / 2 : ℝ) * a (v - u) (v - u) := by
    have hv_eq : v = u + (v - u) := (add_sub_cancel u v).symm
    simp only [ContinuousLinearMap.dirichletEnergy_def]
    conv_lhs => rw [hv_eq]
    simp only [map_add, add_apply, horth, hSymm (v - u) u]
    ring
  have hnonneg : 0 ≤ a (v - u) (v - u) := h_a.apply_self_nonneg (v - u)
  refine ⟨?_, ?_⟩
  · rw [hexpand]
    linarith
  · rw [hexpand]
    constructor
    · intro heq
      have hzero : a (v - u) (v - u) = 0 := by linarith
      obtain ⟨α, hα, hcoer⟩ := h_a
      have hnorm : α * ‖v - u‖ ^ 2 ≤ 0 := by
        have := hzero ▸ hcoer (v - u)
        linarith [show α * ‖v - u‖ ^ 2 = α * ‖v - u‖ * ‖v - u‖ by ring]
      have hn0 : ‖v - u‖ = 0 := by
        nlinarith [norm_nonneg (v - u), nonpos_of_mul_nonpos_right hnorm hα]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
    · rintro rfl
      simp

/-- Existence and uniqueness of the coarse Lagrange multiplier `μ_h : V_h` enforcing the
constraint `coarseL2Proj v = v_h`: for every `w : V`,
`a (hmmReconstruct h_a ι hι V_h ℓ v_h) w - ℓ w + ⟪ι μ_h, ι (coarseL2Proj ι hι V_h w)⟫_ℝ = 0`. -/
theorem existsUnique_lagrangeMultiplier_hmmReconstruct (h_a : IsCoercive a)
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) (v_h : V_h) :
    ∃! μ_h : V_h, ∀ w : V,
      a (hmmReconstruct h_a ι hι V_h ℓ v_h) w - ℓ w +
        ⟪ι (μ_h : V), ι (coarseL2Proj ι hι V_h w : V)⟫_ℝ = 0 := by
  set u := hmmReconstruct h_a ι hι V_h ℓ v_h
  set W_H : Submodule ℝ H := V_h.map ι.toLinearMap
  let L_H : W_H →L[ℝ] ℝ :=
    (ℓ - a u).comp
      (V_h.subtypeL.comp (coarseImageContinuousLinearEquiv ι hι V_h).symm.toContinuousLinearMap)
  set g_H : W_H := (InnerProductSpace.toDual ℝ W_H).symm L_H
  set μ_h : V_h := (coarseImageContinuousLinearEquiv ι hι V_h).symm g_H
  have hμ_image : ι (μ_h : V) = (g_H : H) := by
    have h := (coarseImageContinuousLinearEquiv ι hι V_h).apply_symm_apply g_H
    exact congrArg Subtype.val h
  have h_eval : ∀ z : V_h,
      ⟪ι (μ_h : V), ι (z : V)⟫_ℝ = ℓ (z : V) - a u (z : V) := by
    intro z
    let z_H : W_H := coarseImageContinuousLinearEquiv ι hι V_h z
    have hz_val : (z_H : H) = ι (z : V) := rfl
    have hz_symm : (coarseImageContinuousLinearEquiv ι hι V_h).symm z_H = z :=
      (coarseImageContinuousLinearEquiv ι hι V_h).symm_apply_apply z
    calc
      ⟪ι (μ_h : V), ι (z : V)⟫_ℝ = ⟪g_H, z_H⟫_ℝ := by
        rw [hμ_image, ← hz_val]; rfl
      _ = L_H z_H := InnerProductSpace.toDual_symm_apply (x := z_H) (y := L_H)
      _ = ℓ (z : V) - a u (z : V) := by
        simp only [L_H, ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearEquiv.coe_coe, Submodule.subtypeL_apply, hz_symm]
  refine ⟨μ_h, fun w ↦ ?_, fun μ' hμ' ↦ ?_⟩
  · have hw_decomp : w = (coarseL2Proj ι hι V_h w : V) + (w - (coarseL2Proj ι hι V_h w : V)) :=
      (add_sub_cancel _ _).symm
    have hw_fine : w - (coarseL2Proj ι hι V_h w : V) ∈ fineScaleSubmodule ι hι V_h :=
      sub_coarseL2Proj_mem_fineScaleSubmodule ι hι V_h w
    have h_on_fine : a u (w - (coarseL2Proj ι hι V_h w : V)) -
        ℓ (w - (coarseL2Proj ι hι V_h w : V)) = 0 :=
      sub_eq_zero.mpr (apply_hmmReconstruct_eq h_a ι hι V_h ℓ v_h hw_fine)
    have h_on_coarse := h_eval (coarseL2Proj ι hι V_h w)
    have hsplit : a u w - ℓ w =
        (a u (coarseL2Proj ι hι V_h w : V) - ℓ (coarseL2Proj ι hι V_h w : V)) +
          (a u (w - (coarseL2Proj ι hι V_h w : V)) -
            ℓ (w - (coarseL2Proj ι hι V_h w : V))) := by
      conv_lhs => rw [hw_decomp]
      rw [map_add, map_add]
      ring
    linarith
  · apply Subtype.ext
    apply hι
    have hsub : ∀ z ∈ V_h, ⟪ι ((μ' - μ_h : V_h) : V), ι z⟫_ℝ = 0 := by
      intro z hz
      have h1 := hμ' z
      rw [coarseL2Proj_of_mem ι hι V_h hz] at h1
      have h2 := h_eval ⟨z, hz⟩
      rw [Submodule.coe_sub, map_sub, inner_sub_left]
      linarith
    have hself := hsub ((μ' - μ_h : V_h) : V) (μ' - μ_h).2
    rw [inner_self_eq_zero, Submodule.coe_sub, map_sub, sub_eq_zero] at hself
    exact hself

/-- The macroscopic HMM energy `J_h(v_h) = a.dirichletEnergy ℓ (hmmReconstruct ... ℓ v_h)` on
`V_h`. -/
def hmmMacroEnergy (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) (v_h : V_h) : ℝ :=
  a.dirichletEnergy ℓ (hmmReconstruct h_a ι hι V_h ℓ v_h)

/-- Definitional unfolding of `FiniteElement.hmmMacroEnergy`. -/
theorem hmmMacroEnergy_def (h_a : IsCoercive a) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) (v_h : V_h) :
    hmmMacroEnergy h_a ι hι V_h ℓ v_h =
      a.dirichletEnergy ℓ (hmmReconstruct h_a ι hι V_h ℓ v_h) :=
  rfl

/-- Exact energy decoupling between the HMM macroscopic energy `J(R(v_h))` and the LOD
macroscopic energy `J(R_h(v_h))`: `J(R(v_h)) = J(R_h(v_h)) + J(R_f(ℓ))`. -/
theorem hmmMacroEnergy_eq_lod_add_fineScale (h_a : IsCoercive a)
    (hSymm : ∀ x y : V, a x y = a y x) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) (v_h : V_h) :
    hmmMacroEnergy h_a ι hι V_h ℓ v_h =
      a.dirichletEnergy ℓ (lodReconstruct h_a ι hι V_h v_h) +
        a.dirichletEnergy ℓ (fineScaleRiesz h_a ι hι V_h ℓ : V) := by
  rw [hmmMacroEnergy_def, hmmReconstruct_def]
  set r_h := lodReconstruct h_a ι hι V_h v_h
  set r_f := (fineScaleRiesz h_a ι hι V_h ℓ : V)
  have horth : a r_h r_f = 0 :=
    apply_lodReconstruct_eq_zero h_a ι hι V_h v_h (fineScaleRiesz h_a ι hι V_h ℓ).2
  simp only [ContinuousLinearMap.dirichletEnergy_def, map_add, add_apply,
    horth, hSymm r_f r_h]
  ring

/-- Equivalence of macroscopic minimizers: `u_h : V_h` minimizes `hmmMacroEnergy h_a ι hι V_h ℓ`
over `V_h` if and only if `u_h` minimizes `v_h ↦ a.dirichletEnergy ℓ (lodReconstruct ... v_h)`
over `V_h`. -/
theorem hmmMacroEnergy_minimizer_iff_lod_minimizer (h_a : IsCoercive a)
    (hSymm : ∀ x y : V, a x y = a y x) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) (u_h : V_h) :
    (∀ v_h : V_h, hmmMacroEnergy h_a ι hι V_h ℓ u_h ≤ hmmMacroEnergy h_a ι hι V_h ℓ v_h) ↔
      (∀ v_h : V_h, a.dirichletEnergy ℓ (lodReconstruct h_a ι hι V_h u_h) ≤
        a.dirichletEnergy ℓ (lodReconstruct h_a ι hι V_h v_h)) := by
  constructor
  · intro hmin v_h
    have h := hmin v_h
    rw [hmmMacroEnergy_eq_lod_add_fineScale h_a hSymm ι hι V_h ℓ u_h,
      hmmMacroEnergy_eq_lod_add_fineScale h_a hSymm ι hι V_h ℓ v_h] at h
    linarith
  · intro hmin v_h
    rw [hmmMacroEnergy_eq_lod_add_fineScale h_a hSymm ι hι V_h ℓ u_h,
      hmmMacroEnergy_eq_lod_add_fineScale h_a hSymm ι hι V_h ℓ v_h]
    linarith [hmin v_h]

/-- The coarse projection `u_h := coarseL2Proj ι hι V_h (h_a.solutionOfFunctional ℓ)` of the
exact solution `u` simultaneously minimizes `hmmMacroEnergy` and `v_h ↦ J(R_h(v_h))`, satisfies
`hmmReconstruct h_a ι hι V_h ℓ u_h = h_a.solutionOfFunctional ℓ`, and satisfies
`lodReconstruct h_a ι hι V_h u_h = h_a.galerkinSolution (idealMultiscaleSpace h_a ι hι V_h) ℓ`. -/
theorem hmmReconstruct_coarseL2Proj_solutionOfFunctional (h_a : IsCoercive a)
    (hSymm : ∀ x y : V, a x y = a y x) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) :
    let u := h_a.solutionOfFunctional ℓ
    let u_h := coarseL2Proj ι hι V_h u
    hmmReconstruct h_a ι hι V_h ℓ u_h = u ∧
      (lodReconstruct h_a ι hι V_h u_h : V) =
        (h_a.galerkinSolution (idealMultiscaleSpace h_a ι hι V_h) ℓ : V) ∧
      (∀ v_h : V_h, hmmMacroEnergy h_a ι hι V_h ℓ u_h ≤ hmmMacroEnergy h_a ι hι V_h ℓ v_h) ∧
      (∀ v_h : V_h, a.dirichletEnergy ℓ (lodReconstruct h_a ι hι V_h u_h) ≤
        a.dirichletEnergy ℓ (lodReconstruct h_a ι hι V_h v_h)) := by
  intro u u_h
  have hu_eq : hmmReconstruct h_a ι hι V_h ℓ u_h = u := by
    have hmin_u : ∀ v : V, a.dirichletEnergy ℓ u ≤ a.dirichletEnergy ℓ v := by
      intro v
      have horth : a u (v - u) = ℓ (v - u) := h_a.apply_solutionOfFunctional_eq ℓ (v - u)
      have hv_eq : v = u + (v - u) := (add_sub_cancel u v).symm
      have hexpand : a.dirichletEnergy ℓ v =
          a.dirichletEnergy ℓ u + (1 / 2 : ℝ) * a (v - u) (v - u) := by
        simp only [ContinuousLinearMap.dirichletEnergy_def]
        conv_lhs => rw [hv_eq]
        simp only [map_add, add_apply, horth, hSymm (v - u) u]
        ring
      rw [hexpand]
      linarith [h_a.apply_self_nonneg (v - u)]
    have hmin_r := hmmReconstruct_eq_dirichletEnergy_minimizer h_a hSymm ι hι V_h ℓ u_h
      (v := u) rfl
    have heq_val : a.dirichletEnergy ℓ u =
        a.dirichletEnergy ℓ (hmmReconstruct h_a ι hι V_h ℓ u_h) :=
      le_antisymm (hmin_u _) hmin_r.1
    exact (hmin_r.2.mp heq_val).symm
  have hlod_gal : (lodReconstruct h_a ι hι V_h u_h : V) =
      (h_a.galerkinSolution (idealMultiscaleSpace h_a ι hι V_h) ℓ : V) := by
    refine congrArg Subtype.val
      (h_a.eq_galerkinSolution (idealMultiscaleSpace h_a ι hι V_h)
        (u_W := ⟨lodReconstruct h_a ι hι V_h u_h,
          lodReconstruct_mem_idealMultiscaleSpace h_a ι hι V_h u_h⟩) ?_)
    rintro w ⟨v_h, rfl⟩
    have h1 : a u (lodReconstruct h_a ι hι V_h v_h) = ℓ (lodReconstruct h_a ι hι V_h v_h) :=
      h_a.apply_solutionOfFunctional_eq ℓ _
    have h2 : a (fineScaleRiesz h_a ι hι V_h ℓ : V) (lodReconstruct h_a ι hι V_h v_h) = 0 := by
      rw [hSymm]
      exact apply_lodReconstruct_eq_zero h_a ι hι V_h v_h (fineScaleRiesz h_a ι hι V_h ℓ).2
    have h3 : u = lodReconstruct h_a ι hι V_h u_h + (fineScaleRiesz h_a ι hι V_h ℓ : V) :=
      hu_eq.symm
    rw [h3, map_add, add_apply, h2, add_zero] at h1
    exact h1
  have hmin_lod : ∀ v_h : V_h, a.dirichletEnergy ℓ (lodReconstruct h_a ι hι V_h u_h) ≤
      a.dirichletEnergy ℓ (lodReconstruct h_a ι hι V_h v_h) := by
    intro v_h
    rw [hlod_gal]
    exact h_a.dirichletEnergy_galerkinSolution_le (idealMultiscaleSpace h_a ι hι V_h) hSymm ℓ
      (lodReconstruct_mem_idealMultiscaleSpace h_a ι hι V_h v_h)
  have hmin_hmm : ∀ v_h : V_h,
      hmmMacroEnergy h_a ι hι V_h ℓ u_h ≤ hmmMacroEnergy h_a ι hι V_h ℓ v_h :=
    (hmmMacroEnergy_minimizer_iff_lod_minimizer h_a hSymm ι hι V_h ℓ u_h).mpr hmin_lod
  exact ⟨hu_eq, hlod_gal, hmin_hmm, hmin_lod⟩

/-- Exact error identity `u - u_h^{ms} = R_f(ℓ)` between the exact solution `u` and the
multiscale Galerkin solution `u_h^{ms} = lodReconstruct (coarseL2Proj u)`. -/
theorem solutionOfFunctional_sub_galerkinSolution_idealMultiscaleSpace (h_a : IsCoercive a)
    (hSymm : ∀ x y : V, a x y = a y x) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (ℓ : StrongDual ℝ V) :
    h_a.solutionOfFunctional ℓ -
        (h_a.galerkinSolution (idealMultiscaleSpace h_a ι hι V_h) ℓ : V) =
      (fineScaleRiesz h_a ι hι V_h ℓ : V) := by
  obtain ⟨hu_eq, hlod_gal, _, _⟩ :=
    hmmReconstruct_coarseL2Proj_solutionOfFunctional h_a hSymm ι hι V_h ℓ
  rw [← hlod_gal, ← hu_eq, coarseL2Proj_hmmReconstruct, hmmReconstruct_def]
  exact add_sub_cancel_left
    (lodReconstruct h_a ι hι V_h (coarseL2Proj ι hι V_h (h_a.solutionOfFunctional ℓ)))
    (fineScaleRiesz h_a ι hι V_h ℓ : V)

/-- Energy-norm convergence estimate for the multiscale Galerkin solution: if `ℓ = ι.gelfandDual f`
for `f : H`, `a v v ≥ α * ‖v‖ ^ 2` for all `v : V` (`α > 0`), and every `w ∈ V_f` satisfies
`‖ι w‖ ≤ C_P * h * ‖w‖` (`0 ≤ C_P`, `0 ≤ h`), then
`Real.sqrt (a (u - u_h^{ms}) (u - u_h^{ms})) ≤ C_P * (h / Real.sqrt α) * ‖f‖`. -/
theorem energyNorm_solutionOfFunctional_sub_galerkinSolution_le_of_fineScale_bound
    (h_a : IsCoercive a) (hSymm : ∀ x y : V, a x y = a y x)
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    {α C_P h : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hCP : 0 ≤ C_P) (hh : 0 ≤ h)
    (hfine : ∀ w ∈ fineScaleSubmodule ι hι V_h, ‖ι w‖ ≤ C_P * h * ‖w‖) (f : H) :
    let u := h_a.solutionOfFunctional (ι.gelfandDual f)
    let u_ms := (h_a.galerkinSolution (idealMultiscaleSpace h_a ι hι V_h) (ι.gelfandDual f) : V)
    Real.sqrt (a (u - u_ms) (u - u_ms)) ≤ C_P * (h / Real.sqrt α) * ‖f‖ := by
  intro u u_ms
  have herr : u - u_ms = (fineScaleRiesz h_a ι hι V_h (ι.gelfandDual f) : V) :=
    solutionOfFunctional_sub_galerkinSolution_idealMultiscaleSpace h_a hSymm ι hι V_h
      (ι.gelfandDual f)
  set r_f := (fineScaleRiesz h_a ι hι V_h (ι.gelfandDual f) : V)
  have hr_mem : r_f ∈ fineScaleSubmodule ι hι V_h :=
    (fineScaleRiesz h_a ι hι V_h (ι.gelfandDual f)).2
  rw [herr]
  have h_energy_eq : a r_f r_f = ⟪f, ι r_f⟫_ℝ := by
    rw [apply_fineScaleRiesz_eq h_a ι hι V_h (ι.gelfandDual f) hr_mem,
      ContinuousLinearMap.gelfandDual_apply]
  have h_cs : ⟪f, ι r_f⟫_ℝ ≤ ‖f‖ * ‖ι r_f‖ := real_inner_le_norm f (ι r_f)
  have h_poin : ‖ι r_f‖ ≤ C_P * h * ‖r_f‖ := hfine r_f hr_mem
  have h_norm_le : ‖r_f‖ ≤ Real.sqrt (a r_f r_f) / Real.sqrt α := by
    have h1 : α * ‖r_f‖ ^ 2 ≤ a r_f r_f := hcoer r_f
    have h2 : Real.sqrt (α * ‖r_f‖ ^ 2) ≤ Real.sqrt (a r_f r_f) := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg r_f)] at h2
    rwa [le_div_iff₀' (Real.sqrt_pos.mpr hα)]
  rcases eq_or_lt_of_le (h_a.apply_self_nonneg r_f) with h0 | hpos
  · rw [← h0, Real.sqrt_zero]
    exact mul_nonneg (mul_nonneg hCP (div_nonneg hh (Real.sqrt_nonneg α))) (norm_nonneg f)
  · have hsqrt_pos : 0 < Real.sqrt (a r_f r_f) := Real.sqrt_pos.mpr hpos
    have hsq_bound : Real.sqrt (a r_f r_f) * Real.sqrt (a r_f r_f) ≤
        (C_P * (h / Real.sqrt α) * ‖f‖) * Real.sqrt (a r_f r_f) := by
      calc
        Real.sqrt (a r_f r_f) * Real.sqrt (a r_f r_f) = a r_f r_f :=
          Real.mul_self_sqrt hpos.le
        _ = ⟪f, ι r_f⟫_ℝ := h_energy_eq
        _ ≤ ‖f‖ * ‖ι r_f‖ := h_cs
        _ ≤ ‖f‖ * (C_P * h * ‖r_f‖) := mul_le_mul_of_nonneg_left h_poin (norm_nonneg f)
        _ ≤ ‖f‖ * (C_P * h * (Real.sqrt (a r_f r_f) / Real.sqrt α)) := by
          gcongr
        _ = (C_P * (h / Real.sqrt α) * ‖f‖) * Real.sqrt (a r_f r_f) := by ring
    exact le_of_mul_le_mul_right hsq_bound hsqrt_pos

end MultiscaleOperators

section Witness

/-- Non-degenerate 2D Euclidean witness verifying joint consistency and exact energy decoupling of
`FiniteElement.hmmMacroEnergy_eq_lod_add_fineScale` for the anisotropic quadratic form
`a(x, y) = 2 * x 0 * y 0 + 4 * x 1 * y 1` with coarse subspace `V_h = ℝ ∙ e_0`. -/
theorem exists_multiscaleVariational_witness :
    ∃ (V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : CompleteSpace V_h)
      (_ : CompleteSpace
        (V_h.map (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap))
      (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (h_a : IsCoercive a) (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      let _ : CompleteSpace V_h := ‹_›
      let _ : CompleteSpace
          (V_h.map (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap) := ‹_›
      (∃ w ∈ fineScaleSubmodule (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (fun _ _ h ↦ h) V_h, w ≠ 0) ∧
      hmmMacroEnergy h_a (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (fun _ _ h ↦ h) V_h ℓ 0 =
        a.dirichletEnergy ℓ
            (lodReconstruct h_a (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
              (fun _ _ h ↦ h) V_h 0) +
          a.dirichletEnergy ℓ
            (fineScaleRiesz h_a (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
              (fun _ _ h ↦ h) V_h ℓ : EuclideanSpace ℝ (Fin 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  let ι := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hι : Function.Injective ι := fun _ _ h ↦ h
  let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0)) +
      (4 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1))
  have ha_eval : ∀ x y : EuclideanSpace ℝ (Fin 2),
      a x y = 2 * x.ofLp 0 * y.ofLp 0 + 4 * x.ofLp 1 * y.ofLp 1 := by
    intro x y
    change 2 * (x.ofLp 0 * y.ofLp 0) + 4 * (x.ofLp 1 * y.ofLp 1) = _
    ring
  have hSymm : ∀ x y : EuclideanSpace ℝ (Fin 2), a x y = a y x := by
    intro x y
    rw [ha_eval, ha_eval]
    ring
  have h_a : IsCoercive a := by
    refine ⟨2, by norm_num, fun x ↦ ?_⟩
    have hnorm : 2 * ‖x‖ * ‖x‖ = 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
      rw [mul_assoc, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [ha_eval, hnorm]
    nlinarith [sq_nonneg (x.ofLp 1)]
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
  refine ⟨V_h, inferInstance, inferInstance, a, h_a, ℓ, ?_, ?_⟩
  · refine ⟨e₁, ?_, ?_⟩
    · rw [mem_fineScaleSubmodule_iff (ι := ι) (hι := hι)]
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      simp [ι, e₀, e₁, inner_smul_right, EuclideanSpace.inner_single_left]
    · intro h0
      have h1 : e₁ 1 = 0 := by rw [h0]; simp
      simp [e₁] at h1
  · exact hmmMacroEnergy_eq_lod_add_fineScale h_a hSymm ι hι V_h ℓ 0

end Witness

end FiniteElement
