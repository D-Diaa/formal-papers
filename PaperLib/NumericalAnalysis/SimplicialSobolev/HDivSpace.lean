module

public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Planar $H(\mathrm{div}; \Omega)$ Hilbert Spaces and Coordinate-Free Raviart–Thomas Spaces

Constructs the planar domain $H(\mathrm{div}; \Omega)$ Hilbert space `HDiv2D Omega` on any open
subset `Omega` of `EuclideanSpace ℝ (Fin 2)` as a closed submodule of the `L²` value-divergence jet
space, embeds weak Poisson gradients and coordinate `W^{1,2}(\Omega)` pairs into `HDiv2D Omega`,
and develops the coordinate-free planar Brezzi–Douglas–Marini (`physicalBDMSpace k`) and
Raviart–Thomas (`physicalRTSpace k`) polynomial spaces with exact dimensions,
`$[\mathcal{P}_k]^2 + x \mathcal{P}_k$` decomposition, classical divergence properties,
contravariant Piola invariance, and hyperplane normal-component polynomial degree bound.

## Main declarations

* `FiniteElement.HDiv2DJet`, `FiniteElement.hDivSubmodule`, `FiniteElement.HDiv2D`,
  `FiniteElement.HDiv2D.val`, `FiniteElement.HDiv2D.div`, `FiniteElement.HDiv2D.mk`,
  `FiniteElement.HDiv2D.ext_val`: Hilbert space $H(\mathrm{div}; \Omega)$, continuous projections,
  weak-divergence identity, and test-function density uniqueness.
* `FiniteElement.gradHDiv2D`, `FiniteElement.gradHDiv2DOfDirichlet`,
  `FiniteElement.smulConstW1p`, `FiniteElement.ofCoordW1p`: Sobolev constructors embedding weak
  Poisson gradients and coordinate `W^{1,2}(\Omega)` pairs into `HDiv2D Omega`.
* `FiniteElement.evalVec2LM`, `FiniteElement.physicalBDMSpace`, `FiniteElement.physicalRTSpace`,
  `FiniteElement.localRTSpaceEquivPhysicalRTSpace`, `FiniteElement.finrank_physicalRTSpace`,
  `FiniteElement.mem_physicalRTSpace_iff_polyFunSubmodule`: coordinate-free planar BDM/RT spaces,
  exact dimension `(k + 1) * (k + 3)`, and `$[\mathcal{P}_k]^2 + x \mathcal{P}_k$` characterization.
* `FiniteElement.contDiff_of_mem_physicalRTSpace`, `FiniteElement.divVec2`,
  `FiniteElement.divVec2_evalVec2LM`, `FiniteElement.divVec2RTSpaceLM`,
  `FiniteElement.mem_physicalBDMSpace_of_mem_physicalRTSpace_of_divVec2_eq_zero`: smoothness,
  classical trace divergence, and divergence-free $\mathrm{RT}_k \to \mathrm{BDM}_k$ inclusion.
* `FiniteElement.piolaPushVec2`, `FiniteElement.piolaPushPhysicalRTEquiv`,
  `FiniteElement.divVec2_piolaPushVec2`,
  `FiniteElement.exists_mem_polyFunSubmodule_inner_normal_of_mem_physicalRTSpace`,
  `FiniteElement.exists_mem_physicalRTSpace_inner_normal_not_mem_polyFunSubmodule`: contravariant
  Piola invariance, divergence scaling, and hyperplane normal-component degree bound with witness.
-/

public section

namespace FiniteElement

open MeasureTheory TopologicalSpace
open PaperLib.FiniteElement.TaylorHood
open scoped Distributions ENNReal Gradient InnerProductSpace

/-! ### 1. Domain $H(\mathrm{div}; \Omega)$ Hilbert Space (`HDiv2D Omega`) -/

section HDivSpace

/-- Ambient `L²` value-divergence jet space on an open planar domain `Omega : Opens Vec2`. -/
abbrev HDiv2DJet (Omega : Opens Vec2) : Type :=
  WithLp 2 (Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) ×
    Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))

private noncomputable def hDivTestFunctional (Omega : Opens Vec2) (φ : 𝓓(Omega, ℝ)) :
    HDiv2DJet Omega →L[ℝ] ℝ :=
  (innerSL ℝ (TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Omega) 2 φ)).comp
      (WithLp.fstL 2 ℝ _ _) +
    (innerSL ℝ (TauCeti.testFunctionLp (mu := volume) (Omega := Omega) 2 φ)).comp
      (WithLp.sndL 2 ℝ _ _)

private lemma inner_gradientTestFunctionLp_eq_setIntegral {Omega : Opens Vec2}
    (φ : 𝓓(Omega, ℝ)) (τ : Lp Vec2 2 (volume.restrict (Omega : Set Vec2))) :
    ⟪TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Omega) 2 φ, τ⟫_ℝ =
      ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (τ x) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ]
    with x hx; rw [hx, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]

private lemma inner_testFunctionLp_eq_setIntegral {Omega : Opens Vec2}
    (φ : 𝓓(Omega, ℝ)) (d : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    ⟪TauCeti.testFunctionLp (mu := volume) (Omega := Omega) 2 φ, d⟫_ℝ =
      ∫ x in (Omega : Set Vec2), d x * φ x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ] with x hx
  simp [hx, RCLike.inner_apply]

private lemma hDivTestFunctional_apply {Omega : Opens Vec2} (φ : 𝓓(Omega, ℝ))
    (J : HDiv2DJet Omega) :
    hDivTestFunctional Omega φ J =
      (∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (J.fst x)) +
        ∫ x in (Omega : Set Vec2), J.snd x * φ x := by
  simp only [hDivTestFunctional, add_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply]
  rw [inner_gradientTestFunctionLp_eq_setIntegral, inner_testFunctionLp_eq_setIntegral]

/-- Closed submodule of `HDiv2DJet Omega` cut out by weak integration by parts on `𝓓(Omega, ℝ)`. -/
noncomputable def hDivSubmodule (Omega : Opens Vec2) : ClosedSubmodule ℝ (HDiv2DJet Omega) :=
  ⨅ φ : 𝓓(Omega, ℝ), (⊥ : ClosedSubmodule ℝ ℝ).comap (hDivTestFunctional Omega φ)

/-- Characterization of membership in `hDivSubmodule Omega` via weak integration by parts. -/
theorem mem_hDivSubmodule_iff {Omega : Opens Vec2} {J : HDiv2DJet Omega} :
    J ∈ hDivSubmodule Omega ↔ ∀ φ : 𝓓(Omega, ℝ),
      ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (J.fst x) =
        -∫ x in (Omega : Set Vec2), J.snd x * φ x := by
  simp only [hDivSubmodule, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot, hDivTestFunctional_apply, add_eq_zero_iff_eq_neg]

/-- The planar $H(\mathrm{div}; \Omega)$ Hilbert space on an open set `Omega ⊆ ℝ²`. -/
abbrev HDiv2D (Omega : Opens Vec2) : Type := (hDivSubmodule Omega).toSubmodule

/-- `HDiv2D Omega` is complete under its `L²` graph norm. -/
instance instCompleteSpaceHDiv2D (Omega : Opens Vec2) : CompleteSpace (HDiv2D Omega) :=
  (hDivSubmodule Omega).isClosed.completeSpace_coe

/-- Smooth test functions `𝓓(Omega, ℝ)` have dense image in `L²(Ω)`. -/
theorem denseRange_testFunctionLp_two (Omega : Opens Vec2) :
    DenseRange (TauCeti.testFunctionLp (mu := volume) (Omega := Omega) 2) := by
  let embed0 : 𝓓(Omega, ℝ) → TauCeti.W1p0 volume Omega 2 := fun φ ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hembed : DenseRange embed0 := by
    rw [DenseRange, Topology.IsInducing.subtypeVal.dense_iff]; intro u
    have hu : (u : TauCeti.W1p volume Omega 2) ∈
        closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Omega 2)) := by
      rw [← TauCeti.coe_w1p0Submodule]; exact u.2
    exact closure_mono (by rintro _ ⟨φ, rfl⟩; exact ⟨embed0 φ, ⟨φ, rfl⟩, rfl⟩) hu
  have hcomp : TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2) ∘ embed0 =
      TauCeti.testFunctionLp (mu := volume) (Omega := Omega) 2 := by ext φ : 1; simp [embed0]
  rw [← hcomp]
  exact (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := Omega)).comp hembed
    TauCeti.W1p0.valueL.continuous

/-- Two `L²(Ω)` functions having equal integrals against all `φ : 𝓓(Omega, ℝ)` are equal. -/
theorem eq_of_forall_setIntegral_mul_testFunction_eq {Omega : Opens Vec2}
    {d₁ d₂ : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
    (h : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x in (Omega : Set Vec2), d₁ x * φ x = ∫ x in (Omega : Set Vec2), d₂ x * φ x) :
    d₁ = d₂ := by
  have hcoe : ((innerSL ℝ d₁ : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →L[ℝ] ℝ) : _ → ℝ) =
      innerSL ℝ d₂ := by
    refine (denseRange_testFunctionLp_two Omega).equalizer
      (innerSL ℝ d₁).continuous (innerSL ℝ d₂).continuous (funext fun φ ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_comm _ d₁, real_inner_comm _ d₂, inner_testFunctionLp_eq_setIntegral,
      inner_testFunctionLp_eq_setIntegral, h φ]
  exact innerSL_inj.mp (DFunLike.coe_injective hcoe)

/-- Uniqueness of weak divergence in `L²(Ω)` for a given vector field `τ : L²(Ω; ℝ²)`. -/
theorem weak_div_unique {Omega : Opens Vec2} {τ : Lp Vec2 2 (volume.restrict (Omega : Set Vec2))}
    {d₁ d₂ : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
    (hd₁ : ∀ φ : 𝓓(Omega, ℝ), ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (τ x) =
      -∫ x in (Omega : Set Vec2), d₁ x * φ x)
    (hd₂ : ∀ φ : 𝓓(Omega, ℝ), ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (τ x) =
      -∫ x in (Omega : Set Vec2), d₂ x * φ x) : d₁ = d₂ :=
  eq_of_forall_setIntegral_mul_testFunction_eq fun φ ↦ neg_injective ((hd₁ φ).symm.trans (hd₂ φ))

namespace HDiv2D
variable {Omega : Opens Vec2}

/-- Continuous linear projection from `HDiv2D Omega` to its `L²(Ω; ℝ²)` vector field. -/
noncomputable def val : HDiv2D Omega →L[ℝ] Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) :=
  (WithLp.fstL 2 ℝ _ _).comp (hDivSubmodule Omega).toSubmodule.subtypeL

/-- Continuous linear projection from `HDiv2D Omega` to its `L²(Ω)` weak divergence. -/
noncomputable def div : HDiv2D Omega →L[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) :=
  (WithLp.sndL 2 ℝ _ _).comp (hDivSubmodule Omega).toSubmodule.subtypeL

theorem val_def (τ : HDiv2D Omega) : val τ = τ.1.fst := by rfl

theorem div_def (τ : HDiv2D Omega) : div τ = τ.1.snd := by rfl

/-- Construct an element of `HDiv2D Omega` from `τ ∈ L²(Ω; ℝ²)`, `d ∈ L²(Ω)`, and weak IBP. -/
noncomputable def mk (τ : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)))
    (d : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (h : ∀ φ : 𝓓(Omega, ℝ), ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (τ x) =
      -∫ x in (Omega : Set Vec2), d x * φ x) : HDiv2D Omega :=
  ⟨WithLp.toLp 2 (τ, d), mem_hDivSubmodule_iff.mpr h⟩

@[simp, grind =] theorem val_mk (τ : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)))
    (d : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (h : ∀ φ : 𝓓(Omega, ℝ), ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (τ x) =
      -∫ x in (Omega : Set Vec2), d x * φ x) : val (mk τ d h) = τ := by rfl

@[simp, grind =] theorem div_mk (τ : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)))
    (d : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (h : ∀ φ : 𝓓(Omega, ℝ), ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (τ x) =
      -∫ x in (Omega : Set Vec2), d x * φ x) : div (mk τ d h) = d := by rfl

/-- Weak-divergence identity for `τ : HDiv2D Omega` against any test function `φ : 𝓓(Omega, ℝ)`. -/
theorem integral_fderiv_apply_eq_neg_integral_div_mul (τ : HDiv2D Omega) (φ : 𝓓(Omega, ℝ)) :
    ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (val τ x) =
      -∫ x in (Omega : Set Vec2), div τ x * φ x := (mem_hDivSubmodule_iff.mp τ.2) φ

/-- Gradient-inner-product form of the weak-divergence identity on `HDiv2D Omega`. -/
theorem integral_inner_gradient_eq_neg_integral_div_mul (τ : HDiv2D Omega) (φ : 𝓓(Omega, ℝ)) :
    ∫ x in (Omega : Set Vec2), ⟪∇ (φ : Vec2 → ℝ) x, val τ x⟫_ℝ =
      -∫ x in (Omega : Set Vec2), div τ x * φ x := by
  have hc : ∀ x : Vec2, ⟪∇ (φ : Vec2 → ℝ) x, val τ x⟫_ℝ = (fderiv ℝ (φ : Vec2 → ℝ) x) (val τ x) :=
    fun x ↦ by rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  simp_rw [hc]; exact integral_fderiv_apply_eq_neg_integral_div_mul τ φ

/-- The weak divergence `HDiv2D.div τ` is uniquely determined by `HDiv2D.val τ`. -/
theorem div_eq_of_val_eq {τ₁ τ₂ : HDiv2D Omega} (h : val τ₁ = val τ₂) : div τ₁ = div τ₂ :=
  weak_div_unique (by simpa only [h] using integral_fderiv_apply_eq_neg_integral_div_mul τ₁)
    (integral_fderiv_apply_eq_neg_integral_div_mul τ₂)

/-- Extensionality on `HDiv2D Omega`: elements with equal `L²` vector fields are equal. -/
@[ext] theorem ext_val {τ₁ τ₂ : HDiv2D Omega} (h : val τ₁ = val τ₂) : τ₁ = τ₂ :=
  Subtype.ext <| (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    (Prod.ext h (div_eq_of_val_eq h))

/-- Decomposition of the Hilbert inner product on `HDiv2D Omega`. -/
theorem inner_eq_inner_val_add_inner_div (τ₁ τ₂ : HDiv2D Omega) :
    ⟪τ₁, τ₂⟫_ℝ = ⟪val τ₁, val τ₂⟫_ℝ + ⟪div τ₁, div τ₂⟫_ℝ := by
  change ⟪τ₁.1, τ₂.1⟫_ℝ = _; rw [WithLp.prod_inner_apply]; rfl

/-- Squared graph norm identity `‖τ‖² = ‖val τ‖² + ‖div τ‖²` on `HDiv2D Omega`. -/
theorem norm_sq_eq_norm_val_sq_add_norm_div_sq (τ : HDiv2D Omega) :
    ‖τ‖ ^ 2 = ‖val τ‖ ^ 2 + ‖div τ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_inner_val_add_inner_div,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- `‖HDiv2D.val τ‖ ≤ ‖τ‖` for all `τ : HDiv2D Omega`. -/
theorem norm_val_le (τ : HDiv2D Omega) : ‖val τ‖ ≤ ‖τ‖ :=
  le_of_sq_le_sq (by linarith [norm_sq_eq_norm_val_sq_add_norm_div_sq τ, sq_nonneg ‖div τ‖])
    (norm_nonneg τ)

/-- `‖HDiv2D.div τ‖ ≤ ‖τ‖` for all `τ : HDiv2D Omega`. -/
theorem norm_div_le (τ : HDiv2D Omega) : ‖div τ‖ ≤ ‖τ‖ :=
  le_of_sq_le_sq (by linarith [norm_sq_eq_norm_val_sq_add_norm_div_sq τ, sq_nonneg ‖val τ‖])
    (norm_nonneg τ)

/-- Triangle bound `‖τ‖ ≤ ‖HDiv2D.val τ‖ + ‖HDiv2D.div τ‖` on `HDiv2D Omega`. -/
theorem norm_le_norm_val_add_norm_div (τ : HDiv2D Omega) : ‖τ‖ ≤ ‖val τ‖ + ‖div τ‖ := by
  refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith [norm_sq_eq_norm_val_sq_add_norm_div_sq τ, norm_nonneg (val τ), norm_nonneg (div τ)]

end HDiv2D
end HDivSpace

/-! ### 2. Sobolev Constructors (`gradHDiv2D` and `ofCoordW1p`) -/

section SobolevConstructors
variable {Omega : Opens Vec2}

/-- For `u : TauCeti.W1p volume Omega 2` and `f : L²(Ω)` solving weak Poisson
`∫_Ω ⟪∇u, ∇v⟫ = ∫_Ω f v` against all `v : TauCeti.W1p0 volume Omega 2`, `∇u` defines an element of
`HDiv2D Omega` with weak divergence `-f`. -/
noncomputable def gradHDiv2D (u : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (hsol : ∀ v : TauCeti.W1p0 volume Omega 2, ∫ x in (Omega : Set Vec2),
      ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      ∫ x in (Omega : Set Vec2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) :
    HDiv2D Omega :=
  HDiv2D.mk (TauCeti.W1p.gradient u) (-f) fun φ ↦ by
    let v : TauCeti.W1p0 volume Omega 2 := ⟨TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hlhs : (∫ x in (Omega : Set Vec2),
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
        ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (TauCeti.W1p.gradient u x) := by
      refine integral_congr_ae ?_
      rw [show TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) =
        TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Omega) 2 φ from
        TauCeti.W1p.gradient_ofTestFunctionₗ φ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ]
        with x hx; rw [hx, real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    have hrhs : (∫ x in (Omega : Set Vec2),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) =
        -∫ x in (Omega : Set Vec2), (-f : Lp ℝ 2 _) x * φ x := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega)
          (p := 2) φ, Lp.coeFn_neg f] with x hval hneg
      change f x * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x =
        -((-f : Lp ℝ 2 _) x * φ x); rw [hval, hneg, Pi.neg_apply]; ring
    exact hlhs.symm.trans ((hsol v).trans hrhs)

@[simp, grind =] theorem val_gradHDiv2D (u : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (hsol : ∀ v : TauCeti.W1p0 volume Omega 2, ∫ x in (Omega : Set Vec2),
      ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      ∫ x in (Omega : Set Vec2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) :
    HDiv2D.val (gradHDiv2D u f hsol) = TauCeti.W1p.gradient u := by rfl

@[simp, grind =] theorem div_gradHDiv2D (u : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (hsol : ∀ v : TauCeti.W1p0 volume Omega 2, ∫ x in (Omega : Set Vec2),
      ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      ∫ x in (Omega : Set Vec2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) :
    HDiv2D.div (gradHDiv2D u f hsol) = -f := by rfl

/-- Squared `H(div)` graph norm of `gradHDiv2D u f hsol`. -/
theorem norm_gradHDiv2D_sq (u : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (hsol : ∀ v : TauCeti.W1p0 volume Omega 2, ∫ x in (Omega : Set Vec2),
      ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      ∫ x in (Omega : Set Vec2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) :
    ‖gradHDiv2D u f hsol‖ ^ 2 = ‖TauCeti.W1p.gradient u‖ ^ 2 + ‖f‖ ^ 2 := by
  rw [HDiv2D.norm_sq_eq_norm_val_sq_add_norm_div_sq, val_gradHDiv2D, div_gradHDiv2D, norm_neg]

/-- Lifts a homogeneous Dirichlet Laplacian weak solution
`TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u` into `HDiv2D Omega`. -/
noncomputable def gradHDiv2DOfDirichlet (u : TauCeti.W1p0 volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 f u) :
    HDiv2D Omega :=
  gradHDiv2D (u : TauCeti.W1p volume Omega 2) f fun v ↦ by
    have hv := (TauCeti.PDE.isWeakSolutionDirichlet_iff f u).mp hu v
    rwa [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, L2.inner_def] at hv

@[simp, grind =] theorem val_gradHDiv2DOfDirichlet (u : TauCeti.W1p0 volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 f u) :
    HDiv2D.val (gradHDiv2DOfDirichlet u f hu) =
      TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) := by rfl

@[simp, grind =] theorem div_gradHDiv2DOfDirichlet (u : TauCeti.W1p0 volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 f u) :
    HDiv2D.div (gradHDiv2DOfDirichlet u f hu) = -f := by rfl

/-- Scalar Sobolev function `w : TauCeti.W1p volume Omega 2` tensored with `e : Vec2` as an element
of `HDiv2D Omega` with weak divergence `x ↦ ⟪∇w(x), e⟫_ℝ`. -/
noncomputable def smulConstW1p (w : TauCeti.W1p volume Omega 2) (e : Vec2) : HDiv2D Omega :=
  HDiv2D.mk
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).compLpL 2
      (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.value w))
    ((innerSL ℝ e).compLpL 2 (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.gradient w))
    fun φ ↦ by
      have hw := ((TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn e
        ).integral_lineDeriv_smul_eq_neg_integral_smul φ
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
        ← TauCeti.setIntegral_smul_eq_integral_smul] at hw
      have h1 : (∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x)
          (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).compLpL 2
            (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.value w)) x)) =
          ∫ x in (Omega : Set Vec2), lineDeriv ℝ (φ : Vec2 → ℝ) x e • TauCeti.W1p.value w x := by
        refine integral_congr_ae ?_
        filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).coeFn_compLpL
          (TauCeti.W1p.value w)] with x hx
        rw [hx, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, map_smul, smul_eq_mul,
          smul_eq_mul, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, mul_comm]
      have h2 : (∫ x in (Omega : Set Vec2),
          (((innerSL ℝ e).compLpL 2
            (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.gradient w)) x) * φ x) =
          ∫ x in (Omega : Set Vec2),
            (φ : Vec2 → ℝ) x • (innerSL ℝ (TauCeti.W1p.gradient w x)) e := by
        refine integral_congr_ae ?_
        filter_upwards [(innerSL ℝ e).coeFn_compLpL (TauCeti.W1p.gradient w)] with x hx
        rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm, smul_eq_mul, mul_comm]
      rw [h1, h2, hw]

@[simp, grind =] theorem val_smulConstW1p (w : TauCeti.W1p volume Omega 2) (e : Vec2) :
    HDiv2D.val (smulConstW1p w e) = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).compLpL 2
      (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.value w) := by rfl

@[simp, grind =] theorem div_smulConstW1p (w : TauCeti.W1p volume Omega 2) (e : Vec2) :
    HDiv2D.div (smulConstW1p w e) =
      (innerSL ℝ e).compLpL 2 (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.gradient w) := by
  rfl

/-- Almost-everywhere evaluation of `HDiv2D.val (smulConstW1p w e)` on `Omega`. -/
theorem val_smulConstW1p_ae (w : TauCeti.W1p volume Omega 2) (e : Vec2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set Vec2),
      HDiv2D.val (smulConstW1p w e) x = TauCeti.W1p.value w x • e := by
  filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).coeFn_compLpL
    (TauCeti.W1p.value w)] with x hx; simpa using hx

/-- Almost-everywhere evaluation of `HDiv2D.div (smulConstW1p w e)` on `Omega`. -/
theorem div_smulConstW1p_ae (w : TauCeti.W1p volume Omega 2) (e : Vec2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set Vec2),
      HDiv2D.div (smulConstW1p w e) x = ⟪TauCeti.W1p.gradient w x, e⟫_ℝ := by
  filter_upwards [(innerSL ℝ e).coeFn_compLpL (TauCeti.W1p.gradient w)] with x hx
  rw [div_smulConstW1p, hx, innerSL_apply_apply, real_inner_comm]

/-- Any pair `w₀, w₁ : TauCeti.W1p volume Omega 2` defines an element of `HDiv2D Omega` with value
`vec2 (w₀ x) (w₁ x)` and weak divergence `⟪∇w₀(x), vec2 1 0⟫ + ⟪∇w₁(x), vec2 0 1⟫`. -/
noncomputable def ofCoordW1p (w₀ w₁ : TauCeti.W1p volume Omega 2) : HDiv2D Omega :=
  smulConstW1p w₀ (vec2 1 0) + smulConstW1p w₁ (vec2 0 1)

theorem ofCoordW1p_def (w₀ w₁ : TauCeti.W1p volume Omega 2) :
    ofCoordW1p w₀ w₁ = smulConstW1p w₀ (vec2 1 0) + smulConstW1p w₁ (vec2 0 1) := by rfl

@[simp, grind =] theorem val_ofCoordW1p (w₀ w₁ : TauCeti.W1p volume Omega 2) :
    HDiv2D.val (ofCoordW1p w₀ w₁) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vec2 1 0)).compLpL 2
          (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.value w₀) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vec2 0 1)).compLpL 2
          (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.value w₁) := by
  rw [ofCoordW1p_def, map_add, val_smulConstW1p, val_smulConstW1p]

@[simp, grind =] theorem div_ofCoordW1p (w₀ w₁ : TauCeti.W1p volume Omega 2) :
    HDiv2D.div (ofCoordW1p w₀ w₁) =
      (innerSL ℝ (vec2 1 0)).compLpL 2
          (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.gradient w₀) +
        (innerSL ℝ (vec2 0 1)).compLpL 2
          (volume.restrict (Omega : Set Vec2)) (TauCeti.W1p.gradient w₁) := by
  rw [ofCoordW1p_def, map_add, div_smulConstW1p, div_smulConstW1p]

/-- Almost everywhere on `Omega`, `HDiv2D.val (ofCoordW1p w₀ w₁) x = vec2 (w₀ x) (w₁ x)`. -/
theorem val_ofCoordW1p_ae (w₀ w₁ : TauCeti.W1p volume Omega 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set Vec2),
      HDiv2D.val (ofCoordW1p w₀ w₁) x =
        vec2 (TauCeti.W1p.value w₀ x) (TauCeti.W1p.value w₁ x) := by
  rw [show HDiv2D.val (ofCoordW1p w₀ w₁) =
      HDiv2D.val (smulConstW1p w₀ (vec2 1 0)) + HDiv2D.val (smulConstW1p w₁ (vec2 0 1)) from
    map_add HDiv2D.val _ _]
  filter_upwards [Lp.coeFn_add (HDiv2D.val (smulConstW1p w₀ (vec2 1 0)))
      (HDiv2D.val (smulConstW1p w₁ (vec2 0 1))),
    val_smulConstW1p_ae w₀ (vec2 1 0), val_smulConstW1p_ae w₁ (vec2 0 1)] with x hx h0 h1
  rw [hx, Pi.add_apply, h0, h1, vec2_smul, vec2_smul, vec2_add]; simp

/-- Almost everywhere on `Omega`, `HDiv2D.div (ofCoordW1p w₀ w₁) x` equals
`⟪∇w₀(x), vec2 1 0⟫_ℝ + ⟪∇w₁(x), vec2 0 1⟫_ℝ`. -/
theorem div_ofCoordW1p_ae (w₀ w₁ : TauCeti.W1p volume Omega 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set Vec2),
      HDiv2D.div (ofCoordW1p w₀ w₁) x =
        ⟪TauCeti.W1p.gradient w₀ x, vec2 1 0⟫_ℝ + ⟪TauCeti.W1p.gradient w₁ x, vec2 0 1⟫_ℝ := by
  rw [show HDiv2D.div (ofCoordW1p w₀ w₁) =
      HDiv2D.div (smulConstW1p w₀ (vec2 1 0)) + HDiv2D.div (smulConstW1p w₁ (vec2 0 1)) from
    map_add HDiv2D.div _ _]
  filter_upwards [Lp.coeFn_add (HDiv2D.div (smulConstW1p w₀ (vec2 1 0)))
      (HDiv2D.div (smulConstW1p w₁ (vec2 0 1))),
    div_smulConstW1p_ae w₀ (vec2 1 0), div_smulConstW1p_ae w₁ (vec2 0 1)] with x hx h0 h1
  rw [hx, Pi.add_apply, h0, h1]

@[simp] theorem ofCoordW1p_zero : ofCoordW1p (0 : TauCeti.W1p volume Omega 2) 0 = 0 := by
  apply HDiv2D.ext_val; simp [← TauCeti.W1p.valueL_apply]

theorem ofCoordW1p_add (u₀ v₀ u₁ v₁ : TauCeti.W1p volume Omega 2) :
    ofCoordW1p (u₀ + v₀) (u₁ + v₁) = ofCoordW1p u₀ u₁ + ofCoordW1p v₀ v₁ := by
  apply HDiv2D.ext_val; simp only [map_add, val_ofCoordW1p, ← TauCeti.W1p.valueL_apply]; abel

theorem ofCoordW1p_smul (c : ℝ) (w₀ w₁ : TauCeti.W1p volume Omega 2) :
    ofCoordW1p (c • w₀) (c • w₁) = c • ofCoordW1p w₀ w₁ := by
  apply HDiv2D.ext_val; simp [map_smul, val_ofCoordW1p, ← TauCeti.W1p.valueL_apply, smul_add]

end SobolevConstructors

/-! ### 3. Coordinate-Free Planar BDM and Raviart–Thomas Polynomial Spaces -/

section PhysicalPolynomialSpaces

/-- Linear evaluation map sending `P : Fin 2 → MvPolynomial (Fin 2) ℝ` to
`x ↦ WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x.ofLp (P i))`. -/
noncomputable def evalVec2LM : (Fin 2 → MvPolynomial (Fin 2) ℝ) →ₗ[ℝ] (Vec2 → Vec2) where
  toFun P x := WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (P i)
  map_add' P Q := by ext x i; simp
  map_smul' c P := by ext x i; simp [MvPolynomial.smul_eq_C_mul]

theorem evalVec2LM_def (P : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    evalVec2LM P = fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (P i) := by rfl

theorem evalVec2LM_apply (P : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVec2LM P x = WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (P i) := by rfl

@[simp, grind =] theorem evalVec2LM_apply_coord (P : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2)
    (i : Fin 2) : evalVec2LM P x i = MvPolynomial.eval x.ofLp (P i) := by rfl

/-- Polynomial vector evaluation `evalVec2LM` is injective over `ℝ`. -/
theorem evalVec2LM_injective : Function.Injective evalVec2LM := fun _ _ hPQ ↦
  funext fun i ↦ MvPolynomial.funext fun y ↦ by
    simpa using congrArg (fun τ : Vec2 → Vec2 ↦ τ (WithLp.toLp 2 y) i) hPQ

/-- Evaluating `polyMulX q` at `x : Vec2` gives `(MvPolynomial.eval x.ofLp q) • x`. -/
@[simp] theorem evalVec2LM_polyMulX (q : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVec2LM (polyMulX q) x = MvPolynomial.eval x.ofLp q • x := by
  ext i; simp [evalVec2LM_apply_coord, polyMulX_apply]

private def coordVec2FunLM (i : Fin 2) : (Vec2 → Vec2) →ₗ[ℝ] (Vec2 → ℝ) where
  toFun τ x := τ x i; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Coordinate-free planar Brezzi–Douglas–Marini polynomial space `[\mathcal{P}_k(\mathbb{R}^2)]^2`
of vector fields whose Cartesian components belong to `Module.polyFunSubmodule Vec2 k`. -/
noncomputable def physicalBDMSpace (k : ℕ) : Submodule ℝ (Vec2 → Vec2) :=
  (Module.polyFunSubmodule Vec2 k).comap (coordVec2FunLM 0) ⊓
    (Module.polyFunSubmodule Vec2 k).comap (coordVec2FunLM 1)

@[simp, grind =] theorem mem_physicalBDMSpace_iff {k : ℕ} {τ : Vec2 → Vec2} :
    τ ∈ physicalBDMSpace k ↔ (fun x ↦ τ x 0) ∈ Module.polyFunSubmodule Vec2 k ∧
      (fun x ↦ τ x 1) ∈ Module.polyFunSubmodule Vec2 k := Iff.rfl

/-- `physicalBDMSpace k` coincides with `(localBDMSpace 2 k).map evalVec2LM`. -/
theorem physicalBDMSpace_eq_map_localBDMSpace (k : ℕ) :
    physicalBDMSpace k = (localBDMSpace 2 k).map evalVec2LM := by
  ext τ; rw [mem_physicalBDMSpace_iff, Submodule.mem_map,
    Module.mem_polyFunSubmodule_euclidean_iff, Module.mem_polyFunSubmodule_euclidean_iff]
  refine ⟨fun ⟨⟨p₀, hp₀, hτ₀⟩, ⟨p₁, hp₁, hτ₁⟩⟩ ↦ ⟨![p₀, p₁], mem_localBDMSpace_iff.mpr fun i ↦ ?_,
    ?_⟩, fun ⟨P, hP, h⟩ ↦ ?_⟩
  · fin_cases i
    · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp₀
    · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp₁
  · ext x i; fin_cases i
    · exact (hτ₀ x).symm
    · exact (hτ₁ x).symm
  · subst h; have hP' := mem_localBDMSpace_iff.mp hP
    exact ⟨⟨P 0, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hP' 0), fun _ ↦ rfl⟩,
      ⟨P 1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hP' 1), fun _ ↦ rfl⟩⟩

/-- Monotonicity of `physicalBDMSpace` in the polynomial degree `k`. -/
theorem physicalBDMSpace_mono : Monotone physicalBDMSpace := fun _ _ hk _ hτ ↦
  mem_physicalBDMSpace_iff.mpr
    ⟨Module.polyFunSubmodule_mono hk (mem_physicalBDMSpace_iff.mp hτ).1,
      Module.polyFunSubmodule_mono hk (mem_physicalBDMSpace_iff.mp hτ).2⟩

/-- Coordinate-free planar Raviart–Thomas polynomial space `\mathrm{RT}_k(\mathbb{R}^2)`, defined as
the image of `FiniteElement.localRTSpace 2 k` under `evalVec2LM`. -/
noncomputable def physicalRTSpace (k : ℕ) : Submodule ℝ (Vec2 → Vec2) :=
  (localRTSpace 2 k).map evalVec2LM

theorem physicalRTSpace_def (k : ℕ) : physicalRTSpace k = (localRTSpace 2 k).map evalVec2LM := by
  rfl

@[grind =] theorem mem_physicalRTSpace_iff {k : ℕ} {τ : Vec2 → Vec2} :
    τ ∈ physicalRTSpace k ↔ ∃ P ∈ localRTSpace 2 k, evalVec2LM P = τ := Submodule.mem_map

/-- Inclusion `physicalBDMSpace k ≤ physicalRTSpace k`. -/
theorem physicalBDMSpace_le_physicalRTSpace (k : ℕ) : physicalBDMSpace k ≤ physicalRTSpace k := by
  rw [physicalBDMSpace_eq_map_localBDMSpace, physicalRTSpace_def]
  exact Submodule.map_mono (localBDMSpace_le_localRTSpace 2 k)

/-- Inclusion `physicalRTSpace k ≤ physicalBDMSpace (k + 1)`. -/
theorem physicalRTSpace_le_physicalBDMSpace_succ (k : ℕ) :
    physicalRTSpace k ≤ physicalBDMSpace (k + 1) := by
  rw [physicalRTSpace_def, physicalBDMSpace_eq_map_localBDMSpace]
  exact Submodule.map_mono (localRTSpace_le_localBDMSpace_succ 2 k)

/-- Monotonicity of `physicalRTSpace` in the polynomial degree `k`. -/
theorem physicalRTSpace_mono : Monotone physicalRTSpace := fun _ _ hk ↦
  Submodule.map_mono (localRTSpace_mono hk)

/-- Strict inclusion `physicalBDMSpace k < physicalRTSpace k` for every degree `k : ℕ`. -/
theorem physicalBDMSpace_lt_physicalRTSpace (k : ℕ) : physicalBDMSpace k < physicalRTSpace k := by
  refine lt_of_le_of_ne (physicalBDMSpace_le_physicalRTSpace k) fun heq ↦ ?_
  rw [physicalBDMSpace_eq_map_localBDMSpace, physicalRTSpace_def] at heq
  exact (localBDMSpace_lt_localRTSpace 2 k (by decide)).ne
    (Submodule.map_injective_of_injective evalVec2LM_injective heq)

/-- Linear isomorphism `localRTSpace 2 k ≃ₗ[ℝ] physicalRTSpace k` induced by `evalVec2LM`. -/
noncomputable def localRTSpaceEquivPhysicalRTSpace (k : ℕ) :
    localRTSpace 2 k ≃ₗ[ℝ] physicalRTSpace k :=
  (localRTSpace 2 k).equivMapOfInjective evalVec2LM evalVec2LM_injective

@[simp, grind =] theorem coe_localRTSpaceEquivPhysicalRTSpace_apply {k : ℕ}
    (P : localRTSpace 2 k) :
    (localRTSpaceEquivPhysicalRTSpace k P : Vec2 → Vec2) = evalVec2LM P.1 := by rfl

private noncomputable def piRestrictTotalDegreeEquivLocalBDM (d k : ℕ) :
    (Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ k) ≃ₗ[ℝ] localBDMSpace d k where
  toFun f := ⟨fun i ↦ (f i).1,
    mem_localBDMSpace_iff.mpr fun i ↦ (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (f i).2⟩
  invFun P i := ⟨P.1 i,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (mem_localBDMSpace_iff.mp P.2 i)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma polyMulX_injective_fin_two : Function.Injective (polyMulX (d := 2)) := fun _ _ hpq ↦
  mul_right_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2))
    (by simpa [polyMulX_apply] using congrFun hpq 0)

private lemma disjoint_localBDMSpace_map_polyMulX_two (k : ℕ) :
    Disjoint (localBDMSpace 2 k)
      ((MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).map polyMulX) := by
  rw [disjoint_iff_inf_le]; rintro v ⟨hv_bdm, hv_hom⟩
  rcases Submodule.mem_map.mp hv_hom with ⟨q, hq_mem, rfl⟩
  have hq : q.IsHomogeneous k := (MvPolynomial.mem_homogeneousSubmodule k q).mp hq_mem
  have hq_zero : q = 0 := by
    ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hs : s.degree = k
    · have hdeg : k < (s + Finsupp.single (0 : Fin 2) 1).degree := by
        rw [map_add, hs, Finsupp.degree_single]; omega
      have hv0 : polyMulX q 0 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k :=
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (mem_localBDMSpace_iff.mp hv_bdm 0)
      simpa [polyMulX_apply, MvPolynomial.coeff_mul_X] using
        MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hv0 hdeg
    · exact hq.coeff_eq_zero hs
  simp [hq_zero]

private lemma two_mul_choose_two_add_two (k : ℕ) : 2 * (k + 2).choose 2 = (k + 1) * (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
      mul_add, ih]; ring

private instance instFiniteDimensionalLocalBDMSpaceTwo (k : ℕ) :
    FiniteDimensional ℝ (localBDMSpace 2 k) := by
  let _ : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin 2) ℝ k)
  exact Module.Finite.equiv (piRestrictTotalDegreeEquivLocalBDM 2 k)

private lemma finrank_localBDMSpace_two (k : ℕ) :
    Module.finrank ℝ (localBDMSpace 2 k) = (k + 1) * (k + 2) := by
  let _ : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin 2) ℝ k)
  rw [← (piRestrictTotalDegreeEquivLocalBDM 2 k).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, TauCeti.finrank_restrictTotalDegree,
    Fintype.card_fin, smul_eq_mul, two_mul_choose_two_add_two]

/-- `localRTSpace 2 k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalLocalRTSpaceTwo (k : ℕ) :
    FiniteDimensional ℝ (localRTSpace 2 k) := by
  rw [localRTSpace_def]
  let _ : FiniteDimensional ℝ ((MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).map polyMulX) :=
    Module.Finite.equiv <| (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).equivMapOfInjective
      polyMulX polyMulX_injective_fin_two
  exact Submodule.finiteDimensional_sup _ _

/-- Exact dimension `(k + 1) * (k + 3)` of `localRTSpace 2 k`. -/
theorem finrank_localRTSpace_two (k : ℕ) :
    Module.finrank ℝ (localRTSpace 2 k) = (k + 1) * (k + 3) := by
  let H := (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).map polyMulX
  let eH : MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k ≃ₗ[ℝ] H :=
    (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).equivMapOfInjective polyMulX
      polyMulX_injective_fin_two
  let _ : FiniteDimensional ℝ H := Module.Finite.equiv eH
  have hH : Module.finrank ℝ H = k + 1 := by
    rw [← eH.finrank_eq, TauCeti.finrank_homogeneousSubmodule_fin_two]
  have hinf : (localBDMSpace 2 k ⊓ H : Submodule ℝ _) = ⊥ :=
    (disjoint_localBDMSpace_map_polyMulX_two k).eq_bot
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (localBDMSpace 2 k) H
  rw [← localRTSpace_def, hinf, finrank_bot, add_zero, finrank_localBDMSpace_two, hH] at hsup
  linarith

/-- `physicalBDMSpace k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalPhysicalBDMSpace (k : ℕ) :
    FiniteDimensional ℝ (physicalBDMSpace k) := by
  rw [physicalBDMSpace_eq_map_localBDMSpace]
  exact Module.Finite.equiv <|
    (localBDMSpace 2 k).equivMapOfInjective evalVec2LM evalVec2LM_injective

/-- Exact dimension `(k + 1) * (k + 2)` of `physicalBDMSpace k`. -/
theorem finrank_physicalBDMSpace (k : ℕ) :
    Module.finrank ℝ (physicalBDMSpace k) = (k + 1) * (k + 2) := by
  rw [physicalBDMSpace_eq_map_localBDMSpace,
    ← ((localBDMSpace 2 k).equivMapOfInjective evalVec2LM evalVec2LM_injective).finrank_eq,
    finrank_localBDMSpace_two]

/-- `physicalRTSpace k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalPhysicalRTSpace (k : ℕ) :
    FiniteDimensional ℝ (physicalRTSpace k) :=
  Module.Finite.equiv (localRTSpaceEquivPhysicalRTSpace k)

/-- Exact dimension `Module.finrank ℝ (physicalRTSpace k) = (k + 1) * (k + 3)`. -/
theorem finrank_physicalRTSpace (k : ℕ) :
    Module.finrank ℝ (physicalRTSpace k) = (k + 1) * (k + 3) := by
  rw [← (localRTSpaceEquivPhysicalRTSpace k).finrank_eq, finrank_localRTSpace_two]

/-- Multiplying `q ∈ restrictTotalDegree (Fin d) ℝ k` by `X` yields an element of
`localRTSpace d k`. -/
theorem polyMulX_mem_localRTSpace_of_mem_restrictTotalDegree {d k : ℕ}
    {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :
    polyMulX q ∈ localRTSpace d k := by
  rw [q.as_sum, map_sum]; refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hs_le : s.degree ≤ k := by
    by_contra hgt; exact (MvPolynomial.mem_support_iff.mp hs)
      (MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hq (Nat.lt_of_not_ge hgt))
  rcases eq_or_lt_of_le hs_le with hs_eq | hs_lt
  · exact mem_localRTSpace_iff.mpr ⟨0, Submodule.zero_mem _, MvPolynomial.monomial s (q.coeff s),
      MvPolynomial.isHomogeneous_monomial (q.coeff s) hs_eq, (zero_add _).symm⟩
  · refine localBDMSpace_le_localRTSpace d k (mem_localBDMSpace_iff.mpr fun i ↦ ?_)
    rw [polyMulX_apply]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hm : (MvPolynomial.monomial s (q.coeff s)).totalDegree ≤ s.degree :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
        (MvPolynomial.monomial_mem_restrictTotalDegree le_rfl (q.coeff s))
    have hX := (MvPolynomial.totalDegree_X (R := ℝ) i).le
    omega

/-- Decomposition characterization `RT_k = [\mathcal{P}_k]^2 + x \mathcal{P}_k`: `τ` belongs to
`physicalRTSpace k` iff `τ(x) = p(x) + q(x) • x` for some `p ∈ physicalBDMSpace k` and
`q ∈ Module.polyFunSubmodule Vec2 k`. -/
theorem mem_physicalRTSpace_iff_polyFunSubmodule {k : ℕ} {τ : Vec2 → Vec2} :
    τ ∈ physicalRTSpace k ↔ ∃ p ∈ physicalBDMSpace k, ∃ q ∈ Module.polyFunSubmodule Vec2 k,
      ∀ x : Vec2, τ x = p x + q x • x := by
  constructor
  · rintro ⟨V, hV, rfl⟩
    rcases mem_localRTSpace_iff.mp hV with ⟨P, hP, Q, hQ, rfl⟩
    refine ⟨evalVec2LM P, ?_, fun x ↦ MvPolynomial.eval x.ofLp Q, ?_, fun x ↦ ?_⟩
    · rw [physicalBDMSpace_eq_map_localBDMSpace]; exact Submodule.mem_map_of_mem hP
    · rw [Module.mem_polyFunSubmodule_euclidean_iff]
      refine ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ?_, fun _ ↦ rfl⟩
      rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun s hs ↦ ?_; by_contra hgt
      have hne : s.degree ≠ k := by
        rw [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype s (fun _ e ↦ e) fun _ ↦ rfl]; omega
      exact (MvPolynomial.mem_support_iff.mp hs) (hQ.coeff_eq_zero hne)
    · rw [map_add, Pi.add_apply, evalVec2LM_polyMulX]
  · rintro ⟨p, hp, q, hq, hτ⟩
    rw [funext hτ]; refine Submodule.add_mem _ (physicalBDMSpace_le_physicalRTSpace k hp) ?_
    rcases Module.mem_polyFunSubmodule_euclidean_iff.mp hq with ⟨Q, hQ, hqQ⟩
    refine ⟨polyMulX Q, polyMulX_mem_localRTSpace_of_mem_restrictTotalDegree hQ, ?_⟩
    ext x i; rw [evalVec2LM_polyMulX, hqQ x]

end PhysicalPolynomialSpaces

/-! ### 4. Smoothness and Classical Divergence `divVec2` -/

section SmoothnessAndDivergence

private lemma contDiff_eval_vec2 (p : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp p) := by
  refine MvPolynomial.induction_on (motive := fun q ↦
      ContDiff ℝ (⊤ : ℕ∞) fun x : Vec2 ↦ MvPolynomial.eval x.ofLp q) p
    (fun a ↦ by simpa using contDiff_const)
    (fun f g hf hg ↦ by simpa only [map_add] using hf.add hg) fun f i hf ↦ ?_
  have heq : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (f * MvPolynomial.X i)) =
      fun x : Vec2 ↦ MvPolynomial.eval x.ofLp f • (EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ) x :=
    funext fun _ ↦ by simp [smul_eq_mul]
  rw [heq]; exact hf.smul (EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).contDiff

/-- Every polynomial vector field in `physicalBDMSpace k` is smooth (`C^∞`). -/
theorem contDiff_of_mem_physicalBDMSpace {k : ℕ} {τ : Vec2 → Vec2}
    (hτ : τ ∈ physicalBDMSpace k) : ContDiff ℝ (⊤ : ℕ∞) τ := by
  rw [physicalBDMSpace_eq_map_localBDMSpace] at hτ; rcases hτ with ⟨P, _, rfl⟩
  have hdecomp : evalVec2LM P = fun x ↦ MvPolynomial.eval x.ofLp (P 0) • vec2 1 0 +
      MvPolynomial.eval x.ofLp (P 1) • vec2 0 1 := by ext x i; fin_cases i <;> simp
  rw [hdecomp]; exact ((contDiff_eval_vec2 (P 0)).smul contDiff_const).add
    ((contDiff_eval_vec2 (P 1)).smul contDiff_const)

/-- Every Raviart–Thomas polynomial vector field in `physicalRTSpace k` is smooth (`C^∞`). -/
theorem contDiff_of_mem_physicalRTSpace {k : ℕ} {τ : Vec2 → Vec2}
    (hτ : τ ∈ physicalRTSpace k) : ContDiff ℝ (⊤ : ℕ∞) τ :=
  contDiff_of_mem_physicalBDMSpace (physicalRTSpace_le_physicalBDMSpace_succ k hτ)

/-- Every Raviart–Thomas polynomial vector field in `physicalRTSpace k` is differentiable. -/
theorem differentiable_of_mem_physicalRTSpace {k : ℕ} {τ : Vec2 → Vec2}
    (hτ : τ ∈ physicalRTSpace k) : Differentiable ℝ τ :=
  (contDiff_of_mem_physicalRTSpace hτ).differentiable (by simp)

/-- Classical coordinate-free divergence `div τ (x) = tr (Dτ(x))` on `Vec2`. -/
noncomputable def divVec2 (τ : Vec2 → Vec2) (x : Vec2) : ℝ :=
  LinearMap.trace ℝ Vec2 (fderiv ℝ τ x : Vec2 →ₗ[ℝ] Vec2)

theorem divVec2_def (τ : Vec2 → Vec2) (x : Vec2) :
    divVec2 τ x = LinearMap.trace ℝ Vec2 (fderiv ℝ τ x : Vec2 →ₗ[ℝ] Vec2) := by rfl

@[simp] theorem divVec2_zero (x : Vec2) : divVec2 0 x = 0 := by simp [divVec2_def]

theorem divVec2_add {τ₁ τ₂ : Vec2 → Vec2} {x : Vec2}
    (h₁ : DifferentiableAt ℝ τ₁ x) (h₂ : DifferentiableAt ℝ τ₂ x) :
    divVec2 (τ₁ + τ₂) x = divVec2 τ₁ x + divVec2 τ₂ x := by
  rw [divVec2_def, fderiv_add h₁ h₂, ContinuousLinearMap.toLinearMap_add, map_add]; rfl

theorem divVec2_sub {τ₁ τ₂ : Vec2 → Vec2} {x : Vec2}
    (h₁ : DifferentiableAt ℝ τ₁ x) (h₂ : DifferentiableAt ℝ τ₂ x) :
    divVec2 (τ₁ - τ₂) x = divVec2 τ₁ x - divVec2 τ₂ x := by
  rw [divVec2_def, fderiv_sub h₁ h₂, ContinuousLinearMap.toLinearMap_sub, map_sub]; rfl

@[simp] theorem divVec2_smul (c : ℝ) (τ : Vec2 → Vec2) (x : Vec2) :
    divVec2 (c • τ) x = c * divVec2 τ x := by
  rw [divVec2_def, fderiv_const_smul_field, Pi.smul_apply,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]; rfl

private lemma hasFDerivAt_eval_vec2 (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    HasFDerivAt (fun y : Vec2 ↦ MvPolynomial.eval y.ofLp p)
      (∑ j : Fin 2, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j p) •
        (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ)) x := by
  refine MvPolynomial.induction_on (motive := fun q ↦
      HasFDerivAt (fun y : Vec2 ↦ MvPolynomial.eval y.ofLp q)
        (∑ j : Fin 2, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j q) •
          (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ)) x) p
    (fun a ↦ by simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const a x)
    (fun f g hf hg ↦ ?_) fun f m hf ↦ ?_
  · convert hf.add hg using 1
    · ext y; simp
    · ext v; simp [Fin.sum_univ_two]; ring
  · convert hf.mul (EuclideanSpace.proj m : Vec2 →L[ℝ] ℝ).hasFDerivAt using 1
    · ext y; simp
    · ext v
      simp only [Fin.sum_univ_two, add_apply, smul_apply, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, map_add, map_mul, smul_eq_mul, EuclideanSpace.coe_proj]
      fin_cases m <;> simp <;> ring

/-- Exact compatibility between `divVec2 ∘ evalVec2LM` and `FiniteElement.polyDiv`. -/
@[simp, grind =] theorem divVec2_evalVec2LM (P : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    divVec2 (evalVec2LM P) x = MvPolynomial.eval x.ofLp (polyDiv P) := by
  let L₀ : Vec2 →L[ℝ] ℝ :=
    ∑ j : Fin 2, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j (P 0)) • EuclideanSpace.proj j
  let L₁ : Vec2 →L[ℝ] ℝ :=
    ∑ j : Fin 2, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j (P 1)) • EuclideanSpace.proj j
  have hdecomp : evalVec2LM P = fun y ↦ MvPolynomial.eval y.ofLp (P 0) • EuclideanSpace.single 0 1 +
      MvPolynomial.eval y.ofLp (P 1) • EuclideanSpace.single 1 1 := by ext y i; fin_cases i <;> simp
  have hfderiv : HasFDerivAt (evalVec2LM P)
      (L₀.smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
        L₁.smulRight (EuclideanSpace.single 1 (1 : ℝ))) x := by
    rw [hdecomp]; exact ((hasFDerivAt_eval_vec2 (P 0) x).smul_const _).add
      ((hasFDerivAt_eval_vec2 (P 1) x).smul_const _)
  rw [divVec2_def, hfderiv.fderiv,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), polyDiv_apply]
  simp [L₀, L₁, Fin.sum_univ_two, EuclideanSpace.basisFun_apply, inner_add_right, inner_smul_right,
    EuclideanSpace.inner_single_left]

/-- For `τ ∈ physicalRTSpace k`, `divVec2 τ` lies in `Module.polyFunSubmodule Vec2 k`. -/
theorem divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace {k : ℕ} {τ : Vec2 → Vec2}
    (hτ : τ ∈ physicalRTSpace k) : divVec2 τ ∈ Module.polyFunSubmodule Vec2 k := by
  rcases mem_physicalRTSpace_iff.mp hτ with ⟨P, hP, rfl⟩
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  exact ⟨polyDiv P, polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace hP, divVec2_evalVec2LM P⟩

/-- Classical divergence bundled as `physicalRTSpace k →ₗ[ℝ] Module.polyFunSubmodule Vec2 k`. -/
noncomputable def divVec2RTSpaceLM (k : ℕ) :
    physicalRTSpace k →ₗ[ℝ] Module.polyFunSubmodule Vec2 k where
  toFun τ := ⟨divVec2 τ.1, divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace τ.2⟩
  map_add' τ₁ τ₂ := Subtype.ext <| funext fun x ↦
    divVec2_add (differentiable_of_mem_physicalRTSpace τ₁.2 x)
      (differentiable_of_mem_physicalRTSpace τ₂.2 x)
  map_smul' c τ := Subtype.ext <| funext fun x ↦ divVec2_smul c τ.1 x

@[simp, grind =] theorem coe_divVec2RTSpaceLM_apply {k : ℕ} (τ : physicalRTSpace k) :
    (divVec2RTSpaceLM k τ : Vec2 → ℝ) = divVec2 τ.1 := by rfl

/-- Coordinate-free divergence-free $\mathrm{RT}_k \to \mathrm{BDM}_k$ inclusion: if
`τ ∈ physicalRTSpace k` satisfies `divVec2 τ = 0`, then `τ ∈ physicalBDMSpace k`. -/
theorem mem_physicalBDMSpace_of_mem_physicalRTSpace_of_divVec2_eq_zero {k : ℕ}
    {τ : Vec2 → Vec2} (hτ : τ ∈ physicalRTSpace k) (hdiv : divVec2 τ = 0) :
    τ ∈ physicalBDMSpace k := by
  rcases mem_physicalRTSpace_iff.mp hτ with ⟨P, hP, rfl⟩
  have hpoly : polyDiv P = 0 := MvPolynomial.funext fun y ↦ by
    simpa [divVec2_evalVec2LM] using congrFun hdiv (WithLp.toLp 2 y)
  rw [physicalBDMSpace_eq_map_localBDMSpace]
  exact Submodule.mem_map_of_mem
    (mem_localBDMSpace_of_mem_localRTSpace_of_polyDiv_eq_zero (by decide) hP hpoly)

end SmoothnessAndDivergence

/-! ### 5. Contravariant Piola Invariance and Hyperplane Normal-Component Degree -/

section PiolaAndNormalTrace

/-- The linear part `Φ.linear` of any affine equivalence `Φ : Vec2 ≃ᵃ[ℝ] Vec2` has nonzero
determinant. -/
theorem det_linear_ne_zero (Φ : Vec2 ≃ᵃ[ℝ] Vec2) :
    LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2) ≠ 0 := Φ.linear.isUnit_det'.ne_zero

/-- Coordinate-free contravariant Piola pushforward along `Φ : Vec2 ≃ᵃ[ℝ] Vec2`:
`piolaPushVec2 Φ τ x = (det Φ.linear)⁻¹ • Φ.linear (τ (Φ.symm x))`. -/
noncomputable def piolaPushVec2 (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (τ : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  (LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ • Φ.linear (τ (Φ.symm x))

theorem piolaPushVec2_def (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (τ : Vec2 → Vec2) (x : Vec2) :
    piolaPushVec2 Φ τ x =
      (LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ • Φ.linear (τ (Φ.symm x)) := by rfl

@[simp] theorem piolaPushVec2_refl (τ : Vec2 → Vec2) :
    piolaPushVec2 (AffineEquiv.refl ℝ Vec2) τ = τ := by ext x i; simp [piolaPushVec2_def]

@[simp] theorem piolaPushVec2_zero (Φ : Vec2 ≃ᵃ[ℝ] Vec2) : piolaPushVec2 Φ 0 = 0 := by
  ext x i; simp [piolaPushVec2_def]

theorem piolaPushVec2_add (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (τ₁ τ₂ : Vec2 → Vec2) :
    piolaPushVec2 Φ (τ₁ + τ₂) = piolaPushVec2 Φ τ₁ + piolaPushVec2 Φ τ₂ := by
  ext x i; simp [piolaPushVec2_def, smul_add]

theorem piolaPushVec2_smul (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (c : ℝ) (τ : Vec2 → Vec2) :
    piolaPushVec2 Φ (c • τ) = c • piolaPushVec2 Φ τ := by
  ext x i
  simp only [piolaPushVec2_def, Pi.smul_apply, map_smul, PiLp.smul_apply, smul_eq_mul]; ring

/-- Functoriality of `piolaPushVec2` under composition `Φ₁.trans Φ₂`. -/
theorem piolaPushVec2_trans (Φ₁ Φ₂ : Vec2 ≃ᵃ[ℝ] Vec2) (τ : Vec2 → Vec2) :
    piolaPushVec2 (Φ₁.trans Φ₂) τ = piolaPushVec2 Φ₂ (piolaPushVec2 Φ₁ τ) := by
  ext x i
  have hlin : ((Φ₁.trans Φ₂).linear : Vec2 →ₗ[ℝ] Vec2) =
      (Φ₂.linear : Vec2 →ₗ[ℝ] Vec2).comp (Φ₁.linear : Vec2 →ₗ[ℝ] Vec2) := rfl
  have happ : (Φ₁.trans Φ₂).linear (τ ((Φ₁.trans Φ₂).symm x)) =
      Φ₂.linear (Φ₁.linear (τ (Φ₁.symm (Φ₂.symm x)))) := rfl
  simp only [piolaPushVec2_def, hlin, LinearMap.det_comp, mul_inv, happ, map_smul,
    PiLp.smul_apply, smul_eq_mul]; ring

@[simp] theorem piolaPushVec2_symm_apply (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (τ : Vec2 → Vec2) :
    piolaPushVec2 Φ.symm (piolaPushVec2 Φ τ) = τ := by
  rw [← piolaPushVec2_trans, AffineEquiv.self_trans_symm, piolaPushVec2_refl]

@[simp] theorem piolaPushVec2_apply_symm (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (τ : Vec2 → Vec2) :
    piolaPushVec2 Φ (piolaPushVec2 Φ.symm τ) = τ := by
  rw [← piolaPushVec2_trans, AffineEquiv.symm_trans_self, piolaPushVec2_refl]

private lemma comp_affineEquiv_mem_polyFunSubmodule {k : ℕ} {f : Vec2 → ℝ}
    (hf : f ∈ Module.polyFunSubmodule Vec2 k) (Ψ : Vec2 ≃ᵃ[ℝ] Vec2) :
    f ∘ Ψ ∈ Module.polyFunSubmodule Vec2 k := by
  let e : Vec2 ≃ᵃ[ℝ] (Fin 2 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv
  rcases (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hf with ⟨p, hp, hfp⟩
  exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (Ψ.trans e)).mpr ⟨p, hp, fun x ↦ hfp (Ψ x)⟩

/-- `physicalBDMSpace k` is invariant under `piolaPushVec2 Φ`. -/
theorem piolaPushVec2_mem_physicalBDMSpace (Φ : Vec2 ≃ᵃ[ℝ] Vec2) {k : ℕ} {τ : Vec2 → Vec2}
    (hτ : τ ∈ physicalBDMSpace k) : piolaPushVec2 Φ τ ∈ physicalBDMSpace k := by
  rcases mem_physicalBDMSpace_iff.mp hτ with ⟨hτ₀, hτ₁⟩
  have h₀ := comp_affineEquiv_mem_polyFunSubmodule hτ₀ Φ.symm
  have h₁ := comp_affineEquiv_mem_polyFunSubmodule hτ₁ Φ.symm
  let J_inv := (LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹
  have hcoord : ∀ i : Fin 2, (fun y ↦ piolaPushVec2 Φ τ y i) =
      (J_inv * Φ.linear (vec2 1 0) i) • (fun y ↦ τ (Φ.symm y) 0) +
        (J_inv * Φ.linear (vec2 0 1) i) • (fun y ↦ τ (Φ.symm y) 1) := fun i ↦ by
    ext y
    have hv : τ (Φ.symm y) = τ (Φ.symm y) 0 • vec2 1 0 + τ (Φ.symm y) 1 • vec2 0 1 := by
      ext j; fin_cases j <;> simp
    rw [piolaPushVec2_def]; conv_lhs => rw [hv]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, J_inv]; ring
  refine mem_physicalBDMSpace_iff.mpr ⟨?_, ?_⟩
  · rw [hcoord 0]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h₀) (Submodule.smul_mem _ _ h₁)
  · rw [hcoord 1]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h₀) (Submodule.smul_mem _ _ h₁)

/-- `physicalRTSpace k` is invariant under `piolaPushVec2 Φ`. -/
theorem piolaPushVec2_mem_physicalRTSpace (Φ : Vec2 ≃ᵃ[ℝ] Vec2) {k : ℕ} {τ : Vec2 → Vec2}
    (hτ : τ ∈ physicalRTSpace k) : piolaPushVec2 Φ τ ∈ physicalRTSpace k := by
  rcases mem_physicalRTSpace_iff_polyFunSubmodule.mp hτ with ⟨p, hp, q, hq, hτ_eq⟩
  let J_inv := (LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹
  let q' : Vec2 → ℝ := J_inv • (q ∘ Φ.symm)
  have hq' : q' ∈ Module.polyFunSubmodule Vec2 k :=
    Submodule.smul_mem _ J_inv (comp_affineEquiv_mem_polyFunSubmodule hq Φ.symm)
  let shift : Vec2 → Vec2 := fun y ↦ q' y • Φ 0
  have hshift : shift ∈ physicalBDMSpace k := by
    have hs : ∀ i : Fin 2, (fun x ↦ shift x i) = (Φ 0 i) • q' := fun i ↦ by
      ext x; simp [shift, mul_comm]
    refine mem_physicalBDMSpace_iff.mpr ⟨?_, ?_⟩
    · rw [hs 0]; exact Submodule.smul_mem _ _ hq'
    · rw [hs 1]; exact Submodule.smul_mem _ _ hq'
  refine mem_physicalRTSpace_iff_polyFunSubmodule.mpr
    ⟨piolaPushVec2 Φ p - shift,
      Submodule.sub_mem _ (piolaPushVec2_mem_physicalBDMSpace Φ hp) hshift, q', hq', fun y ↦ ?_⟩
  have hlin_symm : Φ.linear (Φ.symm y) = y - Φ 0 := by
    have hy : Φ (Φ.symm y) = Φ.linear (Φ.symm y) + Φ 0 := by
      simpa [vadd_eq_add] using Φ.map_vadd (0 : Vec2) (Φ.symm y)
    rw [AffineEquiv.apply_symm_apply] at hy; exact eq_sub_of_add_eq hy.symm
  rw [piolaPushVec2_def, hτ_eq (Φ.symm y), map_add, map_smul, hlin_symm, smul_add, smul_smul,
    smul_sub]
  simp only [Pi.sub_apply, piolaPushVec2_def, shift, q', Function.comp_apply, Pi.smul_apply,
    smul_eq_mul, J_inv]; abel

/-- Contravariant Piola pushforward bundled as a linear automorphism
`physicalRTSpace k ≃ₗ[ℝ] physicalRTSpace k`. -/
noncomputable def piolaPushPhysicalRTEquiv (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (k : ℕ) :
    physicalRTSpace k ≃ₗ[ℝ] physicalRTSpace k where
  toFun τ := ⟨piolaPushVec2 Φ τ.1, piolaPushVec2_mem_physicalRTSpace Φ τ.2⟩
  invFun τ := ⟨piolaPushVec2 Φ.symm τ.1, piolaPushVec2_mem_physicalRTSpace Φ.symm τ.2⟩
  left_inv τ := Subtype.ext (piolaPushVec2_symm_apply Φ τ.1)
  right_inv τ := Subtype.ext (piolaPushVec2_apply_symm Φ τ.1)
  map_add' τ₁ τ₂ := Subtype.ext (piolaPushVec2_add Φ τ₁.1 τ₂.1)
  map_smul' c τ := Subtype.ext (piolaPushVec2_smul Φ c τ.1)

@[simp, grind =] theorem coe_piolaPushPhysicalRTEquiv_apply (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (k : ℕ)
    (τ : physicalRTSpace k) :
    (piolaPushPhysicalRTEquiv Φ k τ : Vec2 → Vec2) = piolaPushVec2 Φ τ.1 := by rfl

@[simp, grind =] theorem coe_piolaPushPhysicalRTEquiv_symm_apply (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (k : ℕ)
    (τ : physicalRTSpace k) :
    ((piolaPushPhysicalRTEquiv Φ k).symm τ : Vec2 → Vec2) = piolaPushVec2 Φ.symm τ.1 := by rfl

/-- **Piola divergence scaling identity**: for any `Φ : Vec2 ≃ᵃ[ℝ] Vec2`, `τ : Vec2 → Vec2`, and
`x : Vec2`, `divVec2 (piolaPushVec2 Φ τ) x = (LinearMap.det Φ.linear)⁻¹ * divVec2 τ (Φ.symm x)`. -/
theorem divVec2_piolaPushVec2 (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (τ : Vec2 → Vec2) (x : Vec2) :
    divVec2 (piolaPushVec2 Φ τ) x =
      (LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ * divVec2 τ (Φ.symm x) := by
  let e : Vec2 ≃L[ℝ] Vec2 := Φ.linear.toContinuousLinearEquiv
  let u : ℝˣ := Units.mk0 (LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹
    (inv_ne_zero (det_linear_ne_zero Φ))
  let A : Vec2 ≃L[ℝ] Vec2 := u • e
  have hsymm_eq : (Φ.symm : Vec2 → Vec2) = fun y ↦ e.symm y + Φ.symm 0 := by
    ext y i
    simpa [e, vadd_eq_add, add_comm] using congrArg (fun z : Vec2 ↦ z i)
      (Φ.symm.map_vadd (0 : Vec2) y)
  have hpush_eq : piolaPushVec2 Φ τ = A ∘ (fun z ↦ τ (z + Φ.symm 0)) ∘ e.symm := by
    ext y i
    have hy : e.symm y + Φ.symm 0 = Φ.symm y := (congrFun hsymm_eq y).symm
    rw [Function.comp_apply, Function.comp_apply, hy]; simp [piolaPushVec2_def, A, u, e]
  have hfderiv : fderiv ℝ (piolaPushVec2 Φ τ) x =
      (A : Vec2 →L[ℝ] Vec2).comp
        ((fderiv ℝ τ (Φ.symm x)).comp (e.symm : Vec2 →L[ℝ] Vec2)) := by
    rw [hpush_eq, A.comp_fderiv, e.symm.comp_right_fderiv, fderiv_comp_add_right,
      ← congrFun hsymm_eq x]
  rw [divVec2_def, hfderiv]
  have hlin : ((A : Vec2 →L[ℝ] Vec2).comp
      ((fderiv ℝ τ (Φ.symm x)).comp (e.symm : Vec2 →L[ℝ] Vec2)) : Vec2 →ₗ[ℝ] Vec2) =
      (LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2))⁻¹ •
        ((Φ.linear : Vec2 →ₗ[ℝ] Vec2).comp
          ((fderiv ℝ τ (Φ.symm x) : Vec2 →ₗ[ℝ] Vec2).comp
            (Φ.linear.symm : Vec2 →ₗ[ℝ] Vec2))) := by ext v i; simp [A, u, e]
  rw [hlin, map_smul, smul_eq_mul, divVec2_def]; congr 1
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, mul_assoc]
  have hid : (Φ.linear.symm : Vec2 →ₗ[ℝ] Vec2) * (Φ.linear : Vec2 →ₗ[ℝ] Vec2) = 1 := by
    ext v i; simp
  rw [hid, mul_one]

/-- **Hyperplane normal-component polynomial degree bound**: for any `τ ∈ physicalRTSpace k`,
`ν : Vec2`, and `c : ℝ`, there exists `r ∈ Module.polyFunSubmodule Vec2 k` such that
`⟪τ x, ν⟫_ℝ = r x` whenever `⟪x, ν⟫_ℝ = c`. -/
theorem exists_mem_polyFunSubmodule_inner_normal_of_mem_physicalRTSpace {k : ℕ}
    {τ : Vec2 → Vec2} (hτ : τ ∈ physicalRTSpace k) (ν : Vec2) (c : ℝ) :
    ∃ r ∈ Module.polyFunSubmodule Vec2 k, ∀ x : Vec2, ⟪x, ν⟫_ℝ = c → ⟪τ x, ν⟫_ℝ = r x := by
  rcases mem_physicalRTSpace_iff_polyFunSubmodule.mp hτ with ⟨p, hp, q, hq, hτ_eq⟩
  rcases mem_physicalBDMSpace_iff.mp hp with ⟨hp₀, hp₁⟩
  refine ⟨ν 0 • (fun x ↦ p x 0) + ν 1 • (fun x ↦ p x 1) + c • q,
    Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hp₀) (Submodule.smul_mem _ _ hp₁))
      (Submodule.smul_mem _ _ hq), fun x hx ↦ ?_⟩
  rw [hτ_eq x, inner_add_left, inner_smul_left, hx, inner_eq_coord_sum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, conj_trivial]; ring

/-- Sharpness witness for `exists_mem_polyFunSubmodule_inner_normal_of_mem_physicalRTSpace`: for
every `k : ℕ`, there exist `τ ∈ physicalRTSpace k` and `ν ≠ 0` whose global normal component
`x ↦ ⟪τ x, ν⟫_ℝ` does **not** belong to `Module.polyFunSubmodule Vec2 k`. -/
theorem exists_mem_physicalRTSpace_inner_normal_not_mem_polyFunSubmodule (k : ℕ) :
    ∃ τ ∈ physicalRTSpace k, ∃ ν : Vec2, ν ≠ 0 ∧
      (fun x : Vec2 ↦ ⟪τ x, ν⟫_ℝ) ∉ Module.polyFunSubmodule Vec2 k := by
  let q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X (0 : Fin 2) ^ k
  have hq : q.IsHomogeneous k := MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) k
  have hmem : evalVec2LM (polyMulX q) ∈ physicalRTSpace k :=
    mem_physicalRTSpace_iff.mpr ⟨polyMulX q,
      mem_localRTSpace_iff.mpr ⟨0, Submodule.zero_mem _, q, hq, (zero_add _).symm⟩, rfl⟩
  refine ⟨evalVec2LM (polyMulX q), hmem, vec2 1 0, fun h0 ↦ ?_, fun hpoly ↦ ?_⟩
  · have h10 : (1 : ℝ) = 0 := by simpa using congrArg (fun v : Vec2 ↦ v 0) h0
    norm_num at h10
  · rcases Module.mem_polyFunSubmodule_euclidean_iff.mp hpoly with ⟨P, hP, hP_eval⟩
    have hP_eq : P = MvPolynomial.X (0 : Fin 2) ^ (k + 1) := MvPolynomial.funext fun y ↦ by
      have hy := (hP_eval (WithLp.toLp 2 y)).symm
      rw [evalVec2LM_polyMulX, inner_smul_left, inner_eq_coord_sum] at hy
      simpa [q, pow_succ] using hy
    have hdeg_le : P.totalDegree ≤ k := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP
    have hdeg_eq : P.totalDegree = k + 1 := by
      rw [hP_eq, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.totalDegree_monomial _ (one_ne_zero (α := ℝ)),
        Finsupp.sum_single_index rfl]
    omega

end PiolaAndNormalTrace

end FiniteElement
