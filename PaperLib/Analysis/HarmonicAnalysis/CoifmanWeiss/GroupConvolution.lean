module

public import PaperLib.Analysis.HarmonicAnalysis.CoifmanWeiss.SingularIntegral
public import TauCeti.RepresentationTheory.Compact.Convolution
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import Mathlib.MeasureTheory.Group.Circle

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Group.Inversion

/-!
# Compact-Group Class-Function and Left-Invariant Convolution Algebra

This module develops the class-function, symmetric-kernel, and left-invariant $L^2$ operator
algebra on compact topological groups $(G, \mu_{\mathrm{Haar}})$, linking `TauCeti`'s regular
representation and group convolution operators to the off-support Calderón–Zygmund kernel interface
of `PaperLib.Analysis.HarmonicAnalysis.CoifmanWeiss.SingularIntegral`.

## Main definitions

* `PaperLib.CoifmanWeiss.IsClassFun`, `PaperLib.CoifmanWeiss.IsSymmetricKernel`,
  `PaperLib.CoifmanWeiss.IsLeftInvariantOp` together with `_def`/`_iff` characterizations and
  `@[simp]` closure rules.

## Main results

* `PaperLib.CoifmanWeiss.IsLeftInvariantOp.adjoint`,
  `PaperLib.CoifmanWeiss.IsLeftInvariantOp.comp_convolutionOperator`,
  `PaperLib.CoifmanWeiss.convolutionCLM_comm_of_isClassFun`,
  `PaperLib.CoifmanWeiss.convolutionCLM_left_mul_of_isClassFun`,
  `PaperLib.CoifmanWeiss.isClassFun_convolutionCLM`,
  `PaperLib.CoifmanWeiss.isSymmetricKernel_convolutionCLM`,
  `PaperLib.CoifmanWeiss.IsLeftInvariantOp.apply_convolutionOperator_eq_rightConv`,
  `PaperLib.CoifmanWeiss.IsLeftInvariantOp.hasOffSupportKernel_comp_convolutionOperator`,
  `PaperLib.CoifmanWeiss.IsLeftInvariantOp.adjoint_apply_of_isClassFun_of_isSymmetricKernel`.
* `PaperLib.CoifmanWeiss.lintegral_enorm_convolutionCLM_le`,
  `PaperLib.CoifmanWeiss.lintegral_enorm_convolutionCLM_left_sub_le`,
  `PaperLib.CoifmanWeiss.setLIntegral_enorm_convolutionCLM_tail_le`,
  `PaperLib.CoifmanWeiss.tendsto_convolutionOperator_of_unitIntegral_smallSupport`.
* `PaperLib.CoifmanWeiss.setLIntegral_enorm_le_sqrt_mul_norm`,
  `PaperLib.CoifmanWeiss.weakOneOne_of_tendsto_L2`,
  `PaperLib.CoifmanWeiss.setLAverage_osc_le_two_mul_sub_const`,
  `PaperLib.CoifmanWeiss.ballOsc_le_of_tendsto_L2`.

## References

* R. R. Coifman, G. Weiss, *Analyse Harmonique Non-Commutative sur Certains Espaces Homogènes*,
  Lecture Notes in Mathematics 242, Springer, 1971. DOI: `10.1007/bfb0058946`.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014. DOI: `10.1007/978-1-4939-1194-3`.
-/

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.CoifmanWeiss

public section

/-! ### 1. Compact-Group Class-Function and Left-Invariant Operator Algebra -/
section CompactGroupAlgebra

variable {G : Type*} [Group G]

/-- A function `f : G → ℂ` is a *class function* (central) if `f (g * x * g⁻¹) = f x` for all
`x, g : G`. -/
@[expose] def IsClassFun (f : G → ℂ) : Prop :=
  ∀ x g : G, f (g * x * g⁻¹) = f x

/-- Definitional unfolding of `PaperLib.CoifmanWeiss.IsClassFun`. -/
theorem isClassFun_def (f : G → ℂ) :
    IsClassFun f = (∀ x g : G, f (g * x * g⁻¹) = f x) := rfl

/-- Logical characterization of `PaperLib.CoifmanWeiss.IsClassFun`. -/
theorem isClassFun_iff {f : G → ℂ} :
    IsClassFun f ↔ ∀ x g : G, f (g * x * g⁻¹) = f x := Iff.rfl

@[simp]
theorem isClassFun_zero : IsClassFun (0 : G → ℂ) := fun _ _ ↦ rfl

@[simp]
theorem isClassFun_const (c : ℂ) : IsClassFun (fun _ : G ↦ c) := fun _ _ ↦ rfl

/-- A class function satisfies `f (x * y) = f (y * x)` for all `x, y : G`. -/
theorem IsClassFun.mul_comm {f : G → ℂ} (hf : IsClassFun f) (x y : G) :
    f (x * y) = f (y * x) := by
  simpa [mul_assoc] using hf (y * x) x

/-- Pointwise sum of two class functions is a class function. -/
theorem IsClassFun.add {f₁ f₂ : G → ℂ} (h₁ : IsClassFun f₁) (h₂ : IsClassFun f₂) :
    IsClassFun (fun x ↦ f₁ x + f₂ x) := fun x g ↦ by dsimp only; rw [h₁ x g, h₂ x g]

/-- Pointwise difference of two class functions is a class function. -/
theorem IsClassFun.sub {f₁ f₂ : G → ℂ} (h₁ : IsClassFun f₁) (h₂ : IsClassFun f₂) :
    IsClassFun (fun x ↦ f₁ x - f₂ x) := fun x g ↦ by dsimp only; rw [h₁ x g, h₂ x g]

/-- A kernel `f : G → ℂ` is *symmetric* (Hermitian) if `f x⁻¹ = star (f x)` for all `x : G`. -/
@[expose] def IsSymmetricKernel (f : G → ℂ) : Prop :=
  ∀ x : G, f x⁻¹ = star (f x)

/-- Definitional unfolding of `PaperLib.CoifmanWeiss.IsSymmetricKernel`. -/
theorem isSymmetricKernel_def (f : G → ℂ) :
    IsSymmetricKernel f = (∀ x : G, f x⁻¹ = star (f x)) := rfl

/-- Logical characterization of `PaperLib.CoifmanWeiss.IsSymmetricKernel`. -/
theorem isSymmetricKernel_iff {f : G → ℂ} :
    IsSymmetricKernel f ↔ ∀ x : G, f x⁻¹ = star (f x) := Iff.rfl

@[simp]
theorem isSymmetricKernel_zero : IsSymmetricKernel (0 : G → ℂ) := fun _ ↦ by simp

/-- Pointwise sum of two symmetric kernels is symmetric. -/
theorem IsSymmetricKernel.add {f₁ f₂ : G → ℂ}
    (h₁ : IsSymmetricKernel f₁) (h₂ : IsSymmetricKernel f₂) :
    IsSymmetricKernel (fun x ↦ f₁ x + f₂ x) := fun x ↦ by simp [h₁ x, h₂ x]

/-- Pointwise difference of two symmetric kernels is symmetric. -/
theorem IsSymmetricKernel.sub {f₁ f₂ : G → ℂ}
    (h₁ : IsSymmetricKernel f₁) (h₂ : IsSymmetricKernel f₂) :
    IsSymmetricKernel (fun x ↦ f₁ x - f₂ x) := fun x ↦ by simp [h₁ x, h₂ x]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A bounded linear operator `T` on `L²(G)` is *left-invariant* if it commutes with every left
translation `TauCeti.leftRegularLp ℂ G g`. -/
@[expose] def IsLeftInvariantOp (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) : Prop :=
  ∀ g : G, T ∘L leftRegularLp ℂ G g = leftRegularLp ℂ G g ∘L T

/-- Definitional unfolding of `PaperLib.CoifmanWeiss.IsLeftInvariantOp`. -/
theorem isLeftInvariantOp_def (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) :
    IsLeftInvariantOp T = (∀ g : G, T ∘L leftRegularLp ℂ G g = leftRegularLp ℂ G g ∘L T) := rfl

/-- Logical characterization of `PaperLib.CoifmanWeiss.IsLeftInvariantOp`. -/
theorem isLeftInvariantOp_iff {T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)} :
    IsLeftInvariantOp T ↔ ∀ g : G, T ∘L leftRegularLp ℂ G g = leftRegularLp ℂ G g ∘L T := Iff.rfl

@[simp]
theorem isLeftInvariantOp_zero :
    IsLeftInvariantOp (0 : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) := fun g ↦ by
  ext1 f; simp

@[simp]
theorem isLeftInvariantOp_id :
    IsLeftInvariantOp (ContinuousLinearMap.id ℂ (Lp ℂ 2 (haarProb G))) := fun g ↦ by
  ext1 f; rfl

/-- Pointwise evaluation form of `PaperLib.CoifmanWeiss.IsLeftInvariantOp`. -/
theorem IsLeftInvariantOp.apply_leftRegularLp
    {T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)} (hT : IsLeftInvariantOp T) (g : G)
    (f : Lp ℂ 2 (haarProb G)) :
    T (leftRegularLp ℂ G g f) = leftRegularLp ℂ G g (T f) :=
  DFunLike.congr_fun (hT g) f

/-- The Hilbert-space adjoint of a left-invariant operator on `L²(G)` is left-invariant. -/
theorem IsLeftInvariantOp.adjoint {T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)}
    (hT : IsLeftInvariantOp T) : IsLeftInvariantOp (ContinuousLinearMap.adjoint T) := by
  intro g
  ext1 f
  apply ext_inner_left ℂ
  intro u
  have hU := isUnitary_leftRegularLp ℂ G
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    hU.inner_map_right, ← hT.apply_leftRegularLp g⁻¹ u]

/-- Every left-invariant operator on `L²(G)` commutes with `TauCeti.convolutionOperator k`. -/
theorem IsLeftInvariantOp.comp_convolutionOperator
    {T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)} (hT : IsLeftInvariantOp T) (k : C(G, ℂ))
    (f : Lp ℂ 2 (haarProb G)) :
    T (convolutionOperator k f) = convolutionOperator k (T f) := by
  rw [convolutionOperator_apply_eq_integral_leftRegularLp,
    convolutionOperator_apply_eq_integral_leftRegularLp]
  have hint : Integrable (fun g : G ↦ k g • leftRegularLp ℂ G g f) (haarProb G) :=
    integrable_continuousMap G ⟨fun g ↦ k g • leftRegularLp ℂ G g f,
      k.continuous.smul (continuous_leftRegularLp_apply f)⟩
  rw [← T.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [map_smul, hT.apply_leftRegularLp]

/-- Class functions commute under `TauCeti.convolutionCLM`. -/
theorem convolutionCLM_comm_of_isClassFun (k₁ k₂ : C(G, ℂ)) (hk₁ : IsClassFun k₁) :
    convolutionCLM k₁ (ContinuousMap.toLp 2 (haarProb G) ℂ k₂) =
      convolutionCLM k₂ (ContinuousMap.toLp 2 (haarProb G) ℂ k₁) := by
  ext x
  rw [convolutionCLM_toLp_apply, convolutionCLM_apply_apply]
  have hcoe : ∀ᵐ y ∂(haarProb G),
      k₂ (x * y⁻¹) * (ContinuousMap.toLp 2 (haarProb G) ℂ k₁ : G → ℂ) y =
        k₂ (x * y⁻¹) * k₁ y := by
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) k₁] with y hy
    rw [hy]
  rw [integral_congr_ae hcoe,
    ← integral_mul_left_eq_self (fun z ↦ k₁ z * k₂ (z⁻¹ * x)) x,
    ← integral_mul_right_eq_self (fun z ↦ k₁ (x * z) * k₂ ((x * z)⁻¹ * x)) x⁻¹]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have harg : (x * z * x⁻¹)⁻¹ * x = x * z⁻¹ := by group
  rw [← mul_assoc x z x⁻¹, hk₁ z x, harg, mul_comm]

/-- Left translation commutes with `TauCeti.convolutionCLM` for class-function kernels. -/
theorem convolutionCLM_left_mul_of_isClassFun (k : C(G, ℂ)) (hk : IsClassFun k)
    (f : Lp ℂ 2 (haarProb G)) (g x : G) :
    convolutionCLM k (leftRegularLp ℂ G g f) x = convolutionCLM k f (g⁻¹ * x) := by
  rw [leftRegularLp_apply]
  exact convolutionCLM_compMeasurePreserving_mul_left k f g⁻¹ (fun h ↦ hk.mul_comm g⁻¹ h) x

/-- Class-function convolution preserves `IsClassFun`. -/
theorem isClassFun_convolutionCLM (k₁ k₂ : C(G, ℂ)) (hk₁ : IsClassFun k₁) (hk₂ : IsClassFun k₂) :
    IsClassFun (convolutionCLM k₁ (ContinuousMap.toLp 2 (haarProb G) ℂ k₂)) := by
  intro x g
  rw [convolutionCLM_toLp_apply, convolutionCLM_toLp_apply,
    ← integral_mul_left_eq_self (fun z ↦ k₁ z * k₂ (z⁻¹ * (g * x * g⁻¹))) g,
    ← integral_mul_right_eq_self (fun z ↦ k₁ (g * z) * k₂ ((g * z)⁻¹ * (g * x * g⁻¹))) g⁻¹]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have harg : (g * z * g⁻¹)⁻¹ * (g * x * g⁻¹) = g * (z⁻¹ * x) * g⁻¹ := by group
  rw [← mul_assoc g z g⁻¹, hk₁ z g, harg, hk₂ (z⁻¹ * x) g]

/-- Symmetric-kernel class-function convolution preserves `IsSymmetricKernel`. -/
theorem isSymmetricKernel_convolutionCLM (k₁ k₂ : C(G, ℂ))
    (hk₁_c : IsClassFun k₁) (hk₁_s : IsSymmetricKernel k₁) (hk₂_s : IsSymmetricKernel k₂) :
    IsSymmetricKernel (convolutionCLM k₁ (ContinuousMap.toLp 2 (haarProb G) ℂ k₂)) := by
  intro x
  rw [convolutionCLM_toLp_apply, convolutionCLM_toLp_apply,
    show star (∫ z, k₁ z * k₂ (z⁻¹ * x) ∂(haarProb G)) =
      ∫ z, star (k₁ z * k₂ (z⁻¹ * x)) ∂(haarProb G) from
        (integral_conj (f := fun z ↦ k₁ z * k₂ (z⁻¹ * x))).symm,
    ← integral_inv_eq_self (fun z ↦ k₁ z * k₂ (z⁻¹ * x⁻¹)) (haarProb G),
    ← integral_mul_left_eq_self (fun z ↦ k₁ z⁻¹ * k₂ (z⁻¹⁻¹ * x⁻¹)) x⁻¹,
    ← integral_mul_right_eq_self (fun z ↦ k₁ (x⁻¹ * z)⁻¹ * k₂ ((x⁻¹ * z)⁻¹⁻¹ * x⁻¹)) x]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have h1 : (x⁻¹ * (z * x))⁻¹ = x⁻¹ * z⁻¹ * (x⁻¹)⁻¹ := by group
  have h2 : (x⁻¹ * z⁻¹ * (x⁻¹)⁻¹)⁻¹ * x⁻¹ = (z⁻¹ * x)⁻¹ := by group
  rw [h1, hk₁_c z⁻¹ x⁻¹, hk₁_s z, h2, hk₂_s (z⁻¹ * x), star_mul', mul_comm]

/-- Left-invariant operator applied to a class-function convolution equals right convolution. -/
theorem IsLeftInvariantOp.apply_convolutionOperator_eq_rightConv
    {T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)} (hT : IsLeftInvariantOp T)
    (k : C(G, ℂ)) (hk : IsClassFun k) (h : C(G, ℂ))
    (hh : (T (ContinuousMap.toLp 2 (haarProb G) ℂ k) : G → ℂ) =ᵐ[haarProb G] h)
    (f : Lp ℂ 2 (haarProb G)) :
    (T (convolutionOperator k f) : G → ℂ) =ᵐ[haarProb G]
      fun x ↦ ∫ y, f y * h (y⁻¹ * x) ∂(haarProb G) := by
  let R_sec : C(G, C(G, ℂ)) :=
    ContinuousMap.curry
      (star (h.comp ⟨fun p : G × G ↦ p.2⁻¹ * p.1, continuous_snd.inv.mul continuous_fst⟩))
  let R_lp : C(G, Lp ℂ 2 (haarProb G)) :=
    ⟨fun x ↦ ContinuousMap.toLp 2 (haarProb G) ℂ (R_sec x),
      (ContinuousMap.toLp (E := ℂ) 2 (haarProb G) ℂ).continuous.comp R_sec.continuous⟩
  have hR_val : ∀ (u : Lp ℂ 2 (haarProb G)) (x : G),
      ⟪R_lp x, u⟫_ℂ = ∫ y, u y * h (y⁻¹ * x) ∂(haarProb G) := fun u x ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) (R_sec x)]
      with y hy
    change ⟪(ContinuousMap.toLp 2 (haarProb G) ℂ (R_sec x) : G → ℂ) y, u y⟫_ℂ = u y * h (y⁻¹ * x)
    rw [hy, RCLike.inner_apply]
    change u y * (starRingEnd ℂ) (star (h (y⁻¹ * x))) = u y * h (y⁻¹ * x)
    rw [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  let R_clm : Lp ℂ 2 (haarProb G) →L[ℂ] C(G, ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨fun x ↦ ⟪R_lp x, u⟫_ℂ, R_lp.continuous.inner continuous_const⟩
        map_add' := fun u₁ u₂ ↦ by ext x; exact inner_add_right (R_lp x) u₁ u₂
        map_smul' := fun c u ↦ by ext x; exact inner_smul_right (R_lp x) u c }
      ‖h‖ fun u ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ by
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
        have hmass : measureUnivNNReal (haarProb G) = 1 :=
          ENNReal.coe_inj.1 (by simp [coe_measureUnivNNReal])
        have hop : ‖(ContinuousMap.toLp (E := ℂ) 2 (haarProb G) ℂ)‖ ≤ 1 := by
          simpa [hmass] using ContinuousMap.toLp_norm_le (E := ℂ) (p := 2) (𝕜 := ℂ) (haarProb G)
        refine ((ContinuousMap.toLp (E := ℂ) 2 (haarProb G) ℂ).le_opNorm (R_sec x)).trans ?_
        refine (mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans ?_
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg h)).2 fun y ↦ by
          simpa [R_sec] using h.norm_coe_le_norm (y⁻¹ * x)
  let R_op : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G) :=
    (ContinuousMap.toLp 2 (haarProb G) ℂ).comp R_clm
  have hT_eq : T.comp (convolutionOperator k) = R_op := by
    have hcont₁ : Continuous (T.comp (convolutionOperator k)) :=
      (T.comp (convolutionOperator k)).continuous
    have hcont₂ : Continuous R_op := R_op.continuous
    have hdense := ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (haarProb G) ℂ (by simp)
    refine ContinuousLinearMap.ext fun u ↦
      congrFun (hdense.equalizer hcont₁ hcont₂ (funext fun F ↦ ?_)) u
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    have hcomm : convolutionOperator k (ContinuousMap.toLp 2 (haarProb G) ℂ F) =
        convolutionOperator F (ContinuousMap.toLp 2 (haarProb G) ℂ k) := by
      rw [convolutionOperator_apply, convolutionOperator_apply,
        convolutionCLM_comm_of_isClassFun k F hk]
    rw [hcomm, hT.comp_convolutionOperator]
    have hTh : T (ContinuousMap.toLp 2 (haarProb G) ℂ k) =
        ContinuousMap.toLp 2 (haarProb G) ℂ h :=
      Lp.ext (hh.trans (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) h).symm)
    rw [hTh, convolutionOperator_apply]
    change ContinuousMap.toLp 2 (haarProb G) ℂ
        (convolutionCLM F (ContinuousMap.toLp 2 (haarProb G) ℂ h)) =
      ContinuousMap.toLp 2 (haarProb G) ℂ (R_clm (ContinuousMap.toLp 2 (haarProb G) ℂ F))
    congr 1
    ext x
    change convolutionCLM F (ContinuousMap.toLp 2 (haarProb G) ℂ h) x =
      ⟪R_lp x, ContinuousMap.toLp 2 (haarProb G) ℂ F⟫_ℂ
    rw [convolutionCLM_toLp_apply, hR_val]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) F] with y hy
    rw [hy]
  have heq : T (convolutionOperator k f) = R_op f := DFunLike.congr_fun hT_eq f
  rw [heq]
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) (R_clm f)]
    with x hx
  change (ContinuousMap.toLp 2 (haarProb G) ℂ (R_clm f) : G → ℂ) x =
    ∫ y, f y * h (y⁻¹ * x) ∂(haarProb G)
  rw [hx]
  exact hR_val f x

/-- Off-support kernel representation for `T ∘L convolutionOperator k` when `T (toLp k) =ᵐ h`. -/
theorem IsLeftInvariantOp.hasOffSupportKernel_comp_convolutionOperator
    {T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)} (hT : IsLeftInvariantOp T)
    (d : G → G → ℝ) (α : ℝ) (k : C(G, ℂ)) (hk : IsClassFun k) (h : C(G, ℂ))
    (hh : (T (ContinuousMap.toLp 2 (haarProb G) ℂ k) : G → ℂ) =ᵐ[haarProb G] h) :
    HasOffSupportKernel d (haarProb G) α (T.comp (convolutionOperator k))
      (fun x y ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (h (y⁻¹ * x))) := by
  intro f hf1 hf2 x₀ r _ _
  filter_upwards [hT.apply_convolutionOperator_eq_rightConv k hk h hh (hf2.toLp f)] with x hx _
  have hint : Integrable (fun y ↦ f y * h (y⁻¹ * x)) (haarProb G) := by
    have hbdd : ∀ y : G, ‖h (y⁻¹ * x)‖ ≤ ‖h‖ := fun y ↦ h.norm_coe_le_norm (y⁻¹ * x)
    have hcont : Continuous (fun y : G ↦ h (y⁻¹ * x)) :=
      h.continuous.comp (continuous_inv.mul continuous_const)
    refine Integrable.mono' (hf1.norm.mul_const ‖h‖)
      (hf1.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbdd y) (norm_nonneg _)
  refine ⟨by simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      smul_eq_mul] using hint, ?_⟩
  change (T (convolutionOperator k (hf2.toLp f)) : G → ℂ) x =
    ∫ y, f y * h (y⁻¹ * x) ∂(haarProb G)
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [hf2.coeFn_toLp] with y hy
  rw [hy]

/-- **Adjoint inversion identity**: for a left-invariant operator `T` and a symmetric class function
`ψ`, `(T* ψ)(x) = conj ((T ψ)(x⁻¹))` almost everywhere. -/
theorem IsLeftInvariantOp.adjoint_apply_of_isClassFun_of_isSymmetricKernel
    {T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)} (hT : IsLeftInvariantOp T)
    (ψ : C(G, ℂ)) (hψ_c : IsClassFun ψ) (hψ_s : IsSymmetricKernel ψ) :
    (ContinuousLinearMap.adjoint T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ) : G → ℂ) =ᵐ[haarProb G]
      fun x ↦ star ((T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ) : G → ℂ) x⁻¹) := by
  set u : Lp ℂ 2 (haarProb G) := T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ)
  have hinv_mem : MemLp (fun x : G ↦ star (u x⁻¹)) 2 (haarProb G) := by
    have h1 : MemLp (fun x : G ↦ u x⁻¹) 2 (haarProb G) :=
      (Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_inv (haarProb G))
    refine MemLp.mono h1 (continuous_star.comp_aestronglyMeasurable h1.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x ↦ by simp
  set v : Lp ℂ 2 (haarProb G) := hinv_mem.toLp (fun x : G ↦ star (u x⁻¹))
  suffices hEq : ContinuousLinearMap.adjoint T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ) = v by
    rw [hEq]; exact hinv_mem.coeFn_toLp
  apply ext_inner_left ℂ
  have hdense := ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (haarProb G) ℂ (by simp)
  have hcont₁ : Continuous (fun w : Lp ℂ 2 (haarProb G) ↦
      ⟪w, ContinuousLinearMap.adjoint T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ)⟫_ℂ) :=
    continuous_id.inner continuous_const
  have hcont₂ : Continuous (fun w : Lp ℂ 2 (haarProb G) ↦ ⟪w, v⟫_ℂ) :=
    continuous_id.inner continuous_const
  intro w
  refine congrFun (hdense.equalizer hcont₁ hcont₂ (funext fun F ↦ ?_)) w
  simp only [Function.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hconv_eq : convolutionCLM ψ (T (ContinuousMap.toLp 2 (haarProb G) ℂ F)) =
      convolutionCLM F u := by
    refine ContinuousMap.toLp_injective (E := ℂ) (𝕜 := ℂ) (p := 2) (haarProb G) ?_
    rw [← convolutionOperator_apply, ← convolutionOperator_apply,
      ← hT.comp_convolutionOperator ψ,
      convolutionOperator_apply, convolutionCLM_comm_of_isClassFun ψ F hψ_c,
      ← convolutionOperator_apply, hT.comp_convolutionOperator F]
  have h1 : ⟪T (ContinuousMap.toLp 2 (haarProb G) ℂ F),
      ContinuousMap.toLp 2 (haarProb G) ℂ ψ⟫_ℂ =
      star (convolutionCLM ψ (T (ContinuousMap.toLp 2 (haarProb G) ℂ F)) 1) := by
    rw [convolutionCLM_apply_apply,
      show star (∫ y, ψ (1 * y⁻¹) * (T (ContinuousMap.toLp 2 (haarProb G) ℂ F) : G → ℂ) y
          ∂(haarProb G)) =
        ∫ y, star (ψ (1 * y⁻¹) * (T (ContinuousMap.toLp 2 (haarProb G) ℂ F) : G → ℂ) y)
          ∂(haarProb G) from (integral_conj (f := fun y ↦ ψ (1 * y⁻¹) *
            (T (ContinuousMap.toLp 2 (haarProb G) ℂ F) : G → ℂ) y)).symm,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) ψ]
      with y hy
    rw [hy, one_mul, hψ_s y, star_mul', star_star, RCLike.inner_apply, Complex.star_def, mul_comm]
  have h2 : star (convolutionCLM F u 1) = ⟪ContinuousMap.toLp 2 (haarProb G) ℂ F, v⟫_ℂ := by
    rw [convolutionCLM_apply_apply,
      show star (∫ y, F (1 * y⁻¹) * u y ∂(haarProb G)) =
        ∫ y, star (F (1 * y⁻¹) * u y) ∂(haarProb G) from
          (integral_conj (f := fun y ↦ F (1 * y⁻¹) * u y)).symm,
      ← integral_inv_eq_self (fun y ↦ star (F (1 * y⁻¹) * u y)) (haarProb G), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) F,
      hinv_mem.coeFn_toLp] with y hFy hvy
    rw [hFy, hvy, one_mul, inv_inv, star_mul', RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [h1, hconv_eq, h2]

/-- Young's `L¹ * L¹ → L¹` inequality for `TauCeti.convolutionCLM`. -/
theorem lintegral_enorm_convolutionCLM_le [SecondCountableTopology G]
    (k : C(G, ℂ)) (f : Lp ℂ 2 (haarProb G)) :
    ∫⁻ x, ‖convolutionCLM k f x‖ₑ ∂(haarProb G) ≤
      (∫⁻ z, ‖k z‖ₑ ∂(haarProb G)) * ∫⁻ y, ‖f y‖ₑ ∂(haarProb G) := by
  have hle : ∀ x : G, ‖convolutionCLM k f x‖ₑ ≤
      ∫⁻ z, ‖k z‖ₑ * ‖f (z⁻¹ * x)‖ₑ ∂(haarProb G) := fun x ↦ by
    rw [convolutionCLM_apply_eq_integral_inv_mul]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun z ↦ by rw [eNorm_mul])
  have hprod : AEMeasurable (fun p : G × G ↦ ‖k p.2‖ₑ * ‖f (p.2⁻¹ * p.1)‖ₑ)
      ((haarProb G).prod (haarProb G)) := by
    have hm1 : AEMeasurable (fun p : G × G ↦ ‖k p.2‖ₑ) ((haarProb G).prod (haarProb G)) :=
      (k.continuous.comp continuous_snd).aestronglyMeasurable.eNorm
    have hm2 : Measurable (fun p : G × G ↦ ‖f (p.2⁻¹ * p.1)‖ₑ) :=
      (Lp.stronglyMeasurable f).eNorm.comp (continuous_snd.inv.mul continuous_fst).measurable
    exact hm1.mul hm2.aemeasurable
  calc ∫⁻ x, ‖convolutionCLM k f x‖ₑ ∂(haarProb G)
    _ ≤ ∫⁻ x, ∫⁻ z, ‖k z‖ₑ * ‖f (z⁻¹ * x)‖ₑ ∂(haarProb G) ∂(haarProb G) := lintegral_mono hle
    _ = ∫⁻ z, ∫⁻ x, ‖k z‖ₑ * ‖f (z⁻¹ * x)‖ₑ ∂(haarProb G) ∂(haarProb G) :=
        lintegral_lintegral_swap hprod
    _ = ∫⁻ z, ‖k z‖ₑ * ∫⁻ y, ‖f y‖ₑ ∂(haarProb G) ∂(haarProb G) := by
        refine lintegral_congr fun z ↦ ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        congr 1
        exact lintegral_mul_left_eq_self (fun x ↦ ‖f x‖ₑ) z⁻¹
    _ = (∫⁻ z, ‖k z‖ₑ ∂(haarProb G)) * ∫⁻ y, ‖f y‖ₑ ∂(haarProb G) :=
        lintegral_mul_const _ k.continuous.measurable.eNorm

/-- Left-translation `L¹` modulus-of-continuity bound for `TauCeti.convolutionCLM k u`:
`∫⁻ x, ‖(k * u)(h⁻¹ * x) - (k * u)(x)‖ₑ ≤ (∫⁻ z, ‖k(h⁻¹ * z) - k(z)‖ₑ) * ∫⁻ y, ‖u y‖ₑ`. -/
theorem lintegral_enorm_convolutionCLM_left_sub_le [SecondCountableTopology G]
    (k : C(G, ℂ)) (u : Lp ℂ 2 (haarProb G)) (h : G) :
    ∫⁻ x, ‖convolutionCLM k u (h⁻¹ * x) - convolutionCLM k u x‖ₑ ∂(haarProb G) ≤
      (∫⁻ z, ‖k (h⁻¹ * z) - k z‖ₑ ∂(haarProb G)) * ∫⁻ y, ‖u y‖ₑ ∂(haarProb G) := by
  let kh : C(G, ℂ) := k.comp (.mulLeft h⁻¹) - k
  have hsub_eq : ∀ x : G,
      convolutionCLM k u (h⁻¹ * x) - convolutionCLM k u x = convolutionCLM kh u x := fun x ↦ by
    rw [convolutionCLM_apply_apply, convolutionCLM_apply_apply, convolutionCLM_apply_apply,
      ← integral_sub]
    · exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [kh, sub_mul, mul_assoc])
    · let hcont : C(G, ℂ) := ⟨fun y ↦ star (k (h⁻¹ * x * y⁻¹)),
        continuous_star.comp (k.continuous.comp (continuous_const.mul continuous_inv))⟩
      exact (L2.integrable_inner (ContinuousMap.toLp 2 (haarProb G) ℂ hcont) u).congr
        ((ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) hcont).mono fun y hy ↦ by
          dsimp only; rw [hy, RCLike.inner_apply]; simp [hcont, mul_comm])
    · let hcont : C(G, ℂ) := ⟨fun y ↦ star (k (x * y⁻¹)),
        continuous_star.comp (k.continuous.comp (continuous_const.mul continuous_inv))⟩
      exact (L2.integrable_inner (ContinuousMap.toLp 2 (haarProb G) ℂ hcont) u).congr
        ((ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) hcont).mono fun y hy ↦ by
          dsimp only; rw [hy, RCLike.inner_apply]; simp [hcont, mul_comm])
  simpa only [hsub_eq, kh, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mulLeft] using lintegral_enorm_convolutionCLM_le kh u

/-- Off-support Tonelli tail estimate for `TauCeti.convolutionCLM k u` when `k` vanishes outside
`{z | ρ z ≤ R_k}` and `R_k ≤ s`: on `{x | 2 * K * s ≤ ρ x}`, we have `s ≤ ρ (z⁻¹ * x)`. -/
theorem setLIntegral_enorm_convolutionCLM_tail_le [SecondCountableTopology G]
    {ρ : G → ℝ} {K : ℝ} (hρ_meas : Measurable ρ)
    (hd : IsQuasiMetric (fun x y : G ↦ ρ (y⁻¹ * x)) K)
    (k : C(G, ℂ)) (u : Lp ℂ 2 (haarProb G)) {R_k s : ℝ}
    (hk_supp : ∀ z : G, R_k < ρ z → k z = 0) (hRs : R_k ≤ s) :
    ∫⁻ x in {x | 2 * K * s ≤ ρ x}, ‖convolutionCLM k u x‖ₑ ∂(haarProb G) ≤
      (∫⁻ z, ‖k z‖ₑ ∂(haarProb G)) * ∫⁻ y in {y | s ≤ ρ y}, ‖u y‖ₑ ∂(haarProb G) := by
  set A : Set G := {x | 2 * K * s ≤ ρ x}
  set B : Set G := {y | s ≤ ρ y}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hρ_meas
  have hB_meas : MeasurableSet B := measurableSet_le measurable_const hρ_meas
  have hK := hd.one_le
  have hpt : ∀ x ∈ A, ‖convolutionCLM k u x‖ₑ ≤
      ∫⁻ z, ‖k z‖ₑ * B.indicator (fun y ↦ ‖u y‖ₑ) (z⁻¹ * x) ∂(haarProb G) := fun x hx ↦ by
    change 2 * K * s ≤ ρ x at hx
    rw [convolutionCLM_apply_eq_integral_inv_mul]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
    rw [eNorm_mul]
    by_cases hz : R_k < ρ z
    · simp [hk_supp z hz]
    · push Not at hz
      have htri : ρ x ≤ K * (ρ z + ρ (z⁻¹ * x)) := by
        simpa only [inv_one, one_mul, add_comm (ρ (z⁻¹ * x))] using hd.triangle x z 1
      have hzx : s ≤ ρ (z⁻¹ * x) := by nlinarith [hd.pos_K]
      rw [indicator_of_mem hzx]
  have hprod : AEMeasurable
      (fun p : G × G ↦ ‖k p.2‖ₑ * B.indicator (fun y ↦ ‖u y‖ₑ) (p.2⁻¹ * p.1))
      (((haarProb G).restrict A).prod (haarProb G)) :=
    ((k.continuous.comp continuous_snd).measurable.eNorm.mul
      (((Lp.stronglyMeasurable u).eNorm.indicator hB_meas).comp
        (continuous_snd.inv.mul continuous_fst).measurable)).aemeasurable
  calc ∫⁻ x in A, ‖convolutionCLM k u x‖ₑ ∂(haarProb G)
    _ ≤ ∫⁻ x in A, ∫⁻ z, ‖k z‖ₑ * B.indicator (fun y ↦ ‖u y‖ₑ) (z⁻¹ * x) ∂(haarProb G)
          ∂(haarProb G) := setLIntegral_mono_ae' hA_meas (ae_of_all _ hpt)
    _ = ∫⁻ z, ∫⁻ x in A, ‖k z‖ₑ * B.indicator (fun y ↦ ‖u y‖ₑ) (z⁻¹ * x) ∂(haarProb G)
          ∂(haarProb G) := lintegral_lintegral_swap hprod
    _ ≤ ∫⁻ z, ‖k z‖ₑ * ∫⁻ y in B, ‖u y‖ₑ ∂(haarProb G) ∂(haarProb G) := by
        refine lintegral_mono fun z ↦ ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        refine mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq ?_) _
        rw [lintegral_mul_left_eq_self (fun y ↦ B.indicator (fun w ↦ ‖u w‖ₑ) y) z⁻¹,
          lintegral_indicator hB_meas]
    _ = (∫⁻ z, ‖k z‖ₑ ∂(haarProb G)) * ∫⁻ y in B, ‖u y‖ₑ ∂(haarProb G) :=
        lintegral_mul_const _ k.continuous.measurable.eNorm

/-- **Approximate-identity convergence** in `L²(G)` for unit-integral, uniformly `L¹`-bounded
continuous kernels with supports shrinking into arbitrarily small neighborhoods of `1`
(no nonnegativity required). -/
theorem tendsto_convolutionOperator_of_unitIntegral_smallSupport
    (Φ : ℕ → C(G, ℂ)) (M : ℝ) (hM : 0 ≤ M)
    (hint : ∀ k, ∫ x, Φ k x ∂(haarProb G) = 1)
    (hL1 : ∀ k, ∫ x, ‖Φ k x‖ ∂(haarProb G) ≤ M)
    (hsupp : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, ∀ x, x ∉ U → Φ k x = 0)
    (f : Lp ℂ 2 (haarProb G)) :
    Tendsto (fun k ↦ convolutionOperator (Φ k) f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have : 0 < M + 1 := by linarith
  have hdense := ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (haarProb G) ℂ (by simp)
  obtain ⟨g, hg_mem, hg_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense f) (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨F, rfl⟩ := hg_mem
  set δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  have hU_ex : ∃ U ∈ 𝓝 (1 : G), ∀ z ∈ U, ∀ x : G, ‖F (z⁻¹ * x) - F x‖ ≤ δ := by
    have hcont : Continuous (fun p : G × G ↦ F (p.1⁻¹ * p.2) - F p.2) :=
      (F.continuous.comp (continuous_fst.inv.mul continuous_snd)).sub
        (F.continuous.comp continuous_snd)
    have hopen : IsOpen {p : G × G | ‖F (p.1⁻¹ * p.2) - F p.2‖ < δ} :=
      isOpen_lt hcont.norm continuous_const
    have hsub : ({(1 : G)} ×ˢ (univ : Set G)) ⊆
        {p : G × G | ‖F (p.1⁻¹ * p.2) - F p.2‖ < δ} := by
      rintro ⟨a, x⟩ ⟨ha, _⟩
      simp only [mem_singleton_iff] at ha
      subst ha
      simp [hδ]
    obtain ⟨U, V, hU_open, _, h1U, hVuniv, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
    refine ⟨U, hU_open.mem_nhds (h1U rfl), fun z hz x ↦ ?_⟩
    exact (show ‖F (z⁻¹ * x) - F x‖ < δ from hUV (mk_mem_prod hz (hVuniv (mem_univ x)))).le
  obtain ⟨U, hU, hF_unif⟩ := hU_ex
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsupp U hU)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hmass : measureUnivNNReal (haarProb G) = 1 :=
    ENNReal.coe_inj.1 (by simp [coe_measureUnivNNReal])
  have htoLp_le : ∀ H : C(G, ℂ), ‖ContinuousMap.toLp 2 (haarProb G) ℂ H‖ ≤ ‖H‖ := fun H ↦ by
    have hop : ‖(ContinuousMap.toLp (E := ℂ) 2 (haarProb G) ℂ)‖ ≤ 1 := by
      simpa [hmass] using ContinuousMap.toLp_norm_le (E := ℂ) (p := 2) (𝕜 := ℂ) (haarProb G)
    exact ((ContinuousMap.toLp (E := ℂ) 2 (haarProb G) ℂ).le_opNorm H).trans
      ((mul_le_mul_of_nonneg_right hop (norm_nonneg H)).trans (by rw [one_mul]))
  have hF_err : ‖convolutionOperator (Φ k) (ContinuousMap.toLp 2 (haarProb G) ℂ F) -
      ContinuousMap.toLp 2 (haarProb G) ℂ F‖ ≤ M * δ := by
    rw [convolutionOperator_apply, ← map_sub]
    refine (htoLp_le _).trans ((ContinuousMap.norm_le _ (mul_nonneg hM hδ.le)).2 fun x ↦ ?_)
    rw [ContinuousMap.sub_apply, convolutionCLM_toLp_sub_apply (Φ k) F (hint k) x]
    calc ‖∫ z, Φ k z * (F (z⁻¹ * x) - F x) ∂(haarProb G)‖
      _ ≤ ∫ z, ‖Φ k z‖ * δ ∂(haarProb G) := by
          refine norm_integral_le_of_norm_le ((integrable_continuousMap G (Φ k)).norm.mul_const δ)
            (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ U
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hF_unif z hz x) (norm_nonneg _)
          · simp [hN k hk z hz]
      _ = (∫ z, ‖Φ k z‖ ∂(haarProb G)) * δ := integral_mul_const _ _
      _ ≤ M * δ := mul_le_mul_of_nonneg_right (hL1 k) hδ.le
  have hop_k : ‖convolutionOperator (Φ k)‖ ≤ M := (norm_convolutionOperator_le (Φ k)).trans (hL1 k)
  rw [dist_eq_norm] at hg_dist ⊢
  have hsplit : convolutionOperator (Φ k) f - f =
      convolutionOperator (Φ k) (f - ContinuousMap.toLp 2 (haarProb G) ℂ F) +
      (convolutionOperator (Φ k) (ContinuousMap.toLp 2 (haarProb G) ℂ F) -
        ContinuousMap.toLp 2 (haarProb G) ℂ F) +
      (ContinuousMap.toLp 2 (haarProb G) ℂ F - f) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖convolutionOperator (Φ k) (f - ContinuousMap.toLp 2 (haarProb G) ℂ F)‖ ≤
      M * ‖f - ContinuousMap.toLp 2 (haarProb G) ℂ F‖ :=
    (convolutionOperator (Φ k)).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right hop_k (norm_nonneg _))
  have h2 : ‖ContinuousMap.toLp 2 (haarProb G) ℂ F - f‖ =
      ‖f - ContinuousMap.toLp 2 (haarProb G) ℂ F‖ := norm_sub_rev _ _
  calc ‖convolutionOperator (Φ k) (f - ContinuousMap.toLp 2 (haarProb G) ℂ F) +
        (convolutionOperator (Φ k) (ContinuousMap.toLp 2 (haarProb G) ℂ F) -
          ContinuousMap.toLp 2 (haarProb G) ℂ F) +
        (ContinuousMap.toLp 2 (haarProb G) ℂ F - f)‖
    _ ≤ ‖convolutionOperator (Φ k) (f - ContinuousMap.toLp 2 (haarProb G) ℂ F)‖ +
        ‖convolutionOperator (Φ k) (ContinuousMap.toLp 2 (haarProb G) ℂ F) -
          ContinuousMap.toLp 2 (haarProb G) ℂ F‖ +
        ‖ContinuousMap.toLp 2 (haarProb G) ℂ F - f‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M * ‖f - ContinuousMap.toLp 2 (haarProb G) ℂ F‖ + M * δ +
        ‖f - ContinuousMap.toLp 2 (haarProb G) ℂ F‖ := by linarith
    _ = (M + 1) * ‖f - ContinuousMap.toLp 2 (haarProb G) ℂ F‖ + M * δ := by ring
    _ < (M + 1) * δ + (M + 1) * δ := by
        have : M * δ < (M + 1) * δ := by nlinarith
        nlinarith [hg_dist]
    _ = ε := by dsimp [δ]; field_simp; ring

end CompactGroupAlgebra

/-! ### 2. Transfer of Weak-Type and Mean-Oscillation Bounds Along $L^2$ Limits -/
section L2LimitTransfer

private lemma holderConjugate_two : Real.HolderConjugate 2 2 :=
  Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩

/-- Cauchy–Schwarz bound `∫⁻ x in A, ‖u x‖ₑ ≤ ofReal (sqrt M * ‖u‖)` when `μ A ≤ ofReal M`. -/
theorem setLIntegral_enorm_le_sqrt_mul_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) (A : Set X) {M : ℝ} (hM : 0 ≤ M) (hA : μ A ≤ ENNReal.ofReal M) :
    ∫⁻ x in A, ‖u x‖ₑ ∂μ ≤ ENNReal.ofReal (Real.sqrt M * ‖u‖) := by
  have hcs : ∫⁻ x in A, ‖u x‖ₑ ∂μ ≤ (∫⁻ _ in A, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
      (∫⁻ x in A, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    simpa only [Pi.mul_apply, one_mul] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict A) holderConjugate_two
        (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun x ↦ ‖u x‖ₑ)
        aemeasurable_const (Lp.aestronglyMeasurable u).eNorm.restrict
  have h1 : (∫⁻ _ in A, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt M) := by
    simp only [ENNReal.one_rpow, setLIntegral_one]
    exact (ENNReal.rpow_le_rpow hA (by positivity)).trans_eq
      (by rw [ENNReal.ofReal_rpow_of_nonneg hM (by positivity), ← Real.sqrt_eq_rpow])
  have h2 : (∫⁻ x in A, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal ‖u‖ :=
    (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)).trans_eq <| by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable u), ENNReal.toReal_ofNat]
  exact (hcs.trans (mul_le_mul' h1 h2)).trans_eq (ENNReal.ofReal_mul (Real.sqrt_nonneg M)).symm

/-- Passing a weak-type `(1, 1)` inequality along an `L²`-convergent sequence. -/
theorem weakOneOne_of_tendsto_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T_seq : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {A : ℝ}
    (htend : ∀ f : Lp ℂ 2 μ, Tendsto (fun N ↦ T_seq N f) atTop (𝓝 (T f)))
    (hweak : ∀ (N : ℕ) (f : Lp ℂ 2 μ) (t : ℝ), 0 < t →
      ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖(T_seq N f) x‖ₑ} ≤
        ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ ∂μ) (f : Lp ℂ 2 μ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖(T f) x‖ₑ} ≤
      ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hδ : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ENNReal.ofReal ((1 - δ) * t) * μ {x | ENNReal.ofReal t < ‖(T f) x‖ₑ} ≤
        ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ ∂μ := fun δ hδ0 hδ1 ↦ by
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hnorm_tend : Tendsto (fun N ↦ ‖T f - T_seq N f‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp (htend f)
    have herr_tend : Tendsto (fun N ↦ ENNReal.ofReal ((1 - δ) * t) *
        μ {x | ENNReal.ofReal (δ * t) < ‖(T f - T_seq N f) x‖ₑ}) atTop (𝓝 0) := by
      have hcheb : ∀ N : ℕ, μ {x | ENNReal.ofReal (δ * t) < ‖(T f - T_seq N f) x‖ₑ} ≤
          ENNReal.ofReal (‖T f - T_seq N f‖ ^ 2 / (δ * t) ^ 2) := fun N ↦ by
        have hm : ENNReal.ofReal (δ * t) ^ (2 : ℝ) *
            μ {x | ENNReal.ofReal (δ * t) < ‖(T f - T_seq N f) x‖ₑ} ≤
            ∫⁻ x, ‖(T f - T_seq N f) x‖ₑ ^ (2 : ℝ) ∂μ :=
          (mul_le_mul_right (measure_mono fun _ hx ↦
            ENNReal.rpow_le_rpow (le_of_lt hx) (by norm_num)) _).trans
              (mul_meas_ge_le_lintegral₀ ((Lp.aestronglyMeasurable _).eNorm.pow_const (2 : ℝ)) _)
        have hsq : ∫⁻ x, ‖(T f - T_seq N f) x‖ₑ ^ (2 : ℝ) ∂μ =
            ENNReal.ofReal (‖T f - T_seq N f‖ ^ 2) := by
          rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
              (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast _ 2,
            ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
        rw [show μ {x | ENNReal.ofReal (δ * t) < ‖(T f - T_seq N f) x‖ₑ} =
            ENNReal.ofReal ((δ * t) ^ 2)⁻¹ * (ENNReal.ofReal (δ * t) ^ (2 : ℝ) *
              μ {x | ENNReal.ofReal (δ * t) < ‖(T f - T_seq N f) x‖ₑ}) by
          rw [← mul_assoc, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
            ENNReal.ofReal_one, one_mul]]
        exact (mul_le_mul_right (hm.trans_eq hsq) _).trans_eq
          (by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div])
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ zero_le) (fun N ↦ mul_le_mul_right (hcheb N) _)
      have hreal : Tendsto (fun N ↦ ((1 - δ) * t) * (‖T f - T_seq N f‖ ^ 2 / (δ * t) ^ 2))
          atTop (𝓝 0) := by
        simpa using ((hnorm_tend.pow 2).div_const ((δ * t) ^ 2)).const_mul ((1 - δ) * t)
      exact (show Tendsto (fun N ↦ ENNReal.ofReal
          (((1 - δ) * t) * (‖T f - T_seq N f‖ ^ 2 / (δ * t) ^ 2))) atTop (𝓝 0) by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hreal).congr
        fun N ↦ ENNReal.ofReal_mul (by positivity)
    have hbound : ∀ N : ℕ, ENNReal.ofReal ((1 - δ) * t) * μ {x | ENNReal.ofReal t < ‖(T f) x‖ₑ} ≤
        ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ ∂μ + ENNReal.ofReal ((1 - δ) * t) *
          μ {x | ENNReal.ofReal (δ * t) < ‖(T f - T_seq N f) x‖ₑ} := fun N ↦ by
      have hsub : {x | ENNReal.ofReal t < ‖(T f) x‖ₑ} ≤ᵐ[μ]
          {x | ENNReal.ofReal ((1 - δ) * t) < ‖(T_seq N f) x‖ₑ} ∪
            {x | ENNReal.ofReal (δ * t) < ‖(T f - T_seq N f) x‖ₑ} := by
        filter_upwards [Lp.coeFn_sub (T f) (T_seq N f)] with x hsub hlt
        by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
        have htri : ‖(T f) x‖ₑ ≤ ‖(T_seq N f) x‖ₑ + ‖(T f - T_seq N f) x‖ₑ := by
          rw [hsub, Pi.sub_apply]
          simpa only [add_sub_cancel] using eNorm_add_le ((T_seq N f) x) ((T f) x - (T_seq N f) x)
        exact hlt.not_ge ((htri.trans (add_le_add hnot.1 hnot.2)).trans_eq
          (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))
      exact ((mul_le_mul_right ((measure_mono_ae hsub).trans (measure_union_le _ _)) _).trans_eq
        (mul_add _ _ _)).trans (add_le_add (hweak N f ((1 - δ) * t) (mul_pos h1δ ht)) le_rfl)
    have hrhs_tend : Tendsto (fun N ↦ ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ ∂μ +
        ENNReal.ofReal ((1 - δ) * t) * μ {x | ENNReal.ofReal (δ * t) < ‖(T f - T_seq N f) x‖ₑ})
        atTop (𝓝 (ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ ∂μ)) := by
      simpa only [add_zero] using herr_tend.const_add (ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ ∂μ)
    exact ge_of_tendsto hrhs_tend (Eventually.of_forall hbound)
  have h1 : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / (k + 2)) * t) atTop (𝓝 t) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
      sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))).mul_const t
  exact le_of_tendsto (ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto t).comp h1)
    (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')) (Eventually.of_forall fun k ↦
      hδ (1 / ((k : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith))

private lemma enorm_setAverage_le_setLAverage {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B : Set X) (hB_pos : 0 < μ B) (hB_top : μ B < ⊤) {g : X → ℂ} :
    ‖⨍ y in B, g y ∂μ‖ₑ ≤ ⨍⁻ x in B, ‖g x‖ₑ ∂μ := by
  have hpos : 0 < (μ B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_top.ne
  rw [setAverage_eq, eNorm_smul, setLAverage_eq, ENNReal.div_eq_inv_mul, Measure.real,
    show ‖((μ B).toReal)⁻¹‖ₑ = (μ B)⁻¹ by
      rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hB_top.ne]]
  exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _

/-- Mean oscillation around the ball average is at most twice the mean deviation from any `c`. -/
theorem setLAverage_osc_le_two_mul_sub_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (B : Set X) (hB_pos : 0 < μ B) (hB_top : μ B < ⊤)
    (u : Lp ℂ 2 μ) (c : ℂ) :
    ⨍⁻ x in B, ‖u x - (⨍ y in B, u y ∂μ)‖ₑ ∂μ ≤ 2 * ⨍⁻ x in B, ‖u x - c‖ₑ ∂μ := by
  have hμB_real_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_top.ne
  have hmean_sub : ‖(⨍ y in B, u y ∂μ) - c‖ₑ ≤ ⨍⁻ x in B, ‖u x - c‖ₑ ∂μ := by
    have hiu : IntegrableOn u B μ := ((Lp.memLp u).integrable one_le_two).integrableOn
    have hic : IntegrableOn (fun _ ↦ c) B μ := integrableOn_const hB_top.ne
    have hc_avg : ⨍ _ in B, c ∂μ = c := by
      rw [setAverage_eq, setIntegral_const, Measure.real, smul_smul,
        inv_mul_cancel₀ hμB_real_pos.ne', one_smul]
    nth_rw 1 [← hc_avg]
    rw [setAverage_eq, setAverage_eq, ← smul_sub, ← integral_sub hiu hic, ← setAverage_eq]
    exact enorm_setAverage_le_setLAverage B hB_pos hB_top
  have hpt : ∀ x : X, ‖u x - (⨍ y in B, u y ∂μ)‖ₑ ≤
      ‖u x - c‖ₑ + ‖(⨍ y in B, u y ∂μ) - c‖ₑ := fun x ↦ by
    rw [show u x - (⨍ y in B, u y ∂μ) = (u x - c) - ((⨍ y in B, u y ∂μ) - c) by ring]
    exact eNorm_sub_le
  have hsplit : ∫⁻ x in B, (‖u x - c‖ₑ + ‖(⨍ y in B, u y ∂μ) - c‖ₑ) ∂μ =
      (∫⁻ x in B, ‖u x - c‖ₑ ∂μ) + ‖(⨍ y in B, u y ∂μ) - c‖ₑ * μ B := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  calc ⨍⁻ x in B, ‖u x - (⨍ y in B, u y ∂μ)‖ₑ ∂μ
    _ ≤ ((∫⁻ x in B, ‖u x - c‖ₑ ∂μ) + ‖(⨍ y in B, u y ∂μ) - c‖ₑ * μ B) / μ B := by
        rw [setLAverage_eq]; exact ENNReal.div_le_div_right ((lintegral_mono hpt).trans_eq hsplit) _
    _ = (⨍⁻ x in B, ‖u x - c‖ₑ ∂μ) + ‖(⨍ y in B, u y ∂μ) - c‖ₑ := by
        rw [ENNReal.add_div, ← setLAverage_eq, ENNReal.mul_div_cancel_right hB_pos.ne' hB_top.ne]
    _ ≤ 2 * ⨍⁻ x in B, ‖u x - c‖ₑ ∂μ := by rw [two_mul]; exact add_le_add le_rfl hmean_sub

/-- Passing a ball mean-oscillation bound along an `L²`-convergent sequence on a finite measure. -/
theorem ballOsc_le_of_tendsto_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T_seq : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (B : Set X) (hB_pos : 0 < μ B) (hB_top : μ B < ⊤)
    (htend : ∀ f : Lp ℂ 2 μ, Tendsto (fun N ↦ T_seq N f) atTop (𝓝 (T f)))
    {M : ℝ≥0∞} (f : Lp ℂ 2 μ)
    (hbound : ∀ N : ℕ, ⨍⁻ x in B, ‖(T_seq N f) x - (⨍ y in B, (T_seq N f) y ∂μ)‖ₑ ∂μ ≤ M) :
    ⨍⁻ x in B, ‖(T f) x - (⨍ y in B, (T f) y ∂μ)‖ₑ ∂μ ≤ M := by
  have hμB_real_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_top.ne
  have hL1_diff : Tendsto (fun N ↦ ⨍⁻ x in B, ‖(T f) x - (T_seq N f) x‖ₑ ∂μ) atTop (𝓝 0) := by
    have hnorm_tend : Tendsto (fun N ↦ ‖T f - T_seq N f‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp (htend f)
    have hcs : ∀ N : ℕ, ⨍⁻ x in B, ‖(T f) x - (T_seq N f) x‖ₑ ∂μ ≤
        ENNReal.ofReal (Real.sqrt (μ B).toReal / (μ B).toReal * ‖T f - T_seq N f‖) := fun N ↦ by
      have hae_sub : ∫⁻ x in B, ‖(T f) x - (T_seq N f) x‖ₑ ∂μ =
          ∫⁻ x in B, ‖(T f - T_seq N f) x‖ₑ ∂μ :=
        lintegral_congr_ae (ae_restrict_of_ae <|
          (Lp.coeFn_sub (T f) (T_seq N f)).mono fun x hx ↦ by dsimp only; rw [hx, Pi.sub_apply])
      rw [setLAverage_eq, hae_sub]
      refine (ENNReal.div_le_div_right (setLIntegral_enorm_le_sqrt_mul_norm (T f - T_seq N f) B
        ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hB_top.ne).ge) _).trans_eq ?_
      nth_rw 2 [← ENNReal.ofReal_toReal hB_top.ne]
      rw [← ENNReal.ofReal_div_of_pos hμB_real_pos, mul_div_right_comm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hcs
    have hreal : Tendsto (fun N ↦ Real.sqrt (μ B).toReal / (μ B).toReal * ‖T f - T_seq N f‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hnorm_tend.const_mul (Real.sqrt (μ B).toReal / (μ B).toReal)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hstep : ∀ N : ℕ, ⨍⁻ x in B, ‖(T f) x - (⨍ y in B, (T f) y ∂μ)‖ₑ ∂μ ≤
      M + 2 * ⨍⁻ x in B, ‖(T f) x - (T_seq N f) x‖ₑ ∂μ := fun N ↦ by
    have hmean_diff : ‖(⨍ y in B, (T f) y ∂μ) - (⨍ y in B, (T_seq N f) y ∂μ)‖ₑ ≤
        ⨍⁻ x in B, ‖(T f) x - (T_seq N f) x‖ₑ ∂μ := by
      have hi1 : IntegrableOn (T f) B μ := ((Lp.memLp (T f)).integrable one_le_two).integrableOn
      have hi2 : IntegrableOn (T_seq N f) B μ :=
        ((Lp.memLp (T_seq N f)).integrable one_le_two).integrableOn
      rw [setAverage_eq, setAverage_eq, ← smul_sub, ← integral_sub hi1 hi2, ← setAverage_eq]
      exact enorm_setAverage_le_setLAverage B hB_pos hB_top
    have hpt : ∀ x : X, ‖(T f) x - (⨍ y in B, (T f) y ∂μ)‖ₑ ≤
        ‖(T_seq N f) x - (⨍ y in B, (T_seq N f) y ∂μ)‖ₑ + ‖(T f) x - (T_seq N f) x‖ₑ +
          ‖(⨍ y in B, (T f) y ∂μ) - (⨍ y in B, (T_seq N f) y ∂μ)‖ₑ := fun x ↦ by
      rw [show (T f) x - (⨍ y in B, (T f) y ∂μ) =
          ((T_seq N f) x - (⨍ y in B, (T_seq N f) y ∂μ)) + ((T f) x - (T_seq N f) x) +
            ((⨍ y in B, (T_seq N f) y ∂μ) - (⨍ y in B, (T f) y ∂μ)) by ring]
      refine (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) ?_); rw [← eNorm_neg, neg_sub]
    have hsm1 : StronglyMeasurable (fun x : X ↦ (T_seq N f) x - (⨍ y in B, (T_seq N f) y ∂μ)) :=
      (Lp.stronglyMeasurable (T_seq N f)).sub stronglyMeasurable_const
    calc ⨍⁻ x in B, ‖(T f) x - (⨍ y in B, (T f) y ∂μ)‖ₑ ∂μ
      _ ≤ ((∫⁻ x in B, ‖(T_seq N f) x - (⨍ y in B, (T_seq N f) y ∂μ)‖ₑ ∂μ) +
            (∫⁻ x in B, ‖(T f) x - (T_seq N f) x‖ₑ ∂μ) +
            ‖(⨍ y in B, (T f) y ∂μ) - (⨍ y in B, (T_seq N f) y ∂μ)‖ₑ * μ B) / μ B := by
          rw [setLAverage_eq]; refine ENNReal.div_le_div_right ((lintegral_mono hpt).trans_eq ?_) _
          rw [lintegral_add_right _ measurable_const, lintegral_add_left hsm1.eNorm,
            setLIntegral_const]
      _ = (⨍⁻ x in B, ‖(T_seq N f) x - (⨍ y in B, (T_seq N f) y ∂μ)‖ₑ ∂μ) +
            (⨍⁻ x in B, ‖(T f) x - (T_seq N f) x‖ₑ ∂μ) +
            ‖(⨍ y in B, (T f) y ∂μ) - (⨍ y in B, (T_seq N f) y ∂μ)‖ₑ := by
          rw [ENNReal.add_div, ENNReal.add_div, ← setLAverage_eq, ← setLAverage_eq,
            ENNReal.mul_div_cancel_right hB_pos.ne' hB_top.ne]
      _ ≤ M + 2 * ⨍⁻ x in B, ‖(T f) x - (T_seq N f) x‖ₑ ∂μ := by
          rw [two_mul, add_assoc]; exact add_le_add (hbound N) (add_le_add le_rfl hmean_diff)
  exact ge_of_tendsto (by simpa only [mul_zero, add_zero] using
    (ENNReal.Tendsto.const_mul hL1_diff (Or.inr ENNReal.ofNat_ne_top)).const_add M)
      (Eventually.of_forall hstep)

end L2LimitTransfer

/-! ### 3. Nontrivial Positive and Negative Witnesses on `Circle` and `Equiv.Perm (Fin 3)` -/
section Witnesses

/-- Positive witness: every function on the abelian compact group `Circle` is a class function. -/
theorem isClassFun_circle (f : Circle → ℂ) : IsClassFun f := fun x g ↦ by
  rw [mul_comm g x, mul_inv_cancel_right]

/-- Negative witness: the indicator of the transposition `(0 1)` on the non-abelian group
`Equiv.Perm (Fin 3)` is not a class function. -/
theorem exists_not_isClassFun_perm_fin3 :
    ∃ f : Equiv.Perm (Fin 3) → ℂ, ¬ IsClassFun f := by
  classical
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨fun g ↦ if g = σ then 1 else 0, fun h ↦ ?_⟩
  have hval := h σ τ
  have hne : τ * σ * τ⁻¹ ≠ σ := fun heq ↦ by
    have h0 := Equiv.Perm.ext_iff.mp heq 0
    revert h0; decide
  simp only [hne, ↓reduceIte, zero_ne_one] at hval

/-- Positive witness: the constant `1` function on `Circle` is a symmetric kernel. -/
theorem isSymmetricKernel_const_one_circle :
    IsSymmetricKernel (fun _ : Circle ↦ (1 : ℂ)) := fun _ ↦ by simp

/-- Negative witness: constant `Complex.I` on `Circle` is not a symmetric kernel. -/
theorem not_isSymmetricKernel_const_I_circle :
    ¬ IsSymmetricKernel (fun _ : Circle ↦ Complex.I) := by
  intro h
  have h1 := h 1
  simp only [Complex.star_def, Complex.conj_I] at h1
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination h1
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero this

/-- Positive witness: the identity operator on `L²(Circle)` is left-invariant. -/
theorem isLeftInvariantOp_id_circle :
    IsLeftInvariantOp (ContinuousLinearMap.id ℂ (Lp ℂ 2 (haarProb Circle))) :=
  isLeftInvariantOp_id

/-- Negative witness: pointwise multiplication by the coordinate character `z ↦ (z : ℂ)` on
`L²(Circle)` is a bounded linear operator that is not left-invariant. -/
theorem exists_not_isLeftInvariantOp_circle :
    ∃ T : Lp ℂ 2 (haarProb Circle) →L[ℂ] Lp ℂ 2 (haarProb Circle), ¬ IsLeftInvariantOp T := by
  let mc : C(Circle, ℂ) := ⟨fun z : Circle ↦ (z : ℂ), continuous_subtype_val⟩
  have hmc_norm : ∀ z : Circle, ‖mc z‖ = 1 := fun z ↦ Circle.norm_coe z
  have hmem : ∀ f : Lp ℂ 2 (haarProb Circle), MemLp (fun z : Circle ↦ mc z * f z) 2
      (haarProb Circle) := fun f ↦
    (Lp.memLp f).mono (mc.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun z ↦ by rw [norm_mul, hmc_norm z, one_mul])
  let M_lin : Lp ℂ 2 (haarProb Circle) →ₗ[ℂ] Lp ℂ 2 (haarProb Circle) :=
    { toFun := fun f ↦ (hmem f).toLp (fun z ↦ mc z * f z)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((hmem f).toLp _), (hmem f).coeFn_toLp] with z h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul]; ring }
  let M_op : Lp ℂ 2 (haarProb Circle) →L[ℂ] Lp ℂ 2 (haarProb Circle) :=
    M_lin.mkContinuous 1 fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      change eLpNorm ((hmem f).toLp _) 2 (haarProb Circle) ≤ eLpNorm f 2 (haarProb Circle)
      rw [eLpNorm_congr_ae (hmem f).coeFn_toLp]
      exact eLpNorm_mono (hmem f).aestronglyMeasurable fun z ↦ by
        rw [norm_mul, hmc_norm z, one_mul]
  refine ⟨M_op, fun hinv ↦ ?_⟩
  let f1 : C(Circle, ℂ) := ContinuousMap.const Circle 1
  have h1 : M_op (leftRegularLp ℂ Circle (-1) (ContinuousMap.toLp 2 (haarProb Circle) ℂ f1)) =
      leftRegularLp ℂ Circle (-1) (M_op (ContinuousMap.toLp 2 (haarProb Circle) ℂ f1)) :=
    hinv.apply_leftRegularLp (-1) (ContinuousMap.toLp 2 (haarProb Circle) ℂ f1)
  have hleft1 : leftRegularLp ℂ Circle (-1) (ContinuousMap.toLp 2 (haarProb Circle) ℂ f1) =
      ContinuousMap.toLp 2 (haarProb Circle) ℂ f1 := by
    rw [leftRegularLp_toLp]; congr 1
  have hM_f1 : M_op (ContinuousMap.toLp 2 (haarProb Circle) ℂ f1) =
      ContinuousMap.toLp 2 (haarProb Circle) ℂ mc := by
    refine Lp.ext ?_
    filter_upwards [(hmem (ContinuousMap.toLp 2 (haarProb Circle) ℂ f1)).coeFn_toLp,
      ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb Circle) (𝕜 := ℂ) f1,
      ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb Circle) (𝕜 := ℂ) mc]
      with z hz1 hz2 hz3
    change ((hmem _).toLp _ : Circle → ℂ) z =
      (ContinuousMap.toLp 2 (haarProb Circle) ℂ mc : Circle → ℂ) z
    rw [hz1, hz2, hz3]
    simp [f1]
  rw [hleft1, hM_f1, leftRegularLp_toLp] at h1
  have hcont_eq := ContinuousMap.toLp_injective (E := ℂ) (𝕜 := ℂ) (p := 2) (haarProb Circle) h1
  have hval := congrFun (congrArg DFunLike.coe hcont_eq) 1
  change (1 : Circle) = (((-1 : Circle)⁻¹ * (1 : Circle) : Circle) : ℂ) at hval
  simp at hval
  norm_num at hval

end Witnesses

end

end PaperLib.CoifmanWeiss
