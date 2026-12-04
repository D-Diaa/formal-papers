module

public import PaperLib.Probability.HypoellipticDiffusion.FourierCommutator

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Schwartz Vector Fields and Fourier-Multiplier Commutator Calculus

This module packages compactly/rapidly decaying smooth real vector fields on
`EuclideanSpace ℝ (Fin n)` as `ProbabilityTheory.SchwartzVecField`, together with their
first-order differential action `actCLM`, formal $L^2$-adjoint `adjCLM`, divergence `div`,
Lie bracket `lieBracket`, Sobolev mapping bounds, and first- and second-order commutator
estimates against arbitrary temperate Fourier multipliers `m(D)`.

## Main declarations

- `ProbabilityTheory.realToComplex`: lifts real Schwartz functions `𝓢(E, ℝ)` to complex
  Schwartz functions `𝓢(E, ℂ)`.
- `ProbabilityTheory.SchwartzVecField`: smooth vector fields on `EuclideanSpace ℝ (Fin n)` with
  real Schwartz coordinate components, equipped with `actCLM`, `adjCLM`, `div`, `actReal`, and
  `lieBracket`.
- `ProbabilityTheory.SchwartzVecField.integral_inner_actCLM`,
  `ProbabilityTheory.SchwartzVecField.two_mul_re_integral_inner_actCLM_self`: $L^2$ integration by
  parts and skew-adjointness modulo divergence.
- `ProbabilityTheory.SchwartzVecField.comm_actCLM_actCLM`,
  `ProbabilityTheory.SchwartzVecField.comm_adjCLM_actCLM`: algebraic commutator identities with
  Lie brackets.
- `ProbabilityTheory.SchwartzVecField.exists_norm_comm_actCLM_fourierMultiplierCLM_le`,
  `ProbabilityTheory.SchwartzVecField.exists_norm_comm_adjCLM_fourierMultiplierCLM_le`:
  order-$r$ Sobolev bounds for first commutators `[X, m(D)]` and `[X^*, m(D)]` controlled by
  the first derivative bound `M₁` of `m`.
- `ProbabilityTheory.SchwartzVecField.exists_norm_doubleComm_actCLM_le`,
  `ProbabilityTheory.SchwartzVecField.exists_norm_doubleComm_adjCLM_le`:
  order-$r$ Sobolev bounds for double commutators `[[X, m(D)], Y]` and `[[X^*, m(D)], Y]`
  controlled by `M₁ + M₂`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real FourierTransform Filter Topology Set
open scoped SchwartzMap LineDeriv ContDiff

namespace ProbabilityTheory

section RealToComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lift a real-valued Schwartz function `f : 𝓢(E, ℝ)` to a complex-valued Schwartz function
`𝓢(E, ℂ)` by post-composing with `Complex.ofRealCLM`. -/
def realToComplex (f : 𝓢(E, ℝ)) : 𝓢(E, ℂ) :=
  f.postcompCLM Complex.ofRealCLM

@[simp]
lemma realToComplex_apply (f : 𝓢(E, ℝ)) (x : E) :
    realToComplex f x = (f x : ℂ) := rfl

@[simp]
lemma realToComplex_zero : realToComplex (0 : 𝓢(E, ℝ)) = 0 := by
  ext x; simp

@[simp]
lemma realToComplex_add (f g : 𝓢(E, ℝ)) :
    realToComplex (f + g) = realToComplex f + realToComplex g := by
  ext x; simp

@[simp]
lemma realToComplex_neg (f : 𝓢(E, ℝ)) :
    realToComplex (-f) = -realToComplex f := by
  ext x; simp

@[simp]
lemma realToComplex_sub (f g : 𝓢(E, ℝ)) :
    realToComplex (f - g) = realToComplex f - realToComplex g := by
  ext x; simp

@[simp]
lemma realToComplex_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢(E, ℝ)) :
    realToComplex (∑ i ∈ s, f i) = ∑ i ∈ s, realToComplex (f i) := by
  ext x; simp

@[simp]
lemma realToComplex_smul (c : ℝ) (f : 𝓢(E, ℝ)) :
    realToComplex (c • f) = (c : ℂ) • realToComplex f := by
  ext x; simp [Complex.real_smul]

@[simp]
lemma lineDerivOp_realToComplex (v : E) (f : 𝓢(E, ℝ)) :
    ∂_{v} (realToComplex f) = realToComplex (∂_{v} f) :=
  TauCeti.lineDerivOp_postcompCLM v Complex.ofRealCLM f

@[simp]
lemma realToComplex_smulLeftCLM (f g : 𝓢(E, ℝ)) :
    realToComplex (SchwartzMap.smulLeftCLM ℝ (f : E → ℝ) g) =
      SchwartzMap.smulLeftCLM ℂ (realToComplex f : E → ℂ) (realToComplex g) := by
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex f).hasTemperateGrowth]

/-- Leibniz rule for a directional derivative of a product of two complex Schwartz functions. -/
lemma lineDerivOp_smulLeftCLM_schwartz (g u : 𝓢(E, ℂ)) (v : E) :
    ∂_{v} (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) u) =
      SchwartzMap.smulLeftCLM ℂ ((∂_{v} g : 𝓢(E, ℂ)) : E → ℂ) u +
        SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) (∂_{v} u) := by
  rw [SchwartzMap.lineDerivOp_smulLeftCLM g.hasTemperateGrowth]
  congr 1

/-- Operator-level Leibniz rule `∂_v ∘ M_g = M_{∂_v g} + M_g ∘ ∂_v` on `𝓢(E, ℂ)`. -/
lemma lineDerivOpCLM_comp_smulLeftCLM (g : 𝓢(E, ℂ)) (v : E) :
    LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v ∘L SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) =
      SchwartzMap.smulLeftCLM ℂ ((∂_{v} g : 𝓢(E, ℂ)) : E → ℂ) +
        SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) ∘L
          LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v := by
  ext1 u
  exact lineDerivOp_smulLeftCLM_schwartz g u v

/-- Composition of two Schwartz multiplication operators is multiplication by their product. -/
lemma smulLeftCLM_comp_smulLeftCLM_schwartz (f g : 𝓢(E, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) ∘L SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) g : E → ℂ) := by
  ext u x
  simp only [ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply
      (SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) g).hasTemperateGrowth, smul_eq_mul, mul_assoc]

end RealToComplex

section InnerAndMultiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Directional derivatives commute with every temperate Fourier multiplier on `𝓢(E, ℂ)`. -/
lemma lineDerivOpCLM_comp_fourierMultiplierCLM {m : E → ℂ} (hm : m.HasTemperateGrowth) (v : E) :
    LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v ∘L SchwartzMap.fourierMultiplierCLM ℂ m =
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v := by
  ext1 u
  simp only [ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply,
    SchwartzMap.lineDeriv_eq_fourierMultiplierCLM, map_smul]
  congr 1
  have hlin : (fun ξ : E ↦ inner ℝ ξ v).HasTemperateGrowth := by fun_prop
  have hlinC : (fun ξ : E ↦ ((inner ℝ ξ v : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hlin
  simp_rw [← SchwartzMap.fourierMultiplierCLM_ofReal ℂ hlin, RCLike.ofReal_eq_complex_ofReal]
  have hinv : Function.Injective (𝓕 : 𝓢(E, ℂ) → 𝓢(E, ℂ)) := fun f g h ↦ by
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ h
  apply hinv
  ext ξ
  rw [fourier_fourierMultiplierCLM_apply hlinC, fourier_fourierMultiplierCLM_apply hm,
    fourier_fourierMultiplierCLM_apply hm, fourier_fourierMultiplierCLM_apply hlinC]
  ring

/-- Integration by parts for the complex $L^2$ inner product of Schwartz functions. -/
lemma integral_inner_lineDerivOp (v : E) (u w : 𝓢(E, ℂ)) :
    ∫ x, inner ℂ (∂_{v} u x) (w x) = -∫ x, inner ℂ (u x) (∂_{v} w x) := by
  have hconj : ∀ (a b : 𝓢(E, ℂ)),
      ∫ x, inner ℂ (a x) (b x) =
        ∫ x, (a.postcompCLM Complex.conjCLE.toContinuousLinearMap) x * b x := by
    intro a b
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, mul_comm]; rfl
  rw [hconj (∂_{v} u) w, hconj u (∂_{v} w),
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left,
    TauCeti.lineDerivOp_postcompCLM, neg_neg]

/-- Multiplication by a real Schwartz function is symmetric for the complex $L^2$ inner product. -/
lemma integral_inner_smulLeftCLM_real (f : 𝓢(E, ℝ)) (u w : 𝓢(E, ℂ)) :
    ∫ x, inner ℂ (SchwartzMap.smulLeftCLM ℂ (realToComplex f : E → ℂ) u x) (w x) =
      ∫ x, inner ℂ (u x) (SchwartzMap.smulLeftCLM ℂ (realToComplex f : E → ℂ) w x) := by
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply (realToComplex f).hasTemperateGrowth,
    realToComplex_apply, smul_eq_mul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Commuting `iterComm [f] (m(D))` past a directional derivative `∂_v` differentiates `f`. -/
lemma comm_iterComm_singleton_lineDerivOp (f : 𝓢(E, ℂ)) {m : E → ℂ}
    (hm : m.HasTemperateGrowth) (v : E) :
    iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
        LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v -
      LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v ∘L
        iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) =
      -iterComm [∂_{v} f] (SchwartzMap.fourierMultiplierCLM ℂ m) := by
  have hdv := lineDerivOpCLM_comp_fourierMultiplierCLM hm v
  have hleib := lineDerivOpCLM_comp_smulLeftCLM f v
  ext1 u
  simp only [iterComm_cons, iterComm_nil, sub_apply, ContinuousLinearMap.comp_apply, neg_apply,
    map_sub]
  have h1 := congrArg (fun L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) ↦
    SchwartzMap.fourierMultiplierCLM ℂ m (L u)) hleib
  have h2 := congrArg (fun L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) ↦
    L (SchwartzMap.fourierMultiplierCLM ℂ m u)) hleib
  have h3 := congrArg (fun L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) ↦
    L (SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) u)) hdv
  have h4 := congrArg (fun L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) ↦
    SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) (L u)) hdv
  simp only [ContinuousLinearMap.comp_apply, add_apply, map_add] at h1 h2 h3 h4
  rw [h3, h1, h2, ← h4]
  abel

end InnerAndMultiplier

/-! ### Schwartz vector fields on `EuclideanSpace ℝ (Fin n)` -/

/-- A smooth vector field on `EuclideanSpace ℝ (Fin n)` whose coordinate components are real
Schwartz functions. -/
@[ext]
structure SchwartzVecField (n : ℕ) where
  /-- Coordinate components of the vector field. -/
  comp : Fin n → 𝓢(EuclideanSpace ℝ (Fin n), ℝ)

namespace SchwartzVecField

variable {n : ℕ}

/-- The zero Schwartz vector field. -/
def zero : SchwartzVecField n := ⟨fun _ ↦ 0⟩

/-- Pointwise sum of two Schwartz vector fields. -/
def add (X Y : SchwartzVecField n) : SchwartzVecField n := ⟨fun j ↦ X.comp j + Y.comp j⟩

/-- Pointwise negation of a Schwartz vector field. -/
def neg (X : SchwartzVecField n) : SchwartzVecField n := ⟨fun j ↦ -X.comp j⟩

/-- Multiplication of a Schwartz vector field by a real scalar. -/
def scale (c : ℝ) (X : SchwartzVecField n) : SchwartzVecField n :=
  ⟨fun j ↦ c • X.comp j⟩

/-- Multiplication of a Schwartz vector field by a real Schwartz function. -/
def smul (a : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (X : SchwartzVecField n) :
    SchwartzVecField n :=
  ⟨fun j ↦ SchwartzMap.smulLeftCLM ℝ (a : EuclideanSpace ℝ (Fin n) → ℝ) (X.comp j)⟩

/-- Divergence `div X = ∑ j, ∂_j (X_j)` of a Schwartz vector field. -/
def div (X : SchwartzVecField n) : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  ∑ j : Fin n, ∂_{EuclideanSpace.single j (1 : ℝ)} (X.comp j)

/-- Action of a Schwartz vector field on a real Schwartz function. -/
def actReal (X : SchwartzVecField n) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  ∑ j : Fin n, SchwartzMap.smulLeftCLM ℝ (X.comp j : EuclideanSpace ℝ (Fin n) → ℝ)
    (∂_{EuclideanSpace.single j (1 : ℝ)} f)

/-- Lie bracket `[X, Y]` of two Schwartz vector fields. -/
def lieBracket (X Y : SchwartzVecField n) : SchwartzVecField n :=
  ⟨fun j ↦ X.actReal (Y.comp j) - Y.actReal (X.comp j)⟩

/-- First-order differential operator `X = ∑ j, M_{X_j} ∘ ∂_j` acting on complex Schwartz
functions. -/
def actCLM (X : SchwartzVecField n) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ j : Fin n,
    SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
      LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
        (EuclideanSpace.single j (1 : ℝ))

/-- Formal $L^2$-adjoint `X^* = -X - M_{div X}` acting on complex Schwartz functions. -/
def adjCLM (X : SchwartzVecField n) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  -X.actCLM - SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : EuclideanSpace ℝ (Fin n) → ℂ)

@[simp]
lemma zero_comp (j : Fin n) : (zero (n := n)).comp j = 0 := rfl

@[simp]
lemma add_comp (X Y : SchwartzVecField n) (j : Fin n) :
    (X.add Y).comp j = X.comp j + Y.comp j := rfl

@[simp]
lemma neg_comp (X : SchwartzVecField n) (j : Fin n) : (X.neg).comp j = -X.comp j := rfl

@[simp]
lemma scale_comp (c : ℝ) (X : SchwartzVecField n) (j : Fin n) :
    (X.scale c).comp j = c • X.comp j := rfl

@[simp]
lemma smul_comp (a : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (X : SchwartzVecField n) (j : Fin n) :
    (X.smul a).comp j =
      SchwartzMap.smulLeftCLM ℝ (a : EuclideanSpace ℝ (Fin n) → ℝ) (X.comp j) :=
  rfl

lemma div_eq (X : SchwartzVecField n) :
    X.div = ∑ j : Fin n, ∂_{EuclideanSpace.single j (1 : ℝ)} (X.comp j) := rfl

lemma actReal_eq (X : SchwartzVecField n) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    X.actReal f = ∑ j : Fin n,
      SchwartzMap.smulLeftCLM ℝ (X.comp j : EuclideanSpace ℝ (Fin n) → ℝ)
        (∂_{EuclideanSpace.single j (1 : ℝ)} f) := rfl

@[simp]
lemma lieBracket_comp (X Y : SchwartzVecField n) (j : Fin n) :
    (X.lieBracket Y).comp j = X.actReal (Y.comp j) - Y.actReal (X.comp j) := rfl

lemma actCLM_apply (X : SchwartzVecField n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    X.actCLM u = ∑ j : Fin n,
      SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : EuclideanSpace ℝ (Fin n) → ℂ)
        (∂_{EuclideanSpace.single j (1 : ℝ)} u) := by
  simp [actCLM, LineDeriv.lineDerivOpCLM_apply]

lemma adjCLM_apply (X : SchwartzVecField n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    X.adjCLM u = -X.actCLM u -
      SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : EuclideanSpace ℝ (Fin n) → ℂ) u :=
  rfl

@[simp]
lemma actCLM_scale (c : ℝ) (X : SchwartzVecField n) :
    (X.scale c).actCLM = (c : ℂ) • X.actCLM := by
  ext u x
  simp only [actCLM_apply, scale_comp, realToComplex_smul, smul_apply,
    sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply
      ((c : ℂ) • realToComplex (X.comp j)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth]
  simp only [smul_apply, smul_eq_mul, mul_assoc]

@[simp]
lemma actCLM_zero : (zero (n := n)).actCLM = 0 := by
  ext u x
  have hz : (0 : EuclideanSpace ℝ (Fin n) → ℂ).HasTemperateGrowth :=
    Function.HasTemperateGrowth.const 0
  simp [actCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hz]

@[simp]
lemma actCLM_add (X Y : SchwartzVecField n) : (X.add Y).actCLM = X.actCLM + Y.actCLM := by
  ext u x
  simp only [actCLM_apply, add_comp, realToComplex_add, add_apply, sum_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply
      (realToComplex (X.comp j) + realToComplex (Y.comp j)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (Y.comp j)).hasTemperateGrowth]
  simp only [add_apply, smul_eq_mul, add_mul]

@[simp]
lemma actCLM_neg (X : SchwartzVecField n) : (X.neg).actCLM = -X.actCLM := by
  ext u x
  simp only [actCLM_apply, neg_comp, realToComplex_neg, neg_apply, sum_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (-realToComplex (X.comp j)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth]
  simp only [neg_apply, smul_eq_mul, neg_mul]

@[simp]
lemma actCLM_smul (a : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (X : SchwartzVecField n) :
    (X.smul a).actCLM =
      SchwartzMap.smulLeftCLM ℂ (realToComplex a : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
        X.actCLM := by
  ext u x
  simp only [actCLM_apply, smul_comp, realToComplex_smulLeftCLM, ContinuousLinearMap.comp_apply,
    sum_apply, SchwartzMap.smulLeftCLM_apply_apply (realToComplex a).hasTemperateGrowth,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply
      (SchwartzMap.smulLeftCLM ℂ (realToComplex a : _ → ℂ)
        (realToComplex (X.comp j))).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex a).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth]
  simp only [smul_eq_mul, mul_assoc]

/-! ### Integration by parts and skew-adjointness -/

/-- $L^2$ integration by parts for a Schwartz vector field:
`∫ ⟨X u, w⟩ = ∫ ⟨u, X^* w⟩`. -/
theorem integral_inner_actCLM (X : SchwartzVecField n)
    (u w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, inner ℂ (X.actCLM u x) (w x) = ∫ x, inner ℂ (u x) (X.adjCLM w x) := by
  have hint_pair : ∀ (a b : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      Integrable (fun x ↦ inner ℂ (a x) (b x)) := fun a b ↦ by
    refine ((a.integrable_pow_mul (μ := volume) 0).norm.mul_const (⨆ x, ‖b x‖)).mono' ?_ ?_
    · exact (a.continuous.inner b.continuous).aestronglyMeasurable
    · refine .of_forall fun x ↦ ?_
      rw [pow_zero, one_mul, norm_norm]
      refine (norm_inner_le_norm (a x) (b x)).trans ?_
      have hbdd : BddAbove (range fun y ↦ ‖b y‖) := by
        obtain ⟨C, hC⟩ := b.decay' 0 0
        refine ⟨C, ?_⟩
        rintro _ ⟨y, rfl⟩
        have hy := hC y
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hy
        exact hy
      exact mul_le_mul_of_nonneg_left (le_ciSup hbdd x) (norm_nonneg _)
  have hterm : ∀ j : Fin n,
      ∫ x, inner ℂ
        (SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : _ → ℂ)
          (∂_{EuclideanSpace.single j (1 : ℝ)} u) x) (w x) =
      -(∫ x, inner ℂ (u x)
        (SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : _ → ℂ)
          (∂_{EuclideanSpace.single j (1 : ℝ)} w) x)) -
      ∫ x, inner ℂ (u x)
        (SchwartzMap.smulLeftCLM ℂ
          (realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} (X.comp j)) : _ → ℂ)
            w x) := by
    intro j
    rw [integral_inner_smulLeftCLM_real, integral_inner_lineDerivOp,
      lineDerivOp_smulLeftCLM_schwartz, lineDerivOp_realToComplex]
    have hadd : (fun x ↦ inner ℂ (u x)
        ((SchwartzMap.smulLeftCLM ℂ
            (realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} (X.comp j)) : _ → ℂ) w +
          SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : _ → ℂ)
            (∂_{EuclideanSpace.single j (1 : ℝ)} w)) x)) =
      fun x ↦ inner ℂ (u x)
          (SchwartzMap.smulLeftCLM ℂ
            (realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} (X.comp j)) : _ → ℂ) w x) +
        inner ℂ (u x)
          (SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : _ → ℂ)
            (∂_{EuclideanSpace.single j (1 : ℝ)} w) x) := by
      ext x; rw [add_apply, inner_add_right]
    rw [hadd, integral_add (hint_pair _ _) (hint_pair _ _)]
    ring
  have hsum_lhs : ∫ x, inner ℂ (X.actCLM u x) (w x) =
      ∑ j : Fin n, ∫ x, inner ℂ
        (SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : _ → ℂ)
          (∂_{EuclideanSpace.single j (1 : ℝ)} u) x) (w x) := by
    rw [← integral_finsetSum _ fun j _ ↦ hint_pair _ _]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [actCLM_apply, sum_apply, sum_inner]
  have hsum_rhs : ∫ x, inner ℂ (u x) (X.adjCLM w x) =
      -(∑ j : Fin n, ∫ x, inner ℂ (u x)
        (SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : _ → ℂ)
          (∂_{EuclideanSpace.single j (1 : ℝ)} w) x)) -
      ∑ j : Fin n, ∫ x, inner ℂ (u x)
        (SchwartzMap.smulLeftCLM ℂ
          (realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} (X.comp j)) : _ → ℂ)
            w x) := by
    have hpt : (fun x ↦ inner ℂ (u x) (X.adjCLM w x)) =
        fun x ↦ -(∑ j : Fin n, inner ℂ (u x)
            (SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : _ → ℂ)
              (∂_{EuclideanSpace.single j (1 : ℝ)} w) x)) -
          ∑ j : Fin n, inner ℂ (u x)
            (SchwartzMap.smulLeftCLM ℂ
              (realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} (X.comp j)) : _ → ℂ)
                w x) := by
      ext x
      rw [adjCLM_apply, sub_apply, neg_apply, inner_sub_right,
        inner_neg_right, actCLM_apply, sum_apply, inner_sum]
      congr 1
      rw [div, realToComplex_sum]
      have hdiv_apply : SchwartzMap.smulLeftCLM ℂ
          ((∑ j : Fin n,
            realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} (X.comp j)) :
              𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) w x =
          ∑ j : Fin n, SchwartzMap.smulLeftCLM ℂ
            (realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} (X.comp j)) : _ → ℂ)
              w x := by
        rw [SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _),
          sum_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [SchwartzMap.smulLeftCLM_apply_apply (realToComplex _).hasTemperateGrowth, smul_eq_mul]
      rw [hdiv_apply, inner_sum]
    have hneg_int : Integrable (fun x ↦ -∑ j : Fin n, inner ℂ (u x)
        (SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : _ → ℂ)
          (∂_{EuclideanSpace.single j (1 : ℝ)} w) x)) :=
      (integrable_finsetSum _ fun j _ ↦ hint_pair _ _).neg
    rw [hpt, integral_sub hneg_int (integrable_finsetSum _ fun j _ ↦ hint_pair _ _),
      integral_neg,
      integral_finsetSum _ fun j _ ↦ hint_pair _ _,
      integral_finsetSum _ fun j _ ↦ hint_pair _ _]
  rw [hsum_lhs, hsum_rhs]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- Adjoint integration by parts `∫ ⟨X^* u, w⟩ = ∫ ⟨u, X w⟩`. -/
theorem integral_inner_adjCLM (X : SchwartzVecField n)
    (u w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, inner ℂ (X.adjCLM u x) (w x) = ∫ x, inner ℂ (u x) (X.actCLM w x) := by
  have h := congrArg (starRingEnd ℂ) (integral_inner_actCLM X w u)
  rw [← integral_conj (μ := volume), ← integral_conj (μ := volume)] at h
  simpa only [inner_conj_symm] using h.symm

/-- Skew-symmetry modulo divergence: `2 Re ∫ ⟨X u, u⟩ = -Re ∫ ⟨(div X) u, u⟩`. -/
theorem two_mul_re_integral_inner_actCLM_self (X : SchwartzVecField n)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    2 * (∫ x, inner ℂ (X.actCLM u x) (u x)).re =
      -(∫ x, inner ℂ
        (SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : _ → ℂ) u x) (u x)).re := by
  have h1 : (∫ x, inner ℂ (X.actCLM u x) (u x)).re =
      (∫ x, inner ℂ (X.adjCLM u x) (u x)).re := by
    rw [integral_inner_actCLM]
    have hconj := congrArg Complex.re
      (integral_conj (μ := volume) (f := fun x ↦ inner ℂ (u x) (X.adjCLM u x)))
    simp only [Complex.conj_re, inner_conj_symm] at hconj
    exact hconj.symm
  have hint : ∀ (a b : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      Integrable (fun x ↦ inner ℂ (a x) (b x)) := fun a b ↦ by
    refine ((a.integrable_pow_mul (μ := volume) 0).norm.mul_const (⨆ x, ‖b x‖)).mono'
      (a.continuous.inner b.continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [pow_zero, one_mul, norm_norm]
    have hbdd : BddAbove (range fun y ↦ ‖b y‖) := by
      obtain ⟨C, hC⟩ := b.decay' 0 0
      refine ⟨C, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hy := hC y
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hy
      exact hy
    exact (norm_inner_le_norm (a x) (b x)).trans
      (mul_le_mul_of_nonneg_left (le_ciSup hbdd x) (norm_nonneg _))
  have h2 : ∫ x, inner ℂ (X.adjCLM u x) (u x) =
      -(∫ x, inner ℂ (X.actCLM u x) (u x)) -
        ∫ x, inner ℂ
          (SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : _ → ℂ) u x) (u x) := by
    have hpt : (fun x ↦ inner ℂ (X.adjCLM u x) (u x)) =
        fun x ↦ -inner ℂ (X.actCLM u x) (u x) -
          inner ℂ (SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : _ → ℂ) u x) (u x) := by
      ext x
      rw [adjCLM_apply, sub_apply, neg_apply, inner_sub_left, inner_neg_left]
    have hneg_int : Integrable (fun x ↦ -inner ℂ (X.actCLM u x) (u x)) := (hint _ _).neg
    rw [hpt, integral_sub hneg_int (hint _ _), integral_neg]
  rw [h2, Complex.sub_re, Complex.neg_re] at h1
  linarith

/-! ### Algebraic commutator identities -/

/-- Commutator of a Schwartz vector field with multiplication by a real Schwartz function. -/
theorem comm_actCLM_smulLeftCLM (X : SchwartzVecField n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    X.actCLM ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex f : _ → ℂ) -
      SchwartzMap.smulLeftCLM ℂ (realToComplex f : _ → ℂ) ∘L X.actCLM =
      SchwartzMap.smulLeftCLM ℂ (realToComplex (X.actReal f) : _ → ℂ) := by
  ext u x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, actCLM_apply, sum_apply,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex f).hasTemperateGrowth, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, actReal, realToComplex_sum]
  rw [SchwartzMap.smulLeftCLM_apply_apply (∑ j, realToComplex _).hasTemperateGrowth,
    sum_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lineDerivOp_smulLeftCLM_schwartz, lineDerivOp_realToComplex, map_add, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply
      (realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} f)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex f).hasTemperateGrowth,
    realToComplex_smulLeftCLM,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth]
  simp only [smul_eq_mul]; ring

/-- Commutator of `X^*` with multiplication by a real Schwartz function. -/
theorem comm_adjCLM_smulLeftCLM (X : SchwartzVecField n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    X.adjCLM ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex f : _ → ℂ) -
      SchwartzMap.smulLeftCLM ℂ (realToComplex f : _ → ℂ) ∘L X.adjCLM =
      -SchwartzMap.smulLeftCLM ℂ (realToComplex (X.actReal f) : _ → ℂ) := by
  have hcomm := comm_actCLM_smulLeftCLM X f
  ext u x
  have h1 := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u x) hcomm
  simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply, adjCLM_apply,
    map_sub, map_neg] at h1 ⊢
  simp only [SchwartzMap.smulLeftCLM_apply_apply (realToComplex f).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex X.div).hasTemperateGrowth,
    smul_eq_mul] at h1 ⊢
  linear_combination -h1

/-- Commutator of two Schwartz vector fields equals their Lie bracket:
`[X, Y] = (X.lieBracket Y).actCLM`. -/
theorem comm_actCLM_actCLM (X Y : SchwartzVecField n) :
    X.actCLM ∘L Y.actCLM - Y.actCLM ∘L X.actCLM = (X.lieBracket Y).actCLM := by
  ext u x
  have hexp : ∀ (A B : SchwartzVecField n) (i j : Fin n),
      SchwartzMap.smulLeftCLM ℂ (realToComplex (A.comp i) : _ → ℂ)
        (∂_{EuclideanSpace.single i (1 : ℝ)}
          (SchwartzMap.smulLeftCLM ℂ (realToComplex (B.comp j) : _ → ℂ)
            (∂_{EuclideanSpace.single j (1 : ℝ)} u))) x =
      realToComplex (A.comp i) x *
        realToComplex (∂_{EuclideanSpace.single i (1 : ℝ)} (B.comp j)) x *
        ∂_{EuclideanSpace.single j (1 : ℝ)} u x +
      realToComplex (A.comp i) x * realToComplex (B.comp j) x *
        ∂_{EuclideanSpace.single i (1 : ℝ)}
          (∂_{EuclideanSpace.single j (1 : ℝ)} u) x := by
    intro A B i j
    rw [lineDerivOp_smulLeftCLM_schwartz, lineDerivOp_realToComplex, map_add, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex (A.comp i)).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex (A.comp i)).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex _).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex _).hasTemperateGrowth]
    simp only [smul_eq_mul]; ring
  simp only [sub_apply, ContinuousLinearMap.comp_apply, actCLM_apply, lieBracket, actReal,
    sum_apply, realToComplex_sub, realToComplex_sum, realToComplex_smulLeftCLM]
  have hcomp : ∀ (A B : SchwartzVecField n),
      ∑ i : Fin n,
        SchwartzMap.smulLeftCLM ℂ (realToComplex (A.comp i) : _ → ℂ)
          (∂_{EuclideanSpace.single i (1 : ℝ)}
            (∑ j : Fin n, SchwartzMap.smulLeftCLM ℂ (realToComplex (B.comp j) : _ → ℂ)
              (∂_{EuclideanSpace.single j (1 : ℝ)} u))) x =
      ∑ i : Fin n, ∑ j : Fin n,
        (realToComplex (A.comp i) x *
          realToComplex (∂_{EuclideanSpace.single i (1 : ℝ)} (B.comp j)) x *
          ∂_{EuclideanSpace.single j (1 : ℝ)} u x +
        realToComplex (A.comp i) x * realToComplex (B.comp j) x *
          ∂_{EuclideanSpace.single i (1 : ℝ)}
            (∂_{EuclideanSpace.single j (1 : ℝ)} u) x) := by
    intro A B
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← LineDeriv.lineDerivOpCLM_apply (R := ℂ), map_sum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LineDeriv.lineDerivOpCLM_apply]
    exact hexp A B i j
  rw [hcomp X Y, hcomp Y X]
  have h2nd : ∑ i : Fin n, ∑ j : Fin n,
      realToComplex (Y.comp i) x * realToComplex (X.comp j) x *
        ∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} u) x =
      ∑ i : Fin n, ∑ j : Fin n,
        realToComplex (X.comp i) x * realToComplex (Y.comp j) x *
          ∂_{EuclideanSpace.single i (1 : ℝ)}
            (∂_{EuclideanSpace.single j (1 : ℝ)} u) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SchwartzMap.lineDerivOp_comm u]; ring
  simp_rw [Finset.sum_add_distrib]
  rw [h2nd]
  have hcancel : ∀ a b c : ℂ, a + c - (b + c) = a - b := fun a b c ↦ by ring
  rw [hcancel]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ realToComplex (X.comp i) x *
      realToComplex (∂_{EuclideanSpace.single i (1 : ℝ)} (Y.comp j)) x *
      ∂_{EuclideanSpace.single j (1 : ℝ)} u x)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ realToComplex (Y.comp i) x *
      realToComplex (∂_{EuclideanSpace.single i (1 : ℝ)} (X.comp j)) x *
      ∂_{EuclideanSpace.single j (1 : ℝ)} u x)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _),
    sub_apply, sum_apply, sum_apply, smul_eq_mul,
    sub_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    rw [SchwartzMap.smulLeftCLM_apply_apply (realToComplex _).hasTemperateGrowth, smul_eq_mul]

/-- Commutator of `X^*` with `Y`: `[X^*, Y] = -[X, Y] + M_{Y (div X)}`. -/
theorem comm_adjCLM_actCLM (X Y : SchwartzVecField n) :
    X.adjCLM ∘L Y.actCLM - Y.actCLM ∘L X.adjCLM =
      -(X.lieBracket Y).actCLM +
        SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.actReal X.div) : _ → ℂ) := by
  have hXY := comm_actCLM_actCLM X Y
  have hdiv := comm_actCLM_smulLeftCLM Y X.div
  ext u x
  have h1 := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u x) hXY
  have h2 := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u x) hdiv
  simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, neg_apply,
    adjCLM_apply, map_sub, map_neg] at h1 h2 ⊢
  linear_combination -h1 + h2

/-! ### Sobolev mapping bounds for `actCLM` and `adjCLM` -/

/-- Every Schwartz vector field maps `H^t` boundedly into `H^{t - 1}`. -/
theorem exists_norm_actCLM_le (X : SchwartzVecField n) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2 (X.actCLM u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  choose C hC0 hC using fun j : Fin n ↦
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - 1) (realToComplex (X.comp j))
  refine ⟨∑ j : Fin n, C j * (2 * π),
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC0 j) (by positivity), fun u ↦ ?_⟩
  rw [actCLM_apply, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2
          (SchwartzMap.smulLeftCLM ℂ (realToComplex (X.comp j) : _ → ℂ)
            (∂_{EuclideanSpace.single j (1 : ℝ)} u))‖
      ≤ C j * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2
          (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ := hC j _
    _ ≤ C j * (2 * π * ‖EuclideanSpace.single j (1 : ℝ)‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖) :=
        mul_le_mul_of_nonneg_left (norm_toBesselPotentialSpaceCLM_lineDerivOp_le t _ u) (hC0 j)
    _ = C j * (2 * π) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
        rw [PiLp.norm_single, norm_one, mul_one]; ring

/-- The formal adjoint `X^*` of a Schwartz vector field maps `H^t` boundedly into `H^{t - 1}`. -/
theorem exists_norm_adjCLM_le (X : SchwartzVecField n) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2 (X.adjCLM u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := X.exists_norm_actCLM_le t
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - 1) (realToComplex X.div)
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun u ↦ ?_⟩
  rw [adjCLM_apply, map_sub, map_neg, add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  refine add_le_add (hC₁ u) ((hC₂ u).trans ?_)
  gcongr
  exact norm_toBesselPotentialSpaceCLM_mono (by linarith) u

/-! ### First- and second-order commutator bounds with Fourier multipliers -/

/-- Exact expansion of `[X, m(D)]` via 1-fold `iterComm` and coordinate derivatives. -/
theorem comm_actCLM_fourierMultiplierCLM (X : SchwartzVecField n)
    {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : m.HasTemperateGrowth) :
    X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM =
      -∑ j : Fin n,
        iterComm [realToComplex (X.comp j)] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
          LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
            (EuclideanSpace.single j (1 : ℝ)) := by
  ext1 u
  simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply, sum_apply, actCLM_apply,
    map_sum, iterComm_cons, iterComm_nil, LineDeriv.lineDerivOpCLM_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdv := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u)
    (lineDerivOpCLM_comp_fourierMultiplierCLM hm (EuclideanSpace.single j (1 : ℝ)))
  simp only [ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply] at hdv
  rw [hdv]; abel

/-- Exact expansion of `[X^*, m(D)]` via 1-fold `iterComm`. -/
theorem comm_adjCLM_fourierMultiplierCLM (X : SchwartzVecField n)
    {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : m.HasTemperateGrowth) :
    X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM =
      (∑ j : Fin n,
        iterComm [realToComplex (X.comp j)] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
          LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
            (EuclideanSpace.single j (1 : ℝ))) +
      iterComm [realToComplex X.div] (SchwartzMap.fourierMultiplierCLM ℂ m) := by
  have hact := X.comm_actCLM_fourierMultiplierCLM hm
  ext1 u
  have h1 := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u) hact
  simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, neg_apply,
    adjCLM_apply, map_sub, map_neg, iterComm_cons, iterComm_nil] at h1 ⊢
  rw [show -(X.actCLM (SchwartzMap.fourierMultiplierCLM ℂ m u)) -
      SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : _ → ℂ)
        (SchwartzMap.fourierMultiplierCLM ℂ m u) -
      (-(SchwartzMap.fourierMultiplierCLM ℂ m (X.actCLM u)) -
        SchwartzMap.fourierMultiplierCLM ℂ m
          (SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : _ → ℂ) u)) =
    -(X.actCLM (SchwartzMap.fourierMultiplierCLM ℂ m u) -
      SchwartzMap.fourierMultiplierCLM ℂ m (X.actCLM u)) +
    (SchwartzMap.fourierMultiplierCLM ℂ m
      (SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : _ → ℂ) u) -
      SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : _ → ℂ)
        (SchwartzMap.fourierMultiplierCLM ℂ m u)) by abel, h1, neg_neg]

/-- Uniform-in-symbol order-$r$ bound for `[X, m(D)] : H^t → H^{t - r}` controlled solely by the
first-derivative constant `M₁` of `m`. -/
theorem exists_norm_comm_actCLM_fourierMultiplierCLM_le (X : SchwartzVecField n) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ} {M₁ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            ((X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
              SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM) u)‖ ≤
          C * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  choose C hC0 hC using fun j : Fin n ↦
    exists_norm_iterComm_fourierMultiplierCLM_le [realToComplex (X.comp j)] r (t - 1)
  refine ⟨∑ j : Fin n, C j * (2 * π),
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC0 j) (by positivity),
    fun {m M₁} hm hM₁ hbd u ↦ ?_⟩
  rw [X.comm_actCLM_fourierMultiplierCLM hm, neg_apply, map_neg, norm_neg,
    sum_apply, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have htr : t - 1 - (r - (([realToComplex (X.comp j)] : List _).length : ℕ)) = t - r := by
    simp
  have h1 := hC j hm hM₁ (by simpa using hbd) (∂_{EuclideanSpace.single j (1 : ℝ)} u)
  rw [htr] at h1
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
          (iterComm [realToComplex (X.comp j)] (SchwartzMap.fourierMultiplierCLM ℂ m)
            (∂_{EuclideanSpace.single j (1 : ℝ)} u))‖
      ≤ C j * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2
          (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ := h1
    _ ≤ C j * M₁ * (2 * π * ‖EuclideanSpace.single j (1 : ℝ)‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖) :=
        mul_le_mul_of_nonneg_left (norm_toBesselPotentialSpaceCLM_lineDerivOp_le t _ u)
          (mul_nonneg (hC0 j) hM₁)
    _ = C j * (2 * π) * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
        rw [PiLp.norm_single, norm_one, mul_one]; ring

/-- Uniform-in-symbol order-$r$ bound for `[X^*, m(D)] : H^t → H^{t - r}` controlled solely by the
first-derivative constant `M₁` of `m`. -/
theorem exists_norm_comm_adjCLM_fourierMultiplierCLM_le (X : SchwartzVecField n) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ} {M₁ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            ((X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
              SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) u)‖ ≤
          C * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := X.exists_norm_comm_actCLM_fourierMultiplierCLM_le r t
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_iterComm_fourierMultiplierCLM_le [realToComplex X.div] r t
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun {m M₁} hm hM₁ hbd u ↦ ?_⟩
  have hsplit : (X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) u =
      -((X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
        SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM) u) +
      iterComm [realToComplex X.div] (SchwartzMap.fourierMultiplierCLM ℂ m) u := by
    rw [X.comm_adjCLM_fourierMultiplierCLM hm, X.comm_actCLM_fourierMultiplierCLM hm]
    simp only [add_apply, neg_apply, neg_neg]
  rw [hsplit, map_add, map_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, add_mul, add_mul]
  refine add_le_add (hC₁ hm hM₁ hbd u) ?_
  have hmono := norm_toBesselPotentialSpaceCLM_mono (s₁ := t - r)
    (s₂ := t - (r - (([realToComplex X.div] : List _).length : ℕ))) (by simp; linarith)
    (iterComm [realToComplex X.div] (SchwartzMap.fourierMultiplierCLM ℂ m) u)
  exact hmono.trans (hC₂ hm hM₁ (by simpa using hbd) u)

/-- Exact double commutator of `iterComm [f] (m(D)) ∘ ∂_v` with `M_g ∘ ∂_w`. -/
private lemma comm_iterComm_lineDeriv_mul_lineDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f g : 𝓢(E, ℂ)) (v w : E) {m : E → ℂ} (hm : m.HasTemperateGrowth) :
    let T := SchwartzMap.fourierMultiplierCLM ℂ m
    let Dv := LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v
    let Dw := LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) w
    let Mg := SchwartzMap.smulLeftCLM ℂ (g : E → ℂ)
    (iterComm [f] T ∘L Dv) ∘L (Mg ∘L Dw) - (Mg ∘L Dw) ∘L (iterComm [f] T ∘L Dv) =
      iterComm [g, f] T ∘L Dv ∘L Dw +
        iterComm [f] T ∘L
          SchwartzMap.smulLeftCLM ℂ ((∂_{v} g : 𝓢(E, ℂ)) : E → ℂ) ∘L Dw -
        Mg ∘L iterComm [∂_{w} f] T ∘L Dv := by
  intro T Dv Dw Mg
  ext1 u
  have hleib := lineDerivOp_smulLeftCLM_schwartz g (∂_{w} u) v
  have hcomm_d := congrArg (fun L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) ↦ L (∂_{v} u))
    (comm_iterComm_singleton_lineDerivOp f hm w)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply,
    LineDeriv.lineDerivOpCLM_apply] at hcomm_d
  have hcomm_vw : ∂_{w} (∂_{v} u) = ∂_{v} (∂_{w} u) := SchwartzMap.lineDerivOp_comm u w v
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply,
    iterComm_cons, iterComm_nil, T, Dv, Dw, Mg] at hcomm_d ⊢
  rw [hleib, map_add]
  have hrew : ∂_{w} (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{v} u)) =
      iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{w} (∂_{v} u)) +
        iterComm [∂_{w} f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{v} u) := by
    simp only [iterComm_cons, iterComm_nil, sub_apply,
      ContinuousLinearMap.comp_apply] at hcomm_d ⊢
    let mD := SchwartzMap.fourierMultiplierCLM ℂ m
    let Mf := SchwartzMap.smulLeftCLM ℂ (f : E → ℂ)
    change ∂_{w} (mD (Mf (∂_{v} u)) - Mf (mD (∂_{v} u))) = _
    rw [show ∂_{w} (mD (Mf (∂_{v} u)) - Mf (mD (∂_{v} u))) =
        (mD (Mf (∂_{w} (∂_{v} u))) - Mf (mD (∂_{w} (∂_{v} u)))) -
        ((mD (Mf (∂_{w} (∂_{v} u))) - Mf (mD (∂_{w} (∂_{v} u)))) -
          ∂_{w} (mD (Mf (∂_{v} u)) - Mf (mD (∂_{v} u)))) by abel,
      hcomm_d, sub_neg_eq_add]
  simp only [iterComm_cons, iterComm_nil, sub_apply, ContinuousLinearMap.comp_apply] at hrew
  rw [hrew, hcomm_vw]
  simp only [map_add, map_sub]
  abel

/-- Core Sobolev bound for `[iterComm [f] (m(D)) ∘ ∂_v, M_g ∘ ∂_w] : H^t → H^{t - r}`. -/
private lemma exists_norm_comm_iterComm_lineDeriv_mul_lineDeriv_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f g : 𝓢(E, ℂ)) (v w : E) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : E → ℂ} {M₁ M₂ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      (∀ ξ, ‖iteratedFDeriv ℝ 2 m ξ‖ ≤ M₂ * (1 + ‖ξ‖ ^ 2) ^ ((r - 2) / 2)) →
      ∀ u : 𝓢(E, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            (((iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
                LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v) ∘L
              (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) ∘L
                LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) w) -
              (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) ∘L
                LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) w) ∘L
              (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
                LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v)) u)‖ ≤
          C * (M₁ + M₂) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_iterComm_fourierMultiplierCLM_le [g, f] r (t - 2)
  obtain ⟨C₁a, hC₁a0, hC₁a⟩ := exists_norm_iterComm_fourierMultiplierCLM_le [f] r (t - 1)
  obtain ⟨Cdg, hCdg0, hCdg⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - 1) (∂_{v} g)
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - r) g
  obtain ⟨C₁b, hC₁b0, hC₁b⟩ :=
    exists_norm_iterComm_fourierMultiplierCLM_le [∂_{w} f] r (t - 1)
  let K : ℝ := C₂ * (2 * π * ‖v‖) * (2 * π * ‖w‖) +
    C₁a * Cdg * (2 * π * ‖w‖) + Cg * C₁b * (2 * π * ‖v‖)
  refine ⟨K, by positivity, fun {m M₁ M₂} hm hM₁ hM₂ hbd₁ hbd₂ u ↦ ?_⟩
  rw [comm_iterComm_lineDeriv_mul_lineDeriv f g v w hm]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    LineDeriv.lineDerivOpCLM_apply, map_sub, map_add]
  have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
      (iterComm [g, f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{v} (∂_{w} u)))‖ ≤
      C₂ * (2 * π * ‖v‖) * (2 * π * ‖w‖) * M₂ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    have hidx : t - 2 - (r - (([g, f] : List _).length : ℕ)) = t - r := by simp
    have ha := hC₂ hm hM₂ (by simpa using hbd₂) (∂_{v} (∂_{w} u))
    rw [hidx] at ha
    calc _ ≤ C₂ * M₂ *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 2) 2 (∂_{v} (∂_{w} u))‖ := ha
      _ ≤ C₂ * M₂ * (2 * π * ‖v‖ *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2 (∂_{w} u)‖) := by
          gcongr
          have ht : t - 1 - 1 = t - 2 := by ring
          rw [← ht]
          exact norm_toBesselPotentialSpaceCLM_lineDerivOp_le (t - 1) v (∂_{w} u)
      _ ≤ C₂ * M₂ * (2 * π * ‖v‖ *
            (2 * π * ‖w‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖)) := by
          gcongr; exact norm_toBesselPotentialSpaceCLM_lineDerivOp_le t w u
      _ = _ := by ring
  have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
      (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m)
        (SchwartzMap.smulLeftCLM ℂ ((∂_{v} g : 𝓢(E, ℂ)) : E → ℂ) (∂_{w} u)))‖ ≤
      C₁a * Cdg * (2 * π * ‖w‖) * M₁ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    have hidx : t - 1 - (r - (([f] : List _).length : ℕ)) = t - r := by simp
    have ha := hC₁a hm hM₁ (by simpa using hbd₁)
      (SchwartzMap.smulLeftCLM ℂ ((∂_{v} g : 𝓢(E, ℂ)) : E → ℂ) (∂_{w} u))
    rw [hidx] at ha
    calc _ ≤ C₁a * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2
            (SchwartzMap.smulLeftCLM ℂ
              ((∂_{v} g : 𝓢(E, ℂ)) : E → ℂ) (∂_{w} u))‖ := ha
      _ ≤ C₁a * M₁ *
            (Cdg * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2 (∂_{w} u)‖) := by
          gcongr; exact hCdg _
      _ ≤ C₁a * M₁ *
            (Cdg * (2 * π * ‖w‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖)) := by
          gcongr; exact norm_toBesselPotentialSpaceCLM_lineDerivOp_le t w u
      _ = _ := by ring
  have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
      (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ)
        (iterComm [∂_{w} f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{v} u)))‖ ≤
      Cg * C₁b * (2 * π * ‖v‖) * M₁ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    have hidx : t - 1 - (r - (([∂_{w} f] : List _).length : ℕ)) = t - r := by simp
    have hb := hC₁b hm hM₁ (by simpa using hbd₁) (∂_{v} u)
    rw [hidx] at hb
    calc _ ≤ Cg * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            (iterComm [∂_{w} f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{v} u))‖ := hCg _
      _ ≤ Cg *
            (C₁b * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2 (∂_{v} u)‖) := by
          gcongr
      _ ≤ Cg * (C₁b * M₁ *
            (2 * π * ‖v‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖)) := by
          gcongr; exact norm_toBesselPotentialSpaceCLM_lineDerivOp_le t v u
      _ = _ := by ring
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  have hle1 : M₁ ≤ M₁ + M₂ := le_add_of_nonneg_right hM₂
  have hle2 : M₂ ≤ M₁ + M₂ := le_add_of_nonneg_left hM₁
  have hnu : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := norm_nonneg _
  dsimp only [K]
  have hK1 : 0 ≤ C₂ * (2 * π * ‖v‖) * (2 * π * ‖w‖) := by positivity
  have hK2 : 0 ≤ C₁a * Cdg * (2 * π * ‖w‖) := by positivity
  have hK3 : 0 ≤ Cg * C₁b * (2 * π * ‖v‖) := by positivity
  nlinarith [mul_nonneg hK1 hnu, mul_nonneg hK2 hnu, mul_nonneg hK3 hnu]

/-- Core Sobolev bound for `[iterComm [f] (m(D)), M_g ∘ ∂_w] : H^t → H^{t - r}`. -/
private lemma exists_norm_comm_iterComm_mul_lineDeriv_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f g : 𝓢(E, ℂ)) (w : E) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : E → ℂ} {M₁ M₂ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      (∀ ξ, ‖iteratedFDeriv ℝ 2 m ξ‖ ≤ M₂ * (1 + ‖ξ‖ ^ 2) ^ ((r - 2) / 2)) →
      ∀ u : 𝓢(E, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            ((iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
                (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) ∘L
                  LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) w) -
              (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) ∘L
                LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) w) ∘L
                iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m)) u)‖ ≤
          C * (M₁ + M₂) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_iterComm_fourierMultiplierCLM_le [g, f] r (t - 1)
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - r) g
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_iterComm_fourierMultiplierCLM_le [∂_{w} f] r t
  refine ⟨C₂ * (2 * π * ‖w‖) + Cg * C₁, by positivity,
    fun {m M₁ M₂} hm hM₁ hM₂ hbd₁ hbd₂ u ↦ ?_⟩
  have hid : (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
      (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) ∘L
        LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) w) -
      (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) ∘L
        LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) w) ∘L
      iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m)) u =
      iterComm [g, f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{w} u) -
        SchwartzMap.smulLeftCLM ℂ (g : E → ℂ)
          (iterComm [∂_{w} f] (SchwartzMap.fourierMultiplierCLM ℂ m) u) := by
    have hcomm_d := congrArg (fun L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) ↦ L u)
      (comm_iterComm_singleton_lineDerivOp f hm w)
    simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply,
      LineDeriv.lineDerivOpCLM_apply] at hcomm_d ⊢
    have hrew : ∂_{w} (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) u) =
        iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{w} u) +
          iterComm [∂_{w} f] (SchwartzMap.fourierMultiplierCLM ℂ m) u := by
      rw [show ∂_{w} (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) u) =
          iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{w} u) -
            (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{w} u) -
              ∂_{w} (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) u)) by abel,
        hcomm_d, sub_neg_eq_add]
    rw [hrew, map_add]
    simp only [iterComm_cons, sub_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [hid, map_sub]
  have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
      (iterComm [g, f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{w} u))‖ ≤
      C₂ * (2 * π * ‖w‖) * M₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    have hmono := norm_toBesselPotentialSpaceCLM_mono (s₁ := t - r)
      (s₂ := t - 1 - (r - (([g, f] : List _).length : ℕ))) (by simp; linarith)
      (iterComm [g, f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{w} u))
    calc _ ≤ C₂ * M₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2 (∂_{w} u)‖ :=
          hmono.trans (hC₂ hm hM₂ (by simpa using hbd₂) (∂_{w} u))
      _ ≤ C₂ * M₂ *
            (2 * π * ‖w‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖) := by
          gcongr; exact norm_toBesselPotentialSpaceCLM_lineDerivOp_le t w u
      _ = _ := by ring
  have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
      (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ)
        (iterComm [∂_{w} f] (SchwartzMap.fourierMultiplierCLM ℂ m) u))‖ ≤
      Cg * C₁ * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    have hmono := norm_toBesselPotentialSpaceCLM_mono (s₁ := t - r)
      (s₂ := t - (r - (([∂_{w} f] : List _).length : ℕ))) (by simp; linarith)
      (iterComm [∂_{w} f] (SchwartzMap.fourierMultiplierCLM ℂ m) u)
    calc _ ≤ Cg * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            (iterComm [∂_{w} f] (SchwartzMap.fourierMultiplierCLM ℂ m) u)‖ := hCg _
      _ ≤ Cg * (C₁ * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖) := by
          gcongr; exact hmono.trans (hC₁ hm hM₁ (by simpa using hbd₁) u)
      _ = _ := by ring
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hnu : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := norm_nonneg _
  nlinarith [mul_nonneg (show 0 ≤ C₂ * (2 * π * ‖w‖) by positivity) hnu,
    mul_nonneg (show 0 ≤ Cg * C₁ by positivity) hnu]

/-- Core Sobolev bound for `[iterComm [f] (m(D)) ∘ ∂_v, M_h] : H^t → H^{t - r}`. -/
private lemma exists_norm_comm_iterComm_lineDeriv_smul_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f h : 𝓢(E, ℂ)) (v : E) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : E → ℂ} {M₁ M₂ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      (∀ ξ, ‖iteratedFDeriv ℝ 2 m ξ‖ ≤ M₂ * (1 + ‖ξ‖ ^ 2) ^ ((r - 2) / 2)) →
      ∀ u : 𝓢(E, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            (((iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
                LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v) ∘L
                SchwartzMap.smulLeftCLM ℂ (h : E → ℂ) -
              SchwartzMap.smulLeftCLM ℂ (h : E → ℂ) ∘L
              (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
                LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v)) u)‖ ≤
          C * (M₁ + M₂) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_iterComm_fourierMultiplierCLM_le [h, f] r (t - 1)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_iterComm_fourierMultiplierCLM_le [f] r t
  obtain ⟨Cdh, hCdh0, hCdh⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le t (∂_{v} h)
  refine ⟨C₂ * (2 * π * ‖v‖) + C₁ * Cdh, by positivity,
    fun {m M₁ M₂} hm hM₁ hM₂ hbd₁ hbd₂ u ↦ ?_⟩
  have hid : ((iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
      LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v) ∘L
      SchwartzMap.smulLeftCLM ℂ (h : E → ℂ) -
      SchwartzMap.smulLeftCLM ℂ (h : E → ℂ) ∘L
      (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
        LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v)) u =
      iterComm [h, f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{v} u) +
        iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m)
          (SchwartzMap.smulLeftCLM ℂ ((∂_{v} h : 𝓢(E, ℂ)) : E → ℂ) u) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      LineDeriv.lineDerivOpCLM_apply, lineDerivOp_smulLeftCLM_schwartz, map_add, iterComm_cons]
    abel
  rw [hid, map_add]
  have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
      (iterComm [h, f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{v} u))‖ ≤
      C₂ * (2 * π * ‖v‖) * M₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    have hmono := norm_toBesselPotentialSpaceCLM_mono (s₁ := t - r)
      (s₂ := t - 1 - (r - (([h, f] : List _).length : ℕ))) (by simp; linarith)
      (iterComm [h, f] (SchwartzMap.fourierMultiplierCLM ℂ m) (∂_{v} u))
    calc _ ≤ C₂ * M₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2 (∂_{v} u)‖ :=
          hmono.trans (hC₂ hm hM₂ (by simpa using hbd₂) (∂_{v} u))
      _ ≤ C₂ * M₂ *
            (2 * π * ‖v‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖) := by
          gcongr; exact norm_toBesselPotentialSpaceCLM_lineDerivOp_le t v u
      _ = _ := by ring
  have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
      (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m)
        (SchwartzMap.smulLeftCLM ℂ ((∂_{v} h : 𝓢(E, ℂ)) : E → ℂ) u))‖ ≤
      C₁ * Cdh * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    have hmono := norm_toBesselPotentialSpaceCLM_mono (s₁ := t - r)
      (s₂ := t - (r - (([f] : List _).length : ℕ))) (by simp; linarith)
      (iterComm [f] (SchwartzMap.fourierMultiplierCLM ℂ m)
        (SchwartzMap.smulLeftCLM ℂ ((∂_{v} h : 𝓢(E, ℂ)) : E → ℂ) u))
    calc _ ≤ C₁ * M₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2
            (SchwartzMap.smulLeftCLM ℂ ((∂_{v} h : 𝓢(E, ℂ)) : E → ℂ) u)‖ :=
          hmono.trans (hC₁ hm hM₁ (by simpa using hbd₁) _)
      _ ≤ C₁ * M₁ * (Cdh * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖) := by
          gcongr; exact hCdh u
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hnu : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := norm_nonneg _
  nlinarith [mul_nonneg (show 0 ≤ C₂ * (2 * π * ‖v‖) by positivity) hnu,
    mul_nonneg (show 0 ≤ C₁ * Cdh by positivity) hnu]

/-- Double commutator bound `‖[[X, m(D)], Y] u‖_{t - r} ≤ C (M₁ + M₂) ‖u‖_t`. -/
theorem exists_norm_doubleComm_actCLM_actCLM_le (X Y : SchwartzVecField n) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ} {M₁ M₂ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      (∀ ξ, ‖iteratedFDeriv ℝ 2 m ξ‖ ≤ M₂ * (1 + ‖ξ‖ ^ 2) ^ ((r - 2) / 2)) →
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            (((X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM) ∘L Y.actCLM -
              Y.actCLM ∘L (X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM)) u)‖ ≤
          C * (M₁ + M₂) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  choose C hC0 hC using fun (j i : Fin n) ↦
    exists_norm_comm_iterComm_lineDeriv_mul_lineDeriv_le
      (realToComplex (X.comp j)) (realToComplex (Y.comp i))
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) r t
  refine ⟨∑ j : Fin n, ∑ i : Fin n, C j i,
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hC0 j i,
    fun {m M₁ M₂} hm hM₁ hM₂ hbd₁ hbd₂ u ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  have hsum : ((X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM) ∘L Y.actCLM -
      Y.actCLM ∘L (X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM)) u =
      -∑ j : Fin n, ∑ i : Fin n,
        ((iterComm [realToComplex (X.comp j)] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
            LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (EuclideanSpace.single j (1 : ℝ))) ∘L
          (SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.comp i) : _ → ℂ) ∘L
            LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (EuclideanSpace.single i (1 : ℝ))) -
          (SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.comp i) : _ → ℂ) ∘L
            LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (EuclideanSpace.single i (1 : ℝ))) ∘L
          (iterComm [realToComplex (X.comp j)] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
            LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (EuclideanSpace.single j (1 : ℝ)))) u := by
    rw [X.comm_actCLM_fourierMultiplierCLM hm]
    simp only [actCLM, sub_apply, ContinuousLinearMap.comp_apply, neg_apply, sum_apply,
      map_sum, map_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ iterComm [realToComplex (X.comp j)] (SchwartzMap.fourierMultiplierCLM ℂ m)
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
          (EuclideanSpace.single j (1 : ℝ))
          (SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.comp i) : _ → ℂ)
            (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
              (EuclideanSpace.single i (1 : ℝ)) u))))]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by abel
  rw [hsum, map_neg, norm_neg, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hC j i hm hM₁ hM₂ hbd₁ hbd₂ u)

/-- Double commutator bound `‖[[X^*, m(D)], Y] u‖_{t - r} ≤ C (M₁ + M₂) ‖u‖_t`. -/
theorem exists_norm_doubleComm_adjCLM_actCLM_le (X Y : SchwartzVecField n) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ} {M₁ M₂ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      (∀ ξ, ‖iteratedFDeriv ℝ 2 m ξ‖ ≤ M₂ * (1 + ‖ξ‖ ^ 2) ^ ((r - 2) / 2)) →
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            (((X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) ∘L Y.actCLM -
              Y.actCLM ∘L (X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM)) u)‖ ≤
          C * (M₁ + M₂) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := X.exists_norm_doubleComm_actCLM_actCLM_le Y r t
  choose C₂ hC₂0 hC₂ using fun i : Fin n ↦
    exists_norm_comm_iterComm_mul_lineDeriv_le
      (realToComplex X.div) (realToComplex (Y.comp i)) (EuclideanSpace.single i (1 : ℝ)) r t
  refine ⟨C₁ + ∑ i : Fin n, C₂ i,
    add_nonneg hC₁0 (Finset.sum_nonneg fun i _ ↦ hC₂0 i),
    fun {m M₁ M₂} hm hM₁ hM₂ hbd₁ hbd₂ u ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  have hsplit : ((X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) ∘L Y.actCLM -
      Y.actCLM ∘L (X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM)) u =
      -(((X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
        SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM) ∘L Y.actCLM -
        Y.actCLM ∘L (X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
        SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM)) u) +
      ∑ i : Fin n,
        (iterComm [realToComplex X.div] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
          (SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.comp i) : _ → ℂ) ∘L
            LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (EuclideanSpace.single i (1 : ℝ))) -
          (SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.comp i) : _ → ℂ) ∘L
            LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (EuclideanSpace.single i (1 : ℝ))) ∘L
          iterComm [realToComplex X.div] (SchwartzMap.fourierMultiplierCLM ℂ m)) u := by
    rw [X.comm_adjCLM_fourierMultiplierCLM hm, X.comm_actCLM_fourierMultiplierCLM hm]
    simp only [actCLM, sub_apply, add_apply, ContinuousLinearMap.comp_apply, neg_apply, sum_apply,
      map_add, map_neg, map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    abel
  rw [hsplit, map_add, map_neg, add_mul, add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, map_sum, Finset.sum_mul, Finset.sum_mul]
  exact add_le_add (hC₁ hm hM₁ hM₂ hbd₁ hbd₂ u)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hC₂ i hm hM₁ hM₂ hbd₁ hbd₂ u))

/-- Double commutator bound `‖[[X, m(D)], M_h] u‖_{t - r} ≤ C (M₁ + M₂) ‖u‖_t`. -/
theorem exists_norm_doubleComm_actCLM_smulLeftCLM_le (X : SchwartzVecField n)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ} {M₁ M₂ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      (∀ ξ, ‖iteratedFDeriv ℝ 2 m ξ‖ ≤ M₂ * (1 + ‖ξ‖ ^ 2) ^ ((r - 2) / 2)) →
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            (((X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM) ∘L
                SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) -
              SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) ∘L
                (X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                  SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM)) u)‖ ≤
          C * (M₁ + M₂) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  choose C hC0 hC using fun j : Fin n ↦
    exists_norm_comm_iterComm_lineDeriv_smul_le
      (realToComplex (X.comp j)) h (EuclideanSpace.single j (1 : ℝ)) r t
  refine ⟨∑ j : Fin n, C j, Finset.sum_nonneg fun j _ ↦ hC0 j,
    fun {m M₁ M₂} hm hM₁ hM₂ hbd₁ hbd₂ u ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  have hsum : ((X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM) ∘L
      SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) -
      SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) ∘L
      (X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM)) u =
      -∑ j : Fin n,
        ((iterComm [realToComplex (X.comp j)] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
            LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (EuclideanSpace.single j (1 : ℝ))) ∘L
          SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) -
          SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) ∘L
          (iterComm [realToComplex (X.comp j)] (SchwartzMap.fourierMultiplierCLM ℂ m) ∘L
            LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (EuclideanSpace.single j (1 : ℝ)))) u := by
    rw [X.comm_actCLM_fourierMultiplierCLM hm]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply, sum_apply,
      map_sum, map_neg, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by abel
  rw [hsum, map_neg, norm_neg, map_sum, Finset.sum_mul, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hC j hm hM₁ hM₂ hbd₁ hbd₂ u)

/-- Double commutator bound `‖[[X^*, m(D)], M_h] u‖_{t - r} ≤ C (M₁ + M₂) ‖u‖_t`. -/
theorem exists_norm_doubleComm_adjCLM_smulLeftCLM_le (X : SchwartzVecField n)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ} {M₁ M₂ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      (∀ ξ, ‖iteratedFDeriv ℝ 2 m ξ‖ ≤ M₂ * (1 + ‖ξ‖ ^ 2) ^ ((r - 2) / 2)) →
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            (((X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) ∘L
                SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) -
              SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) ∘L
                (X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                  SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM)) u)‖ ≤
          C * (M₁ + M₂) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := X.exists_norm_doubleComm_actCLM_smulLeftCLM_le h r t
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_iterComm_fourierMultiplierCLM_le [h, realToComplex X.div] r t
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0,
    fun {m M₁ M₂} hm hM₁ hM₂ hbd₁ hbd₂ u ↦ ?_⟩
  have hsplit : ((X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) ∘L
      SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) -
      SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) ∘L
      (X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM)) u =
      -(((X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
        SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM) ∘L
          SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) -
        SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) ∘L
        (X.actCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
        SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.actCLM)) u) +
      iterComm [h, realToComplex X.div] (SchwartzMap.fourierMultiplierCLM ℂ m) u := by
    rw [X.comm_adjCLM_fourierMultiplierCLM hm, X.comm_actCLM_fourierMultiplierCLM hm]
    simp only [iterComm_cons, iterComm_nil, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      neg_apply, map_add, map_neg, map_sub]
    abel
  rw [hsplit, map_add, map_neg, add_mul, add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine add_le_add (hC₁ hm hM₁ hM₂ hbd₁ hbd₂ u) ?_
  have hmono := norm_toBesselPotentialSpaceCLM_mono (s₁ := t - r)
    (s₂ := t - (r - (([h, realToComplex X.div] : List _).length : ℕ))) (by simp; linarith)
    (iterComm [h, realToComplex X.div] (SchwartzMap.fourierMultiplierCLM ℂ m) u)
  have h2 := hmono.trans (hC₂ hm hM₂ (by simpa using hbd₂) u)
  refine h2.trans ?_
  gcongr
  exact le_add_of_nonneg_left hM₁

/-- Double commutator bound `‖[[X^*, m(D)], Y^*] u‖_{t - r} ≤ C (M₁ + M₂) ‖u‖_t`. -/
theorem exists_norm_doubleComm_adjCLM_adjCLM_le (X Y : SchwartzVecField n) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ} {M₁ M₂ : ℝ},
      m.HasTemperateGrowth → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ ξ, ‖iteratedFDeriv ℝ 1 m ξ‖ ≤ M₁ * (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2)) →
      (∀ ξ, ‖iteratedFDeriv ℝ 2 m ξ‖ ≤ M₂ * (1 + ‖ξ‖ ^ 2) ^ ((r - 2) / 2)) →
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
            (((X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) ∘L Y.adjCLM -
              Y.adjCLM ∘L (X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
                SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM)) u)‖ ≤
          C * (M₁ + M₂) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := X.exists_norm_doubleComm_adjCLM_actCLM_le Y r t
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    X.exists_norm_doubleComm_adjCLM_smulLeftCLM_le (realToComplex Y.div) r t
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0,
    fun {m M₁ M₂} hm hM₁ hM₂ hbd₁ hbd₂ u ↦ ?_⟩
  have hsplit : ((X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) ∘L Y.adjCLM -
      Y.adjCLM ∘L (X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
      SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM)) u =
      -(((X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
        SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) ∘L Y.actCLM -
        Y.actCLM ∘L (X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
        SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM)) u) -
      (((X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
        SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM) ∘L
          SchwartzMap.smulLeftCLM ℂ (realToComplex Y.div : _ → ℂ) -
        SchwartzMap.smulLeftCLM ℂ (realToComplex Y.div : _ → ℂ) ∘L
        (X.adjCLM ∘L SchwartzMap.fourierMultiplierCLM ℂ m -
        SchwartzMap.fourierMultiplierCLM ℂ m ∘L X.adjCLM)) u) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, adjCLM_apply, map_sub, map_neg]
    abel
  rw [hsplit, map_sub, map_neg, add_mul, add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add (hC₁ hm hM₁ hM₂ hbd₁ hbd₂ u) (hC₂ hm hM₁ hM₂ hbd₁ hbd₂ u)

end SchwartzVecField

end ProbabilityTheory
