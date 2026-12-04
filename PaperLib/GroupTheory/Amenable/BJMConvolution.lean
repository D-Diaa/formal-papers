module

public import PaperLib.GroupTheory.Amenable.UEB
public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import PaperLib.Topology.Algebra.Group.OmegaBounded
public import PaperLib.Topology.Algebra.RightTopologicalSemigroup
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.Compact

/-!
# Arens–Berglund–Junghenn–Milnes Convolution, Measure Embedding, and Topological Centres

This module develops the Arens–Berglund–Junghenn–Milnes (BJM) convolution product on
`StrongDual ℂ (ComplexUCB G)`, its restriction to the compact Hausdorff right topological monoids
`ComplexMean G` and `WeakDual.characterSpace ℂ (ComplexUCB G)`, the Borel probability measure
embedding `ComplexMean.ofMeasure`, Pachl's injectivity theorems, the Ferri–Neufang and Pachl
(extended to $\omega$-bounded groups) topological centre theorems, and the orbit-map
characterization of introverted subsets of `ComplexUCB G`.

## Main declarations

- `TauCeti.ComplexUCB.leftIntrovert`, `TauCeti.ComplexUCB.leftIntrovert_apply`,
  `TauCeti.ComplexUCB.opNorm_leftIntrovert_eq`, `TauCeti.ComplexUCB.leftIntrovert_leftTranslation`,
  `TauCeti.ComplexUCB.leftIntrovert_dualLeftAction`, `TauCeti.ComplexUCB.leftIntrovert_one`,
  `TauCeti.ComplexUCB.leftIntrovert_ofReal_nonneg`,
  `TauCeti.ComplexUCB.leftIntrovert_mul_of_character`,
  `TauCeti.ComplexUCB.leftIntrovert_star_of_character`, `TauCeti.ComplexMean.leftIntrovert`
- `TauCeti.ComplexUCB.bjmMul`, `TauCeti.ComplexUCB.bjmMul_apply`,
  `TauCeti.ComplexUCB.norm_bjmMul_le`, `TauCeti.ComplexUCB.leftIntrovert_bjmMul`,
  `TauCeti.ComplexUCB.bjmMul_assoc`, `TauCeti.ComplexUCB.bjmMul_dirac_one`,
  `TauCeti.ComplexUCB.dirac_one_bjmMul`, `TauCeti.ComplexUCB.dirac_bjmMul_eq_dualLeftAction`,
  `TauCeti.ComplexUCB.continuous_bjmMul_left_weakStar`
- `TauCeti.ComplexMean.instMonoid`, `TauCeti.ComplexMean.mul_apply`,
  `TauCeti.ComplexMean.one_apply`, `TauCeti.ComplexMean.toStrongDual_mul`,
  `TauCeti.ComplexMean.dirac_mul_eq_smul`, `TauCeti.ComplexMean.instIsRightTopologicalSemigroup`,
  `TauCeti.ComplexUCB.characterMul`, `TauCeti.ComplexUCB.instMonoidCharacterSpace`,
  `TauCeti.ComplexUCB.instIsRightTopologicalSemigroupCharacterSpace`,
  `TauCeti.ComplexUCB.characterToComplexMean_mul`, `TauCeti.ComplexUCB.characterToComplexMean_one`
- `TauCeti.ComplexMean.ofMeasure`, `TauCeti.ComplexMean.ofMeasure_apply`,
  `TauCeti.ComplexMean.ofMeasure_dirac`, `TauCeti.ComplexMean.ofMeasure_mconv`,
  `TauCeti.ComplexMean.innerRegular_mconv`,
  `TauCeti.ComplexMean.ofMeasure_injective_of_innerRegular`,
  `TauCeti.ComplexMean.ofMeasure_injective_of_firstCountable`
- `TauCeti.ComplexMean.ofMeasure_mem_topologicalCentre_of_innerRegular`,
  `TauCeti.ComplexMean.ofMeasure_mem_topologicalCentre_of_isOmegaBounded`,
  `TauCeti.ComplexMean.ofMeasure_mem_topologicalCentre_of_separableSpace`
- `TauCeti.ComplexUCB.orbitMap`, `TauCeti.ComplexUCB.continuous_orbitMap_pointwise`,
  `TauCeti.ComplexUCB.orbitMap_image_complexMean_eq_pointwiseClosure_convexHull`,
  `TauCeti.ComplexUCB.isRUEB_orbitMap_image_of_isBounded`,
  `TauCeti.ComplexUCB.IsRightTranslationClosed`, `TauCeti.ComplexUCB.IsIntroverted`,
  `TauCeti.ComplexUCB.IsIntroverted.isRightTranslationClosed`,
  `TauCeti.ComplexUCB.isIntroverted_of_isRightTranslationClosed`
- Concrete `[Nontrivial]` witnesses on `Multiplicative ℤ`, `Multiplicative ℝ`, and
  `Multiplicative (ZMod 2)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexOrder ENNReal NNReal Pointwise

namespace TauCeti

/-! ### Left introversion and Arens–BJM convolution -/

section BJMConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ComplexUCB

/-- Uniform continuity estimate for the left introversion function `g ↦ μ (L_{g⁻¹} f)`. -/
theorem leftIntrovert_eventually_norm_sub_lt (μ : StrongDual ℂ (ComplexUCB G))
    (f : ComplexUCB G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (1 : G), ∀ x : G,
      ‖μ (leftTranslation (u * x)⁻¹ f) - μ (leftTranslation x⁻¹ f)‖ < ε := by
  have hδ : 0 < ε / (‖μ‖ + 1) := div_pos hε (by positivity)
  have hinv : Tendsto (fun u : G ↦ u⁻¹) (𝓝 1) (𝓝 1) := by simpa using tendsto_inv (1 : G)
  have hL : ∀ᶠ u in 𝓝 (1 : G), ‖leftTranslation u⁻¹ f - f‖ < ε / (‖μ‖ + 1) :=
    (hinv.eventually
      ((isRUEB_iff_eventually_norm_leftTranslation_sub_lt.1 (isRUEB_singleton f)).2 _ hδ)).mono
      fun u hu ↦ hu f rfl
  filter_upwards [hL] with u hu x
  have hsplit : μ (leftTranslation (u * x)⁻¹ f) - μ (leftTranslation x⁻¹ f) =
      μ (leftTranslation x⁻¹ (leftTranslation u⁻¹ f - f)) := by
    have hmul : leftTranslation (u * x)⁻¹ f = leftTranslation x⁻¹ (leftTranslation u⁻¹ f) := by
      ext y; simp
    rw [hmul, map_sub, map_sub]
  rw [hsplit]
  calc ‖μ (leftTranslation x⁻¹ (leftTranslation u⁻¹ f - f))‖
      ≤ ‖μ‖ * ‖leftTranslation x⁻¹ (leftTranslation u⁻¹ f - f)‖ := μ.le_opNorm _
    _ = ‖μ‖ * ‖leftTranslation u⁻¹ f - f‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖μ‖ * (ε / (‖μ‖ + 1)) := mul_le_mul_of_nonneg_left hu.le (norm_nonneg μ)
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg μ]

/-- The **left introversion operator** `Φ_μ : ComplexUCB G →L[ℂ] ComplexUCB G` associated to a
continuous linear functional `μ : StrongDual ℂ (ComplexUCB G)`, given pointwise by
`(leftIntrovert μ f) g = μ (leftTranslation g⁻¹ f)` (i.e. `μ (f ∘ λ_g)`). -/
def leftIntrovert (μ : StrongDual ℂ (ComplexUCB G)) : ComplexUCB G →L[ℂ] ComplexUCB G :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨BoundedContinuousFunction.ofNormedAddCommGroup
            (fun g : G ↦ μ (leftTranslation g⁻¹ f))
            (continuous_of_forall_eventually_dist_mul_lt fun ε hε ↦ by
              simpa only [dist_eq_norm] using leftIntrovert_eventually_norm_sub_lt μ f hε)
            (‖μ‖ * ‖f‖)
            (fun g ↦ (μ.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])),
          mem_complexUCB_iff.2 fun _ hε ↦ leftIntrovert_eventually_norm_sub_lt μ f hε⟩
      map_add' := fun f₁ f₂ ↦ ext fun g ↦ by
        change μ (leftTranslation g⁻¹ (f₁ + f₂)) =
          μ (leftTranslation g⁻¹ f₁) + μ (leftTranslation g⁻¹ f₂)
        rw [map_add, map_add]
      map_smul' := fun c f ↦ ext fun g ↦ by
        change μ (leftTranslation g⁻¹ (c • f)) = c • μ (leftTranslation g⁻¹ f)
        rw [map_smul, map_smul] }
    ‖μ‖ fun f ↦ by
      rw [AddSubgroupClass.coe_norm]
      exact (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg μ) (norm_nonneg f))).2
        fun g ↦ (μ.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- Pointwise evaluation formula for `leftIntrovert μ f`. -/
@[simp, grind =]
theorem leftIntrovert_apply (μ : StrongDual ℂ (ComplexUCB G)) (f : ComplexUCB G) (g : G) :
    (leftIntrovert μ f : G →ᵇ ℂ) g = μ (leftTranslation g⁻¹ f) := rfl

/-- Exact operator-norm identity `‖leftIntrovert μ‖ = ‖μ‖`. -/
@[simp]
theorem opNorm_leftIntrovert_eq (μ : StrongDual ℂ (ComplexUCB G)) :
    ‖leftIntrovert μ‖ = ‖μ‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg μ) _) ?_
  refine μ.opNorm_le_bound (norm_nonneg _) fun f ↦ ?_
  have h1 : μ f = (leftIntrovert μ f : G →ᵇ ℂ) 1 := by simp
  rw [h1]
  exact ((leftIntrovert μ f : G →ᵇ ℂ).norm_coe_le_norm 1).trans ((leftIntrovert μ).le_opNorm f)

/-- `leftIntrovert μ` commutes with left translations: `Φ_μ (L_g f) = L_g (Φ_μ f)`. -/
theorem leftIntrovert_leftTranslation (μ : StrongDual ℂ (ComplexUCB G)) (g : G)
    (f : ComplexUCB G) :
    leftIntrovert μ (leftTranslation g f) = leftTranslation g (leftIntrovert μ f) :=
  ext fun x ↦ by
    simp only [leftIntrovert_apply, leftTranslation_apply]; congr 1; ext y; simp

/-- Dual equivariance of left introversion: `Φ_{g · μ} f = R_g (Φ_μ f)`. -/
theorem leftIntrovert_dualLeftAction (μ : StrongDual ℂ (ComplexUCB G)) (g : G)
    (f : ComplexUCB G) :
    leftIntrovert (dualLeftAction g μ) f = rightTranslation g (leftIntrovert μ f) :=
  ext fun x ↦ by
    simp only [leftIntrovert_apply, dualLeftAction_apply, rightTranslation_apply]
    congr 1; ext y; simp

/-- If `μ 1 = 1`, then `leftIntrovert μ 1 = 1`. -/
theorem leftIntrovert_one {μ : StrongDual ℂ (ComplexUCB G)} (hμ : μ 1 = 1) :
    leftIntrovert μ 1 = 1 :=
  ext fun g ↦ by rw [leftIntrovert_apply, leftTranslation_apply_one, hμ]; rfl

/-- If `μ` is positive on real nonnegative functions, then `leftIntrovert μ (ofReal f)` is real
and nonnegative at every point whenever `0 ≤ f`. -/
theorem leftIntrovert_ofReal_nonneg {μ : StrongDual ℂ (ComplexUCB G)}
    (hpos : ∀ h : UCB G, 0 ≤ h → 0 ≤ μ (ofReal h)) {f : UCB G} (hf : 0 ≤ f) (g : G) :
    0 ≤ (leftIntrovert μ (ofReal f) : G →ᵇ ℂ) g := by
  rw [leftIntrovert_apply, leftTranslation_ofReal]
  exact hpos _ ((map_zero (UCB.leftTranslation g⁻¹)).symm ▸
    (UCB.leftTranslation_le_leftTranslation_iff (g := g⁻¹)).2 hf)

/-- Left introversion by a multiplicative character preserves multiplication. -/
theorem leftIntrovert_mul_of_character (χ : WeakDual.characterSpace ℂ (ComplexUCB G))
    (f₁ f₂ : ComplexUCB G) :
    leftIntrovert (WeakDual.CharacterSpace.toCLM χ) (f₁ * f₂) =
      leftIntrovert (WeakDual.CharacterSpace.toCLM χ) f₁ *
        leftIntrovert (WeakDual.CharacterSpace.toCLM χ) f₂ :=
  ext fun g ↦ by
    rw [MulMemClass.coe_mul, mul_apply, leftIntrovert_apply, leftIntrovert_apply,
      leftIntrovert_apply, leftTranslation_mul]
    exact map_mul χ _ _

/-- Left introversion by a multiplicative character preserves the `⋆`-involution. -/
theorem leftIntrovert_star_of_character (χ : WeakDual.characterSpace ℂ (ComplexUCB G))
    (f : ComplexUCB G) :
    leftIntrovert (WeakDual.CharacterSpace.toCLM χ) (star f) =
      star (leftIntrovert (WeakDual.CharacterSpace.toCLM χ) f) :=
  ext fun g ↦ by
    rw [ComplexUCB.coe_star, BoundedContinuousFunction.star_apply, leftIntrovert_apply,
      leftIntrovert_apply, leftTranslation_star]
    exact map_star χ _

/-- Left introversion by a Dirac state `δ_g` is right translation `R_g`. -/
@[simp]
theorem leftIntrovert_dirac (g : G) (f : ComplexUCB G) :
    leftIntrovert (ComplexMean.dirac g).toStrongDual f = rightTranslation g f :=
  ext fun x ↦ by simp [-map_inv]

/-- Left introversion by the identity Dirac state `δ_1` is the identity operator. -/
@[simp]
theorem leftIntrovert_dirac_one :
    leftIntrovert (ComplexMean.dirac (1 : G)).toStrongDual = ContinuousLinearMap.id ℂ _ := by
  ext f x; simp

/-- **Arens–BJM convolution** on `StrongDual ℂ (ComplexUCB G)`: `(bjmMul μ ν) f = μ (Φ_ν f)`. -/
def bjmMul (μ ν : StrongDual ℂ (ComplexUCB G)) : StrongDual ℂ (ComplexUCB G) :=
  μ.comp (leftIntrovert ν)

/-- Definitional formula for `bjmMul`. -/
theorem bjmMul_def (μ ν : StrongDual ℂ (ComplexUCB G)) :
    bjmMul μ ν = μ.comp (leftIntrovert ν) := rfl

/-- Evaluation formula `(bjmMul μ ν) f = μ (leftIntrovert ν f)`. -/
@[simp, grind =]
theorem bjmMul_apply (μ ν : StrongDual ℂ (ComplexUCB G)) (f : ComplexUCB G) :
    bjmMul μ ν f = μ (leftIntrovert ν f) := rfl

/-- Submultiplicativity of Arens–BJM convolution: `‖bjmMul μ ν‖ ≤ ‖μ‖ * ‖ν‖`. -/
theorem norm_bjmMul_le (μ ν : StrongDual ℂ (ComplexUCB G)) :
    ‖bjmMul μ ν‖ ≤ ‖μ‖ * ‖ν‖ :=
  (μ.opNorm_comp_le (leftIntrovert ν)).trans_eq (by rw [opNorm_leftIntrovert_eq])

/-- Functoriality of left introversion: `Φ_{μν} = Φ_μ ∘ Φ_ν`. -/
theorem leftIntrovert_bjmMul (μ ν : StrongDual ℂ (ComplexUCB G)) :
    leftIntrovert (bjmMul μ ν) = (leftIntrovert μ).comp (leftIntrovert ν) := by
  ext f g
  simp only [leftIntrovert_apply, bjmMul_apply, ContinuousLinearMap.comp_apply,
    leftIntrovert_leftTranslation]

/-- Associativity of Arens–BJM convolution on `StrongDual ℂ (ComplexUCB G)`. -/
theorem bjmMul_assoc (μ ν ξ : StrongDual ℂ (ComplexUCB G)) :
    bjmMul (bjmMul μ ν) ξ = bjmMul μ (bjmMul ν ξ) := by
  ext f; simp only [bjmMul_apply, leftIntrovert_bjmMul, ContinuousLinearMap.comp_apply]

/-- Right identity law `bjmMul μ δ_1 = μ`. -/
@[simp]
theorem bjmMul_dirac_one (μ : StrongDual ℂ (ComplexUCB G)) :
    bjmMul μ (ComplexMean.dirac 1).toStrongDual = μ := by
  ext f; simp

/-- Left multiplication by a Dirac functional `δ_g` agrees with `dualLeftAction g`. -/
@[simp]
theorem dirac_bjmMul_eq_dualLeftAction (g : G) (μ : StrongDual ℂ (ComplexUCB G)) :
    bjmMul (ComplexMean.dirac g).toStrongDual μ = dualLeftAction g μ := by
  ext f; simp

/-- Left identity law `bjmMul δ_1 μ = μ`. -/
theorem dirac_one_bjmMul (μ : StrongDual ℂ (ComplexUCB G)) :
    bjmMul (ComplexMean.dirac 1).toStrongDual μ = μ := by
  rw [dirac_bjmMul_eq_dualLeftAction, map_one]; rfl

/-- Right multiplication `μ ↦ μ ν` is weak-$*$ continuous on `WeakDual ℂ (ComplexUCB G)`. -/
theorem continuous_bjmMul_left_weakStar (ν : StrongDual ℂ (ComplexUCB G)) :
    Continuous fun μ : WeakDual ℂ (ComplexUCB G) ↦
      StrongDual.toWeakDual (bjmMul (WeakDual.toStrongDual μ) ν) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    (WeakDual.eval_continuous (leftIntrovert ν f)).congr fun _ ↦ rfl

end ComplexUCB

namespace ComplexMean

/-- Left introversion operator `Φ_M : ComplexUCB G →L[ℂ] ComplexUCB G` of a complex mean `M`. -/
def leftIntrovert (M : ComplexMean G) : ComplexUCB G →L[ℂ] ComplexUCB G :=
  ComplexUCB.leftIntrovert M.toStrongDual

/-- Pointwise evaluation formula for `ComplexMean.leftIntrovert`. -/
@[simp, grind =]
theorem leftIntrovert_apply (M : ComplexMean G) (f : ComplexUCB G) (g : G) :
    (M.leftIntrovert f : G →ᵇ ℂ) g = M (ComplexUCB.leftTranslation g⁻¹ f) := by
  rw [leftIntrovert, ComplexUCB.leftIntrovert_apply, coe_toStrongDual]

/-- Real part of `M.leftIntrovert (ComplexUCB.ofReal f)` equals `M.leftIntrovert (ofReal f)`. -/
theorem leftIntrovert_ofReal_eq_ofReal (M : ComplexMean G) (f : UCB G) :
    M.leftIntrovert (ComplexUCB.ofReal f) =
      ComplexUCB.ofReal (ComplexUCB.re (M.leftIntrovert (ComplexUCB.ofReal f))) := by
  refine ComplexUCB.ext fun g ↦ ?_
  rw [ComplexUCB.ofReal_apply, ComplexUCB.re_apply, leftIntrovert_apply,
    ComplexUCB.leftTranslation_ofReal, M.apply_ofReal, Complex.ofReal_re]

/-- Nonnegativity of `ComplexUCB.re (M.leftIntrovert (ComplexUCB.ofReal f))` when `0 ≤ f`. -/
theorem re_leftIntrovert_ofReal_nonneg (M : ComplexMean G) {f : UCB G} (hf : 0 ≤ f) :
    0 ≤ ComplexUCB.re (M.leftIntrovert (ComplexUCB.ofReal f)) :=
  UCB.le_def.2 fun g ↦ by
    have h0 := ComplexUCB.leftIntrovert_ofReal_nonneg (μ := M.toStrongDual)
      (fun h hh ↦ by simpa using M.map_nonneg hh) hf g
    simpa only [ComplexUCB.re_apply, leftIntrovert, ZeroMemClass.coe_zero, FunLike.coe_zero,
      Pi.zero_apply] using (Complex.nonneg_iff.1 h0).1

/-- Arens–BJM convolution of two complex means `M, N : ComplexMean G`. -/
def mul (M N : ComplexMean G) : ComplexMean G where
  toLinearMap := M.toLinearMap.comp N.leftIntrovert.toLinearMap
  map_nonneg' f hf := by
    change 0 ≤ M (N.leftIntrovert (ComplexUCB.ofReal f))
    rw [N.leftIntrovert_ofReal_eq_ofReal f]
    exact M.map_nonneg (N.re_leftIntrovert_ofReal_nonneg hf)
  map_one' := by
    change M (N.leftIntrovert 1) = 1
    rw [show N.leftIntrovert 1 = 1 from ComplexUCB.leftIntrovert_one (by simp), M.map_one]

/-- Monoid structure on `ComplexMean G` given by Arens–BJM convolution with unit `dirac 1`. -/
instance instMonoid : Monoid (ComplexMean G) where
  mul := mul
  one := dirac 1
  mul_assoc M N P := ext fun f ↦ by
    change M (N.leftIntrovert (P.leftIntrovert f)) = M ((mul N P).leftIntrovert f)
    congr 1
    exact ComplexUCB.ext fun g ↦ by
      rw [leftIntrovert_apply, leftIntrovert_apply]
      change N (ComplexUCB.leftTranslation g⁻¹ (P.leftIntrovert f)) =
        N (P.leftIntrovert (ComplexUCB.leftTranslation g⁻¹ f))
      rw [leftIntrovert, ComplexUCB.leftIntrovert_leftTranslation]
  one_mul M := ext fun f ↦ by change (dirac 1) (M.leftIntrovert f) = M f; simp
  mul_one M := ext fun f ↦ by
    change M ((dirac 1).leftIntrovert f) = M f
    have h1 : (dirac 1).leftIntrovert f = f := ComplexUCB.ext fun g ↦ by
      rw [leftIntrovert_apply, dirac_apply, ComplexUCB.leftTranslation_apply]; simp
    rw [h1]

/-- Evaluation of a BJM product of complex means: `(M * N) f = M (N.leftIntrovert f)`. -/
@[simp, grind =]
theorem mul_apply (M N : ComplexMean G) (f : ComplexUCB G) :
    (M * N) f = M (N.leftIntrovert f) := rfl

/-- Evaluation of the identity complex mean `1 = dirac 1`. -/
@[simp, grind =]
theorem one_apply (f : ComplexUCB G) : (1 : ComplexMean G) f = (f : G →ᵇ ℂ) 1 := rfl

/-- The unit of `ComplexMean G` is `dirac 1`. -/
@[simp]
theorem one_eq_dirac_one : (1 : ComplexMean G) = dirac 1 := rfl

/-- Compatibility of `toStrongDual` with BJM multiplication. -/
@[simp]
theorem toStrongDual_mul (M N : ComplexMean G) :
    (M * N).toStrongDual = ComplexUCB.bjmMul M.toStrongDual N.toStrongDual :=
  ContinuousLinearMap.ext fun f ↦ by
    rw [coe_toStrongDual, mul_apply, ComplexUCB.bjmMul_apply, coe_toStrongDual, leftIntrovert]

/-- Left BJM multiplication by `dirac g` agrees with the dual translation action `g • M`. -/
@[simp]
theorem dirac_mul_eq_smul (g : G) (M : ComplexMean G) : dirac g * M = g • M :=
  ext fun f ↦ by rw [mul_apply, dirac_apply, leftIntrovert_apply, smul_apply]

/-- `dirac : G → ComplexMean G` is a monoid homomorphism (`dirac (g * h) = dirac g * dirac h`). -/
theorem dirac_mul_dirac (g h : G) : dirac g * dirac h = dirac (g * h) := by
  rw [dirac_mul_eq_smul, smul_dirac]

/-- Every Dirac state `dirac g` belongs to the topological centre of `ComplexMean G`. -/
theorem dirac_mem_topologicalCentre (g : G) : dirac g ∈ topologicalCentre (ComplexMean G) := by
  rw [mem_topologicalCentre_iff]
  simpa only [dirac_mul_eq_smul] using
    (continuous_const_smul g : Continuous (g • · : ComplexMean G → _))

/-- `ComplexMean G` is a right topological semigroup under the weak-$*$ topology. -/
instance instIsRightTopologicalSemigroup : IsRightTopologicalSemigroup (ComplexMean G) where
  continuous_mul_right N :=
    isEmbedding_toWeakDual.continuous_iff.2 <|
      ((ComplexUCB.continuous_bjmMul_left_weakStar N.toStrongDual).comp
        continuous_toWeakDual).congr fun M ↦
          DFunLike.ext _ _ fun f ↦ by simp [toWeakDual_apply, mul_apply, ComplexMean.leftIntrovert]

end ComplexMean

namespace ComplexUCB

/-- Arens–BJM convolution of two characters in `WeakDual.characterSpace ℂ (ComplexUCB G)`. -/
def characterMul (χ ψ : WeakDual.characterSpace ℂ (ComplexUCB G)) :
    WeakDual.characterSpace ℂ (ComplexUCB G) :=
  ⟨StrongDual.toWeakDual
      (bjmMul (WeakDual.CharacterSpace.toCLM χ) (WeakDual.CharacterSpace.toCLM ψ)), by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    refine ⟨?_, fun f₁ f₂ ↦ ?_⟩
    · change χ (leftIntrovert (WeakDual.CharacterSpace.toCLM ψ) 1) = 1
      rw [leftIntrovert_one (by exact map_one ψ), map_one]
    · change χ (leftIntrovert (WeakDual.CharacterSpace.toCLM ψ) (f₁ * f₂)) =
        χ (leftIntrovert (WeakDual.CharacterSpace.toCLM ψ) f₁) *
          χ (leftIntrovert (WeakDual.CharacterSpace.toCLM ψ) f₂)
      rw [leftIntrovert_mul_of_character, map_mul]⟩

/-- Monoid structure on the Samuel compactification `WeakDual.characterSpace ℂ (ComplexUCB G)`. -/
instance instMonoidCharacterSpace : Monoid (WeakDual.characterSpace ℂ (ComplexUCB G)) where
  mul := characterMul
  one := diracCharacter 1
  mul_assoc χ ψ ξ := WeakDual.CharacterSpace.ext fun f ↦ by
    change bjmMul (bjmMul (WeakDual.CharacterSpace.toCLM χ) (WeakDual.CharacterSpace.toCLM ψ))
        (WeakDual.CharacterSpace.toCLM ξ) f =
      bjmMul (WeakDual.CharacterSpace.toCLM χ)
        (bjmMul (WeakDual.CharacterSpace.toCLM ψ) (WeakDual.CharacterSpace.toCLM ξ)) f
    rw [bjmMul_assoc]
  one_mul χ := WeakDual.CharacterSpace.ext fun f ↦ by
    change bjmMul (ComplexMean.dirac 1).toStrongDual (WeakDual.CharacterSpace.toCLM χ) f = χ f
    rw [dirac_one_bjmMul]; rfl
  mul_one χ := WeakDual.CharacterSpace.ext fun f ↦ by
    change bjmMul (WeakDual.CharacterSpace.toCLM χ) (ComplexMean.dirac 1).toStrongDual f = χ f
    rw [bjmMul_dirac_one]; rfl

/-- Evaluation of a BJM product of characters. -/
@[simp, grind =]
theorem characterSpace_mul_apply (χ ψ : WeakDual.characterSpace ℂ (ComplexUCB G))
    (f : ComplexUCB G) :
    (χ * ψ) f = χ (leftIntrovert (WeakDual.CharacterSpace.toCLM ψ) f) := rfl

/-- The identity of `WeakDual.characterSpace ℂ (ComplexUCB G)` is `diracCharacter 1`. -/
@[simp]
theorem characterSpace_one_eq :
    (1 : WeakDual.characterSpace ℂ (ComplexUCB G)) = diracCharacter 1 := rfl

/-- `characterToComplexMean` preserves BJM multiplication. -/
@[simp]
theorem characterToComplexMean_mul (χ ψ : WeakDual.characterSpace ℂ (ComplexUCB G)) :
    characterToComplexMean (χ * ψ) = characterToComplexMean χ * characterToComplexMean ψ :=
  ComplexMean.ext fun f ↦ by
    rw [characterToComplexMean_apply, characterSpace_mul_apply, ComplexMean.mul_apply,
      characterToComplexMean_apply]
    congr 1
    exact ext fun g ↦ by
      rw [leftIntrovert_apply, ComplexMean.leftIntrovert_apply, characterToComplexMean_apply]
      rfl

/-- `characterToComplexMean` preserves the unit `1`. -/
theorem characterToComplexMean_one :
    characterToComplexMean (1 : WeakDual.characterSpace ℂ (ComplexUCB G)) = 1 :=
  ComplexMean.ext fun f ↦ by
    rw [characterToComplexMean_apply, characterSpace_one_eq, diracCharacter_apply,
      ComplexMean.one_apply]

/-- The Samuel compactification `WeakDual.characterSpace ℂ (ComplexUCB G)` is a right topological
semigroup in the weak-$*$ topology. -/
instance instIsRightTopologicalSemigroupCharacterSpace :
    IsRightTopologicalSemigroup (WeakDual.characterSpace ℂ (ComplexUCB G)) where
  continuous_mul_right ψ :=
    isClosedEmbedding_characterToComplexMean.isEmbedding.continuous_iff.2 <|
      ((IsRightTopologicalSemigroup.continuous_mul_right
        (characterToComplexMean ψ)).comp continuous_characterToComplexMean).congr fun χ ↦
          (characterToComplexMean_mul χ ψ).symm

end ComplexUCB

end BJMConvolution

/-! ### Borel probability measure embedding $I_G$, convolution, and Pachl injectivity -/

section MeasureEmbedding

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ComplexMean

private theorem integrable_ucb [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] (f : UCB G) : Integrable (fun x : G ↦ (f : G →ᵇ ℝ) x) μ :=
  Integrable.of_bound (f : G →ᵇ ℝ).continuous.aestronglyMeasurable ‖f‖
    (ae_of_all μ fun x ↦ (f : G →ᵇ ℝ).norm_coe_le_norm x)

/-- **State embedding $I_G$ of a Borel probability measure**: maps a probability measure `μ`
on `G` (under `[OpensMeasurableSpace G]`) to the state `f ↦ ∫ x, f x ∂μ` in `ComplexMean G`. -/
def ofMeasure [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] : ComplexMean G where
  toFun f := ∫ x, (f : G →ᵇ ℂ) x ∂μ
  map_add' f₁ f₂ := integral_add
    (Integrable.of_bound (f₁ : G →ᵇ ℂ).continuous.aestronglyMeasurable ‖f₁‖
      (ae_of_all μ fun x ↦ (f₁ : G →ᵇ ℂ).norm_coe_le_norm x))
    (Integrable.of_bound (f₂ : G →ᵇ ℂ).continuous.aestronglyMeasurable ‖f₂‖
      (ae_of_all μ fun x ↦ (f₂ : G →ᵇ ℂ).norm_coe_le_norm x))
  map_smul' c f := by
    change ∫ x, c * (f : G →ᵇ ℂ) x ∂μ = c * ∫ x, (f : G →ᵇ ℂ) x ∂μ
    exact integral_const_mul c _
  map_nonneg' f hf := by
    have hfun : (fun x : G ↦ (ComplexUCB.ofReal f : G →ᵇ ℂ) x) =
        fun x : G ↦ Complex.ofRealLI ((f : G →ᵇ ℝ) x) := funext fun x ↦ ComplexUCB.ofReal_apply f x
    change 0 ≤ ∫ x, (ComplexUCB.ofReal f : G →ᵇ ℂ) x ∂μ
    rw [hfun, Complex.ofRealLI.integral_comp_comm (φ := fun x : G ↦ (f : G →ᵇ ℝ) x)]
    exact Complex.zero_le_real.2 (integral_nonneg fun x ↦ UCB.le_def.1 hf x)
  map_one' := by change ∫ _ : G, (1 : ℂ) ∂μ = 1; simp

/-- Definitional expansion of `ofMeasure`. -/
theorem ofMeasure_def [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] :
    (ofMeasure μ : ComplexUCB G → ℂ) = fun f : ComplexUCB G ↦ ∫ x, (f : G →ᵇ ℂ) x ∂μ := rfl

/-- Evaluation formula `ofMeasure μ f = ∫ x, f x ∂μ`. -/
@[simp, grind =]
theorem ofMeasure_apply [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (f : ComplexUCB G) :
    ofMeasure μ f = ∫ x, (f : G →ᵇ ℂ) x ∂μ := rfl

/-- Evaluation of `ofMeasure μ` on a real-valued function `ComplexUCB.ofReal f`. -/
theorem ofMeasure_ofReal [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (f : UCB G) :
    ofMeasure μ (ComplexUCB.ofReal f) = ((∫ x, (f : G →ᵇ ℝ) x ∂μ : ℝ) : ℂ) := by
  have hfun : (fun x : G ↦ (ComplexUCB.ofReal f : G →ᵇ ℂ) x) =
      fun x : G ↦ Complex.ofRealLI ((f : G →ᵇ ℝ) x) := funext fun x ↦ ComplexUCB.ofReal_apply f x
  rw [ofMeasure_apply, hfun, Complex.ofRealLI.integral_comp_comm (φ := fun x : G ↦ (f : G →ᵇ ℝ) x)]
  rfl

/-- `ofMeasure` sends the Dirac measure `Measure.dirac g` to the Dirac state `dirac g`. -/
@[simp]
theorem ofMeasure_dirac [MeasurableSpace G] [OpensMeasurableSpace G] (g : G) :
    ofMeasure (Measure.dirac g) = dirac g :=
  ext fun f ↦ integral_dirac' (fun x ↦ (f : G →ᵇ ℂ) x) g
    (f : G →ᵇ ℂ).continuous.stronglyMeasurable

/-- `ofMeasure` is a semigroup homomorphism from measure convolution `∗ₘ` to BJM multiplication. -/
theorem ofMeasure_mconv [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ofMeasure (μ ∗ₘ ν) = ofMeasure μ * ofMeasure ν := by
  refine ext fun f ↦ ?_
  rw [ofMeasure_apply, Measure.mconv,
    integral_map measurable_mul.aemeasurable (f : G →ᵇ ℂ).continuous.aestronglyMeasurable]
  have hint : Integrable (fun p : G × G ↦ (f : G →ᵇ ℂ) (p.1 * p.2)) (μ.prod ν) :=
    Integrable.of_bound
      ((f : G →ᵇ ℂ).continuous.measurable.comp measurable_mul).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun p ↦ (f : G →ᵇ ℂ).norm_coe_le_norm (p.1 * p.2))
  rw [integral_prod _ hint, mul_apply, ofMeasure_apply]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  rw [leftIntrovert_apply, ofMeasure_apply]
  refine integral_congr_ae (ae_of_all ν fun y ↦ ?_)
  simp [-map_inv]

private theorem innerRegular_prod_of_isFiniteMeasure {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space α] [T2Space β] [MeasurableSpace α] [MeasurableSpace β]
    [OpensMeasurableSpace α] [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [Measure.InnerRegular μ] [Measure.InnerRegular ν] :
    Measure.InnerRegular (μ.prod ν) := by
  let P (E : Set (α × β)) : Prop :=
    ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K, K ⊆ E ∧ IsCompact K ∧ (μ.prod ν) (E \ K) < ε
  have hP_rect : ∀ (s : Set α) (t : Set β), MeasurableSet s → MeasurableSet t →
      P (s ×ˢ t) := fun s t hs ht ε hε ↦ by
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    have hμ1 : μ s + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ne_top μ s, ENNReal.one_ne_top⟩
    have hν1 : ν t + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ne_top ν t, ENNReal.one_ne_top⟩
    obtain ⟨K₁, hK₁s, hK₁c, hK₁lt⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top μ s)
      (ENNReal.div_ne_zero.2 ⟨hε2, hν1⟩)
    obtain ⟨K₂, hK₂t, hK₂c, hK₂lt⟩ := ht.exists_isCompact_sdiff_lt (measure_ne_top ν t)
      (ENNReal.div_ne_zero.2 ⟨hε2, hμ1⟩)
    refine ⟨K₁ ×ˢ K₂, Set.prod_mono hK₁s hK₂t, hK₁c.prod hK₂c, ?_⟩
    rw [Set.prod_sdiff_prod]
    refine (measure_union_le _ _).trans_lt ?_
    rw [Measure.prod_prod, Measure.prod_prod, ← ENNReal.add_halves ε]
    refine ENNReal.add_lt_add ?_ ?_
    · calc μ s * ν (t \ K₂) ≤ (μ s + 1) * ν (t \ K₂) := by gcongr; exact le_self_add
        _ < (μ s + 1) * (ε / 2 / (μ s + 1)) := ENNReal.mul_lt_mul_right (by simp) hμ1 hK₂lt
        _ = ε / 2 := ENNReal.mul_div_cancel (by simp) hμ1
    · calc μ (s \ K₁) * ν t ≤ μ (s \ K₁) * (ν t + 1) := by gcongr; exact le_self_add
        _ < (ε / 2 / (ν t + 1)) * (ν t + 1) := ENNReal.mul_lt_mul_left (by simp) hν1 hK₁lt
        _ = ε / 2 := ENNReal.div_mul_cancel (by simp) hν1
  have hP_union : ∀ E₁ E₂, P E₁ → P E₂ → P (E₁ ∪ E₂) := fun E₁ E₂ h₁ h₂ ε hε ↦ by
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    obtain ⟨K₁, hK₁E, hK₁c, hK₁lt⟩ := h₁ _ hε2
    obtain ⟨K₂, hK₂E, hK₂c, hK₂lt⟩ := h₂ _ hε2
    refine ⟨K₁ ∪ K₂, union_subset_union hK₁E hK₂E, hK₁c.union hK₂c, ?_⟩
    have hsub : (E₁ ∪ E₂) \ (K₁ ∪ K₂) ⊆ (E₁ \ K₁) ∪ (E₂ \ K₂) := fun x ⟨hx, hnx⟩ ↦
      hx.elim (fun h ↦ Or.inl ⟨h, fun h' ↦ hnx (Or.inl h')⟩)
        (fun h ↦ Or.inr ⟨h, fun h' ↦ hnx (Or.inr h')⟩)
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt
      ((ENNReal.add_lt_add hK₁lt hK₂lt).trans_eq (ENNReal.add_halves ε))
  have hP_iUnion : ∀ f : ℕ → Set (α × β), (∀ i, MeasurableSet (f i)) → (∀ i, P (f i)) →
      P (⋃ i, f i) := fun f hfm hf ε hε ↦ by
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    have htend : Tendsto (fun N : ℕ ↦ (μ.prod ν) (⋃ i < N, f i)) atTop
        (𝓝 ((μ.prod ν) (⋃ i, f i))) := by
      have hunion : (⋃ N : ℕ, ⋃ i < N, f i) = ⋃ i, f i := by
        ext x; simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨_, i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop fun m n hmn ↦
        iUnion₂_mono' fun i hi ↦ ⟨i, lt_of_lt_of_le hi hmn, Set.Subset.rfl⟩
    have hfin : (μ.prod ν) (⋃ i, f i) ≠ ∞ := measure_ne_top _ _
    have hlt : ∃ N : ℕ, (μ.prod ν) ((⋃ i, f i) \ ⋃ i < N, f i) < ε / 2 := by
      rcases eq_or_ne ((μ.prod ν) (⋃ i, f i)) 0 with hz | hnz
      · exact ⟨0, lt_of_le_of_lt (le_trans (measure_mono Set.sdiff_subset) hz.le)
          (pos_iff_ne_zero.2 hε2)⟩
      · obtain ⟨N, hN⟩ :=
          ((tendsto_order.1 htend).1 _ (ENNReal.sub_lt_self hfin hnz hε2)).exists
        have hmN : MeasurableSet (⋃ i < N, f i) :=
          MeasurableSet.biUnion (to_countable _) fun i _ ↦ hfm i
        exact ⟨N, measure_sdiff_lt_of_lt_add hmN.nullMeasurableSet
          (iUnion₂_subset fun i _ ↦ subset_iUnion f i) (measure_ne_top _ _)
          (ENNReal.lt_add_of_sub_lt_right (Or.inl hfin) hN)⟩
    obtain ⟨N, hN⟩ := hlt
    have hfin_P : ∀ n : ℕ, P (⋃ i < n, f i) := fun n ↦ by
      induction n with
      | zero =>
        intro δ hδ
        exact ⟨∅, empty_subset _, isCompact_empty, by simp [pos_iff_ne_zero.2 hδ]⟩
      | succ k ih =>
        have hstep : (⋃ i < k + 1, f i) = (⋃ i < k, f i) ∪ f k := by
          ext x
          simp only [mem_iUnion, Set.mem_union, exists_prop, Nat.lt_succ_iff, le_iff_lt_or_eq]
          exact ⟨fun ⟨i, hi, hx⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hx⟩) (fun h ↦ Or.inr (h ▸ hx)),
            fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inl hi, hx⟩) (fun hx ↦ ⟨k, Or.inr rfl, hx⟩)⟩
        rw [hstep]; exact hP_union _ _ ih (hf k)
    obtain ⟨K, hKsub, hKc, hKlt⟩ := hfin_P N _ hε2
    refine ⟨K, hKsub.trans (iUnion₂_subset fun i _ ↦ subset_iUnion f i), hKc, ?_⟩
    have hsplit : (⋃ i, f i) \ K ⊆ ((⋃ i, f i) \ ⋃ i < N, f i) ∪ ((⋃ i < N, f i) \ K) := by
      intro x ⟨hx, hnx⟩
      by_cases hmem : x ∈ ⋃ i < N, f i
      · exact Or.inr ⟨hmem, hnx⟩
      · exact Or.inl ⟨hx, hmem⟩
    exact ((measure_mono hsplit).trans (measure_union_le _ _)).trans_lt
      ((ENNReal.add_lt_add hN hKlt).trans_eq (ENNReal.add_halves ε))
  have hP_iInter : ∀ f : ℕ → Set (α × β), (∀ i, P (f i)) → P (⋂ i, f i) := fun f hf ε hε ↦ by
    obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
    choose K hKsub hKc hKlt using fun i : ℕ ↦ hf i (δ i) (hδpos i).ne'
    refine ⟨⋂ i, K i, iInter_mono hKsub,
      (hKc 0).of_isClosed_subset (isClosed_iInter fun i ↦ (hKc i).isClosed) (iInter_subset K 0),
      ?_⟩
    have hsub : (⋂ i, f i) \ (⋂ i, K i) ⊆ ⋃ i, (f i \ K i) := by
      intro x ⟨hx, hnx⟩
      rw [mem_iInter] at hx hnx; push Not at hnx
      obtain ⟨i, hi⟩ := hnx; exact mem_iUnion.2 ⟨i, hx i, hi⟩
    exact ((measure_mono hsub).trans (measure_iUnion_le _)).trans_lt
      ((tsum_le_tsum (fun i ↦ (hKlt i).le)).trans_lt hδsum)
  have hboth : ∀ E : Set (α × β), MeasurableSet E → P E ∧ P Eᶜ := fun E hE ↦ by
    induction E, hE using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
    | empty =>
      refine ⟨fun ε hε ↦ ⟨∅, Set.Subset.rfl, isCompact_empty, by simp [pos_iff_ne_zero.2 hε]⟩, ?_⟩
      rw [Set.compl_empty, ← Set.univ_prod_univ]
      exact hP_rect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    | basic E hE =>
      rcases hE with ⟨s, hs, t, ht, rfl⟩
      refine ⟨hP_rect s t hs ht, ?_⟩
      have hcompl : (s ×ˢ t)ᶜ = (sᶜ ×ˢ Set.univ) ∪ (s ×ˢ tᶜ) := by
        ext ⟨a, b⟩
        simp only [mem_compl_iff, mem_prod, Set.mem_union, Set.mem_univ, and_true]; tauto
      rw [hcompl]
      exact hP_union _ _ (hP_rect sᶜ Set.univ hs.compl MeasurableSet.univ)
        (hP_rect s tᶜ hs ht.compl)
    | compl E _ ih => exact ⟨ih.2, by simpa only [compl_compl] using ih.1⟩
    | iUnion f _ hfm ih =>
      refine ⟨hP_iUnion f hfm fun i ↦ (ih i).1, ?_⟩
      rw [compl_iUnion]; exact hP_iInter (fun i ↦ (f i)ᶜ) fun i ↦ (ih i).2
  refine ⟨fun E hE r hr ↦ ?_⟩
  obtain ⟨K, hKE, hKc, hKlt⟩ := (hboth E hE).1 _ (tsub_pos_of_lt hr).ne'
  refine ⟨K, hKE, hKc, ?_⟩
  by_contra hle; push Not at hle
  have hdiff : (μ.prod ν) E - r ≤ (μ.prod ν) (E \ K) := by
    have hcov : E ⊆ (E \ K) ∪ K := fun x hx ↦ (em (x ∈ K)).elim Or.inr fun h ↦ Or.inl ⟨hx, h⟩
    exact tsub_le_iff_right.2 (((measure_mono hcov).trans (measure_union_le _ _)).trans
      (add_le_add_right hle _))
  exact not_le_of_gt hKlt hdiff

/-- Inner regularity with respect to compact sets is preserved under multiplicative convolution
`μ ∗ₘ ν` on a Hausdorff topological group. -/
theorem innerRegular_mconv [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Measure.InnerRegular μ] [Measure.InnerRegular ν] :
    Measure.InnerRegular (μ ∗ₘ ν) := by
  have _ : Measure.InnerRegular (μ.prod ν) := innerRegular_prod_of_isFiniteMeasure μ ν
  refine ⟨Measure.InnerRegularWRT.map Measure.InnerRegular.innerRegular
    measurable_mul.aemeasurable (fun _ hs ↦ measurable_mul hs)
    (fun _ hK ↦ hK.image continuous_mul) (fun _ hs ↦ hs)⟩

private theorem exists_symm_antitone_nhds_one_cube_within {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ V : ℕ → Set G, (∀ n, V n ∈ 𝓝 (1 : G)) ∧ Antitone V ∧ V 0 ⊆ W ∧
      (∀ n, (V n)⁻¹ = V n) ∧ ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n := by
  have hstep : ∀ U : Set G, U ∈ 𝓝 (1 : G) →
      ∃ V : Set G, V ∈ 𝓝 (1 : G) ∧ V⁻¹ = V ∧ V * V * V ⊆ U := fun U hU ↦ by
    obtain ⟨A, hAo, h1A, hAA⟩ := exists_open_nhds_one_mul_subset hU
    obtain ⟨B, hBo, h1B, hBB⟩ := exists_open_nhds_one_mul_subset (hAo.mem_nhds h1A)
    let V : Set G := (B ∩ B⁻¹) ∩ (A ∩ A⁻¹)
    refine ⟨V, inter_mem (inter_mem (hBo.mem_nhds h1B) (inv_mem_nhds_one G (hBo.mem_nhds h1B)))
        (inter_mem (hAo.mem_nhds h1A) (inv_mem_nhds_one G (hAo.mem_nhds h1A))), ?_, ?_⟩
    · ext x; simp only [V, Set.mem_inv, mem_inter_iff, inv_inv]; tauto
    · have hVB : V ⊆ B := fun _ h ↦ h.1.1
      have hVA : V ⊆ A := fun _ h ↦ h.2.1
      exact (Set.mul_subset_mul (Set.mul_subset_mul hVB hVB) hVA).trans
        ((Set.mul_subset_mul hBB Set.Subset.rfl).trans hAA)
  let V0 : Set G := W ∩ W⁻¹
  have hV0_mem : V0 ∈ 𝓝 (1 : G) := inter_mem hW (inv_mem_nhds_one G hW)
  have hV0_symm : V0⁻¹ = V0 := by ext x; simp only [V0, Set.mem_inv, mem_inter_iff, inv_inv]; tauto
  let next : {S : Set G // S ∈ 𝓝 (1 : G) ∧ S⁻¹ = S} → {S : Set G // S ∈ 𝓝 (1 : G) ∧ S⁻¹ = S} :=
    fun p ↦ ⟨(hstep p.1 p.2.1).choose, (hstep p.1 p.2.1).choose_spec.1,
      (hstep p.1 p.2.1).choose_spec.2.1⟩
  let seq : ℕ → {S : Set G // S ∈ 𝓝 (1 : G) ∧ S⁻¹ = S} := Nat.rec ⟨V0, hV0_mem, hV0_symm⟩
    fun _ prev ↦ next prev
  have hcube : ∀ n, (seq (n + 1)).1 * (seq (n + 1)).1 * (seq (n + 1)).1 ⊆ (seq n).1 :=
    fun n ↦ (hstep (seq n).1 (seq n).2.1).choose_spec.2.2
  have h1 : ∀ n, (1 : G) ∈ (seq n).1 := fun n ↦ mem_of_mem_nhds (seq n).2.1
  have hstep_sub : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 := fun n x hx ↦ by
    have : x * 1 * 1 ∈ (seq (n + 1)).1 * (seq (n + 1)).1 * (seq (n + 1)).1 :=
      Set.mul_mem_mul (Set.mul_mem_mul hx (h1 (n + 1))) (h1 (n + 1))
    simpa only [mul_one] using hcube n this
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1, antitone_nat_of_succ_le hstep_sub,
    Set.inter_subset_left, fun n ↦ (seq n).2.2, hcube⟩

private theorem abs_infDist_sub_infDist_le {X : Type*} [PseudoMetricSpace X] (x y : X)
    (s : Set X) : |Metric.infDist x s - Metric.infDist y s| ≤ dist x y :=
  abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 Metric.infDist_le_infDist_add_dist,
    sub_le_iff_le_add'.2 (dist_comm x y ▸ Metric.infDist_le_infDist_add_dist)⟩

private theorem abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

private theorem exists_ucb_urysohn_of_isCompact_subset_isOpen {K U : Set G} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : UCB G, (∀ x, 0 ≤ (f : G →ᵇ ℝ) x) ∧ (∀ x, (f : G →ᵇ ℝ) x ≤ 1) ∧
      (∀ x ∈ K, (f : G →ᵇ ℝ) x = 1) ∧ (∀ x, x ∉ U → (f : G →ᵇ ℝ) x = 0) := by
  by_cases hKne : K.Nonempty
  · have hW : ∃ W ∈ 𝓝 (1 : G), W * K ⊆ U := by
      have hopen : ∀ k ∈ K, ∃ Wk ∈ 𝓝 (1 : G), ∃ Vk ∈ 𝓝 k, Wk * Vk ⊆ U := fun k hk ↦ by
        have hpre : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 (1, k) :=
          continuous_mul.continuousAt.preimage_mem_nhds
            (by simpa only [one_mul] using hU.mem_nhds (hKU hk))
        rcases mem_nhds_prod_iff.1 hpre with ⟨Wk, hWk, Vk, hVk, hsub⟩
        exact ⟨Wk, hWk, Vk, hVk, by rintro _ ⟨w, hw, v, hv, rfl⟩; exact hsub (mk_mem_prod hw hv)⟩
      choose Wk hWk Vk hVk hsub using hopen
      obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun k hk ↦ Vk k hk) (fun k hk ↦ hVk k hk)
      refine ⟨⋂ k ∈ s, Wk k.1 k.2, (biInter_mem s.finite_toSet).2 fun k _ ↦ hWk k.1 k.2, ?_⟩
      rintro _ ⟨w, hw, x, hxK, rfl⟩
      rcases mem_iUnion₂.1 (hs hxK) with ⟨k, hks, hxk⟩
      exact hsub k.1 k.2 (Set.mul_mem_mul (mem_iInter₂.1 hw k hks) hxk)
    obtain ⟨W, hW, hWKU⟩ := hW
    obtain ⟨V, hVmem, hVanti, hV0W, hVsymm, hVcube⟩ :=
      exists_symm_antitone_nhds_one_cube_within hW
    let d := TopologicalGroup.birkhoffKakutaniPreNNDist V
    have hd_self : ∀ x, d x x = 0 :=
      TopologicalGroup.birkhoffKakutaniPreNNDist_self fun n ↦ mem_of_mem_nhds (hVmem n)
    have hd_comm : ∀ x y, d x y = d y x := TopologicalGroup.birkhoffKakutaniPreNNDist_comm hVsymm
    let I : PseudoMetricSpace G := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
    have hdist_le : ∀ x y, @dist G I.toDist x y ≤ d x y :=
      PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm
    have hd_le : ∀ x y, (d x y : ℝ) ≤ 2 * @dist G I.toDist x y :=
      PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm
        (TopologicalGroup.birkhoffKakutaniPreNNDist_four_point_le hVanti hVcube)
    let φ : G → ℝ := fun x ↦ max 0 (1 - 2 * @Metric.infDist G I x K)
    have hφ_nonneg : ∀ x, 0 ≤ φ x := fun _ ↦ le_max_left _ _
    have hφ_le_one : ∀ x, φ x ≤ 1 := fun x ↦
      max_le zero_le_one (sub_le_self 1 (mul_nonneg zero_le_two (@Metric.infDist_nonneg G I K x)))
    have hφ_lip : ∀ x y : G, |φ x - φ y| ≤ 2 * @dist G I.toDist x y := fun x y ↦ by
      have h1 := abs_max_zero_sub_max_zero_le (1 - 2 * @Metric.infDist G I x K)
        (1 - 2 * @Metric.infDist G I y K)
      have h2 : |(1 - 2 * @Metric.infDist G I x K) - (1 - 2 * @Metric.infDist G I y K)| =
          2 * |@Metric.infDist G I x K - @Metric.infDist G I y K| := by
        rw [show (1 - 2 * @Metric.infDist G I x K) - (1 - 2 * @Metric.infDist G I y K) =
          -(2 * (@Metric.infDist G I x K - @Metric.infDist G I y K)) by ring, abs_neg, abs_mul,
          abs_of_nonneg zero_le_two]
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left
        (@abs_infDist_sub_infDist_le G I x y K) zero_le_two))
    have hφ_uc : ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ x : G, |φ (u * x) - φ x| < ε := fun ε hε ↦ by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
      filter_upwards [hVmem n] with u hu x
      have hdu : (d (u * x) x : ℝ) < (1 / 2 : ℝ) ^ n := by
        have hmul : x * (u * x)⁻¹ = u⁻¹ := by simp [mul_inv_rev]
        have hu' : x * (u * x)⁻¹ ∈ V n := by
          rw [hmul, ← hVsymm n]; exact Set.mem_inv.2 (by simpa)
        have hlt : d (u * x) x < (1 / 2 : ℝ≥0) ^ n := by
          classical
          dsimp only [d]; rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]
          split_ifs with h
          · have hfind : n < Nat.find h := by
              by_contra hle; push Not at hle; exact Nat.find_spec h (hVanti hle hu')
            exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hfind
          · exact pow_pos (by norm_num) n
        exact_mod_cast hlt
      calc |φ (u * x) - φ x| ≤ 2 * @dist G I.toDist (u * x) x := hφ_lip (u * x) x
        _ ≤ 2 * (d (u * x) x : ℝ) := mul_le_mul_of_nonneg_left (hdist_le _ _) zero_le_two
        _ < 2 * (1 / 2 : ℝ) ^ n := mul_lt_mul_of_pos_left hdu zero_lt_two
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hn zero_lt_two
        _ = ε := by ring
    let fbcf : G →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ
      (continuous_of_forall_eventually_dist_mul_lt fun ε hε ↦ by
        simpa only [Real.dist_eq] using hφ_uc ε hε)
      1 (fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg x)]; exact hφ_le_one x)
    refine ⟨⟨fbcf, mem_ucb_iff.2 hφ_uc⟩, hφ_nonneg, hφ_le_one, fun x hxK ↦ ?_, fun x hxU ↦ ?_⟩
    · change max 0 (1 - 2 * @Metric.infDist G I x K) = 1
      rw [@Metric.infDist_zero_of_mem G I K x hxK]; norm_num
    · change max 0 (1 - 2 * @Metric.infDist G I x K) = 0
      have hinf : (1 / 2 : ℝ) ≤ @Metric.infDist G I x K := by
        refine (@Metric.le_infDist G I K x (1 / 2) hKne).2 fun k hkK ↦ ?_
        have hnotV0 : x * k⁻¹ ∉ V 0 := fun hmem ↦ hxU <| by
          have : (x * k⁻¹) * k ∈ U := hWKU (Set.mul_mem_mul (hV0W hmem) hkK)
          simpa using this
        have hd1 : (1 : ℝ≥0) ≤ d k x := by
          classical
          dsimp only [d]; rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]
          have hex : ∃ n, x * k⁻¹ ∉ V n := ⟨0, hnotV0⟩
          rw [dite_eq_left hex]
          have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hnotV0)
          simp [h0]
        have hcast : (1 : ℝ) ≤ (d k x : ℝ) := by exact_mod_cast hd1
        have h2 := hd_le k x; rw [@dist_comm G I] at h2; linarith
      exact max_eq_left (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty.1 hKne]
    exact ⟨0, fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ h ↦ False.elim h, fun _ _ ↦ rfl⟩

/-- **Pachl injectivity for inner-regular Borel probability measures**: on any Hausdorff topological
group `G`, the state embedding `ofMeasure` is injective on inner-regular Borel probability
measures. -/
theorem ofMeasure_injective_of_innerRegular [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {μ ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.InnerRegular μ] [Measure.InnerRegular ν]
    (h : ofMeasure μ = ofMeasure ν) : μ = ν := by
  have hle : ∀ (ρ τ : Measure G) [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
      [Measure.InnerRegular ρ] [Measure.InnerRegular τ],
      ofMeasure ρ = ofMeasure τ → ρ ≤ τ := by
    intro ρ τ _ _ _ _ heq
    have hK_le : ∀ K : Set G, IsCompact K → ρ K ≤ τ K := fun K hK ↦ by
      rw [hK.measure_eq_iInf_isOpen (μ := τ)]
      refine le_iInf fun U ↦ le_iInf fun hKU ↦ le_iInf fun hUo ↦ ?_
      obtain ⟨f, hf0, hf1, hfK, hfU⟩ := exists_ucb_urysohn_of_isCompact_subset_isOpen hK hUo hKU
      have hreal : ∫ x, (f : G →ᵇ ℝ) x ∂ρ = ∫ x, (f : G →ᵇ ℝ) x ∂τ := by
        have hC := DFunLike.congr_fun heq (ComplexUCB.ofReal f)
        rw [ofMeasure_ofReal, ofMeasure_ofReal] at hC
        exact Complex.ofReal_injective hC
      have h1 : (ρ K).toReal ≤ ∫ x, (f : G →ᵇ ℝ) x ∂ρ := by
        calc (ρ K).toReal = ∫ x, K.indicator (1 : G → ℝ) x ∂ρ := by
              rw [integral_indicator_one hK.measurableSet]; simp [Measure.real]
          _ ≤ ∫ x, (f : G →ᵇ ℝ) x ∂ρ :=
              integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
                (integrable_ucb ρ f) fun x ↦ by
                  by_cases hx : x ∈ K
                  · simp [hx, hfK x hx]
                  · simp [hx, hf0 x]
      have h2 : ∫ x, (f : G →ᵇ ℝ) x ∂τ ≤ (τ U).toReal := by
        calc ∫ x, (f : G →ᵇ ℝ) x ∂τ ≤ ∫ x, U.indicator (1 : G → ℝ) x ∂τ :=
              integral_mono (integrable_ucb τ f)
                ((integrable_const (1 : ℝ)).indicator hUo.measurableSet) fun x ↦ by
                  by_cases hx : x ∈ U
                  · simp [hx, hf1 x]
                  · simp [hx, hfU x hx]
          _ = (τ U).toReal := by rw [integral_indicator_one hUo.measurableSet]; simp [Measure.real]
      exact (ENNReal.toReal_le_toReal (measure_ne_top ρ K) (measure_ne_top τ U)).1
        (h1.trans (hreal ▸ h2))
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [hs.measure_eq_iSup_isCompact ρ, hs.measure_eq_iSup_isCompact τ]
    exact iSup_mono fun K ↦ iSup_mono fun _ ↦ iSup_mono fun hK ↦ hK_le K hK
  exact le_antisymm (hle μ ν h) (hle ν μ h.symm)

/-- **Injectivity on first-countable `T0Space` (metrizable) topological groups**: on any
first-countable `T0Space` topological group `G`, `ofMeasure` is injective on ALL Borel probability
measures without requiring inner regularity. -/
theorem ofMeasure_injective_of_firstCountable [T0Space G] [FirstCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ofMeasure μ = ofMeasure ν) : μ = ν := by
  let mG : MetricSpace G := TopologicalGroup.rightInvariantMetricSpace G
  let _ : MetricSpace G := mG
  have hinv : TopologicalGroup.IsRightInvariantDist (@dist G _) :=
    TopologicalGroup.isRightInvariantDist_rightInvariantMetricSpace G
  have htop : mG.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› :=
    TopologicalGroup.rightInvariantMetricSpace_toTopologicalSpace G
  have hclosed : ∀ F : Set G, IsClosed F → μ F = ν F := fun F hF ↦ by
    by_cases hFne : F.Nonempty
    · let φ : ℕ → G → ℝ := fun n x ↦ max 0 (1 - (n : ℝ) * Metric.infDist x F)
      have hφ0 : ∀ n x, 0 ≤ φ n x := fun _ _ ↦ le_max_left _ _
      have hφ1 : ∀ n x, φ n x ≤ 1 := fun n x ↦
        max_le zero_le_one (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
      have hφ_uc : ∀ n, ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ x : G, |φ n (u * x) - φ n x| < ε := by
        intro n ε hε
        have hball : Metric.ball (1 : G) (ε / ((n : ℝ) + 1)) ∈ 𝓝 (1 : G) := by
          rw [← htop]; exact Metric.ball_mem_nhds 1 (div_pos hε (by positivity))
        filter_upwards [hball] with u hu x
        have h1 : |φ n (u * x) - φ n x| ≤ (n : ℝ) * dist (u * x) x := by
          have ha := abs_max_zero_sub_max_zero_le (1 - (n : ℝ) * Metric.infDist (u * x) F)
            (1 - (n : ℝ) * Metric.infDist x F)
          have hb : |(1 - (n : ℝ) * Metric.infDist (u * x) F) -
              (1 - (n : ℝ) * Metric.infDist x F)| =
              (n : ℝ) * |Metric.infDist (u * x) F - Metric.infDist x F| := by
            rw [show (1 - (n : ℝ) * Metric.infDist (u * x) F) - (1 - (n : ℝ) * Metric.infDist x F) =
              -((n : ℝ) * (Metric.infDist (u * x) F - Metric.infDist x F)) by ring,
              abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          exact ha.trans (hb.le.trans (mul_le_mul_of_nonneg_left
            (abs_infDist_sub_infDist_le (u * x) x F) (Nat.cast_nonneg n)))
        have hd : dist (u * x) x = dist u 1 := by simpa using hinv u 1 x
        have hdu : dist u 1 < ε / ((n : ℝ) + 1) := Metric.mem_ball.1 hu
        calc |φ n (u * x) - φ n x| ≤ (n : ℝ) * dist u 1 := hd ▸ h1
          _ ≤ (n : ℝ) * (ε / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hdu.le (Nat.cast_nonneg n)
          _ < ε := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
      let f : ℕ → UCB G := fun n ↦
        ⟨BoundedContinuousFunction.ofNormedAddCommGroup (φ n)
          (continuous_of_forall_eventually_dist_mul_lt fun ε hε ↦ by
            simpa only [Real.dist_eq] using hφ_uc n ε hε)
          1 (fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 n x)]; exact hφ1 n x),
          mem_ucb_iff.2 (hφ_uc n)⟩
      have hpt : ∀ x : G, Tendsto (fun n : ℕ ↦ φ n x) atTop
          (𝓝 (F.indicator (1 : G → ℝ) x)) := fun x ↦ by
        by_cases hx : x ∈ F
        · simp only [Set.indicator_of_mem hx, Pi.one_apply, φ, Metric.infDist_zero_of_mem hx,
            mul_zero, sub_zero, max_eq_right zero_le_one, tendsto_const_nhds]
        · rw [Set.indicator_of_notMem hx]
          have hcl : IsClosed[mG.toUniformSpace.toTopologicalSpace] F := htop.symm ▸ hF
          have hpos : 0 < Metric.infDist x F := (hcl.notMem_iff_infDist_pos hFne).1 hx
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hge : 1 ≤ (n : ℝ) * Metric.infDist x F :=
            ((div_lt_iff₀ hpos).1 (hN.trans_le (Nat.cast_le.2 hn))).le
          exact max_eq_left (by linarith)
      have htend : ∀ (ρ : Measure G) [IsProbabilityMeasure ρ],
          Tendsto (fun n : ℕ ↦ ∫ x, (f n : G →ᵇ ℝ) x ∂ρ) atTop (𝓝 (ρ F).toReal) := by
        intro ρ _
        have hlim := tendsto_integral_of_dominated_convergence (fun _ : G ↦ (1 : ℝ))
          (fun n ↦ (f n : G →ᵇ ℝ).continuous.aestronglyMeasurable) (integrable_const 1)
          (fun n ↦ ae_of_all ρ fun x ↦ by
            change ‖φ n x‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 n x)]; exact hφ1 n x)
          (ae_of_all ρ hpt)
        rwa [integral_indicator_one hF.measurableSet, Measure.real] at hlim
      have heq_int : ∀ n : ℕ, ∫ x, (f n : G →ᵇ ℝ) x ∂μ = ∫ x, (f n : G →ᵇ ℝ) x ∂ν := fun n ↦ by
        have hC := DFunLike.congr_fun h (ComplexUCB.ofReal (f n))
        rw [ofMeasure_ofReal, ofMeasure_ofReal] at hC
        exact Complex.ofReal_injective hC
      have htoReal : (μ F).toReal = (ν F).toReal :=
        tendsto_nhds_unique (htend μ) (by simpa only [heq_int] using htend ν)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ F) (measure_ne_top ν F)).1 htoReal
    · rw [Set.not_nonempty_iff_eq_empty.1 hFne]; simp
  refine Measure.ext_of_generateFrom_of_iUnion {F : Set G | IsClosed F} (fun _ ↦ Set.univ)
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    (fun s hs t ht _ ↦ hs.inter ht) (iUnion_const Set.univ) (fun _ ↦ isClosed_univ)
    (fun _ ↦ measure_ne_top μ _) hclosed

end ComplexMean

end MeasureEmbedding

/-! ### Ferri–Neufang and Pachl topological centre theorems -/

section TopologicalCentre

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ComplexMean

private theorem isOpen_mul_singleton {U : Set G} (hUo : IsOpen U) (g : G) : IsOpen (U * {g}) := by
  have heq : U * {g} = (fun x : G ↦ x * g⁻¹) ⁻¹' U := by
    ext x; simp only [mem_preimage, Set.mul_singleton, mem_image]
    exact ⟨fun ⟨u, hu, h⟩ ↦ by simpa [← h] using hu, fun hx ↦ ⟨x * g⁻¹, hx, by simp⟩⟩
  rw [heq]; exact hUo.preimage (continuous_mul_const g⁻¹)

private theorem ofMeasure_mem_topologicalCentre_of_forall_nhds_exists_finset_cover
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (hcov : ∀ (U : Set G), IsOpen U → (1 : G) ∈ U → ∀ δ : ℝ≥0∞, δ ≠ 0 →
      ∃ F : Finset G, μ (⋃ g ∈ F, U * {g})ᶜ < δ) :
    ofMeasure μ ∈ topologicalCentre (ComplexMean G) := by
  rw [mem_topologicalCentre_iff, continuous_iff_continuousAt]
  intro M₀
  change Tendsto (fun M : ComplexMean G ↦ ofMeasure μ * M) (𝓝 M₀) (𝓝 (ofMeasure μ * M₀))
  rw [tendsto_iff_forall_apply_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C : ℝ := ‖f‖ + 1
  have hCpos : 0 < C := by positivity
  have hU_mem :
      {u : G | ∀ x : G, ‖(f : G →ᵇ ℂ) (u * x) - (f : G →ᵇ ℂ) x‖ < ε / 12} ∈ 𝓝 (1 : G) :=
    mem_complexUCB_iff.1 f.2 (ε / 12) (by positivity)
  obtain ⟨U, hUsub, hUo, h1U⟩ := mem_nhds_iff.1 hU_mem
  have hδpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (6 * C)) :=
    ENNReal.ofReal_pos.2 (div_pos hε (by positivity))
  obtain ⟨F, hFcov⟩ := hcov U hUo h1U (ENNReal.ofReal (ε / (6 * C))) hδpos.ne'
  set W : Set G := ⋃ g ∈ F, U * {g}
  have hWopen : IsOpen W := isOpen_biUnion fun g _ ↦ isOpen_mul_singleton hUo g
  have hV_nhds : ∀ g ∈ F,
      {M : ComplexMean G | ‖M (ComplexUCB.leftTranslation g⁻¹ f) -
        M₀ (ComplexUCB.leftTranslation g⁻¹ f)‖ < ε / 6} ∈ 𝓝 M₀ := fun g _ ↦ by
    have hcont : Continuous fun M : ComplexMean G ↦
        dist (M (ComplexUCB.leftTranslation g⁻¹ f)) (M₀ (ComplexUCB.leftTranslation g⁻¹ f)) :=
      (continuous_eval_const (ComplexUCB.leftTranslation g⁻¹ f)).dist continuous_const
    simpa only [dist_eq_norm] using
      (isOpen_lt hcont continuous_const).mem_nhds
        (by simp [div_pos hε (by norm_num : (0 : ℝ) < 6)])
  filter_upwards [(biInter_mem F.finite_toSet).2 hV_nhds] with M hM
  have hint : ∀ N : ComplexMean G, Integrable (fun x : G ↦ (N.leftIntrovert f : G →ᵇ ℂ) x) μ :=
    fun N ↦ Integrable.of_bound (N.leftIntrovert f : G →ᵇ ℂ).continuous.aestronglyMeasurable
      ‖N.leftIntrovert f‖ (ae_of_all μ fun x ↦ (N.leftIntrovert f : G →ᵇ ℂ).norm_coe_le_norm x)
  rw [dist_eq_norm, mul_apply, mul_apply, ofMeasure_apply, ofMeasure_apply,
    ← integral_sub (hint M) (hint M₀)]
  have hdiff_on_W : ∀ x ∈ W,
      ‖(M.leftIntrovert f : G →ᵇ ℂ) x - (M₀.leftIntrovert f : G →ᵇ ℂ) x‖ ≤ ε / 2 := by
    intro x hxW
    rcases mem_iUnion₂.1 hxW with ⟨g, hgF, u, huU, y, hy, rfl⟩
    have hyEq : y = g := mem_singleton_iff.1 hy
    subst hyEq
    have hshift : ∀ N : ComplexMean G,
        ‖(N.leftIntrovert f : G →ᵇ ℂ) (u * y) - (N.leftIntrovert f : G →ᵇ ℂ) y‖ ≤ ε / 12 := by
      intro N
      rw [leftIntrovert_apply, leftIntrovert_apply, ← map_sub]
      refine (N.norm_apply_le _).trans ?_
      rw [AddSubgroupClass.coe_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z ↦ ?_
      simpa [mul_assoc, -map_inv] using (hUsub huU (y * z)).le
    have hmid : ‖(M.leftIntrovert f : G →ᵇ ℂ) y - (M₀.leftIntrovert f : G →ᵇ ℂ) y‖ < ε / 6 := by
      rw [leftIntrovert_apply, leftIntrovert_apply]
      exact mem_iInter₂.1 hM y hgF
    calc ‖(M.leftIntrovert f : G →ᵇ ℂ) (u * y) - (M₀.leftIntrovert f : G →ᵇ ℂ) (u * y)‖
        ≤ ‖(M.leftIntrovert f : G →ᵇ ℂ) (u * y) - (M.leftIntrovert f : G →ᵇ ℂ) y‖ +
            ‖(M.leftIntrovert f : G →ᵇ ℂ) y - (M₀.leftIntrovert f : G →ᵇ ℂ) y‖ +
            ‖(M₀.leftIntrovert f : G →ᵇ ℂ) y - (M₀.leftIntrovert f : G →ᵇ ℂ) (u * y)‖ := by
          simpa only [dist_eq_norm] using dist_triangle4
            ((M.leftIntrovert f : G →ᵇ ℂ) (u * y)) ((M.leftIntrovert f : G →ᵇ ℂ) y)
            ((M₀.leftIntrovert f : G →ᵇ ℂ) y) ((M₀.leftIntrovert f : G →ᵇ ℂ) (u * y))
      _ ≤ ε / 12 + ε / 6 + ε / 12 := by
          rw [norm_sub_rev ((M₀.leftIntrovert f : G →ᵇ ℂ) y)]
          linarith [hshift M, hshift M₀, hmid]
      _ ≤ ε / 2 := by linarith
  have hdiff_all : ∀ x : G,
      ‖(M.leftIntrovert f : G →ᵇ ℂ) x - (M₀.leftIntrovert f : G →ᵇ ℂ) x‖ ≤ 2 * C := fun x ↦ by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(M.leftIntrovert f : G →ᵇ ℂ) x‖ ≤ ‖f‖ := by
      rw [leftIntrovert_apply]
      exact (M.norm_apply_le _).trans_eq (LinearIsometryEquiv.norm_map _ _)
    have h2 : ‖(M₀.leftIntrovert f : G →ᵇ ℂ) x‖ ≤ ‖f‖ := by
      rw [leftIntrovert_apply]
      exact (M₀.norm_apply_le _).trans_eq (LinearIsometryEquiv.norm_map _ _)
    linarith
  have hbound : ∀ x : G, ‖(M.leftIntrovert f : G →ᵇ ℂ) x - (M₀.leftIntrovert f : G →ᵇ ℂ) x‖ ≤
      W.indicator (fun _ ↦ ε / 2) x + Wᶜ.indicator (fun _ ↦ 2 * C) x := fun x ↦ by
    by_cases hx : x ∈ W
    · have hx' : x ∉ Wᶜ := by simpa using hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hx', add_zero]
      exact hdiff_on_W x hx
    · have hx' : x ∈ Wᶜ := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx', zero_add]
      exact hdiff_all x
  have hint_bnd : Integrable
      (fun x : G ↦ W.indicator (fun _ ↦ ε / 2) x + Wᶜ.indicator (fun _ ↦ 2 * C) x) μ :=
    ((integrable_const (ε / 2)).indicator hWopen.measurableSet).add
      ((integrable_const (2 * C)).indicator hWopen.measurableSet.compl)
  calc ‖∫ x, ((M.leftIntrovert f : G →ᵇ ℂ) x - (M₀.leftIntrovert f : G →ᵇ ℂ) x) ∂μ‖
      ≤ ∫ x, ‖(M.leftIntrovert f : G →ᵇ ℂ) x - (M₀.leftIntrovert f : G →ᵇ ℂ) x‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, (W.indicator (fun _ ↦ ε / 2) x + Wᶜ.indicator (fun _ ↦ 2 * C) x) ∂μ :=
        integral_mono ((hint M).sub (hint M₀)).norm hint_bnd hbound
    _ = (μ W).toReal * (ε / 2) + (μ Wᶜ).toReal * (2 * C) := by
        rw [integral_add ((integrable_const _).indicator hWopen.measurableSet)
          ((integrable_const _).indicator hWopen.measurableSet.compl),
          integral_indicator_const _ hWopen.measurableSet,
          integral_indicator_const _ hWopen.measurableSet.compl,
          smul_eq_mul, smul_eq_mul, Measure.real, Measure.real]
    _ ≤ 1 * (ε / 2) + (ε / (6 * C)) * (2 * C) := by
        have hμW : (μ W).toReal ≤ 1 := by
          have := measure_mono (subset_univ W) (μ := μ)
          rw [measure_univ] at this
          exact (ENNReal.toReal_le_toReal (measure_ne_top μ W) ENNReal.one_ne_top).2 this
        have hμWc : (μ Wᶜ).toReal ≤ ε / (6 * C) := by
          have := (ENNReal.toReal_le_toReal (measure_ne_top μ Wᶜ) ENNReal.ofReal_ne_top).2 hFcov.le
          rwa [ENNReal.toReal_ofReal (div_nonneg hε.le (by positivity))] at this
        gcongr
    _ = ε / 2 + ε / 3 := by field_simp; ring
    _ < ε := by linarith

/-- **Ferri–Neufang topological centre theorem**: for any topological group `G` and any
inner-regular Borel probability measure `μ` on `G`,
`ofMeasure μ ∈ topologicalCentre (ComplexMean G)`. -/
theorem ofMeasure_mem_topologicalCentre_of_innerRegular [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.InnerRegular μ] :
    ofMeasure μ ∈ topologicalCentre (ComplexMean G) := by
  refine ofMeasure_mem_topologicalCentre_of_forall_nhds_exists_finset_cover μ ?_
  intro U hUo h1U δ hδ
  obtain ⟨K, -, hKc, hKlt⟩ := MeasurableSet.univ.exists_isCompact_lt_add (μ := μ)
    (measure_ne_top μ Set.univ) hδ
  obtain ⟨F, hFcov⟩ := hKc.elim_finite_subcover (fun g : G ↦ U * {g})
    (fun g ↦ isOpen_mul_singleton hUo g) fun x _ ↦
      mem_iUnion.2 ⟨x, Set.mul_mem_mul h1U (mem_singleton x) |> fun h ↦ by simpa using h⟩
  refine ⟨F, ?_⟩
  have hWmeas : MeasurableSet (⋃ g ∈ F, U * {g}) :=
    MeasurableSet.biUnion F.countable_toSet fun g _ ↦ (isOpen_mul_singleton hUo g).measurableSet
  have hltW : μ Set.univ < δ + μ (⋃ g ∈ F, U * {g}) := by
    rw [add_comm]
    exact hKlt.trans_le (add_le_add_left (measure_mono hFcov) δ)
  rw [measure_compl hWmeas (measure_ne_top μ _)]
  exact ENNReal.sub_lt_of_lt_add (measure_mono (subset_univ _)) hltW

/-- **Pachl topological centre theorem (generalized to $\omega$-bounded groups)**: for any
$\omega$-bounded topological group `G` and ANY Borel probability measure `μ` on `G`,
`ofMeasure μ ∈ topologicalCentre (ComplexMean G)`. -/
theorem ofMeasure_mem_topologicalCentre_of_isOmegaBounded [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsOmegaBounded G) (μ : Measure G) [IsProbabilityMeasure μ] :
    ofMeasure μ ∈ topologicalCentre (ComplexMean G) := by
  refine ofMeasure_mem_topologicalCentre_of_forall_nhds_exists_finset_cover μ ?_
  intro U hUo h1U δ hδ
  obtain ⟨S, hSc, hScov⟩ := hG U⁻¹ hUo.inv (by simpa using h1U)
  let T : Set G := (fun s : G ↦ s⁻¹) '' S
  have hTc : T.Countable := hSc.image _
  have hTcov : ⋃ g ∈ T, U * {g} = Set.univ := by
    ext x; simp only [mem_iUnion, Set.mem_univ, iff_true]
    rcases mem_iUnion₂.1 (hScov.symm ▸ Set.mem_univ x⁻¹) with ⟨s, hsS, u, hu, hsu⟩
    refine ⟨s⁻¹, ⟨s, hsS, rfl⟩, u⁻¹, by simpa using hu, s⁻¹, rfl, ?_⟩
    have : s * u = x⁻¹ := hsu
    calc u⁻¹ * s⁻¹ = (s * u)⁻¹ := (mul_inv_rev s u).symm
      _ = x := by rw [this, inv_inv]
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.1 hemp] at hTcov
    have h1 : (1 : G) ∈ (⋃ g ∈ (∅ : Set G), U * {g}) := hTcov.symm ▸ Set.mem_univ (1 : G)
    simp at h1
  obtain ⟨gseq, hgseq⟩ := hTc.exists_eq_range hTne
  have hunion : (⋃ N : ℕ, ⋃ i ∈ Finset.range N, U * {gseq i}) = Set.univ := by
    rw [← hTcov, hgseq]
    ext x; simp only [mem_iUnion, Finset.mem_range, Set.mem_range, exists_prop]
    exact ⟨fun ⟨_, i, _, hx⟩ ↦ ⟨gseq i, ⟨i, rfl⟩, hx⟩,
      fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
  have htend :
      Tendsto (fun N : ℕ ↦ μ (⋃ i ∈ Finset.range N, U * {gseq i})) atTop (𝓝 (μ Set.univ)) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦
      iUnion₂_mono' fun i hi ↦ ⟨i, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hmn),
        Set.Subset.rfl⟩
  have hlt : μ Set.univ - δ < μ Set.univ :=
    ENNReal.sub_lt_self (measure_ne_top μ Set.univ) (by simp) hδ
  obtain ⟨N, hN⟩ := ((tendsto_order.1 htend).1 _ hlt).exists
  classical
  let F : Finset G := (Finset.range N).image gseq
  have hWF : (⋃ g ∈ F, U * {g}) = ⋃ i ∈ Finset.range N, U * {gseq i} := by
    ext x; simp only [F, mem_iUnion, Finset.mem_image, exists_prop]
    exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, hx⟩ ↦ ⟨i, hi, hx⟩, fun ⟨i, hi, hx⟩ ↦ ⟨gseq i, ⟨i, hi, rfl⟩, hx⟩⟩
  have hFmeas : MeasurableSet (⋃ g ∈ F, U * {g}) :=
    MeasurableSet.biUnion F.countable_toSet fun g _ ↦ (isOpen_mul_singleton hUo g).measurableSet
  refine ⟨F, ?_⟩
  rw [measure_compl hFmeas (measure_ne_top μ _), hWF]
  exact ENNReal.sub_lt_of_lt_add (measure_mono (subset_univ _))
    (ENNReal.lt_add_of_sub_lt_left (Or.inl (measure_ne_top μ Set.univ)) hN)

/-- **Pachl topological centre theorem for separable groups**: for any separable topological group
`G` and ANY Borel probability measure `μ` on `G`,
`ofMeasure μ ∈ topologicalCentre (ComplexMean G)`. -/
theorem ofMeasure_mem_topologicalCentre_of_separableSpace [TopologicalSpace.SeparableSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] :
    ofMeasure μ ∈ topologicalCentre (ComplexMean G) :=
  ofMeasure_mem_topologicalCentre_of_isOmegaBounded
    TopologicalGroup.IsOmegaBounded.of_separableSpace μ

end ComplexMean

end TopologicalCentre

/-! ### Orbit map $\Psi_f$, right-translation-closed sets, and introverted sets -/

section IntrovertedSets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ComplexUCB

/-- The **orbit map** `Ψ_f : StrongDual ℂ (ComplexUCB G) →ₗ[ℂ] ComplexUCB G` sending `μ` to
`leftIntrovert μ f`. -/
def orbitMap (f : ComplexUCB G) : StrongDual ℂ (ComplexUCB G) →ₗ[ℂ] ComplexUCB G where
  toFun μ := leftIntrovert μ f
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

/-- Evaluation formula `(orbitMap f μ : G →ᵇ ℂ) g = μ (leftTranslation g⁻¹ f)`. -/
@[simp, grind =]
theorem orbitMap_apply (f : ComplexUCB G) (μ : StrongDual ℂ (ComplexUCB G)) :
    orbitMap f μ = leftIntrovert μ f := rfl

/-- `orbitMap f` sends the Dirac functional `δ_g` to the right translate `rightTranslation g f`. -/
theorem orbitMap_dirac (f : ComplexUCB G) (g : G) :
    orbitMap f (ComplexMean.dirac g).toStrongDual = rightTranslation g f :=
  leftIntrovert_dirac g f

/-- The orbit map `Ψ_f` is continuous from the weak-$*$ topology on `WeakDual ℂ (ComplexUCB G)` to
the topology of pointwise convergence on `G → ℂ`. -/
theorem continuous_orbitMap_pointwise (f : ComplexUCB G) :
    Continuous fun μ : WeakDual ℂ (ComplexUCB G) ↦
      (⇑(orbitMap f (WeakDual.toStrongDual μ) : G →ᵇ ℂ) : G → ℂ) :=
  continuous_pi fun x ↦ (WeakDual.eval_continuous (leftTranslation x⁻¹ f)).congr fun _ ↦ rfl

/-- For every `f : ComplexUCB G`, the orbit image of the state space `ComplexMean G` equals the
pointwise closure in `ComplexUCB G` of the real convex hull of `{rightTranslation g f | g : G}`. -/
theorem orbitMap_image_complexMean_eq_pointwiseClosure_convexHull (f : ComplexUCB G) :
    (fun M : ComplexMean G ↦ orbitMap f M.toStrongDual) '' (Set.univ : Set (ComplexMean G)) =
      pointwiseClosure (_root_.convexHull ℝ (Set.range fun g : G ↦ rightTranslation g f)) := by
  let evalPt : ComplexUCB G → (G → ℂ) := fun h ↦ (⇑(h : G →ᵇ ℂ) : G → ℂ)
  let Ψw : WeakDual ℂ (ComplexUCB G) → (G → ℂ) :=
    fun μ ↦ evalPt (orbitMap f (WeakDual.toStrongDual μ))
  have hΨw_cont : Continuous Ψw := continuous_orbitMap_pointwise f
  have hΨw_lin : ∀ (μ ν : WeakDual ℂ (ComplexUCB G)) (a b : ℝ),
      Ψw (a • μ + b • ν) = a • Ψw μ + b • Ψw ν := fun μ ν a b ↦ by
    ext x
    change (a • WeakDual.toStrongDual μ + b • WeakDual.toStrongDual ν) (leftTranslation x⁻¹ f) =
      a • (WeakDual.toStrongDual μ) (leftTranslation x⁻¹ f) +
        b • (WeakDual.toStrongDual ν) (leftTranslation x⁻¹ f)
    simp
  let Ψlin : WeakDual ℂ (ComplexUCB G) →ₗ[ℝ] (G → ℂ) :=
    { toFun := Ψw
      map_add' := fun μ ν ↦ by simpa using hΨw_lin μ ν 1 1
      map_smul' := fun a μ ↦ by simpa using hΨw_lin μ 0 a 0 }
  let evalLin : ComplexUCB G →ₗ[ℝ] (G → ℂ) :=
    { toFun := evalPt, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hImg_range : Ψw '' Set.range (ComplexMean.toWeakDual : ComplexMean G → _) =
      evalPt '' ((fun M : ComplexMean G ↦ orbitMap f M.toStrongDual) '' Set.univ) := by
    ext F
    constructor
    · rintro ⟨_, ⟨M, rfl⟩, rfl⟩; exact ⟨orbitMap f M.toStrongDual, ⟨M, mem_univ M, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨M, -, rfl⟩, rfl⟩; exact ⟨M.toWeakDual, ⟨M, rfl⟩, rfl⟩
  have hImg_dirac : (Ψlin : WeakDual ℂ (ComplexUCB G) → (G → ℂ)) ''
      Set.range (fun g : G ↦ (ComplexMean.dirac g).toWeakDual) =
      (evalLin : ComplexUCB G → (G → ℂ)) '' Set.range (fun g : G ↦ rightTranslation g f) := by
    ext F
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨rightTranslation g f, ⟨g, rfl⟩, ?_⟩
      change evalPt (rightTranslation g f) =
        evalPt (orbitMap f (ComplexMean.dirac g).toStrongDual)
      rw [orbitMap_dirac]
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨(ComplexMean.dirac g).toWeakDual, ⟨g, rfl⟩, ?_⟩
      change evalPt (orbitMap f (ComplexMean.dirac g).toStrongDual) =
        evalPt (rightTranslation g f)
      rw [orbitMap_dirac]
  have hImg_conv : (Ψlin : WeakDual ℂ (ComplexUCB G) → (G → ℂ)) ''
      _root_.convexHull ℝ (Set.range fun g : G ↦ (ComplexMean.dirac g).toWeakDual) =
      evalPt '' _root_.convexHull ℝ (Set.range fun g : G ↦ rightTranslation g f) := by
    calc (Ψlin : WeakDual ℂ (ComplexUCB G) → (G → ℂ)) ''
            _root_.convexHull ℝ (Set.range fun g : G ↦ (ComplexMean.dirac g).toWeakDual)
        = _root_.convexHull ℝ ((Ψlin : WeakDual ℂ (ComplexUCB G) → (G → ℂ)) ''
            Set.range fun g : G ↦ (ComplexMean.dirac g).toWeakDual) :=
          LinearMap.image_convexHull Ψlin _
      _ = _root_.convexHull ℝ ((evalLin : ComplexUCB G → (G → ℂ)) ''
            Set.range fun g : G ↦ rightTranslation g f) := by rw [hImg_dirac]
      _ = evalPt '' _root_.convexHull ℝ (Set.range fun g : G ↦ rightTranslation g f) :=
          (LinearMap.image_convexHull evalLin _).symm
  have hclosed :
      IsClosed (evalPt '' ((fun M : ComplexMean G ↦ orbitMap f M.toStrongDual) '' Set.univ)) := by
    rw [← hImg_range]
    exact ((isCompact_range ComplexMean.continuous_toWeakDual).image hΨw_cont).isClosed
  ext h
  simp only [mem_pointwiseClosure_iff]
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · rcases hh with ⟨M, -, rfl⟩
    have hMmem : M.toWeakDual ∈ closure
        (_root_.convexHull ℝ (Set.range fun g : G ↦ (ComplexMean.dirac g).toWeakDual)) :=
      ComplexMean.subset_closure_convexHull_range_dirac ⟨M, rfl⟩
    have hcl := image_closure_subset_closure_image hΨw_cont ⟨M.toWeakDual, hMmem, rfl⟩
    change evalPt (orbitMap f M.toStrongDual) ∈ closure
      ((Ψlin : WeakDual ℂ (ComplexUCB G) → (G → ℂ)) ''
        _root_.convexHull ℝ (Set.range fun g : G ↦ (ComplexMean.dirac g).toWeakDual)) at hcl
    rwa [hImg_conv] at hcl
  · have hsub : evalPt '' _root_.convexHull ℝ (Set.range fun g : G ↦ rightTranslation g f) ⊆
        evalPt '' ((fun M : ComplexMean G ↦ orbitMap f M.toStrongDual) '' Set.univ) := by
      rw [← hImg_conv, ← hImg_range]
      refine image_mono ?_
      rw [← ComplexMean.closure_convexHull_range_dirac_eq]
      exact subset_closure
    rcases closure_minimal hsub hclosed hh with ⟨h', hh', heq⟩
    exact (ext fun x ↦ congr_fun heq x) ▸ hh'

/-- For every `f : ComplexUCB G` and norm-bounded `B ⊆ StrongDual ℂ (ComplexUCB G)`, the orbit
image `orbitMap f '' B` is RUEB. -/
theorem isRUEB_orbitMap_image_of_isBounded (f : ComplexUCB G)
    {B : Set (StrongDual ℂ (ComplexUCB G))} (hB : Bornology.IsBounded B) :
    IsRUEB (orbitMap f '' B) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hB
  set s : ℝ := max C 0
  have hs0 : 0 ≤ s := le_max_right C 0
  have hsB : ∀ μ ∈ B, ‖μ‖ ≤ s := fun μ hμ ↦ (hC μ hμ).trans (le_max_left C 0)
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨s * ‖f‖, ?_⟩, fun ε hε ↦ ?_⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact ((leftIntrovert μ).le_opNorm f).trans <| by
      rw [opNorm_leftIntrovert_eq]; exact mul_le_mul_of_nonneg_right (hsB μ hμ) (norm_nonneg f)
  · have hδ : 0 < ε / (s + 1) := div_pos hε (by positivity)
    have hinv : Tendsto (fun u : G ↦ u⁻¹) (𝓝 1) (𝓝 1) := by simpa using tendsto_inv (1 : G)
    have hL : ∀ᶠ u in 𝓝 (1 : G), ‖leftTranslation u⁻¹ f - f‖ < ε / (s + 1) :=
      (hinv.eventually
        ((isRUEB_iff_eventually_norm_leftTranslation_sub_lt.1 (isRUEB_singleton f)).2 _ hδ)).mono
        fun u hu ↦ hu f rfl
    filter_upwards [hL] with u hu
    rintro _ ⟨μ, hμ, rfl⟩ x
    have hsplit : (orbitMap f μ : G →ᵇ ℂ) (u * x) - (orbitMap f μ : G →ᵇ ℂ) x =
        μ (leftTranslation x⁻¹ (leftTranslation u⁻¹ f - f)) := by
      have hmul : leftTranslation (u * x)⁻¹ f = leftTranslation x⁻¹ (leftTranslation u⁻¹ f) := by
        ext y; simp
      simp only [orbitMap_apply, leftIntrovert_apply, hmul, map_sub]
    rw [hsplit]
    calc ‖μ (leftTranslation x⁻¹ (leftTranslation u⁻¹ f - f))‖
        ≤ ‖μ‖ * ‖leftTranslation x⁻¹ (leftTranslation u⁻¹ f - f)‖ := μ.le_opNorm _
      _ = ‖μ‖ * ‖leftTranslation u⁻¹ f - f‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ s * (ε / (s + 1)) := mul_le_mul (hsB μ hμ) hu.le (norm_nonneg _) hs0
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- A subset `H ⊆ ComplexUCB G` is *right-translation closed* if `rightTranslation g f ∈ H` for all
`f ∈ H` and `g : G`. -/
def IsRightTranslationClosed (H : Set (ComplexUCB G)) : Prop :=
  ∀ f ∈ H, ∀ g : G, rightTranslation g f ∈ H

/-- Definitional expansion of `IsRightTranslationClosed`. -/
theorem isRightTranslationClosed_def (H : Set (ComplexUCB G)) :
    IsRightTranslationClosed H = (∀ f ∈ H, ∀ g : G, rightTranslation g f ∈ H) := rfl

/-- Equivalence characterization of `IsRightTranslationClosed`. -/
@[grind =]
theorem isRightTranslationClosed_iff {H : Set (ComplexUCB G)} :
    IsRightTranslationClosed H ↔ ∀ f ∈ H, ∀ g : G, rightTranslation g f ∈ H := Iff.rfl

/-- A subset `H ⊆ ComplexUCB G` is *introverted* if `M.leftIntrovert f ∈ H` for all `f ∈ H` and
`M : ComplexMean G`. -/
def IsIntroverted (H : Set (ComplexUCB G)) : Prop :=
  ∀ f ∈ H, ∀ M : ComplexMean G, M.leftIntrovert f ∈ H

/-- Definitional expansion of `IsIntroverted`. -/
theorem isIntroverted_def (H : Set (ComplexUCB G)) :
    IsIntroverted H = (∀ f ∈ H, ∀ M : ComplexMean G, M.leftIntrovert f ∈ H) := rfl

/-- Equivalence characterization of `IsIntroverted`. -/
@[grind =]
theorem isIntroverted_iff {H : Set (ComplexUCB G)} :
    IsIntroverted H ↔ ∀ f ∈ H, ∀ M : ComplexMean G, M.leftIntrovert f ∈ H := Iff.rfl

/-- Every introverted subset of `ComplexUCB G` is right-translation closed. -/
theorem IsIntroverted.isRightTranslationClosed {H : Set (ComplexUCB G)} (hH : IsIntroverted H) :
    IsRightTranslationClosed H := fun f hf g ↦ by
  simpa only [ComplexMean.leftIntrovert, leftIntrovert_dirac] using hH f hf (ComplexMean.dirac g)

/-- **Characterization of introverted sets**: any subset of `ComplexUCB G` that is right-translation
closed, real-convex, and pointwise closed (`pointwiseClosure H ⊆ H`) is introverted. -/
theorem isIntroverted_of_isRightTranslationClosed {H : Set (ComplexUCB G)}
    (hR : IsRightTranslationClosed H) (hconv : Convex ℝ H)
    (hpw : pointwiseClosure H ⊆ H) : IsIntroverted H := fun f hf M ↦ by
  have hmem : orbitMap f M.toStrongDual ∈
      pointwiseClosure (_root_.convexHull ℝ (Set.range fun g : G ↦ rightTranslation g f)) := by
    rw [← orbitMap_image_complexMean_eq_pointwiseClosure_convexHull f]
    exact ⟨M, mem_univ M, rfl⟩
  have hsub : _root_.convexHull ℝ (Set.range fun g : G ↦ rightTranslation g f) ⊆ H :=
    convexHull_min (by rintro _ ⟨g, rfl⟩; exact hR f hf g) hconv
  exact hpw (closure_mono (image_mono hsub) hmem)

end ComplexUCB

end IntrovertedSets

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

private theorem innerRegular_dirac {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (x : X) :
    Measure.InnerRegular (Measure.dirac x) := by
  refine ⟨fun s hs r hr ↦ ?_⟩
  by_cases hx : x ∈ s
  · refine ⟨{x}, singleton_subset_iff.2 hx, isCompact_singleton, ?_⟩
    rw [Measure.dirac_apply' x hs] at hr
    simpa [Set.indicator_of_mem hx] using hr
  · rw [Measure.dirac_apply' x hs, Set.indicator_of_notMem hx] at hr
    exact False.elim (not_lt_zero hr)

/-- **Nontrivial BJM convolution, measure-homomorphism, and topological centre witness** on discrete
`Multiplicative ℤ` with the two-point probability measure `μ = (1/2) δ_1 + (1/2) δ_{ofAdd 1}`. -/
theorem bjmConvolution_witness_multiplicative_int :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
    let _ : MeasurableSpace (Multiplicative ℤ) := borel (Multiplicative ℤ)
    have _ : BorelSpace (Multiplicative ℤ) := ⟨rfl⟩
    have _ : MeasurableMul₂ (Multiplicative ℤ) := by
      have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.countable_iff.2 inferInstance
      have _ : DiscreteMeasurableSpace (Multiplicative ℤ) :=
        ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩
      exact ⟨measurable_of_countable _⟩
    Nontrivial (Multiplicative ℤ) ∧
      ∃ (μ : Measure (Multiplicative ℤ)) (_ : IsProbabilityMeasure μ)
          (_ : Measure.InnerRegular μ),
        ComplexMean.ofMeasure μ ∈ topologicalCentre (ComplexMean (Multiplicative ℤ)) ∧
        ComplexMean.ofMeasure (μ ∗ₘ μ) = ComplexMean.ofMeasure μ * ComplexMean.ofMeasure μ ∧
        ComplexMean.ofMeasure μ ≠ ComplexMean.dirac 1 := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  let _ : MeasurableSpace (Multiplicative ℤ) := borel (Multiplicative ℤ)
  have _ : BorelSpace (Multiplicative ℤ) := ⟨rfl⟩
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.countable_iff.2 inferInstance
  have _ : DiscreteMeasurableSpace (Multiplicative ℤ) :=
    ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩
  have _ : MeasurableMul₂ (Multiplicative ℤ) := ⟨measurable_of_countable _⟩
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let μ : Measure (Multiplicative ℤ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac g₁
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
      ENNReal.inv_two_add_inv_two]⟩
  have _ : Measure.InnerRegular (Measure.dirac (1 : Multiplicative ℤ)) := innerRegular_dirac 1
  have _ : Measure.InnerRegular (Measure.dirac g₁) := innerRegular_dirac g₁
  have hμ_ir : Measure.InnerRegular μ := inferInstance
  refine ⟨inferInstance, μ, hμ_prob, hμ_ir,
    ComplexMean.ofMeasure_mem_topologicalCentre_of_innerRegular μ,
    ComplexMean.ofMeasure_mconv μ μ, ?_⟩
  intro heq
  have hdirac_eq : μ = Measure.dirac 1 :=
    ComplexMean.ofMeasure_injective_of_innerRegular (heq.trans (ComplexMean.ofMeasure_dirac 1).symm)
  have h1 := congrArg (fun m : Measure (Multiplicative ℤ) ↦ m {g₁}) hdirac_eq
  have hg₁_ne : g₁ ≠ (1 : Multiplicative ℤ) := by decide
  simp [μ, hg₁_ne, Measure.dirac_apply' _ (MeasurableSet.singleton g₁)] at h1

/-- **Nontrivial Pachl injectivity and topological centre witness** on `Multiplicative ℝ`. -/
theorem ofMeasure_injective_and_topologicalCentre_multiplicative_real :
    let _ : MeasurableSpace (Multiplicative ℝ) := borel (Multiplicative ℝ)
    have _ : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
    Nontrivial (Multiplicative ℝ) ∧
      (∀ (μ ν : Measure (Multiplicative ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        ComplexMean.ofMeasure μ = ComplexMean.ofMeasure ν → μ = ν) ∧
      (∀ (μ : Measure (Multiplicative ℝ)) [IsProbabilityMeasure μ],
        ComplexMean.ofMeasure μ ∈ topologicalCentre (ComplexMean (Multiplicative ℝ))) := by
  let _ : MeasurableSpace (Multiplicative ℝ) := borel (Multiplicative ℝ)
  have _ : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
  exact ⟨inferInstance,
    fun _ _ _ _ h ↦ ComplexMean.ofMeasure_injective_of_firstCountable h,
    fun μ _ ↦ ComplexMean.ofMeasure_mem_topologicalCentre_of_separableSpace μ⟩

/-- **Positive introverted-set witness**: on any topological group `G`, the closed unit ball
`Metric.closedBall 0 1` in `ComplexUCB G` is introverted. -/
theorem isIntroverted_closedBall_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ComplexUCB.IsIntroverted (Metric.closedBall (0 : ComplexUCB G) 1) := by
  refine ComplexUCB.isIntroverted_of_isRightTranslationClosed ?_ (convex_closedBall 0 1) ?_
  · intro f hf g
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hf
  · intro f hf
    rw [Metric.mem_closedBall, dist_zero_right, AddSubgroupClass.coe_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun x ↦ ?_
    have hcl : IsClosed {F : G → ℂ | ‖F x‖ ≤ 1} :=
      isClosed_le (continuous_norm.comp (continuous_apply x)) continuous_const
    exact closure_minimal
      (by rintro _ ⟨g, hg, rfl⟩
          exact ((g : G →ᵇ ℂ).norm_coe_le_norm x).trans (by simpa using hg)) hcl hf

/-- **Negative introverted-set witness**: on discrete `Multiplicative (ZMod 2)`, the singleton
`{1_{1}}` is neither right-translation closed nor introverted. -/
theorem not_isIntroverted_singleton_zmod_two :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    Nontrivial (Multiplicative (ZMod 2)) ∧
      ∃ H : Set (ComplexUCB (Multiplicative (ZMod 2))),
        H.Nonempty ∧ ¬ ComplexUCB.IsRightTranslationClosed H ∧ ¬ ComplexUCB.IsIntroverted H := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let δ : ComplexUCB (Multiplicative (ZMod 2)) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun x : Multiplicative (ZMod 2) ↦ if x = 1 then (1 : ℂ) else 0) 1
        (fun _ ↦ by split_ifs <;> simp),
      mem_complexUCB_iff.2 fun ε hε ↦ by
        filter_upwards [(isOpen_discrete ({1} : Set (Multiplicative (ZMod 2)))).mem_nhds rfl]
          with u hu _
        rcases mem_singleton_iff.1 hu with rfl; simpa using hε⟩
  have hnotR : ¬ ComplexUCB.IsRightTranslationClosed ({δ} : Set _) := by
    intro hR
    let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    have hmem : ComplexUCB.rightTranslation g₁ δ = δ := hR δ rfl g₁
    have hev := DFunLike.congr_fun (congrArg Subtype.val hmem) 1
    have hg₁_ne : g₁ ≠ (1 : Multiplicative (ZMod 2)) := by decide
    simp [δ, hg₁_ne] at hev
  exact ⟨inferInstance, {δ}, singleton_nonempty δ, hnotR,
    fun hI ↦ hnotR hI.isRightTranslationClosed⟩

end Witnesses

end TauCeti
