module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Translation Surfaces, Scherk's Minimal Surface, and Separable Rigidity

Extrinsic differential geometry and separated ordinary differential equation analysis for
translation surfaces `X_{u_{f, g}}(x₁, x₂) = (x₁, x₂, f(x₁) + g(x₂))` in `ℝ³` (`namespace TauCeti`),
explicit diagonal Hessian and mean curvature formulas, unconditional affine rigidity of entire `C²`
minimal translation surfaces via boundedness of `arctan ∘ f'`, and Scherk's first minimal surface
`u_Sch(x₁, x₂) = log(cos x₁) - log(cos x₂)` on `(-π/2, π/2)²` as a smooth bounded-domain non-planar
minimal graph.

## Main declarations
- `TauCeti.translationGraphFun`, `TauCeti.scherkInterval`, `TauCeti.scherkSquare`,
  `TauCeti.scherkProfilePos`, `TauCeti.scherkProfileNeg`, `TauCeti.scherkSurfaceFun`.
- `ContDiffAt.translationGraphFun`, `ContDiff.translationGraphFun`,
  `TauCeti.gradient_translationGraphFun`,
  `TauCeti.fderiv_fderiv_translationGraphFun_zero_zero`,
  `TauCeti.fderiv_fderiv_translationGraphFun_one_one`,
  `TauCeti.fderiv_fderiv_translationGraphFun_zero_one`,
  `TauCeti.fderiv_fderiv_translationGraphFun_one_zero`,
  `TauCeti.graphMeanCurvature_translationGraphFun`,
  `TauCeti.graphGaussCurvature2D_translationGraphFun`.
- `TauCeti.graphMeanCurvature_translationGraphFun_eq_zero_on_iff`,
  `TauCeti.eq_origin_add_deriv_of_graphMeanCurvature_translationGraphFun_eq_zero`,
  `TauCeti.graphMeanCurvature_translationGraphFun_eq_zero_iff_isAffineGraphFun`,
  `TauCeti.isMinimalAt_translationGraphFun_iff_isAffineGraphFun`,
  `TauCeti.isAffineGraphFun_translationGraphFun_of_minimal`.
- `TauCeti.contDiffAt_scherkProfilePos`, `TauCeti.contDiffAt_scherkProfileNeg`,
  `TauCeti.contDiffOn_scherkSurfaceFun`, `TauCeti.graphMeanCurvature_scherkSurfaceFun_eq_zero`,
  `TauCeti.isMinimalAt_scherkSurfaceFun`, `TauCeti.not_isAffineGraphFunOn_scherkSquare`.
-/

public section

open InnerProductSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace TauCeti
/-! ### Part 1: Translation height functions and Scherk's minimal surface -/

section TranslationAndScherkDefs
/-- Separable translation height function `u_{f, g}(x) = f(x₀) + g(x₁)` on `ℝ²`. -/
def translationGraphFun (f g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := f (x 0) + g (x 1)

/-- Unfolding identity for `TauCeti.translationGraphFun` as a function on `ℝ²`. -/
theorem translationGraphFun_def (f g : ℝ → ℝ) :
    translationGraphFun f g = fun x ↦ f (x 0) + g (x 1) := by rfl

/-- Pointwise evaluation formula for `TauCeti.translationGraphFun`. -/
@[simp, grind =] theorem translationGraphFun_apply (f g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    translationGraphFun f g x = f (x 0) + g (x 1) := by rfl

/-- Scherk's open interval `I_Sch = (-π/2, π/2) ⊆ ℝ`. -/
noncomputable def scherkInterval : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)

/-- Unfolding identity for `TauCeti.scherkInterval`. -/
theorem scherkInterval_def : scherkInterval = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by rfl

/-- Membership characterization for `TauCeti.scherkInterval`. -/
@[simp, grind =] theorem mem_scherkInterval_iff {t : ℝ} :
    t ∈ scherkInterval ↔ -(Real.pi / 2) < t ∧ t < Real.pi / 2 := by rfl

/-- The origin `0` belongs to `TauCeti.scherkInterval`. -/
theorem zero_mem_scherkInterval : (0 : ℝ) ∈ scherkInterval :=
  ⟨neg_neg_of_pos (half_pos Real.pi_pos), half_pos Real.pi_pos⟩

/-- Nonemptiness of `TauCeti.scherkInterval`. -/
theorem nonempty_scherkInterval : scherkInterval.Nonempty := ⟨0, zero_mem_scherkInterval⟩

/-- Openness of `TauCeti.scherkInterval`. -/
theorem isOpen_scherkInterval : IsOpen scherkInterval := isOpen_Ioo

/-- Strict positivity of `cos` on `TauCeti.scherkInterval = (-π/2, π/2)`. -/
theorem cos_pos_of_mem_scherkInterval {t : ℝ} (ht : t ∈ scherkInterval) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ht

/-- Scherk's open bounded square `Ω_Sch = (-π/2, π/2)² ⊆ ℝ²`. -/
def scherkSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ scherkInterval ∧ x 1 ∈ scherkInterval}

/-- Unfolding identity for `TauCeti.scherkSquare`. -/
theorem scherkSquare_def :
    scherkSquare = {x | x 0 ∈ scherkInterval ∧ x 1 ∈ scherkInterval} := by rfl

/-- Membership characterization for `TauCeti.scherkSquare`. -/
@[simp, grind =] theorem mem_scherkSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ scherkSquare ↔ x 0 ∈ scherkInterval ∧ x 1 ∈ scherkInterval := by rfl

/-- The origin `0 ∈ ℝ²` belongs to `TauCeti.scherkSquare`. -/
theorem zero_mem_scherkSquare : (0 : EuclideanSpace ℝ (Fin 2)) ∈ scherkSquare :=
  ⟨zero_mem_scherkInterval, zero_mem_scherkInterval⟩

/-- Nonemptiness of `TauCeti.scherkSquare`. -/
theorem nonempty_scherkSquare : scherkSquare.Nonempty := ⟨0, zero_mem_scherkSquare⟩

/-- Openness of `TauCeti.scherkSquare` in `ℝ²`. -/
theorem isOpen_scherkSquare : IsOpen scherkSquare :=
  (isOpen_scherkInterval.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_scherkInterval.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- Inclusion of `TauCeti.scherkSquare` into the closed Euclidean ball `closedBall 0 π`. -/
theorem scherkSquare_subset_closedBall :
    scherkSquare ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Real.pi := by
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨⟨hx0_lt, hx0_gt⟩, ⟨hx1_lt, hx1_gt⟩⟩ := mem_scherkSquare_iff.mp hx
  have hpi2 : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  have hsq0 : x 0 ^ 2 ≤ (Real.pi / 2) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hpi2]; exact abs_le.mpr ⟨hx0_lt.le, hx0_gt.le⟩)
  have hsq1 : x 1 ^ 2 ≤ (Real.pi / 2) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hpi2]; exact abs_le.mpr ⟨hx1_lt.le, hx1_gt.le⟩)
  have hnorm_sq : ‖x‖ ^ 2 ≤ Real.pi ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith [Real.pi_pos]
  exact (sq_le_sq₀ (norm_nonneg x) Real.pi_pos.le).mp hnorm_sq

/-- Metric boundedness of `TauCeti.scherkSquare` in `ℝ²`. -/
theorem isBounded_scherkSquare : Bornology.IsBounded scherkSquare :=
  (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := Real.pi)).subset
    scherkSquare_subset_closedBall

/-- Positive logarithmic cosine profile `t ↦ log(cos t)` of Scherk's first minimal surface. -/
noncomputable def scherkProfilePos (t : ℝ) : ℝ := Real.log (Real.cos t)

/-- Unfolding identity for `TauCeti.scherkProfilePos`. -/
theorem scherkProfilePos_def : scherkProfilePos = fun t ↦ Real.log (Real.cos t) := by rfl

/-- Pointwise evaluation formula for `TauCeti.scherkProfilePos`. -/
@[simp, grind =] theorem scherkProfilePos_apply (t : ℝ) :
    scherkProfilePos t = Real.log (Real.cos t) := by rfl

/-- Negative logarithmic cosine profile `t ↦ -log(cos t)` of Scherk's first minimal surface. -/
noncomputable def scherkProfileNeg (t : ℝ) : ℝ := -Real.log (Real.cos t)

/-- Unfolding identity for `TauCeti.scherkProfileNeg`. -/
theorem scherkProfileNeg_def : scherkProfileNeg = fun t ↦ -Real.log (Real.cos t) := by rfl

/-- Pointwise evaluation formula for `TauCeti.scherkProfileNeg`. -/
@[simp, grind =] theorem scherkProfileNeg_apply (t : ℝ) :
    scherkProfileNeg t = -Real.log (Real.cos t) := by rfl

/-- Height function `u_Sch(x) = log(cos x₀) - log(cos x₁)` of Scherk's first minimal surface. -/
noncomputable def scherkSurfaceFun : EuclideanSpace ℝ (Fin 2) → ℝ :=
  translationGraphFun scherkProfilePos scherkProfileNeg

/-- Unfolding identity for `TauCeti.scherkSurfaceFun` as a translation height function. -/
theorem scherkSurfaceFun_def :
    scherkSurfaceFun = translationGraphFun scherkProfilePos scherkProfileNeg := by rfl

/-- Pointwise evaluation formula for `TauCeti.scherkSurfaceFun`. -/
@[simp, grind =] theorem scherkSurfaceFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    scherkSurfaceFun x = Real.log (Real.cos (x 0)) - Real.log (Real.cos (x 1)) := by
  simp [scherkSurfaceFun, sub_eq_add_neg]
end TranslationAndScherkDefs
/-! ### Part 2: Regularity, gradient, diagonal Hessian, and mean curvature of translation graphs -/

section TranslationCalculusAndMeanCurvature
private lemma translationGraphFun_eq_comp_proj (f g : ℝ → ℝ) :
    translationGraphFun f g = fun y ↦
      (f ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y +
        (g ∘ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := rfl

/-- Pointwise `C^k` regularity of `TauCeti.translationGraphFun f g` at `x ∈ ℝ²`. -/
theorem _root_.ContDiffAt.translationGraphFun {k : WithTop ℕ∞} {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ k f (x 0)) (hg : ContDiffAt ℝ k g (x 1)) :
    ContDiffAt ℝ k (translationGraphFun f g) x := by
  rw [translationGraphFun_eq_comp_proj]
  exact (hf.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt).add
    (hg.comp x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt)

/-- Global `C^k` regularity of `TauCeti.translationGraphFun f g` on `ℝ²`. -/
theorem _root_.ContDiff.translationGraphFun {k : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) : ContDiff ℝ k (translationGraphFun f g) := by
  rw [translationGraphFun_eq_comp_proj]
  exact (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
    (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- Product-domain `C^k` regularity of `TauCeti.translationGraphFun f g` over
`{x | x₀ ∈ I₁ ∧ x₁ ∈ I₂}`. -/
theorem contDiffOn_translationGraphFun {k : WithTop ℕ∞} {I₁ I₂ : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f I₁) (hg : ContDiffOn ℝ k g I₂) :
    ContDiffOn ℝ k (translationGraphFun f g) {x | x 0 ∈ I₁ ∧ x 1 ∈ I₂} := by
  intro x hx
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ∈ I₁ ∧ y 1 ∈ I₂}
  rw [translationGraphFun_eq_comp_proj]
  have hf0 : ContDiffWithinAt ℝ k (f ∘ π₀) Ω x :=
    (hf (x 0) hx.1).comp x (π₀.contDiff.contDiffWithinAt (s := Ω)) fun _ hy ↦ hy.1
  have hg1 : ContDiffWithinAt ℝ k (g ∘ π₁) Ω x :=
    (hg (x 1) hx.2).comp x (π₁.contDiff.contDiffWithinAt (s := Ω)) fun _ hy ↦ hy.2
  exact hf0.add hg1

private theorem hasFDerivAt_translationGraphFun {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hg : DifferentiableAt ℝ g (x 1)) :
    HasFDerivAt (translationGraphFun f g)
      (deriv f (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        deriv g (x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  rw [translationGraphFun_eq_comp_proj]
  exact (hf.hasDerivAt.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).fun_add
    (hg.hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)

/-- Pointwise differentiability of `TauCeti.translationGraphFun f g` at `x ∈ ℝ²`. -/
theorem _root_.DifferentiableAt.translationGraphFun {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hg : DifferentiableAt ℝ g (x 1)) :
    DifferentiableAt ℝ (translationGraphFun f g) x :=
  (hasFDerivAt_translationGraphFun hf hg).differentiableAt

/-- First Fréchet derivative `Du_{f, g}(x)(v) = f'(x₀) v₀ + g'(x₁) v₁` of a translation graph. -/
theorem fderiv_translationGraphFun_apply {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hg : DifferentiableAt ℝ g (x 1))
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (translationGraphFun f g) x v = deriv f (x 0) * v 0 + deriv g (x 1) * v 1 := by
  rw [(hasFDerivAt_translationGraphFun hf hg).fderiv]; simp

/-- Euclidean gradient `∇ u_{f, g}(x) = (f'(x₀), g'(x₁))` of `TauCeti.translationGraphFun f g`. -/
theorem gradient_translationGraphFun {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hg : DifferentiableAt ℝ g (x 1)) :
    ∇ (translationGraphFun f g) x = WithLp.toLp 2 ![deriv f (x 0), deriv g (x 1)] := by
  ext i; rw [gradient_euclidean_apply, fderiv_translationGraphFun_apply hf hg]; fin_cases i <;> simp

/-- Squared graphical area element `v_{u_{f, g}}(x)² = 1 + f'(x₀)² + g'(x₁)²`. -/
theorem sq_graphAreaElement_translationGraphFun {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hg : DifferentiableAt ℝ g (x 1)) :
    graphAreaElement (translationGraphFun f g) x ^ 2 =
      1 + deriv f (x 0) ^ 2 + deriv g (x 1) ^ 2 := by
  rw [sq_graphAreaElement, gradient_translationGraphFun hf hg, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Diagonal bilinear second Fréchet derivative
`D²u_{f, g}(x)(v, w) = f''(x₀) v₀ w₀ + g''(x₁) v₁ w₁` for `C²` profiles `f` and `g`. -/
theorem fderiv_fderiv_translationGraphFun_apply {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1))
    (v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (translationGraphFun f g)) x v w =
      deriv (deriv f) (x 0) * v 0 * w 0 + deriv (deriv g) (x 1) * v 1 * w 1 := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hdf : DifferentiableAt ℝ (deriv f) (x 0) :=
    (hf.derivWithin (m := 1) le_rfl).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ (deriv g) (x 1) :=
    (hg.derivWithin (m := 1) le_rfl).differentiableAt (by simp)
  have hev_f : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in nhds x, DifferentiableAt ℝ f (y 0) := by
    filter_upwards [π₀.continuous.continuousAt.preimage_mem_nhds (hf.eventually (by simp))]
      with y hy
    rw [Set.mem_preimage, Set.mem_ofPred_eq, EuclideanSpace.coe_proj] at hy
    exact hy.differentiableAt (by norm_num)
  have hev_g : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in nhds x, DifferentiableAt ℝ g (y 1) := by
    filter_upwards [π₁.continuous.continuousAt.preimage_mem_nhds (hg.eventually (by simp))]
      with y hy
    rw [Set.mem_preimage, Set.mem_ofPred_eq, EuclideanSpace.coe_proj] at hy
    exact hy.differentiableAt (by norm_num)
  have hev_eq : fderiv ℝ (translationGraphFun f g) =ᶠ[nhds x]
      fun y ↦ deriv f (π₀ y) • π₀ + deriv g (π₁ y) • π₁ := by
    filter_upwards [hev_f, hev_g] with y hyf hyg
    exact (hasFDerivAt_translationGraphFun hyf hyg).fderiv
  have hd_f0 : HasFDerivAt (deriv f ∘ π₀) (deriv (deriv f) (x 0) • π₀) x :=
    hdf.hasDerivAt.comp_hasFDerivAt x π₀.hasFDerivAt
  have hd_g1 : HasFDerivAt (deriv g ∘ π₁) (deriv (deriv g) (x 1) • π₁) x :=
    hdg.hasDerivAt.comp_hasFDerivAt x π₁.hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ (translationGraphFun f g))
      ((deriv (deriv f) (x 0) • π₀).smulRight π₀ +
        (deriv (deriv g) (x 1) • π₁).smulRight π₁) x :=
    ((hd_f0.smul_const π₀).fun_add (hd_g1.smul_const π₁)).congr_of_eventuallyEq hev_eq
  rw [h2.fderiv]; simp [π₀, π₁, mul_assoc]

/-- First diagonal second partial derivative `∂₀∂₀ u_{f, g}(x) = f''(x₀)` of a translation graph. -/
theorem fderiv_fderiv_translationGraphFun_zero_zero {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) :
    fderiv ℝ (fderiv ℝ (translationGraphFun f g)) x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = deriv (deriv f) (x 0) := by
  rw [fderiv_fderiv_translationGraphFun_apply hf hg]; simp

/-- Second diagonal second partial derivative `∂₁∂₁ u_{f, g}(x) = g''(x₁)` of a translation
graph. -/
theorem fderiv_fderiv_translationGraphFun_one_one {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) :
    fderiv ℝ (fderiv ℝ (translationGraphFun f g)) x
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) = deriv (deriv g) (x 1) := by
  rw [fderiv_fderiv_translationGraphFun_apply hf hg]; simp

/-- Mixed second partial derivative `∂₀∂₁ u_{f, g}(x) = 0` of a translation graph. -/
theorem fderiv_fderiv_translationGraphFun_zero_one {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) :
    fderiv ℝ (fderiv ℝ (translationGraphFun f g)) x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 0 := by
  rw [fderiv_fderiv_translationGraphFun_apply hf hg]; simp

/-- Mixed second partial derivative `∂₁∂₀ u_{f, g}(x) = 0` of a translation graph. -/
theorem fderiv_fderiv_translationGraphFun_one_zero {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) :
    fderiv ℝ (fderiv ℝ (translationGraphFun f g)) x
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) = 0 := by
  rw [fderiv_fderiv_translationGraphFun_apply hf hg]; simp

/-- Explicit Gaussian curvature `K_{u_{f, g}}(x) = f''(x₀) g''(x₁) / (1 + f'(x₀)² + g'(x₁)²)²`
of a `C²` translation surface over `ℝ²`. -/
theorem graphGaussCurvature2D_translationGraphFun {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) :
    graphGaussCurvature2D (translationGraphFun f g) x =
      deriv (deriv f) (x 0) * deriv (deriv g) (x 1) /
        (1 + deriv f (x 0) ^ 2 + deriv g (x 1) ^ 2) ^ 2 := by
  have hdf : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ g (x 1) := hg.differentiableAt (by norm_num)
  have hv_sq : 1 + ‖∇ (translationGraphFun f g) x‖ ^ 2 =
      1 + deriv f (x 0) ^ 2 + deriv g (x 1) ^ 2 := by
    rw [← sq_graphAreaElement, sq_graphAreaElement_translationGraphFun hdf hdg]
  rw [graphGaussCurvature2D_apply, Matrix.det_fin_two, hv_sq,
    Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
    fderiv_fderiv_translationGraphFun_zero_zero hf hg,
    fderiv_fderiv_translationGraphFun_zero_one hf hg,
    fderiv_fderiv_translationGraphFun_one_zero hf hg,
    fderiv_fderiv_translationGraphFun_one_one hf hg]
  ring

/-- Explicit scalar graphical mean curvature formula
`H_{u_{f, g}}(x) = ((1 + g'(x₁)²) f''(x₀) + (1 + f'(x₀)²) g''(x₁)) / v_{u_{f, g}}(x)³`
for `C²` translation surfaces. -/
theorem graphMeanCurvature_translationGraphFun {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) :
    graphMeanCurvature (translationGraphFun f g) x =
      ((1 + deriv g (x 1) ^ 2) * deriv (deriv f) (x 0) +
        (1 + deriv f (x 0) ^ 2) * deriv (deriv g) (x 1)) /
      graphAreaElement (translationGraphFun f g) x ^ 3 := by
  have hu : ContDiffAt ℝ 2 (translationGraphFun f g) x := hf.translationGraphFun hg
  have hdf : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ g (x 1) := hg.differentiableAt (by norm_num)
  have hv_ne : graphAreaElement (translationGraphFun f g) x ≠ 0 :=
    graphAreaElement_ne_zero (translationGraphFun f g) x
  have hv_sq : 1 + ‖∇ (translationGraphFun f g) x‖ ^ 2 =
      graphAreaElement (translationGraphFun f g) x ^ 2 :=
    (sq_graphAreaElement (translationGraphFun f g) x).symm
  have hv_exp : graphAreaElement (translationGraphFun f g) x ^ 2 =
      1 + deriv f (x 0) ^ 2 + deriv g (x 1) ^ 2 :=
    sq_graphAreaElement_translationGraphFun hdf hdg
  rw [graphMeanCurvature_eq_sum hu, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    fderiv_fderiv_translationGraphFun_zero_zero hf hg,
    fderiv_fderiv_translationGraphFun_zero_one hf hg,
    fderiv_fderiv_translationGraphFun_one_zero hf hg,
    fderiv_fderiv_translationGraphFun_one_one hf hg]
  simp only [mul_zero, add_zero, zero_add, invGraphMetricMatrix_apply, ↓reduceIte, hv_sq]
  rw [gradient_translationGraphFun hdf hdg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hv_ne]; rw [hv_exp]; ring
end TranslationCalculusAndMeanCurvature
/-! ### Part 3: Separated ODE characterization and entire minimal translation surface rigidity -/

section SeparatedODEAndEntireRigidity
private theorem graphMeanCurvature_translationGraphFun_eq_zero_iff_sep {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) :
    graphMeanCurvature (translationGraphFun f g) x = 0 ↔
      deriv (deriv f) (x 0) / (1 + deriv f (x 0) ^ 2) +
        deriv (deriv g) (x 1) / (1 + deriv g (x 1) ^ 2) = 0 := by
  have hv3 : graphAreaElement (translationGraphFun f g) x ^ 3 ≠ 0 :=
    pow_ne_zero 3 (graphAreaElement_ne_zero (translationGraphFun f g) x)
  have hf_den : 1 + deriv f (x 0) ^ 2 ≠ 0 := by positivity
  have hg_den : 1 + deriv g (x 1) ^ 2 ≠ 0 := by positivity
  rw [graphMeanCurvature_translationGraphFun hf hg, div_eq_zero_iff, or_iff_left hv3]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · field_simp [hf_den, hg_den]; linarith
  · field_simp [hf_den, hg_den] at h; linarith

/-- **Separated ODE characterization of minimal translation surfaces**: on nonempty open sets
`I₁, I₂ ⊆ ℝ` where `f ∈ C²(I₁)` and `g ∈ C²(I₂)`, `graphMeanCurvature (translationGraphFun f g)`
vanishes on `{x | x₀ ∈ I₁ ∧ x₁ ∈ I₂}` iff there exists a separation constant `κ ∈ ℝ` such that
`f''(t) / (1 + f'(t)²) = κ` on `I₁` and `g''(s) / (1 + g'(s)²) = -κ` on `I₂`. -/
theorem graphMeanCurvature_translationGraphFun_eq_zero_on_iff {I₁ I₂ : Set ℝ} {f g : ℝ → ℝ}
    (hI₁_ne : I₁.Nonempty) (hI₂_ne : I₂.Nonempty) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hf : ContDiffOn ℝ 2 f I₁) (hg : ContDiffOn ℝ 2 g I₂) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
        x 0 ∈ I₁ → x 1 ∈ I₂ → graphMeanCurvature (translationGraphFun f g) x = 0) ↔
      ∃ κ : ℝ,
        (∀ t ∈ I₁, deriv (deriv f) t / (1 + deriv f t ^ 2) = κ) ∧
        (∀ s ∈ I₂, deriv (deriv g) s / (1 + deriv g s ^ 2) = -κ) := by
  refine ⟨fun hH ↦ ?_, fun ⟨κ, hfκ, hgκ⟩ x hx0 hx1 ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hI₁_ne; obtain ⟨s₀, hs₀⟩ := hI₂_ne
    let pt (t s : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, s]
    have hsep (t : ℝ) (ht : t ∈ I₁) (s : ℝ) (hs : s ∈ I₂) :
        deriv (deriv f) t / (1 + deriv f t ^ 2) +
          deriv (deriv g) s / (1 + deriv g s ^ 2) = 0 := by
      have h0 : (pt t s) 0 = t := rfl
      have h1 : (pt t s) 1 = s := rfl
      have hft : ContDiffAt ℝ 2 f ((pt t s) 0) := h0 ▸ hf.contDiffAt (hI₁.mem_nhds ht)
      have hgs : ContDiffAt ℝ 2 g ((pt t s) 1) := h1 ▸ hg.contDiffAt (hI₂.mem_nhds hs)
      simpa [h0, h1] using (graphMeanCurvature_translationGraphFun_eq_zero_iff_sep hft hgs).mp
        (hH (pt t s) (h0 ▸ ht) (h1 ▸ hs))
    refine ⟨deriv (deriv f) t₀ / (1 + deriv f t₀ ^ 2), fun t ht ↦ ?_, fun s hs ↦ ?_⟩
    · linarith [hsep t ht s₀ hs₀, hsep t₀ ht₀ s₀ hs₀]
    · linarith [hsep t₀ ht₀ s hs]
  · exact (graphMeanCurvature_translationGraphFun_eq_zero_iff_sep
      (hf.contDiffAt (hI₁.mem_nhds hx0)) (hg.contDiffAt (hI₂.mem_nhds hx1))).mpr
      (by rw [hfκ (x 0) hx0, hgκ (x 1) hx1, add_neg_cancel])

private theorem eq_zero_and_affine_of_arctan_ode {h : ℝ → ℝ} {κ : ℝ} (hh : ContDiff ℝ 2 h)
    (hode : ∀ t : ℝ, deriv (deriv h) t / (1 + deriv h t ^ 2) = κ) :
    κ = 0 ∧ ∀ t : ℝ, h t = h 0 + deriv h 0 * t := by
  have hd2 : Differentiable ℝ (deriv h) := hh.differentiable_deriv_two
  have hd1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  let φ : ℝ → ℝ := fun t ↦ Real.arctan (deriv h t) - κ * t
  have hφ_deriv (t : ℝ) : HasDerivAt φ 0 t := by
    have ha : HasDerivAt (fun s ↦ Real.arctan (deriv h s)) κ t := by
      have hcomp := (hd2 t).hasDerivAt.arctan
      rwa [one_div_mul_eq_div, hode t] at hcomp
    have hlin : HasDerivAt (fun s ↦ κ * s) κ t := by simpa using (hasDerivAt_id t).const_mul κ
    exact (ha.fun_sub hlin).congr_deriv (sub_self κ)
  have hφ_const (t : ℝ) : Real.arctan (deriv h t) = Real.arctan (deriv h 0) + κ * t := by
    have heq := is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv s).differentiableAt)
      (fun s ↦ (hφ_deriv s).deriv) t 0
    simp only [φ, mul_zero, sub_zero] at heq; linarith
  have hκ : κ = 0 := by
    by_contra hκ_ne
    have hval := hφ_const (Real.pi / κ)
    rw [mul_div_cancel₀ Real.pi hκ_ne] at hval
    linarith [Real.neg_pi_div_two_lt_arctan (deriv h 0),
      Real.arctan_lt_pi_div_two (deriv h (Real.pi / κ))]
  refine ⟨hκ, fun t ↦ ?_⟩
  have hdd_zero (s : ℝ) : deriv (deriv h) s = 0 := by
    have hs := hode s; rw [hκ, div_eq_zero_iff] at hs; exact hs.resolve_right (by positivity)
  have hd_const (s : ℝ) : deriv h s = deriv h 0 := is_const_of_deriv_eq_zero hd2 hdd_zero s 0
  let ψ : ℝ → ℝ := fun s ↦ h s - (h 0 + deriv h 0 * s)
  have hψ_deriv (s : ℝ) : HasDerivAt ψ 0 s := by
    have hmul : HasDerivAt (fun r ↦ deriv h 0 * r) (deriv h 0) s := by
      simpa using (hasDerivAt_id s).const_mul (deriv h 0)
    have hlin : HasDerivAt (fun r ↦ h 0 + deriv h 0 * r) (deriv h 0) s :=
      ((hasDerivAt_const s (h 0)).fun_add hmul).congr_deriv (zero_add _)
    exact ((hd1 s).hasDerivAt.fun_sub hlin).congr_deriv (by rw [hd_const s, sub_self])
  have hψ_eq := is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
    (fun s ↦ (hψ_deriv s).deriv) t 0
  simp only [ψ, mul_zero, add_zero, sub_self] at hψ_eq; linarith

/-- Explicit origin-centered affine decomposition
`u_{f, g}(x) = (f(0) + g(0)) + (f'(0) x₀ + g'(0) x₁)` for entire `C²` minimal translation graphs. -/
theorem eq_origin_add_deriv_of_graphMeanCurvature_translationGraphFun_eq_zero {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hH : ∀ x : EuclideanSpace ℝ (Fin 2), graphMeanCurvature (translationGraphFun f g) x = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    translationGraphFun f g x = (f 0 + g 0) + (deriv f 0 * x 0 + deriv g 0 * x 1) := by
  obtain ⟨κ, hfκ, hgκ⟩ :=
    (graphMeanCurvature_translationGraphFun_eq_zero_on_iff Set.univ_nonempty Set.univ_nonempty
      isOpen_univ isOpen_univ hf.contDiffOn hg.contDiffOn).mp fun y _ _ ↦ hH y
  have hf_aff := (eq_zero_and_affine_of_arctan_ode hf fun t ↦ hfκ t (Set.mem_univ t)).2 (x 0)
  have hg_aff := (eq_zero_and_affine_of_arctan_ode hg fun s ↦ hgκ s (Set.mem_univ s)).2 (x 1)
  rw [translationGraphFun_apply, hf_aff, hg_aff]; ring

/-- **Entire minimal translation surface classification**: for entire `C²` profiles `f, g : ℝ → ℝ`,
`graphMeanCurvature (translationGraphFun f g)` vanishes everywhere on `ℝ²` iff
`translationGraphFun f g` is globally affine (`TauCeti.IsAffineGraphFun`). -/
theorem graphMeanCurvature_translationGraphFun_eq_zero_iff_isAffineGraphFun {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∀ x : EuclideanSpace ℝ (Fin 2), graphMeanCurvature (translationGraphFun f g) x = 0) ↔
      IsAffineGraphFun (translationGraphFun f g) := by
  refine ⟨fun hH ↦ ?_, fun haff x ↦ haff.graphMeanCurvature_eq_zero x⟩
  rw [isAffineGraphFun_iff]
  refine ⟨f 0 + g 0, WithLp.toLp 2 ![deriv f 0, deriv g 0], fun x ↦ ?_⟩
  rw [eq_origin_add_deriv_of_graphMeanCurvature_translationGraphFun_eq_zero hf hg hH x,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, conj_trivial]; ring

/-- Extrinsic minimality equivalence for entire `C²` translation surfaces:
`graphImmersion (translationGraphFun f g)` is minimal at every `x ∈ ℝ²` iff
`translationGraphFun f g` is globally affine. -/
theorem isMinimalAt_translationGraphFun_iff_isAffineGraphFun {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∀ x : EuclideanSpace ℝ (Fin 2), IsMinimalAt (graphImmersion (translationGraphFun f g)) x) ↔
      IsAffineGraphFun (translationGraphFun f g) := by
  have hdiff (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ (translationGraphFun f g) x :=
    ((hf.translationGraphFun hg).differentiable (by norm_num)) x
  simp_rw [fun x ↦ isMinimalAt_graphImmersion_iff (hdiff x)]
  exact graphMeanCurvature_translationGraphFun_eq_zero_iff_isAffineGraphFun hf hg

/-- Every entire `C²` minimal translation surface over `ℝ²` has globally affine height function. -/
theorem isAffineGraphFun_translationGraphFun_of_minimal {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hmin : ∀ x : EuclideanSpace ℝ (Fin 2),
      IsMinimalAt (graphImmersion (translationGraphFun f g)) x) :
    IsAffineGraphFun (translationGraphFun f g) :=
  (isMinimalAt_translationGraphFun_iff_isAffineGraphFun hf hg).mp hmin
end SeparatedODEAndEntireRigidity
/-! ### Part 4: Smoothness, minimality, and non-affineness of Scherk's minimal surface -/

section ScherkMinimalSurface
/-- Pointwise `C^k` smoothness of `TauCeti.scherkProfilePos` on `TauCeti.scherkInterval`. -/
theorem contDiffAt_scherkProfilePos {k : WithTop ℕ∞} {t : ℝ} (ht : t ∈ scherkInterval) :
    ContDiffAt ℝ k scherkProfilePos t := by
  rw [scherkProfilePos_def]
  exact (Real.contDiffAt_log.mpr (cos_pos_of_mem_scherkInterval ht).ne').comp t
    Real.contDiff_cos.contDiffAt

/-- Pointwise `C^k` smoothness of `TauCeti.scherkProfileNeg` on `TauCeti.scherkInterval`. -/
theorem contDiffAt_scherkProfileNeg {k : WithTop ℕ∞} {t : ℝ} (ht : t ∈ scherkInterval) :
    ContDiffAt ℝ k scherkProfileNeg t :=
  (contDiffAt_scherkProfilePos ht).neg

/-- `C^k` smoothness of `TauCeti.scherkProfilePos` on `TauCeti.scherkInterval`. -/
theorem contDiffOn_scherkProfilePos {k : WithTop ℕ∞} :
    ContDiffOn ℝ k scherkProfilePos scherkInterval :=
  fun _ ht ↦ (contDiffAt_scherkProfilePos ht).contDiffWithinAt

/-- `C^k` smoothness of `TauCeti.scherkProfileNeg` on `TauCeti.scherkInterval`. -/
theorem contDiffOn_scherkProfileNeg {k : WithTop ℕ∞} :
    ContDiffOn ℝ k scherkProfileNeg scherkInterval :=
  fun _ ht ↦ (contDiffAt_scherkProfileNeg ht).contDiffWithinAt

/-- First derivative `f_Sch'(t) = -tan t` of `TauCeti.scherkProfilePos` on `scherkInterval`. -/
theorem deriv_scherkProfilePos {t : ℝ} (ht : t ∈ scherkInterval) :
    deriv scherkProfilePos t = -Real.tan t := by
  have hc : Real.cos t ≠ 0 := (cos_pos_of_mem_scherkInterval ht).ne'
  have hd : HasDerivAt scherkProfilePos ((Real.cos t)⁻¹ * (-Real.sin t)) t := by
    rw [scherkProfilePos_def]; exact (Real.hasDerivAt_log hc).comp t (Real.hasDerivAt_cos t)
  rw [hd.deriv, Real.tan_eq_sin_div_cos]; ring

/-- Autonomous ODE `f_Sch''(t) = -(1 + f_Sch'(t)²)` for `TauCeti.scherkProfilePos` on
`scherkInterval`. -/
theorem deriv_deriv_scherkProfilePos {t : ℝ} (ht : t ∈ scherkInterval) :
    deriv (deriv scherkProfilePos) t = -(1 + deriv scherkProfilePos t ^ 2) := by
  have hc : Real.cos t ≠ 0 := (cos_pos_of_mem_scherkInterval ht).ne'
  have hev : deriv scherkProfilePos =ᶠ[nhds t] fun s ↦ -Real.tan s := by
    filter_upwards [isOpen_scherkInterval.mem_nhds ht] with s hs; exact deriv_scherkProfilePos hs
  have hd : HasDerivAt (deriv scherkProfilePos) (-(1 / Real.cos t ^ 2)) t :=
    (Real.hasDerivAt_tan hc).neg.congr_of_eventuallyEq hev
  rw [hd.deriv, deriv_scherkProfilePos ht, Real.tan_eq_sin_div_cos]
  field_simp [hc]; linarith [Real.cos_sq_add_sin_sq t]

/-- First derivative `g_Sch'(t) = tan t` of `TauCeti.scherkProfileNeg` on `scherkInterval`. -/
theorem deriv_scherkProfileNeg {t : ℝ} (ht : t ∈ scherkInterval) :
    deriv scherkProfileNeg t = Real.tan t := by
  have hneg : scherkProfileNeg = -scherkProfilePos := by ext s; simp
  rw [hneg, deriv.neg, deriv_scherkProfilePos ht, neg_neg]

/-- Autonomous ODE `g_Sch''(t) = 1 + g_Sch'(t)²` for `TauCeti.scherkProfileNeg` on
`scherkInterval`. -/
theorem deriv_deriv_scherkProfileNeg {t : ℝ} (ht : t ∈ scherkInterval) :
    deriv (deriv scherkProfileNeg) t = 1 + deriv scherkProfileNeg t ^ 2 := by
  have hev : deriv scherkProfileNeg =ᶠ[nhds t] fun s ↦ Real.tan s := by
    filter_upwards [isOpen_scherkInterval.mem_nhds ht] with s hs; exact deriv_scherkProfileNeg hs
  have hc : Real.cos t ≠ 0 := (cos_pos_of_mem_scherkInterval ht).ne'
  have hd : HasDerivAt (deriv scherkProfileNeg) (1 / Real.cos t ^ 2) t :=
    (Real.hasDerivAt_tan hc).congr_of_eventuallyEq hev
  rw [hd.deriv, deriv_scherkProfileNeg ht, Real.tan_eq_sin_div_cos]
  field_simp [hc]; linarith [Real.cos_sq_add_sin_sq t]

/-- Pointwise `C^k` smoothness of `TauCeti.scherkSurfaceFun` at every `x ∈ scherkSquare`. -/
theorem contDiffAt_scherkSurfaceFun {k : WithTop ℕ∞} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ scherkSquare) : ContDiffAt ℝ k scherkSurfaceFun x := by
  rw [scherkSurfaceFun_def]
  exact (contDiffAt_scherkProfilePos hx.1).translationGraphFun (contDiffAt_scherkProfileNeg hx.2)

/-- Smoothness `u_Sch ∈ C^∞(Ω_Sch)` of Scherk's minimal surface on `TauCeti.scherkSquare`. -/
theorem contDiffOn_scherkSurfaceFun : ContDiffOn ℝ ∞ scherkSurfaceFun scherkSquare :=
  fun _ hx ↦ (contDiffAt_scherkSurfaceFun hx).contDiffWithinAt

/-- Identical vanishing `H_{u_Sch}(x) = 0` of scalar mean curvature on `TauCeti.scherkSquare`. -/
theorem graphMeanCurvature_scherkSurfaceFun_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ scherkSquare) : graphMeanCurvature scherkSurfaceFun x = 0 := by
  rw [scherkSurfaceFun_def]
  refine (graphMeanCurvature_translationGraphFun_eq_zero_on_iff nonempty_scherkInterval
    nonempty_scherkInterval isOpen_scherkInterval isOpen_scherkInterval
    contDiffOn_scherkProfilePos contDiffOn_scherkProfileNeg).mpr ⟨-1, ?_, ?_⟩ x hx.1 hx.2
  · intro t ht
    have hden : 1 + deriv scherkProfilePos t ^ 2 ≠ 0 := by positivity
    rw [deriv_deriv_scherkProfilePos ht, neg_div, div_self hden]
  · intro s hs
    have hden : 1 + deriv scherkProfileNeg s ^ 2 ≠ 0 := by positivity
    rw [deriv_deriv_scherkProfileNeg hs, div_self hden, neg_neg]

/-- Extrinsic minimality of `graphImmersion scherkSurfaceFun` at every `x ∈ scherkSquare`. -/
theorem isMinimalAt_scherkSurfaceFun {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ scherkSquare) :
    IsMinimalAt (graphImmersion scherkSurfaceFun) x :=
  (isMinimalAt_graphImmersion_iff
    ((contDiffAt_scherkSurfaceFun (k := 2) hx).differentiableAt (by norm_num))).mpr
    (graphMeanCurvature_scherkSurfaceFun_eq_zero hx)

/-- Scherk's minimal surface height function is not affine on `TauCeti.scherkSquare`. -/
theorem not_isAffineGraphFunOn_scherkSquare :
    ¬ IsAffineGraphFunOn scherkSquare scherkSurfaceFun := by
  rw [isAffineGraphFunOn_iff]; rintro ⟨a, c, haff⟩
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 4, 0]
  have hp4_mem : Real.pi / 4 ∈ scherkInterval :=
    mem_scherkInterval_iff.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnp4_mem : -(Real.pi / 4) ∈ scherkInterval :=
    mem_scherkInterval_iff.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hp : p ∈ scherkSquare := ⟨hp4_mem, zero_mem_scherkInterval⟩
  have hnp : -p ∈ scherkSquare :=
    ⟨by simpa [p] using hnp4_mem, by simpa [p] using zero_mem_scherkInterval⟩
  have ha : a = 0 := by simpa using (haff 0 zero_mem_scherkSquare).symm
  have hsum_aff : scherkSurfaceFun p + scherkSurfaceFun (-p) = 0 := by
    rw [haff p hp, haff (-p) hnp, ha, inner_neg_right]; ring
  have hp_val : scherkSurfaceFun p = Real.log (Real.cos (Real.pi / 4)) := by simp [p]
  have hnp_val : scherkSurfaceFun (-p) = Real.log (Real.cos (Real.pi / 4)) := by
    simp [p, Real.cos_neg]
  have hcos_lt_one : Real.cos (Real.pi / 4) < 1 := by
    rw [Real.cos_pi_div_four]
    have hsqrt2_lt : √2 < 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
  have hlog_neg : Real.log (Real.cos (Real.pi / 4)) < 0 :=
    Real.log_neg (cos_pos_of_mem_scherkInterval hp4_mem) hcos_lt_one
  linarith [hsum_aff, hp_val, hnp_val, hlog_neg]

/-- Global non-affineness of `TauCeti.scherkSurfaceFun` on `ℝ²`. -/
theorem not_isAffineGraphFun_scherkSurfaceFun : ¬ IsAffineGraphFun scherkSurfaceFun :=
  fun h ↦ not_isAffineGraphFunOn_scherkSquare (h.isAffineGraphFunOn scherkSquare)

/-- Bounded-domain non-planar minimal translation surface witness: `TauCeti.scherkSquare` is open,
bounded, and nonempty, and carries a `C^∞` minimal translation surface that is not affine on it. -/
theorem exists_open_isBounded_minimal_translationGraphFun_not_isAffineGraphFunOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f g : ℝ → ℝ),
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
      ContDiffOn ℝ ∞ (translationGraphFun f g) Ω ∧
      (∀ x ∈ Ω, IsMinimalAt (graphImmersion (translationGraphFun f g)) x) ∧
      ¬ IsAffineGraphFunOn Ω (translationGraphFun f g) :=
  ⟨scherkSquare, scherkProfilePos, scherkProfileNeg, isOpen_scherkSquare, isBounded_scherkSquare,
    nonempty_scherkSquare, scherkSurfaceFun_def ▸ contDiffOn_scherkSurfaceFun,
    fun _ hx ↦ scherkSurfaceFun_def ▸ isMinimalAt_scherkSurfaceFun hx,
    scherkSurfaceFun_def ▸ not_isAffineGraphFunOn_scherkSquare⟩

/-- Non-vacuity witness for entire minimal translation surfaces: non-constant linear profiles yield
a `C^∞` entire minimal translation surface on `ℝ²` with nonzero slope in both coordinates. -/
theorem exists_entire_minimal_translationGraphFun_nontrivial :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      deriv f 0 ≠ 0 ∧ deriv g 0 ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), IsMinimalAt (graphImmersion (translationGraphFun f g)) x) ∧
      IsAffineGraphFun (translationGraphFun f g) := by
  let f : ℝ → ℝ := fun t ↦ 2 * t + 1
  let g : ℝ → ℝ := fun s ↦ -3 * s + 4
  have hf : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_id).add contDiff_const
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul contDiff_id).add contDiff_const
  have hdf : deriv f 0 = 2 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).add_const (1 : ℝ) |>.congr_deriv (by ring)).deriv
  have hdg : deriv g 0 = -3 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-3 : ℝ)).add_const (4 : ℝ) |>.congr_deriv (by ring)).deriv
  have haff : IsAffineGraphFun (translationGraphFun f g) := by
    rw [isAffineGraphFun_iff]
    refine ⟨5, WithLp.toLp 2 ![2, -3], fun x ↦ ?_⟩
    rw [translationGraphFun_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]; ring
  exact ⟨f, g, hf, hg, by rw [hdf]; norm_num, by rw [hdg]; norm_num,
    (isMinimalAt_translationGraphFun_iff_isAffineGraphFun (hf.of_le (by simp))
      (hg.of_le (by simp))).mpr haff, haff⟩

/-- Non-tautology witness for entire translation surfaces: the harmonic saddle `x₀² - x₁²` is an
entire `C^∞` translation surface that is minimal at `0` yet neither minimal everywhere on `ℝ²` nor
affine. -/
theorem exists_entire_translationGraphFun_minimal_zero_not_forall_minimal :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      IsMinimalAt (graphImmersion (translationGraphFun f g)) 0 ∧
      ¬ (∀ x : EuclideanSpace ℝ (Fin 2),
          IsMinimalAt (graphImmersion (translationGraphFun f g)) x) ∧
      ¬ IsAffineGraphFun (translationGraphFun f g) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  let g : ℝ → ℝ := fun s ↦ -(s ^ 2)
  have hf : ContDiff ℝ ∞ f := contDiff_id.pow 2
  have hg : ContDiff ℝ ∞ g := (contDiff_id.pow 2).neg
  have hdf (t : ℝ) : deriv f t = 2 * t := by simp [f]
  have hdg (s : ℝ) : deriv g s = -(2 * s) := by simp [g]
  have hddf (t : ℝ) : deriv (deriv f) t = 2 := by rw [funext hdf]; simp
  have hddg (s : ℝ) : deriv (deriv g) s = -2 := by
    have heq : deriv g = fun r ↦ -2 * r := by ext r; rw [hdg r]; ring
    rw [heq]; simp
  have hdiff (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ (translationGraphFun f g) x :=
    ((hf.translationGraphFun hg).differentiable (by simp)) x
  have hmin0 : IsMinimalAt (graphImmersion (translationGraphFun f g)) 0 := by
    rw [isMinimalAt_graphImmersion_iff (hdiff 0),
      graphMeanCurvature_translationGraphFun (hf.of_le (by simp)).contDiffAt
        (hg.of_le (by simp)).contDiffAt]
    simp [hdf, hdg, hddf, hddg]
  have hnot_aff : ¬ IsAffineGraphFun (translationGraphFun f g) := by
    rw [isAffineGraphFun_iff]; rintro ⟨a, c, h⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have h0 : (0 : ℝ) = a := by simpa [f, g] using h 0
    have hpos : (1 : ℝ) = a + ⟪c, e₀⟫_ℝ := by simpa [f, g, e₀] using h e₀
    have hneg : (1 : ℝ) = a - ⟪c, e₀⟫_ℝ := by
      simpa [f, g, e₀, inner_neg_right, sub_eq_add_neg] using h (-e₀)
    linarith
  exact ⟨f, g, hf, hg, hmin0,
    fun hall ↦ hnot_aff (isAffineGraphFun_translationGraphFun_of_minimal
      (hf.of_le (by simp)) (hg.of_le (by simp)) hall),
    hnot_aff⟩
end ScherkMinimalSurface

end TauCeti

