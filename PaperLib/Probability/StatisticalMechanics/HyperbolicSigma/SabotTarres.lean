module

public import PaperLib.Probability.StatisticalMechanics.HyperbolicSigma.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sabot–Tarrès Diffeomorphism, Normalization, and Exponential Moments of `H^{2|2}`

Global normalization and exponential moments for the `H^{2|2}` hyperbolic sigma model on a finite
weighted graph `(G, β)` with component-pinned field `ε`, via the Sabot–Tarrès diffeomorphism
`t ↦ γ = sabotTarresPotential G β ε t` and Schur-complement induction on `Fintype.card V` in
`γ`-space.

## Main declarations

- Pinning constructors: `scaledPinning`, `scaledPinning_def`, `scaledPinning_apply`,
  `isComponentPinned_scaledPinning`, `isComponentPinned_scaledPinning_iff`, `singlePinning`,
  `singlePinning_def`, `singlePinning_apply`, `singlePinning_self`, `singlePinning_of_ne`,
  `isComponentPinned_singlePinning`.
- Sabot–Tarrès diffeomorphism: `posDef_schrodingerMatrix_sabotTarresPotential`,
  `inv_mulVec_schrodingerMatrix_sabotTarresPotential`, `sabotTarresPotential_injective`,
  `range_sabotTarresPotential`, `hasFDerivAt_sabotTarresPotential`.
- Normalization & moments: `lintegral_horosphericalMarginalDensity`,
  `integrable_horosphericalMarginalDensity`, `integral_horosphericalMarginalDensity`,
  `lintegral_horosphericalJointDensity`, `integrable_horosphericalJointDensity`,
  `integral_horosphericalJointDensity`, `lintegral_exp_mul_horosphericalMarginalDensity`,
  `integrable_exp_mul_horosphericalMarginalDensity`,
  `integral_exp_mul_horosphericalMarginalDensity`.
- Non-vacuity and sharpness witnesses on `Fin 2`:
  `isComponentPinned_singlePinning_top_fin_two`, `not_isComponentPinned_singlePinning_zero_fin_two`,
  `integral_horosphericalMarginalDensity_top_fin_two`,
  `integral_horosphericalJointDensity_top_fin_two`,
  `integral_exp_mul_horosphericalMarginalDensity_top_fin_two`.
-/

public section

universe u v

open MeasureTheory
open scoped ENNReal Finset Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pinning profile constructors -/

section PinningConstructors

variable {V : Type*}

/-- Uniformly scaled pinning field `i ↦ ε * p i`. -/
def scaledPinning (p : V → ℝ) (ε : ℝ) : V → ℝ := fun i ↦ ε * p i

/-- Defining formula for `scaledPinning`. -/
theorem scaledPinning_def (p : V → ℝ) (ε : ℝ) : scaledPinning p ε = fun i ↦ ε * p i := by rfl

/-- Evaluation of `scaledPinning` at a vertex. -/
@[simp, grind =]
theorem scaledPinning_apply (p : V → ℝ) (ε : ℝ) (i : V) : scaledPinning p ε i = ε * p i := by rfl

/-- Scaling by a positive constant preserves `IsComponentPinned`. -/
theorem isComponentPinned_scaledPinning {G : SimpleGraph V} {p : V → ℝ}
    (hp : IsComponentPinned G p) {ε : ℝ} (hε : 0 < ε) :
    IsComponentPinned G (scaledPinning p ε) :=
  ⟨fun i ↦ mul_nonneg hε.le (hp.1 i), fun v ↦
    let ⟨r, hr, hpos⟩ := hp.2 v; ⟨r, hr, mul_pos hε hpos⟩⟩

/-- Scaling by a positive constant preserves and reflects `IsComponentPinned`. -/
theorem isComponentPinned_scaledPinning_iff {G : SimpleGraph V} {p : V → ℝ} {ε : ℝ}
    (hε : 0 < ε) : IsComponentPinned G (scaledPinning p ε) ↔ IsComponentPinned G p :=
  ⟨fun h ↦ ⟨fun i ↦ nonneg_of_mul_nonneg_right (h.1 i) hε, fun v ↦
    let ⟨r, hr, hpos⟩ := h.2 v; ⟨r, hr, pos_of_mul_pos_right hpos hε.le⟩⟩,
    fun h ↦ isComponentPinned_scaledPinning h hε⟩

/-- Single-site pinning field placing weight `c` at `x` and `0` elsewhere. -/
def singlePinning [DecidableEq V] (x : V) (c : ℝ) : V → ℝ := Function.update (0 : V → ℝ) x c

/-- Defining formula for `singlePinning`. -/
theorem singlePinning_def [DecidableEq V] (x : V) (c : ℝ) :
    singlePinning x c = Function.update (0 : V → ℝ) x c := by rfl

/-- Evaluation of `singlePinning` at a vertex. -/
@[simp, grind =]
theorem singlePinning_apply [DecidableEq V] (x : V) (c : ℝ) (i : V) :
    singlePinning x c i = if i = x then c else 0 := by simp [singlePinning, Function.update_apply]

/-- Value of `singlePinning` at the pinned site `x`. -/
@[grind =]
theorem singlePinning_self [DecidableEq V] (x : V) (c : ℝ) : singlePinning x c x = c := by simp

/-- Value of `singlePinning` away from the pinned site `x`. -/
theorem singlePinning_of_ne [DecidableEq V] (x : V) (c : ℝ) {i : V} (hi : i ≠ x) :
    singlePinning x c i = 0 := by simp [hi]

/-- Single-site pinning with `0 < c` is component-pinned on any connected graph. -/
theorem isComponentPinned_singlePinning [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (x : V) {c : ℝ} (hc : 0 < c) : IsComponentPinned G (singlePinning x c) :=
  isComponentPinned_of_connected hG (fun i ↦ by by_cases hi : i = x <;> simp [hi, hc.le])
    ⟨x, by simp [hc]⟩

end PinningConstructors

open Real
open scoped Real

/-! ### 2. Generalized Schrödinger matrix, Schur complement, and `γ`-cone -/

section GammaSpace

private lemma integrable_of_lintegral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : AEStronglyMeasurable f μ) (hnn : ∀ x, 0 ≤ f x)
    (hl : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) : Integrable f μ :=
  ⟨hm, by rw [HasFiniteIntegral]; simp_rw [eNorm_eq_ofReal (hnn _), hl]; exact ENNReal.one_lt_top⟩

private lemma integral_eq_one_of_lintegral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hi : Integrable f μ) (hnn : ∀ x, 0 ≤ f x)
    (hl : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) : ∫ x, f x ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn), ← ENNReal.ofReal_one] at hl
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hl

private def supportGraph {V : Type*} (B : Matrix V V ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ 0 < B i j ∧ 0 < B j i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma adjWeightMatrix_supportGraph {V : Type*} {B : Matrix V V ℝ} (hBs : B.IsSymm)
    (hBd : ∀ i, B i i = 0) (hBnn : ∀ i j, 0 ≤ B i j) :
    adjWeightMatrix (supportGraph B) (fun i j ↦ B i j) = B := by
  classical
  ext i j; rw [adjWeightMatrix_apply]; split_ifs with h
  · rfl
  · rcases eq_or_ne i j with rfl | hij
    · exact (hBd i).symm
    · exact (le_antisymm (not_lt.mp fun hp ↦ h ⟨hij, hp, by rwa [hBs.apply i j]⟩) (hBnn i j)).symm

private lemma supportGraph_adjWeightMatrix {V : Type*} (G : SimpleGraph V) {β : V → V → ℝ}
    (hβs : ∀ i j, β i j = β j i) (hβp : ∀ i j, G.Adj i j → 0 < β i j) :
    supportGraph (adjWeightMatrix G β) = G := by
  ext i j; refine ⟨fun ⟨_, h1, _⟩ ↦ by_contra fun hna ↦ ?_, fun ha ↦ ⟨ha.ne, ?_, ?_⟩⟩
  · rw [adjWeightMatrix_apply_of_not_adj G β hna] at h1; exact lt_irrefl 0 h1
  · rw [adjWeightMatrix_apply_of_adj G β ha]; exact hβp i j ha
  · rw [adjWeightMatrix_apply_of_adj G β ha.symm, hβs j i]; exact hβp i j ha

private noncomputable def schrodingerMat {V : Type*} [DecidableEq V] (B : Matrix V V ℝ)
    (γ : V → ℝ) : Matrix V V ℝ := Matrix.diagonal (fun i ↦ 2 * γ i) - B

private lemma schrodingerMat_eq_schrodingerMatrix {V : Type*} [DecidableEq V] {B : Matrix V V ℝ}
    (hBs : B.IsSymm) (hBd : ∀ i, B i i = 0) (hBnn : ∀ i j, 0 ≤ B i j) (γ : V → ℝ) :
    schrodingerMat B γ = schrodingerMatrix (supportGraph B) (fun i j ↦ B i j) γ := by
  rw [schrodingerMatrix_def, adjWeightMatrix_supportGraph hBs hBd hBnn]; rfl

private lemma isSymm_schrodingerMat {V : Type*} [DecidableEq V] {B : Matrix V V ℝ}
    (hBs : B.IsSymm) (γ : V → ℝ) : (schrodingerMat B γ).IsSymm := by
  rw [Matrix.IsSymm, schrodingerMat, Matrix.transpose_sub, Matrix.diagonal_transpose, hBs.eq]

private lemma isHermitian_of_isSymm {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA

private def posDefCone {V : Type*} [DecidableEq V] (B : Matrix V V ℝ) : Set (V → ℝ) :=
  {γ : V → ℝ | (schrodingerMat B γ).PosDef}

private noncomputable def gammaDensity {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (ε γ : V → ℝ) : ℝ :=
  √(2 / π) ^ Fintype.card V * (√(schrodingerMat B γ).det)⁻¹ *
    exp (-(1 / 2 : ℝ) * dotProduct 1 (schrodingerMat B γ *ᵥ 1) -
      (1 / 2 : ℝ) * dotProduct ε ((schrodingerMat B γ)⁻¹ *ᵥ ε) + ∑ i, ε i)

private lemma gammaDensity_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (ε γ : V → ℝ) : 0 ≤ gammaDensity B ε γ := by unfold gammaDensity; positivity

private lemma continuous_schrodingerMat {V : Type*} [DecidableEq V] (B : Matrix V V ℝ) :
    Continuous (fun γ : V → ℝ ↦ schrodingerMat B γ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.sub (by
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.diagonal_apply_eq]; exact continuous_const.mul (continuous_apply i)
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const) continuous_const

private lemma measurable_inv_schrodingerMat {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (i j : V) : Measurable fun γ : V → ℝ ↦ (schrodingerMat B γ)⁻¹ i j := by
  rw [show (fun γ : V → ℝ ↦ (schrodingerMat B γ)⁻¹ i j) =
      fun γ ↦ ((schrodingerMat B γ).det)⁻¹ * (schrodingerMat B γ).adjugate i j from
    funext fun γ ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((continuous_schrodingerMat B).matrix_det.measurable.inv).mul
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_schrodingerMat B).matrix_adjugate)).measurable

private lemma measurable_gammaDensity {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (ε : V → ℝ) : Measurable (gammaDensity B ε) := by
  unfold gammaDensity
  have h1 : Measurable fun γ : V → ℝ ↦ dotProduct (1 : V → ℝ) (schrodingerMat B γ *ᵥ 1) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_schrodingerMat B))).measurable.mul measurable_const)
  have h2 : Measurable fun γ : V → ℝ ↦ dotProduct ε ((schrodingerMat B γ)⁻¹ *ᵥ ε) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (measurable_inv_schrodingerMat B i j).mul measurable_const)
  exact (measurable_const.mul
    ((continuous_sqrt.comp (continuous_schrodingerMat B).matrix_det).measurable.inv)).mul
    (measurable_exp.comp (((measurable_const.mul h1).sub (measurable_const.mul h2)).add
      measurable_const))

private lemma measurable_inv_mulVec_schrodingerMat {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (ε : V → ℝ) (y : V) :
    Measurable fun γ : V → ℝ ↦ ((schrodingerMat B γ)⁻¹ *ᵥ ε) y :=
  Finset.measurable_sum _ fun j _ ↦ (measurable_inv_schrodingerMat B y j).mul measurable_const

/-! #### Schur complement algebra around a pivot vertex `v₀` -/

private def schurW {V : Type*} (H : Matrix V V ℝ) (v₀ : V) : {i : V // i ≠ v₀} → ℝ :=
  fun i ↦ -H v₀ i.1

private noncomputable def schurS {V : Type*} (H : Matrix V V ℝ) (v₀ : V) :
    Matrix {i : V // i ≠ v₀} {i : V // i ≠ v₀} ℝ :=
  Matrix.of fun i j ↦ H i.1 j.1 - schurW H v₀ i * schurW H v₀ j / H v₀ v₀

private noncomputable def schurB {V : Type*} [DecidableEq V] (B : Matrix V V ℝ) (v₀ : V)
    (a : ℝ) : Matrix {i : V // i ≠ v₀} {i : V // i ≠ v₀} ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else B i.1 j.1 + B v₀ i.1 * B v₀ j.1 / a

private noncomputable def schurEps {V : Type*} (B : Matrix V V ℝ) (ε : V → ℝ) (v₀ : V) (a : ℝ) :
    {i : V // i ≠ v₀} → ℝ := fun i ↦ ε i.1 + (ε v₀ / a) * B v₀ i.1

private lemma sum_eq_add_sum_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (f : V → ℝ) : ∑ i : V, f i = f v₀ + ∑ i : {i : V // i ≠ v₀}, f i.1 := by
  rw [← Fintype.sum_equiv (Equiv.sumCompl (· = v₀)) (f ∘ Equiv.sumCompl (· = v₀)) f (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_unique]; rfl

private lemma card_eq_card_subtype_ne_add_one {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    Fintype.card V = Fintype.card {i : V // i ≠ v₀} + 1 := by
  have h := Fintype.card_congr (Equiv.sumCompl (· = v₀))
  rw [Fintype.card_sum, Fintype.card_unique] at h
  change 1 + Fintype.card {i : V // i ≠ v₀} = Fintype.card V at h; omega

private lemma schur_quad_eq {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℝ}
    (hHs : H.IsSymm) (v₀ : V) (ha : H v₀ v₀ ≠ 0) (x : V → ℝ) :
    dotProduct x (H *ᵥ x) =
      H v₀ v₀ * (x v₀ - dotProduct (schurW H v₀) (fun i ↦ x i.1) / H v₀ v₀) ^ 2 +
        dotProduct (fun i ↦ x i.1) (schurS H v₀ *ᵥ fun i ↦ x i.1) := by
  set a := H v₀ v₀; set w := schurW H v₀; set x' : {i : V // i ≠ v₀} → ℝ := fun i ↦ x i.1
  have h1 : dotProduct x (H *ᵥ x) = a * (x v₀) ^ 2 - 2 * x v₀ * dotProduct w x' +
      ∑ i : {i : V // i ≠ v₀}, ∑ j : {i : V // i ≠ v₀}, x' i * H i.1 j.1 * x' j := by
    simp only [dotProduct, Matrix.mulVec]; rw [sum_eq_add_sum_subtype_ne v₀]
    have hv₀ : x v₀ * (∑ j : V, H v₀ j * x j) = a * (x v₀) ^ 2 - x v₀ * ∑ j, w j * x' j := by
      rw [sum_eq_add_sum_subtype_ne v₀, mul_add,
        show ∑ j : {i : V // i ≠ v₀}, H v₀ j.1 * x j.1 = -∑ j, w j * x' j by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [w, schurW, x']]
      ring
    have hrest : ∑ i : {i : V // i ≠ v₀}, x i.1 * (∑ j : V, H i.1 j * x j) =
        -(x v₀ * ∑ i, w i * x' i) + ∑ i, ∑ j, x' i * H i.1 j.1 * x' j := by
      simp_rw [show ∀ i : {i : V // i ≠ v₀}, x i.1 * (∑ j : V, H i.1 j * x j) =
          -(x v₀ * (w i * x' i)) + ∑ j : {i : V // i ≠ v₀}, x' i * H i.1 j.1 * x' j from fun i ↦ by
        rw [sum_eq_add_sum_subtype_ne v₀, mul_add, Finset.mul_sum]
        exact congrArg₂ (· + ·) (by simp only [w, schurW, x', hHs.apply v₀ i.1]; ring)
          (Finset.sum_congr rfl fun _ _ ↦ by simp only [x']; ring),
        Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hv₀, hrest]; ring
  have hS : dotProduct x' (schurS H v₀ *ᵥ x') =
      (∑ i, ∑ j, x' i * H i.1 j.1 * x' j) - (dotProduct w x') ^ 2 / a := by
    simp only [dotProduct, Matrix.mulVec, schurS, Matrix.of_apply, sq, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_div]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by change _ * ((_ - w _ * w _ / a) * _) = _; ring
  rw [h1, hS]; field_simp [ha]; ring

private lemma isSymm_schurS {V : Type*} {H : Matrix V V ℝ} (hHs : H.IsSymm) (v₀ : V) :
    (schurS H v₀).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, schurS, Matrix.of_apply, schurW]
  rw [hHs.apply i.1 j.1]; ring

private lemma schur_posDef_iff {V : Type*} [Finite V] {H : Matrix V V ℝ}
    (hHs : H.IsSymm) (v₀ : V) : H.PosDef ↔ 0 < H v₀ v₀ ∧ (schurS H v₀).PosDef := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun hH ↦ ?_, fun ⟨ha, hS⟩ ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm hHs) fun x hx ↦ ?_⟩
  · have ha : 0 < H v₀ v₀ := by
      simpa [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply] using
        hH.dotProduct_mulVec_pos (show Pi.single (M := fun _ : V ↦ ℝ) v₀ (1 : ℝ) ≠ 0 from
          fun h0 ↦ by simpa using congr_fun h0 v₀)
    refine ⟨ha, Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_of_isSymm (isSymm_schurS hHs v₀)) fun x' hx' ↦ ?_⟩
    let x : V → ℝ := fun i ↦ if hi : i = v₀ then dotProduct (schurW H v₀) x' / H v₀ v₀
      else x' ⟨i, hi⟩
    have hx : x ≠ 0 := fun h0 ↦ hx' (funext fun i ↦ by simpa [x, i.2] using congr_fun h0 i.1)
    have hq := schur_quad_eq hHs v₀ ha.ne' x
    rw [show (fun i : {i : V // i ≠ v₀} ↦ x i.1) = x' from funext fun i ↦ by simp [x, i.2],
      show x v₀ = dotProduct (schurW H v₀) x' / H v₀ v₀ by simp [x], sub_self, sq, mul_zero,
      mul_zero, zero_add] at hq
    rw [star_trivial, ← hq]; simpa only [star_trivial] using hH.dotProduct_mulVec_pos hx
  · rw [star_trivial, schur_quad_eq hHs v₀ ha.ne' x]
    by_cases hx' : (fun i : {i : V // i ≠ v₀} ↦ x i.1) = 0
    · have hxv₀ : x v₀ ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by
        rcases eq_or_ne i v₀ with rfl | hi
        · exact h0
        · exact congr_fun hx' ⟨i, hi⟩)
      rw [hx', dotProduct_zero, Matrix.mulVec_zero, dotProduct_zero, zero_div, sub_zero, add_zero]
      exact mul_pos ha (sq_pos_of_ne_zero hxv₀)
    · have h1 : 0 ≤ H v₀ v₀ * (x v₀ - dotProduct (schurW H v₀) (fun i ↦ x i.1) / H v₀ v₀) ^ 2 := by
        positivity
      have h2 : 0 < dotProduct (fun i : {i : V // i ≠ v₀} ↦ x i.1)
          (schurS H v₀ *ᵥ fun i : {i : V // i ≠ v₀} ↦ x i.1) := by
        simpa only [star_trivial] using hS.dotProduct_mulVec_pos hx'
      linarith

private lemma isOpen_posDef_of_continuous :
    ∀ (n : ℕ) {V : Type u} [Fintype V], Fintype.card V = n →
      ∀ {X : Type v} [TopologicalSpace X] (H : X → Matrix V V ℝ),
        Continuous H → (∀ x, (H x).IsSymm) → IsOpen {x | (H x).PosDef} := by
  intro n; induction n with
  | zero =>
    intro V _ hc X _ H _ hHs; have : IsEmpty V := Fintype.card_eq_zero_iff.mp hc
    have heq : {x : X | (H x).PosDef} = Set.univ := Set.eq_univ_of_forall fun x ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm (hHs x))
        fun _ hv ↦ absurd (funext fun i ↦ isEmptyElim i) hv
    rw [heq]; exact isOpen_univ
  | succ n ih =>
    intro V _ hc X _ H hHc hHs; classical
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hsub : Fintype.card {i : V // i ≠ v₀} = n := by
      have := card_eq_card_subtype_ne_add_one v₀; omega
    set U : Set X := {x | 0 < H x v₀ v₀}
    have hU : IsOpen U := isOpen_lt continuous_const
      ((continuous_apply v₀).comp ((continuous_apply v₀).comp hHc))
    have hE : ∀ a b : V, Continuous fun x : U ↦ H x.1 a b := fun a b ↦
      ((continuous_apply b).comp ((continuous_apply a).comp hHc)).comp continuous_subtype_val
    have hcontS : Continuous fun x : U ↦ schurS (H x.1) v₀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (hE i.1 j.1).sub
        (((hE v₀ i.1).neg.mul (hE v₀ j.1).neg).div (hE v₀ v₀) fun x ↦ x.2.ne')
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp
      (ih hsub (fun x : U ↦ schurS (H x.1) v₀) hcontS (fun x ↦ isSymm_schurS (hHs x.1) v₀))
    rw [isOpen_iff_forall_mem_open]; intro x hx
    obtain ⟨hxU, hxS⟩ := (schur_posDef_iff (hHs x) v₀).mp hx
    refine ⟨U ∩ W, fun y hy ↦ (schur_posDef_iff (hHs y) v₀).mpr
      ⟨hy.1, (Set.ext_iff.mp hW_eq ⟨y, hy.1⟩).mp hy.2⟩,
      hU.inter hW_open, ⟨hxU, (Set.ext_iff.mp hW_eq ⟨x, hxU⟩).mpr hxS⟩⟩

private lemma measurableSet_posDefCone {V : Type*} [Finite V] [DecidableEq V] {B : Matrix V V ℝ}
    (hBs : B.IsSymm) : MeasurableSet (posDefCone B) := by
  have := Fintype.ofFinite V
  exact (isOpen_posDef_of_continuous (Fintype.card V) rfl (schrodingerMat B)
    (continuous_schrodingerMat B) (isSymm_schrodingerMat hBs)).measurableSet

private lemma schur_det_eq {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℝ}
    (hHs : H.IsSymm) (v₀ : V) (ha : H v₀ v₀ ≠ 0) : H.det = H v₀ v₀ * (schurS H v₀).det := by
  let e : {i : V // i = v₀} ⊕ {i : V // i ≠ v₀} ≃ V := Equiv.sumCompl (· = v₀)
  let A : Matrix {i : V // i = v₀} {i : V // i = v₀} ℝ := Matrix.of fun _ _ ↦ H v₀ v₀
  let B : Matrix {i : V // i = v₀} {i : V // i ≠ v₀} ℝ := Matrix.of fun _ j ↦ -schurW H v₀ j
  let C : Matrix {i : V // i ≠ v₀} {i : V // i = v₀} ℝ := Matrix.of fun i _ ↦ -schurW H v₀ i
  let D : Matrix {i : V // i ≠ v₀} {i : V // i ≠ v₀} ℝ := Matrix.of fun i j ↦ H i.1 j.1
  have hsub : H.submatrix e e = Matrix.fromBlocks A B C D := by
    ext p q; cases p with
    | inl p => cases q with
      | inl q => simp [A, e, p.2, q.2]
      | inr q => simp [B, e, schurW, p.2]
    | inr p => cases q with
      | inl q =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, C, Matrix.of_apply, e,
          Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl, schurW, neg_neg, q.2]
        exact hHs.apply v₀ p.1
      | inr q => simp [D, e]
  let Ainv : Matrix {i : V // i = v₀} {i : V // i = v₀} ℝ := Matrix.of fun _ _ ↦ (H v₀ v₀)⁻¹
  let _ : Invertible A := invertibleOfLeftInverse A Ainv <| by
    ext p q
    have hpq : p = q := Subtype.ext (p.2.trans q.2.symm)
    subst hpq; simp [A, Ainv, Matrix.mul_apply, inv_mul_cancel₀ ha]
  have hsch : D - C * ⅟A * B = schurS H v₀ := by
    ext i j; change D i j - (C * Ainv * B) i j = schurS H v₀ i j
    simp only [Matrix.mul_apply, D, C, B, Ainv, schurS, Matrix.of_apply, Fintype.sum_unique]; ring
  rw [← Matrix.det_submatrix_equiv_self e H, hsub, Matrix.det_fromBlocks₁₁, Matrix.det_unique,
    hsch]; rfl

private lemma schur_inv_mulVec {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℝ}
    (hHs : H.IsSymm) (v₀ : V) (hH : H.PosDef) (ε : V → ℝ) :
    let a := H v₀ v₀; let w := schurW H v₀; let S := schurS H v₀
    let ε' : {i : V // i ≠ v₀} → ℝ := fun i ↦ ε i.1 + (ε v₀ / a) * w i
    (H⁻¹ *ᵥ ε) v₀ = (ε v₀ + dotProduct w (S⁻¹ *ᵥ ε')) / a ∧
      (∀ i : {i : V // i ≠ v₀}, (H⁻¹ *ᵥ ε) i.1 = (S⁻¹ *ᵥ ε') i) ∧
      dotProduct ε (H⁻¹ *ᵥ ε) = (ε v₀) ^ 2 / a + dotProduct ε' (S⁻¹ *ᵥ ε') := by
  intro a w S ε'
  have ⟨ha_pos, hS⟩ := (schur_posDef_iff hHs v₀).mp hH; have ha : a ≠ 0 := ha_pos.ne'
  set y' := S⁻¹ *ᵥ ε'
  have hSy' : S *ᵥ y' = ε' := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit, Matrix.one_mulVec]
  let y : V → ℝ := fun i ↦ if hi : i = v₀ then (ε v₀ + dotProduct w y') / a else y' ⟨i, hi⟩
  have hHy : H *ᵥ y = ε := funext fun i ↦ by
    rw [Matrix.mulVec, dotProduct, sum_eq_add_sum_subtype_ne v₀]
    rcases eq_or_ne i v₀ with rfl | hi
    · have hs : ∑ j : {j : V // j ≠ i}, H i j.1 * y j.1 = -dotProduct w y' := by
        rw [dotProduct, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [y, j.2, w, schurW]
      rw [hs]; simp only [y, ↓reduceDIte, show H i i = a from rfl]; field_simp [ha]; ring
    · set i' : {j : V // j ≠ v₀} := ⟨i, hi⟩
      have hsym : H i v₀ = -w i' := by simp only [w, schurW, i', neg_neg]; exact hHs.apply v₀ i
      have hrow : ∑ j : {j : V // j ≠ v₀}, H i j.1 * y j.1 =
          (S *ᵥ y') i' + w i' * dotProduct w y' / a := by
        rw [show ∑ j : {j : V // j ≠ v₀}, H i j.1 * y j.1 = ∑ j, H i j.1 * y' j from
            Finset.sum_congr rfl fun j _ ↦ by simp [y, j.2],
          show (S *ᵥ y') i' = ∑ j : {j : V // j ≠ v₀}, (H i j.1 - w i' * w j / a) * y' j from rfl,
          dotProduct, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrow, hSy', hsym]; simp only [y, ↓reduceDIte, ε', i']; field_simp [ha]; ring
  have hy_eq : H⁻¹ *ᵥ ε = y := by
    rw [← hHy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hH.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  refine ⟨by rw [hy_eq]; simp [y], fun i ↦ by rw [hy_eq]; simp [y, i.2], ?_⟩
  rw [hy_eq, dotProduct, sum_eq_add_sum_subtype_ne v₀,
    show ∑ i : {i : V // i ≠ v₀}, ε i.1 * y i.1 = ∑ i, ε i.1 * y' i from
      Finset.sum_congr rfl fun i _ ↦ by simp [y, i.2]]
  simp only [y, ↓reduceDIte, dotProduct, ε']
  rw [show ∑ i : {i : V // i ≠ v₀}, (ε i.1 + ε v₀ / a * w i) * y' i =
      (∑ i, ε i.1 * y' i) + ε v₀ / a * ∑ i, w i * y' i by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  field_simp [ha]; ring

private lemma supportGraph_schurB_adj {V : Type*} [DecidableEq V] {B : Matrix V V ℝ}
    (hBnn : ∀ i j, 0 ≤ B i j) (v₀ : V) {a : ℝ} (ha : 0 < a) {u z : {i : V // i ≠ v₀}}
    (h : (supportGraph B).Adj u.1 z.1) : (supportGraph (schurB B v₀ a)).Adj u z := by
  have hne : u ≠ z := fun he ↦ h.1 (congrArg Subtype.val he)
  have hu := hBnn v₀ u.1; have hz := hBnn v₀ z.1
  have h1 : 0 ≤ B v₀ u.1 * B v₀ z.1 / a := by positivity
  have h2 : 0 ≤ B v₀ z.1 * B v₀ u.1 / a := by positivity
  exact ⟨hne,
    by simp only [schurB, Matrix.of_apply, hne, ↓reduceIte]; linarith [h.2.1],
    by simp only [schurB, Matrix.of_apply, hne.symm, ↓reduceIte]; linarith [h.2.2]⟩

private lemma supportGraph_schurB_pinned {V : Type*} [Fintype V] [DecidableEq V] {B : Matrix V V ℝ}
    (hBnn : ∀ i j, 0 ≤ B i j) {ε : V → ℝ} (hε : IsComponentPinned (supportGraph B) ε) (v₀ : V)
    {a : ℝ} (ha : 0 < a) : (0 < ε v₀ + ∑ i : {i : V // i ≠ v₀}, B v₀ i.1) ∧
      IsComponentPinned (supportGraph (schurB B v₀ a)) (schurEps B ε v₀ a) := by
  have hc : 0 < ε v₀ + ∑ i : {i : V // i ≠ v₀}, B v₀ i.1 := by
    obtain ⟨r, ⟨p⟩, hrp⟩ := hε.2 v₀; cases p with
    | nil =>
      have hsum : 0 ≤ ∑ i : {i : V // i ≠ v₀}, B v₀ i.1 :=
        Finset.sum_nonneg fun i _ ↦ hBnn v₀ i.1
      linarith
    | @cons _ u _ hadj _ =>
      linarith [hadj.2.1, hε.1 v₀, Finset.single_le_sum (f := fun i : {i : V // i ≠ v₀} ↦ B v₀ i.1)
        (fun i _ ↦ hBnn v₀ i.1) (Finset.mem_univ ⟨u, hadj.1.symm⟩)]
  have hreach' : ∀ (n : ℕ) {x y : V} (p : (supportGraph B).Walk x y), p.length ≤ n →
      ∀ (hx : x ≠ v₀) (hy : y ≠ v₀), (supportGraph (schurB B v₀ a)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro n; induction n with
    | zero => intro _ _ p hp _ _; cases p with | nil => exact .refl _ | cons _ _ => simp at hp
    | succ n ih =>
      intro x y p hp hx hy; cases p with
      | nil => exact .refl _
      | @cons _ u _ h₁ p' =>
        by_cases hu : u = v₀
        · subst u; cases p' with
          | nil => exact absurd rfl hy
          | @cons _ z _ h₂ p'' =>
            have hz : z ≠ v₀ := h₂.1.symm
            have hrec := ih p'' (by simp at hp; omega) hz hy
            rcases eq_or_ne x z with rfl | hxz
            · exact hrec
            · have hne : (⟨x, hx⟩ : {i : V // i ≠ v₀}) ≠ ⟨z, hz⟩ :=
                fun h ↦ hxz (congrArg Subtype.val h)
              have hwx : 0 < B v₀ x := h₁.2.2; have hwz : 0 < B v₀ z := h₂.2.1
              have hpos1 : 0 < B v₀ x * B v₀ z / a := by positivity
              have hpos2 : 0 < B v₀ z * B v₀ x / a := by positivity
              have hadj' : (supportGraph (schurB B v₀ a)).Adj ⟨x, hx⟩ ⟨z, hz⟩ :=
                ⟨hne,
                  by simp only [schurB, Matrix.of_apply, hne, ↓reduceIte]; linarith [hBnn x z],
                  by simp only [schurB, Matrix.of_apply, hne.symm, ↓reduceIte]; linarith [hBnn z x]⟩
              exact hadj'.reachable.trans hrec
        · exact (supportGraph_schurB_adj hBnn v₀ ha (u := ⟨x, hx⟩) (z := ⟨u, hu⟩)
            h₁).reachable.trans (ih p' (by simp at hp; omega) hu hy)
  refine ⟨hc, fun i ↦ by
      have := hε.1 i.1; have := hε.1 v₀; have := hBnn v₀ i.1; unfold schurEps; positivity,
    fun u ↦ ?_⟩
  obtain ⟨r, ⟨p⟩, hrp⟩ := hε.2 u.1
  by_cases hr : r = v₀
  · subst hr
    suffices h : ∀ {x w : V}, (supportGraph B).Walk x w → w = r → ∀ (hx : x ≠ r),
        ∃ z : {i : V // i ≠ r}, (supportGraph (schurB B r a)).Reachable ⟨x, hx⟩ z ∧
          0 < schurEps B ε r a z from h p rfl u.2
    intro x w _q; induction _q with
    | nil => intro hw hx; exact absurd hw hx
    | @cons x y w hadj _ ih =>
      intro hw hx; by_cases hy : y = r
      · subst y; have hbx : 0 < B r x := hadj.2.2; have hεx := hε.1 x
        exact ⟨⟨x, hx⟩, .refl _, by
          unfold schurEps; linarith [show 0 < (ε r / a) * B r x by positivity]⟩
      · obtain ⟨z, hzr, hzp⟩ := ih hw hy
        exact ⟨z, (supportGraph_schurB_adj hBnn r ha (u := ⟨x, hx⟩) (z := ⟨y, hy⟩)
          hadj).reachable.trans hzr, hzp⟩
  · have : 0 ≤ (ε v₀ / a) * B v₀ r := by have := hε.1 v₀; have := hBnn v₀ r; positivity
    exact ⟨⟨r, hr⟩, hreach' p.length p le_rfl u.2 hr, by unfold schurEps; linarith⟩

/-! ### 3. Inductive `γ`-space normalization and exponential moment theorem -/

private lemma half_sqrt_two_div_pi : (1 / 2 : ℝ) * √(2 / π) = (√(2 * π))⁻¹ := by
  have := pi_pos
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, inv_pow, sq_sqrt (by positivity),
    sq_sqrt (by positivity)]; field_simp

private lemma lintegral_Ioi_scale_cancel {c : ℝ} {h : ℝ → ℝ}
    (hint : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (h u) = ENNReal.ofReal (√(2 * π) * exp (-c))) :
    ∫⁻ γ₀ in Set.Ioi (0 : ℝ), ENNReal.ofReal (√(2 / π) * exp c * h (2 * γ₀)) = 1 := by
  have him : (fun x : ℝ ↦ (2 : ℝ) * x) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨_, hx, hxu⟩ ↦ hxu ▸ by linarith, fun hu ↦ ⟨u / 2, by linarith, by ring⟩⟩
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (fun x _ ↦ ((hasFDerivAt_id x).const_mul (2 : ℝ)).hasFDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h) (fun u ↦ ENNReal.ofReal (h u))
  have hdet : |((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).det| = 2 := by
    change |LinearMap.det ((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))| = 2
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [id_eq] at hcov
  rw [him] at hcov; simp_rw [hdet] at hcov
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hcov
  have hscale : ∫⁻ γ₀ in Set.Ioi (0 : ℝ), ENNReal.ofReal (h (2 * γ₀)) =
      ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (h u) := by
    rw [hcov, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ √(2 / π) * exp c)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale, hint, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), show √(2 / π) * exp c * (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * √(2 / π) * exp c by ring, half_sqrt_two_div_pi,
    ← ENNReal.ofReal_mul (by positivity), show (√(2 * π))⁻¹ * exp c * (√(2 * π) * exp (-c)) =
      ((√(2 * π))⁻¹ * √(2 * π)) * (exp c * exp (-c)) by ring,
    inv_mul_cancel₀ (by positivity : √(2 * π) ≠ 0), ← exp_add, add_neg_cancel, exp_zero, mul_one,
    ENNReal.ofReal_one]

private def splitAtEquiv {V : Type*} [DecidableEq V] (v₀ : V) :
    (V → ℝ) ≃ᵐ ℝ × ({i : V // i ≠ v₀} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun v ↦ v = v₀)).trans
    ((MeasurableEquiv.funUnique {v : V // v = v₀} ℝ).prodCongr (MeasurableEquiv.refl _))

private lemma measurePreserving_splitAtEquiv {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    MeasurePreserving (splitAtEquiv v₀) volume (volume.prod volume) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun v ↦ v = v₀))
      volume (volume.prod volume) := by
    have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun v ↦ v = v₀)
    rw [Measure.volume_eq_prod] at hp; convert hp using 2
    exact congrArg (fun inst : Fintype {v : V // v = v₀} ↦ @Measure.pi {v : V // v = v₀}
      (fun _ ↦ ℝ) inst (fun _ ↦ Real.measureSpace.toMeasurableSpace) (fun _ ↦ volume))
      (Subsingleton.elim _ _)
  exact ((volume_preserving_funUnique {v : V // v = v₀} ℝ).prod (.id volume)).comp h1

private lemma splitAtEquiv_symm_self {V : Type*} [DecidableEq V] (v₀ : V)
    (p : ℝ × ({i : V // i ≠ v₀} → ℝ)) : (splitAtEquiv v₀).symm p v₀ = p.1 := by
  simp [splitAtEquiv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
    MeasurableEquiv.funUnique, MeasurableEquiv.prodCongr]

private lemma splitAtEquiv_symm_coe {V : Type*} [DecidableEq V] (v₀ : V)
    (p : ℝ × ({i : V // i ≠ v₀} → ℝ)) (i : {i : V // i ≠ v₀}) :
    (splitAtEquiv v₀).symm p i.1 = p.2 i := by
  simp [splitAtEquiv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
    MeasurableEquiv.prodCongr, i.2]

private lemma schur_step_factor {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hBs : B.IsSymm) (hBd : ∀ i, B i i = 0)
    (ε : V → ℝ) (v₀ : V) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (γ' : {i : V // i ≠ v₀} → ℝ) :
    let a := 2 * γ₀; let shift : {i : V // i ≠ v₀} → ℝ := fun i ↦ B v₀ i.1 ^ 2 / (2 * a)
    let γ := (splitAtEquiv v₀).symm (γ₀, γ'); let H := schrodingerMat B γ
    let B' := schurB B v₀ a; let ε' := schurEps B ε v₀ a; let S := schrodingerMat B' (γ' - shift)
    let c := ε v₀ + ∑ i : {i : V // i ≠ v₀}, B v₀ i.1
    H v₀ v₀ = a ∧ schurW H v₀ = (fun i ↦ B v₀ i.1) ∧ schurS H v₀ = S ∧
    (γ ∈ posDefCone B ↔ γ' - shift ∈ posDefCone B') ∧
    (γ ∈ posDefCone B → gammaDensity B ε γ =
      (√(2 / π) * (√a)⁻¹ * exp (-a / 2 - c ^ 2 / (2 * a) + c)) *
        gammaDensity B' ε' (γ' - shift)) := by
  intro a shift γ H B' ε' S c; have ha : 0 < a := by positivity
  have hHv₀ : H v₀ v₀ = a := by simp [H, schrodingerMat, γ, splitAtEquiv_symm_self, hBd v₀, a]
  have hHw : schurW H v₀ = fun i ↦ B v₀ i.1 := funext fun i ↦ by
    simp [H, schurW, schrodingerMat, i.2.symm]
  have hS_eq : schurS H v₀ = S := by
    ext i j; simp only [schurS, hHw, hHv₀, Matrix.of_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp only [H, S, schrodingerMat, B', schurB, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        ↓reduceIte, hBd i.1, sub_zero, Pi.sub_apply, shift, γ, splitAtEquiv_symm_coe,
        Matrix.of_apply]; field_simp [ha.ne']
    · have hv : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp only [H, S, schrodingerMat, B', schurB, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hv,
        Matrix.diagonal_apply_ne _ hij, zero_sub, hij, ↓reduceIte, Matrix.of_apply]; ring
  have hHs : H.IsSymm := isSymm_schrodingerMat hBs γ
  have hpd_iff : γ ∈ posDefCone B ↔ γ' - shift ∈ posDefCone B' := by
    have hiff := schur_posDef_iff hHs v₀; rw [hHv₀, hS_eq] at hiff
    exact hiff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨ha, h⟩⟩
  refine ⟨hHv₀, hHw, hS_eq, hpd_iff, fun hγ ↦ ?_⟩
  have hdet : H.det = a * S.det := by
    have hd := schur_det_eq hHs v₀ (by rw [hHv₀]; exact ha.ne'); rwa [hHv₀, hS_eq] at hd
  have hinv := schur_inv_mulVec hHs v₀ hγ ε; dsimp only at hinv; rw [hHv₀, hHw, hS_eq] at hinv
  have hε'_eq : (fun i : {i : V // i ≠ v₀} ↦ ε i.1 + ε v₀ / a * B v₀ i.1) = ε' := rfl
  rw [hε'_eq] at hinv
  have hq1 := schur_quad_eq hHs v₀ (by rw [hHv₀]; exact ha.ne') (1 : V → ℝ)
  rw [hHv₀, hHw, hS_eq] at hq1
  set W₀ : ℝ := ∑ i : {i : V // i ≠ v₀}, B v₀ i.1
  have hq1' : dotProduct (1 : V → ℝ) (H *ᵥ 1) = a * (1 - W₀ / a) ^ 2 +
      dotProduct (1 : {i : V // i ≠ v₀} → ℝ) (S *ᵥ 1) := by
    have h1 : (fun i : {i : V // i ≠ v₀} ↦ (1 : V → ℝ) i.1) = 1 := rfl
    rw [h1] at hq1; simpa only [Pi.one_apply, dotProduct, W₀, mul_one] using hq1
  have hε'sum : ∑ i, ε' i = (∑ i : {i : V // i ≠ v₀}, ε i.1) + (ε v₀ / a) * W₀ := by
    simp only [ε', schurEps, Finset.sum_add_distrib, ← Finset.mul_sum, W₀]
  have hexp : -(1 / 2 : ℝ) * dotProduct (1 : V → ℝ) (H *ᵥ 1) -
        (1 / 2 : ℝ) * dotProduct ε (H⁻¹ *ᵥ ε) + ∑ i, ε i =
      (-a / 2 - c ^ 2 / (2 * a) + c) + (-(1 / 2 : ℝ) * dotProduct (1 : {i : V // i ≠ v₀} → ℝ)
        (S *ᵥ 1) - (1 / 2 : ℝ) * dotProduct ε' (S⁻¹ *ᵥ ε') + ∑ i, ε' i) := by
    rw [hq1', hinv.2.2, sum_eq_add_sum_subtype_ne v₀ ε, hε'sum]
    dsimp only [c, W₀]; field_simp [ha.ne']; ring
  unfold gammaDensity; change _ = _ * _
  rw [show schrodingerMat B γ = H from rfl, show schrodingerMat B' (γ' - shift) = S from rfl,
    card_eq_card_subtype_ne_add_one v₀, pow_succ, hdet, sqrt_mul ha.le, mul_inv, hexp, exp_add]
  ring

private lemma schurB_props {V : Type*} [Finite V] [DecidableEq V] {B : Matrix V V ℝ}
    (hBs : B.IsSymm) (hBnn : ∀ i j, 0 ≤ B i j) {ε : V → ℝ}
    (hε : IsComponentPinned (supportGraph B) ε) (v₀ : V) {a : ℝ} (ha : 0 < a) :
    (schurB B v₀ a).IsSymm ∧ (∀ i, schurB B v₀ a i i = 0) ∧ (∀ i j, 0 ≤ schurB B v₀ a i j) ∧
      IsComponentPinned (supportGraph (schurB B v₀ a)) (schurEps B ε v₀ a) := by
  have := Fintype.ofFinite V
  refine ⟨?_, fun _ ↦ by simp [schurB], fun i j ↦ ?_,
    (supportGraph_schurB_pinned hBnn hε v₀ ha).2⟩
  · ext i j; rcases eq_or_ne i j with rfl | hij
    · simp [schurB]
    · simp only [Matrix.transpose_apply, schurB, Matrix.of_apply, hij, Ne.symm hij, ↓reduceIte]
      rw [hBs.apply i.1 j.1]; ring
  · simp only [schurB, Matrix.of_apply]; split_ifs
    · rfl
    · have := hBnn i.1 j.1; have := hBnn v₀ i.1; have := hBnn v₀ j.1; positivity

private lemma schur_step_lintegral {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hBs : B.IsSymm) (hBd : ∀ i, B i i = 0) (hBnn : ∀ i j, 0 ≤ B i j)
    {ε : V → ℝ} (hε : IsComponentPinned (supportGraph B) ε) (v₀ : V)
    (hIH : ∀ (B' : Matrix {i : V // i ≠ v₀} {i : V // i ≠ v₀} ℝ), B'.IsSymm →
      (∀ i, B' i i = 0) → (∀ i j, 0 ≤ B' i j) →
      ∀ (ε' : {i : V // i ≠ v₀} → ℝ), IsComponentPinned (supportGraph B') ε' →
        (∫⁻ γ in posDefCone B', ENNReal.ofReal (gammaDensity B' ε' γ) = 1) ∧
        (∀ y : {i : V // i ≠ v₀}, ∫⁻ γ in posDefCone B',
          ENNReal.ofReal (((schrodingerMat B' γ)⁻¹ *ᵥ ε') y * gammaDensity B' ε' γ) = 1)) :
    (∫⁻ γ in posDefCone B, ENNReal.ofReal (gammaDensity B ε γ) = 1) ∧
    (∫⁻ γ in posDefCone B,
      ENNReal.ofReal (((schrodingerMat B γ)⁻¹ *ᵥ ε) v₀ * gammaDensity B ε γ) = 1) := by
  set V' := {i : V // i ≠ v₀}; set e := splitAtEquiv v₀
  have hmp := (measurePreserving_splitAtEquiv v₀).symm
  have hopen := measurableSet_posDefCone hBs
  have hsplit : ∀ (f : (V → ℝ) → ℝ≥0∞), Measurable f → ∫⁻ γ in posDefCone B, f γ =
      ∫⁻ γ₀ in Set.Ioi (0 : ℝ), ∫⁻ γ' : V' → ℝ, (posDefCone B).indicator f (e.symm (γ₀, γ')) :=
    fun f hf ↦ by
      rw [← lintegral_indicator hopen, ← hmp.lintegral_comp (hf.indicator hopen)]
      rw [lintegral_prod (f := fun p : ℝ × (V' → ℝ) ↦ (posDefCone B).indicator f (e.symm p))
        ((hf.indicator hopen).comp e.symm.measurable).aemeasurable,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun γ₀ ↦ ?_; by_cases hγ₀ : 0 < γ₀
      · rw [Set.indicator_of_mem hγ₀]
      · rw [Set.indicator_of_notMem hγ₀]
        refine (lintegral_eq_zero_iff' ((hf.indicator hopen).comp
          (e.symm.measurable.comp (measurable_const.prodMk measurable_id))).aemeasurable).mpr
          (ae_of_all _ fun γ' ↦ Set.indicator_of_notMem (fun hm ↦ ?_) _)
        have h1 := ((schur_posDef_iff (isSymm_schrodingerMat hBs _) v₀).mp hm).1
        simp only [Function.comp_apply, id_eq, schrodingerMat, Matrix.sub_apply,
          Matrix.diagonal_apply_eq, e, splitAtEquiv_symm_self, hBd v₀, sub_zero] at h1; linarith
  set c : ℝ := ε v₀ + ∑ i : V', B v₀ i.1
  have hc_pos : 0 < c := (supportGraph_schurB_pinned hBnn hε v₀ one_pos).1
  constructor
  · rw [hsplit (fun γ ↦ ENNReal.ofReal (gammaDensity B ε γ))
      (ENNReal.measurable_ofReal.comp (measurable_gammaDensity B ε))]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun γ₀ (hγ₀ : 0 < γ₀) ↦ ?_).trans
      (lintegral_Ioi_scale_cancel (lintegral_Ioi_inv_sqrt_exp hc_pos))
    set a := 2 * γ₀; have ha : 0 < a := by positivity
    set B' := schurB B v₀ a; set ε' := schurEps B ε v₀ a
    set shift : V' → ℝ := fun i ↦ B v₀ i.1 ^ 2 / (2 * a)
    obtain ⟨hB's, hB'd, hB'nn, hε'⟩ := schurB_props hBs hBnn hε v₀ ha
    set fac := √(2 / π) * (√a)⁻¹ * exp (-a / 2 - c ^ 2 / (2 * a) + c)
    have hcongr : ∀ γ' : V' → ℝ, (posDefCone B).indicator
        (fun γ ↦ ENNReal.ofReal (gammaDensity B ε γ)) (e.symm (γ₀, γ')) =
        (posDefCone B').indicator
          (fun γ1 ↦ ENNReal.ofReal fac * ENNReal.ofReal (gammaDensity B' ε' γ1)) (γ' - shift) :=
      fun γ' ↦ by
        have hs := schur_step_factor hBs hBd ε v₀ hγ₀ γ'
        by_cases hm : e.symm (γ₀, γ') ∈ posDefCone B
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hs.2.2.2.1.mp hm), hs.2.2.2.2 hm,
            ENNReal.ofReal_mul (by positivity)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h ↦ hm (hs.2.2.2.1.mpr h))]
    simp_rw [hcongr]; rw [lintegral_sub_right_eq_self _ shift,
      lintegral_indicator (measurableSet_posDefCone hB's),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (hIH B' hB's hB'd hB'nn ε' hε').1, mul_one]
    congr 1; dsimp only [fac, a]; rw [exp_add]; ring
  · rw [hsplit (fun γ ↦ ENNReal.ofReal (((schrodingerMat B γ)⁻¹ *ᵥ ε) v₀ * gammaDensity B ε γ))
      (ENNReal.measurable_ofReal.comp
        ((measurable_inv_mulVec_schrodingerMat B ε v₀).mul (measurable_gammaDensity B ε)))]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun γ₀ (hγ₀ : 0 < γ₀) ↦ ?_).trans
      (lintegral_Ioi_scale_cancel (lintegral_Ioi_inv_mul_sqrt_exp hc_pos))
    set a := 2 * γ₀; have ha : 0 < a := by positivity
    set B' := schurB B v₀ a; set ε' := schurEps B ε v₀ a
    set shift : V' → ℝ := fun i ↦ B v₀ i.1 ^ 2 / (2 * a)
    obtain ⟨hB's, hB'd, hB'nn, hε'⟩ := schurB_props hBs hBnn hε v₀ ha
    set fac := √(2 / π) * (√a)⁻¹ * exp (-a / 2 - c ^ 2 / (2 * a) + c)
    have hnn : ∀ γ1 ∈ posDefCone B', ∀ i : V', 0 ≤ ((schrodingerMat B' γ1)⁻¹ *ᵥ ε') i := by
      intro γ1 hγ1 i; change (schrodingerMat B' γ1).PosDef at hγ1
      rw [schrodingerMat_eq_schrodingerMatrix hB's hB'd hB'nn] at hγ1 ⊢
      exact inv_mulVec_nonneg_of_posDef_schrodinger (supportGraph B') (fun _ _ _ ↦ hB'nn _ _)
        hγ1 hε'.1 i
    let term : (V' → ℝ) → ℝ≥0∞ := fun γ1 ↦ ENNReal.ofReal fac *
      (ENNReal.ofReal (ε v₀ / a) * ENNReal.ofReal (gammaDensity B' ε' γ1) + ∑ i : V',
        ENNReal.ofReal (B v₀ i.1 / a) *
          ENNReal.ofReal (((schrodingerMat B' γ1)⁻¹ *ᵥ ε') i * gammaDensity B' ε' γ1))
    have hcongr : ∀ γ' : V' → ℝ, (posDefCone B).indicator
        (fun γ ↦ ENNReal.ofReal (((schrodingerMat B γ)⁻¹ *ᵥ ε) v₀ * gammaDensity B ε γ))
        (e.symm (γ₀, γ')) = (posDefCone B').indicator term (γ' - shift) := fun γ' ↦ by
      have hs := schur_step_factor hBs hBd ε v₀ hγ₀ γ'
      by_cases hm : e.symm (γ₀, γ') ∈ posDefCone B
      · have hm' := hs.2.2.2.1.mp hm; rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
        have hi := schur_inv_mulVec (isSymm_schrodingerMat hBs _) v₀ hm ε; dsimp only at hi
        rw [hs.1, hs.2.1, hs.2.2.1] at hi; rw [hi.1, hs.2.2.2.2 hm]
        set gd := gammaDensity B' ε' (γ' - shift)
        set x' := (schrodingerMat B' (γ' - shift))⁻¹ *ᵥ ε'
        have hgd := gammaDensity_nonneg B' ε' (γ' - shift)
        have h1n : 0 ≤ ε v₀ / a * gd := mul_nonneg (div_nonneg (hε.1 v₀) ha.le) hgd
        have h2n : ∀ i : V', 0 ≤ B v₀ i.1 / a * (x' i * gd) := fun i ↦
          mul_nonneg (div_nonneg (hBnn v₀ i.1) ha.le) (mul_nonneg (hnn _ hm' i) hgd)
        change ENNReal.ofReal ((ε v₀ + dotProduct (fun i : V' ↦ B v₀ i.1) x') / a * (fac * gd)) = _
        rw [show (ε v₀ + dotProduct (fun i : V' ↦ B v₀ i.1) x') / a * (fac * gd) =
            fac * (ε v₀ / a * gd + ∑ i : V', B v₀ i.1 / a * (x' i * gd)) by
            rw [dotProduct, add_div, Finset.sum_div, add_mul, Finset.sum_mul, mul_add,
              Finset.mul_sum]; exact congrArg₂ (· + ·) (by ring)
                (Finset.sum_congr rfl fun _ _ ↦ by ring),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add h1n (Finset.sum_nonneg fun i _ ↦
            h2n i), ENNReal.ofReal_mul (div_nonneg (hε.1 v₀) ha.le),
          ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ h2n i)]
        congr 2; exact Finset.sum_congr rfl fun i _ ↦
          ENNReal.ofReal_mul (div_nonneg (hBnn v₀ i.1) ha.le)
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h ↦ hm (hs.2.2.2.1.mpr h))]
    simp_rw [hcongr]; rw [lintegral_sub_right_eq_self _ shift,
      lintegral_indicator (measurableSet_posDefCone hB's)]
    dsimp only [term]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (f := fun γ1 : V' → ℝ ↦
        ENNReal.ofReal (ε v₀ / a) * ENNReal.ofReal (gammaDensity B' ε' γ1))
        (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_gammaDensity B' ε'))),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (hIH B' hB's hB'd hB'nn ε' hε').1, mul_one,
      lintegral_finsetSum Finset.univ
        (f := fun i γ1 ↦ ENNReal.ofReal (B v₀ i.1 / a) *
          ENNReal.ofReal (((schrodingerMat B' γ1)⁻¹ *ᵥ ε') i * gammaDensity B' ε' γ1))
        (fun i _ ↦ measurable_const.mul (ENNReal.measurable_ofReal.comp
          ((measurable_inv_mulVec_schrodingerMat B' ε' i).mul (measurable_gammaDensity B' ε')))),
      show ∑ i : V', ∫⁻ γ1 in posDefCone B', ENNReal.ofReal (B v₀ i.1 / a) *
          ENNReal.ofReal (((schrodingerMat B' γ1)⁻¹ *ᵥ ε') i * gammaDensity B' ε' γ1) =
        ∑ i : V', ENNReal.ofReal (B v₀ i.1 / a) from Finset.sum_congr rfl fun i _ ↦ by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          (hIH B' hB's hB'd hB'nn ε' hε').2 i, mul_one],
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (hBnn v₀ i.1) ha.le),
      ← ENNReal.ofReal_add (div_nonneg (hε.1 v₀) ha.le)
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (hBnn v₀ i.1) ha.le),
      ← Finset.sum_div, ← add_div, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [fac, c, a]; rw [exp_add]; field_simp [ha.ne']

private theorem lintegral_gammaDensity_and_moment :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (B : Matrix V V ℝ), B.IsSymm → (∀ i, B i i = 0) → (∀ i j, 0 ≤ B i j) →
      ∀ (ε : V → ℝ), IsComponentPinned (supportGraph B) ε →
        (∫⁻ γ in posDefCone B, ENNReal.ofReal (gammaDensity B ε γ) = 1) ∧
        (∀ y : V, ∫⁻ γ in posDefCone B,
          ENNReal.ofReal (((schrodingerMat B γ)⁻¹ *ᵥ ε) y * gammaDensity B ε γ) = 1) := by
  intro n; induction n with
  | zero =>
    intro V _ _ hc B hBs _ _ ε _; have : IsEmpty V := Fintype.card_eq_zero_iff.mp hc
    refine ⟨?_, fun y ↦ isEmptyElim y⟩
    have hu : posDefCone B = Set.univ := Set.eq_univ_of_forall fun γ ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm (isSymm_schrodingerMat hBs γ))
        fun _ hv ↦ absurd (funext fun i ↦ isEmptyElim i) hv
    simp_rw [hu, Measure.restrict_univ, show ∀ γ : V → ℝ, gammaDensity B ε γ = 1 from
      fun _ ↦ by simp [gammaDensity, dotProduct], ENNReal.ofReal_one, lintegral_one]
    rw [show (Set.univ : Set (V → ℝ)) = Set.univ.pi fun _ : V ↦ Set.univ by simp,
      show (volume : Measure (V → ℝ)) = Measure.pi (fun _ : V ↦ volume) from rfl, Measure.pi_pi]
    simp
  | succ n ih =>
    intro V _ _ hc B hBs hBd hBnn ε hε
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hs : ∀ v : V, Fintype.card {i : V // i ≠ v} = n := fun v ↦ by
      have := card_eq_card_subtype_ne_add_one v; omega
    exact ⟨(schur_step_lintegral hBs hBd hBnn hε v₀ fun B' h1 h2 h3 ε' h4 ↦
        ih (hs v₀) B' h1 h2 h3 ε' h4).1,
      fun y ↦ (schur_step_lintegral hBs hBd hBnn hε y fun B' h1 h2 h3 ε' h4 ↦
        ih (hs y) B' h1 h2 h3 ε' h4).2⟩

end GammaSpace

/-! ### 4. Sabot–Tarrès diffeomorphism `t ↔ γ`, normalization, and exponential moments -/

private lemma adjWeightMatrix_props {V : Type*} (G : SimpleGraph V) {β : V → V → ℝ}
    (hβs : ∀ i j, β i j = β j i) (hβp : ∀ i j, G.Adj i j → 0 < β i j) :
    (adjWeightMatrix G β).IsSymm ∧ (∀ i, adjWeightMatrix G β i i = 0) ∧
      (∀ i j, 0 ≤ adjWeightMatrix G β i j) := by
  classical
  refine ⟨?_, fun i ↦ adjWeightMatrix_apply_diag G β i, fun i j ↦ ?_⟩
  · ext i j; simp only [Matrix.transpose_apply, adjWeightMatrix_apply]
    by_cases h : G.Adj i j
    · simp [h, h.symm, hβs j i]
    · have h' : ¬G.Adj j i := fun hij ↦ h hij.symm; simp [h, h']
  · rw [adjWeightMatrix_apply]; split_ifs with h
    · exact (hβp i j h).le
    · rfl

section Normalization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At `γ = sabotTarresPotential G β ε t`, `schrodingerMatrix G β γ` is positive definite. -/
theorem posDef_schrodingerMatrix_sabotTarresPotential (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (t : V → ℝ) :
    (schrodingerMatrix G β (sabotTarresPotential G β ε t)).PosDef := by
  have hM := posDef_horosphericalMatrix G hβsymm hβpos hε t
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_isSymm (isSymm_schrodingerMat (adjWeightMatrix_props G hβsymm hβpos).1 _))
    fun v hv ↦ ?_
  set u : V → ℝ := fun i ↦ exp (-t i) * v i
  have hu : u ≠ 0 := fun h0 ↦ hv (funext fun i ↦
    (mul_eq_zero.mp (congr_fun h0 i)).resolve_left (exp_pos _).ne')
  have hq : dotProduct v (schrodingerMatrix G β (sabotTarresPotential G β ε t) *ᵥ v) =
      dotProduct u (horosphericalMatrix G β ε t *ᵥ u) := by
    rw [horosphericalMatrix_eq_diag_mul_schrodinger G hβsymm ε t, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, show Matrix.diagonal (fun i ↦ exp (t i)) *ᵥ u = v from funext
        fun i ↦ by simp only [Matrix.mulVec_diagonal, u, ← mul_assoc, ← exp_add, add_neg_cancel,
          exp_zero, one_mul]]
    simp only [dotProduct, Matrix.mulVec_diagonal, u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set z := (schrodingerMatrix G β (sabotTarresPotential G β ε t) *ᵥ v) i
    rw [show exp (-t i) * v i * (exp (t i) * z) = (exp (-t i) * exp (t i)) * (v i * z) by ring,
      ← exp_add, neg_add_cancel, exp_zero, one_mul]
  rw [star_trivial, hq]; simpa only [star_trivial] using hM.dotProduct_mulVec_pos hu

/-- Left inverse relation recovering `i ↦ exp (t i)` from `sabotTarresPotential G β ε t`. -/
theorem inv_mulVec_schrodingerMatrix_sabotTarresPotential (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (t : V → ℝ) :
    (schrodingerMatrix G β (sabotTarresPotential G β ε t))⁻¹ *ᵥ ε = fun i ↦ exp (t i) := by
  set H := schrodingerMatrix G β (sabotTarresPotential G β ε t)
  have hpd : H.PosDef := posDef_schrodingerMatrix_sabotTarresPotential G hβsymm hβpos hε t
  have hmul : H *ᵥ (fun i ↦ exp (t i)) = ε := schrodingerMatrix_mulVec_exp G β ε t
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hpd.det_pos.ne'.isUnit,
    Matrix.one_mulVec]

/-- Injectivity of the Sabot–Tarrès potential map `t ↦ sabotTarresPotential G β ε t`. -/
theorem sabotTarresPotential_injective {W : Type*} [Fintype W] (G : SimpleGraph W) {β : W → W → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : W → ℝ} (hε : IsComponentPinned G ε) : Function.Injective (sabotTarresPotential G β ε) := by
  classical
  intro t₁ t₂ h
  have h1 := inv_mulVec_schrodingerMatrix_sabotTarresPotential G hβsymm hβpos hε t₁
  have h2 := inv_mulVec_schrodingerMatrix_sabotTarresPotential G hβsymm hβpos hε t₂
  rw [h] at h1; exact funext fun i ↦ exp_injective (congr_fun (h1.symm.trans h2) i)

/-- The image of `sabotTarresPotential G β ε` is `{γ | (schrodingerMatrix G β γ).PosDef}`. -/
theorem range_sabotTarresPotential (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) :
    Set.range (sabotTarresPotential G β ε) = {γ : V → ℝ | (schrodingerMatrix G β γ).PosDef} := by
  classical
  ext γ; refine ⟨fun ⟨t, ht⟩ ↦
    ht ▸ posDef_schrodingerMatrix_sabotTarresPotential G hβsymm hβpos hε t, fun hγ ↦ ?_⟩
  have hpos := inv_mulVec_pos_of_posDef_schrodinger G hβpos hγ hε
  refine ⟨fun i ↦ log (((schrodingerMatrix G β γ)⁻¹ *ᵥ ε) i), funext fun i ↦ ?_⟩
  set t : V → ℝ := fun j ↦ log (((schrodingerMatrix G β γ)⁻¹ *ᵥ ε) j)
  have hrow : (schrodingerMatrix G β γ *ᵥ fun j ↦ exp (t j)) i = ε i := by
    rw [show (fun j ↦ exp (t j)) = (schrodingerMatrix G β γ)⁻¹ *ᵥ ε from
      funext fun j ↦ exp_log (hpos j), Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hγ.det_pos.ne'.isUnit, Matrix.one_mulVec]
  rw [schrodingerMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    show (adjWeightMatrix G β *ᵥ fun j ↦ exp (t j)) i =
      ∑ j, if G.Adj i j then β i j * exp (t j) else 0 by
      rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [adjWeightMatrix_apply]; split_ifs <;> ring] at hrow
  rw [sabotTarresPotential_apply, show (∑ j, if G.Adj i j then β i j * exp (t j) else 0) +
      ε i = 2 * γ i * exp (t i) by linarith,
    show (1 / 2 : ℝ) * exp (-t i) * (2 * γ i * exp (t i)) = (exp (-t i) * exp (t i)) * γ i by ring,
    ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- Fréchet derivative of `sabotTarresPotential G β ε` at `t`:
`Dγ(t) = -(1 / 2) • (diag(e^{-t}) * schrodingerMatrix G β (γ t) * diag(e^t))`. -/
theorem hasFDerivAt_sabotTarresPotential (G : SimpleGraph V) (β : V → V → ℝ) (ε t : V → ℝ) :
    HasFDerivAt (sabotTarresPotential G β ε)
      ((-(1 / 2 : ℝ) • (Matrix.diagonal (fun i ↦ exp (-t i)) *
        schrodingerMatrix G β (sabotTarresPotential G β ε t) *
        Matrix.diagonal (fun i ↦ exp (t i)))).toLin'.toContinuousLinearMap) t := by
  classical
  set L := (-(1 / 2 : ℝ) • (Matrix.diagonal (fun i ↦ exp (-t i)) *
    schrodingerMatrix G β (sabotTarresPotential G β ε t) *
    Matrix.diagonal (fun i ↦ exp (t i)))).toLin'.toContinuousLinearMap
  rw [show L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp L by
    ext h i; rfl, hasFDerivAt_pi]
  intro i
  set s : (V → ℝ) → ℝ := fun u ↦ (∑ j, if G.Adj i j then β i j * exp (u j) else 0) + ε i
  have happ : HasFDerivAt (fun u : V → ℝ ↦ u i) (ContinuousLinearMap.proj (R := ℝ) i) t :=
    hasFDerivAt_apply i t
  have hL1 : HasFDerivAt (fun u : V → ℝ ↦ (1 / 2 : ℝ) * exp (-u i))
      (((1 / 2 : ℝ) * (-exp (-t i))) • ContinuousLinearMap.proj (R := ℝ) i) t := by
    have hd := ((hasDerivAt_exp (-t i)).comp_hasFDerivAt t happ.neg).const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) • exp (-t i) • -(ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : V ↦ ℝ) i) =
      ((1 / 2 : ℝ) * (-exp (-t i))) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i by
      ext h; simp [smul_eq_mul]; ring] at hd
  have hL2 : HasFDerivAt s (∑ j : V, if G.Adj i j then
      (β i j * exp (t j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j else 0) t := by
    refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).add_const (ε i)
    by_cases hij : G.Adj i j
    · simp only [hij, ↓reduceIte]
      have happj : HasFDerivAt (fun u : V → ℝ ↦ u j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) t := hasFDerivAt_apply j t
      have hd := ((hasDerivAt_exp (t j)).comp_hasFDerivAt t happj).const_mul (β i j)
      rwa [show β i j • exp (t j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j =
        (β i j * exp (t j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j by
        ext h; simp [smul_eq_mul]; ring] at hd
    · simp only [hij, ↓reduceIte]; exact hasFDerivAt_const 0 t
  have hprod := hL1.mul hL2
  rw [show (fun u : V → ℝ ↦ sabotTarresPotential G β ε u i) =
      fun u ↦ ((1 / 2 : ℝ) * exp (-u i)) * s u from funext fun u ↦ sabotTarresPotential_apply ..]
  refine hprod.congr_fderiv ?_
  ext h
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, add_apply, smul_apply, sum_apply]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    show Matrix.diagonal (fun k ↦ exp (t k)) *ᵥ h = fun k ↦ exp (t k) * h k from
      funext fun k ↦ Matrix.mulVec_diagonal (fun j ↦ exp (t j)) h k]
  simp only [Matrix.mulVec, dotProduct, schrodingerMatrix_def, Matrix.sub_apply]
  have hrhs : (∑ j : V, (Matrix.diagonal (fun k ↦ 2 * sabotTarresPotential G β ε t k) i j -
      adjWeightMatrix G β i j) * (exp (t j) * h j)) =
      s t * h i - ∑ j : V, if G.Adj i j then β i j * exp (t j) * h j else 0 := by
    rw [sum_eq_add_sum_subtype_ne i, Matrix.diagonal_apply_eq, adjWeightMatrix_apply_diag, sub_zero]
    have hoff : ∑ j : {j : V // j ≠ i},
        (Matrix.diagonal (fun k ↦ 2 * sabotTarresPotential G β ε t k) i j.1 -
          adjWeightMatrix G β i j.1) * (exp (t j.1) * h j.1) =
        -(∑ j : V, if G.Adj i j then β i j * exp (t j) * h j else 0) := by
      rw [sum_eq_add_sum_subtype_ne i,
        show (if G.Adj i i then β i i * exp (t i) * h i else 0) = 0 by simp, zero_add,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.diagonal_apply_ne _ j.2.symm, zero_sub, adjWeightMatrix_apply]
        split_ifs <;> ring
    have hexpc : exp (-t i) * exp (t i) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [hoff, sabotTarresPotential_apply,
      show 2 * ((1 / 2 : ℝ) * exp (-t i) * s t) * (exp (t i) * h i) =
        (exp (-t i) * exp (t i)) * (s t * h i) by ring, hexpc, one_mul]; ring
  rw [hrhs, show (∑ j : V, (if G.Adj i j then (β i j * exp (t j)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j else 0) h) =
      ∑ j : V, if G.Adj i j then β i j * exp (t j) * h j else 0 from
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [smul_eq_mul, mul_assoc]]
  change (1 / 2 : ℝ) * exp (-t i) * _ + s t * _ = -(1 / 2 : ℝ) * _; ring

private lemma horosphericalMarginalDensity_eq_jac_mul_gammaDensity (G : SimpleGraph V)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (t : V → ℝ) :
    let γ := sabotTarresPotential G β ε t; let H := schrodingerMatrix G β γ
    let J := -(1 / 2 : ℝ) • (Matrix.diagonal (fun i ↦ exp (-t i)) * H *
      Matrix.diagonal (fun i ↦ exp (t i)))
    |J.det| * gammaDensity (adjWeightMatrix G β) ε γ = horosphericalMarginalDensity G β ε t := by
  classical
  intro γ H J
  have hdet_pos := (posDef_schrodingerMatrix_sabotTarresPotential G hβsymm hβpos hε t).det_pos
  have hp1 : (∏ i : V, exp (-t i)) * (∏ i : V, exp (t i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← exp_add, neg_add_cancel, exp_zero]
  have hJdet : |J.det| = (1 / 2 : ℝ) ^ Fintype.card V * H.det := by
    have hd : J.det = (-(1 / 2 : ℝ)) ^ Fintype.card V * H.det := by
      rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
        show (∏ i : V, exp (-t i)) * H.det * (∏ i : V, exp (t i)) =
          ((∏ i : V, exp (-t i)) * (∏ i : V, exp (t i))) * H.det by ring, hp1, one_mul]
    rw [hd, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos hdet_pos]
  have hsqrtM : (∏ j : V, exp (-t j)) * √(horosphericalMatrix G β ε t).det = √H.det := by
    rw [horosphericalMatrix_eq_diag_mul_schrodinger G hβsymm ε t, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, show (∏ i : V, exp (t i)) * H.det * (∏ i : V, exp (t i)) =
        (∏ i : V, exp (t i)) ^ 2 * H.det by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (Finset.prod_nonneg fun _ _ ↦ exp_nonneg _), ← mul_assoc,
      hp1, one_mul]
  have hHs : H.IsSymm := isSymm_schrodingerMat (adjWeightMatrix_props G hβsymm hβpos).1 γ
  have hexp : -(1 / 2 : ℝ) * dotProduct (1 : V → ℝ) (H *ᵥ 1) -
        (1 / 2 : ℝ) * dotProduct ε (H⁻¹ *ᵥ ε) + ∑ i, ε i =
      -(1 / 2 : ℝ) * (∑ i, ∑ j, if G.Adj i j then β i j * (cosh (t i - t j) - 1) else 0) -
        ∑ i, ε i * (cosh (t i) - 1) := by
    set u : V → ℝ := fun i ↦ exp (t i)
    have hHu : H *ᵥ u = ε := schrodingerMatrix_mulVec_exp G β ε t
    have hqu : dotProduct (1 - u) (H *ᵥ (1 - u)) = dotProduct (fun i ↦ exp (-t i) - 1)
        (horosphericalMatrix G β ε t *ᵥ fun i ↦ exp (-t i) - 1) := by
      rw [horosphericalMatrix_eq_diag_mul_schrodinger G hβsymm ε t, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, show Matrix.diagonal (fun i ↦ exp (t i)) *ᵥ
          (fun i ↦ exp (-t i) - 1) = 1 - u from funext fun i ↦ by
            simp only [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.one_apply, u]
            rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero, mul_one]]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.sub_apply, Pi.one_apply, u]
        have h1 : (exp (-t i) - 1) * exp (t i) = 1 - exp (t i) := by
          rw [sub_mul, ← exp_add, neg_add_cancel, exp_zero, one_mul]
        rw [← mul_assoc, h1]
    have hsym_dot : dotProduct u (H *ᵥ 1) = dotProduct (1 : V → ℝ) (H *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec]
      conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hHs.apply i j]; ring
    have hex : dotProduct (1 - u) (H *ᵥ (1 - u)) =
        dotProduct (1 : V → ℝ) (H *ᵥ 1) - 2 * ∑ i, ε i + dotProduct ε u := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym_dot,
        show dotProduct (1 : V → ℝ) (H *ᵥ u) = ∑ i, ε i by simp [dotProduct, hHu],
        show dotProduct u (H *ᵥ u) = dotProduct ε u by rw [hHu, dotProduct_comm]]; ring
    rw [inv_mulVec_schrodingerMatrix_sabotTarresPotential G hβsymm hβpos hε t]
    linarith [half_dotProduct_exp_neg_sub_one_horosphericalMatrix G hβsymm ε t]
  rw [hJdet, horosphericalMarginalDensity_apply]; unfold gammaDensity
  rw [show schrodingerMat (adjWeightMatrix G β) γ = H from rfl, hexp]
  have hcoef : (1 / 2 : ℝ) ^ Fintype.card V * √(2 / π) ^ Fintype.card V =
      (√(2 * π) ^ Fintype.card V)⁻¹ := by rw [← mul_pow, half_sqrt_two_div_pi, inv_pow]
  have hdc : H.det * (√H.det)⁻¹ = √H.det := by
    conv_lhs => arg 1; rw [← mul_self_sqrt hdet_pos.le]
    rw [mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr hdet_pos).ne', mul_one]
  set E := exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, if G.Adj i j then
    β i j * (cosh (t i - t j) - 1) else 0) - ∑ i, ε i * (cosh (t i) - 1))
  linear_combination (H.det * (√H.det)⁻¹ * E) * hcoef +
    ((√(2 * π) ^ Fintype.card V)⁻¹ * E) * hdc - ((√(2 * π) ^ Fintype.card V)⁻¹ * E) * hsqrtM

private lemma lintegral_sabotTarres_cov (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (g : (V → ℝ) → ℝ≥0∞) :
    ∫⁻ γ in posDefCone (adjWeightMatrix G β), g γ =
      ∫⁻ t : V → ℝ, ENNReal.ofReal |(-(1 / 2 : ℝ) • (Matrix.diagonal (fun i ↦ exp (-t i)) *
        schrodingerMatrix G β (sabotTarresPotential G β ε t) *
        Matrix.diagonal (fun i ↦ exp (t i)))).det| * g (sabotTarresPotential G β ε t) := by
  have him : sabotTarresPotential G β ε '' Set.univ = posDefCone (adjWeightMatrix G β) := by
    rw [Set.image_univ, range_sabotTarresPotential G hβsymm hβpos hε]; rfl
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    (fun t _ ↦ (hasFDerivAt_sabotTarresPotential G β ε t).hasFDerivWithinAt)
    (sabotTarresPotential_injective G hβsymm hβpos hε).injOn g
  rw [him, Measure.restrict_univ] at hcov; rw [hcov]
  exact lintegral_congr fun t ↦ by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']

/-- Normalization of the `H^{2|2}` marginal `t`-density (`lintegral` form). -/
theorem lintegral_horosphericalMarginalDensity (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) :
    ∫⁻ t : V → ℝ, ENNReal.ofReal (horosphericalMarginalDensity G β ε t) = 1 := by
  obtain ⟨hBs, hBd, hBnn⟩ := adjWeightMatrix_props G hβsymm hβpos
  have h := (lintegral_gammaDensity_and_moment (Fintype.card V) rfl (adjWeightMatrix G β)
    hBs hBd hBnn ε ((supportGraph_adjWeightMatrix G hβsymm hβpos).symm ▸ hε)).1
  rw [lintegral_sabotTarres_cov G hβsymm hβpos hε] at h
  rw [← h]; exact lintegral_congr fun t ↦ by
    rw [← ENNReal.ofReal_mul (abs_nonneg _),
      horosphericalMarginalDensity_eq_jac_mul_gammaDensity G hβsymm hβpos hε t]

/-- Integrability of `horosphericalMarginalDensity`. -/
theorem integrable_horosphericalMarginalDensity (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) :
    Integrable (horosphericalMarginalDensity G β ε) volume :=
  integrable_of_lintegral_eq_one
    (continuous_horosphericalMarginalDensity G β ε).aestronglyMeasurable
    (horosphericalMarginalDensity_nonneg G β ε)
    (lintegral_horosphericalMarginalDensity G hβsymm hβpos hε)

/-- Normalization of the `H^{2|2}` marginal `t`-density: `∫ t, p(t) = 1`. -/
theorem integral_horosphericalMarginalDensity (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) :
    ∫ t : V → ℝ, horosphericalMarginalDensity G β ε t = 1 :=
  integral_eq_one_of_lintegral_eq_one (integrable_horosphericalMarginalDensity G hβsymm hβpos hε)
    (horosphericalMarginalDensity_nonneg G β ε)
    (lintegral_horosphericalMarginalDensity G hβsymm hβpos hε)

/-- Normalization of the `H^{2|2}` joint `(t, s)`-density (`lintegral` form). -/
theorem lintegral_horosphericalJointDensity (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) :
    ∫⁻ p : (V → ℝ) × (V → ℝ), ENNReal.ofReal (horosphericalJointDensity G β ε p.1 p.2) = 1 := by
  rw [Measure.volume_eq_prod, lintegral_prod
    (f := fun p : (V → ℝ) × (V → ℝ) ↦ ENNReal.ofReal (horosphericalJointDensity G β ε p.1 p.2))
    (ENNReal.measurable_ofReal.comp (measurable_horosphericalJointDensity G β ε)).aemeasurable]
  simp_rw [lintegral_horosphericalJointDensity_eq_marginal G hβsymm hβpos hε]
  exact lintegral_horosphericalMarginalDensity G hβsymm hβpos hε

/-- Integrability of `horosphericalJointDensity` on `(V → ℝ) × (V → ℝ)`. -/
theorem integrable_horosphericalJointDensity (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) :
    Integrable (fun p : (V → ℝ) × (V → ℝ) ↦ horosphericalJointDensity G β ε p.1 p.2) volume :=
  integrable_of_lintegral_eq_one (continuous_horosphericalJointDensity G β ε).aestronglyMeasurable
    (fun p ↦ horosphericalJointDensity_nonneg G hβsymm (fun _ _ h ↦ (hβpos _ _ h).le) hε.1 p.1 p.2)
    (lintegral_horosphericalJointDensity G hβsymm hβpos hε)

/-- Normalization of the `H^{2|2}` joint `(t, s)`-density: `∫ p, p_joint(p.1, p.2) = 1`. -/
theorem integral_horosphericalJointDensity (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) :
    ∫ p : (V → ℝ) × (V → ℝ), horosphericalJointDensity G β ε p.1 p.2 = 1 :=
  integral_eq_one_of_lintegral_eq_one (integrable_horosphericalJointDensity G hβsymm hβpos hε)
    (fun p ↦ horosphericalJointDensity_nonneg G hβsymm (fun _ _ h ↦ (hβpos _ _ h).le) hε.1 p.1 p.2)
    (lintegral_horosphericalJointDensity G hβsymm hβpos hε)

/-- Exponential moment identity (`lintegral` form): `E[exp (t y)] = 1` for every vertex `y`. -/
theorem lintegral_exp_mul_horosphericalMarginalDensity (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (y : V) :
    ∫⁻ t : V → ℝ, ENNReal.ofReal (exp (t y) * horosphericalMarginalDensity G β ε t) = 1 := by
  obtain ⟨hBs, hBd, hBnn⟩ := adjWeightMatrix_props G hβsymm hβpos
  have h := (lintegral_gammaDensity_and_moment (Fintype.card V) rfl (adjWeightMatrix G β)
    hBs hBd hBnn ε ((supportGraph_adjWeightMatrix G hβsymm hβpos).symm ▸ hε)).2 y
  rw [lintegral_sabotTarres_cov G hβsymm hβpos hε] at h
  rw [← h]; refine lintegral_congr fun t ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _),
    show ((schrodingerMat (adjWeightMatrix G β) (sabotTarresPotential G β ε t))⁻¹ *ᵥ ε) y =
      exp (t y) from congr_fun (inv_mulVec_schrodingerMatrix_sabotTarresPotential G hβsymm
        hβpos hε t) y]
  congr 1; rw [← horosphericalMarginalDensity_eq_jac_mul_gammaDensity G hβsymm hβpos hε t]; ring

/-- Integrability of `t ↦ exp (t y) * horosphericalMarginalDensity G β ε t`. -/
theorem integrable_exp_mul_horosphericalMarginalDensity (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (y : V) :
    Integrable (fun t : V → ℝ ↦ exp (t y) * horosphericalMarginalDensity G β ε t) volume :=
  integrable_of_lintegral_eq_one
    ((continuous_exp.comp (continuous_apply y)).mul
      (continuous_horosphericalMarginalDensity G β ε)).aestronglyMeasurable
    (fun t ↦ mul_nonneg (exp_nonneg _) (horosphericalMarginalDensity_nonneg G β ε t))
    (lintegral_exp_mul_horosphericalMarginalDensity G hβsymm hβpos hε y)

/-- Exponential moment identity: `∫ t, exp (t y) * horosphericalMarginalDensity G β ε t = 1`. -/
theorem integral_exp_mul_horosphericalMarginalDensity (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (y : V) :
    ∫ t : V → ℝ, exp (t y) * horosphericalMarginalDensity G β ε t = 1 :=
  integral_eq_one_of_lintegral_eq_one
    (integrable_exp_mul_horosphericalMarginalDensity G hβsymm hβpos hε y)
    (fun t ↦ mul_nonneg (exp_nonneg _) (horosphericalMarginalDensity_nonneg G β ε t))
    (lintegral_exp_mul_horosphericalMarginalDensity G hβsymm hβpos hε y)

end Normalization

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private theorem connected_top_fin_two : (⊤ : SimpleGraph (Fin 2)).Connected :=
  ⟨fun u v ↦ by
    rcases eq_or_ne u v with rfl | h
    · exact .refl _
    · exact SimpleGraph.Adj.reachable h⟩

/-- Positive witness: `singlePinning 0 1` is component-pinned on `⊤ : SimpleGraph (Fin 2)`. -/
theorem isComponentPinned_singlePinning_top_fin_two :
    IsComponentPinned (⊤ : SimpleGraph (Fin 2)) (singlePinning (0 : Fin 2) 1) :=
  isComponentPinned_singlePinning connected_top_fin_two 0 one_pos

/-- Sharpness witness: `singlePinning 0 0` is not component-pinned on `⊤ : SimpleGraph (Fin 2)`. -/
theorem not_isComponentPinned_singlePinning_zero_fin_two :
    ¬ IsComponentPinned (⊤ : SimpleGraph (Fin 2)) (singlePinning (0 : Fin 2) 0) := by
  intro h; obtain ⟨r, _, hrp⟩ := h.2 0; fin_cases r <;> simp at hrp

/-- Positive witness: normalization of `horosphericalMarginalDensity` on `⊤ : SimpleGraph (Fin 2)`.
-/
theorem integral_horosphericalMarginalDensity_top_fin_two :
    ∫ t : Fin 2 → ℝ, horosphericalMarginalDensity (⊤ : SimpleGraph (Fin 2))
      (fun _ _ ↦ (1 : ℝ)) (singlePinning (0 : Fin 2) 1) t = 1 :=
  integral_horosphericalMarginalDensity ⊤ (fun _ _ ↦ rfl) (fun _ _ _ ↦ one_pos)
    isComponentPinned_singlePinning_top_fin_two

/-- Positive witness: normalization of `horosphericalJointDensity` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem integral_horosphericalJointDensity_top_fin_two :
    ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), horosphericalJointDensity (⊤ : SimpleGraph (Fin 2))
      (fun _ _ ↦ (1 : ℝ)) (singlePinning (0 : Fin 2) 1) p.1 p.2 = 1 :=
  integral_horosphericalJointDensity ⊤ (fun _ _ ↦ rfl) (fun _ _ _ ↦ one_pos)
    isComponentPinned_singlePinning_top_fin_two

/-- Positive witness: exponential moment `E[exp (t y)] = 1` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem integral_exp_mul_horosphericalMarginalDensity_top_fin_two (y : Fin 2) :
    ∫ t : Fin 2 → ℝ, exp (t y) * horosphericalMarginalDensity (⊤ : SimpleGraph (Fin 2))
      (fun _ _ ↦ (1 : ℝ)) (singlePinning (0 : Fin 2) 1) t = 1 :=
  integral_exp_mul_horosphericalMarginalDensity ⊤ (fun _ _ ↦ rfl) (fun _ _ _ ↦ one_pos)
    isComponentPinned_singlePinning_top_fin_two y

end Witnesses

end PaperLib.ProbabilityTheory
