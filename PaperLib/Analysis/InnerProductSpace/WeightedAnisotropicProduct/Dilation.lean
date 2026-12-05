module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Anisotropic Dilations and Calderón–Torchinsky Homogeneous Gauges

Coordinatewise power dilation groups on Cartesian and finite `Lᵖ` products of real modules and
seminormed spaces, the diagonal infinitesimal Euler operator, anisotropically homogeneous
functionals, the explicit weighted anisotropic `ℓᵖ` gauge, and Calderón–Torchinsky's implicit
unit-sphere gauge with its sublevel characterization, supremum-gauge equivalence, and subadditivity.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NormedSpace.anisotropicDilate`, `PaperLib.NormedSpace.anisotropicDilateLM`,
  `PaperLib.NormedSpace.anisotropicDilateEquiv`, `PaperLib.NormedSpace.anisotropicDilateCLE`,
  `PaperLib.NormedSpace.anisotropicDilatePiLpCLM`,
  `PaperLib.NormedSpace.anisotropicDilatePiLpCLE`: coordinatewise anisotropic dilation groups as
  linear maps, equivalences, and continuous linear operators on products and finite `PiLp` spaces.
* `PaperLib.NormedSpace.anisotropicEulerOp`, `PaperLib.NormedSpace.anisotropicEulerOpLM`,
  `PaperLib.NormedSpace.IsAnisotropicHomogeneous`: diagonal Euler generator and degree-`d`
  anisotropic homogeneity predicate.
* `PaperLib.NormedSpace.weightedAnisotropicGauge`,
  `PaperLib.NormedSpace.calderonTorchinskyProfile`,
  `PaperLib.NormedSpace.calderonTorchinskyGauge`,
  `PaperLib.NormedSpace.calderonTorchinskyComparisonConst`: explicit weighted anisotropic `ℓᵖ`
  gauge, Calderón–Torchinsky unit-sphere profile, implicit gauge, and comparison constant.

## Main results

* `PaperLib.NormedSpace.norm_anisotropicDilatePiLpCLM_le`,
  `PaperLib.NormedSpace.norm_anisotropicDilatePiLpCLM_eq`: operator norm upper bound and exact
  formula on finite `PiLp` products.
* `PaperLib.NormedSpace.hasDerivAt_anisotropicDilate_coord`,
  `PaperLib.NormedSpace.hasDerivAt_anisotropicDilate_coord_euler`,
  `PaperLib.NormedSpace.hasDerivAt_anisotropicDilate_coord_one`: coordinatewise derivative and
  infinitesimal Euler differential equations along dilation orbits.
* `PaperLib.NormedSpace.existsUnique_calderonTorchinsky_radius`,
  `PaperLib.NormedSpace.calderonTorchinskyGauge_le_iff`,
  `PaperLib.NormedSpace.isAnisotropicHomogeneous_weightedAnisotropicGauge`,
  `PaperLib.NormedSpace.isAnisotropicHomogeneous_calderonTorchinskyGauge`: existence,
  uniqueness, sublevel characterization, and degree-`1` anisotropic homogeneity of both gauges.
* `PaperLib.NormedSpace.weightedAnisotropicGauge_top_le_calderonTorchinskyGauge`,
  `PaperLib.NormedSpace.calderonTorchinskyGauge_le_mul_weightedAnisotropicGauge_top`:
  two-sided equivalence between the Calderón–Torchinsky implicit gauge and the rescaled supremum
  gauge.
* `PaperLib.NormedSpace.calderonTorchinskyGauge_add_le`,
  `PaperLib.NormedSpace.calderonTorchinskyGauge_sub_le`:
  Calderón–Torchinsky subadditivity and triangle inequality for `1 ≤ a i` and `1 ≤ q i`, together
  with sharpness witnesses
  (`PaperLib.NormedSpace.not_isAnisotropicHomogeneous_l1_parabolic_fin_two`,
  `PaperLib.NormedSpace.calderonTorchinskyGauge_sublinear_exponent_counterexample`).

## References

* [A. P. Calderón and A. Torchinsky, *Parabolic maximal functions associated with a
  distribution*][calderon_torchinsky1975] (1975), Adv. in Math. 16(1), 1–64,
  doi:10.1016/0001-8708(75)90099-7.
* [A. P. Calderón and A. Torchinsky, *Parabolic maximal functions associated with a distribution,
  II*][calderon_torchinsky1977] (1977), Adv. in Math. 24(1), 101–171,
  doi:10.1016/s0001-8708(77)80016-9.
* [M. Bownik, *Anisotropic Hardy spaces and wavelets*][bownik2003] (2003), Mem. Amer. Math. Soc.
  164(781), doi:10.1090/memo/0781.
* [E. DiBenedetto, *Degenerate Parabolic Equations*][dibenedetto1993] (1993), Springer,
  doi:10.1007/978-1-4612-0895-2.
* [M. Ruzhansky and D. Suragan, *Hardy Inequalities on Homogeneous Groups*][ruzhansky_suragan2019]
  (2019), Springer, doi:10.1007/978-3-030-02895-4.
* [I. Chlebicka, P. Gwiazda, A. Świerczewska-Gwiazda, and A. Wróblewska-Kamińska, *Partial
  Differential Equations in Anisotropic Musielak-Orlicz Spaces*][chlebicka2021] (2021), Springer,
  doi:10.1007/978-3-030-88856-5.

## Tags

anisotropic dilation, Euler operator, anisotropic homogeneity, Calderón–Torchinsky gauge,
weighted product space
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace PaperLib.NormedSpace
section SMul
variable {ι : Type*} {E : ι → Type*} [∀ i, SMul ℝ (E i)]

/-- Coordinatewise anisotropic dilation `(δ_t^a x)_i = (t ^ a i) • x i` on `∀ i, E i`. -/
noncomputable def anisotropicDilate (a : ι → ℝ) (t : ℝ) (x : ∀ i, E i) : ∀ i, E i :=
  fun i ↦ (t ^ a i) • x i

/-- Explicit unfolding formula for `PaperLib.NormedSpace.anisotropicDilate`. -/
theorem anisotropicDilate_def (a : ι → ℝ) (t : ℝ) (x : ∀ i, E i) :
    anisotropicDilate a t x = fun i ↦ (t ^ a i) • x i := by rfl

/-- Coordinate evaluation `(δ_t^a x)_i = (t ^ a i) • x i` of `anisotropicDilate`. -/
@[simp, grind =] theorem anisotropicDilate_apply (a : ι → ℝ) (t : ℝ) (x : ∀ i, E i) (i : ι) :
    anisotropicDilate a t x i = (t ^ a i) • x i := by rfl
end SMul

section MulAction
variable {ι : Type*} {E : ι → Type*} [∀ i, MulAction ℝ (E i)]

/-- At unit scale `t = 1`, the anisotropic dilation acts as the identity. -/
@[simp] theorem anisotropicDilate_one (a : ι → ℝ) (x : ∀ i, E i) :
    anisotropicDilate a 1 x = x := by ext i; simp

/-- Multiplicative semigroup law `δ_{s * t}^a = δ_s^a ∘ δ_t^a` for `0 ≤ s` and `0 ≤ t`. -/
theorem anisotropicDilate_mul_of_nonneg (a : ι → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : ∀ i, E i) :
    anisotropicDilate a (s * t) x = anisotropicDilate a s (anisotropicDilate a t x) := by
  ext i; simp [Real.mul_rpow hs ht, mul_smul]

/-- Multiplicative group law `δ_{s * t}^a = δ_s^a ∘ δ_t^a` for positive scales `0 < s`, `0 < t`. -/
theorem anisotropicDilate_mul_of_pos (a : ι → ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : ∀ i, E i) :
    anisotropicDilate a (s * t) x = anisotropicDilate a s (anisotropicDilate a t x) :=
  anisotropicDilate_mul_of_nonneg a hs.le ht.le x

/-- Left inverse identity `δ_{t⁻¹}^a (δ_t^a x) = x` for `0 < t`. -/
theorem anisotropicDilate_inv_cancel_left (a : ι → ℝ) {t : ℝ} (ht : 0 < t) (x : ∀ i, E i) :
    anisotropicDilate a t⁻¹ (anisotropicDilate a t x) = x := by
  rw [← anisotropicDilate_mul_of_pos a (inv_pos.mpr ht) ht, inv_mul_cancel₀ ht.ne',
    anisotropicDilate_one]

/-- Right inverse identity `δ_t^a (δ_{t⁻¹}^a x) = x` for `0 < t`. -/
theorem anisotropicDilate_inv_cancel (a : ι → ℝ) {t : ℝ} (ht : 0 < t) (x : ∀ i, E i) :
    anisotropicDilate a t (anisotropicDilate a t⁻¹ x) = x := by
  rw [← anisotropicDilate_mul_of_pos a ht (inv_pos.mpr ht), mul_inv_cancel₀ ht.ne',
    anisotropicDilate_one]

/-- For `0 < t`, the anisotropic dilation `δ_t^a` is bijective on `∀ i, E i`. -/
theorem anisotropicDilate_bijective (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    Function.Bijective (anisotropicDilate (E := E) a t) :=
  ⟨Function.LeftInverse.injective (anisotropicDilate_inv_cancel_left a ht),
    Function.RightInverse.surjective (anisotropicDilate_inv_cancel a ht)⟩
end MulAction

section Module
variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]

/-- Anisotropic dilation fixes the origin `0` for every scale `t`. -/
@[simp] theorem anisotropicDilate_zero_right (a : ι → ℝ) (t : ℝ) :
    anisotropicDilate a t (0 : ∀ i, E i) = 0 := by ext i; simp

/-- When all dilation exponents are strictly positive, `δ_0^a = 0`. -/
theorem anisotropicDilate_zero_of_pos {a : ι → ℝ} (ha : ∀ i, 0 < a i) (x : ∀ i, E i) :
    anisotropicDilate a 0 x = 0 := by ext i; simp [Real.zero_rpow (ha i).ne']

/-- Additivity of `anisotropicDilate a t` in the vector argument. -/
theorem anisotropicDilate_add (a : ι → ℝ) (t : ℝ) (x y : ∀ i, E i) :
    anisotropicDilate a t (x + y) = anisotropicDilate a t x + anisotropicDilate a t y :=
  funext fun i ↦ smul_add (t ^ a i) (x i) (y i)

/-- `ℝ`-linearity (scalar homogeneity) of `anisotropicDilate a t` in the vector argument. -/
theorem anisotropicDilate_smul (a : ι → ℝ) (t c : ℝ) (x : ∀ i, E i) :
    anisotropicDilate a t (c • x) = c • anisotropicDilate a t x :=
  funext fun i ↦ smul_comm (t ^ a i) c (x i)

/-- The anisotropic dilation `δ_t^a` bundled as an `ℝ`-linear endomorphism of `∀ i, E i`. -/
noncomputable def anisotropicDilateLM (a : ι → ℝ) (t : ℝ) : (∀ i, E i) →ₗ[ℝ] (∀ i, E i) :=
  { toFun := anisotropicDilate a t, map_add' := anisotropicDilate_add a t,
    map_smul' := anisotropicDilate_smul a t }

/-- The underlying function of `anisotropicDilateLM a t` is `anisotropicDilate a t`. -/
theorem anisotropicDilateLM_def (a : ι → ℝ) (t : ℝ) :
    (anisotropicDilateLM a t : (∀ i, E i) → ∀ i, E i) = anisotropicDilate a t := by rfl

/-- Pointwise evaluation of `anisotropicDilateLM a t` agrees with `anisotropicDilate a t`. -/
@[simp, grind =] theorem anisotropicDilateLM_apply (a : ι → ℝ) (t : ℝ) (x : ∀ i, E i) :
    anisotropicDilateLM a t x = anisotropicDilate a t x := by rfl

/-- At `t = 1`, `anisotropicDilateLM a 1` is the identity linear map. -/
@[simp] theorem anisotropicDilateLM_one (a : ι → ℝ) :
    anisotropicDilateLM (E := E) a 1 = LinearMap.id := by ext x i; simp

/-- For `0 < t`, `δ_t^a` as an `ℝ`-linear automorphism of `∀ i, E i` with inverse `δ_{t⁻¹}^a`. -/
noncomputable def anisotropicDilateEquiv (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (∀ i, E i) ≃ₗ[ℝ] (∀ i, E i) where
  toLinearMap := anisotropicDilateLM a t
  invFun := anisotropicDilate a t⁻¹
  left_inv := anisotropicDilate_inv_cancel_left a ht
  right_inv := anisotropicDilate_inv_cancel a ht

/-- The underlying function of `anisotropicDilateEquiv a ht` is `anisotropicDilate a t`. -/
theorem anisotropicDilateEquiv_def (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (anisotropicDilateEquiv a ht : (∀ i, E i) → ∀ i, E i) = anisotropicDilate a t := by rfl

/-- Forward evaluation of `anisotropicDilateEquiv a ht` agrees with `anisotropicDilate a t`. -/
@[simp, grind =] theorem anisotropicDilateEquiv_apply (a : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (x : ∀ i, E i) : anisotropicDilateEquiv a ht x = anisotropicDilate a t x := by rfl

/-- Inverse evaluation of `anisotropicDilateEquiv a ht` agrees with `anisotropicDilate a t⁻¹`. -/
@[simp, grind =] theorem anisotropicDilateEquiv_symm_apply (a : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (x : ∀ i, E i) : (anisotropicDilateEquiv a ht).symm x = anisotropicDilate a t⁻¹ x := by rfl

/-- At `t = 1`, `anisotropicDilateEquiv a one_pos` is the identity linear equivalence. -/
@[simp] theorem anisotropicDilateEquiv_one (a : ι → ℝ) :
    anisotropicDilateEquiv (E := E) a one_pos = LinearEquiv.refl ℝ (∀ i, E i) := by ext x i; simp

/-- Composition of `anisotropicDilateEquiv` at positive scales `s, t > 0` multiplies scales. -/
theorem anisotropicDilateEquiv_trans (a : ι → ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (anisotropicDilateEquiv (E := E) a ht).trans (anisotropicDilateEquiv a hs) =
      anisotropicDilateEquiv a (mul_pos hs ht) := by
  ext x i; simp [Real.mul_rpow hs.le ht.le, mul_smul]
end Module

section AddCommGroup
variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Anisotropic dilation commutes with negation. -/
theorem anisotropicDilate_neg (a : ι → ℝ) (t : ℝ) (x : ∀ i, E i) :
    anisotropicDilate a t (-x) = -anisotropicDilate a t x := map_neg (anisotropicDilateLM a t) x

/-- Anisotropic dilation distributes over subtraction. -/
theorem anisotropicDilate_sub (a : ι → ℝ) (t : ℝ) (x y : ∀ i, E i) :
    anisotropicDilate a t (x - y) = anisotropicDilate a t x - anisotropicDilate a t y :=
  map_sub (anisotropicDilateLM a t) x y
end AddCommGroup

section TopologicalProduct
variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, TopologicalSpace (E i)] [∀ i, ContinuousConstSMul ℝ (E i)]

/-- For `0 < t`, `δ_t^a` as a product-topological `ℝ`-linear automorphism of `∀ i, E i`. -/
noncomputable def anisotropicDilateCLE (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (∀ i, E i) ≃L[ℝ] (∀ i, E i) where
  toLinearEquiv := anisotropicDilateEquiv a ht
  continuous_toFun := continuous_pi fun i ↦ (continuous_apply i).const_smul (t ^ a i)
  continuous_invFun := continuous_pi fun i ↦ (continuous_apply i).const_smul (t⁻¹ ^ a i)

/-- The underlying function of `anisotropicDilateCLE a ht` is `anisotropicDilate a t`. -/
theorem anisotropicDilateCLE_def (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (anisotropicDilateCLE a ht : (∀ i, E i) → ∀ i, E i) = anisotropicDilate a t := by rfl

/-- Forward evaluation of `anisotropicDilateCLE a ht` agrees with `anisotropicDilate a t`. -/
@[simp, grind =] theorem anisotropicDilateCLE_apply (a : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (x : ∀ i, E i) : anisotropicDilateCLE a ht x = anisotropicDilate a t x := by rfl

/-- Inverse evaluation of `anisotropicDilateCLE a ht` agrees with `anisotropicDilate a t⁻¹`. -/
@[simp, grind =] theorem anisotropicDilateCLE_symm_apply (a : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (x : ∀ i, E i) : (anisotropicDilateCLE a ht).symm x = anisotropicDilate a t⁻¹ x := by rfl

/-- At `t = 1`, `anisotropicDilateCLE a one_pos` is the identity continuous linear equivalence. -/
@[simp] theorem anisotropicDilateCLE_one (a : ι → ℝ) :
    anisotropicDilateCLE (E := E) a one_pos = ContinuousLinearEquiv.refl ℝ (∀ i, E i) := by
  ext x i; simp

/-- Composition of `anisotropicDilateCLE` at positive scales `s, t > 0` multiplies scales. -/
theorem anisotropicDilateCLE_trans (a : ι → ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (anisotropicDilateCLE (E := E) a ht).trans (anisotropicDilateCLE a hs) =
      anisotropicDilateCLE a (mul_pos hs ht) := by
  ext x i; simp [Real.mul_rpow hs.le ht.le, mul_smul]
end TopologicalProduct

section PiLpSeminormed
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

private lemma norm_toLp_anisotropicDilate_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → ℝ} {t M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ i, |t ^ a i| ≤ M) (x : PiLp p E) :
    ‖WithLp.toLp p (anisotropicDilate a t (WithLp.ofLp x))‖ ≤ M * ‖x‖ :=
  (PiLp.norm_mono (y := M • x) fun i ↦ by
    simp only [anisotropicDilate_apply, PiLp.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)).trans_eq
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM])

/-- Coordinatewise dilation `δ_t^a` as a continuous `ℝ`-linear map on `PiLp p E` (`1 ≤ p`). -/
noncomputable def anisotropicDilatePiLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ) (t : ℝ) :
    PiLp p E →L[ℝ] PiLp p E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp p (anisotropicDilate a t (WithLp.ofLp x))
      map_add' := fun x y ↦ PiLp.ext fun i ↦ smul_add (t ^ a i) (x i) (y i)
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ smul_comm (t ^ a i) c (x i) }
    (⨆ i, |t ^ a i|)
    (by
      exact norm_toLp_anisotropicDilate_le (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
        fun i ↦ le_ciSup (finite_range (fun j ↦ |t ^ a j|)).bddAbove i)

/-- Unfolding formula for `anisotropicDilatePiLpCLM` via `WithLp.toLp` and `anisotropicDilate`. -/
theorem anisotropicDilatePiLpCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ) (t : ℝ)
    (x : PiLp p E) :
    anisotropicDilatePiLpCLM p a t x = WithLp.toLp p (anisotropicDilate a t (WithLp.ofLp x)) := by
  rfl

/-- Coordinate evaluation of `anisotropicDilatePiLpCLM p a t` on `PiLp p E`. -/
@[simp, grind =] theorem anisotropicDilatePiLpCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ)
    (t : ℝ) (x : PiLp p E) (i : ι) : anisotropicDilatePiLpCLM p a t x i = (t ^ a i) • x i := by
  rfl

/-- At `t = 1`, `anisotropicDilatePiLpCLM p a 1` is the identity continuous linear map. -/
@[simp] theorem anisotropicDilatePiLpCLM_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ) :
    anisotropicDilatePiLpCLM (E := E) p a 1 = ContinuousLinearMap.id ℝ (PiLp p E) := by
  ext x i; simp

/-- Multiplicative composition law for `anisotropicDilatePiLpCLM` at positive scales `s, t > 0`. -/
theorem anisotropicDilatePiLpCLM_mul_of_pos (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    anisotropicDilatePiLpCLM (E := E) p a (s * t) =
      (anisotropicDilatePiLpCLM p a s).comp (anisotropicDilatePiLpCLM p a t) := by
  ext x i; simp [Real.mul_rpow hs.le ht.le, mul_smul]

/-- For `0 < t`, `δ_t^a` as a continuous `ℝ`-linear automorphism of `PiLp p E` (`1 ≤ p`). -/
noncomputable def anisotropicDilatePiLpCLE (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ)
    {t : ℝ} (ht : 0 < t) : PiLp p E ≃L[ℝ] PiLp p E :=
  ContinuousLinearEquiv.equivOfInverse
    (anisotropicDilatePiLpCLM p a t) (anisotropicDilatePiLpCLM p a t⁻¹)
    (fun x ↦ PiLp.ext fun i ↦ by
      simpa using congr_fun (anisotropicDilate_inv_cancel_left a ht (WithLp.ofLp x)) i)
    (fun x ↦ PiLp.ext fun i ↦ by
      simpa using congr_fun (anisotropicDilate_inv_cancel a ht (WithLp.ofLp x)) i)

/-- Unfolding formula for `anisotropicDilatePiLpCLE` via `anisotropicDilatePiLpCLM`. -/
theorem anisotropicDilatePiLpCLE_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (x : PiLp p E) :
    anisotropicDilatePiLpCLE p a ht x = anisotropicDilatePiLpCLM p a t x := by rfl

/-- Forward coordinate evaluation of `anisotropicDilatePiLpCLE p a ht`. -/
@[simp, grind =] theorem anisotropicDilatePiLpCLE_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (x : PiLp p E) (i : ι) :
    anisotropicDilatePiLpCLE p a ht x i = (t ^ a i) • x i := by rfl

/-- Inverse coordinate evaluation of `anisotropicDilatePiLpCLE p a ht`. -/
@[simp, grind =] theorem anisotropicDilatePiLpCLE_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (x : PiLp p E) (i : ι) :
    (anisotropicDilatePiLpCLE p a ht).symm x i = (t⁻¹ ^ a i) • x i := by rfl

/-- At `t = 1`, `anisotropicDilatePiLpCLE p a one_pos` is the identity automorphism. -/
@[simp] theorem anisotropicDilatePiLpCLE_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ) :
    anisotropicDilatePiLpCLE (E := E) p a one_pos = ContinuousLinearEquiv.refl ℝ (PiLp p E) := by
  ext x i; simp

/-- Composition of `anisotropicDilatePiLpCLE` at positive scales `s, t > 0` multiplies scales. -/
theorem anisotropicDilatePiLpCLE_trans (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (anisotropicDilatePiLpCLE (E := E) p a ht).trans (anisotropicDilatePiLpCLE p a hs) =
      anisotropicDilatePiLpCLE p a (mul_pos hs ht) := by
  ext x i; simp [Real.mul_rpow hs.le ht.le, mul_smul]

/-- Operator norm upper bound on `PiLp p E` (`1 ≤ p ≤ ∞`, `0 < t`): `‖δ_t^a‖ ≤ ⨆ i, t ^ a i`. -/
theorem norm_anisotropicDilatePiLpCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ)
    {t : ℝ} (ht : 0 < t) : ‖anisotropicDilatePiLpCLM (E := E) p a t‖ ≤ ⨆ i, t ^ a i :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.iSup_nonneg fun _ ↦ Real.rpow_nonneg ht.le _)
    (norm_toLp_anisotropicDilate_le (Real.iSup_nonneg fun _ ↦ Real.rpow_nonneg ht.le _) fun i ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg ht.le _)]
      exact le_ciSup (finite_range (fun j ↦ t ^ a j)).bddAbove i)
end PiLpSeminormed

section PiLpNormed
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, Nontrivial (E i)]

/-- Exact operator norm `‖δ_t^a‖ = ⨆ i, t ^ a i` on `PiLp p E` (`0 < t`, nontrivial `E i`). -/
theorem norm_anisotropicDilatePiLpCLM_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → ℝ)
    {t : ℝ} (ht : 0 < t) : ‖anisotropicDilatePiLpCLM (E := E) p a t‖ = ⨆ i, t ^ a i := by
  classical
  apply le_antisymm (norm_anisotropicDilatePiLpCLM_le p a ht)
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iSup_of_isEmpty]; exact norm_nonneg _
  · refine ciSup_le fun i₀ ↦ ?_
    obtain ⟨v, hv⟩ := exists_ne (0 : E i₀)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e : PiLp p E := PiLp.single p i₀ (‖v‖⁻¹ • v)
    have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hmap : anisotropicDilatePiLpCLM p a t e = (t ^ a i₀) • e := by
      ext j; simp only [anisotropicDilatePiLpCLM_apply, PiLp.smul_apply]
      rcases eq_or_ne j i₀ with rfl | hj
      · rfl
      · simp [e, Pi.single_eq_of_ne hj]
    have hbound := ContinuousLinearMap.le_opNorm (anisotropicDilatePiLpCLM p a t) e
    rwa [hmap, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _),
      he_norm, mul_one, mul_one] at hbound
end PiLpNormed

section Euler

/-- The diagonal anisotropic Euler operator `(A_a x)_i = a i • x i` generating `δ_t^a`. -/
def anisotropicEulerOp {ι : Type*} {E : ι → Type*} [∀ i, SMul ℝ (E i)]
    (a : ι → ℝ) (x : ∀ i, E i) : ∀ i, E i := fun i ↦ a i • x i

/-- Explicit unfolding formula for `PaperLib.NormedSpace.anisotropicEulerOp`. -/
theorem anisotropicEulerOp_def {ι : Type*} {E : ι → Type*} [∀ i, SMul ℝ (E i)]
    (a : ι → ℝ) (x : ∀ i, E i) : anisotropicEulerOp a x = fun i ↦ a i • x i := by rfl

/-- Coordinate evaluation `(A_a x)_i = a i • x i` of `anisotropicEulerOp`. -/
@[simp, grind =] theorem anisotropicEulerOp_apply {ι : Type*} {E : ι → Type*} [∀ i, SMul ℝ (E i)]
    (a : ι → ℝ) (x : ∀ i, E i) (i : ι) : anisotropicEulerOp a x i = a i • x i := by rfl

/-- The anisotropic Euler operator bundled as an `ℝ`-linear endomorphism of `∀ i, E i`. -/
def anisotropicEulerOpLM {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] (a : ι → ℝ) :
    (∀ i, E i) →ₗ[ℝ] (∀ i, E i) :=
  { toFun := anisotropicEulerOp a
    map_add' := fun x y ↦ funext fun i ↦ smul_add (a i) (x i) (y i)
    map_smul' := fun c x ↦ funext fun i ↦ smul_comm (a i) c (x i) }

/-- The underlying function of `anisotropicEulerOpLM a` is `anisotropicEulerOp a`. -/
theorem anisotropicEulerOpLM_def {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] (a : ι → ℝ) :
    (anisotropicEulerOpLM a : (∀ i, E i) → ∀ i, E i) = anisotropicEulerOp a := by rfl

/-- Pointwise evaluation of `anisotropicEulerOpLM a` agrees with `anisotropicEulerOp a`. -/
@[simp, grind =] theorem anisotropicEulerOpLM_apply {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] (a : ι → ℝ) (x : ∀ i, E i) :
    anisotropicEulerOpLM a x = anisotropicEulerOp a x := by rfl

/-- Coordinatewise derivative of the dilation orbit `t ↦ (δ_t^a x)_i` at `t₀ > 0`. -/
theorem hasDerivAt_anisotropicDilate_coord {ι : Type*} {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (a : ι → ℝ) (x : ∀ i, E i) {t₀ : ℝ} (ht₀ : 0 < t₀) (i : ι) :
    HasDerivAt (fun t ↦ anisotropicDilate a t x i) ((a i * t₀ ^ (a i - 1)) • x i) t₀ :=
  ((ContinuousLinearMap.toSpanSingleton ℝ (x i)).hasFDerivAt.comp t₀
    (Real.hasDerivAt_rpow_const (p := a i) (Or.inl ht₀.ne')).hasFDerivAt).congr_fderiv
    (by ext; simp [mul_smul])

/-- Infinitesimal Euler equation `(d/dt)|_{t₀} (δ_t^a x)_i = t₀⁻¹ • (A_a (δ_{t₀}^a x))_i`. -/
theorem hasDerivAt_anisotropicDilate_coord_euler {ι : Type*} {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (a : ι → ℝ) (x : ∀ i, E i) {t₀ : ℝ} (ht₀ : 0 < t₀) (i : ι) :
    HasDerivAt (fun t ↦ anisotropicDilate a t x i)
      (t₀⁻¹ • (anisotropicEulerOp a (anisotropicDilate a t₀ x) i)) t₀ := by
  convert hasDerivAt_anisotropicDilate_coord a x ht₀ i using 1
  simp only [anisotropicEulerOp_apply, anisotropicDilate_apply, smul_smul]
  congr 1; rw [Real.rpow_sub ht₀, Real.rpow_one]; field_simp

/-- At `t₀ = 1`, the derivative of the dilation orbit `t ↦ (δ_t^a x)_i` equals `(A_a x)_i`. -/
theorem hasDerivAt_anisotropicDilate_coord_one {ι : Type*} {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (a : ι → ℝ) (x : ∀ i, E i) (i : ι) :
    HasDerivAt (fun t ↦ anisotropicDilate a t x i) (anisotropicEulerOp a x i) 1 := by
  simpa [anisotropicEulerOp_apply] using hasDerivAt_anisotropicDilate_coord a x one_pos i
end Euler

section Homogeneous
variable {ι : Type*} {E : ι → Type*} [∀ i, SMul ℝ (E i)]

/-- Predicate that `f : (∀ i, E i) → ℝ` obeys `f (δ_t^a x) = t ^ d * f x` for all `t > 0`, `x`. -/
def IsAnisotropicHomogeneous (a : ι → ℝ) (d : ℝ) (f : (∀ i, E i) → ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ x, f (anisotropicDilate a t x) = t ^ d * f x

/-- Unfolding equivalence for `PaperLib.NormedSpace.IsAnisotropicHomogeneous`. -/
@[grind =] theorem isAnisotropicHomogeneous_iff {a : ι → ℝ} {d : ℝ} {f : (∀ i, E i) → ℝ} :
    IsAnisotropicHomogeneous a d f ↔
      ∀ ⦃t : ℝ⦄, 0 < t → ∀ x, f (anisotropicDilate a t x) = t ^ d * f x := Iff.rfl

/-- The zero functional is `a`-anisotropically homogeneous of every degree `d`. -/
theorem isAnisotropicHomogeneous_zero (a : ι → ℝ) (d : ℝ) :
    IsAnisotropicHomogeneous a d (0 : (∀ i, E i) → ℝ) := fun _ _ _ ↦ by simp

/-- Every constant functional is `a`-anisotropically homogeneous of degree `0`. -/
theorem isAnisotropicHomogeneous_const (a : ι → ℝ) (c : ℝ) :
    IsAnisotropicHomogeneous a 0 (Function.const (∀ i, E i) c) := fun _ _ _ ↦ by simp

/-- The sum of two degree-`d` `a`-anisotropically homogeneous functionals has degree `d`. -/
theorem IsAnisotropicHomogeneous.add {a : ι → ℝ} {d : ℝ} {f g : (∀ i, E i) → ℝ}
    (hf : IsAnisotropicHomogeneous a d f) (hg : IsAnisotropicHomogeneous a d g) :
    IsAnisotropicHomogeneous a d (f + g) := fun _ ht x ↦ by
  simp [Pi.add_apply, hf ht x, hg ht x, mul_add]

/-- A scalar multiple of a degree-`d` `a`-anisotropically homogeneous functional has degree `d`. -/
theorem IsAnisotropicHomogeneous.smul {a : ι → ℝ} {d : ℝ} {f : (∀ i, E i) → ℝ} (c : ℝ)
    (hf : IsAnisotropicHomogeneous a d f) : IsAnisotropicHomogeneous a d (c • f) := fun _ ht x ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hf ht x]; ring

/-- The product of `a`-anisotropically homogeneous functionals adds their degrees. -/
theorem IsAnisotropicHomogeneous.mul {a : ι → ℝ} {d₁ d₂ : ℝ} {f g : (∀ i, E i) → ℝ}
    (hf : IsAnisotropicHomogeneous a d₁ f) (hg : IsAnisotropicHomogeneous a d₂ g) :
    IsAnisotropicHomogeneous a (d₁ + d₂) (f * g) := fun _ ht x ↦ by
  simp only [Pi.mul_apply, hf ht x, hg ht x, Real.rpow_add ht]; ring

/-- Raising a nonnegative degree-`d` homogeneous functional to power `c` gives degree `c * d`. -/
theorem IsAnisotropicHomogeneous.rpow {a : ι → ℝ} {d : ℝ} {f : (∀ i, E i) → ℝ}
    (hf : IsAnisotropicHomogeneous a d f) (hnonneg : ∀ x, 0 ≤ f x) (c : ℝ) :
    IsAnisotropicHomogeneous a (c * d) (fun x ↦ f x ^ c) := fun _ ht x ↦ by
  dsimp only; rw [hf ht x, Real.mul_rpow (Real.rpow_nonneg ht.le _) (hnonneg x),
    ← Real.rpow_mul ht.le, mul_comm d c]
end Homogeneous

/-- Precomposing a degree-`d` homogeneous functional with `δ_s^a` (`s > 0`) preserves degree `d`. -/
theorem IsAnisotropicHomogeneous.comp_anisotropicDilate {ι : Type*} {E : ι → Type*}
    [∀ i, MulAction ℝ (E i)] {a : ι → ℝ} {d : ℝ} {f : (∀ i, E i) → ℝ}
    (hf : IsAnisotropicHomogeneous a d f) {s : ℝ} (hs : 0 < s) :
    IsAnisotropicHomogeneous a d (fun x ↦ f (anisotropicDilate a s x)) := fun t ht x ↦ by
  dsimp only; rw [← anisotropicDilate_mul_of_pos a hs ht, mul_comm s t,
    anisotropicDilate_mul_of_pos a ht hs, hf ht]
section ExplicitGauge

/-- Explicit `ℓᵖ` gauge `N_{p, w, a}(x) = ‖WithLp.toLp p (fun i ↦ w i * ‖x i‖ ^ (a i)⁻¹)‖`. -/
noncomputable def weightedAnisotropicGauge {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, Norm (E i)] (p : ℝ≥0∞) (w a : ι → ℝ) (x : ∀ i, E i) : ℝ :=
  ‖WithLp.toLp p (fun i ↦ w i * ‖x i‖ ^ (a i)⁻¹)‖

/-- Explicit unfolding formula for `PaperLib.NormedSpace.weightedAnisotropicGauge`. -/
@[grind =] theorem weightedAnisotropicGauge_def {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, Norm (E i)] (p : ℝ≥0∞) (w a : ι → ℝ) (x : ∀ i, E i) :
    weightedAnisotropicGauge p w a x = ‖WithLp.toLp p (fun i ↦ w i * ‖x i‖ ^ (a i)⁻¹)‖ := by rfl

/-- Nonnegativity of `weightedAnisotropicGauge`. -/
theorem weightedAnisotropicGauge_nonneg {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, Norm (E i)]
    (p : ℝ≥0∞) (w a : ι → ℝ) (x : ∀ i, E i) :
    0 ≤ weightedAnisotropicGauge p w a x := PiLp.norm_nonneg' _

/-- At the origin, `weightedAnisotropicGauge` vanishes when `0 < a i` for all `i`. -/
theorem weightedAnisotropicGauge_zero {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] (p : ℝ≥0∞) (w : ι → ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    weightedAnisotropicGauge p w a (0 : ∀ i, E i) = 0 := by
  have hzero : (fun i ↦ w i * ‖(0 : ∀ j, E j) i‖ ^ (a i)⁻¹) = 0 := by
    ext i; simp [Real.zero_rpow (inv_ne_zero (ha i).ne')]
  rw [weightedAnisotropicGauge_def, hzero]
  exact (equiv_lpPiLp_norm (0 : lp (fun _ : ι ↦ ℝ) p)).trans lp.norm_zero

/-- Symmetry `N_{p, w, a}(-x) = N_{p, w, a}(x)` of the explicit anisotropic gauge. -/
@[simp] theorem weightedAnisotropicGauge_neg {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] (p : ℝ≥0∞) (w a : ι → ℝ) (x : ∀ i, E i) :
    weightedAnisotropicGauge p w a (-x) = weightedAnisotropicGauge p w a x := by
  simp [weightedAnisotropicGauge_def]

/-- Separation of the explicit weighted anisotropic `ℓᵖ` gauge on products of normed spaces. -/
theorem weightedAnisotropicGauge_eq_zero_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (p : ℝ≥0∞) {w a : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (x : ∀ i, E i) :
    weightedAnisotropicGauge p w a x = 0 ↔ x = 0 := by
  let f : lp (fun _ : ι ↦ ℝ) p :=
    Equiv.lpPiLp.symm (WithLp.toLp p (fun i ↦ w i * ‖x i‖ ^ (a i)⁻¹))
  rw [weightedAnisotropicGauge_def,
    show ‖WithLp.toLp p (fun i ↦ w i * ‖x i‖ ^ (a i)⁻¹)‖ = ‖f‖ from equiv_lpPiLp_norm f,
    lp.norm_eq_zero_iff, lp.eq_zero_iff_coeFn_eq_zero]
  refine ⟨fun h ↦ funext fun i ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (congr_fun h i) with hwi | hxi
    · exact False.elim ((hw i).ne' hwi)
    · exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) (inv_ne_zero (ha i).ne')).mp hxi)
  · rintro rfl; ext i; simp [f, coe_equiv_lpPiLp_symm, Real.zero_rpow (inv_ne_zero (ha i).ne')]

/-- Exact degree-`1` scaling of `weightedAnisotropicGauge` for `0 ≤ t` (`p ≠ 0`, `0 < a i`). -/
theorem weightedAnisotropicGauge_anisotropicDilate {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : ℝ≥0∞} (hp : p ≠ 0) (w : ι → ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {t : ℝ} (ht : 0 ≤ t) (x : ∀ i, E i) :
    weightedAnisotropicGauge p w a (anisotropicDilate a t x) =
      t * weightedAnisotropicGauge p w a x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [anisotropicDilate_zero_of_pos ha, weightedAnisotropicGauge_zero p w ha, zero_mul]
  · have hcoord : (fun i ↦ w i * ‖anisotropicDilate a t x i‖ ^ (a i)⁻¹) =
        fun i ↦ t * (w i * ‖x i‖ ^ (a i)⁻¹) := by
      ext i; have hta : 0 ≤ t ^ a i := Real.rpow_nonneg ht_pos.le _
      rw [anisotropicDilate_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hta,
        Real.mul_rpow hta (norm_nonneg _), ← Real.rpow_mul ht_pos.le,
        mul_inv_cancel₀ (ha i).ne', Real.rpow_one]; ring
    let f : lp (fun _ : ι ↦ ℝ) p :=
      Equiv.lpPiLp.symm (WithLp.toLp p (fun i ↦ w i * ‖x i‖ ^ (a i)⁻¹))
    rw [weightedAnisotropicGauge_def, hcoord, weightedAnisotropicGauge_def]
    exact (equiv_lpPiLp_norm (t • f)).trans
      ((lp.norm_const_smul hp f).trans
        (by rw [Real.norm_of_nonneg ht_pos.le, ← equiv_lpPiLp_norm f]; rfl))

/-- Degree-`1` `a`-anisotropic homogeneity of `weightedAnisotropicGauge` (`p ≠ 0`, `0 < a i`). -/
theorem isAnisotropicHomogeneous_weightedAnisotropicGauge {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : ℝ≥0∞} (hp : p ≠ 0) (w : ι → ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    IsAnisotropicHomogeneous a 1 (weightedAnisotropicGauge (E := E) p w a) := fun _ ht x ↦ by
  rw [Real.rpow_one, weightedAnisotropicGauge_anisotropicDilate hp w ha ht.le x]
end ExplicitGauge

section CalderonTorchinsky

/-- Calderón–Torchinsky profile `Φ_{w, a, q}(x, ρ) = ∑ i, w i * (‖x i‖ / ρ ^ a i) ^ q i`. -/
noncomputable def calderonTorchinskyProfile {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, Norm (E i)] (w a q : ι → ℝ) (x : ∀ i, E i) (ρ : ℝ) : ℝ :=
  ∑ i, w i * (‖x i‖ / ρ ^ a i) ^ q i

/-- Evaluation formula for `PaperLib.NormedSpace.calderonTorchinskyProfile`. -/
@[simp, grind =] theorem calderonTorchinskyProfile_apply {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, Norm (E i)] (w a q : ι → ℝ) (x : ∀ i, E i) (ρ : ℝ) :
    calderonTorchinskyProfile w a q x ρ = ∑ i, w i * (‖x i‖ / ρ ^ a i) ^ q i := by rfl
section SeminormedProfile
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]

private lemma calderonTorchinskyProfile_eq_sum_neg_rpow (w a q : ι → ℝ) (x : ∀ i, E i)
    {ρ : ℝ} (hρ : 0 < ρ) :
    calderonTorchinskyProfile w a q x ρ =
      ∑ i, (w i * ‖x i‖ ^ q i) * ρ ^ (-(a i * q i)) :=
  Finset.sum_congr rfl fun i _ ↦ by
    have hρa : 0 < ρ ^ a i := Real.rpow_pos_of_pos hρ _
    rw [Real.div_rpow (norm_nonneg _) hρa.le, div_eq_mul_inv, mul_assoc,
      ← Real.rpow_neg hρa.le, ← Real.rpow_mul hρ.le, mul_neg]

/-- Continuity of `ρ ↦ Φ_{w, a, q}(x, ρ)` on `(0, ∞)`. -/
theorem continuousOn_calderonTorchinskyProfile (w a q : ι → ℝ) (x : ∀ i, E i) :
    ContinuousOn (calderonTorchinskyProfile w a q x) (Ioi 0) :=
  (continuousOn_finsetSum Finset.univ fun _ _ ↦
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ hρ ↦ Or.inl (ne_of_gt hρ))).congr
    fun _ hρ ↦ calderonTorchinskyProfile_eq_sum_neg_rpow w a q x hρ

/-- Strict decrease of `ρ ↦ Φ_{w, a, q}(x, ρ)` on `(0, ∞)` when `∃ i, 0 < ‖x i‖`. -/
theorem strictAntiOn_calderonTorchinskyProfile {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {x : ∀ i, E i} (hx : ∃ i, 0 < ‖x i‖) :
    StrictAntiOn (calderonTorchinskyProfile w a q x) (Ioi 0) := fun r hr s hs hrs ↦ by
  rw [calderonTorchinskyProfile_eq_sum_neg_rpow w a q x hr,
    calderonTorchinskyProfile_eq_sum_neg_rpow w a q x hs]
  obtain ⟨i₀, hi₀⟩ := hx
  exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hrs.le (neg_nonpos.mpr (mul_pos (ha i) (hq i)).le))
    (mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg hr hrs (neg_neg_of_pos (mul_pos (ha i₀) (hq i₀))))
      (mul_pos (hw i₀) (Real.rpow_pos_of_pos hi₀ _))⟩

/-- Blow-up `lim_{ρ → 0⁺} Φ_{w, a, q}(x, ρ) = +∞` when `∃ i, 0 < ‖x i‖`. -/
theorem tendsto_calderonTorchinskyProfile_nhdsWithin_zero_atTop {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {x : ∀ i, E i} (hx : ∃ i, 0 < ‖x i‖) :
    Tendsto (calderonTorchinskyProfile w a q x) (𝓝[>] 0) atTop := by
  obtain ⟨i₀, hi₀⟩ := hx
  have hterm : Tendsto
      (fun ρ : ℝ ↦ (w i₀ * ‖x i₀‖ ^ q i₀) * ρ ^ (-(a i₀ * q i₀))) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (mul_pos (hw i₀) (Real.rpow_pos_of_pos hi₀ (q i₀)))
      (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos (mul_pos (ha i₀) (hq i₀))))
  refine tendsto_atTop_mono' _ ?_ hterm
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [calderonTorchinskyProfile_eq_sum_neg_rpow w a q x hρ]
  exact Finset.single_le_sum (f := fun i ↦ (w i * ‖x i‖ ^ q i) * ρ ^ (-(a i * q i)))
    (fun i _ ↦ mul_nonneg (mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg (x i)) _))
      (Real.rpow_nonneg (le_of_lt hρ) _)) (Finset.mem_univ i₀)

/-- Decay `lim_{ρ → +∞} Φ_{w, a, q}(x, ρ) = 0` when `a i > 0` and `q i > 0`. -/
theorem tendsto_calderonTorchinskyProfile_atTop_nhds_zero {w a q : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) (x : ∀ i, E i) :
    Tendsto (calderonTorchinskyProfile w a q x) atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun ρ : ℝ ↦ ∑ i, (w i * ‖x i‖ ^ q i) * ρ ^ (-(a i * q i))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_rpow_neg_atTop (mul_pos (ha i) (hq i))).const_mul (w i * ‖x i‖ ^ q i)
  exact hsum.congr' ((eventually_gt_atTop 0).mono fun _ hρ ↦
    (calderonTorchinskyProfile_eq_sum_neg_rpow w a q x hρ).symm)

/-- Unique positive radius `ρ > 0` solving `Φ_{w, a, q}(x, ρ) = 1` when `∃ i, 0 < ‖x i‖`. -/
theorem existsUnique_calderonTorchinsky_radius {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {x : ∀ i, E i} (hx : ∃ i, 0 < ‖x i‖) :
    ∃! ρ : ℝ, 0 < ρ ∧ calderonTorchinskyProfile w a q x ρ = 1 := by
  obtain ⟨ρ, hρ_pos, hρ_eq⟩ := isPreconnected_Ioi.intermediate_value_Ioi
    (l₁ := atTop) (l₂ := 𝓝[>] (0 : ℝ)) (le_principal_iff.mpr (Ioi_mem_atTop 0)) inf_le_right
    (continuousOn_calderonTorchinskyProfile w a q x)
    (tendsto_calderonTorchinskyProfile_atTop_nhds_zero ha hq x)
    (tendsto_calderonTorchinskyProfile_nhdsWithin_zero_atTop hw ha hq hx)
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
  exact ⟨ρ, ⟨hρ_pos, hρ_eq⟩, fun ρ' ⟨hρ'_pos, hρ'_eq⟩ ↦
    (strictAntiOn_calderonTorchinskyProfile hw ha hq hx).injOn hρ'_pos hρ_pos
      (hρ'_eq.trans hρ_eq.symm)⟩
end SeminormedProfile

/-- Calderón–Torchinsky implicit gauge `ρ_{w, a, q}(x)`: `0` when all coordinate norms vanish, else
the positive root `ρ > 0` of `Φ_{w, a, q}(x, ρ) = 1`. -/
noncomputable def calderonTorchinskyGauge {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, Norm (E i)] (w a q : ι → ℝ) (x : ∀ i, E i) : ℝ := by
  classical
  exact if h : (∃ i, 0 < ‖x i‖) ∧ ∃ ρ : ℝ, 0 < ρ ∧ calderonTorchinskyProfile w a q x ρ = 1 then
    Classical.choose h.2 else 0

/-- Explicit unfolding formula for `PaperLib.NormedSpace.calderonTorchinskyGauge`. -/
theorem calderonTorchinskyGauge_def {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, Norm (E i)]
    (w a q : ι → ℝ) (x : ∀ i, E i) : calderonTorchinskyGauge w a q x = by
      classical
      exact if h : (∃ i, 0 < ‖x i‖) ∧ ∃ ρ : ℝ, 0 < ρ ∧ calderonTorchinskyProfile w a q x ρ = 1 then
        Classical.choose h.2 else 0 := by rfl
section SeminormedGauge
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-- `calderonTorchinskyGauge w a q x` vanishes whenever `‖x i‖ = 0` for every coordinate `i`. -/
theorem calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero (w a q : ι → ℝ)
    {x : ∀ i, E i} (hx : ∀ i, ‖x i‖ = 0) : calderonTorchinskyGauge w a q x = 0 := by
  classical
  have hnot : ¬ ∃ i, 0 < ‖x i‖ := fun ⟨i, hi⟩ ↦ hi.ne' (hx i)
  simp [calderonTorchinskyGauge_def, hnot]

/-- At the origin, `calderonTorchinskyGauge` vanishes. -/
@[simp] theorem calderonTorchinskyGauge_zero (w a q : ι → ℝ) :
    calderonTorchinskyGauge w a q (0 : ∀ i, E i) = 0 :=
  calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero w a q fun _ ↦ norm_zero

/-- Nonnegativity of `calderonTorchinskyGauge`. -/
theorem calderonTorchinskyGauge_nonneg (w a q : ι → ℝ) (x : ∀ i, E i) :
    0 ≤ calderonTorchinskyGauge w a q x := by
  classical rw [calderonTorchinskyGauge_def]; split_ifs with h
  · exact (Classical.choose_spec h.2).1.le
  · exact le_rfl

/-- `calderonTorchinskyGauge` depends on `x` only through the coordinate norms `i ↦ ‖x i‖`. -/
theorem calderonTorchinskyGauge_congr_norm (w a q : ι → ℝ) {x y : ∀ i, E i}
    (hxy : ∀ i, ‖x i‖ = ‖y i‖) :
    calderonTorchinskyGauge w a q x = calderonTorchinskyGauge w a q y := by
  have hprof : calderonTorchinskyProfile w a q x = calderonTorchinskyProfile w a q y :=
    funext fun _ ↦ by simp [hxy]
  have hex : (∃ i, 0 < ‖x i‖) ↔ (∃ i, 0 < ‖y i‖) := by simp [hxy]
  classical simp only [calderonTorchinskyGauge_def, hprof, hex]

/-- Symmetry `ρ_{w, a, q}(-x) = ρ_{w, a, q}(x)` of the Calderón–Torchinsky implicit gauge. -/
@[simp] theorem calderonTorchinskyGauge_neg (w a q : ι → ℝ) (x : ∀ i, E i) :
    calderonTorchinskyGauge w a q (-x) = calderonTorchinskyGauge w a q x :=
  calderonTorchinskyGauge_congr_norm w a q fun i ↦ norm_neg (x i)

private lemma calderonTorchinskyGauge_spec_of_exists_norm_pos {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {x : ∀ i, E i} (hx : ∃ i, 0 < ‖x i‖) :
    0 < calderonTorchinskyGauge w a q x ∧
      calderonTorchinskyProfile w a q x (calderonTorchinskyGauge w a q x) = 1 := by
  classical
  obtain ⟨ρ, hρ, _⟩ := existsUnique_calderonTorchinsky_radius hw ha hq hx
  have hcond : (∃ i, 0 < ‖x i‖) ∧ ∃ ρ : ℝ, 0 < ρ ∧ calderonTorchinskyProfile w a q x ρ = 1 :=
    ⟨hx, ρ, hρ⟩
  simp only [calderonTorchinskyGauge_def, hcond]; exact Classical.choose_spec hcond.2

/-- Strict positivity of `calderonTorchinskyGauge w a q x` when some coordinate has `0 < ‖x i‖`. -/
theorem calderonTorchinskyGauge_pos_of_exists_norm_pos {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {x : ∀ i, E i} (hx : ∃ i, 0 < ‖x i‖) : 0 < calderonTorchinskyGauge w a q x :=
  (calderonTorchinskyGauge_spec_of_exists_norm_pos hw ha hq hx).1

/-- Unit-sphere equation `Φ_{w, a, q}(x, ρ_{w, a, q}(x)) = 1` whenever `∃ i, 0 < ‖x i‖`. -/
theorem calderonTorchinskyProfile_gauge_eq_one {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {x : ∀ i, E i} (hx : ∃ i, 0 < ‖x i‖) :
    calderonTorchinskyProfile w a q x (calderonTorchinskyGauge w a q x) = 1 :=
  (calderonTorchinskyGauge_spec_of_exists_norm_pos hw ha hq hx).2

/-- Any positive solution `ρ > 0` of `Φ_{w, a, q}(x, ρ) = 1` equals `calderonTorchinskyGauge`. -/
theorem calderonTorchinskyGauge_eq_of_profile_eq_one {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {x : ∀ i, E i} {ρ : ℝ} (hρ : 0 < ρ) (heq : calderonTorchinskyProfile w a q x ρ = 1) :
    calderonTorchinskyGauge w a q x = ρ := by
  have hx : ∃ i, 0 < ‖x i‖ := by
    by_contra! hzero
    have h0 : ∀ i, ‖x i‖ = 0 := fun i ↦ le_antisymm (hzero i) (norm_nonneg _)
    have hprof0 : calderonTorchinskyProfile w a q x ρ = 0 := by simp [h0, Real.zero_rpow (hq _).ne']
    linarith
  obtain ⟨_, _, huniq⟩ := existsUnique_calderonTorchinsky_radius hw ha hq hx
  exact (huniq _ (calderonTorchinskyGauge_spec_of_exists_norm_pos hw ha hq hx)).trans
    (huniq _ ⟨hρ, heq⟩).symm

/-- Positivity characterization: `0 < calderonTorchinskyGauge w a q x` iff `∃ i, 0 < ‖x i‖`. -/
theorem calderonTorchinskyGauge_pos_iff {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) (x : ∀ i, E i) :
    0 < calderonTorchinskyGauge w a q x ↔ ∃ i, 0 < ‖x i‖ := by
  refine ⟨fun hpos ↦ ?_, calderonTorchinskyGauge_pos_of_exists_norm_pos hw ha hq⟩
  by_contra! hzero
  rw [calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero w a q
    (fun i ↦ le_antisymm (hzero i) (norm_nonneg _))] at hpos
  exact lt_irrefl 0 hpos

/-- Vanishing characterization: `calderonTorchinskyGauge w a q x = 0` iff `∀ i, ‖x i‖ = 0`. -/
theorem calderonTorchinskyGauge_eq_zero_iff_forall_norm_eq_zero {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) (x : ∀ i, E i) :
    calderonTorchinskyGauge w a q x = 0 ↔ ∀ i, ‖x i‖ = 0 :=
  ⟨fun h0 i ↦ by
    by_contra hne
    exact (calderonTorchinskyGauge_pos_of_exists_norm_pos hw ha hq
      ⟨i, lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)⟩).ne' h0,
   calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero w a q⟩

/-- Sublevel characterization `ρ_{w, a, q}(x) ≤ r ↔ Φ_{w, a, q}(x, r) ≤ 1` for `r > 0`. -/
theorem calderonTorchinskyGauge_le_iff {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    (x : ∀ i, E i) {r : ℝ} (hr : 0 < r) :
    calderonTorchinskyGauge w a q x ≤ r ↔ calderonTorchinskyProfile w a q x r ≤ 1 := by
  by_cases hx : ∃ i, 0 < ‖x i‖
  · obtain ⟨hg_pos, hg_eq⟩ := calderonTorchinskyGauge_spec_of_exists_norm_pos hw ha hq hx
    have hanti := strictAntiOn_calderonTorchinskyProfile hw ha hq hx
    rw [← hg_eq]; exact ⟨fun hle ↦ hanti.antitoneOn hg_pos hr hle, fun hle ↦ by
      by_contra! hlt; exact (hanti hr hg_pos hlt).not_ge hle⟩
  · push Not at hx; have h0 : ∀ i, ‖x i‖ = 0 := fun i ↦ le_antisymm (hx i) (norm_nonneg _)
    rw [calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero w a q h0]
    have hprof0 : calderonTorchinskyProfile w a q x r = 0 := by simp [h0, Real.zero_rpow (hq _).ne']
    rw [hprof0]; exact ⟨fun _ ↦ zero_le_one, fun _ ↦ hr.le⟩
end SeminormedGauge

/-- Separation of the Calderón–Torchinsky implicit gauge on products of normed spaces. -/
theorem calderonTorchinskyGauge_eq_zero_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) (x : ∀ i, E i) :
    calderonTorchinskyGauge w a q x = 0 ↔ x = 0 := by
  rw [calderonTorchinskyGauge_eq_zero_iff_forall_norm_eq_zero hw ha hq]
  exact ⟨fun h ↦ funext fun i ↦ norm_eq_zero.mp (h i), fun h i ↦ by simp [h]⟩
section HomogeneityAndComparison

/-- Exact degree-`1` scaling of `calderonTorchinskyGauge` for all nonnegative scales `0 ≤ t`. -/
theorem calderonTorchinskyGauge_anisotropicDilate {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {w a q : ι → ℝ} (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {t : ℝ} (ht : 0 ≤ t) (x : ∀ i, E i) :
    calderonTorchinskyGauge w a q (anisotropicDilate a t x) =
      t * calderonTorchinskyGauge w a q x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [anisotropicDilate_zero_of_pos ha, calderonTorchinskyGauge_zero, zero_mul]
  · by_cases hx : ∃ i, 0 < ‖x i‖
    · obtain ⟨hρ_pos, hρ_eq⟩ := calderonTorchinskyGauge_spec_of_exists_norm_pos hw ha hq hx
      refine calderonTorchinskyGauge_eq_of_profile_eq_one hw ha hq (mul_pos ht_pos hρ_pos) ?_
      rw [← hρ_eq, calderonTorchinskyProfile_apply, calderonTorchinskyProfile_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hta_pos : 0 < t ^ a i := Real.rpow_pos_of_pos ht_pos _
      rw [anisotropicDilate_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hta_pos,
        Real.mul_rpow ht_pos.le hρ_pos.le, mul_div_mul_left _ _ hta_pos.ne']
    · push Not at hx; have h0 : ∀ i, ‖x i‖ = 0 := fun i ↦ le_antisymm (hx i) (norm_nonneg _)
      rw [calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero w a q h0,
        calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero w a q
          (fun i ↦ by simp [norm_smul, h0 i]), mul_zero]

/-- The Calderón–Torchinsky implicit gauge is `a`-anisotropically homogeneous of degree `1`. -/
theorem isAnisotropicHomogeneous_calderonTorchinskyGauge {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {w a q : ι → ℝ} (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) :
    IsAnisotropicHomogeneous a 1 (calderonTorchinskyGauge (E := E) w a q) := fun _ ht x ↦ by
  rw [Real.rpow_one, calderonTorchinskyGauge_anisotropicDilate hw ha hq ht.le x]

/-- Comparison constant `C_{a, q}(ι)`: `1` if `IsEmpty ι`, else `|ι| ^ (min_i (a i * q i))⁻¹`. -/
noncomputable def calderonTorchinskyComparisonConst {ι : Type*} [Fintype ι] (a q : ι → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    (Fintype.card ι : ℝ) ^ (Finset.univ.inf' h (fun i ↦ a i * q i))⁻¹ else 1

/-- Explicit unfolding formula for `PaperLib.NormedSpace.calderonTorchinskyComparisonConst`. -/
theorem calderonTorchinskyComparisonConst_def {ι : Type*} [Fintype ι] (a q : ι → ℝ) :
    calderonTorchinskyComparisonConst a q =
      if h : (Finset.univ : Finset ι).Nonempty then
        (Fintype.card ι : ℝ) ^ (Finset.univ.inf' h (fun i ↦ a i * q i))⁻¹ else 1 := by rfl

/-- On an empty index type, `calderonTorchinskyComparisonConst a q` equals `1`. -/
@[simp] theorem calderonTorchinskyComparisonConst_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (a q : ι → ℝ) : calderonTorchinskyComparisonConst a q = 1 := by
  simp [calderonTorchinskyComparisonConst_def]

/-- `calderonTorchinskyComparisonConst a q` is at least `1` when `0 < a i` and `0 < q i`. -/
theorem one_le_calderonTorchinskyComparisonConst {ι : Type*} [Fintype ι]
    {a q : ι → ℝ} (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) :
    1 ≤ calderonTorchinskyComparisonConst a q := by
  rw [calderonTorchinskyComparisonConst_def]; split_ifs with h
  · rcases h with ⟨i₀, hi₀⟩; have : Nonempty ι := ⟨i₀⟩
    exact Real.one_le_rpow (by exact_mod_cast Fintype.card_pos)
      (inv_nonneg.mpr ((Finset.lt_inf'_iff ⟨i₀, hi₀⟩).mpr fun i _ ↦ mul_pos (ha i) (hq i)).le)
  · exact le_rfl

/-- Lower bound `M_{w, a, q}(x) ≤ calderonTorchinskyGauge w a q x` by the supremum gauge. -/
theorem weightedAnisotropicGauge_top_le_calderonTorchinskyGauge {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {w a q : ι → ℝ} (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) (x : ∀ i, E i) :
    weightedAnisotropicGauge ∞ (fun i ↦ w i ^ (a i * q i)⁻¹) a x ≤
      calderonTorchinskyGauge w a q x := by
  rw [weightedAnisotropicGauge_def, PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iSup_of_isEmpty]; exact calderonTorchinskyGauge_nonneg w a q x
  · refine ciSup_le fun i ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw i).le _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    by_cases hxi : 0 < ‖x i‖
    · obtain ⟨hρ_pos, hρ_eq⟩ := calderonTorchinskyGauge_spec_of_exists_norm_pos hw ha hq ⟨i, hxi⟩
      have hsingle : w i * (‖x i‖ / calderonTorchinskyGauge w a q x ^ a i) ^ q i ≤ 1 := by
        rw [← hρ_eq, calderonTorchinskyProfile_apply]
        exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le
          (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hρ_pos.le _)) _))
          (Finset.mem_univ i)
      rw [Real.div_rpow (norm_nonneg _) (Real.rpow_pos_of_pos hρ_pos _).le,
        ← Real.rpow_mul hρ_pos.le, mul_div_assoc',
        div_le_one (Real.rpow_pos_of_pos hρ_pos _)] at hsingle
      have haq_pos : 0 < a i * q i := mul_pos (ha i) (hq i)
      have hrpow := Real.rpow_le_rpow
        (mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _))
        hsingle (inv_nonneg.mpr haq_pos.le)
      rw [Real.mul_rpow (hw i).le (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hρ_pos.le,
        mul_inv_cancel₀ haq_pos.ne', Real.rpow_one,
        show q i * (a i * q i)⁻¹ = (a i)⁻¹ by have := (hq i).ne'; field_simp] at hrpow
      exact hrpow
    · rw [le_antisymm (not_lt.mp hxi) (norm_nonneg _),
        Real.zero_rpow (inv_ne_zero (ha i).ne'), mul_zero]
      exact calderonTorchinskyGauge_nonneg w a q x

/-- Upper bound `calderonTorchinskyGauge w a q x ≤ C_{a, q}(ι) * M_{w, a, q}(x)`. -/
theorem calderonTorchinskyGauge_le_mul_weightedAnisotropicGauge_top
    {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {w a q : ι → ℝ} (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) (x : ∀ i, E i) :
    calderonTorchinskyGauge w a q x ≤
      calderonTorchinskyComparisonConst a q *
        weightedAnisotropicGauge ∞ (fun i ↦ w i ^ (a i * q i)⁻¹) a x := by
  set M := weightedAnisotropicGauge ∞ (fun i ↦ w i ^ (a i * q i)⁻¹) a x
  set C := calderonTorchinskyComparisonConst a q
  have hC_ge_one : 1 ≤ C := one_le_calderonTorchinskyComparisonConst ha hq
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
  by_cases hx : ∃ i, 0 < ‖x i‖
  · obtain ⟨i₀, hi₀⟩ := hx
    have huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    have : Nonempty ι := ⟨i₀⟩
    have hM_coord : ∀ i, w i ^ (a i * q i)⁻¹ * ‖x i‖ ^ (a i)⁻¹ ≤ M := fun i ↦ by
      rw [show M = ⨆ j, ‖w j ^ (a j * q j)⁻¹ * ‖x j‖ ^ (a j)⁻¹‖ from
        PiLp.norm_eq_ciSup (WithLp.toLp ∞ (fun j ↦ w j ^ (a j * q j)⁻¹ * ‖x j‖ ^ (a j)⁻¹)),
        ← Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw i).le _)
          (Real.rpow_nonneg (norm_nonneg _) _))]
      exact le_ciSup (finite_range (fun j ↦ ‖w j ^ (a j * q j)⁻¹ * ‖x j‖ ^ (a j)⁻¹‖)).bddAbove i
    have hM_pos : 0 < M := lt_of_lt_of_le
      (mul_pos (Real.rpow_pos_of_pos (hw i₀) _) (Real.rpow_pos_of_pos hi₀ _)) (hM_coord i₀)
    have hCM_pos : 0 < C * M := mul_pos hC_pos hM_pos
    rw [calderonTorchinskyGauge_le_iff hw ha hq x hCM_pos, calderonTorchinskyProfile_apply]
    set γ := Finset.univ.inf' huniv (fun i ↦ a i * q i)
    have hγ_pos : 0 < γ := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ mul_pos (ha i) (hq i)
    have hcard_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hC_gamma : C ^ γ = Fintype.card ι := by
      rw [show C = (Fintype.card ι : ℝ) ^ γ⁻¹ by
        simp [C, calderonTorchinskyComparisonConst_def, huniv, γ],
        ← Real.rpow_mul hcard_pos.le, inv_mul_cancel₀ hγ_pos.ne', Real.rpow_one]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
    have haq_pos : 0 < a i * q i := mul_pos (ha i) (hq i)
    have hpow_le := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (hw i).le _) (Real.rpow_nonneg (norm_nonneg _) _))
      (hM_coord i) haq_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hw i).le, inv_mul_cancel₀ haq_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg _),
      show (a i)⁻¹ * (a i * q i) = q i by have := (ha i).ne'; field_simp] at hpow_le
    rw [Real.div_rpow (norm_nonneg _) (Real.rpow_pos_of_pos hCM_pos _).le,
      ← Real.rpow_mul hCM_pos.le, mul_div_assoc', Real.mul_rpow hC_pos.le hM_pos.le,
      div_eq_mul_inv, mul_inv, mul_comm (C ^ (a i * q i))⁻¹, ← mul_assoc]
    have hM_cancel : w i * ‖x i‖ ^ q i * (M ^ (a i * q i))⁻¹ ≤ 1 := by
      rwa [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hM_pos _)]
    have hC_inv_le : (C ^ (a i * q i))⁻¹ ≤ (Fintype.card ι : ℝ)⁻¹ :=
      inv_anti₀ hcard_pos (hC_gamma ▸ Real.rpow_le_rpow_of_exponent_le hC_ge_one
        (Finset.inf'_le (fun j ↦ a j * q j) (Finset.mem_univ i)))
    simpa using mul_le_mul hM_cancel hC_inv_le
      (inv_nonneg.mpr (Real.rpow_nonneg hC_pos.le _)) zero_le_one
  · push Not at hx
    rw [calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero w a q
      (fun i ↦ le_antisymm (hx i) (norm_nonneg _))]
    exact mul_nonneg hC_pos.le (weightedAnisotropicGauge_nonneg _ _ _ _)
end HomogeneityAndComparison

section Subadditivity
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]

private lemma norm_add_eq_of_norm_eq_zero_left {F : Type*} [SeminormedAddCommGroup F]
    {u v : F} (hu : ‖u‖ = 0) : ‖u + v‖ = ‖v‖ :=
  le_antisymm (by simpa [hu] using norm_add_le u v)
    (by simpa [norm_neg, hu] using norm_add_le (-u) (u + v))

private lemma rpow_div_sum_le {u r t a : ℝ} (hu : 0 ≤ u) (hr : 0 < r) (ht : 0 < t)
    (hrt : r ≤ t) (ha : 1 ≤ a) : u / t ^ a ≤ (r / t) * (u / r ^ a) := by
  have hr_pow : r ^ a ≤ r * t ^ (a - 1) := by
    conv_lhs => rw [show a = 1 + (a - 1) by ring]
    rw [Real.rpow_add hr, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrt (sub_nonneg.mpr ha)) hr.le
  have ht_split : t ^ a = t * t ^ (a - 1) := by
    conv_lhs => rw [show a = 1 + (a - 1) by ring]; rw [Real.rpow_add ht, Real.rpow_one]
  rw [show u / t ^ a = (r / t) * (u / (r * t ^ (a - 1))) by
    rw [ht_split]; field_simp [hr.ne', ht.ne', (Real.rpow_pos_of_pos ht (a - 1)).ne']]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hu (Real.rpow_pos_of_pos hr a) hr_pow) (div_nonneg hr.le ht.le)

/-- **Calderón–Torchinsky subadditivity**: `ρ(x + y) ≤ ρ(x) + ρ(y)` (`0 < w i`, `1 ≤ a i, q i`). -/
theorem calderonTorchinskyGauge_add_le {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 1 ≤ a i) (hq : ∀ i, 1 ≤ q i) (x y : ∀ i, E i) :
    calderonTorchinskyGauge w a q (x + y) ≤
      calderonTorchinskyGauge w a q x + calderonTorchinskyGauge w a q y := by
  have ha_pos : ∀ i, 0 < a i := fun i ↦ zero_lt_one.trans_le (ha i)
  have hq_pos : ∀ i, 0 < q i := fun i ↦ zero_lt_one.trans_le (hq i)
  by_cases hx : ∃ i, 0 < ‖x i‖
  · by_cases hy : ∃ i, 0 < ‖y i‖
    · set r := calderonTorchinskyGauge w a q x
      set s := calderonTorchinskyGauge w a q y
      obtain ⟨hr, hprof_x⟩ := calderonTorchinskyGauge_spec_of_exists_norm_pos hw ha_pos hq_pos hx
      obtain ⟨hs, hprof_y⟩ := calderonTorchinskyGauge_spec_of_exists_norm_pos hw ha_pos hq_pos hy
      have hrs : 0 < r + s := add_pos hr hs
      rw [calderonTorchinskyGauge_le_iff hw ha_pos hq_pos (x + y) hrs]
      set θ := r / (r + s)
      have hθ_nonneg : 0 ≤ θ := div_nonneg hr.le hrs.le
      have h1θ_eq : 1 - θ = s / (r + s) := by dsimp [θ]; field_simp; ring
      have h1θ_nonneg : 0 ≤ 1 - θ := h1θ_eq ▸ div_nonneg hs.le hrs.le
      have hterm : ∀ i, (‖(x + y) i‖ / (r + s) ^ a i) ^ q i ≤
          θ * (‖x i‖ / r ^ a i) ^ q i + (1 - θ) * (‖y i‖ / s ^ a i) ^ q i := fun i ↦ by
        have hrs_a_pos : 0 < (r + s) ^ a i := Real.rpow_pos_of_pos hrs _
        have hbase_le : ‖(x + y) i‖ / (r + s) ^ a i ≤
            θ * (‖x i‖ / r ^ a i) + (1 - θ) * (‖y i‖ / s ^ a i) :=
          (div_le_div_of_nonneg_right (norm_add_le (x i) (y i)) hrs_a_pos.le).trans
            ((add_div _ _ _).le.trans (add_le_add
              (rpow_div_sum_le (norm_nonneg _) hr hrs (le_add_of_nonneg_right hs.le) (ha i))
              (h1θ_eq ▸ rpow_div_sum_le (norm_nonneg _) hs hrs
                (le_add_of_nonneg_left hr.le) (ha i))))
        exact (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hrs_a_pos.le) hbase_le
            (hq_pos i).le).trans
          ((convexOn_rpow (hq i)).2 (div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hr _).le)
            (div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hs _).le)
            hθ_nonneg h1θ_nonneg (add_sub_cancel θ 1))
      refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (hw i).le).trans_eq ?_
      have hlin : ∑ i, w i * (θ * (‖x i‖ / r ^ a i) ^ q i + (1 - θ) * (‖y i‖ / s ^ a i) ^ q i) =
          θ * calderonTorchinskyProfile w a q x r +
            (1 - θ) * calderonTorchinskyProfile w a q y s := by
        simp only [calderonTorchinskyProfile_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlin, hprof_x, hprof_y]; ring
    · push Not at hy
      have hy0 : ∀ i, ‖y i‖ = 0 := fun i ↦ le_antisymm (hy i) (norm_nonneg _)
      have hxy : ∀ i, ‖(x + y) i‖ = ‖x i‖ := fun i ↦ by
        rw [Pi.add_apply, add_comm, norm_add_eq_of_norm_eq_zero_left (hy0 i)]
      rw [calderonTorchinskyGauge_congr_norm w a q hxy,
        calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero w a q hy0, add_zero]
  · push Not at hx
    have hx0 : ∀ i, ‖x i‖ = 0 := fun i ↦ le_antisymm (hx i) (norm_nonneg _)
    have hxy : ∀ i, ‖(x + y) i‖ = ‖y i‖ := fun i ↦ norm_add_eq_of_norm_eq_zero_left (hx0 i)
    rw [calderonTorchinskyGauge_congr_norm w a q hxy,
      calderonTorchinskyGauge_eq_zero_of_forall_norm_eq_zero w a q hx0, zero_add]

/-- Triangle inequality `ρ(x - z) ≤ ρ(x - y) + ρ(y - z)` when `0 < w i`, `1 ≤ a i`, `1 ≤ q i`. -/
theorem calderonTorchinskyGauge_sub_le {w a q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 1 ≤ a i) (hq : ∀ i, 1 ≤ q i) (x y z : ∀ i, E i) :
    calderonTorchinskyGauge w a q (x - z) ≤
      calderonTorchinskyGauge w a q (x - y) + calderonTorchinskyGauge w a q (y - z) := by
  simpa [sub_add_sub_cancel] using calderonTorchinskyGauge_add_le hw ha hq (x - y) (y - z)
end Subadditivity

end CalderonTorchinsky

section Witnesses

/-- Parabolic gauge `weightedAnisotropicGauge 1 ![1, 1] ![1, 2]` on `Fin 2 → ℝ` is degree-`1`
homogeneous for `a = ![1, 2]`. -/
theorem isAnisotropicHomogeneous_parabolic_fin_two :
    IsAnisotropicHomogeneous (![1, 2] : Fin 2 → ℝ) 1
      (weightedAnisotropicGauge (E := fun _ : Fin 2 ↦ ℝ) 1 ![1, 1] ![1, 2]) :=
  isAnisotropicHomogeneous_weightedAnisotropicGauge one_ne_zero ![1, 1] fun i ↦ by
    fin_cases i <;> norm_num

/-- Isotropic `ℓ¹` norm `x ↦ |x 0| + |x 1|` on `Fin 2 → ℝ` is not `![1, 2]`-homogeneous. -/
theorem not_isAnisotropicHomogeneous_l1_parabolic_fin_two (d : ℝ) :
    ¬ IsAnisotropicHomogeneous (![1, 2] : Fin 2 → ℝ) d (fun x : Fin 2 → ℝ ↦ |x 0| + |x 1|) := by
  intro hd
  have h1 := hd (t := 2) two_pos ![1, 0]
  have h2 := hd (t := 2) two_pos ![0, 1]
  simp only [anisotropicDilate_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1 h2
  norm_num at h1 h2; linarith

private lemma fin_two_ones_pos : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma fin_two_half_one_pos : ∀ i : Fin 2, 0 < (![1 / 2, 1] : Fin 2 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

/-- At `e₁ = ![1, 0]` on `Fin 2 → ℝ` with `w = q = ![1, 1]` and `a = ![1 / 2, 1]`, `ρ(e₁) = 1`. -/
theorem calderonTorchinskyGauge_sublinear_exponent_e1 :
    calderonTorchinskyGauge (![1, 1] : Fin 2 → ℝ) ![1 / 2, 1] ![1, 1]
      (![1, 0] : Fin 2 → ℝ) = 1 := by
  refine calderonTorchinskyGauge_eq_of_profile_eq_one fin_two_ones_pos fin_two_half_one_pos
    fin_two_ones_pos one_pos ?_
  rw [calderonTorchinskyProfile_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]; norm_num

/-- At `e₁ + e₁` on `Fin 2 → ℝ` with `w = q = ![1, 1]` and `a = ![1 / 2, 1]`, `ρ(e₁ + e₁) = 4`. -/
theorem calderonTorchinskyGauge_sublinear_exponent_two_e1 :
    calderonTorchinskyGauge (![1, 1] : Fin 2 → ℝ) ![1 / 2, 1] ![1, 1]
      ((![1, 0] : Fin 2 → ℝ) + ![1, 0]) = 4 := by
  refine calderonTorchinskyGauge_eq_of_profile_eq_one fin_two_ones_pos fin_two_half_one_pos
    fin_two_ones_pos (by norm_num : (0 : ℝ) < 4) ?_
  rw [calderonTorchinskyProfile_apply, Fin.sum_univ_two]
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  rw [show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num]
  norm_num

/-- Subadditivity fails when `a₁ = 1 / 2 < 1`: `ρ(e₁) + ρ(e₁) = 2 < 4 = ρ(e₁ + e₁)`. -/
theorem calderonTorchinskyGauge_sublinear_exponent_counterexample :
    calderonTorchinskyGauge (![1, 1] : Fin 2 → ℝ) ![1 / 2, 1] ![1, 1] (![1, 0] : Fin 2 → ℝ) +
      calderonTorchinskyGauge (![1, 1] : Fin 2 → ℝ) ![1 / 2, 1] ![1, 1] (![1, 0] : Fin 2 → ℝ) <
      calderonTorchinskyGauge (![1, 1] : Fin 2 → ℝ) ![1 / 2, 1] ![1, 1]
        ((![1, 0] : Fin 2 → ℝ) + ![1, 0]) := by
  rw [calderonTorchinskyGauge_sublinear_exponent_e1,
    calderonTorchinskyGauge_sublinear_exponent_two_e1]; norm_num

end Witnesses

end PaperLib.NormedSpace
