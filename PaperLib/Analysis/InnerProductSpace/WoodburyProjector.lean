module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Hilbert-Space Symmetric Woodbury Identities and Oblique Projector Asymptotics

Operator-theoretic Sherman–Morrison–Woodbury inversion and oblique `S⁻¹`-orthogonal projector
perturbation calculus on real Hilbert spaces `W`, `U₀`, `U₁`.

Given self-adjoint coercive `A : W →L[ℝ] W` (`α > 0`), `D : U₀ →L[ℝ] U₀` (`δ > 0`), bounded
`B₀ : U₀ →L[ℝ] W`, bounded-below `B₁ : U₁ →L[ℝ] W` (`β > 0`), and `κ > 0`, we establish:
1. Self-adjointness, coercivity, invertibility, the exact symmetric Woodbury identity
   `Z_κ⁻¹ = A⁻¹ - A⁻¹ ∘L B₀ ∘L Q_κ⁻¹ ∘L B₀† ∘L A⁻¹`, and `O(κ⁻¹)` operator-norm bounds for
   `Z_κ = A + κ⁻¹ • (B₀ ∘L D⁻¹ ∘L B₀†)` and `Q_κ = κ • D + B₀† ∘L A⁻¹ ∘L B₀`.
2. Coercivity of `B₁† ∘L S⁻¹ ∘L B₁` and idempotence, `S⁻¹`-symmetry, quadratic-form identities and
   positivity, and range/kernel absorption for `obliqueProjector SInv B₁ schurInv`.
3. Uniform `(κ * δ)`-coercivity of `R_κ = κ • D + B₀† ∘L A⁻¹ ∘L (1 - P₀) ∘L B₀`, the nested Schur
   Woodbury identity, exact perturbation formulas for `1 - P_κ` and
   `(1 - P_κ)† ∘L Z_κ⁻¹ ∘L (1 - P_κ)`, explicit `O(κ⁻²)` operator-norm bounds, and
   `Asymptotics.IsLittleO` asymptotics as `κ → ∞`.
4. A concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)` with `U₀ = U₁ = ℝ`.

## Main declarations

* `ContinuousLinearMap.adjoint_eq_self_of_isInverse`,
  `ContinuousLinearMap.opNorm_le_inv_of_coercive`, `ContinuousLinearMap.coercive_of_coercive_inv`,
  `ContinuousLinearMap.coercive_congr_of_bounded_below`
* `ContinuousLinearMap.woodburyPerturb`, `ContinuousLinearMap.woodburyCapacitance`,
  `ContinuousLinearMap.coercive_woodburyPerturb`,
  `ContinuousLinearMap.coercive_woodburyCapacitance`,
  `ContinuousLinearMap.ringInverse_woodburyPerturb_eq`,
  `ContinuousLinearMap.opNorm_ringInverse_woodburyPerturb_sub_le`
* `ContinuousLinearMap.obliqueProjector`, `ContinuousLinearMap.coercive_schurGram_of_coercive`,
  `ContinuousLinearMap.obliqueProjector_comp_self`,
  `ContinuousLinearMap.one_sub_obliqueProjector_comp_self`,
  `ContinuousLinearMap.comp_obliqueProjector_eq_adjoint_comp`,
  `ContinuousLinearMap.inner_one_add_obliqueProjector_SInv_one_sub`,
  `ContinuousLinearMap.inner_one_sub_obliqueProjector_SInv_nonneg`,
  `ContinuousLinearMap.obliqueProjector_comp_right`,
  `ContinuousLinearMap.one_sub_obliqueProjector_comp_right`
* `ContinuousLinearMap.woodburyReducedCapacitance`,
  `ContinuousLinearMap.woodburyReducedCapacitance_eq_sub`,
  `ContinuousLinearMap.coercive_woodburyReducedCapacitance`,
  `ContinuousLinearMap.ringInverse_schur_woodbury_eq`,
  `ContinuousLinearMap.one_sub_obliqueProjector_woodbury_eq`,
  `ContinuousLinearMap.projected_woodburyInv_eq`,
  `ContinuousLinearMap.projected_woodburyInv_ringInverse_eq`
* `ContinuousLinearMap.woodburyReducedCapacitance_inv_sub_eq`,
  `ContinuousLinearMap.opNorm_woodburyReducedCapacitance_inv_sub_le`,
  `ContinuousLinearMap.opNorm_projected_woodburyInv_sub_asymptotic_le`,
  `ContinuousLinearMap.isLittleO_projected_woodburyInv_sub_asymptotic`
* `ContinuousLinearMap.exists_nontrivial_woodbury_obliqueProjector_finTwo`
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

private lemma one_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →L[ℝ] Y) : (1 : Y →L[ℝ] Y) ∘L f = f :=
  id_comp f

private lemma comp_one {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →L[ℝ] Y) : f ∘L (1 : X →L[ℝ] X) = f :=
  comp_id f

/-! ### Coercive self-adjoint operators, inverses, and congruences -/

section CoerciveBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any right inverse of an `α`-coercive operator (`α > 0`) has operator norm at most `α⁻¹`. -/
theorem opNorm_le_inv_of_coercive {S SInv : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ) (hSR : S ∘L SInv = 1) : ‖SInv‖ ≤ α⁻¹ := by
  refine opNorm_le_bound SInv (inv_nonneg.mpr hα.le) fun x ↦ ?_
  have hlb := mul_norm_le_norm_apply_of_coercive S (by simpa using hcoer) (SInv x)
  have hSxy : S (SInv x) = x := by
    simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hSR x
  rw [hSxy] at hlb
  rwa [← div_eq_inv_mul, le_div_iff₀' hα]

/-- Any right inverse of a nonnegative-quadratic-form operator has nonnegative quadratic form. -/
theorem inner_nonneg_of_coercive_inv {S SInv : E →L[ℝ] E} {α : ℝ} (hα : 0 ≤ α)
    (hcoer : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ) (hSR : S ∘L SInv = 1) (x : E) :
    0 ≤ ⟪SInv x, x⟫_ℝ := by
  have hSxy : S (SInv x) = x := by
    simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hSR x
  calc (0 : ℝ) ≤ α * ‖SInv x‖ ^ 2 := mul_nonneg hα (sq_nonneg _)
    _ ≤ ⟪S (SInv x), SInv x⟫_ℝ := hcoer (SInv x)
    _ = ⟪SInv x, x⟫_ℝ := by rw [hSxy, real_inner_comm]

/-- Any right inverse of an `α`-coercive operator (`α > 0`) is uniformly coercive with constant
`α / (max ‖S‖ α) ^ 2 > 0` (which equals `α / ‖S‖ ^ 2` on every nontrivial space). -/
theorem coercive_of_coercive_inv {S SInv : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ) (hSR : S ∘L SInv = 1) (x : E) :
    (α / (max ‖S‖ α) ^ 2) * ‖x‖ ^ 2 ≤ ⟪SInv x, x⟫_ℝ := by
  set M : ℝ := max ‖S‖ α
  have hM_pos : 0 < M := lt_of_lt_of_le hα (le_max_right _ _)
  have hSxy : S (SInv x) = x := by
    simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hSR x
  have hx_le : ‖x‖ ≤ M * ‖SInv x‖ :=
    calc ‖x‖ = ‖S (SInv x)‖ := by rw [hSxy]
      _ ≤ ‖S‖ * ‖SInv x‖ := S.le_opNorm (SInv x)
      _ ≤ M * ‖SInv x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hx_sq : ‖x‖ ^ 2 ≤ M ^ 2 * ‖SInv x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg x) hx_le 2
  rw [show ⟪SInv x, x⟫_ℝ = ⟪S (SInv x), SInv x⟫_ℝ by rw [hSxy, real_inner_comm]]
  calc (α / M ^ 2) * ‖x‖ ^ 2 ≤ (α / M ^ 2) * (M ^ 2 * ‖SInv x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hx_sq (div_nonneg hα.le (sq_nonneg M))
    _ = α * ‖SInv x‖ ^ 2 := by field_simp [hM_pos.ne']
    _ ≤ ⟪S (SInv x), SInv x⟫_ℝ := hcoer (SInv x)
end CoerciveBounds

section CoerciveInverse
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Any right inverse of a self-adjoint bounded operator on a real Hilbert space is self-adjoint. -/
theorem adjoint_eq_self_of_isInverse {S SInv : E →L[ℝ] E} (hS : S.adjoint = S)
    (hSR : S ∘L SInv = 1) : SInv.adjoint = SInv := by
  have h1 : SInv.adjoint ∘L S = 1 := by
    rw [← hS, ← adjoint_comp, hSR, adjoint_one]
  exact left_inv_eq_right_inv h1 hSR

private lemma isUnit_of_real_coercive {S : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ) : IsUnit S :=
  isUnit_of_coercive S hα (by simpa using hcoer)

/-- Congruence `B† ∘L T ∘L B` preserves coercivity whenever `B` is bounded below. -/
theorem coercive_congr_of_bounded_below {T : F →L[ℝ] F} {B : E →L[ℝ] F} {c β : ℝ}
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hT : ∀ y : F, c * ‖y‖ ^ 2 ≤ ⟪T y, y⟫_ℝ)
    (hB : ∀ x : E, β * ‖x‖ ≤ ‖B x‖) (x : E) :
    (c * β ^ 2) * ‖x‖ ^ 2 ≤ ⟪(B.adjoint ∘L T ∘L B) x, x⟫_ℝ := by
  have hsq : β ^ 2 * ‖x‖ ^ 2 ≤ ‖B x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hβ (norm_nonneg x)) (hB x) 2
  calc (c * β ^ 2) * ‖x‖ ^ 2 = c * (β ^ 2 * ‖x‖ ^ 2) := by ring
    _ ≤ c * ‖B x‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hc
    _ ≤ ⟪T (B x), B x⟫_ℝ := hT (B x)
    _ = ⟪(B.adjoint ∘L T ∘L B) x, x⟫_ℝ := by simp only [comp_apply, adjoint_inner_left]

private lemma adjoint_ringInverse_of_coercive {S : E →L[ℝ] E} {α : ℝ}
    (hS : S.adjoint = S) (hα : 0 < α) (hcoer : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ) :
    (Ring.inverse S).adjoint = Ring.inverse S :=
  adjoint_eq_self_of_isInverse hS (Ring.mul_inverse_cancel S (isUnit_of_real_coercive hα hcoer))

private lemma inner_ringInverse_nonneg_of_coercive {S : E →L[ℝ] E} {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ) (x : E) :
    0 ≤ ⟪Ring.inverse S x, x⟫_ℝ :=
  inner_nonneg_of_coercive_inv hα.le hcoer
    (Ring.mul_inverse_cancel S (isUnit_of_real_coercive hα hcoer)) x
end CoerciveInverse

/-! ### Symmetric Woodbury perturbation, capacitance operator, and exact Woodbury identity -/

section WoodburyPerturbation
variable {W U₀ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]

/-- Symmetric Woodbury rank-updated operator `A + κ⁻¹ • (B₀ ∘L DInv ∘L B₀†)` on `W`. -/
def woodburyPerturb (A : W →L[ℝ] W) (DInv : U₀ →L[ℝ] U₀) (B₀ : U₀ →L[ℝ] W) (κ : ℝ) : W →L[ℝ] W :=
  A + κ⁻¹ • (B₀ ∘L DInv ∘L B₀.adjoint)

/-- Definitional formula for `ContinuousLinearMap.woodburyPerturb`. -/
theorem woodburyPerturb_def (A : W →L[ℝ] W) (DInv : U₀ →L[ℝ] U₀) (B₀ : U₀ →L[ℝ] W) (κ : ℝ) :
    woodburyPerturb A DInv B₀ κ = A + κ⁻¹ • (B₀ ∘L DInv ∘L B₀.adjoint) := rfl

@[simp, grind =]
theorem woodburyPerturb_apply (A : W →L[ℝ] W) (DInv : U₀ →L[ℝ] U₀) (B₀ : U₀ →L[ℝ] W) (κ : ℝ)
    (w : W) : woodburyPerturb A DInv B₀ κ w = A w + κ⁻¹ • B₀ (DInv (B₀.adjoint w)) := rfl

/-- Symmetric Woodbury capacitance operator `κ • D + B₀† ∘L AInv ∘L B₀` on `U₀`. -/
def woodburyCapacitance (D : U₀ →L[ℝ] U₀) (AInv : W →L[ℝ] W) (B₀ : U₀ →L[ℝ] W) (κ : ℝ) :
    U₀ →L[ℝ] U₀ :=
  κ • D + B₀.adjoint ∘L AInv ∘L B₀

/-- Definitional formula for `ContinuousLinearMap.woodburyCapacitance`. -/
theorem woodburyCapacitance_def (D : U₀ →L[ℝ] U₀) (AInv : W →L[ℝ] W) (B₀ : U₀ →L[ℝ] W) (κ : ℝ) :
    woodburyCapacitance D AInv B₀ κ = κ • D + B₀.adjoint ∘L AInv ∘L B₀ := rfl

@[simp, grind =]
theorem woodburyCapacitance_apply (D : U₀ →L[ℝ] U₀) (AInv : W →L[ℝ] W) (B₀ : U₀ →L[ℝ] W) (κ : ℝ)
    (u : U₀) : woodburyCapacitance D AInv B₀ κ u = κ • D u + B₀.adjoint (AInv (B₀ u)) := rfl

/-- Adjoint formula for `woodburyPerturb`. -/
theorem adjoint_woodburyPerturb (A : W →L[ℝ] W) (DInv : U₀ →L[ℝ] U₀) (B₀ : U₀ →L[ℝ] W) (κ : ℝ) :
    (woodburyPerturb A DInv B₀ κ).adjoint = woodburyPerturb A.adjoint DInv.adjoint B₀ κ := by
  simp only [woodburyPerturb_def, map_add, map_smul, adjoint_comp, adjoint_adjoint, comp_assoc]

/-- Adjoint formula for `woodburyCapacitance`. -/
theorem adjoint_woodburyCapacitance (D : U₀ →L[ℝ] U₀) (AInv : W →L[ℝ] W) (B₀ : U₀ →L[ℝ] W)
    (κ : ℝ) :
    (woodburyCapacitance D AInv B₀ κ).adjoint =
      woodburyCapacitance D.adjoint AInv.adjoint B₀ κ := by
  simp only [woodburyCapacitance_def, map_add, map_smul, adjoint_comp, adjoint_adjoint, comp_assoc]

/-- `woodburyPerturb A DInv B₀ κ` preserves the coercivity constant `α` of `A` for `κ > 0`. -/
theorem coercive_woodburyPerturb {A : W →L[ℝ] W} {DInv : U₀ →L[ℝ] U₀} (B₀ : U₀ →L[ℝ] W)
    {α κ : ℝ} (hκ : 0 < κ) (hA : ∀ w : W, α * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ)
    (hDInv : ∀ u : U₀, 0 ≤ ⟪DInv u, u⟫_ℝ) (w : W) :
    α * ‖w‖ ^ 2 ≤ ⟪woodburyPerturb A DInv B₀ κ w, w⟫_ℝ := by
  rw [woodburyPerturb_apply, inner_add_left, real_inner_smul_left, ← adjoint_inner_right B₀]
  linarith [hA w, mul_nonneg (inv_nonneg.mpr hκ.le) (hDInv (B₀.adjoint w))]

/-- Invertibility of `woodburyPerturb A DInv B₀ κ` for `α > 0`, `κ > 0`. -/
theorem isUnit_woodburyPerturb {A : W →L[ℝ] W} {DInv : U₀ →L[ℝ] U₀} (B₀ : U₀ →L[ℝ] W)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hA : ∀ w : W, α * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ)
    (hDInv : ∀ u : U₀, 0 ≤ ⟪DInv u, u⟫_ℝ) : IsUnit (woodburyPerturb A DInv B₀ κ) :=
  isUnit_of_real_coercive hα (coercive_woodburyPerturb B₀ hκ hA hDInv)

/-- Operator-norm bound `‖(woodburyPerturb A DInv B₀ κ)⁻¹‖ ≤ α⁻¹`. -/
theorem opNorm_ringInverse_woodburyPerturb_le {A : W →L[ℝ] W} {DInv : U₀ →L[ℝ] U₀}
    (B₀ : U₀ →L[ℝ] W) {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hA : ∀ w : W, α * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) (hDInv : ∀ u : U₀, 0 ≤ ⟪DInv u, u⟫_ℝ) :
    ‖Ring.inverse (woodburyPerturb A DInv B₀ κ)‖ ≤ α⁻¹ :=
  opNorm_le_inv_of_coercive hα (coercive_woodburyPerturb B₀ hκ hA hDInv)
    (Ring.mul_inverse_cancel _ (isUnit_woodburyPerturb B₀ hα hκ hA hDInv))

/-- `woodburyCapacitance D AInv B₀ κ` is `(κ * δ)`-coercive for `κ > 0`. -/
theorem coercive_woodburyCapacitance {D : U₀ →L[ℝ] U₀} {AInv : W →L[ℝ] W} (B₀ : U₀ →L[ℝ] W)
    {δ κ : ℝ} (hκ : 0 < κ) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hAInv : ∀ w : W, 0 ≤ ⟪AInv w, w⟫_ℝ) (u : U₀) :
    (κ * δ) * ‖u‖ ^ 2 ≤ ⟪woodburyCapacitance D AInv B₀ κ u, u⟫_ℝ := by
  rw [woodburyCapacitance_apply, inner_add_left, real_inner_smul_left, adjoint_inner_left]
  linarith [mul_assoc κ δ (‖u‖ ^ 2) ▸ mul_le_mul_of_nonneg_left (hD u) hκ.le, hAInv (B₀ u)]

/-- Invertibility of `woodburyCapacitance D AInv B₀ κ` for `δ > 0`, `κ > 0`. -/
theorem isUnit_woodburyCapacitance {D : U₀ →L[ℝ] U₀} {AInv : W →L[ℝ] W} (B₀ : U₀ →L[ℝ] W)
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hAInv : ∀ w : W, 0 ≤ ⟪AInv w, w⟫_ℝ) : IsUnit (woodburyCapacitance D AInv B₀ κ) :=
  isUnit_of_real_coercive (mul_pos hκ hδ) (coercive_woodburyCapacitance B₀ hκ hD hAInv)

/-- Operator-norm bound `‖(woodburyCapacitance D AInv B₀ κ)⁻¹‖ ≤ (κ * δ)⁻¹`. -/
theorem opNorm_ringInverse_woodburyCapacitance_le {D : U₀ →L[ℝ] U₀} {AInv : W →L[ℝ] W}
    (B₀ : U₀ →L[ℝ] W) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ) (hAInv : ∀ w : W, 0 ≤ ⟪AInv w, w⟫_ℝ) :
    ‖Ring.inverse (woodburyCapacitance D AInv B₀ κ)‖ ≤ (κ * δ)⁻¹ :=
  opNorm_le_inv_of_coercive (mul_pos hκ hδ) (coercive_woodburyCapacitance B₀ hκ hD hAInv)
    (Ring.mul_inverse_cancel _ (isUnit_woodburyCapacitance B₀ hδ hκ hD hAInv))

private lemma woodburyPerturb_comp_woodburyInv {A AInv : W →L[ℝ] W} {D DInv QInv : U₀ →L[ℝ] U₀}
    {B₀ : U₀ →L[ℝ] W} {κ : ℝ} (hκ : κ ≠ 0) (hAAInv : A ∘L AInv = 1) (hDInvD : DInv ∘L D = 1)
    (hQQInv : woodburyCapacitance D AInv B₀ κ ∘L QInv = 1) :
    woodburyPerturb A DInv B₀ κ ∘L (AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv) = 1 := by
  have hQ : B₀.adjoint ∘L AInv ∘L B₀ ∘L QInv = 1 - κ • (D ∘L QInv) := eq_sub_of_add_eq' <| by
    simpa only [woodburyCapacitance_def, add_comp, smul_comp, comp_assoc] using hQQInv
  calc woodburyPerturb A DInv B₀ κ ∘L (AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv)
      = (A ∘L AInv - (A ∘L AInv) ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv) +
          κ⁻¹ • (B₀ ∘L DInv ∘L B₀.adjoint ∘L AInv -
            B₀ ∘L DInv ∘L (B₀.adjoint ∘L AInv ∘L B₀ ∘L QInv) ∘L B₀.adjoint ∘L AInv) := by
        simp only [woodburyPerturb_def, add_comp, comp_sub, smul_comp, smul_sub, comp_assoc]; abel
    _ = (1 - B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv) +
          κ⁻¹ • (κ • (B₀ ∘L (DInv ∘L D) ∘L QInv ∘L B₀.adjoint ∘L AInv)) := by
        rw [hAAInv, one_comp, hQ]
        simp only [sub_comp, comp_sub, one_comp, smul_comp, comp_smul, comp_assoc, sub_sub_cancel]
    _ = 1 := by rw [hDInvD, one_comp, smul_smul, inv_mul_cancel₀ hκ, one_smul, sub_add_cancel]

private lemma woodburyInv_comp_woodburyPerturb {A AInv : W →L[ℝ] W} {D DInv QInv : U₀ →L[ℝ] U₀}
    {B₀ : U₀ →L[ℝ] W} {κ : ℝ} (hκ : κ ≠ 0) (hAInvA : AInv ∘L A = 1) (hDDInv : D ∘L DInv = 1)
    (hQInvQ : QInv ∘L woodburyCapacitance D AInv B₀ κ = 1) :
    (AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv) ∘L woodburyPerturb A DInv B₀ κ = 1 := by
  have hQ : QInv ∘L B₀.adjoint ∘L AInv ∘L B₀ = 1 - κ • (QInv ∘L D) := eq_sub_of_add_eq' <| by
    simpa only [woodburyCapacitance_def, comp_add, comp_smul, comp_assoc] using hQInvQ
  calc (AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv) ∘L woodburyPerturb A DInv B₀ κ
      = (AInv ∘L A - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L (AInv ∘L A)) +
          κ⁻¹ • (AInv ∘L B₀ ∘L DInv ∘L B₀.adjoint -
            AInv ∘L B₀ ∘L (QInv ∘L B₀.adjoint ∘L AInv ∘L B₀) ∘L DInv ∘L B₀.adjoint) := by
        simp only [woodburyPerturb_def, comp_add, sub_comp, comp_smul, smul_sub, comp_assoc]
    _ = (1 - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint) +
          κ⁻¹ • (κ • (AInv ∘L B₀ ∘L QInv ∘L (D ∘L DInv) ∘L B₀.adjoint)) := by
        rw [hAInvA, comp_one, hQ]
        simp only [sub_comp, comp_sub, one_comp, smul_comp, comp_smul, comp_assoc, sub_sub_cancel]
    _ = 1 := by rw [hDDInv, one_comp, smul_smul, inv_mul_cancel₀ hκ, one_smul, sub_add_cancel]

/-- **Hilbert-Space Symmetric Sherman–Morrison–Woodbury Identity**:
`(A + κ⁻¹ • (B₀ ∘L D⁻¹ ∘L B₀†))⁻¹ = A⁻¹ - A⁻¹ ∘L B₀ ∘L Q_κ⁻¹ ∘L B₀† ∘L A⁻¹`. -/
theorem ringInverse_woodburyPerturb_eq {A AInv : W →L[ℝ] W} {D DInv QInv : U₀ →L[ℝ] U₀}
    {B₀ : U₀ →L[ℝ] W} {κ : ℝ} (hκ : κ ≠ 0)
    (hAAInv : A ∘L AInv = 1) (hAInvA : AInv ∘L A = 1)
    (hDDInv : D ∘L DInv = 1) (hDInvD : DInv ∘L D = 1)
    (hQQInv : woodburyCapacitance D AInv B₀ κ ∘L QInv = 1)
    (hQInvQ : QInv ∘L woodburyCapacitance D AInv B₀ κ = 1) :
    Ring.inverse (woodburyPerturb A DInv B₀ κ) =
      AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv :=
  Ring.inverse_unit
    ⟨woodburyPerturb A DInv B₀ κ, AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv,
      woodburyPerturb_comp_woodburyInv hκ hAAInv hDInvD hQQInv,
      woodburyInv_comp_woodburyPerturb hκ hAInvA hDDInv hQInvQ⟩

/-- `O(κ⁻¹)` operator-norm bound on `Z_κ⁻¹ - A⁻¹` in terms of `‖AInv‖`, `‖B₀‖`, and `δ`. -/
theorem opNorm_woodburyInv_sub_le {AInv ZInv : W →L[ℝ] W} {D QInv : U₀ →L[ℝ] U₀}
    {B₀ : U₀ →L[ℝ] W} {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ) (hAInv : ∀ w : W, 0 ≤ ⟪AInv w, w⟫_ℝ)
    (hQQInv : woodburyCapacitance D AInv B₀ κ ∘L QInv = 1)
    (hZ : ZInv = AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv) :
    ‖ZInv - AInv‖ ≤ (‖AInv‖ ^ 2 * ‖B₀‖ ^ 2 / δ) / κ := by
  have hQ_norm : ‖QInv‖ ≤ (κ * δ)⁻¹ :=
    opNorm_le_inv_of_coercive (mul_pos hκ hδ) (coercive_woodburyCapacitance B₀ hκ hD hAInv) hQQInv
  rw [show ZInv - AInv = -(AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv) by rw [hZ]; abel, norm_neg]
  have hBadj : ‖B₀.adjoint‖ = ‖B₀‖ := ContinuousLinearMap.adjoint.norm_map B₀
  calc ‖AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv‖
      ≤ ‖AInv‖ * (‖B₀‖ * (‖QInv‖ * (‖B₀.adjoint‖ * ‖AInv‖))) :=
        (opNorm_comp_le _ _).trans <| by
          gcongr; exact (opNorm_comp_le _ _).trans <| by
            gcongr; exact (opNorm_comp_le _ _).trans <| by gcongr; exact opNorm_comp_le _ _
    _ ≤ ‖AInv‖ * (‖B₀‖ * ((κ * δ)⁻¹ * (‖B₀‖ * ‖AInv‖))) := by rw [hBadj]; gcongr
    _ = (‖AInv‖ ^ 2 * ‖B₀‖ ^ 2 / δ) / κ := by field_simp [hκ.ne', hδ.ne']

/-- Coercive `Ring.inverse` specialization of the `O(κ⁻¹)` bound on `Z_κ⁻¹ - A⁻¹`. -/
theorem opNorm_ringInverse_woodburyPerturb_sub_le {A : W →L[ℝ] W} {D : U₀ →L[ℝ] U₀}
    (B₀ : U₀ →L[ℝ] W) {α δ κ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hκ : 0 < κ)
    (hA : ∀ w : W, α * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ) :
    ‖Ring.inverse (woodburyPerturb A (Ring.inverse D) B₀ κ) - Ring.inverse A‖ ≤
      (‖B₀‖ ^ 2 / (α ^ 2 * δ)) / κ := by
  have huA := isUnit_of_real_coercive hα hA
  have huD := isUnit_of_real_coercive hδ hD
  have hAInv_nn := inner_ringInverse_nonneg_of_coercive hα hA
  have huQ := isUnit_woodburyCapacitance B₀ hδ hκ hD hAInv_nn
  have hZ := ringInverse_woodburyPerturb_eq hκ.ne'
    (Ring.mul_inverse_cancel A huA) (Ring.inverse_mul_cancel A huA)
    (Ring.mul_inverse_cancel D huD) (Ring.inverse_mul_cancel D huD)
    (Ring.mul_inverse_cancel _ huQ) (Ring.inverse_mul_cancel _ huQ)
  have hAnorm : ‖Ring.inverse A‖ ≤ α⁻¹ :=
    opNorm_le_inv_of_coercive hα hA (Ring.mul_inverse_cancel A huA)
  calc ‖Ring.inverse (woodburyPerturb A (Ring.inverse D) B₀ κ) - Ring.inverse A‖
      ≤ (‖Ring.inverse A‖ ^ 2 * ‖B₀‖ ^ 2 / δ) / κ :=
        opNorm_woodburyInv_sub_le hδ hκ hD hAInv_nn (Ring.mul_inverse_cancel _ huQ) hZ
    _ ≤ (α⁻¹ ^ 2 * ‖B₀‖ ^ 2 / δ) / κ := by gcongr
    _ = (‖B₀‖ ^ 2 / (α ^ 2 * δ)) / κ := by field_simp [hα.ne', hδ.ne', hκ.ne']
end WoodburyPerturbation

/-! ### Schur complements and oblique `S⁻¹`-orthogonal projector calculus -/

section ObliqueProjector
variable {W U₁ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁] [CompleteSpace U₁]

/-- Oblique `S⁻¹`-orthogonal projector `B₁ ∘L schurInv ∘L B₁† ∘L SInv` onto `ran(B₁)`. -/
def obliqueProjector (SInv : W →L[ℝ] W) (B₁ : U₁ →L[ℝ] W) (schurInv : U₁ →L[ℝ] U₁) : W →L[ℝ] W :=
  B₁ ∘L schurInv ∘L B₁.adjoint ∘L SInv

/-- Definitional formula for `ContinuousLinearMap.obliqueProjector`. -/
theorem obliqueProjector_def (SInv : W →L[ℝ] W) (B₁ : U₁ →L[ℝ] W) (schurInv : U₁ →L[ℝ] U₁) :
    obliqueProjector SInv B₁ schurInv = B₁ ∘L schurInv ∘L B₁.adjoint ∘L SInv := rfl

@[simp, grind =]
theorem obliqueProjector_apply (SInv : W →L[ℝ] W) (B₁ : U₁ →L[ℝ] W) (schurInv : U₁ →L[ℝ] U₁)
    (w : W) : obliqueProjector SInv B₁ schurInv w = B₁ (schurInv (B₁.adjoint (SInv w))) := rfl

/-- Adjoint formula for `obliqueProjector`. -/
theorem adjoint_obliqueProjector (SInv : W →L[ℝ] W) (B₁ : U₁ →L[ℝ] W) (schurInv : U₁ →L[ℝ] U₁) :
    (obliqueProjector SInv B₁ schurInv).adjoint =
      SInv.adjoint ∘L B₁ ∘L schurInv.adjoint ∘L B₁.adjoint := by
  simp only [obliqueProjector_def, adjoint_comp, adjoint_adjoint, comp_assoc]

/-- Coercivity of `B₁† ∘L SInv ∘L B₁` for `α`-coercive `S` (`S ∘L SInv = 1`) and `β`-bounded-below
`B₁`. -/
theorem coercive_schurGram_of_coercive {S SInv : W →L[ℝ] W} {B₁ : U₁ →L[ℝ] W} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hS : ∀ w : W, α * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ)
    (hSR : S ∘L SInv = 1) (hB₁ : ∀ u : U₁, β * ‖u‖ ≤ ‖B₁ u‖) (u : U₁) :
    (α / (max ‖S‖ α) ^ 2 * β ^ 2) * ‖u‖ ^ 2 ≤ ⟪(B₁.adjoint ∘L SInv ∘L B₁) u, u⟫_ℝ :=
  coercive_congr_of_bounded_below (div_nonneg hα.le (sq_nonneg _)) hβ.le
    (coercive_of_coercive_inv hα hS hSR) hB₁ u

/-- Invertibility of `B₁† ∘L SInv ∘L B₁` for `α`-coercive `S` and `β`-bounded-below `B₁`. -/
theorem isUnit_schurGram_of_coercive {S SInv : W →L[ℝ] W} {B₁ : U₁ →L[ℝ] W} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hS : ∀ w : W, α * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ)
    (hSR : S ∘L SInv = 1) (hB₁ : ∀ u : U₁, β * ‖u‖ ≤ ‖B₁ u‖) :
    IsUnit (B₁.adjoint ∘L SInv ∘L B₁) := by
  have hM_pos : 0 < max ‖S‖ α := lt_of_lt_of_le hα (le_max_right _ _)
  exact isUnit_of_real_coercive (by positivity) (coercive_schurGram_of_coercive hα hβ hS hSR hB₁)

section ProjectorAlgebra
variable {SInv : W →L[ℝ] W} {B₁ : U₁ →L[ℝ] W} {schurInv : U₁ →L[ℝ] U₁}

/-- Idempotence of the oblique projector: `P ∘L P = P`. -/
theorem obliqueProjector_comp_self (hschur : schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁) = 1) :
    obliqueProjector SInv B₁ schurInv ∘L obliqueProjector SInv B₁ schurInv =
      obliqueProjector SInv B₁ schurInv := by
  calc obliqueProjector SInv B₁ schurInv ∘L obliqueProjector SInv B₁ schurInv
      = B₁ ∘L (schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁)) ∘L schurInv ∘L B₁.adjoint ∘L SInv := by
        simp only [obliqueProjector_def, comp_assoc]
    _ = obliqueProjector SInv B₁ schurInv := by rw [hschur, one_comp, obliqueProjector_def]

/-- Complementary idempotence: `(1 - P) ∘L (1 - P) = 1 - P`. -/
theorem one_sub_obliqueProjector_comp_self (hschur : schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁) = 1) :
    (1 - obliqueProjector SInv B₁ schurInv) ∘L (1 - obliqueProjector SInv B₁ schurInv) =
      1 - obliqueProjector SInv B₁ schurInv := by
  simp only [sub_comp, comp_sub, one_comp, comp_one, obliqueProjector_comp_self hschur]; abel

/-- Orthogonality of complementary projections: `P ∘L (1 - P) = 0`. -/
theorem obliqueProjector_comp_one_sub (hschur : schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁) = 1) :
    obliqueProjector SInv B₁ schurInv ∘L (1 - obliqueProjector SInv B₁ schurInv) = 0 := by
  rw [comp_sub, comp_one, obliqueProjector_comp_self hschur, sub_self]

/-- Orthogonality of complementary projections: `(1 - P) ∘L P = 0`. -/
theorem one_sub_comp_obliqueProjector (hschur : schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁) = 1) :
    (1 - obliqueProjector SInv B₁ schurInv) ∘L obliqueProjector SInv B₁ schurInv = 0 := by
  rw [sub_comp, one_comp, obliqueProjector_comp_self hschur, sub_self]

/-- `SInv`-symmetry of the oblique projector: `SInv ∘L P = P† ∘L SInv`. -/
theorem comp_obliqueProjector_eq_adjoint_comp (hSInv : SInv.adjoint = SInv)
    (hschurAdj : schurInv.adjoint = schurInv) :
    SInv ∘L obliqueProjector SInv B₁ schurInv =
      (obliqueProjector SInv B₁ schurInv).adjoint ∘L SInv := by
  rw [adjoint_obliqueProjector, hSInv, hschurAdj, obliqueProjector_def]; simp only [comp_assoc]

/-- `SInv`-symmetry of `1 - P`: `SInv ∘L (1 - P) = (1 - P)† ∘L SInv`. -/
theorem comp_one_sub_obliqueProjector_eq_adjoint_comp (hSInv : SInv.adjoint = SInv)
    (hschurAdj : schurInv.adjoint = schurInv) :
    SInv ∘L (1 - obliqueProjector SInv B₁ schurInv) =
      (1 - obliqueProjector SInv B₁ schurInv).adjoint ∘L SInv := by
  rw [comp_sub, comp_one, map_sub, adjoint_one, sub_comp, one_comp,
    comp_obliqueProjector_eq_adjoint_comp hSInv hschurAdj]

/-- Reduced quadratic operator identity `(1 - P)† ∘L SInv ∘L (1 - P) = SInv ∘L (1 - P)`. -/
theorem adjoint_one_sub_obliqueProjector_comp_SInv_comp (hSInv : SInv.adjoint = SInv)
    (hschurAdj : schurInv.adjoint = schurInv)
    (hschur : schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁) = 1) :
    (1 - obliqueProjector SInv B₁ schurInv).adjoint ∘L SInv ∘L
        (1 - obliqueProjector SInv B₁ schurInv) =
      SInv ∘L (1 - obliqueProjector SInv B₁ schurInv) := by
  rw [← comp_assoc, ← comp_one_sub_obliqueProjector_eq_adjoint_comp hSInv hschurAdj,
    comp_assoc, one_sub_obliqueProjector_comp_self hschur]

/-- `SInv`-orthogonality of `P` and `1 - P`: `P† ∘L SInv ∘L (1 - P) = 0`. -/
theorem adjoint_obliqueProjector_comp_SInv_comp_one_sub (hSInv : SInv.adjoint = SInv)
    (hschurAdj : schurInv.adjoint = schurInv)
    (hschur : schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁) = 1) :
    (obliqueProjector SInv B₁ schurInv).adjoint ∘L SInv ∘L
        (1 - obliqueProjector SInv B₁ schurInv) = 0 := by
  rw [← comp_assoc, ← comp_obliqueProjector_eq_adjoint_comp hSInv hschurAdj,
    comp_assoc, obliqueProjector_comp_one_sub hschur, comp_zero]

/-- Quadratic-form identity
`⟪(1 + P) x, SInv ((1 - P) x)⟫_ℝ = ⟪(1 - P) x, SInv ((1 - P) x)⟫_ℝ`. -/
theorem inner_one_add_obliqueProjector_SInv_one_sub (hSInv : SInv.adjoint = SInv)
    (hschurAdj : schurInv.adjoint = schurInv)
    (hschur : schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁) = 1) (x : W) :
    ⟪(1 + obliqueProjector SInv B₁ schurInv) x,
        SInv ((1 - obliqueProjector SInv B₁ schurInv) x)⟫_ℝ =
      ⟪(1 - obliqueProjector SInv B₁ schurInv) x,
        SInv ((1 - obliqueProjector SInv B₁ schurInv) x)⟫_ℝ := by
  set P := obliqueProjector SInv B₁ schurInv
  have horth : ⟪P x, SInv ((1 - P) x)⟫_ℝ = 0 := by
    rw [← adjoint_inner_right]
    have h0 := DFunLike.congr_fun
      (adjoint_obliqueProjector_comp_SInv_comp_one_sub hSInv hschurAdj hschur) x
    simpa only [comp_apply, zero_apply, inner_zero_right] using congrArg (⟪x, ·⟫_ℝ) h0
  calc ⟪(1 + P) x, SInv ((1 - P) x)⟫_ℝ
      = ⟪x, SInv ((1 - P) x)⟫_ℝ + ⟪P x, SInv ((1 - P) x)⟫_ℝ := by
        rw [add_apply, one_apply_eq_self, inner_add_left]
    _ = ⟪x, SInv ((1 - P) x)⟫_ℝ - ⟪P x, SInv ((1 - P) x)⟫_ℝ := by rw [horth, add_zero, sub_zero]
    _ = ⟪(1 - P) x, SInv ((1 - P) x)⟫_ℝ := (inner_sub_left x (P x) _).symm

/-- Nonnegativity of the projected quadratic form `0 ≤ ⟪(1 - P) x, SInv ((1 - P) x)⟫_ℝ`. -/
theorem inner_one_sub_obliqueProjector_SInv_nonneg (hSInv_nn : ∀ w : W, 0 ≤ ⟪SInv w, w⟫_ℝ)
    (x : W) :
    0 ≤ ⟪(1 - obliqueProjector SInv B₁ schurInv) x,
        SInv ((1 - obliqueProjector SInv B₁ schurInv) x)⟫_ℝ := by
  rw [real_inner_comm]; exact hSInv_nn _

/-- Range absorption: `P ∘L B₁ = B₁`. -/
theorem obliqueProjector_comp_right (hschur : schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁) = 1) :
    obliqueProjector SInv B₁ schurInv ∘L B₁ = B₁ := by
  calc obliqueProjector SInv B₁ schurInv ∘L B₁
      = B₁ ∘L (schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁)) := by
        simp only [obliqueProjector_def, comp_assoc]
    _ = B₁ := by rw [hschur, comp_one]

/-- Kernel absorption: `(1 - P) ∘L B₁ = 0`. -/
theorem one_sub_obliqueProjector_comp_right (hschur : schurInv ∘L (B₁.adjoint ∘L SInv ∘L B₁) = 1) :
    (1 - obliqueProjector SInv B₁ schurInv) ∘L B₁ = 0 := by
  rw [sub_comp, one_comp, obliqueProjector_comp_right hschur, sub_self]

/-- Dual kernel absorption: `B₁† ∘L SInv ∘L (1 - P) = 0`. -/
theorem adjoint_right_comp_SInv_comp_one_sub_obliqueProjector
    (hschurR : (B₁.adjoint ∘L SInv ∘L B₁) ∘L schurInv = 1) :
    B₁.adjoint ∘L SInv ∘L (1 - obliqueProjector SInv B₁ schurInv) = 0 := by
  calc B₁.adjoint ∘L SInv ∘L (1 - obliqueProjector SInv B₁ schurInv)
      = B₁.adjoint ∘L SInv - ((B₁.adjoint ∘L SInv ∘L B₁) ∘L schurInv) ∘L B₁.adjoint ∘L SInv := by
        simp only [obliqueProjector_def, comp_sub, comp_one, comp_assoc]
    _ = 0 := by rw [hschurR, one_comp, sub_self]
end ProjectorAlgebra
end ObliqueProjector

/-! ### Reduced capacitance, nested Schur Woodbury, and oblique projector perturbation identities -/

section NestedWoodbury
variable {W U₀ U₁ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
  [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁] [CompleteSpace U₁]

/-- Reduced capacitance operator
`R_κ = κ • D + B₀† ∘L AInv ∘L (1 - obliqueProjector AInv B₁ A₁₁Inv) ∘L B₀` on `U₀`. -/
def woodburyReducedCapacitance (D : U₀ →L[ℝ] U₀) (AInv : W →L[ℝ] W) (B₀ : U₀ →L[ℝ] W)
    (B₁ : U₁ →L[ℝ] W) (A₁₁Inv : U₁ →L[ℝ] U₁) (κ : ℝ) : U₀ →L[ℝ] U₀ :=
  κ • D + B₀.adjoint ∘L AInv ∘L (1 - obliqueProjector AInv B₁ A₁₁Inv) ∘L B₀

/-- Definitional formula for `ContinuousLinearMap.woodburyReducedCapacitance`. -/
theorem woodburyReducedCapacitance_def (D : U₀ →L[ℝ] U₀) (AInv : W →L[ℝ] W) (B₀ : U₀ →L[ℝ] W)
    (B₁ : U₁ →L[ℝ] W) (A₁₁Inv : U₁ →L[ℝ] U₁) (κ : ℝ) :
    woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ =
      κ • D + B₀.adjoint ∘L AInv ∘L (1 - obliqueProjector AInv B₁ A₁₁Inv) ∘L B₀ := rfl

@[simp, grind =]
theorem woodburyReducedCapacitance_apply (D : U₀ →L[ℝ] U₀) (AInv : W →L[ℝ] W) (B₀ : U₀ →L[ℝ] W)
    (B₁ : U₁ →L[ℝ] W) (A₁₁Inv : U₁ →L[ℝ] U₁) (κ : ℝ) (u : U₀) :
    woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ u =
      κ • D u + B₀.adjoint (AInv ((1 - obliqueProjector AInv B₁ A₁₁Inv) (B₀ u))) := rfl

/-- Schur-complement form `R_κ = Q_κ - (B₀† ∘L AInv ∘L B₁) ∘L A₁₁Inv ∘L (B₁† ∘L AInv ∘L B₀)`. -/
theorem woodburyReducedCapacitance_eq_sub (D : U₀ →L[ℝ] U₀) (AInv : W →L[ℝ] W) (B₀ : U₀ →L[ℝ] W)
    (B₁ : U₁ →L[ℝ] W) (A₁₁Inv : U₁ →L[ℝ] U₁) (κ : ℝ) :
    woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ =
      woodburyCapacitance D AInv B₀ κ -
        (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) := by
  simp only [woodburyReducedCapacitance_def, woodburyCapacitance_def, obliqueProjector_def,
    sub_comp, comp_sub, one_comp, comp_assoc, add_sub_assoc]

/-- Self-adjointness of `woodburyReducedCapacitance`. -/
theorem adjoint_woodburyReducedCapacitance {D : U₀ →L[ℝ] U₀} {AInv : W →L[ℝ] W}
    (B₀ : U₀ →L[ℝ] W) (B₁ : U₁ →L[ℝ] W) {A₁₁Inv : U₁ →L[ℝ] U₁} (κ : ℝ)
    (hD : D.adjoint = D) (hAInv : AInv.adjoint = AInv) (hA₁₁Inv : A₁₁Inv.adjoint = A₁₁Inv) :
    (woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ).adjoint =
      woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ := by
  rw [woodburyReducedCapacitance_eq_sub]
  simp only [map_sub, adjoint_woodburyCapacitance, hD, hAInv, adjoint_comp, adjoint_adjoint,
    hA₁₁Inv, comp_assoc]

/-- `woodburyReducedCapacitance` is uniformly `(κ * δ)`-coercive for `κ > 0`. -/
theorem coercive_woodburyReducedCapacitance {D : U₀ →L[ℝ] U₀} {AInv : W →L[ℝ] W}
    (B₀ : U₀ →L[ℝ] W) {B₁ : U₁ →L[ℝ] W} {A₁₁Inv : U₁ →L[ℝ] U₁} {δ κ : ℝ}
    (hκ : 0 < κ) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hAInvAdj : AInv.adjoint = AInv) (hAInv_nn : ∀ w : W, 0 ≤ ⟪AInv w, w⟫_ℝ)
    (hA₁₁InvAdj : A₁₁Inv.adjoint = A₁₁Inv)
    (hA₁₁Inv : A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₁) = 1) (u : U₀) :
    (κ * δ) * ‖u‖ ^ 2 ≤ ⟪woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ u, u⟫_ℝ := by
  have hproj := adjoint_one_sub_obliqueProjector_comp_SInv_comp hAInvAdj hA₁₁InvAdj hA₁₁Inv
  rw [woodburyReducedCapacitance_apply, inner_add_left, real_inner_smul_left, adjoint_inner_left]
  have h2 : ⟪AInv ((1 - obliqueProjector AInv B₁ A₁₁Inv) (B₀ u)), B₀ u⟫_ℝ =
      ⟪AInv ((1 - obliqueProjector AInv B₁ A₁₁Inv) (B₀ u)),
        (1 - obliqueProjector AInv B₁ A₁₁Inv) (B₀ u)⟫_ℝ := by
    simpa only [comp_apply, adjoint_inner_left] using
      (congrArg (⟪·, B₀ u⟫_ℝ) (DFunLike.congr_fun hproj (B₀ u))).symm
  rw [h2]
  linarith [mul_assoc κ δ (‖u‖ ^ 2) ▸ mul_le_mul_of_nonneg_left (hD u) hκ.le,
    hAInv_nn ((1 - obliqueProjector AInv B₁ A₁₁Inv) (B₀ u))]

/-- Invertibility of `woodburyReducedCapacitance`. -/
theorem isUnit_woodburyReducedCapacitance {D : U₀ →L[ℝ] U₀} {AInv : W →L[ℝ] W}
    (B₀ : U₀ →L[ℝ] W) {B₁ : U₁ →L[ℝ] W} {A₁₁Inv : U₁ →L[ℝ] U₁} {δ κ : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hAInvAdj : AInv.adjoint = AInv) (hAInv_nn : ∀ w : W, 0 ≤ ⟪AInv w, w⟫_ℝ)
    (hA₁₁InvAdj : A₁₁Inv.adjoint = A₁₁Inv)
    (hA₁₁Inv : A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₁) = 1) :
    IsUnit (woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ) :=
  isUnit_of_real_coercive (mul_pos hκ hδ)
    (coercive_woodburyReducedCapacitance B₀ hκ hD hAInvAdj hAInv_nn hA₁₁InvAdj hA₁₁Inv)

/-- Operator-norm bound `‖(woodburyReducedCapacitance ...)⁻¹‖ ≤ (κ * δ)⁻¹`. -/
theorem opNorm_ringInverse_woodburyReducedCapacitance_le {D : U₀ →L[ℝ] U₀} {AInv : W →L[ℝ] W}
    (B₀ : U₀ →L[ℝ] W) {B₁ : U₁ →L[ℝ] W} {A₁₁Inv : U₁ →L[ℝ] U₁} {δ κ : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hAInvAdj : AInv.adjoint = AInv) (hAInv_nn : ∀ w : W, 0 ≤ ⟪AInv w, w⟫_ℝ)
    (hA₁₁InvAdj : A₁₁Inv.adjoint = A₁₁Inv)
    (hA₁₁Inv : A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₁) = 1) :
    ‖Ring.inverse (woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ)‖ ≤ (κ * δ)⁻¹ :=
  opNorm_le_inv_of_coercive (mul_pos hκ hδ)
    (coercive_woodburyReducedCapacitance B₀ hκ hD hAInvAdj hAInv_nn hA₁₁InvAdj hA₁₁Inv)
    (Ring.mul_inverse_cancel _
      (isUnit_woodburyReducedCapacitance B₀ hδ hκ hD hAInvAdj hAInv_nn hA₁₁InvAdj hA₁₁Inv))

section NestedAlgebra
variable {AInv ZInv : W →L[ℝ] W} {D QInv RInv : U₀ →L[ℝ] U₀} {B₀ : U₀ →L[ℝ] W}
  {B₁ : U₁ →L[ℝ] W} {A₁₁Inv : U₁ →L[ℝ] U₁} {κ : ℝ}

private lemma schur_woodbury_comp_right
    (hZ : ZInv = AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv)
    (hA₁₁R : (B₁.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv = 1)
    (hQInvQ : QInv ∘L woodburyCapacitance D AInv B₀ κ = 1)
    (hRRInv : woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ ∘L RInv = 1) :
    (B₁.adjoint ∘L ZInv ∘L B₁) ∘L (A₁₁Inv + A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) ∘L RInv ∘L
      (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv) = 1 := by
  set A₁₁ := B₁.adjoint ∘L AInv ∘L B₁
  set A₀₁ := B₀.adjoint ∘L AInv ∘L B₁
  set A₁₀ := B₁.adjoint ∘L AInv ∘L B₀
  set Q := woodburyCapacitance D AInv B₀ κ
  have hM : B₁.adjoint ∘L ZInv ∘L B₁ = A₁₁ - A₁₀ ∘L QInv ∘L A₀₁ := by
    rw [hZ]; simp only [A₁₁, A₀₁, A₁₀, sub_comp, comp_sub, comp_assoc]
  have hQR : A₀₁ ∘L A₁₁Inv ∘L A₁₀ ∘L RInv = Q ∘L RInv - 1 := by
    have h1 : Q ∘L RInv - A₀₁ ∘L A₁₁Inv ∘L A₁₀ ∘L RInv = 1 := by
      simpa only [Q, A₀₁, A₁₀, sub_comp, comp_assoc] using
        (congrArg (· ∘L RInv) (woodburyReducedCapacitance_eq_sub D AInv B₀ B₁ A₁₁Inv κ).symm).trans
          hRRInv
    exact eq_sub_of_add_eq (by rw [← h1]; abel)
  rw [hM]
  calc (A₁₁ - A₁₀ ∘L QInv ∘L A₀₁) ∘L (A₁₁Inv + A₁₁Inv ∘L A₁₀ ∘L RInv ∘L A₀₁ ∘L A₁₁Inv)
      = (A₁₁ ∘L A₁₁Inv) + (A₁₁ ∘L A₁₁Inv) ∘L A₁₀ ∘L RInv ∘L A₀₁ ∘L A₁₁Inv -
          A₁₀ ∘L QInv ∘L A₀₁ ∘L A₁₁Inv -
          A₁₀ ∘L QInv ∘L (A₀₁ ∘L A₁₁Inv ∘L A₁₀ ∘L RInv) ∘L A₀₁ ∘L A₁₁Inv := by
        simp only [sub_comp, comp_add, comp_assoc]; abel
    _ = 1 + A₁₀ ∘L RInv ∘L A₀₁ ∘L A₁₁Inv - A₁₀ ∘L QInv ∘L A₀₁ ∘L A₁₁Inv -
          (A₁₀ ∘L (QInv ∘L Q) ∘L RInv ∘L A₀₁ ∘L A₁₁Inv - A₁₀ ∘L QInv ∘L A₀₁ ∘L A₁₁Inv) := by
        rw [hA₁₁R, one_comp, hQR]; simp only [sub_comp, comp_sub, one_comp, comp_assoc]
    _ = 1 := by rw [hQInvQ, one_comp]; abel

private lemma schur_woodbury_comp_left
    (hZ : ZInv = AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv)
    (hA₁₁L : A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₁) = 1)
    (hQQInv : woodburyCapacitance D AInv B₀ κ ∘L QInv = 1)
    (hRInvR : RInv ∘L woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ = 1) :
    (A₁₁Inv + A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) ∘L RInv ∘L (B₀.adjoint ∘L AInv ∘L B₁) ∘L
      A₁₁Inv) ∘L (B₁.adjoint ∘L ZInv ∘L B₁) = 1 := by
  set A₁₁ := B₁.adjoint ∘L AInv ∘L B₁
  set A₀₁ := B₀.adjoint ∘L AInv ∘L B₁
  set A₁₀ := B₁.adjoint ∘L AInv ∘L B₀
  set Q := woodburyCapacitance D AInv B₀ κ
  have hM : B₁.adjoint ∘L ZInv ∘L B₁ = A₁₁ - A₁₀ ∘L QInv ∘L A₀₁ := by
    rw [hZ]; simp only [A₁₁, A₀₁, A₁₀, sub_comp, comp_sub, comp_assoc]
  have hRQ : RInv ∘L A₀₁ ∘L A₁₁Inv ∘L A₁₀ = RInv ∘L Q - 1 := by
    have h1 : RInv ∘L Q - RInv ∘L A₀₁ ∘L A₁₁Inv ∘L A₁₀ = 1 := by
      simpa only [Q, A₀₁, A₁₀, comp_sub, comp_assoc] using
        (congrArg (RInv ∘L ·) (woodburyReducedCapacitance_eq_sub D AInv B₀ B₁ A₁₁Inv κ).symm).trans
          hRInvR
    exact eq_sub_of_add_eq (by rw [← h1]; abel)
  rw [hM]
  calc (A₁₁Inv + A₁₁Inv ∘L A₁₀ ∘L RInv ∘L A₀₁ ∘L A₁₁Inv) ∘L (A₁₁ - A₁₀ ∘L QInv ∘L A₀₁)
      = (A₁₁Inv ∘L A₁₁) + A₁₁Inv ∘L A₁₀ ∘L RInv ∘L A₀₁ ∘L (A₁₁Inv ∘L A₁₁) -
          A₁₁Inv ∘L A₁₀ ∘L QInv ∘L A₀₁ -
          A₁₁Inv ∘L A₁₀ ∘L (RInv ∘L A₀₁ ∘L A₁₁Inv ∘L A₁₀) ∘L QInv ∘L A₀₁ := by
        simp only [add_comp, comp_sub, comp_assoc]; abel
    _ = 1 + A₁₁Inv ∘L A₁₀ ∘L RInv ∘L A₀₁ - A₁₁Inv ∘L A₁₀ ∘L QInv ∘L A₀₁ -
          (A₁₁Inv ∘L A₁₀ ∘L RInv ∘L (Q ∘L QInv) ∘L A₀₁ - A₁₁Inv ∘L A₁₀ ∘L QInv ∘L A₀₁) := by
        rw [hA₁₁L, comp_one, hRQ]; simp only [sub_comp, comp_sub, one_comp, comp_assoc]
    _ = 1 := by rw [hQQInv, one_comp]; abel

/-- **Nested Schur Woodbury Identity**:
`(B₁† ∘L Z_κ⁻¹ ∘L B₁)⁻¹ = A₁₁⁻¹ + A₁₁⁻¹ ∘L A₁₀ ∘L R_κ⁻¹ ∘L A₀₁ ∘L A₁₁⁻¹`. -/
theorem ringInverse_schur_woodbury_eq
    (hZ : ZInv = AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv)
    (hA₁₁R : (B₁.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv = 1)
    (hA₁₁L : A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₁) = 1)
    (hQQInv : woodburyCapacitance D AInv B₀ κ ∘L QInv = 1)
    (hQInvQ : QInv ∘L woodburyCapacitance D AInv B₀ κ = 1)
    (hRRInv : woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ ∘L RInv = 1)
    (hRInvR : RInv ∘L woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ = 1) :
    Ring.inverse (B₁.adjoint ∘L ZInv ∘L B₁) =
      A₁₁Inv + A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) ∘L RInv ∘L
        (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv :=
  Ring.inverse_unit
    ⟨B₁.adjoint ∘L ZInv ∘L B₁, A₁₁Inv + A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) ∘L RInv ∘L
      (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv,
      schur_woodbury_comp_right hZ hA₁₁R hQInvQ hRRInv,
      schur_woodbury_comp_left hZ hA₁₁L hQQInv hRInvR⟩

/-- Exact oblique projector perturbation identity:
`P_κ = P₀ - P₀ ∘L B₀ ∘L R_κ⁻¹ ∘L B₀† ∘L A⁻¹ ∘L (1 - P₀)`. -/
theorem obliqueProjector_woodbury_eq {MInv : U₁ →L[ℝ] U₁}
    (hZ : ZInv = AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv)
    (hQQInv : woodburyCapacitance D AInv B₀ κ ∘L QInv = 1)
    (hRInvR : RInv ∘L woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ = 1)
    (hMInv : MInv = A₁₁Inv + A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) ∘L RInv ∘L
      (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv) :
    obliqueProjector ZInv B₁ MInv =
      obliqueProjector AInv B₁ A₁₁Inv -
        obliqueProjector AInv B₁ A₁₁Inv ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv ∘L
          (1 - obliqueProjector AInv B₁ A₁₁Inv) := by
  set P₀ := obliqueProjector AInv B₁ A₁₁Inv
  have hRQ : RInv ∘L (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) ∘L QInv =
      RInv - QInv := by
    have h1 : RInv ∘L (woodburyCapacitance D AInv B₀ κ ∘L QInv) -
        RInv ∘L (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) ∘L QInv =
        (RInv ∘L woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ) ∘L QInv := by
      simpa only [comp_sub, sub_comp, comp_assoc] using
        congrArg (fun T : U₀ →L[ℝ] U₀ ↦ (RInv ∘L T) ∘L QInv)
          (woodburyReducedCapacitance_eq_sub D AInv B₀ B₁ A₁₁Inv κ).symm
    rw [hQQInv, comp_one, hRInvR, one_comp] at h1
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h1).symm
  have hP₀_def : P₀ = B₁ ∘L A₁₁Inv ∘L B₁.adjoint ∘L AInv := rfl
  calc obliqueProjector ZInv B₁ MInv
      = P₀ + P₀ ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv ∘L P₀ -
          P₀ ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv -
          P₀ ∘L B₀ ∘L (RInv ∘L (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv ∘L
            (B₁.adjoint ∘L AInv ∘L B₀) ∘L QInv) ∘L B₀.adjoint ∘L AInv := by
        rw [obliqueProjector_def, hMInv, hZ]
        simp only [hP₀_def, add_comp, comp_add, comp_sub, comp_assoc]; abel
    _ = P₀ - P₀ ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv ∘L (1 - P₀) := by
        rw [hRQ]; simp only [sub_comp, comp_sub, comp_one]; abel

/-- **Exact Complementary Oblique Projector Perturbation Identity**:
`1 - P_κ = (1 + P₀ ∘L B₀ ∘L R_κ⁻¹ ∘L B₀† ∘L A⁻¹) ∘L (1 - P₀)`. -/
theorem one_sub_obliqueProjector_woodbury_eq {MInv : U₁ →L[ℝ] U₁}
    (hZ : ZInv = AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv)
    (hQQInv : woodburyCapacitance D AInv B₀ κ ∘L QInv = 1)
    (hRInvR : RInv ∘L woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ = 1)
    (hMInv : MInv = A₁₁Inv + A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) ∘L RInv ∘L
      (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv) :
    1 - obliqueProjector ZInv B₁ MInv =
      (1 + obliqueProjector AInv B₁ A₁₁Inv ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv) ∘L
        (1 - obliqueProjector AInv B₁ A₁₁Inv) := by
  rw [obliqueProjector_woodbury_eq hZ hQQInv hRInvR hMInv]
  simp only [add_comp, one_comp, comp_assoc]; abel

/-- **Exact Projected Woodbury Inverse Identity**:
`(1 - P_κ)† ∘L Z_κ⁻¹ ∘L (1 - P_κ) =`
`(1 - P₀)† ∘L (A⁻¹ - A⁻¹ ∘L B₀ ∘L R_κ⁻¹ ∘L B₀† ∘L A⁻¹) ∘L (1 - P₀)`. -/
theorem projected_woodburyInv_eq {MInv : U₁ →L[ℝ] U₁}
    (hAInvAdj : AInv.adjoint = AInv) (hZInvAdj : ZInv.adjoint = ZInv)
    (hA₁₁InvAdj : A₁₁Inv.adjoint = A₁₁Inv) (hMInvAdj : MInv.adjoint = MInv)
    (hA₁₁L : A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₁) = 1)
    (hML : MInv ∘L (B₁.adjoint ∘L ZInv ∘L B₁) = 1)
    (hMR : (B₁.adjoint ∘L ZInv ∘L B₁) ∘L MInv = 1)
    (hZ : ZInv = AInv - AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv)
    (hQQInv : woodburyCapacitance D AInv B₀ κ ∘L QInv = 1)
    (hQInvQ : QInv ∘L woodburyCapacitance D AInv B₀ κ = 1)
    (hRRInv : woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ ∘L RInv = 1)
    (hRInvR : RInv ∘L woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ = 1)
    (hMInv : MInv = A₁₁Inv + A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₀) ∘L RInv ∘L
      (B₀.adjoint ∘L AInv ∘L B₁) ∘L A₁₁Inv) :
    (1 - obliqueProjector ZInv B₁ MInv).adjoint ∘L ZInv ∘L (1 - obliqueProjector ZInv B₁ MInv) =
      (1 - obliqueProjector AInv B₁ A₁₁Inv).adjoint ∘L
        (AInv - AInv ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv) ∘L
        (1 - obliqueProjector AInv B₁ A₁₁Inv) := by
  set P₀ := obliqueProjector AInv B₁ A₁₁Inv
  set Pκ := obliqueProjector ZInv B₁ MInv
  have hP₀_kill : P₀.adjoint ∘L ZInv ∘L (1 - Pκ) = 0 := by
    calc P₀.adjoint ∘L ZInv ∘L (1 - Pκ)
        = (AInv ∘L B₁ ∘L A₁₁Inv) ∘L (B₁.adjoint ∘L ZInv ∘L (1 - Pκ)) := by
          simp only [P₀, adjoint_obliqueProjector, hAInvAdj, hA₁₁InvAdj, comp_assoc]
      _ = 0 := by rw [adjoint_right_comp_SInv_comp_one_sub_obliqueProjector hMR, comp_zero]
  have hswap : (1 - Pκ).adjoint ∘L ZInv ∘L (1 - Pκ) = (1 - P₀).adjoint ∘L ZInv ∘L (1 - Pκ) := by
    rw [adjoint_one_sub_obliqueProjector_comp_SInv_comp hZInvAdj hMInvAdj hML,
      map_sub, adjoint_one, sub_comp, one_comp, hP₀_kill, sub_zero]
  have hP₀_orth : (1 - P₀).adjoint ∘L AInv ∘L P₀ = 0 := by
    rw [← comp_assoc, ← comp_one_sub_obliqueProjector_eq_adjoint_comp hAInvAdj hA₁₁InvAdj,
      comp_assoc, one_sub_comp_obliqueProjector hA₁₁L, comp_zero]
  have hQR : QInv + QInv ∘L (B₀.adjoint ∘L AInv ∘L P₀ ∘L B₀) ∘L RInv = RInv := by
    have hRdef : woodburyCapacitance D AInv B₀ κ - B₀.adjoint ∘L AInv ∘L P₀ ∘L B₀ =
        woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ := by
      simpa only [P₀, obliqueProjector_def, comp_assoc] using
        (woodburyReducedCapacitance_eq_sub D AInv B₀ B₁ A₁₁Inv κ).symm
    have h1 : (QInv ∘L woodburyCapacitance D AInv B₀ κ) ∘L RInv -
        QInv ∘L (B₀.adjoint ∘L AInv ∘L P₀ ∘L B₀) ∘L RInv =
        QInv ∘L (woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ ∘L RInv) := by
      simpa only [comp_sub, sub_comp, comp_assoc] using
        congrArg (fun T : U₀ →L[ℝ] U₀ ↦ (QInv ∘L T) ∘L RInv) hRdef
    rw [hQInvQ, one_comp, hRRInv, comp_one] at h1
    exact (sub_eq_iff_eq_add.mp h1).symm
  rw [hswap, one_sub_obliqueProjector_woodbury_eq hZ hQQInv hRInvR hMInv]
  calc (1 - P₀).adjoint ∘L ZInv ∘L (1 + P₀ ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv) ∘L (1 - P₀)
      = ((1 - P₀).adjoint ∘L AInv ∘L (1 - P₀) -
          (1 - P₀).adjoint ∘L AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv ∘L (1 - P₀)) +
          (((1 - P₀).adjoint ∘L AInv ∘L P₀ -
            (1 - P₀).adjoint ∘L AInv ∘L B₀ ∘L QInv ∘L B₀.adjoint ∘L AInv ∘L P₀) ∘L
            B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv ∘L (1 - P₀)) := by
        conv_lhs => rw [hZ]
        simp only [add_comp, comp_add, sub_comp, comp_sub, one_comp, comp_assoc]; abel
    _ = (1 - P₀).adjoint ∘L AInv ∘L (1 - P₀) -
          (1 - P₀).adjoint ∘L AInv ∘L B₀ ∘L
            (QInv + QInv ∘L (B₀.adjoint ∘L AInv ∘L P₀ ∘L B₀) ∘L RInv) ∘L
            B₀.adjoint ∘L AInv ∘L (1 - P₀) := by
        rw [hP₀_orth, zero_sub]
        simp only [add_comp, comp_add, neg_comp, comp_assoc]; abel
    _ = (1 - P₀).adjoint ∘L (AInv - AInv ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv) ∘L (1 - P₀) := by
        rw [hQR]; simp only [sub_comp, comp_sub, comp_assoc]; abel
end NestedAlgebra

/-- Coercive `Ring.inverse` specialization of `projected_woodburyInv_eq`. -/
theorem projected_woodburyInv_ringInverse_eq
    {A : W →L[ℝ] W} {D : U₀ →L[ℝ] U₀} (B₀ : U₀ →L[ℝ] W) {B₁ : U₁ →L[ℝ] W}
    {α δ β κ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hκ : 0 < κ)
    (hAadj : A.adjoint = A) (hA : ∀ w : W, α * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ)
    (hDadj : D.adjoint = D) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hB₁ : ∀ u : U₁, β * ‖u‖ ≤ ‖B₁ u‖) :
    let AInv := Ring.inverse A
    let DInv := Ring.inverse D
    let A₁₁Inv := Ring.inverse (B₁.adjoint ∘L AInv ∘L B₁)
    let P₀ := obliqueProjector AInv B₁ A₁₁Inv
    let ZInv := Ring.inverse (woodburyPerturb A DInv B₀ κ)
    let Pκ := obliqueProjector ZInv B₁ (Ring.inverse (B₁.adjoint ∘L ZInv ∘L B₁))
    let RInv := Ring.inverse (woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ)
    (1 - Pκ).adjoint ∘L ZInv ∘L (1 - Pκ) =
      (1 - P₀).adjoint ∘L (AInv - AInv ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv) ∘L (1 - P₀) := by
  dsimp only
  have huA := isUnit_of_real_coercive hα hA
  have huD := isUnit_of_real_coercive hδ hD
  have hAAInv := Ring.mul_inverse_cancel A huA
  have hAInvAdj := adjoint_ringInverse_of_coercive hAadj hα hA
  have hDInvAdj := adjoint_ringInverse_of_coercive hDadj hδ hD
  have hAInv_nn := inner_ringInverse_nonneg_of_coercive hα hA
  have hDInv_nn := inner_ringInverse_nonneg_of_coercive hδ hD
  have huA₁₁ := isUnit_schurGram_of_coercive hα hβ hA hAAInv hB₁
  have hA₁₁R := Ring.mul_inverse_cancel _ huA₁₁
  have hA₁₁L := Ring.inverse_mul_cancel _ huA₁₁
  have hA₁₁InvAdj := adjoint_eq_self_of_isInverse
    (by simp only [adjoint_comp, adjoint_adjoint, hAInvAdj, comp_assoc]) hA₁₁R
  have huQ := isUnit_woodburyCapacitance B₀ hδ hκ hD hAInv_nn
  have hQQInv := Ring.mul_inverse_cancel _ huQ
  have hQInvQ := Ring.inverse_mul_cancel _ huQ
  have hZ_eq := ringInverse_woodburyPerturb_eq hκ.ne' hAAInv (Ring.inverse_mul_cancel A huA)
    (Ring.mul_inverse_cancel D huD) (Ring.inverse_mul_cancel D huD) hQQInv hQInvQ
  have hZAdj : (woodburyPerturb A (Ring.inverse D) B₀ κ).adjoint =
      woodburyPerturb A (Ring.inverse D) B₀ κ := by
    rw [adjoint_woodburyPerturb, hAadj, hDInvAdj]
  have hZInvAdj :=
    adjoint_ringInverse_of_coercive hZAdj hα (coercive_woodburyPerturb B₀ hκ hA hDInv_nn)
  have huR := isUnit_woodburyReducedCapacitance B₀ hδ hκ hD hAInvAdj hAInv_nn hA₁₁InvAdj hA₁₁L
  have hRRInv := Ring.mul_inverse_cancel _ huR
  have hRInvR := Ring.inverse_mul_cancel _ huR
  have hMInv_eq := ringInverse_schur_woodbury_eq hZ_eq hA₁₁R hA₁₁L hQQInv hQInvQ hRRInv hRInvR
  have huZ := isUnit_woodburyPerturb B₀ hα hκ hA hDInv_nn
  have huM := isUnit_schurGram_of_coercive hα hβ
    (coercive_woodburyPerturb B₀ hκ hA hDInv_nn) (Ring.mul_inverse_cancel _ huZ) hB₁
  have hMR := Ring.mul_inverse_cancel _ huM
  have hML := Ring.inverse_mul_cancel _ huM
  have hMInvAdj := adjoint_eq_self_of_isInverse
    (by simp only [adjoint_comp, adjoint_adjoint, hZInvAdj, comp_assoc]) hMR
  exact projected_woodburyInv_eq hAInvAdj hZInvAdj hA₁₁InvAdj hMInvAdj
    hA₁₁L hML hMR hZ_eq hQQInv hQInvQ hRRInv hRInvR hMInv_eq
end NestedWoodbury

/-! ### `O(κ⁻¹)` / `O(κ⁻²)` asymptotic operator expansions and `IsLittleO` decay -/

section Asymptotics
variable {W U₀ U₁ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
  [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁] [CompleteSpace U₁]

/-- Exact resolvent difference identity:
`R_κ⁻¹ - κ⁻¹ • D⁻¹ = -κ⁻¹ • (D⁻¹ ∘L (B₀† ∘L A⁻¹ ∘L (1 - P₀) ∘L B₀) ∘L R_κ⁻¹)`. -/
theorem woodburyReducedCapacitance_inv_sub_eq {D DInv RInv : U₀ →L[ℝ] U₀} {AInv : W →L[ℝ] W}
    {B₀ : U₀ →L[ℝ] W} {B₁ : U₁ →L[ℝ] W} {A₁₁Inv : U₁ →L[ℝ] U₁} {κ : ℝ}
    (hκ : κ ≠ 0) (hDInvD : DInv ∘L D = 1)
    (hRRInv : woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ ∘L RInv = 1) :
    RInv - κ⁻¹ • DInv =
      -(κ⁻¹ • (DInv ∘L (B₀.adjoint ∘L AInv ∘L (1 - obliqueProjector AInv B₁ A₁₁Inv) ∘L B₀) ∘L
        RInv)) := by
  set E₀ := B₀.adjoint ∘L AInv ∘L (1 - obliqueProjector AInv B₁ A₁₁Inv) ∘L B₀
  have h1 : κ⁻¹ • (DInv ∘L (κ • D + E₀) ∘L RInv) = κ⁻¹ • DInv := by
    have hR : (κ • D + E₀) ∘L RInv = 1 := by
      simpa only [woodburyReducedCapacitance_def, E₀] using hRRInv
    rw [hR, comp_one]
  have h2 : κ⁻¹ • (DInv ∘L (κ • D + E₀) ∘L RInv) = RInv + κ⁻¹ • (DInv ∘L E₀ ∘L RInv) := by
    simp only [add_comp, comp_add, smul_comp, comp_smul, smul_add, smul_smul,
      inv_mul_cancel₀ hκ, one_smul]
    rw [← comp_assoc DInv D RInv, hDInvD, one_comp]
  rw [h2] at h1
  exact sub_eq_of_eq_add' (by rw [← h1]; abel)

/-- Explicit `O(κ⁻²)` operator-norm bound on `R_κ⁻¹ - κ⁻¹ • D⁻¹`. -/
theorem opNorm_woodburyReducedCapacitance_inv_sub_le {D DInv RInv : U₀ →L[ℝ] U₀}
    {AInv : W →L[ℝ] W} {B₀ : U₀ →L[ℝ] W} {B₁ : U₁ →L[ℝ] W} {A₁₁Inv : U₁ →L[ℝ] U₁} {δ κ : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hDInvD : DInv ∘L D = 1)
    (hAInvAdj : AInv.adjoint = AInv) (hAInv_nn : ∀ w : W, 0 ≤ ⟪AInv w, w⟫_ℝ)
    (hA₁₁InvAdj : A₁₁Inv.adjoint = A₁₁Inv)
    (hA₁₁L : A₁₁Inv ∘L (B₁.adjoint ∘L AInv ∘L B₁) = 1)
    (hRRInv : woodburyReducedCapacitance D AInv B₀ B₁ A₁₁Inv κ ∘L RInv = 1) :
    ‖RInv - κ⁻¹ • DInv‖ ≤
      (‖DInv‖ * ‖B₀.adjoint ∘L AInv ∘L (1 - obliqueProjector AInv B₁ A₁₁Inv) ∘L B₀‖ / δ) /
        κ ^ 2 := by
  set E₀ := B₀.adjoint ∘L AInv ∘L (1 - obliqueProjector AInv B₁ A₁₁Inv) ∘L B₀
  have hRnorm : ‖RInv‖ ≤ (κ * δ)⁻¹ :=
    opNorm_le_inv_of_coercive (mul_pos hκ hδ)
      (coercive_woodburyReducedCapacitance B₀ hκ hD hAInvAdj hAInv_nn hA₁₁InvAdj hA₁₁L) hRRInv
  rw [woodburyReducedCapacitance_inv_sub_eq hκ.ne' hDInvD hRRInv, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ)]
  calc κ⁻¹ * ‖DInv ∘L E₀ ∘L RInv‖
      ≤ κ⁻¹ * (‖DInv‖ * (‖E₀‖ * ‖RInv‖)) := by
        gcongr; exact (opNorm_comp_le _ _).trans <| by gcongr; exact opNorm_comp_le _ _
    _ ≤ κ⁻¹ * (‖DInv‖ * (‖E₀‖ * (κ * δ)⁻¹)) := by gcongr
    _ = (‖DInv‖ * ‖E₀‖ / δ) / κ ^ 2 := by field_simp [hκ.ne', hδ.ne']

/-- Exact remainder factorization for the first-order `κ⁻¹` asymptotic expansion of
`(1 - P_κ)† ∘L Z_κ⁻¹ ∘L (1 - P_κ)`. -/
theorem projected_woodburyInv_sub_asymptotic_eq {AInv ZInv : W →L[ℝ] W}
    {DInv RInv : U₀ →L[ℝ] U₀} {B₀ : U₀ →L[ℝ] W} {B₁ : U₁ →L[ℝ] W} {A₁₁Inv MInv : U₁ →L[ℝ] U₁}
    (κ : ℝ)
    (hproj : (1 - obliqueProjector ZInv B₁ MInv).adjoint ∘L ZInv ∘L
        (1 - obliqueProjector ZInv B₁ MInv) =
      (1 - obliqueProjector AInv B₁ A₁₁Inv).adjoint ∘L
        (AInv - AInv ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv) ∘L
        (1 - obliqueProjector AInv B₁ A₁₁Inv)) :
    (1 - obliqueProjector ZInv B₁ MInv).adjoint ∘L ZInv ∘L (1 - obliqueProjector ZInv B₁ MInv) -
        (1 - obliqueProjector AInv B₁ A₁₁Inv).adjoint ∘L
          (AInv - κ⁻¹ • (AInv ∘L B₀ ∘L DInv ∘L B₀.adjoint ∘L AInv)) ∘L
          (1 - obliqueProjector AInv B₁ A₁₁Inv) =
      -((1 - obliqueProjector AInv B₁ A₁₁Inv).adjoint ∘L AInv ∘L B₀ ∘L
        (RInv - κ⁻¹ • DInv) ∘L B₀.adjoint ∘L AInv ∘L (1 - obliqueProjector AInv B₁ A₁₁Inv)) := by
  rw [hproj]; simp only [sub_comp, comp_sub, smul_comp, comp_smul, comp_assoc]; abel

/-- **Explicit `O(κ⁻²)` Operator-Norm Asymptotic Bound** for
`(1 - P_κ)† ∘L Z_κ⁻¹ ∘L (1 - P_κ)` around its `O(κ⁻¹)` expansion, with an explicit constant
independent of `κ > 0`. -/
theorem opNorm_projected_woodburyInv_sub_asymptotic_le
    {A : W →L[ℝ] W} {D : U₀ →L[ℝ] U₀} (B₀ : U₀ →L[ℝ] W) {B₁ : U₁ →L[ℝ] W}
    {α δ β κ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hκ : 0 < κ)
    (hAadj : A.adjoint = A) (hA : ∀ w : W, α * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ)
    (hDadj : D.adjoint = D) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hB₁ : ∀ u : U₁, β * ‖u‖ ≤ ‖B₁ u‖) :
    let AInv := Ring.inverse A
    let DInv := Ring.inverse D
    let A₁₁Inv := Ring.inverse (B₁.adjoint ∘L AInv ∘L B₁)
    let P₀ := obliqueProjector AInv B₁ A₁₁Inv
    let ZInv := Ring.inverse (woodburyPerturb A DInv B₀ κ)
    let Pκ := obliqueProjector ZInv B₁ (Ring.inverse (B₁.adjoint ∘L ZInv ∘L B₁))
    ‖(1 - Pκ).adjoint ∘L ZInv ∘L (1 - Pκ) -
        (1 - P₀).adjoint ∘L (AInv - κ⁻¹ • (AInv ∘L B₀ ∘L DInv ∘L B₀.adjoint ∘L AInv)) ∘L
          (1 - P₀)‖ ≤
      (‖B₀.adjoint ∘L AInv ∘L (1 - P₀)‖ ^ 2 * ‖DInv‖ *
        ‖B₀.adjoint ∘L AInv ∘L (1 - P₀) ∘L B₀‖ / δ) / κ ^ 2 := by
  dsimp only
  have huA := isUnit_of_real_coercive hα hA
  have huD := isUnit_of_real_coercive hδ hD
  have hAInvAdj := adjoint_ringInverse_of_coercive hAadj hα hA
  have hAInv_nn := inner_ringInverse_nonneg_of_coercive hα hA
  have huA₁₁ := isUnit_schurGram_of_coercive hα hβ hA (Ring.mul_inverse_cancel A huA) hB₁
  have hA₁₁L := Ring.inverse_mul_cancel _ huA₁₁
  have hA₁₁InvAdj := adjoint_eq_self_of_isInverse
    (by simp only [adjoint_comp, adjoint_adjoint, hAInvAdj, comp_assoc])
    (Ring.mul_inverse_cancel _ huA₁₁)
  have huR := isUnit_woodburyReducedCapacitance B₀ hδ hκ hD hAInvAdj hAInv_nn hA₁₁InvAdj hA₁₁L
  set P₀ := obliqueProjector (Ring.inverse A) B₁ (Ring.inverse (B₁.adjoint ∘L Ring.inverse A ∘L B₁))
  set RInv := Ring.inverse (woodburyReducedCapacitance D (Ring.inverse A) B₀ B₁
    (Ring.inverse (B₁.adjoint ∘L Ring.inverse A ∘L B₁)) κ)
  have hproj := projected_woodburyInv_ringInverse_eq B₀ hα hδ hβ hκ hAadj hA hDadj hD hB₁
  dsimp only at hproj
  rw [projected_woodburyInv_sub_asymptotic_eq κ hproj, norm_neg]
  set L₀ := B₀.adjoint ∘L Ring.inverse A ∘L (1 - P₀)
  have hL₀adj : L₀.adjoint = (1 - P₀).adjoint ∘L Ring.inverse A ∘L B₀ := by
    simp only [L₀, adjoint_comp, adjoint_adjoint, hAInvAdj, comp_assoc]
  rw [show (1 - P₀).adjoint ∘L Ring.inverse A ∘L B₀ ∘L (RInv - κ⁻¹ • Ring.inverse D) ∘L
      B₀.adjoint ∘L Ring.inverse A ∘L (1 - P₀) =
      L₀.adjoint ∘L (RInv - κ⁻¹ • Ring.inverse D) ∘L L₀ by simp only [hL₀adj, L₀, comp_assoc]]
  have hRsub := opNorm_woodburyReducedCapacitance_inv_sub_le hδ hκ hD
    (Ring.inverse_mul_cancel D huD) hAInvAdj hAInv_nn hA₁₁InvAdj hA₁₁L
    (Ring.mul_inverse_cancel _ huR)
  calc ‖L₀.adjoint ∘L (RInv - κ⁻¹ • Ring.inverse D) ∘L L₀‖
      ≤ ‖L₀.adjoint‖ * (‖RInv - κ⁻¹ • Ring.inverse D‖ * ‖L₀‖) :=
        (opNorm_comp_le _ _).trans <| by gcongr; exact opNorm_comp_le _ _
    _ = ‖L₀‖ ^ 2 * ‖RInv - κ⁻¹ • Ring.inverse D‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map L₀]; ring
    _ ≤ ‖L₀‖ ^ 2 * ((‖Ring.inverse D‖ *
        ‖B₀.adjoint ∘L Ring.inverse A ∘L (1 - P₀) ∘L B₀‖ / δ) / κ ^ 2) := by gcongr
    _ = (‖L₀‖ ^ 2 * ‖Ring.inverse D‖ *
        ‖B₀.adjoint ∘L Ring.inverse A ∘L (1 - P₀) ∘L B₀‖ / δ) / κ ^ 2 := by ring

/-- **`IsLittleO` First-Order Asymptotic Expansion** as `κ → ∞`:
`(1 - P_κ)† ∘L Z_κ⁻¹ ∘L (1 - P_κ)` agrees with
`(1 - P₀)† ∘L (A⁻¹ - κ⁻¹ • (A⁻¹ ∘L B₀ ∘L D⁻¹ ∘L B₀† ∘L A⁻¹)) ∘L (1 - P₀)` up to `o(κ⁻¹)`. -/
theorem isLittleO_projected_woodburyInv_sub_asymptotic
    {A : W →L[ℝ] W} {D : U₀ →L[ℝ] U₀} (B₀ : U₀ →L[ℝ] W) {B₁ : U₁ →L[ℝ] W}
    {α δ β : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β)
    (hAadj : A.adjoint = A) (hA : ∀ w : W, α * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ)
    (hDadj : D.adjoint = D) (hD : ∀ u : U₀, δ * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hB₁ : ∀ u : U₁, β * ‖u‖ ≤ ‖B₁ u‖) :
    let AInv := Ring.inverse A
    let DInv := Ring.inverse D
    let A₁₁Inv := Ring.inverse (B₁.adjoint ∘L AInv ∘L B₁)
    let P₀ := obliqueProjector AInv B₁ A₁₁Inv
    Asymptotics.IsLittleO Filter.atTop
      (fun κ : ℝ ↦
        let ZInv := Ring.inverse (woodburyPerturb A DInv B₀ κ)
        let Pκ := obliqueProjector ZInv B₁ (Ring.inverse (B₁.adjoint ∘L ZInv ∘L B₁))
        (1 - Pκ).adjoint ∘L ZInv ∘L (1 - Pκ) -
          (1 - P₀).adjoint ∘L (AInv - κ⁻¹ • (AInv ∘L B₀ ∘L DInv ∘L B₀.adjoint ∘L AInv)) ∘L
            (1 - P₀))
      (fun κ : ℝ ↦ κ⁻¹) := by
  intro AInv DInv A₁₁Inv P₀
  set C : ℝ := ‖B₀.adjoint ∘L AInv ∘L (1 - P₀)‖ ^ 2 * ‖DInv‖ *
    ‖B₀.adjoint ∘L AInv ∘L (1 - P₀) ∘L B₀‖ / δ
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Filter.eventually_atTop.mpr ⟨max 1 (C / c), fun κ hκ_ge ↦ ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (C / c)).trans hκ_ge)
  have hC_mul : C ≤ c * κ := by
    linarith [(div_le_iff₀ hc).mp ((le_max_right 1 (C / c)).trans hκ_ge)]
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ_pos)]
  refine (opNorm_projected_woodburyInv_sub_asymptotic_le
    B₀ hα hδ hβ hκ_pos hAadj hA hDadj hD hB₁).trans ?_
  exact (div_le_div_of_nonneg_right hC_mul (sq_nonneg κ)).trans_eq (by field_simp [hκ_pos.ne'])
end Asymptotics

/-! ### Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private def witnessDiagOneTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    (2 : ℝ) • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

private def witnessDiagOneHalf : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    (2⁻¹ : ℝ) • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

private def witnessB₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)

private def witnessB₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

private lemma witnessDiagOneTwo_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    witnessDiagOneTwo x i = if i = 0 then x 0 else 2 * x 1 := by
  simp only [witnessDiagOneTwo, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left, smul_eq_mul]
  fin_cases i <;> simp

private lemma witnessDiagOneHalf_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    witnessDiagOneHalf x i = if i = 0 then x 0 else 2⁻¹ * x 1 := by
  simp only [witnessDiagOneHalf, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left, smul_eq_mul]
  fin_cases i <;> simp

private lemma witnessB₀_apply (t : ℝ) (i : Fin 2) : witnessB₀ t i = if i = 0 then t else 0 := by
  simp only [witnessB₀, smulRight_apply, one_apply_eq_self, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp

private lemma witnessB₁_apply (t : ℝ) (i : Fin 2) : witnessB₁ t i = t := by
  simp only [witnessB₁, smulRight_apply, one_apply_eq_self, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul]
  fin_cases i <;> simp

private lemma witnessB₀_adjoint_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessB₀.adjoint x = x 0 := by
  simpa [PiLp.inner_apply, Fin.sum_univ_two, witnessB₀_apply] using adjoint_inner_left witnessB₀ 1 x

private lemma witnessB₁_adjoint_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessB₁.adjoint x = x 0 + x 1 := by
  simpa [PiLp.inner_apply, Fin.sum_univ_two, witnessB₁_apply] using adjoint_inner_left witnessB₁ 1 x

private lemma witnessDiagOneTwo_adjoint : witnessDiagOneTwo.adjoint = witnessDiagOneTwo := by
  refine ((eq_adjoint_iff witnessDiagOneTwo witnessDiagOneTwo).mpr fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, Fin.sum_univ_two, witnessDiagOneTwo_apply, RCLike.inner_apply,
    conj_trivial, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]; ring

private lemma witnessDiagOneTwo_coercive (w : EuclideanSpace ℝ (Fin 2)) :
    (1 : ℝ) * ‖w‖ ^ 2 ≤ ⟪witnessDiagOneTwo w, w⟫_ℝ := by
  rw [one_mul, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, witnessDiagOneTwo_apply, RCLike.inner_apply,
    conj_trivial, Real.norm_eq_abs, sq_abs, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    ite_false]
  nlinarith [sq_nonneg (w 1)]

private lemma witnessB₁_bounded_below (u : ℝ) : (1 : ℝ) * ‖u‖ ≤ ‖witnessB₁ u‖ := by
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg u) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [witnessB₁_apply, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg u]

/-- Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)` with `U₀ = ℝ` and `U₁ = ℝ`:
taking `A = diag(1, 2)`, `D = 1`, `B₀ t = (t, 0)`, and `B₁ t = (t, t)`, the unperturbed oblique
projector `P₀` is idempotent yet genuinely non-orthogonal (`P₀† ≠ P₀`), the exact perturbed
projected Woodbury inverse identity holds for every `κ > 0`, and the first-order `κ⁻¹` correction
operator `(1 - P₀)† ∘L A⁻¹ ∘L B₀ ∘L D⁻¹ ∘L B₀† ∘L A⁻¹ ∘L (1 - P₀)` is nonzero (evaluating to
`1 / 9` against `!₂[1, 0]`, with exact perturbed quadratic form `κ / (3 * κ + 1)`). -/
theorem exists_nontrivial_woodbury_obliqueProjector_finTwo :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (D : ℝ →L[ℝ] ℝ)
      (B₀ B₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      A.adjoint = A ∧ (∀ w, (1 : ℝ) * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) ∧
      D.adjoint = D ∧ (∀ u, (1 : ℝ) * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ) ∧ (∀ u, (1 : ℝ) * ‖u‖ ≤ ‖B₁ u‖) ∧
      let AInv := Ring.inverse A
      let DInv := Ring.inverse D
      let P₀ := obliqueProjector AInv B₁ (Ring.inverse (B₁.adjoint ∘L AInv ∘L B₁))
      P₀ ∘L P₀ = P₀ ∧ P₀.adjoint ≠ P₀ ∧
      (1 - P₀).adjoint ∘L (AInv ∘L B₀ ∘L DInv ∘L B₀.adjoint ∘L AInv) ∘L (1 - P₀) ≠ 0 ∧
      ∀ κ : ℝ, 0 < κ →
        let ZInv := Ring.inverse (woodburyPerturb A DInv B₀ κ)
        let Pκ := obliqueProjector ZInv B₁ (Ring.inverse (B₁.adjoint ∘L ZInv ∘L B₁))
        let RInv := Ring.inverse
          (woodburyReducedCapacitance D AInv B₀ B₁ (Ring.inverse (B₁.adjoint ∘L AInv ∘L B₁)) κ)
        (1 - Pκ).adjoint ∘L ZInv ∘L (1 - Pκ) =
          (1 - P₀).adjoint ∘L (AInv - AInv ∘L B₀ ∘L RInv ∘L B₀.adjoint ∘L AInv) ∘L (1 - P₀) ∧
        ⟪!₂[(1 : ℝ), 0], ((1 - Pκ).adjoint ∘L ZInv ∘L (1 - Pκ)) !₂[(1 : ℝ), 0]⟫_ℝ =
          κ / (3 * κ + 1) := by
  have hDcoer : ∀ u : ℝ, (1 : ℝ) * ‖u‖ ^ 2 ≤ ⟪(1 : ℝ →L[ℝ] ℝ) u, u⟫_ℝ := fun u ↦ by
    simp [Real.norm_eq_abs, sq_abs]
  refine ⟨witnessDiagOneTwo, 1, witnessB₀, witnessB₁, witnessDiagOneTwo_adjoint,
    witnessDiagOneTwo_coercive, adjoint_one, hDcoer, witnessB₁_bounded_below, ?_⟩
  have hAInv_eq : Ring.inverse witnessDiagOneTwo = witnessDiagOneHalf :=
    Ring.inverse_unit ⟨witnessDiagOneTwo, witnessDiagOneHalf,
      by ext x i; fin_cases i <;> simp [witnessDiagOneTwo_apply, witnessDiagOneHalf_apply],
      by ext x i; fin_cases i <;> simp [witnessDiagOneTwo_apply, witnessDiagOneHalf_apply]⟩
  have hA₁₁_eq : witnessB₁.adjoint ∘L witnessDiagOneHalf ∘L witnessB₁ = (3 / 2 : ℝ) • 1 := by
    ext; simp only [comp_apply, witnessB₁_adjoint_apply, witnessDiagOneHalf_apply, witnessB₁_apply,
      smul_apply, one_apply_eq_self, smul_eq_mul, ite_true, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, ite_false]; norm_num
  have hA₁₁Inv_eq : Ring.inverse (witnessB₁.adjoint ∘L witnessDiagOneHalf ∘L witnessB₁) =
      (2 / 3 : ℝ) • 1 :=
    hA₁₁_eq ▸ Ring.inverse_unit ⟨(3 / 2 : ℝ) • 1, (2 / 3 : ℝ) • 1, by ext; simp, by ext; simp⟩
  have hP₀_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      obliqueProjector witnessDiagOneHalf witnessB₁ ((2 / 3 : ℝ) • 1) x i =
        (2 / 3 : ℝ) * (x 0 + 2⁻¹ * x 1) := by
    simp only [obliqueProjector_apply, witnessB₁_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
      witnessB₁_adjoint_apply, witnessDiagOneHalf_apply, ite_true, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, ite_false]
  dsimp only
  rw [hAInv_eq, Ring.inverse_one (ℝ →L[ℝ] ℝ), hA₁₁Inv_eq]
  refine ⟨obliqueProjector_comp_self (by rw [hA₁₁_eq]; ext; simp), ?_, ?_, ?_⟩
  · intro hadj
    have h01 : ⟪obliqueProjector witnessDiagOneHalf witnessB₁ ((2 / 3 : ℝ) • 1) !₂[(1 : ℝ), 0],
        !₂[(0 : ℝ), 1]⟫_ℝ = ⟪!₂[(1 : ℝ), 0],
          obliqueProjector witnessDiagOneHalf witnessB₁ ((2 / 3 : ℝ) • 1) !₂[(0 : ℝ), 1]⟫_ℝ := by
      rw [← adjoint_inner_right, hadj]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, hP₀_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] at h01; norm_num at h01
  · intro h0
    have heval := congrArg
      (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        ⟪!₂[(1 : ℝ), 0], T !₂[(1 : ℝ), 0]⟫_ℝ) h0
    rw [zero_apply, inner_zero_right] at heval
    simp only [comp_apply, adjoint_inner_right, one_apply_eq_self, PiLp.inner_apply,
      Fin.sum_univ_two, PiLp.sub_apply, sub_apply, hP₀_apply, witnessDiagOneHalf_apply,
      witnessB₀_apply, witnessB₀_adjoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ite_false] at heval; norm_num at heval
  · intro κ hκ
    have hproj := projected_woodburyInv_ringInverse_eq witnessB₀ zero_lt_one zero_lt_one
      zero_lt_one hκ witnessDiagOneTwo_adjoint witnessDiagOneTwo_coercive adjoint_one hDcoer
      witnessB₁_bounded_below
    dsimp only at hproj
    rw [hAInv_eq, Ring.inverse_one (ℝ →L[ℝ] ℝ), hA₁₁Inv_eq] at hproj
    refine ⟨hproj, ?_⟩
    have hR_eq : woodburyReducedCapacitance (1 : ℝ →L[ℝ] ℝ) witnessDiagOneHalf witnessB₀
        witnessB₁ ((2 / 3 : ℝ) • 1) κ = (κ + 1 / 3) • 1 := by
      ext; simp only [woodburyReducedCapacitance_apply, sub_apply, one_apply_eq_self, smul_apply,
        smul_eq_mul, PiLp.sub_apply, hP₀_apply, witnessB₀_apply, witnessB₀_adjoint_apply,
        witnessDiagOneHalf_apply, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
      ring
    have hden : κ + 1 / 3 ≠ 0 := by linarith
    have hRInv_eq : Ring.inverse (woodburyReducedCapacitance (1 : ℝ →L[ℝ] ℝ) witnessDiagOneHalf
        witnessB₀ witnessB₁ ((2 / 3 : ℝ) • 1) κ) = (κ + 1 / 3)⁻¹ • 1 :=
      hR_eq ▸ Ring.inverse_unit ⟨(κ + 1 / 3) • 1, (κ + 1 / 3)⁻¹ • 1,
        by ext; simp; field_simp [hden], by ext; simp; field_simp [hden]⟩
    rw [hproj, hRInv_eq]
    simp only [comp_apply, adjoint_inner_right, sub_apply, one_apply_eq_self, smul_apply,
      smul_eq_mul, PiLp.sub_apply, PiLp.inner_apply, Fin.sum_univ_two, hP₀_apply,
      witnessDiagOneHalf_apply, witnessB₀_apply, witnessB₀_adjoint_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, ite_true,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
    have h3k : 3 * κ + 1 ≠ 0 := by linarith
    field_simp [hden, h3k]; ring

end Witness

end ContinuousLinearMap
