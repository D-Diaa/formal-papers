module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Carleman Commutator Calculus, Frequency Monotonicity, and Log-Convexity

This module develops the abstract Hilbert-space commutator and Rayleigh frequency-function calculus
underlying Carleman estimates, Hadamard three-lines interpolation, and Agmon–Donnelly–Fefferman /
Agmon–Nirenberg bidirectional unique continuation along abstract evolution equations.

## Main declarations

* `LinearMap.IsSkewSymmetric`: skew-symmetric linear endomorphisms on a real inner product space,
  characterized quadratically by `LinearMap.isSkewSymmetric_iff_inner_self_eq_zero`, with commutator
  identities `LinearMap.IsSymmetric.lie_of_isSkewSymmetric`,
  `LinearMap.two_mul_inner_eq_inner_lie_self`, and
  `LinearMap.norm_add_sq_eq_of_isSymmetric_of_isSkewSymmetric`.
* `TauCeti.PDE.planarReflectOp` and `TauCeti.PDE.planarQuarterTurnOp`: explicit symmetric and
  skew-symmetric operators on `EuclideanSpace ℝ (Fin 2)` with non-vanishing commutator
  (`TauCeti.PDE.lie_planarReflectOp_planarQuarterTurnOp_ne_zero`).
* `TauCeti.PDE.carlemanEnergy`, `TauCeti.PDE.carlemanDirichlet`, `TauCeti.PDE.carlemanFrequency`,
  and `TauCeti.PDE.carlemanResidual`: Carleman energy, symmetric Dirichlet functional, Rayleigh
  frequency quotient, and evolution residual along a curve `f : ℝ → E`.
* `TauCeti.PDE.hasDerivAt_carlemanEnergy` and `TauCeti.PDE.hasDerivAt_carlemanDirichlet`:
  first-order derivative identities for the Carleman energy and symmetric Dirichlet functionals.
* `TauCeti.PDE.hasDerivAt_carlemanFrequency`,
  `TauCeti.PDE.neg_add_half_sq_le_of_hasDerivAt_carlemanFrequency`,
  `TauCeti.PDE.neg_add_half_sq_le_deriv_carlemanFrequency`, and
  `TauCeti.PDE.deriv_carlemanFrequency_nonneg`: Agmon–Donnelly–Fefferman Rayleigh frequency
  derivative formula and quantitative monotonicity lower bounds.
* `TauCeti.PDE.le_exp_mul_rpow_of_convexOn_log_add_sq`,
  `TauCeti.PDE.eq_zero_on_Icc_of_convexOn_log_add_sq`, and
  `TauCeti.PDE.le_exp_mul_rpow_of_convexOn_log_add_sq_Ioo`: Hadamard three-lines Carleman
  interpolation and scalar unique continuation under quadratically shifted logarithmic convexity.
* `TauCeti.PDE.eq_zero_on_Icc_of_carlemanResidual_le` and
  `TauCeti.PDE.exists_nonzero_carleman_evolution_witness`: Agmon–Nirenberg bidirectional unique
  continuation under linear evolution residuals and an active non-zero planar spiral witness.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace LinearMap

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A (not necessarily bounded) linear endomorphism on a real inner product space is
skew-symmetric if `⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ` for all `x, y : E`. -/
def IsSkewSymmetric (A : E →ₗ[ℝ] E) : Prop := ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ

/-- Characterizes `LinearMap.IsSkewSymmetric` as the pointwise identity
`⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ` for all `x, y : E`. -/
@[grind =]
theorem isSkewSymmetric_iff {A : E →ₗ[ℝ] E} :
    A.IsSkewSymmetric ↔ ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ := by rfl

/-- Applying skew-symmetry of `A` to `⟪A x, y⟫_ℝ`. -/
theorem IsSkewSymmetric.inner_left {A : E →ₗ[ℝ] E} (hA : A.IsSkewSymmetric) (x y : E) :
    ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ := hA x y

/-- The zero endomorphism on a real inner product space is skew-symmetric. -/
@[aesop safe apply]
protected theorem IsSkewSymmetric.zero : (0 : E →ₗ[ℝ] E).IsSkewSymmetric := fun x y ↦ by simp

/-- The negation of a skew-symmetric endomorphism is skew-symmetric. -/
@[aesop safe apply]
protected theorem IsSkewSymmetric.neg {A : E →ₗ[ℝ] E} (hA : A.IsSkewSymmetric) :
    (-A).IsSkewSymmetric := fun x y ↦ by
  rw [LinearMap.neg_apply, inner_neg_left, hA x y, LinearMap.neg_apply, inner_neg_right]

/-- An endomorphism is skew-symmetric iff its negation is skew-symmetric. -/
theorem isSkewSymmetric_neg_iff {A : E →ₗ[ℝ] E} : (-A).IsSkewSymmetric ↔ A.IsSkewSymmetric :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, IsSkewSymmetric.neg⟩

/-- The sum of two skew-symmetric endomorphisms is skew-symmetric. -/
@[aesop safe apply]
protected theorem IsSkewSymmetric.add {A B : E →ₗ[ℝ] E}
    (hA : A.IsSkewSymmetric) (hB : B.IsSkewSymmetric) : (A + B).IsSkewSymmetric := fun x y ↦ by
  rw [LinearMap.add_apply, inner_add_left, hA x y, hB x y, LinearMap.add_apply, inner_add_right,
    neg_add]

/-- The difference of two skew-symmetric endomorphisms is skew-symmetric. -/
@[aesop safe apply]
protected theorem IsSkewSymmetric.sub {A B : E →ₗ[ℝ] E}
    (hA : A.IsSkewSymmetric) (hB : B.IsSkewSymmetric) : (A - B).IsSkewSymmetric := fun x y ↦ by
  rw [sub_eq_add_neg]; exact (hA.add hB.neg) x y

/-- Real scalar multiples of a skew-symmetric endomorphism are skew-symmetric. -/
@[aesop safe apply]
protected theorem IsSkewSymmetric.smul (c : ℝ) {A : E →ₗ[ℝ] E} (hA : A.IsSkewSymmetric) :
    (c • A).IsSkewSymmetric := fun x y ↦ by
  rw [LinearMap.smul_apply, real_inner_smul_left, hA x y, LinearMap.smul_apply,
    real_inner_smul_right, mul_neg]

/-- Conjugation by a linear isometric equivalence preserves `LinearMap.IsSkewSymmetric`. -/
theorem isSkewSymmetric_linearIsometryEquiv_conj_iff {F : Type*}
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →ₗ[ℝ] E) (e : E ≃ₗᵢ[ℝ] F) :
    (e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap).IsSkewSymmetric ↔ A.IsSkewSymmetric :=
  ⟨fun h x y ↦ by simpa [LinearIsometryEquiv.inner_map_eq_flip] using h (e x) (e y),
   fun h x y ↦ by simp [LinearIsometryEquiv.inner_map_eq_flip, h (e.symm x) (e.symm y)]⟩

/-- If `A` is skew-symmetric, then `⟪A x, x⟫_ℝ = 0` for every `x : E`. -/
theorem IsSkewSymmetric.inner_self_eq_zero {A : E →ₗ[ℝ] E} (hA : A.IsSkewSymmetric) (x : E) :
    ⟪A x, x⟫_ℝ = 0 := by
  have h := hA x x; rw [← real_inner_comm x (A x)] at h; linarith

/-- If `A` is skew-symmetric, then `⟪x, A x⟫_ℝ = 0` for every `x : E`. -/
theorem IsSkewSymmetric.inner_self_right_eq_zero {A : E →ₗ[ℝ] E} (hA : A.IsSkewSymmetric) (x : E) :
    ⟪x, A x⟫_ℝ = 0 := by rw [real_inner_comm, hA.inner_self_eq_zero]

/-- Quadratic characterization of skew-symmetry: `A` is skew-symmetric iff `⟪A x, x⟫_ℝ = 0` for all
`x : E`. -/
theorem isSkewSymmetric_iff_inner_self_eq_zero {A : E →ₗ[ℝ] E} :
    A.IsSkewSymmetric ↔ ∀ x, ⟪A x, x⟫_ℝ = 0 := by
  refine ⟨IsSkewSymmetric.inner_self_eq_zero, fun h x y ↦ ?_⟩
  have hxy := h (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h x, h y,
    real_inner_comm x (A y)] at hxy; linarith

private lemma lie_apply_sub (S A : E →ₗ[ℝ] E) (x : E) : ⁅S, A⁆ x = S (A x) - A (S x) := by
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]

/-- If `S` is symmetric and `A` is skew-symmetric on a real inner product space, then their
commutator `⁅S, A⁆` is symmetric. -/
theorem IsSymmetric.lie_of_isSkewSymmetric {S A : E →ₗ[ℝ] E}
    (hS : S.IsSymmetric) (hA : A.IsSkewSymmetric) : (⁅S, A⁆).IsSymmetric := fun x y ↦ by
  rw [lie_apply_sub, lie_apply_sub, inner_sub_left, inner_sub_right,
    hS (A x) y, hA x (S y), hA (S x) y, hS x (A y)]; ring

/-- Commutator cross-term identity: when `S` is symmetric and `A` is skew-symmetric,
`2 * ⟪S x, A x⟫_ℝ = ⟪⁅S, A⁆ x, x⟫_ℝ`. -/
theorem two_mul_inner_eq_inner_lie_self {S A : E →ₗ[ℝ] E}
    (hS : S.IsSymmetric) (hA : A.IsSkewSymmetric) (x : E) :
    2 * ⟪S x, A x⟫_ℝ = ⟪⁅S, A⁆ x, x⟫_ℝ := by
  rw [lie_apply_sub, inner_sub_left, hS (A x) x, hA (S x) x, real_inner_comm (A x) (S x)]; ring

/-- Commutator norm-square expansion: when `S` is symmetric and `A` is skew-symmetric,
`‖S x + A x‖ ^ 2 = ‖S x‖ ^ 2 + ‖A x‖ ^ 2 + ⟪⁅S, A⁆ x, x⟫_ℝ`. -/
theorem norm_add_sq_eq_of_isSymmetric_of_isSkewSymmetric {S A : E →ₗ[ℝ] E}
    (hS : S.IsSymmetric) (hA : A.IsSkewSymmetric) (x : E) :
    ‖S x + A x‖ ^ 2 = ‖S x‖ ^ 2 + ‖A x‖ ^ 2 + ⟪⁅S, A⁆ x, x⟫_ℝ := by
  rw [norm_add_sq_real, ← two_mul_inner_eq_inner_lie_self hS hA x]; ring

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a normed real inner product space, any endomorphism that is both symmetric and
skew-symmetric is zero. -/
theorem IsSymmetric.eq_zero_of_isSkewSymmetric {T : E →ₗ[ℝ] E}
    (hSym : T.IsSymmetric) (hSkew : T.IsSkewSymmetric) : T = 0 :=
  hSym.inner_map_self_eq_zero.mp hSkew.inner_self_eq_zero

end Normed

end LinearMap

namespace TauCeti.PDE

noncomputable section PlanarOperators

/-- Reflection `(x₀, x₁) ↦ (x₀, -x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarReflectOp : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Pointwise unfolding equation for `TauCeti.PDE.planarReflectOp`. -/
theorem planarReflectOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectOp x = !₂[x 0, -x 1] := by rfl

/-- The `0`-th coordinate of `planarReflectOp x` is `x 0`. -/
@[simp, grind =] theorem planarReflectOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectOp x 0 = x 0 := by rfl

/-- The `1`-st coordinate of `planarReflectOp x` is `-x 1`. -/
@[simp, grind =] theorem planarReflectOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectOp x 1 = -x 1 := by rfl

/-- Counterclockwise quarter-turn rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarQuarterTurnOp : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[-x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Pointwise unfolding equation for `TauCeti.PDE.planarQuarterTurnOp`. -/
theorem planarQuarterTurnOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurnOp x = !₂[-x 1, x 0] := by rfl

/-- The `0`-th coordinate of `planarQuarterTurnOp x` is `-x 1`. -/
@[simp, grind =] theorem planarQuarterTurnOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurnOp x 0 = -x 1 := by rfl

/-- The `1`-st coordinate of `planarQuarterTurnOp x` is `x 0`. -/
@[simp, grind =] theorem planarQuarterTurnOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurnOp x 1 = x 0 := by rfl

/-- The planar reflection `planarReflectOp` is symmetric on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSymmetric_planarReflectOp : planarReflectOp.IsSymmetric := fun x y ↦ by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarReflectOp_apply_zero,
    planarReflectOp_apply_one]; ring

/-- The planar reflection `planarReflectOp` is not skew-symmetric. -/
theorem not_isSkewSymmetric_planarReflectOp : ¬ planarReflectOp.IsSkewSymmetric := by
  rw [LinearMap.isSkewSymmetric_iff_inner_self_eq_zero]; intro h; have h0 := h (!₂[1, 0])
  simp [PiLp.inner_apply, Fin.sum_univ_two] at h0

/-- The quarter-turn rotation `planarQuarterTurnOp` is skew-symmetric on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isSkewSymmetric_planarQuarterTurnOp : planarQuarterTurnOp.IsSkewSymmetric := by
  rw [LinearMap.isSkewSymmetric_iff]; intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarQuarterTurnOp_apply_zero,
    planarQuarterTurnOp_apply_one]; ring

/-- The quarter-turn rotation `planarQuarterTurnOp` is not symmetric. -/
theorem not_isSymmetric_planarQuarterTurnOp : ¬ planarQuarterTurnOp.IsSymmetric := by
  intro h; have h01 := h (!₂[1, 0]) (!₂[0, 1])
  norm_num [PiLp.inner_apply, Fin.sum_univ_two] at h01

/-- The commutator `⁅planarReflectOp, planarQuarterTurnOp⁆` on `EuclideanSpace ℝ (Fin 2)` is
nonzero. -/
theorem lie_planarReflectOp_planarQuarterTurnOp_ne_zero :
    ⁅planarReflectOp, planarQuarterTurnOp⁆ ≠ 0 := by
  intro h
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (DFunLike.congr_fun h (!₂[1, 0]))
  rw [LinearMap.lie_apply_sub] at h2
  simp only [LinearMap.zero_apply, PiLp.sub_apply, PiLp.zero_apply, planarReflectOp_apply_one,
    planarQuarterTurnOp_apply_one, planarReflectOp_apply_zero] at h2; norm_num at h2

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: there exists a
skew-symmetric endomorphism that is not symmetric. -/
theorem exists_isSkewSymmetric_and_not_isSymmetric :
    ∃ A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      A.IsSkewSymmetric ∧ ¬ A.IsSymmetric :=
  ⟨planarQuarterTurnOp, isSkewSymmetric_planarQuarterTurnOp, not_isSymmetric_planarQuarterTurnOp⟩

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: there exists a symmetric
endomorphism that is not skew-symmetric. -/
theorem exists_isSymmetric_and_not_isSkewSymmetric :
    ∃ S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      S.IsSymmetric ∧ ¬ S.IsSkewSymmetric :=
  ⟨planarReflectOp, isSymmetric_planarReflectOp, not_isSkewSymmetric_planarReflectOp⟩

end PlanarOperators

section CarlemanFunctionalsSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Carleman energy `H_f(t) = ⟪f t, f t⟫_ℝ = ‖f t‖ ^ 2` along a curve `f : ℝ → E`. -/
def carlemanEnergy (f : ℝ → E) (t : ℝ) : ℝ := ⟪f t, f t⟫_ℝ

/-- Function-level unfolding equation for `TauCeti.PDE.carlemanEnergy`. -/
theorem carlemanEnergy_def (f : ℝ → E) : carlemanEnergy f = fun t ↦ ⟪f t, f t⟫_ℝ := by rfl

/-- Evaluation formula `carlemanEnergy f t = ⟪f t, f t⟫_ℝ`. -/
@[simp, grind =] theorem carlemanEnergy_apply (f : ℝ → E) (t : ℝ) :
    carlemanEnergy f t = ⟪f t, f t⟫_ℝ := by rfl

/-- The Carleman energy `H_f(t)` equals the squared norm `‖f t‖ ^ 2`. -/
theorem carlemanEnergy_eq_norm_sq (f : ℝ → E) (t : ℝ) : carlemanEnergy f t = ‖f t‖ ^ 2 :=
  real_inner_self_eq_norm_sq (f t)

/-- The Carleman energy is everywhere nonnegative. -/
theorem carlemanEnergy_nonneg (f : ℝ → E) (t : ℝ) : 0 ≤ carlemanEnergy f t :=
  real_inner_self_nonneg

/-- Symmetric Dirichlet functional `D_{S,f}(t) = ⟪S t (f t), f t⟫_ℝ` along `f : ℝ → E`. -/
def carlemanDirichlet (S : ℝ → E →ₗ[ℝ] E) (f : ℝ → E) (t : ℝ) : ℝ := ⟪S t (f t), f t⟫_ℝ

/-- Function-level unfolding equation for `TauCeti.PDE.carlemanDirichlet`. -/
theorem carlemanDirichlet_def (S : ℝ → E →ₗ[ℝ] E) (f : ℝ → E) :
    carlemanDirichlet S f = fun t ↦ ⟪S t (f t), f t⟫_ℝ := by rfl

/-- Evaluation formula `carlemanDirichlet S f t = ⟪S t (f t), f t⟫_ℝ`. -/
@[simp, grind =] theorem carlemanDirichlet_apply (S : ℝ → E →ₗ[ℝ] E) (f : ℝ → E) (t : ℝ) :
    carlemanDirichlet S f t = ⟪S t (f t), f t⟫_ℝ := by rfl

/-- Rayleigh frequency quotient `N_{S,f}(t) = D_{S,f}(t) / H_f(t)` along `f : ℝ → E`. -/
noncomputable def carlemanFrequency (S : ℝ → E →ₗ[ℝ] E) (f : ℝ → E) (t : ℝ) : ℝ :=
  carlemanDirichlet S f t / carlemanEnergy f t

/-- Function-level unfolding equation for `TauCeti.PDE.carlemanFrequency`. -/
theorem carlemanFrequency_def (S : ℝ → E →ₗ[ℝ] E) (f : ℝ → E) :
    carlemanFrequency S f = fun t ↦ carlemanDirichlet S f t / carlemanEnergy f t := by rfl

/-- Evaluation formula `carlemanFrequency S f t = carlemanDirichlet S f t / carlemanEnergy f t`. -/
@[simp, grind =] theorem carlemanFrequency_apply (S : ℝ → E →ₗ[ℝ] E) (f : ℝ → E) (t : ℝ) :
    carlemanFrequency S f t = carlemanDirichlet S f t / carlemanEnergy f t := by rfl

/-- Clearing the denominator in `carlemanFrequency` when `carlemanEnergy f t ≠ 0`. -/
theorem carlemanFrequency_mul_carlemanEnergy {S : ℝ → E →ₗ[ℝ] E} {f : ℝ → E} {t : ℝ}
    (hH : carlemanEnergy f t ≠ 0) :
    carlemanFrequency S f t * carlemanEnergy f t = carlemanDirichlet S f t :=
  div_mul_cancel₀ _ hH

/-- Evolution residual `R_{S,A}(f, g)(t) = g t - S t (f t) - A t (f t)` along `f, g : ℝ → E`. -/
def carlemanResidual (S A : ℝ → E →ₗ[ℝ] E) (f g : ℝ → E) (t : ℝ) : E :=
  g t - S t (f t) - A t (f t)

/-- Function-level unfolding equation for `TauCeti.PDE.carlemanResidual`. -/
theorem carlemanResidual_def (S A : ℝ → E →ₗ[ℝ] E) (f g : ℝ → E) :
    carlemanResidual S A f g = fun t ↦ g t - S t (f t) - A t (f t) := by rfl

/-- Evaluation formula `carlemanResidual S A f g t = g t - S t (f t) - A t (f t)`. -/
@[simp, grind =] theorem carlemanResidual_apply (S A : ℝ → E →ₗ[ℝ] E) (f g : ℝ → E) (t : ℝ) :
    carlemanResidual S A f g t = g t - S t (f t) - A t (f t) := by rfl

/-- Decomposition `g t = S t (f t) + A t (f t) + carlemanResidual S A f g t`. -/
theorem eq_add_add_carlemanResidual (S A : ℝ → E →ₗ[ℝ] E) (f g : ℝ → E) (t : ℝ) :
    g t = S t (f t) + A t (f t) + carlemanResidual S A f g t := by
  rw [carlemanResidual_apply]; abel

end CarlemanFunctionalsSeminormed

section CarlemanFunctionalsNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a normed real inner product space, `carlemanEnergy f t = 0` iff `f t = 0`. -/
theorem carlemanEnergy_eq_zero_iff {f : ℝ → E} {t : ℝ} : carlemanEnergy f t = 0 ↔ f t = 0 := by
  rw [carlemanEnergy_apply, inner_self_eq_zero]

/-- On a normed real inner product space, `0 < carlemanEnergy f t` iff `f t ≠ 0`. -/
theorem carlemanEnergy_pos_iff {f : ℝ → E} {t : ℝ} : 0 < carlemanEnergy f t ↔ f t ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, carlemanEnergy_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨carlemanEnergy_nonneg f t, h⟩⟩

end CarlemanFunctionalsNormed

section CarlemanDerivatives

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasDerivAt_mkCLM_comp {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ SeparationQuotient.mkCLM ℝ E (f s))
      (SeparationQuotient.mkCLM ℝ E f') t := by
  let q := SeparationQuotient.mkCLM ℝ E
  refine ⟨(q.isBigOTVS_fun_comp.trans_isLittleOTVS hf.isLittleOTVS).congr_left fun p ↦ ?_⟩
  simp [q]

private lemma hasDerivAt_inner_seminormed {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ⟪f s, g s⟫_ℝ) (⟪f t, g'⟫_ℝ + ⟪f', g t⟫_ℝ) t :=
  (hasDerivAt_mkCLM_comp hf).inner ℝ (hasDerivAt_mkCLM_comp hg)

/-- First-order derivative of the Carleman energy: if `f` has derivative `f' t` at `t` and `A t` is
skew-symmetric, then `carlemanEnergy f` has derivative
`2 * carlemanDirichlet S f t + 2 * ⟪carlemanResidual S A f f' t, f t⟫_ℝ` at `t`. -/
theorem hasDerivAt_carlemanEnergy (S : ℝ → E →ₗ[ℝ] E) {A : ℝ → E →ₗ[ℝ] E}
    {f f' : ℝ → E} {t : ℝ} (hf : HasDerivAt f (f' t) t) (hA : (A t).IsSkewSymmetric) :
    HasDerivAt (carlemanEnergy f)
      (2 * carlemanDirichlet S f t + 2 * ⟪carlemanResidual S A f f' t, f t⟫_ℝ) t := by
  have h1 : HasDerivAt (carlemanEnergy f) (⟪f t, f' t⟫_ℝ + ⟪f' t, f t⟫_ℝ) t := by
    rw [carlemanEnergy_def]; exact hasDerivAt_inner_seminormed hf hf
  refine h1.congr_deriv ?_
  rw [real_inner_comm (f' t) (f t), eq_add_add_carlemanResidual S A f f' t,
    inner_add_left, inner_add_left, hA.inner_self_eq_zero (f t), carlemanDirichlet_apply]; ring

/-- Specialization of `hasDerivAt_carlemanEnergy` when `carlemanResidual S A f f' t = 0`. -/
theorem hasDerivAt_carlemanEnergy_of_carlemanResidual_eq_zero
    {S A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t : ℝ}
    (hf : HasDerivAt f (f' t) t) (hA : (A t).IsSkewSymmetric)
    (hR : carlemanResidual S A f f' t = 0) :
    HasDerivAt (carlemanEnergy f) (2 * carlemanDirichlet S f t) t := by
  have h := hasDerivAt_carlemanEnergy S hf hA
  rwa [hR, inner_zero_left, mul_zero, add_zero] at h

/-- First-order derivative of the symmetric Dirichlet functional: if `f` has derivative `f' t` at
`t`, `s ↦ S s (f s)` has derivative `S't (f t) + S t (f' t)` at `t`, `S t` is symmetric, and `A t`
is skew-symmetric, then `carlemanDirichlet S f` has derivative
`2 * ‖S t (f t)‖ ^ 2 + ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ +
  2 * ⟪carlemanResidual S A f f' t, S t (f t)⟫_ℝ` at `t`. -/
theorem hasDerivAt_carlemanDirichlet {S : ℝ → E →ₗ[ℝ] E} {S't : E →ₗ[ℝ] E}
    {A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t : ℝ}
    (hf : HasDerivAt f (f' t) t)
    (hSf : HasDerivAt (fun s ↦ S s (f s)) (S't (f t) + S t (f' t)) t)
    (hS : (S t).IsSymmetric) (hA : (A t).IsSkewSymmetric) :
    HasDerivAt (carlemanDirichlet S f)
      (2 * ‖S t (f t)‖ ^ 2 + ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ +
        2 * ⟪carlemanResidual S A f f' t, S t (f t)⟫_ℝ) t := by
  have h1 : HasDerivAt (carlemanDirichlet S f)
      (⟪S t (f t), f' t⟫_ℝ + ⟪S't (f t) + S t (f' t), f t⟫_ℝ) t := by
    rw [carlemanDirichlet_def]; exact hasDerivAt_inner_seminormed hSf hf
  refine h1.congr_deriv ?_
  rw [inner_add_left, hS (f' t) (f t), real_inner_comm (f' t) (S t (f t)),
    LinearMap.add_apply, inner_add_left, ← LinearMap.two_mul_inner_eq_inner_lie_self hS hA (f t)]
  nth_rw 1 [eq_add_add_carlemanResidual S A f f' t]
  nth_rw 1 [eq_add_add_carlemanResidual S A f f' t]
  rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq (S t (f t)),
    real_inner_comm (A t (f t)) (S t (f t))]; ring

/-- **Agmon–Donnelly–Fefferman Rayleigh frequency derivative identity.** At any time `t` with
`0 < carlemanEnergy f t`, setting `w_t = S t (f t) - carlemanFrequency S f t • f t` and
`R_0 = carlemanResidual S A f f' t`, `carlemanFrequency S f` has derivative at `t` equal to
`(2 * ‖w_t‖ ^ 2 + 2 * ⟪R_0, w_t⟫_ℝ) / ‖f t‖ ^ 2 + ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ / ‖f t‖ ^ 2`. -/
theorem hasDerivAt_carlemanFrequency {S : ℝ → E →ₗ[ℝ] E} {S't : E →ₗ[ℝ] E}
    {A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t : ℝ}
    (hf : HasDerivAt f (f' t) t)
    (hSf : HasDerivAt (fun s ↦ S s (f s)) (S't (f t) + S t (f' t)) t)
    (hS : (S t).IsSymmetric) (hA : (A t).IsSkewSymmetric) (hH : 0 < carlemanEnergy f t) :
    HasDerivAt (carlemanFrequency S f)
      ((2 * ‖S t (f t) - carlemanFrequency S f t • f t‖ ^ 2 +
          2 * ⟪carlemanResidual S A f f' t, S t (f t) - carlemanFrequency S f t • f t⟫_ℝ) /
          ‖f t‖ ^ 2 +
        ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ / ‖f t‖ ^ 2) t := by
  have hquot : HasDerivAt (carlemanFrequency S f)
      (((2 * ‖S t (f t)‖ ^ 2 + ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ +
          2 * ⟪carlemanResidual S A f f' t, S t (f t)⟫_ℝ) * carlemanEnergy f t -
        carlemanDirichlet S f t *
          (2 * carlemanDirichlet S f t + 2 * ⟪carlemanResidual S A f f' t, f t⟫_ℝ)) /
        carlemanEnergy f t ^ 2) t := by
    rw [carlemanFrequency_def]
    exact (hasDerivAt_carlemanDirichlet hf hSf hS hA).div (hasDerivAt_carlemanEnergy S hf hA) hH.ne'
  refine hquot.congr_deriv ?_
  set H := ‖f t‖ ^ 2
  have hH_eq : carlemanEnergy f t = H := carlemanEnergy_eq_norm_sq f t
  have hH_ne : H ≠ 0 := (hH_eq ▸ hH).ne'
  set D := carlemanDirichlet S f t
  set N := carlemanFrequency S f t
  have hNH : N * H = D := hH_eq ▸ carlemanFrequency_mul_carlemanEnergy hH.ne'
  have hw_sq : ‖S t (f t) - N • f t‖ ^ 2 * H = ‖S t (f t)‖ ^ 2 * H - D ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, ← carlemanDirichlet_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    calc (‖S t (f t)‖ ^ 2 - 2 * (N * D) + N ^ 2 * H) * H
        = ‖S t (f t)‖ ^ 2 * H - 2 * (N * H) * D + (N * H) ^ 2 := by ring
      _ = ‖S t (f t)‖ ^ 2 * H - D ^ 2 := by rw [hNH]; ring
  have hw_inner : ⟪carlemanResidual S A f f' t, S t (f t) - N • f t⟫_ℝ * H =
      ⟪carlemanResidual S A f f' t, S t (f t)⟫_ℝ * H -
        D * ⟪carlemanResidual S A f f' t, f t⟫_ℝ := by
    rw [inner_sub_right, inner_smul_right]
    calc (⟪carlemanResidual S A f f' t, S t (f t)⟫_ℝ -
            N * ⟪carlemanResidual S A f f' t, f t⟫_ℝ) * H
        = ⟪carlemanResidual S A f f' t, S t (f t)⟫_ℝ * H -
            (N * H) * ⟪carlemanResidual S A f f' t, f t⟫_ℝ := by ring
      _ = _ := by rw [hNH]
  rw [hH_eq]
  apply (mul_left_inj' (pow_ne_zero 2 hH_ne)).mp
  have hmul1 : ((2 * ‖S t (f t) - N • f t‖ ^ 2 +
        2 * ⟪carlemanResidual S A f f' t, S t (f t) - N • f t⟫_ℝ) / H +
      ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ / H) * H ^ 2 =
      2 * (‖S t (f t) - N • f t‖ ^ 2 * H) +
        2 * (⟪carlemanResidual S A f f' t, S t (f t)⟫_ℝ * H -
          D * ⟪carlemanResidual S A f f' t, f t⟫_ℝ) +
        ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ * H := by rw [← hw_inner]; field_simp
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hH_ne), hmul1, hw_sq]; ring

private lemma frequency_deriv_val_ge {S : ℝ → E →ₗ[ℝ] E} {S't : E →ₗ[ℝ] E}
    {A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t κ M : ℝ}
    (hH : 0 < carlemanEnergy f t)
    (hcomm : -κ * ‖f t‖ ^ 2 ≤ ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ)
    (hR : ‖carlemanResidual S A f f' t‖ ≤ M * ‖f t‖) :
    -(κ + 1 / 2 * M ^ 2) ≤
      (2 * ‖S t (f t) - carlemanFrequency S f t • f t‖ ^ 2 +
          2 * ⟪carlemanResidual S A f f' t, S t (f t) - carlemanFrequency S f t • f t⟫_ℝ) /
          ‖f t‖ ^ 2 +
        ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ / ‖f t‖ ^ 2 := by
  set w := S t (f t) - carlemanFrequency S f t • f t
  set R₀ := carlemanResidual S A f f' t
  have hH_pos : 0 < ‖f t‖ ^ 2 := carlemanEnergy_eq_norm_sq f t ▸ hH
  have hsq_expand : ‖(2 : ℝ) • w + R₀‖ ^ 2 = 4 * ‖w‖ ^ 2 + 4 * ⟪R₀, w⟫_ℝ + ‖R₀‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm w R₀]; ring
  have hR_sq : ‖R₀‖ ^ 2 ≤ M ^ 2 * ‖f t‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg R₀) hR 2).trans_eq (mul_pow M ‖f t‖ 2)
  have hdiv1 : -(1 / 2 * M ^ 2) ≤ (2 * ‖w‖ ^ 2 + 2 * ⟪R₀, w⟫_ℝ) / ‖f t‖ ^ 2 :=
    (le_div_iff₀ hH_pos).mpr (by linarith [sq_nonneg ‖(2 : ℝ) • w + R₀‖, hsq_expand, hR_sq])
  linarith [(le_div_iff₀ hH_pos).mpr hcomm]

/-- **Quantitative Rayleigh frequency monotonicity (`HasDerivAt` form).** Under
`0 < carlemanEnergy f t`, `-κ * ‖f t‖ ^ 2 ≤ ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ`, and
`‖carlemanResidual S A f f' t‖ ≤ M * ‖f t‖`, any derivative `N'` of `carlemanFrequency S f` at `t`
satisfies `-(κ + (1 / 2) * M ^ 2) ≤ N'`. -/
theorem neg_add_half_sq_le_of_hasDerivAt_carlemanFrequency
    {S : ℝ → E →ₗ[ℝ] E} {S't : E →ₗ[ℝ] E} {A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E}
    {t κ M N' : ℝ} (hf : HasDerivAt f (f' t) t)
    (hSf : HasDerivAt (fun s ↦ S s (f s)) (S't (f t) + S t (f' t)) t)
    (hS : (S t).IsSymmetric) (hA : (A t).IsSkewSymmetric) (hH : 0 < carlemanEnergy f t)
    (hcomm : -κ * ‖f t‖ ^ 2 ≤ ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ)
    (hR : ‖carlemanResidual S A f f' t‖ ≤ M * ‖f t‖)
    (hN : HasDerivAt (carlemanFrequency S f) N' t) :
    -(κ + 1 / 2 * M ^ 2) ≤ N' := by
  rw [hN.unique (hasDerivAt_carlemanFrequency hf hSf hS hA hH)]
  exact frequency_deriv_val_ge hH hcomm hR

/-- **Quantitative Rayleigh frequency monotonicity (`deriv` form).** Under the Carleman commutator
lower bound `-κ * ‖f t‖ ^ 2 ≤ ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ` and linear residual bound
`‖carlemanResidual S A f f' t‖ ≤ M * ‖f t‖` at `t` with `0 < carlemanEnergy f t`, one has
`-(κ + (1 / 2) * M ^ 2) ≤ deriv (carlemanFrequency S f) t`. -/
theorem neg_add_half_sq_le_deriv_carlemanFrequency
    {S : ℝ → E →ₗ[ℝ] E} {S't : E →ₗ[ℝ] E} {A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E}
    {t κ M : ℝ} (hf : HasDerivAt f (f' t) t)
    (hSf : HasDerivAt (fun s ↦ S s (f s)) (S't (f t) + S t (f' t)) t)
    (hS : (S t).IsSymmetric) (hA : (A t).IsSkewSymmetric) (hH : 0 < carlemanEnergy f t)
    (hcomm : -κ * ‖f t‖ ^ 2 ≤ ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ)
    (hR : ‖carlemanResidual S A f f' t‖ ≤ M * ‖f t‖) :
    -(κ + 1 / 2 * M ^ 2) ≤ deriv (carlemanFrequency S f) t := by
  rw [(hasDerivAt_carlemanFrequency hf hSf hS hA hH).deriv]
  exact frequency_deriv_val_ge hH hcomm hR

/-- Exact monotonicity specialization: when `carlemanResidual S A f f' t = 0` and
`0 ≤ ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ` with `0 < carlemanEnergy f t`, one has
`0 ≤ deriv (carlemanFrequency S f) t`. -/
theorem deriv_carlemanFrequency_nonneg
    {S : ℝ → E →ₗ[ℝ] E} {S't : E →ₗ[ℝ] E} {A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t : ℝ}
    (hf : HasDerivAt f (f' t) t)
    (hSf : HasDerivAt (fun s ↦ S s (f s)) (S't (f t) + S t (f' t)) t)
    (hS : (S t).IsSymmetric) (hA : (A t).IsSkewSymmetric) (hH : 0 < carlemanEnergy f t)
    (hcomm : 0 ≤ ⟪(S't + ⁅S t, A t⁆) (f t), f t⟫_ℝ)
    (hR : carlemanResidual S A f f' t = 0) :
    0 ≤ deriv (carlemanFrequency S f) t := by
  have h := neg_add_half_sq_le_deriv_carlemanFrequency (κ := 0) (M := 0) hf hSf hS hA hH
    (by simpa using hcomm) (by rw [hR, norm_zero, zero_mul])
  linarith

end CarlemanDerivatives

section ShiftedLogConvexity

private lemma tendsto_right_approx {a b : ℝ} (hab : a < b) :
    (∀ n : ℕ, a + (b - a) / ((n : ℝ) + 2) ∈ Ioo a b) ∧
      Tendsto (fun n : ℕ ↦ a + (b - a) / ((n : ℝ) + 2)) atTop (𝓝 a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨fun n ↦ ⟨by linarith [show 0 < (b - a) / ((n : ℝ) + 2) by positivity],
    by linarith [div_lt_self hba (show (1 : ℝ) < (n : ℝ) + 2 by
      linarith [Nat.cast_nonneg (α := ℝ) n])]⟩, ?_⟩
  simpa using (tendsto_const_nhds (x := a)).add
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma exists_last_zero_in_Icc {H : ℝ → ℝ} {tStar s : ℝ}
    (hts : tStar < s) (hcont : ContinuousOn H (Icc tStar s))
    (hnonneg : ∀ t ∈ Icc tStar s, 0 ≤ H t) (h0 : H tStar = 0) (hs_pos : 0 < H s) :
    ∃ a ∈ Icc tStar s, a < s ∧ H a = 0 ∧ ∀ t ∈ Ioo a s, 0 < H t := by
  let Z := Icc tStar s ∩ H ⁻¹' {0}
  have hZ_bdd : BddAbove Z := bddAbove_Icc.mono inter_subset_left
  obtain ⟨ha_mem, ha_zero⟩ := (hcont.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csSup_mem ⟨tStar, left_mem_Icc.mpr hts.le, h0⟩ hZ_bdd
  refine ⟨sSup Z, ha_mem, lt_of_le_of_ne ha_mem.2 (fun heq ↦ hs_pos.ne' (heq ▸ ha_zero)),
    ha_zero, fun t ht ↦ lt_of_le_of_ne (hnonneg t ⟨ha_mem.1.trans ht.1.le, ht.2.le⟩)
      (Ne.symm fun hHt ↦ ht.1.not_ge (le_csSup hZ_bdd ⟨⟨ha_mem.1.trans ht.1.le, ht.2.le⟩, hHt⟩))⟩

/-- **Three-lines Carleman interpolation under shifted logarithmic convexity.** If `t₀ ≤ t₁`,
`0 < H t` on `[t₀, t₁]`, and `t ↦ Real.log (H t) + (μ / 2) * t ^ 2` is convex on `[t₀, t₁]`, then
for every `θ ∈ [0, 1]`, `H ((1 - θ) * t₀ + θ * t₁)` is bounded above by
`Real.exp ((μ / 2) * θ * (1 - θ) * (t₁ - t₀) ^ 2) * H t₀ ^ (1 - θ) * H t₁ ^ θ`. -/
theorem le_exp_mul_rpow_of_convexOn_log_add_sq {H : ℝ → ℝ} {t₀ t₁ μ θ : ℝ}
    (ht : t₀ ≤ t₁) (hpos : ∀ t ∈ Icc t₀ t₁, 0 < H t)
    (hconv : ConvexOn ℝ (Icc t₀ t₁) (fun t ↦ Real.log (H t) + (μ / 2) * t ^ 2))
    (hθ : θ ∈ Icc 0 1) :
    H ((1 - θ) * t₀ + θ * t₁) ≤
      Real.exp ((μ / 2) * θ * (1 - θ) * (t₁ - t₀) ^ 2) * H t₀ ^ (1 - θ) * H t₁ ^ θ := by
  have ht0 : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht
  have ht1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.mpr ht
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have htθ : (1 - θ) * t₀ + θ * t₁ ∈ Icc t₀ t₁ :=
    (convex_Icc t₀ t₁) ht0 ht1 h1θ hθ.1 (sub_add_cancel 1 θ)
  have hjensen := hconv.2 ht0 ht1 h1θ hθ.1 (sub_add_cancel 1 θ)
  dsimp only [smul_eq_mul] at hjensen
  have hquad : (1 - θ) * t₀ ^ 2 + θ * t₁ ^ 2 - ((1 - θ) * t₀ + θ * t₁) ^ 2 =
      θ * (1 - θ) * (t₁ - t₀) ^ 2 := by ring
  have hexp := Real.exp_monotone (by nlinarith [hjensen, hquad] :
    Real.log (H ((1 - θ) * t₀ + θ * t₁)) ≤
      (μ / 2) * θ * (1 - θ) * (t₁ - t₀) ^ 2 + Real.log (H t₀) * (1 - θ) + Real.log (H t₁) * θ)
  rwa [Real.exp_log (hpos _ htθ), Real.exp_add, Real.exp_add,
    ← Real.rpow_def_of_pos (hpos t₀ ht0), ← Real.rpow_def_of_pos (hpos t₁ ht1)] at hexp

private lemma eq_zero_right_of_convexOn_log_add_sq {H : ℝ → ℝ} {t₀ t₁ μ tStar s : ℝ}
    (hcont : ContinuousOn H (Icc t₀ t₁)) (hnonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ H t)
    (hconv : ∀ a b, Ioo a b ⊆ Ioo t₀ t₁ → (∀ t ∈ Ioo a b, 0 < H t) →
      ConvexOn ℝ (Ioo a b) (fun t ↦ Real.log (H t) + (μ / 2) * t ^ 2))
    (htStar : tStar ∈ Icc t₀ t₁) (h0 : H tStar = 0)
    (hs : s ∈ Icc t₀ t₁) (hts : tStar < s) : H s = 0 := by
  by_contra hne
  have hs_pos : 0 < H s := lt_of_le_of_ne (hnonneg s hs) (Ne.symm hne)
  have hsub_ts : Icc tStar s ⊆ Icc t₀ t₁ := Icc_subset_Icc htStar.1 hs.2
  obtain ⟨a, ha_mem, ha_lt_s, ha_zero, hpos_as⟩ :=
    exists_last_zero_in_Icc hts (hcont.mono hsub_ts) (fun t ht ↦ hnonneg t (hsub_ts ht)) h0 hs_pos
  have has_sub : Ioo a s ⊆ Ioo t₀ t₁ := Ioo_subset_Ioo (htStar.1.trans ha_mem.1) hs.2
  have hconv_as := hconv a s has_sub hpos_as
  let m : ℝ := (2 * a + s) / 3
  have ha_lt_m : a < m := by dsimp only [m]; linarith
  have hm_mem : m ∈ Ioo a s := ⟨ha_lt_m, by dsimp only [m]; linarith⟩
  have h2ma_mem : 2 * m - a ∈ Ioo a s := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  obtain ⟨hδ_mem, hδ_lim⟩ := tendsto_right_approx ha_lt_m
  let δ : ℕ → ℝ := fun n ↦ a + (m - a) / ((n : ℝ) + 2)
  let r : ℕ → ℝ := fun n ↦ 2 * m - δ n
  have hbound : ∀ n, H m ≤
      Real.exp ((μ / 2) * (1 / 2) * (1 - 1 / 2) * (r n - δ n) ^ 2) *
        Real.sqrt (H (δ n)) * Real.sqrt (H (r n)) := fun n ↦ by
    obtain ⟨hδa, hδm⟩ := hδ_mem n
    have hsub_n : Icc (δ n) (r n) ⊆ Ioo a s := fun τ hτ ↦
      ⟨lt_of_lt_of_le hδa hτ.1, lt_of_le_of_lt hτ.2 (by dsimp only [r, m] at *; linarith)⟩
    have hm_mid : (1 - (1 / 2 : ℝ)) * δ n + (1 / 2 : ℝ) * r n = m := by dsimp only [r]; ring
    have h3 := le_exp_mul_rpow_of_convexOn_log_add_sq (θ := 1 / 2) (by dsimp only [r]; linarith)
      (fun τ hτ ↦ hpos_as τ (hsub_n hτ)) (hconv_as.subset hsub_n (convex_Icc _ _))
      ⟨by norm_num, by norm_num⟩
    have hpowδ : H (δ n) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt (H (δ n)) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rwa [hm_mid, hpowδ, ← Real.sqrt_eq_rpow] at h3
  have hδ_nhds : Tendsto δ atTop (𝓝[Icc t₀ t₁] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_lim
      (Eventually.of_forall fun n ↦
        Ioo_subset_Icc_self (has_sub ⟨(hδ_mem n).1, (hδ_mem n).2.trans hm_mem.2⟩))
  have hr_lim : Tendsto r atTop (𝓝 (2 * m - a)) :=
    (tendsto_const_nhds (x := 2 * m)).sub hδ_lim
  have hr_nhds : Tendsto r atTop (𝓝[Icc t₀ t₁] (2 * m - a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr_lim
      (Eventually.of_forall fun n ↦ by
        obtain ⟨hδa, hδm⟩ := hδ_mem n
        exact Ioo_subset_Icc_self (has_sub ⟨by dsimp only [r, m] at *; linarith,
          by dsimp only [r, m] at *; linarith⟩))
  have hexp_lim : Tendsto
      (fun n ↦ Real.exp ((μ / 2) * (1 / 2) * (1 - 1 / 2) * (r n - δ n) ^ 2)) atTop
      (𝓝 (Real.exp ((μ / 2) * (1 / 2) * (1 - 1 / 2) * (2 * m - a - a) ^ 2))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (μ / 2) * (1 / 2) * (1 - 1 / 2))).mul
        ((hr_lim.sub hδ_lim).pow 2))
  have hRHS_lim := (hexp_lim.mul (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hcont a (hsub_ts ha_mem)).tendsto.comp hδ_nhds))).mul
    (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hcont (2 * m - a) (Ioo_subset_Icc_self (has_sub h2ma_mem))).tendsto.comp hr_nhds))
  rw [ha_zero, Real.sqrt_zero, mul_zero, zero_mul] at hRHS_lim
  exact (hpos_as m hm_mem).not_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds hRHS_lim (Eventually.of_forall hbound))

/-- **Bidirectional scalar unique continuation under shifted logarithmic convexity.** If `H` is
continuous and nonnegative on `[t₀, t₁]`, and on every open `(a, b) ⊆ (t₀, t₁)` where `H > 0` the
function `t ↦ Real.log (H t) + (μ / 2) * t ^ 2` is convex, then vanishing of `H` at one point of
`[t₀, t₁]` implies `H = 0` throughout `[t₀, t₁]`. -/
theorem eq_zero_on_Icc_of_convexOn_log_add_sq {H : ℝ → ℝ} {t₀ t₁ μ : ℝ}
    (hcont : ContinuousOn H (Icc t₀ t₁)) (hnonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ H t)
    (hconv : ∀ a b, Ioo a b ⊆ Ioo t₀ t₁ → (∀ t ∈ Ioo a b, 0 < H t) →
      ConvexOn ℝ (Ioo a b) (fun t ↦ Real.log (H t) + (μ / 2) * t ^ 2))
    (hzero : ∃ tStar ∈ Icc t₀ t₁, H tStar = 0) :
    ∀ t ∈ Icc t₀ t₁, H t = 0 := by
  obtain ⟨tStar, htStar, h0⟩ := hzero
  intro s hs
  rcases lt_trichotomy tStar s with hts | rfl | hst
  · exact eq_zero_right_of_convexOn_log_add_sq hcont hnonneg hconv htStar h0 hs hts
  · exact h0
  · have hmem_Icc : ∀ {t : ℝ}, t ∈ Icc (-t₁) (-t₀) → -t ∈ Icc t₀ t₁ := fun ht ↦
      ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
    have hconv_rev : ∀ a b, Ioo a b ⊆ Ioo (-t₁) (-t₀) → (∀ t ∈ Ioo a b, 0 < H (-t)) →
        ConvexOn ℝ (Ioo a b) (fun t ↦ Real.log (H (-t)) + (μ / 2) * t ^ 2) := by
      intro a b hab hpos_ab
      have hab' : Ioo (-b) (-a) ⊆ Ioo t₀ t₁ := fun τ hτ ↦
        have hneg : -τ ∈ Ioo a b := ⟨lt_neg.mp hτ.2, neg_lt.mp hτ.1⟩
        ⟨by linarith [(hab hneg).2], by linarith [(hab hneg).1]⟩
      have hc := hconv (-b) (-a) hab' fun τ hτ ↦ by
        simpa using hpos_ab (-τ) ⟨lt_neg.mp hτ.2, neg_lt.mp hτ.1⟩
      refine ⟨convex_Ioo a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
      have hj := hc.2 ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩ ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩
        hu hv huv
      dsimp only [smul_eq_mul] at hj ⊢
      rw [show u * (-x) + v * (-y) = -(u * x + v * y) by ring] at hj
      nlinarith [hj, neg_sq (u * x + v * y), neg_sq x, neg_sq y]
    simpa using eq_zero_right_of_convexOn_log_add_sq (H := fun t ↦ H (-t))
      (hcont.comp continuous_neg.continuousOn fun _ ht ↦ hmem_Icc ht)
      (fun t ht ↦ hnonneg (-t) (hmem_Icc ht)) hconv_rev
      ⟨neg_le_neg htStar.2, neg_le_neg htStar.1⟩ (by rw [neg_neg, h0])
      ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩ (neg_lt_neg hst)

/-- **Unconditional three-lines Carleman interpolation.** For `t₀ ≤ t₁`, under continuity,
nonnegativity, and shifted logarithmic convexity on every open positivity subinterval
`(a, b) ⊆ (t₀, t₁)`, the three-lines Carleman bound holds for all `θ ∈ [0, 1]` without assuming
`0 < H t`. -/
theorem le_exp_mul_rpow_of_convexOn_log_add_sq_Ioo {H : ℝ → ℝ} {t₀ t₁ μ θ : ℝ}
    (ht : t₀ ≤ t₁) (hcont : ContinuousOn H (Icc t₀ t₁)) (hnonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ H t)
    (hconv : ∀ a b, Ioo a b ⊆ Ioo t₀ t₁ → (∀ t ∈ Ioo a b, 0 < H t) →
      ConvexOn ℝ (Ioo a b) (fun t ↦ Real.log (H t) + (μ / 2) * t ^ 2))
    (hθ : θ ∈ Icc 0 1) :
    H ((1 - θ) * t₀ + θ * t₁) ≤
      Real.exp ((μ / 2) * θ * (1 - θ) * (t₁ - t₀) ^ 2) * H t₀ ^ (1 - θ) * H t₁ ^ θ := by
  have ht0 : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht
  have ht1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.mpr ht
  have htθ : (1 - θ) * t₀ + θ * t₁ ∈ Icc t₀ t₁ :=
    (convex_Icc t₀ t₁) ht0 ht1 (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
  by_cases hzero : ∃ tStar ∈ Icc t₀ t₁, H tStar = 0
  · have hall := eq_zero_on_Icc_of_convexOn_log_add_sq hcont hnonneg hconv hzero
    rw [hall _ htθ, hall t₀ ht0, hall t₁ ht1]
    by_cases hθ0 : θ = 0
    · subst hθ0; simp
    · rw [Real.zero_rpow hθ0, mul_zero]
  · push Not at hzero
    have hpos : ∀ t ∈ Icc t₀ t₁, 0 < H t := fun t ht_mem ↦
      lt_of_le_of_ne (hnonneg t ht_mem) (Ne.symm (hzero t ht_mem))
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [show (1 - θ) * t₀ + θ * t₀ = t₀ by ring, sub_self, zero_pow two_ne_zero, mul_zero,
        Real.exp_zero, one_mul, ← Real.rpow_add (hpos t₀ ht0), sub_add_cancel, Real.rpow_one]
    · have hcont_Φ : ContinuousOn (fun t ↦ Real.log (H t) + (μ / 2) * t ^ 2) (Icc t₀ t₁) :=
        (hcont.log fun t ht_mem ↦ (hpos t ht_mem).ne').add
          (continuousOn_const.mul (continuousOn_id.pow 2))
      have hconv_Φ : ConvexOn ℝ (Icc t₀ t₁) (fun t ↦ Real.log (H t) + (μ / 2) * t ^ 2) := by
        rw [← closure_Ioo hlt.ne] at hcont_Φ ⊢
        exact (hconv t₀ t₁ Subset.rfl fun t ht_mem ↦
          hpos t (Ioo_subset_Icc_self ht_mem)).closure_of_continuousOn hcont_Φ
      exact le_exp_mul_rpow_of_convexOn_log_add_sq ht hpos hconv_Φ hθ

end ShiftedLogConvexity

section EvolutionUniqueContinuation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma eq_zero_right_of_carlemanResidual_le
    {S S' A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t₀ t₁ κ M tStar s : ℝ}
    (hf_cont : ContinuousOn f (Icc t₀ t₁))
    (hf_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt f (f' t) t)
    (hSf_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ S τ (f τ)) (S' t (f t) + S t (f' t)) t)
    (hS : ∀ t ∈ Ioo t₀ t₁, (S t).IsSymmetric)
    (hA : ∀ t ∈ Ioo t₀ t₁, (A t).IsSkewSymmetric)
    (hcomm : ∀ t ∈ Ioo t₀ t₁, -κ * ‖f t‖ ^ 2 ≤ ⟪(S' t + ⁅S t, A t⁆) (f t), f t⟫_ℝ)
    (hR : ∀ t ∈ Ioo t₀ t₁, ‖carlemanResidual S A f f' t‖ ≤ M * ‖f t‖)
    (htStar : tStar ∈ Icc t₀ t₁) (h0 : f tStar = 0)
    (hs : s ∈ Icc t₀ t₁) (hts : tStar < s) : f s = 0 := by
  by_contra hfs_ne
  have hH_cont : ContinuousOn (carlemanEnergy f) (Icc t₀ t₁) := by
    rw [carlemanEnergy_def]; exact hf_cont.inner hf_cont
  have hsub_ts : Icc tStar s ⊆ Icc t₀ t₁ := Icc_subset_Icc htStar.1 hs.2
  obtain ⟨a, ha_mem, ha_lt_s, ha_zero, hpos_as⟩ :=
    exists_last_zero_in_Icc hts (hH_cont.mono hsub_ts) (fun t _ ↦ carlemanEnergy_nonneg f t)
      (carlemanEnergy_eq_zero_iff.mpr h0) (carlemanEnergy_pos_iff.mpr hfs_ne)
  have has_sub : Ioo a s ⊆ Ioo t₀ t₁ := Ioo_subset_Ioo (htStar.1.trans ha_mem.1) hs.2
  let r : ℝ := (a + s) / 2
  have ha_lt_r : a < r := by dsimp only [r]; linarith
  have hr_mem_as : r ∈ Ioo a s := ⟨ha_lt_r, by dsimp only [r]; linarith⟩
  let γ : ℝ := κ + 1 / 2 * M ^ 2
  let γ_pos : ℝ := max γ 0
  let Λ : ℝ := 2 * (carlemanFrequency S f r + γ_pos * (r - a)) + 2 * M
  have hN_hasDeriv : ∀ τ ∈ Ioo a s, DifferentiableAt ℝ (carlemanFrequency S f) τ ∧
      -γ ≤ deriv (carlemanFrequency S f) τ := fun τ hτ ↦ by
    have hτ01 : τ ∈ Ioo t₀ t₁ := has_sub hτ
    exact ⟨(hasDerivAt_carlemanFrequency (hf_deriv τ hτ01) (hSf_deriv τ hτ01)
        (hS τ hτ01) (hA τ hτ01) (hpos_as τ hτ)).differentiableAt,
      neg_add_half_sq_le_deriv_carlemanFrequency (hf_deriv τ hτ01) (hSf_deriv τ hτ01)
        (hS τ hτ01) (hA τ hτ01) (hpos_as τ hτ) (hcomm τ hτ01) (hR τ hτ01)⟩
  have hN_upper : ∀ t ∈ Ioc a r,
      carlemanFrequency S f t ≤ carlemanFrequency S f r + γ_pos * (r - a) := fun t ht_ar ↦ by
    have htr_sub : Icc t r ⊆ Ioo a s := fun τ hτ ↦
      ⟨lt_of_lt_of_le ht_ar.1 hτ.1, lt_of_le_of_lt hτ.2 hr_mem_as.2⟩
    have hstep := (convex_Icc t r).mul_sub_le_image_sub_of_le_deriv
      (fun τ hτ ↦ (hN_hasDeriv τ (htr_sub hτ)).1.continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hN_hasDeriv τ (htr_sub (interior_subset hτ))).1.differentiableWithinAt)
      (fun τ hτ ↦ (hN_hasDeriv τ (htr_sub (interior_subset hτ))).2)
      t (left_mem_Icc.mpr ht_ar.2) r (right_mem_Icc.mpr ht_ar.2) ht_ar.2
    linarith [mul_le_mul_of_nonneg_right (le_max_left γ 0) (sub_nonneg.mpr ht_ar.2),
      mul_le_mul_of_nonneg_left (show r - t ≤ r - a by linarith [ht_ar.1]) (le_max_right γ 0)]
  have hlogH_hasDeriv : ∀ τ ∈ Ioc a r,
      DifferentiableAt ℝ (fun u ↦ Real.log (carlemanEnergy f u)) τ ∧
        deriv (fun u ↦ Real.log (carlemanEnergy f u)) τ ≤ Λ := fun τ hτ ↦ by
    have hτ_as : τ ∈ Ioo a s := ⟨hτ.1, lt_of_le_of_lt hτ.2 hr_mem_as.2⟩
    have hτ01 : τ ∈ Ioo t₀ t₁ := has_sub hτ_as
    have hH_pos : 0 < carlemanEnergy f τ := hpos_as τ hτ_as
    have hdlog := (hasDerivAt_carlemanEnergy S (hf_deriv τ hτ01) (hA τ hτ01)).log hH_pos.ne'
    refine ⟨hdlog.differentiableAt, ?_⟩
    rw [hdlog.deriv, add_div, mul_div_assoc, ← carlemanFrequency_apply]
    have hcs : ⟪carlemanResidual S A f f' τ, f τ⟫_ℝ ≤ M * carlemanEnergy f τ := by
      calc ⟪carlemanResidual S A f f' τ, f τ⟫_ℝ
          ≤ ‖carlemanResidual S A f f' τ‖ * ‖f τ‖ := real_inner_le_norm _ _
        _ ≤ (M * ‖f τ‖) * ‖f τ‖ := mul_le_mul_of_nonneg_right (hR τ hτ01) (norm_nonneg _)
        _ = M * carlemanEnergy f τ := by
          rw [show (M * ‖f τ‖) * ‖f τ‖ = M * ‖f τ‖ ^ 2 by ring, ← carlemanEnergy_eq_norm_sq]
    linarith [hN_upper τ hτ, (div_le_iff₀ hH_pos).mpr (by linarith [hcs] :
      2 * ⟪carlemanResidual S A f f' τ, f τ⟫_ℝ ≤ 2 * M * carlemanEnergy f τ)]
  obtain ⟨hδ_mem, hδ_lim⟩ := tendsto_right_approx ha_lt_r
  let δ : ℕ → ℝ := fun n ↦ a + (r - a) / ((n : ℝ) + 2)
  have hHr_bound : ∀ n, carlemanEnergy f r ≤
      Real.exp (Λ * (r - δ n)) * carlemanEnergy f (δ n) := fun n ↦ by
    obtain ⟨hδa, hδr⟩ := hδ_mem n
    have hsub_n : Icc (δ n) r ⊆ Ioc a r := fun τ hτ ↦ ⟨lt_of_lt_of_le hδa hτ.1, hτ.2⟩
    have hmv := (convex_Icc (δ n) r).image_sub_le_mul_sub_of_deriv_le
      (fun τ hτ ↦ (hlogH_hasDeriv τ (hsub_n hτ)).1.continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hlogH_hasDeriv τ (hsub_n (interior_subset hτ))).1.differentiableWithinAt)
      (fun τ hτ ↦ (hlogH_hasDeriv τ (hsub_n (interior_subset hτ))).2)
      (δ n) (left_mem_Icc.mpr hδr.le) r (right_mem_Icc.mpr hδr.le) hδr.le
    have hexp := Real.exp_monotone (by linarith [hmv] :
      Real.log (carlemanEnergy f r) ≤ Λ * (r - δ n) + Real.log (carlemanEnergy f (δ n)))
    rwa [Real.exp_log (hpos_as r hr_mem_as), Real.exp_add,
      Real.exp_log (hpos_as (δ n) ⟨hδa, hδr.trans hr_mem_as.2⟩)] at hexp
  have hδ_nhds : Tendsto δ atTop (𝓝[Icc t₀ t₁] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_lim
      (Eventually.of_forall fun n ↦
        Ioo_subset_Icc_self (has_sub ⟨(hδ_mem n).1, (hδ_mem n).2.trans hr_mem_as.2⟩))
  have hexp_lim : Tendsto (fun n ↦ Real.exp (Λ * (r - δ n))) atTop
      (𝓝 (Real.exp (Λ * (r - a)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := Λ)).mul ((tendsto_const_nhds (x := r)).sub hδ_lim))
  have hRHS_lim := hexp_lim.mul ((hH_cont a (hsub_ts ha_mem)).tendsto.comp hδ_nhds)
  rw [ha_zero, mul_zero] at hRHS_lim
  exact (hpos_as r hr_mem_as).not_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds hRHS_lim (Eventually.of_forall hHr_bound))

/-- **Agmon–Nirenberg bidirectional unique continuation under linear evolution residuals.** Let `E`
be a normed real inner product space and `f : ℝ → E` be continuous on `[t₀, t₁]` such that at every
`t ∈ (t₀, t₁)`, `f` has derivative `f' t`, `s ↦ S s (f s)` has derivative
`S' t (f t) + S t (f' t)`, `S t` is symmetric, `A t` is skew-symmetric,
`-κ * ‖f t‖ ^ 2 ≤ ⟪(S' t + ⁅S t, A t⁆) (f t), f t⟫_ℝ`, and
`‖carlemanResidual S A f f' t‖ ≤ M * ‖f t‖`. If `f tStar = 0` for some `tStar ∈ [t₀, t₁]`, then
`f t = 0` for all `t ∈ [t₀, t₁]`. -/
theorem eq_zero_on_Icc_of_carlemanResidual_le
    {S S' A : ℝ → E →ₗ[ℝ] E} {f f' : ℝ → E} {t₀ t₁ κ M : ℝ}
    (hf_cont : ContinuousOn f (Icc t₀ t₁))
    (hf_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt f (f' t) t)
    (hSf_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (fun s ↦ S s (f s)) (S' t (f t) + S t (f' t)) t)
    (hS : ∀ t ∈ Ioo t₀ t₁, (S t).IsSymmetric)
    (hA : ∀ t ∈ Ioo t₀ t₁, (A t).IsSkewSymmetric)
    (hcomm : ∀ t ∈ Ioo t₀ t₁, -κ * ‖f t‖ ^ 2 ≤ ⟪(S' t + ⁅S t, A t⁆) (f t), f t⟫_ℝ)
    (hR : ∀ t ∈ Ioo t₀ t₁, ‖carlemanResidual S A f f' t‖ ≤ M * ‖f t‖)
    (hzero : ∃ tStar ∈ Icc t₀ t₁, f tStar = 0) :
    ∀ t ∈ Icc t₀ t₁, f t = 0 := by
  obtain ⟨tStar, htStar, h0⟩ := hzero
  intro s hs
  rcases lt_trichotomy tStar s with hts | rfl | hst
  · exact eq_zero_right_of_carlemanResidual_le hf_cont hf_deriv hSf_deriv hS hA hcomm hR
      htStar h0 hs hts
  · exact h0
  · let frev : ℝ → E := fun t ↦ f (-t)
    let f'rev : ℝ → E := fun t ↦ -f' (-t)
    let Srev : ℝ → E →ₗ[ℝ] E := fun t ↦ -S (-t)
    let S'rev : ℝ → E →ₗ[ℝ] E := fun t ↦ S' (-t)
    let Arev : ℝ → E →ₗ[ℝ] E := fun t ↦ -A (-t)
    have hmem_neg : ∀ {t : ℝ}, t ∈ Ioo (-t₁) (-t₀) → -t ∈ Ioo t₀ t₁ := fun ht ↦
      ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
    have hf_deriv_rev : ∀ t ∈ Ioo (-t₁) (-t₀), HasDerivAt frev (f'rev t) t := fun t ht ↦ by
      have hd : HasDerivAt (f ∘ Neg.neg) ((-1 : ℝ) • f' (-t)) t :=
        HasDerivAt.scomp t (hf_deriv (-t) (hmem_neg ht)) (hasDerivAt_neg t)
      exact hd.congr_deriv (by simp [f'rev])
    have hSf_deriv_rev : ∀ t ∈ Ioo (-t₁) (-t₀),
        HasDerivAt (fun τ ↦ Srev τ (frev τ)) (S'rev t (frev t) + Srev t (f'rev t)) t := by
      intro t ht
      have hd : HasDerivAt ((fun τ ↦ S τ (f τ)) ∘ Neg.neg)
          ((-1 : ℝ) • (S' (-t) (f (-t)) + S (-t) (f' (-t)))) t :=
        HasDerivAt.scomp t (hSf_deriv (-t) (hmem_neg ht)) (hasDerivAt_neg t)
      have hd_neg : HasDerivAt (fun τ ↦ Srev τ (frev τ)) _ t := hd.neg
      exact hd_neg.congr_deriv (by
        simp only [Srev, S'rev, frev, f'rev, neg_smul, one_smul, neg_neg, map_neg,
          LinearMap.neg_apply])
    have hcomm_rev : ∀ t ∈ Ioo (-t₁) (-t₀),
        -κ * ‖frev t‖ ^ 2 ≤ ⟪(S'rev t + ⁅Srev t, Arev t⁆) (frev t), frev t⟫_ℝ := fun t ht ↦ by
      have hlie : ⁅Srev t, Arev t⁆ = ⁅S (-t), A (-t)⁆ := by simp [Srev, Arev, Ring.lie_def]
      simpa [S'rev, frev, hlie] using hcomm (-t) (hmem_neg ht)
    have hR_rev : ∀ t ∈ Ioo (-t₁) (-t₀),
        ‖carlemanResidual Srev Arev frev f'rev t‖ ≤ M * ‖frev t‖ := fun t ht ↦ by
      have hres : carlemanResidual Srev Arev frev f'rev t = -carlemanResidual S A f f' (-t) := by
        simp only [carlemanResidual_apply, frev, f'rev, Srev, Arev, LinearMap.neg_apply]; abel
      rw [hres, norm_neg]; exact hR (-t) (hmem_neg ht)
    simpa [frev] using eq_zero_right_of_carlemanResidual_le
      (hf_cont.comp continuous_neg.continuousOn fun _ ht ↦ ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩)
      hf_deriv_rev hSf_deriv_rev (fun t ht ↦ (hS (-t) (hmem_neg ht)).neg)
      (fun t ht ↦ (hA (-t) (hmem_neg ht)).neg) hcomm_rev hR_rev
      ⟨neg_le_neg htStar.2, neg_le_neg htStar.1⟩ (by change f (- -tStar) = 0; rw [neg_neg, h0])
      ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩ (neg_lt_neg hst)

end EvolutionUniqueContinuation

noncomputable section PlanarTrajectoryWitness

/-- Logarithmic spiral trajectory `f(t) = (e ^ t cos t, e ^ t sin t)` in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarSpiralCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp t * Real.cos t, Real.exp t * Real.sin t]

/-- Function-level unfolding equation for `TauCeti.PDE.planarSpiralCurve`. -/
theorem planarSpiralCurve_def :
    planarSpiralCurve = fun t ↦ !₂[Real.exp t * Real.cos t, Real.exp t * Real.sin t] := by rfl

/-- The `0`-th coordinate of `planarSpiralCurve t` is `Real.exp t * Real.cos t`. -/
@[simp, grind =] theorem planarSpiralCurve_apply_zero (t : ℝ) :
    planarSpiralCurve t 0 = Real.exp t * Real.cos t := by rfl

/-- The `1`-st coordinate of `planarSpiralCurve t` is `Real.exp t * Real.sin t`. -/
@[simp, grind =] theorem planarSpiralCurve_apply_one (t : ℝ) :
    planarSpiralCurve t 1 = Real.exp t * Real.sin t := by rfl

/-- The Carleman energy of `planarSpiralCurve` at `t` equals `e ^ (2 * t) > 0`. -/
theorem carlemanEnergy_planarSpiralCurve (t : ℝ) :
    carlemanEnergy planarSpiralCurve t = Real.exp (2 * t) := by
  rw [carlemanEnergy_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarSpiralCurve_apply_zero,
    planarSpiralCurve_apply_one]
  calc Real.exp t * Real.cos t * (Real.exp t * Real.cos t) +
        Real.exp t * Real.sin t * (Real.exp t * Real.sin t)
      = (Real.exp t * Real.exp t) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = Real.exp (2 * t) := by rw [Real.cos_sq_add_sin_sq, mul_one, ← Real.exp_add, two_mul]

private lemma hasDerivAt_planarPair {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ (!₂[a s, b s] : EuclideanSpace ℝ (Fin 2))) (!₂[a', b']) t := by
  have hsum : HasDerivAt (fun s ↦
      a s • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        b s • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) _ t :=
    (ha.smul_const _).add (hb.smul_const _)
  have hcurve : (fun s ↦
      a s • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        b s • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) = fun s ↦ !₂[a s, b s] := by
    ext s i; fin_cases i <;> simp
  rw [hcurve] at hsum
  exact hsum.congr_deriv (by ext i; fin_cases i <;> simp)

/-- The spiral `planarSpiralCurve` solves `f'(t) = f(t) + planarQuarterTurnOp (f(t))`. -/
theorem hasDerivAt_planarSpiralCurve (t : ℝ) :
    HasDerivAt planarSpiralCurve
      (planarSpiralCurve t + planarQuarterTurnOp (planarSpiralCurve t)) t := by
  have h0 : HasDerivAt (fun s ↦ Real.exp s * Real.cos s)
      (Real.exp t * Real.cos t + Real.exp t * (-Real.sin t)) t :=
    (Real.hasDerivAt_exp t).mul (Real.hasDerivAt_cos t)
  have h1 : HasDerivAt (fun s ↦ Real.exp s * Real.sin s)
      (Real.exp t * Real.sin t + Real.exp t * Real.cos t) t :=
    (Real.hasDerivAt_exp t).mul (Real.hasDerivAt_sin t)
  have hd := hasDerivAt_planarPair h0 h1
  rw [← planarSpiralCurve_def] at hd
  exact hd.congr_deriv (by ext i; fin_cases i <;> simp [mul_neg])

private lemma norm_planarReflectOp (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarReflectOp x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarReflectOp_apply_zero,
    planarReflectOp_apply_one]; ring

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the Agmon–Nirenberg Carleman
evolution hypotheses: `(planarReflectOp, planarQuarterTurnOp)` and `planarSpiralCurve` on `[0, 1]`
simultaneously exhibit a non-skew-symmetric symmetric operator, a non-symmetric skew-symmetric
operator, a non-vanishing commutator bounded below with `κ = 2`, a non-zero residual bounded
linearly with `M = 4`, and strictly positive Carleman energy throughout `[0, 1]`. -/
theorem exists_nonzero_carleman_evolution_witness :
    ∃ (S S' A : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (f f' : ℝ → EuclideanSpace ℝ (Fin 2)),
      ContinuousOn f (Icc 0 1) ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt f (f' t) t) ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt (fun s ↦ S s (f s)) (S' t (f t) + S t (f' t)) t) ∧
      (∀ t ∈ Ioo 0 1, (S t).IsSymmetric) ∧
      (∀ t ∈ Ioo 0 1, (A t).IsSkewSymmetric) ∧
      ⁅S 0, A 0⁆ ≠ 0 ∧
      (∀ t ∈ Ioo 0 1, -(2 : ℝ) * ‖f t‖ ^ 2 ≤ ⟪(S' t + ⁅S t, A t⁆) (f t), f t⟫_ℝ) ∧
      (∀ t ∈ Ioo 0 1, ‖carlemanResidual S A f f' t‖ ≤ 4 * ‖f t‖) ∧
      carlemanResidual S A f f' (Real.pi / 2) ≠ 0 ∧
      (∀ t ∈ Icc 0 1, 0 < carlemanEnergy f t) := by
  let S : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ planarReflectOp
  let S' : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  let A : ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ planarQuarterTurnOp
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := planarSpiralCurve
  let f' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ planarSpiralCurve t + planarQuarterTurnOp (planarSpiralCurve t)
  refine ⟨S, S', A, f, f', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_planarSpiralCurve t).continuousAt).continuousOn
  · exact fun t _ ↦ hasDerivAt_planarSpiralCurve t
  · intro t _
    have h0 : HasDerivAt (fun s ↦ Real.exp s * Real.cos s)
        (Real.exp t * Real.cos t + Real.exp t * (-Real.sin t)) t :=
      (Real.hasDerivAt_exp t).mul (Real.hasDerivAt_cos t)
    have h1 : HasDerivAt (fun s ↦ -(Real.exp s * Real.sin s))
        (-(Real.exp t * Real.sin t + Real.exp t * Real.cos t)) t :=
      ((Real.hasDerivAt_exp t).mul (Real.hasDerivAt_sin t)).neg
    have hd := hasDerivAt_planarPair h0 h1
    have hcurve : (fun s ↦ (!₂[Real.exp s * Real.cos s, -(Real.exp s * Real.sin s)] :
        EuclideanSpace ℝ (Fin 2))) = fun s ↦ S s (f s) := by ext s i; fin_cases i <;> simp [S, f]
    rw [hcurve] at hd
    exact hd.congr_deriv (by ext i; fin_cases i <;> simp [S, S', f, f', mul_neg, add_comm])
  · exact fun _ _ ↦ isSymmetric_planarReflectOp
  · exact fun _ _ ↦ isSkewSymmetric_planarQuarterTurnOp
  · exact lie_planarReflectOp_planarQuarterTurnOp_ne_zero
  · intro t _
    have hnorm_sq : ‖f t‖ ^ 2 = (f t 0) ^ 2 + (f t 1) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    have hinner : ⟪(S' t + ⁅S t, A t⁆) (f t), f t⟫_ℝ = -4 * (f t 0) * (f t 1) := by
      dsimp only [S, S', A]
      rw [Pi.zero_apply, zero_add, LinearMap.lie_apply_sub, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, planarReflectOp_apply_zero,
        planarReflectOp_apply_one, planarQuarterTurnOp_apply_zero,
        planarQuarterTurnOp_apply_one]; ring
    nlinarith [hnorm_sq, hinner, sq_nonneg (f t 0 - f t 1)]
  · intro t _
    have hres_eq : carlemanResidual S A f f' t = f t - planarReflectOp (f t) := by
      rw [carlemanResidual_apply]; dsimp only [S, A, f']; abel
    calc ‖carlemanResidual S A f f' t‖
        = ‖f t - planarReflectOp (f t)‖ := by rw [hres_eq]
      _ ≤ ‖f t‖ + ‖planarReflectOp (f t)‖ := norm_sub_le _ _
      _ = 2 * ‖f t‖ := by rw [norm_planarReflectOp]; ring
      _ ≤ 4 * ‖f t‖ := by linarith [norm_nonneg (f t)]
  · intro h0
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [carlemanResidual_apply, S, A, f, f', PiLp.sub_apply, PiLp.add_apply,
      planarSpiralCurve_apply_zero, planarSpiralCurve_apply_one, planarQuarterTurnOp_apply_one,
      planarReflectOp_apply_one, PiLp.zero_apply, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
    linarith [Real.exp_pos (Real.pi / 2)]
  · intro t _
    rw [carlemanEnergy_planarSpiralCurve]
    exact Real.exp_pos (2 * t)

end PlanarTrajectoryWitness

end TauCeti.PDE
