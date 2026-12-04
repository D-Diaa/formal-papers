module

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exact Line Search, One-Step Newton Updates, and Scalar Secant Iteration

Reusable first-order line-search and scalar root-finding infrastructure on general real vector
spaces and on `ℝ`:

- Directional line-search objectives `Optimization.descentLineObj` and steepest-descent updates
  `Optimization.steepestDescentStep` over any real module `E`.
- Global and positive-ray exact line-search optimality predicates
  `Optimization.IsExactLineSearchStep` and `Optimization.IsPositiveExactLineSearchStep`,
  first-order stationarity (`HasDerivAt` and directional-derivative vanishing), and bridges to
  `Optimization.SatisfiesStrongWolfe`.
- One-dimensional Newton steps (`Optimization.newtonStep1D`, `Optimization.newtonLineSearchStep`),
  fixed-point and scale-invariance laws, and exact one-step quadratic minimization.
- Scalar secant steps (`Optimization.secantStep`) and two-point secant iterates
  (`Optimization.secantIter`), symmetry, weighted-average form, sign and scale invariance, exact
  one-step affine root-finding, and positive/negative sharpness witnesses.

## Main declarations

- **Directional line search & steepest descent**: `Optimization.descentLineObj`,
  `Optimization.steepestDescentStep`, `Optimization.IsExactLineSearchStep`,
  `Optimization.IsPositiveExactLineSearchStep`,
  `Optimization.hasDerivAt_eq_zero_of_isExactLineSearchStep`,
  `Optimization.deriv_eq_zero_of_isExactLineSearchStep`,
  `Optimization.hasDerivAt_eq_zero_of_isPositiveExactLineSearchStep`,
  `Optimization.deriv_eq_zero_of_isPositiveExactLineSearchStep`,
  `Optimization.hasDerivAt_descentLineObj_of_directional`,
  `Optimization.directional_deriv_eq_zero_of_isExactLineSearchStep`,
  `Optimization.directional_deriv_eq_zero_of_isPositiveExactLineSearchStep`,
  `Optimization.satisfiesStrongWolfe_of_isPositiveExactLineSearchStep`,
  `Optimization.satisfiesStrongWolfe_of_isPositiveExactLineSearchStep_nonpos`,
  `Optimization.satisfiesStrongWolfe_zero_of_isExactLineSearchStep`.
- **One-dimensional Newton updates & quadratic optimality**: `Optimization.newtonStep1D`,
  `Optimization.newtonStep1D_eq_self_iff`, `Optimization.newtonStep1D_neg`,
  `Optimization.newtonStep1D_const_mul`, `Optimization.newtonStep1D_affine`,
  `Optimization.newtonLineSearchStep`, `Optimization.newtonLineSearchStep_quadratic`,
  `Optimization.isExactLineSearchStep_quadratic`,
  `Optimization.isExactLineSearchStep_newtonLineSearchStep_quadratic`.
- **Scalar secant method**: `Optimization.secantStep`, `Optimization.secantStep_symm`,
  `Optimization.secantStep_eq_weighted_avg`, `Optimization.secantStep_neg`,
  `Optimization.secantStep_const_mul`, `Optimization.secantStep_root_right`,
  `Optimization.secantStep_root_left`, `Optimization.secantStep_eq_right_iff`,
  `Optimization.secantStep_affine`, `Optimization.affine_secantStep_eq_zero`,
  `Optimization.secantStep_deriv_quadratic`, `Optimization.secantIter`,
  `Optimization.secantIter_neg`, `Optimization.secantIter_const_mul`,
  `Optimization.secantIter_congr`, `Optimization.secantIter_eq_of_root_right`.
- **Witnesses & sharpness counterexamples**: `Optimization.exactLineSearch_sq_sub_one_witness`,
  `Optimization.descentLineObj_sq_witness`, `Optimization.secantStep_const_sharpness`,
  `Optimization.newtonStep1D_zero_deriv_sharpness`,
  `Optimization.exact_not_positive_exactLineSearch_sq_add_one`.
-/

@[expose] public section

open Set

namespace Optimization

section DirectionalLineSearch

/-! ### Directional line-search objective and steepest-descent update -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Directional line-search objective `α ↦ J (x - α • g)` along `-g` from `x` in a real module
`E`. -/
def descentLineObj (J : E → ℝ) (x g : E) (α : ℝ) : ℝ := J (x - α • g)

/-- Definitional unfolding of `descentLineObj`. -/
theorem descentLineObj_def (J : E → ℝ) (x g : E) (α : ℝ) :
    descentLineObj J x g α = J (x - α • g) := rfl

@[simp, grind =]
theorem descentLineObj_zero (J : E → ℝ) (x g : E) : descentLineObj J x g 0 = J x := by
  simp [descentLineObj_def]

@[simp, grind =]
theorem descentLineObj_zero_dir (J : E → ℝ) (x : E) (α : ℝ) : descentLineObj J x 0 α = J x := by
  simp [descentLineObj_def]

/-- Reversing the direction `g` negates the step length in `descentLineObj`. -/
theorem descentLineObj_neg_dir (J : E → ℝ) (x g : E) (α : ℝ) :
    descentLineObj J x (-g) α = descentLineObj J x g (-α) := by simp [descentLineObj_def]

/-- Scaling the direction `g` by `c` rescales the step length in `descentLineObj` by `c`. -/
theorem descentLineObj_smul_dir (J : E → ℝ) (x g : E) (c α : ℝ) :
    descentLineObj J x (c • g) α = descentLineObj J x g (α * c) := by
  simp [descentLineObj_def, mul_smul]

/-- Additive step composition for `descentLineObj`. -/
theorem descentLineObj_add_step (J : E → ℝ) (x g : E) (α β : ℝ) :
    descentLineObj J x g (α + β) = descentLineObj J (x - α • g) g β := by
  rw [descentLineObj_def, descentLineObj_def, add_smul, sub_add_eq_sub_sub]

/-- One steepest-descent step `x - τ • g` from `x` with direction `g` and step size `τ`. -/
def steepestDescentStep (x g : E) (τ : ℝ) : E := x - τ • g

/-- Definitional unfolding of `steepestDescentStep`. -/
theorem steepestDescentStep_def (x g : E) (τ : ℝ) : steepestDescentStep x g τ = x - τ • g := rfl

@[simp, grind =]
theorem steepestDescentStep_zero (x g : E) : steepestDescentStep x g 0 = x := by
  simp [steepestDescentStep_def]

@[simp, grind =]
theorem steepestDescentStep_zero_dir (x : E) (τ : ℝ) : steepestDescentStep x 0 τ = x := by
  simp [steepestDescentStep_def]

/-- Reversing the direction `g` negates the step size in `steepestDescentStep`. -/
theorem steepestDescentStep_neg_dir (x g : E) (τ : ℝ) :
    steepestDescentStep x (-g) τ = steepestDescentStep x g (-τ) := by
  simp [steepestDescentStep_def]

/-- Composing two steepest-descent steps along the same direction `g` adds their step sizes. -/
theorem steepestDescentStep_add (x g : E) (α β : ℝ) :
    steepestDescentStep (steepestDescentStep x g α) g β = steepestDescentStep x g (α + β) := by
  rw [steepestDescentStep_def, steepestDescentStep_def, steepestDescentStep_def, add_smul,
    sub_add_eq_sub_sub]

/-- Evaluating `descentLineObj J x g α` equals evaluating `J` at `steepestDescentStep x g α`. -/
theorem descentLineObj_eq_apply_steepestDescentStep (J : E → ℝ) (x g : E) (α : ℝ) :
    descentLineObj J x g α = J (steepestDescentStep x g α) := rfl

end DirectionalLineSearch

section ExactLineSearchOptimality

/-! ### Exact line-search predicates, stationarity, and Wolfe bridges -/

/-- Global exact line-search optimality: `α` minimizes `ψ` over all of `ℝ`. -/
def IsExactLineSearchStep (ψ : ℝ → ℝ) (α : ℝ) : Prop := IsMinOn ψ Set.univ α

/-- Definitional unfolding of `IsExactLineSearchStep`. -/
theorem isExactLineSearchStep_def (ψ : ℝ → ℝ) (α : ℝ) :
    IsExactLineSearchStep ψ α = IsMinOn ψ Set.univ α := rfl

@[simp, grind =]
theorem isExactLineSearchStep_iff (ψ : ℝ → ℝ) (α : ℝ) :
    IsExactLineSearchStep ψ α ↔ ∀ t : ℝ, ψ α ≤ ψ t := by
  simp [isExactLineSearchStep_def, IsMinOn, IsMinFilter]

/-- Positive-ray exact line-search optimality: `α > 0` minimizes `ψ` over `(0, ∞)`. -/
def IsPositiveExactLineSearchStep (ψ : ℝ → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ IsMinOn ψ (Set.Ioi 0) α

/-- Definitional unfolding of `IsPositiveExactLineSearchStep`. -/
theorem isPositiveExactLineSearchStep_def (ψ : ℝ → ℝ) (α : ℝ) :
    IsPositiveExactLineSearchStep ψ α = (0 < α ∧ IsMinOn ψ (Set.Ioi 0) α) := rfl

@[simp, grind =]
theorem isPositiveExactLineSearchStep_iff (ψ : ℝ → ℝ) (α : ℝ) :
    IsPositiveExactLineSearchStep ψ α ↔ 0 < α ∧ ∀ t : ℝ, 0 < t → ψ α ≤ ψ t := by
  simp [isPositiveExactLineSearchStep_def, IsMinOn, IsMinFilter]

variable {ψ ψ₁ ψ₂ : ℝ → ℝ} {α c₁ c₂ d : ℝ}

theorem IsExactLineSearchStep.le (h : IsExactLineSearchStep ψ α) (t : ℝ) : ψ α ≤ ψ t :=
  (isExactLineSearchStep_iff ψ α).mp h t

/-- A global exact line-search minimizer is an unconstrained local minimizer. -/
theorem IsExactLineSearchStep.isLocalMin (h : IsExactLineSearchStep ψ α) : IsLocalMin ψ α :=
  IsMinOn.isLocalMin h Filter.univ_mem

/-- Any positive global exact line-search step is a positive-ray exact line-search step. -/
theorem IsExactLineSearchStep.isPositiveExactLineSearchStep
    (h : IsExactLineSearchStep ψ α) (hα : 0 < α) : IsPositiveExactLineSearchStep ψ α :=
  (isPositiveExactLineSearchStep_iff ψ α).mpr ⟨hα, fun t _ ↦ h.le t⟩

theorem IsPositiveExactLineSearchStep.pos (h : IsPositiveExactLineSearchStep ψ α) : 0 < α := h.1

theorem IsPositiveExactLineSearchStep.le
    (h : IsPositiveExactLineSearchStep ψ α) {t : ℝ} (ht : 0 < t) : ψ α ≤ ψ t :=
  ((isPositiveExactLineSearchStep_iff ψ α).mp h).2 t ht

/-- A positive-ray exact line-search minimizer is an unconstrained local minimizer because `(0, ∞)`
is a neighborhood of `α > 0`. -/
theorem IsPositiveExactLineSearchStep.isLocalMin
    (h : IsPositiveExactLineSearchStep ψ α) : IsLocalMin ψ α :=
  IsMinOn.isLocalMin h.2 (Ioi_mem_nhds h.1)

/-- Pointwise congruence for `IsExactLineSearchStep`. -/
theorem isExactLineSearchStep_congr (h : ∀ t, ψ₁ t = ψ₂ t) :
    IsExactLineSearchStep ψ₁ α ↔ IsExactLineSearchStep ψ₂ α := by simp [h]

/-- Pointwise congruence on `(0, ∞)` for `IsPositiveExactLineSearchStep`. -/
theorem isPositiveExactLineSearchStep_congr (h : ∀ t, 0 < t → ψ₁ t = ψ₂ t) :
    IsPositiveExactLineSearchStep ψ₁ α ↔ IsPositiveExactLineSearchStep ψ₂ α := by
  simp only [isPositiveExactLineSearchStep_iff]
  exact and_congr_right fun hα ↦ forall₂_congr fun t ht ↦ by rw [h α hα, h t ht]

/-- First-order stationarity for a global exact line-search step (`HasDerivAt` form). -/
theorem hasDerivAt_eq_zero_of_isExactLineSearchStep
    (hmin : IsExactLineSearchStep ψ α) (hd : HasDerivAt ψ d α) : d = 0 :=
  hmin.isLocalMin.hasDerivAt_eq_zero hd

/-- First-order stationarity for a global exact line-search step (`deriv` form). -/
theorem deriv_eq_zero_of_isExactLineSearchStep (hmin : IsExactLineSearchStep ψ α) :
    deriv ψ α = 0 := hmin.isLocalMin.deriv_eq_zero

/-- First-order stationarity for a positive-ray exact line-search step (`HasDerivAt` form). -/
theorem hasDerivAt_eq_zero_of_isPositiveExactLineSearchStep
    (hmin : IsPositiveExactLineSearchStep ψ α) (hd : HasDerivAt ψ d α) : d = 0 :=
  hmin.isLocalMin.hasDerivAt_eq_zero hd

/-- First-order stationarity for a positive-ray exact line-search step (`deriv` form). -/
theorem deriv_eq_zero_of_isPositiveExactLineSearchStep
    (hmin : IsPositiveExactLineSearchStep ψ α) : deriv ψ α = 0 :=
  hmin.isLocalMin.deriv_eq_zero

/-- Differentiating `descentLineObj J x g` at `α` negates the forward directional derivative along
`+g` at `x - α • g`, without requiring any topology or norm on the real module `E`. -/
theorem hasDerivAt_descentLineObj_of_directional
    {E : Type*} [AddCommGroup E] [Module ℝ E] {J : E → ℝ} {x g : E} {α d : ℝ}
    (hd : HasDerivAt (fun ε : ℝ ↦ J ((x - α • g) + ε • g)) d 0) :
    HasDerivAt (descentLineObj J x g) (-d) α := by
  have hlin : HasDerivAt (fun t : ℝ ↦ α - t) (-1) α := by
    simpa using (hasDerivAt_const α α).fun_sub (hasDerivAt_id α)
  have hcomp : HasDerivAt (fun t : ℝ ↦ J ((x - α • g) + (α - t) • g)) (d * (-1)) α := by
    have hd' : HasDerivAt (fun ε : ℝ ↦ J ((x - α • g) + ε • g)) d (α - α) := by
      simpa [sub_self] using hd
    simpa [Function.comp_def] using hd'.comp α hlin
  have hfun : (fun t : ℝ ↦ J ((x - α • g) + (α - t) • g)) = descentLineObj J x g := by
    funext t; rw [descentLineObj_def, sub_smul]; congr 1; abel
  rwa [hfun, mul_neg_one] at hcomp

/-- At a global exact line-search step `α` of `descentLineObj J x g`, any directional derivative
along `+g` at `x - α • g` vanishes. -/
theorem directional_deriv_eq_zero_of_isExactLineSearchStep
    {E : Type*} [AddCommGroup E] [Module ℝ E] {J : E → ℝ} {x g : E} {α d : ℝ}
    (hmin : IsExactLineSearchStep (descentLineObj J x g) α)
    (hd : HasDerivAt (fun ε : ℝ ↦ J ((x - α • g) + ε • g)) d 0) : d = 0 :=
  neg_eq_zero.mp
    (hasDerivAt_eq_zero_of_isExactLineSearchStep hmin (hasDerivAt_descentLineObj_of_directional hd))

/-- At a positive-ray exact line-search step `α` of `descentLineObj J x g`, any directional
derivative along `+g` at `x - α • g` vanishes. -/
theorem directional_deriv_eq_zero_of_isPositiveExactLineSearchStep
    {E : Type*} [AddCommGroup E] [Module ℝ E] {J : E → ℝ} {x g : E} {α d : ℝ}
    (hmin : IsPositiveExactLineSearchStep (descentLineObj J x g) α)
    (hd : HasDerivAt (fun ε : ℝ ↦ J ((x - α • g) + ε • g)) d 0) : d = 0 :=
  neg_eq_zero.mp (hasDerivAt_eq_zero_of_isPositiveExactLineSearchStep hmin
    (hasDerivAt_descentLineObj_of_directional hd))

/-- Bridge to `SatisfiesStrongWolfe`: a differentiable positive-ray exact line-search minimizer
satisfying the Armijo decrease inequality satisfies strong Wolfe for every `c₂ ≥ 0`. -/
theorem satisfiesStrongWolfe_of_isPositiveExactLineSearchStep
    (hmin : IsPositiveExactLineSearchStep ψ α) (harm : ψ α ≤ ψ 0 + c₁ * α * deriv ψ 0)
    (hdiff : DifferentiableAt ℝ ψ α) (hc₂ : 0 ≤ c₂) :
    SatisfiesStrongWolfe ψ c₁ c₂ α :=
  satisfiesStrongWolfe_of_isLocalMin hmin.pos harm hmin.isLocalMin hdiff hc₂

/-- Bridge to `SatisfiesStrongWolfe` for `c₁ ≤ 0` (in particular `c₁ = 0`): a differentiable
positive-ray exact line-search minimizer with `ψ α ≤ ψ 0` and `deriv ψ 0 ≤ 0` satisfies strong
Wolfe for every `c₂ ≥ 0`. -/
theorem satisfiesStrongWolfe_of_isPositiveExactLineSearchStep_nonpos
    (hmin : IsPositiveExactLineSearchStep ψ α) (hdec : ψ α ≤ ψ 0)
    (hdiff : DifferentiableAt ℝ ψ α) (hd0 : deriv ψ 0 ≤ 0) (hc₁ : c₁ ≤ 0) (hc₂ : 0 ≤ c₂) :
    SatisfiesStrongWolfe ψ c₁ c₂ α := by
  have hprod : 0 ≤ c₁ * α * deriv ψ 0 :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc₁ hmin.pos.le) hd0
  exact satisfiesStrongWolfe_of_isPositiveExactLineSearchStep hmin (by linarith) hdiff hc₂

/-- Any differentiable positive global exact line-search minimizer satisfies strong Wolfe at
`c₁ = 0` for every `c₂ ≥ 0`. -/
theorem satisfiesStrongWolfe_zero_of_isExactLineSearchStep
    (hmin : IsExactLineSearchStep ψ α) (hα : 0 < α)
    (hdiff : DifferentiableAt ℝ ψ α) (hc₂ : 0 ≤ c₂) :
    SatisfiesStrongWolfe ψ 0 c₂ α :=
  satisfiesStrongWolfe_of_isLocalMin hα (by simpa using hmin.le 0) hmin.isLocalMin hdiff hc₂

end ExactLineSearchOptimality

section NewtonStep1D

/-! ### One-dimensional Newton step and exact quadratic line-search minimization -/

/-- One-dimensional Newton root-finding step `x - f(x) / f'(x)` with explicit derivative oracle
`f'`. (Follows totalized real division `· / 0 = 0`; every nondegeneracy theorem explicitly guards
`f' x ≠ 0`.) -/
noncomputable def newtonStep1D (f f' : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / f' x

/-- Definitional unfolding of `newtonStep1D`. -/
theorem newtonStep1D_def (f f' : ℝ → ℝ) (x : ℝ) : newtonStep1D f f' x = x - f x / f' x := rfl

@[simp, grind =]
theorem newtonStep1D_zero_fun (f' : ℝ → ℝ) (x : ℝ) : newtonStep1D 0 f' x = x := by
  simp [newtonStep1D_def]

/-- Any root `f x = 0` is a fixed point of `newtonStep1D f f'`. -/
theorem newtonStep1D_of_eq_zero {f f' : ℝ → ℝ} {x : ℝ} (hx : f x = 0) :
    newtonStep1D f f' x = x := by simp [newtonStep1D_def, hx]

/-- Under `f' x ≠ 0`, `x` is a fixed point of `newtonStep1D f f'` if and only if `f x = 0`. -/
theorem newtonStep1D_eq_self_iff {f f' : ℝ → ℝ} {x : ℝ} (hf' : f' x ≠ 0) :
    newtonStep1D f f' x = x ↔ f x = 0 := by
  rw [newtonStep1D_def, sub_eq_self, div_eq_zero_iff]; simp [hf']

/-- Unconditional sign invariance of `newtonStep1D`. -/
theorem newtonStep1D_neg (f f' : ℝ → ℝ) (x : ℝ) :
    newtonStep1D (fun t ↦ -f t) (fun t ↦ -f' t) x = newtonStep1D f f' x := by
  rw [newtonStep1D_def, newtonStep1D_def, neg_div_neg_eq]

/-- Nonzero scalar scale invariance of `newtonStep1D`. -/
theorem newtonStep1D_const_mul {c : ℝ} (hc : c ≠ 0) (f f' : ℝ → ℝ) (x : ℝ) :
    newtonStep1D (fun t ↦ c * f t) (fun t ↦ c * f' t) x = newtonStep1D f f' x := by
  rw [newtonStep1D_def, newtonStep1D_def, mul_div_mul_left _ _ hc]

/-- One-step exactness of `newtonStep1D` on any non-constant affine function `t ↦ a * t + b`. -/
theorem newtonStep1D_affine {a b : ℝ} (ha : a ≠ 0) (x : ℝ) :
    newtonStep1D (fun t ↦ a * t + b) (fun _ ↦ a) x = -b / a := by
  rw [newtonStep1D_def]; field_simp [ha]; ring

/-- One-dimensional Newton line-search step `α - ψ'(α) / ψ''(α)` for `ψ : ℝ → ℝ`. -/
noncomputable def newtonLineSearchStep (ψ : ℝ → ℝ) (α : ℝ) : ℝ :=
  newtonStep1D (deriv ψ) (deriv (deriv ψ)) α

/-- Definitional unfolding of `newtonLineSearchStep`. -/
theorem newtonLineSearchStep_def (ψ : ℝ → ℝ) (α : ℝ) :
    newtonLineSearchStep ψ α = newtonStep1D (deriv ψ) (deriv (deriv ψ)) α := rfl

/-- Evaluation of `newtonLineSearchStep` from explicit first- and second-derivative witnesses. -/
theorem newtonLineSearchStep_eq_of_hasDerivAt {ψ : ℝ → ℝ} {α d₁ d₂ : ℝ}
    (hd₁ : HasDerivAt ψ d₁ α) (hd₂ : HasDerivAt (deriv ψ) d₂ α) :
    newtonLineSearchStep ψ α = α - d₁ / d₂ := by
  rw [newtonLineSearchStep_def, newtonStep1D_def, hd₁.deriv, hd₂.deriv]

private lemma hasDerivAt_quadratic (a b c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a * u ^ 2 + b * u + c) (2 * a * t + b) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ a * u ^ 2) (2 * a * t) t := by
    have hsq := ((hasDerivAt_id' t).fun_pow 2).const_mul a
    exact (by ring : a * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1) = 2 * a * t) ▸ hsq
  have h2 : HasDerivAt (fun u : ℝ ↦ b * u) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  exact (h1.add h2).add_const c

private lemma deriv_quadratic (a b c : ℝ) :
    deriv (fun u : ℝ ↦ a * u ^ 2 + b * u + c) = fun t ↦ 2 * a * t + b :=
  funext fun t ↦ (hasDerivAt_quadratic a b c t).deriv

/-- For any non-degenerate quadratic `ψ(t) = a * t ^ 2 + b * t + c` (`a ≠ 0`), one Newton
line-search step from any `α` lands at the unique stationary point `-b / (2 * a)`. -/
theorem newtonLineSearchStep_quadratic {a b c : ℝ} (ha : a ≠ 0) (α : ℝ) :
    newtonLineSearchStep (fun t : ℝ ↦ a * t ^ 2 + b * t + c) α = -b / (2 * a) := by
  have h1 := hasDerivAt_quadratic a b c α
  have h2 : HasDerivAt (deriv (fun u : ℝ ↦ a * u ^ 2 + b * u + c)) (2 * a) α := by
    rw [deriv_quadratic]
    simpa using ((hasDerivAt_id α).const_mul (2 * a)).add_const b
  rw [newtonLineSearchStep_eq_of_hasDerivAt h1 h2]; field_simp [ha]; ring

/-- Exact global optimality of `-b / (2 * a)` for a strictly convex quadratic `a * t^2 + b * t + c`
with `a > 0`. -/
theorem isExactLineSearchStep_quadratic {a b c : ℝ} (ha : 0 < a) :
    IsExactLineSearchStep (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (-b / (2 * a)) := by
  rw [isExactLineSearchStep_iff]; intro t
  have hdiff :
      (a * t ^ 2 + b * t + c) - (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) =
        a * (t + b / (2 * a)) ^ 2 := by field_simp [ha.ne']; ring
  linarith [mul_nonneg ha.le (sq_nonneg (t + b / (2 * a)))]

/-- One Newton line-search step from any `α : ℝ` produces an exact global minimizer of every
strictly convex quadratic `a * t^2 + b * t + c` (`a > 0`). -/
theorem isExactLineSearchStep_newtonLineSearchStep_quadratic
    {a b c : ℝ} (ha : 0 < a) (α : ℝ) :
    IsExactLineSearchStep (fun t : ℝ ↦ a * t ^ 2 + b * t + c)
      (newtonLineSearchStep (fun t : ℝ ↦ a * t ^ 2 + b * t + c) α) := by
  rw [newtonLineSearchStep_quadratic ha.ne']; exact isExactLineSearchStep_quadratic ha

end NewtonStep1D

section ScalarSecant

/-! ### Scalar secant step and two-point secant iteration -/

/-- One step of the scalar secant root-finding method for `φ : ℝ → ℝ` from `(x₀, x₁)`:
`x₁ - φ(x₁) * (x₁ - x₀) / (φ(x₁) - φ(x₀))`. (Follows totalized real division `· / 0 = 0`; every
nondegeneracy theorem explicitly guards `φ x₁ ≠ φ x₀`.) -/
noncomputable def secantStep (φ : ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  x₁ - φ x₁ * (x₁ - x₀) / (φ x₁ - φ x₀)

/-- Definitional unfolding of `secantStep`. -/
theorem secantStep_def (φ : ℝ → ℝ) (x₀ x₁ : ℝ) :
    secantStep φ x₀ x₁ = x₁ - φ x₁ * (x₁ - x₀) / (φ x₁ - φ x₀) := rfl

@[simp, grind =]
theorem secantStep_self (φ : ℝ → ℝ) (x : ℝ) : secantStep φ x x = x := by simp [secantStep_def]

@[simp, grind =]
theorem secantStep_zero_fun (x₀ x₁ : ℝ) : secantStep 0 x₀ x₁ = x₁ := by simp [secantStep_def]

/-- Congruence of `secantStep` with respect to the values of `φ` at `x₀` and `x₁`. -/
theorem secantStep_congr {φ₁ φ₂ : ℝ → ℝ} {x₀ x₁ : ℝ}
    (h₀ : φ₁ x₀ = φ₂ x₀) (h₁ : φ₁ x₁ = φ₂ x₁) :
    secantStep φ₁ x₀ x₁ = secantStep φ₂ x₀ x₁ := by rw [secantStep_def, secantStep_def, h₀, h₁]

/-- Symmetry of `secantStep` in its two points whenever `φ x₁ ≠ φ x₀`. -/
theorem secantStep_symm {φ : ℝ → ℝ} {x₀ x₁ : ℝ} (hφ : φ x₁ ≠ φ x₀) :
    secantStep φ x₀ x₁ = secantStep φ x₁ x₀ := by
  have h1 : φ x₁ - φ x₀ ≠ 0 := sub_ne_zero.mpr hφ
  have h2 : φ x₀ - φ x₁ ≠ 0 := sub_ne_zero.mpr hφ.symm
  rw [secantStep_def, secantStep_def]; field_simp [h1, h2]; ring

/-- Weighted-average form `(x₀ * φ x₁ - x₁ * φ x₀) / (φ x₁ - φ x₀)` of `secantStep` whenever
`φ x₁ ≠ φ x₀`. -/
theorem secantStep_eq_weighted_avg {φ : ℝ → ℝ} {x₀ x₁ : ℝ} (hφ : φ x₁ ≠ φ x₀) :
    secantStep φ x₀ x₁ = (x₀ * φ x₁ - x₁ * φ x₀) / (φ x₁ - φ x₀) := by
  have h1 : φ x₁ - φ x₀ ≠ 0 := sub_ne_zero.mpr hφ
  rw [secantStep_def]; field_simp [h1]; ring

/-- Unconditional sign invariance of `secantStep`. -/
theorem secantStep_neg (φ : ℝ → ℝ) (x₀ x₁ : ℝ) :
    secantStep (fun t ↦ -φ t) x₀ x₁ = secantStep φ x₀ x₁ := by
  rw [secantStep_def, secantStep_def]
  have hnum : -φ x₁ * (x₁ - x₀) = -(φ x₁ * (x₁ - x₀)) := neg_mul _ _
  have hden : -φ x₁ - -φ x₀ = -(φ x₁ - φ x₀) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- Nonzero scalar scale invariance of `secantStep`. -/
theorem secantStep_const_mul {c : ℝ} (hc : c ≠ 0) (φ : ℝ → ℝ) (x₀ x₁ : ℝ) :
    secantStep (fun t ↦ c * φ t) x₀ x₁ = secantStep φ x₀ x₁ := by
  rw [secantStep_def, secantStep_def, mul_assoc, ← mul_sub, mul_div_mul_left _ _ hc]

/-- If `x₁` is a root (`φ x₁ = 0`), then `secantStep` stays at `x₁`. -/
theorem secantStep_root_right {φ : ℝ → ℝ} {x₀ x₁ : ℝ} (h₁ : φ x₁ = 0) :
    secantStep φ x₀ x₁ = x₁ := by simp [secantStep_def, h₁]

/-- If `x₀` is a root (`φ x₀ = 0`) and `φ x₁ ≠ 0`, then `secantStep` jumps directly to `x₀`. -/
theorem secantStep_root_left {φ : ℝ → ℝ} {x₀ x₁ : ℝ} (h₀ : φ x₀ = 0) (h₁ : φ x₁ ≠ 0) :
    secantStep φ x₀ x₁ = x₀ := by
  rw [secantStep_def, h₀, sub_zero, mul_div_cancel_left₀ _ h₁]; ring

/-- Under `x₁ ≠ x₀` and `φ x₁ ≠ φ x₀`, `secantStep φ x₀ x₁ = x₁` if and only if `φ x₁ = 0`. -/
theorem secantStep_eq_right_iff {φ : ℝ → ℝ} {x₀ x₁ : ℝ} (hx : x₁ ≠ x₀) (hφ : φ x₁ ≠ φ x₀) :
    secantStep φ x₀ x₁ = x₁ ↔ φ x₁ = 0 := by
  rw [secantStep_def, sub_eq_self, div_eq_zero_iff, mul_eq_zero]
  simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hφ]

/-- Exact one-step root-finding of `secantStep` on any non-constant affine function `a * t + b`
from distinct points `x₀ ≠ x₁`. -/
theorem secantStep_affine {a b x₀ x₁ : ℝ} (ha : a ≠ 0) (hx : x₁ ≠ x₀) :
    secantStep (fun t ↦ a * t + b) x₀ x₁ = -b / a := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx
  rw [secantStep_def, show (a * x₁ + b) - (a * x₀ + b) = a * (x₁ - x₀) by ring]
  field_simp [ha, hx']; ring

/-- Evaluating `t ↦ a * t + b` at `secantStep` from distinct points yields `0`. -/
theorem affine_secantStep_eq_zero {a b x₀ x₁ : ℝ} (ha : a ≠ 0) (hx : x₁ ≠ x₀) :
    (fun t ↦ a * t + b) (secantStep (fun t ↦ a * t + b) x₀ x₁) = 0 := by
  rw [secantStep_affine ha hx]; field_simp [ha]; ring

/-- One secant step applied to the derivative of `a * t^2 + b * t + c` (`a ≠ 0`) from distinct
points `x₀ ≠ x₁` recovers the exact stationary point `-b / (2 * a)`. -/
theorem secantStep_deriv_quadratic {a b c x₀ x₁ : ℝ} (ha : a ≠ 0) (hx : x₁ ≠ x₀) :
    secantStep (deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c)) x₀ x₁ = -b / (2 * a) := by
  rw [deriv_quadratic]; exact secantStep_affine (mul_ne_zero two_ne_zero ha) hx

/-- Scalar secant iteration initialized at `(x₀, x₁)`: `0 ↦ x₀`, `1 ↦ x₁`, and
`n + 2 ↦ secantStep φ (secantIter φ x₀ x₁ n) (secantIter φ x₀ x₁ (n + 1))`. -/
noncomputable def secantIter (φ : ℝ → ℝ) (x₀ x₁ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | 1 => x₁
  | n + 2 => secantStep φ (secantIter φ x₀ x₁ n) (secantIter φ x₀ x₁ (n + 1))

@[simp, grind =]
theorem secantIter_zero (φ : ℝ → ℝ) (x₀ x₁ : ℝ) : secantIter φ x₀ x₁ 0 = x₀ := rfl

@[simp, grind =]
theorem secantIter_one (φ : ℝ → ℝ) (x₀ x₁ : ℝ) : secantIter φ x₀ x₁ 1 = x₁ := rfl

@[simp, grind =]
theorem secantIter_add_two (φ : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    secantIter φ x₀ x₁ (n + 2) =
      secantStep φ (secantIter φ x₀ x₁ n) (secantIter φ x₀ x₁ (n + 1)) := rfl

/-- Unconditional sign invariance of the entire secant trajectory `secantIter`. -/
theorem secantIter_neg (φ : ℝ → ℝ) (x₀ x₁ : ℝ) :
    ∀ n : ℕ, secantIter (fun t ↦ -φ t) x₀ x₁ n = secantIter φ x₀ x₁ n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [secantIter_add_two, secantIter_add_two, secantIter_neg φ x₀ x₁ n,
      secantIter_neg φ x₀ x₁ (n + 1), secantStep_neg]

/-- Nonzero scalar scale invariance of the entire secant trajectory `secantIter`. -/
theorem secantIter_const_mul {c : ℝ} (hc : c ≠ 0) (φ : ℝ → ℝ) (x₀ x₁ : ℝ) :
    ∀ n : ℕ, secantIter (fun t ↦ c * φ t) x₀ x₁ n = secantIter φ x₀ x₁ n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [secantIter_add_two, secantIter_add_two, secantIter_const_mul hc φ x₀ x₁ n,
      secantIter_const_mul hc φ x₀ x₁ (n + 1), secantStep_const_mul hc]

/-- Pointwise function congruence for `secantIter`. -/
theorem secantIter_congr {φ₁ φ₂ : ℝ → ℝ} (h : ∀ t, φ₁ t = φ₂ t) (x₀ x₁ : ℝ) :
    ∀ n : ℕ, secantIter φ₁ x₀ x₁ n = secantIter φ₂ x₀ x₁ n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [secantIter_add_two, secantIter_add_two, secantIter_congr h x₀ x₁ n,
      secantIter_congr h x₀ x₁ (n + 1), secantStep_congr (h _) (h _)]

/-- Once `x₁` is a root (`φ x₁ = 0`), every secant iterate `secantIter φ x₀ x₁ (n + 1)` remains
at `x₁`. -/
theorem secantIter_eq_of_root_right {φ : ℝ → ℝ} {x₀ x₁ : ℝ} (h₁ : φ x₁ = 0) :
    ∀ n : ℕ, secantIter φ x₀ x₁ (n + 1) = x₁
  | 0 => rfl
  | n + 1 => by
    rw [secantIter_add_two, secantIter_eq_of_root_right h₁ n, secantStep_root_right h₁]

end ScalarSecant

section Witnesses

/-! ### Nontrivial positive witnesses and hypothesis-sharpness counterexamples -/

/-- Nontrivial positive witness on `ψ(t) = (t - 1) ^ 2`: `α = 1` is a positive-ray exact
line-search minimizer, one Newton line-search step from `3` lands at `1`, and one secant step on
`deriv ψ` from `(0, 3)` lands at `1`. -/
theorem exactLineSearch_sq_sub_one_witness :
    IsPositiveExactLineSearchStep (fun t : ℝ ↦ (t - 1) ^ 2) 1 ∧
      newtonLineSearchStep (fun t : ℝ ↦ (t - 1) ^ 2) 3 = 1 ∧
      secantStep (deriv (fun t : ℝ ↦ (t - 1) ^ 2)) 0 3 = 1 := by
  have hfun : (fun t : ℝ ↦ (t - 1) ^ 2) = fun t : ℝ ↦ 1 * t ^ 2 + (-2) * t + 1 :=
    funext fun t ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [isPositiveExactLineSearchStep_iff]
    exact ⟨by norm_num, fun t _ ↦ by nlinarith [sq_nonneg (t - 1)]⟩
  · rw [hfun, newtonLineSearchStep_quadratic one_ne_zero]; norm_num
  · rw [hfun, secantStep_deriv_quadratic one_ne_zero (by norm_num : (3 : ℝ) ≠ 0)]; norm_num

/-- Nontrivial directional line-search witness on `ℝ`: for `J(x) = x ^ 2` at `x = 2` and `g = 2`,
`steepestDescentStep 2 2 1 = 0` and `α = 1` is a positive-ray exact line-search minimizer of
`descentLineObj J 2 2`. -/
theorem descentLineObj_sq_witness :
    steepestDescentStep (2 : ℝ) 2 1 = 0 ∧
      IsPositiveExactLineSearchStep (descentLineObj (fun t : ℝ ↦ t ^ 2) 2 2) 1 := by
  refine ⟨by rw [steepestDescentStep_def]; norm_num, ?_⟩
  rw [isPositiveExactLineSearchStep_iff]
  refine ⟨by norm_num, fun t _ ↦ ?_⟩
  rw [descentLineObj_def, descentLineObj_def]; simp only [smul_eq_mul]
  nlinarith [sq_nonneg (2 - t * 2)]

/-- Sharpness counterexample for `secantStep` with equal values (`φ x₁ = φ x₀`): the constant
nonzero function `φ ≡ 1` gives `secantStep φ 0 2 = 2` despite `φ 2 ≠ 0` and `2 ≠ 0`, and breaks
symmetry since `secantStep φ 0 2 ≠ secantStep φ 2 0`. -/
theorem secantStep_const_sharpness :
    secantStep (fun _ : ℝ ↦ (1 : ℝ)) 0 2 = 2 ∧
      (fun _ : ℝ ↦ (1 : ℝ)) 2 ≠ 0 ∧
      secantStep (fun _ : ℝ ↦ (1 : ℝ)) 0 2 ≠ secantStep (fun _ : ℝ ↦ (1 : ℝ)) 2 0 := by
  refine ⟨by simp [secantStep_def], by norm_num, by simp [secantStep_def]⟩

/-- Sharpness counterexample for `newtonStep1D_eq_self_iff` when `f' x = 0`: the constant pair
`(f ≡ 1, f' ≡ 0)` satisfies `newtonStep1D f f' 0 = 0` despite `f 0 ≠ 0`. -/
theorem newtonStep1D_zero_deriv_sharpness :
    newtonStep1D (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 ∧
      (fun _ : ℝ ↦ (1 : ℝ)) 0 ≠ 0 := by
  simp [newtonStep1D_def]

/-- Sharpness counterexample separating global and positive-ray exact line search:
`ψ(t) = (t + 1) ^ 2` attains its global minimum at `α = -1`, yet admits no positive-ray exact
line-search minimizer on `(0, ∞)`. -/
theorem exact_not_positive_exactLineSearch_sq_add_one :
    IsExactLineSearchStep (fun t : ℝ ↦ (t + 1) ^ 2) (-1) ∧
      ¬ ∃ α : ℝ, IsPositiveExactLineSearchStep (fun t : ℝ ↦ (t + 1) ^ 2) α := by
  refine ⟨by rw [isExactLineSearchStep_iff]; intro t; nlinarith [sq_nonneg (t + 1)], ?_⟩
  rintro ⟨α, hα⟩
  rw [isPositiveExactLineSearchStep_iff] at hα
  have hhalf := hα.2 (α / 2) (half_pos hα.1)
  nlinarith [hα.1]

end Witnesses

end Optimization
