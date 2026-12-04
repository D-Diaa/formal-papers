module

public import PaperLib.Optimization.FirstOrder.ConvexSmoothDescent
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Smooth Convex Descent on Real Hilbert Spaces

Coordinate-free theory of `β`-smoothness (`Optimization.IsBetaSmoothOn`) for real-valued
functions on convex subsets of a real inner product space `E`, defined directly on top of
`PaperLib.Optimization.IsLipschitzGradOn` and bridged to `TauCeti.HasLipschitzGrad` and
`Optimization.apply_gradDescentStep_le` / `Optimization.hasLipschitzGrad_affineQuadObj`.

## Main declarations

- **Core predicate & structural API**: `Optimization.IsBetaSmoothOn`,
  `Optimization.isBetaSmoothOn_def`, `Optimization.isBetaSmoothOn_iff`,
  `Optimization.isBetaSmoothOn_univ_iff_hasLipschitzGrad`,
  `Optimization.IsBetaSmoothOn.convex`, `Optimization.IsBetaSmoothOn.isLipschitzGradOn`,
  `Optimization.IsBetaSmoothOn.nonneg`, `Optimization.IsBetaSmoothOn.hasFDerivAt`,
  `Optimization.IsBetaSmoothOn.hasGradientAt`, `Optimization.IsBetaSmoothOn.continuousOn_grad`,
  `Optimization.IsBetaSmoothOn.lipschitz_bound`, `Optimization.IsBetaSmoothOn.mono_const`,
  `Optimization.IsBetaSmoothOn.mono_set`, `Optimization.IsBetaSmoothOn.of_hasGradientAt`.
- **Descent lemma & gradient descent**:
  `Optimization.isBetaSmoothOn_descent_lemma`,
  `Optimization.isBetaSmoothOn_univ_apply_gradDescentStep_le`,
  `Optimization.isBetaSmoothOn_gradient_step_descent_sharp`,
  `Optimization.isBetaSmoothOn_gradient_step_descent`,
  `Optimization.isBetaSmoothOn_gradient_step_le`.
- **Second-order criterion & quadratic forms**:
  `Optimization.isBetaSmoothOn_of_hasFDerivAt_norm_le`,
  `Optimization.isBetaSmoothOn_of_hasGradientAt_norm_le`,
  `Optimization.hasFDerivAt_quadratic_form`,
  `Optimization.hasGradientAt_quadratic_form`,
  `Optimization.isBetaSmoothOn_quadratic_form`,
  `Optimization.isBetaSmoothOn_quadratic_form_on`,
  `Optimization.opNorm_toEuclideanLin_eq_max_eigenvalue`,
  `Optimization.isBetaSmoothOn_matrix_quadratic`,
  `Optimization.isBetaSmoothOn_posDef_matrix_quadratic`.
- **Non-vacuity & sharpness witnesses**:
  `Optimization.isBetaSmoothOn_scalar_quadratic`,
  `Optimization.scalar_quadratic_gradient_step_tight`,
  `Optimization.isBetaSmoothOn_diag2_quadratic`,
  `Optimization.not_isBetaSmoothOn_diag2_quadratic_of_lt`.
-/

open scoped InnerProductSpace

public section

namespace Optimization

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma toDual_eq_innerSL [CompleteSpace E] (v : E) :
    InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
  ext w; simp

/-- A real-valued function `g : E → ℝ` with gradient map `g' : E → E` is `β`-smooth on a
subset `s ⊆ E` if `s` is convex and `PaperLib.Optimization.IsLipschitzGradOn β g g' s` holds (i.e.
`0 ≤ β`, `HasFDerivAt g (innerSL ℝ (g' x)) x` for all `x ∈ s`, and `g'` is `β`-Lipschitz on
`s`). -/
def IsBetaSmoothOn (s : Set E) (β : ℝ) (g : E → ℝ) (g' : E → E) : Prop :=
  Convex ℝ s ∧ PaperLib.Optimization.IsLipschitzGradOn β g g' s

/-- Definitional unfolding of `Optimization.IsBetaSmoothOn`. -/
theorem isBetaSmoothOn_def (s : Set E) (β : ℝ) (g : E → ℝ) (g' : E → E) :
    IsBetaSmoothOn s β g g' =
      (Convex ℝ s ∧ PaperLib.Optimization.IsLipschitzGradOn β g g' s) := by
  rfl

/-- Logical characterization of `Optimization.IsBetaSmoothOn`. -/
@[simp, grind =]
theorem isBetaSmoothOn_iff {s : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E} :
    IsBetaSmoothOn s β g g' ↔ Convex ℝ s ∧ PaperLib.Optimization.IsLipschitzGradOn β g g' s := by
  rfl

/-- Global `β`-smoothness on `Set.univ` coincides with `TauCeti.HasLipschitzGrad β g g'`. -/
theorem isBetaSmoothOn_univ_iff_hasLipschitzGrad {β : ℝ} {g : E → ℝ} {g' : E → E} :
    IsBetaSmoothOn Set.univ β g g' ↔ TauCeti.HasLipschitzGrad β g g' := by
  rw [isBetaSmoothOn_iff, PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad]
  simp [convex_univ]

/-- The domain of a `β`-smooth function is convex. -/
theorem IsBetaSmoothOn.convex {s : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') : Convex ℝ s :=
  (isBetaSmoothOn_iff.mp h).1

/-- Underlying `PaperLib.Optimization.IsLipschitzGradOn` witness of `IsBetaSmoothOn`. -/
theorem IsBetaSmoothOn.isLipschitzGradOn {s : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') : PaperLib.Optimization.IsLipschitzGradOn β g g' s :=
  (isBetaSmoothOn_iff.mp h).2

/-- The smoothness constant of a `β`-smooth function is nonnegative. -/
theorem IsBetaSmoothOn.nonneg {s : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') : 0 ≤ β :=
  h.isLipschitzGradOn.nonneg

/-- A `β`-smooth function has Fréchet derivative `innerSL ℝ (g' x)` at every `x ∈ s`. -/
theorem IsBetaSmoothOn.hasFDerivAt {s : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') {x : E} (hx : x ∈ s) :
    HasFDerivAt g (innerSL ℝ (g' x)) x :=
  h.isLipschitzGradOn.hasFDerivAt hx

/-- On a complete inner product space, a `β`-smooth function has gradient `g' x` at every
`x ∈ s`. -/
theorem IsBetaSmoothOn.hasGradientAt [CompleteSpace E] {s : Set E} {β : ℝ} {g : E → ℝ}
    {g' : E → E} (h : IsBetaSmoothOn s β g g') {x : E} (hx : x ∈ s) :
    HasGradientAt g (g' x) x :=
  hasGradientAt_iff_hasFDerivAt.2 (toDual_eq_innerSL (g' x) ▸ h.hasFDerivAt hx)

/-- The gradient map of a `β`-smooth function is continuous on its domain. -/
theorem IsBetaSmoothOn.continuousOn_grad {s : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') : ContinuousOn g' s :=
  h.isLipschitzGradOn.continuousOn_grad

/-- The gradient map of a `β`-smooth function satisfies the `β`-Lipschitz bound on its domain. -/
theorem IsBetaSmoothOn.lipschitz_bound {s : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖g' x - g' y‖ ≤ β * ‖x - y‖ :=
  h.isLipschitzGradOn.lipschitz hx hy

/-- Monotonicity of `β`-smoothness in the smoothness parameter `β`. -/
theorem IsBetaSmoothOn.mono_const {s : Set E} {β β' : ℝ} {g : E → ℝ} {g' : E → E}
    (hβ : β ≤ β') (h : IsBetaSmoothOn s β g g') : IsBetaSmoothOn s β' g g' :=
  isBetaSmoothOn_iff.mpr ⟨h.convex, h.isLipschitzGradOn.mono hβ⟩

/-- Restriction of `β`-smoothness to a convex subset. -/
theorem IsBetaSmoothOn.mono_set {s t : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E}
    (ht : Convex ℝ t) (hts : t ⊆ s) (h : IsBetaSmoothOn s β g g') :
    IsBetaSmoothOn t β g g' :=
  isBetaSmoothOn_iff.mpr ⟨ht, h.isLipschitzGradOn.subset hts⟩

/-- Construct `IsBetaSmoothOn` from convexity, `0 ≤ β`, `HasGradientAt`, and the `β`-Lipschitz
gradient condition. -/
theorem IsBetaSmoothOn.of_hasGradientAt [CompleteSpace E] {s : Set E} {β : ℝ} {g : E → ℝ}
    {g' : E → E} (hs : Convex ℝ s) (hβ : 0 ≤ β)
    (hg : ∀ x ∈ s, HasGradientAt g (g' x) x)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, ‖g' x - g' y‖ ≤ β * ‖x - y‖) :
    IsBetaSmoothOn s β g g' :=
  isBetaSmoothOn_iff.mpr ⟨hs, PaperLib.Optimization.isLipschitzGradOn_iff.mpr
    ⟨hβ, fun x hx ↦ toDual_eq_innerSL (g' x) ▸ (hg x hx).hasFDerivAt, hlip⟩⟩

end Basic

section Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quadratic descent upper bound (Descent Lemma)**: if `g` is `β`-smooth on a convex set `s`
with gradient `g'`, then for all `x, y ∈ s`,
`g y - g x - ⟪g' x, y - x⟫_ℝ ≤ (β / 2) * ‖y - x‖ ^ 2`. -/
theorem isBetaSmoothOn_descent_lemma {s : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    g y - g x - ⟪g' x, y - x⟫_ℝ ≤ (β / 2) * ‖y - x‖ ^ 2 := by
  linarith [h.isLipschitzGradOn.apply_le_add_inner_add_div_norm_sq h.convex hx hy]

/-- Global one-step gradient descent bound for `IsBetaSmoothOn Set.univ` via
`Optimization.apply_gradDescentStep_le_of_hasLipschitzGrad`. -/
theorem isBetaSmoothOn_univ_apply_gradDescentStep_le {β : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn Set.univ β g g') (η : ℝ) (x : E) :
    g (gradDescentStep g' η x) ≤ g x - η * (1 - η * β / 2) * ‖g' x‖ ^ 2 :=
  apply_gradDescentStep_le_of_hasLipschitzGrad
    (isBetaSmoothOn_univ_iff_hasLipschitzGrad.1 h) η x

/-- Sharp one-step gradient descent progress inequality for a `β`-smooth function at arbitrary
scaled step size `γ / β`. -/
theorem isBetaSmoothOn_gradient_step_descent_sharp {s : Set E} {β γ : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') (hβ : 0 < β) {x : E}
    (hx : x ∈ s) (hy : x - (γ / β) • g' x ∈ s) :
    (γ / β) * (1 - γ / 2) * ‖g' x‖ ^ 2 ≤ g x - g (x - (γ / β) • g' x) := by
  have hub := isBetaSmoothOn_descent_lemma h hx hy
  have hdiff : (x - (γ / β) • g' x) - x = -((γ / β) • g' x) := by abel
  rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hub
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have halg : (β / 2) * ((γ / β) ^ 2 * ‖g' x‖ ^ 2) - (γ / β) * ‖g' x‖ ^ 2 =
      -((γ / β) * (1 - γ / 2) * ‖g' x‖ ^ 2) := by
    field_simp [hβ_ne]
    ring
  linarith

/-- One-step gradient descent improvement: for a `β`-smooth function (`0 < β`) and step factor
`γ ∈ [0, 1]`, taking a step of size `γ / β` decreases the objective by at least
`(γ / (2 * β)) * ‖g' x‖ ^ 2`. -/
theorem isBetaSmoothOn_gradient_step_descent {s : Set E} {β γ : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') (hβ : 0 < β) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {x : E}
    (hx : x ∈ s) (hy : x - (γ / β) • g' x ∈ s) :
    (γ / (2 * β)) * ‖g' x‖ ^ 2 ≤ g x - g (x - (γ / β) • g' x) := by
  have hsharp := isBetaSmoothOn_gradient_step_descent_sharp h hβ hx hy
  have hcoef : γ / (2 * β) ≤ (γ / β) * (1 - γ / 2) := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - γ / 2 := by linarith [hγ.2]
    have h2 : 0 ≤ γ / β := div_nonneg hγ.1 (le_of_lt hβ)
    calc γ / (2 * β) = (γ / β) * (1 / 2) := by ring
      _ ≤ (γ / β) * (1 - γ / 2) := mul_le_mul_of_nonneg_left h1 h2
  exact le_trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) hsharp

/-- Non-increasing property of a gradient step for `γ ∈ [0, 1]`:
`g (x - (γ / β) • g' x) ≤ g x`. -/
theorem isBetaSmoothOn_gradient_step_le {s : Set E} {β γ : ℝ} {g : E → ℝ} {g' : E → E}
    (h : IsBetaSmoothOn s β g g') (hβ : 0 < β) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {x : E}
    (hx : x ∈ s) (hy : x - (γ / β) • g' x ∈ s) :
    g (x - (γ / β) • g' x) ≤ g x := by
  have hdesc := isBetaSmoothOn_gradient_step_descent h hβ hγ hx hy
  have hnn : 0 ≤ (γ / (2 * β)) * ‖g' x‖ ^ 2 :=
    mul_nonneg (div_nonneg hγ.1 (by linarith)) (sq_nonneg _)
  linarith

/-- **Second-order Hessian criterion**: if `s` is convex, `0 ≤ β`, `g` has Fréchet derivative
`innerSL ℝ (g' x)`, and `g'` has Fréchet derivative `H x` with operator norm `‖H x‖ ≤ β` on `s`,
then `g` is `β`-smooth on `s`. -/
theorem isBetaSmoothOn_of_hasFDerivAt_norm_le {s : Set E} {β : ℝ} {g : E → ℝ} {g' : E → E}
    {H : E → E →L[ℝ] E} (hs : Convex ℝ s) (hβ : 0 ≤ β)
    (hg : ∀ x ∈ s, HasFDerivAt g (innerSL ℝ (g' x)) x)
    (hH : ∀ x ∈ s, HasFDerivAt g' (H x) x)
    (hH_norm : ∀ x ∈ s, ‖H x‖ ≤ β) :
    IsBetaSmoothOn s β g g' :=
  isBetaSmoothOn_iff.mpr ⟨hs, PaperLib.Optimization.isLipschitzGradOn_iff.mpr
    ⟨hβ, hg, fun _ hx _ hy ↦ hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hH z hz).hasFDerivWithinAt) hH_norm hy hx⟩⟩

/-- **Second-order Hessian criterion (`HasGradientAt` form)**: on a complete inner product space,
if `s` is convex, `0 ≤ β`, `g` has gradient `g' x`, and `g'` has Fréchet derivative `H x` with
`‖H x‖ ≤ β` on `s`, then `g` is `β`-smooth on `s`. -/
theorem isBetaSmoothOn_of_hasGradientAt_norm_le [CompleteSpace E] {s : Set E} {β : ℝ}
    {g : E → ℝ} {g' : E → E} {H : E → E →L[ℝ] E} (hs : Convex ℝ s) (hβ : 0 ≤ β)
    (hg : ∀ x ∈ s, HasGradientAt g (g' x) x)
    (hH : ∀ x ∈ s, HasFDerivAt g' (H x) x)
    (hH_norm : ∀ x ∈ s, ‖H x‖ ≤ β) :
    IsBetaSmoothOn s β g g' :=
  isBetaSmoothOn_of_hasFDerivAt_norm_le hs hβ
    (fun x hx ↦ toDual_eq_innerSL (g' x) ▸ (hg x hx).hasFDerivAt) hH hH_norm

end Descent

section QuadraticForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma half_smul_isSymmetric {A : E →L[ℝ] E}
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) :
    (((1 / 2 : ℝ) • A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, smul_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [hA u v]

private lemma affineQuadObj_half_eq {A : E →L[ℝ] E}
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : E) (c : ℝ) :
    affineQuadObj ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • b) c =
      fun x ↦ (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ - ⟪b, x⟫_ℝ + c := by
  funext x
  rw [affineQuadObj_apply, smul_apply, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, real_inner_comm (A x) x, hA x x]
  ring

private lemma affineQuadGrad_half_apply (A : E →L[ℝ] E) (b x : E) :
    affineQuadGrad ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • b) x = A x - b := by
  rw [affineQuadGrad_apply, smul_apply, smul_sub, smul_smul, smul_smul]
  norm_num

private lemma affineQuadGrad_half_eq (A : E →L[ℝ] E) (b : E) :
    affineQuadGrad ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • b) = fun x ↦ A x - b :=
  funext (affineQuadGrad_half_apply A b)

/-- Fréchet derivative of a quadratic form `x ↦ (1 / 2) * ⟪x, A x⟫_ℝ - ⟪b, x⟫_ℝ + c` associated
with a symmetric continuous linear operator `A : E →L[ℝ] E`, derived from
`Optimization.hasFDerivAt_affineQuadObj_of_isSymmetric`. -/
theorem hasFDerivAt_quadratic_form (A : E →L[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : E) (c : ℝ) (x : E) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪z, A z⟫_ℝ - ⟪b, z⟫_ℝ + c) (innerSL ℝ (A x - b)) x := by
  rw [← affineQuadObj_half_eq hA b c, ← affineQuadGrad_half_apply A b x]
  exact hasFDerivAt_affineQuadObj_of_isSymmetric (half_smul_isSymmetric hA) ((1 / 2 : ℝ) • b) c x

/-- Gradient of a quadratic form `x ↦ (1 / 2) * ⟪x, A x⟫_ℝ - ⟪b, x⟫_ℝ + c` associated with a
symmetric continuous linear operator `A : E →L[ℝ] E`. -/
theorem hasGradientAt_quadratic_form [CompleteSpace E] (A : E →L[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : E) (c : ℝ) (x : E) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ⟪z, A z⟫_ℝ - ⟪b, z⟫_ℝ + c) (A x - b) x :=
  hasGradientAt_iff_hasFDerivAt.2
    (toDual_eq_innerSL (A x - b) ▸ hasFDerivAt_quadratic_form A hA b c x)

/-- A quadratic form `x ↦ (1 / 2) * ⟪x, A x⟫_ℝ - ⟪b, x⟫_ℝ + c` with symmetric `A : E →L[ℝ] E`
is `‖A‖`-smooth on `Set.univ`, derived from
`Optimization.hasLipschitzGrad_affineQuadObj_of_isSymmetric`. -/
theorem isBetaSmoothOn_quadratic_form (A : E →L[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : E) (c : ℝ) :
    IsBetaSmoothOn Set.univ ‖A‖
      (fun x ↦ (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ - ⟪b, x⟫_ℝ + c) (fun x ↦ A x - b) := by
  have h := hasLipschitzGrad_affineQuadObj_of_isSymmetric (half_smul_isSymmetric hA)
    ((1 / 2 : ℝ) • b) c
  rw [affineQuadObj_half_eq hA b c, affineQuadGrad_half_eq A b, norm_smul, Real.norm_of_nonneg
    (by norm_num), show (2 : ℝ) * ((1 / 2 : ℝ) * ‖A‖) = ‖A‖ by ring] at h
  exact isBetaSmoothOn_univ_iff_hasLipschitzGrad.mpr h

/-- A quadratic form with symmetric `A : E →L[ℝ] E` is `‖A‖`-smooth on every convex set `s`. -/
theorem isBetaSmoothOn_quadratic_form_on {s : Set E} (hs : Convex ℝ s) (A : E →L[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : E) (c : ℝ) :
    IsBetaSmoothOn s ‖A‖
      (fun x ↦ (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ - ⟪b, x⟫_ℝ + c) (fun x ↦ A x - b) :=
  (isBetaSmoothOn_quadratic_form A hA b c).mono_set hs (Set.subset_univ s)

end QuadraticForm

section MatrixQuadratic

/-- For a real symmetric positive definite matrix `M` on a nonempty finite index type `ι`, the
Euclidean operator norm of `M.toEuclideanLin.toContinuousLinearMap` equals the maximum
eigenvalue of `M`. -/
theorem opNorm_toEuclideanLin_eq_max_eigenvalue
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ =
      Finset.univ.sup' Finset.univ_nonempty hM.isHermitian.eigenvalues := by
  set lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty hM.isHermitian.eigenvalues
  set e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := hM.isHermitian.eigenvectorBasis
  have hlam_pos : ∀ i : ι, 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos
  have hlamMax_nonneg : 0 ≤ lamMax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_trans (le_of_lt (hlam_pos i₀))
      (Finset.le_sup' hM.isHermitian.eigenvalues (Finset.mem_univ i₀))
  have hsymm : ∀ u v : EuclideanSpace ℝ ι,
      ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hlamMax_nonneg fun x ↦ ?_
    have hnorm_sq : ‖M.toEuclideanLin x‖ ^ 2 ≤ (lamMax * ‖x‖) ^ 2 := by
      rw [← e.sum_sq_norm_inner_right (M.toEuclideanLin x), mul_pow,
        ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : ⟪e i, M.toEuclideanLin x⟫_ℝ =
          hM.isHermitian.eigenvalues i * ⟪e i, x⟫_ℝ := by
        rw [← hsymm (e i) x, hM.isHermitian.toEuclideanLin_eigenvectorBasis i, inner_smul_left,
          RCLike.conj_to_real]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        rfl
      rw [hcoord, norm_mul, mul_pow, Real.norm_of_nonneg (le_of_lt (hlam_pos i))]
      have hle : hM.isHermitian.eigenvalues i ≤ lamMax :=
        Finset.le_sup' hM.isHermitian.eigenvalues (Finset.mem_univ i)
      have hsq : (hM.isHermitian.eigenvalues i) ^ 2 ≤ lamMax ^ 2 := by
        nlinarith [hlam_pos i]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hnonneg : 0 ≤ lamMax * ‖x‖ := mul_nonneg hlamMax_nonneg (norm_nonneg x)
    change ‖M.toEuclideanLin x‖ ≤ lamMax * ‖x‖
    nlinarith [norm_nonneg (M.toEuclideanLin x)]
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have heig : M.toEuclideanLin.toContinuousLinearMap (e i) =
        hM.isHermitian.eigenvalues i • e i :=
      hM.isHermitian.toEuclideanLin_eigenvectorBasis i
    have hle := M.toEuclideanLin.toContinuousLinearMap.le_opNorm (e i)
    rw [heig, norm_smul, e.orthonormal.1 i, mul_one, mul_one,
      Real.norm_of_nonneg (le_of_lt (hlam_pos i))] at hle
    exact hle

/-- A symmetric real matrix quadratic `x ↦ (1 / 2) * ⟪x, M x⟫_ℝ - ⟪b, x⟫_ℝ + c` on
`EuclideanSpace ℝ ι` is `‖M.toEuclideanLin.toContinuousLinearMap‖`-smooth on `Set.univ`. -/
theorem isBetaSmoothOn_matrix_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (b : EuclideanSpace ℝ ι) (c : ℝ) :
    IsBetaSmoothOn Set.univ ‖M.toEuclideanLin.toContinuousLinearMap‖
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ - ⟪b, x⟫_ℝ + c)
      (fun x : EuclideanSpace ℝ ι ↦ M.toEuclideanLin x - b) := by
  have hsa : IsSelfAdjoint M.toEuclideanLin.toContinuousLinearMap :=
    isSelfAdjoint_toEuclideanLin_toContinuousLinearMap_iff.2 hM
  have hsymm : ∀ u v : EuclideanSpace ℝ ι,
      ⟪M.toEuclideanLin.toContinuousLinearMap u, v⟫_ℝ =
        ⟪u, M.toEuclideanLin.toContinuousLinearMap v⟫_ℝ :=
    fun u v ↦ ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa u v
  exact isBetaSmoothOn_quadratic_form M.toEuclideanLin.toContinuousLinearMap hsymm b c

/-- A symmetric positive definite real matrix quadratic on `EuclideanSpace ℝ ι` (`Nonempty ι`)
is `λ_max(M)`-smooth on `Set.univ`, where `λ_max(M)` is the largest eigenvalue of `M`. -/
theorem isBetaSmoothOn_posDef_matrix_quadratic
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (b : EuclideanSpace ℝ ι) (c : ℝ) :
    IsBetaSmoothOn Set.univ
      (Finset.univ.sup' Finset.univ_nonempty hM.isHermitian.eigenvalues)
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ - ⟪b, x⟫_ℝ + c)
      (fun x : EuclideanSpace ℝ ι ↦ M.toEuclideanLin x - b) := by
  rw [← opNorm_toEuclideanLin_eq_max_eigenvalue hM]
  exact isBetaSmoothOn_matrix_quadratic hM.isHermitian b c

end MatrixQuadratic

section Witnesses

/-- Non-vacuity witness (1D): for any `0 ≤ β`, the scalar quadratic `x ↦ (β / 2) * x ^ 2` is
`β`-smooth on `Set.univ` with gradient `x ↦ β * x`. -/
theorem isBetaSmoothOn_scalar_quadratic {β : ℝ} (hβ : 0 ≤ β) :
    IsBetaSmoothOn (Set.univ : Set ℝ) β
      (fun x : ℝ ↦ (β / 2) * x ^ 2) (fun x : ℝ ↦ β * x) := by
  refine IsBetaSmoothOn.of_hasGradientAt convex_univ hβ ?_ ?_
  · intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ (β / 2) * t ^ 2) (β * x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hsq.const_mul (β / 2) using 1
      ring
    exact hd.hasGradientAt'
  · intro x _ y _
    have h1 : β * x - β * y = β * (x - y) := by ring
    rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ]

/-- Sharpness witness (1D): at `γ = 1` the one-step gradient descent inequality is exact for
`g(x) = (β / 2) * x ^ 2` (`0 < β`). -/
theorem scalar_quadratic_gradient_step_tight {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    (β / 2) * x ^ 2 - (β / 2) * (x - (1 / β) • (β * x)) ^ 2 =
      (1 / (2 * β)) * ‖β * x‖ ^ 2 := by
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  rw [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  field_simp [hβ_ne]
  ring

private def diag2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 5)

private lemma diag2Matrix_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    diag2Matrix.toEuclideanLin x i = (if i = 0 then (2 : ℝ) else 5) * x i := by
  have h := Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) diag2Matrix x i
  rw [Matrix.toEuclideanCLM_apply] at h
  rw [h]
  fin_cases i <;> simp [diag2Matrix, Fin.sum_univ_two]

private lemma diag2Matrix_isHermitian : diag2Matrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2Matrix]

private lemma diag2Matrix_opNorm :
    ‖diag2Matrix.toEuclideanLin.toContinuousLinearMap‖ = 5 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hsq : ‖diag2Matrix.toEuclideanLin x‖ ^ 2 ≤ (5 * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, diag2Matrix_apply, diag2Matrix_apply]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    change ‖diag2Matrix.toEuclideanLin x‖ ≤ 5 * ‖x‖
    nlinarith [norm_nonneg (diag2Matrix.toEuclideanLin x), norm_nonneg x]
  · have hle := diag2Matrix.toEuclideanLin.toContinuousLinearMap.le_opNorm
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hnorm1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by simp
    have hval : diag2Matrix.toEuclideanLin.toContinuousLinearMap
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        (5 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      change diag2Matrix.toEuclideanLin (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) i = _
      rw [diag2Matrix_apply]
      fin_cases i <;> simp
    rw [hval, norm_smul, hnorm1, mul_one, mul_one, Real.norm_of_nonneg (by norm_num)] at hle
    exact hle

/-- Non-vacuity witness (2D): the quadratic form on `EuclideanSpace ℝ (Fin 2)` associated with
the positive definite diagonal matrix `diag(2, 5)` is `5`-smooth on `Set.univ`. -/
theorem isBetaSmoothOn_diag2_quadratic :
    IsBetaSmoothOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 5
      (fun x ↦ (1 / 2 : ℝ) *
        ⟪x, (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 5)).toEuclideanLin
          x⟫_ℝ)
      (fun x ↦ (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 5)).toEuclideanLin
        x) := by
  have h := isBetaSmoothOn_matrix_quadratic diag2Matrix_isHermitian 0 0
  rw [diag2Matrix_opNorm] at h
  simpa [diag2Matrix] using h

/-- Sharpness witness (2D): the `diag(2, 5)` quadratic form on `EuclideanSpace ℝ (Fin 2)` is
not `β`-smooth on `Set.univ` for any `β < 5`. -/
theorem not_isBetaSmoothOn_diag2_quadratic_of_lt {β : ℝ} (hβ : β < 5) :
    ¬ IsBetaSmoothOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) β
        (fun x ↦ (1 / 2 : ℝ) *
          ⟪x, (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 5)).toEuclideanLin
            x⟫_ℝ)
        (fun x ↦ (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 5)).toEuclideanLin
          x) := by
  intro h
  have hlip := h.lipschitz_bound (Set.mem_univ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
  have hnorm1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have hval : diag2Matrix.toEuclideanLin (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (5 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    rw [diag2Matrix_apply]
    fin_cases i <;> simp
  change ‖diag2Matrix.toEuclideanLin (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
      diag2Matrix.toEuclideanLin 0‖ ≤
    β * ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ) - 0‖ at hlip
  rw [map_zero, sub_zero, sub_zero, hval, norm_smul, hnorm1, mul_one, mul_one,
    Real.norm_of_nonneg (by norm_num)] at hlip
  linarith

end Witnesses

end Optimization

end
