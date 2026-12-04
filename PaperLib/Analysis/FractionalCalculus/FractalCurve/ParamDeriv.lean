module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Staircase-Parameterized $F^\alpha$-Differentiation and Frenet–Serret Bridges

This module develops the staircase-parameterized $\alpha$-derivative $D_s^\alpha g(s)$ and the
normalized arc-length derivative $\dot{f}_g(s)$ for curves in real normed spaces and Euclidean
spaces, together with their canonical bridges to the classical Frenet–Serret apparatus of
`PaperLib.Geometry.DifferentialGeometry.FrenetSerret` and `FrenetSerretMatrix`:

1. **Staircase-parameterized $F^\alpha$-differentiation**: for any $\alpha \in \mathbb{R}$ and map
   $g : \mathbb{R} \to E$ into a real normed space $E$,
   `PaperLib.FractalCurveCalculus.HasFDerivParamAt` encodes the existence of an ordinary
   derivative $g'(s)$ scaled by $\Gamma(\alpha + 1)^{-1}$, and
   `PaperLib.FractalCurveCalculus.fDerivParam` evaluates $D_s^\alpha g(s) = \Gamma(\alpha + 1)^{-1}
   g'(s)$. We establish linearity rules, reduction to the classical derivative at $\alpha = 1$,
   elementary scalar rules ($\mathrm{id}$, $\sin$, $\cos$, $\exp$, $\log$, powers, $s^3/3$), and
   componentwise differentiation in `EuclideanSpace ℝ (Fin d)`.
2. **Normalized arc-length differentiation and 3D cross-product Leibniz rules**:
   `PaperLib.FractalCurveCalculus.fDerivArc` defines the speed-normalized derivative
   $\|g'(s)\|^{-1} f'(s)$, satisfies linearity and the Gamma-cancellation identity
   `fDerivArc g f s = ‖fDerivParam α g s‖⁻¹ • fDerivParam α f s` for $\alpha > 0$, and obeys the
   Leibniz rule for `InnerProductGeometry.cross3` in `EuclideanSpace ℝ (Fin 3)`.
3. **Frenet–Serret bridges**: we identify `fDerivArc g g s` with
   `InnerProductGeometry.curveTangent g s`, express the arc-length derivatives of the unit tangent,
   principal normal, and binormal in terms of `InnerProductGeometry.curveNormalAccel`,
   `InnerProductGeometry.frenetCurvature`, and `InnerProductGeometry.frenetTorsion`, and obtain the
   intrinsic matrix Frenet–Serret equation via `InnerProductGeometry.frenetMatrix3`.

## Main declarations

- `PaperLib.FractalCurveCalculus.HasFDerivParamAt`, `PaperLib.FractalCurveCalculus.fDerivParam`,
  `PaperLib.FractalCurveCalculus.hasFDerivParamAt_iff_hasDerivAt_smul`,
  `PaperLib.FractalCurveCalculus.fDerivParam_one`: staircase-parameterized $F^\alpha$-derivative
  predicate, value, Gamma-nonzero equivalence, linearity, and $\alpha = 1$ reduction.
- `PaperLib.FractalCurveCalculus.fDerivParam_id`, `PaperLib.FractalCurveCalculus.fDerivParam_sin`,
  `PaperLib.FractalCurveCalculus.fDerivParam_cos`, `PaperLib.FractalCurveCalculus.fDerivParam_exp`,
  `PaperLib.FractalCurveCalculus.fDerivParam_log`, `PaperLib.FractalCurveCalculus.fDerivParam_pow`,
  `PaperLib.FractalCurveCalculus.fDerivParam_cubic_div_three`: elementary scalar
  $F^\alpha$-derivative rules.
- `PaperLib.FractalCurveCalculus.hasDerivAt_euclidean_iff`,
  `PaperLib.FractalCurveCalculus.deriv_euclidean_apply`,
  `PaperLib.FractalCurveCalculus.fDerivParam_euclidean_apply`: coordinatewise differentiation in
  `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.FractalCurveCalculus.fDerivArc`,
  `PaperLib.FractalCurveCalculus.fDerivArc_eq_inv_norm_fDerivParam_smul_fDerivParam`,
  `PaperLib.FractalCurveCalculus.fDerivParam_cross3`,
  `PaperLib.FractalCurveCalculus.fDerivArc_cross3`: normalized arc-length derivative, Gamma
  cancellation for $\alpha > 0$, and 3D cross-product Leibniz rules.
- `PaperLib.FractalCurveCalculus.fDerivArc_self_eq_curveTangent`,
  `PaperLib.FractalCurveCalculus.fDerivArc_curveTangent_eq_curveNormalAccel`,
  `PaperLib.FractalCurveCalculus.norm_fDerivArc_curveTangent_eq_frenetCurvature`,
  `PaperLib.FractalCurveCalculus.fDerivArc_curveTangent_eq_smul_principalNormal`,
  `PaperLib.FractalCurveCalculus.fDerivArc_curveBinormal_eq_neg_smul_principalNormal`,
  `PaperLib.FractalCurveCalculus.fDerivArc_principalNormal_eq`,
  `PaperLib.FractalCurveCalculus.fDerivArc_frenet_matrix_form`, and
  `PaperLib.FractalCurveCalculus.neg_inner_fDerivArc_curveBinormal_principalNormal_eq_frenetTorsion`
  (canonical bridges from `fDerivArc` to the `InnerProductGeometry` Frenet–Serret apparatus and
  matrix formulation).
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.FractalCurveCalculus

/-! ### Staircase-parameterized $F^\alpha$-differentiation -/

section ParamDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `HasFDerivParamAt α g d s` states that $g : \mathbb{R} \to E$ is differentiable at $s$ with
ordinary derivative $g'(s)$ satisfying $d = \Gamma(\alpha + 1)^{-1} g'(s)$. -/
def HasFDerivParamAt (α : ℝ) (g : ℝ → E) (d : E) (s : ℝ) : Prop :=
  ∃ g' : E, HasDerivAt g g' s ∧ d = (Real.Gamma (α + 1))⁻¹ • g'

/-- Definitional unfolding of `PaperLib.FractalCurveCalculus.HasFDerivParamAt`. -/
lemma hasFDerivParamAt_def (α : ℝ) (g : ℝ → E) (d : E) (s : ℝ) :
    HasFDerivParamAt α g d s =
      (∃ g' : E, HasDerivAt g g' s ∧ d = (Real.Gamma (α + 1))⁻¹ • g') := by
  rfl

/-- Characterization of `PaperLib.FractalCurveCalculus.HasFDerivParamAt`. -/
@[grind =]
lemma hasFDerivParamAt_iff (α : ℝ) (g : ℝ → E) (d : E) (s : ℝ) :
    HasFDerivParamAt α g d s ↔
      ∃ g' : E, HasDerivAt g g' s ∧ d = (Real.Gamma (α + 1))⁻¹ • g' := by
  rfl

/-- Whenever $\Gamma(\alpha + 1) \neq 0$, `HasFDerivParamAt α g d s` is equivalent to
`HasDerivAt g (Real.Gamma (α + 1) • d) s`. -/
theorem hasFDerivParamAt_iff_hasDerivAt_smul {α : ℝ} (hΓ : Real.Gamma (α + 1) ≠ 0)
    (g : ℝ → E) (d : E) (s : ℝ) :
    HasFDerivParamAt α g d s ↔ HasDerivAt g (Real.Gamma (α + 1) • d) s := by
  constructor
  · rintro ⟨g', hg', rfl⟩
    rwa [smul_smul, mul_inv_cancel₀ hΓ, one_smul]
  · intro h
    exact ⟨Real.Gamma (α + 1) • d, h, by rw [smul_smul, inv_mul_cancel₀ hΓ, one_smul]⟩

/-- Any `HasDerivAt` witness induces a `HasFDerivParamAt` witness scaled by
$\Gamma(\alpha + 1)^{-1}$. -/
theorem HasDerivAt.hasFDerivParamAt {g : ℝ → E} {g' : E} {s : ℝ}
    (h : HasDerivAt g g' s) (α : ℝ) :
    HasFDerivParamAt α g ((Real.Gamma (α + 1))⁻¹ • g') s :=
  ⟨g', h, rfl⟩

/-- Uniqueness of the staircase-parameterized $F^\alpha$-derivative at a point. -/
theorem HasFDerivParamAt.unique {α : ℝ} {g : ℝ → E} {d₁ d₂ : E} {s : ℝ}
    (h₁ : HasFDerivParamAt α g d₁ s) (h₂ : HasFDerivParamAt α g d₂ s) : d₁ = d₂ := by
  rcases h₁ with ⟨g₁', hg₁', rfl⟩
  rcases h₂ with ⟨g₂', hg₂', rfl⟩
  rw [hg₁'.unique hg₂']

/-- A constant function has staircase-parameterized $F^\alpha$-derivative $0$ at every point. -/
theorem hasFDerivParamAt_const (α : ℝ) (c : E) (s : ℝ) :
    HasFDerivParamAt α (fun _ ↦ c) 0 s :=
  ⟨0, hasDerivAt_const s c, by simp⟩

/-- A constant function cannot have a nonzero staircase-parameterized $F^\alpha$-derivative. -/
theorem not_hasFDerivParamAt_const_of_ne {c d : E} (hd : d ≠ 0) (α s : ℝ) :
    ¬ HasFDerivParamAt α (fun _ ↦ c) d s := by
  rintro ⟨g', hg', rfl⟩
  have h0 : g' = 0 := hg'.unique (hasDerivAt_const s c)
  exact hd (by simp [h0])

/-- Positive non-vacuity witness for `PaperLib.FractalCurveCalculus.HasFDerivParamAt` on
$\mathbb{R}$. -/
theorem exists_hasFDerivParamAt (α s : ℝ) :
    ∃ (g : ℝ → ℝ) (d : ℝ), HasFDerivParamAt α g d s :=
  ⟨fun _ ↦ 0, 0, hasFDerivParamAt_const α 0 s⟩

/-- Negative non-tautology witness for `PaperLib.FractalCurveCalculus.HasFDerivParamAt` on
$\mathbb{R}$. -/
theorem exists_not_hasFDerivParamAt (α s : ℝ) :
    ∃ (g : ℝ → ℝ) (d : ℝ), ¬ HasFDerivParamAt α g d s :=
  ⟨fun _ ↦ 0, 1, not_hasFDerivParamAt_const_of_ne one_ne_zero α s⟩

/-- The staircase-parameterized $F^\alpha$-derivative
$D_s^\alpha g(s) = \Gamma(\alpha + 1)^{-1} g'(s)$ of $g : \mathbb{R} \to E$ at $s \in \mathbb{R}$
(returning $0$ when $g$ is not differentiable at $s$, matching `deriv`). -/
noncomputable def fDerivParam (α : ℝ) (g : ℝ → E) (s : ℝ) : E :=
  (Real.Gamma (α + 1))⁻¹ • deriv g s

/-- Definitional unfolding of `PaperLib.FractalCurveCalculus.fDerivParam`. -/
lemma fDerivParam_def (α : ℝ) (g : ℝ → E) (s : ℝ) :
    fDerivParam α g s = (Real.Gamma (α + 1))⁻¹ • deriv g s := by
  rfl

/-- Any `HasFDerivParamAt` witness agrees with `PaperLib.FractalCurveCalculus.fDerivParam`. -/
theorem HasFDerivParamAt.fDerivParam_eq {α : ℝ} {g : ℝ → E} {d : E} {s : ℝ}
    (h : HasFDerivParamAt α g d s) : fDerivParam α g s = d := by
  rcases h with ⟨g', hg', rfl⟩
  rw [fDerivParam_def, hg'.deriv]

/-- The staircase-parameterized $F^\alpha$-derivative of a constant map vanishes everywhere. -/
@[simp]
theorem fDerivParam_const (α : ℝ) (c : E) (s : ℝ) :
    fDerivParam α (fun _ ↦ c) s = 0 := by
  simp [fDerivParam_def]

/-- Additivity of `PaperLib.FractalCurveCalculus.fDerivParam` at a point of differentiability. -/
theorem fDerivParam_add {f g : ℝ → E} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) (α : ℝ) :
    fDerivParam α (fun r ↦ f r + g r) s = fDerivParam α f s + fDerivParam α g s := by
  rw [fDerivParam_def, fDerivParam_def, fDerivParam_def, deriv_fun_add hf hg, smul_add]

/-- Subtractivity of `PaperLib.FractalCurveCalculus.fDerivParam` at a point of
differentiability. -/
theorem fDerivParam_sub {f g : ℝ → E} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) (α : ℝ) :
    fDerivParam α (fun r ↦ f r - g r) s = fDerivParam α f s - fDerivParam α g s := by
  rw [fDerivParam_def, fDerivParam_def, fDerivParam_def, deriv_fun_sub hf hg, smul_sub]

/-- Negation linearity of `PaperLib.FractalCurveCalculus.fDerivParam`. -/
@[simp]
theorem fDerivParam_neg (α : ℝ) (g : ℝ → E) (s : ℝ) :
    fDerivParam α (fun r ↦ -g r) s = -fDerivParam α g s := by
  rw [fDerivParam_def, fDerivParam_def, deriv.fun_neg, smul_neg]

/-- Constant scalar linearity of `PaperLib.FractalCurveCalculus.fDerivParam`. -/
theorem fDerivParam_smul {g : ℝ → E} {s : ℝ} (c : ℝ) (α : ℝ) :
    fDerivParam α (fun r ↦ c • g r) s = c • fDerivParam α g s := by
  rw [fDerivParam_def, fDerivParam_def, show (fun r ↦ c • g r) = c • g from rfl,
    deriv_const_smul_field, smul_comm]

/-- At $\alpha = 1$, $\Gamma(2) = 1$, so `PaperLib.FractalCurveCalculus.fDerivParam` reduces to the
ordinary derivative `deriv`. -/
@[simp]
theorem fDerivParam_one (g : ℝ → E) (s : ℝ) : fDerivParam 1 g s = deriv g s := by
  have hΓ : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  rw [fDerivParam_def, hΓ, inv_one, one_smul]

end ParamDeriv

/-! ### Elementary scalar $F^\alpha$-derivative rules -/

section ElementaryScalar

/-- Staircase-parameterized $F^\alpha$-derivative of the identity function on $\mathbb{R}$. -/
@[simp]
theorem fDerivParam_id (α s : ℝ) :
    fDerivParam α (fun r : ℝ ↦ r) s = (Real.Gamma (α + 1))⁻¹ := by
  rw [fDerivParam_def, deriv_id'', smul_eq_mul, mul_one]

/-- Staircase-parameterized $F^\alpha$-derivative of `Real.sin`. -/
theorem fDerivParam_sin (α s : ℝ) :
    fDerivParam α Real.sin s = (Real.Gamma (α + 1))⁻¹ * Real.cos s := by
  rw [fDerivParam_def, (Real.hasDerivAt_sin s).deriv, smul_eq_mul]

/-- Staircase-parameterized $F^\alpha$-derivative of `Real.cos`. -/
theorem fDerivParam_cos (α s : ℝ) :
    fDerivParam α Real.cos s = -(Real.Gamma (α + 1))⁻¹ * Real.sin s := by
  rw [fDerivParam_def, (Real.hasDerivAt_cos s).deriv, smul_eq_mul]
  ring

/-- Staircase-parameterized $F^\alpha$-derivative of `Real.exp`. -/
theorem fDerivParam_exp (α s : ℝ) :
    fDerivParam α Real.exp s = (Real.Gamma (α + 1))⁻¹ * Real.exp s := by
  rw [fDerivParam_def, (Real.hasDerivAt_exp s).deriv, smul_eq_mul]

/-- Staircase-parameterized $F^\alpha$-derivative of `Real.log` at nonzero $s \in \mathbb{R}$. -/
theorem fDerivParam_log {s : ℝ} (hs : s ≠ 0) (α : ℝ) :
    fDerivParam α Real.log s = (Real.Gamma (α + 1))⁻¹ * s⁻¹ := by
  rw [fDerivParam_def, (Real.hasDerivAt_log hs).deriv, smul_eq_mul]

/-- Staircase-parameterized $F^\alpha$-derivative of a natural-number power $r \mapsto r^n$. -/
theorem fDerivParam_pow (α s : ℝ) (n : ℕ) :
    fDerivParam α (fun r : ℝ ↦ r ^ n) s =
      (Real.Gamma (α + 1))⁻¹ * ((n : ℝ) * s ^ (n - 1)) := by
  rw [fDerivParam_def, (hasDerivAt_pow n s).deriv, smul_eq_mul]

/-- Staircase-parameterized $F^\alpha$-derivative of $r \mapsto r^3 / 3$. -/
theorem fDerivParam_cubic_div_three (α s : ℝ) :
    fDerivParam α (fun r : ℝ ↦ r ^ 3 / 3) s = (Real.Gamma (α + 1))⁻¹ * s ^ 2 := by
  have h : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3) (s ^ 2) s := by
    refine ((hasDerivAt_pow 3 s).div_const 3).congr_deriv ?_
    ring
  rw [fDerivParam_def, h.deriv, smul_eq_mul]

end ElementaryScalar

/-! ### Euclidean `PiLp 2` component differentiation -/

section EuclideanComponents

/-- A curve $f : \mathbb{R} \to \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$ has
derivative $f'$ at $s$ if and only if each coordinate $r \mapsto (f r)_i$ has derivative $f'_i$
at $s$. -/
theorem hasDerivAt_euclidean_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {s : ℝ} :
    HasDerivAt f f' s ↔ ∀ i : Fin d, HasDerivAt (fun r ↦ (f r).ofLp i) (f'.ofLp i) s := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by
    ext
    simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

/-- The $i$-th coordinate of `deriv f s` for a differentiable Euclidean-valued curve $f$ equals
the derivative of its $i$-th coordinate function. -/
theorem deriv_euclidean_apply {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (i : Fin d) :
    (deriv f s).ofLp i = deriv (fun r ↦ (f r).ofLp i) s :=
  ((hasDerivAt_euclidean_iff.mp hf.hasDerivAt) i).deriv.symm

/-- The $i$-th coordinate of `fDerivParam α f s` for a differentiable Euclidean-valued curve $f$
equals the staircase-parameterized $F^\alpha$-derivative of its $i$-th coordinate function. -/
theorem fDerivParam_euclidean_apply {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (α : ℝ) (i : Fin d) :
    (fDerivParam α f s).ofLp i = fDerivParam α (fun r ↦ (f r).ofLp i) s := by
  rw [fDerivParam_def, fDerivParam_def, WithLp.ofLp_smul, Pi.smul_apply,
    deriv_euclidean_apply hf i]

end EuclideanComponents

/-! ### Normalized arc-length differentiation and 3D cross-product Leibniz rules -/

section ArcDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normalized arc-length derivative $\dot{f}_g(s) = \|g'(s)\|^{-1} f'(s)$ of a map
$f : \mathbb{R} \to F$ with respect to a reference curve $g : \mathbb{R} \to E$ at
$s \in \mathbb{R}$ (returning $0$ when $g'(s) = 0$ or $f$ is not differentiable at $s$). -/
noncomputable def fDerivArc (g : ℝ → E) (f : ℝ → F) (s : ℝ) : F :=
  ‖deriv g s‖⁻¹ • deriv f s

/-- Definitional unfolding of `PaperLib.FractalCurveCalculus.fDerivArc`. -/
lemma fDerivArc_def (g : ℝ → E) (f : ℝ → F) (s : ℝ) :
    fDerivArc g f s = ‖deriv g s‖⁻¹ • deriv f s := by
  rfl

/-- The normalized arc-length derivative of a constant map vanishes everywhere. -/
@[simp]
theorem fDerivArc_const (g : ℝ → E) (c : F) (s : ℝ) :
    fDerivArc g (fun _ ↦ c) s = 0 := by
  simp [fDerivArc_def]

/-- Additivity of `PaperLib.FractalCurveCalculus.fDerivArc` at a point of differentiability. -/
theorem fDerivArc_add (g : ℝ → E) {f₁ f₂ : ℝ → F} {s : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ s) (hf₂ : DifferentiableAt ℝ f₂ s) :
    fDerivArc g (fun r ↦ f₁ r + f₂ r) s = fDerivArc g f₁ s + fDerivArc g f₂ s := by
  rw [fDerivArc_def, fDerivArc_def, fDerivArc_def, deriv_fun_add hf₁ hf₂, smul_add]

/-- Subtractivity of `PaperLib.FractalCurveCalculus.fDerivArc` at a point of differentiability. -/
theorem fDerivArc_sub (g : ℝ → E) {f₁ f₂ : ℝ → F} {s : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ s) (hf₂ : DifferentiableAt ℝ f₂ s) :
    fDerivArc g (fun r ↦ f₁ r - f₂ r) s = fDerivArc g f₁ s - fDerivArc g f₂ s := by
  rw [fDerivArc_def, fDerivArc_def, fDerivArc_def, deriv_fun_sub hf₁ hf₂, smul_sub]

/-- Negation linearity of `PaperLib.FractalCurveCalculus.fDerivArc`. -/
@[simp]
theorem fDerivArc_neg (g : ℝ → E) (f : ℝ → F) (s : ℝ) :
    fDerivArc g (fun r ↦ -f r) s = -fDerivArc g f s := by
  rw [fDerivArc_def, fDerivArc_def, deriv.fun_neg, smul_neg]

/-- Constant scalar linearity of `PaperLib.FractalCurveCalculus.fDerivArc`. -/
theorem fDerivArc_smul (g : ℝ → E) (c : ℝ) (f : ℝ → F) (s : ℝ) :
    fDerivArc g (fun r ↦ c • f r) s = c • fDerivArc g f s := by
  rw [fDerivArc_def, fDerivArc_def, show (fun r ↦ c • f r) = c • f from rfl,
    deriv_const_smul_field, smul_comm]

/-- **Gamma-cancellation identity**: for every $\alpha > 0$, the Euler Gamma factor
$\Gamma(\alpha + 1)^{-1}$ cancels between the numerator and denominator of the normalized
$F^\alpha$-derivative, yielding
`fDerivArc g f s = ‖fDerivParam α g s‖⁻¹ • fDerivParam α f s`. -/
theorem fDerivArc_eq_inv_norm_fDerivParam_smul_fDerivParam {α : ℝ} (hα : 0 < α)
    (g : ℝ → E) (f : ℝ → F) (s : ℝ) :
    fDerivArc g f s = ‖fDerivParam α g s‖⁻¹ • fDerivParam α f s := by
  have hΓpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓne : Real.Gamma (α + 1) ≠ 0 := hΓpos.ne'
  rw [fDerivArc_def, fDerivParam_def, fDerivParam_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hΓpos), _root_.mul_inv_rev, inv_inv, smul_smul]
  congr 1
  field_simp [hΓne]

/-- **3D cross-product Leibniz rule** for `PaperLib.FractalCurveCalculus.fDerivParam` using
`InnerProductGeometry.cross3`. -/
theorem fDerivParam_cross3 {u v : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) (α : ℝ) :
    fDerivParam α (fun r ↦ InnerProductGeometry.cross3 (u r) (v r)) s =
      InnerProductGeometry.cross3 (fDerivParam α u s) (v s) +
        InnerProductGeometry.cross3 (u s) (fDerivParam α v s) := by
  rw [fDerivParam_def, fDerivParam_def, fDerivParam_def, InnerProductGeometry.deriv_cross3 hu hv,
    smul_add, InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right]

/-- **3D cross-product Leibniz rule** for `PaperLib.FractalCurveCalculus.fDerivArc` using
`InnerProductGeometry.cross3`. -/
theorem fDerivArc_cross3 (g : ℝ → E) {u v : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    fDerivArc g (fun r ↦ InnerProductGeometry.cross3 (u r) (v r)) s =
      InnerProductGeometry.cross3 (fDerivArc g u s) (v s) +
        InnerProductGeometry.cross3 (u s) (fDerivArc g v s) := by
  rw [fDerivArc_def, fDerivArc_def, fDerivArc_def, InnerProductGeometry.deriv_cross3 hu hv,
    smul_add, InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right]

end ArcDeriv

/-! ### Canonical bridges to `InnerProductGeometry` Frenet–Serret apparatus -/

section FrenetSerretBridges

section InnerProductSpaceBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The self-normalized arc-length derivative `fDerivArc g g s` coincides identically with
`InnerProductGeometry.curveTangent g s`. -/
theorem fDerivArc_self_eq_curveTangent (g : ℝ → E) (s : ℝ) :
    fDerivArc g g s = InnerProductGeometry.curveTangent g s := by
  rw [fDerivArc_def, InnerProductGeometry.curveTangent_def]

/-- **First Frenet equation in normal-acceleration form** for `fDerivArc`: for a curve
$g : \mathbb{R} \to E$ that is $C^2$ at $s$ with $g'(s) \neq 0$,
`fDerivArc g (curveTangent g) s = (‖deriv g s‖ ^ 2)⁻¹ • curveNormalAccel g s`. -/
theorem fDerivArc_curveTangent_eq_curveNormalAccel {g : ℝ → E} {s : ℝ}
    (hg : ContDiffAt ℝ 2 g s) (hreg : deriv g s ≠ 0) :
    fDerivArc g (InnerProductGeometry.curveTangent g) s =
      (‖deriv g s‖ ^ 2)⁻¹ • InnerProductGeometry.curveNormalAccel g s := by
  rw [fDerivArc_def, InnerProductGeometry.deriv_curveTangent_eq_curveNormalAccel hg hreg,
    smul_smul, ← mul_inv, ← sq]

/-- The norm of the arc-length derivative of the unit tangent equals
`InnerProductGeometry.frenetCurvature g s` at any $C^2$ regular point. -/
theorem norm_fDerivArc_curveTangent_eq_frenetCurvature {g : ℝ → E} {s : ℝ}
    (hg : ContDiffAt ℝ 2 g s) (hreg : deriv g s ≠ 0) :
    ‖fDerivArc g (InnerProductGeometry.curveTangent g) s‖ =
      InnerProductGeometry.frenetCurvature g s := by
  rw [fDerivArc_curveTangent_eq_curveNormalAccel hg hreg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), InnerProductGeometry.frenetCurvature_def]

/-- **First Frenet equation** for `fDerivArc`: for a curve $g : \mathbb{R} \to E$ that is $C^2$
at $s$ with $g'(s) \neq 0$,
`fDerivArc g (curveTangent g) s = frenetCurvature g s • principalNormal g s`. -/
theorem fDerivArc_curveTangent_eq_smul_principalNormal {g : ℝ → E} {s : ℝ}
    (hg : ContDiffAt ℝ 2 g s) (hreg : deriv g s ≠ 0) :
    fDerivArc g (InnerProductGeometry.curveTangent g) s =
      InnerProductGeometry.frenetCurvature g s • InnerProductGeometry.principalNormal g s := by
  rw [fDerivArc_def, InnerProductGeometry.deriv_curveTangent hg hreg, smul_smul,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hreg)]

end InnerProductSpaceBridges

section SpaceCurveBridges

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The negated inner product of the arc-length derivative of the binormal with the principal normal
equals `InnerProductGeometry.frenetTorsion g s`. -/
theorem neg_inner_fDerivArc_curveBinormal_principalNormal_eq_frenetTorsion
    (g : ℝ → ℝ³) (s : ℝ) :
    -⟪fDerivArc g (InnerProductGeometry.curveBinormal g) s,
        InnerProductGeometry.principalNormal g s⟫ =
      InnerProductGeometry.frenetTorsion g s := by
  rw [fDerivArc_def, real_inner_smul_left, InnerProductGeometry.frenetTorsion_def]
  ring

/-- **Third Frenet–Serret equation** for `fDerivArc`: at a point where $g : \mathbb{R} \to
\mathbb{R}^3$ is $C^3$, $g'(s) \neq 0$, and $(g''(s))^\perp \neq 0$,
`fDerivArc g (curveBinormal g) s = -(frenetTorsion g s) • principalNormal g s`. -/
theorem fDerivArc_curveBinormal_eq_neg_smul_principalNormal {g : ℝ → ℝ³} {s : ℝ}
    (hg : ContDiffAt ℝ 3 g s) (hreg : deriv g s ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel g s ≠ 0) :
    fDerivArc g (InnerProductGeometry.curveBinormal g) s =
      -(InnerProductGeometry.frenetTorsion g s) • InnerProductGeometry.principalNormal g s := by
  rw [fDerivArc_def, InnerProductGeometry.deriv_curveBinormal hg hreg hacc, neg_smul, smul_neg,
    smul_smul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hreg), neg_smul]

/-- **Second Frenet–Serret equation** for `fDerivArc`: at a point where $g : \mathbb{R} \to
\mathbb{R}^3$ is $C^3$, $g'(s) \neq 0$, and $(g''(s))^\perp \neq 0$,
`fDerivArc g (principalNormal g) s = -(frenetCurvature g s) • curveTangent g s +
frenetTorsion g s • curveBinormal g s`. -/
theorem fDerivArc_principalNormal_eq {g : ℝ → ℝ³} {s : ℝ}
    (hg : ContDiffAt ℝ 3 g s) (hreg : deriv g s ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel g s ≠ 0) :
    fDerivArc g (InnerProductGeometry.principalNormal g) s =
      -(InnerProductGeometry.frenetCurvature g s) • InnerProductGeometry.curveTangent g s +
        InnerProductGeometry.frenetTorsion g s • InnerProductGeometry.curveBinormal g s := by
  rw [fDerivArc_def, InnerProductGeometry.deriv_principalNormal hg hreg hacc, smul_add, neg_smul,
    smul_neg, smul_smul, smul_smul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hreg),
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hreg), neg_smul]

/-- **Intrinsic matrix Frenet–Serret system** for `fDerivArc`: at a point where
$g : \mathbb{R} \to \mathbb{R}^3$ is $C^3$, $g'(s) \neq 0$, and $(g''(s))^\perp \neq 0$, the
normalized arc-length derivatives of $(T_g, N_g, B_g)$ are given directly by the action of
`InnerProductGeometry.frenetMatrix3 (frenetCurvature g s) (frenetTorsion g s)`. -/
theorem fDerivArc_frenet_matrix_form {g : ℝ → ℝ³} {s : ℝ}
    (hg : ContDiffAt ℝ 3 g s) (hreg : deriv g s ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel g s ≠ 0) (i : Fin 3) :
    ![fDerivArc g (InnerProductGeometry.curveTangent g) s,
      fDerivArc g (InnerProductGeometry.principalNormal g) s,
      fDerivArc g (InnerProductGeometry.curveBinormal g) s] i =
      ∑ j : Fin 3,
        InnerProductGeometry.frenetMatrix3
          (InnerProductGeometry.frenetCurvature g s)
          (InnerProductGeometry.frenetTorsion g s) i j •
          ![InnerProductGeometry.curveTangent g s,
            InnerProductGeometry.principalNormal g s,
            InnerProductGeometry.curveBinormal g s] j := by
  fin_cases i
  · simpa [InnerProductGeometry.frenetMatrix3_action_zero] using
      fDerivArc_curveTangent_eq_smul_principalNormal (hg.of_le (by norm_num)) hreg
  · simpa [InnerProductGeometry.frenetMatrix3_action_one, neg_smul] using
      fDerivArc_principalNormal_eq hg hreg hacc
  · simpa [InnerProductGeometry.frenetMatrix3_action_two, neg_smul] using
      fDerivArc_curveBinormal_eq_neg_smul_principalNormal hg hreg hacc

end SpaceCurveBridges

end FrenetSerretBridges

end PaperLib.FractalCurveCalculus
