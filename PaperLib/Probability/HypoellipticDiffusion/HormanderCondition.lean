module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Vector-Field Derivations, Iterated Lie Brackets, and Hörmander's Condition

This module develops directional derivations along vector fields, vector-field Dirichlet
dissipation functionals, iterated Lie-bracket hierarchies, Hörmander's parabolic
bracket-generating condition, second-order Stratonovich diffusion operators, infinitesimally
invariant probability measures, and Kolmogorov's step-$1$ non-elliptic hypoelliptic diffusion on
$\mathrm{Fin}\,2 \to \mathbb{R}$.

## Main declarations

- `ProbabilityTheory.vecFieldAct`, `ProbabilityTheory.dirichletDissipation`: directional
  derivation $(V F)(x) = \partial_{V(x)} F(x)$ along a vector field $V : E \to E$ and vector-field
  Fisher / Dirichlet dissipation $\int \frac{(V f)^2}{f} \, d\nu$.
- `ProbabilityTheory.vecFieldAct_lieBracket`: commutator identity
  $([V, W] F)(x) = V(W F)(x) - W(V F)(x)$ for $C^1$ vector fields on $C^2$ observables.
- `ProbabilityTheory.iteratedBracketSet`, `ProbabilityTheory.iteratedBracketSpanAt`,
  `ProbabilityTheory.SatisfiesHormanderCondition`: parabolic iterated Lie-bracket hierarchy,
  pointwise tangent span, and Hörmander's bracket-generating condition.
- `ProbabilityTheory.stratonovichDiffusionOp`, `ProbabilityTheory.IsHormanderDiffusion`,
  `ProbabilityTheory.IsInfinitesimallyInvariantProbMeasure`: second-order Stratonovich diffusion
  generator, smooth bracket-generating mixin class, and infinitesimally invariant probability
  measures against $C_c^\infty(E)$ test functions.
- `ProbabilityTheory.kolmogorovDrift`, `ProbabilityTheory.kolmogorovDiffusion`,
  `ProbabilityTheory.isHormanderDiffusion_kolmogorov`: Kolmogorov's step-$1$ non-elliptic
  hypoelliptic diffusion on $\mathrm{Fin}\,2 \to \mathbb{R}$.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ProbabilityTheory

section ModuleVectorFields

/-- Directional derivation $(V F)(x) = \partial_{V(x)} F(x)$ of a scalar observable
$F : E \to \mathbb{R}$ along a vector field $V : E \to E$, defined as the line derivative
`lineDeriv ℝ F x (V x)` (agreeing with $D F(x)(V(x))$ when $F$ is Fréchet differentiable at $x$). -/
noncomputable def vecFieldAct {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : E → E) (F : E → ℝ) (x : E) : ℝ :=
  lineDeriv ℝ F x (V x)

/-- Pointwise evaluation of `ProbabilityTheory.vecFieldAct` as a line derivative along `V x`. -/
@[grind =]
lemma vecFieldAct_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : E → E) (F : E → ℝ) (x : E) :
    vecFieldAct V F x = lineDeriv ℝ F x (V x) := rfl

/-- Function-level definitional equation for `ProbabilityTheory.vecFieldAct`. -/
lemma vecFieldAct_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : E → E) (F : E → ℝ) :
    vecFieldAct V F = fun x ↦ lineDeriv ℝ F x (V x) := rfl

/-- Every constant scalar observable is annihilated by `ProbabilityTheory.vecFieldAct`. -/
@[simp]
lemma vecFieldAct_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : E → E) (c : ℝ) (x : E) :
    vecFieldAct V (fun _ ↦ c) x = 0 := by
  simp [vecFieldAct_apply, lineDeriv]

/-- The zero observable is annihilated by `ProbabilityTheory.vecFieldAct`. -/
@[simp, grind =]
lemma vecFieldAct_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : E → E) (x : E) :
    vecFieldAct V 0 x = 0 := by
  simp [vecFieldAct_apply, lineDeriv]

/-- Scalar homogeneity $(V (c F))(x) = c (V F)(x)$ of `ProbabilityTheory.vecFieldAct`. -/
theorem vecFieldAct_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : E → E) (c : ℝ) (F : E → ℝ) (x : E) :
    vecFieldAct V (fun y ↦ c * F y) x = c * vecFieldAct V F x :=
  deriv_const_mul_field c

/-- Additivity $(V (F + G))(x) = (V F)(x) + (V G)(x)$ of `ProbabilityTheory.vecFieldAct` when $F$
and $G$ are line differentiable at $x$ along $V(x)$. -/
theorem vecFieldAct_add_of_lineDifferentiableAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F G : E → ℝ} {x : E} (V : E → E) (hF : LineDifferentiableAt ℝ F x (V x))
    (hG : LineDifferentiableAt ℝ G x (V x)) :
    vecFieldAct V (fun y ↦ F y + G y) x = vecFieldAct V F x + vecFieldAct V G x :=
  deriv_fun_add hF hG

/-- Linearity $(V (F - G))(x) = (V F)(x) - (V G)(x)$ of `ProbabilityTheory.vecFieldAct` under
pointwise subtraction when $F$ and $G$ are line differentiable at $x$ along $V(x)$. -/
theorem vecFieldAct_sub_of_lineDifferentiableAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F G : E → ℝ} {x : E} (V : E → E) (hF : LineDifferentiableAt ℝ F x (V x))
    (hG : LineDifferentiableAt ℝ G x (V x)) :
    vecFieldAct V (fun y ↦ F y - G y) x = vecFieldAct V F x - vecFieldAct V G x :=
  deriv_fun_sub hF hG

/-- Leibniz product rule $(V (F G))(x) = (V F)(x) G(x) + F(x) (V G)(x)$ for
`ProbabilityTheory.vecFieldAct` when $F$ and $G$ are line differentiable at $x$ along $V(x)$. -/
theorem vecFieldAct_mul_of_lineDifferentiableAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F G : E → ℝ} {x : E} (V : E → E) (hF : LineDifferentiableAt ℝ F x (V x))
    (hG : LineDifferentiableAt ℝ G x (V x)) :
    vecFieldAct V (fun y ↦ F y * G y) x =
      vecFieldAct V F x * G x + F x * vecFieldAct V G x := by
  simpa only [vecFieldAct_apply, lineDeriv, zero_smul, add_zero] using deriv_fun_mul hF hG

/-- Vector-field Fisher / Dirichlet dissipation functional
$\mathcal{D}_{V, \nu}(f) = \int \frac{(V f)^2}{f} \, d\nu$ along a vector field $V : E \to E$. -/
noncomputable def dirichletDissipation {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (V : E → E) (ν : Measure E) (f : E → ℝ) : ℝ :=
  ∫ x, (vecFieldAct V f x) ^ 2 / f x ∂ν

/-- Evaluation of `ProbabilityTheory.dirichletDissipation` at a density `f`. -/
@[grind =]
lemma dirichletDissipation_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (V : E → E) (ν : Measure E) (f : E → ℝ) :
    dirichletDissipation V ν f = ∫ x, (vecFieldAct V f x) ^ 2 / f x ∂ν := rfl

/-- Function-level definitional equation for `ProbabilityTheory.dirichletDissipation`. -/
lemma dirichletDissipation_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (V : E → E) (ν : Measure E) :
    dirichletDissipation V ν = fun f ↦ ∫ x, (vecFieldAct V f x) ^ 2 / f x ∂ν := rfl

/-- Every constant density has vanishing vector-field Dirichlet dissipation. -/
@[simp]
lemma dirichletDissipation_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (V : E → E) (ν : Measure E) (c : ℝ) :
    dirichletDissipation V ν (fun _ ↦ c) = 0 := by
  simp [dirichletDissipation_apply]

/-- The identically zero density has vanishing vector-field Dirichlet dissipation. -/
@[simp, grind =]
lemma dirichletDissipation_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (V : E → E) (ν : Measure E) :
    dirichletDissipation V ν 0 = 0 := by
  simp [dirichletDissipation_apply]

/-- Nonnegativity $0 \le \mathcal{D}_{V, \nu}(f)$ of `ProbabilityTheory.dirichletDissipation` for
pointwise nonnegative densities $f \ge 0$. -/
theorem dirichletDissipation_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (V : E → E) (ν : Measure E) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ dirichletDissipation V ν f :=
  integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hf x)

/-- Second-order Stratonovich diffusion generator
$(L F)(x) = (V_0 F)(x) + \frac{1}{2} \sum_{k \in \kappa} (V_k (V_k F))(x)$ associated with a drift
vector field $V_0 : E \to E$ and diffusion vector fields $(V_k)_{k \in \kappa}$ on $E$. -/
noncomputable def stratonovichDiffusionOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ : Type*} [Fintype κ] (V₀ : E → E) (V : κ → E → E) (F : E → ℝ) (x : E) : ℝ :=
  vecFieldAct V₀ F x + (1 / 2 : ℝ) * ∑ k : κ, vecFieldAct (V k) (vecFieldAct (V k) F) x

/-- Pointwise evaluation of `ProbabilityTheory.stratonovichDiffusionOp`. -/
@[simp, grind =]
lemma stratonovichDiffusionOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ : Type*} [Fintype κ] (V₀ : E → E) (V : κ → E → E) (F : E → ℝ) (x : E) :
    stratonovichDiffusionOp V₀ V F x =
      vecFieldAct V₀ F x + (1 / 2 : ℝ) * ∑ k : κ, vecFieldAct (V k) (vecFieldAct (V k) F) x := rfl

/-- Function-level definitional equation for `ProbabilityTheory.stratonovichDiffusionOp`. -/
lemma stratonovichDiffusionOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ : Type*} [Fintype κ] (V₀ : E → E) (V : κ → E → E) :
    stratonovichDiffusionOp V₀ V = fun F x ↦
      vecFieldAct V₀ F x + (1 / 2 : ℝ) * ∑ k : κ, vecFieldAct (V k) (vecFieldAct (V k) F) x := rfl

end ModuleVectorFields

section NormedVectorFields

/-- Expresses `ProbabilityTheory.vecFieldAct` via the Fréchet derivative `fderiv` at a
differentiable point $x \in E$. -/
lemma vecFieldAct_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E} (V : E → E) (hF : DifferentiableAt ℝ F x) :
    vecFieldAct V F x = fderiv ℝ F x (V x) :=
  hF.lineDeriv_eq_fderiv

/-- Additivity $((V + W) F)(x) = (V F)(x) + (W F)(x)$ of `ProbabilityTheory.vecFieldAct` in the
vector-field argument at a point where $F$ is Fréchet differentiable. -/
theorem vecFieldAct_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E} (V W : E → E) (hF : DifferentiableAt ℝ F x) :
    vecFieldAct (V + W) F x = vecFieldAct V F x + vecFieldAct W F x := by
  rw [vecFieldAct_eq_fderiv (V + W) hF, vecFieldAct_eq_fderiv V hF, vecFieldAct_eq_fderiv W hF,
    Pi.add_apply, map_add]

/-- Scalar homogeneity $((\alpha \bullet V) F)(x) = \alpha (V F)(x)$ of
`ProbabilityTheory.vecFieldAct` in the vector-field argument at a point where $F$ is Fréchet
differentiable. -/
theorem vecFieldAct_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E} (α : ℝ) (V : E → E) (hF : DifferentiableAt ℝ F x) :
    vecFieldAct (α • V) F x = α * vecFieldAct V F x := by
  rw [vecFieldAct_eq_fderiv (α • V) hF, vecFieldAct_eq_fderiv V hF, Pi.smul_apply, map_smul,
    smul_eq_mul]

/-- Additivity $(V (F + G))(x) = (V F)(x) + (V G)(x)$ of `ProbabilityTheory.vecFieldAct` at a
point where $F$ and $G$ are Fréchet differentiable. -/
theorem vecFieldAct_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} {x : E} (V : E → E) (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    vecFieldAct V (fun y ↦ F y + G y) x = vecFieldAct V F x + vecFieldAct V G x :=
  vecFieldAct_add_of_lineDifferentiableAt V hF.lineDifferentiableAt hG.lineDifferentiableAt

/-- Linearity $(V (F - G))(x) = (V F)(x) - (V G)(x)$ of `ProbabilityTheory.vecFieldAct` under
pointwise subtraction at a point where $F$ and $G$ are Fréchet differentiable. -/
theorem vecFieldAct_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} {x : E} (V : E → E) (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    vecFieldAct V (fun y ↦ F y - G y) x = vecFieldAct V F x - vecFieldAct V G x :=
  vecFieldAct_sub_of_lineDifferentiableAt V hF.lineDifferentiableAt hG.lineDifferentiableAt

/-- Leibniz product rule $(V (F G))(x) = (V F)(x) G(x) + F(x) (V G)(x)$ for
`ProbabilityTheory.vecFieldAct` at a point where $F$ and $G$ are Fréchet differentiable. -/
theorem vecFieldAct_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} {x : E} (V : E → E) (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    vecFieldAct V (fun y ↦ F y * G y) x =
      vecFieldAct V F x * G x + F x * vecFieldAct V G x :=
  vecFieldAct_mul_of_lineDifferentiableAt V hF.lineDifferentiableAt hG.lineDifferentiableAt

/-- Smoothness $V F \in C^\infty(E, \mathbb{R})$ of `ProbabilityTheory.vecFieldAct` for smooth
$V \in C^\infty(E, E)$ and $F \in C^\infty(E, \mathbb{R})$. -/
theorem contDiff_vecFieldAct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {F : E → ℝ} (hV : ContDiff ℝ ∞ V) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (vecFieldAct V F) := by
  have heq : vecFieldAct V F = fun x ↦ fderiv ℝ F x (V x) :=
    funext fun x ↦ vecFieldAct_eq_fderiv V ((hF.differentiable (by simp)) x)
  rw [heq]
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply hV

/-- Commutator identity $([V, W] F)(x) = V(W F)(x) - W(V F)(x)$ for $C^1$ vector fields $V, W$
acting on a $C^2$ scalar observable $F$. -/
theorem vecFieldAct_lieBracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V W : E → E} {F : E → ℝ} (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (hF : ContDiff ℝ 2 F) (x : E) :
    vecFieldAct (VectorField.lieBracket ℝ V W) F x =
      vecFieldAct V (vecFieldAct W F) x - vecFieldAct W (vecFieldAct V F) x := by
  have hdF : Differentiable ℝ F := hF.differentiable two_ne_zero
  have hdV : Differentiable ℝ V := hV.differentiable one_ne_zero
  have hdW : Differentiable ℝ W := hW.differentiable one_ne_zero
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hFW_eq : vecFieldAct W F = fun y ↦ fderiv ℝ F y (W y) :=
    funext fun y ↦ vecFieldAct_eq_fderiv W (hdF y)
  have hFV_eq : vecFieldAct V F = fun y ↦ fderiv ℝ F y (V y) :=
    funext fun y ↦ vecFieldAct_eq_fderiv V (hdF y)
  rw [vecFieldAct_eq_fderiv _ (hdF x), hFW_eq, hFV_eq,
    vecFieldAct_eq_fderiv _ ((hdfF x).clm_apply (hdW x)),
    vecFieldAct_eq_fderiv _ ((hdfF x).clm_apply (hdV x)),
    fderiv_clm_apply (hdfF x) (hdW x), fderiv_clm_apply (hdfF x) (hdV x),
    VectorField.lieBracket_eq]
  simp only [map_sub, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  have hsym := ((hF.contDiffAt (x := x)).isSymmSndFDerivAt (n := 2) (by simp)).eq (V x) (W x)
  linarith

/-- Inductively generated family of iterated Lie brackets up to depth $r \in \mathbb{N}$ of a
drift vector field $V_0$ and diffusion vector fields $(V_k)_{k \in \kappa}$ on $E$: depth $0$
consists of the diffusion fields $\{V_k : k \in \kappa\}$, while depth $r + 1$ adjoins all Lie
brackets $[V_k, Y]$ and $[V_0, Y]$ for $Y$ of depth $\le r$. -/
noncomputable def iteratedBracketSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) : ℕ → Set (E → E)
  | 0 => range V
  | r + 1 => iteratedBracketSet V₀ V r ∪
      {W : E → E | ∃ Y ∈ iteratedBracketSet V₀ V r,
        (∃ k : κ, W = VectorField.lieBracket ℝ (V k) Y) ∨ W = VectorField.lieBracket ℝ V₀ Y}

/-- At depth $0$, `ProbabilityTheory.iteratedBracketSet` consists of the range of the diffusion
vector fields. -/
@[simp, grind =]
lemma iteratedBracketSet_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) :
    iteratedBracketSet V₀ V 0 = range V := rfl

/-- Recursive step equation for `ProbabilityTheory.iteratedBracketSet` at depth $r + 1$. -/
@[simp, grind =]
lemma iteratedBracketSet_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) (r : ℕ) :
    iteratedBracketSet V₀ V (r + 1) = iteratedBracketSet V₀ V r ∪
      {W : E → E | ∃ Y ∈ iteratedBracketSet V₀ V r,
        (∃ k : κ, W = VectorField.lieBracket ℝ (V k) Y) ∨
          W = VectorField.lieBracket ℝ V₀ Y} := rfl

/-- Recursor-form definitional equation for `ProbabilityTheory.iteratedBracketSet`. -/
lemma iteratedBracketSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) (r : ℕ) :
    iteratedBracketSet V₀ V r =
      Nat.rec (range V) (fun _ s ↦ s ∪ {W : E → E | ∃ Y ∈ s,
        (∃ k : κ, W = VectorField.lieBracket ℝ (V k) Y) ∨
          W = VectorField.lieBracket ℝ V₀ Y}) r := by
  induction r with
  | zero => rfl
  | succ n ih => simp [iteratedBracketSet_succ, ← ih]

/-- Monotonicity of `ProbabilityTheory.iteratedBracketSet` with respect to bracket depth
$r \le s$. -/
theorem iteratedBracketSet_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) {r s : ℕ} (hrs : r ≤ s) :
    iteratedBracketSet V₀ V r ⊆ iteratedBracketSet V₀ V s := by
  induction s, hrs using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih => exact ih.trans subset_union_left

/-- Pointwise linear span in $E$ at $x \in E$ of all iterated Lie brackets up to depth
$r \in \mathbb{N}$ of $V_0$ and $(V_k)_{k \in \kappa}$. -/
noncomputable def iteratedBracketSpanAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) (r : ℕ) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ ((fun W : E → E ↦ W x) '' iteratedBracketSet V₀ V r)

/-- Pointwise evaluation of `ProbabilityTheory.iteratedBracketSpanAt` at $x \in E$. -/
@[simp, grind =]
lemma iteratedBracketSpanAt_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) (r : ℕ) (x : E) :
    iteratedBracketSpanAt V₀ V r x =
      Submodule.span ℝ ((fun W : E → E ↦ W x) '' iteratedBracketSet V₀ V r) := rfl

/-- Function-level definitional equation for `ProbabilityTheory.iteratedBracketSpanAt`. -/
lemma iteratedBracketSpanAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) (r : ℕ) :
    iteratedBracketSpanAt V₀ V r =
      fun x ↦ Submodule.span ℝ ((fun W : E → E ↦ W x) '' iteratedBracketSet V₀ V r) := rfl

/-- Monotonicity of `ProbabilityTheory.iteratedBracketSpanAt` with respect to bracket depth
$r \le s$. -/
theorem iteratedBracketSpanAt_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) {r s : ℕ} (hrs : r ≤ s) (x : E) :
    iteratedBracketSpanAt V₀ V r x ≤ iteratedBracketSpanAt V₀ V s x :=
  Submodule.span_mono (image_mono (iteratedBracketSet_mono V₀ V hrs))

/-- Parabolic Hörmander bracket-generating condition on $E$: at every point $x \in E$ there exists
a finite bracket depth $r \in \mathbb{N}$ whose iterated Lie brackets of $V_0$ and
$(V_k)_{k \in \kappa}$ span the entire space $E$. -/
def SatisfiesHormanderCondition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) : Prop :=
  ∀ x : E, ∃ r : ℕ, iteratedBracketSpanAt V₀ V r x = ⊤

/-- Definitional characterization of `ProbabilityTheory.SatisfiesHormanderCondition`. -/
@[simp, grind =]
lemma satisfiesHormanderCondition_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) :
    SatisfiesHormanderCondition V₀ V ↔
      ∀ x : E, ∃ r : ℕ, iteratedBracketSpanAt V₀ V r x = ⊤ := Iff.rfl

/-- Elliptic special case: if the diffusion vector fields $(V_k(x))_{k \in \kappa}$ already span
$E$ at every point $x \in E$, then `SatisfiesHormanderCondition V₀ V` holds at bracket depth
$r = 0$. -/
theorem satisfiesHormanderCondition_of_step_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : Type*} (V₀ : E → E) (V : κ → E → E)
    (hspan : ∀ x : E, Submodule.span ℝ (range fun k : κ ↦ V k x) = ⊤) :
    SatisfiesHormanderCondition V₀ V := fun x ↦
  ⟨0, by rw [iteratedBracketSpanAt_apply, iteratedBracketSet_zero, ← range_comp]; exact hspan x⟩

private lemma iteratedBracketSet_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) :
    ∀ r : ℕ, ∀ W ∈ iteratedBracketSet V₀ (fun _ : κ ↦ (0 : E → E)) r, W = 0
  | 0, _, ⟨_, rfl⟩ => rfl
  | r + 1, W, Or.inl hW => iteratedBracketSet_zero_eq V₀ r W hW
  | r + 1, _, Or.inr ⟨Y, hY, Or.inl ⟨_, rfl⟩⟩ => by
    rw [iteratedBracketSet_zero_eq V₀ r Y hY]; ext x; simp [VectorField.lieBracket]
  | r + 1, _, Or.inr ⟨Y, hY, Or.inr rfl⟩ => by
    rw [iteratedBracketSet_zero_eq V₀ r Y hY]; ext x; simp [VectorField.lieBracket]

/-- When all diffusion vector fields vanish identically, the pointwise bracket span
`iteratedBracketSpanAt V₀ 0 r x` equals `⊥` at every depth $r \in \mathbb{N}$ and point
$x \in E$. -/
theorem iteratedBracketSpanAt_zero_eq_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (r : ℕ) (x : E) :
    iteratedBracketSpanAt V₀ (fun _ : κ ↦ (0 : E → E)) r x = ⊥ := by
  rw [eq_bot_iff, iteratedBracketSpanAt_apply, Submodule.span_le]
  rintro _ ⟨W, hW, rfl⟩
  rw [iteratedBracketSet_zero_eq V₀ r W hW]
  exact Submodule.zero_mem ⊥

/-- Obstruction when all diffusion vector fields vanish identically on a nontrivial space $E$:
`SatisfiesHormanderCondition V₀ 0` fails regardless of the drift $V_0$. -/
theorem not_satisfiesHormanderCondition_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (κ : Type*) (V₀ : E → E) :
    ¬ SatisfiesHormanderCondition V₀ (fun _ : κ ↦ (0 : E → E)) := by
  intro h
  obtain ⟨r, hr⟩ := h 0
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hmem : v ∈ (⊥ : Submodule ℝ E) := by
    rw [← iteratedBracketSpanAt_zero_eq_bot (κ := κ) V₀ r 0, hr]; trivial
  exact hv ((Submodule.mem_bot ℝ).mp hmem)

/-- Mixin class asserting that a Stratonovich drift vector field $V_0 : E \to E$ and diffusion
vector fields $(V_k)_{k \in \kappa}$ on a real normed space $E$ are $C^\infty$ smooth and satisfy
Hörmander's parabolic bracket-generating condition `SatisfiesHormanderCondition V₀ V`. -/
class IsHormanderDiffusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) : Prop where
  /-- Smoothness ($C^\infty$) of the Stratonovich drift vector field $V_0$. -/
  contDiff_drift : ContDiff ℝ ∞ V₀
  /-- Smoothness ($C^\infty$) of each Stratonovich diffusion vector field $V_k$. -/
  contDiff_diffusion : ∀ k : κ, ContDiff ℝ ∞ (V k)
  /-- Parabolic Hörmander bracket-generating condition at every point of $E$. -/
  hormander : SatisfiesHormanderCondition V₀ V

/-- Characterization of `ProbabilityTheory.IsHormanderDiffusion` in terms of smoothness and
Hörmander's bracket-generating condition. -/
@[grind =]
lemma isHormanderDiffusion_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (V₀ : E → E) (V : κ → E → E) :
    IsHormanderDiffusion V₀ V ↔
      ContDiff ℝ ∞ V₀ ∧ (∀ k : κ, ContDiff ℝ ∞ (V k)) ∧
        SatisfiesHormanderCondition V₀ V :=
  ⟨fun h ↦ ⟨h.contDiff_drift, h.contDiff_diffusion, h.hormander⟩,
    fun ⟨h₀, hk, hh⟩ ↦ ⟨h₀, hk, hh⟩⟩

/-- Negative non-tautology witness for `ProbabilityTheory.IsHormanderDiffusion`: identically
vanishing diffusion vector fields violate Hörmander's condition on any nontrivial real normed
space $E$. -/
theorem not_isHormanderDiffusion_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (κ : Type*) (V₀ : E → E) :
    ¬ IsHormanderDiffusion V₀ (fun _ : κ ↦ (0 : E → E)) := fun h ↦
  not_satisfiesHormanderCondition_zero κ V₀ h.hormander

/-- Infinitesimally invariant probability measure specification for a Stratonovich diffusion pair
$(V_0, V)$ on $E$: $\mu$ is a probability measure on $E$ such that $L \varphi$ is $\mu$-integrable
and satisfies $\int (L \varphi)(x) \, d\mu(x) = 0$ for every smooth compactly supported test
function $\varphi \in C_c^\infty(E)$. -/
def IsInfinitesimallyInvariantProbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {κ : Type*} [Fintype κ] (V₀ : E → E) (V : κ → E → E)
    (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (stratonovichDiffusionOp V₀ V φ) μ ∧
        ∫ x, stratonovichDiffusionOp V₀ V φ x ∂μ = 0

/-- Definitional characterization of `ProbabilityTheory.IsInfinitesimallyInvariantProbMeasure`. -/
@[simp, grind =]
lemma isInfinitesimallyInvariantProbMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {κ : Type*} [Fintype κ] (V₀ : E → E) (V : κ → E → E)
    (μ : Measure E) :
    IsInfinitesimallyInvariantProbMeasure V₀ V μ ↔
      IsProbabilityMeasure μ ∧
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (stratonovichDiffusionOp V₀ V φ) μ ∧
            ∫ x, stratonovichDiffusionOp V₀ V φ x ∂μ = 0 := Iff.rfl

/-- Non-tautology witness: the zero measure is not a probability measure and hence fails
`ProbabilityTheory.IsInfinitesimallyInvariantProbMeasure`. -/
theorem not_isInfinitesimallyInvariantProbMeasure_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {κ : Type*} [Fintype κ]
    (V₀ : E → E) (V : κ → E → E) :
    ¬ IsInfinitesimallyInvariantProbMeasure V₀ V (0 : Measure E) := by
  rintro ⟨hprob, _⟩
  exact hprob.ne_zero _ rfl

end NormedVectorFields

section KolmogorovStepOne

/-- Shear drift vector field $V_0(q, p) = (p, 0)$ of Kolmogorov's step-$1$ hypoelliptic diffusion
on $\mathrm{Fin}\,2 \to \mathbb{R}$. -/
def kolmogorovDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, 0]

/-- Pointwise evaluation of `ProbabilityTheory.kolmogorovDrift`. -/
@[simp, grind =]
lemma kolmogorovDrift_apply (x : Fin 2 → ℝ) :
    kolmogorovDrift x = ![x 1, 0] := rfl

/-- Function-level definitional equation for `ProbabilityTheory.kolmogorovDrift`. -/
lemma kolmogorovDrift_def :
    kolmogorovDrift = fun x : Fin 2 → ℝ ↦ ![x 1, 0] := rfl

/-- Degenerate momentum diffusion vector fields $V_k(q, p) = (0, 1)$ ($k \in \kappa$) of
Kolmogorov's step-$1$ hypoelliptic diffusion on $\mathrm{Fin}\,2 \to \mathbb{R}$. -/
def kolmogorovDiffusion {κ : Type*} (_ : κ) (_ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, 1]

/-- Pointwise evaluation of `ProbabilityTheory.kolmogorovDiffusion`. -/
@[simp, grind =]
lemma kolmogorovDiffusion_apply {κ : Type*} (k : κ) (x : Fin 2 → ℝ) :
    kolmogorovDiffusion k x = ![0, 1] := rfl

/-- Function-level definitional equation for `ProbabilityTheory.kolmogorovDiffusion`. -/
lemma kolmogorovDiffusion_def {κ : Type*} :
    kolmogorovDiffusion (κ := κ) = fun (_ : κ) (_ : Fin 2 → ℝ) ↦ ![0, 1] := rfl

/-- First Lie bracket $[V_0, V_k](q, p) = (-1, 0)$ between `kolmogorovDrift` and
`kolmogorovDiffusion k` on $\mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem lieBracket_kolmogorovDrift_kolmogorovDiffusion {κ : Type*} (k : κ) (x : Fin 2 → ℝ) :
    VectorField.lieBracket ℝ kolmogorovDrift (kolmogorovDiffusion k) x = ![-1, 0] := by
  have hdV₀ : HasFDerivAt kolmogorovDrift
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight ![1, 0]) x := by
    have hfun : kolmogorovDrift = fun y : Fin 2 → ℝ ↦ y 1 • (![1, 0] : Fin 2 → ℝ) := by
      ext y i; fin_cases i <;> simp [kolmogorovDrift_apply]
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.smul_const _
  have hdV : HasFDerivAt (kolmogorovDiffusion k) (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) x :=
    hasFDerivAt_const _ _
  rw [VectorField.lieBracket, hdV.fderiv, hdV₀.fderiv]
  ext i; fin_cases i <;> simp [kolmogorovDiffusion_apply]

/-- Step-$1$ bracket spanning $\mathrm{Lie}_1(V_0; V)(x) = \top$ for Kolmogorov's pair on any
nonempty index type $\kappa$. -/
theorem iteratedBracketSpanAt_kolmogorov_one {κ : Type*} [Nonempty κ] (x : Fin 2 → ℝ) :
    iteratedBracketSpanAt kolmogorovDrift (kolmogorovDiffusion (κ := κ)) 1 x = ⊤ := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  rw [eq_top_iff]
  intro u _
  have hV_mem : kolmogorovDiffusion k₀ ∈
      iteratedBracketSet kolmogorovDrift (kolmogorovDiffusion (κ := κ)) 1 := Or.inl ⟨k₀, rfl⟩
  have he2 : (![0, 1] : Fin 2 → ℝ) ∈
      iteratedBracketSpanAt kolmogorovDrift (kolmogorovDiffusion (κ := κ)) 1 x :=
    Submodule.subset_span ⟨kolmogorovDiffusion k₀, hV_mem, rfl⟩
  have he1_neg : (![-1, 0] : Fin 2 → ℝ) ∈
      iteratedBracketSpanAt kolmogorovDrift (kolmogorovDiffusion (κ := κ)) 1 x := by
    rw [← lieBracket_kolmogorovDrift_kolmogorovDiffusion k₀ x]
    exact Submodule.subset_span ⟨VectorField.lieBracket ℝ kolmogorovDrift (kolmogorovDiffusion k₀),
      Or.inr ⟨kolmogorovDiffusion k₀, ⟨k₀, rfl⟩, Or.inr rfl⟩, rfl⟩
  have hu_eq : u = (-u 0) • ![-1, 0] + u 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  rw [hu_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he1_neg) (Submodule.smul_mem _ _ he2)

/-- Genuine step-$1$ Kolmogorov hypoelliptic witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ for any
nonempty index type $\kappa$. -/
theorem satisfiesHormanderCondition_kolmogorov_step_one {κ : Type*} [Nonempty κ] :
    SatisfiesHormanderCondition kolmogorovDrift (kolmogorovDiffusion (κ := κ)) :=
  fun x ↦ ⟨1, iteratedBracketSpanAt_kolmogorov_one x⟩

/-- Kolmogorov's pair `(kolmogorovDrift, kolmogorovDiffusion)` satisfies
`ProbabilityTheory.IsHormanderDiffusion` on $\mathrm{Fin}\,2 \to \mathbb{R}$ for any nonempty
index type $\kappa$. -/
theorem isHormanderDiffusion_kolmogorov {κ : Type*} [Nonempty κ] :
    IsHormanderDiffusion kolmogorovDrift (kolmogorovDiffusion (κ := κ)) where
  contDiff_drift := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    · exact contDiff_const
  contDiff_diffusion _ := contDiff_const
  hormander := satisfiesHormanderCondition_kolmogorov_step_one

/-- Scoped typeclass instance witnessing `ProbabilityTheory.IsHormanderDiffusion` for
`(kolmogorovDrift, kolmogorovDiffusion)`. -/
scoped instance instIsHormanderDiffusionKolmogorov {κ : Type*} [Nonempty κ] :
    IsHormanderDiffusion kolmogorovDrift (kolmogorovDiffusion (κ := κ)) :=
  isHormanderDiffusion_kolmogorov

/-- At bracket depth $0$, the diffusion span of Kolmogorov's pair over any nonempty index type
$\kappa$ equals the vertical line $\mathbb{R} \cdot (0, 1)$. -/
theorem iteratedBracketSpanAt_kolmogorov_zero {κ : Type*} [Nonempty κ] (x : Fin 2 → ℝ) :
    iteratedBracketSpanAt kolmogorovDrift (kolmogorovDiffusion (κ := κ)) 0 x =
      ℝ ∙ (![0, 1] : Fin 2 → ℝ) := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  apply le_antisymm
  · rw [iteratedBracketSpanAt_apply, iteratedBracketSet_zero, Submodule.span_le]
    rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩
    exact Submodule.mem_span_singleton_self _
  · rw [Submodule.span_singleton_le_iff_mem, iteratedBracketSpanAt_apply, iteratedBracketSet_zero]
    exact Submodule.subset_span ⟨kolmogorovDiffusion k₀, ⟨k₀, rfl⟩, rfl⟩

/-- Non-ellipticity at bracket depth $0$ of `(kolmogorovDrift, kolmogorovDiffusion)` at every
point $x \in \mathrm{Fin}\,2 \to \mathbb{R}$ and for every index type $\kappa$. -/
theorem iteratedBracketSpanAt_kolmogorov_zero_ne_top {κ : Type*} (x : Fin 2 → ℝ) :
    iteratedBracketSpanAt kolmogorovDrift (kolmogorovDiffusion (κ := κ)) 0 x ≠ ⊤ := by
  intro htop
  have hmem : (![1, 0] : Fin 2 → ℝ) ∈
      iteratedBracketSpanAt kolmogorovDrift (kolmogorovDiffusion (κ := κ)) 0 x := by
    rw [htop]; trivial
  have hle : iteratedBracketSpanAt kolmogorovDrift (kolmogorovDiffusion (κ := κ)) 0 x ≤
      ℝ ∙ (![0, 1] : Fin 2 → ℝ) := by
    rw [iteratedBracketSpanAt_apply, iteratedBracketSet_zero, Submodule.span_le]
    rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hmem)
  have h0 := congr_fun hc 0
  simp at h0

/-- Joint nontrivial witness for `ProbabilityTheory.IsHormanderDiffusion` whose depth-$0$
diffusion span is a proper subspace. -/
theorem exists_isHormanderDiffusion_step_zero_ne_top :
    ∃ (V₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      Nontrivial (Fin 2 → ℝ) ∧ IsHormanderDiffusion V₀ V ∧
        iteratedBracketSpanAt V₀ V 0 0 ≠ ⊤ :=
  ⟨kolmogorovDrift, kolmogorovDiffusion, inferInstance, isHormanderDiffusion_kolmogorov,
    iteratedBracketSpanAt_kolmogorov_zero_ne_top 0⟩

/-- Probability-measure non-tautology witness: the Dirac mass $\delta_0$ at the origin on
$\mathrm{Fin}\,2 \to \mathbb{R}$ is a probability measure yet fails
`ProbabilityTheory.IsInfinitesimallyInvariantProbMeasure` for Kolmogorov's hypoelliptic diffusion
over any nonempty finite index type $\kappa$. -/
theorem not_isInfinitesimallyInvariantProbMeasure_kolmogorov_dirac_zero {κ : Type*} [Fintype κ]
    [Nonempty κ] :
    ¬ IsInfinitesimallyInvariantProbMeasure kolmogorovDrift (kolmogorovDiffusion (κ := κ))
      (Measure.dirac 0) := by
  rintro ⟨_, hinv⟩
  let χ : ContDiffBump (0 : Fin 2 → ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let ψ : (Fin 2 → ℝ) → ℝ := fun x ↦ p1 x * p1 x
  let φ : (Fin 2 → ℝ) → ℝ := fun x ↦ χ x * ψ x
  have hφ_smooth : ContDiff ℝ ∞ φ := χ.contDiff.mul (p1.contDiff.mul p1.contDiff)
  have hφ_supp : HasCompactSupport φ := χ.hasCompactSupport.mul_right
  have h0 := (hinv φ hφ_smooth hφ_supp).2
  rw [integral_dirac] at h0
  have hp1_act : ∀ (k : κ) (y : Fin 2 → ℝ), vecFieldAct (kolmogorovDiffusion k) p1 y = 1 :=
    fun k y ↦ by rw [vecFieldAct_eq_fderiv _ p1.differentiableAt, p1.fderiv]; simp [p1]
  have hdr0 : vecFieldAct kolmogorovDrift φ 0 = 0 := by
    have hz : kolmogorovDrift 0 = 0 := by ext i; fin_cases i <;> simp
    rw [vecFieldAct_apply, hz, lineDeriv_zero]
  have hd1_ev : ∀ k : κ, vecFieldAct (kolmogorovDiffusion k) φ =ᶠ[𝓝 0] fun y ↦ 2 * p1 y :=
    fun k ↦ by
      filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) zero_lt_one] with y hy
      have hloc : φ =ᶠ[𝓝 y] ψ :=
        (χ.eventuallyEq_one_of_mem_ball hy).mul (EventuallyEq.refl _ ψ) |>.trans
          (Eventually.of_forall fun z ↦ one_mul (ψ z))
      have heq : vecFieldAct (kolmogorovDiffusion k) φ y =
          vecFieldAct (kolmogorovDiffusion k) ψ y := by
        rw [vecFieldAct_apply, vecFieldAct_apply, hloc.lineDeriv_eq]
      rw [heq, vecFieldAct_mul _ p1.differentiableAt p1.differentiableAt, hp1_act k y]
      ring
  have hd2 : ∀ k : κ,
      vecFieldAct (kolmogorovDiffusion k) (vecFieldAct (kolmogorovDiffusion k) φ) 0 = 2 :=
    fun k ↦ by
      have heq : vecFieldAct (kolmogorovDiffusion k) (vecFieldAct (kolmogorovDiffusion k) φ) 0 =
          vecFieldAct (kolmogorovDiffusion k) (fun y ↦ 2 * p1 y) 0 := by
        rw [vecFieldAct_apply, vecFieldAct_apply, (hd1_ev k).lineDeriv_eq]
      rw [heq, vecFieldAct_const_mul, hp1_act k 0, mul_one]
  rw [stratonovichDiffusionOp_apply, hdr0, zero_add] at h0
  simp_rw [hd2] at h0
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  linarith
end KolmogorovStepOne

end ProbabilityTheory
