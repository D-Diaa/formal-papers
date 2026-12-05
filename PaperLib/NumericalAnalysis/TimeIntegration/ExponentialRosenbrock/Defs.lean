/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RosenbrockLinearization
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Substepping

/-!
# Explicit Exponential Rosenbrock Methods, $\varphi$-Weights, and Canonical Schemes

General Banach-space formulation of explicit $s$-stage exponential Rosenbrock methods built on the
entire $\varphi$-series `NumericalAnalysis.phiSeries` and dynamic Rosenbrock linearization
(`ODE.rosenbrockJacobian`, `ODE.rosenbrockRemainder`), together with the canonical schemes
$\mathrm{EPI2}$ (exponential Rosenbrock–Euler), $\mathrm{exprb42}$, $\mathrm{pexprb43}$,
$\mathrm{exprb53}$, and the two-step exponential multistep method $\mathrm{epi3}$.

## Indexing convention

Tableaux are indexed by `Fin s` (0-based): index `0` corresponds to classical 1-based stage $1$
with $U_{n,1} = u_n$ and $c_1 = 0$, index `1` corresponds to stage $2$ ($U_{n,2}$), and index `2`
corresponds to stage $3$ ($U_{n,3}$). Because $U_{n,0} = u_n$ gives vanishing stage defect
$D_{n,0} = N_n(U_{n,0}) - N_n(u_n) = 0$, sums over `i : Fin s` automatically omit stage `0`.

## Main declarations

- `NumericalAnalysis.PhiWeight`, `NumericalAnalysis.PhiWeight.eval`,
  `NumericalAnalysis.PhiWeight.eval_zero`, `NumericalAnalysis.PhiWeight.eval_add`,
  `NumericalAnalysis.PhiWeight.eval_neg`, `NumericalAnalysis.PhiWeight.eval_sub`,
  `NumericalAnalysis.PhiWeight.eval_smul`, `NumericalAnalysis.PhiWeight.eval_at_zero`,
  `NumericalAnalysis.PhiWeight.eval_at_zero_real`,
  `NumericalAnalysis.PhiWeight.scalarZero`,
  `NumericalAnalysis.PhiWeight.norm_eval_smul_le_of_norm_exp_le`,
  `NumericalAnalysis.PhiWeight.norm_eval_smul_le_of_nonpos`: algebraic $\varphi$-weight
  combinations $\sum_m \alpha_m \varphi_{k_m}(\gamma_m Z)$ evaluating in any real Banach algebra
  with automatic semigroup-uniform stiff operator bounds.
- `NumericalAnalysis.ExpRosenbrockTableau`, `NumericalAnalysis.ExpRosenbrockTableau.IsExplicit`,
  `NumericalAnalysis.ExpRosenbrockTableau.stage`,
  `NumericalAnalysis.ExpRosenbrockTableau.stageDefect`,
  `NumericalAnalysis.ExpRosenbrockTableau.step`,
  `NumericalAnalysis.ExpRosenbrockTableau.trajectory`: explicit $s$-stage exponential Rosenbrock
  tableau, recursive stage evaluation, nonlinear defects, one-step map, and discrete trajectory.
- `NumericalAnalysis.rosenbrock_euler_quadrature_eq`,
  `NumericalAnalysis.ExpRosenbrockTableau.stage_eq_quadrature`,
  `NumericalAnalysis.ExpRosenbrockTableau.step_eq_quadrature`,
  `NumericalAnalysis.ExpRosenbrockTableau.step_affine_eq_exact`,
  `NumericalAnalysis.ExpRosenbrockTableau.step_clm_eq_exp`: exact completed-weight quadrature
  reformulation and exact integration of affine and linear Banach-space ODEs.
- `NumericalAnalysis.rosenbrockEulerTableau`, `NumericalAnalysis.exprb42Tableau`,
  `NumericalAnalysis.pexprb43Tableau`, `NumericalAnalysis.exprb53Tableau`: canonical explicit
  exponential Rosenbrock tableaux with exact stage, step, and parallelism characterizations.
- `NumericalAnalysis.epi3Remainder`, `NumericalAnalysis.epi3Step`,
  `NumericalAnalysis.epi3Trajectory`, `NumericalAnalysis.epi3WithEpi2Startup`: two-step
  exponential multistep scheme $\mathrm{epi3}$ with $\mathrm{EPI2}$ startup and affine exactness.
-/

@[expose] public section

open scoped BigOperators

namespace NumericalAnalysis

/-! ### 1. Algebraic $\varphi$-Weight Combinations -/

/-- Finite linear combination of scaled entire $\varphi$-functions
$\sum_m \alpha_m \varphi_{k_m}(\gamma_m Z)$, represented by a list of triples
`(coeff, order, scale) : ℝ × ℕ × ℝ`. Evaluates canonically in every real Banach algebra without
universe restrictions. -/
@[ext]
structure PhiWeight where
  /-- List of `(coeff, k, scale)` summands representing `coeff • phiSeries k (scale • Z)`. -/
  terms : List (ℝ × ℕ × ℝ)

namespace PhiWeight

/-- Zero $\varphi$-weight combination (empty sum). -/
def zero : PhiWeight := ⟨[]⟩

/-- Single scaled $\varphi$-function term $\alpha \varphi_k(\gamma Z)$ (default scale
$\gamma = 1$). -/
def phi (coeff : ℝ) (k : ℕ) (scale : ℝ := 1) : PhiWeight := ⟨[(coeff, k, scale)]⟩

/-- Sum of two $\varphi$-weight combinations (concatenation of term lists). -/
def add (w₁ w₂ : PhiWeight) : PhiWeight := ⟨w₁.terms ++ w₂.terms⟩

/-- Negation of a $\varphi$-weight combination. -/
def neg (w : PhiWeight) : PhiWeight := ⟨w.terms.map fun t ↦ (-t.1, t.2.1, t.2.2)⟩

/-- Difference of two $\varphi$-weight combinations. -/
def sub (w₁ w₂ : PhiWeight) : PhiWeight := add w₁ (neg w₂)

/-- Real scalar multiplication of a $\varphi$-weight combination. -/
def smul (c : ℝ) (w : PhiWeight) : PhiWeight := ⟨w.terms.map fun t ↦ (c * t.1, t.2.1, t.2.2)⟩

instance : Zero PhiWeight := ⟨zero⟩

instance : Add PhiWeight := ⟨add⟩

instance : Neg PhiWeight := ⟨neg⟩

instance : Sub PhiWeight := ⟨sub⟩

instance : SMul ℝ PhiWeight := ⟨smul⟩

@[simp, grind =] theorem zero_terms : (0 : PhiWeight).terms = [] := rfl

@[simp, grind =] theorem phi_terms (c : ℝ) (k : ℕ) (s : ℝ) : (phi c k s).terms = [(c, k, s)] := rfl

@[simp, grind =] theorem add_terms (w₁ w₂ : PhiWeight) :
    (w₁ + w₂).terms = w₁.terms ++ w₂.terms := rfl

@[simp, grind =] theorem neg_terms (w : PhiWeight) :
    (-w).terms = w.terms.map fun t ↦ (-t.1, t.2.1, t.2.2) := rfl

@[simp, grind =] theorem sub_terms (w₁ w₂ : PhiWeight) :
    (w₁ - w₂).terms = w₁.terms ++ w₂.terms.map fun t ↦ (-t.1, t.2.1, t.2.2) := rfl

@[simp, grind =] theorem smul_terms (c : ℝ) (w : PhiWeight) :
    (c • w).terms = w.terms.map fun t ↦ (c * t.1, t.2.1, t.2.2) := rfl

/-- Scalar value of a $\varphi$-weight combination at $Z = 0$: $\sum_m \frac{\alpha_m}{k_m!}$. -/
noncomputable def scalarZero (w : PhiWeight) : ℝ :=
  (w.terms.map fun t ↦ t.1 * (t.2.1.factorial : ℝ)⁻¹).sum

/-- Definitional unfolding of `PhiWeight.scalarZero`. -/
theorem scalarZero_def (w : PhiWeight) :
    w.scalarZero = (w.terms.map fun t ↦ t.1 * (t.2.1.factorial : ℝ)⁻¹).sum := rfl

@[simp, grind =] theorem scalarZero_zero : (0 : PhiWeight).scalarZero = 0 := rfl

@[simp, grind =] theorem scalarZero_phi (c : ℝ) (k : ℕ) (s : ℝ) :
    (phi c k s).scalarZero = c * (k.factorial : ℝ)⁻¹ := by simp [scalarZero_def]

@[simp, grind =] theorem scalarZero_add (w₁ w₂ : PhiWeight) :
    (w₁ + w₂).scalarZero = w₁.scalarZero + w₂.scalarZero := by simp [scalarZero_def]

@[simp, grind =] theorem scalarZero_neg (w : PhiWeight) : (-w).scalarZero = -w.scalarZero := by
  rw [scalarZero_def, scalarZero_def, neg_terms]
  induction w.terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, neg_mul, ih]; ring

@[simp, grind =] theorem scalarZero_sub (w₁ w₂ : PhiWeight) :
    (w₁ - w₂).scalarZero = w₁.scalarZero - w₂.scalarZero := by
  change (w₁ + (-w₂)).scalarZero = _; rw [scalarZero_add, scalarZero_neg, sub_eq_add_neg]

@[simp, grind =] theorem scalarZero_smul (c : ℝ) (w : PhiWeight) :
    (c • w).scalarZero = c * w.scalarZero := by
  rw [scalarZero_def, scalarZero_def, smul_terms]
  induction w.terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_assoc, ih]; ring

/-- Predicate asserting that every term in a $\varphi$-weight combination has nonnegative argument
scaling $\gamma_m \ge 0$, required for semigroup-uniform stiff operator bounds. -/
def HasNonnegScales (w : PhiWeight) : Prop := ∀ t ∈ w.terms, 0 ≤ t.2.2

/-- Definitional unfolding of `PhiWeight.HasNonnegScales`. -/
theorem hasNonnegScales_def (w : PhiWeight) : w.HasNonnegScales = ∀ t ∈ w.terms, 0 ≤ t.2.2 := rfl

@[simp, grind =] theorem hasNonnegScales_iff {w : PhiWeight} :
    w.HasNonnegScales ↔ ∀ t ∈ w.terms, 0 ≤ t.2.2 := Iff.rfl

theorem hasNonnegScales_zero : (0 : PhiWeight).HasNonnegScales := fun _ ht ↦ by cases ht

theorem hasNonnegScales_phi {coeff scale : ℝ} {k : ℕ} (hs : 0 ≤ scale) :
    (phi coeff k scale).HasNonnegScales := fun t ht ↦ by
  simp only [phi_terms, List.mem_singleton] at ht; subst ht; exact hs

theorem hasNonnegScales_add {w₁ w₂ : PhiWeight}
    (h₁ : w₁.HasNonnegScales) (h₂ : w₂.HasNonnegScales) : (w₁ + w₂).HasNonnegScales := fun t ht ↦ by
  rcases List.mem_append.mp ht with h | h <;> [exact h₁ t h; exact h₂ t h]

/-- Maximal argument scale $\max_m \gamma_m$ (with default $0$ on empty sums). -/
def maxScale (w : PhiWeight) : ℝ := w.terms.foldr (fun t acc ↦ max t.2.2 acc) 0

/-- Definitional unfolding of `PhiWeight.maxScale`. -/
theorem maxScale_def (w : PhiWeight) :
    w.maxScale = w.terms.foldr (fun t acc ↦ max t.2.2 acc) 0 := rfl

/-- Weighted factorial-scaled coefficient norm $\sum_m |\alpha_m| / k_m!$ governing
semigroup-uniform stiff bounds. -/
noncomputable def coeffBound (w : PhiWeight) : ℝ :=
  (w.terms.map fun t ↦ |t.1| / (t.2.1.factorial : ℝ)).sum

/-- Definitional unfolding of `PhiWeight.coeffBound`. -/
theorem coeffBound_def (w : PhiWeight) :
    w.coeffBound = (w.terms.map fun t ↦ |t.1| / (t.2.1.factorial : ℝ)).sum := rfl

private theorem le_foldr_max_zero (l : List (ℝ × ℕ × ℝ)) :
    0 ≤ l.foldr (fun t acc ↦ max t.2.2 acc) 0 := by
  induction l with
  | nil => exact le_rfl
  | cons t ts ih => exact ih.trans (le_max_right _ _)

private theorem mem_le_foldr_max_zero {l : List (ℝ × ℕ × ℝ)} {t : ℝ × ℕ × ℝ} (ht : t ∈ l) :
    t.2.2 ≤ l.foldr (fun s acc ↦ max s.2.2 acc) 0 := by
  induction l with
  | nil => cases ht
  | cons s ss ih =>
    rcases List.mem_cons.mp ht with rfl | hss
    · exact le_max_left _ _
    · exact (ih hss).trans (le_max_right _ _)

/-- Nonnegativity of `PhiWeight.maxScale`. -/
theorem maxScale_nonneg (w : PhiWeight) : 0 ≤ w.maxScale :=
  le_foldr_max_zero w.terms

/-- Every term's scale in `w` is bounded above by `w.maxScale`. -/
theorem scale_le_maxScale {w : PhiWeight} {t : ℝ × ℕ × ℝ} (ht : t ∈ w.terms) :
    t.2.2 ≤ w.maxScale :=
  mem_le_foldr_max_zero ht

/-- Nonnegativity of `PhiWeight.coeffBound`. -/
theorem coeffBound_nonneg (w : PhiWeight) : 0 ≤ w.coeffBound := by
  rw [coeffBound_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    positivity

/-- Evaluation of a $\varphi$-weight combination at an element $Z$ of any topological
$\mathbb{R}$-algebra $\mathbb{A}$: $w(Z) = \sum_m \alpha_m \varphi_{k_m}(\gamma_m Z)$. -/
noncomputable def eval {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (w : PhiWeight) (Z : 𝔸) : 𝔸 :=
  (w.terms.map fun t ↦ t.1 • phiSeries t.2.1 (t.2.2 • Z)).sum

/-- Definitional unfolding of `PhiWeight.eval`. -/
theorem eval_def {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (w : PhiWeight) (Z : 𝔸) :
    w.eval Z = (w.terms.map fun t ↦ t.1 • phiSeries t.2.1 (t.2.2 • Z)).sum := rfl

section EvalAlgebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]

@[simp, grind =] theorem eval_zero (Z : 𝔸) : (0 : PhiWeight).eval Z = 0 := rfl

@[simp, grind =] theorem eval_phi (c : ℝ) (k : ℕ) (s : ℝ) (Z : 𝔸) :
    (phi c k s).eval Z = c • phiSeries k (s • Z) := by simp [eval_def]

@[simp, grind =] theorem eval_add (w₁ w₂ : PhiWeight) (Z : 𝔸) :
    (w₁ + w₂).eval Z = w₁.eval Z + w₂.eval Z := by simp [eval_def]

@[simp, grind =] theorem eval_neg (w : PhiWeight) (Z : 𝔸) : (-w).eval Z = -(w.eval Z) := by
  rw [eval_def, eval_def, neg_terms]
  induction w.terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, neg_smul, ih, neg_add]

@[simp, grind =] theorem eval_sub (w₁ w₂ : PhiWeight) (Z : 𝔸) :
    (w₁ - w₂).eval Z = w₁.eval Z - w₂.eval Z := by
  change (w₁ + (-w₂)).eval Z = _; rw [eval_add, eval_neg, sub_eq_add_neg]

@[simp, grind =] theorem eval_smul (c : ℝ) (w : PhiWeight) (Z : 𝔸) :
    (c • w).eval Z = c • w.eval Z := by
  rw [eval_def, eval_def, smul_terms]
  induction w.terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_smul, ih, smul_add]

/-- Evaluation of any $\varphi$-weight combination at $Z = 0 \in \mathbb{A}$ reduces to
`w.scalarZero • (1 : 𝔸)`. -/
@[simp, grind =]
theorem eval_at_zero (w : PhiWeight) :
    w.eval (0 : 𝔸) = w.scalarZero • (1 : 𝔸) := by
  rw [eval_def, scalarZero_def]
  induction w.terms with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_smul, ← ih, smul_zero,
      phiSeries_apply_zero_of_algebra ℝ, smul_smul]

end EvalAlgebra

/-- Scalar evaluation of a $\varphi$-weight combination at $Z = 0 \in \mathbb{R}$ equals
`w.scalarZero`. -/
@[grind =]
theorem eval_at_zero_real (w : PhiWeight) : w.eval (0 : ℝ) = w.scalarZero := by
  rw [eval_at_zero, smul_eq_mul, mul_one]

section StiffBounds

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **Semigroup-uniform stiff norm bound for arbitrary $\varphi$-weight combinations**: if
$w$ has nonnegative scales, $M \ge 0$, $h \ge 0$, and $\|\exp(s A)\| \le M e^{\omega s}$ for all
$s \in [0, w.\mathrm{maxScale} \cdot h]$, then
$\|w(h A)\| \le M e^{\max(\omega, 0) w.\mathrm{maxScale} \cdot h} \cdot w.\mathrm{coeffBound}$. -/
theorem norm_eval_smul_le_of_norm_exp_le (w : PhiWeight) (hw : w.HasNonnegScales)
    {A : 𝔸} {M ω h : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) (w.maxScale * h),
      ‖NormedSpace.exp (s • A)‖ ≤ M * Real.exp (ω * s)) :
    ‖w.eval (h • A)‖ ≤ M * Real.exp (max ω 0 * (w.maxScale * h)) * w.coeffBound := by
  rw [eval_def, coeffBound_def]
  have hterm : ∀ t ∈ w.terms,
      ‖t.1 • phiSeries t.2.1 (t.2.2 • (h • A))‖ ≤
        M * Real.exp (max ω 0 * (w.maxScale * h)) * (|t.1| / (t.2.1.factorial : ℝ)) := by
    intro t ht
    have hγ0 : 0 ≤ t.2.2 := hw t ht
    have hγle : t.2.2 ≤ w.maxScale := scale_le_maxScale ht
    have hγh0 : 0 ≤ t.2.2 * h := mul_nonneg hγ0 hh
    have hγhle : t.2.2 * h ≤ w.maxScale * h := mul_le_mul_of_nonneg_right hγle hh
    have hexp_t : ∀ s ∈ Set.Icc (0 : ℝ) (t.2.2 * h),
        ‖NormedSpace.exp (s • A)‖ ≤ M * Real.exp (ω * s) :=
      fun s hs ↦ hexp s ⟨hs.1, hs.2.trans hγhle⟩
    have hphi := norm_phiSeries_smul_le_of_norm_exp_le hM hγh0 hexp_t t.2.1
    rw [smul_smul, norm_smul, Real.norm_eq_abs]
    calc |t.1| * ‖phiSeries t.2.1 ((t.2.2 * h) • A)‖
        ≤ |t.1| * (M * Real.exp (max ω 0 * (t.2.2 * h)) / (t.2.1.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hphi (abs_nonneg _)
      _ ≤ |t.1| * (M * Real.exp (max ω 0 * (w.maxScale * h)) / (t.2.1.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ hM
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hγhle (le_max_right ω 0))
      _ = M * Real.exp (max ω 0 * (w.maxScale * h)) * (|t.1| / (t.2.1.factorial : ℝ)) := by
          ring
  have haux : ∀ l : List (ℝ × ℕ × ℝ),
      (∀ t ∈ l, ‖t.1 • phiSeries t.2.1 (t.2.2 • (h • A))‖ ≤
        M * Real.exp (max ω 0 * (w.maxScale * h)) * (|t.1| / (t.2.1.factorial : ℝ))) →
      ‖(l.map fun t ↦ t.1 • phiSeries t.2.1 (t.2.2 • (h • A))).sum‖ ≤
        M * Real.exp (max ω 0 * (w.maxScale * h)) *
          (l.map fun t ↦ |t.1| / (t.2.1.factorial : ℝ)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact hl t List.mem_cons_self
      · exact ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
  exact haux w.terms hterm

/-- Dissipative specialization ($\omega \le 0$) of `PhiWeight.norm_eval_smul_le_of_norm_exp_le`:
$\|w(h A)\| \le M \cdot w.\mathrm{coeffBound}$ uniformly in $h \ge 0$ and $\|A\|$. -/
theorem norm_eval_smul_le_of_nonpos (w : PhiWeight) (hw : w.HasNonnegScales)
    {A : 𝔸} {M ω h : ℝ} (hM : 0 ≤ M) (hω : ω ≤ 0) (hh : 0 ≤ h)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) (w.maxScale * h),
      ‖NormedSpace.exp (s • A)‖ ≤ M * Real.exp (ω * s)) :
    ‖w.eval (h • A)‖ ≤ M * w.coeffBound := by
  have hbound := norm_eval_smul_le_of_norm_exp_le w hw hM hh hexp
  rwa [max_eq_right hω, zero_mul, Real.exp_zero, mul_one] at hbound

end StiffBounds

end PhiWeight

/-! ### 2. Explicit $s$-Stage Exponential Rosenbrock Tableaux and One-Step Evolution -/

/-- General $s$-stage exponential Rosenbrock tableau `(c, a, b)` indexed 0-based by `Fin s`
(where index `0` represents classical stage $1$ with $c_1 = 0$, $U_{n,1} = u_n$). -/
@[ext]
structure ExpRosenbrockTableau (s : ℕ) where
  /-- Stage abscissas $c_i \in \mathbb{R}$. -/
  c : Fin s → ℝ
  /-- Internal stage $\varphi$-weight matrix $a_{ij}(Z)$. -/
  a : Fin s → Fin s → PhiWeight
  /-- Output $\varphi$-weight vector $b_i(Z)$. -/
  b : Fin s → PhiWeight

namespace ExpRosenbrockTableau

/-- Explicitness predicate for an $s$-stage exponential Rosenbrock tableau: strictly
lower-triangular stage weight matrix ($a_{ij} = 0$ for $i \le j$) and initial abscissa $c_0 = 0$
when $s > 0$. -/
def IsExplicit {s : ℕ} (T : ExpRosenbrockTableau s) : Prop :=
  (∀ i j : Fin s, (i : ℕ) ≤ (j : ℕ) → T.a i j = 0) ∧
    (∀ hs : 0 < s, T.c ⟨0, hs⟩ = 0)

/-- Definitional unfolding of `ExpRosenbrockTableau.IsExplicit`. -/
theorem isExplicit_def {s : ℕ} (T : ExpRosenbrockTableau s) :
    T.IsExplicit =
      ((∀ i j : Fin s, (i : ℕ) ≤ (j : ℕ) → T.a i j = 0) ∧
        (∀ hs : 0 < s, T.c ⟨0, hs⟩ = 0)) := rfl

@[simp, grind =]
theorem isExplicit_iff {s : ℕ} {T : ExpRosenbrockTableau s} :
    T.IsExplicit ↔
      (∀ i j : Fin s, (i : ℕ) ≤ (j : ℕ) → T.a i j = 0) ∧
        (∀ hs : 0 < s, T.c ⟨0, hs⟩ = 0) := Iff.rfl

/-- Every internal and output $\varphi$-weight of `T` has nonnegative argument scales. -/
def HasNonnegScales {s : ℕ} (T : ExpRosenbrockTableau s) : Prop :=
  (∀ i j : Fin s, (T.a i j).HasNonnegScales) ∧ (∀ i : Fin s, (T.b i).HasNonnegScales)

/-- Definitional unfolding of `ExpRosenbrockTableau.HasNonnegScales`. -/
theorem hasNonnegScales_def {s : ℕ} (T : ExpRosenbrockTableau s) :
    T.HasNonnegScales =
      ((∀ i j : Fin s, (T.a i j).HasNonnegScales) ∧
        (∀ i : Fin s, (T.b i).HasNonnegScales)) := rfl

@[simp, grind =]
theorem hasNonnegScales_iff {s : ℕ} {T : ExpRosenbrockTableau s} :
    T.HasNonnegScales ↔
      (∀ i j : Fin s, (T.a i j).HasNonnegScales) ∧ (∀ i : Fin s, (T.b i).HasNonnegScales) :=
  Iff.rfl

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive internal stage $U_{n,i}$ of an explicit $s$-stage exponential Rosenbrock tableau:
$$U_{n,i} = u_n + c_i h \varphi_1(c_i h J_n) F(u_n)
  + h \sum_{j < i} a_{ij}(h J_n)\bigl(N_n(U_{n,j}) - N_n(u_n)\bigr),$$
defined by well-founded recursion on `(i : ℕ)`. -/
noncomputable def stage {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (uₙ : E)
    (i : Fin s) : E :=
  let J := ODE.rosenbrockJacobian F uₙ
  let N := ODE.rosenbrockRemainder F uₙ
  uₙ + (T.c i * h) • phiSeries 1 ((T.c i * h) • J) (F uₙ) +
    h • ∑ j : Fin s,
      if _ : (j : ℕ) < (i : ℕ) then
        (T.a i j).eval (h • J) (N (T.stage F h uₙ j) - N uₙ)
      else 0
termination_by (i : ℕ)

/-- Stage nonlinear defect $D_{n,i} = N_n(U_{n,i}) - N_n(u_n)$ at stage `i : Fin s`. -/
noncomputable def stageDefect {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (uₙ : E)
    (i : Fin s) : E :=
  ODE.rosenbrockRemainder F uₙ (T.stage F h uₙ i) - ODE.rosenbrockRemainder F uₙ uₙ

/-- Definitional unfolding of `ExpRosenbrockTableau.stageDefect`. -/
theorem stageDefect_def {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (uₙ : E)
    (i : Fin s) :
    T.stageDefect F h uₙ i =
      ODE.rosenbrockRemainder F uₙ (T.stage F h uₙ i) - ODE.rosenbrockRemainder F uₙ uₙ := rfl

/-- Unfolding identity for `ExpRosenbrockTableau.stage` in terms of `stageDefect`. -/
theorem stage_eq {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (uₙ : E) (i : Fin s) :
    T.stage F h uₙ i =
      uₙ + (T.c i * h) • phiSeries 1 ((T.c i * h) • ODE.rosenbrockJacobian F uₙ) (F uₙ) +
        h • ∑ j : Fin s,
          if (j : ℕ) < (i : ℕ) then
            (T.a i j).eval (h • ODE.rosenbrockJacobian F uₙ) (T.stageDefect F h uₙ j)
          else 0 := by
  rw [stage]
  rfl

/-- For an explicit tableau, the stage sum over $j < i$ equals the full sum over all
$j : \mathrm{Fin}\,s$. -/
theorem stage_eq_sum_univ {s : ℕ} {T : ExpRosenbrockTableau s} (hT : T.IsExplicit)
    (F : E → E) (h : ℝ) (uₙ : E) (i : Fin s) :
    T.stage F h uₙ i =
      uₙ + (T.c i * h) • phiSeries 1 ((T.c i * h) • ODE.rosenbrockJacobian F uₙ) (F uₙ) +
        h • ∑ j : Fin s,
          (T.a i j).eval (h • ODE.rosenbrockJacobian F uₙ) (T.stageDefect F h uₙ j) := by
  rw [T.stage_eq]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hlt
  · rfl
  · rw [hT.1 i j (not_lt.mp hlt), PhiWeight.eval_zero, zero_apply]

/-- For an explicit tableau with $s > 0$, stage `0` equals $u_n$. -/
@[grind =]
theorem stage_zero {s : ℕ} {T : ExpRosenbrockTableau s} (hT : T.IsExplicit)
    (F : E → E) (h : ℝ) (uₙ : E) (hs : 0 < s) :
    T.stage F h uₙ ⟨0, hs⟩ = uₙ := by
  rw [T.stage_eq, hT.2 hs]
  simp

/-- For an explicit tableau with $s > 0$, stage defect `0` vanishes identically: $D_{n,0} = 0$. -/
@[grind =]
theorem stageDefect_zero {s : ℕ} {T : ExpRosenbrockTableau s} (hT : T.IsExplicit)
    (F : E → E) (h : ℝ) (uₙ : E) (hs : 0 < s) :
    T.stageDefect F h uₙ ⟨0, hs⟩ = 0 := by
  rw [stageDefect_def, T.stage_zero hT F h uₙ hs, sub_self]

/-- At zero step size $h = 0$, every internal stage equals $u_n$. -/
@[simp, grind =]
theorem stage_zero_step {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (uₙ : E) (i : Fin s) :
    T.stage F 0 uₙ i = uₙ := by
  rw [T.stage_eq]
  simp

/-- One-step explicit exponential Rosenbrock update map:
$$u_{n+1} = u_n + h \varphi_1(h J_n) F(u_n) + h \sum_{i=0}^{s-1} b_i(h J_n) D_{n,i}.$$ -/
noncomputable def step {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (uₙ : E) : E :=
  let J := ODE.rosenbrockJacobian F uₙ
  uₙ + h • phiSeries 1 (h • J) (F uₙ) +
    h • ∑ i : Fin s, (T.b i).eval (h • J) (T.stageDefect F h uₙ i)

/-- Definitional unfolding of `ExpRosenbrockTableau.step`. -/
theorem step_def {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (uₙ : E) :
    T.step F h uₙ =
      uₙ + h • phiSeries 1 (h • ODE.rosenbrockJacobian F uₙ) (F uₙ) +
        h • ∑ i : Fin s, (T.b i).eval (h • ODE.rosenbrockJacobian F uₙ)
          (T.stageDefect F h uₙ i) := rfl

/-- At zero step size $h = 0$, the one-step map is the identity: `T.step F 0 uₙ = uₙ`. -/
@[simp, grind =]
theorem step_zero_step {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (uₙ : E) :
    T.step F 0 uₙ = uₙ := by
  rw [step_def]
  simp

/-- Discrete trajectory generated by iterating `T.step F h` from initial state $u_0$. -/
noncomputable def trajectory {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ)
    (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 => T.step F h (T.trajectory F h u₀ n)

/-- Base step $n = 0$ of `ExpRosenbrockTableau.trajectory`. -/
@[simp, grind =]
theorem trajectory_zero {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (u₀ : E) :
    T.trajectory F h u₀ 0 = u₀ := rfl

/-- Recursive step $n + 1$ of `ExpRosenbrockTableau.trajectory`. -/
@[simp, grind =]
theorem trajectory_succ {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (u₀ : E)
    (n : ℕ) :
    T.trajectory F h u₀ (n + 1) = T.step F h (T.trajectory F h u₀ n) := rfl

end Evolution

/-! ### 3. Quadrature Equivalence and Affine/Linear Exactness -/

section QuadratureAndExactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Exponential Rosenbrock–Euler quadrature equivalence**: on any real Banach space,
$u_n + \tau \varphi_1(\tau J_n) F(u_n) = \exp(\tau J_n) u_n + \tau \varphi_1(\tau J_n) N_n(u_n)$. -/
theorem _root_.NumericalAnalysis.rosenbrock_euler_quadrature_eq (F : E → E) (τ : ℝ) (uₙ : E) :
    uₙ + τ • phiSeries 1 (τ • ODE.rosenbrockJacobian F uₙ) (F uₙ) =
      NormedSpace.exp (τ • ODE.rosenbrockJacobian F uₙ) uₙ +
        τ • phiSeries 1 (τ • ODE.rosenbrockJacobian F uₙ) (ODE.rosenbrockRemainder F uₙ uₙ) := by
  set J := ODE.rosenbrockJacobian F uₙ
  have hsplit : F uₙ = J uₙ + ODE.rosenbrockRemainder F uₙ uₙ := ODE.rosenbrock_split F uₙ uₙ
  have hrec := phiSeries_succ_apply_smul J 0 τ uₙ
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, phiSeries_zero] at hrec
  rw [map_smul] at hrec
  rw [hsplit, map_add, smul_add, ← add_assoc, hrec, add_sub_cancel]

/-- **Completed-weight quadrature equivalence for internal stages**:
reexpressing $U_{n,i}$ with completed initial weight
$a_{i,0}^{\mathrm{quad}}(h J_n) \coloneqq c_i \varphi_1(c_i h J_n) - \sum_{j < i} a_{ij}(h J_n)$
recovers the Duhamel quadrature formulation
$U_{n,i} = \exp(c_i h J_n) u_n + h a_{i,0}^{\mathrm{quad}}(h J_n) N_n(u_n)
  + h \sum_{j < i} a_{ij}(h J_n) N_n(U_{n,j})$. -/
theorem stage_eq_quadrature {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (uₙ : E)
    (i : Fin s) :
    T.stage F h uₙ i =
      NormedSpace.exp ((T.c i * h) • ODE.rosenbrockJacobian F uₙ) uₙ +
        h • ((T.c i • phiSeries 1 ((T.c i * h) • ODE.rosenbrockJacobian F uₙ) -
          ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
            (T.a i j).eval (h • ODE.rosenbrockJacobian F uₙ) else 0)
              (ODE.rosenbrockRemainder F uₙ uₙ)) +
        h • ∑ j : Fin s,
          if (j : ℕ) < (i : ℕ) then
            (T.a i j).eval (h • ODE.rosenbrockJacobian F uₙ)
              (ODE.rosenbrockRemainder F uₙ (T.stage F h uₙ j))
          else 0 := by
  set J := ODE.rosenbrockJacobian F uₙ
  set N := ODE.rosenbrockRemainder F uₙ
  rw [T.stage_eq, rosenbrock_euler_quadrature_eq F (T.c i * h) uₙ]
  have hsum :
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          (T.a i j).eval (h • J) (T.stageDefect F h uₙ j) else 0) =
        (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          (T.a i j).eval (h • J) (N (T.stage F h uₙ j)) else 0) -
        (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          (T.a i j).eval (h • J) else 0) (N uₙ) := by
    rw [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [stageDefect_def, map_sub]
    · simp
  rw [hsum, smul_sub, sub_apply, smul_apply, smul_sub, smul_smul, mul_comm h (T.c i)]
  abel

/-- **Completed-weight quadrature equivalence for the one-step map**:
reexpressing $u_{n+1}$ with completed initial weight
$b_0^{\mathrm{quad}}(h J_n) \coloneqq \varphi_1(h J_n) - \sum_{i} b_i(h J_n)$ recovers the
Duhamel quadrature formulation
$u_{n+1} = \exp(h J_n) u_n + h b_0^{\mathrm{quad}}(h J_n) N_n(u_n)
  + h \sum_i b_i(h J_n) N_n(U_{n,i})$. -/
theorem step_eq_quadrature {s : ℕ} (T : ExpRosenbrockTableau s) (F : E → E) (h : ℝ) (uₙ : E) :
    T.step F h uₙ =
      NormedSpace.exp (h • ODE.rosenbrockJacobian F uₙ) uₙ +
        h • ((phiSeries 1 (h • ODE.rosenbrockJacobian F uₙ) -
          ∑ i : Fin s, (T.b i).eval (h • ODE.rosenbrockJacobian F uₙ))
            (ODE.rosenbrockRemainder F uₙ uₙ)) +
        h • ∑ i : Fin s, (T.b i).eval (h • ODE.rosenbrockJacobian F uₙ)
          (ODE.rosenbrockRemainder F uₙ (T.stage F h uₙ i)) := by
  set J := ODE.rosenbrockJacobian F uₙ
  set N := ODE.rosenbrockRemainder F uₙ
  rw [T.step_def, rosenbrock_euler_quadrature_eq F h uₙ]
  have hsum :
      (∑ i : Fin s, (T.b i).eval (h • J) (T.stageDefect F h uₙ i)) =
        (∑ i : Fin s, (T.b i).eval (h • J) (N (T.stage F h uₙ i))) -
        (∑ i : Fin s, (T.b i).eval (h • J)) (N uₙ) := by
    rw [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stageDefect_def, map_sub]
  rw [hsum, smul_sub, sub_apply, smul_sub]
  abel

/-- **Exactness on affine Banach-space ODEs**: every exponential Rosenbrock tableau integrates the
affine field $F(u) = L u + d$ ($L \in \mathcal{L}(E)$, $d \in E$) exactly in a single step:
$u_{n+1} = \exp(h L) u_n + h \varphi_1(h L) d$. -/
theorem step_affine_eq_exact {s : ℕ} (T : ExpRosenbrockTableau s) (L : E →L[ℝ] E) (d : E)
    (h : ℝ) (uₙ : E) :
    T.step (fun u ↦ L u + d) h uₙ =
      NormedSpace.exp (h • L) uₙ + h • phiSeries 1 (h • L) d := by
  have hJ : ODE.rosenbrockJacobian (fun u ↦ L u + d) uₙ = L := by
    rw [ODE.rosenbrockJacobian_add_clm L (differentiableAt_const d), ODE.rosenbrockJacobian_const,
      add_zero]
  have hN : ∀ v : E, ODE.rosenbrockRemainder (fun u ↦ L u + d) uₙ v = d := fun v ↦ by
    rw [ODE.rosenbrockRemainder_add_clm L (differentiableAt_const d), ODE.rosenbrockRemainder_const]
  have hD : ∀ i : Fin s, T.stageDefect (fun u ↦ L u + d) h uₙ i = 0 := fun i ↦ by
    rw [stageDefect_def, hN, hN, sub_self]
  rw [T.step_def, rosenbrock_euler_quadrature_eq (fun u ↦ L u + d) h uₙ, hJ, hN]
  simp [hD]

/-- **Exactness on homogeneous linear Banach-space ODEs**: every exponential Rosenbrock tableau
integrates $F(u) = L u$ ($L \in \mathcal{L}(E)$) exactly: $u_{n+1} = \exp(h L) u_n$. -/
theorem step_clm_eq_exp {s : ℕ} (T : ExpRosenbrockTableau s) (L : E →L[ℝ] E) (h : ℝ) (uₙ : E) :
    T.step (fun u ↦ L u) h uₙ = NormedSpace.exp (h • L) uₙ := by
  simpa using T.step_affine_eq_exact L 0 h uₙ

end QuadratureAndExactness

end ExpRosenbrockTableau

/-! ### 4. Canonical Exponential Rosenbrock Tableaux -/

/-- One-stage second-order exponential Rosenbrock–Euler tableau (`EPI2`): $c = [0]$, $a = 0$,
$b = 0$. -/
def rosenbrockEulerTableau : ExpRosenbrockTableau 1 where
  c := ![0]
  a := fun _ _ ↦ 0
  b := ![0]

/-- Two-stage fourth-order (weak stiff order 4, strong stiff order 3) superconvergent tableau
`exprb42`: $c = [0, \frac{3}{4}]$, $a = 0$, $b_1(Z) = \frac{32}{9}\varphi_3(Z)$. -/
noncomputable def exprb42Tableau : ExpRosenbrockTableau 2 where
  c := ![0, 3 / 4]
  a := fun _ _ ↦ 0
  b := ![0, PhiWeight.phi (32 / 9) 3]

/-- Three-stage parallel fourth-order (strong stiff order 4) tableau `pexprb43`:
$c = [0, \frac{1}{2}, 1]$, $a = 0$, $b_1(Z) = 16\varphi_3(Z) - 48\varphi_4(Z)$,
$b_2(Z) = -2\varphi_3(Z) + 12\varphi_4(Z)$. -/
noncomputable def pexprb43Tableau : ExpRosenbrockTableau 3 where
  c := ![0, 1 / 2, 1]
  a := fun _ _ ↦ 0
  b := ![0,
    PhiWeight.phi 16 3 + PhiWeight.phi (-48) 4,
    PhiWeight.phi (-2) 3 + PhiWeight.phi 12 4]

/-- Three-stage fifth-order (weak stiff order 5, strong stiff order 4) superconvergent tableau
`exprb53`: $c = [0, \frac{1}{2}, \frac{9}{10}]$,
$a_{2,1}(Z) = \frac{27}{25}\varphi_3(\frac{1}{2} Z) + \frac{729}{125}\varphi_3(\frac{9}{10} Z)$,
$b_1(Z) = 18\varphi_3(Z) - 60\varphi_4(Z)$,
$b_2(Z) = -\frac{250}{81}\varphi_3(Z) + \frac{500}{27}\varphi_4(Z)$. -/
noncomputable def exprb53Tableau : ExpRosenbrockTableau 3 where
  c := ![0, 1 / 2, 9 / 10]
  a := fun i j ↦
    if i = 2 ∧ j = 1 then
      PhiWeight.phi (27 / 25) 3 (1 / 2) + PhiWeight.phi (729 / 125) 3 (9 / 10)
    else 0
  b := ![0,
    PhiWeight.phi 18 3 + PhiWeight.phi (-60) 4,
    PhiWeight.phi (-(250 / 81)) 3 + PhiWeight.phi (500 / 27) 4]

@[simp, grind =] theorem rosenbrockEulerTableau_c_zero : rosenbrockEulerTableau.c 0 = 0 := rfl

@[simp, grind =] theorem rosenbrockEulerTableau_a (i j : Fin 1) :
    rosenbrockEulerTableau.a i j = 0 := rfl

@[simp, grind =] theorem rosenbrockEulerTableau_b_zero : rosenbrockEulerTableau.b 0 = 0 := rfl

@[simp, grind =] theorem exprb42Tableau_c_zero : exprb42Tableau.c 0 = 0 := rfl

@[simp, grind =] theorem exprb42Tableau_c_one : exprb42Tableau.c 1 = 3 / 4 := rfl

@[simp, grind =] theorem exprb42Tableau_a (i j : Fin 2) : exprb42Tableau.a i j = 0 := rfl

@[simp, grind =] theorem exprb42Tableau_b_zero : exprb42Tableau.b 0 = 0 := rfl

@[simp, grind =] theorem exprb42Tableau_b_one :
    exprb42Tableau.b 1 = PhiWeight.phi (32 / 9) 3 := rfl

@[simp, grind =] theorem pexprb43Tableau_c_zero : pexprb43Tableau.c 0 = 0 := rfl

@[simp, grind =] theorem pexprb43Tableau_c_one : pexprb43Tableau.c 1 = 1 / 2 := rfl

@[simp, grind =] theorem pexprb43Tableau_c_two : pexprb43Tableau.c 2 = 1 := rfl

@[simp, grind =] theorem pexprb43Tableau_a (i j : Fin 3) : pexprb43Tableau.a i j = 0 := rfl

@[simp, grind =] theorem pexprb43Tableau_b_zero : pexprb43Tableau.b 0 = 0 := rfl

@[simp, grind =] theorem pexprb43Tableau_b_one :
    pexprb43Tableau.b 1 = PhiWeight.phi 16 3 + PhiWeight.phi (-48) 4 := rfl

@[simp, grind =] theorem pexprb43Tableau_b_two :
    pexprb43Tableau.b 2 = PhiWeight.phi (-2) 3 + PhiWeight.phi 12 4 := rfl

@[simp, grind =] theorem exprb53Tableau_c_zero : exprb53Tableau.c 0 = 0 := rfl

@[simp, grind =] theorem exprb53Tableau_c_one : exprb53Tableau.c 1 = 1 / 2 := rfl

@[simp, grind =] theorem exprb53Tableau_c_two : exprb53Tableau.c 2 = 9 / 10 := rfl

@[simp, grind =] theorem exprb53Tableau_a_two_one :
    exprb53Tableau.a 2 1 =
      PhiWeight.phi (27 / 25) 3 (1 / 2) + PhiWeight.phi (729 / 125) 3 (9 / 10) := rfl

@[simp, grind =] theorem exprb53Tableau_a_of_ne {i j : Fin 3} (h : ¬ (i = 2 ∧ j = 1)) :
    exprb53Tableau.a i j = 0 := by simp [exprb53Tableau, h]

@[simp, grind =] theorem exprb53Tableau_b_zero : exprb53Tableau.b 0 = 0 := rfl

@[simp, grind =] theorem exprb53Tableau_b_one :
    exprb53Tableau.b 1 = PhiWeight.phi 18 3 + PhiWeight.phi (-60) 4 := rfl

@[simp, grind =] theorem exprb53Tableau_b_two :
    exprb53Tableau.b 2 = PhiWeight.phi (-(250 / 81)) 3 + PhiWeight.phi (500 / 27) 4 := rfl

theorem rosenbrockEulerTableau_isExplicit : rosenbrockEulerTableau.IsExplicit :=
  ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem exprb42Tableau_isExplicit : exprb42Tableau.IsExplicit := ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem pexprb43Tableau_isExplicit : pexprb43Tableau.IsExplicit := ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem exprb53Tableau_isExplicit : exprb53Tableau.IsExplicit := by
  refine ⟨fun i j hij ↦ ?_, fun _ ↦ rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all [exprb53Tableau]

theorem rosenbrockEulerTableau_hasNonnegScales : rosenbrockEulerTableau.HasNonnegScales :=
  ⟨fun _ _ ↦ PhiWeight.hasNonnegScales_zero, fun i ↦ by
    fin_cases i; exact PhiWeight.hasNonnegScales_zero⟩

theorem exprb42Tableau_hasNonnegScales : exprb42Tableau.HasNonnegScales := by
  refine ⟨fun _ _ ↦ PhiWeight.hasNonnegScales_zero, fun i ↦ ?_⟩
  fin_cases i
  · exact PhiWeight.hasNonnegScales_zero
  · exact PhiWeight.hasNonnegScales_phi zero_le_one

theorem pexprb43Tableau_hasNonnegScales : pexprb43Tableau.HasNonnegScales := by
  refine ⟨fun _ _ ↦ PhiWeight.hasNonnegScales_zero, fun i ↦ ?_⟩
  fin_cases i
  · exact PhiWeight.hasNonnegScales_zero
  · exact PhiWeight.hasNonnegScales_add (PhiWeight.hasNonnegScales_phi zero_le_one)
      (PhiWeight.hasNonnegScales_phi zero_le_one)
  · exact PhiWeight.hasNonnegScales_add (PhiWeight.hasNonnegScales_phi zero_le_one)
      (PhiWeight.hasNonnegScales_phi zero_le_one)

theorem exprb53Tableau_hasNonnegScales : exprb53Tableau.HasNonnegScales := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp [exprb53Tableau]
    split_ifs
    · exact PhiWeight.hasNonnegScales_add (PhiWeight.hasNonnegScales_phi (by norm_num))
        (PhiWeight.hasNonnegScales_phi (by norm_num))
    · exact PhiWeight.hasNonnegScales_zero
  · fin_cases i
    · exact PhiWeight.hasNonnegScales_zero
    · exact PhiWeight.hasNonnegScales_add (PhiWeight.hasNonnegScales_phi zero_le_one)
        (PhiWeight.hasNonnegScales_phi zero_le_one)
    · exact PhiWeight.hasNonnegScales_add (PhiWeight.hasNonnegScales_phi zero_le_one)
        (PhiWeight.hasNonnegScales_phi zero_le_one)

section CanonicalFormulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit one-step formula for the exponential Rosenbrock–Euler method (`EPI2`):
$u_{n+1} = u_n + h \varphi_1(h J_n) F(u_n)$. -/
theorem rosenbrockEulerTableau_step (F : E → E) (h : ℝ) (uₙ : E) :
    rosenbrockEulerTableau.step F h uₙ =
      uₙ + h • phiSeries 1 (h • ODE.rosenbrockJacobian F uₙ) (F uₙ) := by
  rw [ExpRosenbrockTableau.step_def, Fin.sum_univ_one]; simp

/-- Exact stage 2 (`index 1`) formula for `exprb42`:
$U_{n,2} = u_n + \frac{3}{4} h \varphi_1(\frac{3}{4} h J_n) F(u_n)$. -/
theorem exprb42Tableau_stage_one (F : E → E) (h : ℝ) (uₙ : E) :
    exprb42Tableau.stage F h uₙ 1 =
      uₙ + ((3 / 4 : ℝ) * h) • phiSeries 1 (((3 / 4 : ℝ) * h) • ODE.rosenbrockJacobian F uₙ)
        (F uₙ) := by
  rw [ExpRosenbrockTableau.stage_eq, Fin.sum_univ_two]; simp

/-- Exact one-step formula for `exprb42`:
$u_{n+1} = u_n + h \varphi_1(h J_n) F(u_n)
  + \frac{32}{9} h \varphi_3(h J_n)(N_n(U_{n,2}) - N_n(u_n))$. -/
theorem exprb42Tableau_step (F : E → E) (h : ℝ) (uₙ : E) :
    exprb42Tableau.step F h uₙ =
      uₙ + h • phiSeries 1 (h • ODE.rosenbrockJacobian F uₙ) (F uₙ) +
        h • ((32 / 9 : ℝ) • phiSeries 3 (h • ODE.rosenbrockJacobian F uₙ)
          (ODE.rosenbrockRemainder F uₙ (exprb42Tableau.stage F h uₙ 1) -
            ODE.rosenbrockRemainder F uₙ uₙ)) := by
  rw [ExpRosenbrockTableau.step_def, Fin.sum_univ_two]
  simp [ExpRosenbrockTableau.stageDefect_def]

/-- Exact stage 2 (`index 1`) formula for `pexprb43`:
$U_{n,2} = u_n + \frac{1}{2} h \varphi_1(\frac{1}{2} h J_n) F(u_n)$. -/
theorem pexprb43Tableau_stage_one (F : E → E) (h : ℝ) (uₙ : E) :
    pexprb43Tableau.stage F h uₙ 1 =
      uₙ + ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • ODE.rosenbrockJacobian F uₙ)
        (F uₙ) := by
  rw [ExpRosenbrockTableau.stage_eq, Fin.sum_univ_three]; simp

/-- Exact stage 3 (`index 2`) formula for `pexprb43`, confirming stage parallelism ($U_{n,3}$ is
independent of $U_{n,2}$): $U_{n,3} = u_n + h \varphi_1(h J_n) F(u_n)$. -/
theorem pexprb43Tableau_stage_two (F : E → E) (h : ℝ) (uₙ : E) :
    pexprb43Tableau.stage F h uₙ 2 =
      uₙ + h • phiSeries 1 (h • ODE.rosenbrockJacobian F uₙ) (F uₙ) := by
  rw [ExpRosenbrockTableau.stage_eq, Fin.sum_univ_three]; simp

/-- Exact one-step formula for `pexprb43`:
$u_{n+1} = u_n + h \varphi_1(h J_n) F(u_n) + h \varphi_3(h J_n)(16 D_{n,2} - 2 D_{n,3})
  + h \varphi_4(h J_n)(-48 D_{n,2} + 12 D_{n,3})$. -/
theorem pexprb43Tableau_step (F : E → E) (h : ℝ) (uₙ : E) :
    let J := ODE.rosenbrockJacobian F uₙ
    let D₁ := pexprb43Tableau.stageDefect F h uₙ 1
    let D₂ := pexprb43Tableau.stageDefect F h uₙ 2
    pexprb43Tableau.step F h uₙ =
      uₙ + h • phiSeries 1 (h • J) (F uₙ) +
        h • phiSeries 3 (h • J) ((16 : ℝ) • D₁ - (2 : ℝ) • D₂) +
        h • phiSeries 4 (h • J) ((-48 : ℝ) • D₁ + (12 : ℝ) • D₂) := by
  dsimp only
  rw [ExpRosenbrockTableau.step_def, Fin.sum_univ_three]
  simp only [pexprb43Tableau_b_zero, pexprb43Tableau_b_one, pexprb43Tableau_b_two,
    PhiWeight.eval_zero, PhiWeight.eval_add, PhiWeight.eval_phi, one_smul, zero_apply,
    add_apply, smul_apply, neg_apply, zero_add, map_sub, map_add, map_smul, smul_add, smul_sub,
    neg_smul, smul_neg, map_neg]
  abel

/-- Exact stage 2 (`index 1`) formula for `exprb53`:
$U_{n,2} = u_n + \frac{1}{2} h \varphi_1(\frac{1}{2} h J_n) F(u_n)$. -/
theorem exprb53Tableau_stage_one (F : E → E) (h : ℝ) (uₙ : E) :
    exprb53Tableau.stage F h uₙ 1 =
      uₙ + ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • ODE.rosenbrockJacobian F uₙ)
        (F uₙ) := by
  rw [ExpRosenbrockTableau.stage_eq, Fin.sum_univ_three]; simp

/-- Exact stage 3 (`index 2`) formula for `exprb53`:
$U_{n,3} = u_n + \frac{9}{10} h \varphi_1(\frac{9}{10} h J_n) F(u_n)
  + h \frac{27}{25} \varphi_3(\frac{1}{2} h J_n) D_{n,2}
  + h \frac{729}{125} \varphi_3(\frac{9}{10} h J_n) D_{n,2}$. -/
theorem exprb53Tableau_stage_two (F : E → E) (h : ℝ) (uₙ : E) :
    let J := ODE.rosenbrockJacobian F uₙ
    let D₁ := exprb53Tableau.stageDefect F h uₙ 1
    exprb53Tableau.stage F h uₙ 2 =
      uₙ + ((9 / 10 : ℝ) * h) • phiSeries 1 (((9 / 10 : ℝ) * h) • J) (F uₙ) +
        h • ((27 / 25 : ℝ) • phiSeries 3 (((1 / 2 : ℝ) * h) • J) D₁) +
        h • ((729 / 125 : ℝ) • phiSeries 3 (((9 / 10 : ℝ) * h) • J) D₁) := by
  dsimp only
  rw [ExpRosenbrockTableau.stage_eq, Fin.sum_univ_three]
  simp only [exprb53Tableau_c_two, exprb53Tableau_a_two_one,
    exprb53Tableau_a_of_ne (i := 2) (j := 0) (by decide), Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.zero_lt_two, Nat.one_lt_two, lt_self_iff_false, ↓reduceIte, PhiWeight.eval_zero,
    PhiWeight.eval_add, PhiWeight.eval_phi, zero_apply, add_apply, smul_apply, zero_add, add_zero,
    smul_add, smul_smul, add_assoc]

/-- Exact one-step formula for `exprb53`:
$u_{n+1} = u_n + h \varphi_1(h J_n) F(u_n)
  + h \varphi_3(h J_n)(18 D_{n,2} - \frac{250}{81} D_{n,3})
  + h \varphi_4(h J_n)(-60 D_{n,2} + \frac{500}{27} D_{n,3})$. -/
theorem exprb53Tableau_step (F : E → E) (h : ℝ) (uₙ : E) :
    let J := ODE.rosenbrockJacobian F uₙ
    let D₁ := exprb53Tableau.stageDefect F h uₙ 1
    let D₂ := exprb53Tableau.stageDefect F h uₙ 2
    exprb53Tableau.step F h uₙ =
      uₙ + h • phiSeries 1 (h • J) (F uₙ) +
        h • phiSeries 3 (h • J) ((18 : ℝ) • D₁ - (250 / 81 : ℝ) • D₂) +
        h • phiSeries 4 (h • J) ((-60 : ℝ) • D₁ + (500 / 27 : ℝ) • D₂) := by
  dsimp only
  rw [ExpRosenbrockTableau.step_def, Fin.sum_univ_three]
  simp only [exprb53Tableau_b_zero, exprb53Tableau_b_one, exprb53Tableau_b_two,
    PhiWeight.eval_zero, PhiWeight.eval_add, PhiWeight.eval_phi, one_smul, zero_apply,
    add_apply, smul_apply, neg_apply, zero_add, map_sub, map_add, map_smul, smul_add, smul_sub,
    neg_smul, smul_neg, map_neg]
  abel

end CanonicalFormulas

/-! ### 5. Two-Step Exponential Multistep Method `epi3` -/

section Epi3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Backward-step nonlinear remainder for the two-step exponential multistep scheme `epi3`:
$R_{n-1} = F(u_{n-1}) - F(u_n) - J_n (u_{n-1} - u_n)$. -/
noncomputable def epi3Remainder (F : E → E) (uₙ uprev : E) : E :=
  F uprev - F uₙ - ODE.rosenbrockJacobian F uₙ (uprev - uₙ)

/-- Definitional unfolding of `epi3Remainder`. -/
theorem epi3Remainder_def (F : E → E) (uₙ uprev : E) :
    epi3Remainder F uₙ uprev = F uprev - F uₙ - ODE.rosenbrockJacobian F uₙ (uprev - uₙ) := rfl

/-- Exact identity relating `epi3Remainder` to the dynamic Rosenbrock remainder increment:
$R_{n-1} = N_n(u_{n-1}) - N_n(u_n)$. -/
theorem epi3Remainder_eq_rosenbrockRemainder_sub (F : E → E) (uₙ uprev : E) :
    epi3Remainder F uₙ uprev =
      ODE.rosenbrockRemainder F uₙ uprev - ODE.rosenbrockRemainder F uₙ uₙ := by
  rw [epi3Remainder_def, ODE.rosenbrockRemainder_def, ODE.rosenbrockRemainder_def, map_sub]; abel

/-- One step of the classical third-order two-step exponential multistep scheme `epi3`:
$u_{n+1} = u_n + h \varphi_1(h J_n) F(u_n) + \frac{2}{3} h \varphi_2(h J_n) R_{n-1}$. -/
noncomputable def epi3Step (F : E → E) (h : ℝ) (uₙ uprev : E) : E :=
  let J := ODE.rosenbrockJacobian F uₙ
  uₙ + h • phiSeries 1 (h • J) (F uₙ) +
    ((2 / 3 : ℝ) * h) • phiSeries 2 (h • J) (epi3Remainder F uₙ uprev)

/-- Definitional unfolding of `epi3Step`. -/
theorem epi3Step_def (F : E → E) (h : ℝ) (uₙ uprev : E) :
    epi3Step F h uₙ uprev =
      uₙ + h • phiSeries 1 (h • ODE.rosenbrockJacobian F uₙ) (F uₙ) +
        ((2 / 3 : ℝ) * h) • phiSeries 2 (h • ODE.rosenbrockJacobian F uₙ)
          (epi3Remainder F uₙ uprev) := rfl

@[simp, grind =] theorem epi3Step_zero_step (F : E → E) (uₙ uprev : E) :
    epi3Step F 0 uₙ uprev = uₙ := by rw [epi3Step_def]; simp

/-- Two-step discrete trajectory of `epi3` initialized with $u_0$ and $u_1$. -/
noncomputable def epi3Trajectory (F : E → E) (h : ℝ) (u₀ u₁ : E) : ℕ → E
  | 0 => u₀
  | 1 => u₁
  | n + 2 => epi3Step F h (epi3Trajectory F h u₀ u₁ (n + 1)) (epi3Trajectory F h u₀ u₁ n)

@[simp, grind =] theorem epi3Trajectory_zero (F : E → E) (h : ℝ) (u₀ u₁ : E) :
    epi3Trajectory F h u₀ u₁ 0 = u₀ := rfl

@[simp, grind =] theorem epi3Trajectory_one (F : E → E) (h : ℝ) (u₀ u₁ : E) :
    epi3Trajectory F h u₀ u₁ 1 = u₁ := rfl

@[simp, grind =] theorem epi3Trajectory_succ_succ (F : E → E) (h : ℝ) (u₀ u₁ : E) (n : ℕ) :
    epi3Trajectory F h u₀ u₁ (n + 2) =
      epi3Step F h (epi3Trajectory F h u₀ u₁ (n + 1)) (epi3Trajectory F h u₀ u₁ n) := rfl

/-- `epi3` trajectory initialized from a single state $u_0$ using one step of exponential
Rosenbrock–Euler (`EPI2`) to generate $u_1$. -/
noncomputable def epi3WithEpi2Startup (F : E → E) (h : ℝ) (u₀ : E) : ℕ → E :=
  epi3Trajectory F h u₀ (rosenbrockEulerTableau.step F h u₀)

/-- Definitional unfolding of `epi3WithEpi2Startup`. -/
theorem epi3WithEpi2Startup_def (F : E → E) (h : ℝ) (u₀ : E) :
    epi3WithEpi2Startup F h u₀ =
      epi3Trajectory F h u₀ (rosenbrockEulerTableau.step F h u₀) := rfl

@[simp, grind =] theorem epi3WithEpi2Startup_zero (F : E → E) (h : ℝ) (u₀ : E) :
    epi3WithEpi2Startup F h u₀ 0 = u₀ := rfl

@[simp, grind =] theorem epi3WithEpi2Startup_one (F : E → E) (h : ℝ) (u₀ : E) :
    epi3WithEpi2Startup F h u₀ 1 = rosenbrockEulerTableau.step F h u₀ := rfl

/-- Exactness of `epi3Step` on affine Banach-space ODEs $F(u) = L u + d$: the backward remainder
$R_{n-1}$ vanishes identically, leaving $u_{n+1} = \exp(h L) u_n + h \varphi_1(h L) d$. -/
theorem epi3Step_affine_eq_exact [CompleteSpace E] (L : E →L[ℝ] E) (d : E) (h : ℝ) (uₙ uprev : E) :
    epi3Step (fun u ↦ L u + d) h uₙ uprev =
      NormedSpace.exp (h • L) uₙ + h • phiSeries 1 (h • L) d := by
  have hJ : ODE.rosenbrockJacobian (fun u ↦ L u + d) uₙ = L := by
    rw [ODE.rosenbrockJacobian_add_clm L (differentiableAt_const d), ODE.rosenbrockJacobian_const,
      add_zero]
  have hN : ∀ v : E, ODE.rosenbrockRemainder (fun u ↦ L u + d) uₙ v = d := fun v ↦ by
    rw [ODE.rosenbrockRemainder_add_clm L (differentiableAt_const d), ODE.rosenbrockRemainder_const]
  rw [epi3Step_def, epi3Remainder_eq_rosenbrockRemainder_sub, hN, hN, sub_self, map_zero,
    smul_zero, add_zero, rosenbrock_euler_quadrature_eq, hJ, hN]

end Epi3

/-! ### 6. Non-Vacuity and Separation Witnesses -/

/-- Non-vacuity witness: `exprb42Tableau` is an explicit tableau whose weights have nonnegative
argument scales. -/
theorem exists_isExplicit_expRosenbrockTableau :
    ∃ T : ExpRosenbrockTableau 2, T.IsExplicit ∧ T.HasNonnegScales :=
  ⟨exprb42Tableau, exprb42Tableau_isExplicit, exprb42Tableau_hasNonnegScales⟩

/-- Negative witness: there exists a 2-stage tableau failing `ExpRosenbrockTableau.IsExplicit`. -/
theorem exists_not_isExplicit_expRosenbrockTableau :
    ∃ T : ExpRosenbrockTableau 2, ¬ T.IsExplicit := by
  refine ⟨⟨![1, 0], fun _ _ ↦ 0, fun _ ↦ 0⟩, fun h ↦ ?_⟩
  have h0 := h.2 (by omega)
  norm_num at h0

/-- Non-vacuity witness for `PhiWeight.HasNonnegScales`: there exist both a weight with
nonnegative scales and a weight violating `HasNonnegScales`. -/
theorem exists_phiWeight_hasNonnegScales_and_not :
    (∃ w : PhiWeight, w.HasNonnegScales) ∧ (∃ w : PhiWeight, ¬ w.HasNonnegScales) := by
  refine ⟨⟨PhiWeight.phi 1 1 1, PhiWeight.hasNonnegScales_phi zero_le_one⟩,
    ⟨PhiWeight.phi 1 1 (-1), fun h ↦ ?_⟩⟩
  have hle := h (1, 1, -1) (by simp)
  norm_num at hle

end NumericalAnalysis
