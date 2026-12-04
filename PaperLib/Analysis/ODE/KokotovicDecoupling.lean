module

public import PaperLib.Analysis.ODE.KokotovicTransform
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.ODE.Wronskian

import PaperLib.Analysis.ODE.SylvesterUpperDecoupling
import PaperLib.Analysis.ODE.UniformLinearStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kokotović Triangular Decoupling and Two-Timescale LTV Exponential Stability

Two-timescale singular-perturbation theory of Kokotović, Khalil, and O'Reilly (1999, Chapter 5) for
linear time-varying (LTV) differential systems
$\dot x(t) = A(t) x(t) + B(t) z(t)$, $\varepsilon \dot z(t) = C(t) x(t) + D(t) z(t)$ on
$[t_0, +\infty)$:

1. **Predicates (`ODE.IsUniformHurwitzOn`, `ODE.HasBoundedC1BlocksOn`,
   `ODE.IsUniformlyAsymptoticallyStableLTVOn`, `ODE.IsUniformlyExponentiallyStableLTVOn`)**:
   uniform Hurwitz spectral gap $\mathrm{Re}\,\lambda(D(t)) \le -c_1 < 0$, bounded $C^1$ block
   derivatives, and uniform asymptotic / exponential stability on $[t_0, +\infty)$, together with
   links to `Matrix.IsHurwitzStable` and `TauCeti.linearPropagator`.
2. **Differential Sylvester decoupling and LTV stability theorems
   (`ODE.kokotovic_exists_decoupling`, `ODE.kokotovic_ltv_exponential_stability`)**:
   unconditional proofs under standard Lean axioms of Kokotović–Khalil–O'Reilly (1999), Chapter 5,
   Theorems 3.1 and 4.1 (and their $[0, +\infty)$ specializations `_atZero`), assembling lower and
   upper differential Sylvester contraction (`PaperLib.Analysis.ODE.SylvesterLowerDecoupling`,
   `PaperLib.Analysis.ODE.SylvesterUpperDecoupling`), reduced-system uniform exponential
   stability (`PaperLib.Analysis.ODE.UniformLinearStability`), fast-propagator decay
   (`PaperLib.Analysis.ODE.UniformHurwitzPropagator`), and variation-of-constants Grönwall
   estimates in decoupled coordinates.
3. **Constant base case and sharpness counterexamples**:
   unconditional decoupled constant-block base case (`ODE.kokotovic_exists_decoupling_const`) and
   explicit $2 \times 2$ counterexamples refuting uniform exponential stability when either the
   fast Hurwitz gap (`ODE.kokotovic_not_exp_stable_of_fast_unstable`) or slow uniform asymptotic
   stability (`ODE.kokotovic_not_exp_stable_of_slow_unstable`) is omitted.
-/

public section

open Filter Function Matrix Polynomial Set
open PaperLib.Optimization (rectToEuclideanCLM rectToEuclideanCLM_apply norm_rectToEuclideanCLM)
open scoped Matrix.Norms.L2Operator Topology

namespace ODE

/-! ### 1. Uniform Hurwitz Gap, Bounded $C^1$ Blocks, and LTV Stability Predicates -/

section DefsAndBasic

/-- A matrix family $D : \mathbb{R} \to M_I(\mathbb{R})$ has a **uniform Hurwitz spectral gap** on
$[t_0, +\infty)$ if there exists $c_1 > 0$ such that every complex root $z$ of the characteristic
polynomial of $D(t)$ satisfies $\mathrm{Re}\,z \le -c_1$ for all $t \ge t_0$. -/
def IsUniformHurwitzOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℝ → Matrix ι ι ℝ) (t₀ : ℝ) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t ∈ Ici t₀, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -c₁

theorem isUniformHurwitzOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℝ → Matrix ι ι ℝ) (t₀ : ℝ) :
    IsUniformHurwitzOn D t₀ ↔
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t ∈ Ici t₀, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -c₁ :=
  Iff.rfl

@[simp, grind =]
theorem isUniformHurwitzOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ → Matrix ι ι ℝ} {t₀ : ℝ} :
    IsUniformHurwitzOn D t₀ ↔
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t ∈ Ici t₀, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -c₁ :=
  Iff.rfl

/-- Pointwise Hurwitz stability of $D(t)$ from a uniform Hurwitz spectral gap on
$[t_0, +\infty)$. -/
theorem IsUniformHurwitzOn.isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ → Matrix ι ι ℝ} {t₀ t : ℝ} (hD : IsUniformHurwitzOn D t₀) (ht : t ∈ Ici t₀) :
    (D t).IsHurwitzStable := by
  obtain ⟨c₁, hc₁, hgap⟩ := hD
  exact Matrix.isHurwitzStable_iff.mpr fun z hz ↦ (hgap t ht z hz).trans_lt (neg_lt_zero.mpr hc₁)

/-- Pointwise nonsingularity of $D(t)$ from a uniform Hurwitz spectral gap on $[t_0, +\infty)$. -/
theorem IsUniformHurwitzOn.isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ → Matrix ι ι ℝ} {t₀ t : ℝ} (hD : IsUniformHurwitzOn D t₀) (ht : t ∈ Ici t₀) :
    IsUnit (D t).det :=
  (hD.isHurwitzStable ht).isUnit_det

/-- Every constant Hurwitz-stable matrix defines a family with uniform Hurwitz spectral gap on
$[t_0, +\infty)$. -/
theorem IsUniformHurwitzOn.of_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D₀ : Matrix ι ι ℝ} (hD₀ : D₀.IsHurwitzStable) (t₀ : ℝ) :
    IsUniformHurwitzOn (fun _ ↦ D₀) t₀ := by
  let P : ℂ[X] := (D₀.map (algebraMap ℝ ℂ)).charpoly
  let R : Finset ℂ := P.roots.toFinset
  by_cases hR : R.Nonempty
  · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := R.exists_max_image Complex.re hR
    have hz₀_root : P.eval z₀ = 0 :=
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz₀_mem)
    have hz₀_aeval : aeval z₀ D₀.charpoly = 0 := by
      rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
      exact hz₀_root
    have hz₀_neg : z₀.re < 0 := Matrix.isHurwitzStable_iff.mp hD₀ z₀ hz₀_aeval
    refine ⟨-z₀.re, neg_pos.mpr hz₀_neg, fun _ _ z hz ↦ ?_⟩
    rw [neg_neg]
    have hP_ne : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hz_eval : P.eval z = 0 := by
      dsimp only [P]
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      exact hz
    have hz_mem : z ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hz_eval)
    exact hz₀_max z hz_mem
  · refine ⟨1, one_pos, fun _ _ z hz ↦ ?_⟩
    exfalso
    apply hR
    have hP_ne : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hz_eval : P.eval z = 0 := by
      dsimp only [P]
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      exact hz
    exact ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hz_eval)⟩

/-- Block matrix families $(A, B, C, D)$ have **bounded $C^1$ derivatives** on $[t_0, +\infty)$
with derivative witnesses $(A', B', C', D')$ if $(A', B', C', D')$ are continuous on
$[t_0, +\infty)$, $(A, B, C, D)$ have within-derivatives $(A'(t), B'(t), C'(t), D'(t))$ on
$[t_0, +\infty)$ at every $t \ge t_0$, and all eight operator-norm families are uniformly bounded
on $[t_0, +\infty)$. -/
def HasBoundedC1BlocksOn {n_r n_f : ℕ}
    (A A' : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ)
    (B B' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ)
    (C C' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ)
    (D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ) (t₀ : ℝ) : Prop :=
  ContinuousOn A' (Ici t₀) ∧ ContinuousOn B' (Ici t₀) ∧
  ContinuousOn C' (Ici t₀) ∧ ContinuousOn D' (Ici t₀) ∧
  (∀ t ∈ Ici t₀, HasDerivWithinAt A (A' t) (Ici t₀) t ∧
    HasDerivWithinAt B (B' t) (Ici t₀) t ∧
    HasDerivWithinAt C (C' t) (Ici t₀) t ∧
    HasDerivWithinAt D (D' t) (Ici t₀) t) ∧
  ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ Ici t₀,
    ‖rectToEuclideanCLM (A t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (B t)‖ ≤ M₀ ∧
    ‖rectToEuclideanCLM (C t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (D t)‖ ≤ M₀ ∧
    ‖rectToEuclideanCLM (A' t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (B' t)‖ ≤ M₀ ∧
    ‖rectToEuclideanCLM (C' t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (D' t)‖ ≤ M₀

theorem hasBoundedC1BlocksOn_def {n_r n_f : ℕ}
    (A A' : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ)
    (B B' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ)
    (C C' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ)
    (D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ) (t₀ : ℝ) :
    HasBoundedC1BlocksOn A A' B B' C C' D D' t₀ ↔
      ContinuousOn A' (Ici t₀) ∧ ContinuousOn B' (Ici t₀) ∧
      ContinuousOn C' (Ici t₀) ∧ ContinuousOn D' (Ici t₀) ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt A (A' t) (Ici t₀) t ∧
        HasDerivWithinAt B (B' t) (Ici t₀) t ∧
        HasDerivWithinAt C (C' t) (Ici t₀) t ∧
        HasDerivWithinAt D (D' t) (Ici t₀) t) ∧
      ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ Ici t₀,
        ‖rectToEuclideanCLM (A t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (B t)‖ ≤ M₀ ∧
        ‖rectToEuclideanCLM (C t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (D t)‖ ≤ M₀ ∧
        ‖rectToEuclideanCLM (A' t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (B' t)‖ ≤ M₀ ∧
        ‖rectToEuclideanCLM (C' t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (D' t)‖ ≤ M₀ :=
  Iff.rfl

@[simp, grind =]
theorem hasBoundedC1BlocksOn_iff {n_r n_f : ℕ}
    {A A' : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B B' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {C C' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ : ℝ} :
    HasBoundedC1BlocksOn A A' B B' C C' D D' t₀ ↔
      ContinuousOn A' (Ici t₀) ∧ ContinuousOn B' (Ici t₀) ∧
      ContinuousOn C' (Ici t₀) ∧ ContinuousOn D' (Ici t₀) ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt A (A' t) (Ici t₀) t ∧
        HasDerivWithinAt B (B' t) (Ici t₀) t ∧
        HasDerivWithinAt C (C' t) (Ici t₀) t ∧
        HasDerivWithinAt D (D' t) (Ici t₀) t) ∧
      ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ Ici t₀,
        ‖rectToEuclideanCLM (A t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (B t)‖ ≤ M₀ ∧
        ‖rectToEuclideanCLM (C t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (D t)‖ ≤ M₀ ∧
        ‖rectToEuclideanCLM (A' t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (B' t)‖ ≤ M₀ ∧
        ‖rectToEuclideanCLM (C' t)‖ ≤ M₀ ∧ ‖rectToEuclideanCLM (D' t)‖ ≤ M₀ :=
  Iff.rfl

/-- Constant block matrices $(A_0, B_0, C_0, D_0)$ satisfy `HasBoundedC1BlocksOn` with zero
derivatives on $[t_0, +\infty)$. -/
theorem hasBoundedC1BlocksOn_const {n_r n_f : ℕ}
    (A₀ : Matrix (Fin n_r) (Fin n_r) ℝ) (B₀ : Matrix (Fin n_r) (Fin n_f) ℝ)
    (C₀ : Matrix (Fin n_f) (Fin n_r) ℝ) (D₀ : Matrix (Fin n_f) (Fin n_f) ℝ) (t₀ : ℝ) :
    HasBoundedC1BlocksOn (fun _ ↦ A₀) (fun _ ↦ 0) (fun _ ↦ B₀) (fun _ ↦ 0)
      (fun _ ↦ C₀) (fun _ ↦ 0) (fun _ ↦ D₀) (fun _ ↦ 0) t₀ := by
  refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
    fun t _ ↦ ⟨hasDerivWithinAt_const t (Ici t₀) A₀, hasDerivWithinAt_const t (Ici t₀) B₀,
      hasDerivWithinAt_const t (Ici t₀) C₀, hasDerivWithinAt_const t (Ici t₀) D₀⟩, ?_⟩
  let M₀ : ℝ := ‖A₀‖ + ‖B₀‖ + ‖C₀‖ + ‖D₀‖
  have hposA : 0 ≤ ‖A₀‖ := norm_nonneg _
  have hposB : 0 ≤ ‖B₀‖ := norm_nonneg _
  have hposC : 0 ≤ ‖C₀‖ := norm_nonneg _
  have hposD : 0 ≤ ‖D₀‖ := norm_nonneg _
  refine ⟨M₀, by positivity, fun _ _ ↦ ?_⟩
  simp only [norm_rectToEuclideanCLM, norm_zero]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by positivity, by positivity, by positivity, by positivity⟩

/-- **Uniform asymptotic stability** of a homogeneous linear time-varying system
$\dot x(t) = M(t) x(t)$ on $[t_0, +\infty)$: uniform Lyapunov stability together with uniform
attractivity of forward trajectories on $[s, +\infty)$ for all $s \ge t_0$. -/
def IsUniformlyAsymptoticallyStableLTVOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℝ → Matrix ι ι ℝ) (t₀ : ℝ) : Prop :=
  (∀ η > 0, ∃ δ > 0, ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
    (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
    ‖x s‖ < δ → ∀ t ≥ s, ‖x t‖ < η) ∧
  (∃ δ₀ > 0, ∀ η > 0, ∃ T ≥ 0, ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
    (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
    ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < η)

theorem isUniformlyAsymptoticallyStableLTVOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℝ → Matrix ι ι ℝ) (t₀ : ℝ) :
    IsUniformlyAsymptoticallyStableLTVOn M t₀ ↔
      (∀ η > 0, ∃ δ > 0, ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
        (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
        ‖x s‖ < δ → ∀ t ≥ s, ‖x t‖ < η) ∧
      (∃ δ₀ > 0, ∀ η > 0, ∃ T ≥ 0, ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
        (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
        ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < η) :=
  Iff.rfl

@[simp, grind =]
theorem isUniformlyAsymptoticallyStableLTVOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ} :
    IsUniformlyAsymptoticallyStableLTVOn M t₀ ↔
      (∀ η > 0, ∃ δ > 0, ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
        (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
        ‖x s‖ < δ → ∀ t ≥ s, ‖x t‖ < η) ∧
      (∃ δ₀ > 0, ∀ η > 0, ∃ T ≥ 0, ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
        (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
        ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < η) :=
  Iff.rfl

/-- **Uniform exponential stability** of $\dot x(t) = M(t) x(t)$ on $[t_0, +\infty)$ with constants
$m > 0$ and $\alpha > 0$: $\|x(t)\| \le m e^{-\alpha(t - s)} \|x(s)\|$ for all $t \ge s \ge t_0$
and every forward solution $x$ on $[s, +\infty)$. -/
def IsUniformlyExponentiallyStableLTVOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℝ → Matrix ι ι ℝ) (t₀ m α : ℝ) : Prop :=
  0 < m ∧ 0 < α ∧ ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
    (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
    ∀ t ≥ s, ‖x t‖ ≤ m * Real.exp (-α * (t - s)) * ‖x s‖

theorem isUniformlyExponentiallyStableLTVOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℝ → Matrix ι ι ℝ) (t₀ m α : ℝ) :
    IsUniformlyExponentiallyStableLTVOn M t₀ m α ↔
      0 < m ∧ 0 < α ∧ ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
        (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
        ∀ t ≥ s, ‖x t‖ ≤ m * Real.exp (-α * (t - s)) * ‖x s‖ :=
  Iff.rfl

@[simp, grind =]
theorem isUniformlyExponentiallyStableLTVOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ m α : ℝ} :
    IsUniformlyExponentiallyStableLTVOn M t₀ m α ↔
      0 < m ∧ 0 < α ∧ ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
        (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
        ∀ t ≥ s, ‖x t‖ ≤ m * Real.exp (-α * (t - s)) * ‖x s‖ :=
  Iff.rfl

/-- Uniform exponential stability on $[t_0, +\infty)$ implies uniform asymptotic stability on
$[t_0, +\infty)$. -/
theorem IsUniformlyExponentiallyStableLTVOn.isUniformlyAsymptoticallyStableLTVOn
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ m α : ℝ}
    (h : IsUniformlyExponentiallyStableLTVOn M t₀ m α) :
    IsUniformlyAsymptoticallyStableLTVOn M t₀ := by
  obtain ⟨hm, hα, hdec⟩ := h
  refine ⟨fun η hη ↦ ?_, ⟨1, one_pos, fun η hη ↦ ?_⟩⟩
  · refine ⟨η / (m + 1), div_pos hη (by positivity), fun s hs x hx hxs t hts ↦ ?_⟩
    have hexp_le : Real.exp (-α * (t - s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hxt := hdec s hs x hx t hts
    have hm1 : m * Real.exp (-α * (t - s)) ≤ m := by
      nlinarith [Real.exp_pos (-α * (t - s))]
    calc ‖x t‖
        ≤ m * Real.exp (-α * (t - s)) * ‖x s‖ := hxt
      _ ≤ m * ‖x s‖ := mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
      _ ≤ m * (η / (m + 1)) := mul_le_mul_of_nonneg_left hxs.le hm.le
      _ < (m + 1) * (η / (m + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hη (by positivity))
      _ = η := mul_div_cancel₀ η (by positivity)
  · let T : ℝ := max 0 (Real.log (2 * m / η) / α + 1)
    refine ⟨T, le_max_left _ _, fun s hs x hx hxs t ht ↦ ?_⟩
    have hts : t ≥ s := by linarith [le_max_left 0 (Real.log (2 * m / η) / α + 1)]
    have hxt := hdec s hs x hx t hts
    have hT_gt : Real.log (2 * m / η) / α < T := by
      have hle : Real.log (2 * m / η) / α + 1 ≤ T := le_max_right _ _
      linarith
    have hlog_lt : Real.log (2 * m / η) < α * (t - s) := by
      have h1 : Real.log (2 * m / η) < T * α := (div_lt_iff₀ hα).mp hT_gt
      have h2 : T * α ≤ α * (t - s) := by nlinarith
      exact h1.trans_le h2
    have hexp_lt : 2 * m / η < Real.exp (α * (t - s)) := by
      rw [← Real.exp_log (div_pos (by positivity) hη)]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hm_exp : m * Real.exp (-α * (t - s)) < η / 2 := by
      have heq : Real.exp (-α * (t - s)) = (Real.exp (α * (t - s)))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [heq, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have hmul := (div_lt_iff₀ hη).mp hexp_lt
      linarith
    calc ‖x t‖
        ≤ m * Real.exp (-α * (t - s)) * ‖x s‖ := hxt
      _ ≤ m * Real.exp (-α * (t - s)) * 1 :=
          mul_le_mul_of_nonneg_left hxs.le (by positivity)
      _ = m * Real.exp (-α * (t - s)) := mul_one _
      _ < η / 2 := hm_exp
      _ < η := half_lt_self hη

/-- Operator-norm exponential decay $\|\Phi_M(t, s)\| \le m e^{-\alpha(t - s)}$ of the
two-parameter Dyson propagator `TauCeti.linearPropagator` from `IsUniformlyExponentiallyStableLTVOn`
when $M : \mathbb{R} \to M_I(\mathbb{R})$ is continuous on $\mathbb{R}$. -/
theorem IsUniformlyExponentiallyStableLTVOn.propagator_norm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ m α : ℝ}
    (hM_cont : Continuous M)
    (h : IsUniformlyExponentiallyStableLTVOn M t₀ m α)
    {t s : ℝ} (hs : t₀ ≤ s) (hts : s ≤ t) :
    ‖TauCeti.linearPropagator (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M r)) t s‖ ≤
      m * Real.exp (-α * (t - s)) := by
  let M_clm : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M r)
  have hM_clm_cont : Continuous M_clm := Matrix.continuous_toEuclideanCLM.comp hM_cont
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [h.1]) fun v ↦ ?_
  let x : ℝ → EuclideanSpace ℝ ι := fun τ ↦ TauCeti.linearPropagator M_clm τ s v
  have hx_sol : ∀ τ ∈ Ici s,
      HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ := fun τ _ ↦ by
    have hd := TauCeti.hasDerivAt_linearPropagator_apply hM_clm_cont s v τ
    simpa only [M_clm, Matrix.toEuclideanCLM_apply] using hd.hasDerivWithinAt
  have hxs : x s = v := by
    simp [x, TauCeti.linearPropagator_self hM_clm_cont s]
  simpa only [x, hxs] using h.2.2 s hs x hx_sol t hts

end DefsAndBasic

/-! ### 2. Kokotović–Khalil–O'Reilly Differential Decoupling and LTV Stability Theorems -/

section DecouplingAndStability

private noncomputable def rectMatMulBL (l m n : ℕ) :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin l) (Fin n) ℝ :=
  (LinearMap.mk₂ ℝ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
      fun c A B ↦ Matrix.mul_smul A c B).mkContinuous₂ 1 fun A B ↦ by
    change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖
    rw [one_mul]
    exact Matrix.l2_opNorm_mul A B

private lemma continuousOn_rectMatMul {l m n : ℕ} {s : Set ℝ}
    {f : ℝ → Matrix (Fin l) (Fin m) ℝ} {g : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x * g x) s :=
  (rectMatMulBL l m n).continuous₂.comp_continuousOn (hf.prodMk hg)

private noncomputable def slowProj (n_r n_f : ℕ) :
    EuclideanSpace ℝ (Fin (n_r + n_f)) →L[ℝ] EuclideanSpace ℝ (Fin n_r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (WithLp.equiv 2 (Fin n_r → ℝ)).symm
        (fun i ↦ v.ofLp (finSumFinEquiv (Sum.inl i)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def fastProj (n_r n_f : ℕ) :
    EuclideanSpace ℝ (Fin (n_r + n_f)) →L[ℝ] EuclideanSpace ℝ (Fin n_f) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (WithLp.equiv 2 (Fin n_f → ℝ)).symm
        (fun j ↦ v.ofLp (finSumFinEquiv (Sum.inr j)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma slowProj_apply {n_r n_f : ℕ}
    (v : EuclideanSpace ℝ (Fin (n_r + n_f))) (i : Fin n_r) :
    (slowProj n_r n_f v).ofLp i = v.ofLp (finSumFinEquiv (Sum.inl i)) :=
  rfl

private lemma fastProj_apply {n_r n_f : ℕ}
    (v : EuclideanSpace ℝ (Fin (n_r + n_f))) (j : Fin n_f) :
    (fastProj n_r n_f v).ofLp j = v.ofLp (finSumFinEquiv (Sum.inr j)) :=
  rfl

private lemma norm_sq_eq_slowProj_add_fastProj {n_r n_f : ℕ}
    (v : EuclideanSpace ℝ (Fin (n_r + n_f))) :
    ‖v‖ ^ 2 = ‖slowProj n_r n_f v‖ ^ 2 + ‖fastProj n_r n_f v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Fintype.sum_equiv finSumFinEquiv (fun s ↦ ‖v.ofLp (finSumFinEquiv s)‖ ^ 2)
      (fun k ↦ ‖v.ofLp k‖ ^ 2) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  rfl

private lemma norm_slowProj_le {n_r n_f : ℕ} (v : EuclideanSpace ℝ (Fin (n_r + n_f))) :
    ‖slowProj n_r n_f v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_slowProj_add_fastProj]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_fastProj_le {n_r n_f : ℕ} (v : EuclideanSpace ℝ (Fin (n_r + n_f))) :
    ‖fastProj n_r n_f v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_slowProj_add_fastProj]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma norm_le_slowProj_add_fastProj {n_r n_f : ℕ}
    (v : EuclideanSpace ℝ (Fin (n_r + n_f))) :
    ‖v‖ ≤ ‖slowProj n_r n_f v‖ + ‖fastProj n_r n_f v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq_slowProj_add_fastProj, add_sq]
  nlinarith [norm_nonneg (slowProj n_r n_f v), norm_nonneg (fastProj n_r n_f v)]

private lemma slowProj_toEuclideanLin_block2x2 {n_r n_f : ℕ}
    (P : Matrix (Fin n_r) (Fin n_r) ℝ) (Q : Matrix (Fin n_r) (Fin n_f) ℝ)
    (R : Matrix (Fin n_f) (Fin n_r) ℝ) (S : Matrix (Fin n_f) (Fin n_f) ℝ)
    (v : EuclideanSpace ℝ (Fin (n_r + n_f))) :
    slowProj n_r n_f (Matrix.toEuclideanLin (block2x2Matrix P Q R S) v) =
      Matrix.toEuclideanLin P (slowProj n_r n_f v) +
        Matrix.toEuclideanLin Q (fastProj n_r n_f v) := by
  ext i
  simp only [slowProj_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    block2x2Matrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv finSumFinEquiv
    (fun s ↦ (Matrix.fromBlocks P Q R S) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
      (finSumFinEquiv.symm (finSumFinEquiv s)) * v.ofLp (finSumFinEquiv s))
    (fun k ↦ (Matrix.fromBlocks P Q R S) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
      (finSumFinEquiv.symm k) * v.ofLp k)
    (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    fastProj_apply]

private lemma fastProj_toEuclideanLin_block2x2 {n_r n_f : ℕ}
    (P : Matrix (Fin n_r) (Fin n_r) ℝ) (Q : Matrix (Fin n_r) (Fin n_f) ℝ)
    (R : Matrix (Fin n_f) (Fin n_r) ℝ) (S : Matrix (Fin n_f) (Fin n_f) ℝ)
    (v : EuclideanSpace ℝ (Fin (n_r + n_f))) :
    fastProj n_r n_f (Matrix.toEuclideanLin (block2x2Matrix P Q R S) v) =
      Matrix.toEuclideanLin R (slowProj n_r n_f v) +
        Matrix.toEuclideanLin S (fastProj n_r n_f v) := by
  ext j
  simp only [fastProj_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    block2x2Matrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv finSumFinEquiv
    (fun s ↦ (Matrix.fromBlocks P Q R S) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))
      (finSumFinEquiv.symm (finSumFinEquiv s)) * v.ofLp (finSumFinEquiv s))
    (fun k ↦ (Matrix.fromBlocks P Q R S) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))
      (finSumFinEquiv.symm k) * v.ofLp k)
    (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    slowProj_apply]

private lemma norm_block2x2Matrix_le {n_r n_f : ℕ}
    (P : Matrix (Fin n_r) (Fin n_r) ℝ) (Q : Matrix (Fin n_r) (Fin n_f) ℝ)
    (R : Matrix (Fin n_f) (Fin n_r) ℝ) (S : Matrix (Fin n_f) (Fin n_f) ℝ) :
    ‖block2x2Matrix P Q R S‖ ≤ ‖P‖ + ‖Q‖ + ‖R‖ + ‖S‖ := by
  rw [← norm_rectToEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsplit := norm_le_slowProj_add_fastProj
    (rectToEuclideanCLM (block2x2Matrix P Q R S) v)
  have hs : ‖slowProj n_r n_f (rectToEuclideanCLM (block2x2Matrix P Q R S) v)‖ ≤
      (‖P‖ + ‖Q‖) * ‖v‖ := by
    rw [rectToEuclideanCLM_apply, slowProj_toEuclideanLin_block2x2]
    have hP : ‖Matrix.toEuclideanLin P (slowProj n_r n_f v)‖ ≤ ‖P‖ * ‖v‖ := by
      rw [← rectToEuclideanCLM_apply]
      calc ‖rectToEuclideanCLM P (slowProj n_r n_f v)‖
          ≤ ‖rectToEuclideanCLM P‖ * ‖slowProj n_r n_f v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖P‖ * ‖v‖ := by
          rw [norm_rectToEuclideanCLM]
          exact mul_le_mul_of_nonneg_left (norm_slowProj_le v) (norm_nonneg P)
    have hQ : ‖Matrix.toEuclideanLin Q (fastProj n_r n_f v)‖ ≤ ‖Q‖ * ‖v‖ := by
      rw [← rectToEuclideanCLM_apply]
      calc ‖rectToEuclideanCLM Q (fastProj n_r n_f v)‖
          ≤ ‖rectToEuclideanCLM Q‖ * ‖fastProj n_r n_f v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖Q‖ * ‖v‖ := by
          rw [norm_rectToEuclideanCLM]
          exact mul_le_mul_of_nonneg_left (norm_fastProj_le v) (norm_nonneg Q)
    exact (norm_add_le _ _).trans (by linarith)
  have hf : ‖fastProj n_r n_f (rectToEuclideanCLM (block2x2Matrix P Q R S) v)‖ ≤
      (‖R‖ + ‖S‖) * ‖v‖ := by
    rw [rectToEuclideanCLM_apply, fastProj_toEuclideanLin_block2x2]
    have hR : ‖Matrix.toEuclideanLin R (slowProj n_r n_f v)‖ ≤ ‖R‖ * ‖v‖ := by
      rw [← rectToEuclideanCLM_apply]
      calc ‖rectToEuclideanCLM R (slowProj n_r n_f v)‖
          ≤ ‖rectToEuclideanCLM R‖ * ‖slowProj n_r n_f v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖R‖ * ‖v‖ := by
          rw [norm_rectToEuclideanCLM]
          exact mul_le_mul_of_nonneg_left (norm_slowProj_le v) (norm_nonneg R)
    have hS : ‖Matrix.toEuclideanLin S (fastProj n_r n_f v)‖ ≤ ‖S‖ * ‖v‖ := by
      rw [← rectToEuclideanCLM_apply]
      calc ‖rectToEuclideanCLM S (fastProj n_r n_f v)‖
          ≤ ‖rectToEuclideanCLM S‖ * ‖fastProj n_r n_f v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖S‖ * ‖v‖ := by
          rw [norm_rectToEuclideanCLM]
          exact mul_le_mul_of_nonneg_left (norm_fastProj_le v) (norm_nonneg S)
    exact (norm_add_le _ _).trans (by linarith)
  calc ‖rectToEuclideanCLM (block2x2Matrix P Q R S) v‖
      ≤ ‖slowProj n_r n_f (rectToEuclideanCLM (block2x2Matrix P Q R S) v)‖ +
          ‖fastProj n_r n_f (rectToEuclideanCLM (block2x2Matrix P Q R S) v)‖ := hsplit
    _ ≤ (‖P‖ + ‖Q‖) * ‖v‖ + (‖R‖ + ‖S‖) * ‖v‖ := add_le_add hs hf
    _ = (‖P‖ + ‖Q‖ + ‖R‖ + ‖S‖) * ‖v‖ := by ring

private lemma norm_matrix_one_le (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← norm_rectToEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [rectToEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.one_mulVec]
  simp

private lemma propagator_perturbation_exp_bound
    {ι : Type*} [Fintype ι]
    {M₀ M₁ : ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    {t₀ m β μ s u : ℝ}
    (hm : 0 < m)
    (hs : t₀ ≤ s) (hsu : s ≤ u) (hμ : 0 ≤ μ)
    (hM₀_cont : Continuous M₀)
    (hM₁_cont : ContinuousOn M₁ (Ici s))
    (hΦ_bound : ∀ a b : ℝ, t₀ ≤ a → a ≤ b →
      ‖TauCeti.linearPropagator M₀ b a‖ ≤ m * Real.exp (-β * (b - a)))
    (hdiff_ub : ∀ τ ∈ Icc s u, ‖M₁ τ - M₀ τ‖ ≤ μ)
    {x : ℝ → EuclideanSpace ℝ ι}
    (hx_sol : ∀ τ ∈ Ici s, HasDerivWithinAt x (M₁ τ (x τ)) (Ici s) τ) :
    ‖x u‖ ≤ m * Real.exp ((-β + m * μ) * (u - s)) * ‖x s‖ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hxu : x u = 0 := Subsingleton.elim _ _
    rw [hxu, norm_zero]
    positivity
  · have hm_ge_one : 1 ≤ m := by
      have h0 := hΦ_bound t₀ t₀ le_rfl le_rfl
      rw [TauCeti.linearPropagator_self hM₀_cont t₀, sub_self, mul_zero,
        Real.exp_zero, mul_one] at h0
      have hnorm1 : ‖(1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ = 1 := by simp
      linarith
    have hx_cont : ContinuousOn x (Ici s) := fun τ hτ ↦ (hx_sol τ hτ).continuousWithinAt
    let φ : ℝ → ℝ := fun t ↦ Real.exp (β * (t - s)) * ‖x t‖
    have hφ_cont : ContinuousOn φ (Icc s u) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        (hx_cont.mono Icc_subset_Ici_self).norm
    have hgron : ∀ t ∈ Icc s u, φ t ≤ m * ‖x s‖ + (m * μ) * ∫ τ in s..t, φ τ := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hst
      · simp only [φ, sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same]
        nlinarith [norm_nonneg (x s)]
      · let g : ℝ → EuclideanSpace ℝ ι := fun τ ↦ TauCeti.linearPropagator M₀ t τ (x τ)
        have hΦ_cont : Continuous fun τ ↦ TauCeti.linearPropagator M₀ t τ :=
          (TauCeti.continuous_linearPropagator hM₀_cont).comp
            (continuous_const.prodMk continuous_id)
        have hg_cont : ContinuousOn g (Ici s) := hΦ_cont.continuousOn.clm_apply hx_cont
        have hg_deriv : ∀ τ ∈ Ioo s t,
            HasDerivAt g (TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ))) τ := by
          intro τ hτ
          have hxτ : HasDerivAt x (M₁ τ (x τ)) τ :=
            (hx_sol τ hτ.1.le).hasDerivAt
              (mem_of_superset (Ioi_mem_nhds hτ.1) Ioi_subset_Ici_self)
          have hPτ := TauCeti.hasDerivAt_linearPropagator_right hM₀_cont t τ
          refine (hPτ.clm_apply hxτ).congr_deriv ?_
          change -TauCeti.linearPropagator M₀ t τ (M₀ τ (x τ)) +
              TauCeti.linearPropagator M₀ t τ (M₁ τ (x τ)) =
            TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ))
          rw [sub_apply, map_sub, sub_eq_add_neg, add_comm]
        have hg'_cont : ContinuousOn
            (fun τ ↦ TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ))) (Icc s t) :=
          hΦ_cont.continuousOn.clm_apply
            (((hM₁_cont.mono Icc_subset_Ici_self).sub hM₀_cont.continuousOn).clm_apply
              (hx_cont.mono Icc_subset_Ici_self))
        have hg'_int : IntervalIntegrable
            (fun τ ↦ TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ)))
            MeasureTheory.volume s t :=
          hg'_cont.intervalIntegrable_of_Icc hst.le
        have ha : Tendsto g (𝓝[>] s) (𝓝 (g s)) :=
          (hg_cont s le_rfl).mono_left (nhdsWithin_mono s Ioi_subset_Ici_self)
        have hb : Tendsto g (𝓝[<] t) (𝓝 (g t)) :=
          ((hg_cont t hst.le).continuousAt
            (mem_of_superset (Ioi_mem_nhds hst) Ioi_subset_Ici_self)).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
          hst hg_deriv hg'_int ha hb
        have hgt : g t = x t := by
          simp only [g, TauCeti.linearPropagator_self hM₀_cont t]
          rfl
        rw [hgt] at hftc
        have hxt_eq : x t = TauCeti.linearPropagator M₀ t s (x s) +
            ∫ τ in s..t, TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ)) := by
          calc x t = g s + (x t - g s) := by abel
            _ = TauCeti.linearPropagator M₀ t s (x s) +
                ∫ τ in s..t, TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ)) := by
              rw [hftc]
        have h1 : ‖TauCeti.linearPropagator M₀ t s (x s)‖ ≤
            m * Real.exp (-β * (t - s)) * ‖x s‖ := by
          calc ‖TauCeti.linearPropagator M₀ t s (x s)‖
              ≤ ‖TauCeti.linearPropagator M₀ t s‖ * ‖x s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (m * Real.exp (-β * (t - s))) * ‖x s‖ :=
                mul_le_mul_of_nonneg_right (hΦ_bound s t hs hst.le) (norm_nonneg _)
        have hrhs_contOn : ContinuousOn
            (fun τ ↦ Real.exp (-β * (t - s)) * (m * μ) * φ τ) (Icc s t) :=
          continuousOn_const.mul (hφ_cont.mono (Icc_subset_Icc_right ht.2))
        have hpoint : ∀ τ ∈ Icc s t,
            ‖TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ))‖ ≤
              Real.exp (-β * (t - s)) * (m * μ) * φ τ := by
          intro τ hτ
          have hτ_Icc : τ ∈ Icc s u := ⟨hτ.1, hτ.2.trans ht.2⟩
          have hexp_split : Real.exp (-β * (t - τ)) =
              Real.exp (-β * (t - s)) * Real.exp (β * (τ - s)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc ‖TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ))‖
              ≤ ‖TauCeti.linearPropagator M₀ t τ‖ * ‖(M₁ τ - M₀ τ) (x τ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖TauCeti.linearPropagator M₀ t τ‖ * (‖M₁ τ - M₀ τ‖ * ‖x τ‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ (m * Real.exp (-β * (t - τ))) * (μ * ‖x τ‖) :=
                  mul_le_mul (hΦ_bound τ t (hs.trans hτ.1) hτ.2)
                    (mul_le_mul_of_nonneg_right (hdiff_ub τ hτ_Icc) (norm_nonneg _))
                    (by positivity) (by positivity)
            _ = Real.exp (-β * (t - s)) * (m * μ) * φ τ := by
                  dsimp only [φ]
                  rw [hexp_split]
                  ring
        have h2 : ‖∫ τ in s..t, TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ))‖ ≤
            Real.exp (-β * (t - s)) * (m * μ) * ∫ τ in s..t, φ τ := by
          have hg'_norm_int : IntervalIntegrable
              (fun τ ↦ ‖TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ))‖)
              MeasureTheory.volume s t :=
            hg'_cont.norm.intervalIntegrable_of_Icc hst.le
          have hrhs_int : IntervalIntegrable
              (fun τ ↦ Real.exp (-β * (t - s)) * (m * μ) * φ τ) MeasureTheory.volume s t :=
            hrhs_contOn.intervalIntegrable_of_Icc hst.le
          have hint := (intervalIntegral.norm_integral_le_integral_norm hst.le).trans
            (intervalIntegral.integral_mono_on hst.le hg'_norm_int hrhs_int hpoint)
          simpa only [intervalIntegral.integral_const_mul] using hint
        have hnorm_xt : ‖x t‖ ≤ Real.exp (-β * (t - s)) *
            (m * ‖x s‖ + (m * μ) * ∫ τ in s..t, φ τ) := by
          calc ‖x t‖
              ≤ ‖TauCeti.linearPropagator M₀ t s (x s)‖ +
                  ‖∫ τ in s..t, TauCeti.linearPropagator M₀ t τ ((M₁ τ - M₀ τ) (x τ))‖ := by
                  rw [hxt_eq]; exact norm_add_le _ _
            _ ≤ m * Real.exp (-β * (t - s)) * ‖x s‖ +
                  Real.exp (-β * (t - s)) * (m * μ) * ∫ τ in s..t, φ τ := add_le_add h1 h2
            _ = Real.exp (-β * (t - s)) * (m * ‖x s‖ + (m * μ) * ∫ τ in s..t, φ τ) := by ring
        have hmul := mul_le_mul_of_nonneg_left hnorm_xt (Real.exp_pos (β * (t - s))).le
        have hcancel : Real.exp (β * (t - s)) * Real.exp (-β * (t - s)) = 1 := by
          rw [← Real.exp_add]
          have : β * (t - s) + -β * (t - s) = 0 := by ring
          rw [this, Real.exp_zero]
        dsimp only [φ]
        rw [← mul_assoc, hcancel, one_mul] at hmul
        exact hmul
    have hgron_u := le_mul_exp_of_le_add_intervalIntegral hsu hφ_cont
      (mul_nonneg hm.le hμ) hgron (right_mem_Icc.mpr hsu)
    have hmul := mul_le_mul_of_nonneg_left hgron_u (Real.exp_pos (-β * (u - s))).le
    have hcancel : Real.exp (-β * (u - s)) * φ u = ‖x u‖ := by
      dsimp only [φ]
      rw [← mul_assoc, ← Real.exp_add]
      have : -β * (u - s) + β * (u - s) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    calc ‖x u‖
        ≤ Real.exp (-β * (u - s)) * (m * ‖x s‖ * Real.exp (m * μ * (u - s))) := hmul
      _ = m * (Real.exp (-β * (u - s)) * Real.exp (m * μ * (u - s))) * ‖x s‖ := by ring
      _ = m * Real.exp ((-β + m * μ) * (u - s)) * ‖x s‖ := by
          have hexp_eq : -β * (u - s) + m * μ * (u - s) = (-β + m * μ) * (u - s) := by ring
          rw [← Real.exp_add, hexp_eq]

/-- **Kokotović–Khalil–O'Reilly Differential Sylvester Decoupling Theorem**
(Kokotović, Khalil, and O'Reilly, *Singular Perturbation Methods in Control: Analysis and Design*,
SIAM, 1999, Chapter 5, Theorem 3.1; Chang, *SIAM J. Math. Anal.* 3 (1972), 520–526):
under bounded $C^1$ block regularity `HasBoundedC1BlocksOn` and uniform Hurwitz spectral gap
`IsUniformHurwitzOn D t₀` on $[t_0, +\infty)$, there exist $\varepsilon^* > 0$ and $K \ge 0$ such
that for every $\varepsilon \in (0, \varepsilon^*)$ the coupled differential Sylvester equations
$$\varepsilon \dot L_\varepsilon = D L_\varepsilon - C - \varepsilon L_\varepsilon (A - B
L_\varepsilon), \qquad
-\varepsilon \dot H_\varepsilon = H_\varepsilon D - B + \varepsilon H_\varepsilon L_\varepsilon B
- \varepsilon (A - B L_\varepsilon) H_\varepsilon$$
admit $C^1$ solutions $(L_\varepsilon, H_\varepsilon)$ on $[t_0, +\infty)$ satisfying the uniform
$O(\varepsilon)$ bounds $\|L_\varepsilon(t) - D(t)^{-1} C(t)\| \le K \varepsilon$ and
$\|H_\varepsilon(t) - B(t) D(t)^{-1}\| \le K \varepsilon$ for all $t \ge t_0$. -/
theorem kokotovic_exists_decoupling {n_r n_f : ℕ}
    {A A' : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B B' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {C C' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ : ℝ}
    (hC1 : HasBoundedC1BlocksOn A A' B B' C C' D D' t₀)
    (hD : IsUniformHurwitzOn D t₀) :
    ∃ εStar K : ℝ, 0 < εStar ∧ 0 ≤ K ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar →
        ∃ (L L' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ)
          (H H' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ),
          ContinuousOn L' (Ici t₀) ∧ ContinuousOn H' (Ici t₀) ∧
          (∀ t ∈ Ici t₀, HasDerivWithinAt L (L' t) (Ici t₀) t ∧
            HasDerivWithinAt H (H' t) (Ici t₀) t) ∧
          (∀ t ∈ Ici t₀,
            ε • L' t = D t * L t - C t - ε • (L t * (A t - B t * L t)) ∧
            -ε • H' t =
              H t * D t - B t + ε • (H t * L t * B t) - ε • ((A t - B t * L t) * H t)) ∧
          (∀ t ∈ Ici t₀,
            ‖rectToEuclideanCLM (L t - (D t)⁻¹ * C t)‖ ≤ K * ε ∧
            ‖rectToEuclideanCLM (H t - B t * (D t)⁻¹)‖ ≤ K * ε) := by
  obtain ⟨hA', hB', hC', hD', hDeriv, M₀, hM₀, hUb⟩ := hC1
  obtain ⟨c₁, hc₁, hD_gap⟩ := hD
  have hUb_mat : ∀ t ∈ Ici t₀,
      ‖A t‖ ≤ M₀ ∧ ‖B t‖ ≤ M₀ ∧ ‖C t‖ ≤ M₀ ∧ ‖D t‖ ≤ M₀ ∧
      ‖A' t‖ ≤ M₀ ∧ ‖B' t‖ ≤ M₀ ∧ ‖C' t‖ ≤ M₀ ∧ ‖D' t‖ ≤ M₀ := fun t ht ↦ by
    simpa only [norm_rectToEuclideanCLM] using hUb t ht
  obtain ⟨_, M_inv, hMinv, hDinv_ub⟩ :=
    uniform_inv_bound_on_Ici hc₁ (fun t ht ↦ (hUb_mat t ht).2.2.2.1) hD_gap
  obtain ⟨εStar_L, K_L, hε_L, hK_L, hLower⟩ :=
    exists_lower_sylvester_decoupling_on_Ici ⟨hA', hB', hC', hD'⟩ hDeriv ⟨hM₀, hUb_mat⟩
      ⟨hc₁, hD_gap⟩
  let M_L : ℝ := M_inv * M₀ + K_L * εStar_L
  have hML : 0 ≤ M_L := by positivity
  obtain ⟨εStar_H, K_H, hε_H, hK_H, hUpper⟩ :=
    exists_upper_sylvester_decoupling_on_Ici ⟨hA', hB', hD'⟩
      (fun t ht ↦ ⟨(hDeriv t ht).1, (hDeriv t ht).2.1, (hDeriv t ht).2.2.2⟩)
      ⟨hM₀, fun t ht ↦
        ⟨(hUb_mat t ht).1, (hUb_mat t ht).2.1, (hUb_mat t ht).2.2.2.1,
          (hUb_mat t ht).2.2.2.2.1, (hUb_mat t ht).2.2.2.2.2.1,
          (hUb_mat t ht).2.2.2.2.2.2.2⟩⟩
      ⟨hc₁, hD_gap⟩ hML
  refine ⟨min εStar_L εStar_H, max K_L K_H, lt_min hε_L hε_H, le_max_of_le_left hK_L,
    fun ε hε hε_lt ↦ ?_⟩
  obtain ⟨L, L', hL'_cont, hL_deriv, hL_eq, hL_err⟩ :=
    hLower ε hε (lt_of_lt_of_le hε_lt (min_le_left _ _))
  have hL_cont : ContinuousOn L (Ici t₀) := fun t ht ↦ (hL_deriv t ht).continuousWithinAt
  have hL_ub : ∀ t ∈ Ici t₀, ‖L t‖ ≤ M_L := fun t ht ↦ by
    have hL₀ : ‖(D t)⁻¹ * C t‖ ≤ M_inv * M₀ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hDinv_ub t ht) (hUb_mat t ht).2.2.1 (norm_nonneg _) hMinv)
    have hdiff : ‖L t - (D t)⁻¹ * C t‖ ≤ K_L * εStar_L :=
      (hL_err t ht).trans (mul_le_mul_of_nonneg_left
        (hε_lt.le.trans (min_le_left _ _)) hK_L)
    calc ‖L t‖
        = ‖(L t - (D t)⁻¹ * C t) + (D t)⁻¹ * C t‖ := by rw [sub_add_cancel]
      _ ≤ ‖L t - (D t)⁻¹ * C t‖ + ‖(D t)⁻¹ * C t‖ := norm_add_le _ _
      _ ≤ K_L * εStar_L + M_inv * M₀ := add_le_add hdiff hL₀
      _ = M_L := add_comm _ _
  obtain ⟨H, H', hH'_cont, hH_deriv, hH_eq, hH_err⟩ :=
    hUpper ε L hε (lt_of_lt_of_le hε_lt (min_le_right _ _)) hL_cont hL_ub
  refine ⟨L, L', H, H', hL'_cont, hH'_cont,
    fun t ht ↦ ⟨hL_deriv t ht, hH_deriv t ht⟩,
    fun t ht ↦ ⟨hL_eq t ht, hH_eq t ht⟩,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [norm_rectToEuclideanCLM]
    exact (hL_err t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
  · rw [norm_rectToEuclideanCLM]
    exact (hH_err t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)

/-- **Kokotović–Khalil–O'Reilly Two-Timescale LTV Exponential Stability Theorem**
(Kokotović, Khalil, and O'Reilly, *Singular Perturbation Methods in Control: Analysis and Design*,
SIAM, 1999, Chapter 5, Theorem 4.1):
if $(A, B, C, D)$ has bounded $C^1$ derivatives on $[t_0, +\infty)$, $D$ has a uniform Hurwitz
spectral gap on $[t_0, +\infty)$, and the reduced slow LTV system $\dot x_s(t) = (A(t) - B(t)
D(t)^{-1} C(t)) x_s(t)$ is uniformly asymptotically stable on $[t_0, +\infty)$, then there exist
$\varepsilon^* > 0$ and $\varepsilon$-independent constants $m, \alpha > 0$ such that for every
$\varepsilon \in (0, \varepsilon^*)$, the singularly perturbed LTV system $\dot y(t) =
\mathcal{M}_\varepsilon(t) y(t)$ is uniformly exponentially stable on $[t_0, +\infty)$ with
constants $(m, \alpha)$. -/
theorem kokotovic_ltv_exponential_stability {n_r n_f : ℕ}
    {A A' : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B B' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {C C' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ : ℝ}
    (hC1 : HasBoundedC1BlocksOn A A' B B' C C' D D' t₀)
    (hD : IsUniformHurwitzOn D t₀)
    (hSlow : IsUniformlyAsymptoticallyStableLTVOn (fun t ↦ A t - B t * (D t)⁻¹ * C t) t₀) :
    ∃ εStar m α : ℝ, 0 < εStar ∧ 0 < m ∧ 0 < α ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar →
        IsUniformlyExponentiallyStableLTVOn
          (fun t ↦ singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t)) t₀ m α := by
  have hC1_copy := hC1
  have hD_copy := hD
  obtain ⟨hA', hB', hC', hD', hDeriv, M₀, hM₀, hUb⟩ := hC1
  obtain ⟨c₁, hc₁, hD_gap⟩ := hD
  have hUb_mat : ∀ t ∈ Ici t₀,
      ‖A t‖ ≤ M₀ ∧ ‖B t‖ ≤ M₀ ∧ ‖C t‖ ≤ M₀ ∧ ‖D t‖ ≤ M₀ ∧
      ‖A' t‖ ≤ M₀ ∧ ‖B' t‖ ≤ M₀ ∧ ‖C' t‖ ≤ M₀ ∧ ‖D' t‖ ≤ M₀ := fun t ht ↦ by
    simpa only [norm_rectToEuclideanCLM] using hUb t ht
  obtain ⟨hD_unit, M_inv, hMinv, hDinv_ub⟩ :=
    uniform_inv_bound_on_Ici hc₁ (fun t ht ↦ (hUb_mat t ht).2.2.2.1) hD_gap
  obtain ⟨hDinv_cont, _⟩ :=
    hasDerivWithinAt_matrix_inv_on_Ici hD_unit hDinv_ub
      (fun t ht ↦ (hUb_mat t ht).2.2.2.2.2.2.2) (fun t ht ↦ (hDeriv t ht).2.2.2)
  have hA_cont : ContinuousOn A (Ici t₀) := fun t ht ↦ (hDeriv t ht).1.continuousWithinAt
  have hB_cont : ContinuousOn B (Ici t₀) := fun t ht ↦ (hDeriv t ht).2.1.continuousWithinAt
  have hC_cont : ContinuousOn C (Ici t₀) := fun t ht ↦ (hDeriv t ht).2.2.1.continuousWithinAt
  have hD_cont : ContinuousOn D (Ici t₀) := fun t ht ↦ (hDeriv t ht).2.2.2.continuousWithinAt
  let A₀ : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ := fun t ↦ A t - B t * (D t)⁻¹ * C t
  let M_A₀ : ℝ := M₀ + M₀ * M_inv * M₀
  have hMA₀ : 0 ≤ M_A₀ := by positivity
  have hA₀_ub : ∀ t ∈ Ici t₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀ t)‖ ≤ M_A₀ := fun t ht ↦ by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    have hBDC : ‖B t * (D t)⁻¹ * C t‖ ≤ M₀ * M_inv * M₀ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (hUb_mat t ht).2.1 (hDinv_ub t ht) (norm_nonneg _) hM₀))
          (hUb_mat t ht).2.2.1 (norm_nonneg _) (by positivity))
    exact (norm_sub_le _ _).trans (add_le_add (hUb_mat t ht).1 hBDC)
  obtain ⟨m₀, α₀, hm₀, hα₀, hA₀_exp⟩ :=
    exists_uniform_exp_decay_of_asymptotic_ltv hMA₀ hA₀_ub hSlow.2
  let A₀_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ := fun r ↦ A₀ (max r t₀)
  have hA₀_cont : ContinuousOn A₀ (Ici t₀) :=
    hA_cont.sub (continuousOn_rectMatMul (continuousOn_rectMatMul hB_cont hDinv_cont) hC_cont)
  have hA₀_bar_cont : Continuous A₀_bar :=
    hA₀_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  have hA₀_bar_exp : IsUniformlyExponentiallyStableLTVOn A₀_bar t₀ m₀ α₀ := by
    refine ⟨hm₀, hα₀, fun s hs x hx t hts ↦ ?_⟩
    have hx' : ∀ τ ∈ Ici s,
        HasDerivWithinAt x (Matrix.toEuclideanLin (A₀ τ) (x τ)) (Ici s) τ := fun τ hτ ↦ by
      have hmax : max τ t₀ = τ := max_eq_left (hs.trans hτ)
      simpa only [A₀_bar, hmax] using hx τ hτ
    exact hA₀_exp s hs x hx' t hts
  have hΦ₀_bound : ∀ a b : ℝ, t₀ ≤ a → a ≤ b →
      ‖TauCeti.linearPropagator (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀_bar r)) b a‖ ≤
        m₀ * Real.exp (-α₀ * (b - a)) := fun a b ha hab ↦
    hA₀_bar_exp.propagator_norm_le hA₀_bar_cont ha hab
  obtain ⟨ε_dec, K, hε_dec, hK, hDec⟩ := kokotovic_exists_decoupling hC1_copy hD_copy
  obtain ⟨ε_fast, K₁, α₁, hε_fast, hK₁, hα₁, hD_clamp_cont, hPhi_fast⟩ :=
    exists_uniform_fastMatrixPropagator_decay_on_Ici hc₁
      (fun t ht ↦ (hUb_mat t ht).2.2.2.1) (fun t ht ↦ (hUb_mat t ht).2.2.2.2.2.2.2)
      (fun t ht ↦ (hDeriv t ht).2.2.2) hD_gap
  let M_L : ℝ := M_inv * M₀ + K * ε_dec
  let M_H : ℝ := M₀ * M_inv + K * ε_dec
  let M_T : ℝ := 1 + ε_dec * M_H + M_L + (1 + ε_dec * M_L * M_H)
  let M_Tinv : ℝ := (1 + ε_dec * M_H * M_L) + ε_dec * M_H + M_L + 1
  have hMT_pos : 0 < M_T := by positivity
  have hMTinv_pos : 0 < M_Tinv := by positivity
  let ε₁ : ℝ := α₀ / (2 * (m₀ * M₀ * K + 1))
  let ε₂ : ℝ := α₁ / (K₁ * M_L * M₀ + α₀ / 2 + 1)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₂_pos : 0 < ε₂ := by positivity
  let εStar : ℝ := min ε_dec (min ε_fast (min ε₁ ε₂))
  let m : ℝ := M_T * (m₀ + K₁) * M_Tinv
  let α : ℝ := α₀ / 2
  refine ⟨εStar, m, α, lt_min hε_dec (lt_min hε_fast (lt_min hε₁_pos hε₂_pos)),
    by positivity, half_pos hα₀, fun ε hε hε_lt ↦ ?_⟩
  have hε_dec_lt : ε < ε_dec := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_fast_lt : ε < ε_fast :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hε₁_lt : ε < ε₁ :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₂_lt : ε < ε₂ :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨L, L', H, H', _, _, hLH_deriv, hLH_eq, hLH_err⟩ := hDec ε hε hε_dec_lt
  have hL_cont : ContinuousOn L (Ici t₀) := fun t ht ↦ (hLH_deriv t ht).1.continuousWithinAt
  have hL_ub : ∀ t ∈ Ici t₀, ‖L t‖ ≤ M_L := fun t ht ↦ by
    have hL₀ : ‖(D t)⁻¹ * C t‖ ≤ M_inv * M₀ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hDinv_ub t ht) (hUb_mat t ht).2.2.1 (norm_nonneg _) hMinv)
    have hdiff : ‖L t - (D t)⁻¹ * C t‖ ≤ K * ε_dec := by
      have h0 := (hLH_err t ht).1
      rw [norm_rectToEuclideanCLM] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left hε_dec_lt.le hK)
    calc ‖L t‖
        = ‖(L t - (D t)⁻¹ * C t) + (D t)⁻¹ * C t‖ := by rw [sub_add_cancel]
      _ ≤ ‖L t - (D t)⁻¹ * C t‖ + ‖(D t)⁻¹ * C t‖ := norm_add_le _ _
      _ ≤ K * ε_dec + M_inv * M₀ := add_le_add hdiff hL₀
      _ = M_L := add_comm _ _
  have hH_ub : ∀ t ∈ Ici t₀, ‖H t‖ ≤ M_H := fun t ht ↦ by
    have hH₀ : ‖B t * (D t)⁻¹‖ ≤ M₀ * M_inv :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hUb_mat t ht).2.1 (hDinv_ub t ht) (norm_nonneg _) hM₀)
    have hdiff : ‖H t - B t * (D t)⁻¹‖ ≤ K * ε_dec := by
      have h0 := (hLH_err t ht).2
      rw [norm_rectToEuclideanCLM] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left hε_dec_lt.le hK)
    calc ‖H t‖
        = ‖(H t - B t * (D t)⁻¹) + B t * (D t)⁻¹‖ := by rw [sub_add_cancel]
      _ ≤ ‖H t - B t * (D t)⁻¹‖ + ‖B t * (D t)⁻¹‖ := norm_add_le _ _
      _ ≤ K * ε_dec + M₀ * M_inv := add_le_add hdiff hH₀
      _ = M_H := add_comm _ _
  have hT_ub : ∀ t ∈ Ici t₀, ‖kokotovicTransform ε (L t) (H t)‖ ≤ M_T := fun t ht ↦ by
    rw [kokotovicTransform_def]
    refine (norm_block2x2Matrix_le _ _ _ _).trans ?_
    have h1 : ‖(1 : Matrix (Fin n_r) (Fin n_r) ℝ)‖ ≤ 1 := norm_matrix_one_le n_r
    have h2 : ‖ε • H t‖ ≤ ε_dec * M_H := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_mul hε_dec_lt.le (hH_ub t ht) (norm_nonneg _) hε_dec.le
    have h3 : ‖-L t‖ ≤ M_L := by rw [norm_neg]; exact hL_ub t ht
    have h4 : ‖1 - ε • (L t * H t)‖ ≤ 1 + ε_dec * M_L * M_H := by
      have hLH : ‖ε • (L t * H t)‖ ≤ ε_dec * M_L * M_H := by
        rw [norm_smul, Real.norm_of_nonneg hε.le, mul_assoc]
        exact mul_le_mul hε_dec_lt.le ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (hL_ub t ht) (hH_ub t ht) (norm_nonneg _) (by positivity)))
          (norm_nonneg _) hε_dec.le
      exact (norm_sub_le _ _).trans (add_le_add (norm_matrix_one_le n_f) hLH)
    linarith
  have hTinv_ub : ∀ t ∈ Ici t₀, ‖kokotovicTransformInv ε (L t) (H t)‖ ≤ M_Tinv := fun t ht ↦ by
    rw [kokotovicTransformInv_def]
    refine (norm_block2x2Matrix_le _ _ _ _).trans ?_
    have h1 : ‖1 - ε • (H t * L t)‖ ≤ 1 + ε_dec * M_H * M_L := by
      have hHL : ‖ε • (H t * L t)‖ ≤ ε_dec * M_H * M_L := by
        rw [norm_smul, Real.norm_of_nonneg hε.le, mul_assoc]
        exact mul_le_mul hε_dec_lt.le ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (hH_ub t ht) (hL_ub t ht) (norm_nonneg _) (by positivity)))
          (norm_nonneg _) hε_dec.le
      exact (norm_sub_le _ _).trans (add_le_add (norm_matrix_one_le n_r) hHL)
    have h2 : ‖-ε • H t‖ ≤ ε_dec * M_H := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_mul hε_dec_lt.le (hH_ub t ht) (norm_nonneg _) hε_dec.le
    have h3 : ‖L t‖ ≤ M_L := hL_ub t ht
    have h4 : ‖(1 : Matrix (Fin n_f) (Fin n_f) ℝ)‖ ≤ 1 := norm_matrix_one_le n_f
    linarith
  refine ⟨by positivity, half_pos hα₀, fun s hs y hy t hts ↦ ?_⟩
  let η : ℝ → EuclideanSpace ℝ (Fin (n_r + n_f)) :=
    fun r ↦ Matrix.toEuclideanLin (kokotovicTransformInv ε (L r) (H r)) (y r)
  have hy_eq : ∀ r : ℝ,
      Matrix.toEuclideanLin (kokotovicTransform ε (L r) (H r)) (η r) = y r := fun r ↦ by
    dsimp only [η]
    have hmul : ∀ P Q : Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ,
        Matrix.toEuclideanLin P (Matrix.toEuclideanLin Q (y r)) =
          Matrix.toEuclideanLin (P * Q) (y r) := fun P Q ↦ by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, kokotovicTransform_mul_inv]
    ext i; simp
  have hy_iff := kokotovicDecoupled_hasDerivWithinAt_iff (t₀ := s) hε.ne'
    (fun r hr ↦ (hLH_deriv r (hs.trans hr)).1.mono (Ici_subset_Ici.mpr hs))
    (fun r hr ↦ (hLH_deriv r (hs.trans hr)).2.mono (Ici_subset_Ici.mpr hs))
    (fun r hr ↦ (hLH_eq r (hs.trans hr)).1)
    (fun r hr ↦ (hLH_eq r (hs.trans hr)).2) η
  have hη_sol : ∀ τ ∈ Ici s, HasDerivWithinAt η
      (Matrix.toEuclideanLin (kokotovicDecoupledMatrix ε (A τ) (B τ) (D τ) (L τ)) (η τ))
      (Ici s) τ := hy_iff.mpr fun τ hτ ↦ by
    have hy_fun :
        (fun r ↦ Matrix.toEuclideanLin (kokotovicTransform ε (L r) (H r)) (η r)) = y :=
      funext hy_eq
    rw [hy_fun, hy_eq τ]
    exact hy τ hτ
  let ξ : ℝ → EuclideanSpace ℝ (Fin n_r) := fun r ↦ slowProj n_r n_f (η r)
  let ζ : ℝ → EuclideanSpace ℝ (Fin n_f) := fun r ↦ fastProj n_r n_f (η r)
  have hξ_sol : ∀ τ ∈ Ici s,
      HasDerivWithinAt ξ (Matrix.toEuclideanLin (A τ - B τ * L τ) (ξ τ)) (Ici s) τ := by
    intro τ hτ
    refine ((slowProj n_r n_f).hasFDerivAt.comp_hasDerivWithinAt τ (hη_sol τ hτ)).congr_deriv ?_
    dsimp only [ξ]
    rw [kokotovicDecoupledMatrix_def, blockDiagMatrix_eq_block2x2,
      slowProj_toEuclideanLin_block2x2]
    simp
  have hζ_sol : ∀ τ ∈ Ici s,
      HasDerivWithinAt ζ (Matrix.toEuclideanLin (ε⁻¹ • D τ + L τ * B τ) (ζ τ)) (Ici s) τ := by
    intro τ hτ
    refine ((fastProj n_r n_f).hasFDerivAt.comp_hasDerivWithinAt τ (hη_sol τ hτ)).congr_deriv ?_
    dsimp only [ζ]
    rw [kokotovicDecoupledMatrix_def, blockDiagMatrix_eq_block2x2,
      fastProj_toEuclideanLin_block2x2]
    simp
  have hξ_bound : ‖ξ t‖ ≤ m₀ * Real.exp (-α * (t - s)) * ‖ξ s‖ := by
    let M₀_s : ℝ → (EuclideanSpace ℝ (Fin n_r) →L[ℝ] EuclideanSpace ℝ (Fin n_r)) :=
      fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀_bar r)
    let M₁_s : ℝ → (EuclideanSpace ℝ (Fin n_r) →L[ℝ] EuclideanSpace ℝ (Fin n_r)) :=
      fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A τ - B τ * L τ)
    have hM₀_s_cont : Continuous M₀_s := Matrix.continuous_toEuclideanCLM.comp hA₀_bar_cont
    have hM₁_s_cont : ContinuousOn M₁_s (Ici s) :=
      Matrix.continuous_toEuclideanCLM.comp_continuousOn
        ((hA_cont.mono (Ici_subset_Ici.mpr hs)).sub
          (continuousOn_rectMatMul (hB_cont.mono (Ici_subset_Ici.mpr hs))
            (hL_cont.mono (Ici_subset_Ici.mpr hs))))
    have hdiff_s : ∀ τ ∈ Icc s t, ‖M₁_s τ - M₀_s τ‖ ≤ M₀ * K * ε := by
      intro τ hτ
      have hτ₀ : τ ∈ Ici t₀ := hs.trans hτ.1
      have hmax : max τ t₀ = τ := max_eq_left hτ₀
      have heq_mat : (A τ - B τ * L τ) - A₀_bar τ = -(B τ * (L τ - (D τ)⁻¹ * C τ)) := by
        dsimp only [A₀_bar, A₀]
        rw [hmax]
        simp only [Matrix.mul_sub, Matrix.mul_assoc]
        abel
      have hLerr : ‖L τ - (D τ)⁻¹ * C τ‖ ≤ K * ε := by
        have h0 := (hLH_err τ hτ₀).1
        rwa [norm_rectToEuclideanCLM] at h0
      calc ‖M₁_s τ - M₀_s τ‖
          = ‖(A τ - B τ * L τ) - A₀_bar τ‖ := by
            dsimp only [M₁_s, M₀_s]; rw [← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
        _ = ‖B τ * (L τ - (D τ)⁻¹ * C τ)‖ := by rw [heq_mat, norm_neg]
        _ ≤ ‖B τ‖ * ‖L τ - (D τ)⁻¹ * C τ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ M₀ * (K * ε) := mul_le_mul (hUb_mat τ hτ₀).2.1 hLerr (norm_nonneg _) hM₀
        _ = M₀ * K * ε := by ring
    have hξ_sol' : ∀ τ ∈ Ici s, HasDerivWithinAt ξ (M₁_s τ (ξ τ)) (Ici s) τ := fun τ hτ ↦ by
      simpa only [M₁_s, Matrix.toEuclideanCLM_apply] using hξ_sol τ hτ
    have hgron := propagator_perturbation_exp_bound hm₀ hs hts (by positivity)
      hM₀_s_cont hM₁_s_cont hΦ₀_bound hdiff_s hξ_sol'
    have hexp_le : -α₀ + m₀ * (M₀ * K * ε) ≤ -α := by
      have h1 : ε * (m₀ * M₀ * K + 1) < α₀ / 2 := by
        have hmul := mul_lt_mul_of_pos_right hε₁_lt (by positivity : 0 < m₀ * M₀ * K + 1)
        dsimp only [ε₁] at hmul
        rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv] at hmul
        have h2 : α₀ / (2 * (m₀ * M₀ * K + 1)) * (m₀ * M₀ * K + 1) = α₀ / 2 := by
          field_simp
        nlinarith
      have h2 : m₀ * (M₀ * K * ε) ≤ ε * (m₀ * M₀ * K + 1) := by nlinarith [hε.le]
      dsimp only [α]
      linarith
    have hexp_mono : Real.exp ((-α₀ + m₀ * (M₀ * K * ε)) * (t - s)) ≤ Real.exp (-α * (t - s)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_le (sub_nonneg.mpr hts))
    exact hgron.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_mono hm₀.le) (norm_nonneg _))
  have hζ_bound : ‖ζ t‖ ≤ K₁ * Real.exp (-α * (t - s)) * ‖ζ s‖ := by
    let M₀_f : ℝ → (EuclideanSpace ℝ (Fin n_f) →L[ℝ] EuclideanSpace ℝ (Fin n_f)) :=
      fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))
    let M₁_f : ℝ → (EuclideanSpace ℝ (Fin n_f) →L[ℝ] EuclideanSpace ℝ (Fin n_f)) :=
      fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ε⁻¹ • D τ + L τ * B τ)
    have hM₀_f_cont : Continuous M₀_f := hD_clamp_cont.const_smul ε⁻¹
    have hM₁_f_cont : ContinuousOn M₁_f (Ici s) :=
      Matrix.continuous_toEuclideanCLM.comp_continuousOn
        (((hD_cont.mono (Ici_subset_Ici.mpr hs)).const_smul ε⁻¹).add
          (continuousOn_rectMatMul (hL_cont.mono (Ici_subset_Ici.mpr hs))
            (hB_cont.mono (Ici_subset_Ici.mpr hs))))
    have hΦ_f_bound : ∀ a b : ℝ, t₀ ≤ a → a ≤ b →
        ‖TauCeti.linearPropagator M₀_f b a‖ ≤ K₁ * Real.exp (-(α₁ / ε) * (b - a)) := by
      intro a b _ hab
      have hfast := hPhi_fast ε hε hε_fast_lt a b hab
      have hnorm : ‖TauCeti.linearPropagator M₀_f b a‖ = ‖fastMatrixPropagator D t₀ ε b a‖ := by
        dsimp only [M₀_f]
        rw [fastMatrixPropagator_def, ← Matrix.l2_opNorm_toEuclideanCLM,
          StarAlgEquiv.apply_symm_apply]
      rwa [hnorm]
    have hdiff_f : ∀ τ ∈ Icc s t, ‖M₁_f τ - M₀_f τ‖ ≤ M_L * M₀ := by
      intro τ hτ
      have hτ₀ : τ ∈ Ici t₀ := hs.trans hτ.1
      have hmax : max τ t₀ = τ := max_eq_left hτ₀
      have hsub : M₁_f τ - M₀_f τ = Matrix.toEuclideanCLM (𝕜 := ℝ) (L τ * B τ) := by
        dsimp only [M₁_f, M₀_f]
        rw [hmax, map_add, map_smul, add_sub_cancel_left]
      calc ‖M₁_f τ - M₀_f τ‖
          = ‖L τ * B τ‖ := by rw [hsub, Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ ‖L τ‖ * ‖B τ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ M_L * M₀ := mul_le_mul (hL_ub τ hτ₀) (hUb_mat τ hτ₀).2.1 (norm_nonneg _)
            (by positivity)
    have hζ_sol' : ∀ τ ∈ Ici s, HasDerivWithinAt ζ (M₁_f τ (ζ τ)) (Ici s) τ := fun τ hτ ↦ by
      simpa only [M₁_f, Matrix.toEuclideanCLM_apply] using hζ_sol τ hτ
    have hgron := propagator_perturbation_exp_bound (by positivity) hs hts (by positivity)
      hM₀_f_cont hM₁_f_cont hΦ_f_bound hdiff_f hζ_sol'
    have hexp_le : -(α₁ / ε) + K₁ * (M_L * M₀) ≤ -α := by
      have hmul := mul_lt_mul_of_pos_right hε₂_lt (by positivity : 0 < K₁ * M_L * M₀ + α₀ / 2 + 1)
      have hcancel : ε₂ * (K₁ * M_L * M₀ + α₀ / 2 + 1) = α₁ := by
        dsimp only [ε₂]
        exact div_mul_cancel₀ α₁ (by positivity)
      rw [hcancel] at hmul
      have hdiv : K₁ * (M_L * M₀) + α₀ / 2 < α₁ / ε :=
        (lt_div_iff₀ hε).mpr (by nlinarith : (K₁ * (M_L * M₀) + α₀ / 2) * ε < α₁)
      dsimp only [α]
      linarith
    have hexp_mono :
        Real.exp ((-(α₁ / ε) + K₁ * (M_L * M₀)) * (t - s)) ≤ Real.exp (-α * (t - s)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_le (sub_nonneg.mpr hts))
    exact hgron.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_mono (by positivity)) (norm_nonneg _))
  have hη_bound : ‖η t‖ ≤ (m₀ + K₁) * Real.exp (-α * (t - s)) * ‖η s‖ := by
    have hsplit := norm_le_slowProj_add_fastProj (η t)
    have hξs : ‖ξ s‖ ≤ ‖η s‖ := norm_slowProj_le (η s)
    have hζs : ‖ζ s‖ ≤ ‖η s‖ := norm_fastProj_le (η s)
    calc ‖η t‖
        ≤ ‖ξ t‖ + ‖ζ t‖ := hsplit
      _ ≤ m₀ * Real.exp (-α * (t - s)) * ‖ξ s‖ +
            K₁ * Real.exp (-α * (t - s)) * ‖ζ s‖ := add_le_add hξ_bound hζ_bound
      _ ≤ m₀ * Real.exp (-α * (t - s)) * ‖η s‖ +
            K₁ * Real.exp (-α * (t - s)) * ‖η s‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hξs (by positivity))
            (mul_le_mul_of_nonneg_left hζs (by positivity))
      _ = (m₀ + K₁) * Real.exp (-α * (t - s)) * ‖η s‖ := by ring
  have hy_norm_t : ‖y t‖ ≤ M_T * ‖η t‖ := by
    calc ‖y t‖
        = ‖rectToEuclideanCLM (kokotovicTransform ε (L t) (H t)) (η t)‖ := by
            rw [rectToEuclideanCLM_apply, hy_eq t]
      _ ≤ ‖rectToEuclideanCLM (kokotovicTransform ε (L t) (H t))‖ * ‖η t‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_T * ‖η t‖ := by
            rw [norm_rectToEuclideanCLM]
            exact mul_le_mul_of_nonneg_right (hT_ub t (hs.trans hts)) (norm_nonneg _)
  have hη_norm_s : ‖η s‖ ≤ M_Tinv * ‖y s‖ := by
    calc ‖η s‖
        = ‖rectToEuclideanCLM (kokotovicTransformInv ε (L s) (H s)) (y s)‖ := rfl
      _ ≤ ‖rectToEuclideanCLM (kokotovicTransformInv ε (L s) (H s))‖ * ‖y s‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_Tinv * ‖y s‖ := by
            rw [norm_rectToEuclideanCLM]
            exact mul_le_mul_of_nonneg_right (hTinv_ub s hs) (norm_nonneg _)
  calc ‖y t‖
      ≤ M_T * ‖η t‖ := hy_norm_t
    _ ≤ M_T * ((m₀ + K₁) * Real.exp (-α * (t - s)) * ‖η s‖) :=
          mul_le_mul_of_nonneg_left hη_bound hMT_pos.le
    _ ≤ M_T * ((m₀ + K₁) * Real.exp (-α * (t - s)) * (M_Tinv * ‖y s‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_norm_s (by positivity)) hMT_pos.le
    _ = m * Real.exp (-α * (t - s)) * ‖y s‖ := by
          dsimp only [m]
          ring

/-- Specialization of `ODE.kokotovic_exists_decoupling` to $[0, +\infty)$. -/
theorem kokotovic_exists_decoupling_atZero {n_r n_f : ℕ}
    {A A' : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B B' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {C C' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ}
    (hC1 : HasBoundedC1BlocksOn A A' B B' C C' D D' 0)
    (hD : IsUniformHurwitzOn D 0) :
    ∃ εStar K : ℝ, 0 < εStar ∧ 0 ≤ K ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar →
        ∃ (L L' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ)
          (H H' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ),
          ContinuousOn L' (Ici 0) ∧ ContinuousOn H' (Ici 0) ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L (L' t) (Ici 0) t ∧
            HasDerivWithinAt H (H' t) (Ici 0) t) ∧
          (∀ t ∈ Ici (0 : ℝ),
            ε • L' t = D t * L t - C t - ε • (L t * (A t - B t * L t)) ∧
            -ε • H' t =
              H t * D t - B t + ε • (H t * L t * B t) - ε • ((A t - B t * L t) * H t)) ∧
          (∀ t ∈ Ici (0 : ℝ),
            ‖rectToEuclideanCLM (L t - (D t)⁻¹ * C t)‖ ≤ K * ε ∧
            ‖rectToEuclideanCLM (H t - B t * (D t)⁻¹)‖ ≤ K * ε) :=
  kokotovic_exists_decoupling hC1 hD

/-- Specialization of `ODE.kokotovic_ltv_exponential_stability` to $[0, +\infty)$, including both
uniform exponential and uniform asymptotic stability. -/
theorem kokotovic_ltv_exponential_stability_atZero {n_r n_f : ℕ}
    {A A' : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B B' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {C C' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ}
    (hC1 : HasBoundedC1BlocksOn A A' B B' C C' D D' 0)
    (hD : IsUniformHurwitzOn D 0)
    (hSlow : IsUniformlyAsymptoticallyStableLTVOn (fun t ↦ A t - B t * (D t)⁻¹ * C t) 0) :
    ∃ εStar m α : ℝ, 0 < εStar ∧ 0 < m ∧ 0 < α ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar →
        IsUniformlyExponentiallyStableLTVOn
          (fun t ↦ singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t)) 0 m α ∧
        IsUniformlyAsymptoticallyStableLTVOn
          (fun t ↦ singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t)) 0 := by
  obtain ⟨εStar, m, α, hε, hm, hα, hexp⟩ := kokotovic_ltv_exponential_stability hC1 hD hSlow
  exact ⟨εStar, m, α, hε, hm, hα, fun ε h1 h2 ↦
    ⟨hexp ε h1 h2, (hexp ε h1 h2).isUniformlyAsymptoticallyStableLTVOn⟩⟩

end DecouplingAndStability


/-! ### 3. Unmarked Base Case and Instability Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Unconditional Constant Decoupled Base Case** (standard Lean axioms): when $B \equiv 0$ and
$C \equiv 0$ with constant matrices $A_0, D_0$, the zero decoupling pair $(L_\varepsilon,
H_\varepsilon) = (0, 0)$ unconditionally satisfies the differential Sylvester decoupling equations
and $O(\varepsilon)$ error bounds on $[t_0, +\infty)$ for every $\varepsilon > 0$ with $K = 0$. -/
theorem kokotovic_exists_decoupling_const {n_r n_f : ℕ}
    (A₀ : Matrix (Fin n_r) (Fin n_r) ℝ) (D₀ : Matrix (Fin n_f) (Fin n_f) ℝ) (t₀ : ℝ) :
    let B₀ : Matrix (Fin n_r) (Fin n_f) ℝ := 0
    let C₀ : Matrix (Fin n_f) (Fin n_r) ℝ := 0
    ∀ ε : ℝ, 0 < ε →
      ∃ (L L' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ)
        (H H' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ),
        ContinuousOn L' (Ici t₀) ∧ ContinuousOn H' (Ici t₀) ∧
        (∀ t ∈ Ici t₀, HasDerivWithinAt L (L' t) (Ici t₀) t ∧
          HasDerivWithinAt H (H' t) (Ici t₀) t) ∧
        (∀ _t ∈ Ici t₀,
          ε • L' _t = D₀ * L _t - C₀ - ε • (L _t * (A₀ - B₀ * L _t)) ∧
          -ε • H' _t =
            H _t * D₀ - B₀ + ε • (H _t * L _t * B₀) - ε • ((A₀ - B₀ * L _t) * H _t)) ∧
        (∀ _t ∈ Ici t₀,
          ‖rectToEuclideanCLM (L _t - D₀⁻¹ * C₀)‖ ≤ 0 * ε ∧
          ‖rectToEuclideanCLM (H _t - B₀ * D₀⁻¹)‖ ≤ 0 * ε) := by
  intro B₀ C₀ ε _
  let zeroL : Matrix (Fin n_f) (Fin n_r) ℝ := 0
  let zeroH : Matrix (Fin n_r) (Fin n_f) ℝ := 0
  refine ⟨fun _ ↦ zeroL, fun _ ↦ zeroL, fun _ ↦ zeroH, fun _ ↦ zeroH,
    continuousOn_const, continuousOn_const,
    fun t _ ↦ ⟨hasDerivWithinAt_const t (Ici t₀) zeroL, hasDerivWithinAt_const t (Ici t₀) zeroH⟩,
    fun _ _ ↦ ⟨by simp [zeroL, B₀, C₀], by simp [zeroL, zeroH, B₀]⟩, fun _ _ ↦ ?_⟩
  simp [zeroL, zeroH, B₀, C₀, norm_rectToEuclideanCLM]

/-- **Sharpness of the Fast Hurwitz Gap Hypothesis** (standard Lean axioms): on $\mathbb{R}^1
\times \mathbb{R}^1$, the constant blocks $A = [-1]$, $B = [0]$, $C = [0]$, $D = [1]$ satisfy
`HasBoundedC1BlocksOn` and `IsUniformlyAsymptoticallyStableLTVOn` for the reduced slow system
$\dot x_s = -x_s$ on $[0, +\infty)$, whereas $D = [1]$ violates `IsUniformHurwitzOn` and for every
$\varepsilon > 0$ and every $m, \alpha > 0$, $\dot y = \mathcal{M}_\varepsilon y$ fails
`IsUniformlyExponentiallyStableLTVOn`. -/
theorem kokotovic_not_exp_stable_of_fast_unstable :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let D : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    HasBoundedC1BlocksOn A (fun _ ↦ 0) B (fun _ ↦ 0) C (fun _ ↦ 0) D (fun _ ↦ 0) 0 ∧
    IsUniformlyAsymptoticallyStableLTVOn (fun t ↦ A t - B t * (D t)⁻¹ * C t) 0 ∧
    ¬ IsUniformHurwitzOn D 0 ∧
    ∀ ε m α : ℝ, 0 < ε → ¬ IsUniformlyExponentiallyStableLTVOn
      (fun t ↦ singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t)) 0 m α := by
  intro A B C D
  have hC1 : HasBoundedC1BlocksOn A (fun _ ↦ 0) B (fun _ ↦ 0) C (fun _ ↦ 0) D (fun _ ↦ 0) 0 :=
    hasBoundedC1BlocksOn_const (-1) 0 0 1 0
  have hSlow_exp : IsUniformlyExponentiallyStableLTVOn
      (fun t ↦ A t - B t * (D t)⁻¹ * C t) 0 1 1 := by
    refine ⟨one_pos, one_pos, fun s _ x hx t hts ↦ ?_⟩
    rcases eq_or_lt_of_le hts with rfl | hlt
    · simp
    · let g : ℝ → ℝ := fun τ ↦ Real.exp τ * x τ 0
      have hg_deriv_Ici : ∀ τ ∈ Ici s, HasDerivWithinAt g 0 (Ici s) τ := fun τ hτ ↦ by
        have hx0 : HasDerivWithinAt (fun r ↦ x r 0) (-x τ 0) (Ici s) τ := by
          let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
          have hp := proj0.hasFDerivAt.comp_hasDerivWithinAt τ (hx τ hτ)
          refine hp.congr_deriv ?_
          have hM : A τ - B τ * (D τ)⁻¹ * C τ = -1 := by simp [A, B, C, D]
          dsimp only
          rw [hM]
          simp [proj0]
        refine ((Real.hasDerivAt_exp τ).hasDerivWithinAt.mul hx0).congr_deriv ?_
        ring
      have hg_cont : ContinuousOn g (Icc s t) :=
        fun τ hτ ↦ (hg_deriv_Ici τ hτ.1).continuousWithinAt.mono (Icc_subset_Ici_self)
      have hg_deriv_Ioo : ∀ τ ∈ Ioo s t, HasDerivAt g 0 τ := fun τ hτ ↦
        (hg_deriv_Ici τ hτ.1.le).hasDerivAt
          (mem_of_superset (Ioi_mem_nhds hτ.1) Ioi_subset_Ici_self)
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hg_cont hg_deriv_Ioo
      have hdiff_zero : g t - g s = 0 :=
        (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      have hg_eq : Real.exp t * x t 0 = Real.exp s * x s 0 := sub_eq_zero.mp hdiff_zero
      have hxt0 : x t 0 = Real.exp (-(t - s)) * x s 0 := by
        have h1 := congrArg (Real.exp (-t) * ·) hg_eq
        dsimp only at h1
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← mul_assoc,
          ← Real.exp_add] at h1
        have heq_exp : -t + s = -(t - s) := by ring
        rwa [heq_exp] at h1
      have hxt : x t = Real.exp (-(t - s)) • x s := by
        ext i; fin_cases i; exact hxt0
      rw [hxt, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp [neg_sub]
  have hNotHurwitz : ¬ IsUniformHurwitzOn D 0 := by
    rintro ⟨c₁, hc₁, hgap⟩
    have h1 := hgap 0 (le_rfl : (0 : ℝ) ∈ Ici 0) 1
    have hroot : aeval (1 : ℂ) (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = 0 := by
      simp [Matrix.charpoly_one]
    have hle := h1 hroot
    simp at hle
    linarith
  refine ⟨hC1, hSlow_exp.isUniformlyAsymptoticallyStableLTVOn, hNotHurwitz,
    fun ε m α hε hexp ↦ ?_⟩
  obtain ⟨hm, hα, hdec⟩ := hexp
  let e₂ : EuclideanSpace ℝ (Fin (1 + 1)) :=
    (WithLp.equiv 2 (Fin (1 + 1) → ℝ)).symm ![0, 1]
  let y : ℝ → EuclideanSpace ℝ (Fin (1 + 1)) := fun τ ↦ Real.exp (ε⁻¹ * τ) • e₂
  have hy_sol : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt y
      (Matrix.toEuclideanLin (singularlyPerturbedMatrix ε (A τ) (B τ) (C τ) (D τ)) (y τ))
      (Ici 0) τ := fun τ _ ↦ by
    have hd1 : HasDerivAt (fun r ↦ Real.exp (ε⁻¹ * r)) (ε⁻¹ * Real.exp (ε⁻¹ * τ)) τ := by
      have hcomp := (Real.hasDerivAt_exp (ε⁻¹ * τ)).scomp τ
        ((hasDerivAt_id τ).const_mul ε⁻¹)
      refine hcomp.congr_deriv ?_
      simp [mul_comm]
    refine (hd1.smul_const e₂).hasDerivWithinAt.congr_deriv ?_
    have hsymm0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
    have hsymm1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
    ext i
    fin_cases i
    · simp [y, e₂, singularlyPerturbedMatrix_def, block2x2Matrix_def, A, B, C, D,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsymm0, hsymm1]
    · simp [y, e₂, singularlyPerturbedMatrix_def, block2x2Matrix_def, A, B, C, D,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsymm0, hsymm1,
        mul_comm]
  have hy_norm : ∀ τ : ℝ, ‖y τ‖ = Real.exp (ε⁻¹ * τ) := fun τ ↦ by
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e₂, Fin.sum_univ_two]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₂_norm, mul_one]
  let T : ℝ := max 1 (ε * (Real.log (m + 1) + 1))
  have hT_nonneg : (0 : ℝ) ≤ T := by positivity
  have hbound := hdec 0 le_rfl y hy_sol T hT_nonneg
  rw [hy_norm T, hy_norm 0, mul_zero, Real.exp_zero, mul_one, sub_zero] at hbound
  have hexp_le1 : Real.exp (-α * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hm_ub : m * Real.exp (-α * T) ≤ m := by nlinarith [Real.exp_pos (-α * T)]
  have hlog_lt : Real.log (m + 1) < ε⁻¹ * T := by
    have hT_ge : ε * (Real.log (m + 1) + 1) ≤ T := le_max_right _ _
    have h1 : Real.log (m + 1) + 1 ≤ ε⁻¹ * T := by
      have hmul := mul_le_mul_of_nonneg_left hT_ge (inv_pos.mpr hε).le
      rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at hmul
    linarith
  have hm1_lt : m + 1 < Real.exp (ε⁻¹ * T) := by
    rw [← Real.exp_log (by positivity : 0 < m + 1)]
    exact Real.exp_lt_exp.mpr hlog_lt
  linarith

/-- **Sharpness of the Slow Uniform Asymptotic Stability Hypothesis** (standard Lean axioms): on
$\mathbb{R}^1 \times \mathbb{R}^1$, the constant blocks $A = [1]$, $B = [0]$, $C = [0]$,
$D = [-1]$ satisfy `HasBoundedC1BlocksOn` and `IsUniformHurwitzOn D 0` ($c_1 = 1$), whereas the
reduced slow system $\dot x_s = x_s$ fails `IsUniformlyAsymptoticallyStableLTVOn` and for every
$\varepsilon > 0$ and $m, \alpha > 0$, $\dot y = \mathcal{M}_\varepsilon y$ fails
`IsUniformlyExponentiallyStableLTVOn`. -/
theorem kokotovic_not_exp_stable_of_slow_unstable :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let D : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    HasBoundedC1BlocksOn A (fun _ ↦ 0) B (fun _ ↦ 0) C (fun _ ↦ 0) D (fun _ ↦ 0) 0 ∧
    IsUniformHurwitzOn D 0 ∧
    ¬ IsUniformlyAsymptoticallyStableLTVOn (fun t ↦ A t - B t * (D t)⁻¹ * C t) 0 ∧
    ∀ ε m α : ℝ, 0 < ε → ¬ IsUniformlyExponentiallyStableLTVOn
      (fun t ↦ singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t)) 0 m α := by
  intro A B C D
  have hC1 : HasBoundedC1BlocksOn A (fun _ ↦ 0) B (fun _ ↦ 0) C (fun _ ↦ 0) D (fun _ ↦ 0) 0 :=
    hasBoundedC1BlocksOn_const 1 0 0 (-1) 0
  have hHurwitz : IsUniformHurwitzOn D 0 :=
    IsUniformHurwitzOn.of_const Matrix.isHurwitzStable_neg_one 0
  have hNotSlow : ¬ IsUniformlyAsymptoticallyStableLTVOn
      (fun t ↦ A t - B t * (D t)⁻¹ * C t) 0 := by
    rintro ⟨hstab, _⟩
    obtain ⟨δ, hδ, hδ_bound⟩ := hstab 1 one_pos
    let e₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [e₁]
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ (c * Real.exp τ) • e₁
    have hx_sol : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt x
        (Matrix.toEuclideanLin (A τ - B τ * (D τ)⁻¹ * C τ) (x τ)) (Ici 0) τ := fun τ _ ↦ by
      have hd1 : HasDerivAt (fun r ↦ c * Real.exp r) (c * Real.exp τ) τ :=
        (Real.hasDerivAt_exp τ).const_mul c
      refine (hd1.smul_const e₁).hasDerivWithinAt.congr_deriv ?_
      have hM : A τ - B τ * (D τ)⁻¹ * C τ = 1 := by simp [A, B, C, D]
      rw [hM]; ext i; simp [x]
    have hx0 : ‖x 0‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he₁_norm, mul_one, Real.exp_zero, mul_one]
      exact half_lt_self hδ
    let T : ℝ := max 0 (Real.log (2 / c))
    have hxt := hδ_bound 0 le_rfl x hx_sol hx0 T (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₁_norm, mul_one] at hxt
    have hexp_ge : 2 / c ≤ Real.exp T := by
      rw [← Real.exp_log (div_pos two_pos hc_pos)]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    have hge2 : 2 ≤ c * Real.exp T := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ge hc_pos.le
      rwa [mul_div_cancel₀ 2 hc_pos.ne'] at hmul
    linarith
  refine ⟨hC1, hHurwitz, hNotSlow, fun ε m α _ hexp ↦ ?_⟩
  obtain ⟨hm, hα, hdec⟩ := hexp
  let e₁ : EuclideanSpace ℝ (Fin (1 + 1)) :=
    (WithLp.equiv 2 (Fin (1 + 1) → ℝ)).symm ![1, 0]
  let y : ℝ → EuclideanSpace ℝ (Fin (1 + 1)) := fun τ ↦ Real.exp τ • e₁
  have hy_sol : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt y
      (Matrix.toEuclideanLin (singularlyPerturbedMatrix ε (A τ) (B τ) (C τ) (D τ)) (y τ))
      (Ici 0) τ := fun τ _ ↦ by
    refine ((Real.hasDerivAt_exp τ).smul_const e₁).hasDerivWithinAt.congr_deriv ?_
    have hsymm0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
    have hsymm1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
    ext i
    fin_cases i
    · simp [y, e₁, singularlyPerturbedMatrix_def, block2x2Matrix_def, A, B, C, D,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsymm0, hsymm1]
    · simp [y, e₁, singularlyPerturbedMatrix_def, block2x2Matrix_def, A, B, C, D,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsymm0, hsymm1]
  have hy_norm : ∀ τ : ℝ, ‖y τ‖ = Real.exp τ := fun τ ↦ by
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e₁, Fin.sum_univ_two]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₁_norm, mul_one]
  let T : ℝ := max 1 (Real.log (m + 1) + 1)
  have hT_nonneg : (0 : ℝ) ≤ T := by positivity
  have hbound := hdec 0 le_rfl y hy_sol T hT_nonneg
  rw [hy_norm T, hy_norm 0, Real.exp_zero, mul_one, sub_zero] at hbound
  have hexp_le1 : Real.exp (-α * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hm_ub : m * Real.exp (-α * T) ≤ m := by nlinarith [Real.exp_pos (-α * T)]
  have hlog_lt : Real.log (m + 1) < T := by
    have hT_ge : Real.log (m + 1) + 1 ≤ T := le_max_right _ _
    linarith
  have hm1_lt : m + 1 < Real.exp T := by
    rw [← Real.exp_log (by positivity : 0 < m + 1)]
    exact Real.exp_lt_exp.mpr hlog_lt
  linarith

end WitnessesAndSharpness

end ODE
