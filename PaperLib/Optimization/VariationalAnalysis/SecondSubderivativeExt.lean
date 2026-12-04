module

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Extended-Real Directional Derivatives, Second Subderivatives, and Sharp/Strong Minimizers

Variational first- and second-order optimality theory for extended-real-valued functions
`φ : E → EReal` on real normed and inner product spaces under standard Lean axioms (Polyak,
*Introduction to Optimization*, 1987, Ch. 5; Rockafellar & Wets, *Variational Analysis*, 1998,
Ch. 8 & Ch. 13; Bonnans & Shapiro, *Perturbation Analysis of Optimization Problems*, 2000):

1. **Sharp and strong minimizers** (`IsSharpMinimizerWith`, `IsSharpMinimizer`,
   `IsStrongMinimizerWith`, `IsStrongMinimizer`): local linear and quadratic growth conditions,
   sharp-to-strong implication, strict local optimality, and convex global uniqueness and
   first-order subdifferential stationarity.
2. **Extended-real directional derivative** (`erealDirDeriv`): positive homogeneity, convex secant
   monotonicity, infimum and right-hand limit formulas, global subgradient-type minorization
   `φ x₀ + erealDirDeriv φ x₀ (x - x₀) ≤ φ x`, compatibility with `TauCeti.rightDirDeriv`, and
   exact splitting over affine-subspace indicators.
3. **First-order characterization of sharp convex minimizers**: equivalence of sharp minimization
   with linear lower bounds on `erealDirDeriv`, automatic globalization under convexity, sphere
   compactness characterization in finite dimensions when `erealDirDeriv φ x₀` is lower
   semicontinuous, and a two-dimensional proper lower-semicontinuous convex counterexample showing
   necessity of directional-derivative lower semicontinuity.
4. **Second subderivative** (`secondSubderivative`): nonnegativity, vanishing at zero, and
   degree-2 positive homogeneity at subgradients; directional-derivative criticality where the
   second subderivative is finite; the smooth $C^2$ Hessian quadratic form and composite sum rule;
   affine subspace indicator calculus; and finite-dimensional characterizations of convex strong
   minimizers via quadratic lower bounds and triviality of the second-subderivative kernel.

## Main declarations

- `VariationalAnalysis.IsSharpMinimizerWith`, `VariationalAnalysis.IsSharpMinimizer`,
  `VariationalAnalysis.IsStrongMinimizerWith`, `VariationalAnalysis.IsStrongMinimizer`,
  `VariationalAnalysis.IsSharpMinimizer.isStrongMinimizer`,
  `VariationalAnalysis.IsStrongMinimizer.strict_local_min`,
  `VariationalAnalysis.IsStrongMinimizer.unique_global_min_of_convex`,
  `VariationalAnalysis.IsStrongMinimizer.zero_mem_erealSubdifferential_of_convex`.
- `VariationalAnalysis.erealDirDeriv`, `VariationalAnalysis.erealDirDeriv_zero_right`,
  `VariationalAnalysis.erealDirDeriv_smul_of_pos`,
  `VariationalAnalysis.erealDirDeriv_eq_sInf_Ioi`,
  `VariationalAnalysis.tendsto_erealDirDeriv`, `VariationalAnalysis.erealDirDeriv_le_sub`,
  `VariationalAnalysis.erealDirDeriv_coe_eq_rightDirDeriv`,
  `VariationalAnalysis.erealDirDeriv_add_erealIndicator_submodule`,
  `VariationalAnalysis.continuous_erealDirDeriv_coe_of_continuousAt`,
  `VariationalAnalysis.lowerSemicontinuous_erealDirDeriv_add_erealIndicator_submodule`.
- `VariationalAnalysis.isSharpMinimizerWith_iff_forall_erealDirDeriv_ge`,
  `VariationalAnalysis.IsSharpMinimizerWith.global_le`,
  `VariationalAnalysis.isSharpMinimizer_iff_forall_erealDirDeriv_pos_of_lsc`,
  `VariationalAnalysis.exists_proper_lsc_convex_erealDirDeriv_pos_not_isSharpMinimizer`.
- `VariationalAnalysis.secondSubderivative`,
  `VariationalAnalysis.secondSubderivative_nonneg_of_mem_erealSubdifferential`,
  `VariationalAnalysis.secondSubderivative_zero_of_mem_erealSubdifferential`,
  `VariationalAnalysis.secondSubderivative_smul_of_pos`,
  `VariationalAnalysis.inner_le_erealDirDeriv_of_mem_erealSubdifferential`,
  `VariationalAnalysis.erealDirDeriv_eq_inner_of_secondSubderivative_ne_top`,
  `VariationalAnalysis.secondSubderivative_coe_add`,
  `VariationalAnalysis.secondSubderivative_coe_of_contDiffAt`,
  `VariationalAnalysis.secondSubderivative_erealIndicator_submodule`,
  `VariationalAnalysis.secondSubderivative_coe_add_erealIndicator_submodule`,
  `VariationalAnalysis.IsStrongMinimizerWith.le_secondSubderivative`,
  `VariationalAnalysis.isStrongMinimizer_iff_ker_secondSubderivative_eq_bot`,
  `VariationalAnalysis.isStrongMinimizer_iff_secondSubderivative`.
-/

public section

open scoped InnerProductSpace Topology

namespace VariationalAnalysis

/-! ### Internal extended-real and `Filter.liminf` helpers -/

private lemma ereal_coe_add_cancel_left (c : ℝ) (x : EReal) :
    ((-c : ℝ) : EReal) + ((c : EReal) + x) = x := by
  induction x with
  | bot => simp
  | coe r => norm_cast; ring
  | top => simp

private noncomputable def erealAddOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := (c : EReal) + x
  invFun y := ((-c : ℝ) : EReal) + y
  left_inv x := ereal_coe_add_cancel_left c x
  right_inv y := by simpa using ereal_coe_add_cancel_left (-c) y
  map_rel_iff' {a b} := by
    change (c : EReal) + a ≤ (c : EReal) + b ↔ a ≤ b
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_right h (c : EReal)⟩
    simpa only [ereal_coe_add_cancel_left] using add_le_add_right h ((-c : ℝ) : EReal)

private lemma ereal_coe_mul_assoc_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : EReal) :
    ((a * b : ℝ) : EReal) * x = (a : EReal) * ((b : EReal) * x) := by
  induction x with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos (mul_pos ha hb), EReal.coe_mul_bot_of_pos hb,
      EReal.coe_mul_bot_of_pos ha]
  | coe r => norm_cast; ring
  | top =>
    rw [EReal.coe_mul_top_of_pos (mul_pos ha hb), EReal.coe_mul_top_of_pos hb,
      EReal.coe_mul_top_of_pos ha]

private noncomputable def erealPosMulOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun x := (c : EReal) * x
  invFun y := ((c⁻¹ : ℝ) : EReal) * y
  left_inv x := by
    dsimp only
    rw [← ereal_coe_mul_assoc_of_pos (inv_pos.mpr hc) hc, inv_mul_cancel₀ hc.ne',
      EReal.coe_one, one_mul]
  right_inv y := by
    dsimp only
    rw [← ereal_coe_mul_assoc_of_pos hc (inv_pos.mpr hc), mul_inv_cancel₀ hc.ne',
      EReal.coe_one, one_mul]
  map_rel_iff' {a b} := EReal.coe_mul_le_coe_mul_iff hc a b

private lemma ereal_coe_add_sub_coe (c : ℝ) (a : EReal) :
    (c : EReal) + (a - (c : EReal)) = a := by
  induction a with
  | bot => simp
  | coe r => norm_cast; ring
  | top => simp

private lemma ereal_le_sub_coe_of_add_le {c : ℝ} {a b : EReal} (h : (c : EReal) + a ≤ b) :
    a ≤ b - (c : EReal) := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add, ← EReal.coe_sub]
  linarith

private lemma ereal_sub_coe_le_of_le_add {c : ℝ} {a b : EReal} (h : a ≤ (c : EReal) + b) :
    a - (c : EReal) ≤ b := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add, ← EReal.coe_sub]
  linarith

private lemma le_liminf_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {c : EReal} {f : α → EReal} (h : ∀ᶠ x in l, c ≤ f x) : c ≤ Filter.liminf f l := by
  rw [← Filter.liminf_const (f := l) (b := c)]
  exact Filter.liminf_le_liminf h

private lemma liminf_coe_add_const {α : Type*} {l : Filter α} (c : ℝ) (B : α → EReal) :
    Filter.liminf (fun x ↦ (c : EReal) + B x) l = (c : EReal) + Filter.liminf B l := by
  change Filter.liminf (fun x ↦ erealAddOrderIso c (B x)) l =
    erealAddOrderIso c (Filter.liminf B l)
  simp only [Filter.liminf_eq_iSup_iInf, map_iSup, map_iInf]

private lemma liminf_coe_mul_of_pos {α : Type*} {l : Filter α} {c : ℝ} (hc : 0 < c)
    (B : α → EReal) :
    Filter.liminf (fun x ↦ (c : EReal) * B x) l = (c : EReal) * Filter.liminf B l := by
  change Filter.liminf (fun x ↦ erealPosMulOrderIso hc (B x)) l =
    erealPosMulOrderIso hc (Filter.liminf B l)
  simp only [Filter.liminf_eq_iSup_iInf, map_iSup, map_iInf]

private lemma liminf_le_liminf_tendsto {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    {ι : α → β} (hι : Filter.Tendsto ι l₁ l₂) (F : β → EReal) :
    Filter.liminf F l₂ ≤ Filter.liminf (F ∘ ι) l₁ := by
  simp only [Filter.liminf_eq_iSup_iInf]
  exact iSup₂_le fun s hs ↦
    le_iSup₂_of_le (ι ⁻¹' s) (hι hs) (le_iInf₂ fun a ha ↦ iInf₂_le (ι a) ha)

private lemma add_liminf_le_liminf_coe_add {α : Type*} {l : Filter α}
    {A : α → ℝ} {r : ℝ} (hA : Filter.Tendsto A l (𝓝 r)) (B : α → EReal) :
    (r : EReal) + Filter.liminf B l ≤ Filter.liminf (fun x ↦ (A x : EReal) + B x) l := by
  have hε : ∀ ε : ℝ, 0 < ε → ((r - ε : ℝ) : EReal) + Filter.liminf B l ≤
      Filter.liminf (fun x ↦ (A x : EReal) + B x) l := by
    intro ε hε
    rw [← liminf_coe_add_const (r - ε) B]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [hA (Ioi_mem_nhds (sub_lt_self r hε))] with x hx
    exact add_le_add_left (EReal.coe_le_coe_iff.mpr (le_of_lt hx)) (B x)
  generalize Filter.liminf B l = L at hε ⊢
  induction L with
  | bot => simp
  | coe s =>
    by_contra hlt
    push Not at hlt
    generalize Filter.liminf (fun x ↦ (A x : EReal) + B x) l = R at hε hlt
    induction R with
    | bot =>
      have := hε 1 zero_lt_one
      norm_cast at this
    | coe t =>
      have ht : t < r + s := EReal.coe_lt_coe_iff.mp hlt
      have h1 := hε ((r + s - t) / 2) (by linarith)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      linarith
    | top => exact absurd hlt (not_lt_of_ge le_top)
  | top =>
    have h1 := hε 1 zero_lt_one
    rw [EReal.coe_add_top] at h1 ⊢
    exact h1

private lemma liminf_coe_add {α : Type*} {l : Filter α}
    {A : α → ℝ} {r : ℝ} (hA : Filter.Tendsto A l (𝓝 r)) (B : α → EReal) :
    Filter.liminf (fun x ↦ (A x : EReal) + B x) l = (r : EReal) + Filter.liminf B l := by
  refine le_antisymm ?_ (add_liminf_le_liminf_coe_add hA B)
  have hneg : ((-r : ℝ) : EReal) + Filter.liminf (fun x ↦ (A x : EReal) + B x) l ≤
      Filter.liminf B l := by
    have h1 := add_liminf_le_liminf_coe_add hA.neg (fun x ↦ (A x : EReal) + B x)
    have hEq : (fun x ↦ ((-A x : ℝ) : EReal) + ((A x : EReal) + B x)) = B :=
      funext fun x ↦ ereal_coe_add_cancel_left (A x) (B x)
    rwa [hEq] at h1
  have h2 := add_le_add_right hneg (r : EReal)
  have h3 := ereal_coe_add_cancel_left (-r) (Filter.liminf (fun x ↦ (A x : EReal) + B x) l)
  rw [neg_neg] at h3
  rwa [h3] at h2

/-! ### Sharp and strong minimizers -/

section SharpAndStrongMinimizers

/-- `x₀` is a sharp (Polyak) local minimizer of `φ : E → EReal` with modulus `c : ℝ` if `0 < c`,
`φ x₀` is finite, and `φ x₀ + c * ‖x - x₀‖ ≤ φ x` on a closed ball of positive radius around
`x₀`. -/
def IsSharpMinimizerWith {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal) (x₀ : E)
    (c : ℝ) : Prop :=
  0 < c ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ ε > 0, ∀ x ∈ Metric.closedBall x₀ ε, φ x₀ + ((c * ‖x - x₀‖ : ℝ) : EReal) ≤ φ x

/-- Definitional unfolding of `VariationalAnalysis.IsSharpMinimizerWith`. -/
theorem isSharpMinimizerWith_def {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal)
    (x₀ : E) (c : ℝ) :
    IsSharpMinimizerWith φ x₀ c = (0 < c ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
      ∃ ε > 0, ∀ x ∈ Metric.closedBall x₀ ε, φ x₀ + ((c * ‖x - x₀‖ : ℝ) : EReal) ≤ φ x) := by rfl

/-- Characterization of `VariationalAnalysis.IsSharpMinimizerWith`. -/
theorem isSharpMinimizerWith_iff {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} {x₀ : E} {c : ℝ} :
    IsSharpMinimizerWith φ x₀ c ↔ 0 < c ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
      ∃ ε > 0, ∀ x ∈ Metric.closedBall x₀ ε, φ x₀ + ((c * ‖x - x₀‖ : ℝ) : EReal) ≤ φ x := by rfl

/-- `x₀` is a sharp local minimizer of `φ : E → EReal` if it is a sharp local minimizer with some
positive modulus `c`. -/
def IsSharpMinimizer {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal) (x₀ : E) : Prop :=
  ∃ c, IsSharpMinimizerWith φ x₀ c

/-- Definitional unfolding of `VariationalAnalysis.IsSharpMinimizer`. -/
theorem isSharpMinimizer_def {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal) (x₀ : E) :
    IsSharpMinimizer φ x₀ = ∃ c, IsSharpMinimizerWith φ x₀ c := by rfl

/-- Characterization of `VariationalAnalysis.IsSharpMinimizer`. -/
theorem isSharpMinimizer_iff {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} {x₀ : E} :
    IsSharpMinimizer φ x₀ ↔ ∃ c, IsSharpMinimizerWith φ x₀ c := by rfl

/-- `x₀` is a strong (quadratic-growth) local minimizer of `φ : E → EReal` with modulus `κ : ℝ` if
`0 < κ`, `φ x₀` is finite, and `φ x₀ + (κ / 2) * ‖x - x₀‖ ^ 2 ≤ φ x` on a closed ball of positive
radius around `x₀`. -/
def IsStrongMinimizerWith {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal) (x₀ : E)
    (κ : ℝ) : Prop :=
  0 < κ ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ, φ x₀ + (((κ / 2) * ‖x - x₀‖ ^ 2 : ℝ) : EReal) ≤ φ x

/-- Definitional unfolding of `VariationalAnalysis.IsStrongMinimizerWith`. -/
theorem isStrongMinimizerWith_def {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal)
    (x₀ : E) (κ : ℝ) :
    IsStrongMinimizerWith φ x₀ κ = (0 < κ ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
      ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ,
        φ x₀ + (((κ / 2) * ‖x - x₀‖ ^ 2 : ℝ) : EReal) ≤ φ x) := by rfl

/-- Characterization of `VariationalAnalysis.IsStrongMinimizerWith`. -/
theorem isStrongMinimizerWith_iff {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} {x₀ : E} {κ : ℝ} :
    IsStrongMinimizerWith φ x₀ κ ↔ 0 < κ ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
      ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ,
        φ x₀ + (((κ / 2) * ‖x - x₀‖ ^ 2 : ℝ) : EReal) ≤ φ x := by rfl

/-- `x₀` is a strong local minimizer of `φ : E → EReal` if it satisfies local quadratic growth
with some positive modulus `κ`. -/
def IsStrongMinimizer {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal) (x₀ : E) : Prop :=
  ∃ κ, IsStrongMinimizerWith φ x₀ κ

/-- Definitional unfolding of `VariationalAnalysis.IsStrongMinimizer`. -/
theorem isStrongMinimizer_def {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal) (x₀ : E) :
    IsStrongMinimizer φ x₀ = ∃ κ, IsStrongMinimizerWith φ x₀ κ := by rfl

/-- Characterization of `VariationalAnalysis.IsStrongMinimizer`. -/
theorem isStrongMinimizer_iff {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} {x₀ : E} :
    IsStrongMinimizer φ x₀ ↔ ∃ κ, IsStrongMinimizerWith φ x₀ κ := by rfl

/-- Every sharp local minimizer is a strong local minimizer. -/
theorem IsSharpMinimizer.isStrongMinimizer {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} {x₀ : E} (h : IsSharpMinimizer φ x₀) : IsStrongMinimizer φ x₀ := by
  rcases h with ⟨c, hc, hbot, htop, ε, hε, hball⟩
  refine ⟨2 * c / ε, by positivity, hbot, htop, ε, hε, fun x hx ↦ ?_⟩
  have hdist : ‖x - x₀‖ ≤ ε := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hquad : (2 * c / ε / 2) * ‖x - x₀‖ ^ 2 ≤ c * ‖x - x₀‖ := by
    have h1 : (2 * c / ε / 2) * ‖x - x₀‖ ^ 2 = (c * ‖x - x₀‖) * (‖x - x₀‖ / ε) := by
      field_simp [hε.ne']
    rw [h1]
    exact mul_le_of_le_one_right (mul_nonneg hc.le (norm_nonneg _)) ((div_le_one hε).mpr hdist)
  exact (add_le_add_right (EReal.coe_le_coe_iff.mpr hquad) (φ x₀)).trans (hball x hx)

/-- Every strong local minimizer on a normed group is a strict local minimizer. -/
theorem IsStrongMinimizer.strict_local_min {E : Type*} [NormedAddCommGroup E]
    {φ : E → EReal} {x₀ : E} (h : IsStrongMinimizer φ x₀) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ, x ≠ x₀ → φ x₀ < φ x := by
  rcases h with ⟨κ, hκ, hbot, htop, δ, hδ, hball⟩
  refine ⟨δ, hδ, fun x hx hne ↦ ?_⟩
  have hnorm : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpos : 0 < (κ / 2) * ‖x - x₀‖ ^ 2 := by positivity
  have hlt : φ x₀ < φ x₀ + (((κ / 2) * ‖x - x₀‖ ^ 2 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hpos)
  exact hlt.trans_le (hball x hx)

/-- Under epigraph convexity, a strong local minimizer is the unique global minimizer. -/
theorem IsStrongMinimizer.unique_global_min_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} {x₀ : E}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (h : IsStrongMinimizer φ x₀) :
    ∀ x : E, x ≠ x₀ → φ x₀ < φ x := by
  rcases h with ⟨κ, hκ, hbot, htop, hrest⟩
  obtain ⟨δ, hδ, hstrict⟩ := IsStrongMinimizer.strict_local_min ⟨κ, hκ, hbot, htop, hrest⟩
  intro x hne
  by_contra hle
  push Not at hle
  have hnorm : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set t : ℝ := min (1 / 2) (δ / (2 * ‖x - x₀‖))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_dist : t * ‖x - x₀‖ ≤ δ :=
    calc t * ‖x - x₀‖ ≤ (δ / (2 * ‖x - x₀‖)) * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm.le
      _ = δ / 2 := by field_simp [hnorm.ne']
      _ ≤ δ := by linarith
  set xt : E := (1 - t) • x₀ + t • x
  have hxt_sub : xt - x₀ = t • (x - x₀) := by simp only [xt, smul_sub, sub_smul, one_smul]; abel
  have hxt_mem : xt ∈ Metric.closedBall x₀ δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hxt_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact ht_dist
  have hxt_ne : xt ≠ x₀ := fun hEq ↦ by
    have : t • (x - x₀) = 0 := by rw [← hxt_sub, hEq, sub_self]
    rcases smul_eq_zero.mp this with ht0 | h0
    · linarith
    · exact hne (sub_eq_zero.mp h0)
  have hlt_xt : φ x₀ < φ xt := hstrict xt hxt_mem hxt_ne
  have hx₀_epi : (x₀, (φ x₀).toReal) ∈ {p : E × ℝ | φ p.1 ≤ p.2} := by
    change φ x₀ ≤ ((φ x₀).toReal : EReal); rw [EReal.coe_toReal htop hbot]
  have hx_epi : (x, (φ x₀).toReal) ∈ {p : E × ℝ | φ p.1 ≤ p.2} := by
    change φ x ≤ ((φ x₀).toReal : EReal); rwa [EReal.coe_toReal htop hbot]
  have hcomb := hconv hx₀_epi hx_epi (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  change φ xt ≤ (((1 - t) * (φ x₀).toReal + t * (φ x₀).toReal : ℝ) : EReal) at hcomb
  have hr : (1 - t) * (φ x₀).toReal + t * (φ x₀).toReal = (φ x₀).toReal := by ring
  rw [hr, EReal.coe_toReal htop hbot] at hcomb
  exact not_lt_of_ge hcomb hlt_xt

/-- Under epigraph convexity on a real inner product space, every strong local minimizer satisfies
first-order subdifferential optimality `0 ∈ Optimization.erealSubdifferential φ x₀`. -/
theorem IsStrongMinimizer.zero_mem_erealSubdifferential_of_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x₀ : H}
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (h : IsStrongMinimizer φ x₀) :
    (0 : H) ∈ Optimization.erealSubdifferential φ x₀ := by
  have huniq := h.unique_global_min_of_convex hconv
  rcases h with ⟨_, _, hbot, htop, _⟩
  rw [Optimization.mem_erealSubdifferential_iff]
  refine ⟨hbot, htop, fun y ↦ ?_⟩
  simp only [inner_zero_left, EReal.coe_zero, add_zero]
  by_cases hy : y = x₀
  · subst hy; exact le_rfl
  · exact (huniq y hy).le

end SharpAndStrongMinimizers

/-! ### Extended-real directional derivative -/

section ERealDirDeriv

/-- Extended-real one-sided directional derivative of `φ : E → EReal` at `x₀` in direction `w`,
defined as the lower limit of `(φ (x₀ + t • w) - (φ x₀).toReal) / t` as `t → 0⁺`. -/
noncomputable def erealDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E → EReal) (x₀ w : E) : EReal :=
  Filter.liminf (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • w) - (φ x₀).toReal)) (𝓝[>] 0)

/-- Definitional unfolding of `VariationalAnalysis.erealDirDeriv`. -/
theorem erealDirDeriv_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E → EReal) (x₀ w : E) :
    erealDirDeriv φ x₀ w =
      Filter.liminf (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • w) - (φ x₀).toReal))
        (𝓝[>] 0) := by rfl

/-- At a point where `φ x₀` is finite, the directional derivative in direction `0` is `0`. -/
@[simp, grind =]
theorem erealDirDeriv_zero_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} {x₀ : E} (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤) :
    erealDirDeriv φ x₀ 0 = 0 := by
  rw [erealDirDeriv_def]
  have hzero : (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • (0 : E)) - (φ x₀).toReal)) =
      fun _ ↦ 0 := by
    ext t
    rw [smul_zero, add_zero, EReal.coe_toReal htop hbot, EReal.sub_self htop hbot, mul_zero]
  rw [hzero, Filter.liminf_const]

/-- Positive homogeneity of `erealDirDeriv` in the direction argument. -/
theorem erealDirDeriv_smul_of_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E → EReal) (x₀ w : E) {c : ℝ} (hc : 0 < c) :
    erealDirDeriv φ x₀ (c • w) = (c : EReal) * erealDirDeriv φ x₀ w := by
  rw [erealDirDeriv_def, erealDirDeriv_def, ← liminf_coe_mul_of_pos hc]
  let G : ℝ → EReal := fun s ↦ ((s⁻¹ : ℝ) : EReal) * (φ (x₀ + s • w) - (φ x₀).toReal)
  have hcongr : (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • (c • w)) - (φ x₀).toReal))
      =ᶠ[𝓝[>] 0] fun t : ℝ ↦ (c : EReal) * G (t * c) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [G]
    rw [← mul_smul, ← ereal_coe_mul_assoc_of_pos hc (inv_pos.mpr (mul_pos ht hc))]
    have hinv : c * (t * c)⁻¹ = t⁻¹ := by field_simp [hc.ne', ht.ne']
    rw [hinv]
  rw [Filter.liminf_congr hcongr]
  have ht_mul : ∀ {a : ℝ}, 0 < a → Filter.Tendsto (fun t : ℝ ↦ t * a) (𝓝[>] 0) (𝓝[>] 0) := by
    intro a ha
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (fun t : ℝ ↦ t * a) (𝓝 0) (𝓝 (0 * a)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using mul_pos ht ha
  refine le_antisymm ?_ (liminf_le_liminf_tendsto (ht_mul hc) (fun s ↦ (c : EReal) * G s))
  have hle := liminf_le_liminf_tendsto (ht_mul (inv_pos.mpr hc)) (fun t ↦ (c : EReal) * G (t * c))
  have hcomp : ((fun t ↦ (c : EReal) * G (t * c)) ∘ fun s ↦ s * c⁻¹) =
      fun s ↦ (c : EReal) * G s := by
    ext s; simp [mul_assoc, inv_mul_cancel₀ hc.ne']
  rwa [hcomp] at hle

private lemma ereal_secant_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} {x₀ : E} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ z, φ z ≠ ⊥) (htop : φ x₀ ≠ ⊤) (w : E) :
    MonotoneOn (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • w) - (φ x₀).toReal))
      (Set.Ioi 0) := by
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  dsimp only
  by_cases hxt : φ (x₀ + t • w) = ⊤
  · rw [hxt, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]
    exact le_top
  · have ha : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht).mpr hst)
    have hb : 0 ≤ s / t := div_nonneg hs.le ht.le
    have hpt : (1 - s / t) • x₀ + (s / t) • (x₀ + t • w) = x₀ + s • w := by
      rw [smul_add, ← mul_smul, div_mul_cancel₀ _ ht.ne', sub_smul, one_smul]; abel
    have hle := TauCeti.le_coe_of_convex_epigraph hconv htop hxt ha hb (sub_add_cancel 1 (s / t))
    rw [hpt] at hle
    have hsub : φ (x₀ + s • w) - ((φ x₀).toReal : EReal) ≤
        (((s / t) * ((φ (x₀ + t • w)).toReal - (φ x₀).toReal) : ℝ) : EReal) := by
      refine ereal_sub_coe_le_of_le_add (hle.trans_eq ?_)
      norm_cast; ring
    have hmul := (erealPosMulOrderIso (inv_pos.mpr hs)).monotone hsub
    change ((s⁻¹ : ℝ) : EReal) * (φ (x₀ + s • w) - ((φ x₀).toReal : EReal)) ≤
      ((s⁻¹ : ℝ) : EReal) *
        (((s / t) * ((φ (x₀ + t • w)).toReal - (φ x₀).toReal) : ℝ) : EReal) at hmul
    refine hmul.trans_eq ?_
    set rt : ℝ := (φ (x₀ + t • w)).toReal
    have hrt : φ (x₀ + t • w) = (rt : EReal) := (EReal.coe_toReal hxt (hbot (x₀ + t • w))).symm
    rw [hrt, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul]
    congr 1
    field_simp [hs.ne', ht.ne']

private lemma tendsto_sInf_of_monotoneOn_Ioi {q : ℝ → EReal} (hq : MonotoneOn q (Set.Ioi 0)) :
    Filter.Tendsto q (𝓝[>] 0) (𝓝 (sInf (q '' Set.Ioi 0))) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact hb.trans_le (sInf_le ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₀, ht₀ : 0 < t₀, rfl⟩, hqt₀⟩ := sInf_lt_iff.mp hb
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ⟨ht_pos, ht_lt⟩
    exact (hq ht_pos ht₀ ht_lt.le).trans_lt hqt₀

/-- For a proper function with convex epigraph, `erealDirDeriv φ x₀ w` equals the infimum of the
forward difference quotients over `t > 0`. -/
theorem erealDirDeriv_eq_sInf_Ioi {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} {x₀ : E} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ z, φ z ≠ ⊥) (htop : φ x₀ ≠ ⊤) (w : E) :
    erealDirDeriv φ x₀ w =
      sInf ((fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • w) - (φ x₀).toReal)) '' Set.Ioi 0) :=
  (tendsto_sInf_of_monotoneOn_Ioi (ereal_secant_mono hconv hbot htop w)).liminf_eq

/-- For a proper function with convex epigraph, the forward difference quotients converge to
`erealDirDeriv φ x₀ w` as `t → 0⁺`. -/
theorem tendsto_erealDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} {x₀ : E} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ z, φ z ≠ ⊥) (htop : φ x₀ ≠ ⊤) (w : E) :
    Filter.Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • w) - (φ x₀).toReal))
      (𝓝[>] 0) (𝓝 (erealDirDeriv φ x₀ w)) := by
  rw [erealDirDeriv_eq_sInf_Ioi hconv hbot htop w]
  exact tendsto_sInf_of_monotoneOn_Ioi (ereal_secant_mono hconv hbot htop w)

/-- Global directional-derivative minorization for proper convex functions:
`φ x₀ + erealDirDeriv φ x₀ (x - x₀) ≤ φ x`. -/
theorem erealDirDeriv_le_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} {x₀ : E} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ z, φ z ≠ ⊥) (htop : φ x₀ ≠ ⊤) (x : E) :
    φ x₀ + erealDirDeriv φ x₀ (x - x₀) ≤ φ x := by
  have h1 : erealDirDeriv φ x₀ (x - x₀) ≤ φ x - (φ x₀).toReal := by
    rw [erealDirDeriv_eq_sInf_Ioi hconv hbot htop (x - x₀)]
    exact sInf_le ⟨1, zero_lt_one, by simp [add_sub_cancel]⟩
  calc φ x₀ + erealDirDeriv φ x₀ (x - x₀)
      = ((φ x₀).toReal : EReal) + erealDirDeriv φ x₀ (x - x₀) := by
        rw [EReal.coe_toReal htop (hbot x₀)]
    _ ≤ ((φ x₀).toReal : EReal) + (φ x - (φ x₀).toReal) := add_le_add_right h1 _
    _ = φ x := ereal_coe_add_sub_coe (φ x₀).toReal (φ x)

/-- On a real-valued globally convex function `f : E → ℝ`, `erealDirDeriv` of its `EReal` coercion
agrees with `TauCeti.rightDirDeriv`. -/
theorem erealDirDeriv_coe_eq_rightDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x₀ w : E) :
    erealDirDeriv (fun x ↦ (f x : EReal)) x₀ w = (TauCeti.rightDirDeriv f x₀ w : EReal) := by
  have ht := TauCeti.tendsto_rightDirDerivOn hf (Set.mem_univ x₀)
    (u := w) ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩
  rw [TauCeti.rightDirDerivOn_univ] at ht
  rw [erealDirDeriv_def]
  have hcongr : (fun t : ℝ ↦
      ((t⁻¹ : ℝ) : EReal) * ((f (x₀ + t • w) : EReal) - ((f x₀ : EReal).toReal : EReal))) =
      fun t : ℝ ↦ (((f (x₀ + t • w) - f x₀) / t : ℝ) : EReal) := by
    ext t; rw [EReal.toReal_coe]; norm_cast; ring
  rw [hcongr]
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp ht).liminf_eq

/-- Directional derivative splitting for a globally convex function plus the indicator of an
affine subspace `x₀ + V`: `erealDirDeriv` equals `TauCeti.rightDirDeriv` plus the subspace
indicator of `V`. -/
theorem erealDirDeriv_add_erealIndicator_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (V : Submodule ℝ E) (x₀ w : E) :
    erealDirDeriv
        (fun x ↦ (f x : EReal) + Optimization.erealIndicator ((x₀ + ·) '' (V : Set E)) x) x₀ w =
      (TauCeti.rightDirDeriv f x₀ w : EReal) + Optimization.erealIndicator (V : Set E) w := by
  have hx₀ : x₀ ∈ (x₀ + ·) '' (V : Set E) := ⟨0, V.zero_mem, add_zero x₀⟩
  have hmem : ∀ {t : ℝ}, t ≠ 0 → (x₀ + t • w ∈ (x₀ + ·) '' (V : Set E) ↔ w ∈ V) := by
    intro t ht
    exact ⟨fun ⟨v, hv, hvEq⟩ ↦ (Submodule.smul_mem_iff V ht).mp (add_left_cancel hvEq ▸ hv),
      fun hw ↦ ⟨t • w, V.smul_mem t hw, rfl⟩⟩
  by_cases hw : w ∈ (V : Set E)
  · rw [Optimization.erealIndicator_of_mem hw, add_zero,
      ← erealDirDeriv_coe_eq_rightDirDeriv hf x₀ w, erealDirDeriv_def, erealDirDeriv_def]
    refine Filter.liminf_congr ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Optimization.erealIndicator_of_mem hx₀,
      Optimization.erealIndicator_of_mem ((hmem ht.ne').mpr hw), add_zero, add_zero]
  · rw [Optimization.erealIndicator_of_notMem hw, EReal.coe_add_top, erealDirDeriv_def]
    have hcongr : (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) *
        (((f (x₀ + t • w) : EReal) +
            Optimization.erealIndicator ((x₀ + ·) '' (V : Set E)) (x₀ + t • w)) -
          (((f x₀ : EReal) +
            Optimization.erealIndicator ((x₀ + ·) '' (V : Set E)) x₀).toReal : EReal)))
        =ᶠ[𝓝[>] 0] fun _ ↦ (⊤ : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hxt : x₀ + t • w ∉ (x₀ + ·) '' (V : Set E) := fun h ↦ hw ((hmem ht.ne').mp h)
      rw [Optimization.erealIndicator_of_mem hx₀, Optimization.erealIndicator_of_notMem hxt,
        add_zero, EReal.toReal_coe, EReal.coe_add_top, EReal.top_sub_coe,
        EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]
    rw [Filter.liminf_congr hcongr, Filter.liminf_const]

/-- If `f : E → ℝ` is convex on `Set.univ` and continuous at `x₀`, then
`erealDirDeriv (fun x ↦ (f x : EReal)) x₀` is continuous on `E`. -/
theorem continuous_erealDirDeriv_coe_of_continuousAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ : E} (hcont : ContinuousAt f x₀) :
    Continuous (erealDirDeriv (fun x ↦ (f x : EReal)) x₀) := by
  rw [funext (erealDirDeriv_coe_eq_rightDirDeriv hf x₀)]
  have hc := TauCeti.continuous_rightDirDerivOn hf (by simp : x₀ ∈ interior (Set.univ : Set E))
    hcont
  rw [← funext (TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ f x₀)] at hc
  exact continuous_coe_real_ereal.comp hc

private lemma lowerSemicontinuous_erealIndicator_of_isClosed {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsClosed S) : LowerSemicontinuous (Optimization.erealIndicator S) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy0 : (0 : EReal) ≤ y
  · by_cases htop : y = ⊤
    · subst htop; convert isClosed_univ; ext x; simp
    · convert hS using 1; ext x
      by_cases hx : x ∈ S
      · rw [Set.mem_preimage, Set.mem_Iic, Optimization.erealIndicator_of_mem hx]
        exact iff_of_true hy0 hx
      · rw [Set.mem_preimage, Set.mem_Iic, Optimization.erealIndicator_of_notMem hx, top_le_iff]
        exact iff_of_false htop hx
  · convert isClosed_empty; ext x
    by_cases hx : x ∈ S
    · rw [Set.mem_preimage, Set.mem_Iic, Optimization.erealIndicator_of_mem hx]
      exact iff_of_false hy0 False.elim
    · rw [Set.mem_preimage, Set.mem_Iic, Optimization.erealIndicator_of_notMem hx, top_le_iff]
      exact iff_of_false (fun h ↦ hy0 (h ▸ le_top)) False.elim

/-- If `f : E → ℝ` is convex and continuous at `x₀` and `V : Submodule ℝ E` is closed, then the
extended-real directional derivative of `f + erealIndicator (x₀ + V)` at `x₀` is lower
semicontinuous. -/
theorem lowerSemicontinuous_erealDirDeriv_add_erealIndicator_submodule {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ : E}
    (hcont : ContinuousAt f x₀) {V : Submodule ℝ E} (hV : IsClosed (V : Set E)) :
    LowerSemicontinuous (erealDirDeriv
      (fun x ↦ (f x : EReal) + Optimization.erealIndicator ((x₀ + ·) '' (V : Set E)) x) x₀) := by
  rw [funext (erealDirDeriv_add_erealIndicator_submodule hf V x₀)]
  have hc : Continuous (fun w ↦ (TauCeti.rightDirDeriv f x₀ w : EReal)) := by
    rw [← funext (erealDirDeriv_coe_eq_rightDirDeriv hf x₀)]
    exact continuous_erealDirDeriv_coe_of_continuousAt hf hcont
  have hlsc_ind := lowerSemicontinuous_erealIndicator_of_isClosed hV
  exact fun w ↦ hc.continuousAt.lowerSemicontinuousAt.add' (hlsc_ind w)
    (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _)))

end ERealDirDeriv

/-! ### First-order characterization & sharpness counterexample for sharp convex minimizers -/

section SharpMinimizerCharacterization

/-- First-order characterization of sharp convex minimizers with modulus `c`: `x₀` is a sharp
local minimizer with modulus `c` if and only if `0 < c` and `c * ‖w‖ ≤ erealDirDeriv φ x₀ w` for
every direction `w`. -/
theorem isSharpMinimizerWith_iff_forall_erealDirDeriv_ge {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal} {x₀ : E}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ z, φ z ≠ ⊥) (htop : φ x₀ ≠ ⊤)
    {c : ℝ} :
    IsSharpMinimizerWith φ x₀ c ↔
      0 < c ∧ ∀ w : E, ((c * ‖w‖ : ℝ) : EReal) ≤ erealDirDeriv φ x₀ w := by
  constructor
  · rintro ⟨hc, _, _, ε, hε, hball⟩
    refine ⟨hc, fun w ↦ ?_⟩
    rw [erealDirDeriv_eq_sInf_Ioi hconv hbot htop w]
    refine le_sInf ?_
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    have hden : 0 < ‖w‖ + 1 := by positivity
    set s : ℝ := min t (ε / (‖w‖ + 1))
    have hs : 0 < s := lt_min ht (div_pos hε hden)
    have hmem : x₀ + s • w ∈ Metric.closedBall x₀ ε := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.le]
      calc s * ‖w‖ ≤ (ε / (‖w‖ + 1)) * (‖w‖ + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg w) (div_nonneg hε.le hden.le)
        _ = ε := div_mul_cancel₀ ε hden.ne'
    have hb := hball (x₀ + s • w) hmem
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le,
      ← EReal.coe_toReal htop (hbot x₀)] at hb
    have hm := (erealPosMulOrderIso (inv_pos.mpr hs)).monotone (ereal_le_sub_coe_of_add_le hb)
    change ((s⁻¹ : ℝ) : EReal) * ((c * (s * ‖w‖) : ℝ) : EReal) ≤
      ((s⁻¹ : ℝ) : EReal) * (φ (x₀ + s • w) - (φ x₀).toReal) at hm
    have hqs : ((c * ‖w‖ : ℝ) : EReal) ≤
        ((s⁻¹ : ℝ) : EReal) * (φ (x₀ + s • w) - (φ x₀).toReal) := by
      refine hm.trans' ?_
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; field_simp [hs.ne']; exact le_rfl
    exact hqs.trans (ereal_secant_mono hconv hbot htop w hs ht (min_le_left _ _))
  · rintro ⟨hc, hdir⟩
    refine ⟨hc, hbot x₀, htop, 1, zero_lt_one, fun x _ ↦ ?_⟩
    exact (add_le_add_right (hdir (x - x₀)) (φ x₀)).trans (erealDirDeriv_le_sub hconv hbot htop x)

/-- Globalization of sharp convex minimizers: if `φ` has convex epigraph and never takes `⊥`, then
a local sharp minimizer with modulus `c` satisfies the sharp growth bound globally on `E`. -/
theorem IsSharpMinimizerWith.global_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {x₀ : E} {c : ℝ}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ z, φ z ≠ ⊥)
    (h : IsSharpMinimizerWith φ x₀ c) (x : E) :
    φ x₀ + ((c * ‖x - x₀‖ : ℝ) : EReal) ≤ φ x := by
  have htop : φ x₀ ≠ ⊤ := h.2.2.1
  have hdir := ((isSharpMinimizerWith_iff_forall_erealDirDeriv_ge hconv hbot htop).mp h).2
  exact (add_le_add_right (hdir (x - x₀)) (φ x₀)).trans (erealDirDeriv_le_sub hconv hbot htop x)

/-- Finite-dimensional directional-derivative characterization of sharp convex minimizers: when
`erealDirDeriv φ x₀` is lower semicontinuous, `x₀` is a sharp minimizer if and only if
`0 < erealDirDeriv φ x₀ w` for every nonzero direction `w`. -/
theorem isSharpMinimizer_iff_forall_erealDirDeriv_pos_of_lsc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → EReal} {x₀ : E} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ z, φ z ≠ ⊥) (htop : φ x₀ ≠ ⊤)
    (hlsc : LowerSemicontinuous (erealDirDeriv φ x₀)) :
    IsSharpMinimizer φ x₀ ↔ ∀ w : E, w ≠ 0 → 0 < erealDirDeriv φ x₀ w := by
  constructor
  · rintro ⟨c, hc⟩ w hw
    have ⟨hc_pos, hdir⟩ :=
      (isSharpMinimizerWith_iff_forall_erealDirDeriv_ge hconv hbot htop).mp hc
    exact (EReal.coe_pos.mpr (mul_pos hc_pos (norm_pos_iff.mpr hw))).trans_le (hdir w)
  · intro hpos
    by_cases hnt : Nontrivial E
    · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        (hlsc.lowerSemicontinuousOn (Metric.sphere (0 : E) 1)).exists_isMinOn
          (NormedSpace.sphere_nonempty.mpr zero_le_one) (isCompact_sphere (0 : E) 1)
      have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
      have hm_pos : 0 < erealDirDeriv φ x₀ u₀ := hpos u₀ hu₀_ne
      obtain ⟨c, hc_pos, hc_le⟩ : ∃ c : ℝ, 0 < c ∧ (c : EReal) ≤ erealDirDeriv φ x₀ u₀ := by
        generalize erealDirDeriv φ x₀ u₀ = m at hm_pos
        induction m with
        | bot => exact absurd hm_pos (by simp)
        | coe r => exact ⟨r, EReal.coe_pos.mp hm_pos, le_rfl⟩
        | top => exact ⟨1, zero_lt_one, le_top⟩
      refine ⟨c, (isSharpMinimizerWith_iff_forall_erealDirDeriv_ge hconv hbot htop).mpr
        ⟨hc_pos, fun w ↦ ?_⟩⟩
      by_cases hw : w = 0
      · subst hw; simp [erealDirDeriv_zero_right (hbot x₀) htop]
      · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
        set u : E := ‖w‖⁻¹ • w
        have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le),
            inv_mul_cancel₀ hnw.ne']
        have hw_eq : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnw.ne']
        have hu_ge : (c : EReal) ≤ erealDirDeriv φ x₀ u :=
          hc_le.trans (isMinOn_iff.mp hu₀_min u hu_mem)
        calc ((c * ‖w‖ : ℝ) : EReal) = (‖w‖ : EReal) * (c : EReal) := by
              rw [← EReal.coe_mul, mul_comm]
          _ ≤ (‖w‖ : EReal) * erealDirDeriv φ x₀ u := (erealPosMulOrderIso hnw).monotone hu_ge
          _ = erealDirDeriv φ x₀ w := by rw [← erealDirDeriv_smul_of_pos φ x₀ u hnw, ← hw_eq]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨1, (isSharpMinimizerWith_iff_forall_erealDirDeriv_ge hconv hbot htop).mpr
        ⟨zero_lt_one, fun w ↦ ?_⟩⟩
      rw [Subsingleton.elim w 0]
      simp [erealDirDeriv_zero_right (hbot x₀) htop]

/-- Two-dimensional sharpness counterexample: on `EuclideanSpace ℝ (Fin 2)`, minimizing the second
coordinate over the closed unit disk tangent to the first axis at the origin yields a proper,
lower semicontinuous, convex function `φ` with `φ 0 = 0` and `0 < erealDirDeriv φ 0 w` for all
`w ≠ 0`, yet `0` is not a sharp minimizer because `erealDirDeriv φ 0` fails to be lower
semicontinuous along `(±1, 0)`. -/
theorem exists_proper_lsc_convex_erealDirDeriv_pos_not_isSharpMinimizer :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → EReal,
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ ∧
      (∀ z, φ z ≠ ⊥) ∧
      φ 0 = 0 ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → 0 < erealDirDeriv φ 0 w) ∧
      ¬ IsSharpMinimizer φ 0 := by
  let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall e₂ 1
  let φ : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun x ↦ (x 1 : EReal) + Optimization.erealIndicator C x
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x - e₂‖ ^ 2 = (x 0) ^ 2 + (x 1 - 1) ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₂]
  have hmem_C : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ C ↔ (x 0) ^ 2 + (x 1 - 1) ^ 2 ≤ 1 := by
    intro x
    rw [Metric.mem_closedBall, dist_eq_norm, ← hnorm_sq x]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (x - e₂)],
      fun h ↦ by nlinarith [norm_nonneg (x - e₂)]⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := by rw [hmem_C]; simp
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [Optimization.erealIndicator_of_mem h0_mem]; simp
  have hbot : ∀ z, φ z ≠ ⊥ := fun z ↦ by
    dsimp only [φ]
    by_cases hz : z ∈ C
    · rw [Optimization.erealIndicator_of_mem hz, add_zero]; exact EReal.coe_ne_bot _
    · rw [Optimization.erealIndicator_of_notMem hz, EReal.coe_add_top]; exact top_ne_bot
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | φ p.1 ≤ p.2} := by
    rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
    change φ x ≤ r at hxr; change φ y ≤ s at hys
    change φ (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal)
    have hxC : x ∈ C := by
      by_contra hx; dsimp only [φ] at hxr
      rw [Optimization.erealIndicator_of_notMem hx, EReal.coe_add_top, top_le_iff] at hxr
      exact EReal.coe_ne_top r hxr
    have hyC : y ∈ C := by
      by_contra hy; dsimp only [φ] at hys
      rw [Optimization.erealIndicator_of_notMem hy, EReal.coe_add_top, top_le_iff] at hys
      exact EReal.coe_ne_top s hys
    have hxyC : a • x + b • y ∈ C := convex_closedBall e₂ 1 hxC hyC ha hb hab
    dsimp only [φ] at hxr hys ⊢
    rw [Optimization.erealIndicator_of_mem hxC, add_zero, EReal.coe_le_coe_iff] at hxr
    rw [Optimization.erealIndicator_of_mem hyC, add_zero, EReal.coe_le_coe_iff] at hys
    rw [Optimization.erealIndicator_of_mem hxyC, add_zero, EReal.coe_le_coe_iff,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hlsc : LowerSemicontinuous φ := fun x ↦ by
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 : EReal)) :=
      continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 _ 1)
    exact hc1.continuousAt.lowerSemicontinuousAt.add'
      (lowerSemicontinuous_erealIndicator_of_isClosed Metric.isClosed_closedBall x)
      (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _)))
  have hdir_pos : ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → 0 < erealDirDeriv φ 0 w := by
    intro w hw
    have hw_sq : 0 < (w 0) ^ 2 + (w 1) ^ 2 := by
      have : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at this
    rw [erealDirDeriv_def, hφ0, EReal.toReal_zero]
    by_cases hw1 : 0 < w 1
    · refine (EReal.coe_pos.mpr hw1).trans_le (le_liminf_of_eventually_le ?_)
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, EReal.coe_zero, sub_zero]; dsimp only [φ]
      by_cases htw : t • w ∈ C
      · rw [Optimization.erealIndicator_of_mem htw, add_zero, PiLp.smul_apply, smul_eq_mul,
          ← EReal.coe_mul, EReal.coe_le_coe_iff]
        field_simp [ht.ne']; exact le_rfl
      · rw [Optimization.erealIndicator_of_notMem htw, EReal.coe_add_top,
          EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]
        exact le_top
    · push Not at hw1
      have hcongr : (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (0 + t • w) - (0 : ℝ))) =ᶠ[𝓝[>] 0]
          fun _ ↦ (⊤ : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [zero_add, EReal.coe_zero, sub_zero]
        have hnotC : t • w ∉ C := by
          rw [hmem_C, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
          have hpos_t2 : 0 < t ^ 2 * ((w 0) ^ 2 + (w 1) ^ 2) := mul_pos (sq_pos_of_pos ht) hw_sq
          have hnonpos : t * w 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hw1
          intro hle; linarith [show (t * w 0) ^ 2 + (t * w 1 - 1) ^ 2 =
            1 + t ^ 2 * ((w 0) ^ 2 + (w 1) ^ 2) - 2 * (t * w 1) by ring]
        dsimp only [φ]
        rw [Optimization.erealIndicator_of_notMem hnotC, EReal.coe_add_top,
          EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]
      rw [Filter.liminf_congr hcongr, Filter.liminf_const]; exact EReal.zero_lt_top
  have hnot_sharp : ¬ IsSharpMinimizer φ 0 := by
    rintro ⟨c, hc⟩
    have hc_pos : 0 < c := hc.1
    have hglob := hc.global_le hconv hbot
    set s : ℝ := c / 2
    have hs : 0 < s := half_pos hc_pos
    have hden : 0 < 1 + s ^ 2 := by positivity
    let xs : EuclideanSpace ℝ (Fin 2) := !₂[2 * s / (1 + s ^ 2), 2 * s ^ 2 / (1 + s ^ 2)]
    have hxs0 : xs 0 = 2 * s / (1 + s ^ 2) := by simp [xs]
    have hxs1 : xs 1 = 2 * s ^ 2 / (1 + s ^ 2) := by simp [xs]
    have hxs_mem : xs ∈ C := by
      rw [hmem_C, hxs0, hxs1]
      exact (show (2 * s / (1 + s ^ 2)) ^ 2 + (2 * s ^ 2 / (1 + s ^ 2) - 1) ^ 2 = 1 by
        field_simp [hden.ne']; ring).le
    have hle := hglob xs
    rw [hφ0, zero_add, sub_zero] at hle
    have hφxs : φ xs = (xs 1 : EReal) := by
      dsimp only [φ]; rw [Optimization.erealIndicator_of_mem hxs_mem, add_zero]
    rw [hφxs, EReal.coe_le_coe_iff] at hle
    have hnorm_ge : xs 0 ≤ ‖xs‖ := by
      have hsq : (xs 0) ^ 2 ≤ ‖xs‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        nlinarith [sq_nonneg (xs 1)]
      nlinarith [norm_nonneg xs, show 0 ≤ xs 0 by rw [hxs0]; positivity]
    have hcs : c * (2 * s / (1 + s ^ 2)) ≤ s * (2 * s / (1 + s ^ 2)) :=
      calc c * (2 * s / (1 + s ^ 2)) ≤ c * ‖xs‖ := by
            rw [← hxs0]; exact mul_le_mul_of_nonneg_left hnorm_ge hc_pos.le
        _ ≤ xs 1 := hle
        _ = s * (2 * s / (1 + s ^ 2)) := by rw [hxs1]; ring
    have hcle : c ≤ s := le_of_mul_le_mul_right hcs (by positivity)
    linarith [show s = c / 2 from rfl]
  exact ⟨φ, hconv, hlsc, hbot, hφ0, hdir_pos, hnot_sharp⟩

end SharpMinimizerCharacterization

/-! ### Second subderivative, smooth sum rule, and strong minimizer characterizations -/

section SecondSubderivative

/-- Extended-real second subderivative `d²φ(x₀ | v₀)(w)` of `φ : H → EReal` at `x₀` relative to
`v₀` in direction `w`, defined as the lower limit of
`(φ (x₀ + t • u) - ((φ x₀).toReal + t * ⟪v₀, u⟫_ℝ)) / (t² / 2)` as `(t, u) → (0⁺, w)`. -/
noncomputable def secondSubderivative {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → EReal) (x₀ v₀ w : H) : EReal :=
  Filter.liminf (fun p : ℝ × H ↦ (((p.1 ^ 2 / 2)⁻¹ : ℝ) : EReal) *
    (φ (x₀ + p.1 • p.2) - (((φ x₀).toReal + p.1 * ⟪v₀, p.2⟫_ℝ : ℝ) : EReal)))
    (𝓝[>] 0 ×ˢ 𝓝 w)

/-- Definitional unfolding of `VariationalAnalysis.secondSubderivative`. -/
theorem secondSubderivative_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (x₀ v₀ w : H) :
    secondSubderivative φ x₀ v₀ w =
      Filter.liminf (fun p : ℝ × H ↦ (((p.1 ^ 2 / 2)⁻¹ : ℝ) : EReal) *
        (φ (x₀ + p.1 • p.2) - (((φ x₀).toReal + p.1 * ⟪v₀, p.2⟫_ℝ : ℝ) : EReal)))
        (𝓝[>] 0 ×ˢ 𝓝 w) := by rfl

/-- At any subgradient `v₀ ∈ Optimization.erealSubdifferential φ x₀`, the second subderivative is
nonnegative in every direction `w`. -/
theorem secondSubderivative_nonneg_of_mem_erealSubdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x₀ v₀ : H}
    (hv₀ : v₀ ∈ Optimization.erealSubdifferential φ x₀) (w : H) :
    0 ≤ secondSubderivative φ x₀ v₀ w := by
  rcases Optimization.mem_erealSubdifferential_iff.mp hv₀ with ⟨hbot, htop, hsub⟩
  rw [secondSubderivative_def]
  refine le_liminf_of_eventually_le ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with p ⟨ht, _⟩
  change 0 < p.1 at ht
  have hy := hsub (x₀ + p.1 • p.2)
  rw [add_sub_cancel_left, real_inner_smul_right, ← EReal.coe_toReal htop hbot, ← EReal.coe_add,
    ← add_zero (((φ x₀).toReal + p.1 * ⟪v₀, p.2⟫_ℝ : ℝ) : EReal)] at hy
  have hdiff := ereal_le_sub_coe_of_add_le hy
  have hm := (erealPosMulOrderIso (show 0 < (p.1 ^ 2 / 2)⁻¹ by positivity)).monotone hdiff
  simpa [erealPosMulOrderIso] using hm

/-- At any subgradient `v₀ ∈ Optimization.erealSubdifferential φ x₀`, the second subderivative at
`0` vanishes. -/
theorem secondSubderivative_zero_of_mem_erealSubdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x₀ v₀ : H}
    (hv₀ : v₀ ∈ Optimization.erealSubdifferential φ x₀) :
    secondSubderivative φ x₀ v₀ 0 = 0 := by
  refine le_antisymm ?_ (secondSubderivative_nonneg_of_mem_erealSubdifferential hv₀ 0)
  rcases Optimization.mem_erealSubdifferential_iff.mp hv₀ with ⟨hbot, htop, _⟩
  rw [secondSubderivative_def]
  have hι : Filter.Tendsto (fun t : ℝ ↦ (t, (0 : H))) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 0) :=
    Filter.Tendsto.prodMk Filter.tendsto_id tendsto_const_nhds
  refine (liminf_le_liminf_tendsto hι _).trans ?_
  have hzero : ((fun p : ℝ × H ↦ (((p.1 ^ 2 / 2)⁻¹ : ℝ) : EReal) *
      (φ (x₀ + p.1 • p.2) - (((φ x₀).toReal + p.1 * ⟪v₀, p.2⟫_ℝ : ℝ) : EReal))) ∘
        fun t : ℝ ↦ (t, (0 : H))) = fun _ ↦ 0 := by
    ext t; simp [EReal.coe_toReal htop hbot, EReal.sub_self htop hbot]
  rw [hzero, Filter.liminf_const]

/-- Positive homogeneity of degree `2` for `secondSubderivative` in the direction argument. -/
theorem secondSubderivative_smul_of_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → EReal) (x₀ v₀ w : H) {c : ℝ} (hc : 0 < c) :
    secondSubderivative φ x₀ v₀ (c • w) =
      ((c ^ 2 : ℝ) : EReal) * secondSubderivative φ x₀ v₀ w := by
  rw [secondSubderivative_def, secondSubderivative_def,
    ← liminf_coe_mul_of_pos (sq_pos_of_pos hc)]
  let Q : ℝ × H → EReal := fun p ↦ (((p.1 ^ 2 / 2)⁻¹ : ℝ) : EReal) *
    (φ (x₀ + p.1 • p.2) - (((φ x₀).toReal + p.1 * ⟪v₀, p.2⟫_ℝ : ℝ) : EReal))
  let Φ : ℝ × H → ℝ × H := fun p ↦ (c⁻¹ * p.1, c • p.2)
  let Ψ : ℝ × H → ℝ × H := fun q ↦ (c * q.1, c⁻¹ • q.2)
  have hsub_le : ∀ z : H, 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z ≤ 𝓝 ((0 : ℝ), z) := fun z ↦ by
    rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  have hΦ : Filter.Tendsto Φ (𝓝[>] 0 ×ˢ 𝓝 w) (𝓝[>] 0 ×ˢ 𝓝 (c • w)) := by
    refine Filter.Tendsto.prodMk (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      (((continuous_const.smul continuous_snd).tendsto (0, w)).mono_left (hsub_le w))
    · have h0 : Filter.Tendsto (fun p : ℝ × H ↦ c⁻¹ * p.1) (𝓝 (0, w)) (𝓝 (c⁻¹ * 0)) :=
        (continuous_const.mul continuous_fst).tendsto (0, w)
      rw [mul_zero] at h0; exact h0.mono_left (hsub_le w)
    · filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with p ⟨ht, _⟩
      exact mul_pos (inv_pos.mpr hc) ht
  have hΨ : Filter.Tendsto Ψ (𝓝[>] 0 ×ˢ 𝓝 (c • w)) (𝓝[>] 0 ×ˢ 𝓝 w) := by
    refine Filter.Tendsto.prodMk
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_) ?_
    · have h0 : Filter.Tendsto (fun q : ℝ × H ↦ c * q.1) (𝓝 (0, c • w)) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_fst).tendsto (0, c • w)
      rw [mul_zero] at h0; exact h0.mono_left (hsub_le (c • w))
    · filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with q ⟨ht, _⟩
      exact mul_pos hc ht
    · have h2 : Filter.Tendsto (fun q : ℝ × H ↦ c⁻¹ • q.2) (𝓝 (0, c • w)) (𝓝 (c⁻¹ • (c • w))) :=
        (continuous_const.smul continuous_snd).tendsto (0, c • w)
      rw [inv_smul_smul₀ hc.ne'] at h2; exact h2.mono_left (hsub_le (c • w))
  have hQΦ : (Q ∘ Φ) =ᶠ[𝓝[>] 0 ×ˢ 𝓝 w] fun p ↦ ((c ^ 2 : ℝ) : EReal) * Q p := by
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with p ⟨ht, _⟩
    change 0 < p.1 at ht; dsimp only [Function.comp_apply, Q, Φ]
    have hsmul : (c⁻¹ * p.1) • (c • p.2) = p.1 • p.2 := by
      rw [smul_smul]; congr 1; field_simp [hc.ne']
    have hinner : (c⁻¹ * p.1) * ⟪v₀, c • p.2⟫_ℝ = p.1 * ⟪v₀, p.2⟫_ℝ := by
      rw [real_inner_smul_right]; field_simp [hc.ne']
    have hfac_eq : (((c⁻¹ * p.1) ^ 2 / 2)⁻¹ : ℝ) = c ^ 2 * (p.1 ^ 2 / 2)⁻¹ := by
      field_simp [hc.ne', ht.ne']
    rw [hsmul, hinner, hfac_eq, ereal_coe_mul_assoc_of_pos (sq_pos_of_pos hc) (by positivity)]
  refine le_antisymm ?_ ?_
  · have hle := liminf_le_liminf_tendsto hΦ Q; rwa [Filter.liminf_congr hQΦ] at hle
  · rw [← Filter.liminf_congr hQΦ]
    have hle := liminf_le_liminf_tendsto hΨ (Q ∘ Φ)
    have hcomp : ((Q ∘ Φ) ∘ Ψ) = Q := by
      ext ⟨t, u⟩; simp [Φ, Ψ, ← mul_assoc, inv_mul_cancel₀ hc.ne', smul_inv_smul₀ hc.ne']
    rwa [hcomp] at hle

/-- Every subgradient `v₀ ∈ Optimization.erealSubdifferential φ x₀` minorizes `erealDirDeriv φ x₀`
linearly: `⟪v₀, w⟫_ℝ ≤ erealDirDeriv φ x₀ w`. -/
theorem inner_le_erealDirDeriv_of_mem_erealSubdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x₀ v₀ : H}
    (hv₀ : v₀ ∈ Optimization.erealSubdifferential φ x₀) (w : H) :
    (⟪v₀, w⟫_ℝ : EReal) ≤ erealDirDeriv φ x₀ w := by
  rcases Optimization.mem_erealSubdifferential_iff.mp hv₀ with ⟨hbot, htop, hsub⟩
  rw [erealDirDeriv_def]
  refine le_liminf_of_eventually_le ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hy := hsub (x₀ + t • w)
  rw [add_sub_cancel_left, real_inner_smul_right, ← EReal.coe_toReal htop hbot] at hy
  have hm := (erealPosMulOrderIso (inv_pos.mpr ht)).monotone (ereal_le_sub_coe_of_add_le hy)
  change ((t⁻¹ : ℝ) : EReal) * ((t * ⟪v₀, w⟫_ℝ : ℝ) : EReal) ≤ _ at hm
  refine hm.trans' ?_
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; field_simp [ht.ne']; exact le_rfl

/-- Critical-direction identity: if `φ` has convex epigraph, never takes `⊥`, `v₀` is a
subgradient at `x₀`, and `erealDirDeriv φ x₀` is lower semicontinuous at `w`, then finiteness of
`secondSubderivative φ x₀ v₀ w` forces `erealDirDeriv φ x₀ w = ⟪v₀, w⟫_ℝ`. -/
theorem erealDirDeriv_eq_inner_of_secondSubderivative_ne_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x₀ v₀ w : H}
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ z, φ z ≠ ⊥)
    (hv₀ : v₀ ∈ Optimization.erealSubdifferential φ x₀)
    (hlsc : LowerSemicontinuousAt (erealDirDeriv φ x₀) w)
    (hsec : secondSubderivative φ x₀ v₀ w ≠ ⊤) :
    erealDirDeriv φ x₀ w = (⟪v₀, w⟫_ℝ : EReal) := by
  refine le_antisymm ?_ (inner_le_erealDirDeriv_of_mem_erealSubdifferential hv₀ w)
  have htop : φ x₀ ≠ ⊤ := (Optimization.mem_erealSubdifferential_iff.mp hv₀).2.1
  by_contra hgt; push Not at hgt
  obtain ⟨r₀, hr₀_gt, hr₀_lt⟩ :
      ∃ r₀ : ℝ, ⟪v₀, w⟫_ℝ < r₀ ∧ (r₀ : EReal) < erealDirDeriv φ x₀ w := by
    generalize erealDirDeriv φ x₀ w = d at hgt
    induction d with
    | bot => exact absurd hgt (by simp)
    | coe d =>
      have hd : ⟪v₀, w⟫_ℝ < d := EReal.coe_lt_coe_iff.mp hgt
      exact ⟨(⟪v₀, w⟫_ℝ + d) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨⟪v₀, w⟫_ℝ + 1, by linarith, EReal.coe_lt_top _⟩
  obtain ⟨M, hM_gt⟩ : ∃ M : ℝ, secondSubderivative φ x₀ v₀ w < (M : EReal) := by
    have hnn := secondSubderivative_nonneg_of_mem_erealSubdifferential hv₀ w
    generalize secondSubderivative φ x₀ v₀ w = s at hsec hnn
    induction s with
    | bot => exact absurd hnn (by simp)
    | coe s => exact ⟨s + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact absurd rfl hsec
  have hlsc_mem : {u : H | (r₀ : EReal) < erealDirDeriv φ x₀ u} ∈ 𝓝 w := hlsc r₀ hr₀_lt
  have hcont_aux : Continuous (fun p : ℝ × H ↦ ⟪v₀, p.2⟫_ℝ + (p.1 / 2) * M) :=
    (continuous_const.inner continuous_snd).add
      ((continuous_fst.div_const 2).mul continuous_const)
  have haux_mem : {p : ℝ × H | ⟪v₀, p.2⟫_ℝ + (p.1 / 2) * M < r₀} ∈ 𝓝 ((0 : ℝ), w) :=
    hcont_aux.tendsto (0, w) (Iio_mem_nhds (by simpa using hr₀_gt))
  have h3 : {p : ℝ × H | ⟪v₀, p.2⟫_ℝ + (p.1 / 2) * M < r₀} ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w := by
    rw [nhds_prod_eq] at haux_mem
    exact (Filter.prod_mono nhdsWithin_le_nhds le_rfl) haux_mem
  have hnot_all : ¬ ∀ p : ℝ × H,
      (p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set H) ∧
        p ∈ (Set.univ : Set ℝ) ×ˢ {u : H | (r₀ : EReal) < erealDirDeriv φ x₀ u} ∧
        ⟪v₀, p.2⟫_ℝ + (p.1 / 2) * M < r₀) →
        (M : EReal) ≤ (((p.1 ^ 2 / 2)⁻¹ : ℝ) : EReal) *
          (φ (x₀ + p.1 • p.2) - (((φ x₀).toReal + p.1 * ⟪v₀, p.2⟫_ℝ : ℝ) : EReal)) := by
    intro hall
    have hle : (M : EReal) ≤ secondSubderivative φ x₀ v₀ w := by
      rw [secondSubderivative_def]
      refine le_liminf_of_eventually_le ?_
      filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem,
        Filter.prod_mem_prod Filter.univ_mem hlsc_mem, h3] with p hp1 hp2 hp3 using
        hall p ⟨hp1, hp2, hp3⟩
    exact not_lt_of_ge hle hM_gt
  push Not at hnot_all
  rcases hnot_all with ⟨⟨t, u⟩, ⟨⟨ht, _⟩, ⟨_, hru⟩, hbound⟩, hQM⟩
  change 0 < t at ht; change (r₀ : EReal) < erealDirDeriv φ x₀ u at hru
  dsimp only at hbound hQM
  have hφtu_ne_top : φ (x₀ + t • u) ≠ ⊤ := fun htop_tu ↦ by
    rw [htop_tu, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (by positivity)] at hQM
    exact not_top_lt hQM
  set rtu : ℝ := (φ (x₀ + t • u)).toReal
  have hrtu : φ (x₀ + t • u) = (rtu : EReal) := (EReal.coe_toReal hφtu_ne_top (hbot _)).symm
  rw [hrtu, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hQM
  have hsec_le : t⁻¹ * (rtu - (φ x₀).toReal) < r₀ := by
    have h1 : rtu - ((φ x₀).toReal + t * ⟪v₀, u⟫_ℝ) < (t ^ 2 / 2) * M :=
      calc rtu - ((φ x₀).toReal + t * ⟪v₀, u⟫_ℝ)
          = (t ^ 2 / 2) * ((t ^ 2 / 2)⁻¹ * (rtu - ((φ x₀).toReal + t * ⟪v₀, u⟫_ℝ))) := by
            field_simp [ht.ne']
        _ < (t ^ 2 / 2) * M := mul_lt_mul_of_pos_left hQM (by positivity)
    have h3' := mul_lt_mul_of_pos_left h1 (inv_pos.mpr ht)
    have hrew : t⁻¹ * (rtu - ((φ x₀).toReal + t * ⟪v₀, u⟫_ℝ)) =
        t⁻¹ * (rtu - (φ x₀).toReal) - ⟪v₀, u⟫_ℝ := by field_simp [ht.ne']; ring
    have h4 : t⁻¹ * ((t ^ 2 / 2) * M) = (t / 2) * M := by field_simp [ht.ne']
    linarith
  have hdir_le : erealDirDeriv φ x₀ u ≤ ((t⁻¹ * (rtu - (φ x₀).toReal) : ℝ) : EReal) := by
    have hle := erealDirDeriv_le_sub hconv hbot htop (x₀ + t • u)
    rw [add_sub_cancel_left, erealDirDeriv_smul_of_pos φ x₀ u ht,
      ← EReal.coe_toReal htop (hbot x₀), hrtu] at hle
    have hm := (erealPosMulOrderIso (inv_pos.mpr ht)).monotone (ereal_le_sub_coe_of_add_le hle)
    change ((t⁻¹ : ℝ) : EReal) * ((t : EReal) * erealDirDeriv φ x₀ u) ≤
      ((t⁻¹ : ℝ) : EReal) * ((rtu : EReal) - ((φ x₀).toReal : EReal)) at hm
    rw [← ereal_coe_mul_assoc_of_pos (inv_pos.mpr ht) ht, inv_mul_cancel₀ ht.ne', EReal.coe_one,
      one_mul, ← EReal.coe_sub, ← EReal.coe_mul] at hm
    exact hm
  exact not_lt_of_ge hdir_le ((EReal.coe_lt_coe_iff.mpr hsec_le).trans hru)

private lemma tendsto_secondOrder_taylor_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x₀ : H}
    (hg : ContDiffAt ℝ 2 g x₀) (w : H) :
    Filter.Tendsto
      (fun p : ℝ × H ↦ (p.1 ^ 2 / 2)⁻¹ *
        (g (x₀ + p.1 • p.2) - (g x₀ + p.1 * ⟪gradient g x₀, p.2⟫_ℝ)))
      (𝓝[>] 0 ×ˢ 𝓝 w) (𝓝 ⟪w, fderiv ℝ (gradient g) x₀ w⟫_ℝ) := by
  let L : H →L[ℝ] H := fderiv ℝ (gradient g) x₀
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
    Metric.mem_nhds_iff.mp ((hg.of_le one_le_two).eventually (by decide))
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient g) x₀ :=
    (InnerProductSpace.toDual ℝ H).symm.contDiff.contDiffAt.comp x₀
      (hg.fderiv_right (m := 1) (by norm_num))
  have hfderiv : HasFDerivAt (gradient g) L x₀ :=
    (hgrad_c1.differentiableAt one_ne_zero).hasFDerivAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := ‖w‖ + 1
  have hM_pos : 0 < M := by positivity
  set ε' : ℝ := ε / (4 * M ^ 2)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp (hfderiv.isLittleO.bound hε'_pos)
  set r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀_pos hr₁_pos
  have hquad_cont : Continuous (fun u : H ↦ ⟪u, L u⟫_ℝ) :=
    Continuous.inner (𝕜 := ℝ) continuous_id L.continuous
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ :=
    Metric.continuousAt_iff.mp (hquad_cont.continuousAt (x := w)) (ε / 2) (half_pos hε)
  set ru : ℝ := min 1 δ_u
  set rt : ℝ := r / (2 * M)
  have hmem : Set.Ioo 0 rt ×ˢ Metric.ball w ru ∈ 𝓝[>] 0 ×ˢ 𝓝 w :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT (by positivity))
      (Metric.ball_mem_nhds w (lt_min zero_lt_one hδ_u_pos))
  filter_upwards [hmem] with ⟨t, u⟩ ⟨⟨ht_pos, ht_lt⟩, hu_ball⟩
  dsimp only at ht_pos ht_lt hu_ball ⊢
  have hu_norm : ‖u‖ ≤ M := by
    have hu1 : dist u w < 1 := (Metric.mem_ball.mp hu_ball).trans_le (min_le_left _ _)
    rw [dist_eq_norm] at hu1
    linarith [norm_sub_norm_le u w]
  have hseg_in_r : ∀ s ∈ Set.Icc (0 : ℝ) t, x₀ + s • u ∈ Metric.ball x₀ r := by
    intro s ⟨hs0, hst⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
    calc s * ‖u‖ ≤ t * M := mul_le_mul hst hu_norm (norm_nonneg u) ht_pos.le
      _ < rt * M := mul_lt_mul_of_pos_right ht_lt hM_pos
      _ = r / 2 := by dsimp [rt]; field_simp [hM_pos.ne']
      _ < r := half_lt_self hr_pos
  let h : ℝ → ℝ := fun s ↦
    g (x₀ + s • u) - g x₀ - s * ⟪gradient g x₀, u⟫_ℝ - (s ^ 2 / 2) * ⟪u, L u⟫_ℝ
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt h (⟪gradient g (x₀ + s • u) - gradient g x₀ - L (s • u), u⟫_ℝ) s := by
    intro s hs
    have hy_r₀ : x₀ + s • u ∈ Metric.ball x₀ r₀ :=
      Metric.ball_subset_ball (min_le_left _ _) (hseg_in_r s hs)
    have hdg : HasFDerivAt g (innerSL ℝ (gradient g (x₀ + s • u))) (x₀ + s • u) :=
      ((hr₀ hy_r₀).differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • u) u s := by
      simpa using (hasDerivAt_id s).smul_const u |>.const_add x₀
    have hg_comp : HasDerivAt (fun τ : ℝ ↦ g (x₀ + τ • u)) ⟪gradient g (x₀ + s • u), u⟫_ℝ s := by
      simpa [Function.comp_def] using (hdg.comp s hline.hasFDerivAt).hasDerivAt
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient g x₀, u⟫_ℝ) ⟪gradient g x₀, u⟫_ℝ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪gradient g x₀, u⟫_ℝ
    have hsq : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) * ⟪u, L u⟫_ℝ) (s * ⟪u, L u⟫_ℝ) s := by
      have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      simpa [show (2 * s / 2) * ⟪u, L u⟫_ℝ = s * ⟪u, L u⟫_ℝ by ring] using
        (hp.div_const 2).mul_const ⟪u, L u⟫_ℝ
    refine (((hg_comp.sub_const (g x₀)).sub hlin).sub hsq).congr_deriv ?_
    symm
    rw [map_smul, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_comm (L u) u]
  have hh_bound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖⟪gradient g (x₀ + s • u) - gradient g x₀ - L (s • u), u⟫_ℝ‖ ≤ ε' * t * M ^ 2 := by
    intro s hs
    have hlo : ‖gradient g (x₀ + s • u) - gradient g x₀ - L ((x₀ + s • u) - x₀)‖ ≤
        ε' * ‖(x₀ + s • u) - x₀‖ :=
      hr₁ (Metric.ball_subset_ball (min_le_right _ _) (hseg_in_r s hs))
    rw [add_sub_cancel_left] at hlo
    calc ‖⟪gradient g (x₀ + s • u) - gradient g x₀ - L (s • u), u⟫_ℝ‖
        ≤ (ε' * ‖s • u‖) * ‖u‖ :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hlo (norm_nonneg u))
      _ = ε' * (s * ‖u‖ ^ 2) := by rw [norm_smul, Real.norm_of_nonneg hs.1]; ring
      _ ≤ ε' * (t * M ^ 2) := by
          have h2 : ‖u‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) hu_norm
          exact mul_le_mul_of_nonneg_left (mul_le_mul hs.2 h2 (sq_nonneg _) ht_pos.le) hε'_pos.le
      _ = ε' * t * M ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := fun s ↦ ⟪gradient g (x₀ + s • u) - gradient g x₀ - L (s • u), u⟫_ℝ)
    (s := Set.Icc 0 t)
    (fun s hs ↦ (hh_deriv s hs).hasDerivWithinAt)
    hh_bound
    (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le)
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero, Real.norm_of_nonneg ht_pos.le] at hmvt
  have hquot_diff :
      ‖(t ^ 2 / 2)⁻¹ * (g (x₀ + t • u) - (g x₀ + t * ⟪gradient g x₀, u⟫_ℝ)) - ⟪u, L u⟫_ℝ‖ ≤
        ε / 2 := by
    have hrew : (t ^ 2 / 2)⁻¹ * (g (x₀ + t • u) - (g x₀ + t * ⟪gradient g x₀, u⟫_ℝ)) -
        ⟪u, L u⟫_ℝ = (t ^ 2 / 2)⁻¹ * h t := by
      dsimp [h]; field_simp [ht_pos.ne']; ring
    rw [hrew, norm_mul, Real.norm_of_nonneg (by positivity)]
    calc (t ^ 2 / 2)⁻¹ * ‖h t‖ ≤ (t ^ 2 / 2)⁻¹ * ((ε' * t * M ^ 2) * t) :=
          mul_le_mul_of_nonneg_left hmvt (by positivity)
      _ = ε / 2 := by dsimp [ε']; field_simp [ht_pos.ne', hM_pos.ne']; ring
  have hu_quad : dist ⟪u, L u⟫_ℝ ⟪w, L w⟫_ℝ < ε / 2 :=
    hδ_u ((Metric.mem_ball.mp hu_ball).trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hu_quad ⊢
  calc ‖(t ^ 2 / 2)⁻¹ * (g (x₀ + t • u) - (g x₀ + t * ⟪gradient g x₀, u⟫_ℝ)) - ⟪w, L w⟫_ℝ‖
      ≤ ‖(t ^ 2 / 2)⁻¹ * (g (x₀ + t • u) - (g x₀ + t * ⟪gradient g x₀, u⟫_ℝ)) - ⟪u, L u⟫_ℝ‖ +
          ‖⟪u, L u⟫_ℝ - ⟪w, L w⟫_ℝ‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          ((t ^ 2 / 2)⁻¹ * (g (x₀ + t • u) - (g x₀ + t * ⟪gradient g x₀, u⟫_ℝ)) - ⟪u, L u⟫_ℝ)
          (⟪u, L u⟫_ℝ - ⟪w, L w⟫_ℝ)
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hquot_diff hu_quad
    _ = ε := add_halves ε

private lemma ereal_taylor_split {s : ℝ} (hs : 0 < s) (a a₀ b₀ : ℝ) (y : EReal) :
    (s : EReal) * (((a : EReal) + y) - ((a₀ + b₀ : ℝ) : EReal)) =
      ((s * (a - a₀) : ℝ) : EReal) + (s : EReal) * (y - (b₀ : EReal)) := by
  induction y with
  | bot => simp [EReal.coe_mul_bot_of_pos hs]
  | coe r => norm_cast; ring
  | top =>
    rw [EReal.coe_add_top, EReal.top_sub_coe, EReal.top_sub_coe, EReal.coe_mul_top_of_pos hs,
      EReal.coe_add_top]

/-- Smooth-plus-nonsmooth sum rule for `secondSubderivative`: if `g : H → ℝ` is $C^2$ at `x₀` in a
complete real inner product space and `ψ x₀` is finite, then
`d²(g + ψ)(x₀ | v₀)(w) = ⟪w, ∇²g(x₀) w⟫_ℝ + d²ψ(x₀ | v₀ - ∇g(x₀))(w)`. -/
theorem secondSubderivative_coe_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : H → ℝ} {x₀ : H} (hg : ContDiffAt ℝ 2 g x₀)
    {ψ : H → EReal} (hbot : ψ x₀ ≠ ⊥) (htop : ψ x₀ ≠ ⊤) (v₀ w : H) :
    secondSubderivative (fun x ↦ (g x : EReal) + ψ x) x₀ v₀ w =
      (⟪w, fderiv ℝ (gradient g) x₀ w⟫_ℝ : EReal) +
        secondSubderivative ψ x₀ (v₀ - gradient g x₀) w := by
  rw [secondSubderivative_def, secondSubderivative_def,
    ← liminf_coe_add (tendsto_secondOrder_taylor_gradient hg w)]
  refine Filter.liminf_congr ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with p ⟨ht, _⟩
  change 0 < p.1 at ht
  have htoReal : ((g x₀ : EReal) + ψ x₀).toReal = g x₀ + (ψ x₀).toReal := by
    nth_rw 1 [← EReal.coe_toReal htop hbot]
    rw [← EReal.coe_add, EReal.toReal_coe]
  have hlin : g x₀ + (ψ x₀).toReal + p.1 * ⟪v₀, p.2⟫_ℝ =
      (g x₀ + p.1 * ⟪gradient g x₀, p.2⟫_ℝ) +
        ((ψ x₀).toReal + p.1 * ⟪v₀ - gradient g x₀, p.2⟫_ℝ) := by
    rw [inner_sub_left]; ring
  rw [htoReal, hlin]
  exact ereal_taylor_split (by positivity) (g (x₀ + p.1 • p.2))
    (g x₀ + p.1 * ⟪gradient g x₀, p.2⟫_ℝ)
    ((ψ x₀).toReal + p.1 * ⟪v₀ - gradient g x₀, p.2⟫_ℝ) (ψ (x₀ + p.1 • p.2))

/-- For a $C^2$ function `g : H → ℝ` on a complete real inner product space, the second
subderivative at `x₀` relative to `gradient g x₀` equals the Hessian quadratic form
`⟪w, fderiv ℝ (gradient g) x₀ w⟫_ℝ`. -/
theorem secondSubderivative_coe_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x₀ : H}
    (hg : ContDiffAt ℝ 2 g x₀) (w : H) :
    secondSubderivative (fun x ↦ (g x : EReal)) x₀ (gradient g x₀) w =
      (⟪w, fderiv ℝ (gradient g) x₀ w⟫_ℝ : EReal) := by
  have hsum := secondSubderivative_coe_add hg
    (ψ := fun _ ↦ (0 : EReal)) (x₀ := x₀) EReal.zero_ne_bot EReal.zero_ne_top (gradient g x₀) w
  simp only [add_zero, sub_self] at hsum
  have h0_sec : secondSubderivative (fun _ : H ↦ (0 : EReal)) x₀ 0 w = 0 := by
    rw [secondSubderivative_def]
    have : (fun p : ℝ × H ↦ (((p.1 ^ 2 / 2)⁻¹ : ℝ) : EReal) *
        ((0 : EReal) - (((0 : EReal).toReal + p.1 * ⟪(0 : H), p.2⟫_ℝ : ℝ) : EReal))) =
        fun _ ↦ 0 := by ext p; simp
    rw [this, Filter.liminf_const]
  rwa [h0_sec, add_zero] at hsum

/-- Second subderivative of the indicator of an affine subspace `x₀ + V` for a closed subspace `V`
and normal vector `v₀ ∈ Vᗮ`: equals the indicator `Optimization.erealIndicator (V : Set H) w`. -/
theorem secondSubderivative_erealIndicator_submodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {V : Submodule ℝ H} (hV : IsClosed (V : Set H))
    (x₀ : H) {v₀ : H} (hv₀ : v₀ ∈ Vᗮ) (w : H) :
    secondSubderivative (Optimization.erealIndicator ((x₀ + ·) '' (V : Set H))) x₀ v₀ w =
      Optimization.erealIndicator (V : Set H) w := by
  have hx₀ : x₀ ∈ (x₀ + ·) '' (V : Set H) := ⟨0, V.zero_mem, add_zero x₀⟩
  have hmem : ∀ {t : ℝ} {u : H}, t ≠ 0 → (x₀ + t • u ∈ (x₀ + ·) '' (V : Set H) ↔ u ∈ V) := by
    intro t u ht
    exact ⟨fun ⟨v, hv, hvEq⟩ ↦ (Submodule.smul_mem_iff V ht).mp (add_left_cancel hvEq ▸ hv),
      fun hu ↦ ⟨t • u, V.smul_mem t hu, rfl⟩⟩
  have hv₀_sub : v₀ ∈ Optimization.erealSubdifferential
      (Optimization.erealIndicator ((x₀ + ·) '' (V : Set H))) x₀ := by
    rw [Optimization.erealSubdifferential_erealIndicator_eq_normalCone,
      Optimization.mem_normalCone_iff]
    refine ⟨hx₀, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [add_sub_cancel_left, real_inner_comm, (Submodule.mem_orthogonal V v₀).mp hv₀ v hv]
  by_cases hw : w ∈ (V : Set H)
  · rw [Optimization.erealIndicator_of_mem hw]
    refine le_antisymm ?_ (secondSubderivative_nonneg_of_mem_erealSubdifferential hv₀_sub w)
    rw [secondSubderivative_def]
    have hι : Filter.Tendsto (fun t : ℝ ↦ (t, w)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 w) :=
      Filter.Tendsto.prodMk Filter.tendsto_id tendsto_const_nhds
    refine (liminf_le_liminf_tendsto hι _).trans ?_
    have hcongr : ((fun p : ℝ × H ↦ (((p.1 ^ 2 / 2)⁻¹ : ℝ) : EReal) *
        (Optimization.erealIndicator ((x₀ + ·) '' (V : Set H)) (x₀ + p.1 • p.2) -
          (((Optimization.erealIndicator ((x₀ + ·) '' (V : Set H)) x₀).toReal +
            p.1 * ⟪v₀, p.2⟫_ℝ : ℝ) : EReal))) ∘ fun t : ℝ ↦ (t, w)) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]
      have htw : x₀ + t • w ∈ (x₀ + ·) '' (V : Set H) := (hmem ht.ne').mpr hw
      have horth : ⟪v₀, w⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal V v₀).mp hv₀ w hw
      rw [Optimization.erealIndicator_of_mem hx₀, Optimization.erealIndicator_of_mem htw, horth]
      simp
    rw [Filter.liminf_congr hcongr, Filter.liminf_const]
  · rw [Optimization.erealIndicator_of_notMem hw, secondSubderivative_def]
    have hcongr : (fun p : ℝ × H ↦ (((p.1 ^ 2 / 2)⁻¹ : ℝ) : EReal) *
        (Optimization.erealIndicator ((x₀ + ·) '' (V : Set H)) (x₀ + p.1 • p.2) -
          (((Optimization.erealIndicator ((x₀ + ·) '' (V : Set H)) x₀).toReal +
            p.1 * ⟪v₀, p.2⟫_ℝ : ℝ) : EReal))) =ᶠ[𝓝[>] 0 ×ˢ 𝓝 w] fun _ ↦ ⊤ := by
      filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin (hV.isOpen_compl.mem_nhds hw)]
        with p ⟨ht, hu⟩
      change 0 < p.1 at ht
      have hnot : x₀ + p.1 • p.2 ∉ (x₀ + ·) '' (V : Set H) := fun h ↦ hu ((hmem ht.ne').mp h)
      rw [Optimization.erealIndicator_of_notMem hnot, EReal.top_sub_coe,
        EReal.coe_mul_top_of_pos (by positivity)]
    rw [Filter.liminf_congr hcongr, Filter.liminf_const]

/-- Second subderivative of a $C^2$ objective plus the indicator of an affine subspace `x₀ + V`
when `v₀ - gradient g x₀ ∈ Vᗮ`: equals the Hessian quadratic form plus the indicator of `V`. -/
theorem secondSubderivative_coe_add_erealIndicator_submodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x₀ : H}
    (hg : ContDiffAt ℝ 2 g x₀) {V : Submodule ℝ H} (hV : IsClosed (V : Set H))
    {v₀ : H} (hv₀ : v₀ - gradient g x₀ ∈ Vᗮ) (w : H) :
    secondSubderivative
        (fun x ↦ (g x : EReal) + Optimization.erealIndicator ((x₀ + ·) '' (V : Set H)) x)
        x₀ v₀ w =
      (⟪w, fderiv ℝ (gradient g) x₀ w⟫_ℝ : EReal) +
        Optimization.erealIndicator (V : Set H) w := by
  have hx₀ : x₀ ∈ (x₀ + ·) '' (V : Set H) := ⟨0, V.zero_mem, add_zero x₀⟩
  have htop : Optimization.erealIndicator ((x₀ + ·) '' (V : Set H)) x₀ ≠ ⊤ := by
    rw [Optimization.erealIndicator_of_mem hx₀]; exact EReal.zero_ne_top
  rw [secondSubderivative_coe_add hg (Optimization.erealIndicator_ne_bot _ x₀) htop v₀ w,
    secondSubderivative_erealIndicator_submodule hV x₀ hv₀ w]

/-- Any strong local minimizer with modulus `κ` satisfies the second-subderivative quadratic lower
bound `κ * ‖w‖ ^ 2 ≤ secondSubderivative φ x₀ 0 w` in every direction `w`. -/
theorem IsStrongMinimizerWith.le_secondSubderivative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x₀ : H} {κ : ℝ}
    (h : IsStrongMinimizerWith φ x₀ κ) (w : H) :
    ((κ * ‖w‖ ^ 2 : ℝ) : EReal) ≤ secondSubderivative φ x₀ 0 w := by
  rcases h with ⟨_, hbot, htop, δ, hδ, hball⟩
  have hsub_le : 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w ≤ 𝓝 ((0 : ℝ), w) := by
    rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  have hlim : Filter.liminf (fun p : ℝ × H ↦ ((κ * ‖p.2‖ ^ 2 : ℝ) : EReal))
      (𝓝[>] 0 ×ˢ 𝓝 w) = ((κ * ‖w‖ ^ 2 : ℝ) : EReal) := by
    have ht : Filter.Tendsto (fun p : ℝ × H ↦ κ * ‖p.2‖ ^ 2) (𝓝[>] 0 ×ˢ 𝓝 w) (𝓝 (κ * ‖w‖ ^ 2)) :=
      ((continuous_const.mul (continuous_snd.norm.pow 2)).tendsto (0, w)).mono_left hsub_le
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp ht).liminf_eq
  rw [← hlim, secondSubderivative_def]
  refine Filter.liminf_le_liminf ?_
  have hprod_lt : Filter.Tendsto (fun p : ℝ × H ↦ p.1 * ‖p.2‖) (𝓝[>] 0 ×ˢ 𝓝 w) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun p : ℝ × H ↦ p.1 * ‖p.2‖) (𝓝 (0, w)) (𝓝 (0 * ‖w‖)) :=
      (continuous_fst.mul continuous_snd.norm).tendsto (0, w)
    rw [zero_mul] at h0; exact h0.mono_left hsub_le
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem,
    hprod_lt (Iio_mem_nhds hδ)] with p ⟨ht, _⟩ hpδ
  change 0 < p.1 at ht
  have hmem : x₀ + p.1 • p.2 ∈ Metric.closedBall x₀ δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    exact le_of_lt hpδ
  have hb := hball (x₀ + p.1 • p.2) hmem
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
    ← EReal.coe_toReal htop hbot] at hb
  simp only [inner_zero_left, mul_zero, add_zero]
  have hm := (erealPosMulOrderIso (show 0 < (p.1 ^ 2 / 2)⁻¹ by positivity)).monotone
    (ereal_le_sub_coe_of_add_le hb)
  change (((p.1 ^ 2 / 2)⁻¹ : ℝ) : EReal) * (((κ / 2) * (p.1 * ‖p.2‖) ^ 2 : ℝ) : EReal) ≤ _ at hm
  refine hm.trans' ?_
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  field_simp [ht.ne']
  exact le_rfl

private lemma strongMinimizer_of_ker_secondSubderivative_eq_bot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → EReal} {x₀ : H}
    (hv₀ : (0 : H) ∈ Optimization.erealSubdifferential φ x₀)
    (hker : ∀ w : H, w ≠ 0 → secondSubderivative φ x₀ 0 w ≠ 0) :
    IsStrongMinimizer φ x₀ := by
  rcases Optimization.mem_erealSubdifferential_iff.mp hv₀ with ⟨hbot, htop, _⟩
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ x ∈ Metric.closedBall x₀ (1 / ((n : ℝ) + 1)),
      φ x < φ x₀ + (((1 / ((n : ℝ) + 1) / 2) * ‖x - x₀‖ ^ 2 : ℝ) : EReal) := fun n ↦ by
    by_contra hall
    push Not at hall
    exact hnot ⟨1 / ((n : ℝ) + 1), by positivity, hbot, htop,
      1 / ((n : ℝ) + 1), by positivity, hall⟩
  choose xn hxn_ball hxn_lt using hex
  have htn_pos : ∀ n : ℕ, 0 < ‖xn n - x₀‖ := fun n ↦ by
    by_contra hle
    have hEq : xn n = x₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _)))
    have hlt := hxn_lt n
    rw [hEq, sub_self, norm_zero] at hlt
    simp at hlt
  let tn : ℕ → ℝ := fun n ↦ ‖xn n - x₀‖
  let wn : ℕ → H := fun n ↦ (tn n)⁻¹ • (xn n - x₀)
  have hwn_sphere : ∀ n : ℕ, wn n ∈ Metric.sphere (0 : H) 1 := fun n ↦ by
    have hp := htn_pos n
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  obtain ⟨w, hw_sphere, ns, hns_mono, hwn_conv⟩ :=
    (isCompact_sphere (0 : H) 1).tendsto_subseq hwn_sphere
  have hinv_tendsto : Filter.Tendsto (fun k : ℕ ↦ 1 / ((ns k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop
  have htn_tendsto : Filter.Tendsto (tn ∘ ns) Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (squeeze_zero (fun k ↦ (htn_pos (ns k)).le)
        (fun k ↦ by simpa [tn, dist_eq_norm] using Metric.mem_closedBall.mp (hxn_ball (ns k)))
        hinv_tendsto)
      (Filter.Eventually.of_forall fun k ↦ htn_pos (ns k))
  have hι : Filter.Tendsto (fun k : ℕ ↦ (tn (ns k), wn (ns k))) Filter.atTop (𝓝[>] 0 ×ˢ 𝓝 w) :=
    Filter.Tendsto.prodMk htn_tendsto hwn_conv
  have hsec_le : secondSubderivative φ x₀ 0 w ≤ 0 := by
    rw [secondSubderivative_def]
    refine (liminf_le_liminf_tendsto hι _).trans ?_
    have hbound : ∀ k : ℕ, ((((tn (ns k)) ^ 2 / 2)⁻¹ : ℝ) : EReal) *
        (φ (x₀ + tn (ns k) • wn (ns k)) -
          (((φ x₀).toReal + tn (ns k) * ⟪(0 : H), wn (ns k)⟫_ℝ : ℝ) : EReal)) ≤
        ((1 / ((ns k : ℝ) + 1) : ℝ) : EReal) := by
      intro k
      have hp : 0 < tn (ns k) := htn_pos (ns k)
      have hxk : x₀ + tn (ns k) • wn (ns k) = xn (ns k) := by
        dsimp only [wn]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_sub_cancel]
      rw [hxk, inner_zero_left, mul_zero, add_zero]
      have hlt := (hxn_lt (ns k)).le
      rw [← EReal.coe_toReal htop hbot] at hlt
      have hm := (erealPosMulOrderIso (show 0 < ((tn (ns k)) ^ 2 / 2)⁻¹ by positivity)).monotone
        (ereal_sub_coe_le_of_le_add hlt)
      change ((((tn (ns k)) ^ 2 / 2)⁻¹ : ℝ) : EReal) * (φ (xn (ns k)) - ((φ x₀).toReal : EReal)) ≤
        ((((tn (ns k)) ^ 2 / 2)⁻¹ : ℝ) : EReal) *
          (((1 / ((ns k : ℝ) + 1) / 2) * (tn (ns k)) ^ 2 : ℝ) : EReal) at hm
      refine hm.trans_eq ?_
      rw [← EReal.coe_mul]
      congr 1
      field_simp [hp.ne']
    exact (Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound)).trans_eq
      (continuous_coe_real_ereal.continuousAt.tendsto.comp hinv_tendsto).liminf_eq
  have hsec_eq : secondSubderivative φ x₀ 0 w = 0 :=
    le_antisymm hsec_le (secondSubderivative_nonneg_of_mem_erealSubdifferential hv₀ w)
  have hw_norm : ‖w‖ = 1 := by simpa using hw_sphere
  exact hker w (fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm) hsec_eq

/-- Finite-dimensional kernel characterization of strong convex minimizers: for `φ : H → EReal`
with convex epigraph, `x₀` is a strong local minimizer if and only if
`0 ∈ Optimization.erealSubdifferential φ x₀` and `secondSubderivative φ x₀ 0 w ≠ 0` for every
`w ≠ 0`. -/
theorem isStrongMinimizer_iff_ker_secondSubderivative_eq_bot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → EReal} {x₀ : H} (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) :
    IsStrongMinimizer φ x₀ ↔
      (0 : H) ∈ Optimization.erealSubdifferential φ x₀ ∧
        ∀ w : H, w ≠ 0 → secondSubderivative φ x₀ 0 w ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.zero_mem_erealSubdifferential_of_convex hconv, fun w hw ↦ ?_⟩,
    fun ⟨hv₀, hker⟩ ↦ strongMinimizer_of_ker_secondSubderivative_eq_bot hv₀ hker⟩
  rcases h with ⟨κ, hκ⟩
  have hpos : (0 : EReal) < ((κ * ‖w‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_pos.mpr (mul_pos hκ.1 (sq_pos_of_pos (norm_pos_iff.mpr hw)))
  exact (hpos.trans_le (hκ.le_secondSubderivative w)).ne'

/-- Finite-dimensional quadratic-growth characterization of strong convex minimizers via the
second subderivative: for `φ : H → EReal` with convex epigraph, `x₀` is a strong local minimizer
if and only if `0 ∈ Optimization.erealSubdifferential φ x₀` and there exists `κ > 0` with
`κ * ‖w‖ ^ 2 ≤ secondSubderivative φ x₀ 0 w` for all `w : H`. -/
theorem isStrongMinimizer_iff_secondSubderivative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → EReal} {x₀ : H} (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) :
    IsStrongMinimizer φ x₀ ↔
      (0 : H) ∈ Optimization.erealSubdifferential φ x₀ ∧
        ∃ κ > 0, ∀ w : H, ((κ * ‖w‖ ^ 2 : ℝ) : EReal) ≤ secondSubderivative φ x₀ 0 w := by
  constructor
  · intro h
    have hv₀ := h.zero_mem_erealSubdifferential_of_convex hconv
    rcases h with ⟨κ, hκ⟩
    exact ⟨hv₀, κ, hκ.1, hκ.le_secondSubderivative⟩
  · rintro ⟨hv₀, κ, hκ, hquad⟩
    refine strongMinimizer_of_ker_secondSubderivative_eq_bot hv₀ fun w hw ↦ ?_
    have hpos : (0 : EReal) < ((κ * ‖w‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_pos.mpr (mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr hw)))
    exact (hpos.trans_le (hquad w)).ne'

end SecondSubderivative

end VariationalAnalysis
