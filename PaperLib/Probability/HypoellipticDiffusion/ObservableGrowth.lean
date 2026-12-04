module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polynomial-Growth Observables and Coordinate Differential Operators

This module develops polynomial-growth maps between seminormed additive commutative groups and
smooth polynomial-growth observable spaces on normed spaces together with coordinate partial
derivatives, coordinate Ornstein–Uhlenbeck operators, and the quadratic configuration energy
functional on finite-coordinate Euclidean spaces.

## Main declarations

- `ProbabilityTheory.coordPartial`, `ProbabilityTheory.coordOrnsteinUhlenbeck`: coordinate partial
  derivatives and coordinate Ornstein–Uhlenbeck operators on $\iota \to \mathbb{R}$.
- `ProbabilityTheory.HasPolynomialGrowth`, `ProbabilityTheory.IsAdmissibleObservable`:
  polynomial-growth maps $E \to F'$ and smooth polynomial-growth observables $\mathcal{P}^\infty(E)$
  closed under vector-space operations, translations, compactly supported test functions, and
  coordinate differentiations.
- `ProbabilityTheory.halfSumSq`, `ProbabilityTheory.isAdmissibleObservable_halfSumSq`,
  `ProbabilityTheory.not_hasPolynomialGrowth_exp_eval`,
  `ProbabilityTheory.not_isAdmissibleObservable_exp_eval`: quadratic configuration energy functional
  and admissibility / non-admissibility witnesses.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace ProbabilityTheory

section CoordinateOperatorsAndAdmissibleObservables

/-- Coordinate partial derivative $(\partial_i F)(x)$ on $\iota \to \mathbb{R}$, defined as the line
derivative along the $i$-th standard basis vector `Pi.single i 1`. -/
noncomputable def coordPartial {ι : Type*} [DecidableEq ι] (i : ι)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := lineDeriv ℝ F x (Pi.single i 1)

/-- Pointwise evaluation of `ProbabilityTheory.coordPartial` as a line derivative along
`Pi.single i 1`. -/
@[grind =] lemma coordPartial_apply {ι : Type*} [DecidableEq ι] (i : ι)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : coordPartial i F x = lineDeriv ℝ F x (Pi.single i 1) := rfl

/-- Function-level definitional equation for `ProbabilityTheory.coordPartial`. -/
lemma coordPartial_def {ι : Type*} [DecidableEq ι] (i : ι) (F : (ι → ℝ) → ℝ) :
    coordPartial i F = fun x ↦ lineDeriv ℝ F x (Pi.single i 1) := rfl

/-- Agreement of `ProbabilityTheory.coordPartial` with the one-dimensional derivative along
coordinate replacement `Function.update`. -/
theorem coordPartial_eq_deriv_update {ι : Type*} [DecidableEq ι] (i : ι)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i F x = deriv (fun t : ℝ ↦ F (Function.update x i t)) (x i) := by
  rw [coordPartial_apply, lineDeriv]
  have h1 : (fun t : ℝ ↦ F (x + t • Pi.single i (1 : ℝ))) =
      fun t : ℝ ↦ F (Function.update x i (x i + t)) :=
    funext fun _ ↦ congrArg F <| funext fun j ↦ by by_cases h : j = i <;> simp [h]
  rw [h1, deriv_comp_const_add (fun u ↦ F (Function.update x i u)) (x i) 0, add_zero]

/-- Differentiability of single-coordinate replacement $t \mapsto x[i \mapsto t]$ on $\iota \to
\mathbb{R}$. -/
lemma differentiable_update_coord {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    Differentiable ℝ (Function.update x i) :=
  differentiable_pi.mpr fun j ↦ by
    by_cases hj : j = i <;> simp [hj]

/-- Every constant function has vanishing coordinate partial derivative. -/
@[simp] lemma coordPartial_const {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ) (x : ι → ℝ) :
    coordPartial i (fun _ ↦ c) x = 0 := by simp [coordPartial_apply, lineDeriv]

/-- The zero function has vanishing coordinate partial derivative. -/
@[simp, grind =] lemma coordPartial_zero {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    coordPartial i 0 x = 0 := by simp [coordPartial_apply, lineDeriv]

/-- Coordinate partial derivative of coordinate evaluation $y \mapsto y_j$ is the Kronecker delta
$\delta_{j, i}$. -/
@[simp] lemma coordPartial_eval {ι : Type*} [DecidableEq ι] (i j : ι) (x : ι → ℝ) :
    coordPartial i (fun y ↦ y j) x = if j = i then 1 else 0 := by
  rw [coordPartial_eq_deriv_update]
  by_cases h : j = i <;> simp [h]

/-- Pointwise product rule for `ProbabilityTheory.coordPartial` at $x$ when both factors are line
differentiable along `Pi.single i 1` and the left factor has vanishing $i$-th coordinate derivative
at $x$. -/
theorem coordPartial_mul_apply_of_left_zero {ι : Type*} [DecidableEq ι] (i : ι)
    {G f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hG_diff : LineDifferentiableAt ℝ G x (Pi.single i 1))
    (hf_diff : LineDifferentiableAt ℝ f x (Pi.single i 1))
    (hG_zero : coordPartial i G x = 0) :
    coordPartial i (fun y ↦ G y * f y) x = G x * coordPartial i f x := by
  rw [coordPartial_apply] at hG_zero ⊢
  have hdG : HasLineDerivAt ℝ G 0 x (Pi.single i 1) := hG_zero ▸ hG_diff.hasLineDerivAt
  have hdf : HasLineDerivAt ℝ f (lineDeriv ℝ f x (Pi.single i 1)) x (Pi.single i 1) :=
    hf_diff.hasLineDerivAt
  have hmul : HasDerivAt (fun t : ℝ ↦ G (x + t • Pi.single i 1) * f (x + t • Pi.single i 1))
      (0 * f (x + (0 : ℝ) • Pi.single i 1) +
        G (x + (0 : ℝ) • Pi.single i 1) * lineDeriv ℝ f x (Pi.single i 1)) 0 :=
    HasDerivAt.mul hdG hdf
  simp only [zero_mul, zero_smul, add_zero, zero_add] at hmul
  rw [lineDeriv, hmul.deriv, coordPartial_apply]

/-- Product rule for `ProbabilityTheory.coordPartial` when the left factor has vanishing $i$-th
coordinate derivative everywhere. -/
theorem coordPartial_mul_of_left_zero {ι : Type*} [DecidableEq ι] (i : ι) {G f : (ι → ℝ) → ℝ}
    (hG_diff : ∀ x : ι → ℝ, Differentiable ℝ (fun t ↦ G (Function.update x i t)))
    (hf_diff : ∀ x : ι → ℝ, Differentiable ℝ (fun t ↦ f (Function.update x i t)))
    (hG_indep : ∀ x, coordPartial i G x = 0) :
    coordPartial i (fun y ↦ G y * f y) = fun x ↦ G x * coordPartial i f x := by
  have hline : ∀ {H : (ι → ℝ) → ℝ},
      (∀ x : ι → ℝ, Differentiable ℝ (fun t ↦ H (Function.update x i t))) →
      ∀ x : ι → ℝ, LineDifferentiableAt ℝ H x (Pi.single i 1) := fun {H} hH x ↦ by
    have heq : (fun t : ℝ ↦ H (x + t • Pi.single i (1 : ℝ))) =
        (fun u ↦ H (Function.update x i u)) ∘ (fun t : ℝ ↦ x i + t) :=
      funext fun _ ↦ congrArg H <| funext fun j ↦ by by_cases h : j = i <;> simp [h]
    change DifferentiableAt ℝ (fun t : ℝ ↦ H (x + t • Pi.single i 1)) 0
    rw [heq]
    exact ((hH x) (x i + 0)).comp 0 (differentiableAt_id.const_add (x i))
  ext x
  exact coordPartial_mul_apply_of_left_zero i (hline hG_diff x) (hline hf_diff x) (hG_indep x)

/-- Smoothness preservation of `ProbabilityTheory.coordPartial` on $C^\infty$ observables on $\iota
\to \mathbb{R}$. -/
theorem contDiff_coordPartial {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {ψ : (ι → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (coordPartial i ψ) := by
  have hcp : coordPartial i ψ = fun x ↦ fderiv ℝ ψ x (Pi.single i 1) :=
    funext fun _ ↦ (hψ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  rw [hcp]; exact (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Translation equivariance of `ProbabilityTheory.coordPartial` under right addition. -/
theorem coordPartial_comp_add_right {ι : Type*} [DecidableEq ι] (y : ι → ℝ) (i : ι)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i (fun z ↦ F (z + y)) x = coordPartial i F (x + y) := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  have h1 : (fun t : ℝ ↦ F (Function.update x i t + y)) =
      fun t : ℝ ↦ (fun u ↦ F (Function.update (x + y) i u)) (t + y i) :=
    funext fun _ ↦ congrArg F <| funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
  rw [h1, deriv_comp_add_const (fun u ↦ F (Function.update (x + y) i u)) (y i) (x i)]
  rfl

/-- Coordinate Ornstein–Uhlenbeck operator $(\mathcal{O}_{i, T} F)(x) = T \partial_i^2 F(x) - x_i
\partial_i F(x)$ at coordinate $i \in \iota$ and temperature parameter $T \in \mathbb{R}$. -/
noncomputable def coordOrnsteinUhlenbeck {ι : Type*} [DecidableEq ι] (i : ι) (T : ℝ)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  T * coordPartial i (coordPartial i F) x - x i * coordPartial i F x

/-- Pointwise evaluation of `ProbabilityTheory.coordOrnsteinUhlenbeck`. -/
@[simp, grind =] lemma coordOrnsteinUhlenbeck_apply {ι : Type*} [DecidableEq ι] (i : ι) (T : ℝ)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : coordOrnsteinUhlenbeck i T F x =
      T * coordPartial i (coordPartial i F) x - x i * coordPartial i F x := rfl

/-- Function-level definitional equation for `ProbabilityTheory.coordOrnsteinUhlenbeck`. -/
lemma coordOrnsteinUhlenbeck_def {ι : Type*} [DecidableEq ι] (i : ι) (T : ℝ) (F : (ι → ℝ) → ℝ) :
    coordOrnsteinUhlenbeck i T F =
      fun x ↦ T * coordPartial i (coordPartial i F) x - x i * coordPartial i F x := rfl

/-- Polynomial-growth bound $\|F(x)\| \le C (1 + \|x\|^k)$ for a map $F : E \to F'$ between
seminormed additive commutative groups. -/
def HasPolynomialGrowth {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (F : E → F') : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x : E, ‖F x‖ ≤ C * (1 + ‖x‖ ^ k)

/-- Definitional characterization of `ProbabilityTheory.HasPolynomialGrowth`. -/
@[grind =] lemma hasPolynomialGrowth_iff {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (F : E → F') :
    HasPolynomialGrowth F ↔
      ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x : E, ‖F x‖ ≤ C * (1 + ‖x‖ ^ k) := Iff.rfl

/-- Real-valued characterization $|F(x)| \le C (1 + \|x\|^k)$ of
`ProbabilityTheory.HasPolynomialGrowth`. -/
lemma hasPolynomialGrowth_real_iff {E : Type*} [SeminormedAddCommGroup E] (F : E → ℝ) :
    HasPolynomialGrowth F ↔
      ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x : E, |F x| ≤ C * (1 + ‖x‖ ^ k) := by
  simp only [hasPolynomialGrowth_iff, Real.norm_eq_abs]

/-- `x ↦ ‖F x‖` has polynomial growth if and only if `F` has polynomial growth. -/
@[simp] lemma hasPolynomialGrowth_norm_iff {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (F : E → F') :
    HasPolynomialGrowth (fun x ↦ ‖F x‖) ↔ HasPolynomialGrowth F := by
  simp only [hasPolynomialGrowth_iff, norm_norm]

/-- Every constant map $x \mapsto c$ has polynomial growth. -/
@[simp] theorem hasPolynomialGrowth_const {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (c : F') : HasPolynomialGrowth (fun _ : E ↦ c) :=
  ⟨‖c‖, 0, norm_nonneg c, fun _ ↦ by rw [pow_zero]; linarith [norm_nonneg c]⟩

private lemma one_add_norm_pow_le_max {E : Type*} [SeminormedAddCommGroup E] (x : E) (a b : ℕ) :
    1 + ‖x‖ ^ a ≤ 2 * (1 + ‖x‖ ^ max a b) := by
  by_cases hx : ‖x‖ ≤ 1
  · have ha : ‖x‖ ^ a ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
    have hm : 0 ≤ ‖x‖ ^ max a b := pow_nonneg (norm_nonneg x) _; linarith
  · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have ha : ‖x‖ ^ a ≤ ‖x‖ ^ max a b := pow_le_pow_right₀ hx1 (le_max_left a b)
    have hm : 0 ≤ ‖x‖ ^ max a b := pow_nonneg (norm_nonneg x) _; linarith

/-- Pointwise domination closure for `ProbabilityTheory.HasPolynomialGrowth` on $\mathbb{R}$. -/
theorem HasPolynomialGrowth.of_le {E : Type*} [SeminormedAddCommGroup E] {F G : E → ℝ}
    (hG : HasPolynomialGrowth G) (hle : ∀ x, |F x| ≤ G x) : HasPolynomialGrowth F := by
  rw [hasPolynomialGrowth_real_iff] at hG ⊢
  obtain ⟨C, k, hC, hb⟩ := hG
  exact ⟨C, k, hC, fun x ↦ (hle x).trans ((le_abs_self (G x)).trans (hb x))⟩

private lemma HasPolynomialGrowth.mono {E F' G' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G'] {F : E → F'} {G : E → G'}
    (hG : HasPolynomialGrowth G) (hle : ∀ x, ‖F x‖ ≤ ‖G x‖) : HasPolynomialGrowth F := by
  obtain ⟨C, k, hC, hb⟩ := hG; exact ⟨C, k, hC, fun x ↦ (hle x).trans (hb x)⟩

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise addition. -/
theorem HasPolynomialGrowth.add {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] {F G : E → F'}
    (hF : HasPolynomialGrowth F) (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x ↦ F x + G x) := by
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := hF
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := hG
  refine ⟨2 * (C₁ + C₂), max k₁ k₂, by positivity, fun x ↦ ?_⟩
  have h1 := one_add_norm_pow_le_max x k₁ k₂; have h2 := one_add_norm_pow_le_max x k₂ k₁
  rw [max_comm k₂ k₁] at h2
  calc ‖F x + G x‖ ≤ ‖F x‖ + ‖G x‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖x‖ ^ k₁) + C₂ * (1 + ‖x‖ ^ k₂) := add_le_add (hb₁ x) (hb₂ x)
    _ ≤ C₁ * (2 * (1 + ‖x‖ ^ max k₁ k₂)) + C₂ * (2 * (1 + ‖x‖ ^ max k₁ k₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC₁) (mul_le_mul_of_nonneg_left h2 hC₂)
    _ = 2 * (C₁ + C₂) * (1 + ‖x‖ ^ max k₁ k₂) := by ring

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise negation. -/
theorem HasPolynomialGrowth.neg {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] {F : E → F'} (hF : HasPolynomialGrowth F) :
    HasPolynomialGrowth (fun x ↦ -F x) :=
  hF.mono fun x ↦ (norm_neg (F x)).le

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under scalar multiplication on $\mathbb{R}$.
-/
theorem HasPolynomialGrowth.const_mul {E : Type*} [SeminormedAddCommGroup E] {F : E → ℝ}
    (c : ℝ) (hF : HasPolynomialGrowth F) : HasPolynomialGrowth (fun x ↦ c * F x) := by
  rw [hasPolynomialGrowth_real_iff] at hF ⊢
  obtain ⟨C, k, hC, hb⟩ := hF
  refine ⟨|c| * C, k, by positivity, fun x ↦ ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise subtraction. -/
theorem HasPolynomialGrowth.sub {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] {F G : E → F'}
    (hF : HasPolynomialGrowth F) (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x ↦ F x - G x) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise multiplication on
$\mathbb{R}$. -/
theorem HasPolynomialGrowth.mul {E : Type*} [SeminormedAddCommGroup E] {F G : E → ℝ}
    (hF : HasPolynomialGrowth F) (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x ↦ F x * G x) := by
  rw [hasPolynomialGrowth_real_iff] at hF hG ⊢
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := hF
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := hG
  refine ⟨4 * (C₁ * C₂), k₁ + k₂, by positivity, fun x ↦ ?_⟩
  have hpow : (1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂) ≤ 4 * (1 + ‖x‖ ^ (k₁ + k₂)) := by
    by_cases hx : ‖x‖ ≤ 1
    · have h1 : ‖x‖ ^ k₁ ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
      have h2 : ‖x‖ ^ k₂ ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
      have h3 : 0 ≤ ‖x‖ ^ (k₁ + k₂) := pow_nonneg (norm_nonneg x) _
      have hm : (1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂) ≤ 2 * 2 :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      linarith
    · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
      have h1 : ‖x‖ ^ k₁ ≤ ‖x‖ ^ (k₁ + k₂) := pow_le_pow_right₀ hx1 (Nat.le_add_right k₁ k₂)
      have h2 : ‖x‖ ^ k₂ ≤ ‖x‖ ^ (k₁ + k₂) := pow_le_pow_right₀ hx1 (Nat.le_add_left k₂ k₁)
      have hprod : ‖x‖ ^ k₁ * ‖x‖ ^ k₂ = ‖x‖ ^ (k₁ + k₂) := (pow_add ‖x‖ k₁ k₂).symm
      calc (1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂)
          = 1 + ‖x‖ ^ k₁ + ‖x‖ ^ k₂ + ‖x‖ ^ k₁ * ‖x‖ ^ k₂ := by ring
        _ ≤ 1 + ‖x‖ ^ (k₁ + k₂) + ‖x‖ ^ (k₁ + k₂) + ‖x‖ ^ (k₁ + k₂) := by linarith
        _ ≤ 4 * (1 + ‖x‖ ^ (k₁ + k₂)) := by linarith [pow_nonneg (norm_nonneg x) (k₁ + k₂)]
  rw [abs_mul]
  calc |F x| * |G x|
      ≤ (C₁ * (1 + ‖x‖ ^ k₁)) * (C₂ * (1 + ‖x‖ ^ k₂)) :=
        mul_le_mul (hb₁ x) (hb₂ x) (abs_nonneg _) (by positivity)
    _ = (C₁ * C₂) * ((1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂)) := by ring
    _ ≤ (C₁ * C₂) * (4 * (1 + ‖x‖ ^ (k₁ + k₂))) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₁ hC₂)
    _ = 4 * (C₁ * C₂) * (1 + ‖x‖ ^ (k₁ + k₂)) := by ring

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise squaring on $\mathbb{R}$. -/
theorem HasPolynomialGrowth.sq {E : Type*} [SeminormedAddCommGroup E] {G : E → ℝ}
    (hG : HasPolynomialGrowth G) : HasPolynomialGrowth (fun x ↦ (G x) ^ 2) := by
  rw [hasPolynomialGrowth_real_iff] at hG ⊢
  obtain ⟨C, k, _, hb⟩ := hG
  refine ⟨2 * C ^ 2, 2 * k, by positivity, fun x ↦ ?_⟩
  have hsq : |G x| ^ 2 ≤ (C * (1 + ‖x‖ ^ k)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have h2 : (1 + ‖x‖ ^ k) ^ 2 ≤ 2 * (1 + ‖x‖ ^ (2 * k)) := by
    have hpow : (‖x‖ ^ k) ^ 2 = ‖x‖ ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hsub : 0 ≤ (1 - ‖x‖ ^ k) ^ 2 := sq_nonneg _; linarith
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |G x| ^ 2 ≤ C ^ 2 * (1 + ‖x‖ ^ k) ^ 2 := by linarith
    _ ≤ C ^ 2 * (2 * (1 + ‖x‖ ^ (2 * k))) := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
    _ = 2 * C ^ 2 * (1 + ‖x‖ ^ (2 * k)) := by ring

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under finite sums. -/
theorem HasPolynomialGrowth.finsetSum {E F' ι' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (s : Finset ι') {F : ι' → E → F'}
    (hF : ∀ i ∈ s, HasPolynomialGrowth (F i)) :
    HasPolynomialGrowth (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]; exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under multiplication by a coordinate
evaluation $x \mapsto x_i$ on $\iota \to \mathbb{R}$. -/
theorem HasPolynomialGrowth.eval_mul {ι : Type*} [Fintype ι] (i : ι)
    {G : (ι → ℝ) → ℝ} (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x : ι → ℝ ↦ x i * G x) := by
  rw [hasPolynomialGrowth_real_iff] at hG ⊢
  obtain ⟨C, k, hC, hb⟩ := hG
  refine ⟨2 * C, k + 1, by positivity, fun x ↦ ?_⟩
  rw [abs_mul]
  have hi : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
  have hnorm : ‖x‖ * (1 + ‖x‖ ^ k) ≤ 2 * (1 + ‖x‖ ^ (k + 1)) := by
    by_cases hx : ‖x‖ ≤ 1
    · have hk : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
      have hk1 : 0 ≤ ‖x‖ ^ (k + 1) := pow_nonneg (norm_nonneg x) _
      have hmul1 : ‖x‖ * (1 + ‖x‖ ^ k) ≤ 1 * (1 + 1) :=
        mul_le_mul hx (by linarith) (by positivity) zero_le_one
      linarith
    · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
      have h1 : ‖x‖ ≤ ‖x‖ ^ (k + 1) := by simpa using pow_le_pow_right₀ hx1 (Nat.succ_pos k)
      have h2 : ‖x‖ * ‖x‖ ^ k = ‖x‖ ^ (k + 1) := by rw [pow_succ']
      linarith
  calc |x i| * |G x| ≤ ‖x‖ * (C * (1 + ‖x‖ ^ k)) :=
        mul_le_mul hi (hb x) (abs_nonneg _) (norm_nonneg x)
    _ = C * (‖x‖ * (1 + ‖x‖ ^ k)) := by ring
    _ ≤ C * (2 * (1 + ‖x‖ ^ (k + 1))) := mul_le_mul_of_nonneg_left hnorm hC
    _ = 2 * C * (1 + ‖x‖ ^ (k + 1)) := by ring

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under right translation $x \mapsto G(x + y)$
on any seminormed additive commutative group $E$. -/
theorem HasPolynomialGrowth.comp_add_right {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (y : E) {G : E → F'} (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x ↦ G (x + y)) := by
  rw [hasPolynomialGrowth_iff] at hG ⊢
  obtain ⟨C, k, hC, hb⟩ := hG
  refine ⟨C * (1 + 2 ^ k * (1 + ‖y‖ ^ k)), k, by positivity, fun x ↦ ?_⟩
  have h1 : ‖x + y‖ ^ k ≤ 2 ^ k * (‖x‖ ^ k + ‖y‖ ^ k) := by
    calc ‖x + y‖ ^ k ≤ (‖x‖ + ‖y‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) k
      _ ≤ (2 * max ‖x‖ ‖y‖) ^ k :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]) k
      _ = 2 ^ k * (max ‖x‖ ‖y‖) ^ k := mul_pow 2 _ k
      _ ≤ 2 ^ k * (‖x‖ ^ k + ‖y‖ ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_cases ‖x‖ ‖y‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
          · linarith [pow_nonneg (norm_nonneg y) k]
          · linarith [pow_nonneg (norm_nonneg x) k]
  calc ‖G (x + y)‖ ≤ C * (1 + ‖x + y‖ ^ k) := hb (x + y)
    _ ≤ C * (1 + 2 ^ k * (‖x‖ ^ k + ‖y‖ ^ k)) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * ((1 + 2 ^ k * (1 + ‖y‖ ^ k)) * (1 + ‖x‖ ^ k)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        have h2x : 0 ≤ (2 : ℝ) ^ k * ‖x‖ ^ k * ‖y‖ ^ k := by positivity
        have hxk : 0 ≤ ‖x‖ ^ k := pow_nonneg (norm_nonneg x) k
        have h20 : 0 ≤ (2 : ℝ) ^ k := by positivity
        linarith
    _ = C * (1 + 2 ^ k * (1 + ‖y‖ ^ k)) * (1 + ‖x‖ ^ k) := (mul_assoc _ _ _).symm

/-- Polynomial growth of the constant zero-vector norm on $E$. -/
theorem hasPolynomialGrowth_norm_zero {E : Type*} [SeminormedAddCommGroup E] :
    HasPolynomialGrowth (fun _ : E ↦ ‖(0 : E)‖) := hasPolynomialGrowth_const _

/-- Polynomial growth of the Fréchet derivative norm of the identically zero vector field on $E$. -/
theorem hasPolynomialGrowth_norm_fderiv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasPolynomialGrowth (fun x : E ↦ ‖fderiv ℝ (fun _ : E ↦ (0 : E)) x‖) := by
  simp_rw [fderiv_const_apply]; exact hasPolynomialGrowth_const _

/-- Smooth polynomial-growth observable class $\mathcal{P}^\infty(E)$: $F \in C^\infty(E)$ and $F$,
its differential $x \mapsto \|D F(x)\|$, and its second differential $x \mapsto \|D^2 F(x)\|$ all
have polynomial growth on $E$. -/
def IsAdmissibleObservable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ HasPolynomialGrowth F ∧
    HasPolynomialGrowth (fun x ↦ ‖fderiv ℝ F x‖) ∧
    HasPolynomialGrowth (fun x ↦ ‖fderiv ℝ (fderiv ℝ F) x‖)

/-- Definitional characterization of `ProbabilityTheory.IsAdmissibleObservable`. -/
@[simp, grind =]
lemma isAdmissibleObservable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ) :
    IsAdmissibleObservable F ↔ ContDiff ℝ ∞ F ∧ HasPolynomialGrowth F ∧
      HasPolynomialGrowth (fun x ↦ ‖fderiv ℝ F x‖) ∧
      HasPolynomialGrowth (fun x ↦ ‖fderiv ℝ (fderiv ℝ F) x‖) := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsAdmissibleObservable` via vector-valued
`HasPolynomialGrowth` of `fderiv ℝ F` and `fderiv ℝ (fderiv ℝ F)`. -/
lemma isAdmissibleObservable_iff_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) :
    IsAdmissibleObservable F ↔ ContDiff ℝ ∞ F ∧ HasPolynomialGrowth F ∧
      HasPolynomialGrowth (fderiv ℝ F) ∧ HasPolynomialGrowth (fderiv ℝ (fderiv ℝ F)) := by
  rw [isAdmissibleObservable_iff, hasPolynomialGrowth_norm_iff,
    @hasPolynomialGrowth_norm_iff E (E →L[ℝ] E →L[ℝ] ℝ) _ _ (fderiv ℝ (fderiv ℝ F))]

/-- Smoothness $F \in C^\infty(E)$ of an admissible observable $F$. -/
lemma IsAdmissibleObservable.contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : IsAdmissibleObservable F) : ContDiff ℝ ∞ F := hF.1

/-- Polynomial growth of an admissible observable $F$. -/
lemma IsAdmissibleObservable.hasPolynomialGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} (hF : IsAdmissibleObservable F) : HasPolynomialGrowth F :=
  hF.2.1

/-- Closure of `ProbabilityTheory.IsAdmissibleObservable` under pointwise addition. -/
theorem IsAdmissibleObservable.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G) :
    IsAdmissibleObservable (fun x ↦ F x + G x) := by
  rw [isAdmissibleObservable_iff_fderiv] at hF hG ⊢
  rcases hF with ⟨hcF, hpF, hd1F, hd2F⟩
  rcases hG with ⟨hcG, hpG, hd1G, hd2G⟩
  have hdF : Differentiable ℝ F := hcF.differentiable (by simp)
  have hdG : Differentiable ℝ G := hcG.differentiable (by simp)
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hdfG : Differentiable ℝ (fderiv ℝ G) :=
    (hcG.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hfd1 : fderiv ℝ (fun y ↦ F y + G y) = fun y ↦ fderiv ℝ F y + fderiv ℝ G y :=
    funext fun y ↦ fderiv_add (hdF y) (hdG y)
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y ↦ F y + G y)) =
      fun x ↦ fderiv ℝ (fderiv ℝ F) x + fderiv ℝ (fderiv ℝ G) x :=
    funext fun x ↦ by rw [hfd1]; exact fderiv_add (hdfF x) (hdfG x)
  exact ⟨hcF.add hcG, hpF.add hpG, hfd1 ▸ hd1F.add hd1G, hfd2 ▸ hd2F.add hd2G⟩

/-- Closure of `ProbabilityTheory.IsAdmissibleObservable` under scalar multiplication. -/
theorem IsAdmissibleObservable.const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {F : E → ℝ} (hF : IsAdmissibleObservable F) :
    IsAdmissibleObservable (fun x ↦ c * F x) := by
  rcases hF with ⟨hcF, hpF, hd1F, hd2F⟩
  have hdF : Differentiable ℝ F := hcF.differentiable (by simp)
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hfun0 : (fun y ↦ c * F y) = c • F := rfl
  have hfd1 : fderiv ℝ (fun y ↦ c * F y) = c • fderiv ℝ F := funext fun y ↦ by
    rw [hfun0]; exact fderiv_const_smul (hdF y) c
  refine ⟨contDiff_const.mul hcF, hpF.const_mul c,
    (hd1F.const_mul c).mono fun x ↦ ?_, (hd2F.const_mul c).mono fun x ↦ ?_⟩
  · refine le_of_eq ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hfd1, Pi.smul_apply,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, hfd1, fderiv_const_smul (hdfF x) c,
      abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _), abs_mul,
      abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _), ← Real.norm_eq_abs]
    exact ContinuousLinearMap.opNorm_smul_le c (fderiv ℝ (fderiv ℝ F) x)

/-- Closure of `ProbabilityTheory.IsAdmissibleObservable` under right translation $x \mapsto F(x +
y)$ on any real normed space $E$. -/
theorem IsAdmissibleObservable.comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : E) {F : E → ℝ} (hF : IsAdmissibleObservable F) :
    IsAdmissibleObservable (fun x ↦ F (x + y)) := by
  rw [isAdmissibleObservable_iff_fderiv] at hF ⊢
  have hd1 : fderiv ℝ (fun x ↦ F (x + y)) = fun x ↦ fderiv ℝ F (x + y) :=
    funext fun _ ↦ fderiv_comp_add_right y
  have hd2 : fderiv ℝ (fderiv ℝ (fun x ↦ F (x + y))) = fun x ↦ fderiv ℝ (fderiv ℝ F) (x + y) := by
    rw [hd1]; exact funext fun _ ↦ fderiv_comp_add_right y
  exact ⟨hF.1.comp (contDiff_id.add contDiff_const), hF.2.1.comp_add_right y,
    hd1 ▸ hF.2.2.1.comp_add_right y, hd2 ▸ hF.2.2.2.comp_add_right y⟩

private lemma hasCompactSupport_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (fderiv ℝ φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  have hev : φ =ᶠ[nhds x] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  exact hx (by simpa using hev.fderiv_eq)

private lemma hasPolynomialGrowth_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    (F : Type*) [SeminormedAddCommGroup F] {φ : E → F} (hcont : Continuous φ)
    (hsupp : HasCompactSupport φ) : HasPolynomialGrowth φ := by
  obtain ⟨M, hM⟩ := (hsupp.image (continuous_norm.comp hcont)).bddAbove
  refine ⟨max M 0, 0, le_max_right M 0, fun x ↦ ?_⟩
  rw [pow_zero]
  have hle : ‖φ x‖ ≤ max M 0 := by
    by_cases hx : x ∈ tsupport φ
    · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right M 0
  linarith [le_max_right M 0]

/-- Every smooth compactly supported test function $\varphi \in C_c^\infty(E)$ satisfies
`ProbabilityTheory.IsAdmissibleObservable`. -/
theorem IsAdmissibleObservable.of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    IsAdmissibleObservable φ := by
  rw [isAdmissibleObservable_iff_fderiv]
  have hs1 : HasCompactSupport (fderiv ℝ φ) := hasCompactSupport_fderiv hsupp
  have hs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) := hasCompactSupport_fderiv hs1
  have hc1 : Continuous (fderiv ℝ φ) := (hφ.fderiv_right (m := ∞) (by simp)).continuous
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
  exact ⟨hφ, hasPolynomialGrowth_of_hasCompactSupport ℝ hφ.continuous hsupp,
    hasPolynomialGrowth_of_hasCompactSupport (E →L[ℝ] ℝ) hc1 hs1,
    hasPolynomialGrowth_of_hasCompactSupport (E →L[ℝ] E →L[ℝ] ℝ) hc2 hs2⟩

/-- Smoothness and polynomial growth of the first and second coordinate partial derivatives
$\partial_i F$ and $\partial_i^2 F$ of an admissible observable $F$. -/
theorem IsAdmissibleObservable.coordPartial_contDiff_and_poly {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ContDiff ℝ ∞ (coordPartial i F) ∧ HasPolynomialGrowth (coordPartial i F) ∧
      ContDiff ℝ ∞ (coordPartial i (coordPartial i F)) ∧
      HasPolynomialGrowth (coordPartial i (coordPartial i F)) := by
  rw [isAdmissibleObservable_iff_fderiv] at hF
  rcases hF with ⟨hcF, _, ⟨C1, k1, hC1, hb1⟩, ⟨C2, k2, hC2, hb2⟩⟩
  have hdF : Differentiable ℝ F := hcF.differentiable (by simp)
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  let v : ι → ℝ := Pi.single i 1
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; by_cases h : j = i <;> simp [v, h]
  have hcp1 : coordPartial i F = fun x ↦ fderiv ℝ F x v :=
    funext fun _ ↦ hdF.differentiableAt.lineDeriv_eq_fderiv
  have hc1 : ContDiff ℝ ∞ (coordPartial i F) := contDiff_coordPartial i hcF
  have hp1 : HasPolynomialGrowth (coordPartial i F) := ⟨C1, k1, hC1, fun x ↦ by
    rw [Real.norm_eq_abs, hcp1]
    exact ((fderiv ℝ F x).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans (hb1 x))⟩
  have hcp2 : coordPartial i (coordPartial i F) = fun x ↦ fderiv ℝ (fderiv ℝ F) x v v := by
    ext x; rw [coordPartial_apply, hcp1]
    have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ F y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp x (hdfF x).hasFDerivAt
    rw [hd1.differentiableAt.lineDeriv_eq_fderiv, hd1.fderiv]; rfl
  have hp2 : HasPolynomialGrowth (coordPartial i (coordPartial i F)) := ⟨C2, k2, hC2, fun x ↦ by
    have hv1 : ‖fderiv ℝ (fderiv ℝ F) x v‖ ≤ ‖fderiv ℝ (fderiv ℝ F) x‖ :=
      ((fderiv ℝ (fderiv ℝ F) x).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv_norm)
    rw [Real.norm_eq_abs, hcp2]
    exact ((fderiv ℝ (fderiv ℝ F) x v).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans (hv1.trans (hb2 x)))⟩
  exact ⟨hc1, hp1, contDiff_coordPartial i hc1, hp2⟩

/-- Every constant function $x \mapsto c$ satisfies `ProbabilityTheory.IsAdmissibleObservable`. -/
theorem isAdmissibleObservable_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) : IsAdmissibleObservable (fun _ : E ↦ c) := by
  rw [isAdmissibleObservable_iff_fderiv]
  have h1 : fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ 0 := funext fun _ ↦ fderiv_const_apply c
  have h2 : fderiv ℝ (fderiv ℝ (fun _ : E ↦ c)) = fun _ ↦ 0 := by
    rw [h1]; exact funext fun _ ↦ fderiv_const_apply 0
  exact ⟨contDiff_const, hasPolynomialGrowth_const c,
    h1 ▸ hasPolynomialGrowth_const 0, h2 ▸ hasPolynomialGrowth_const 0⟩

/-- Coordinate linear evaluation $x \mapsto x_i$ satisfies
`ProbabilityTheory.IsAdmissibleObservable` on $\iota \to \mathbb{R}$. -/
theorem isAdmissibleObservable_eval {ι : Type*} [Fintype ι] (i : ι) :
    IsAdmissibleObservable (fun x : ι → ℝ ↦ x i) := by
  rw [isAdmissibleObservable_iff_fderiv]
  let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hfd1 : fderiv ℝ (fun x : ι → ℝ ↦ x i) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun x : ι → ℝ ↦ x i)) = fun _ ↦ 0 := by
    rw [hfd1]; exact funext fun _ ↦ fderiv_const_apply L
  refine ⟨L.contDiff, ⟨1, 1, zero_le_one, fun x ↦ ?_⟩,
    hfd1 ▸ hasPolynomialGrowth_const L, hfd2 ▸ hasPolynomialGrowth_const 0⟩
  rw [pow_one, one_mul]; exact (norm_le_pi_norm x i).trans (by linarith)

/-- Coordinate quadratic product $x \mapsto x_i x_j$ satisfies
`ProbabilityTheory.IsAdmissibleObservable` on $\iota \to \mathbb{R}$. -/
theorem isAdmissibleObservable_eval_mul_eval {ι : Type*} [Fintype ι] (i j : ι) :
    IsAdmissibleObservable (fun x : ι → ℝ ↦ x i * x j) := by
  rw [isAdmissibleObservable_iff_fderiv]
  let Li : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let Lj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ := Li.smulRight Lj + Lj.smulRight Li
  have hfd1 : ∀ x : ι → ℝ, HasFDerivAt (fun y : ι → ℝ ↦ y i * y j) (B x) x := fun x ↦ by
    have h : HasFDerivAt (fun y : ι → ℝ ↦ Li y * Lj y) (Li x • Lj + Lj x • Li) x :=
      (Li.hasFDerivAt (x := x)).mul (Lj.hasFDerivAt (x := x))
    have hB : B x = Li x • Lj + Lj x • Li := by ext v; simp [B, smul_eq_mul, mul_comm]
    simpa [hB, Li, Lj] using h
  have hf1_eq : fderiv ℝ (fun y : ι → ℝ ↦ y i * y j) = B := funext fun x ↦ (hfd1 x).fderiv
  have hf2_eq : fderiv ℝ (fderiv ℝ (fun y : ι → ℝ ↦ y i * y j)) = fun _ ↦ B := by
    rw [hf1_eq]; exact funext fun _ ↦ B.fderiv
  refine ⟨(contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j),
    ((isAdmissibleObservable_eval i).hasPolynomialGrowth).mul
      (isAdmissibleObservable_eval j).hasPolynomialGrowth,
    hf1_eq ▸ ⟨‖B‖, 1, norm_nonneg B, fun x ↦ ?_⟩,
    hf2_eq ▸ hasPolynomialGrowth_const B⟩
  rw [pow_one]
  exact (B.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg B))

/-- Coordinate square $x \mapsto x_i^2$ satisfies `ProbabilityTheory.IsAdmissibleObservable` on
$\iota \to \mathbb{R}$. -/
theorem isAdmissibleObservable_eval_sq {ι : Type*} [Fintype ι] (i : ι) :
    IsAdmissibleObservable (fun x : ι → ℝ ↦ (x i) ^ 2) := by
  simpa only [sq] using isAdmissibleObservable_eval_mul_eval i i

/-- Smoothness ($C^\infty$) of the exponential coordinate observable $x \mapsto e^{x_{i_0}}$ on
$\iota \to \mathbb{R}$. -/
theorem contDiff_exp_eval {ι : Type*} [Fintype ι] (i₀ : ι) :
    ContDiff ℝ ∞ (fun x : ι → ℝ ↦ Real.exp (x i₀)) :=
  Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i₀)

/-- Exponential separation: for any finite index type $\iota$ and coordinate $i_0 \in \iota$, the
exponential observable $x \mapsto e^{x_{i_0}}$ fails `ProbabilityTheory.HasPolynomialGrowth`. -/
theorem not_hasPolynomialGrowth_exp_eval {ι : Type*} [Fintype ι] (i₀ : ι) :
    ¬ HasPolynomialGrowth (fun x : ι → ℝ ↦ Real.exp (x i₀)) := by
  rw [hasPolynomialGrowth_real_iff]
  rintro ⟨C, k, hC, hb⟩
  let M : ℝ := max (C + 2) ((Nat.factorial (k + 1) : ℝ) * (2 * (C + 1)) + 1)
  have hM : 1 ≤ M := by
    have h1 : (2 : ℝ) ≤ C + 2 := by linarith
    exact le_trans (by norm_num) (le_trans h1 (le_max_left _ _))
  let x : ι → ℝ := fun _ ↦ M
  have hnorm : ‖x‖ = M := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro _; simp [x, abs_of_pos (lt_of_lt_of_le zero_lt_one hM)]
    · have h0 : ‖x i₀‖ ≤ ‖x‖ := norm_le_pi_norm x i₀
      rw [Real.norm_eq_abs] at h0
      simpa only [x, abs_of_pos (lt_of_lt_of_le zero_lt_one hM)] using h0
  have hbx := hb x; simp only [x, abs_of_pos (Real.exp_pos M), hnorm] at hbx
  have hexp : M ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp M :=
    Real.pow_div_factorial_le_exp M (by linarith) (k + 1)
  have h1k : 1 + M ^ k ≤ 2 * M ^ k := by
    have hk1 : 1 ≤ M ^ k := one_le_pow₀ hM; linarith
  have hMk : C * (1 + M ^ k) ≤ (C + 1) * (2 * M ^ k) := by
    have := mul_le_mul_of_nonneg_left h1k hC
    have hk0 : 0 ≤ M ^ k := pow_nonneg (by linarith) k
    nlinarith
  have hMbig : (Nat.factorial (k + 1) : ℝ) * (2 * (C + 1)) + 1 ≤ M := le_max_right _ _
  have hfac_pos : (0 : ℝ) < Nat.factorial (k + 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hgt : (C + 1) * (2 * M ^ k) < M ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
    rw [lt_div_iff₀ hfac_pos, pow_succ']
    have hMk_pos : 0 < M ^ k := pow_pos (lt_of_lt_of_le zero_lt_one hM) k
    have h1 : (2 * (C + 1) * (Nat.factorial (k + 1) : ℝ)) * M ^ k < M * M ^ k :=
      mul_lt_mul_of_pos_right (by linarith) hMk_pos
    linarith
  linarith

/-- Non-admissibility witness: for any finite index type $\iota$ and coordinate $i_0 \in \iota$, the
exponential observable $x \mapsto e^{x_{i_0}}$ on $\iota \to \mathbb{R}$ fails
`ProbabilityTheory.IsAdmissibleObservable`. -/
theorem not_isAdmissibleObservable_exp_eval {ι : Type*} [Fintype ι] (i₀ : ι) :
    ¬ IsAdmissibleObservable (fun x : ι → ℝ ↦ Real.exp (x i₀)) :=
  fun h ↦ not_hasPolynomialGrowth_exp_eval i₀ h.hasPolynomialGrowth

/-- Quadratic configuration energy functional $\mathcal{Q}(x) = \frac{1}{2} \sum_{i \in \iota}
x_i^2$ on $\iota \to \mathbb{R}$. -/
noncomputable def halfSumSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, (x i) ^ 2

/-- Pointwise evaluation of `ProbabilityTheory.halfSumSq`. -/
@[simp, grind =] lemma halfSumSq_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    halfSumSq x = (1 / 2 : ℝ) * ∑ i : ι, (x i) ^ 2 := rfl

/-- Function-level definitional equation for `ProbabilityTheory.halfSumSq`. -/
lemma halfSumSq_def {ι : Type*} [Fintype ι] :
    halfSumSq = fun x : ι → ℝ ↦ (1 / 2 : ℝ) * ∑ i : ι, (x i) ^ 2 := rfl

/-- Nonnegativity $0 \le \mathcal{Q}(x)$ of `ProbabilityTheory.halfSumSq`. -/
lemma halfSumSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ halfSumSq x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))

/-- The quadratic energy observable `ProbabilityTheory.halfSumSq` belongs to
`ProbabilityTheory.IsAdmissibleObservable` on $\iota \to \mathbb{R}$. -/
theorem isAdmissibleObservable_halfSumSq {ι : Type*} [Fintype ι] :
    IsAdmissibleObservable (halfSumSq (ι := ι)) := by
  have hsum : ∀ s : Finset ι, IsAdmissibleObservable (fun x : ι → ℝ ↦ ∑ i ∈ s, (x i) ^ 2) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simpa using isAdmissibleObservable_const (E := ι → ℝ) 0
    | @insert a s ha ih =>
      rw [show (fun x : ι → ℝ ↦ ∑ i ∈ insert a s, (x i) ^ 2) =
        fun x ↦ (x a) ^ 2 + ∑ i ∈ s, (x i) ^ 2 from funext fun _ ↦ Finset.sum_insert ha]
      exact (isAdmissibleObservable_eval_sq a).add ih
  exact (hsum Finset.univ).const_mul (1 / 2 : ℝ)

end CoordinateOperatorsAndAdmissibleObservables

end ProbabilityTheory
