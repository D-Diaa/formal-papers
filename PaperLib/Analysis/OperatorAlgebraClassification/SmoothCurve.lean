module

public import PaperLib.Analysis.OperatorAlgebraClassification.ChernMoyal
public import PaperLib.Analysis.OperatorAlgebraClassification.SmoothCalculus
public import Mathlib.Analysis.Calculus.Deriv.Add

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# $C^1$ Moyal Curves and Matrix Moyal Product Rule

Defines parameter recasting `SmoothTorus.recast` and `smoothMatRecast`, scalar $C^1$ Moyal curves
`SmoothMoyalCurve n θ` on $[0, 1]$ with uniform Schwartz weight bounds, the Moyal product
differentiation rule `SmoothMoyalCurve.mul`, and matrix $C^1$ Moyal curves `SmoothMatCurve n m θ`
including iterated Moyal powers `powMatCurve` and their unrolled derivative formula
`matDeriv_powMatCurve_eq`.

## Main declarations

- `CStarAlgebra.SmoothTorus.recast`, `CStarAlgebra.smoothMatRecast`: parameter recasting along
  $\theta_1 = \theta_2$ preserving Fourier coefficients, derivations, trace, projections, and
  matrix Chern characters.
- `CStarAlgebra.SmoothMoyalCurve`: scalar $C^1$ Moyal curves $t \mapsto f(t) \in
  \mathcal{A}_{t\theta}^\infty$ on $[0, 1]$ with uniform Schwartz weight bounds at every order,
  together with algebraic operations (`zero`, `one`, `add`, `neg`, `sub`, `smul`, `coordDeriv`,
  `finSum`, `ofFinset`) and non-vacuity witness `SmoothMoyalCurve.exists_val_ne_zero`.
- `CStarAlgebra.SmoothMoyalCurve.mul`: Moyal product differentiation rule for scalar $C^1$ Moyal
  curves when $\theta$ is alternating.
- `CStarAlgebra.SmoothMatCurve`, `CStarAlgebra.matVal`, `CStarAlgebra.matDeriv`: matrix $C^1$
  Moyal curves and their operations (`oneMatCurve`, `addMatCurve`, `subMatCurve`, `smulMatCurve`,
  `derivCoordMatCurve`, `mulMatCurve`, `powMatCurve`) with unrolled iterated power derivative
  `CStarAlgebra.matDeriv_powMatCurve_eq`.
-/

@[expose] public section

open scoped CStarAlgebra Matrix

namespace CStarAlgebra

/-! ### Section 1: Parameter Recasting and Scalar $C^1$ Moyal Curves -/

section ScalarMoyalCurve

/-- Star-algebra isomorphism recasting `SmoothTorus n θ₁` to `SmoothTorus n θ₂` along an equality
`θ₁ = θ₂` without modifying Fourier coefficients. -/
def SmoothTorus.recast {n : ℕ} {θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ} (h : θ₁ = θ₂) :
    SmoothTorus n θ₁ ≃⋆ₐ[ℂ] SmoothTorus n θ₂ where
  toFun f := ⟨f.coeff, f.summable_weight⟩
  invFun f := ⟨f.coeff, f.summable_weight⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by subst h; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Parameter recasting preserves every Fourier coefficient. -/
@[simp] lemma SmoothTorus.recast_coeff {n : ℕ} {θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : θ₁ = θ₂) (f : SmoothTorus n θ₁) (k : Fin n → ℤ) :
    (SmoothTorus.recast h f).coeff k = f.coeff k := rfl

/-- Parameter recasting commutes with every coordinate derivation $\delta_a$. -/
lemma SmoothTorus.recast_deriv {n : ℕ} {θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : θ₁ = θ₂) (a : Fin n) (f : SmoothTorus n θ₁) :
    SmoothTorus.deriv a (SmoothTorus.recast h f) =
      SmoothTorus.recast h (SmoothTorus.deriv a f) := by
  ext k; simp

/-- Parameter recasting preserves the canonical tracial state $\tau$. -/
lemma SmoothTorus.recast_tr {n : ℕ} {θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : θ₁ = θ₂) (f : SmoothTorus n θ₁) :
    SmoothTorus.tr (SmoothTorus.recast h f) = SmoothTorus.tr f := rfl

/-- Entrywise parameter recast for smooth matrices along `θ₁ = θ₂`. -/
def smoothMatRecast {n m : ℕ} {θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ} (h : θ₁ = θ₂) :
    Matrix (Fin m) (Fin m) (SmoothTorus n θ₁) →ₐ[ℂ]
      Matrix (Fin m) (Fin m) (SmoothTorus n θ₂) where
  toFun M := M.map (SmoothTorus.recast h)
  map_one' := by
    ext i j k
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> rfl
  map_mul' X Y := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' X Y := by ext i j; simp
  commutes' c := by
    ext i j k
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply]
    split_ifs <;> simp

/-- Entrywise evaluation of `smoothMatRecast`. -/
@[simp] lemma smoothMatRecast_apply {n m : ℕ} {θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : θ₁ = θ₂) (M : Matrix (Fin m) (Fin m) (SmoothTorus n θ₁)) (i j : Fin m) :
    smoothMatRecast h M i j = SmoothTorus.recast h (M i j) := rfl

/-- Matrix parameter recasting preserves the full Chern character. -/
lemma smoothMatRecast_chernChar {n m : ℕ} {θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : θ₁ = θ₂) (M : Matrix (Fin m) (Fin m) (SmoothTorus n θ₁)) :
    ((SmoothTorus.smoothTraceAlg n θ₂).matrix m).chernChar (smoothMatRecast h M) =
      ((SmoothTorus.smoothTraceAlg n θ₁).matrix m).chernChar M := by
  refine SmoothTraceAlg.chernChar_map ((SmoothTorus.smoothTraceAlg n θ₁).matrix m)
    ((SmoothTorus.smoothTraceAlg n θ₂).matrix m) (smoothMatRecast h) ?_ ?_ M
  · intro a X
    refine Matrix.ext fun i j ↦ ?_
    simp only [SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv,
      smoothMatRecast_apply, SmoothTorus.recast_deriv]
  · intro X
    simp only [SmoothTraceAlg.matrix_tr_apply, SmoothTorus.smoothTraceAlg_tr,
      smoothMatRecast_apply, SmoothTorus.recast_coeff]

/-- Matrix parameter recasting preserves self-adjoint projections. -/
lemma smoothMatRecast_isStarProjection {n m : ℕ} {θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : θ₁ = θ₂) {M : Matrix (Fin m) (Fin m) (SmoothTorus n θ₁)}
    (hM : IsStarProjection M) : IsStarProjection (smoothMatRecast h M) := by
  refine ⟨?_, ?_⟩
  · change smoothMatRecast h M * smoothMatRecast h M = smoothMatRecast h M
    rw [← map_mul, hM.1.eq]
  · change (smoothMatRecast h M)ᴴ = smoothMatRecast h M
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.conjTranspose_apply, smoothMatRecast_apply, ← map_star]
    exact congrArg (SmoothTorus.recast h) (congrFun (congrFun hM.2.star_eq i) j)

/-- Applying a coordinate derivation $\delta_a$ increases the Schwartz weight order by at most
one: $\|\delta_a x\|_d \le \|x\|_{d + 1}$. -/
lemma SmoothTorus.wNorm_deriv_le {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (d : ℕ) (a : Fin n)
    (x : SmoothTorus n θ) : (SmoothTorus.deriv a x).wNorm d ≤ x.wNorm (d + 1) := by
  refine ((SmoothTorus.deriv a x).summable_weight d).tsum_le_tsum (fun k ↦ ?_)
    (x.summable_weight (d + 1))
  rw [SmoothTorus.deriv_coeff, norm_mul, Complex.norm_intCast]
  have ha : |(k a : ℝ)| ≤ 1 + (latLen k : ℝ) := by
    have habs : |(k a : ℝ)| = ((k a).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hle : ((k a).natAbs : ℝ) ≤ (latLen k : ℝ) := by exact_mod_cast natAbs_le_latLen k a
    linarith
  calc (1 + (latLen k : ℝ)) ^ d * (|(k a : ℝ)| * ‖x.coeff k‖)
      ≤ (1 + (latLen k : ℝ)) ^ d * ((1 + (latLen k : ℝ)) * ‖x.coeff k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (by positivity)
    _ = (1 + (latLen k : ℝ)) ^ (d + 1) * ‖x.coeff k‖ := by rw [pow_succ]; ring

/-- Subadditivity of the order-$d$ Schwartz weight norm over finite sums. -/
lemma SmoothTorus.wNorm_sum_le {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} {ι : Type*} (d : ℕ)
    (s : Finset ι) (h : ι → SmoothTorus n θ) :
    (∑ i ∈ s, h i).wNorm d ≤ ∑ i ∈ s, (h i).wNorm d := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (SmoothTorus.wNorm_add_le d _ _).trans (add_le_add le_rfl ih)

/-- Schwartz weight bound for the Moyal bidifferential operator:
$\|B_\theta(f, g)\|_d \le \pi (\sum_{a, b} |\theta_{ab}|) \|f\|_{d + 1} \|g\|_{d + 1}$. -/
lemma wNorm_moyalB_le {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (d : ℕ)
    (f g : SmoothTorus n (t • θ)) :
    ((SmoothTorus.smoothTraceAlg n (t • θ)).moyalB θ f g).wNorm d ≤
      Real.pi * (∑ a : Fin n, ∑ b : Fin n, |θ a b|) * f.wNorm (d + 1) * g.wNorm (d + 1) := by
  rw [SmoothTraceAlg.moyalB_def, SmoothTorus.wNorm_smul, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi * (∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) •
          (SmoothTorus.deriv a f * SmoothTorus.deriv b g)).wNorm d
      ≤ Real.pi * ∑ a : Fin n, (∑ b : Fin n, (θ a b : ℂ) •
          (SmoothTorus.deriv a f * SmoothTorus.deriv b g)).wNorm d :=
        mul_le_mul_of_nonneg_left (SmoothTorus.wNorm_sum_le d _ _) Real.pi_pos.le
    _ ≤ Real.pi * ∑ a : Fin n, ∑ b : Fin n,
          ((θ a b : ℂ) • (SmoothTorus.deriv a f * SmoothTorus.deriv b g)).wNorm d :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ SmoothTorus.wNorm_sum_le d _ _)
          Real.pi_pos.le
    _ ≤ Real.pi * ∑ a : Fin n, ∑ b : Fin n,
          |θ a b| * (f.wNorm (d + 1) * g.wNorm (d + 1)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum fun b _ ↦ ?_) Real.pi_pos.le
        rw [SmoothTorus.wNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (SmoothTorus.wNorm_mul_le d _ _).trans
          (mul_le_mul (SmoothTorus.wNorm_deriv_le d a f) (SmoothTorus.wNorm_deriv_le d b g)
            (SmoothTorus.wNorm_nonneg _ _) (SmoothTorus.wNorm_nonneg _ _))
    _ = Real.pi * (∑ a : Fin n, ∑ b : Fin n, |θ a b|) * f.wNorm (d + 1) * g.wNorm (d + 1) := by
        simp_rw [← Finset.sum_mul]; ring

/-- A scalar $C^1$ Moyal curve $t \mapsto f(t) \in \mathcal{A}_{t\theta}^\infty$ on $[0, 1]$ with
continuous Fourier coefficients on $[0, 1]$, differentiable on $(0, 1)$, and uniform Schwartz
weight bounds at every order $d \in \mathbb{N}$. -/
structure SmoothMoyalCurve (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) where
  /-- Value at parameter $t \in \mathbb{R}$. -/
  val : (t : ℝ) → SmoothTorus n (t • θ)
  /-- Derivative value at parameter $t \in \mathbb{R}$. -/
  derivVal : (t : ℝ) → SmoothTorus n (t • θ)
  /-- Continuity of each Fourier coefficient on $[0, 1]$. -/
  cont_coeff : ∀ k : Fin n → ℤ, ContinuousOn (fun t ↦ (val t).coeff k) (Set.Icc 0 1)
  /-- Differentiability of each Fourier coefficient on $(0, 1)$. -/
  hasDeriv_coeff : ∀ (k : Fin n → ℤ) {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
    HasDerivAt (fun u ↦ (val u).coeff k) ((derivVal t).coeff k) t
  /-- Uniform Schwartz weight bound on $[0, 1]$. -/
  val_bound : ∀ d : ℕ, ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (val t).wNorm d ≤ C
  /-- Uniform Schwartz weight bound for the derivative on $(0, 1)$. -/
  deriv_bound : ∀ d : ℕ, ∃ C : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (derivVal t).wNorm d ≤ C

namespace SmoothMoyalCurve

variable {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}

/-- Nonnegative uniform order-$d$ Schwartz weight bound for `f.val` on $[0, 1]$. -/
lemma val_bound_nonneg (f : SmoothMoyalCurve n θ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, (f.val t).wNorm d ≤ C := by
  obtain ⟨C, hC⟩ := f.val_bound d
  exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩

/-- Nonnegative uniform order-$d$ Schwartz weight bound for `f.derivVal` on $(0, 1)$. -/
lemma deriv_bound_nonneg (f : SmoothMoyalCurve n θ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, (f.derivVal t).wNorm d ≤ C := by
  obtain ⟨C, hC⟩ := f.deriv_bound d
  exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩

/-- Zero Moyal curve. -/
def zero : SmoothMoyalCurve n θ where
  val _ := 0
  derivVal _ := 0
  cont_coeff _ := continuousOn_const
  hasDeriv_coeff _ _ _ := hasDerivAt_const _ _
  val_bound _ := ⟨0, fun _ _ ↦ by simp⟩
  deriv_bound _ := ⟨0, fun _ _ ↦ by simp⟩

/-- Constant unit Moyal curve. -/
def one : SmoothMoyalCurve n θ where
  val _ := 1
  derivVal _ := 0
  cont_coeff _ := continuousOn_const
  hasDeriv_coeff _ _ _ := hasDerivAt_const _ _
  val_bound d := ⟨1, fun _ _ ↦ by
    rw [← SmoothTorus.basis_zero, SmoothTorus.wNorm_basis]
    simp⟩
  deriv_bound _ := ⟨0, fun _ _ ↦ by simp⟩

/-- Non-vacuity witness: for every dimension $n$ and deformation matrix $\theta$, there exists a
$C^1$ Moyal curve whose value at $t = 0$ is nonzero (witnessed by `SmoothMoyalCurve.one`). -/
theorem exists_val_ne_zero (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ f : SmoothMoyalCurve n θ, f.val 0 ≠ 0 :=
  ⟨one, fun h ↦ by
    have h0 : ((one (n := n) (θ := θ)).val 0).coeff 0 =
        (0 : SmoothTorus n ((0 : ℝ) • θ)).coeff 0 :=
      congrArg (fun x ↦ x.coeff 0) h
    simp [one] at h0⟩

/-- Pointwise sum of two $C^1$ Moyal curves. -/
def add (f g : SmoothMoyalCurve n θ) : SmoothMoyalCurve n θ where
  val t := f.val t + g.val t
  derivVal t := f.derivVal t + g.derivVal t
  cont_coeff k := (f.cont_coeff k).add (g.cont_coeff k)
  hasDeriv_coeff k _ ht :=
    HasDerivAt.fun_add (f.hasDeriv_coeff k ht) (g.hasDeriv_coeff k ht)
  val_bound d := by
    obtain ⟨Cf, hCf⟩ := f.val_bound d
    obtain ⟨Cg, hCg⟩ := g.val_bound d
    exact ⟨Cf + Cg, fun t ht ↦
      (SmoothTorus.wNorm_add_le d _ _).trans (add_le_add (hCf t ht) (hCg t ht))⟩
  deriv_bound d := by
    obtain ⟨Cf, hCf⟩ := f.deriv_bound d
    obtain ⟨Cg, hCg⟩ := g.deriv_bound d
    exact ⟨Cf + Cg, fun t ht ↦
      (SmoothTorus.wNorm_add_le d _ _).trans (add_le_add (hCf t ht) (hCg t ht))⟩

/-- Pointwise negation of a $C^1$ Moyal curve. -/
def neg (f : SmoothMoyalCurve n θ) : SmoothMoyalCurve n θ where
  val t := -f.val t
  derivVal t := -f.derivVal t
  cont_coeff k := (f.cont_coeff k).neg
  hasDeriv_coeff k _ ht := HasDerivAt.fun_neg (f.hasDeriv_coeff k ht)
  val_bound d := by
    obtain ⟨C, hC⟩ := f.val_bound d
    exact ⟨C, fun t ht ↦ by simpa only [SmoothTorus.wNorm_neg] using hC t ht⟩
  deriv_bound d := by
    obtain ⟨C, hC⟩ := f.deriv_bound d
    exact ⟨C, fun t ht ↦ by simpa only [SmoothTorus.wNorm_neg] using hC t ht⟩

/-- Pointwise difference of two $C^1$ Moyal curves. -/
def sub (f g : SmoothMoyalCurve n θ) : SmoothMoyalCurve n θ :=
  f.add g.neg

/-- Scalar multiple of a $C^1$ Moyal curve by a constant $c \in \mathbb{C}$. -/
def smul (c : ℂ) (f : SmoothMoyalCurve n θ) : SmoothMoyalCurve n θ where
  val t := c • f.val t
  derivVal t := c • f.derivVal t
  cont_coeff k := continuousOn_const.mul (f.cont_coeff k)
  hasDeriv_coeff k _ ht := (f.hasDeriv_coeff k ht).const_mul c
  val_bound d := by
    obtain ⟨C, _, hC⟩ := f.val_bound_nonneg d
    exact ⟨‖c‖ * C, fun t ht ↦ by
      rw [SmoothTorus.wNorm_smul]
      exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg c)⟩
  deriv_bound d := by
    obtain ⟨C, _, hC⟩ := f.deriv_bound_nonneg d
    exact ⟨‖c‖ * C, fun t ht ↦ by
      rw [SmoothTorus.wNorm_smul]
      exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg c)⟩

/-- Coordinate derivation $\delta_a$ applied pointwise along a $C^1$ Moyal curve. -/
noncomputable def coordDeriv (a : Fin n) (f : SmoothMoyalCurve n θ) : SmoothMoyalCurve n θ where
  val t := SmoothTorus.deriv a (f.val t)
  derivVal t := SmoothTorus.deriv a (f.derivVal t)
  cont_coeff k := by
    have hfun : (fun t ↦ (SmoothTorus.deriv a (f.val t)).coeff k) =
        fun t ↦ (k a : ℂ) * (f.val t).coeff k := by
      funext t; exact SmoothTorus.deriv_coeff a (f.val t) k
    rw [hfun]
    exact continuousOn_const.mul (f.cont_coeff k)
  hasDeriv_coeff k _ ht := by
    have hfun : (fun u ↦ (SmoothTorus.deriv a (f.val u)).coeff k) =
        fun u ↦ (k a : ℂ) * (f.val u).coeff k := by
      funext u; exact SmoothTorus.deriv_coeff a (f.val u) k
    rw [hfun, SmoothTorus.deriv_coeff]
    exact (f.hasDeriv_coeff k ht).const_mul (k a : ℂ)
  val_bound d := by
    obtain ⟨C, hC⟩ := f.val_bound (d + 1)
    exact ⟨C, fun t ht ↦ (SmoothTorus.wNorm_deriv_le d a (f.val t)).trans (hC t ht)⟩
  deriv_bound d := by
    obtain ⟨C, hC⟩ := f.deriv_bound (d + 1)
    exact ⟨C, fun t ht ↦ (SmoothTorus.wNorm_deriv_le d a (f.derivVal t)).trans (hC t ht)⟩

/-- Finite sum of $C^1$ Moyal curves over a finite index set. -/
noncomputable def finSum {ι : Type*} (s : Finset ι) (F : ι → SmoothMoyalCurve n θ) :
    SmoothMoyalCurve n θ where
  val t := ∑ i ∈ s, (F i).val t
  derivVal t := ∑ i ∈ s, (F i).derivVal t
  cont_coeff k := by
    have hfun : (fun t ↦ (∑ i ∈ s, (F i).val t).coeff k) =
        fun t ↦ ∑ i ∈ s, ((F i).val t).coeff k := by
      funext t; exact SmoothTorus.sum_coeff s (fun i ↦ (F i).val t) k
    rw [hfun]
    exact continuousOn_finsetSum s fun i _ ↦ (F i).cont_coeff k
  hasDeriv_coeff k _ ht := by
    have hfun : (fun u ↦ (∑ i ∈ s, (F i).val u).coeff k) =
        fun u ↦ ∑ i ∈ s, ((F i).val u).coeff k := by
      funext u; exact SmoothTorus.sum_coeff s (fun i ↦ (F i).val u) k
    rw [hfun, SmoothTorus.sum_coeff]
    exact HasDerivAt.fun_sum fun i _ ↦ (F i).hasDeriv_coeff k ht
  val_bound d := by
    choose C hC using fun i : ι ↦ (F i).val_bound_nonneg d
    exact ⟨∑ i ∈ s, C i, fun t ht ↦
      (SmoothTorus.wNorm_sum_le d s _).trans (Finset.sum_le_sum fun i _ ↦ (hC i).2 t ht)⟩
  deriv_bound d := by
    choose C hC using fun i : ι ↦ (F i).deriv_bound_nonneg d
    exact ⟨∑ i ∈ s, C i, fun t ht ↦
      (SmoothTorus.wNorm_sum_le d s _).trans (Finset.sum_le_sum fun i _ ↦ (hC i).2 t ht)⟩

/-- Construct a $C^1$ Moyal curve from finitely many $C^1$ Fourier modes supported in `S`. -/
noncomputable def ofFinset (S : Finset (Fin n → ℤ)) (a a' : (Fin n → ℤ) → ℝ → ℂ)
    (hcont : ∀ k ∈ S, ContinuousOn (a k) (Set.Icc 0 1))
    (hderiv : ∀ k ∈ S, ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (a k) (a' k t) t)
    (ha_bd : ∀ k ∈ S, ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a k t‖ ≤ C)
    (ha'_bd : ∀ k ∈ S, ∃ C : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖a' k t‖ ≤ C) :
    SmoothMoyalCurve n θ where
  val t := ∑ k ∈ S, a k t • SmoothTorus.basis k
  derivVal t := ∑ k ∈ S, a' k t • SmoothTorus.basis k
  cont_coeff j := by
    have hfun : (fun t ↦ (∑ k ∈ S, a k t • SmoothTorus.basis (θ := t • θ) k).coeff j) =
        fun t ↦ if j ∈ S then a j t else 0 := by
      funext t
      rw [SmoothTorus.sum_coeff]
      simp only [SmoothTorus.smul_coeff, SmoothTorus.basis_coeff, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    rw [hfun]
    split_ifs with hj
    · exact hcont j hj
    · exact continuousOn_const
  hasDeriv_coeff j t ht := by
    have hfun : (fun u ↦ (∑ k ∈ S, a k u • SmoothTorus.basis (θ := u • θ) k).coeff j) =
        fun u ↦ if j ∈ S then a j u else 0 := by
      funext u
      rw [SmoothTorus.sum_coeff]
      simp only [SmoothTorus.smul_coeff, SmoothTorus.basis_coeff, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have hval : (∑ k ∈ S, a' k t • SmoothTorus.basis (θ := t • θ) k).coeff j =
        if j ∈ S then a' j t else 0 := by
      rw [SmoothTorus.sum_coeff]
      simp only [SmoothTorus.smul_coeff, SmoothTorus.basis_coeff, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    rw [hfun, hval]
    split_ifs with hj
    · exact hderiv j hj t ht
    · exact hasDerivAt_const _ _
  val_bound d := by
    have hex : ∀ k : Fin n → ℤ, ∃ C : ℝ, 0 ≤ C ∧
        (k ∈ S → ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a k t‖ ≤ C) := fun k ↦ by
      by_cases hk : k ∈ S
      · obtain ⟨C, hC⟩ := ha_bd k hk
        exact ⟨max C 0, le_max_right _ _, fun _ t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h hk⟩
    choose C hC using hex
    refine ⟨∑ k ∈ S, C k * (1 + (latLen k : ℝ)) ^ d, fun t ht ↦ ?_⟩
    refine (SmoothTorus.wNorm_sum_le d S _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [SmoothTorus.wNorm_smul, SmoothTorus.wNorm_basis]
    exact mul_le_mul_of_nonneg_right ((hC k).2 hk t ht) (by positivity)
  deriv_bound d := by
    have hex : ∀ k : Fin n → ℤ, ∃ C : ℝ, 0 ≤ C ∧
        (k ∈ S → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖a' k t‖ ≤ C) := fun k ↦ by
      by_cases hk : k ∈ S
      · obtain ⟨C, hC⟩ := ha'_bd k hk
        exact ⟨max C 0, le_max_right _ _, fun _ t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h hk⟩
    choose C hC using hex
    refine ⟨∑ k ∈ S, C k * (1 + (latLen k : ℝ)) ^ d, fun t ht ↦ ?_⟩
    refine (SmoothTorus.wNorm_sum_le d S _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [SmoothTorus.wNorm_smul, SmoothTorus.wNorm_basis]
    exact mul_le_mul_of_nonneg_right ((hC k).2 hk t ht) (by positivity)

private lemma hasDerivAt_moyalPhase_smul (θ : Matrix (Fin n) (Fin n) ℝ)
    (j l : Fin n → ℤ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ moyalPhase (u • θ) j l)
      ((Real.pi * Complex.I * (skewForm θ j l : ℂ)) * moyalPhase (t • θ) j l) t := by
  have hfun : (fun u : ℝ ↦ moyalPhase (u • θ) j l) =
      fun u : ℝ ↦
        Complex.exp ((u : ℂ) * ((Real.pi : ℂ) * Complex.I * (skewForm θ j l : ℂ))) := by
    funext u
    rw [moyalPhase_def, skewForm_smul]
    congr 1; push_cast; ring
  rw [hfun]
  have hlin : HasDerivAt
      (fun u : ℝ ↦ (u : ℂ) * ((Real.pi : ℂ) * Complex.I * (skewForm θ j l : ℂ)))
      ((Real.pi : ℂ) * Complex.I * (skewForm θ j l : ℂ)) t := by
    have hof : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa using hof.mul_const ((Real.pi : ℂ) * Complex.I * (skewForm θ j l : ℂ))
  have hexp := hlin.cexp
  convert hexp using 1
  rw [mul_comm]
  congr 1
  rw [moyalPhase_def, skewForm_smul]
  congr 1; push_cast; ring

private lemma norm_skewForm_le {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (j l : Fin n → ℤ) :
    ‖(skewForm θ j l : ℂ)‖ ≤
      (∑ a : Fin n, ∑ b : Fin n, |θ a b|) * (1 + (latLen j : ℝ)) * (1 + (latLen l : ℝ)) := by
  rw [skewForm_eq_of_isAlternating hθ, Complex.norm_real, Real.norm_eq_abs]
  calc |∑ a : Fin n, ∑ b : Fin n, (j a : ℝ) * θ a b * (l b : ℝ)|
      ≤ ∑ a : Fin n, |∑ b : Fin n, (j a : ℝ) * θ a b * (l b : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin n, ∑ b : Fin n, |(j a : ℝ) * θ a b * (l b : ℝ)| :=
        Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin n, ∑ b : Fin n,
          |θ a b| * (1 + (latLen j : ℝ)) * (1 + (latLen l : ℝ)) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hja : |(j a : ℝ)| ≤ 1 + (latLen j : ℝ) := by
          have habs : |(j a : ℝ)| = ((j a).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have hle : ((j a).natAbs : ℝ) ≤ (latLen j : ℝ) := by
            exact_mod_cast natAbs_le_latLen j a
          linarith
        have hlb : |(l b : ℝ)| ≤ 1 + (latLen l : ℝ) := by
          have habs : |(l b : ℝ)| = ((l b).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have hle : ((l b).natAbs : ℝ) ≤ (latLen l : ℝ) := by
            exact_mod_cast natAbs_le_latLen l b
          linarith
        calc |(j a : ℝ)| * |θ a b| * |(l b : ℝ)|
            = |θ a b| * |(j a : ℝ)| * |(l b : ℝ)| := by ring
          _ ≤ |θ a b| * (1 + (latLen j : ℝ)) * (1 + (latLen l : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hja (abs_nonneg _)) hlb (abs_nonneg _)
                (by positivity)
    _ = (∑ a : Fin n, ∑ b : Fin n, |θ a b|) * (1 + (latLen j : ℝ)) * (1 + (latLen l : ℝ)) := by
        simp_rw [← Finset.sum_mul]

private lemma moyalB_coeff_eq {t : ℝ} (hθ : θ.IsAlternating)
    (f g : SmoothTorus n (t • θ)) (k : Fin n → ℤ) :
    ((SmoothTorus.smoothTraceAlg n (t • θ)).moyalB θ f g).coeff k =
      ∑' j : Fin n → ℤ,
        ((Real.pi : ℂ) * Complex.I * (skewForm θ j (k - j) : ℂ)) *
          moyalPhase (t • θ) j (k - j) * f.coeff j * g.coeff (k - j) := by
  rw [SmoothTraceAlg.moyalB_def, SmoothTorus.smul_coeff, SmoothTorus.sum_coeff]
  have hsum : ∀ a : Fin n,
      (∑ b : Fin n, (θ a b : ℂ) • (SmoothTorus.deriv a f * SmoothTorus.deriv b g)).coeff k =
      ∑' j : Fin n → ℤ, ∑ b : Fin n,
        (θ a b : ℂ) * moyalPhase (t • θ) j (k - j) *
          ((j a : ℂ) * f.coeff j) * (((k - j) b : ℂ) * g.coeff (k - j)) := fun a ↦ by
    rw [SmoothTorus.sum_coeff]
    have hterm : ∀ b : Fin n,
        ((θ a b : ℂ) • (SmoothTorus.deriv a f * SmoothTorus.deriv b g)).coeff k =
        ∑' j : Fin n → ℤ, (θ a b : ℂ) * moyalPhase (t • θ) j (k - j) *
          ((j a : ℂ) * f.coeff j) * (((k - j) b : ℂ) * g.coeff (k - j)) := fun b ↦ by
      rw [SmoothTorus.smul_coeff, SmoothTorus.mul_coeff, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      simp only [SmoothTorus.deriv_coeff]; ring
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum]
    intro b _
    refine ((SmoothTorus.summable_moyalTerm (SmoothTorus.deriv a f) (SmoothTorus.deriv b g) k
      ).of_norm.mul_left (θ a b : ℂ)).congr fun j ↦ ?_
    simp only [SmoothTorus.deriv_coeff]; ring
  simp only [SmoothTorus.smoothTraceAlg_deriv]
  simp_rw [hsum]
  rw [← Summable.tsum_finsetSum, ← tsum_mul_left]
  · refine tsum_congr fun j ↦ ?_
    rw [skewForm_eq_of_isAlternating hθ]
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · intro a _
    refine summable_sum fun b _ ↦ ?_
    refine ((SmoothTorus.summable_moyalTerm (SmoothTorus.deriv a f) (SmoothTorus.deriv b g) k
      ).of_norm.mul_left (θ a b : ℂ)).congr fun j ↦ ?_
    simp only [SmoothTorus.deriv_coeff]; ring

private lemma norm_moyalB_term_le {t : ℝ} (hθ : θ.IsAlternating)
    {f g : SmoothTorus n (t • θ)} {Cf1 Cg1 : ℝ}
    (hf1 : f.wNorm (2 * n + 1) ≤ Cf1) (hg1 : g.wNorm 1 ≤ Cg1) (k j : Fin n → ℤ) :
    ‖((Real.pi : ℂ) * Complex.I * (skewForm θ j (k - j) : ℂ)) *
      moyalPhase (t • θ) j (k - j) * f.coeff j * g.coeff (k - j)‖ ≤
      (Real.pi * (∑ a : Fin n, ∑ b : Fin n, |θ a b|) * Cf1 * Cg1) *
        ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by
  let Mθ : ℝ := ∑ a : Fin n, ∑ b : Fin n, |θ a b|
  have hMθ : 0 ≤ Mθ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpos : (0 : ℝ) < (1 + (latLen j : ℝ)) ^ (2 * n) := pow_pos (one_add_latLen_pos j) _
  have hCf10 : 0 ≤ Cf1 := (SmoothTorus.wNorm_nonneg _ _).trans hf1
  have hf1_le : (1 + (latLen j : ℝ)) * ‖f.coeff j‖ ≤
      Cf1 * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by
    rw [le_mul_inv_iff₀ hpos]
    have hw := (f.weight_mul_norm_coeff_le_wNorm (2 * n + 1) j).trans hf1
    rw [pow_succ] at hw
    linarith
  have hg1_le : (1 + (latLen (k - j) : ℝ)) * ‖g.coeff (k - j)‖ ≤ Cg1 := by
    simpa only [pow_one] using (g.weight_mul_norm_coeff_le_wNorm 1 (k - j)).trans hg1
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le, norm_moyalPhase]
  have hsk := norm_skewForm_le hθ j (k - j)
  rw [Complex.norm_real] at hsk
  calc Real.pi * ‖skewForm θ j (k - j)‖ * ‖f.coeff j‖ * ‖g.coeff (k - j)‖
      ≤ Real.pi * (Mθ * (1 + (latLen j : ℝ)) * (1 + (latLen (k - j) : ℝ))) *
          ‖f.coeff j‖ * ‖g.coeff (k - j)‖ := by gcongr
    _ = Real.pi * Mθ * ((1 + (latLen j : ℝ)) * ‖f.coeff j‖) *
          ((1 + (latLen (k - j) : ℝ)) * ‖g.coeff (k - j)‖) := by ring
    _ ≤ Real.pi * Mθ * (Cf1 * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹) * Cg1 := by gcongr
    _ = (Real.pi * Mθ * Cf1 * Cg1) * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by ring

/-- **Moyal Product Rule for $C^1$ Curves**: if $f, g$ are $C^1$ Moyal curves at parameter
$t \cdot \theta$ with $\theta$ alternating, then $t \mapsto f(t) \star_{t\theta} g(t)$ is a
$C^1$ Moyal curve with derivative $f'(t) \star_{t\theta} g(t) + f(t) \star_{t\theta} g'(t) +
B_\theta(f(t), g(t))$. -/
noncomputable def mul (hθ : θ.IsAlternating) (f g : SmoothMoyalCurve n θ) :
    SmoothMoyalCurve n θ where
  val t := f.val t * g.val t
  derivVal t := f.derivVal t * g.val t + f.val t * g.derivVal t +
    (SmoothTorus.smoothTraceAlg n (t • θ)).moyalB θ (f.val t) (g.val t)
  cont_coeff k := by
    obtain ⟨Cf, hCf0, hCf⟩ := f.val_bound_nonneg (2 * n)
    obtain ⟨Cg, hCg0, hCg⟩ := g.val_bound_nonneg 0
    have hterm_cont : ∀ j : Fin n → ℤ, ContinuousOn
        (fun t ↦ moyalPhase (t • θ) j (k - j) * (f.val t).coeff j * (g.val t).coeff (k - j))
        (Set.Icc 0 1) := fun j ↦
      ((continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_moyalPhase_smul θ j (k - j) t).continuousAt).continuousOn.mul
        (f.cont_coeff j)).mul (g.cont_coeff (k - j))
    have hu : Summable fun j : Fin n → ℤ ↦
        (Cf * Cg) * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ :=
      (summable_inv_one_add_latLen_pow n).mul_left (Cf * Cg)
    refine continuousOn_tsum hterm_cont hu fun j t ht ↦ ?_
    rw [norm_mul, norm_mul, norm_moyalPhase, one_mul]
    have hf_le : ‖(f.val t).coeff j‖ ≤ Cf * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by
      have hpos : (0 : ℝ) < (1 + (latLen j : ℝ)) ^ (2 * n) :=
        pow_pos (one_add_latLen_pos j) _
      rw [le_mul_inv_iff₀ hpos, mul_comm]
      exact ((f.val t).weight_mul_norm_coeff_le_wNorm (2 * n) j).trans (hCf t ht)
    have hg_le : ‖(g.val t).coeff (k - j)‖ ≤ Cg :=
      ((g.val t).norm_coeff_le_l1Norm (k - j)).trans (hCg t ht)
    calc ‖(f.val t).coeff j‖ * ‖(g.val t).coeff (k - j)‖
        ≤ (Cf * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹) * Cg :=
          mul_le_mul hf_le hg_le (norm_nonneg _) (by positivity)
      _ = (Cf * Cg) * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by ring
  hasDeriv_coeff k t ht := by
    obtain ⟨Cf, hCf0, hCf⟩ := f.val_bound_nonneg (2 * n)
    obtain ⟨Cf1, hCf10, hCf1⟩ := f.val_bound_nonneg (2 * n + 1)
    obtain ⟨Cf', hCf'0, hCf'⟩ := f.deriv_bound_nonneg (2 * n)
    obtain ⟨Cg, hCg0, hCg⟩ := g.val_bound_nonneg 0
    obtain ⟨Cg1, hCg10, hCg1⟩ := g.val_bound_nonneg 1
    obtain ⟨Cg', hCg'0, hCg'⟩ := g.deriv_bound_nonneg 0
    let Mθ : ℝ := ∑ a : Fin n, ∑ b : Fin n, |θ a b|
    let B : ℝ := Cf' * Cg + Cf * Cg' + Real.pi * Mθ * Cf1 * Cg1
    let gfun : (Fin n → ℤ) → ℝ → ℂ := fun j u ↦
      moyalPhase (u • θ) j (k - j) * (f.val u).coeff j * (g.val u).coeff (k - j)
    let g'fun : (Fin n → ℤ) → ℝ → ℂ := fun j u ↦
      moyalPhase (u • θ) j (k - j) * (f.derivVal u).coeff j * (g.val u).coeff (k - j) +
      moyalPhase (u • θ) j (k - j) * (f.val u).coeff j * (g.derivVal u).coeff (k - j) +
      ((Real.pi : ℂ) * Complex.I * (skewForm θ j (k - j) : ℂ)) *
        moyalPhase (u • θ) j (k - j) * (f.val u).coeff j * (g.val u).coeff (k - j)
    have hterm_deriv : ∀ j u, u ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt (gfun j) (g'fun j u) u := fun j u hu ↦ by
      have hprod := ((hasDerivAt_moyalPhase_smul θ j (k - j) u).fun_mul
        (f.hasDeriv_coeff j hu)).fun_mul (g.hasDeriv_coeff (k - j) hu)
      convert hprod using 1
      dsimp only [g'fun]; ring
    have hterm_bd : ∀ j u, u ∈ Set.Ioo (0 : ℝ) 1 →
        ‖g'fun j u‖ ≤ B * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := fun j u hu ↦ by
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hu
      have hpos : (0 : ℝ) < (1 + (latLen j : ℝ)) ^ (2 * n) :=
        pow_pos (one_add_latLen_pos j) _
      have hf_le : ‖(f.val u).coeff j‖ ≤ Cf * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by
        rw [le_mul_inv_iff₀ hpos, mul_comm]
        exact ((f.val u).weight_mul_norm_coeff_le_wNorm (2 * n) j).trans (hCf u hu_cc)
      have hf'_le : ‖(f.derivVal u).coeff j‖ ≤ Cf' * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by
        rw [le_mul_inv_iff₀ hpos, mul_comm]
        exact ((f.derivVal u).weight_mul_norm_coeff_le_wNorm (2 * n) j).trans (hCf' u hu)
      have hg_le : ‖(g.val u).coeff (k - j)‖ ≤ Cg :=
        ((g.val u).norm_coeff_le_l1Norm (k - j)).trans (hCg u hu_cc)
      have hg'_le : ‖(g.derivVal u).coeff (k - j)‖ ≤ Cg' :=
        ((g.derivVal u).norm_coeff_le_l1Norm (k - j)).trans (hCg' u hu)
      have hb1 : ‖moyalPhase (u • θ) j (k - j) * (f.derivVal u).coeff j *
          (g.val u).coeff (k - j)‖ ≤ (Cf' * Cg) * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by
        rw [norm_mul, norm_mul, norm_moyalPhase, one_mul]
        calc ‖(f.derivVal u).coeff j‖ * ‖(g.val u).coeff (k - j)‖
            ≤ (Cf' * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹) * Cg :=
              mul_le_mul hf'_le hg_le (norm_nonneg _) (by positivity)
          _ = (Cf' * Cg) * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by ring
      have hb2 : ‖moyalPhase (u • θ) j (k - j) * (f.val u).coeff j *
          (g.derivVal u).coeff (k - j)‖ ≤ (Cf * Cg') * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by
        rw [norm_mul, norm_mul, norm_moyalPhase, one_mul]
        calc ‖(f.val u).coeff j‖ * ‖(g.derivVal u).coeff (k - j)‖
            ≤ (Cf * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹) * Cg' :=
              mul_le_mul hf_le hg'_le (norm_nonneg _) (by positivity)
          _ = (Cf * Cg') * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by ring
      have hb3 := norm_moyalB_term_le hθ (hCf1 u hu_cc) (hCg1 u hu_cc) k j
      dsimp only [g'fun, B, Mθ]
      calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((Cf' * Cg) * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ +
              (Cf * Cg') * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹) +
              (Real.pi * Mθ * Cf1 * Cg1) * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ :=
            add_le_add (add_le_add hb1 hb2) hb3
        _ = (Cf' * Cg + Cf * Cg' + Real.pi * Mθ * Cf1 * Cg1) *
              ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ := by ring
    have hu : Summable fun j : Fin n → ℤ ↦ B * ((1 + (latLen j : ℝ)) ^ (2 * n))⁻¹ :=
      (summable_inv_one_add_latLen_pow n).mul_left B
    have h0_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hsum0 : Summable fun j : Fin n → ℤ ↦ gfun j (1 / 2) :=
      (SmoothTorus.summable_moyalTerm (f.val (1 / 2)) (g.val (1 / 2)) k).of_norm
    have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hterm_deriv hterm_bd h0_mem hsum0 ht
    convert hd using 1
    have hs1 : Summable fun j : Fin n → ℤ ↦
        moyalPhase (t • θ) j (k - j) * (f.derivVal t).coeff j * (g.val t).coeff (k - j) :=
      (SmoothTorus.summable_moyalTerm (f.derivVal t) (g.val t) k).of_norm
    have hs2 : Summable fun j : Fin n → ℤ ↦
        moyalPhase (t • θ) j (k - j) * (f.val t).coeff j * (g.derivVal t).coeff (k - j) :=
      (SmoothTorus.summable_moyalTerm (f.val t) (g.derivVal t) k).of_norm
    have hs3 : Summable fun j : Fin n → ℤ ↦
        ((Real.pi : ℂ) * Complex.I * (skewForm θ j (k - j) : ℂ)) *
          moyalPhase (t • θ) j (k - j) * (f.val t).coeff j * (g.val t).coeff (k - j) :=
      Summable.of_norm_bounded
        ((summable_inv_one_add_latLen_pow n).mul_left (Real.pi * Mθ * Cf1 * Cg1))
        fun j ↦ norm_moyalB_term_le hθ (hCf1 t (Set.Ioo_subset_Icc_self ht))
          (hCg1 t (Set.Ioo_subset_Icc_self ht)) k j
    dsimp only [g'fun]
    rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, SmoothTorus.add_coeff,
      SmoothTorus.add_coeff, SmoothTorus.mul_coeff, SmoothTorus.mul_coeff,
      moyalB_coeff_eq hθ (f.val t) (g.val t) k]
  val_bound d := by
    obtain ⟨Cf, hCf0, hCf⟩ := f.val_bound_nonneg d
    obtain ⟨Cg, _, hCg⟩ := g.val_bound_nonneg d
    exact ⟨Cf * Cg, fun t ht ↦ (SmoothTorus.wNorm_mul_le d _ _).trans
      (mul_le_mul (hCf t ht) (hCg t ht) (SmoothTorus.wNorm_nonneg _ _) hCf0)⟩
  deriv_bound d := by
    obtain ⟨Cf, hCf0, hCf⟩ := f.val_bound_nonneg d
    obtain ⟨Cf1, hCf10, hCf1⟩ := f.val_bound_nonneg (d + 1)
    obtain ⟨Cf', hCf'0, hCf'⟩ := f.deriv_bound_nonneg d
    obtain ⟨Cg, _, hCg⟩ := g.val_bound_nonneg d
    obtain ⟨Cg1, _, hCg1⟩ := g.val_bound_nonneg (d + 1)
    obtain ⟨Cg', _, hCg'⟩ := g.deriv_bound_nonneg d
    let Mθ : ℝ := ∑ a : Fin n, ∑ b : Fin n, |θ a b|
    have hMθ : 0 ≤ Mθ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨Cf' * Cg + Cf * Cg' + Real.pi * Mθ * Cf1 * Cg1, fun t ht ↦ ?_⟩
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have h1 : (f.derivVal t * g.val t).wNorm d ≤ Cf' * Cg :=
      (SmoothTorus.wNorm_mul_le d _ _).trans
        (mul_le_mul (hCf' t ht) (hCg t ht_cc) (SmoothTorus.wNorm_nonneg _ _) hCf'0)
    have h2 : (f.val t * g.derivVal t).wNorm d ≤ Cf * Cg' :=
      (SmoothTorus.wNorm_mul_le d _ _).trans
        (mul_le_mul (hCf t ht_cc) (hCg' t ht) (SmoothTorus.wNorm_nonneg _ _) hCf0)
    have h3 : ((SmoothTorus.smoothTraceAlg n (t • θ)).moyalB θ (f.val t) (g.val t)).wNorm d ≤
        Real.pi * Mθ * Cf1 * Cg1 :=
      (wNorm_moyalB_le d (f.val t) (g.val t)).trans (by
        have hpm : 0 ≤ Real.pi * Mθ := mul_nonneg Real.pi_pos.le hMθ
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hCf1 t ht_cc) hpm) (hCg1 t ht_cc)
          (SmoothTorus.wNorm_nonneg (d + 1) (g.val t)) (mul_nonneg hpm hCf10))
    exact (SmoothTorus.wNorm_add_le d _ _).trans
      (add_le_add ((SmoothTorus.wNorm_add_le d _ _).trans (add_le_add h1 h2)) h3)

end SmoothMoyalCurve

end ScalarMoyalCurve

/-! ### Section 2: Matrix $C^1$ Moyal Curves and Iterated Powers -/

section MatrixMoyalCurve

/-- An $m \times m$ matrix of scalar $C^1$ Moyal curves. -/
abbrev SmoothMatCurve (n m : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix (Fin m) (Fin m) (SmoothMoyalCurve n θ)

/-- Value matrix $F(t) \in M_m(\mathcal{A}_{t\theta}^\infty)$. -/
def matVal {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (F : SmoothMatCurve n m θ) (t : ℝ) :
    Matrix (Fin m) (Fin m) (SmoothTorus n (t • θ)) :=
  fun i j ↦ (F i j).val t

/-- Derivative matrix $F'(t) \in M_m(\mathcal{A}_{t\theta}^\infty)$. -/
def matDeriv {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (F : SmoothMatCurve n m θ) (t : ℝ) :
    Matrix (Fin m) (Fin m) (SmoothTorus n (t • θ)) :=
  fun i j ↦ (F i j).derivVal t

/-- Constant identity matrix curve $t \mapsto 1$. -/
def oneMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} : SmoothMatCurve n m θ :=
  fun i j ↦ if i = j then SmoothMoyalCurve.one else SmoothMoyalCurve.zero

/-- Fiber value of the constant identity matrix curve `oneMatCurve` is `1`. -/
lemma matVal_oneMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (t : ℝ) :
    matVal (oneMatCurve (n := n) (m := m) (θ := θ)) t = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [matVal, oneMatCurve, Matrix.one_apply]
  split_ifs <;> rfl

/-- Fiber derivative of the constant identity matrix curve `oneMatCurve` is `0`. -/
lemma matDeriv_oneMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (t : ℝ) :
    matDeriv (oneMatCurve (n := n) (m := m) (θ := θ)) t = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [matDeriv, oneMatCurve, Matrix.zero_apply]
  split_ifs <;> rfl

/-- Sum of two matrix $C^1$ Moyal curves. -/
def addMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (F G : SmoothMatCurve n m θ) : SmoothMatCurve n m θ :=
  fun i j ↦ (F i j).add (G i j)

/-- Fiber value of `addMatCurve F G` is the pointwise matrix sum. -/
lemma matVal_addMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (F G : SmoothMatCurve n m θ) (t : ℝ) :
    matVal (addMatCurve F G) t = matVal F t + matVal G t := rfl

/-- Fiber derivative of `addMatCurve F G` is the pointwise sum of derivatives. -/
lemma matDeriv_addMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (F G : SmoothMatCurve n m θ) (t : ℝ) :
    matDeriv (addMatCurve F G) t = matDeriv F t + matDeriv G t := rfl

/-- Difference of two matrix $C^1$ Moyal curves. -/
def subMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (F G : SmoothMatCurve n m θ) : SmoothMatCurve n m θ :=
  fun i j ↦ (F i j).sub (G i j)

/-- Fiber value of `subMatCurve F G` is the pointwise matrix difference. -/
lemma matVal_subMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (F G : SmoothMatCurve n m θ) (t : ℝ) :
    matVal (subMatCurve F G) t = matVal F t - matVal G t := rfl

/-- Fiber derivative of `subMatCurve F G` is the pointwise difference of derivatives. -/
lemma matDeriv_subMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (F G : SmoothMatCurve n m θ) (t : ℝ) :
    matDeriv (subMatCurve F G) t = matDeriv F t - matDeriv G t := rfl

/-- Constant scalar multiple of a matrix $C^1$ Moyal curve. -/
def smulMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (c : ℂ) (F : SmoothMatCurve n m θ) : SmoothMatCurve n m θ :=
  fun i j ↦ (F i j).smul c

/-- Fiber value of `smulMatCurve c F` is the scalar multiple `c • matVal F t`. -/
lemma matVal_smulMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (c : ℂ) (F : SmoothMatCurve n m θ) (t : ℝ) :
    matVal (smulMatCurve c F) t = c • matVal F t := rfl

/-- Fiber derivative of `smulMatCurve c F` is `c • matDeriv F t`. -/
lemma matDeriv_smulMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (c : ℂ) (F : SmoothMatCurve n m θ) (t : ℝ) :
    matDeriv (smulMatCurve c F) t = c • matDeriv F t := rfl

/-- Coordinate derivation $\delta_a$ applied entrywise to a matrix $C^1$ Moyal curve. -/
noncomputable def derivCoordMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (F : SmoothMatCurve n m θ) : SmoothMatCurve n m θ :=
  fun i j ↦ (F i j).coordDeriv a

/-- Fiber value of `derivCoordMatCurve a F` is the matrix coordinate derivation of
`matVal F t`. -/
lemma matVal_derivCoordMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (F : SmoothMatCurve n m θ) (t : ℝ) :
    matVal (derivCoordMatCurve a F) t =
      ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).deriv a (matVal F t) := rfl

/-- Fiber derivative of `derivCoordMatCurve a F` is the matrix coordinate derivation of
`matDeriv F t`. -/
lemma matDeriv_derivCoordMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (F : SmoothMatCurve n m θ) (t : ℝ) :
    matDeriv (derivCoordMatCurve a F) t =
      ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).deriv a (matDeriv F t) := rfl

/-- Moyal matrix product of two $C^1$ Moyal matrix curves. -/
noncomputable def mulMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (F G : SmoothMatCurve n m θ) : SmoothMatCurve n m θ :=
  fun i j ↦ SmoothMoyalCurve.finSum Finset.univ fun l ↦ (F i l).mul hθ (G l j)

/-- Fiber value of `mulMatCurve hθ F G` is the pointwise Moyal matrix product. -/
lemma matVal_mulMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (F G : SmoothMatCurve n m θ) (t : ℝ) :
    matVal (mulMatCurve hθ F G) t = matVal F t * matVal G t := rfl

/-- **Matrix Moyal Product Rule**: the derivative of `mulMatCurve hθ F G` at $t$ equals
$F'(t) G(t) + F(t) G'(t) + B_\theta(F(t), G(t))$. -/
lemma matDeriv_mulMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (F G : SmoothMatCurve n m θ) (t : ℝ) :
    matDeriv (mulMatCurve hθ F G) t =
      matDeriv F t * matVal G t + matVal F t * matDeriv G t +
        ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ (matVal F t) (matVal G t) := by
  refine Matrix.ext fun i j ↦ ?_
  change ∑ l : Fin m, ((F i l).derivVal t * (G l j).val t + (F i l).val t * (G l j).derivVal t +
      (SmoothTorus.smoothTraceAlg n (t • θ)).moyalB θ ((F i l).val t) ((G l j).val t)) = _
  simp only [Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply, matVal, matDeriv]
  congr 1
  simp only [SmoothTraceAlg.moyalB_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  rfl

/-- Iterated Moyal power curve $t \mapsto Z(t)^{\star_{t\theta} s}$. -/
noncomputable def powMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : SmoothMatCurve n m θ) : ℕ → SmoothMatCurve n m θ
  | 0 => oneMatCurve
  | s + 1 => mulMatCurve hθ (powMatCurve hθ Z s) Z

/-- Fiber value of the iterated Moyal power curve `powMatCurve hθ Z s` is `(matVal Z t) ^ s`. -/
lemma matVal_powMatCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : SmoothMatCurve n m θ) (t : ℝ) :
    ∀ s : ℕ, matVal (powMatCurve hθ Z s) t = (matVal Z t) ^ s
  | 0 => by rw [powMatCurve, matVal_oneMatCurve, pow_zero]
  | s + 1 => by rw [powMatCurve, matVal_mulMatCurve, matVal_powMatCurve hθ Z t s, pow_succ]

/-- **Unrolled Iterated Moyal Power Derivative**: expresses `matDeriv (powMatCurve hθ Z s) t` as
the sum of the classical Leibniz terms and the Moyal bidifferential correction terms. -/
lemma matDeriv_powMatCurve_eq {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : SmoothMatCurve n m θ) (t : ℝ) :
    ∀ s : ℕ, matDeriv (powMatCurve hθ Z s) t =
      (∑ u ∈ Finset.range s,
        (matVal Z t) ^ u * matDeriv Z t * (matVal Z t) ^ (s - 1 - u)) +
      (∑ u ∈ Finset.range s,
        ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ
          ((matVal Z t) ^ u) (matVal Z t) * (matVal Z t) ^ (s - 1 - u))
  | 0 => by simp [powMatCurve, matDeriv_oneMatCurve]
  | s + 1 => by
    rw [powMatCurve, matDeriv_mulMatCurve, matDeriv_powMatCurve_eq hθ Z t s,
      matVal_powMatCurve hθ Z t s, Matrix.add_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
    have h1 : ∑ u ∈ Finset.range s,
        (matVal Z t) ^ u * matDeriv Z t * (matVal Z t) ^ (s - 1 - u) * matVal Z t =
        ∑ u ∈ Finset.range s,
          (matVal Z t) ^ u * matDeriv Z t * (matVal Z t) ^ (s - u) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hus : u < s := Finset.mem_range.mp hu
      rw [Matrix.mul_assoc, ← pow_succ, show s - 1 - u + 1 = s - u by omega]
    have h2 : ∑ u ∈ Finset.range s,
        ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ
          ((matVal Z t) ^ u) (matVal Z t) * (matVal Z t) ^ (s - 1 - u) * matVal Z t =
        ∑ u ∈ Finset.range s,
          ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ
            ((matVal Z t) ^ u) (matVal Z t) * (matVal Z t) ^ (s - u) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hus : u < s := Finset.mem_range.mp hu
      rw [Matrix.mul_assoc, ← pow_succ, show s - 1 - u + 1 = s - u by omega]
    rw [h1, h2]
    abel

end MatrixMoyalCurve

end CStarAlgebra
