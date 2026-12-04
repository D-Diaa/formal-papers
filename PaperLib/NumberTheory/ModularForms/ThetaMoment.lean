module

public import PaperLib.NumberTheory.ModularForms.QuasiModular
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.LevelOne

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Dong--Mason Even-Moment Lattice Theta Transformation

For an even unimodular lattice $L$ in a finite-dimensional real inner product space $E$ of rank
$2k$ ($8 \mid 2k$) and any complexified vector $h \in \mathbb{C} \otimes_{\mathbb{R}} E$, this
module defines the $2j$-th lattice theta moment series `ZLattice.thetaMoment`, proves absolute
convergence on $\mathbb{H}$, establishes the $S$-inversion law via `ZLattice.thetaCoset_S_smul`,
differentiation at $u = 0$, and polynomial extension from $\mathbb{R}$ to $\mathbb{C}$, proves
$T$- and $T^{-1}$-invariance, and closes under $\mathrm{SL}_2(\mathbb{Z})$ multiplication via
`ModularForm.slAutomorphicDefect_mul`.

## Main declarations

- `ZLattice.complexBil`, `ZLattice.thetaMoment`, `ZLattice.summable_norm_thetaMoment`,
  `ZLattice.summable_thetaMoment`, `ZLattice.IsEven.thetaMoment_S_smul`,
  `ZLattice.IsEven.thetaMoment_T_smul`, `ZLattice.IsEven.thetaMoment_T_inv_smul`,
  `ZLattice.IsEven.thetaMoment_SL_smul`, `ZLattice.exists_complexBil_ne_zero`,
  `ZLattice.exists_complexBil_self_eq_zero`, `ZLattice.thetaMoment_span_sqrt_two_ne_zero`,
  `ZLattice.thetaMoment_orth_eq_zero`.
-/

public noncomputable section

namespace ZLattice

open Complex Module
open UpperHalfPlane hiding I
open scoped Real RealInnerProductSpace TensorProduct UpperHalfPlane MatrixGroups Topology

/-! ### 4. Dong–Mason Even-Moment Lattice Theta Transformation -/

section BilinearAndDefinition

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real inner product on `E` packaged as an `ℝ`-bilinear form. -/
noncomputable def realInnerBilinForm : LinearMap.BilinForm ℝ E where
  toFun x :=
    { toFun := fun y ↦ ⟪x, y⟫
      map_add' := inner_add_right x
      map_smul' := fun r y ↦ inner_smul_right x y r }
  map_add' x y := by ext z; simp [inner_add_left]
  map_smul' c x := by ext z; simp [inner_smul_left]

/-- Pointwise evaluation of `ZLattice.realInnerBilinForm`. -/
@[simp, grind =]
theorem realInnerBilinForm_apply (x y : E) :
    realInnerBilinForm E x y = ⟪x, y⟫ := by
  simp [realInnerBilinForm]

/-- Canonical $\mathbb{C}$-bilinear extension of the real inner product on `E` to the
complexification `ℂ ⊗[ℝ] E`. -/
noncomputable def complexBil : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] E) :=
  (realInnerBilinForm E).baseChange ℂ

/-- Defining formula for `ZLattice.complexBil`. -/
theorem complexBil_def :
    complexBil E = (realInnerBilinForm E).baseChange ℂ := by
  rw [complexBil]

/-- Evaluation of `ZLattice.complexBil` on pure tensors. -/
@[simp, grind =]
theorem complexBil_tmul (a b : ℂ) (x y : E) :
    complexBil E (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = a * b * (⟪x, y⟫ : ℂ) := by
  rw [complexBil, LinearMap.BilinForm.baseChange_tmul]
  simp [Complex.real_smul]
  ring

/-- Evaluation of `ZLattice.complexBil` on unit pure tensors `1 ⊗ₜ x` and `1 ⊗ₜ y`. -/
theorem complexBil_one_tmul (x y : E) :
    complexBil E (1 ⊗ₜ[ℝ] x) (1 ⊗ₜ[ℝ] y) = (⟪x, y⟫ : ℂ) := by
  simp

/-- Symmetry of `ZLattice.complexBil`. -/
theorem complexBil_symm (u v : ℂ ⊗[ℝ] E) : complexBil E u v = complexBil E v u := by
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y => simp [mul_comm, real_inner_comm]
    | add v₁ v₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

end BilinearAndDefinition

section MomentSeries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The $2j$-th lattice theta moment series
$\Theta_{L, j}(h; \tau) = \sum_{\alpha \in L} \langle h, \alpha \rangle^{2j}
\exp(\pi i \|\alpha\|^2 \tau)$
associated to a lattice $L \subset E$ and a complexified vector $h \in \mathbb{C} \otimes E$. -/
noncomputable def thetaMoment (L : Submodule ℤ E) (h : ℂ ⊗[ℝ] E) (j : ℕ) (τ : ℍ) : ℂ :=
  ∑' α : L, complexBil E h (1 ⊗ₜ[ℝ] (α : E)) ^ (2 * j) *
    cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ)

/-- Function-level defining formula for `ZLattice.thetaMoment`. -/
theorem thetaMoment_def (L : Submodule ℤ E) (h : ℂ ⊗[ℝ] E) (j : ℕ) :
    thetaMoment L h j = fun τ : ℍ ↦ ∑' α : L, complexBil E h (1 ⊗ₜ[ℝ] (α : E)) ^ (2 * j) *
      cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ) := by
  ext τ; rw [thetaMoment]

/-- Pointwise evaluation of `ZLattice.thetaMoment`. -/
theorem thetaMoment_apply (L : Submodule ℤ E) (h : ℂ ⊗[ℝ] E) (j : ℕ) (τ : ℍ) :
    thetaMoment L h j τ = ∑' α : L, complexBil E h (1 ⊗ₜ[ℝ] (α : E)) ^ (2 * j) *
      cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ) := by
  rw [thetaMoment]

/-- At $j = 0$, `ZLattice.thetaMoment` reduces to `ZLattice.thetaSeries`. -/
@[simp, grind =]
theorem thetaMoment_zero (L : Submodule ℤ E) (h : ℂ ⊗[ℝ] E) (τ : ℍ) :
    thetaMoment L h 0 τ = thetaSeries L τ := by
  simp [thetaMoment_apply, thetaSeries_apply]

/-- At $h = 0$ and $j \ge 1$, `ZLattice.thetaMoment` vanishes identically. -/
@[simp, grind =]
theorem thetaMoment_zero_vec (L : Submodule ℤ E) (j : ℕ) (τ : ℍ) :
    thetaMoment L 0 (j + 1) τ = 0 := by
  simp [thetaMoment_apply, zero_pow (by omega : 2 * (j + 1) ≠ 0)]

/-- Homogeneity of `ZLattice.thetaMoment` under complex scalar multiplication on `h`. -/
@[simp]
theorem thetaMoment_smul (L : Submodule ℤ E) (c : ℂ) (h : ℂ ⊗[ℝ] E) (j : ℕ) (τ : ℍ) :
    thetaMoment L (c • h) j τ = c ^ (2 * j) * thetaMoment L h j τ := by
  simp only [thetaMoment_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_pow, mul_assoc,
    tsum_mul_left]

/-- Evaluation of `ZLattice.thetaMoment` at a real pure tensor `1 ⊗ₜ v`. -/
theorem thetaMoment_one_tmul (L : Submodule ℤ E) (v : E) (j : ℕ) (τ : ℍ) :
    thetaMoment L (1 ⊗ₜ[ℝ] v) j τ = ∑' α : L, (⟪v, (α : E)⟫ : ℂ) ^ (2 * j) *
      cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ) := by
  simp [thetaMoment_apply]

private lemma norm_pow_mul_exp_le_exp {c D₀ : ℝ} (hc : 0 < c) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ m * Real.exp (D₀ * x) * Real.exp (-c * x ^ 2) ≤
      (1 + (m.factorial : ℝ) * (4 / c) ^ m) * Real.exp (D₀ ^ 2 / c) *
        Real.exp (-(c / 2) * x ^ 2) := by
  have h1 : (1 : ℝ) ≤ Real.exp (c / 4 * x ^ 2) := Real.one_le_exp (by positivity)
  have hfac := Real.pow_div_factorial_le_exp (c / 4 * x ^ 2) (by positivity) m
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : x ^ m ≤ (1 + (m.factorial : ℝ) * (4 / c) ^ m) * Real.exp (c / 4 * x ^ 2) := by
    have hx2 : x ^ (2 * m) ≤ (m.factorial : ℝ) * (4 / c) ^ m * Real.exp (c / 4 * x ^ 2) := by
      have hc4 : (4 / c) ^ m * (c / 4) ^ m = 1 := by
        rw [← mul_pow]; field_simp [hc.ne']; simp
      have hid : (c / 4 * x ^ 2) ^ m = (c / 4) ^ m * x ^ (2 * m) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 m]
      rw [hid] at hfac
      calc x ^ (2 * m)
          = (m.factorial : ℝ) * (4 / c) ^ m * ((c / 4) ^ m * x ^ (2 * m) / m.factorial) := by
            conv_lhs => rw [← one_mul (x ^ (2 * m)), ← hc4]
            field_simp [hm0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)
    have hxm : x ^ m ≤ 1 + x ^ (2 * m) := by
      rcases le_or_gt x 1 with hx1 | hx1
      · linarith [pow_le_one₀ (n := m) hx hx1, pow_nonneg hx (2 * m)]
      · linarith [pow_le_pow_right₀ hx1.le (show m ≤ 2 * m by omega)]
    linarith
  have hquad : D₀ * x ≤ D₀ ^ 2 / c + c / 4 * x ^ 2 := by
    have hmul : 0 ≤ (D₀ - c / 2 * x) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
    have hid : (D₀ - c / 2 * x) ^ 2 / c = D₀ ^ 2 / c - D₀ * x + c / 4 * x ^ 2 := by
      field_simp [hc.ne']; ring
    linarith
  have hexp : Real.exp (c / 4 * x ^ 2) * Real.exp (D₀ * x) * Real.exp (-c * x ^ 2) ≤
      Real.exp (D₀ ^ 2 / c) * Real.exp (-(c / 2) * x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc x ^ m * Real.exp (D₀ * x) * Real.exp (-c * x ^ 2)
      ≤ ((1 + (m.factorial : ℝ) * (4 / c) ^ m) * Real.exp (c / 4 * x ^ 2)) *
          Real.exp (D₀ * x) * Real.exp (-c * x ^ 2) := by gcongr
    _ = (1 + (m.factorial : ℝ) * (4 / c) ^ m) *
          (Real.exp (c / 4 * x ^ 2) * Real.exp (D₀ * x) * Real.exp (-c * x ^ 2)) := by ring
    _ ≤ (1 + (m.factorial : ℝ) * (4 / c) ^ m) *
          (Real.exp (D₀ ^ 2 / c) * Real.exp (-(c / 2) * x ^ 2)) := by gcongr
    _ = _ := by ring

private lemma summable_norm_pow_mul_exp_of_bound [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] {c A D₀ : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (m : ℕ) (f : L → ℝ)
    (hf0 : ∀ α : L, 0 ≤ f α)
    (hfle : ∀ α : L, f α ≤ A * ‖(α : E)‖ ^ m * Real.exp (D₀ * ‖(α : E)‖) *
      Real.exp (-c * ‖(α : E)‖ ^ 2)) :
    Summable f := by
  have hbase : Summable fun α : L ↦ Real.exp (-(c / 2) * ‖(0 : E) + (α : E)‖ ^ 2) :=
    summable_exp_neg_mul_norm_add_sq L (by positivity : 0 < c / 2) 0
  have hmaj : Summable fun α : L ↦
      (A * (1 + (m.factorial : ℝ) * (4 / c) ^ m) * Real.exp (D₀ ^ 2 / c)) *
        Real.exp (-(c / 2) * ‖(α : E)‖ ^ 2) := by
    simpa only [zero_add] using hbase.mul_left _
  refine hmaj.of_nonneg_of_le hf0 fun α ↦ ?_
  calc f α ≤ A * (‖(α : E)‖ ^ m * Real.exp (D₀ * ‖(α : E)‖) *
          Real.exp (-c * ‖(α : E)‖ ^ 2)) := by simpa [mul_assoc] using hfle α
    _ ≤ _ := by
        simpa [mul_assoc] using
          mul_le_mul_of_nonneg_left (norm_pow_mul_exp_le_exp hc m (norm_nonneg (α : E))) hA

private lemma summable_cexp_inner_bound [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (v : E) {w₀ : ℂ} {σ : ℍ} (m : ℕ) :
    Summable fun α : L ↦
      ‖w₀ * (⟪v, (α : E)⟫ : ℂ)‖ ^ m * ‖cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * σ)‖ *
        Real.exp ‖w₀ * (⟪v, (α : E)⟫ : ℂ)‖ := by
  refine summable_norm_pow_mul_exp_of_bound L (c := π * σ.im)
    (A := (‖w₀‖ * ‖v‖) ^ m) (D₀ := ‖w₀‖ * ‖v‖) (by positivity) (by positivity) m _
    (fun _ ↦ by positivity) fun α ↦ ?_
  have ha : ‖w₀ * (⟪v, (α : E)⟫ : ℂ)‖ ≤ (‖w₀‖ * ‖v‖) * ‖(α : E)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v (α : E)) (norm_nonneg w₀)
  have hc : ‖cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * σ)‖ = Real.exp (-(π * σ.im) * ‖(α : E)‖ ^ 2) := by
    rw [Complex.norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im]; congr 1; ring
  have hp := pow_le_pow_left₀ (norm_nonneg _) ha m
  rw [mul_pow] at hp
  have he := Real.exp_le_exp.mpr ha
  rw [hc]
  calc ‖w₀ * (⟪v, (α : E)⟫ : ℂ)‖ ^ m * Real.exp (-(π * σ.im) * ‖(α : E)‖ ^ 2) *
        Real.exp ‖w₀ * (⟪v, (α : E)⟫ : ℂ)‖
      ≤ (‖w₀‖ * ‖v‖) ^ m * ‖(α : E)‖ ^ m * Real.exp (-(π * σ.im) * ‖(α : E)‖ ^ 2) *
          Real.exp (‖w₀‖ * ‖v‖ * ‖(α : E)‖) := by gcongr
    _ = _ := by ring

private lemma exists_norm_complexBil_one_tmul_le (h : ℂ ⊗[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖complexBil E h (1 ⊗ₜ[ℝ] x)‖ ≤ C * ‖x‖ := by
  induction h using TensorProduct.inductionOn with
  | tmul a v =>
    refine ⟨‖a‖ * ‖v‖, by positivity, fun x ↦ ?_⟩
    rw [complexBil_tmul, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v x) (norm_nonneg a)
  | add h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, hC₁, hle₁⟩; rcases ih₂ with ⟨C₂, hC₂, hle₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
    rw [map_add, LinearMap.add_apply]
    exact (norm_add_le _ _).trans (by linarith [hle₁ x, hle₂ x])

/-- Absolute summability of `ZLattice.thetaMoment` on `ℍ`. -/
theorem summable_norm_thetaMoment [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (h : ℂ ⊗[ℝ] E) (j : ℕ) (τ : ℍ) :
    Summable fun α : L ↦
      ‖complexBil E h (1 ⊗ₜ[ℝ] (α : E)) ^ (2 * j) *
        cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ)‖ := by
  obtain ⟨C, hC0, hCle⟩ := exists_norm_complexBil_one_tmul_le h
  refine summable_norm_pow_mul_exp_of_bound L (c := π * τ.im) (A := C ^ (2 * j)) (D₀ := 0)
    (by positivity) (pow_nonneg hC0 _) (2 * j) _ (fun _ ↦ norm_nonneg _) fun α ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im,
    zero_mul, Real.exp_zero, mul_one]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hCle α) (2 * j)
  rw [mul_pow] at h1
  rw [show -(π * ‖(α : E)‖ ^ 2) * τ.im = -(π * τ.im) * ‖(α : E)‖ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Summability of `ZLattice.thetaMoment` on `ℍ`. -/
theorem summable_thetaMoment [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (h : ℂ ⊗[ℝ] E) (j : ℕ) (τ : ℍ) :
    Summable fun α : L ↦
      complexBil E h (1 ⊗ₜ[ℝ] (α : E)) ^ (2 * j) *
        cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ) :=
  (summable_norm_thetaMoment L h j τ).of_norm

end MomentSeries

section Transformations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma iteratedDeriv_cexp_const_mul (a c : ℂ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ c * cexp (a * t)) u = a ^ k * c * cexp (a * u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : ℝ ↦ c * cexp (a * t)) =
      fun t : ℝ ↦ a ^ k * c * cexp (a * t) from funext ih]
    exact (((hasDerivAt_id u).ofReal_comp.const_mul a).cexp.const_mul (a ^ k * c) |>.congr_deriv
      (by simp [pow_succ']; ring)).deriv

private lemma iteratedDeriv_tsum_cexp {ι : Type*} (a c : ι → ℂ)
    (hsum : ∀ k : ℕ, Summable fun i ↦ ‖a i‖ ^ k * ‖c i‖ * Real.exp ‖a i‖)
    (k : ℕ) {u : ℝ} (hu : u ∈ Metric.ball (0 : ℝ) 1) :
    iteratedDeriv k (fun t : ℝ ↦ ∑' i, c i * cexp (a i * t)) u =
      ∑' i, a i ^ k * c i * cexp (a i * u) := by
  have hstep : ∀ (m : ℕ) {x : ℝ}, x ∈ Metric.ball (0 : ℝ) 1 →
      HasDerivAt (fun t : ℝ ↦ ∑' i, a i ^ m * c i * cexp (a i * t))
        (∑' i, a i ^ (m + 1) * c i * cexp (a i * x)) x := by
    intro m x hx
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun i (t : ℝ) ↦ a i ^ m * c i * cexp (a i * t))
      (g' := fun i (t : ℝ) ↦ a i ^ (m + 1) * c i * cexp (a i * t))
      (hsum (m + 1)) Metric.isOpen_ball (convex_ball (0 : ℝ) 1).isPreconnected
      (fun i y _ ↦ (((hasDerivAt_id y).ofReal_comp.const_mul (a i)).cexp.const_mul
        (a i ^ m * c i)).congr_deriv (by simp [pow_succ']; ring))
      (fun i y hy ↦ ?_) (Metric.mem_ball_self one_pos) ?_ hx
    · have hre : (a i * (y : ℂ)).re ≤ ‖a i‖ := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        calc (a i).re * y ≤ |(a i).re| * |y| := le_abs_self _ |>.trans (by rw [abs_mul])
          _ ≤ ‖a i‖ * 1 := mul_le_mul (Complex.abs_re_le_norm _) (mem_ball_zero_iff.mp hy).le
              (abs_nonneg _) (norm_nonneg _)
          _ = ‖a i‖ := mul_one _
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
    · refine (hsum m).of_norm_bounded fun i ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp,
        show (a i * ((0 : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (norm_nonneg _))
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ ↦ ∑' i, c i * cexp (a i * t)) =ᶠ[𝓝 u]
        fun t : ℝ ↦ ∑' i, a i ^ k * c i * cexp (a i * t) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with t ht; exact ih ht
    rw [hev.deriv_eq]
    exact (hstep k hu).deriv

private lemma contDiff_tsum_cexp_I {ι : Type*} (b : ι → ℝ) (c : ι → ℂ)
    (hsum : ∀ k : ℕ, Summable fun i ↦ |b i| ^ k * ‖c i‖) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ∑' i, c i * cexp (I * (b i * t))) := by
  refine contDiff_tsum (𝕜 := ℝ) (N := (⊤ : ℕ∞))
    (f := fun i (t : ℝ) ↦ c i * cexp (I * ((b i : ℂ) * (t : ℂ))))
    (v := fun k i ↦ |b i| ^ k * ‖c i‖) (fun i ↦ contDiff_const.mul
      (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff)).cexp)
    (fun k _ ↦ hsum k) fun k i t _ ↦ ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hfun : (fun t : ℝ ↦ c i * cexp (I * ((b i : ℂ) * (t : ℂ)))) =
      fun t : ℝ ↦ c i * cexp ((I * (b i : ℂ)) * t) := by ext s; ring_nf
  rw [hfun, iteratedDeriv_cexp_const_mul, norm_mul, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  simp [Complex.mul_re]

private lemma iteratedDeriv_cexp_sq_succ_succ (A : ℂ) (m : ℕ) :
    iteratedDeriv (m + 2) (fun u : ℝ ↦ cexp (A * (u : ℂ) ^ 2)) 0 =
      ((m + 1 : ℕ) : ℂ) * (2 * A) * iteratedDeriv m (fun u : ℝ ↦ cexp (A * (u : ℂ) ^ 2)) 0 := by
  let F : ℝ → ℂ := fun u ↦ cexp (A * (u : ℂ) ^ 2)
  have hF_cd : ContDiff ℝ ⊤ F := (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).cexp
  have hg_cd : ContDiff ℝ ⊤ (fun u : ℝ ↦ (2 * A) * (u : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hd1f : deriv (fun u : ℝ ↦ 2 * A * (u : ℂ)) = fun _ ↦ 2 * A := by
    ext u; simpa using ((hasDerivAt_id u).ofReal_comp.const_mul (2 * A)).deriv
  have hderiv : deriv F = (fun u : ℝ ↦ 2 * A * (u : ℂ)) * F := by
    ext u
    have h1 : HasDerivAt (fun u : ℝ ↦ A * (u : ℂ) ^ 2) (2 * A * (u : ℂ)) u := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id u).ofReal_comp.pow 2).const_mul A
    exact (h1.cexp.congr_deriv (mul_comm _ _)).deriv
  rw [show m + 2 = (m + 1) + 1 by rfl, iteratedDeriv_succ', hderiv,
    iteratedDeriv_mul (hg_cd.contDiffAt.of_le le_top) (hF_cd.contDiffAt.of_le le_top),
    Finset.sum_range_succ']
  have h0 : ((m + 1).choose 0 : ℂ) * iteratedDeriv 0 (fun u : ℝ ↦ 2 * A * (u : ℂ)) 0 *
      iteratedDeriv (m + 1 - 0) F 0 = 0 := by simp
  have hd1 : iteratedDeriv 1 (fun u : ℝ ↦ 2 * A * (u : ℂ)) 0 = 2 * A := by
    rw [iteratedDeriv_one]; exact congrFun hd1f 0
  rw [h0, add_zero]
  cases m with
  | zero => rw [Finset.sum_range_one, hd1]; simp [F]
  | succ m =>
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range (m + 1),
        ((m + 1 + 1).choose (k + 2) : ℂ) *
          iteratedDeriv (k + 2) (fun u : ℝ ↦ 2 * A * (u : ℂ)) 0 *
          iteratedDeriv (m + 1 + 1 - (k + 2)) F 0 = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hd2 : iteratedDeriv (k + 2) (fun u : ℝ ↦ 2 * A * (u : ℂ)) 0 = 0 := by
        rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ', hd1f, iteratedDeriv_const]
        simp
      rw [hd2]; ring
    rw [hrest, zero_add, hd1, Nat.choose_one_right,
      show m + 1 + 1 - (0 + 1) = m + 1 by omega]

private lemma iteratedDeriv_cexp_sq_two_mul (A : ℂ) (r : ℕ) :
    iteratedDeriv (2 * r) (fun u : ℝ ↦ cexp (A * (u : ℂ) ^ 2)) 0 =
      ((2 * r).factorial : ℂ) / (r.factorial : ℂ) * A ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, iteratedDeriv_cexp_sq_succ_succ, ih]
    have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hfac1 : ((2 * r + 2).factorial : ℂ) =
        ((2 * r + 2 : ℕ) : ℂ) * ((2 * r + 1 : ℕ) : ℂ) * ((2 * r).factorial : ℂ) := by
      exact_mod_cast (by rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc] :
        (2 * r + 2).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial)
    have hfac2 : ((r + 1).factorial : ℂ) = ((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ r
    rw [hfac1, hfac2, pow_succ']; field_simp [hrf, hr1]; push_cast; ring

private lemma iteratedDeriv_cexp_sq_two_mul_add_one (A : ℂ) (r : ℕ) :
    iteratedDeriv (2 * r + 1) (fun u : ℝ ↦ cexp (A * (u : ℂ) ^ 2)) 0 = 0 := by
  induction r with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by rfl, iteratedDeriv_one]
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.pow 2).const_mul A |>.cexp).deriv
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, iteratedDeriv_cexp_sq_succ_succ, ih,
      mul_zero]

private lemma IsEven.thetaMoment_one_tmul_S_smul [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsEven L) (hU : IsUnimodular L) {k : ℕ}
    (hk : finrank ℝ E = 2 * k) (j : ℕ) (v : E) (τ : ℍ) :
    (τ : ℂ) ^ (-(2 * j + k : ℤ)) * thetaMoment L (1 ⊗ₜ[ℝ] v) j (ModularGroup.S • τ) =
      ∑ r ∈ Finset.range (j + 1),
        ((2 * j).factorial : ℂ) /
          ((r.factorial : ℂ) * ((2 * (j - r)).factorial : ℂ) * (2 : ℂ) ^ r) *
          ModularForm.slAutomorphicDefect ModularGroup.S τ ^ r * (‖v‖ ^ 2 : ℂ) ^ r *
          thetaMoment L (1 ⊗ₜ[ℝ] v) (j - r) τ := by
  borelize E
  have hIk : (-I) ^ k = 1 := by
    have h4k : 4 ∣ k := by have := hL.eight_dvd_finrank hU; omega
    obtain ⟨m, rfl⟩ := h4k
    rw [pow_mul, (by decide : Even 4).neg_pow, I_pow_four, one_pow]
  have hSτ : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp [inv_neg]
  have heq : ∀ u : ℝ,
      (∑' α : L, cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * ((ModularGroup.S • τ : ℍ) : ℂ)) *
        cexp (-2 * π * I * (τ : ℂ)⁻¹ * (⟪v, (α : E)⟫ : ℂ) * (u : ℂ))) =
      (τ : ℂ) ^ k * cexp (π * I * (‖v‖ ^ 2 : ℝ) * (τ : ℂ)⁻¹ * (u : ℂ) ^ 2) *
        (∑' α : L, cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ) *
          cexp (I * ((2 * π * (⟪v, (α : E)⟫ : ℂ)) * (u : ℂ)))) := by
    intro u
    have hcos := thetaCoset_S_smul L hk (u • v) τ
    rw [hU.covolume_eq_one, hIk, hU.dual_eq, one_mul, Complex.ofReal_one, inv_one, one_mul] at hcos
    have hsum_lhs : Summable fun α : L ↦
        cexp (π * I * (‖u • v + (α : E)‖ ^ 2 : ℝ) * ((ModularGroup.S • τ : ℍ) : ℂ)) := by
      simpa only [thetaCoset_apply] using summable_thetaCoset L (u • v) (ModularGroup.S • τ)
    have hmul_lhs := hsum_lhs.tsum_mul_left
      (cexp (π * I * (‖v‖ ^ 2 : ℝ) * (τ : ℂ)⁻¹ * (u : ℂ) ^ 2))
    rw [← thetaCoset_apply, hcos] at hmul_lhs
    have hcongr_lhs : (∑' α : L,
        cexp (π * I * (‖v‖ ^ 2 : ℝ) * (τ : ℂ)⁻¹ * (u : ℂ) ^ 2) *
          cexp (π * I * (‖u • v + (α : E)‖ ^ 2 : ℝ) * ((ModularGroup.S • τ : ℍ) : ℂ))) =
        (∑' α : L, cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * ((ModularGroup.S • τ : ℍ) : ℂ)) *
          cexp (-2 * π * I * (τ : ℂ)⁻¹ * (⟪v, (α : E)⟫ : ℂ) * (u : ℂ))) := by
      refine tsum_congr fun α ↦ ?_
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hnorm_sq : ‖u • v + (α : E)‖ ^ 2 =
          u ^ 2 * ‖v‖ ^ 2 + 2 * u * ⟪v, (α : E)⟫ + ‖(α : E)‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
        ring
      rw [hSτ, hnorm_sq]; push_cast; ring
    have hcongr_rhs : (∑' α : L, cexp (2 * π * I * ⟪u • v, (α : E)⟫) *
        cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ)) =
        (∑' α : L, cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ) *
          cexp (I * ((2 * π * (⟪v, (α : E)⟫ : ℂ)) * (u : ℂ)))) := by
      refine tsum_congr fun α ↦ ?_
      rw [real_inner_smul_left, mul_comm (cexp _)]
      congr 2; push_cast; ring
    rw [hcongr_lhs] at hmul_lhs
    rw [hmul_lhs, hcongr_rhs]; ring
  let aL : L → ℂ := fun α ↦ -2 * π * I * (τ : ℂ)⁻¹ * (⟪v, (α : E)⟫ : ℂ)
  let cL : L → ℂ := fun α ↦ cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * ((ModularGroup.S • τ : ℍ) : ℂ))
  let bR : L → ℝ := fun α ↦ 2 * π * ⟪v, (α : E)⟫
  let cR : L → ℂ := fun α ↦ cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * τ)
  have hsumL : ∀ m : ℕ, Summable fun α : L ↦ ‖aL α‖ ^ m * ‖cL α‖ * Real.exp ‖aL α‖ := fun m ↦ by
    simpa only [aL, cL, mul_assoc] using
      summable_cexp_inner_bound L v (w₀ := -2 * π * I * (τ : ℂ)⁻¹) (σ := ModularGroup.S • τ) m
  have hsumR_exp : ∀ m : ℕ, Summable fun α : L ↦
      ‖I * (bR α : ℂ)‖ ^ m * ‖cR α‖ * Real.exp ‖I * (bR α : ℂ)‖ := fun m ↦ by
    simpa only [bR, cR, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc,
      mul_left_comm (I : ℂ)] using summable_cexp_inner_bound L v (w₀ := 2 * π * I) (σ := τ) m
  have hsumR : ∀ m : ℕ, Summable fun α : L ↦ |bR α| ^ m * ‖cR α‖ := fun m ↦ by
    refine (hsumR_exp m).of_nonneg_of_le (fun _ ↦ by positivity) fun α ↦ ?_
    rw [show |bR α| = ‖I * (bR α : ℂ)‖ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (norm_nonneg _))
  let A : ℂ := π * I * (‖v‖ ^ 2 : ℝ) * (τ : ℂ)⁻¹
  let F₁ : ℝ → ℂ := fun u ↦ cexp (A * (u : ℂ) ^ 2)
  let F₂ : ℝ → ℂ := fun u ↦ ∑' α : L, cR α * cexp (I * ((bR α : ℂ) * (u : ℂ)))
  have hF₁_cd : ContDiff ℝ (⊤ : ℕ∞) F₁ :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).cexp.of_le le_top
  have hF₂_cd : ContDiff ℝ (⊤ : ℕ∞) F₂ := contDiff_tsum_cexp_I bR cR hsumR
  have hiter_eq : iteratedDeriv (2 * j) (fun t : ℝ ↦ ∑' α : L, cL α * cexp (aL α * t)) 0 =
      (τ : ℂ) ^ k * iteratedDeriv (2 * j) (F₁ * F₂) 0 := by
    have hfn : (fun t : ℝ ↦ ∑' α : L, cL α * cexp (aL α * t)) =
        fun t : ℝ ↦ (τ : ℂ) ^ k * (F₁ * F₂) t := funext fun t ↦ by
      simpa [aL, cL, A, F₁, F₂, bR, cR, mul_assoc] using heq t
    rw [hfn, iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_tsum_cexp aL cL hsumL (2 * j) (Metric.mem_ball_self one_pos),
    iteratedDeriv_mul (hF₁_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hF₂_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))] at hiter_eq
  have hL_eval : (∑' α : L, aL α ^ (2 * j) * cL α * cexp (aL α * (0 : ℝ))) =
      (2 * π * I) ^ (2 * j) * (τ : ℂ) ^ (-(2 * j : ℤ)) *
        thetaMoment L (1 ⊗ₜ[ℝ] v) j (ModularGroup.S • τ) := by
    rw [thetaMoment_one_tmul, ← tsum_mul_left]
    refine tsum_congr fun α ↦ ?_
    rw [show aL α * ((0 : ℝ) : ℂ) = 0 by simp, Complex.exp_zero, mul_one]
    have ha_pow : aL α ^ (2 * j) =
        (2 * π * I) ^ (2 * j) * (τ : ℂ) ^ (-(2 * j : ℤ)) * (⟪v, (α : E)⟫ : ℂ) ^ (2 * j) := by
      have ha_eq : aL α = (-1) * (2 * π * I) * (τ : ℂ)⁻¹ * (⟪v, (α : E)⟫ : ℂ) := by
        simp only [aL]; ring
      rw [ha_eq, mul_pow, mul_pow, mul_pow, (even_two_mul j).neg_one_pow, one_mul,
        inv_pow, ← zpow_natCast (τ : ℂ), ← zpow_neg]
      push_cast; rfl
    rw [ha_pow]; dsimp only [cL]; ring
  have hR_eval : ∀ m : ℕ, iteratedDeriv (2 * m) F₂ 0 =
      (2 * π * I) ^ (2 * m) * thetaMoment L (1 ⊗ₜ[ℝ] v) m τ := fun m ↦ by
    have hF₂' : F₂ = fun t : ℝ ↦ ∑' α : L, cR α * cexp ((I * (bR α : ℂ)) * t) := by
      ext t; simp [F₂, mul_assoc]
    rw [hF₂', iteratedDeriv_tsum_cexp (fun α ↦ I * (bR α : ℂ)) cR hsumR_exp (2 * m)
      (Metric.mem_ball_self one_pos), thetaMoment_one_tmul, ← tsum_mul_left]
    refine tsum_congr fun α ↦ ?_
    rw [show I * (bR α : ℂ) * ((0 : ℝ) : ℂ) = 0 by simp, Complex.exp_zero, mul_one,
      show I * (bR α : ℂ) = 2 * π * I * (⟪v, (α : E)⟫ : ℂ) by simp [bR]; ring, mul_pow]
    dsimp only [cR]; ring
  have hsum_collapse : (∑ p ∈ Finset.range (2 * j + 1),
      ((2 * j).choose p : ℂ) * iteratedDeriv p F₁ 0 * iteratedDeriv (2 * j - p) F₂ 0) =
      ∑ r ∈ Finset.range (j + 1),
        ((2 * j).choose (2 * r) : ℂ) * (((2 * r).factorial : ℂ) / (r.factorial : ℂ) * A ^ r) *
          ((2 * π * I) ^ (2 * (j - r)) * thetaMoment L (1 ⊗ₜ[ℝ] v) (j - r) τ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * j + 1)) Even]
    have hodd : ∑ p ∈ (Finset.range (2 * j + 1)).filter (fun p ↦ ¬ Even p),
        ((2 * j).choose p : ℂ) * iteratedDeriv p F₁ 0 * iteratedDeriv (2 * j - p) F₂ 0 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨r, rfl⟩ := (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hp).2)
      rw [iteratedDeriv_cexp_sq_two_mul_add_one A r]; ring
    rw [hodd, add_zero]
    symm
    refine Finset.sum_bij (fun r _ ↦ 2 * r)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
        exact ⟨by omega, even_two_mul r⟩)
      (fun _ _ _ _ hab ↦ by omega)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        obtain ⟨r, rfl⟩ := hp.2
        exact ⟨r, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun r hr ↦ by
        simp only [Finset.mem_range] at hr
        rw [iteratedDeriv_cexp_sq_two_mul A r, show 2 * j - 2 * r = 2 * (j - r) by omega,
          hR_eval (j - r)])
  rw [hL_eval, hsum_collapse] at hiter_eq
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have htau : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpow_tau : (τ : ℂ) ^ (-(2 * j + k : ℤ)) =
      (τ : ℂ) ^ (-(2 * j : ℤ)) * (τ : ℂ) ^ (-(k : ℤ)) := by
    rw [← zpow_add₀ htau]; congr 1; omega
  calc (τ : ℂ) ^ (-(2 * j + k : ℤ)) * thetaMoment L (1 ⊗ₜ[ℝ] v) j (ModularGroup.S • τ)
      = ((2 * π * I) ^ (2 * j) * (τ : ℂ) ^ k)⁻¹ *
          ((τ : ℂ) ^ k * ∑ r ∈ Finset.range (j + 1),
            ((2 * j).choose (2 * r) : ℂ) * (((2 * r).factorial : ℂ) / (r.factorial : ℂ) * A ^ r) *
              ((2 * π * I) ^ (2 * (j - r)) * thetaMoment L (1 ⊗ₜ[ℝ] v) (j - r) τ)) := by
        rw [← hiter_eq, hpow_tau, zpow_neg (τ : ℂ) k, zpow_natCast (τ : ℂ) k]
        field_simp [h2piI, htau]
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrj : r ≤ j := Finset.mem_range_succ_iff.mp hr
        have hch := Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 2 * j by omega)
        rw [show 2 * j - 2 * r = 2 * (j - r) by omega] at hch
        have hch_c : ((2 * j).choose (2 * r) : ℂ) * ((2 * r).factorial : ℂ) *
            ((2 * (j - r)).factorial : ℂ) = ((2 * j).factorial : ℂ) := by exact_mod_cast hch
        have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have h2jrf : ((2 * (j - r)).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hA_eq : A = (2 * π * I) ^ 2 * (2 : ℂ)⁻¹ *
            ModularForm.slAutomorphicDefect ModularGroup.S τ * (‖v‖ ^ 2 : ℂ) := by
          have hS_def : ModularForm.slAutomorphicDefect ModularGroup.S τ = (2 * π * I * τ)⁻¹ := by
            simp [ModularForm.slAutomorphicDefect_apply, ModularGroup.denom_S]; ring
          rw [hS_def]; dsimp only [A]
          have hI : (2 * (π : ℂ) * I) ^ 2 * (2 : ℂ)⁻¹ * (2 * (π : ℂ) * I * (τ : ℂ))⁻¹ =
              π * I * (τ : ℂ)⁻¹ := by
            calc (2 * (π : ℂ) * I) ^ 2 * (2 : ℂ)⁻¹ * (2 * (π : ℂ) * I * (τ : ℂ))⁻¹
                = (2 * (π : ℂ) * I) * ((2 * (π : ℂ) * I) * (2 * (π : ℂ) * I * (τ : ℂ))⁻¹) *
                    (2 : ℂ)⁻¹ := by ring
              _ = (2 * (π : ℂ) * I) * (τ : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by
                    congr 1; field_simp [h2piI, htau]
              _ = π * I * (τ : ℂ)⁻¹ := by ring
          rw [show (π : ℂ) * I * (‖v‖ ^ 2 : ℝ) * (τ : ℂ)⁻¹ =
              ((π : ℂ) * I * (τ : ℂ)⁻¹) * (‖v‖ ^ 2 : ℂ) by push_cast; ring, ← hI]
        have hAr : A ^ r = (2 * π * I) ^ (2 * r) * ((2 : ℂ) ^ r)⁻¹ *
            ModularForm.slAutomorphicDefect ModularGroup.S τ ^ r * (‖v‖ ^ 2 : ℂ) ^ r := by
          rw [hA_eq]; simp only [mul_pow, inv_pow, ← pow_mul]
        have hpow_2piI : (2 * π * I) ^ (2 * j) =
            (2 * π * I) ^ (2 * r) * (2 * π * I) ^ (2 * (j - r)) := by
          rw [← pow_add, show 2 * r + 2 * (j - r) = 2 * j by omega]
        have hch_div : ((2 * j).choose (2 * r) : ℂ) *
            (((2 * r).factorial : ℂ) / (r.factorial : ℂ)) =
            ((2 * j).factorial : ℂ) / ((r.factorial : ℂ) * ((2 * (j - r)).factorial : ℂ)) := by
          field_simp [hrf, h2jrf]
          linear_combination hch_c
        rw [hAr, hpow_2piI]
        have h2r : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
        calc ((2 * π * I) ^ (2 * r) * (2 * π * I) ^ (2 * (j - r)) * (τ : ℂ) ^ k)⁻¹ *
              ((τ : ℂ) ^ k *
                (((2 * j).choose (2 * r) : ℂ) *
                    (((2 * r).factorial : ℂ) / (r.factorial : ℂ) *
                      ((2 * π * I) ^ (2 * r) * ((2 : ℂ) ^ r)⁻¹ *
                        ModularForm.slAutomorphicDefect ModularGroup.S τ ^ r *
                        (‖v‖ ^ 2 : ℂ) ^ r)) *
                  ((2 * π * I) ^ (2 * (j - r)) * thetaMoment L (1 ⊗ₜ[ℝ] v) (j - r) τ)))
            = ((2 * j).choose (2 * r) : ℂ) * (((2 * r).factorial : ℂ) / (r.factorial : ℂ)) *
                ((2 : ℂ) ^ r)⁻¹ *
                ModularForm.slAutomorphicDefect ModularGroup.S τ ^ r * (‖v‖ ^ 2 : ℂ) ^ r *
                thetaMoment L (1 ⊗ₜ[ℝ] v) (j - r) τ := by
              field_simp [h2piI, htau, hrf, h2r]
          _ = _ := by
              rw [hch_div]; ring

private lemma exists_sum_smul_one_tmul {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (h : ℂ ⊗[ℝ] E) :
    ∃ z : Fin d → ℂ, h = ∑ i, z i • (1 ⊗ₜ[ℝ] b i) := by
  induction h using TensorProduct.inductionOn with
  | tmul c v =>
    refine ⟨fun i ↦ c * (b.repr v i : ℂ), ?_⟩
    conv_lhs => rw [(b.sum_repr v).symm]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc c ⊗ₜ[ℝ] ((b.repr v) i • b i)
        = (b.repr v i • c) ⊗ₜ[ℝ] b i := (TensorProduct.smul_tmul _ _ _).symm
      _ = (c * (b.repr v i : ℂ)) • (1 ⊗ₜ[ℝ] b i) := by
          rw [TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul, mul_one, mul_comm]
  | add h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨z₁, hz₁⟩; rcases ih₂ with ⟨z₂, hz₂⟩
    exact ⟨z₁ + z₂, by rw [hz₁, hz₂, ← Finset.sum_add_distrib]; simp [add_smul]⟩

/-- **$S$-inversion law for `ZLattice.thetaMoment`**: for an even unimodular lattice $L$ in a
real inner product space $E$ of dimension $2k$ ($8 \mid 2k$), any $h \in \mathbb{C} \otimes E$,
$j \in \mathbb{N}$, and $\tau \in \mathbb{H}$,
$\tau^{-(2j + k)} \Theta_{L, j}(h; -1/\tau) =
\sum_{r=0}^j \frac{(2j)!}{r!\,(2(j-r))!\,2^r} \Lambda_S(\tau)^r
\langle h, h \rangle^r \Theta_{L, j-r}(h; \tau)$. -/
theorem IsEven.thetaMoment_S_smul [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : IsEven L) (hU : IsUnimodular L) {k : ℕ} (hk : finrank ℝ E = 2 * k)
    (j : ℕ) (h : ℂ ⊗[ℝ] E) (τ : ℍ) :
    (τ : ℂ) ^ (-(2 * j + k : ℤ)) * thetaMoment L h j (ModularGroup.S • τ) =
      ∑ r ∈ Finset.range (j + 1),
        ((2 * j).factorial : ℂ) /
          ((r.factorial : ℂ) * ((2 * (j - r)).factorial : ℂ) * (2 : ℂ) ^ r) *
          ModularForm.slAutomorphicDefect ModularGroup.S τ ^ r * complexBil E h h ^ r *
          thetaMoment L h (j - r) τ := by
  let d : ℕ := finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  obtain ⟨z, rfl⟩ := exists_sum_smul_one_tmul b h
  let momPoly : ℕ → ℍ → MvPolynomial (Fin d) ℂ := fun m σ ↦
    ∑ p : Fin (2 * m) → Fin d,
      MvPolynomial.C (∑' α : L, (∏ l, (⟪b (p l), (α : E)⟫ : ℂ)) *
        cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * σ)) *
      ∏ l, MvPolynomial.X (p l)
  have hmom_eval : ∀ (m : ℕ) (σ : ℍ) (w : Fin d → ℂ),
      thetaMoment L (∑ i, w i • (1 ⊗ₜ[ℝ] b i)) m σ = MvPolynomial.eval w (momPoly m σ) := by
    intro m σ w
    rw [thetaMoment_apply]
    have hpow : ∀ α : L,
        complexBil E (∑ i, w i • (1 ⊗ₜ[ℝ] b i)) (1 ⊗ₜ[ℝ] (α : E)) ^ (2 * m) *
          cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * σ) =
        ∑ p : Fin (2 * m) → Fin d,
          (∏ l, w (p l)) * ((∏ l, (⟪b (p l), (α : E)⟫ : ℂ)) *
            cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * σ)) := fun α ↦ by
      have hbil : complexBil E (∑ i, w i • (1 ⊗ₜ[ℝ] b i)) (1 ⊗ₜ[ℝ] (α : E)) =
          ∑ i, w i * (⟪b i, (α : E)⟫ : ℂ) := by simp [map_sum, map_smul]
      rw [hbil, Fintype.sum_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.prod_mul_distrib]; ring
    simp_rw [hpow]
    have hsum_p : ∀ p : Fin (2 * m) → Fin d, Summable fun α : L ↦
        (∏ l, w (p l)) * ((∏ l, (⟪b (p l), (α : E)⟫ : ℂ)) *
          cexp (π * I * (‖(α : E)‖ ^ 2 : ℝ) * σ)) := fun p ↦ by
      let B : ℝ := ∏ l : Fin (2 * m), ‖b (p l)‖
      refine (summable_norm_pow_mul_exp_of_bound L (c := π * σ.im)
        (A := ‖∏ l, w (p l)‖ * B) (D₀ := 0) (by positivity)
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        (2 * m) _ (fun _ ↦ norm_nonneg _) fun α ↦ ?_).of_norm
      rw [norm_mul, norm_mul, Complex.norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im,
        zero_mul, Real.exp_zero, mul_one]
      have hprod : ‖∏ l : Fin (2 * m), (⟪b (p l), (α : E)⟫ : ℂ)‖ ≤ B * ‖(α : E)‖ ^ (2 * m) := by
        rw [norm_prod]
        calc ∏ l : Fin (2 * m), ‖(⟪b (p l), (α : E)⟫ : ℂ)‖
            ≤ ∏ l : Fin (2 * m), (‖b (p l)‖ * ‖(α : E)‖) :=
              Finset.prod_le_prod₀ (fun l _ ↦ norm_nonneg _) fun l _ ↦ by
                rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
          _ = B * ‖(α : E)‖ ^ (2 * m) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show -(π * ‖(α : E)‖ ^ 2) * σ.im = -(π * σ.im) * ‖(α : E)‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le) (norm_nonneg _) |>.trans_eq (by ring)
    rw [Summable.tsum_finsetSum (fun p _ ↦ hsum_p p)]
    simp only [tsum_mul_left, momPoly, map_sum, map_mul, map_prod, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  let bilPoly : MvPolynomial (Fin d) ℂ :=
    ∑ i : Fin d, ∑ l : Fin d, MvPolynomial.C (⟪b i, b l⟫ : ℂ) *
      MvPolynomial.X i * MvPolynomial.X l
  have hbil_eval : ∀ w : Fin d → ℂ,
      complexBil E (∑ i, w i • (1 ⊗ₜ[ℝ] b i)) (∑ i, w i • (1 ⊗ₜ[ℝ] b i)) =
        MvPolynomial.eval w bilPoly := fun w ↦ by
    simp only [bilPoly, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      complexBil_one_tmul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_comm (b l) (b i)]; ring
  let lhsPoly : MvPolynomial (Fin d) ℂ :=
    MvPolynomial.C ((τ : ℂ) ^ (-(2 * j + k : ℤ))) * momPoly j (ModularGroup.S • τ)
  let rhsPoly : MvPolynomial (Fin d) ℂ :=
    ∑ r ∈ Finset.range (j + 1),
      MvPolynomial.C (((2 * j).factorial : ℂ) /
        ((r.factorial : ℂ) * ((2 * (j - r)).factorial : ℂ) * (2 : ℂ) ^ r) *
        ModularForm.slAutomorphicDefect ModularGroup.S τ ^ r) *
      bilPoly ^ r * momPoly (j - r) τ
  have hpoly_eq : lhsPoly = rhsPoly := by
    refine MvPolynomial.funext_set (fun _ : Fin d ↦ Set.range ((↑) : ℝ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective) fun w hw ↦ ?_
    choose x hx using fun i ↦ hw i (Set.mem_univ i)
    let v : E := ∑ i, x i • b i
    have hv_tens : (∑ i, w i • ((1 : ℂ) ⊗ₜ[ℝ] b i)) = (1 : ℂ) ⊗ₜ[ℝ] v := by
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc w i • ((1 : ℂ) ⊗ₜ[ℝ] b i)
          = (x i • (1 : ℂ)) ⊗ₜ[ℝ] b i := by
              rw [← hx i, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Complex.real_smul,
                mul_one]
        _ = (1 : ℂ) ⊗ₜ[ℝ] (x i • b i) := TensorProduct.smul_tmul _ _ _
    have hbil_v : MvPolynomial.eval w bilPoly = (‖v‖ ^ 2 : ℂ) := by
      rw [← hbil_eval w, hv_tens, complexBil_one_tmul, real_inner_self_eq_norm_sq]
      push_cast; rfl
    simp only [lhsPoly, rhsPoly, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
      ← hmom_eval _ _ w, hv_tens, hbil_v]
    simpa only [mul_assoc] using hL.thetaMoment_one_tmul_S_smul hU hk j v τ
  simpa only [lhsPoly, rhsPoly, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
    ← hmom_eval _ _ z, ← hbil_eval z, mul_assoc] using congrArg (MvPolynomial.eval z) hpoly_eq

/-- **$T$-invariance of `ZLattice.thetaMoment`**: for an even lattice $L$ and any
$h \in \mathbb{C} \otimes E$, $j \in \mathbb{N}$, and $\tau \in \mathbb{H}$,
$\Theta_{L, j}(h; T \cdot \tau) = \Theta_{L, j}(h; \tau)$. -/
theorem IsEven.thetaMoment_T_smul {L : Submodule ℤ E} (hL : IsEven L) (h : ℂ ⊗[ℝ] E) (j : ℕ)
    (τ : ℍ) :
    thetaMoment L h j (ModularGroup.T • τ) = thetaMoment L h j τ := by
  rw [thetaMoment_apply, thetaMoment_apply, UpperHalfPlane.modular_T_smul]
  refine tsum_congr fun α ↦ ?_
  congr 1
  obtain ⟨m, hm⟩ := isEven_iff.mp hL (α : E) α.2
  rw [UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add, hm]
  have h1 : cexp (π * I * ((2 * m : ℤ) : ℂ) * (1 : ℂ)) = 1 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I m
  push_cast at h1 ⊢
  rw [h1, one_mul]

/-- **$T^{-1}$-invariance of `ZLattice.thetaMoment`**: for an even lattice $L$ and any
$h \in \mathbb{C} \otimes E$, $j \in \mathbb{N}$, and $\tau \in \mathbb{H}$,
$\Theta_{L, j}(h; T^{-1} \cdot \tau) = \Theta_{L, j}(h; \tau)$. -/
theorem IsEven.thetaMoment_T_inv_smul {L : Submodule ℤ E} (hL : IsEven L) (h : ℂ ⊗[ℝ] E) (j : ℕ)
    (τ : ℍ) :
    thetaMoment L h j (ModularGroup.T⁻¹ • τ) = thetaMoment L h j τ := by
  have hT := hL.thetaMoment_T_smul h j (ModularGroup.T⁻¹ • τ)
  rw [smul_inv_smul] at hT
  exact hT.symm

private lemma mem_submonoid_closure_S_T (γ : SL(2, ℤ)) :
    γ ∈ Submonoid.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
  let M := Submonoid.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ))
  have hS : ModularGroup.S ∈ M := Submonoid.subset_closure (by simp)
  have hT : ModularGroup.T ∈ M := Submonoid.subset_closure (by simp)
  have hS_inv : ModularGroup.S⁻¹ ∈ M := by
    have hpow : ModularGroup.S⁻¹ = ModularGroup.S ^ 3 :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ', TauCeti.ModularGroup.S_pow_four])
    rw [hpow]; exact pow_mem hS 3
  have hT_inv : ModularGroup.T⁻¹ ∈ M := by
    rw [← ModularGroup.T_S_rel]; simp only [smul_eq_mul]
    exact mul_mem hS (mul_mem hS (mul_mem hS (mul_mem hT (mul_mem hS (mul_mem hT hS)))))
  let H : Subgroup SL(2, ℤ) :=
    { carrier := { g | g ∈ M ∧ g⁻¹ ∈ M }
      one_mem' := ⟨one_mem M, by simp [one_mem M]⟩
      mul_mem' := fun ha hb ↦ ⟨mul_mem ha.1 hb.1, by rw [mul_inv_rev]; exact mul_mem hb.2 ha.2⟩
      inv_mem' := fun ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
  have hsub : Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨hS, hS_inv⟩
    · exact ⟨hT, hT_inv⟩
  have hγ : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]; trivial
  exact (hsub hγ).1

/-- **Dong–Mason even-moment theta transformation formula**: for an even unimodular lattice $L$
in a finite-dimensional real inner product space $E$ of dimension $2k$ ($8 \mid 2k$), any
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$, $j \in \mathbb{N}$, $h \in \mathbb{C} \otimes E$, and
$\tau \in \mathbb{H}$,
$\mathrm{denom}(\gamma, \tau)^{-(2j + k)} \Theta_{L, j}(h; \gamma \cdot \tau) =
\sum_{r=0}^j \frac{(2j)!}{r!\,(2(j-r))!\,2^r} \Lambda_\gamma(\tau)^r
\langle h, h \rangle^r \Theta_{L, j-r}(h; \tau)$. -/
theorem IsEven.thetaMoment_SL_smul [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : IsEven L) (hU : IsUnimodular L) {k : ℕ} (hk : finrank ℝ E = 2 * k)
    (γ : SL(2, ℤ)) (j : ℕ) (h : ℂ ⊗[ℝ] E) (τ : ℍ) :
    denom γ τ ^ (-(2 * j + k : ℤ)) * thetaMoment L h j (γ • τ) =
      ∑ r ∈ Finset.range (j + 1),
        ((2 * j).factorial : ℂ) /
          ((r.factorial : ℂ) * ((2 * (j - r)).factorial : ℂ) * (2 : ℂ) ^ r) *
          ModularForm.slAutomorphicDefect γ τ ^ r * complexBil E h h ^ r *
          thetaMoment L h (j - r) τ := by
  have hγ := mem_submonoid_closure_S_T γ
  induction hγ using Submonoid.closure_induction generalizing j τ with
  | mem g hg =>
    rcases hg with rfl | rfl
    · simpa only [ModularGroup.denom_S] using hL.thetaMoment_S_smul hU hk j h τ
    · have hdenT : denom ModularGroup.T τ = 1 := by simp [denom, ModularGroup.coe_T]
      have hlamT : ModularForm.slAutomorphicDefect ModularGroup.T τ = 0 := by
        simp [ModularForm.slAutomorphicDefect_apply]
      rw [hdenT, one_zpow, one_mul, hL.thetaMoment_T_smul, hlamT, Finset.sum_range_succ']
      simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  | one =>
    have hden1 : denom (1 : SL(2, ℤ)) τ = 1 := by simp
    have hlam1 : ModularForm.slAutomorphicDefect (1 : SL(2, ℤ)) τ = 0 := by simp
    rw [hden1, one_zpow, one_mul, one_smul, hlam1, Finset.sum_range_succ']
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  | mul γ₁ γ₂ _ _ ih₁ ih₂ =>
    rw [mul_smul]
    have hcoe : ((γ₁ * γ₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) =
        (γ₁ : GL (Fin 2) ℝ) * (γ₂ : GL (Fin 2) ℝ) := by simp
    have hcoc : denom ((γ₁ * γ₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ =
        denom (γ₁ : GL (Fin 2) ℝ) ((γ₂ • τ : ℍ) : ℂ) * denom (γ₂ : GL (Fin 2) ℝ) τ := by
      have h := UpperHalfPlane.denom_cocycle_σ (γ₁ : GL (Fin 2) ℝ) (γ₂ : GL (Fin 2) ℝ) τ
      simpa [UpperHalfPlane.σ, hcoe] using h
    have hden2 : denom γ₂ τ ≠ 0 := denom_ne_zero γ₂ τ
    have hlam_mul : ModularForm.slAutomorphicDefect (γ₁ * γ₂) τ =
        denom γ₂ τ ^ (-2 : ℤ) * ModularForm.slAutomorphicDefect γ₁ (γ₂ • τ) +
          ModularForm.slAutomorphicDefect γ₂ τ := by
      simpa only [Pi.add_apply, ModularForm.SL_slash_apply, mul_comm] using
        congrFun (ModularForm.slAutomorphicDefect_mul γ₁ γ₂) τ
    rw [hcoc, mul_zpow, mul_assoc, mul_left_comm, ih₁ j (γ₂ • τ), Finset.mul_sum]
    let f : ℕ → ℕ → ℂ := fun r₁ r₂ ↦
      ((2 * j).factorial : ℂ) /
        ((r₁.factorial : ℂ) * (r₂.factorial : ℂ) * ((2 * (j - (r₁ + r₂))).factorial : ℂ) *
          (2 : ℂ) ^ (r₁ + r₂)) *
        (denom γ₂ τ ^ (-2 : ℤ) * ModularForm.slAutomorphicDefect γ₁ (γ₂ • τ)) ^ r₁ *
        ModularForm.slAutomorphicDefect γ₂ τ ^ r₂ *
        complexBil E h h ^ (r₁ + r₂) * thetaMoment L h (j - (r₁ + r₂)) τ
    have hexpand : ∑ r₁ ∈ Finset.range (j + 1),
        denom γ₂ τ ^ (-(2 * j + k : ℤ)) *
          (((2 * j).factorial : ℂ) /
            ((r₁.factorial : ℂ) * ((2 * (j - r₁)).factorial : ℂ) * (2 : ℂ) ^ r₁) *
            ModularForm.slAutomorphicDefect γ₁ (γ₂ • τ) ^ r₁ * complexBil E h h ^ r₁ *
            thetaMoment L h (j - r₁) (γ₂ • τ)) =
        ∑ r₁ ∈ Finset.range (j + 1), ∑ r₂ ∈ Finset.range (j - r₁ + 1), f r₁ r₂ := by
      refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
      have hr₁j : r₁ ≤ j := Finset.mem_range_succ_iff.mp hr₁
      have hzsplit : denom γ₂ τ ^ (-(2 * j + k : ℤ)) =
          denom γ₂ τ ^ (-(2 * r₁ : ℤ)) * denom γ₂ τ ^ (-(2 * ((j - r₁ : ℕ) : ℤ) + k)) := by
        rw [← zpow_add₀ hden2]; congr 1; omega
      have hzpow : (denom γ₂ τ ^ (-2 : ℤ)) ^ r₁ = denom γ₂ τ ^ (-(2 * r₁ : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1
      rw [hzsplit, show denom γ₂ τ ^ (-(2 * r₁ : ℤ)) *
          denom γ₂ τ ^ (-(2 * ((j - r₁ : ℕ) : ℤ) + k)) *
          (((2 * j).factorial : ℂ) /
            ((r₁.factorial : ℂ) * ((2 * (j - r₁)).factorial : ℂ) * (2 : ℂ) ^ r₁) *
            ModularForm.slAutomorphicDefect γ₁ (γ₂ • τ) ^ r₁ * complexBil E h h ^ r₁ *
            thetaMoment L h (j - r₁) (γ₂ • τ)) =
          ((2 * j).factorial : ℂ) /
            ((r₁.factorial : ℂ) * ((2 * (j - r₁)).factorial : ℂ) * (2 : ℂ) ^ r₁) *
            (denom γ₂ τ ^ (-2 : ℤ) * ModularForm.slAutomorphicDefect γ₁ (γ₂ • τ)) ^ r₁ *
            complexBil E h h ^ r₁ *
            (denom γ₂ τ ^ (-(2 * ((j - r₁ : ℕ) : ℤ) + k)) *
              thetaMoment L h (j - r₁) (γ₂ • τ)) by
        rw [mul_pow, hzpow]; ring]
      rw [ih₂ (j - r₁) τ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      have hfac_mid : ((2 * (j - r₁)).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_r₁ : (r₁.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r₁)
      have hfac_r₂ : (r₂.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r₂)
      have hfac_rem : ((2 * (j - (r₁ + r₂))).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp only [f]
      rw [pow_add (2 : ℂ) r₁ r₂, pow_add (complexBil E h h) r₁ r₂, Nat.sub_sub]
      field_simp [hfac_mid, hfac_r₁, hfac_r₂, hfac_rem]
    have hdiag : (∑ r₁ ∈ Finset.range (j + 1), ∑ r₂ ∈ Finset.range (j - r₁ + 1), f r₁ r₂) =
        ∑ r ∈ Finset.range (j + 1), ∑ r₁ ∈ Finset.range (r + 1), f r₁ (r - r₁) := by
      have h1 : (∑ r₁ ∈ Finset.range (j + 1), ∑ r₂ ∈ Finset.range (j - r₁ + 1), f r₁ r₂) =
          ∑ p ∈ (Finset.range (j + 1)).sigma (fun r₁ ↦ Finset.range (j - r₁ + 1)),
            f p.1 p.2 := Finset.sum_sigma' _ _ _
      have h2 : (∑ r ∈ Finset.range (j + 1), ∑ r₁ ∈ Finset.range (r + 1), f r₁ (r - r₁)) =
          ∑ q ∈ (Finset.range (j + 1)).sigma (fun r ↦ Finset.range (r + 1)),
            f q.2 (q.1 - q.2) := Finset.sum_sigma' _ _ _
      rw [h1, h2]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
          exact ⟨by omega, by omega⟩)
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at ha hb
          have h1 : a.1 = b.1 := congrArg Sigma.snd hab
          have h2 : a.1 + a.2 = b.1 + b.2 := congrArg Sigma.fst hab
          exact Sigma.ext h1 (heq_of_eq (by omega)))
        (fun q hq ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          exact ⟨⟨q.2, q.1 - q.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
            Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          dsimp; rw [Nat.add_sub_cancel_left])
    rw [hexpand, hdiag]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≤ j := Finset.mem_range_succ_iff.mp hr
    rw [hlam_mul, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    have hr₁r : r₁ ≤ r := Finset.mem_range_succ_iff.mp hr₁
    have hch_c : (r.choose r₁ : ℂ) * (r₁.factorial : ℂ) * ((r - r₁).factorial : ℂ) =
        (r.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr₁r
    have hfac_r : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hfac_r₁ : (r₁.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r₁)
    have hfac_rr₁ : ((r - r₁).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_rem : ((2 * (j - r)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2r : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
    have hmul_c : ((2 * j).factorial : ℂ) /
          ((r₁.factorial : ℂ) * ((r - r₁).factorial : ℂ) *
            ((2 * (j - r)).factorial : ℂ) * (2 : ℂ) ^ r) =
        ((2 * j).factorial : ℂ) /
          ((r.factorial : ℂ) * ((2 * (j - r)).factorial : ℂ) * (2 : ℂ) ^ r) *
          (r.choose r₁ : ℂ) := by
      field_simp [hfac_r, hfac_r₁, hfac_rr₁, hfac_rem, h2r]
      linear_combination -((2 * j).factorial : ℂ) * hch_c
    dsimp only [f]
    rw [Nat.add_sub_cancel' hr₁r, hmul_c]
    ring

end Transformations

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

/-- Positive witness for `ZLattice.complexBil` on the nontrivial space `ℝ`. -/
theorem exists_complexBil_ne_zero : ∃ u v : ℂ ⊗[ℝ] ℝ, complexBil ℝ u v ≠ 0 :=
  ⟨1 ⊗ₜ[ℝ] 1, 1 ⊗ₜ[ℝ] 1, by simp⟩

/-- Vanishing witness for `ZLattice.complexBil` at a nonzero isotropic vector in
`ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_complexBil_self_eq_zero :
    ∃ u : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ complexBil _ u u = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 2) := (1 : ℂ) ⊗ₜ[ℝ] e₀ + I ⊗ₜ[ℝ] e₁
  have h00 : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have h11 : ⟪e₁, e₁⟫ = 1 := by simp [e₁]
  have h01 : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have h10 : ⟪e₁, e₀⟫ = 0 := (real_inner_comm e₀ e₁).trans h01
  have hne : complexBil _ u (1 ⊗ₜ[ℝ] e₀) ≠ 0 := by
    simp only [u, map_add, LinearMap.add_apply, h00, complexBil_tmul, h10]; norm_num
  refine ⟨u, fun hu ↦ hne (by simp [hu]), ?_⟩
  simp only [u, map_add, LinearMap.add_apply, complexBil_tmul, h00, h01, h10, h11,
    Complex.ofReal_one, Complex.ofReal_zero]
  linear_combination I_sq

/-- Positive witness for `ZLattice.thetaMoment` on the even lattice `√2 ℤ ⊂ ℝ` at `τ = i`. -/
theorem thetaMoment_span_sqrt_two_ne_zero (j : ℕ) :
    thetaMoment (Submodule.span ℤ {(√2 : ℝ)}) (1 ⊗ₜ[ℝ] (1 : ℝ)) j UpperHalfPlane.I ≠ 0 := by
  let L : Submodule ℤ ℝ := Submodule.span ℤ {(√2 : ℝ)}
  let f : L → ℝ := fun α ↦ (α : ℝ) ^ (2 * j) * Real.exp (-π * (α : ℝ) ^ 2)
  have hterm : ∀ α : L, complexBil ℝ (1 ⊗ₜ[ℝ] (1 : ℝ)) (1 ⊗ₜ[ℝ] (α : ℝ)) ^ (2 * j) *
      cexp (π * I * (‖(α : ℝ)‖ ^ 2 : ℝ) * UpperHalfPlane.I) = (f α : ℂ) := fun α ↦ by
    have hexp : cexp (π * I * (‖(α : ℝ)‖ ^ 2 : ℝ) * UpperHalfPlane.I) =
        (Real.exp (-π * (α : ℝ) ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      rw [UpperHalfPlane.coe_I, Real.norm_eq_abs, sq_abs]
      push_cast; linear_combination (π : ℂ) * ((α : ℝ) : ℂ) ^ 2 * I_sq
    simp only [complexBil_one_tmul, RCLike.inner_apply, conj_trivial, mul_one, hexp, f]
    push_cast; rfl
  have hsumR : Summable f := Complex.summable_ofReal.mp ((@summable_thetaMoment ℝ _ _ _ L
    isEven_span_sqrt_two.discreteTopology (1 ⊗ₜ[ℝ] (1 : ℝ)) j UpperHalfPlane.I).congr hterm)
  have hpos : 0 < ∑' α : L, f α := hsumR.tsum_pos
    (fun α ↦ mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) j) (Real.exp_pos _).le)
    ⟨√2, Submodule.subset_span rfl⟩
    (mul_pos (pow_pos (Real.sqrt_pos.mpr two_pos) _) (Real.exp_pos _))
  rw [thetaMoment_apply]; simp_rw [hterm, ← Complex.ofReal_tsum]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Vanishing witness for `ZLattice.thetaMoment` with a nonzero lattice and nonzero orthogonal
vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem thetaMoment_orth_eq_zero (j : ℕ) (τ : ℍ) :
    thetaMoment (Submodule.span ℤ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (1 ⊗ₜ[ℝ] EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (j + 1) τ = 0 := by
  rw [thetaMoment_apply, tsum_congr (g := fun _ ↦ (0 : ℂ)) fun α ↦ ?_, tsum_zero]
  obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp α.2
  have h0 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), (α : _)⟫ = 0 := by
    rw [← hn, EuclideanSpace.inner_single_left]; simp
  simp [h0, zero_pow (by omega : 2 * (j + 1) ≠ 0)]

end NonVacuity

end ZLattice

end
