module

public import PaperLib.Analysis.EllipticPDE.LognormalWellPosed
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Smooth Parametric Dependence and Mixed Derivative Bounds for Lognormal Elliptic PDEs

This module formalizes smooth (`ContDiff ℝ ⊤`) parametric dependence and the sharp first-order
mixed parametric partial derivative estimate of Kuo, Schwab, and Sloan (2012) and Graham, Kuo,
Nichols, Scheichl, Schwab, and Sloan (2015, *Numer. Math.* 131, 329–368, Theorem 14) for
divergence-form linear elliptic equations `-∇ · (a(x; y) ∇u(x; y)) = f` with lognormal diffusion
coefficients `a(x; y) = exp(∑_{j=1}^s y_j ψ_j(x))` on `H^1_0(Ω)` (`TauCeti.W1p0 volume Omega 2`),
together with a concrete non-degenerate instantiation on the open square `(-1, 1)^2 ⊆ ℝ^2`, proved
under standard Lean axioms.

## Main declarations

- `EllipticPDE.contDiff_lognormalDirichletForm`, `EllipticPDE.contDiff_lognormalSolution`,
  `EllipticPDE.contDiff_lognormalQoI`: smooth (`ContDiff ℝ ⊤`) parametric dependence in operator,
  `H^1_0(Ω)`, and scalar norms.
- `EllipticPDE.abs_mixedPartialDeriv_lognormalQoI_le`,
  `EllipticPDE.abs_mixedPartialDeriv_lognormalQoI_le_of_strongDual`: sharp
  `(|u|! / (log 2)^{|u|}) (∏_{j ∈ u} b_j) M_f M_𝒢 ∏_j exp(b_j |y_j|)` bound on first-order mixed
  partial derivatives and its `StrongDual`-norm corollary.
- `EllipticPDE.openUnitSquare2D`, `EllipticPDE.openUnitSquare2D_subset_slab`,
  `EllipticPDE.exists_nontrivial_lognormalQoI_openUnitSquare2D`: concrete non-degenerate witness on
  the open square `(-1, 1)^2 ⊆ ℝ^2`.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private local instance instEllipticPDENormedAddCommGroupW1p0 {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} :
    NormedAddCommGroup (TauCeti.W1p0 volume Omega 2) := TauCeti.W1p0.instNormedAddCommGroup

private local instance instEllipticPDENormedSpaceW1p0 {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} :
    NormedSpace ℝ (TauCeti.W1p0 volume Omega 2) :=
  (TauCeti.W1p0.instInnerProductSpace (mu := volume) (Omega := Omega)).toNormedSpace

private local instance instEllipticPDENormedAddCommGroupLpDual {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    NormedAddCommGroup (Lp E 2 μ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

private local instance instEllipticPDENormedSpaceLpDual {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    NormedSpace ℝ (Lp E 2 μ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private local instance instEllipticPDENormedAddCommGroupLpBilin {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    NormedAddCommGroup (Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance instEllipticPDENormedSpaceLpBilin {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    NormedSpace ℝ (Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private local instance instEllipticPDENormedAddCommGroupW1p0Dual {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} :
    NormedAddCommGroup (TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance instEllipticPDENormedSpaceW1p0Dual {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} :
    NormedSpace ℝ (TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- `NormedAddCommGroup` on continuous bilinear forms over `TauCeti.W1p0 volume Omega 2`. -/
local instance instEllipticPDENormedAddCommGroupW1p0Bilin {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} :
    NormedAddCommGroup (TauCeti.W1p0 volume Omega 2 →L[ℝ] TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- `NormedSpace ℝ` on continuous bilinear forms over `TauCeti.W1p0 volume Omega 2`. -/
local instance instEllipticPDENormedSpaceW1p0Bilin {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} :
    @NormedSpace ℝ (TauCeti.W1p0 volume Omega 2 →L[ℝ] TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ)
      _ instEllipticPDENormedAddCommGroupW1p0Bilin.toSeminormedAddCommGroup :=
  ContinuousLinearMap.toNormedSpace

/-! ### Weighted `L^2` bilinear forms and analytic power series infrastructure -/

section WeightedL2Infrastructure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private def IsBddMeas (μ : Measure α) (g : α → ℝ) : Prop :=
  AEStronglyMeasurable g μ ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |g x| ≤ M

private lemma isBddMeas_const (c : ℝ) : IsBddMeas μ (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, |c|, abs_nonneg c, ae_of_all _ fun _ ↦ le_rfl⟩

private lemma IsBddMeas.congr {g₁ g₂ : α → ℝ} (h₁ : IsBddMeas μ g₁) (h : ∀ x, g₁ x = g₂ x) :
    IsBddMeas μ g₂ := by rwa [← funext h]

private lemma IsBddMeas.add {g₁ g₂ : α → ℝ} (h₁ : IsBddMeas μ g₁) (h₂ : IsBddMeas μ g₂) :
    IsBddMeas μ (fun x ↦ g₁ x + g₂ x) :=
  ⟨h₁.1.add h₂.1, h₁.2.choose + h₂.2.choose, add_nonneg h₁.2.choose_spec.1 h₂.2.choose_spec.1,
    (h₁.2.choose_spec.2.and h₂.2.choose_spec.2).mono fun _ hx ↦
      (abs_add_le _ _).trans (add_le_add hx.1 hx.2)⟩

private lemma IsBddMeas.sub {g₁ g₂ : α → ℝ} (h₁ : IsBddMeas μ g₁) (h₂ : IsBddMeas μ g₂) :
    IsBddMeas μ (fun x ↦ g₁ x - g₂ x) :=
  ⟨h₁.1.sub h₂.1, h₁.2.choose + h₂.2.choose, add_nonneg h₁.2.choose_spec.1 h₂.2.choose_spec.1,
    (h₁.2.choose_spec.2.and h₂.2.choose_spec.2).mono fun _ hx ↦
      (abs_sub _ _).trans (add_le_add hx.1 hx.2)⟩

private lemma IsBddMeas.smul (c : ℝ) {g : α → ℝ} (hg : IsBddMeas μ g) :
    IsBddMeas μ (fun x ↦ c * g x) :=
  ⟨hg.1.const_mul c, |c| * hg.2.choose, mul_nonneg (abs_nonneg c) hg.2.choose_spec.1,
    hg.2.choose_spec.2.mono fun _ hx ↦
      (abs_mul c _).trans_le (mul_le_mul_of_nonneg_left hx (abs_nonneg c))⟩

private lemma IsBddMeas.mul {g₁ g₂ : α → ℝ} (h₁ : IsBddMeas μ g₁) (h₂ : IsBddMeas μ g₂) :
    IsBddMeas μ (fun x ↦ g₁ x * g₂ x) :=
  ⟨h₁.1.mul h₂.1, h₁.2.choose * h₂.2.choose, mul_nonneg h₁.2.choose_spec.1 h₂.2.choose_spec.1,
    (h₁.2.choose_spec.2.and h₂.2.choose_spec.2).mono fun _ hx ↦
      (abs_mul _ _).trans_le (mul_le_mul hx.1 hx.2 (abs_nonneg _) h₁.2.choose_spec.1)⟩

private lemma isBddMeas_finset_sum {ι : Type*} (s : Finset ι) {g : ι → α → ℝ}
    (hg : ∀ i, IsBddMeas μ (g i)) : IsBddMeas μ (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isBddMeas_const 0
  | insert a _ ha ih =>
    exact ((hg a).add ih).congr fun x ↦ (Finset.sum_insert (f := fun i ↦ g i x) ha).symm

private lemma isBddMeas_finset_prod {ι : Type*} (s : Finset ι) {g : ι → α → ℝ}
    (hg : ∀ i, IsBddMeas μ (g i)) : IsBddMeas μ (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isBddMeas_const 1
  | insert a _ ha ih =>
    exact ((hg a).mul ih).congr fun x ↦ (Finset.prod_insert (f := fun i ↦ g i x) ha).symm

private lemma IsBddMeas.integrable_mul {g f : α → ℝ} (hg : IsBddMeas μ g) (hf : Integrable f μ) :
    Integrable (fun x ↦ g x * f x) μ := by
  rcases hg with ⟨hm, M, _, hb⟩
  refine (hf.norm.const_mul M).mono' (hm.mul hf.aestronglyMeasurable) (hb.mono fun x hx ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma abs_integral_mul_inner_l2_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_bdd : ∀ᵐ x ∂μ, |g x| ≤ M) (U V : Lp E 2 μ) :
    |∫ x, g x * ⟪U x, V x⟫_ℝ ∂μ| ≤ M * (‖U‖ * ‖V‖) := by
  have hint : Integrable (fun x ↦ M * (‖U x‖ * ‖V x‖)) μ :=
    (((Lp.memLp U).norm).integrable_mul ((Lp.memLp V).norm)).const_mul M
  calc |∫ x, g x * ⟪U x, V x⟫_ℝ ∂μ|
      ≤ ∫ x, M * (‖U x‖ * ‖V x‖) ∂μ := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hint (hg_bdd.mono fun x hx ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul hx (norm_inner_le_norm _ _) (norm_nonneg _) hM
    _ = M * ∫ x, ‖U x‖ * ‖V x‖ ∂μ := integral_const_mul M _
    _ ≤ M * (‖U‖ * ‖V‖) := by
        set u_n : Lp ℝ 2 μ := (Lp.memLp U).norm.toLp (fun x ↦ ‖U x‖)
        set v_n : Lp ℝ 2 μ := (Lp.memLp V).norm.toLp (fun x ↦ ‖V x‖)
        have heq : ∫ x, ‖U x‖ * ‖V x‖ ∂μ = ⟪u_n, v_n⟫_ℝ := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp U).norm.coeFn_toLp, (Lp.memLp V).norm.coeFn_toLp] with x hu hv
          rw [hu, hv, RCLike.inner_apply, conj_trivial, mul_comm]
        have hnu : ‖u_n‖ = ‖U‖ := by
          rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable U), ← Lp.norm_def]
        have hnv : ‖v_n‖ = ‖V‖ := by
          rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable V), ← Lp.norm_def]
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans ((abs_real_inner_le_norm u_n v_n).trans_eq (by rw [hnu, hnv]))) hM

private def weightedL2Form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : α → ℝ) (hg : IsBddMeas μ g) : Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun U V ↦ ∫ x, g x * ⟪U x, V x⟫_ℝ ∂μ)
      (fun U₁ U₂ V ↦ by
        rw [← integral_add (hg.integrable_mul (L2.integrable_inner U₁ V))
          (hg.integrable_mul (L2.integrable_inner U₂ V))]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add U₁ U₂] with x hx
        rw [hx, Pi.add_apply, inner_add_left, mul_add])
      (fun c U V ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c U] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_left]; ring)
      (fun U V₁ V₂ ↦ by
        rw [← integral_add (hg.integrable_mul (L2.integrable_inner U V₁))
          (hg.integrable_mul (L2.integrable_inner U V₂))]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add V₁ V₂] with x hx
        rw [hx, Pi.add_apply, inner_add_right, mul_add])
      (fun c U V ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c V] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_right]; ring))
    hg.2.choose fun U V ↦ by
      rw [Real.norm_eq_abs, mul_assoc]
      exact abs_integral_mul_inner_l2_le hg.2.choose_spec.1 hg.2.choose_spec.2 U V

private lemma weightedL2Form_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : α → ℝ) (hg : IsBddMeas μ g) (U V : Lp E 2 μ) :
    weightedL2Form (E := E) g hg U V = ∫ x, g x * ⟪U x, V x⟫_ℝ ∂μ := rfl

private lemma norm_weightedL2Form_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : α → ℝ} (hg : IsBddMeas μ g) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ᵐ x ∂μ, |g x| ≤ M) :
    ‖weightedL2Form (E := E) g hg‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound₂ _ hM fun U V ↦ by
    rw [weightedL2Form_apply, Real.norm_eq_abs, mul_assoc]
    exact abs_integral_mul_inner_l2_le hM hbdd U V

private lemma weightedL2Form_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g₁ g₂ : α → ℝ} (hg₁ : IsBddMeas μ g₁) (hg₂ : IsBddMeas μ g₂) (h : ∀ x, g₁ x = g₂ x) :
    weightedL2Form (E := E) g₁ hg₁ = weightedL2Form (E := E) g₂ hg₂ := by
  ext U V; simp_rw [weightedL2Form_apply, h]

private lemma weightedL2Form_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g₁ g₂ : α → ℝ} (hg₁ : IsBddMeas μ g₁) (hg₂ : IsBddMeas μ g₂) :
    weightedL2Form (E := E) g₁ hg₁ + weightedL2Form (E := E) g₂ hg₂ =
      weightedL2Form (E := E) (fun x ↦ g₁ x + g₂ x) (hg₁.add hg₂) := by
  ext U V; simp only [add_apply, weightedL2Form_apply]
  rw [← integral_add (hg₁.integrable_mul (L2.integrable_inner U V))
    (hg₂.integrable_mul (L2.integrable_inner U V))]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma weightedL2Form_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g₁ g₂ : α → ℝ} (hg₁ : IsBddMeas μ g₁) (hg₂ : IsBddMeas μ g₂) :
    weightedL2Form (E := E) g₁ hg₁ - weightedL2Form (E := E) g₂ hg₂ =
      weightedL2Form (E := E) (fun x ↦ g₁ x - g₂ x) (hg₁.sub hg₂) := by
  ext U V; simp only [sub_apply, weightedL2Form_apply]
  rw [← integral_sub (hg₁.integrable_mul (L2.integrable_inner U V))
    (hg₂.integrable_mul (L2.integrable_inner U V))]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma weightedL2Form_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) {g : α → ℝ} (hg : IsBddMeas μ g) :
    c • weightedL2Form (E := E) g hg = weightedL2Form (E := E) (fun x ↦ c * g x) (hg.smul c) := by
  ext U V; simp only [smul_apply, smul_eq_mul, weightedL2Form_apply, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma weightedL2Form_finset_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i, IsBddMeas μ (g i)) :
    (∑ i ∈ s, weightedL2Form (E := E) (g i) (hg i)) =
      weightedL2Form (E := E) (fun x ↦ ∑ i ∈ s, g i x) (isBddMeas_finset_sum s hg) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext U V; simp [weightedL2Form_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, weightedL2Form_add]
    exact weightedL2Form_congr _ _ fun x ↦ (Finset.sum_insert (f := fun i ↦ g i x) ha).symm

private lemma aestronglyMeasurable_lognormalField {s : ℕ} {ψ : Fin s → α → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (y : Fin s → ℝ) :
    AEStronglyMeasurable (lognormalField ψ y) μ := by
  rw [lognormalField_def]
  exact Real.continuous_exp.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hψ_meas j).const_mul (y j))

private lemma ae_abs_lognormalField_le {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j) (y : Fin s → ℝ) :
    ∀ᵐ x ∂μ, |lognormalField ψ y x| ≤ Real.exp (∑ j : Fin s, b j * |y j|) :=
  (ae_all_iff.mpr hψ_bdd).mono fun x hx ↦ by
    rw [abs_of_nonneg (lognormalField_nonneg ψ y x)]; exact lognormalField_le_exp_sum hx y

private lemma isBddMeas_lognormalField {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j)
    (y : Fin s → ℝ) : IsBddMeas μ (lognormalField ψ y) :=
  ⟨aestronglyMeasurable_lognormalField hψ_meas y,
    Real.exp (∑ j : Fin s, b j * |y j|), Real.exp_nonneg _, ae_abs_lognormalField_le hψ_bdd y⟩

private lemma isBddMeas_mode {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j)
    (j : Fin s) : IsBddMeas μ (ψ j) :=
  ⟨hψ_meas j, max (b j) 0, le_max_right _ _,
    (hψ_bdd j).mono fun _ hx ↦ hx.trans (le_max_left _ _)⟩

private lemma quad_nonneg_le_sqrt_mul_sqrt {A B I : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hq : ∀ t : ℝ, 0 ≤ B * t ^ 2 - 2 * I * t + A) : I ≤ Real.sqrt A * Real.sqrt B := by
  have hdisc : I ^ 2 ≤ A * B := by
    by_cases hB0 : B = 0
    · by_contra hlt; push Not at hlt
      have hne : I ≠ 0 := by intro h0; rw [h0, hB0] at hlt; norm_num at hlt
      have hspec := hq ((A + 1) / (2 * I))
      rw [hB0, zero_mul, zero_sub] at hspec
      have hcalc : -(2 * I) * ((A + 1) / (2 * I)) + A = -1 := by field_simp [hne]; ring
      linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hspec := hq (I / B)
      have hcalc : B * (I / B) ^ 2 - 2 * I * (I / B) + A = A - I ^ 2 / B := by
        field_simp [hB0]; ring
      rw [hcalc, sub_nonneg, div_le_iff₀ hB_pos] at hspec; exact hspec
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq hI]; exact Real.sqrt_le_sqrt hdisc

private lemma abs_weighted_lognormal_l2_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j)
    {g : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ᵐ x ∂μ, |g x| ≤ C)
    (y : Fin s → ℝ) (U V : Lp E 2 μ) :
    |∫ x, (g x * lognormalField ψ y x) * ⟪U x, V x⟫_ℝ ∂μ| ≤
      C * Real.sqrt (∫ x, lognormalField ψ y x * ⟪U x, U x⟫_ℝ ∂μ) *
        Real.sqrt (∫ x, lognormalField ψ y x * ⟪V x, V x⟫_ℝ ∂μ) := by
  have hln := isBddMeas_lognormalField hψ_meas hψ_bdd y
  have hint_prod : Integrable (fun x ↦ lognormalField ψ y x * (‖U x‖ * ‖V x‖)) μ :=
    hln.integrable_mul (((Lp.memLp U).norm).integrable_mul ((Lp.memLp V).norm))
  have h1 : |∫ x, (g x * lognormalField ψ y x) * ⟪U x, V x⟫_ℝ ∂μ| ≤
      C * ∫ x, lognormalField ψ y x * (‖U x‖ * ‖V x‖) ∂μ := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint_prod.const_mul C) (hg_bdd.mono fun x hx ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (lognormalField_nonneg ψ y x),
      mul_assoc]
    exact mul_le_mul hx
      (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (lognormalField_nonneg ψ y x))
      (mul_nonneg (lognormalField_nonneg ψ y x) (norm_nonneg _)) hC
  have hI_le : ∫ x, lognormalField ψ y x * (‖U x‖ * ‖V x‖) ∂μ ≤
      Real.sqrt (∫ x, lognormalField ψ y x * ⟪U x, U x⟫_ℝ ∂μ) *
        Real.sqrt (∫ x, lognormalField ψ y x * ⟪V x, V x⟫_ℝ ∂μ) := by
    refine quad_nonneg_le_sqrt_mul_sqrt
      (integral_nonneg fun x ↦ mul_nonneg (lognormalField_nonneg ψ y x) real_inner_self_nonneg)
      (integral_nonneg fun x ↦ mul_nonneg (lognormalField_nonneg ψ y x) real_inner_self_nonneg)
      (integral_nonneg fun x ↦ mul_nonneg (lognormalField_nonneg ψ y x)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))) fun t ↦ ?_
    have huu := hln.integrable_mul (L2.integrable_inner U U)
    have hvv := hln.integrable_mul (L2.integrable_inner V V)
    have h0 : 0 ≤ ∫ x, lognormalField ψ y x * (‖U x‖ - t * ‖V x‖) ^ 2 ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (lognormalField_nonneg ψ y x) (sq_nonneg _)
    have hcongr : ∫ x, lognormalField ψ y x * (‖U x‖ - t * ‖V x‖) ^ 2 ∂μ =
        ∫ x, ((t ^ 2 * (lognormalField ψ y x * ⟪V x, V x⟫_ℝ) -
          (2 * t) * (lognormalField ψ y x * (‖U x‖ * ‖V x‖))) +
          lognormalField ψ y x * ⟪U x, U x⟫_ℝ) ∂μ :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [real_inner_self_eq_norm_sq]; ring)
    have hadd := integral_add ((hvv.const_mul (t ^ 2)).sub (hint_prod.const_mul (2 * t))) huu
    have hsub := integral_sub (hvv.const_mul (t ^ 2)) (hint_prod.const_mul (2 * t))
    simp only [Pi.sub_apply, integral_const_mul] at hadd hsub
    linarith [h0, hcongr, hadd, hsub]
  exact h1.trans ((mul_le_mul_of_nonneg_left hI_le hC).trans_eq (by ring))

private lemma hasSum_exp_tail (z : ℝ) (N : ℕ) :
    HasSum (fun k : ℕ ↦ z ^ (k + N) / ((k + N).factorial : ℝ))
      (Real.exp z - ∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℝ)) :=
  (hasSum_nat_add_iff (f := fun m : ℕ ↦ z ^ m / (m.factorial : ℝ)) N).mpr
    (by simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (Real.summable_pow_div_factorial z).hasSum)

private lemma abs_exp_sub_sum_le_exp_sub_sum {w B : ℝ} (hw : |w| ≤ B) (N : ℕ) :
    |Real.exp w - ∑ n ∈ Finset.range N, w ^ n / (n.factorial : ℝ)| ≤
      Real.exp B - ∑ n ∈ Finset.range N, B ^ n / (n.factorial : ℝ) := by
  have hc := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (w : ℂ) N
  have hcast : (Complex.exp (w : ℂ) - ∑ n ∈ Finset.range N, (w : ℂ) ^ n / (n.factorial : ℂ)) =
      ((Real.exp w - ∑ n ∈ Finset.range N, w ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hc
  have hdiff := ((hasSum_exp_tail B N).sub (hasSum_exp_tail |w| N)).tsum_eq.symm
  have hnonneg : 0 ≤ ∑' k : ℕ, (B ^ (k + N) / ((k + N).factorial : ℝ) -
      |w| ^ (k + N) / ((k + N).factorial : ℝ)) :=
    tsum_nonneg fun k ↦ sub_nonneg.mpr
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg w) hw (k + N)) (by positivity))
  linarith [hc, hdiff, hnonneg]

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private def l2PowerSeriesTerm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Fin s → ℝ) (Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ) :=
  ∑ a : Fin n → Fin s,
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
      fun i : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) (a i)).smulRight
      ((n.factorial : ℝ)⁻¹ • weightedL2Form (E := E)
        (fun x ↦ (∏ i : Fin n, ψ (a i) x) * lognormalField ψ y x)
        ((isBddMeas_finset_prod Finset.univ fun i ↦ isBddMeas_mode hψ_meas hψ_bdd (a i)).mul
          (isBddMeas_lognormalField hψ_meas hψ_bdd y)))

private lemma norm_l2PowerSeriesTerm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ)
    (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j) (y : Fin s → ℝ) (n : ℕ) :
    ‖l2PowerSeriesTerm (E := E) hψ_meas hψ_bdd y n‖ ≤
      (n.factorial : ℝ)⁻¹ * (∑ j : Fin s, b j) ^ n * Real.exp (∑ j : Fin s, b j * |y j|) := by
  let Cy := Real.exp (∑ j : Fin s, b j * |y j|)
  have hsum_prod : (∑ a : Fin n → Fin s, ∏ i : Fin n, b (a i)) = (∑ j : Fin s, b j) ^ n := by
    simpa [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (t := fun _ : Fin n ↦ (Finset.univ : Finset (Fin s)))
        (f := fun _ j ↦ b j)).symm
  have h1 : ‖l2PowerSeriesTerm (E := E) hψ_meas hψ_bdd y n‖ ≤
      ∑ a : Fin n → Fin s, (n.factorial : ℝ)⁻¹ * ((∏ i : Fin n, b (a i)) * Cy) := by
    unfold l2PowerSeriesTerm
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [ContinuousMultilinearMap.norm_smulRight, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcomp : ‖(ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
        fun i : Fin n ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) (a i)‖ ≤ 1 := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
      exact (finset_prod_le_prod Finset.univ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
          simpa [one_mul] using norm_le_pi_norm z (a i)).trans_eq Finset.prod_const_one
    have hw : ‖weightedL2Form (E := E) (fun x ↦ (∏ i : Fin n, ψ (a i) x) * lognormalField ψ y x)
        ((isBddMeas_finset_prod Finset.univ fun i ↦ isBddMeas_mode hψ_meas hψ_bdd (a i)).mul
          (isBddMeas_lognormalField hψ_meas hψ_bdd y))‖ ≤ (∏ i : Fin n, b (a i)) * Cy := by
      refine norm_weightedL2Form_le _
        (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hb (a i)) (Real.exp_nonneg _)) ?_
      filter_upwards [ae_all_iff.mpr hψ_bdd, ae_abs_lognormalField_le hψ_bdd y] with x hx hxy
      rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul
        (finset_prod_le_prod Finset.univ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hx (a i))
        hxy (abs_nonneg _) (Finset.prod_nonneg fun i _ ↦ hb (a i))
    exact (mul_le_mul hcomp (mul_le_mul_of_nonneg_left hw (by positivity))
      (by positivity) zero_le_one).trans_eq (one_mul _)
  refine h1.trans_eq ?_
  rw [← hsum_prod, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma analyticOnNhd_lognormalL2Form {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ)
    (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j) :
    AnalyticOnNhd ℝ
      (fun y ↦ weightedL2Form (μ := μ) (E := E) (lognormalField ψ y)
        (isBddMeas_lognormalField hψ_meas hψ_bdd y))
      univ := by
  intro y _
  let p : FormalMultilinearSeries ℝ (Fin s → ℝ) (Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ) :=
    l2PowerSeriesTerm (E := E) hψ_meas hψ_bdd y
  let Bsum := ∑ j : Fin s, b j
  let Cy := Real.exp (∑ j : Fin s, b j * |y j|)
  have hp_bound : ∀ (c : ℝ), 0 ≤ c → ∀ n : ℕ,
      ‖p n‖ * c ^ n ≤ Cy * (((Bsum * c) ^ n) / (n.factorial : ℝ)) := fun c hc n ↦
    (mul_le_mul_of_nonneg_right (norm_l2PowerSeriesTerm_le hb hψ_meas hψ_bdd y n)
      (pow_nonneg hc n)).trans_eq (by rw [mul_pow, div_eq_mul_inv]; ring)
  have hrad : p.radius = ∞ :=
    p.radius_eq_top_of_summable_norm fun r ↦
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.2 n))
        (hp_bound r r.2) ((Real.summable_pow_div_factorial (Bsum * (r : ℝ))).mul_left Cy)
  refine (HasFPowerSeriesOnBall.mk (p := p) (r := ∞) hrad.ge ENNReal.zero_lt_top ?_).analyticAt
  intro h _
  have hsumm : Summable (fun n : ℕ ↦ p n fun _ ↦ h) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (Bsum * ‖h‖)).mul_left Cy) fun n ↦
      (((p n).le_opNorm _).trans_eq (by simp)).trans (hp_bound ‖h‖ (norm_nonneg h) n)
  rw [hsumm.hasSum_iff_tendsto_nat, Metric.tendsto_atTop]
  intro ε hε
  let R := ‖h‖ * Bsum
  have hR : 0 ≤ R := mul_nonneg (norm_nonneg h) (Finset.sum_nonneg fun j _ ↦ hb j)
  have htail_lim : Tendsto
      (fun N : ℕ ↦ Cy * (Real.exp R - ∑ n ∈ Finset.range N, R ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    have hlimR : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, R ^ n / (n.factorial : ℝ))
        atTop (𝓝 (Real.exp R)) := by
      simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
        (Real.summable_pow_div_factorial R).hasSum.tendsto_sum_nat
    have hsub := (tendsto_const_nhds (x := Real.exp R)).sub hlimR
    rw [sub_self] at hsub
    simpa only [mul_zero] using (tendsto_const_nhds (x := Cy)).mul hsub
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail_lim ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hC_nn : 0 ≤ Cy * (Real.exp R - ∑ n ∈ Finset.range N, R ^ n / (n.factorial : ℝ)) :=
    mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hR N))
  have hsum_bm : IsBddMeas μ (fun x ↦ ∑ j : Fin s, h j * ψ j x) :=
    isBddMeas_finset_sum Finset.univ fun j ↦ (isBddMeas_mode hψ_meas hψ_bdd j).smul (h j)
  have hpow_bm : ∀ n : ℕ, IsBddMeas μ
      (fun x ↦ lognormalField ψ y x * ((∑ j : Fin s, h j * ψ j x) ^ n / (n.factorial : ℝ))) :=
    fun n ↦ (((isBddMeas_lognormalField hψ_meas hψ_bdd y).mul
      (isBddMeas_finset_prod (Finset.range n) fun _ ↦ hsum_bm)).smul (n.factorial : ℝ)⁻¹).congr
      fun x ↦ by simp [Finset.prod_const, div_eq_mul_inv]; ring
  have hp_eq : ∀ n : ℕ, (p n fun _ ↦ h) =
      weightedL2Form (E := E)
        (fun x ↦ lognormalField ψ y x * ((∑ j : Fin s, h j * ψ j x) ^ n / (n.factorial : ℝ)))
        (hpow_bm n) := fun n ↦ by
    simp only [p, l2PowerSeriesTerm, sum_apply, ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply,
      weightedL2Form_smul]
    rw [weightedL2Form_finset_sum]
    refine weightedL2Form_congr _ _ fun x ↦ ?_
    have hpow : (∑ j : Fin s, h j * ψ j x) ^ n =
        ∑ a : Fin n → Fin s, ∏ i : Fin n, h (a i) * ψ (a i) x := by
      simpa [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (t := fun _ : Fin n ↦ (Finset.univ : Finset (Fin s)))
          (f := fun _ j ↦ h j * ψ j x))
    rw [hpow, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; ring
  have hexp_pt : ∀ x : α, lognormalField ψ (y + h) x -
      ∑ n ∈ Finset.range N,
        lognormalField ψ y x * ((∑ j : Fin s, h j * ψ j x) ^ n / (n.factorial : ℝ)) =
      lognormalField ψ y x * (Real.exp (∑ j : Fin s, h j * ψ j x) -
        ∑ n ∈ Finset.range N, (∑ j : Fin s, h j * ψ j x) ^ n / (n.factorial : ℝ)) := fun x ↦ by
    have hexp_add : lognormalField ψ (y + h) x =
        lognormalField ψ y x * Real.exp (∑ j : Fin s, h j * ψ j x) := by
      simp only [lognormalField_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, Real.exp_add]
    rw [hexp_add, ← Finset.mul_sum]; ring
  have hdiff_eq : weightedL2Form (E := E) (lognormalField ψ (y + h))
        (isBddMeas_lognormalField hψ_meas hψ_bdd (y + h)) -
      (∑ n ∈ Finset.range N, p n fun _ ↦ h) =
      weightedL2Form (E := E)
        (fun x ↦ lognormalField ψ y x * (Real.exp (∑ j : Fin s, h j * ψ j x) -
          ∑ n ∈ Finset.range N, (∑ j : Fin s, h j * ψ j x) ^ n / (n.factorial : ℝ)))
        (((isBddMeas_lognormalField hψ_meas hψ_bdd (y + h)).sub
          (isBddMeas_finset_sum (Finset.range N) hpow_bm)).congr hexp_pt) := by
    simp_rw [hp_eq]; rw [weightedL2Form_finset_sum, weightedL2Form_sub]
    exact weightedL2Form_congr _ _ hexp_pt
  have hle_tail :
      ‖weightedL2Form (E := E) (lognormalField ψ (y + h))
          (isBddMeas_lognormalField hψ_meas hψ_bdd (y + h)) -
        ∑ n ∈ Finset.range N, p n fun _ ↦ h‖ ≤
        Cy * (Real.exp R - ∑ n ∈ Finset.range N, R ^ n / (n.factorial : ℝ)) := by
    rw [hdiff_eq]
    refine norm_weightedL2Form_le _ hC_nn ?_
    filter_upwards [ae_all_iff.mpr hψ_bdd, ae_abs_lognormalField_le hψ_bdd y] with x hx hxy
    have hxs : |∑ j : Fin s, h j * ψ j x| ≤ R :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm h j) (hx j) (abs_nonneg _) (norm_nonneg h)).trans_eq
          (Finset.mul_sum _ _ _).symm)
    rw [abs_mul]
    exact mul_le_mul hxy (abs_exp_sub_sum_le_exp_sub_sum hxs N) (abs_nonneg _) (Real.exp_nonneg _)
  have hdist := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hC_nn] at hdist
  exact hle_tail.trans_lt hdist

private def listProdField {s : ℕ} {X : Type*} (ψ : Fin s → X → ℝ) (L : List (Fin s)) (x : X) : ℝ :=
  (L.map fun j ↦ ψ j x).prod

private lemma listProd_b_nonneg {s : ℕ} {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j) (L : List (Fin s)) :
    0 ≤ (L.map b).prod :=
  List.prod_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨j, _, rfl⟩; exact hb j)

private lemma isBddMeas_listProdField {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j)
    (L : List (Fin s)) : IsBddMeas μ (listProdField ψ L) := by
  induction L with
  | nil => exact isBddMeas_const 1
  | cons j M ih =>
    exact ((isBddMeas_mode hψ_meas hψ_bdd j).mul ih).congr fun x ↦ by simp [listProdField]

private lemma ae_abs_listProdField_le {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j) (L : List (Fin s)) :
    ∀ᵐ x ∂μ, |listProdField ψ L x| ≤ (L.map b).prod := by
  filter_upwards [ae_all_iff.mpr hψ_bdd] with x hx
  unfold listProdField
  induction L with
  | nil => simp
  | cons j M ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    exact mul_le_mul (hx j) ih (abs_nonneg _) (hb j)

private def listWeightedL2Form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j)
    (L : List (Fin s)) (y : Fin s → ℝ) : Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  weightedL2Form (μ := μ) (E := E) (fun x ↦ listProdField ψ L x * lognormalField ψ y x)
    ((isBddMeas_listProdField hψ_meas hψ_bdd L).mul (isBddMeas_lognormalField hψ_meas hψ_bdd y))

private lemma hasDerivAt_listWeightedL2Form_update {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ)
    (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j) (j : Fin s) (L : List (Fin s)) (y : Fin s → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ listWeightedL2Form (μ := μ) (E := E) hψ_meas hψ_bdd L (Function.update y j t))
      (listWeightedL2Form (μ := μ) (E := E) hψ_meas hψ_bdd (j :: L) y) (y j) := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]; simp only [Function.update_eq_self]
  let C₀ := (L.map b).prod * Real.exp (∑ k : Fin s, b k * |y k|)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (listProd_b_nonneg hb L) (Real.exp_nonneg _)
  have hbound : ∀ h : ℝ,
      ‖listWeightedL2Form (E := E) hψ_meas hψ_bdd L (Function.update y j (y j + h)) -
          listWeightedL2Form (E := E) hψ_meas hψ_bdd L y -
          h • listWeightedL2Form (E := E) hψ_meas hψ_bdd (j :: L) y‖ ≤
        C₀ * (b j) ^ 2 * Real.exp (|h| * b j) * h ^ 2 := fun h ↦ by
    have hpt : ∀ x : α,
        (listProdField ψ L x * lognormalField ψ (Function.update y j (y j + h)) x -
          listProdField ψ L x * lognormalField ψ y x) -
          h * (listProdField ψ (j :: L) x * lognormalField ψ y x) =
        (listProdField ψ L x * lognormalField ψ y x) *
          (Real.exp (h * ψ j x) - 1 - h * ψ j x) := fun x ↦ by
      have hsum : (∑ k : Fin s, Function.update y j (y j + h) k * ψ k x) =
          (∑ k : Fin s, y k * ψ k x) + h * ψ j x := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        have he : ∑ k ∈ Finset.univ.erase j, Function.update y j (y j + h) k * ψ k x =
            ∑ k ∈ Finset.univ.erase j, y k * ψ k x :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [he, Function.update_self]; ring
      rw [lognormalField_apply, hsum, Real.exp_add, ← lognormalField_apply]
      simp only [listProdField, List.map_cons, List.prod_cons]; ring
    have hdiff_eq : listWeightedL2Form (E := E) hψ_meas hψ_bdd L (Function.update y j (y j + h)) -
        listWeightedL2Form (E := E) hψ_meas hψ_bdd L y -
        h • listWeightedL2Form (E := E) hψ_meas hψ_bdd (j :: L) y =
        weightedL2Form (E := E)
          (fun x ↦ (listProdField ψ L x * lognormalField ψ y x) *
            (Real.exp (h * ψ j x) - 1 - h * ψ j x))
          (((((isBddMeas_listProdField hψ_meas hψ_bdd L).mul
              (isBddMeas_lognormalField hψ_meas hψ_bdd (Function.update y j (y j + h)))).sub
            ((isBddMeas_listProdField hψ_meas hψ_bdd L).mul
              (isBddMeas_lognormalField hψ_meas hψ_bdd y))).sub
            (((isBddMeas_listProdField hψ_meas hψ_bdd (j :: L)).mul
              (isBddMeas_lognormalField hψ_meas hψ_bdd y)).smul h)).congr hpt) := by
      simp only [listWeightedL2Form, weightedL2Form_smul, weightedL2Form_sub]
      exact weightedL2Form_congr _ _ hpt
    rw [hdiff_eq]
    refine norm_weightedL2Form_le _ (by positivity) ?_
    filter_upwards [hψ_bdd j, ae_abs_listProdField_le hb hψ_bdd L,
      ae_abs_lognormalField_le hψ_bdd y] with x hxj hxL hxy
    rw [abs_mul, abs_mul]
    have hw_le : |h * ψ j x| ≤ |h| * b j := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxj (abs_nonneg h)
    have hc := Complex.norm_exp_sub_sum_le_norm_mul_exp ((h * ψ j x : ℝ) : ℂ) 2
    have hrem : |Real.exp (h * ψ j x) - 1 - h * ψ j x| ≤
        (|h| * b j) ^ 2 * Real.exp (|h| * b j) := by
      have hsum : (∑ m ∈ Finset.range 2, (((h * ψ j x : ℝ) : ℂ) ^ m / (m.factorial : ℂ))) =
          1 + ((h * ψ j x : ℝ) : ℂ) := by simp [Finset.sum_range_succ]
      rw [hsum, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_exp,
        ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs] at hc
      rw [show Real.exp (h * ψ j x) - 1 - h * ψ j x = Real.exp (h * ψ j x) - (1 + h * ψ j x)
        by ring]
      exact hc.trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw_le 2)
        (Real.exp_le_exp.mpr hw_le) (Real.exp_nonneg _) (sq_nonneg _))
    exact (mul_le_mul (mul_le_mul hxL hxy (abs_nonneg _) (listProd_b_nonneg hb L)) hrem
      (abs_nonneg _) hC₀).trans_eq (by rw [mul_pow, sq_abs]; ring)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous (fun h : ℝ ↦ C₀ * (b j) ^ 2 * Real.exp (|h| * b j) * |h|) := by fun_prop
  have hlim : Tendsto (fun h : ℝ ↦ C₀ * (b j) ^ 2 * Real.exp (|h| * b j) * |h|) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with h hh
  rw [Real.norm_eq_abs]
  exact (hbound h).trans ((by rw [← sq_abs h]; ring :
    C₀ * (b j) ^ 2 * Real.exp (|h| * b j) * h ^ 2 =
      (C₀ * (b j) ^ 2 * Real.exp (|h| * b j) * |h|) * |h|).le.trans
        (mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)))

end WeightedL2Infrastructure

/-! ### Smooth parametric dependence and mixed parametric derivative estimate -/

section SmoothnessAndMixedDerivatives

private def pullbackBilin {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (G : V →L[ℝ] W) (hG : ∀ v, ‖G v‖ ≤ ‖v‖) :
    (W →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    (E := (W →L[ℝ] W →L[ℝ] ℝ)) (F := (V →L[ℝ] V →L[ℝ] ℝ))
    { toFun := fun B : (W →L[ℝ] W →L[ℝ] ℝ) ↦ B.bilinearComp G G
      map_add' := fun _ _ ↦ by ext u v; rfl
      map_smul' := fun _ _ ↦ by ext u v; rfl }
    1 fun B ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg B) fun u v ↦ ?_
      change ‖(B.bilinearComp G G) u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖
      rw [ContinuousLinearMap.bilinearComp_apply B G G u v]
      refine (B.le_opNorm₂ _ _).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hG u) (hG v) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg B)

private lemma contDiff_comp_pullbackBilin {s : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : V →L[ℝ] W) (hG : ∀ v, ‖G v‖ ≤ ‖v‖)
    {F : (Fin s → ℝ) → W →L[ℝ] W →L[ℝ] ℝ} (hF : ContDiff ℝ ⊤ F)
    {H : (Fin s → ℝ) → V →L[ℝ] V →L[ℝ] ℝ}
    (hEq : ∀ y u v, H y u v = (F y) (G u) (G v)) :
    ContDiff ℝ ⊤ H := by
  have heq : H = fun y ↦ pullbackBilin G hG (F y) := by
    ext y u v
    exact (hEq y u v).trans (ContinuousLinearMap.bilinearComp_apply (F y) G G u v).symm
  rw [heq]
  exact (pullbackBilin G hG).contDiff.comp hF

/-- Smooth (`ContDiff ℝ ⊤`) dependence of the parametric bilinear form `y ↦ lognormalDirichletForm`
in operator norm. -/
theorem contDiff_lognormalDirichletForm {d s : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {ψ : Fin s → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j) :
    ContDiff ℝ ⊤ (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd) := by
  refine contDiff_comp_pullbackBilin
    (TauCeti.W1p0.gradientL (mu := volume) (Omega := Omega) (p := 2))
    (fun u ↦ by
      rw [TauCeti.W1p0.gradientL_apply, ← Submodule.norm_coe]
      exact TauCeti.W1p.norm_gradient_le _)
    (analyticOnNhd_lognormalL2Form
      (μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
      (E := EuclideanSpace ℝ (Fin (d + 1))) hb hψ_meas hψ_bdd).contDiff
    fun y u v ↦ ?_
  let W := weightedL2Form (μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (E := EuclideanSpace ℝ (Fin (d + 1))) (lognormalField ψ y)
    (isBddMeas_lognormalField hψ_meas hψ_bdd y)
  exact (lognormalDirichletForm_apply hψ_meas hψ_bdd y u v).trans
    (congrArg₂ (fun U V ↦ W U V) (TauCeti.W1p0.gradientL_apply u).symm
      (TauCeti.W1p0.gradientL_apply v).symm)

private lemma contDiff_solutionOfFunctional {s : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : (Fin s → ℝ) → V →L[ℝ] V →L[ℝ] ℝ} (hB : ContDiff ℝ ⊤ B)
    (hcoerc : ∀ y : Fin s → ℝ, IsCoercive (B y)) (f : StrongDual ℝ V) :
    ContDiff ℝ ⊤ (fun y : Fin s → ℝ ↦ (hcoerc y).solutionOfFunctional f) := by
  let toOp : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ V (StrongDual ℝ V) V)
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he_eq : ∀ y : Fin s → ℝ,
      toOp (B y) = ((hcoerc y).continuousLinearEquivOfBilin : V →L[ℝ] V) := fun y ↦ by
    ext u; refine ext_inner_right ℝ fun w ↦ ?_; simp [toOp]
  have hinv : ContDiff ℝ ⊤ (fun y : Fin s → ℝ ↦ ContinuousLinearMap.inverse (toOp (B y))) := by
    rw [contDiff_iff_contDiffAt]; intro y
    have hcd_inv : ContDiffAt ℝ ⊤ ContinuousLinearMap.inverse (toOp (B y)) := by
      rw [he_eq y]; exact contDiffAt_map_inverse _
    exact hcd_inv.comp y (toOp.contDiff.comp hB).contDiffAt
  have heq : (fun y : Fin s → ℝ ↦ (hcoerc y).solutionOfFunctional f) = fun y ↦
      ContinuousLinearMap.inverse (toOp (B y)) ((InnerProductSpace.toDual ℝ V).symm f) := by
    ext1 y
    rw [he_eq y, ContinuousLinearMap.inverse_equiv, IsCoercive.solutionOfFunctional_apply,
      IsCoercive.solutionOfInner_def]; rfl
  rw [heq]; exact hinv.clm_apply contDiff_const

private def coordLineDeriv {s : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin s) (U : (Fin s → ℝ) → F) (y : Fin s → ℝ) : F :=
  deriv (fun t : ℝ ↦ U (Function.update y j t)) (y j)

private lemma contDiff_coordLineDeriv {s : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin s) {U : (Fin s → ℝ) → F} (hU : ContDiff ℝ ⊤ U) :
    ContDiff ℝ ⊤ (coordLineDeriv j U) := by
  have heq : coordLineDeriv j U = fun y ↦ fderiv ℝ U y (Pi.single j 1) := by
    ext1 y
    have hU' : HasFDerivAt U (fderiv ℝ U y) (Function.update y j (y j)) := by
      rw [Function.update_eq_self]; exact (hU.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact (hU'.comp_hasDerivAt (y j) (hasDerivAt_update y j (y j))).deriv
  rw [heq]; exact (hU.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

private def listCoordDeriv {s : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    List (Fin s) → ((Fin s → ℝ) → F) → (Fin s → ℝ) → F
  | [], U => U
  | j :: L, U => coordLineDeriv j (listCoordDeriv L U)

private lemma contDiff_listCoordDeriv {s : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : List (Fin s)) {U : (Fin s → ℝ) → F} (hU : ContDiff ℝ ⊤ U) :
    ContDiff ℝ ⊤ (listCoordDeriv L U) := by
  induction L with
  | nil => exact hU
  | cons j L ih => exact contDiff_coordLineDeriv j ih

private lemma clm_comp_listCoordDeriv {s : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (L : List (Fin s)) {U : (Fin s → ℝ) → E} (hU : ContDiff ℝ ⊤ U)
    (y : Fin s → ℝ) :
    listCoordDeriv L (fun z ↦ T (U z)) y = T (listCoordDeriv L U y) := by
  induction L generalizing y with
  | nil => rfl
  | cons j L ih =>
    simp only [listCoordDeriv, funext ih, coordLineDeriv]
    have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ listCoordDeriv L U (Function.update y j t))
        (y j) :=
      ((contDiff_listCoordDeriv L hU).differentiable (by simp)).differentiableAt.comp (y j)
        (hasDerivAt_update y j (y j)).differentiableAt
    exact (T.hasFDerivAt.comp_hasDerivAt (y j) hdiff.hasDerivAt).deriv

private lemma mixedPartialDeriv_eq_listCoordDeriv :
    ∀ {s : ℕ} (u : Finset (Fin s)) {F : (Fin s → ℝ) → ℝ},
      ContDiff ℝ ⊤ F → ∀ y : Fin s → ℝ,
        QMC.mixedPartialDeriv (fun j : Fin s ↦ if j ∈ u then 1 else 0) F y =
          listCoordDeriv ((List.finRange s).filter (· ∈ u)) F y
  | 0, u, F, _, y => by simp [QMC.mixedPartialDeriv_zero_dim, listCoordDeriv]
  | s + 1, u, F, hF, y => by
    let u' : Finset (Fin s) := u.preimage Fin.succ (Fin.succ_injective s).injOn
    have htail : Fin.tail (fun j : Fin (s + 1) ↦ if j ∈ u then 1 else 0) =
        fun i : Fin s ↦ if i ∈ u' then 1 else 0 := by ext i; simp [Fin.tail, u']
    have hslice : ∀ t : ℝ, ContDiff ℝ ⊤ (fun z : Fin s → ℝ ↦ F (Fin.cons t z)) := fun t ↦
      hF.comp (contDiff_pi.mpr fun k ↦
        Fin.cases (by simpa using contDiff_const)
          (fun i ↦ by
            simp only [Fin.cons_succ]
            exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) i).contDiff) k)
    have hcomm_succ : ∀ (L : List (Fin s)) {G : (Fin (s + 1) → ℝ) → ℝ},
        ContDiff ℝ ⊤ G → ∀ (t : ℝ) (z : Fin s → ℝ),
          listCoordDeriv L (fun w ↦ G (Fin.cons t w)) z =
            listCoordDeriv (L.map Fin.succ) G (Fin.cons t z) := by
      intro L; induction L with
      | nil => intro _ _ _ _; rfl
      | cons i L ih =>
        intro G hG t z; simp only [listCoordDeriv, List.map_cons, coordLineDeriv]
        have heq_fun : (fun r : ℝ ↦ listCoordDeriv L (fun w ↦ G (Fin.cons t w))
              (Function.update z i r)) =
            fun r : ℝ ↦ listCoordDeriv (L.map Fin.succ) G
              (Function.update (Fin.cons t z) i.succ r) := by
          ext1 r; rw [ih hG t (Function.update z i r)]; congr 1; ext k
          refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm])
            (fun m ↦ ?_) k
          by_cases hm : m = i <;> simp [hm]
        rw [heq_fun]; simp
    rw [QMC.mixedPartialDeriv_succ, htail]
    have hfun_eq : (fun t : ℝ ↦ QMC.mixedPartialDeriv (fun i : Fin s ↦ if i ∈ u' then 1 else 0)
          (fun z ↦ F (Fin.cons t z)) (Fin.tail y)) =
        fun t : ℝ ↦ listCoordDeriv (((List.finRange s).filter (· ∈ u')).map Fin.succ) F
          (Function.update y 0 t) := by
      ext1 t
      rw [mixedPartialDeriv_eq_listCoordDeriv u' (hslice t) (Fin.tail y),
        hcomm_succ _ hF t (Fin.tail y)]
      congr 1; ext k; exact Fin.cases (by simp) (fun i ↦ by simp [Fin.tail]) k
    have hlist_finRange : (List.finRange (s + 1)).filter (· ∈ u) =
        if (0 : Fin (s + 1)) ∈ u then
          (0 : Fin (s + 1)) :: (((List.finRange s).filter (· ∈ u')).map Fin.succ)
        else ((List.finRange s).filter (· ∈ u')).map Fin.succ := by
      rw [List.finRange_succ, List.filter_cons]
      have hmf : ((List.finRange s).map Fin.succ).filter (· ∈ u) =
          ((List.finRange s).filter (· ∈ u')).map Fin.succ := by
        rw [List.filter_map]; congr 1; exact List.filter_congr fun i _ ↦ by simp [u']
      by_cases h0 : (0 : Fin (s + 1)) ∈ u <;> simp [h0, hmf]
    rw [hfun_eq, hlist_finRange]
    by_cases h0 : (0 : Fin (s + 1)) ∈ u
    · simp only [h0, ↓reduceIte, iteratedDeriv_one, listCoordDeriv, coordLineDeriv]
    · simp only [h0, ↓reduceIte, iteratedDeriv_zero, Function.update_eq_self]

private def listPartitions {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | j :: L => (listPartitions L).map (fun p ↦ (p.1, j :: p.2)) ++
      (listPartitions L).map (fun p ↦ (j :: p.1, p.2))

private lemma listPartitions_head_tail {α : Type*} (L : List α) :
    ∃ tl : List (List α × List α), listPartitions L = ([], L) :: tl ∧
      ∀ p ∈ tl, p.2.length < L.length := by
  have hle : ∀ {K : List α} {q : List α × List α},
      q ∈ listPartitions K → q.2.length ≤ K.length := by
    intro K; induction K with
    | nil => intro q hq; simp [listPartitions] at hq; simp [hq]
    | cons i K ihK =>
      intro q hq; simp only [listPartitions, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · simpa using Nat.succ_le_succ (ihK hr)
      · simpa using (ihK hr).trans (Nat.le_succ _)
  induction L with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons j L ih =>
    rcases ih with ⟨tl, hL, hlt⟩
    refine ⟨tl.map (fun p ↦ (p.1, j :: p.2)) ++ (listPartitions L).map (fun p ↦ (j :: p.1, p.2)),
      by simp [listPartitions, hL], fun p hp ↦ ?_⟩
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simpa using Nat.succ_lt_succ (hlt q hq)
    · simpa using Nat.lt_succ_of_le (@hle L q hq)

private lemma prod_b_of_mem_listPartitions {s : ℕ} (b : Fin s → ℝ) :
    ∀ {L : List (Fin s)} {p : List (Fin s) × List (Fin s)},
      p ∈ listPartitions L → (p.1.map b).prod * (p.2.map b).prod = (L.map b).prod
  | [], p, hp => by simp [listPartitions] at hp; simp [hp]
  | j :: L, p, hp => by
    simp only [listPartitions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [List.map_cons, List.prod_cons]
      rw [show (q.1.map b).prod * (b j * (q.2.map b).prod) =
        b j * ((q.1.map b).prod * (q.2.map b).prod) by ring, prod_b_of_mem_listPartitions b hq]
    · simp only [List.map_cons, List.prod_cons, mul_assoc, prod_b_of_mem_listPartitions b hq]

private lemma sum_listPartitions_snd_length {α : Type*} (L : List α) (g : ℕ → ℝ) :
    ((listPartitions L).map fun p ↦ g p.2.length).sum =
      ∑ k ∈ Finset.range (L.length + 1), (L.length.choose k : ℝ) * g k := by
  induction L generalizing g with
  | nil => simp [listPartitions]
  | cons j L ih =>
    simp only [listPartitions, List.map_append, List.map_map, Function.comp_def, List.sum_append,
      List.length_cons]
    rw [ih (fun k ↦ g (k + 1)), ih g]
    have hrhs := Finset.sum_range_succ' (fun k ↦ ((L.length + 1).choose k : ℝ) * g k) (L.length + 1)
    have hchoose : ∑ k ∈ Finset.range (L.length + 1),
          ((L.length + 1).choose (k + 1) : ℝ) * g (k + 1) =
        (∑ k ∈ Finset.range (L.length + 1), (L.length.choose k : ℝ) * g (k + 1)) +
          ∑ k ∈ Finset.range (L.length + 1), (L.length.choose (k + 1) : ℝ) * g (k + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
    have hshift : (∑ k ∈ Finset.range (L.length + 1), (L.length.choose (k + 1) : ℝ) * g (k + 1)) +
        ((L.length + 1).choose 0 : ℝ) * g 0 =
        ∑ k ∈ Finset.range (L.length + 1), (L.length.choose k : ℝ) * g k := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
        show ((L.length + 1).choose 0 : ℝ) = (L.length.choose 0 : ℝ) by simp]
      exact (Finset.sum_range_succ' (fun k ↦ (L.length.choose k : ℝ) * g k) L.length).symm
    linarith [hrhs, hchoose, hshift]

private lemma list_sum_map_add {α : Type*} (ps : List α) (f₁ f₂ : α → ℝ) :
    (ps.map fun p ↦ f₁ p + f₂ p).sum = (ps.map f₁).sum + (ps.map f₂).sum := by
  induction ps with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_abs_sum_map_le {α : Type*} (ps : List α) (g : α → ℝ) :
    |(ps.map g).sum| ≤ (ps.map fun p ↦ |g p|).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]; linarith [abs_add_le (g p) (ps.map g).sum, ih]

private lemma list_sum_map_mono {α : Type*} {ps : List α} {g₁ g₂ : α → ℝ}
    (hle : ∀ p ∈ ps, g₁ p ≤ g₂ p) : (ps.map g₁).sum ≤ (ps.map g₂).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hle p List.mem_cons_self) (ih fun q hq ↦ hle q (List.mem_cons_of_mem _ hq))

private lemma list_sum_map_mul_right {α : Type*} (ps : List α) (g : α → ℝ) (c : ℝ) :
    (ps.map fun p ↦ g p * c).sum = (ps.map g).sum * c := by
  induction ps with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma hasDerivAt_list_sum {α : Type*} (ps : List α) {g : α → ℝ → ℝ} {g' : α → ℝ} {t₀ : ℝ}
    (hg : ∀ p ∈ ps, HasDerivAt (g p) (g' p) t₀) :
    HasDerivAt (fun t ↦ (ps.map fun p ↦ g p t).sum) ((ps.map g').sum) t₀ := by
  induction ps with
  | nil => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg p List.mem_cons_self).add (ih fun q hq ↦ hg q (List.mem_cons_of_mem _ hq))

private lemma sum_choose_mul_factorial_div_log_two_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (m.choose k : ℝ) * ((k.factorial : ℝ) / (Real.log 2) ^ k) ≤
      (m.factorial : ℝ) / (Real.log 2) ^ m := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ k ∈ Finset.range m,
      (m.choose k : ℝ) * ((k.factorial : ℝ) / (Real.log 2) ^ k) =
        ((m.factorial : ℝ) / (Real.log 2) ^ m) *
          ((Real.log 2) ^ (m - k) / ((m - k).factorial : ℝ)) := fun k hk ↦ by
    have hkle : k ≤ m := (Finset.mem_range.mp hk).le
    have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
    have hpow : (Real.log 2) ^ m = (Real.log 2) ^ k * (Real.log 2) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkle]
    have hfk : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hpow, ← hch]; field_simp [hlog.ne', hfk]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  suffices hsum : ∑ k ∈ Finset.range m, (Real.log 2) ^ (m - k) / ((m - k).factorial : ℝ) ≤ 1 by
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_one _)
  have hrefl : ∑ k ∈ Finset.range m, (Real.log 2) ^ (m - k) / ((m - k).factorial : ℝ) =
      ∑ r ∈ Finset.range m, (Real.log 2) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
    rw [← Finset.sum_range_reflect (fun r ↦ (Real.log 2) ^ (r + 1) / ((r + 1).factorial : ℝ)) m]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hlt : k < m := Finset.mem_range.mp hk
      rw [show m - 1 - k + 1 = m - k by omega]
  rw [hrefl]
  have hexp := Real.sum_le_exp_of_nonneg hlog.le (m + 1)
  rw [Real.exp_log zero_lt_two, Finset.sum_range_succ'] at hexp
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp; linarith

section SlabSmoothnessAndDerivatives

variable {d s : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {i₀ : Fin (d + 1)} {a₀ b₀ : ℝ}
  {ψ : Fin s → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {b : Fin s → ℝ}

/-- Smooth (`ContDiff ℝ ⊤`) dependence of the weak solution `y ↦ lognormalSolution ... y` in
`H^1_0(Ω)`. -/
theorem contDiff_lognormalSolution
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hb : ∀ j, 0 ≤ b j)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) :
    ContDiff ℝ ⊤ (lognormalSolution hOmega hψ_meas hψ_bdd f) := by
  rw [funext (lognormalSolution_def hOmega hψ_meas hψ_bdd f)]
  exact @contDiff_solutionOfFunctional s (TauCeti.W1p0 volume Omega 2)
    TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace _
    (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd)
    (contDiff_lognormalDirichletForm hb hψ_meas hψ_bdd)
    (isCoercive_lognormalDirichletForm hOmega hψ_meas hψ_bdd) f

/-- Smooth (`ContDiff ℝ ⊤`) dependence of the quantity of interest `y ↦ lognormalQoI ... y`. -/
theorem contDiff_lognormalQoI
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hb : ∀ j, 0 ≤ b j)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f 𝒢 : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) :
    ContDiff ℝ ⊤ (lognormalQoI hOmega hψ_meas hψ_bdd f 𝒢) := by
  rw [lognormalQoI_def]
  exact 𝒢.contDiff.comp (contDiff_lognormalSolution hOmega hb hψ_meas hψ_bdd f)

private lemma hasDerivAt_bilinear_direct {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : ℝ → W →L[ℝ] W →L[ℝ] ℝ} {B' : W →L[ℝ] W →L[ℝ] ℝ} {U : ℝ → W} {U' : W} {t₀ : ℝ}
    (hB : HasDerivAt B B' t₀) (hU : HasDerivAt U U' t₀) (w : W) :
    HasDerivAt (fun t ↦ B t (U t) w) (B t₀ U' w + B' (U t₀) w) t₀ := by
  have h1 := (hB.clm_apply hU).clm_apply (hasDerivAt_const t₀ w)
  simpa only [map_zero, zero_add, add_apply, add_comm] using h1

private lemma hasDerivAt_bilinear_family_direct {s : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : List (Fin s) → (Fin s → ℝ) → W →L[ℝ] W →L[ℝ] ℝ)
    (hB : ∀ (i : Fin s) (K : List (Fin s)) (z : Fin s → ℝ),
      HasDerivAt (fun t : ℝ ↦ B K (Function.update z i t)) (B (i :: K) z) (z i))
    (j : Fin s) (L : List (Fin s)) {U : (Fin s → ℝ) → W} (hU : ContDiff ℝ ⊤ U)
    (w : W) (y : Fin s → ℝ) :
    HasDerivAt (fun t : ℝ ↦ B L (Function.update y j t) (U (Function.update y j t)) w)
      (B L y (coordLineDeriv j U y) w + B (j :: L) y (U y) w) (y j) := by
  have hU_deriv : HasDerivAt (fun t : ℝ ↦ U (Function.update y j t))
      (coordLineDeriv j U y) (y j) :=
    (((hU.differentiable (by simp)).differentiableAt.comp (y j)
      (hasDerivAt_update y j (y j)).differentiableAt)).hasDerivAt
  have h := hasDerivAt_bilinear_direct (hB j L y) hU_deriv w
  rwa [Function.update_eq_self] at h

private lemma sum_listPartitions_variational_eq_zero_direct {s : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : List (Fin s) → (Fin s → ℝ) → W →L[ℝ] W →L[ℝ] ℝ)
    (hB : ∀ (i : Fin s) (K : List (Fin s)) (z : Fin s → ℝ),
      HasDerivAt (fun t : ℝ ↦ B K (Function.update z i t)) (B (i :: K) z) (z i))
    {U : (Fin s → ℝ) → W} (hU : ContDiff ℝ ⊤ U) (w : W) (c : ℝ)
    (hvar : ∀ (z : Fin s → ℝ), B [] z (U z) w = c)
    {L : List (Fin s)} (hL : L ≠ []) (y : Fin s → ℝ) :
    ((listPartitions L).map fun p ↦ B p.1 y (listCoordDeriv p.2 U y) w).sum = 0 := by
  induction L generalizing y with
  | nil => exact absurd rfl hL
  | cons j M ih =>
    by_cases hM : M = []
    · subst hM
      simp only [listPartitions, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, listCoordDeriv]
      have hd₁ := hasDerivAt_bilinear_family_direct B hB j [] hU w y
      have heq_const : (fun t : ℝ ↦ B [] (Function.update y j t) (U (Function.update y j t)) w) =
          fun _ ↦ c := funext fun t ↦ hvar (Function.update y j t)
      rw [heq_const] at hd₁
      exact hd₁.unique (hasDerivAt_const (y j) c)
    · have hd_sum := hasDerivAt_list_sum (listPartitions M)
        (g := fun p t ↦
          B p.1 (Function.update y j t) (listCoordDeriv p.2 U (Function.update y j t)) w)
        (fun p _ ↦
          hasDerivAt_bilinear_family_direct B hB j p.1 (contDiff_listCoordDeriv p.2 hU) w y)
      have heq_zero : (fun t : ℝ ↦ ((listPartitions M).map fun p ↦
          B p.1 (Function.update y j t) (listCoordDeriv p.2 U (Function.update y j t)) w).sum) =
          fun _ ↦ 0 := funext fun t ↦ ih hM (Function.update y j t)
      rw [heq_zero] at hd_sum
      have hzero := hd_sum.unique (hasDerivAt_const (y j) (0 : ℝ))
      simp only [listPartitions, List.map_append, List.map_map, Function.comp_def,
        List.sum_append, listCoordDeriv]
      rwa [← list_sum_map_add]

private lemma energy_norm_listCoordDeriv_le_direct (hb : ∀ j, 0 ≤ b j) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : List (Fin s) → (Fin s → ℝ) → W →L[ℝ] W →L[ℝ] ℝ)
    (hB : ∀ (i : Fin s) (K : List (Fin s)) (z : Fin s → ℝ),
      HasDerivAt (fun t : ℝ ↦ B K (Function.update z i t)) (B (i :: K) z) (z i))
    {U : (Fin s → ℝ) → W} (hU : ContDiff ℝ ⊤ U) (y : Fin s → ℝ)
    (hvar : ∀ (K : List (Fin s)), ∃ c : ℝ, ∀ (z : Fin s → ℝ),
      B [] z (U z) (listCoordDeriv K U y) = c)
    (hnn : ∀ w : W, 0 ≤ B [] y w w)
    (hcs : ∀ (K : List (Fin s)) (w₁ w₂ : W),
      |B K y w₁ w₂| ≤ (K.map b).prod * Real.sqrt (B [] y w₁ w₁) * Real.sqrt (B [] y w₂ w₂))
    (L : List (Fin s)) :
    Real.sqrt (B [] y (listCoordDeriv L U y) (listCoordDeriv L U y)) ≤
      ((L.length.factorial : ℝ) / (Real.log 2) ^ L.length) * (L.map b).prod *
        Real.sqrt (B [] y (U y) (U y)) := by
  let ENorm (w : W) : ℝ := Real.sqrt (B [] y w w)
  suffices hmain : ∀ (m : ℕ) (K : List (Fin s)), K.length = m →
      ENorm (listCoordDeriv K U y) ≤
        ((m.factorial : ℝ) / (Real.log 2) ^ m) * (K.map b).prod * ENorm (U y) from
    hmain L.length L rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K hlen; subst hlen
    by_cases hK : K = []
    · subst hK; simp [listCoordDeriv]
    · rcases listPartitions_head_tail K with ⟨tl, hLP, htl_lt⟩
      set wK := listCoordDeriv K U y
      obtain ⟨cK, hcK⟩ := hvar K
      have hvar_sum := sum_listPartitions_variational_eq_zero_direct B hB hU wK cK hcK hK y
      rw [hLP, List.map_cons, List.sum_cons] at hvar_sum
      have hsq_eq := eq_neg_of_add_eq_zero_left hvar_sum
      have hB_nn := hnn wK
      have hB_le : (ENorm wK) ^ 2 ≤
          (tl.map fun p ↦ (p.1.map b).prod * ENorm (listCoordDeriv p.2 U y)).sum * ENorm wK := by
        rw [← list_sum_map_mul_right]
        calc (ENorm wK) ^ 2
            = |(tl.map fun p ↦ B p.1 y (listCoordDeriv p.2 U y) wK).sum| := by
              rw [Real.sq_sqrt hB_nn, ← abs_of_nonneg hB_nn, hsq_eq, abs_neg]
          _ ≤ (tl.map fun p ↦ |B p.1 y (listCoordDeriv p.2 U y) wK|).sum :=
              list_abs_sum_map_le _ _
          _ ≤ (tl.map fun p ↦
                ((p.1.map b).prod * ENorm (listCoordDeriv p.2 U y)) * ENorm wK).sum :=
              list_sum_map_mono fun p _ ↦ hcs p.1 (listCoordDeriv p.2 U y) wK
      have hENorm_le_sum : ENorm wK ≤
          (tl.map fun p ↦ (p.1.map b).prod * ENorm (listCoordDeriv p.2 U y)).sum := by
        by_cases hw0 : ENorm wK = 0
        · rw [hw0]
          simpa using list_sum_map_mono (ps := tl) (g₁ := fun _ ↦ (0 : ℝ))
            fun p _ ↦ mul_nonneg (listProd_b_nonneg hb p.1) (Real.sqrt_nonneg _)
        · rw [sq] at hB_le
          exact le_of_mul_le_mul_right hB_le (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw0))
      calc ENorm wK
          ≤ (tl.map fun p ↦ ((p.2.length.factorial : ℝ) / (Real.log 2) ^ p.2.length) *
              ((K.map b).prod * ENorm (U y))).sum :=
            hENorm_le_sum.trans (list_sum_map_mono fun p hp ↦ by
              have hih := ih p.2.length (htl_lt p hp) p.2 rfl
              have hpb := prod_b_of_mem_listPartitions b (hLP ▸ List.mem_cons_of_mem _ hp)
              exact (mul_le_mul_of_nonneg_left hih (listProd_b_nonneg hb p.1)).trans_eq
                (by rw [← hpb]; ring))
        _ = (tl.map fun p ↦ (p.2.length.factorial : ℝ) / (Real.log 2) ^ p.2.length).sum *
              ((K.map b).prod * ENorm (U y)) := list_sum_map_mul_right _ _ _
        _ = (∑ k ∈ Finset.range K.length,
              (K.length.choose k : ℝ) * ((k.factorial : ℝ) / (Real.log 2) ^ k)) *
              ((K.map b).prod * ENorm (U y)) := by
            congr 1
            have htot := sum_listPartitions_snd_length K
              (fun k ↦ (k.factorial : ℝ) / (Real.log 2) ^ k)
            rw [hLP, List.map_cons, List.sum_cons, Finset.sum_range_succ, Nat.choose_self,
              Nat.cast_one, one_mul] at htot
            linarith [htot]
        _ ≤ ((K.length.factorial : ℝ) / (Real.log 2) ^ K.length) * (K.map b).prod *
              ENorm (U y) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (sum_choose_mul_factorial_div_log_two_le K.length)
              (mul_nonneg (listProd_b_nonneg hb K) (Real.sqrt_nonneg _))

private lemma energy_norm_listCoordDeriv_lognormalSolution_le
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hb : ∀ j, 0 ≤ b j)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) (y : Fin s → ℝ) (L : List (Fin s)) :
    Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y
      (listCoordDeriv L (lognormalSolution hOmega hψ_meas hψ_bdd f) y)
      (listCoordDeriv L (lognormalSolution hOmega hψ_meas hψ_bdd f) y)) ≤
    ((L.length.factorial : ℝ) / (Real.log 2) ^ L.length) * (L.map b).prod *
      Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y
        (lognormalSolution hOmega hψ_meas hψ_bdd f y)
        (lognormalSolution hOmega hψ_meas hψ_bdd f y)) := by
  let G := TauCeti.W1p0.gradientL (mu := volume) (Omega := Omega) (p := 2)
  let U := lognormalSolution hOmega hψ_meas hψ_bdd f
  have hU : ContDiff ℝ ⊤ U := contDiff_lognormalSolution hOmega hb hψ_meas hψ_bdd f
  have hGU : ContDiff ℝ ⊤ (fun z ↦ G (U z)) := G.contDiff.comp hU
  let B := listWeightedL2Form (μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (E := EuclideanSpace ℝ (Fin (d + 1))) hψ_meas hψ_bdd
  have hnil_pt : ∀ (z : Fin s → ℝ) (u v : TauCeti.W1p0 volume Omega 2),
      B [] z (G u) (G v) = lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd z u v :=
    fun z u v ↦ by
      have heq := congrArg₂ (fun U V ↦ B [] z U V)
        (TauCeti.W1p0.gradientL_apply (mu := volume) (Omega := Omega) (p := 2) u)
        (TauCeti.W1p0.gradientL_apply (mu := volume) (Omega := Omega) (p := 2) v)
      refine heq.trans ((weightedL2Form_apply _ _ _ _).trans ?_)
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans
        (lognormalDirichletForm_apply hψ_meas hψ_bdd z u v).symm
      simp only [listProdField, List.map_nil, List.prod_nil, one_mul]
  have hvar : ∀ K : List (Fin s), ∃ c : ℝ, ∀ z : Fin s → ℝ,
      B [] z (G (U z)) (listCoordDeriv K (fun z ↦ G (U z)) y) = c := fun K ↦
    ⟨f (listCoordDeriv K U y), fun z ↦
      (congrArg (B [] z (G (U z))) (clm_comp_listCoordDeriv G K hU y)).trans
        ((hnil_pt z (U z) (listCoordDeriv K U y)).trans
          (lognormalDirichletForm_lognormalSolution hOmega hψ_meas hψ_bdd f z
            (listCoordDeriv K U y)))⟩
  have hnn : ∀ w, 0 ≤ B [] y w w := fun w ↦ by
    dsimp only [B, listWeightedL2Form]; rw [weightedL2Form_apply]
    refine integral_nonneg fun x ↦ mul_nonneg (mul_nonneg ?_ (lognormalField_nonneg ψ y x))
      real_inner_self_nonneg
    simp only [listProdField, List.map_nil, List.prod_nil, zero_le_one]
  have hcs : ∀ (K : List (Fin s)) (w₁ w₂),
      |B K y w₁ w₂| ≤ (K.map b).prod * Real.sqrt (B [] y w₁ w₁) * Real.sqrt (B [] y w₂ w₂) := by
    intro K w₁ w₂
    have h := abs_weighted_lognormal_l2_le hψ_meas hψ_bdd (listProd_b_nonneg hb K)
      (ae_abs_listProdField_le hb hψ_bdd K) y w₁ w₂
    dsimp only [B, listWeightedL2Form]
    simpa only [weightedL2Form_apply, listProdField, List.map_nil, List.prod_nil, one_mul] using h
  have hmain := energy_norm_listCoordDeriv_le_direct hb B
    (hasDerivAt_listWeightedL2Form_update
      (μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
      (E := EuclideanSpace ℝ (Fin (d + 1))) hb hψ_meas hψ_bdd)
    hGU y hvar hnn hcs L
  have hlhs : Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y
        (listCoordDeriv L U y) (listCoordDeriv L U y)) =
      Real.sqrt (B [] y (listCoordDeriv L (fun z ↦ G (U z)) y)
        (listCoordDeriv L (fun z ↦ G (U z)) y)) :=
    congrArg Real.sqrt ((hnil_pt y _ _).symm.trans
      (congrArg (fun v ↦ B [] y v v) (clm_comp_listCoordDeriv G L hU y).symm))
  have hrhs : ((L.length.factorial : ℝ) / (Real.log 2) ^ L.length) * (L.map b).prod *
        Real.sqrt (B [] y (G (U y)) (G (U y))) =
      ((L.length.factorial : ℝ) / (Real.log 2) ^ L.length) * (L.map b).prod *
        Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y (U y) (U y)) :=
    congrArg (fun t ↦ _ * Real.sqrt t) (hnil_pt y (U y) (U y))
  exact hlhs.trans_le (hmain.trans_eq hrhs)

private lemma mul_exp_neg_mul_exp (a b : ℝ) : Real.exp (-a) * (Real.exp a * b) = b := by
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private lemma exp_neg_zero_mul (c : ℝ) : Real.exp (-(0 : Fin 1 → ℝ) 0) * c = c := by simp

private lemma sqrt_mul_norm_mul_sqrt_mul_norm {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    (Real.sqrt c * a) * (Real.sqrt c * b) = c * a * b := by
  rw [show (Real.sqrt c * a) * (Real.sqrt c * b) = (Real.sqrt c * Real.sqrt c) * a * b by ring,
    Real.mul_self_sqrt hc]

private lemma le_inv_sqrt_mul_sqrt_of_mul_sq_le {a g c : ℝ} (ha : 0 < a) (hg : 0 ≤ g)
    (h : a * g ^ 2 ≤ c) : g ≤ (Real.sqrt a)⁻¹ * Real.sqrt c := by
  have hsq := Real.sqrt_le_sqrt h; rw [Real.sqrt_mul ha.le, Real.sqrt_sq hg] at hsq
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr ha)).mpr hsq

private lemma sqrt_le_of_sq_le_mul {e c : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (h : e ^ 2 ≤ c * e) :
    e ≤ c :=
  (eq_or_lt_of_le he).elim (fun h0 ↦ h0 ▸ hc) fun hp ↦ le_of_mul_le_mul_right (sq e ▸ h) hp

/-- First-order mixed parametric partial derivative bound for the lognormal quantity of interest
(Kuo–Schwab–Sloan 2012; Graham–Kuo–Nichols–Scheichl–Schwab–Sloan 2015, Theorem 14): when `f` and
`𝒢` satisfy gradient-seminorm bounds with constants `M_f, M_𝒢 ≥ 0`, every subset `u ⊆ Fin s` obeys
`|∂^{e_u} Q(y)| ≤ (|u|! / (log 2)^{|u|}) (∏_{j ∈ u} b_j) (M_f M_𝒢) ∏_{j=1}^s exp(b_j |y_j|)`. -/
theorem abs_mixedPartialDeriv_lognormalQoI_le
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hb : ∀ j, 0 ≤ b j)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    {f 𝒢 : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)} {M_f M_𝒢 : ℝ}
    (hMf_nn : 0 ≤ M_f) (hM𝒢_nn : 0 ≤ M_𝒢)
    (hf : ∀ v : TauCeti.W1p0 volume Omega 2,
      |f v| ≤ M_f * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)‖)
    (h𝒢 : ∀ v : TauCeti.W1p0 volume Omega 2,
      |𝒢 v| ≤ M_𝒢 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)‖)
    (u : Finset (Fin s)) (y : Fin s → ℝ) :
    |QMC.mixedPartialDeriv (fun j ↦ if j ∈ u then 1 else 0)
        (lognormalQoI hOmega hψ_meas hψ_bdd f 𝒢) y| ≤
      ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j) * (M_f * M_𝒢) *
        ∏ j : Fin s, Real.exp (b j * |y j|) := by
  let amin := Real.exp (-∑ j : Fin s, b j * |y j|)
  have hamin_pos : 0 < amin := Real.exp_pos _
  have hgrad_le_energy : ∀ w : TauCeti.W1p0 volume Omega 2,
      ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2)‖ ≤
        (Real.sqrt amin)⁻¹ *
          Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y w w) := fun w ↦
    le_inv_sqrt_mul_sqrt_of_mul_sq_le hamin_pos (norm_nonneg _)
      (exp_neg_sum_mul_norm_gradient_sq_le_lognormalDirichletForm_self hψ_meas hψ_bdd y w)
  let uy := lognormalSolution hOmega hψ_meas hψ_bdd f y
  have huy_energy : Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y uy uy) ≤
      M_f * (Real.sqrt amin)⁻¹ := by
    let E0 := Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y uy uy)
    refine sqrt_le_of_sq_le_mul (Real.sqrt_nonneg _) (by positivity) ?_
    calc E0 ^ 2 = lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y uy uy :=
          Real.sq_sqrt (lognormalDirichletForm_self_nonneg hψ_meas hψ_bdd y uy)
      _ ≤ |f uy| := (le_abs_self _).trans_eq (congrArg abs
          (lognormalDirichletForm_lognormalSolution hOmega hψ_meas hψ_bdd f y uy))
      _ ≤ M_f * ((Real.sqrt amin)⁻¹ * E0) :=
          (hf uy).trans (mul_le_mul_of_nonneg_left (hgrad_le_energy uy) hMf_nn)
      _ = (M_f * (Real.sqrt amin)⁻¹) * E0 := by ring
  let L := (List.finRange s).filter (· ∈ u)
  have hL_nodup : L.Nodup := (List.nodup_finRange s).filter _
  have hL_toFinset : L.toFinset = u := by ext j; simp [L]
  have hcoeff_eq : ((L.length.factorial : ℝ) / (Real.log 2) ^ L.length) * (L.map b).prod =
      ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j) := by
    rw [← List.toFinset_card_of_nodup hL_nodup, ← List.prod_toFinset b hL_nodup, hL_toFinset]
  let wu := listCoordDeriv L (lognormalSolution hOmega hψ_meas hψ_bdd f) y
  have hderiv_eq : QMC.mixedPartialDeriv (fun j ↦ if j ∈ u then 1 else 0)
        (lognormalQoI hOmega hψ_meas hψ_bdd f 𝒢) y = 𝒢 wu :=
    (mixedPartialDeriv_eq_listCoordDeriv u
      (contDiff_lognormalQoI hOmega hb hψ_meas hψ_bdd f 𝒢) y).trans
      ((congrArg (fun F ↦ listCoordDeriv L F y)
        (lognormalQoI_def hOmega hψ_meas hψ_bdd f 𝒢)).trans
        (clm_comp_listCoordDeriv 𝒢 L (contDiff_lognormalSolution hOmega hb hψ_meas hψ_bdd f) y))
  have hwu_energy : Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y wu wu) ≤
      (((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j)) *
        Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y uy uy) :=
    (energy_norm_listCoordDeriv_lognormalSolution_le hOmega hb hψ_meas hψ_bdd f y L).trans_eq
      (congrArg (· * Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y uy uy))
        hcoeff_eq)
  have hlog_nn : 0 ≤ ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_pos one_lt_two).le _))
      (Finset.prod_nonneg fun j _ ↦ hb j)
  have hamin_inv : (Real.sqrt amin)⁻¹ * (Real.sqrt amin)⁻¹ =
      ∏ j : Fin s, Real.exp (b j * |y j|) := by
    rw [← mul_inv, Real.mul_self_sqrt hamin_pos.le]; dsimp only [amin]
    rw [Real.exp_neg, inv_inv, Real.exp_sum]
  refine (congrArg abs hderiv_eq).le.trans ?_
  calc |𝒢 wu|
      ≤ M_𝒢 * ((Real.sqrt amin)⁻¹ *
          Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y wu wu)) :=
        (h𝒢 wu).trans (mul_le_mul_of_nonneg_left (hgrad_le_energy wu) hM𝒢_nn)
    _ ≤ M_𝒢 * ((Real.sqrt amin)⁻¹ *
          ((((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j)) *
            (M_f * (Real.sqrt amin)⁻¹))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hwu_energy.trans (mul_le_mul_of_nonneg_left huy_energy hlog_nn)) (by positivity)) hM𝒢_nn
    _ = ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j) * (M_f * M_𝒢) *
          ∏ j : Fin s, Real.exp (b j * |y j|) := by rw [← hamin_inv]; ring

private lemma abs_dual_le_sqrt_mul_of_inv_mul_norm_sq_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C g : ℝ} (hC : 0 < C) (hg : 0 ≤ g) {v : V} (hv : C⁻¹ * ‖v‖ ^ 2 ≤ g ^ 2)
    (ℓ : StrongDual ℝ V) : |ℓ v| ≤ (Real.sqrt C * ‖ℓ‖) * g := by
  have hsq := Real.sqrt_le_sqrt ((inv_mul_le_iff₀ hC).mp hv)
  rw [Real.sqrt_sq (norm_nonneg v), Real.sqrt_mul hC.le, Real.sqrt_sq hg] at hsq
  exact (Real.norm_eq_abs _ ▸ ℓ.le_opNorm v).trans
    ((mul_le_mul_of_nonneg_left hsq (norm_nonneg ℓ)).trans_eq (by ring))

/-- Automatic `StrongDual`-norm corollary of `abs_mixedPartialDeriv_lognormalQoI_le` using the slab
Poincaré constant `1 + max(b₀ - a₀, 0)^2`. -/
theorem abs_mixedPartialDeriv_lognormalQoI_le_of_strongDual
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hb : ∀ j, 0 ≤ b j)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f 𝒢 : StrongDual ℝ (TauCeti.W1p0 volume Omega 2))
    (u : Finset (Fin s)) (y : Fin s → ℝ) :
    |QMC.mixedPartialDeriv (fun j ↦ if j ∈ u then 1 else 0)
        (lognormalQoI hOmega hψ_meas hψ_bdd f 𝒢) y| ≤
      ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) * (∏ j ∈ u, b j) *
        (1 + max (b₀ - a₀) 0 ^ 2) * ‖f‖ * ‖𝒢‖ * ∏ j : Fin s, Real.exp (b j * |y j|) := by
  have hCP_pos : 0 < (1 + max (b₀ - a₀) 0 ^ 2 : ℝ) := by positivity
  have hdual : ∀ (ℓ : StrongDual ℝ (TauCeti.W1p0 volume Omega 2))
      (v : TauCeti.W1p0 volume Omega 2),
      |ℓ v| ≤ (Real.sqrt (1 + max (b₀ - a₀) 0 ^ 2) * ‖ℓ‖) *
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)‖ := fun ℓ v ↦
    abs_dual_le_sqrt_mul_of_inv_mul_norm_sq_le hCP_pos (norm_nonneg _)
      ((TauCeti.W1p0.mul_norm_sq_le_dirichletForm_self_of_subset_slab hOmega v).trans_eq
        (TauCeti.W1p0.dirichletForm_apply_self v)) ℓ
  have hmain := abs_mixedPartialDeriv_lognormalQoI_le hOmega hb hψ_meas hψ_bdd
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg 𝒢)) (hdual f) (hdual 𝒢) u y
  have hcoeff := sqrt_mul_norm_mul_sqrt_mul_norm hCP_pos.le ‖f‖ ‖𝒢‖
  rw [hcoeff] at hmain
  simpa only [mul_assoc] using hmain

end SlabSmoothnessAndDerivatives

end SmoothnessAndMixedDerivatives

/-! ### Concrete non-degenerate instantiation on the open unit square `(-1, 1)^2` -/

section ConcreteSquareWitness

/-- The open square `(-1, 1)^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def openUnitSquare2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (-1 : ℝ) 1}, by
    have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (-1 : ℝ) 1} =
        ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Ioo (-1 : ℝ) 1 := by ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous⟩

/-- Containment of `openUnitSquare2D = (-1, 1)^2` in the coordinate slab `[-1, 1] × ℝ`. -/
theorem openUnitSquare2D_subset_slab :
    ∀ x ∈ (openUnitSquare2D : Set (EuclideanSpace ℝ (Fin 2))), x 0 ∈ Icc (-1 : ℝ) 1 :=
  fun _ hx ↦ Ioo_subset_Icc_self (hx 0)

private lemma mixedPartialDeriv_exp_neg_mul (c : ℝ) :
    QMC.mixedPartialDeriv (fun _ : Fin 1 ↦ 1) (fun y : Fin 1 → ℝ ↦ Real.exp (-y 0) * c) 0 = -c := by
  rw [QMC.mixedPartialDeriv_succ]
  have hslice : (fun t : ℝ ↦ QMC.mixedPartialDeriv (Fin.tail (fun _ : Fin 1 ↦ 1))
        (fun z : Fin 0 → ℝ ↦ Real.exp (-(Fin.cons t z : Fin 1 → ℝ) 0) * c)
        (Fin.tail (0 : Fin 1 → ℝ))) = fun t : ℝ ↦ Real.exp (-t) * c := by
    ext1 t; simp [QMC.mixedPartialDeriv_zero_dim]
  rw [hslice, iteratedDeriv_one]
  exact (by simpa using (((hasDerivAt_id (0 : ℝ)).neg.exp).mul_const c) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * c) (-c) ((0 : Fin 1 → ℝ) 0)).deriv

private lemma exists_nontrivial_lognormalQoI_of_witness {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {i₀ : Fin (d + 1)} {a₀ b₀ : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (w₀ : TauCeti.W1p0 volume Omega 2) (f : StrongDual ℝ (TauCeti.W1p0 volume Omega 2))
    (hf_eq : ∀ v, f v = TauCeti.W1p0.dirichletForm volume Omega w₀ v) (hfw₀_pos : 0 < f w₀)
    (ψ : Fin 1 → EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hψ_eq : ∀ x, ψ 0 x = 1)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {b : Fin 1 → ℝ}
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j) :
    0 < lognormalQoI hOmega hψ_meas hψ_bdd f f 0 ∧
      QMC.mixedPartialDeriv (fun _ : Fin 1 ↦ 1) (lognormalQoI hOmega hψ_meas hψ_bdd f f) 0 ≠ 0 := by
  have hsol : ∀ y : Fin 1 → ℝ,
      lognormalSolution hOmega hψ_meas hψ_bdd f y = Real.exp (-y 0) • w₀ := fun y ↦ by
    symm; refine eq_lognormalSolution hOmega hψ_meas hψ_bdd fun v ↦ ?_
    have hint : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), lognormalField ψ y x *
          ⟪TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ = Real.exp (y 0) *
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          ⟪TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ :=
      (integral_congr_ae (ae_of_all _ fun x ↦ congrArg (· * _) (by
        rw [lognormalField_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, hψ_eq x, mul_one]))).trans
        (integral_const_mul (Real.exp (y 0)) _)
    have hbw₀ : lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y w₀ v =
        Real.exp (y 0) * f v :=
      (lognormalDirichletForm_apply hψ_meas hψ_bdd y w₀ v).trans (hint.trans (congrArg
        (Real.exp (y 0) * ·)
        ((TauCeti.W1p0.dirichletForm_apply (mu := volume) (Omega := Omega) w₀ v).symm.trans
          (hf_eq v).symm)))
    have hs := congrArg (fun T : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ↦ T v)
      ((lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y).map_smul (Real.exp (-y 0)) w₀)
    exact hs.trans ((smul_apply _ _ _).trans
      ((smul_eq_mul _ _).trans ((congrArg (Real.exp (-y 0) * ·) hbw₀).trans
        (mul_exp_neg_mul_exp (y 0) (f v)))))
  have hQoI : lognormalQoI hOmega hψ_meas hψ_bdd f f = fun y : Fin 1 → ℝ ↦
      Real.exp (-y 0) * f w₀ := by
    ext1 y
    exact (lognormalQoI_apply hOmega hψ_meas hψ_bdd f f y).trans
      ((congrArg f (hsol y)).trans (f.map_smul (Real.exp (-y 0)) w₀))
  have h0 : lognormalQoI hOmega hψ_meas hψ_bdd f f 0 = f w₀ :=
    (congrArg (fun g ↦ g 0) hQoI).trans (exp_neg_zero_mul (f w₀))
  have hd : QMC.mixedPartialDeriv (fun _ : Fin 1 ↦ 1) (lognormalQoI hOmega hψ_meas hψ_bdd f f) 0 =
      -f w₀ := (congrArg (fun F ↦ QMC.mixedPartialDeriv (fun _ : Fin 1 ↦ 1) F 0) hQoI).trans
    (mixedPartialDeriv_exp_neg_mul (f w₀))
  exact ⟨lt_of_lt_of_eq hfw₀_pos h0.symm, fun h ↦ neg_ne_zero.mpr hfw₀_pos.ne' (hd.symm.trans h)⟩

private lemma exists_nontrivial_lognormalQoI_of_slab {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {i₀ : Fin (d + 1)} {a₀ b₀ : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty) :
    ∃ (ψ : Fin 1 → EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (b : Fin 1 → ℝ)
      (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
      (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        |ψ j x| ≤ b j)
      (f 𝒢 : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)), (∀ j, 0 ≤ b j) ∧
      0 < lognormalQoI hOmega hψ_meas hψ_bdd f 𝒢 0 ∧ QMC.mixedPartialDeriv (fun _ : Fin 1 ↦ 1)
        (lognormalQoI hOmega hψ_meas hψ_bdd f 𝒢) 0 ≠ 0 := by
  refine (TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Omega) (p := 2) hne).elim
    fun w₀ hw₀_val ↦ ?_
  have hw₀_pos : 0 < ‖w₀‖ := by
    have hv_pos : 0 < ‖TauCeti.W1p.value (w₀ : TauCeti.W1p volume Omega 2)‖ :=
      norm_pos_iff.mpr hw₀_val
    exact lt_of_lt_of_le hv_pos
      ((TauCeti.W1p.norm_value_le _).trans_eq (Submodule.norm_coe w₀).symm)
  have hfw₀_pos : 0 < TauCeti.W1p0.dirichletForm volume Omega w₀ w₀ := lt_of_lt_of_le
    (mul_pos (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))
      (sq_pos_of_pos hw₀_pos))
    (TauCeti.W1p0.mul_norm_sq_le_dirichletForm_self_of_subset_slab hOmega w₀)
  let ψ : Fin 1 → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  have hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    fun _ ↦ aestronglyMeasurable_const
  have hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j := fun _ ↦ ae_of_all _ fun _ ↦ by dsimp only [ψ, b]; norm_num
  have hres := exists_nontrivial_lognormalQoI_of_witness hOmega w₀
    (TauCeti.W1p0.dirichletForm volume Omega w₀) (fun _ ↦ rfl) hfw₀_pos ψ
    (fun _ ↦ rfl) hψ_meas hψ_bdd
  exact ⟨ψ, b, hψ_meas, hψ_bdd, TauCeti.W1p0.dirichletForm volume Omega w₀,
    TauCeti.W1p0.dirichletForm volume Omega w₀, fun _ ↦ zero_le_one, hres⟩

/-- Concrete non-degenerate witness on `openUnitSquare2D = (-1, 1)^2 ⊆ ℝ^2`: there exist bounded
measurable spatial modes `ψ` (`0 ≤ b_j`) and continuous linear functionals `f, 𝒢 ∈ H^{-1}((-1,1)^2)`
such that `lognormalQoI` is strictly positive at `y = 0` and has non-vanishing first partial
derivative at `y = 0`. -/
theorem exists_nontrivial_lognormalQoI_openUnitSquare2D :
    ∃ (ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (b : Fin 1 → ℝ)
      (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
        (volume.restrict (openUnitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (openUnitSquare2D : Set (EuclideanSpace ℝ (Fin 2))),
        |ψ j x| ≤ b j)
      (f 𝒢 : StrongDual ℝ (TauCeti.W1p0 volume openUnitSquare2D 2)),
      (∀ j, 0 ≤ b j) ∧
      0 < lognormalQoI openUnitSquare2D_subset_slab hψ_meas hψ_bdd f 𝒢 0 ∧
      QMC.mixedPartialDeriv (fun _ : Fin 1 ↦ 1)
        (lognormalQoI openUnitSquare2D_subset_slab hψ_meas hψ_bdd f 𝒢) 0 ≠ 0 :=
  exists_nontrivial_lognormalQoI_of_slab openUnitSquare2D_subset_slab
    ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
end ConcreteSquareWitness
end EllipticPDE
