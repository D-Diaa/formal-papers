module

public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Variational Well-Posedness of Parametric Lognormal Elliptic PDEs

This module formalizes the parametric lognormal diffusion coefficient
`a(x; y) = exp(∑_{j=1}^s y_j ψ_j(x))`, its two-sided pointwise ellipticity envelopes, the
associated symmetric Dirichlet bilinear form `B_y(u, v) = ∫_Ω a(x; y) ⟪∇u(x), ∇v(x)⟫ dx` on
`H^1_0(Ω)` (`TauCeti.W1p0 volume Omega 2`), slab Friedrichs–Poincaré coercivity, and the unique
Lax–Milgram weak solution and linear quantity of interest for divergence-form elliptic equations
`-∇ · (a(x; y) ∇u(x; y)) = f`, proved under standard Lean axioms.

## Main declarations

- `EllipticPDE.lognormalField`, `EllipticPDE.exp_neg_sum_le_lognormalField`,
  `EllipticPDE.lognormalField_le_exp_sum`, `EllipticPDE.inv_prod_exp_le_lognormalField`,
  `EllipticPDE.lognormalField_le_prod_exp`: parametric lognormal diffusion field and two-sided
  additive and multiplicative pointwise ellipticity envelopes.
- `EllipticPDE.lognormalDirichletForm`, `EllipticPDE.lognormalDirichletForm_symm`,
  `EllipticPDE.lognormalDirichletForm_self_nonneg`,
  `EllipticPDE.exp_neg_sum_mul_norm_gradient_sq_le_lognormalDirichletForm_self`,
  `EllipticPDE.lognormalDirichletForm_self_le_exp_sum_mul_norm_gradient_sq`,
  `EllipticPDE.abs_lognormalDirichletForm_le_sqrt_mul_sqrt`: symmetric parametric Dirichlet
  bilinear form, two-sided `L^2`-gradient energy bounds, and weighted energy Cauchy–Schwarz
  inequality.
- `EllipticPDE.mul_norm_sq_le_lognormalDirichletForm_self`,
  `EllipticPDE.isCoercive_lognormalDirichletForm`, `EllipticPDE.lognormalSolution`,
  `EllipticPDE.eq_lognormalSolution`, `EllipticPDE.existsUnique_lognormalSolution`,
  `EllipticPDE.lognormalQoI`: slab coercivity on `H^1_0(Ω)`, Lax–Milgram weak solution,
  variational uniqueness, and linear goal functional evaluation.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Lognormal diffusion coefficient and pointwise ellipticity bounds -/

/-- Parametric lognormal diffusion coefficient `a(x; y) = exp(∑_{j=1}^s y_j ψ_j(x))` induced by `s`
spatial basis functions `ψ_j : X → ℝ` and a parameter vector `y ∈ ℝ^s`. -/
def lognormalField {s : ℕ} {X : Type*} (ψ : Fin s → X → ℝ) (y : Fin s → ℝ) (x : X) : ℝ :=
  Real.exp (∑ j : Fin s, y j * ψ j x)

section LognormalField

variable {s : ℕ} {X : Type*}

/-- Explicit lambda formula for `lognormalField`. -/
theorem lognormalField_def (ψ : Fin s → X → ℝ) (y : Fin s → ℝ) :
    lognormalField ψ y = fun x ↦ Real.exp (∑ j : Fin s, y j * ψ j x) := by rfl

/-- Pointwise evaluation formula for `lognormalField`. -/
@[simp, grind =]
theorem lognormalField_apply (ψ : Fin s → X → ℝ) (y : Fin s → ℝ) (x : X) :
    lognormalField ψ y x = Real.exp (∑ j : Fin s, y j * ψ j x) := by rfl

/-- Strict positivity `0 < a(x; y)` of the lognormal diffusion field at every `(y, x)`. -/
theorem lognormalField_pos (ψ : Fin s → X → ℝ) (y : Fin s → ℝ) (x : X) :
    0 < lognormalField ψ y x := Real.exp_pos _

/-- Nonnegativity `0 ≤ a(x; y)` of the lognormal diffusion field at every `(y, x)`. -/
theorem lognormalField_nonneg (ψ : Fin s → X → ℝ) (y : Fin s → ℝ) (x : X) :
    0 ≤ lognormalField ψ y x := (lognormalField_pos ψ y x).le

/-- At parameter `y = 0`, the lognormal diffusion coefficient reduces identically to `1`. -/
@[grind =]
theorem lognormalField_zero (ψ : Fin s → X → ℝ) (x : X) : lognormalField ψ 0 x = 1 := by
  simp [lognormalField_apply]

/-- Pointwise lower ellipticity bound `exp(-∑_{j=1}^s b_j |y_j|) ≤ a(x; y)` whenever
`|ψ_j(x)| ≤ b_j` for all `j`. -/
theorem exp_neg_sum_le_lognormalField {ψ : Fin s → X → ℝ} {b : Fin s → ℝ} {x : X}
    (hψ : ∀ j : Fin s, |ψ j x| ≤ b j) (y : Fin s → ℝ) :
    Real.exp (-∑ j : Fin s, b j * |y j|) ≤ lognormalField ψ y x := by
  rw [lognormalField_apply, Real.exp_le_exp, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : |y j * ψ j x| ≤ b j * |y j| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hψ j) (abs_nonneg _)
  exact (neg_le_neg h1).trans (neg_abs_le _)

/-- Pointwise upper bound `a(x; y) ≤ exp(∑_{j=1}^s b_j |y_j|)` whenever `|ψ_j(x)| ≤ b_j` for all
`j`. -/
theorem lognormalField_le_exp_sum {ψ : Fin s → X → ℝ} {b : Fin s → ℝ} {x : X}
    (hψ : ∀ j : Fin s, |ψ j x| ≤ b j) (y : Fin s → ℝ) :
    lognormalField ψ y x ≤ Real.exp (∑ j : Fin s, b j * |y j|) := by
  rw [lognormalField_apply, Real.exp_le_exp]
  refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hψ j) (abs_nonneg _)

/-- Multiplicative form `(∏_{j=1}^s exp(b_j |y_j|))⁻¹ ≤ a(x; y)` of the pointwise lower ellipticity
bound. -/
theorem inv_prod_exp_le_lognormalField {ψ : Fin s → X → ℝ} {b : Fin s → ℝ} {x : X}
    (hψ : ∀ j : Fin s, |ψ j x| ≤ b j) (y : Fin s → ℝ) :
    (∏ j : Fin s, Real.exp (b j * |y j|))⁻¹ ≤ lognormalField ψ y x := by
  rw [← Real.exp_sum, ← Real.exp_neg]; exact exp_neg_sum_le_lognormalField hψ y

/-- Multiplicative form `a(x; y) ≤ ∏_{j=1}^s exp(b_j |y_j|)` of the pointwise upper bound. -/
theorem lognormalField_le_prod_exp {ψ : Fin s → X → ℝ} {b : Fin s → ℝ} {x : X}
    (hψ : ∀ j : Fin s, |ψ j x| ≤ b j) (y : Fin s → ℝ) :
    lognormalField ψ y x ≤ ∏ j : Fin s, Real.exp (b j * |y j|) := by
  rw [← Real.exp_sum]; exact lognormalField_le_exp_sum hψ y

end LognormalField

/-! ### Bounded measurable `L^2` multiplication forms -/

private def IsBddMeas {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) : Prop :=
  AEStronglyMeasurable g μ ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |g x| ≤ M

private lemma IsBddMeas.integrable_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g f : α → ℝ} (hg : IsBddMeas μ g) (hf : Integrable f μ) :
    Integrable (fun x ↦ g x * f x) μ := by
  rcases hg with ⟨hm, M, _, hb⟩
  refine (hf.norm.const_mul M).mono' (hm.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma abs_integral_mul_inner_l2_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_bdd : ∀ᵐ x ∂μ, |g x| ≤ M) (U V : Lp E 2 μ) :
    |∫ x, g x * ⟪U x, V x⟫_ℝ ∂μ| ≤ M * (‖U‖ * ‖V‖) := by
  have hint_norm : Integrable (fun x ↦ M * (‖U x‖ * ‖V x‖)) μ :=
    (((Lp.memLp U).norm).integrable_mul ((Lp.memLp V).norm)).const_mul M
  calc |∫ x, g x * ⟪U x, V x⟫_ℝ ∂μ|
      ≤ ∫ x, M * (‖U x‖ * ‖V x‖) ∂μ := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hint_norm ?_
        filter_upwards [hg_bdd] with x hx; rw [norm_mul, Real.norm_eq_abs]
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

private def weightedL2Form {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : α → ℝ) (hg : IsBddMeas μ g) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun U V ↦ ∫ x, g x * ⟪U x, V x⟫_ℝ ∂μ)
      (fun U₁ U₂ V ↦ by
        rw [← integral_add (hg.integrable_mul (L2.integrable_inner U₁ V))
          (hg.integrable_mul (L2.integrable_inner U₂ V))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add U₁ U₂] with x hx
        rw [hx, Pi.add_apply, inner_add_left, mul_add])
      (fun c U V ↦ by
        rw [smul_eq_mul, ← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c U] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_left]; ring)
      (fun U V₁ V₂ ↦ by
        rw [← integral_add (hg.integrable_mul (L2.integrable_inner U V₁))
          (hg.integrable_mul (L2.integrable_inner U V₂))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add V₁ V₂] with x hx
        rw [hx, Pi.add_apply, inner_add_right, mul_add])
      (fun c U V ↦ by
        rw [smul_eq_mul, ← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c V] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_right]; ring))
    hg.2.choose fun U V ↦ by
      rw [Real.norm_eq_abs, mul_assoc]
      exact abs_integral_mul_inner_l2_le hg.2.choose_spec.1 hg.2.choose_spec.2 U V

private lemma aestronglyMeasurable_lognormalField {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ} {ψ : Fin s → α → ℝ} (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (y : Fin s → ℝ) :
    AEStronglyMeasurable (lognormalField ψ y) μ := by
  rw [lognormalField_def]
  exact Real.continuous_exp.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hψ_meas j).const_mul (y j))

private lemma ae_abs_lognormalField_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j) (y : Fin s → ℝ) :
    ∀ᵐ x ∂μ, |lognormalField ψ y x| ≤ Real.exp (∑ j : Fin s, b j * |y j|) := by
  filter_upwards [ae_all_iff.mpr hψ_bdd] with x hx
  rw [abs_of_nonneg (lognormalField_nonneg ψ y x)]; exact lognormalField_le_exp_sum hx y

private lemma isBddMeas_lognormalField {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ} {ψ : Fin s → α → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (hψ_bdd : ∀ j, ∀ᵐ x ∂μ, |ψ j x| ≤ b j)
    (y : Fin s → ℝ) : IsBddMeas μ (lognormalField ψ y) :=
  ⟨aestronglyMeasurable_lognormalField hψ_meas y,
    Real.exp (∑ j : Fin s, b j * |y j|), Real.exp_nonneg _, ae_abs_lognormalField_le hψ_bdd y⟩

/-! ### Parametric weak bilinear form and Lax–Milgram solution on `H^1_0(Ω)` -/

/-- Parametric symmetric weak bilinear form
`B_y(u, v) = ∫_Ω a(x; y) ⟪∇u(x), ∇v(x)⟫ dx` on `H^1_0(Ω)` (`TauCeti.W1p0 volume Omega 2`). -/
def lognormalDirichletForm {d s : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {ψ : Fin s → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (y : Fin s → ℝ) :
    TauCeti.W1p0 volume Omega 2 →L[ℝ] TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ :=
  (weightedL2Form (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (EuclideanSpace ℝ (Fin (d + 1))) (lognormalField ψ y)
    (isBddMeas_lognormalField hψ_meas hψ_bdd y)).bilinearComp
    (TauCeti.W1p0.gradientL (mu := volume) (Omega := Omega) (p := 2))
    (TauCeti.W1p0.gradientL (mu := volume) (Omega := Omega) (p := 2))

private lemma abs_apply_le_sqrt_mul_sqrt_of_symm_nonneg {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hnn : ∀ x, 0 ≤ B x x) (u v : V) :
    |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  have hBuu : 0 ≤ B u u := hnn u
  have hBvv : 0 ≤ B v v := hnn v
  have hquad : ∀ t : ℝ, 0 ≤ B v v * t ^ 2 - 2 * B u v * t + B u u := fun t ↦ by
    have h := hnn (u - t • v)
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsym v u] at h
    linarith
  have hdisc : (B u v) ^ 2 ≤ B u u * B v v := by
    by_cases hvv : B v v = 0
    · by_contra hlt; push Not at hlt
      have hne : B u v ≠ 0 := by intro h0; rw [h0, hvv] at hlt; norm_num at hlt
      have hspec := hquad ((B u u + 1) / (2 * B u v))
      rw [hvv, zero_mul, zero_sub] at hspec
      have hcalc : -(2 * B u v) * ((B u u + 1) / (2 * B u v)) + B u u = -1 := by
        field_simp [hne]; ring
      linarith
    · have hvv_pos : 0 < B v v := lt_of_le_of_ne hBvv (Ne.symm hvv)
      have hspec := hquad (B u v / B v v)
      have hcalc : B v v * (B u v / B v v) ^ 2 - 2 * B u v * (B u v / B v v) + B u u =
          B u u - (B u v) ^ 2 / B v v := by
        field_simp [hvv]; ring
      rw [hcalc, sub_nonneg, div_le_iff₀ hvv_pos] at hspec; exact hspec
  rw [← Real.sqrt_mul hBuu, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hdisc

private lemma mul_norm_l2_sq_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) (U : Lp E 2 μ) :
    c * ‖U‖ ^ 2 = ∫ x, c * ⟪U x, U x⟫_ℝ ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]

private lemma isCoercive_of_norm_sq_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ u : V, C * ‖u‖ ^ 2 ≤ B u u) :
    IsCoercive B := by
  refine ⟨C, hC, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact h u

section BiForm

variable {d s : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ψ : Fin s → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {b : Fin s → ℝ}

/-- Explicit integral formula for `lognormalDirichletForm`. -/
@[simp, grind =]
theorem lognormalDirichletForm_apply
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (u v : TauCeti.W1p0 volume Omega 2) :
    lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        lognormalField ψ y x *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  let W := weightedL2Form (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (EuclideanSpace ℝ (Fin (d + 1))) (lognormalField ψ y)
    (isBddMeas_lognormalField hψ_meas hψ_bdd y)
  let G := TauCeti.W1p0.gradientL (mu := volume) (Omega := Omega) (p := 2)
  exact (ContinuousLinearMap.bilinearComp_apply W G G u v).trans
    (congrArg₂ (fun U V ↦ W U V) (TauCeti.W1p0.gradientL_apply u)
      (TauCeti.W1p0.gradientL_apply v))

/-- Symmetry `B_y(u, v) = B_y(v, u)` of `lognormalDirichletForm`. -/
theorem lognormalDirichletForm_symm
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (u v : TauCeti.W1p0 volume Omega 2) :
    lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u v =
      lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y v u := by
  simp only [lognormalDirichletForm_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ congrArg (lognormalField ψ y x * ·)
    (real_inner_comm _ _))

/-- Nonnegativity `0 ≤ B_y(u, u)` of the diagonal lognormal Dirichlet energy. -/
theorem lognormalDirichletForm_self_nonneg
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (u : TauCeti.W1p0 volume Omega 2) :
    0 ≤ lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u u := by
  rw [lognormalDirichletForm_apply]
  exact integral_nonneg fun x ↦ mul_nonneg (lognormalField_nonneg ψ y x) real_inner_self_nonneg

/-- Uniform lower ellipticity bound
`exp(-∑_{j=1}^s b_j |y_j|) ‖∇u‖_{L^2(Ω)}^2 ≤ B_y(u, u)`. -/
theorem exp_neg_sum_mul_norm_gradient_sq_le_lognormalDirichletForm_self
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (u : TauCeti.W1p0 volume Omega 2) :
    Real.exp (-∑ j : Fin s, b j * |y j|) *
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
      lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u u := by
  let U := TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)
  have hint := L2.integrable_inner (𝕜 := ℝ) U U
  refine (mul_norm_l2_sq_eq_integral _ U).le.trans
    ((integral_mono_ae (hint.const_mul _)
      ((isBddMeas_lognormalField hψ_meas hψ_bdd y).integrable_mul hint) ?_).trans_eq
      (lognormalDirichletForm_apply hψ_meas hψ_bdd y u u).symm)
  filter_upwards [ae_all_iff.mpr hψ_bdd] with x hx
  exact mul_le_mul_of_nonneg_right (exp_neg_sum_le_lognormalField hx y) real_inner_self_nonneg

/-- Uniform upper bound `B_y(u, u) ≤ exp(∑_{j=1}^s b_j |y_j|) ‖∇u‖_{L^2(Ω)}^2`. -/
theorem lognormalDirichletForm_self_le_exp_sum_mul_norm_gradient_sq
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (u : TauCeti.W1p0 volume Omega 2) :
    lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u u ≤
      Real.exp (∑ j : Fin s, b j * |y j|) *
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
  let U := TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)
  refine (lognormalDirichletForm_apply hψ_meas hψ_bdd y u u).le.trans
    ((integral_mono_ae
      ((isBddMeas_lognormalField hψ_meas hψ_bdd y).integrable_mul (L2.integrable_inner U U))
      ((L2.integrable_inner U U).const_mul _) ?_).trans_eq
      (mul_norm_l2_sq_eq_integral _ U).symm)
  filter_upwards [ae_all_iff.mpr hψ_bdd] with x hx
  exact mul_le_mul_of_nonneg_right (lognormalField_le_exp_sum hx y) real_inner_self_nonneg

/-- Weighted energy Cauchy–Schwarz inequality
`|B_y(u, v)| ≤ √(B_y(u, u)) √(B_y(v, v))` for `lognormalDirichletForm`. -/
theorem abs_lognormalDirichletForm_le_sqrt_mul_sqrt
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (u v : TauCeti.W1p0 volume Omega 2) :
    |lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u v| ≤
      Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u u) *
        Real.sqrt (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y v v) :=
  abs_apply_le_sqrt_mul_sqrt_of_symm_nonneg
    (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y)
    (lognormalDirichletForm_symm hψ_meas hψ_bdd y)
    (lognormalDirichletForm_self_nonneg hψ_meas hψ_bdd y) u v

end BiForm

section SlabCoercivity

variable {d s : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {i₀ : Fin (d + 1)} {a₀ b₀ : ℝ}
  {ψ : Fin s → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {b : Fin s → ℝ}

/-- Coercivity lower bound on any slab-contained open domain `Ω ⊆ ℝ^{d+1}`:
`exp(-∑_{j=1}^s b_j |y_j|) (1 + max(b₀ - a₀, 0)^2)⁻¹ ‖u‖_{H^1(Ω)}^2 ≤ B_y(u, u)`. -/
theorem mul_norm_sq_le_lognormalDirichletForm_self
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (u : TauCeti.W1p0 volume Omega 2) :
    Real.exp (-∑ j : Fin s, b j * |y j|) * (1 + max (b₀ - a₀) 0 ^ 2)⁻¹ * ‖u‖ ^ 2 ≤
      lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u u := by
  have h1 : Real.exp (-∑ j : Fin s, b j * |y j|) * (1 + max (b₀ - a₀) 0 ^ 2)⁻¹ * ‖u‖ ^ 2 =
      Real.exp (-∑ j : Fin s, b j * |y j|) * ((1 + max (b₀ - a₀) 0 ^ 2)⁻¹ * ‖u‖ ^ 2) :=
    mul_assoc _ _ _
  have h2 : (1 + max (b₀ - a₀) 0 ^ 2)⁻¹ * ‖u‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ ^ 2 :=
    (TauCeti.W1p0.mul_norm_sq_le_dirichletForm_self_of_subset_slab hOmega u).trans_eq
      (TauCeti.W1p0.dirichletForm_apply_self u)
  exact h1.le.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)).trans
    (exp_neg_sum_mul_norm_gradient_sq_le_lognormalDirichletForm_self hψ_meas hψ_bdd y u))

/-- On any slab-contained open domain `Ω ⊆ ℝ^{d+1}`, `lognormalDirichletForm` is coercive on
`H^1_0(Ω)` for every parameter vector `y ∈ ℝ^s`. -/
theorem isCoercive_lognormalDirichletForm
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (y : Fin s → ℝ) :
    IsCoercive (lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y) :=
  isCoercive_of_norm_sq_le (by positivity)
    (mul_norm_sq_le_lognormalDirichletForm_self hOmega hψ_meas hψ_bdd y)

end SlabCoercivity

/-- Parametric Lax–Milgram weak solution `u(·; y) ∈ H^1_0(Ω)` of
`-∇ · (a(·; y) ∇u(·; y)) = f` for `f ∈ H^{-1}(Ω)`. -/
def lognormalSolution {d s : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {i₀ : Fin (d + 1)} {a₀ b₀ : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    {ψ : Fin s → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) (y : Fin s → ℝ) :
    TauCeti.W1p0 volume Omega 2 :=
  (isCoercive_lognormalDirichletForm hOmega hψ_meas hψ_bdd y).solutionOfFunctional f

/-- Parametric quantity of interest `y ↦ 𝒢(u(·; y))` obtained by applying a goal functional
`𝒢 ∈ H^{-1}(Ω)` to the lognormal weak solution. -/
def lognormalQoI {d s : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {i₀ : Fin (d + 1)} {a₀ b₀ : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    {ψ : Fin s → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {b : Fin s → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f 𝒢 : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) (y : Fin s → ℝ) : ℝ :=
  𝒢 (lognormalSolution hOmega hψ_meas hψ_bdd f y)

section SlabSolutionAPI

variable {d s : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {i₀ : Fin (d + 1)} {a₀ b₀ : ℝ}
  {ψ : Fin s → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {b : Fin s → ℝ}

/-- Explicit Lax–Milgram `solutionOfFunctional` formula for `lognormalSolution`. -/
theorem lognormalSolution_def
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) (y : Fin s → ℝ) :
    lognormalSolution hOmega hψ_meas hψ_bdd f y =
      (isCoercive_lognormalDirichletForm hOmega hψ_meas hψ_bdd y).solutionOfFunctional f := by rfl

/-- Variational equation `B_y(u(·; y), v) = f(v)` satisfied by `lognormalSolution`. -/
@[grind =]
theorem lognormalDirichletForm_lognormalSolution
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) (y : Fin s → ℝ)
    (v : TauCeti.W1p0 volume Omega 2) :
    lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y
        (lognormalSolution hOmega hψ_meas hψ_bdd f y) v = f v :=
  (isCoercive_lognormalDirichletForm hOmega hψ_meas hψ_bdd y).apply_solutionOfFunctional_eq f v

/-- Uniqueness of the weak solution: any `u ∈ H^1_0(Ω)` satisfying `B_y(u, v) = f(v)` for all `v`
coincides with `lognormalSolution`. -/
theorem eq_lognormalSolution
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    {f : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)} {y : Fin s → ℝ}
    {u : TauCeti.W1p0 volume Omega 2}
    (hu : ∀ v, lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u v = f v) :
    u = lognormalSolution hOmega hψ_meas hψ_bdd f y :=
  (isCoercive_lognormalDirichletForm hOmega hψ_meas hψ_bdd y).eq_solutionOfFunctional hu

/-- Existence and uniqueness `∃! u ∈ H^1_0(Ω), ∀ v, B_y(u, v) = f(v)` of the weak solution. -/
theorem existsUnique_lognormalSolution
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) (y : Fin s → ℝ) :
    ∃! u : TauCeti.W1p0 volume Omega 2,
      ∀ v, lognormalDirichletForm (Omega := Omega) hψ_meas hψ_bdd y u v = f v :=
  (isCoercive_lognormalDirichletForm hOmega hψ_meas hψ_bdd y).existsUnique_forall_eq f

/-- Explicit lambda formula for `lognormalQoI`. -/
theorem lognormalQoI_def
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f 𝒢 : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) :
    lognormalQoI hOmega hψ_meas hψ_bdd f 𝒢 =
      fun y ↦ 𝒢 (lognormalSolution hOmega hψ_meas hψ_bdd f y) := by rfl

/-- Evaluation formula for `lognormalQoI`. -/
@[simp, grind =]
theorem lognormalQoI_apply
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i₀ ∈ Icc a₀ b₀)
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hψ_bdd : ∀ j, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |ψ j x| ≤ b j)
    (f 𝒢 : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) (y : Fin s → ℝ) :
    lognormalQoI hOmega hψ_meas hψ_bdd f 𝒢 y =
      𝒢 (lognormalSolution hOmega hψ_meas hψ_bdd f y) := by rfl

end SlabSolutionAPI

end EllipticPDE
