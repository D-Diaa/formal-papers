module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Discrete Quadrature Inner Products, Hyperinterpolation, and Galerkin Systems

This file develops discrete quadrature inner products `Quadrature.quadInner`,
exactness `Quadrature.IsQuadratureExactOn`, discrete orthonormality `Quadrature.IsQuadOrthonormal`,
Sloan's hyperinterpolation operator `Quadrature.hyperinterp` with its $L^2(\mu)$ error bound,
discrete Galerkin stiffness-mass linear systems (`Quadrature.stiffnessMatrix`,
`Quadrature.massMatrix`), and `[Nontrivial]` witnesses on `Fin 2`.

## Main declarations

* `Quadrature.quadInner`, `Quadrature.sq_quadInner_le`, `Quadrature.quadInner_add_self_le`.
* `Quadrature.IsQuadratureExactOn`, `Quadrature.IsQuadOrthonormal`,
  `Quadrature.IsQuadratureExactOn.isQuadOrthonormal`.
* `Quadrature.hyperinterp`, `Quadrature.hyperinterpLinear`, `Quadrature.hyperinterp_idempotent`,
  `Quadrature.quadInner_hyperinterp_self_le`, `Quadrature.l2_error_sub_hyperinterp_le`,
  `Quadrature.l2_error_sub_hyperinterp_le_of_aestronglyMeasurable`.
* `Quadrature.stiffnessMatrix`, `Quadrature.massMatrix`, `Quadrature.massMatrix_posSemidef`,
  `Quadrature.galerkin_system_iff`, `Quadrature.massMatrix_eq_one_iff_isQuadOrthonormal`.
* Positive & negative `[Nontrivial]` `Fin 2` witnesses (`Quadrature.isQuadOrthonormal_finTwo`,
  `Quadrature.isQuadratureExactOn_finTwo`, `Quadrature.not_isQuadOrthonormal_finTwo_asymmetric`,
  `Quadrature.not_isQuadratureExactOn_finTwo_unit`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Quadrature

/-! ### Discrete quadrature inner product -/

section QuadInner

variable {α κ : Type*} [Fintype κ]

/-- Discrete quadrature inner product `∑ l, w l * u (x l) * v (x l)` on `α → ℝ`. -/
def quadInner (w : κ → ℝ) (x : κ → α) (u v : α → ℝ) : ℝ :=
  ∑ l : κ, w l * u (x l) * v (x l)

theorem quadInner_def (w : κ → ℝ) (x : κ → α) (u v : α → ℝ) :
    quadInner w x u v = ∑ l : κ, w l * u (x l) * v (x l) := rfl

@[simp, grind =]
theorem quadInner_apply (w : κ → ℝ) (x : κ → α) (u v : α → ℝ) :
    quadInner w x u v = ∑ l : κ, w l * u (x l) * v (x l) := rfl

/-- Symmetry of `Quadrature.quadInner`. -/
theorem quadInner_comm (w : κ → ℝ) (x : κ → α) (u v : α → ℝ) :
    quadInner w x u v = quadInner w x v u := by
  simp only [quadInner_apply]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Left additivity of `Quadrature.quadInner`. -/
theorem quadInner_add_left (w : κ → ℝ) (x : κ → α) (u₁ u₂ v : α → ℝ) :
    quadInner w x (u₁ + u₂) v = quadInner w x u₁ v + quadInner w x u₂ v := by
  simp only [quadInner_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Right additivity of `Quadrature.quadInner`. -/
theorem quadInner_add_right (w : κ → ℝ) (x : κ → α) (u v₁ v₂ : α → ℝ) :
    quadInner w x u (v₁ + v₂) = quadInner w x u v₁ + quadInner w x u v₂ := by
  rw [quadInner_comm, quadInner_add_left, quadInner_comm w x v₁ u, quadInner_comm w x v₂ u]

/-- Left scalar homogeneity of `Quadrature.quadInner`. -/
theorem quadInner_smul_left (w : κ → ℝ) (x : κ → α) (c : ℝ) (u v : α → ℝ) :
    quadInner w x (c • u) v = c * quadInner w x u v := by
  simp only [quadInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Right scalar homogeneity of `Quadrature.quadInner`. -/
theorem quadInner_smul_right (w : κ → ℝ) (x : κ → α) (c : ℝ) (u v : α → ℝ) :
    quadInner w x u (c • v) = c * quadInner w x u v := by
  rw [quadInner_comm, quadInner_smul_left, quadInner_comm]

/-- Left zero vanishing of `Quadrature.quadInner`. -/
theorem quadInner_zero_left (w : κ → ℝ) (x : κ → α) (v : α → ℝ) :
    quadInner w x 0 v = 0 := by simp

/-- Right zero vanishing of `Quadrature.quadInner`. -/
theorem quadInner_zero_right (w : κ → ℝ) (x : κ → α) (u : α → ℝ) :
    quadInner w x u 0 = 0 := by simp

/-- Left subtraction of `Quadrature.quadInner`. -/
theorem quadInner_sub_left (w : κ → ℝ) (x : κ → α) (u₁ u₂ v : α → ℝ) :
    quadInner w x (u₁ - u₂) v = quadInner w x u₁ v - quadInner w x u₂ v := by
  simp only [quadInner_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Left finite-sum linearity of `Quadrature.quadInner`. -/
theorem quadInner_sum_left {ι : Type*} (s : Finset ι) (w : κ → ℝ) (x : κ → α)
    (u : ι → α → ℝ) (v : α → ℝ) :
    quadInner w x (∑ i ∈ s, u i) v = ∑ i ∈ s, quadInner w x (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, quadInner_add_left, ih, Finset.sum_insert ha]

/-- Right finite-sum linearity of `Quadrature.quadInner`. -/
theorem quadInner_sum_right {ι : Type*} (s : Finset ι) (w : κ → ℝ) (x : κ → α)
    (u : α → ℝ) (v : ι → α → ℝ) :
    quadInner w x u (∑ i ∈ s, v i) = ∑ i ∈ s, quadInner w x u (v i) := by
  rw [quadInner_comm, quadInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ quadInner_comm w x (v i) u

/-- Nonnegativity of `quadInner w x u u` when all quadrature weights are nonnegative. -/
theorem quadInner_self_nonneg {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (x : κ → α)
    (u : α → ℝ) : 0 ≤ quadInner w x u u :=
  Finset.sum_nonneg fun l _ ↦ by rw [mul_assoc]; exact mul_nonneg (hw l) (mul_self_nonneg _)

/-- Uniform bound on `quadInner w x u u` when `∀ l, 0 ≤ w l` and `∀ l, |u (x l)| ≤ M`. -/
theorem quadInner_self_le_const_mul {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (x : κ → α)
    {u : α → ℝ} {M : ℝ} (hu : ∀ l, |u (x l)| ≤ M) :
    quadInner w x u u ≤ M ^ 2 * ∑ l : κ, w l := by
  rw [quadInner_apply, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hsq : u (x l) * u (x l) ≤ M ^ 2 := by
    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu l) 2
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsq (hw l)

/-- **Cauchy–Schwarz inequality** for `Quadrature.quadInner` under nonnegative weights. -/
theorem sq_quadInner_le {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (x : κ → α)
    (u v : α → ℝ) : quadInner w x u v ^ 2 ≤ quadInner w x u u * quadInner w x v v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun l ↦ Real.sqrt (w l) * u (x l)) (fun l ↦ Real.sqrt (w l) * v (x l))
  have hprod : ∀ f g : α → ℝ,
      ∑ l : κ, (Real.sqrt (w l) * f (x l)) * (Real.sqrt (w l) * g (x l)) =
        quadInner w x f g := fun f g ↦ by
    rw [quadInner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw l), ← mul_assoc]
  simpa [sq, hprod u v, hprod u u, hprod v v] using hcs

/-- Absolute-value Cauchy–Schwarz bound for `Quadrature.quadInner` under nonnegative weights. -/
theorem abs_quadInner_le {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (x : κ → α)
    (u v : α → ℝ) :
    |quadInner w x u v| ≤ Real.sqrt (quadInner w x u u) * Real.sqrt (quadInner w x v v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (quadInner_self_nonneg hw x u)]
  exact Real.sqrt_le_sqrt (sq_quadInner_le hw x u v)

/-- **Minkowski triangle inequality** for `Quadrature.quadInner` under nonnegative weights. -/
theorem quadInner_add_self_le {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (x : κ → α)
    (u v : α → ℝ) :
    Real.sqrt (quadInner w x (u + v) (u + v)) ≤
      Real.sqrt (quadInner w x u u) + Real.sqrt (quadInner w x v v) := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexp : quadInner w x (u + v) (u + v) =
      quadInner w x u u + 2 * quadInner w x u v + quadInner w x v v := by
    rw [quadInner_add_left, quadInner_add_right, quadInner_add_right, quadInner_comm w x v u]; ring
  nlinarith [(le_abs_self _).trans (abs_quadInner_le hw x u v),
    Real.sq_sqrt (quadInner_self_nonneg hw x u), Real.sq_sqrt (quadInner_self_nonneg hw x v)]

end QuadInner

/-! ### Quadrature exactness and discrete orthonormality -/

section ExactAndOrthonormal

/-- A quadrature rule `(w, x)` is *exact* for `μ` on `V : Submodule ℝ (α → ℝ)` if `u * v` is
`μ`-integrable and `quadInner w x u v = ∫ a, u a * v a ∂μ` for all `u, v ∈ V`. -/
def IsQuadratureExactOn {α κ : Type*} [Fintype κ] [MeasurableSpace α]
    (w : κ → ℝ) (x : κ → α) (μ : Measure α) (V : Submodule ℝ (α → ℝ)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V,
    Integrable (fun a ↦ u a * v a) μ ∧ quadInner w x u v = ∫ a, u a * v a ∂μ

@[simp, grind =]
theorem isQuadratureExactOn_iff {α κ : Type*} [Fintype κ] [MeasurableSpace α]
    {w : κ → ℝ} {x : κ → α} {μ : Measure α} {V : Submodule ℝ (α → ℝ)} :
    IsQuadratureExactOn w x μ V ↔ ∀ u ∈ V, ∀ v ∈ V,
      Integrable (fun a ↦ u a * v a) μ ∧ quadInner w x u v = ∫ a, u a * v a ∂μ := Iff.rfl

section ExactProps

variable {α κ : Type*} [Fintype κ] [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
  {μ : Measure α} {V : Submodule ℝ (α → ℝ)}

/-- Under `IsQuadratureExactOn w x μ V`, `u * v` is `μ`-integrable for all `u, v ∈ V`. -/
theorem IsQuadratureExactOn.integrable_mul (h : IsQuadratureExactOn w x μ V)
    {u v : α → ℝ} (hu : u ∈ V) (hv : v ∈ V) : Integrable (fun a ↦ u a * v a) μ :=
  (h u hu v hv).1

/-- Under `IsQuadratureExactOn w x μ V`, `u ^ 2` is `μ`-integrable for every `u ∈ V`. -/
theorem IsQuadratureExactOn.integrable_sq (h : IsQuadratureExactOn w x μ V)
    {u : α → ℝ} (hu : u ∈ V) : Integrable (fun a ↦ u a ^ 2) μ := by
  simpa [sq] using h.integrable_mul hu hu

/-- Under `IsQuadratureExactOn w x μ V`, `quadInner w x u v = ∫ a, u a * v a ∂μ`. -/
theorem IsQuadratureExactOn.quadInner_eq_integral (h : IsQuadratureExactOn w x μ V)
    {u v : α → ℝ} (hu : u ∈ V) (hv : v ∈ V) : quadInner w x u v = ∫ a, u a * v a ∂μ :=
  (h u hu v hv).2

/-- If `(w, x)` is exact on `V` containing `1`, then `∑ l, w l` equals `μ.real Set.univ`. -/
theorem IsQuadratureExactOn.sum_weights_eq_measureReal
    (h : IsQuadratureExactOn w x μ V) (hone : (fun _ : α ↦ (1 : ℝ)) ∈ V) :
    ∑ l : κ, w l = μ.real Set.univ := by
  simpa using h.quadInner_eq_integral hone hone

private lemma exact_span_left {ι : Type*} (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    (Y : ι → α → ℝ) (g : α → ℝ)
    (hg : ∀ i : ι, Integrable (fun a ↦ Y i a * g a) μ ∧
      quadInner w x (Y i) g = ∫ a, Y i a * g a ∂μ)
    {u : α → ℝ} (hu : u ∈ Submodule.span ℝ (Set.range Y)) :
    Integrable (fun a ↦ u a * g a) μ ∧ quadInner w x u g = ∫ a, u a * g a ∂μ := by
  induction hu using Submodule.span_induction with
  | mem _ hf => obtain ⟨i, rfl⟩ := hf; exact hg i
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ =>
    refine ⟨(ih₁.1.add ih₂.1).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.add_apply, add_mul]), ?_⟩
    simp_rw [Pi.add_apply, add_mul]
    rw [quadInner_add_left, ih₁.2, ih₂.2, integral_add ih₁.1 ih₂.1]
  | smul c _ _ ih =>
    refine ⟨by simpa [mul_assoc] using ih.1.const_mul c, ?_⟩
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [quadInner_smul_left, ih.2, integral_const_mul]

/-- Quadrature exactness on `Submodule.span ℝ (Set.range Y)` reduces to exactness on the
pairwise generator products `Y i * Y j`. -/
theorem isQuadratureExactOn_span_range_iff {ι : Type*} (Y : ι → α → ℝ) :
    IsQuadratureExactOn w x μ (Submodule.span ℝ (Set.range Y)) ↔
      ∀ i j : ι, Integrable (fun a ↦ Y i a * Y j a) μ ∧
        quadInner w x (Y i) (Y j) = ∫ a, Y i a * Y j a ∂μ := by
  refine ⟨fun h i j ↦ h _ (Submodule.subset_span ⟨i, rfl⟩) _
    (Submodule.subset_span ⟨j, rfl⟩), fun h u hu v hv ↦ ?_⟩
  have hright : ∀ j : ι, Integrable (fun a ↦ Y j a * u a) μ ∧
      quadInner w x (Y j) u = ∫ a, Y j a * u a ∂μ := fun j ↦ by
    have hl := exact_span_left w x μ Y (Y j) (fun i ↦ h i j) hu
    exact ⟨hl.1.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _),
      by simpa only [mul_comm, quadInner_comm w x u (Y j)] using hl.2⟩
  have hv' := exact_span_left w x μ Y u hright hv
  exact ⟨hv'.1.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _),
    by simpa only [mul_comm, quadInner_comm w x v u] using hv'.2⟩

end ExactProps

/-- A family `Y : ι → α → ℝ` is *quadrature-orthonormal* for `(w, x)` if
`quadInner w x (Y i) (Y i) = 1` for all `i` and `quadInner w x (Y i) (Y j) = 0` for `i ≠ j`. -/
def IsQuadOrthonormal {α κ ι : Type*} [Fintype κ] (w : κ → ℝ) (x : κ → α)
    (Y : ι → α → ℝ) : Prop :=
  (∀ i : ι, quadInner w x (Y i) (Y i) = 1) ∧ Pairwise fun i j ↦ quadInner w x (Y i) (Y j) = 0

@[simp, grind =]
theorem isQuadOrthonormal_iff {α κ ι : Type*} [Fintype κ]
    {w : κ → ℝ} {x : κ → α} {Y : ι → α → ℝ} :
    IsQuadOrthonormal w x Y ↔
      (∀ i : ι, quadInner w x (Y i) (Y i) = 1) ∧
        Pairwise fun i j ↦ quadInner w x (Y i) (Y j) = 0 := Iff.rfl

section OrthonormalProps

variable {α κ ι : Type*} [Fintype κ] {w : κ → ℝ} {x : κ → α} {Y : ι → α → ℝ}

/-- Kronecker-delta characterization of `Quadrature.IsQuadOrthonormal`. -/
theorem isQuadOrthonormal_iff_ite [DecidableEq ι] :
    IsQuadOrthonormal w x Y ↔ ∀ i j : ι, quadInner w x (Y i) (Y j) = if i = j then 1 else 0 :=
  ⟨fun h i j ↦ by split_ifs with hij <;> [rw [hij, h.1 j]; exact h.2 hij],
    fun h ↦ ⟨fun i ↦ by simpa using h i i, fun i j hij ↦ by simpa [hij] using h i j⟩⟩

/-- Diagonal normalization `quadInner w x (Y i) (Y i) = 1`. -/
theorem IsQuadOrthonormal.quadInner_self (h : IsQuadOrthonormal w x Y) (i : ι) :
    quadInner w x (Y i) (Y i) = 1 := h.1 i

/-- Off-diagonal orthogonality `quadInner w x (Y i) (Y j) = 0` (`i ≠ j`). -/
theorem IsQuadOrthonormal.quadInner_ne (h : IsQuadOrthonormal w x Y) {i j : ι} (hij : i ≠ j) :
    quadInner w x (Y i) (Y j) = 0 := h.2 hij

/-- **Transfer from $L^2(\mu)$-orthonormality via quadrature exactness**: if `(w, x)` is exact
for `μ` on `V`, every `Y i ∈ V`, and `Y` is $L^2(\mu)$-orthonormal, then
`IsQuadOrthonormal w x Y`. -/
theorem IsQuadratureExactOn.isQuadOrthonormal [MeasurableSpace α] {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} (hexact : IsQuadratureExactOn w x μ V)
    (hYV : ∀ i, Y i ∈ V) (hnorm : ∀ i, ∫ a, Y i a * Y i a ∂μ = 1)
    (horth : Pairwise fun i j ↦ ∫ a, Y i a * Y j a ∂μ = 0) :
    IsQuadOrthonormal w x Y :=
  ⟨fun i ↦ by rw [hexact.quadInner_eq_integral (hYV i) (hYV i), hnorm i],
    fun i j hij ↦ by dsimp only; rw [hexact.quadInner_eq_integral (hYV i) (hYV j), horth hij]⟩

/-- Kronecker-delta form of $L^2(\mu)$-to-quadrature orthonormality transfer. -/
theorem IsQuadratureExactOn.isQuadOrthonormal_of_ite [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} {V : Submodule ℝ (α → ℝ)} (hexact : IsQuadratureExactOn w x μ V)
    (hYV : ∀ i, Y i ∈ V)
    (horth : ∀ i j, ∫ a, Y i a * Y j a ∂μ = if i = j then 1 else 0) :
    IsQuadOrthonormal w x Y :=
  hexact.isQuadOrthonormal hYV (fun i ↦ by simpa using horth i i)
    (fun i j hij ↦ by simpa [hij] using horth i j)

end OrthonormalProps

end ExactAndOrthonormal

/-! ### Sloan hyperinterpolation and $L^2(\mu)$ error bound -/

section Hyperinterpolation

variable {α κ ι : Type*} [Fintype κ]

/-- Discrete hyperinterpolation coefficient `quadInner w x f (Y i)`. -/
def hyperinterpCoeff (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) (f : α → ℝ)
    (i : ι) : ℝ :=
  quadInner w x f (Y i)

theorem hyperinterpCoeff_def (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (f : α → ℝ) (i : ι) : hyperinterpCoeff w x Y f i = quadInner w x f (Y i) := rfl

@[simp, grind =]
theorem hyperinterpCoeff_apply (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (f : α → ℝ) (i : ι) : hyperinterpCoeff w x Y f i = quadInner w x f (Y i) := rfl

section Operator

variable [Fintype ι]

/-- Sloan's discrete hyperinterpolation operator `∑ i, quadInner w x f (Y i) * Y i a`. -/
def hyperinterp (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) (f : α → ℝ)
    (a : α) : ℝ :=
  ∑ i : ι, quadInner w x f (Y i) * Y i a

theorem hyperinterp_def (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) (f : α → ℝ) :
    hyperinterp w x Y f = fun a ↦ ∑ i : ι, quadInner w x f (Y i) * Y i a := rfl

@[simp, grind =]
theorem hyperinterp_apply (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) (f : α → ℝ)
    (a : α) : hyperinterp w x Y f a = ∑ i : ι, quadInner w x f (Y i) * Y i a := rfl

/-- Function-space expansion `hyperinterp w x Y f = ∑ i, hyperinterpCoeff w x Y f i • Y i`. -/
theorem hyperinterp_eq_sum_smul (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (f : α → ℝ) : hyperinterp w x Y f = ∑ i : ι, hyperinterpCoeff w x Y f i • Y i := by
  ext a; simp [Finset.sum_apply, smul_eq_mul]

/-- Zero preservation of `Quadrature.hyperinterp`. -/
theorem hyperinterp_zero (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) :
    hyperinterp w x Y 0 = 0 := by ext a; simp

/-- Additivity of `Quadrature.hyperinterp`. -/
theorem hyperinterp_add (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (f g : α → ℝ) : hyperinterp w x Y (f + g) = hyperinterp w x Y f + hyperinterp w x Y g := by
  ext a
  simp only [hyperinterp_apply, Pi.add_apply, quadInner_add_left, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Quadrature.hyperinterp`. -/
theorem hyperinterp_smul (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) (c : ℝ)
    (f : α → ℝ) : hyperinterp w x Y (c • f) = c • hyperinterp w x Y f := by
  ext a; simp only [hyperinterp_apply, Pi.smul_apply, smul_eq_mul, quadInner_smul_left, mul_assoc,
    Finset.mul_sum]

/-- Subtraction linearity of `Quadrature.hyperinterp`. -/
theorem hyperinterp_sub (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (f g : α → ℝ) : hyperinterp w x Y (f - g) = hyperinterp w x Y f - hyperinterp w x Y g := by
  ext a
  simp only [hyperinterp_apply, Pi.sub_apply, quadInner_sub_left, sub_mul, Finset.sum_sub_distrib]

/-- Bundled `ℝ`-linear map realizing Sloan's hyperinterpolation operator on `α → ℝ`. -/
def hyperinterpLinear (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) :
    (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun := hyperinterp w x Y
  map_add' := hyperinterp_add w x Y
  map_smul' := hyperinterp_smul w x Y

theorem hyperinterpLinear_def (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) :
    (hyperinterpLinear w x Y : (α → ℝ) → (α → ℝ)) = hyperinterp w x Y := rfl

@[simp, grind =]
theorem hyperinterpLinear_apply (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (f : α → ℝ) : hyperinterpLinear w x Y f = hyperinterp w x Y f := rfl

/-- The hyperinterpolant `hyperinterp w x Y f` belongs to `Submodule.span ℝ (Set.range Y)`. -/
theorem hyperinterp_mem_span (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (f : α → ℝ) : hyperinterp w x Y f ∈ Submodule.span ℝ (Set.range Y) := by
  rw [hyperinterp_eq_sum_smul]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Under `IsQuadOrthonormal w x Y`, hyperinterpolation reproduces every basis function `Y j`. -/
theorem hyperinterp_basis {w : κ → ℝ} {x : κ → α} {Y : ι → α → ℝ}
    (hY : IsQuadOrthonormal w x Y) (j : ι) : hyperinterp w x Y (Y j) = Y j := by
  ext a
  rw [hyperinterp_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [hY.quadInner_self j, one_mul]
  · intro i _ hij; rw [hY.quadInner_ne hij.symm, zero_mul]

/-- **Subspace reproduction**: under `IsQuadOrthonormal w x Y`, `hyperinterp w x Y f = f` for
every `f ∈ Submodule.span ℝ (Set.range Y)`. -/
theorem hyperinterp_eq_self_of_mem_span {w : κ → ℝ} {x : κ → α} {Y : ι → α → ℝ}
    (hY : IsQuadOrthonormal w x Y) {f : α → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range Y)) :
    hyperinterp w x Y f = f := by
  induction hf using Submodule.span_induction with
  | mem _ hg => obtain ⟨j, rfl⟩ := hg; exact hyperinterp_basis hY j
  | zero => exact hyperinterp_zero w x Y
  | add _ _ _ _ ihu ihv => rw [hyperinterp_add, ihu, ihv]
  | smul _ _ _ ihu => rw [hyperinterp_smul, ihu]

/-- **Idempotence**: under `IsQuadOrthonormal w x Y`, `hyperinterp w x Y` is a projection. -/
theorem hyperinterp_idempotent {w : κ → ℝ} {x : κ → α} {Y : ι → α → ℝ}
    (hY : IsQuadOrthonormal w x Y) (f : α → ℝ) :
    hyperinterp w x Y (hyperinterp w x Y f) = hyperinterp w x Y f :=
  hyperinterp_eq_self_of_mem_span hY (hyperinterp_mem_span w x Y f)

/-- **Self-adjointness**: `hyperinterp w x Y` is symmetric with respect to `quadInner w x`. -/
theorem quadInner_hyperinterp_left (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (f g : α → ℝ) :
    quadInner w x (hyperinterp w x Y f) g = quadInner w x f (hyperinterp w x Y g) := by
  rw [hyperinterp_eq_sum_smul, quadInner_sum_left, hyperinterp_eq_sum_smul, quadInner_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quadInner_smul_left, quadInner_smul_right, hyperinterpCoeff_apply, hyperinterpCoeff_apply,
    quadInner_comm w x (Y i) g, mul_comm]

/-- **Discrete Galerkin orthogonality**: under `IsQuadOrthonormal w x Y`, `f - hyperinterp w x Y f`
is `quadInner`-orthogonal to `Submodule.span ℝ (Set.range Y)`. -/
theorem quadInner_sub_hyperinterp_right {w : κ → ℝ} {x : κ → α} {Y : ι → α → ℝ}
    (hY : IsQuadOrthonormal w x Y) (f : α → ℝ) {p : α → ℝ}
    (hp : p ∈ Submodule.span ℝ (Set.range Y)) :
    quadInner w x (f - hyperinterp w x Y f) p = 0 := by
  rw [quadInner_sub_left, quadInner_hyperinterp_left, hyperinterp_eq_self_of_mem_span hY hp,
    sub_self]

/-- **Discrete Parseval identity**: under `IsQuadOrthonormal w x Y`,
`quadInner w x (hyperinterp w x Y f) (hyperinterp w x Y f) = ∑ i, quadInner w x f (Y i) ^ 2`. -/
theorem quadInner_hyperinterp_self_eq_sum_sq {w : κ → ℝ} {x : κ → α}
    {Y : ι → α → ℝ} (hY : IsQuadOrthonormal w x Y) (f : α → ℝ) :
    quadInner w x (hyperinterp w x Y f) (hyperinterp w x Y f) =
      ∑ i : ι, quadInner w x f (Y i) ^ 2 := by
  rw [quadInner_hyperinterp_left, hyperinterp_idempotent hY, hyperinterp_eq_sum_smul,
    quadInner_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [quadInner_smul_right, hyperinterpCoeff_apply, sq]

/-- **Discrete Pythagorean identity**: under `IsQuadOrthonormal w x Y`,
`quadInner w x f f` splits into `quadInner` norm squared of `hyperinterp` and residual. -/
theorem quadInner_sub_hyperinterp_pythagorean {w : κ → ℝ} {x : κ → α}
    {Y : ι → α → ℝ} (hY : IsQuadOrthonormal w x Y) (f : α → ℝ) :
    quadInner w x f f = quadInner w x (hyperinterp w x Y f) (hyperinterp w x Y f) +
      quadInner w x (f - hyperinterp w x Y f) (f - hyperinterp w x Y f) := by
  have h1 := quadInner_sub_hyperinterp_right hY f (hyperinterp_mem_span w x Y f)
  conv_lhs => rw [(add_sub_cancel (hyperinterp w x Y f) f).symm]
  rw [quadInner_add_left, quadInner_add_right, quadInner_add_right, h1,
    quadInner_comm _ _ _ (f - _), h1, add_zero, zero_add]

/-- **Discrete Bessel inequality** (operator form): under `IsQuadOrthonormal w x Y` and
nonnegative weights `∀ l, 0 ≤ w l`,
`quadInner w x (hyperinterp w x Y f) (hyperinterp w x Y f) ≤ quadInner w x f f`. -/
theorem quadInner_hyperinterp_self_le {w : κ → ℝ} {x : κ → α} {Y : ι → α → ℝ}
    (hY : IsQuadOrthonormal w x Y) (hw : ∀ l, 0 ≤ w l) (f : α → ℝ) :
    quadInner w x (hyperinterp w x Y f) (hyperinterp w x Y f) ≤ quadInner w x f f := by
  linarith [quadInner_sub_hyperinterp_pythagorean hY f,
    quadInner_self_nonneg hw x (f - hyperinterp w x Y f)]

/-- **Discrete Bessel inequality** (coefficient form): under `IsQuadOrthonormal w x Y` and
nonnegative weights `∀ l, 0 ≤ w l`, `∑ i, quadInner w x f (Y i) ^ 2 ≤ quadInner w x f f`. -/
theorem sum_sq_quadInner_le {w : κ → ℝ} {x : κ → α} {Y : ι → α → ℝ}
    (hY : IsQuadOrthonormal w x Y) (hw : ∀ l, 0 ≤ w l) (f : α → ℝ) :
    ∑ i : ι, quadInner w x f (Y i) ^ 2 ≤ quadInner w x f f := by
  rw [← quadInner_hyperinterp_self_eq_sum_sq hY f]
  exact quadInner_hyperinterp_self_le hY hw f

/-- **Sloan's $L^2(\mu)$ hyperinterpolation approximation error bound**:
when weights `w` are nonnegative, `(w, x)` is exact for a finite measure `μ` on
`V = Submodule.span ℝ (Set.range Y)`, `Y` is quadrature-orthonormal, `1 ∈ V`, and `p ∈ V`
approximates `f` uniformly within `M ≥ 0` (`∀ a, |f a - p a| ≤ M`), then the $L^2(\mu)$ error
of `hyperinterp w x Y f` is at most `2 * Real.sqrt (μ.real Set.univ) * M`. -/
theorem l2_error_sub_hyperinterp_le [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {Y : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hexact : IsQuadratureExactOn w x μ (Submodule.span ℝ (Set.range Y)))
    (hY : IsQuadOrthonormal w x Y)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Y))
    {f p : α → ℝ} (hp : p ∈ Submodule.span ℝ (Set.range Y))
    (hfp_int : Integrable (fun a ↦ (f a - p a) ^ 2) μ)
    (hferr_int : Integrable (fun a ↦ (f a - hyperinterp w x Y f a) ^ 2) μ)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - hyperinterp w x Y f a) ^ 2 ∂μ) ≤
      2 * Real.sqrt (μ.real Set.univ) * M := by
  let v : α → ℝ := fun a ↦ p a - hyperinterp w x Y f a
  have hv_eq : v = hyperinterp w x Y (p - f) := by
    rw [hyperinterp_sub, hyperinterp_eq_self_of_mem_span hY hp]; rfl
  have hv_mem : v ∈ Submodule.span ℝ (Set.range Y) :=
    hv_eq ▸ hyperinterp_mem_span w x Y (p - f)
  have hv_int : Integrable (fun a ↦ v a ^ 2) μ := hexact.integrable_sq hv_mem
  have h1_int : ∫ a, (f a - p a) ^ 2 ∂μ ≤ μ.real Set.univ * M ^ 2 := by
    simpa [integral_const, smul_eq_mul] using integral_mono hfp_int (integrable_const (M ^ 2))
      fun a ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound a) 2
  have h2_int : ∫ a, v a ^ 2 ∂μ ≤ μ.real Set.univ * M ^ 2 := by
    calc ∫ a, v a ^ 2 ∂μ = quadInner w x v v := by
          simpa [sq] using (hexact.quadInner_eq_integral hv_mem hv_mem).symm
      _ ≤ quadInner w x (p - f) (p - f) := by
          simpa [hv_eq] using quadInner_hyperinterp_self_le hY hw (p - f)
      _ ≤ M ^ 2 * ∑ l : κ, w l := quadInner_self_le_const_mul hw x fun l ↦ by
          simpa [Pi.sub_apply, abs_sub_comm] using hbound (x l)
      _ = μ.real Set.univ * M ^ 2 := by rw [hexact.sum_weights_eq_measureReal hone, mul_comm]
  have hsum_int :
      ∫ a, (f a - hyperinterp w x Y f a) ^ 2 ∂μ ≤ 4 * μ.real Set.univ * M ^ 2 := by
    have hmono := integral_mono hferr_int ((hfp_int.const_mul 2).add (hv_int.const_mul 2))
      fun a ↦ by dsimp only [Pi.add_apply, v]; linarith [sq_nonneg ((f a - p a) - v a)]
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hfp_int.const_mul 2) (hv_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    linarith
  calc Real.sqrt (∫ a, (f a - hyperinterp w x Y f a) ^ 2 ∂μ)
      ≤ Real.sqrt (4 * μ.real Set.univ * M ^ 2) := Real.sqrt_le_sqrt hsum_int
    _ = 2 * Real.sqrt (μ.real Set.univ) * M := by
        rw [show 4 * μ.real Set.univ * M ^ 2 = (2 * Real.sqrt (μ.real Set.univ) * M) ^ 2 by
          rw [mul_pow, mul_pow, Real.sq_sqrt MeasureTheory.measureReal_nonneg]; ring]
        exact Real.sqrt_sq (by positivity)

/-- `AEStronglyMeasurable` variant of Sloan's $L^2(\mu)$ hyperinterpolation error bound. -/
theorem l2_error_sub_hyperinterp_le_of_aestronglyMeasurable [MeasurableSpace α] {w : κ → ℝ}
    {x : κ → α} {Y : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ]
    (hw : ∀ l, 0 ≤ w l)
    (hexact : IsQuadratureExactOn w x μ (Submodule.span ℝ (Set.range Y)))
    (hY : IsQuadOrthonormal w x Y)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Y))
    {f p : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Y)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - hyperinterp w x Y f a) ^ 2 ∂μ) ≤
      2 * Real.sqrt (μ.real Set.univ) * M := by
  have hmeas : ∀ {g}, g ∈ Submodule.span ℝ (Set.range Y) → AEStronglyMeasurable g μ :=
    fun hg ↦ by simpa only [mul_one] using (hexact.integrable_mul hg hone).aestronglyMeasurable
  have hfp_sq : ∀ a, (f a - p a) ^ 2 ≤ M ^ 2 := fun a ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound a) 2
  have hfp_int : Integrable (fun a ↦ (f a - p a) ^ 2) μ :=
    Integrable.mono' (integrable_const (M ^ 2)) ((hf_meas.sub (hmeas hp)).pow 2)
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f a - p a))]; exact hfp_sq a)
  have hv_int : Integrable (fun a ↦ (p a - hyperinterp w x Y f a) ^ 2) μ :=
    (hexact.integrable_sq (sub_mem hp (hyperinterp_mem_span w x Y f))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hferr_int : Integrable (fun a ↦ (f a - hyperinterp w x Y f a) ^ 2) μ :=
    Integrable.mono' ((integrable_const (2 * M ^ 2)).add (hv_int.const_mul 2))
      ((hf_meas.sub (hmeas (hyperinterp_mem_span w x Y f))).pow 2)
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f a - hyperinterp w x Y f a))]
        dsimp only [Pi.add_apply]
        linarith [hfp_sq a, sq_nonneg ((f a - p a) - (p a - hyperinterp w x Y f a))])
  exact l2_error_sub_hyperinterp_le hw hexact hY hone hp hfp_int hferr_int hM hbound

end Operator

end Hyperinterpolation

/-! ### Galerkin stiffness and mass matrices -/

section Galerkin

variable {α κ ι : Type*} [Fintype κ]

/-- Discrete Galerkin stiffness matrix `S_{i,j} = quadInner w x (L (Y j)) (Y i)`. -/
def stiffnessMatrix (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (L : (α → ℝ) →ₗ[ℝ] (α → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ quadInner w x (L (Y j)) (Y i)

theorem stiffnessMatrix_def (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (L : (α → ℝ) →ₗ[ℝ] (α → ℝ)) :
    stiffnessMatrix w x Y L = Matrix.of fun i j ↦ quadInner w x (L (Y j)) (Y i) := rfl

@[simp, grind =]
theorem stiffnessMatrix_apply (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (L : (α → ℝ) →ₗ[ℝ] (α → ℝ)) (i j : ι) :
    stiffnessMatrix w x Y L i j = quadInner w x (L (Y j)) (Y i) := rfl

/-- Discrete Galerkin mass (Gram) matrix `M_{i,j} = quadInner w x (Y j) (Y i)`. -/
def massMatrix (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ quadInner w x (Y j) (Y i)

theorem massMatrix_def (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) :
    massMatrix w x Y = Matrix.of fun i j ↦ quadInner w x (Y j) (Y i) := rfl

@[simp, grind =]
theorem massMatrix_apply (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) (i j : ι) :
    massMatrix w x Y i j = quadInner w x (Y j) (Y i) := rfl

/-- For `L = LinearMap.id`, `stiffnessMatrix` reduces to `massMatrix`. -/
theorem stiffnessMatrix_id (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) :
    stiffnessMatrix w x Y LinearMap.id = massMatrix w x Y := by ext i j; simp

/-- Symmetry of the Galerkin mass matrix. -/
theorem massMatrix_isSymm (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) :
    (massMatrix w x Y).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, massMatrix_apply]
  exact quadInner_comm w x (Y i) (Y j)

/-- Under nonnegative quadrature weights, the Galerkin mass matrix is positive semidefinite. -/
theorem massMatrix_posSemidef {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l)
    (x : κ → α) (Y : ι → α → ℝ) : (massMatrix w x Y).PosSemidef := by
  refine ⟨(by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact massMatrix_isSymm w x Y), fun v ↦ ?_⟩
  have hsum : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * massMatrix w x Y i j * vj) =
      quadInner w x (v.sum fun i vi ↦ vi • Y i) (v.sum fun i vi ↦ vi • Y i) := by
    simp only [star_trivial, massMatrix_apply, Finsupp.sum, quadInner_sum_left,
      quadInner_sum_right, quadInner_smul_left, quadInner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; exact quadInner_self_nonneg hw x _

section MulVec

variable [Fintype ι]

/-- Entrywise expansion of `stiffnessMatrix w x Y L *ᵥ u`. -/
theorem stiffnessMatrix_mulVec_apply (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (L : (α → ℝ) →ₗ[ℝ] (α → ℝ)) (u : ι → ℝ) (i : ι) :
    (stiffnessMatrix w x Y L *ᵥ u) i =
      quadInner w x (L (fun a ↦ ∑ j : ι, u j * Y j a)) (Y i) := by
  have hfun : (fun a ↦ ∑ j : ι, u j * Y j a) = ∑ j : ι, u j • Y j := by
    ext a; simp [Finset.sum_apply, smul_eq_mul]
  rw [hfun, map_sum, quadInner_sum_left]
  simp only [Matrix.mulVec, dotProduct, stiffnessMatrix_apply, map_smul, quadInner_smul_left]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Entrywise expansion of `massMatrix w x Y *ᵥ g`. -/
theorem massMatrix_mulVec_apply (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (g : ι → ℝ) (i : ι) :
    (massMatrix w x Y *ᵥ g) i = quadInner w x (fun a ↦ ∑ j : ι, g j * Y j a) (Y i) := by
  simpa [stiffnessMatrix_id] using stiffnessMatrix_mulVec_apply w x Y LinearMap.id g i

/-- **Galerkin linear system equivalence**: testing `L (∑ j, u j • Y j)` against `Y i`
with `-∑ j, g j • Y j` equals `stiffnessMatrix w x Y L *ᵥ u = -(massMatrix w x Y *ᵥ g)`. -/
theorem galerkin_system_iff (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ)
    (L : (α → ℝ) →ₗ[ℝ] (α → ℝ)) (u g : ι → ℝ) :
    (∀ i : ι, quadInner w x (L (fun a ↦ ∑ j : ι, u j * Y j a)) (Y i) =
        -quadInner w x (fun a ↦ ∑ j : ι, g j * Y j a) (Y i)) ↔
      stiffnessMatrix w x Y L *ᵥ u = -(massMatrix w x Y *ᵥ g) := by
  simp_rw [← stiffnessMatrix_mulVec_apply, ← massMatrix_mulVec_apply, ← Pi.neg_apply]
  exact funext_iff.symm

/-- When `IsQuadOrthonormal w x Y`, `massMatrix w x Y *ᵥ g = g` for every `g : ι → ℝ`. -/
theorem massMatrix_mulVec_of_isQuadOrthonormal {w : κ → ℝ} {x : κ → α}
    {Y : ι → α → ℝ} (hY : IsQuadOrthonormal w x Y) (g : ι → ℝ) :
    massMatrix w x Y *ᵥ g = g := by
  ext i; simp only [Matrix.mulVec, dotProduct, massMatrix_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [hY.quadInner_self i, one_mul]
  · intro j _ hji; rw [hY.quadInner_ne hji, zero_mul]

/-- **Orthonormal Galerkin reduction**: when `IsQuadOrthonormal w x Y`, the discrete Galerkin
variational equation is equivalent to `stiffnessMatrix w x Y L *ᵥ u = -g`. -/
theorem galerkin_system_orthonormal_iff {w : κ → ℝ} {x : κ → α} {Y : ι → α → ℝ}
    (hY : IsQuadOrthonormal w x Y) (L : (α → ℝ) →ₗ[ℝ] (α → ℝ)) (u g : ι → ℝ) :
    (∀ i : ι, quadInner w x (L (fun a ↦ ∑ j : ι, u j * Y j a)) (Y i) =
        -quadInner w x (fun a ↦ ∑ j : ι, g j * Y j a) (Y i)) ↔
      stiffnessMatrix w x Y L *ᵥ u = -g := by
  rw [galerkin_system_iff, massMatrix_mulVec_of_isQuadOrthonormal hY g]

end MulVec

/-- Characterization of `IsQuadOrthonormal` as `massMatrix w x Y = 1`. -/
theorem massMatrix_eq_one_iff_isQuadOrthonormal [DecidableEq ι]
    (w : κ → ℝ) (x : κ → α) (Y : ι → α → ℝ) :
    massMatrix w x Y = 1 ↔ IsQuadOrthonormal w x Y := by
  rw [isQuadOrthonormal_iff_ite]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · simpa [massMatrix_apply, Matrix.one_apply, eq_comm] using
      congrArg (fun M : Matrix ι ι ℝ ↦ M j i) h
  · ext i j; rw [massMatrix_apply, Matrix.one_apply, h j i]
    by_cases hij : i = j <;> simp [hij, eq_comm]

end Galerkin

/-! ### Non-vacuity `[Nontrivial]` witnesses on `Fin 2` -/

section Witnesses

private lemma quadInner_finTwo_basis (i j : Fin 2) :
    quadInner (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id
      ((fun k a : Fin 2 ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (a : ℕ)) i)
      ((fun k a : Fin 2 ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (a : ℕ)) j) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]; norm_num

/-- **Positive non-vacuity witness**: on `[Nontrivial]` `Fin 2` with uniform weights `1 / 2`,
`{1, (-1)^a}` is quadrature-orthonormal. -/
theorem isQuadOrthonormal_finTwo :
    IsQuadOrthonormal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id
      (fun k a : Fin 2 ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (a : ℕ)) :=
  isQuadOrthonormal_iff_ite.mpr quadInner_finTwo_basis

/-- **Positive non-vacuity witness**: on `Fin 2`, uniform weights `1 / 2` are exact on all of
`⊤ : Submodule ℝ (Fin 2 → ℝ)` for `(1 / 2 : ℝ≥0∞) • Measure.count`. -/
theorem isQuadratureExactOn_finTwo :
    IsQuadratureExactOn (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id
      ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure (Fin 2))) ⊤ := by
  intro u _ v _
  have hfin : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure (Fin 2))) :=
    ⟨by simp [ENNReal.mul_lt_top]⟩
  refine ⟨Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable
      (∑ b : Fin 2, |u b * v b|) (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun b _ ↦ abs_nonneg (u b * v b)) (Finset.mem_univ a)), ?_⟩
  rw [quadInner_apply, integral_smul_measure, integral_count, smul_eq_mul, Finset.mul_sum]
  simp [mul_assoc]

/-- **Positive witness**: hyperinterpolation with uniform weights `1 / 2` and `{1, (-1)^a}` on
`Fin 2` is idempotent. -/
theorem hyperinterp_idempotent_finTwo (f : Fin 2 → ℝ) :
    hyperinterp (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id
        (fun k a : Fin 2 ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (a : ℕ))
        (hyperinterp (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id
          (fun k a : Fin 2 ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (a : ℕ)) f) =
      hyperinterp (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id
        (fun k a : Fin 2 ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (a : ℕ)) f :=
  hyperinterp_idempotent isQuadOrthonormal_finTwo f

/-- **Negative non-vacuity witness**: positive total-mass-1 asymmetric weights `(1/3, 2/3)` on
`Fin 2` normalize every basis element to `1` yet fail `IsQuadOrthonormal`. -/
theorem not_isQuadOrthonormal_finTwo_asymmetric :
    ¬ IsQuadOrthonormal (fun l : Fin 2 ↦ if l = 0 then (1 / 3 : ℝ) else 2 / 3) id
      (fun k a : Fin 2 ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (a : ℕ)) := by
  intro h
  have h01 := h.quadInner_ne (by decide : (0 : Fin 2) ≠ 1)
  simp [Fin.sum_univ_two] at h01; norm_num at h01

/-- **Negative non-vacuity witness**: unnormalized unit weights `1` fail `IsQuadratureExactOn`
against `(1 / 2 : ℝ≥0∞) • Measure.count` on the span of `{1, (-1)^a}` over `Fin 2`. -/
theorem not_isQuadratureExactOn_finTwo_unit :
    ¬ IsQuadratureExactOn (fun _ : Fin 2 ↦ (1 : ℝ)) id
      ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure (Fin 2)))
      (Submodule.span ℝ (Set.range
        fun k a : Fin 2 ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (a : ℕ))) := by
  intro h
  have heq := h.quadInner_eq_integral
    (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩)
  rw [quadInner_apply, integral_smul_measure, integral_count, smul_eq_mul] at heq; simp at heq

end Witnesses

end Quadrature

end
