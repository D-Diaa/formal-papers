module

public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Hilbert-Space Nonlinear Tikhonov Regularization with Surrogate Operators

This module develops nonlinear Tikhonov regularization in real inner product and Hilbert spaces
with approximate minimizers and surrogate forward operators `F_n` approximating `F` locally on a
closed ball `Metric.closedBall x_dag r`.

Given a (possibly nonlinear) forward operator `F : X → Y`, surrogate operator `F_n : X → Y`,
noisy measurement `y_delta : Y` (`‖F x_dag - y_delta‖ ≤ δ`), and reference point `x₀ : X`, the
regularized objective is
\[
  J_{n,\alpha}(x) = \|F_n x - y_\delta\|^2 + \alpha \|x - x_0\|^2.
\]
We also provide the general penalty functional `convexTikhonovFunctional` and the approximate
minimizer predicate `IsApproxMinimizerOn` over a feasible set `S`. Using a
derivative-continuity-free Taylor remainder estimate (`norm_sub_fderiv_le_half_mul_sq`) along
segments via one-dimensional right-derivative fencing
(`image_norm_le_of_norm_deriv_right_le_deriv_boundary`), together with a variational source
condition `x₀ - x_dag = DF.adjoint ω` (`L * ‖ω‖ < 1`), we derive joint
squared residual and reconstruction error bounds (`nonlinTikhonov_surrogate_error_sq_le`),
explicit `O(√δ + √ρ)` local convergence rates on `D ∩ Metric.closedBall x_dag r`
(`nonlinTikhonov_rate_on_ball`), a global linear specialization (`linearTikhonov_surrogate_rate`),
and concrete positive and non-locality sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `InnerProductSpace.nonlinTikhonovFunctional`,
  `InnerProductSpace.nonlinTikhonovFunctional_def`,
  `InnerProductSpace.nonlinTikhonovFunctional_zero_param`,
  `InnerProductSpace.nonlinTikhonovFunctional_self`,
  `InnerProductSpace.nonlinTikhonovFunctional_nonneg`,
  `InnerProductSpace.bddBelow_nonlinTikhonovFunctional`,
  `InnerProductSpace.bddBelow_range_nonlinTikhonovFunctional`,
  `InnerProductSpace.tikhonovFunctional_eq_nonlinTikhonovFunctional`.
* `InnerProductSpace.convexTikhonovFunctional`,
  `InnerProductSpace.convexTikhonovFunctional_def`,
  `InnerProductSpace.convexTikhonovFunctional_zero_param`,
  `InnerProductSpace.convexTikhonovFunctional_nonneg`,
  `InnerProductSpace.convexTikhonovFunctional_norm_sub_sq`.
* `InnerProductSpace.IsApproxMinimizerOn`,
  `InnerProductSpace.isApproxMinimizerOn_def`,
  `InnerProductSpace.isApproxMinimizerOn_iff`,
  `InnerProductSpace.isApproxMinimizerOn_iff_forall_le`,
  `InnerProductSpace.IsApproxMinimizerOn.le_add`,
  `InnerProductSpace.IsApproxMinimizerOn.mono_eta`,
  `InnerProductSpace.exists_isApproxMinimizerOn`.
* `InnerProductSpace.norm_sub_fderiv_le_half_mul_sq`: segment Taylor remainder estimate without
  continuity of `DF`.
* `InnerProductSpace.nonlinTikhonov_surrogate_add_sq_le`,
  `InnerProductSpace.nonlinTikhonov_surrogate_error_sq_le`,
  `InnerProductSpace.nonlinTikhonov_surrogate_error_le`,
  `InnerProductSpace.nonlinTikhonov_surrogate_residual_le`,
  `InnerProductSpace.nonlinTikhonov_rate_on_ball`,
  `InnerProductSpace.linearTikhonov_surrogate_rate`.
* `InnerProductSpace.nonlinQuadFinTwo`,
  `InnerProductSpace.nonlinQuadFinTwo_def`,
  `InnerProductSpace.nonlinQuadFinTwo_apply`,
  `InnerProductSpace.nonlinQuadDerivFinTwo`,
  `InnerProductSpace.nonlinQuadDerivFinTwo_def`,
  `InnerProductSpace.hasFDerivAt_nonlinQuadFinTwo`,
  `InnerProductSpace.norm_nonlinQuadDerivFinTwo_sub_le`,
  `InnerProductSpace.nonlinQuadTruncSurrogateFinTwo`,
  `InnerProductSpace.nonlinQuadTruncSurrogateFinTwo_def`,
  `InnerProductSpace.exists_nontrivial_nonlinTikhonov_finTwo_witness`,
  `InnerProductSpace.exists_nonlocal_global_minimizer_finTwo_witness`.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### Nonlinear Tikhonov functionals and approximate minimizers -/

section Functional

variable {X Y : Type*}

/-- The Hilbert-space nonlinear Tikhonov regularization functional
`J(x) = ‖F x - y‖ ^ 2 + α * ‖x - x₀‖ ^ 2`. -/
def nonlinTikhonovFunctional [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (y : Y) (x₀ : X) (α : ℝ) (x : X) : ℝ :=
  ‖F x - y‖ ^ 2 + α * ‖x - x₀‖ ^ 2

/-- Definitional formula for `InnerProductSpace.nonlinTikhonovFunctional`. -/
theorem nonlinTikhonovFunctional_def [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (y : Y) (x₀ : X) (α : ℝ) (x : X) :
    nonlinTikhonovFunctional F y x₀ α x = ‖F x - y‖ ^ 2 + α * ‖x - x₀‖ ^ 2 := rfl

@[simp, grind =]
theorem nonlinTikhonovFunctional_zero_param [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (y : Y) (x₀ x : X) :
    nonlinTikhonovFunctional F y x₀ 0 x = ‖F x - y‖ ^ 2 := by
  simp [nonlinTikhonovFunctional_def]

@[simp, grind =]
theorem nonlinTikhonovFunctional_self [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (y : Y) (x₀ : X) (α : ℝ) :
    nonlinTikhonovFunctional F y x₀ α x₀ = ‖F x₀ - y‖ ^ 2 := by
  simp [nonlinTikhonovFunctional_def]

/-- For a nonnegative regularization parameter `0 ≤ α`, `nonlinTikhonovFunctional` is
nonnegative. -/
theorem nonlinTikhonovFunctional_nonneg [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (y : Y) (x₀ : X) {α : ℝ} (hα : 0 ≤ α) (x : X) :
    0 ≤ nonlinTikhonovFunctional F y x₀ α x := by
  rw [nonlinTikhonovFunctional_def]
  positivity

/-- For `0 ≤ α`, the image of any set `S` under `nonlinTikhonovFunctional` is bounded below by
`0`. -/
theorem bddBelow_nonlinTikhonovFunctional [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (y : Y) (x₀ : X) {α : ℝ} (hα : 0 ≤ α) (S : Set X) :
    BddBelow (nonlinTikhonovFunctional F y x₀ α '' S) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact nonlinTikhonovFunctional_nonneg F y x₀ hα x⟩

/-- For `0 ≤ α`, the range of `nonlinTikhonovFunctional` is bounded below by `0`. -/
theorem bddBelow_range_nonlinTikhonovFunctional [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (F : X → Y) (y : Y) (x₀ : X) {α : ℝ} (hα : 0 ≤ α) :
    BddBelow (Set.range (nonlinTikhonovFunctional F y x₀ α)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact nonlinTikhonovFunctional_nonneg F y x₀ hα x⟩

/-- Specialization of `nonlinTikhonovFunctional` to a continuous linear operator coincides with
`ContinuousLinearMap.tikhonovFunctional`. -/
theorem tikhonovFunctional_eq_nonlinTikhonovFunctional
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L : X →L[ℝ] Y) (y : Y) (x₀ : X) (α : ℝ) (x : X) :
    L.tikhonovFunctional y x₀ α x = nonlinTikhonovFunctional L y x₀ α x := by
  rw [ContinuousLinearMap.tikhonovFunctional_def, nonlinTikhonovFunctional_def]

/-- The general-penalty Tikhonov functional `‖F x - y‖ ^ 2 + α * R x`. -/
def convexTikhonovFunctional [SeminormedAddCommGroup Y]
    (F : X → Y) (R : X → ℝ) (y : Y) (α : ℝ) (x : X) : ℝ :=
  ‖F x - y‖ ^ 2 + α * R x

/-- Definitional formula for `InnerProductSpace.convexTikhonovFunctional`. -/
theorem convexTikhonovFunctional_def [SeminormedAddCommGroup Y]
    (F : X → Y) (R : X → ℝ) (y : Y) (α : ℝ) (x : X) :
    convexTikhonovFunctional F R y α x = ‖F x - y‖ ^ 2 + α * R x := rfl

@[simp, grind =]
theorem convexTikhonovFunctional_zero_param [SeminormedAddCommGroup Y]
    (F : X → Y) (R : X → ℝ) (y : Y) (x : X) :
    convexTikhonovFunctional F R y 0 x = ‖F x - y‖ ^ 2 := by
  simp [convexTikhonovFunctional_def]

/-- For `0 ≤ α` and `0 ≤ R x`, `convexTikhonovFunctional` is nonnegative at `x`. -/
theorem convexTikhonovFunctional_nonneg [SeminormedAddCommGroup Y]
    (F : X → Y) {R : X → ℝ} (y : Y) {α : ℝ} (hα : 0 ≤ α) {x : X} (hR : 0 ≤ R x) :
    0 ≤ convexTikhonovFunctional F R y α x := by
  rw [convexTikhonovFunctional_def]
  positivity

/-- `convexTikhonovFunctional` with `R x = ‖x - x₀‖ ^ 2` agrees with
`nonlinTikhonovFunctional`. -/
theorem convexTikhonovFunctional_norm_sub_sq
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (y : Y) (x₀ : X) (α : ℝ) (x : X) :
    convexTikhonovFunctional F (fun z ↦ ‖z - x₀‖ ^ 2) y α x =
      nonlinTikhonovFunctional F y x₀ α x := by
  rw [convexTikhonovFunctional_def, nonlinTikhonovFunctional_def]

/-- Predicate asserting that `x` is an `η`-approximate minimizer of `J` on the set `S`, i.e.,
`x ∈ S` and `J x ≤ sInf (J '' S) + η`. -/
def IsApproxMinimizerOn (J : X → ℝ) (S : Set X) (η : ℝ) (x : X) : Prop :=
  x ∈ S ∧ J x ≤ sInf (J '' S) + η

/-- Definitional equality for `InnerProductSpace.IsApproxMinimizerOn`. -/
theorem isApproxMinimizerOn_def (J : X → ℝ) (S : Set X) (η : ℝ) (x : X) :
    IsApproxMinimizerOn J S η x = (x ∈ S ∧ J x ≤ sInf (J '' S) + η) := rfl

@[simp, grind =]
theorem isApproxMinimizerOn_iff (J : X → ℝ) (S : Set X) (η : ℝ) (x : X) :
    IsApproxMinimizerOn J S η x ↔ x ∈ S ∧ J x ≤ sInf (J '' S) + η := Iff.rfl

/-- Characterization of `IsApproxMinimizerOn` via pointwise comparison against all elements of
`S`, when `J '' S` is bounded below. -/
theorem isApproxMinimizerOn_iff_forall_le {J : X → ℝ} {S : Set X} {η : ℝ} {x : X}
    (hbdd : BddBelow (J '' S)) :
    IsApproxMinimizerOn J S η x ↔ x ∈ S ∧ ∀ y ∈ S, J x ≤ J y + η := by
  rw [isApproxMinimizerOn_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩, fun ⟨hx, hfor⟩ ↦ ⟨hx, ?_⟩⟩
  · have hinf : sInf (J '' S) ≤ J y := csInf_le hbdd ⟨y, hy, rfl⟩
    linarith
  · have hne : (J '' S).Nonempty := ⟨J x, x, hx, rfl⟩
    have hle_inf : J x - η ≤ sInf (J '' S) := le_csInf hne (by
      rintro _ ⟨y, hy, rfl⟩
      linarith [hfor y hy])
    linarith

/-- Pointwise comparison corollary of `IsApproxMinimizerOn` against any feasible point `y ∈ S`. -/
theorem IsApproxMinimizerOn.le_add {J : X → ℝ} {S : Set X} {η : ℝ} {x : X}
    (h : IsApproxMinimizerOn J S η x) (hbdd : BddBelow (J '' S)) {y : X} (hy : y ∈ S) :
    J x ≤ J y + η :=
  ((isApproxMinimizerOn_iff_forall_le hbdd).mp h).2 y hy

/-- Monotonicity of `IsApproxMinimizerOn` in the tolerance parameter `η`. -/
theorem IsApproxMinimizerOn.mono_eta {J : X → ℝ} {S : Set X} {η₁ η₂ : ℝ} {x : X}
    (h : IsApproxMinimizerOn J S η₁ x) (hη : η₁ ≤ η₂) :
    IsApproxMinimizerOn J S η₂ x := by
  rw [isApproxMinimizerOn_iff] at h ⊢
  exact ⟨h.1, by linarith⟩

/-- Existence of an `η`-approximate minimizer on any nonempty feasible set `S` on which `J` is
bounded below, for every strictly positive tolerance `0 < η`. -/
theorem exists_isApproxMinimizerOn {J : X → ℝ} {S : Set X} {η : ℝ}
    (hS : S.Nonempty) (hbdd : BddBelow (J '' S)) (hη : 0 < η) :
    ∃ x : X, IsApproxMinimizerOn J S η x := by
  have hne : (J '' S).Nonempty := hS.image J
  obtain ⟨v, ⟨x, hx, rfl⟩, hv⟩ :=
    (csInf_lt_iff hbdd hne).mp (lt_add_of_pos_right (sInf (J '' S)) hη)
  exact ⟨x, (isApproxMinimizerOn_iff J S η x).mpr ⟨hx, hv.le⟩⟩

end Functional

/-! ### Segment Taylor remainder estimate without derivative continuity -/

section TaylorRemainder

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Taylor remainder estimate along a segment without continuity of `DF`.**
If `F` has Fréchet derivative `DF z` at every point `z` of the segment `[x_dag, x]` and
`‖DF z - DF x_dag‖ ≤ L * ‖z - x_dag‖` on that segment, then
`‖F x - F x_dag - DF x_dag (x - x_dag)‖ ≤ (L / 2) * ‖x - x_dag‖ ^ 2`. -/
theorem norm_sub_fderiv_le_half_mul_sq (F : X → Y) (DF : X → X →L[ℝ] Y) {x_dag x : X} {L : ℝ}
    (hF : ∀ z ∈ segment ℝ x_dag x, HasFDerivAt F (DF z) z)
    (hDF : ∀ z ∈ segment ℝ x_dag x, ‖DF z - DF x_dag‖ ≤ L * ‖z - x_dag‖) :
    ‖F x - F x_dag - DF x_dag (x - x_dag)‖ ≤ (L / 2) * ‖x - x_dag‖ ^ 2 := by
  let v : X := x - x_dag
  let γ : ℝ → X := fun t ↦ x_dag + t • v
  let φ : ℝ → Y := fun t ↦ F (γ t) - F x_dag - t • DF x_dag v
  let φ' : ℝ → Y := fun t ↦ (DF (γ t) - DF x_dag) v
  let B : ℝ → ℝ := fun t ↦ (L / 2) * ‖v‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ L * ‖v‖ ^ 2 * t
  have hγ_seg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ x_dag x := by
    intro t ht
    rw [segment_eq_image' ℝ x_dag x]
    exact ⟨t, ht, rfl⟩
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := by
    intro t
    have hadd := (hasDerivAt_const t x_dag).add ((hasDerivAt_id t).smul_const v)
    rw [zero_add, one_smul] at hadd
    exact hadd
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hcomp : HasDerivAt (fun s : ℝ ↦ F (γ s)) (DF (γ t) v) t := by
      simpa [Function.comp_def] using
        ((hF (γ t) (hγ_seg t ht)).comp t (hγ_deriv t).hasFDerivAt).hasDerivAt
    have hrem : HasDerivAt (fun s : ℝ ↦ s • DF x_dag v) (DF x_dag v) t := by
      simpa using (hasDerivAt_id t).smul_const (DF x_dag v)
    have hsub := (hcomp.sub (hasDerivAt_const t (F x_dag))).sub hrem
    rw [sub_zero] at hsub
    exact hsub
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      have hmul := (hasDerivAt_id t).mul (hasDerivAt_id t)
      convert hmul using 1
      · ext s; simp [sq]
      · simp [two_mul]
    have hmul := hsq.const_mul ((L / 2) * ‖v‖ ^ 2)
    convert hmul using 1
    simp [B']
    ring
  have ha : ‖φ 0‖ ≤ B 0 := by
    simp [φ, γ, B]
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_right : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Ici t) t :=
    fun t ht ↦ (hφ_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := by
    intro t ht
    have hz := hγ_seg t (Ico_subset_Icc_self ht)
    have hlip : ‖DF (γ t) - DF x_dag‖ ≤ L * ‖γ t - x_dag‖ := hDF (γ t) hz
    have hdist : ‖γ t - x_dag‖ = t * ‖v‖ := by
      rw [show γ t - x_dag = t • v by simp [γ], norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc ‖φ' t‖
        = ‖(DF (γ t) - DF x_dag) v‖ := rfl
      _ ≤ ‖DF (γ t) - DF x_dag‖ * ‖v‖ := (DF (γ t) - DF x_dag).le_opNorm v
      _ ≤ (L * ‖γ t - x_dag‖) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
      _ = B' t := by rw [hdist]; simp only [B']; ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary hφ_cont hφ_right ha hB_deriv
    hbound (right_mem_Icc.mpr zero_le_one)
  simpa [φ, γ, v, B] using h1

end TaylorRemainder

/-! ### Surrogate nonlinear Tikhonov stability and local convergence rates -/

section SurrogateTikhonov

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Master quadratic surrogate nonlinear Tikhonov inequality.** Under the source condition
`x₀ - x_dag = DF.adjoint ω`, noise bound `‖F x_dag - y_delta‖ ≤ δ`, surrogate error bounds
`‖F x_dag - F_n x_dag‖ ≤ ρ` and `‖F x_n - F_n x_n‖ ≤ ρ`, Taylor remainder bound
`‖F x_n - F x_dag - DF (x_n - x_dag)‖ ≤ (L / 2) * ‖x_n - x_dag‖ ^ 2`, and `η`-approximate
optimality relative to `x_dag`, the squared residual shift and error satisfy
`(‖F_n x_n - y_delta‖ - α * ‖ω‖) ^ 2 + α * (1 - L * ‖ω‖) * ‖x_n - x_dag‖ ^ 2 ≤
(δ + ρ + α * ‖ω‖) ^ 2 + η`. -/
theorem nonlinTikhonov_surrogate_add_sq_le
    (F F_n : X → Y) (DF : X →L[ℝ] Y) {y_delta : Y} {x₀ x_dag x_n : X} {ω : Y}
    {α η δ ρ L : ℝ} (hα : 0 ≤ α)
    (hsrc : x₀ - x_dag = DF.adjoint ω)
    (hnoise : ‖F x_dag - y_delta‖ ≤ δ)
    (hfn_dag : ‖F x_dag - F_n x_dag‖ ≤ ρ)
    (hfn_xn : ‖F x_n - F_n x_n‖ ≤ ρ)
    (htay : ‖F x_n - F x_dag - DF (x_n - x_dag)‖ ≤ (L / 2) * ‖x_n - x_dag‖ ^ 2)
    (hmin : nonlinTikhonovFunctional F_n y_delta x₀ α x_n ≤
      nonlinTikhonovFunctional F_n y_delta x₀ α x_dag + η) :
    (‖F_n x_n - y_delta‖ - α * ‖ω‖) ^ 2 + α * (1 - L * ‖ω‖) * ‖x_n - x_dag‖ ^ 2 ≤
      (δ + ρ + α * ‖ω‖) ^ 2 + η := by
  rw [nonlinTikhonovFunctional_def, nonlinTikhonovFunctional_def] at hmin
  let e : X := x_n - x_dag
  let r_tay : Y := F x_n - F x_dag - DF e
  have hnorm_prior : ‖x_n - x₀‖ ^ 2 =
      ‖e‖ ^ 2 - 2 * ⟪e, x₀ - x_dag⟫_ℝ + ‖x_dag - x₀‖ ^ 2 := by
    have hsplit : x_n - x₀ = e - (x₀ - x_dag) := by simp only [e]; abel
    have hrev : ‖x₀ - x_dag‖ ^ 2 = ‖x_dag - x₀‖ ^ 2 := by rw [norm_sub_rev]
    rw [hsplit, norm_sub_sq_real, hrev]
  have hdag_res : ‖F_n x_dag - y_delta‖ ≤ δ + ρ := by
    have hsplit : F_n x_dag - y_delta = (F x_dag - y_delta) - (F x_dag - F_n x_dag) := by abel
    calc ‖F_n x_dag - y_delta‖
        = ‖(F x_dag - y_delta) - (F x_dag - F_n x_dag)‖ := by rw [hsplit]
      _ ≤ ‖F x_dag - y_delta‖ + ‖F x_dag - F_n x_dag‖ := norm_sub_le _ _
      _ ≤ δ + ρ := add_le_add hnoise hfn_dag
  have hdag_sq : ‖F_n x_dag - y_delta‖ ^ 2 ≤ (δ + ρ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdag_res 2
  have hDF_split : DF e =
      (F_n x_n - y_delta) + (y_delta - F x_dag) + (F x_n - F_n x_n) - r_tay := by
    simp only [r_tay]
    abel
  have hinner : ⟪e, x₀ - x_dag⟫_ℝ ≤
      (‖F_n x_n - y_delta‖ + δ + ρ + (L / 2) * ‖e‖ ^ 2) * ‖ω‖ := by
    rw [hsrc, DF.adjoint_inner_right, hDF_split, inner_sub_left, inner_add_left, inner_add_left]
    have hc1 : ⟪F_n x_n - y_delta, ω⟫_ℝ ≤ ‖F_n x_n - y_delta‖ * ‖ω‖ := real_inner_le_norm _ _
    have hc2 : ⟪y_delta - F x_dag, ω⟫_ℝ ≤ δ * ‖ω‖ := by
      calc ⟪y_delta - F x_dag, ω⟫_ℝ
          ≤ ‖y_delta - F x_dag‖ * ‖ω‖ := real_inner_le_norm _ _
        _ = ‖F x_dag - y_delta‖ * ‖ω‖ := by rw [norm_sub_rev]
        _ ≤ δ * ‖ω‖ := mul_le_mul_of_nonneg_right hnoise (norm_nonneg ω)
    have hc3 : ⟪F x_n - F_n x_n, ω⟫_ℝ ≤ ρ * ‖ω‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hfn_xn (norm_nonneg ω))
    have hc4 : -⟪r_tay, ω⟫_ℝ ≤ (L / 2) * ‖e‖ ^ 2 * ‖ω‖ := by
      calc -⟪r_tay, ω⟫_ℝ
          ≤ |⟪r_tay, ω⟫_ℝ| := neg_le_abs _
        _ ≤ ‖r_tay‖ * ‖ω‖ := abs_real_inner_le_norm _ _
        _ ≤ ((L / 2) * ‖e‖ ^ 2) * ‖ω‖ := mul_le_mul_of_nonneg_right htay (norm_nonneg ω)
    linarith
  have hscaled : 2 * α * ⟪e, x₀ - x_dag⟫_ℝ ≤
      2 * α * (‖F_n x_n - y_delta‖ + δ + ρ + (L / 2) * ‖e‖ ^ 2) * ‖ω‖ := by
    have h2α : 0 ≤ 2 * α := by positivity
    calc 2 * α * ⟪e, x₀ - x_dag⟫_ℝ
        ≤ 2 * α * ((‖F_n x_n - y_delta‖ + δ + ρ + (L / 2) * ‖e‖ ^ 2) * ‖ω‖) :=
          mul_le_mul_of_nonneg_left hinner h2α
      _ = 2 * α * (‖F_n x_n - y_delta‖ + δ + ρ + (L / 2) * ‖e‖ ^ 2) * ‖ω‖ := by ring
  rw [hnorm_prior] at hmin
  have hsub : ‖F_n x_n - y_delta‖ ^ 2 + α * ‖e‖ ^ 2 ≤
      ‖F_n x_dag - y_delta‖ ^ 2 + 2 * α * ⟪e, x₀ - x_dag⟫_ℝ + η := by
    linarith
  linarith

/-- **Surrogate nonlinear Tikhonov squared error and residual bounds.** Under `0 < α` and
`L * ‖ω‖ < 1`, both `α * (1 - L * ‖ω‖) * ‖x_n - x_dag‖ ^ 2` and
`(‖F_n x_n - y_delta‖ - α * ‖ω‖) ^ 2` are bounded by `(δ + ρ + α * ‖ω‖) ^ 2 + η`. -/
theorem nonlinTikhonov_surrogate_error_sq_le
    (F F_n : X → Y) (DF : X →L[ℝ] Y) {y_delta : Y} {x₀ x_dag x_n : X} {ω : Y}
    {α η δ ρ L : ℝ} (hα : 0 < α)
    (hsrc : x₀ - x_dag = DF.adjoint ω)
    (hLω : L * ‖ω‖ < 1)
    (hnoise : ‖F x_dag - y_delta‖ ≤ δ)
    (hfn_dag : ‖F x_dag - F_n x_dag‖ ≤ ρ)
    (hfn_xn : ‖F x_n - F_n x_n‖ ≤ ρ)
    (htay : ‖F x_n - F x_dag - DF (x_n - x_dag)‖ ≤ (L / 2) * ‖x_n - x_dag‖ ^ 2)
    (hmin : nonlinTikhonovFunctional F_n y_delta x₀ α x_n ≤
      nonlinTikhonovFunctional F_n y_delta x₀ α x_dag + η) :
    α * (1 - L * ‖ω‖) * ‖x_n - x_dag‖ ^ 2 ≤ (δ + ρ + α * ‖ω‖) ^ 2 + η ∧
      (‖F_n x_n - y_delta‖ - α * ‖ω‖) ^ 2 ≤ (δ + ρ + α * ‖ω‖) ^ 2 + η := by
  have hmaster := nonlinTikhonov_surrogate_add_sq_le F F_n DF hα.le hsrc hnoise hfn_dag hfn_xn
    htay hmin
  have hres_sq : 0 ≤ (‖F_n x_n - y_delta‖ - α * ‖ω‖) ^ 2 := sq_nonneg _
  have herr_nn : 0 ≤ α * (1 - L * ‖ω‖) * ‖x_n - x_dag‖ ^ 2 := by
    have h1 : 0 < 1 - L * ‖ω‖ := sub_pos.mpr hLω
    positivity
  exact ⟨by linarith, by linarith⟩

/-- **Norm reconstruction bound for surrogate nonlinear Tikhonov regularization.** -/
theorem nonlinTikhonov_surrogate_error_le
    (F F_n : X → Y) (DF : X →L[ℝ] Y) {y_delta : Y} {x₀ x_dag x_n : X} {ω : Y}
    {α η δ ρ L : ℝ} (hα : 0 < α)
    (hsrc : x₀ - x_dag = DF.adjoint ω)
    (hLω : L * ‖ω‖ < 1)
    (hnoise : ‖F x_dag - y_delta‖ ≤ δ)
    (hfn_dag : ‖F x_dag - F_n x_dag‖ ≤ ρ)
    (hfn_xn : ‖F x_n - F_n x_n‖ ≤ ρ)
    (htay : ‖F x_n - F x_dag - DF (x_n - x_dag)‖ ≤ (L / 2) * ‖x_n - x_dag‖ ^ 2)
    (hmin : nonlinTikhonovFunctional F_n y_delta x₀ α x_n ≤
      nonlinTikhonovFunctional F_n y_delta x₀ α x_dag + η) :
    ‖x_n - x_dag‖ ≤ Real.sqrt (((δ + ρ + α * ‖ω‖) ^ 2 + η) / (α * (1 - L * ‖ω‖))) := by
  have hsq := (nonlinTikhonov_surrogate_error_sq_le F F_n DF hα hsrc hLω hnoise hfn_dag hfn_xn
    htay hmin).1
  have hden : 0 < α * (1 - L * ‖ω‖) := mul_pos hα (sub_pos.mpr hLω)
  have hdiv : ‖x_n - x_dag‖ ^ 2 ≤ ((δ + ρ + α * ‖ω‖) ^ 2 + η) / (α * (1 - L * ‖ω‖)) := by
    rw [le_div_iff₀ hden]
    linarith
  exact Real.le_sqrt_of_sq_le hdiv

/-- **Residual bound for surrogate nonlinear Tikhonov regularization.** -/
theorem nonlinTikhonov_surrogate_residual_le
    (F F_n : X → Y) (DF : X →L[ℝ] Y) {y_delta : Y} {x₀ x_dag x_n : X} {ω : Y}
    {α η δ ρ L : ℝ} (hα : 0 < α)
    (hsrc : x₀ - x_dag = DF.adjoint ω)
    (hLω : L * ‖ω‖ < 1)
    (hnoise : ‖F x_dag - y_delta‖ ≤ δ)
    (hfn_dag : ‖F x_dag - F_n x_dag‖ ≤ ρ)
    (hfn_xn : ‖F x_n - F_n x_n‖ ≤ ρ)
    (htay : ‖F x_n - F x_dag - DF (x_n - x_dag)‖ ≤ (L / 2) * ‖x_n - x_dag‖ ^ 2)
    (hmin : nonlinTikhonovFunctional F_n y_delta x₀ α x_n ≤
      nonlinTikhonovFunctional F_n y_delta x₀ α x_dag + η) :
    ‖F_n x_n - y_delta‖ ≤ α * ‖ω‖ + Real.sqrt ((δ + ρ + α * ‖ω‖) ^ 2 + η) := by
  have hsq := (nonlinTikhonov_surrogate_error_sq_le F F_n DF hα hsrc hLω hnoise hfn_dag hfn_xn
    htay hmin).2
  have hle : ‖F_n x_n - y_delta‖ - α * ‖ω‖ ≤ Real.sqrt ((δ + ρ + α * ‖ω‖) ^ 2 + η) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

private lemma error_le_rate_of_sq_bound
    {ω_norm e_norm α η δ ρ L c₁ c₂ c₃ : ℝ}
    (hω : 0 ≤ ω_norm) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hLω : L * ω_norm < 1)
    (hα_pos : 0 < α) (hα_lo : c₁ * max δ ρ ≤ α) (hα_hi : α ≤ c₂ * max δ ρ)
    (hc₁ : 0 < c₁) (hc₃ : 0 ≤ c₃) (hη : η ≤ c₃ * α ^ 2)
    (hsq : α * (1 - L * ω_norm) * e_norm ^ 2 ≤ (δ + ρ + α * ω_norm) ^ 2 + η) :
    e_norm ≤ Real.sqrt (((2 + c₂ * ω_norm) ^ 2 / c₁ + c₃ * c₂) / (1 - L * ω_norm)) *
      (Real.sqrt δ + Real.sqrt ρ) := by
  set m := max δ ρ
  have hm_nn : 0 ≤ m := le_max_of_le_left hδ
  have hc₂ : 0 ≤ c₂ := by
    by_contra hc₂_neg
    push Not at hc₂_neg
    have hcm : c₂ * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc₂_neg.le hm_nn
    linarith
  have hsum_le : δ + ρ + α * ω_norm ≤ (2 + c₂ * ω_norm) * m := by
    have hδm : δ ≤ m := le_max_left δ ρ
    have hρm : ρ ≤ m := le_max_right δ ρ
    have hαω : α * ω_norm ≤ (c₂ * m) * ω_norm := mul_le_mul_of_nonneg_right hα_hi hω
    linarith
  have hsum_nn : 0 ≤ δ + ρ + α * ω_norm := by positivity
  have hsum_sq : (δ + ρ + α * ω_norm) ^ 2 ≤ (2 + c₂ * ω_norm) ^ 2 * m ^ 2 := by
    have h1 := pow_le_pow_left₀ hsum_nn hsum_le 2
    nlinarith [mul_pow (2 + c₂ * ω_norm) m 2]
  have hm_div : m ^ 2 / α ≤ m / c₁ := by
    rw [div_le_div_iff₀ hα_pos hc₁]
    calc m ^ 2 * c₁ = m * (c₁ * m) := by ring
      _ ≤ m * α := mul_le_mul_of_nonneg_left hα_lo hm_nn
  have hnum_div : ((δ + ρ + α * ω_norm) ^ 2 + η) / α ≤
      ((2 + c₂ * ω_norm) ^ 2 / c₁ + c₃ * c₂) * m := by
    rw [div_le_iff₀ hα_pos]
    have h1 : (δ + ρ + α * ω_norm) ^ 2 ≤ ((2 + c₂ * ω_norm) ^ 2 / c₁) * m * α := by
      have hdiv1 : (2 + c₂ * ω_norm) ^ 2 * (m ^ 2 / α) ≤
          (2 + c₂ * ω_norm) ^ 2 * (m / c₁) :=
        mul_le_mul_of_nonneg_left hm_div (sq_nonneg _)
      have hdiv2 : (2 + c₂ * ω_norm) ^ 2 * m ^ 2 / α ≤
          (2 + c₂ * ω_norm) ^ 2 / c₁ * m := by
        calc (2 + c₂ * ω_norm) ^ 2 * m ^ 2 / α
            = (2 + c₂ * ω_norm) ^ 2 * (m ^ 2 / α) := by ring
          _ ≤ (2 + c₂ * ω_norm) ^ 2 * (m / c₁) := hdiv1
          _ = (2 + c₂ * ω_norm) ^ 2 / c₁ * m := by ring
      have hdiv3 : (2 + c₂ * ω_norm) ^ 2 * m ^ 2 ≤ ((2 + c₂ * ω_norm) ^ 2 / c₁) * m * α :=
        (div_le_iff₀ hα_pos).mp (hdiv2.trans_eq (by ring))
      calc (δ + ρ + α * ω_norm) ^ 2
          ≤ (2 + c₂ * ω_norm) ^ 2 * m ^ 2 := hsum_sq
        _ ≤ ((2 + c₂ * ω_norm) ^ 2 / c₁) * m * α := hdiv3
    have h2 : η ≤ (c₃ * c₂ * m) * α := by
      calc η ≤ c₃ * α ^ 2 := hη
        _ = (c₃ * α) * α := by ring
        _ ≤ (c₃ * (c₂ * m)) * α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_hi hc₃) hα_pos.le
        _ = (c₃ * c₂ * m) * α := by ring
    linarith
  have h1L : 0 < 1 - L * ω_norm := sub_pos.mpr hLω
  set K : ℝ := ((2 + c₂ * ω_norm) ^ 2 / c₁ + c₃ * c₂) / (1 - L * ω_norm)
  have hK_nn : 0 ≤ K := by positivity
  have he_sq : e_norm ^ 2 ≤ K * m := by
    have hden : 0 < α * (1 - L * ω_norm) := mul_pos hα_pos h1L
    have hdiv : e_norm ^ 2 ≤ ((δ + ρ + α * ω_norm) ^ 2 + η) / α / (1 - L * ω_norm) := by
      rw [le_div_iff₀ h1L, le_div_iff₀ hα_pos]
      linarith
    have hdivK : ((δ + ρ + α * ω_norm) ^ 2 + η) / α / (1 - L * ω_norm) ≤ K * m := by
      have htmp := div_le_div_of_nonneg_right hnum_div h1L.le
      calc ((δ + ρ + α * ω_norm) ^ 2 + η) / α / (1 - L * ω_norm)
          ≤ ((2 + c₂ * ω_norm) ^ 2 / c₁ + c₃ * c₂) * m / (1 - L * ω_norm) := htmp
        _ = K * m := by dsimp only [K]; ring
    exact hdiv.trans hdivK
  have hm_sqrt : m ≤ (Real.sqrt δ + Real.sqrt ρ) ^ 2 := by
    have hrtδ : δ ≤ (Real.sqrt δ + Real.sqrt ρ) ^ 2 := by
      have h0 : δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ).symm
      nlinarith [Real.sqrt_nonneg δ, Real.sqrt_nonneg ρ]
    have hrtρ : ρ ≤ (Real.sqrt δ + Real.sqrt ρ) ^ 2 := by
      have h0 : ρ = Real.sqrt ρ ^ 2 := (Real.sq_sqrt hρ).symm
      nlinarith [Real.sqrt_nonneg δ, Real.sqrt_nonneg ρ]
    exact max_le hrtδ hrtρ
  have hfinal_sq : e_norm ^ 2 ≤ (Real.sqrt K * (Real.sqrt δ + Real.sqrt ρ)) ^ 2 := by
    calc e_norm ^ 2
        ≤ K * m := he_sq
      _ ≤ K * (Real.sqrt δ + Real.sqrt ρ) ^ 2 := mul_le_mul_of_nonneg_left hm_sqrt hK_nn
      _ = (Real.sqrt K) ^ 2 * (Real.sqrt δ + Real.sqrt ρ) ^ 2 := by rw [Real.sq_sqrt hK_nn]
      _ = (Real.sqrt K * (Real.sqrt δ + Real.sqrt ρ)) ^ 2 := by ring
  exact Real.le_sqrt_of_sq_le hfinal_sq |>.trans_eq (by
    rw [Real.sqrt_sq (by positivity)])

/-- **Local convergence rate for surrogate nonlinear Tikhonov regularization on a closed ball.**
For an `η`-approximate minimizer `x_n` on `D ∩ Metric.closedBall x_dag r` under a local Lipschitz
Fréchet derivative bound on `Metric.closedBall x_dag r`, local surrogate approximation accuracy `ρ`,
noise level `δ`, source condition `x₀ - x_dag = (DF x_dag).adjoint ω` with `L * ‖ω‖ < 1`, and
regularization parameter schedule `c₁ * max δ ρ ≤ α ≤ c₂ * max δ ρ` with `0 < α` and
`η ≤ c₃ * α ^ 2`, one obtains the `O(√δ + √ρ)` error rate with explicit constant
`Real.sqrt (((2 + c₂ * ‖ω‖) ^ 2 / c₁ + c₃ * c₂) / (1 - L * ‖ω‖))`. -/
theorem nonlinTikhonov_rate_on_ball
    (F F_n : X → Y) (DF : X → X →L[ℝ] Y) {D : Set X} {y_delta : Y} {x₀ x_dag x_n : X}
    {ω : Y} {r α η δ ρ L c₁ c₂ c₃ : ℝ}
    (hx_min : IsApproxMinimizerOn (nonlinTikhonovFunctional F_n y_delta x₀ α)
      (D ∩ Metric.closedBall x_dag r) η x_n)
    (hx_D : x_dag ∈ D)
    (hr : 0 < r)
    (hF : ∀ z ∈ Metric.closedBall x_dag r,
      HasFDerivAt F (DF z) z ∧ ‖DF z - DF x_dag‖ ≤ L * ‖z - x_dag‖)
    (hFn : ∀ z ∈ D ∩ Metric.closedBall x_dag r, ‖F z - F_n z‖ ≤ ρ)
    (hnoise : ‖F x_dag - y_delta‖ ≤ δ)
    (hsrc : x₀ - x_dag = (DF x_dag).adjoint ω)
    (hLω : L * ‖ω‖ < 1)
    (hα_pos : 0 < α)
    (hα_lo : c₁ * max δ ρ ≤ α)
    (hα_hi : α ≤ c₂ * max δ ρ)
    (hc₁ : 0 < c₁)
    (hc₃ : 0 ≤ c₃)
    (hη : η ≤ c₃ * α ^ 2) :
    ‖x_n - x_dag‖ ≤
      Real.sqrt (((2 + c₂ * ‖ω‖) ^ 2 / c₁ + c₃ * c₂) / (1 - L * ‖ω‖)) *
        (Real.sqrt δ + Real.sqrt ρ) := by
  have hx_dag_ball : x_dag ∈ D ∩ Metric.closedBall x_dag r :=
    ⟨hx_D, Metric.mem_closedBall_self hr.le⟩
  have hseg : segment ℝ x_dag x_n ⊆ Metric.closedBall x_dag r :=
    (convex_closedBall x_dag r).segment_subset hx_dag_ball.2 hx_min.1.2
  have htay : ‖F x_n - F x_dag - DF x_dag (x_n - x_dag)‖ ≤ (L / 2) * ‖x_n - x_dag‖ ^ 2 :=
    norm_sub_fderiv_le_half_mul_sq F DF (fun z hz ↦ (hF z (hseg hz)).1)
      (fun z hz ↦ (hF z (hseg hz)).2)
  have hfn_dag : ‖F x_dag - F_n x_dag‖ ≤ ρ := hFn x_dag hx_dag_ball
  have hfn_xn : ‖F x_n - F_n x_n‖ ≤ ρ := hFn x_n hx_min.1
  have hbdd := bddBelow_nonlinTikhonovFunctional F_n y_delta x₀ hα_pos.le
    (D ∩ Metric.closedBall x_dag r)
  have hmin : nonlinTikhonovFunctional F_n y_delta x₀ α x_n ≤
      nonlinTikhonovFunctional F_n y_delta x₀ α x_dag + η :=
    hx_min.le_add hbdd hx_dag_ball
  have hsq := (nonlinTikhonov_surrogate_error_sq_le F F_n (DF x_dag) hα_pos hsrc hLω hnoise
    hfn_dag hfn_xn htay hmin).1
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hnoise
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hfn_dag
  exact error_le_rate_of_sq_bound (norm_nonneg ω) hδ hρ hLω hα_pos hα_lo hα_hi hc₁ hc₃ hη hsq

/-- **Linear surrogate Tikhonov convergence rate.** Specialization of the surrogate Tikhonov
convergence theory to a continuous linear operator `F : X →L[ℝ] Y` with prior `x₀ = 0`, source
condition `x_dag = F.adjoint ω`, and `L = 0`, requiring no local ball restriction. -/
theorem linearTikhonov_surrogate_rate
    (F : X →L[ℝ] Y) (F_n : X → Y) {D : Set X} {y_delta : Y} {x_dag x_n : X}
    {ω : Y} {α η δ ρ c₁ c₂ c₃ : ℝ}
    (hx_min : IsApproxMinimizerOn (nonlinTikhonovFunctional F_n y_delta 0 α) D η x_n)
    (hx_D : x_dag ∈ D)
    (hFn : ∀ z ∈ D, ‖F z - F_n z‖ ≤ ρ)
    (hnoise : ‖F x_dag - y_delta‖ ≤ δ)
    (hsrc : x_dag = F.adjoint ω)
    (hα_pos : 0 < α)
    (hα_lo : c₁ * max δ ρ ≤ α)
    (hα_hi : α ≤ c₂ * max δ ρ)
    (hc₁ : 0 < c₁)
    (hc₃ : 0 ≤ c₃)
    (hη : η ≤ c₃ * α ^ 2) :
    ‖x_n - x_dag‖ ≤
      Real.sqrt ((2 + c₂ * ‖ω‖) ^ 2 / c₁ + c₃ * c₂) * (Real.sqrt δ + Real.sqrt ρ) := by
  have hsrc' : (0 : X) - x_dag = F.adjoint (-ω) := by
    rw [zero_sub, hsrc, map_neg]
  have hLω : (0 : ℝ) * ‖-ω‖ < 1 := by simp
  have htay : ‖F x_n - F x_dag - F (x_n - x_dag)‖ ≤ (0 / 2 : ℝ) * ‖x_n - x_dag‖ ^ 2 := by
    rw [map_sub, sub_self, norm_zero]
    simp
  have hfn_dag : ‖F x_dag - F_n x_dag‖ ≤ ρ := hFn x_dag hx_D
  have hfn_xn : ‖F x_n - F_n x_n‖ ≤ ρ := hFn x_n hx_min.1
  have hbdd := bddBelow_nonlinTikhonovFunctional F_n y_delta 0 hα_pos.le D
  have hmin := hx_min.le_add hbdd hx_D
  have hsq := (nonlinTikhonov_surrogate_error_sq_le F F_n F hα_pos hsrc' hLω hnoise hfn_dag
    hfn_xn htay hmin).1
  rw [norm_neg] at hsq
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hnoise
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hfn_dag
  have hrate := error_le_rate_of_sq_bound (norm_nonneg ω) hδ hρ (by norm_num) hα_pos hα_lo hα_hi
    hc₁ hc₃ hη hsq
  simpa using hrate

end SurrogateTikhonov

/-! ### Positive and non-locality sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete nonlinear operator `x ↦ (x₀² / 4 + 3 x₀ - 7, 0)` on `EuclideanSpace ℝ (Fin 2)`,
satisfying `nonlinQuadFinTwo !₂[2, 0] = 0` with globally `(1 / 2)`-Lipschitz Fréchet derivative. -/
def nonlinQuadFinTwo (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 ^ 2 / 4 + 3 * x 0 - 7) • EuclideanSpace.single 0 1

/-- Definitional formula for `InnerProductSpace.nonlinQuadFinTwo`. -/
theorem nonlinQuadFinTwo_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinQuadFinTwo x = (x 0 ^ 2 / 4 + 3 * x 0 - 7) • EuclideanSpace.single 0 1 := rfl

@[simp, grind =]
theorem nonlinQuadFinTwo_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    nonlinQuadFinTwo x i = if i = 0 then x 0 ^ 2 / 4 + 3 * x 0 - 7 else 0 := by
  rw [nonlinQuadFinTwo_def]
  fin_cases i <;> simp

/-- Candidate Fréchet derivative `(z₀ / 2 + 3) • fstProjFinTwo` of `nonlinQuadFinTwo` at `z`. -/
def nonlinQuadDerivFinTwo (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (z 0 / 2 + 3) • ContinuousLinearMap.fstProjFinTwo

/-- Definitional formula for `InnerProductSpace.nonlinQuadDerivFinTwo`. -/
theorem nonlinQuadDerivFinTwo_def (z : EuclideanSpace ℝ (Fin 2)) :
    nonlinQuadDerivFinTwo z = (z 0 / 2 + 3) • ContinuousLinearMap.fstProjFinTwo := rfl

private lemma fstProjFinTwo_opNorm_le_one :
    ‖ContinuousLinearMap.fstProjFinTwo‖ ≤ (1 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  rw [one_mul]
  have hsq : ‖ContinuousLinearMap.fstProjFinTwo h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, ContinuousLinearMap.fstProjFinTwo_apply,
      Real.norm_eq_abs, sq_abs]
    norm_num
    exact sq_nonneg (h 1)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma fstProjFinTwo_adjoint_eq :
    ContinuousLinearMap.fstProjFinTwo.adjoint = ContinuousLinearMap.fstProjFinTwo := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, ContinuousLinearMap.fstProjFinTwo_apply,
    RCLike.inner_apply, conj_trivial]
  norm_num

/-- Fréchet differentiability of `nonlinQuadFinTwo` everywhere on `EuclideanSpace ℝ (Fin 2)` with
derivative `nonlinQuadDerivFinTwo z`. -/
theorem hasFDerivAt_nonlinQuadFinTwo (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt nonlinQuadFinTwo (nonlinQuadDerivFinTwo z) z := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  have hℓ : ∀ x : EuclideanSpace ℝ (Fin 2), ℓ x = x 0 := by
    intro x
    simp [ℓ, e₀, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hfn : nonlinQuadFinTwo =
      fun x ↦ ((ℓ x) ^ 2 / 4 + 3 * ℓ x - 7) • e₀ := by
    ext x i
    fin_cases i <;> simp [hℓ x, e₀, PiLp.smul_apply]
  rw [hfn]
  have hsq : HasFDerivAt (fun x ↦ (ℓ x) ^ 2) (ℓ z • ℓ + ℓ z • ℓ) z := by
    convert ℓ.hasFDerivAt.mul ℓ.hasFDerivAt using 1
    ext x
    simp [sq]
  have h1 : HasFDerivAt (fun x ↦ (ℓ x) ^ 2 / 4) ((4 : ℝ)⁻¹ • (ℓ z • ℓ + ℓ z • ℓ)) z := by
    simpa only [div_eq_inv_mul] using hsq.const_mul (4 : ℝ)⁻¹
  have h2 : HasFDerivAt (fun x ↦ 3 * ℓ x) ((3 : ℝ) • ℓ) z := ℓ.hasFDerivAt.const_mul 3
  have h3 := ((h1.add h2).sub (hasFDerivAt_const (7 : ℝ) z)).smul_const e₀
  convert h3 using 1
  ext h i
  fin_cases i
  · simp [nonlinQuadDerivFinTwo_def, hℓ z, e₀, ℓ, innerSL_apply_apply,
      EuclideanSpace.inner_single_left]
    ring
  · simp [nonlinQuadDerivFinTwo_def, e₀]

/-- Global `(1 / 2)`-Lipschitz estimate for `nonlinQuadDerivFinTwo`. -/
theorem norm_nonlinQuadDerivFinTwo_sub_le (z x_dag : EuclideanSpace ℝ (Fin 2)) :
    ‖nonlinQuadDerivFinTwo z - nonlinQuadDerivFinTwo x_dag‖ ≤ (1 / 2 : ℝ) * ‖z - x_dag‖ := by
  have hdiff : nonlinQuadDerivFinTwo z - nonlinQuadDerivFinTwo x_dag =
      ((z 0 - x_dag 0) / 2) • ContinuousLinearMap.fstProjFinTwo := by
    rw [nonlinQuadDerivFinTwo_def, nonlinQuadDerivFinTwo_def, ← sub_smul]
    congr 1
    ring
  have hcoord : |z 0 - x_dag 0| ≤ ‖z - x_dag‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (z - x_dag) (0 : Fin 2))
  calc ‖nonlinQuadDerivFinTwo z - nonlinQuadDerivFinTwo x_dag‖
      = |(z 0 - x_dag 0) / 2| * ‖ContinuousLinearMap.fstProjFinTwo‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs]
    _ ≤ |(z 0 - x_dag 0) / 2| * 1 :=
        mul_le_mul_of_nonneg_left fstProjFinTwo_opNorm_le_one (abs_nonneg _)
    _ = (1 / 2 : ℝ) * |z 0 - x_dag 0| := by
        rw [mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
    _ ≤ (1 / 2 : ℝ) * ‖z - x_dag‖ :=
        mul_le_mul_of_nonneg_left hcoord (by norm_num)

/-- Truncated surrogate operator matching `nonlinQuadFinTwo` identically on `closedBall !₂[2, 0] 1`
and vanishing identically outside it. -/
def nonlinQuadTruncSurrogateFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if dist x !₂[2, 0] ≤ 1 then nonlinQuadFinTwo x else 0

/-- Definitional formula for `InnerProductSpace.nonlinQuadTruncSurrogateFinTwo`. -/
theorem nonlinQuadTruncSurrogateFinTwo_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinQuadTruncSurrogateFinTwo x =
      if dist x !₂[2, 0] ≤ 1 then nonlinQuadFinTwo x else 0 := rfl

private lemma finTwo_norm_sq_expand (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

private lemma finTwo_dist_sq_expand (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

private lemma nonlinQuadFinTwo_two :
    nonlinQuadFinTwo !₂[2, 0] = 0 := by
  ext i
  fin_cases i
  · simp only [nonlinQuadFinTwo_apply, Matrix.cons_val_zero, PiLp.zero_apply]
    norm_num
  · simp [nonlinQuadFinTwo_apply]

private lemma nonlinQuadDerivFinTwo_two_adjoint :
    (nonlinQuadDerivFinTwo !₂[2, 0]).adjoint =
      (4 : ℝ) • ContinuousLinearMap.fstProjFinTwo := by
  have hDF : nonlinQuadDerivFinTwo !₂[2, 0] =
      (4 : ℝ) • ContinuousLinearMap.fstProjFinTwo := by
    simp only [nonlinQuadDerivFinTwo_def, Matrix.cons_val_zero]
    norm_num
  rw [hDF, map_smul, fstProjFinTwo_adjoint_eq]

private lemma source_cond_finTwo :
    (0 : EuclideanSpace ℝ (Fin 2)) - !₂[2, 0] =
      (nonlinQuadDerivFinTwo !₂[2, 0]).adjoint !₂[-1 / 2, 0] := by
  rw [nonlinQuadDerivFinTwo_two_adjoint]
  ext i
  fin_cases i
  · simp [ContinuousLinearMap.fstProjFinTwo_apply]
    norm_num
  · simp [ContinuousLinearMap.fstProjFinTwo_apply]

private lemma norm_neg_half_e0 :
    ‖(!₂[-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
  have hsq : ‖(!₂[-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [finTwo_norm_sq_expand]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- **Positive intended-domain witness on `EuclideanSpace ℝ (Fin 2)`.** Exhibits a genuinely
nonlinear operator `F` (`L = 1 / 2 > 0`), shifted surrogate `F_n ≠ F` (`ρ = 1 / 16 > 0`), noisy
datum `y_delta` (`δ = 1 / 16 > 0`), exact solution `x_dag = !₂[2, 0]`, source element
`ω = !₂[-1 / 2, 0]` (`L * ‖ω‖ = 1 / 4 < 1`), and explicit approximate minimizer
`x_n = !₂[2 - 1 / 128, 0] ≠ x_dag` on `Metric.closedBall x_dag 1`, jointly satisfying every
hypothesis and the quantitative `O(√δ + √ρ)` rate of `nonlinTikhonov_rate_on_ball`. -/
theorem exists_nontrivial_nonlinTikhonov_finTwo_witness :
    ∃ (F F_n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (DF : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (y_delta x₀ x_dag x_n ω : EuclideanSpace ℝ (Fin 2)),
      DF !₂[1, 0] ≠ DF !₂[2, 0] ∧
      F_n ≠ F ∧ x_n ≠ x_dag ∧
      IsApproxMinimizerOn (nonlinTikhonovFunctional F_n y_delta x₀ (1 / 16))
        (Set.univ ∩ Metric.closedBall x_dag 1) (1 / 256) x_n ∧
      (∀ z ∈ Metric.closedBall x_dag 1,
        HasFDerivAt F (DF z) z ∧ ‖DF z - DF x_dag‖ ≤ (1 / 2 : ℝ) * ‖z - x_dag‖) ∧
      (∀ z ∈ Set.univ ∩ Metric.closedBall x_dag 1, ‖F z - F_n z‖ ≤ (1 / 16 : ℝ)) ∧
      ‖F x_dag - y_delta‖ ≤ (1 / 16 : ℝ) ∧
      x₀ - x_dag = (DF x_dag).adjoint ω ∧
      (1 / 2 : ℝ) * ‖ω‖ < 1 ∧
      ‖x_n - x_dag‖ ≤
        Real.sqrt (((2 + 1 * ‖ω‖) ^ 2 / 1 + 1 * 1) / (1 - (1 / 2 : ℝ) * ‖ω‖)) *
          (Real.sqrt (1 / 16) + Real.sqrt (1 / 16)) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := nonlinQuadFinTwo
  let F_n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ F x + !₂[1 / 16, 0]
  let DF := nonlinQuadDerivFinTwo
  let y_delta : EuclideanSpace ℝ (Fin 2) := !₂[1 / 16, 0]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x_dag : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let x_n : EuclideanSpace ℝ (Fin 2) := !₂[2 - 1 / 128, 0]
  let ω : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, 0]
  have hDF_ne : nonlinQuadDerivFinTwo !₂[1, 0] ≠ nonlinQuadDerivFinTwo !₂[2, 0] := by
    intro h
    have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T !₂[1, 0] 0) h
    simp [nonlinQuadDerivFinTwo_def] at h0
  have hFn_ne : F_n ≠ F := by
    intro h
    have h0 := congrArg (fun g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
      g 0 0) h
    simp [F_n, F] at h0
  have hxn_ne : x_n ≠ x_dag := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x_n, x_dag] at h0
  have hF_prop : ∀ z ∈ Metric.closedBall x_dag 1,
      HasFDerivAt F (DF z) z ∧ ‖DF z - DF x_dag‖ ≤ (1 / 2 : ℝ) * ‖z - x_dag‖ :=
    fun z _ ↦ ⟨hasFDerivAt_nonlinQuadFinTwo z, norm_nonlinQuadDerivFinTwo_sub_le z x_dag⟩
  have hFn_prop : ∀ z ∈ Set.univ ∩ Metric.closedBall x_dag 1,
      ‖F z - F_n z‖ ≤ (1 / 16 : ℝ) := by
    intro z _
    have hnorm : ‖F z - F_n z‖ = 1 / 16 := by
      have hsq : ‖F z - F_n z‖ ^ 2 = (1 / 16 : ℝ) ^ 2 := by
        rw [show F z - F_n z = -!₂[(1 / 16 : ℝ), 0] by simp only [F_n]; abel, norm_neg,
          finTwo_norm_sq_expand]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    exact hnorm.le
  have hnoise : ‖F x_dag - y_delta‖ ≤ (1 / 16 : ℝ) := by
    have hnorm : ‖F x_dag - y_delta‖ = 1 / 16 := by
      rw [show F x_dag = 0 from nonlinQuadFinTwo_two, zero_sub, norm_neg]
      have hsq : ‖y_delta‖ ^ 2 = (1 / 16 : ℝ) ^ 2 := by
        rw [finTwo_norm_sq_expand]
        norm_num [y_delta]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    exact hnorm.le
  have hsrc : x₀ - x_dag = (DF x_dag).adjoint ω := source_cond_finTwo
  have hLω : (1 / 2 : ℝ) * ‖ω‖ < 1 := by
    rw [show ‖ω‖ = 1 / 2 from norm_neg_half_e0]
    norm_num
  have hmin : IsApproxMinimizerOn (nonlinTikhonovFunctional F_n y_delta x₀ (1 / 16))
      (Set.univ ∩ Metric.closedBall x_dag 1) (1 / 256) x_n := by
    have hbdd := bddBelow_nonlinTikhonovFunctional F_n y_delta x₀ (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (Set.univ ∩ Metric.closedBall x_dag 1)
    rw [isApproxMinimizerOn_iff_forall_le hbdd]
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖x_n - x_dag‖ ^ 2 = (1 / 128 : ℝ) ^ 2 := by
        rw [finTwo_dist_sq_expand]
        norm_num [x_n, x_dag]
      have hnorm : ‖x_n - x_dag‖ = 1 / 128 :=
        (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      linarith
    · intro z hz
      have hzb : ‖z - x_dag‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
      have hz0_bd : |z 0 - 2| ≤ 1 := by
        have hle := PiLp.norm_apply_le (z - x_dag) (0 : Fin 2)
        simpa [PiLp.sub_apply, Real.norm_eq_abs, x_dag] using hle.trans hzb
      have ht_lo : -1 ≤ z 0 - 2 := (abs_le.mp hz0_bd).1
      have hJz : 1 / 4 - 1 / 256 ≤ nonlinTikhonovFunctional F_n y_delta x₀ (1 / 16) z := by
        rw [nonlinTikhonovFunctional_def]
        have hres : ‖F_n z - y_delta‖ ^ 2 = ((z 0 - 2) * (4 + (z 0 - 2) / 4)) ^ 2 := by
          have hsub : F_n z - y_delta = F z := by
            ext i
            fin_cases i <;> simp [F_n, y_delta]
          rw [hsub, finTwo_norm_sq_expand]
          simp only [F, nonlinQuadFinTwo_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
          norm_num
          ring
        have hpri : ‖z - x₀‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
          rw [show z - x₀ = z by simp [x₀], finTwo_norm_sq_expand]
        rw [hres, hpri]
        set t : ℝ := z 0 - 2
        have h4t : (15 / 4 : ℝ) ≤ 4 + t / 4 := by linarith
        have hsq_4t : (225 / 16 : ℝ) ≤ (4 + t / 4) ^ 2 := by nlinarith
        have hsq_t : (225 / 16 : ℝ) * t ^ 2 ≤ (t * (4 + t / 4)) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hsq_4t (sq_nonneg t) |>.trans_eq (by ring)
        have hquad : 0 ≤ (113 / 8 : ℝ) * (t + 1 / 113) ^ 2 := by positivity
        have hz0_eq : z 0 = 2 + t := by simp only [t]; ring
        rw [hz0_eq]
        nlinarith [sq_nonneg (z 1)]
      have hJxn : nonlinTikhonovFunctional F_n y_delta x₀ (1 / 16) x_n ≤ 1 / 4 := by
        rw [nonlinTikhonovFunctional_def]
        have hres : ‖F_n x_n - y_delta‖ ^ 2 = (x_n 0 ^ 2 / 4 + 3 * x_n 0 - 7) ^ 2 := by
          have hsub : F_n x_n - y_delta = F x_n := by
            ext i
            fin_cases i <;> simp [F_n, y_delta]
          rw [hsub, finTwo_norm_sq_expand]
          simp [F]
        have hpri : ‖x_n - x₀‖ ^ 2 = x_n 0 ^ 2 + x_n 1 ^ 2 := by
          rw [show x_n - x₀ = x_n by simp [x₀], finTwo_norm_sq_expand]
        rw [hres, hpri]
        simp only [x_n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      linarith
  have hrate := nonlinTikhonov_rate_on_ball F F_n DF (D := Set.univ) (y_delta := y_delta)
    (x₀ := x₀) (x_dag := x_dag) (x_n := x_n) (ω := ω) (r := 1) (α := 1 / 16) (η := 1 / 256)
    (δ := 1 / 16) (ρ := 1 / 16) (L := 1 / 2) (c₁ := 1) (c₂ := 1) (c₃ := 1)
    hmin (Set.mem_univ x_dag) zero_lt_one hF_prop hFn_prop hnoise hsrc hLω
    (by norm_num) (by simp) (by simp) zero_lt_one zero_le_one (by norm_num)
  exact ⟨F, F_n, DF, y_delta, x₀, x_dag, x_n, ω, hDF_ne, hFn_ne, hxn_ne, hmin, hF_prop, hFn_prop,
    hnoise, hsrc, hLω, hrate⟩

/-- **Negative sharpness witness showing necessity of ball containment.** Even with exact data
`y_delta = 0` (`δ = 0`), a smooth nonlinear operator `F` (`L = 1 / 2`), source condition
`x₀ - x_dag = (DF x_dag).adjoint ω` (`L * ‖ω‖ = 1 / 4 < 1`), and a surrogate `F_n` agreeing
identically with `F` on `Metric.closedBall x_dag 1` (`ρ = 0` on the ball), omitting the ball
containment allows `x_n = 0 ≠ x_dag` to be a global exact minimizer (and hence an `η`-approximate
minimizer for every `α > 0` and `η ≥ 0`). -/
theorem exists_nonlocal_global_minimizer_finTwo_witness :
    ∃ (F F_n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (DF : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x₀ x_dag ω : EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) ≠ x_dag ∧
      (∀ z ∈ Metric.closedBall x_dag 1,
        HasFDerivAt F (DF z) z ∧ ‖DF z - DF x_dag‖ ≤ (1 / 2 : ℝ) * ‖z - x_dag‖) ∧
      (∀ z ∈ Metric.closedBall x_dag 1, F_n z = F z) ∧
      F x_dag = 0 ∧
      x₀ - x_dag = (DF x_dag).adjoint ω ∧
      (1 / 2 : ℝ) * ‖ω‖ < 1 ∧
      ∀ {α η : ℝ}, 0 < α → 0 ≤ η →
        IsApproxMinimizerOn (nonlinTikhonovFunctional F_n 0 x₀ α) Set.univ η 0 := by
  let x_dag : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let ω : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, 0]
  refine ⟨nonlinQuadFinTwo, nonlinQuadTruncSurrogateFinTwo, nonlinQuadDerivFinTwo, 0, x_dag,
    ω, ?_, ?_, ?_, nonlinQuadFinTwo_two, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x_dag] at h0
  · exact fun z _ ↦
      ⟨hasFDerivAt_nonlinQuadFinTwo z, norm_nonlinQuadDerivFinTwo_sub_le z x_dag⟩
  · intro z hz
    rw [Metric.mem_closedBall] at hz
    dsimp only [x_dag] at hz
    rw [nonlinQuadTruncSurrogateFinTwo_def]
    split_ifs with h
    · rfl
    · exact absurd hz h
  · exact source_cond_finTwo
  · rw [show ‖ω‖ = 1 / 2 from norm_neg_half_e0]
    norm_num
  · intro α η hα hη
    have hbdd := bddBelow_nonlinTikhonovFunctional nonlinQuadTruncSurrogateFinTwo 0 0 hα.le
      Set.univ
    rw [isApproxMinimizerOn_iff_forall_le hbdd]
    refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
    have hnot : ¬ dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] ≤ 1 := by
      rw [dist_eq_norm]
      have hsq : ‖(0 : EuclideanSpace ℝ (Fin 2)) - x_dag‖ ^ 2 = 2 ^ 2 := by
        rw [finTwo_dist_sq_expand]
        norm_num [x_dag]
      have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - x_dag‖ = 2 :=
        (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      linarith
    have hfn0 : nonlinQuadTruncSurrogateFinTwo 0 = 0 := by
      rw [nonlinQuadTruncSurrogateFinTwo_def]
      split_ifs
      rfl
    have hJ0 : nonlinTikhonovFunctional nonlinQuadTruncSurrogateFinTwo 0 0 α 0 = 0 := by
      rw [nonlinTikhonovFunctional_self, hfn0]
      simp
    have hJy : 0 ≤ nonlinTikhonovFunctional nonlinQuadTruncSurrogateFinTwo 0 0 α y :=
      nonlinTikhonovFunctional_nonneg _ _ _ hα.le y
    linarith

end Witness

end InnerProductSpace
