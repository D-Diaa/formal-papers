/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
import TauCeti.Analysis.Semigroups.Resolvent.Complex

/-!
# Semigroups and Sectorial Resolvents of Upper-Semibounded Self-Adjoint Operators

Reusable Hilbert-space semigroup generation, uniqueness, and exterior sectorial resolvent decay
for upper-semibounded self-adjoint operators `A : H →ₗ.[ℂ] H` via `LinearPMap.realSpectralPVM`.

## Main declarations

- `TauCeti.ProjValMeasure`: `expUpperSymbol`, `expUpperSymbol_zero`, `expUpperSymbol_apply_of_le`,
  `expUpperSymbol_add`, `star_expUpperSymbol`, `norm_expUpperSymbol_le`,
  `isSelfAdjoint_integral_expUpperSymbol`, `norm_integral_expUpperSymbol_le`.
- `LinearPMap`: `eq_of_resolvent_eq`, `realSpectralPVM_proj_Ioi_eq_zero`,
  `eventually_le_realSpectralPVM_ae`, `isSelfAdjoint_integral_realSpectralPVM_expUpperSymbol`,
  `norm_integral_realSpectralPVM_expUpperSymbol_le`, `spectrum_re_le_of_complexGenerator_eq`,
  `mem_resolventSet_and_norm_resolvent_le_of_le`,
  `exists_norm_resolvent_le_div_norm_outside_sector`, `complexScalarPMap`,
  `semiboundedSemigroup_complexScalarPMap_witness`, `natDiagDomain`, `natDiagPMap`,
  `isSelfAdjoint_natDiagPMap`, `not_exists_complexGenerator_eq_natDiagPMap`,
  `not_exists_generator_eq_natDiagPMap`.
- `IsSelfAdjoint`: `semiboundedSemigroup`, `isComplexLinear_semiboundedSemigroup`,
  `semiboundedSemigroup_realOperator_of_nonneg`, `hasGrowthBound_semiboundedSemigroup`,
  `complexGenerator_semiboundedSemigroup`, `eq_semiboundedSemigroup_of_complexGenerator_eq`,
  `realOperator_apply_of_complexGenerator_eq`, `exists_complexGenerator_eq_iff`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### Truncated exponential Bounded Borel symbol -/

namespace TauCeti.ProjValMeasure

section ExpUpperSymbol

/-- Bounded Borel symbol on `ℝ` representing `x ↦ exp (min x M * t)` for `0 ≤ t` and `1` for
`t < 0`, used to construct the `C₀`-semigroup of an upper-semibounded self-adjoint operator. -/
def expUpperSymbol (M t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun x : ℝ ↦ ((Real.exp (min x M * max t 0) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_id.min continuous_const).mul continuous_const))).measurable
    ⟨Real.exp (M * max t 0), Real.exp_nonneg _, fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right x M) (le_max_right t 0))⟩

theorem expUpperSymbol_def (M t : ℝ) :
    ⇑(expUpperSymbol M t) = fun x : ℝ ↦ ((Real.exp (min x M * max t 0) : ℝ) : ℂ) :=
  funext fun _ ↦ by rw [expUpperSymbol, BoundedBorelFunction.ofFunction_apply]

/-- For `0 ≤ t`, `expUpperSymbol M t` evaluates at `x` to `exp (min x M * t)`. -/
theorem expUpperSymbol_apply_of_nonneg {M t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    expUpperSymbol M t x = ((Real.exp (min x M * t) : ℝ) : ℂ) := by
  rw [expUpperSymbol, BoundedBorelFunction.ofFunction_apply, max_eq_left ht]

/-- For `t ≤ 0`, `expUpperSymbol M t` is identically `1`. -/
theorem expUpperSymbol_of_nonpos {M t : ℝ} (ht : t ≤ 0) : expUpperSymbol M t = 1 := by
  ext x; rw [expUpperSymbol, BoundedBorelFunction.ofFunction_apply, max_eq_right ht, mul_zero,
    Real.exp_zero, Complex.ofReal_one, BoundedBorelFunction.one_apply]

@[simp, grind =] theorem expUpperSymbol_of_neg {M t : ℝ} (ht : t < 0) : expUpperSymbol M t = 1 :=
  expUpperSymbol_of_nonpos ht.le

@[simp, grind =] theorem expUpperSymbol_zero (M : ℝ) : expUpperSymbol M 0 = 1 :=
  expUpperSymbol_of_nonpos le_rfl

@[simp, grind =] theorem expUpperSymbol_apply_of_le {M t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ M) :
    expUpperSymbol M t x = ((Real.exp (x * t) : ℝ) : ℂ) := by
  rw [expUpperSymbol_apply_of_nonneg ht, min_eq_left hx]

/-- Semigroup law for `expUpperSymbol` at nonnegative times. -/
theorem expUpperSymbol_add {M s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    expUpperSymbol M (s + t) = expUpperSymbol M s * expUpperSymbol M t := by
  ext x; rw [expUpperSymbol_apply_of_nonneg (add_nonneg hs ht), BoundedBorelFunction.mul_apply,
    expUpperSymbol_apply_of_nonneg hs, expUpperSymbol_apply_of_nonneg ht, ← Complex.ofReal_mul,
    ← Real.exp_add, mul_add]

@[simp, grind =] theorem star_expUpperSymbol (M t : ℝ) :
    star (expUpperSymbol M t) = expUpperSymbol M t := by
  ext x; rw [BoundedBorelFunction.star_apply, expUpperSymbol, BoundedBorelFunction.ofFunction_apply,
    RCLike.star_def, Complex.conj_ofReal]

/-- Pointwise norm bound on `expUpperSymbol M t` for `0 ≤ t`. -/
theorem norm_expUpperSymbol_apply_le {M t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖expUpperSymbol M t x‖ ≤ Real.exp (M * t) := by
  rw [expUpperSymbol_apply_of_nonneg ht, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right x M) ht)

/-- Supremum norm bound `‖expUpperSymbol M t‖ ≤ exp (M * t)` for `0 ≤ t`. -/
theorem norm_expUpperSymbol_le {M t : ℝ} (ht : 0 ≤ t) :
    ‖expUpperSymbol M t‖ ≤ Real.exp (M * t) :=
  (BoundedBorelFunction.norm_le (Real.exp_nonneg _)).2 (norm_expUpperSymbol_apply_le ht)

/-- Exact supremum norm `‖expUpperSymbol M t‖ = exp (M * t)` for `0 ≤ t`. -/
theorem norm_expUpperSymbol_of_nonneg {M t : ℝ} (ht : 0 ≤ t) :
    ‖expUpperSymbol M t‖ = Real.exp (M * t) := by
  refine le_antisymm (norm_expUpperSymbol_le ht) ?_
  have hM := (expUpperSymbol M t).norm_coe_le_norm M
  rwa [expUpperSymbol_apply_of_le ht le_rfl, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)] at hM

end ExpUpperSymbol

section PVMIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Integrating `expUpperSymbol M t` against any Borel PVM produces a self-adjoint operator. -/
theorem isSelfAdjoint_integral_expUpperSymbol (P : ProjValMeasure ℝ H) (M t : ℝ) :
    IsSelfAdjoint (P.integral (expUpperSymbol M t)) := by
  rw [isSelfAdjoint_iff, ← map_star, star_expUpperSymbol]

/-- Operator-norm bound `‖P.integral (expUpperSymbol M t)‖ ≤ exp (M * t)` for `0 ≤ t`. -/
theorem norm_integral_expUpperSymbol_le (P : ProjValMeasure ℝ H) {M t : ℝ} (ht : 0 ≤ t) :
    ‖P.integral (expUpperSymbol M t)‖ ≤ Real.exp (M * t) :=
  P.norm_integral_le (Real.exp_nonneg _) (norm_expUpperSymbol_apply_le ht)

end PVMIntegral

end TauCeti.ProjValMeasure

/-! ### Spectral support, semibounded semigroup, and sectorial resolvent bounds -/

namespace LinearPMap

open TauCeti (BoundedBorelFunction ProjValMeasure)
open TauCeti.ProjValMeasure (resolventSymbol expUpperSymbol)
open TauCeti.Semigroups (StronglyContinuousSemigroup)

section ResolventEq

/-- Two partial linear maps sharing a resolvent point with equal resolvent operators are equal. -/
theorem eq_of_resolvent_eq {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X]
    [Module 𝕜 X] {A B : X →ₗ.[𝕜] X} {z : 𝕜} (hA : z ∈ A.resolventSet)
    (hB : z ∈ B.resolventSet) (hR : A.resolvent z = B.resolvent z) : A = B := by
  have hdom : A.domain = B.domain := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hxR : A.resolvent z (z • x - A ⟨x, hx⟩) = x := resolvent_smul_sub_apply hA ⟨x, hx⟩
      rw [← hxR, hR]; exact resolvent_mem_domain hB _
    · have hxR : B.resolvent z (z • x - B ⟨x, hx⟩) = x := resolvent_smul_sub_apply hB ⟨x, hx⟩
      rw [← hxR, ← hR]; exact resolvent_mem_domain hA _
  refine LinearPMap.ext hdom fun x hxA hxB ↦ ?_
  set y : X := z • x - A ⟨x, hxA⟩
  have hRy : B.resolvent z y = x := hR ▸ resolvent_smul_sub_apply hA ⟨x, hxA⟩
  have hsub : (⟨B.resolvent z y, resolvent_mem_domain hB y⟩ : B.domain) = ⟨x, hxB⟩ :=
    Subtype.ext hRy
  have hBs := smul_sub_apply_resolvent hB y
  rw [hsub, hRy] at hBs
  calc A ⟨x, hxA⟩ = z • x - y := (sub_sub_cancel (z • x) (A ⟨x, hxA⟩)).symm
    _ = z • x - (z • x - B ⟨x, hxB⟩) := by rw [← hBs]
    _ = B ⟨x, hxB⟩ := sub_sub_cancel (z • x) (B ⟨x, hxB⟩)

/-- Every complex scalar `z` with `M < z.re` lies in `A.resolventSet` when `A.spectrum` is bounded
above in real part by `M`. -/
theorem mem_resolventSet_of_re_gt {X : Type*} [AddCommGroup X] [TopologicalSpace X] [Module ℂ X]
    {A : X →ₗ.[ℂ] X} {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) {z : ℂ} (hz : M < z.re) :
    z ∈ A.resolventSet := by
  by_contra hnot; exact hz.not_ge (hM z ((A.mem_spectrum_iff z).2 hnot))

end ResolventEq

section SemiboundedSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Spectral support upper bound**: if every spectral point of a self-adjoint operator `A` has
real part at most `M`, then the spectral projection of `(M, ∞)` vanishes. -/
theorem realSpectralPVM_proj_Ioi_eq_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {M : ℝ}
    (hM : ∀ z ∈ A.spectrum, z.re ≤ M) :
    (A.realSpectralPVM hA).proj (Set.Ioi M) measurableSet_Ioi = 0 :=
  A.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA measurableSet_Ioi <|
    Set.disjoint_left.2 fun x hx hspec ↦ (Set.mem_Ioi.1 hx).not_ge (by simpa using hM (x : ℂ) hspec)

/-- Almost-everywhere spectral upper bound: `x ≤ M` holds in `(A.realSpectralPVM hA).ae`. -/
theorem eventually_le_realSpectralPVM_ae {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {M : ℝ}
    (hM : ∀ z ∈ A.spectrum, z.re ≤ M) : ∀ᶠ x in (A.realSpectralPVM hA).ae, x ≤ M := by
  have hc := ((A.realSpectralPVM hA).proj_eq_zero_iff_compl_mem_ae (Set.Ioi M)
    measurableSet_Ioi).1 (A.realSpectralPVM_proj_Ioi_eq_zero hA hM)
  rw [Set.compl_Ioi] at hc
  exact Filter.mem_of_superset hc fun _ hx ↦ Set.mem_Iic.1 hx

/-- Integrating `expUpperSymbol M t` against `A.realSpectralPVM hA` is self-adjoint on `H`. -/
theorem isSelfAdjoint_integral_realSpectralPVM_expUpperSymbol {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (M t : ℝ) :
    IsSelfAdjoint ((A.realSpectralPVM hA).integral (expUpperSymbol M t)) :=
  ProjValMeasure.isSelfAdjoint_integral_expUpperSymbol (A.realSpectralPVM hA) M t

/-- Operator-norm bound `‖∫ expUpperSymbol M t dP_A‖ ≤ exp (M * t)` for `0 ≤ t`. -/
theorem norm_integral_realSpectralPVM_expUpperSymbol_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {M t : ℝ} (ht : 0 ≤ t) :
    ‖(A.realSpectralPVM hA).integral (expUpperSymbol M t)‖ ≤ Real.exp (M * t) :=
  ProjValMeasure.norm_integral_expUpperSymbol_le (A.realSpectralPVM hA) ht

/-- Independence of `∫ expUpperSymbol M t dP_A` from the chosen upper bound `M` on `A.spectrum`. -/
theorem integral_realSpectralPVM_expUpperSymbol_congr {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {M₁ M₂ : ℝ} (hM₁ : ∀ z ∈ A.spectrum, z.re ≤ M₁) (hM₂ : ∀ z ∈ A.spectrum, z.re ≤ M₂) (t : ℝ) :
    (A.realSpectralPVM hA).integral (expUpperSymbol M₁ t) =
      (A.realSpectralPVM hA).integral (expUpperSymbol M₂ t) := by
  rcases lt_or_ge t 0 with ht | ht
  · simp [ProjValMeasure.expUpperSymbol_of_neg ht]
  · refine (A.realSpectralPVM hA).integral_congr_ae ?_
    filter_upwards [A.eventually_le_realSpectralPVM_ae hA hM₁,
      A.eventually_le_realSpectralPVM_ae hA hM₂] with x hx₁ hx₂
    rw [ProjValMeasure.expUpperSymbol_apply_of_le ht hx₁,
      ProjValMeasure.expUpperSymbol_apply_of_le ht hx₂]

/-- **Canonical `C₀`-semigroup of an upper-semibounded self-adjoint operator**: for self-adjoint
`A : H →ₗ.[ℂ] H` with `∀ z ∈ A.spectrum, z.re ≤ M`, the Borel functional calculus operators
`t ↦ ∫ exp (min λ M * t) dP_A(λ)` form a strongly continuous semigroup on `H`. -/
def _root_.IsSelfAdjoint.semiboundedSemigroup {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {M : ℝ}
    (hM : ∀ z ∈ A.spectrum, z.re ≤ M) : StronglyContinuousSemigroup H where
  toFun t := ((A.realSpectralPVM hA).integral (expUpperSymbol M (t : ℝ))).restrictScalars ℝ
  map_zero' := by ext ξ; simp [ProjValMeasure.expUpperSymbol_zero]
  map_add' s t := by
    ext ξ
    change (A.realSpectralPVM hA).integral (expUpperSymbol M ((s : ℝ) + (t : ℝ))) ξ =
      (A.realSpectralPVM hA).integral (expUpperSymbol M (s : ℝ))
        ((A.realSpectralPVM hA).integral (expUpperSymbol M (t : ℝ)) ξ)
    rw [ProjValMeasure.expUpperSymbol_add s.coe_nonneg t.coe_nonneg, map_mul, mul_apply_eq_comp]
  continuousAt_zero' ξ := by
    have hlim : Tendsto (fun t : ℝ≥0 ↦
        (A.realSpectralPVM hA).integral (expUpperSymbol M (t : ℝ)) ξ)
        (𝓝 0) (𝓝 ((A.realSpectralPVM hA).integral 1 ξ)) := by
      refine (A.realSpectralPVM hA).tendsto_integral_apply_filter_of_dominated_convergence
        (M := Real.exp |M|) ?_ ?_ ξ
      · filter_upwards [eventually_lt_nhds (zero_lt_one : (0 : ℝ≥0) < 1)] with t ht
        filter_upwards [A.eventually_le_realSpectralPVM_ae hA hM] with x hx
        rw [ProjValMeasure.expUpperSymbol_apply_of_le t.coe_nonneg hx, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        have ht1 : (t : ℝ) ≤ 1 := (NNReal.coe_lt_coe.2 ht).le
        exact Real.exp_le_exp.2 <|
          (mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) t.coe_nonneg).trans
            (by simpa using mul_le_mul_of_nonneg_left ht1 (abs_nonneg M))
      · filter_upwards [A.eventually_le_realSpectralPVM_ae hA hM] with x hx
        have hcont : Continuous fun t : ℝ≥0 ↦ ((Real.exp (x * (t : ℝ)) : ℝ) : ℂ) := by fun_prop
        refine (by simpa using hcont.tendsto 0 :
          Tendsto (fun t : ℝ≥0 ↦ ((Real.exp (x * (t : ℝ)) : ℝ) : ℂ)) (𝓝 0)
            (𝓝 ((1 : BoundedBorelFunction ℝ) x))).congr fun t ↦
              (ProjValMeasure.expUpperSymbol_apply_of_le t.coe_nonneg hx).symm
    simpa [ContinuousAt, ProjValMeasure.expUpperSymbol_zero] using hlim

theorem _root_.IsSelfAdjoint.semiboundedSemigroup_def {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) (t : ℝ≥0) :
    hA.semiboundedSemigroup hM t =
      ((A.realSpectralPVM hA).integral (expUpperSymbol M (t : ℝ))).restrictScalars ℝ := (rfl)

@[simp, grind =] theorem _root_.IsSelfAdjoint.semiboundedSemigroup_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) (t : ℝ≥0) (ξ : H) :
    hA.semiboundedSemigroup hM t ξ =
      (A.realSpectralPVM hA).integral (expUpperSymbol M (t : ℝ)) ξ := (rfl)

/-- `hA.semiboundedSemigroup hM` acts by complex-linear operators at all times. -/
theorem _root_.IsSelfAdjoint.isComplexLinear_semiboundedSemigroup {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) :
    (hA.semiboundedSemigroup hM).IsComplexLinear :=
  (hA.semiboundedSemigroup hM).isComplexLinear_iff.2 fun t z ξ ↦ by
    rw [hA.semiboundedSemigroup_apply, hA.semiboundedSemigroup_apply, _root_.map_smul]

/-- For `0 ≤ t`, `(hA.semiboundedSemigroup hM).realOperator t` is the real-scalar restriction of
`(A.realSpectralPVM hA).integral (expUpperSymbol M t)`. -/
theorem _root_.IsSelfAdjoint.semiboundedSemigroup_realOperator_of_nonneg {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (hA.semiboundedSemigroup hM).realOperator t =
      ((A.realSpectralPVM hA).integral (expUpperSymbol M t)).restrictScalars ℝ := by
  rw [StronglyContinuousSemigroup.realOperator_def, hA.semiboundedSemigroup_def,
    Real.coe_toNNReal t ht]

/-- Pointwise evaluation of `(hA.semiboundedSemigroup hM).realOperator t` for `0 ≤ t`. -/
theorem _root_.IsSelfAdjoint.semiboundedSemigroup_realOperator_apply_of_nonneg {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) {t : ℝ} (ht : 0 ≤ t) (ξ : H) :
    (hA.semiboundedSemigroup hM).realOperator t ξ =
      (A.realSpectralPVM hA).integral (expUpperSymbol M t) ξ := by
  rw [hA.semiboundedSemigroup_realOperator_of_nonneg hM ht,
    ContinuousLinearMap.coe_restrictScalars']

/-- `hA.semiboundedSemigroup hM` satisfies the sharp exponential growth bound `(M, 1)`. -/
theorem _root_.IsSelfAdjoint.hasGrowthBound_semiboundedSemigroup {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) :
    (hA.semiboundedSemigroup hM).HasGrowthBound M 1 :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ by
    rw [one_mul, hA.semiboundedSemigroup_realOperator_of_nonneg hM ht,
      ContinuousLinearMap.norm_restrictScalars]
    exact A.norm_integral_realSpectralPVM_expUpperSymbol_le hA ht

private lemma inner_laplace_semiboundedSemigroup_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) {z : ℂ} (hz_re : M < z.re) (hz_im : z.im ≠ 0)
    (ξ : H) :
    ⟪ξ, ((hA.semiboundedSemigroup hM).complexGenerator
        (hA.isComplexLinear_semiboundedSemigroup hM)).resolvent z ξ⟫_ℂ =
      ⟪ξ, (A.realSpectralPVM hA).integral (resolventSymbol z hz_im) ξ⟫_ℂ := by
  set P := A.realSpectralPVM hA; set S := hA.semiboundedSemigroup hM
  have hS := hA.isComplexLinear_semiboundedSemigroup hM
  have hb := hA.hasGrowthBound_semiboundedSemigroup hM
  rw [S.resolvent_complexGenerator_apply hS hb hz_re ξ]
  let L : H →L[ℝ] ℂ := (innerSL ℂ ξ).restrictScalars ℝ
  have hint_vec : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator t ξ)
      (Set.Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator t ξ)
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal).neg).smul
          (S.continuous_realOperator_apply ξ)).aestronglyMeasurable
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 (sub_pos.2 hz_re)) 0).const_mul ‖ξ‖).mono'
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.1 ht).le
    rw [norm_smul, Complex.norm_exp, show (-(z * (t : ℂ))).re = -(z.re * t) by simp]
    calc Real.exp (-(z.re * t)) * ‖S.realOperator t ξ‖
        ≤ Real.exp (-(z.re * t)) * ((1 * Real.exp (M * t)) * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (((S.realOperator t).le_opNorm ξ).trans
            (mul_le_mul_of_nonneg_right (hb.bound t ht0) (norm_nonneg ξ))) (Real.exp_nonneg _)
      _ = ‖ξ‖ * (Real.exp (-(z.re * t)) * Real.exp (M * t)) := by ring
      _ = ‖ξ‖ * Real.exp ((-(z.re - M)) * t) := by rw [← Real.exp_add]; ring_nf
  have hcomm : ⟪ξ, ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.realOperator t ξ⟫_ℂ =
      ∫ t in Set.Ioi (0 : ℝ), ⟪ξ, Complex.exp (-(z * (t : ℂ))) • S.realOperator t ξ⟫_ℂ := by
    simpa [L] using (L.integral_comp_comm hint_vec).symm
  rw [hcomm, show (∫ t in Set.Ioi (0 : ℝ),
      ⟪ξ, Complex.exp (-(z * (t : ℂ))) • S.realOperator t ξ⟫_ℂ) =
    ∫ t in Set.Ioi (0 : ℝ),
      (∫ x : ℝ, Complex.exp (-(z * (t : ℂ))) * expUpperSymbol M t x ∂(P.diag ξ)) from
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [inner_smul_right, hA.semiboundedSemigroup_realOperator_apply_of_nonneg hM
        (Set.mem_Ioi.1 ht).le, ← P.integral_diag_eq_inner_integral, ← integral_const_mul]]
  have hprod : Integrable
      (Function.uncurry fun (t : ℝ) (x : ℝ) ↦ Complex.exp (-(z * (t : ℂ))) * expUpperSymbol M t x)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (P.diag ξ)) := by
    have hcont : Continuous (Function.uncurry fun (t : ℝ) (x : ℝ) ↦
        Complex.exp (-(z * (t : ℂ))) * expUpperSymbol M t x) := by
      simp only [Function.uncurry_def, ProjValMeasure.expUpperSymbol_def]; fun_prop
    have ht_int : Integrable (fun t : ℝ ↦ Real.exp ((-(z.re - M)) * t))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 (sub_pos.2 hz_re)) 0
    have hp_ae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (P.diag ξ)),
        0 < p.1 := by
      rw [ae_iff, show {p : ℝ × ℝ | ¬ 0 < p.1} = (Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ by ext; simp,
        Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self,
        measure_empty, zero_mul]
    refine (ht_int.mul_prod (integrable_const (1 : ℝ))).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [hp_ae] with ⟨t, x⟩ ht
    dsimp only [Function.uncurry] at ht ⊢
    rw [norm_mul, Complex.norm_exp, show (-(z * (t : ℂ))).re = -(z.re * t) by simp]
    exact (mul_le_mul_of_nonneg_left (ProjValMeasure.norm_expUpperSymbol_apply_le ht.le x)
      (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; ring_nf)
  rw [integral_integral_swap hprod, ← P.integral_diag_eq_inner_integral]
  refine integral_congr_ae ?_
  filter_upwards [P.ae_diag_of_ae ξ (A.eventually_le_realSpectralPVM_ae hA hM)] with x hx
  have hinner_eq : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) * expUpperSymbol M t x =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp ((-(z - (x : ℂ))) * (t : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [ProjValMeasure.expUpperSymbol_apply_of_le (Set.mem_Ioi.1 ht).le hx,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
  have hre_neg : (-(z - (x : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re]; linarith
  rw [hinner_eq, integral_exp_mul_complex_Ioi hre_neg 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, neg_div_neg_eq, one_div, ProjValMeasure.resolventSymbol_apply]

/-- **Exact generator theorem**: the complex generator of `hA.semiboundedSemigroup hM` is `A`. -/
theorem _root_.IsSelfAdjoint.complexGenerator_semiboundedSemigroup {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) :
    (hA.semiboundedSemigroup hM).complexGenerator
      (hA.isComplexLinear_semiboundedSemigroup hM) = A := by
  set S := hA.semiboundedSemigroup hM
  have hS := hA.isComplexLinear_semiboundedSemigroup hM
  have hb := hA.hasGrowthBound_semiboundedSemigroup hM
  let z : ℂ := ((max M 0 + 1 : ℝ) : ℂ) + Complex.I
  have hz_re : M < z.re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
    linarith [le_max_left M 0]
  have hz_im : z.im ≠ 0 := by simp [z]
  refine eq_of_resolvent_eq (S.mem_resolventSet_complexGenerator hS hb hz_re)
    (hA.mem_resolventSet_of_im_ne_zero hz_im) ?_
  rw [A.resolvent_eq_integral_realSpectralPVM hA hz_im]
  exact ContinuousLinearMap.eq_of_diagonal _ _
    (inner_laplace_semiboundedSemigroup_eq hA hM hz_re hz_im)

/-- The real infinitesimal generator of `hA.semiboundedSemigroup hM` is `A.restrictScalars ℝ`. -/
theorem _root_.IsSelfAdjoint.generator_semiboundedSemigroup {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) :
    (hA.semiboundedSemigroup hM).generator = A.restrictScalars ℝ := by
  rw [← (hA.semiboundedSemigroup hM).complexGenerator_restrictScalars
    (hA.isComplexLinear_semiboundedSemigroup hM), hA.complexGenerator_semiboundedSemigroup hM]

/-- **Semigroup uniqueness**: any complex-linear `C₀`-semigroup `S` on `H` with complex generator
`A` equals `hA.semiboundedSemigroup hM`. -/
theorem _root_.IsSelfAdjoint.eq_semiboundedSemigroup_of_complexGenerator_eq {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M)
    {S : StronglyContinuousSemigroup H} (hS : S.IsComplexLinear)
    (hgen : S.complexGenerator hS = A) : S = hA.semiboundedSemigroup hM := by
  refine StronglyContinuousSemigroup.eq_of_generator_eq ?_
  rw [← S.complexGenerator_restrictScalars hS, hgen, hA.generator_semiboundedSemigroup hM]

/-- Pointwise spectral representation of any complex-linear `C₀`-semigroup with complex generator
`A`: for all `t ≥ 0` and `ξ : H`,
`S.realOperator t ξ = (A.realSpectralPVM hA).integral (expUpperSymbol M t) ξ`. -/
theorem _root_.IsSelfAdjoint.realOperator_apply_of_complexGenerator_eq {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M)
    {S : StronglyContinuousSemigroup H} (hS : S.IsComplexLinear)
    (hgen : S.complexGenerator hS = A) {t : ℝ} (ht : 0 ≤ t) (ξ : H) :
    S.realOperator t ξ = (A.realSpectralPVM hA).integral (expUpperSymbol M t) ξ := by
  rw [hA.eq_semiboundedSemigroup_of_complexGenerator_eq hM hS hgen,
    hA.semiboundedSemigroup_realOperator_apply_of_nonneg hM ht]

/-- If `A` is the complex generator of a complex-linear `C₀`-semigroup on `H`, then `A.spectrum` is
bounded above in real part. -/
theorem spectrum_re_le_of_complexGenerator_eq {A : H →ₗ.[ℂ] H}
    {S : StronglyContinuousSemigroup H} (hS : S.IsComplexLinear)
    (hgen : S.complexGenerator hS = A) : ∃ M : ℝ, ∀ z ∈ A.spectrum, z.re ≤ M := by
  obtain ⟨ω, _, hb⟩ := S.existsGrowthBound
  refine ⟨ω, fun z hz ↦ ?_⟩
  by_contra! hlt
  exact (A.mem_spectrum_iff z).1 hz (hgen ▸ S.mem_resolventSet_complexGenerator hS hb hlt)

/-- A self-adjoint operator `A` on `H` generates a complex-linear `C₀`-semigroup if and only if its
spectrum is bounded from above. -/
theorem _root_.IsSelfAdjoint.exists_complexGenerator_eq_iff {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    (∃ (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear), S.complexGenerator hS = A) ↔
      ∃ M : ℝ, ∀ z ∈ A.spectrum, z.re ≤ M :=
  ⟨fun ⟨_, hS, hgen⟩ ↦ spectrum_re_le_of_complexGenerator_eq hS hgen,
    fun ⟨_, hM⟩ ↦ ⟨hA.semiboundedSemigroup hM, hA.isComplexLinear_semiboundedSemigroup hM,
      hA.complexGenerator_semiboundedSemigroup hM⟩⟩

end SemiboundedSemigroup

/-! ### Exterior sectorial resolvent decay estimate -/

section SectorialResolvent

private lemma neg_I_im_ne_zero : (-Complex.I).im ≠ 0 := by simp

private lemma neg_I_sub_ofReal_ne_zero (x : ℝ) : -Complex.I - (x : ℂ) ≠ 0 :=
  fun h ↦ by simpa using congrArg Complex.im h

private def truncResolventSymbol (M : ℝ) (z : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ≤ M, δ ≤ ‖z - (x : ℂ)‖) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun x : ℝ ↦ (z - ((min x M : ℝ) : ℂ))⁻¹)
    ((Continuous.inv₀ (by fun_prop : Continuous fun x : ℝ ↦ z - ((min x M : ℝ) : ℂ)) fun x h0 ↦
      (hδ.trans_le (hdist (min x M) (min_le_right x M))).ne' (by rw [h0, norm_zero])).measurable)
    ⟨δ⁻¹, inv_nonneg.2 hδ.le, fun x ↦
      (norm_inv _).trans_le (inv_anti₀ hδ (hdist (min x M) (min_le_right x M)))⟩

private lemma sq_norm_add_ofReal_ge_of_abs_arg_le {w : ℂ} {θ s : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hs : 0 ≤ s) (harg : |Complex.arg w| ≤ θ) :
    (1 + Real.cos θ) * (‖w‖ ^ 2 + s ^ 2) ≤ ‖w + (s : ℂ)‖ ^ 2 := by
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨(half_pos Real.pi_pos).le.trans hθ.1.le, hθ.2.le⟩
  have hcos_neg : Real.cos θ < 0 := by
    have := Real.strictAntiOn_cos ⟨(half_pos Real.pi_pos).le, (half_lt_self Real.pi_pos).le⟩
      hθ_mem hθ.1
    rwa [Real.cos_pi_div_two] at this
  have hcos_ge : Real.cos θ ≤ Real.cos (Complex.arg w) := by
    rw [← Real.cos_abs (Complex.arg w)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, harg.trans hθ.2.le⟩ hθ_mem harg
  have hsq : ‖w + (s : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + s ^ 2 + 2 * ‖w‖ * s * Real.cos (Complex.arg w) := by
    have hnorm_w : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    calc (w.re + s) * (w.re + s) + w.im * w.im
        = (w.re ^ 2 + w.im ^ 2) + s ^ 2 + 2 * s * w.re := by ring
      _ = ‖w‖ ^ 2 + s ^ 2 + 2 * ‖w‖ * s * Real.cos (Complex.arg w) := by
          rw [hnorm_w, ← Complex.norm_mul_cos_arg]; ring
  rw [hsq]
  have hprod : 2 * ‖w‖ * s * Real.cos θ ≤ 2 * ‖w‖ * s * Real.cos (Complex.arg w) :=
    mul_le_mul_of_nonneg_left hcos_ge (by positivity)
  have hamgm : (-Real.cos θ) * (2 * ‖w‖ * s) ≤ (-Real.cos θ) * (‖w‖ ^ 2 + s ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖w‖ - s)]) (by linarith)
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `z : ℂ` is separated by `δ > 0` from `(-∞, M]` and `A` is self-adjoint with spectrum in
`{w | w.re ≤ M}`, then `z ∈ A.resolventSet` and `‖A.resolvent z‖ ≤ δ⁻¹`. -/
theorem mem_resolventSet_and_norm_resolvent_le_of_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {M : ℝ} (hM : ∀ w ∈ A.spectrum, w.re ≤ M) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ≤ M, δ ≤ ‖z - (x : ℂ)‖) : z ∈ A.resolventSet ∧ ‖A.resolvent z‖ ≤ δ⁻¹ := by
  set P := A.realSpectralPVM hA; set r₀ := resolventSymbol (-Complex.I) neg_I_im_ne_zero
  set fz := truncResolventSymbol M z hδ hdist; set Rz : H →L[ℂ] H := P.integral fz
  have hR₀ : A.resolvent (-Complex.I) = P.integral r₀ :=
    A.resolvent_eq_integral_realSpectralPVM hA neg_I_im_ne_zero
  have hae₁ : ⇑(r₀ * (1 + (-Complex.I - z) • fz)) =ᶠ[P.ae] ⇑fz := by
    filter_upwards [A.eventually_le_realSpectralPVM_ae hA hM] with x hx
    simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.add_apply,
      BoundedBorelFunction.one_apply, BoundedBorelFunction.smul_apply, r₀, fz, truncResolventSymbol,
      ProjValMeasure.resolventSymbol_apply, BoundedBorelFunction.ofFunction_apply, min_eq_left hx]
    have hzx : z - (x : ℂ) ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hdist x hx))
    field_simp [neg_I_sub_ofReal_ne_zero x, hzx]; ring
  have hae₂ : ⇑(fz * (1 - (-Complex.I - z) • r₀)) =ᶠ[P.ae] ⇑r₀ := by
    filter_upwards [A.eventually_le_realSpectralPVM_ae hA hM] with x hx
    simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
      BoundedBorelFunction.one_apply, BoundedBorelFunction.smul_apply, r₀, fz, truncResolventSymbol,
      ProjValMeasure.resolventSymbol_apply, BoundedBorelFunction.ofFunction_apply, min_eq_left hx]
    have hzx : z - (x : ℂ) ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hdist x hx))
    field_simp [neg_I_sub_ofReal_ne_zero x, hzx]; ring
  have hmul₁ : A.resolvent (-Complex.I) * (1 + (-Complex.I - z) • Rz) = Rz := by
    rw [hR₀, ← _root_.map_smul, ← map_one P.integral, ← _root_.map_add, ← map_mul]
    exact P.integral_congr_ae hae₁
  have hmul₂ : Rz * (1 - (-Complex.I - z) • A.resolvent (-Complex.I)) =
      A.resolvent (-Complex.I) := by
    rw [hR₀, ← _root_.map_smul, ← map_one P.integral, ← _root_.map_sub, ← map_mul]
    exact P.integral_congr_ae hae₂
  have hRy (y : H) : Rz y = A.resolvent (-Complex.I) (y + (-Complex.I - z) • Rz y) := by
    simpa only [mul_apply_eq_comp, _root_.add_apply, _root_.smul_apply, one_apply_eq_self] using
      congrArg (fun T : H →L[ℂ] H ↦ T y) hmul₁.symm
  have hmem (y : H) : Rz y ∈ A.domain := hRy y ▸ resolvent_mem_domain hA.neg_I_mem_resolventSet _
  have hisRes : IsResolventAt A z Rz := by
    refine ⟨hmem, fun y ↦ ?_, fun u ↦ ?_⟩
    · have hs := smul_sub_apply_resolvent hA.neg_I_mem_resolventSet
        (y + (-Complex.I - z) • Rz y)
      have hsub : (⟨A.resolvent (-Complex.I) (y + (-Complex.I - z) • Rz y),
          resolvent_mem_domain hA.neg_I_mem_resolventSet _⟩ : A.domain) = ⟨Rz y, hmem y⟩ :=
        Subtype.ext (hRy y).symm
      rw [hsub, (hRy y).symm, sub_smul] at hs; linear_combination (norm := module) hs
    · set v : H := (-Complex.I) • (u : H) - A u
      have hv : A.resolvent (-Complex.I) v = (u : H) :=
        resolvent_smul_sub_apply hA.neg_I_mem_resolventSet u
      rw [show z • (u : H) - A u = v - (-Complex.I - z) • A.resolvent (-Complex.I) v by
        rw [hv, sub_smul]; simp only [v]; abel]
      simpa only [mul_apply_eq_comp, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, hv]
        using congrArg (fun T : H →L[ℂ] H ↦ T v) hmul₂
  refine ⟨hisRes.mem_resolventSet, ?_⟩
  rw [resolvent_eq_of_isResolventAt hisRes]
  refine P.norm_integral_le (inv_nonneg.2 hδ.le) fun x ↦ ?_
  simp only [fz, truncResolventSymbol, BoundedBorelFunction.ofFunction_apply, norm_inv]
  exact inv_anti₀ hδ (hdist (min x M) (min_le_right x M))

/-- **Exterior sectorial resolvent decay estimate**: for a self-adjoint operator `A` whose spectrum
satisfies `z.re ≤ M`, and any `a > M`, `θ ∈ (π / 2, π)`, and `r > 0`, there exists `C > 0` such
that every `z : ℂ` with `r ≤ ‖z‖` and `|arg (z - a)| ≤ θ` lies in `A.resolventSet` and satisfies
`‖A.resolvent z‖ ≤ C / ‖z‖`. -/
theorem exists_norm_resolvent_le_div_norm_outside_sector {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ∀ z ∈ A.spectrum, z.re ≤ M) {a : ℝ} (ha : M < a)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ z : ℂ, r ≤ ‖z‖ → |Complex.arg (z - (a : ℂ))| ≤ θ →
      z ∈ A.resolventSet ∧ ‖A.resolvent z‖ ≤ C / ‖z‖ := by
  have haM : 0 < a - M := sub_pos.2 ha
  have h1cos : 0 < 1 + Real.cos θ := by
    have hlt := Real.strictAntiOn_cos ⟨(half_pos Real.pi_pos).le.trans hθ.1.le, hθ.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    rw [Real.cos_pi] at hlt; linarith
  let K : ℝ := 1 + |a| / (a - M)
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (div_nonneg (abs_nonneg a) haM.le)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let C : ℝ := Real.sqrt (2 * K ^ 2 / (1 + Real.cos θ))
  refine ⟨C, Real.sqrt_pos.2 (div_pos (by positivity) h1cos), fun z hrz harg ↦ ?_⟩
  let δ : ℝ := Real.sqrt ((1 + Real.cos θ) * (‖z - (a : ℂ)‖ ^ 2 + (a - M) ^ 2))
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 (mul_pos h1cos (by positivity))
  have hdist : ∀ x ≤ M, δ ≤ ‖z - (x : ℂ)‖ := fun x hx ↦ by
    have hs : a - M ≤ a - x := by linarith
    have hsplit : z - (x : ℂ) = (z - (a : ℂ)) + ((a - x : ℝ) : ℂ) := by push_cast; ring
    rw [hsplit, ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc (1 + Real.cos θ) * (‖z - (a : ℂ)‖ ^ 2 + (a - M) ^ 2)
        ≤ (1 + Real.cos θ) * (‖z - (a : ℂ)‖ ^ 2 + (a - x) ^ 2) := by gcongr
      _ ≤ ‖(z - (a : ℂ)) + ((a - x : ℝ) : ℂ)‖ ^ 2 :=
          sq_norm_add_ofReal_ge_of_abs_arg_le hθ (haM.le.trans hs) harg
  obtain ⟨hz_res, hnorm_le⟩ := A.mem_resolventSet_and_norm_resolvent_le_of_le hA hM hδ_pos hdist
  refine ⟨hz_res, hnorm_le.trans ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hr hrz
  have hKa : |a| ≤ K * (a - M) := by
    have : K * (a - M) = (a - M) + |a| := by
      simp only [K, add_mul, one_mul, div_mul_cancel₀ _ haM.ne']
    linarith
  have hz_le_K : ‖z‖ ≤ K * (‖z - (a : ℂ)‖ + (a - M)) := by
    calc ‖z‖ = ‖(z - (a : ℂ)) + (a : ℂ)‖ := by ring_nf
      _ ≤ 1 * ‖z - (a : ℂ)‖ + |a| := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le (z - (a : ℂ)) (a : ℂ)
      _ ≤ K * ‖z - (a : ℂ)‖ + K * (a - M) :=
          add_le_add (mul_le_mul_of_nonneg_right hK1 (norm_nonneg _)) hKa
      _ = K * (‖z - (a : ℂ)‖ + (a - M)) := by ring
  have hz_sq : ‖z‖ ^ 2 ≤ (C * δ) ^ 2 := by
    have hCδ : (C * δ) ^ 2 = 2 * K ^ 2 * (‖z - (a : ℂ)‖ ^ 2 + (a - M) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by positivity) h1cos.le),
        Real.sq_sqrt (mul_nonneg h1cos.le (by positivity))]
      field_simp [h1cos.ne']
    rw [hCδ]
    calc ‖z‖ ^ 2 ≤ (K * (‖z - (a : ℂ)‖ + (a - M))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg z) hz_le_K 2
      _ ≤ K ^ 2 * (2 * (‖z - (a : ℂ)‖ ^ 2 + (a - M) ^ 2)) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (‖z - (a : ℂ)‖ - (a - M))]) (sq_nonneg K)
      _ = 2 * K ^ 2 * (‖z - (a : ℂ)‖ ^ 2 + (a - M) ^ 2) := by ring
  have hz_le_Cδ : ‖z‖ ≤ C * δ := (sq_le_sq₀ (norm_nonneg z) (by positivity)).1 hz_sq
  rw [← one_div]; exact (div_le_div_iff₀ hδ_pos hz_pos).2 (by linarith)

end SectorialResolvent

/-! ### Nontrivial positive witness on `ℂ` and sharpness counterexample on `ℓ²(ℕ)` -/

section Witnesses

/-- Bounded real scalar multiplication on `ℂ` viewed as an everywhere-defined `LinearPMap`. -/
def complexScalarPMap (μ : ℝ) : ℂ →ₗ.[ℂ] ℂ :=
  (((μ : ℂ) • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤

theorem complexScalarPMap_def (μ : ℝ) :
    complexScalarPMap μ =
      (((μ : ℂ) • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ := (rfl)

@[simp, grind =] theorem complexScalarPMap_domain (μ : ℝ) : (complexScalarPMap μ).domain = ⊤ :=
  (rfl)

@[simp, grind =] theorem complexScalarPMap_apply (μ : ℝ) (x : (complexScalarPMap μ).domain) :
    complexScalarPMap μ x = (μ : ℂ) * (x : ℂ) := by
  change (((μ : ℂ) • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) (x : ℂ)) = _
  rw [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

/-- `complexScalarPMap μ` is self-adjoint on the Hilbert space `ℂ`. -/
theorem isSelfAdjoint_complexScalarPMap (μ : ℝ) : IsSelfAdjoint (complexScalarPMap μ) := by
  refine isSelfAdjoint_toPMap_top ?_
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [RCLike.inner_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal]; ring

/-- Every point in `(complexScalarPMap μ).spectrum` has real part at most `μ`. -/
theorem spectrum_complexScalarPMap_re_le (μ : ℝ) :
    ∀ z ∈ (complexScalarPMap μ).spectrum, z.re ≤ μ := by
  intro z hz; rw [complexScalarPMap_def, ContinuousLinearMap.spectrum_toPMap_top] at hz
  by_contra! hgt
  have hne : z - (μ : ℂ) ≠ 0 := fun h ↦
    hgt.ne' (sub_eq_zero.1 (by simpa using congrArg Complex.re h))
  refine hz (isUnit_iff_exists.2 ⟨(z - (μ : ℂ))⁻¹ • ContinuousLinearMap.id ℂ ℂ, ?_, ?_⟩) <;>
    refine ContinuousLinearMap.ext fun w ↦ ?_ <;>
    simp only [mul_apply_eq_comp, _root_.sub_apply, ContinuousLinearMap.algebraMap_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_apply_eq_self]
  · rw [← sub_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **Positive witness on `ℂ`**: for every `μ : ℝ`, `complexScalarPMap μ` generates its canonical
semibounded `C₀`-semigroup acting as `w ↦ exp (μ * t) * w` for `0 ≤ t`, and obeys the exterior
sectorial `C / ‖z‖` resolvent decay bound. -/
theorem semiboundedSemigroup_complexScalarPMap_witness (μ : ℝ) :
    let hA := isSelfAdjoint_complexScalarPMap μ
    let hM := spectrum_complexScalarPMap_re_le μ
    ((hA.semiboundedSemigroup hM).complexGenerator
        (hA.isComplexLinear_semiboundedSemigroup hM) = complexScalarPMap μ) ∧
      (∀ t ≥ 0, ∀ w : ℂ,
        (hA.semiboundedSemigroup hM).realOperator t w = ((Real.exp (μ * t) : ℝ) : ℂ) * w) ∧
      ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |Complex.arg (z - ((μ + 1 : ℝ) : ℂ))| ≤ 3 * Real.pi / 4 →
        z ∈ (complexScalarPMap μ).resolventSet ∧
          ‖(complexScalarPMap μ).resolvent z‖ ≤ C / ‖z‖ := by
  intro hA hM
  let E : StronglyContinuousSemigroup ℂ :=
    { toFun := fun t ↦ (((Real.exp (μ * (t : ℝ)) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
      map_zero' := ContinuousLinearMap.ext fun _ ↦ by simp
      map_add' := fun s t ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [mul_add, Real.exp_add, mul_assoc]
      continuousAt_zero' := fun w ↦ by
        have hcont : Continuous fun t : ℝ≥0 ↦ ((Real.exp (μ * (t : ℝ)) : ℝ) : ℂ) * w := by fun_prop
        simpa [ContinuousAt] using hcont.tendsto 0 }
  have hE_apply (t : ℝ≥0) (w : ℂ) : E t w = ((Real.exp (μ * (t : ℝ)) : ℝ) : ℂ) * w := by
    change (((Real.exp (μ * (t : ℝ)) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) w = _
    rw [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hE_lin : E.IsComplexLinear := E.isComplexLinear_iff.2 fun t z w ↦ by
    rw [hE_apply, hE_apply, smul_eq_mul, smul_eq_mul]; ring
  have hE_gen : E.complexGenerator hE_lin = complexScalarPMap μ := by
    have hstep (w : ℂ) : Tendsto (fun t : ℝ ↦ (1 / t) • (E.realOperator t w - w)) (𝓝[>] 0)
        (𝓝 ((μ : ℂ) * w)) := by
      have hd : HasDerivAt (fun t : ℝ ↦ ((Real.exp (μ * t) : ℝ) : ℂ) * w) ((μ : ℂ) * w) 0 := by
        have hc : HasDerivAt (fun t : ℝ ↦ Complex.exp ((μ : ℂ) * (t : ℂ)) * w)
            ((μ : ℂ) * w) 0 := by
          simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
            (μ : ℂ)).cexp).mul_const w
        exact hc.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          dsimp only; rw [← Complex.ofReal_mul, Complex.ofReal_exp])
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
      refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono 0 hsub)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_module, sub_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
        one_div, StronglyContinuousSemigroup.realOperator_def, hE_apply, Real.coe_toNNReal t ht.le]
    have hdom : E.domain = ⊤ := Submodule.eq_top_iff'.2 fun w ↦
      (E.mem_domain_iff_tendsto w).2 ⟨(μ : ℂ) * w, hstep w⟩
    refine LinearPMap.ext (by ext w; simp [hdom]) fun x hxE hxC ↦ ?_
    have hxR : x ∈ E.domain := by
      rwa [← E.mem_complexDomain_iff hE_lin, ← E.complexGenerator_domain hE_lin]
    rw [E.complexGenerator_apply hE_lin ⟨x, hxE⟩, E.generator_eq_of_tendsto hxR (hstep x),
      complexScalarPMap_apply μ ⟨x, hxC⟩]
  have hSE : hA.semiboundedSemigroup hM = E :=
    (hA.eq_semiboundedSemigroup_of_complexGenerator_eq hM hE_lin hE_gen).symm
  refine ⟨hA.complexGenerator_semiboundedSemigroup hM, fun t ht w ↦ ?_, ?_⟩
  · rw [hSE, StronglyContinuousSemigroup.realOperator_def, hE_apply, Real.coe_toNNReal t ht]
  · refine exists_norm_resolvent_le_div_norm_outside_sector hA hM (by linarith) ⟨?_, ?_⟩
      zero_lt_one <;> linarith [Real.pi_pos]

/-- Maximal domain of the unbounded nonnegative diagonal operator `n ↦ n * x n` on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
def natDiagDomain : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {x | Memℓp (fun n : ℕ ↦ (n : ℂ) * x n) 2}
  zero_mem' := by simpa using zero_mem_ℓp' (E := fun _ : ℕ ↦ ℂ) (p := 2)
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    convert hx.add hy using 1; funext n; simp [mul_add]
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    convert hx.const_smul c using 1; funext n; simp [mul_left_comm]

theorem natDiagDomain_def :
    (natDiagDomain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) =
      {x | Memℓp (fun n : ℕ ↦ (n : ℂ) * x n) 2} := (rfl)

@[simp, grind =] theorem mem_natDiagDomain_iff (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    x ∈ natDiagDomain ↔ Memℓp (fun n : ℕ ↦ (n : ℂ) * x n) 2 := Iff.rfl

/-- Unbounded positive diagonal partial linear map `(x n) ↦ (n * x n)` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def natDiagPMap : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain := natDiagDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun n ↦ (n : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n, x.2⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ mul_add (n : ℂ)
        ((x : lp (fun _ : ℕ ↦ ℂ) 2) n) ((y : lp (fun _ : ℕ ↦ ℂ) 2) n))
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ mul_left_comm (n : ℂ) c
        ((x : lp (fun _ : ℕ ↦ ℂ) 2) n)) }

theorem natDiagPMap_def : natDiagPMap.domain = natDiagDomain := (rfl)

@[simp, grind =] theorem natDiagPMap_domain : natDiagPMap.domain = natDiagDomain := (rfl)

@[simp, grind =] theorem natDiagPMap_apply_apply (x : natDiagPMap.domain) (n : ℕ) :
    natDiagPMap x n = (n : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n := (rfl)

private lemma exists_natDiagPMap_shift (s : ℝ) (hs : s ≠ 0) (φ : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∃ ψ : natDiagPMap.domain,
      natDiagPMap ψ + ((s : ℂ) * Complex.I) • (ψ : lp (fun _ : ℕ ↦ ℂ) 2) = φ := by
  have hden_ge (n : ℕ) : |s| ≤ ‖(n : ℂ) + (s : ℂ) * Complex.I‖ := by
    simpa [show ((n : ℂ) + (s : ℂ) * Complex.I).im = s by simp] using
      Complex.abs_im_le_norm ((n : ℂ) + (s : ℂ) * Complex.I)
  have hmem_u : Memℓp (fun n : ℕ ↦ ((n : ℂ) + (s : ℂ) * Complex.I)⁻¹ * φ n) 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hpos]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((lp.memℓp φ).summable hpos).mul_left (|s|⁻¹ ^ (2 : ℝ≥0∞).toReal))
    rw [← Real.mul_rpow (inv_nonneg.2 (abs_nonneg s)) (norm_nonneg (φ n))]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hpos.le
    rw [norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.2 hs) (hden_ge n)) (norm_nonneg _)
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨_, hmem_u⟩
  have hu_dom : u ∈ natDiagPMap.domain := by
    rw [natDiagPMap_domain, mem_natDiagDomain_iff]
    convert (lp.memℓp φ).sub ((lp.memℓp u).const_smul ((s : ℂ) * Complex.I)) using 1; funext n
    have hne : (n : ℂ) + (s : ℂ) * Complex.I ≠ 0 :=
      norm_pos_iff.1 ((abs_pos.2 hs).trans_le (hden_ge n))
    change (n : ℂ) * (((n : ℂ) + (s : ℂ) * Complex.I)⁻¹ * φ n) =
      φ n - ((s : ℂ) * Complex.I) * (((n : ℂ) + (s : ℂ) * Complex.I)⁻¹ * φ n)
    field_simp [hne]; ring
  refine ⟨⟨u, hu_dom⟩, lp.ext (funext fun n ↦ ?_)⟩
  have hne : (n : ℂ) + (s : ℂ) * Complex.I ≠ 0 :=
    norm_pos_iff.1 ((abs_pos.2 hs).trans_le (hden_ge n))
  simp only [lp.coeFn_add, Pi.add_apply, natDiagPMap_apply_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, u]; field_simp [hne]

/-- `natDiagPMap` is self-adjoint on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isSelfAdjoint_natDiagPMap : IsSelfAdjoint natDiagPMap := by
  have hsym : natDiagPMap.IsFormalAdjoint natDiagPMap := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
    rw [natDiagPMap_apply_apply, natDiagPMap_apply_apply, RCLike.inner_apply, RCLike.inner_apply,
      map_mul, Complex.conj_natCast]; ring
  refine isSelfAdjoint_of_surjective_addSub natDiagPMap hsym
    (fun φ ↦ by simpa using exists_natDiagPMap_shift 1 one_ne_zero φ) fun φ ↦ ?_
  obtain ⟨ψ, hψ⟩ := exists_natDiagPMap_shift (-1) (by norm_num) φ
  exact ⟨ψ, by simpa [sub_eq_add_neg, neg_smul] using hψ⟩

/-- `natDiagPMap` is a positive operator: `0 ≤ re ⟪x, natDiagPMap x⟫_ℂ` on its domain. -/
theorem re_inner_natDiagPMap_nonneg (x : natDiagPMap.domain) :
    0 ≤ RCLike.re ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2), natDiagPMap x⟫_ℂ := by
  have hinner : ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2), natDiagPMap x⟫_ℂ =
      ∑' n : ℕ, (((n : ℝ) * ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ 2 : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
    rw [natDiagPMap_apply_apply]
    change ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2) n, (n : ℂ) • (x : lp (fun _ : ℕ ↦ ℂ) 2) n⟫_ℂ = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hinner, ← Complex.ofReal_tsum, RCLike.re_to_complex, Complex.ofReal_re]
  exact tsum_nonneg fun _ ↦ by positivity

/-- Every natural number `(n : ℂ)` belongs to `natDiagPMap.spectrum`. -/
theorem natCast_mem_spectrum_natDiagPMap (n : ℕ) : (n : ℂ) ∈ natDiagPMap.spectrum := by
  rw [natDiagPMap.mem_spectrum_iff]; intro hres
  let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1
  have he_dom : e ∈ natDiagPMap.domain := by
    rw [natDiagPMap_domain, mem_natDiagDomain_iff]
    convert (lp.memℓp e).const_smul (n : ℂ) using 1
    exact funext fun k ↦ by rcases eq_or_ne k n with rfl | hkn <;> simp [e, lp.single_apply, *]
  have heig : natDiagPMap ⟨e, he_dom⟩ = (n : ℂ) • e := lp.ext (funext fun k ↦ by
    rcases eq_or_ne k n with rfl | hkn <;> simp [e, lp.single_apply, *])
  have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n)
    (congrArg Subtype.val (eq_zero_of_apply_eq_smul hres ⟨e, he_dom⟩ heig))
  simp [e] at h0

/-- The spectrum of `natDiagPMap` is real and unbounded from above. -/
theorem spectrum_natDiagPMap_real_and_not_bddAbove :
    (∀ z ∈ natDiagPMap.spectrum, z.im = 0) ∧
      ¬ ∃ M : ℝ, ∀ z ∈ natDiagPMap.spectrum, z.re ≤ M := by
  refine ⟨fun z hz ↦ isSelfAdjoint_natDiagPMap.spectrum_subset_im_eq_zero hz, ?_⟩
  rintro ⟨M, hM⟩; obtain ⟨n, hn⟩ := exists_nat_gt M
  exact hn.not_ge (by simpa using hM (n : ℂ) (natCast_mem_spectrum_natDiagPMap n))

/-- **Sharpness counterexample (complex generator)**: although `natDiagPMap` is self-adjoint and
positive with real spectrum on `lp (fun _ : ℕ ↦ ℂ) 2`, it is not the complex generator of any
complex-linear `StronglyContinuousSemigroup` because its spectrum is unbounded from above. -/
theorem not_exists_complexGenerator_eq_natDiagPMap :
    ¬ ∃ (S : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℂ) 2)) (hS : S.IsComplexLinear),
      S.complexGenerator hS = natDiagPMap := by
  rintro ⟨S, hS, hgen⟩
  exact spectrum_natDiagPMap_real_and_not_bddAbove.2
    (spectrum_re_le_of_complexGenerator_eq hS hgen)

/-- **Sharpness counterexample (real generator)**: `natDiagPMap.restrictScalars ℝ` is not the
infinitesimal generator of any `StronglyContinuousSemigroup` on `lp (fun _ : ℕ ↦ ℂ) 2`, even
without assuming complex linearity of the semigroup. -/
theorem not_exists_generator_eq_natDiagPMap :
    ¬ ∃ S : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℂ) 2),
      S.generator = natDiagPMap.restrictScalars ℝ := by
  rintro ⟨S, hgen⟩
  have hS : S.IsComplexLinear := S.isComplexLinear_of_generator_eq_restrictScalars hgen
  exact not_exists_complexGenerator_eq_natDiagPMap
    ⟨S, hS, S.complexGenerator_eq_of_generator_eq_restrictScalars hS hgen⟩

end Witnesses

end LinearPMap

end
