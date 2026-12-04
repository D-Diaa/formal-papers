/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Topology.JordanCurve.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Interval

/-!
# Convex Planar Curves, Self-Adjoint Operator Rigidity, and Strict Perimeter Monotonicity

This module establishes three foundational results in planar differential and convex geometry:

1. **Self-adjoint operator-norm eigenvector rigidity**: in any real inner product space, a unit
   vector attaining the operator norm of a bounded operator is an eigenvector, and in dimension `2`
   its orthogonal complement is an eigenspace of any symmetric operator with smaller-or-equal
   eigenvalue.
2. **2D Fenchel–Borsuk / turning-curvature convexity theorem**: any `T`-periodic `C²` regular
   simple closed planar curve `γ : ℝ → ℂ` satisfies `∫₀ᵀ |κ_s| ≥ 2π`, with equality forcing
   nonnegative signed turning curvature (relative to `TauCeti.Contour.jordanSign`) and convexity
   of both the open interior `filledHull C \ C` and the closed region `filledHull C`. We also
   define `Geometry.IsConvexSimpleClosedCurve` with its equivalence API and nontrivial positive
   and negative witnesses.
3. **Strict perimeter monotonicity for nested convex bodies**: if compact convex sets `K₁, K₂` in
   a finite-dimensional real inner product space satisfy `(interior K₁).Nonempty`,
   `K₁ ⊆ interior K₂`, and `0 < μH[1] (frontier K₂) < ∞`, then
   `μH[1] (frontier K₁) < μH[1] (frontier K₂)`.

## Main declarations

* `Geometry.isSelfAdjoint_apply_eq_inner_smul_of_norm_eq_abs_inner`
* `Geometry.isSelfAdjoint_apply_orth_eq_inner_smul_of_finrank_two`
* `Geometry.totalAbsCurvature_ge_two_pi`
* `Geometry.sign_mul_angleDeriv_nonneg_of_totalAbsCurvature_eq_two_pi`
* `Geometry.convex_filledHull_sdiff_of_totalAbsCurvature_eq_two_pi`
* `Geometry.convex_filledHull_of_totalAbsCurvature_eq_two_pi`
* `Geometry.IsConvexSimpleClosedCurve`, `Geometry.isConvexSimpleClosedCurve_iff`,
  `Geometry.isConvexSimpleClosedCurve_sphere`, `Geometry.exists_isConvexSimpleClosedCurve`,
  `Geometry.exists_isJordanCurve_not_isConvexSimpleClosedCurve`
* `Geometry.hausdorffMeasure_frontier_lt_of_subset_interior`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Geometry

/-! ### Part 1: Self-Adjoint Operator Norm Eigenvector Rigidity -/

section SelfAdjointRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a bounded real linear operator `A` attains its operator norm at a unit vector `w` in the
sense that `|⟪A w, w⟫| = ‖A‖`, then `w` is an eigenvector of `A` with eigenvalue `⟪A w, w⟫`. -/
theorem isSelfAdjoint_apply_eq_inner_smul_of_norm_eq_abs_inner
    {A : E →L[ℝ] E} {w : E} (hw : ‖w‖ = 1) (hmax : |⟪A w, w⟫| = ‖A‖) :
    A w = ⟪A w, w⟫ • w := by
  have hnorm_le : ‖A w‖ ≤ ‖A‖ := by simpa [hw] using A.le_opNorm w
  have hsq : ‖A w - ⟪A w, w⟫ • w‖ ^ 2 = 0 := by
    have hexp : ‖A w - ⟪A w, w⟫ • w‖ ^ 2 = ‖A w‖ ^ 2 - ⟪A w, w⟫ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]
      ring
    have hle : ‖A w‖ ^ 2 ≤ ⟪A w, w⟫ ^ 2 := by
      calc ‖A w‖ ^ 2
          ≤ ‖A‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (A w), norm_nonneg A]) hnorm_le
        _ = |⟪A w, w⟫| ^ 2 := by rw [hmax]
        _ = ⟪A w, w⟫ ^ 2 := sq_abs _
    linarith [sq_nonneg ‖A w - ⟪A w, w⟫ • w‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- In a `2`-dimensional real inner product space, if a symmetric operator `A` has an orthonormal
pair `{w, ν}` with `A w = ⟪A w, w⟫ • w`, then `ν` is also an eigenvector of `A` with eigenvalue
`⟪A ν, ν⟫`. Moreover, if `|⟪A w, w⟫| = ‖A‖`, then `|⟪A ν, ν⟫| ≤ |⟪A w, w⟫|`. -/
theorem isSelfAdjoint_apply_orth_eq_inner_smul_of_finrank_two
    (hdim : Module.finrank ℝ E = 2)
    {A : E →L[ℝ] E} (hA : A.toLinearMap.IsSymmetric) {w ν : E}
    (hw : ‖w‖ = 1) (hν : ‖ν‖ = 1) (horth : ⟪w, ν⟫ = 0)
    (heig : A w = ⟪A w, w⟫ • w) :
    A ν = ⟪A ν, ν⟫ • ν ∧ (|⟪A w, w⟫| = ‖A‖ → |⟪A ν, ν⟫| ≤ |⟪A w, w⟫|) := by
  have hortho_pair : Orthonormal ℝ ![w, ν] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hw, hν, horth, real_inner_comm]
  have hspan : Submodule.span ℝ {w, ν} = ⊤ := by
    have hrange : Set.range ![w, ν] = {w, ν} := by
      ext x; simp [eq_comm, or_comm]
    rw [← hrange]
    exact hortho_pair.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdim])
  have horth' : ⟪ν, w⟫ = 0 := by rw [real_inner_comm]; exact horth
  have hx : A ν ∈ Submodule.span ℝ {w, ν} := by rw [hspan]; trivial
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
  have hAwν : ⟪A ν, w⟫ = 0 := by
    have hstep : ⟪ν, A w⟫ = ⟪A w, w⟫ * ⟪ν, w⟫ := by
      conv_lhs => rw [heig]
      rw [inner_smul_right]
    calc ⟪A ν, w⟫ = ⟪ν, A w⟫ := hA ν w
      _ = ⟪A w, w⟫ * ⟪ν, w⟫ := hstep
      _ = 0 := by rw [horth', mul_zero]
  have ha : a = 0 := by
    rw [← hab, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hw, horth'] at hAwν
    linarith
  have hAν_eq : A ν = b • ν := by rw [← hab, ha, zero_smul, zero_add]
  have hAν : A ν = ⟪A ν, ν⟫ • ν := by
    have hb : ⟪A ν, ν⟫ = b := by
      rw [hAν_eq, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν]
      ring
    rw [hb, hAν_eq]
  refine ⟨hAν, fun hmax ↦ ?_⟩
  calc |⟪A ν, ν⟫| = ‖⟪A ν, ν⟫ • ν‖ := by rw [norm_smul, Real.norm_eq_abs, hν, mul_one]
    _ = ‖A ν‖ := by rw [← hAν]
    _ ≤ ‖A‖ * ‖ν‖ := A.le_opNorm ν
    _ = |⟪A w, w⟫| := by rw [hν, mul_one, hmax]

end SelfAdjointRigidity

/-! ### Part 2: 2D Fenchel–Borsuk / Turning-Curvature Convexity Theorem -/

section PlanarConvexCurve

private theorem contDiff_one_ac {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContDiff ℝ 1 γ) :
    AbsolutelyContinuousOnInterval γ a b := by
  have hd_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hd_cont.continuousOn
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K γ (uIcc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ hγ.differentiable one_ne_zero x)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC x hx).trans (le_max_left _ _))
      (convex_uIcc a b)
  exact hlip.absolutelyContinuousOnInterval

private theorem deriv_comp_add_eq {f : ℝ → ℂ} (hf : Differentiable ℝ f) (s t : ℝ) :
    deriv (fun x ↦ f (x + s)) t = deriv f (t + s) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x + s) 1 t := (hasDerivAt_id' t).add_const s
  have h := (hf (t + s)).hasDerivAt.scomp t hlin
  rw [one_smul] at h
  exact h.deriv

private theorem deriv_comp_sub_eq {f : ℝ → ℂ} (hf : Differentiable ℝ f) (T t : ℝ) :
    deriv (fun x ↦ f (T - x)) t = -deriv f (T - t) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ T - x) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub T
  have h := (hf (T - t)).hasDerivAt.scomp t hlin
  rw [neg_one_smul] at h
  exact h.deriv

private theorem periodic_deriv_eq {f : ℝ → ℂ} {T : ℝ} (hf : Differentiable ℝ f)
    (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := fun t ↦ by
  rw [← deriv_comp_add_eq hf T t]
  exact congrArg (fun g ↦ deriv g t) (funext hper)

private theorem continuous_angleDeriv_deriv {γ : ℝ → ℂ} (hγ : ContDiff ℝ 2 γ)
    (hreg : ∀ t, deriv γ t ≠ 0) :
    Continuous (TauCeti.angleDeriv (deriv γ)) := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  have hd_cont : Continuous (deriv γ) := hγ1.continuous_deriv le_rfl
  have hdd_cont : Continuous (deriv (deriv γ)) := hdγ1.continuous_deriv le_rfl
  have heq : TauCeti.angleDeriv (deriv γ) =
      fun t ↦ ((starRingEnd ℂ (deriv γ t)) * deriv (deriv γ) t).im / ‖deriv γ t‖ ^ 2 :=
    funext (TauCeti.angleDeriv_apply (deriv γ))
  rw [heq]
  exact (Complex.continuous_im.comp ((Complex.continuous_conj.comp hd_cont).mul hdd_cont)).div
    (hd_cont.norm.pow 2) fun t ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg t))

private theorem periodic_angleDeriv_deriv {γ : ℝ → ℂ} {T : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ T) :
    Function.Periodic (TauCeti.angleDeriv (deriv γ)) T := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  have hd_per : Function.Periodic (deriv γ) T :=
    periodic_deriv_eq (hγ1.differentiable one_ne_zero) hper
  have hdd_per : Function.Periodic (deriv (deriv γ)) T :=
    periodic_deriv_eq (hdγ1.differentiable one_ne_zero) hd_per
  intro t
  simp only [TauCeti.angleDeriv_apply, hd_per t, hdd_per t]

/-- **2D Fenchel–Borsuk total curvature lower bound**: any `T`-periodic (`T > 0`) `C²` regular
simple closed planar curve `γ : ℝ → ℂ` has total absolute turning curvature at least `2π`. -/
theorem totalAbsCurvature_ge_two_pi {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hreg : ∀ t, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 T)) :
    2 * Real.pi ≤ ∫ t in (0 : ℝ)..T, |TauCeti.angleDeriv (deriv γ) t| := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T := contDiff_one_ac hγ1
  have hcl : γ 0 = γ T := by simpa using (hper 0).symm
  have habs_sign : |(TauCeti.Contour.jordanSign γ 0 T : ℝ)| = 1 := by
    exact_mod_cast hγ_ac.abs_jordanSign_eq_one hT hcl hinj
  have hturn := TauCeti.turningIntegral_eq_two_pi_mul_jordanSign hT hγ hper hreg hinj
  rw [TauCeti.turningIntegral_def] at hturn
  have h2pi : 2 * Real.pi = |∫ t in (0 : ℝ)..T, TauCeti.angleDeriv (deriv γ) t| := by
    rw [hturn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), habs_sign, mul_one]
  rw [h2pi]
  exact intervalIntegral.abs_integral_le_integral_abs hT.le

/-- **Nonnegative signed turning curvature at the `2π` minimum**: if a `T`-periodic (`T > 0`) `C²`
regular simple closed planar curve `γ : ℝ → ℂ` has total absolute turning curvature equal to `2π`,
then `(jordanSign γ 0 T : ℝ) * angleDeriv (deriv γ) t ≥ 0` for every `t : ℝ`. -/
theorem sign_mul_angleDeriv_nonneg_of_totalAbsCurvature_eq_two_pi {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hreg : ∀ t, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 T))
    (heq : ∫ t in (0 : ℝ)..T, |TauCeti.angleDeriv (deriv γ) t| = 2 * Real.pi) :
    ∀ t : ℝ, 0 ≤ (TauCeti.Contour.jordanSign γ 0 T : ℝ) * TauCeti.angleDeriv (deriv γ) t := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T := contDiff_one_ac hγ1
  have hcl : γ 0 = γ T := by simpa using (hper 0).symm
  set s : ℝ := (TauCeti.Contour.jordanSign γ 0 T : ℝ)
  have hs_abs : |s| = 1 := by
    dsimp only [s]
    exact_mod_cast hγ_ac.abs_jordanSign_eq_one hT hcl hinj
  have hs_sq : s * s = 1 := by
    rcases hγ_ac.jordanSign_eq_one_or_neg_one hT hcl hinj with h | h <;> simp [s, h]
  have hturn := TauCeti.turningIntegral_eq_two_pi_mul_jordanSign hT hγ hper hreg hinj
  rw [TauCeti.turningIntegral_def] at hturn
  let g : ℝ → ℝ := fun t ↦ |TauCeti.angleDeriv (deriv γ) t| - s * TauCeti.angleDeriv (deriv γ) t
  have hg_cont : Continuous g := by
    have hc := continuous_angleDeriv_deriv hγ hreg
    exact hc.abs.sub (continuous_const.mul hc)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
    dsimp only [g]
    have hle : s * TauCeti.angleDeriv (deriv γ) t ≤ |s * TauCeti.angleDeriv (deriv γ) t| :=
      le_abs_self _
    rw [abs_mul, hs_abs, one_mul] at hle
    linarith
  have hg_int_zero : ∫ t in (0 : ℝ)..T, g t = 0 := by
    have hc := continuous_angleDeriv_deriv hγ hreg
    have h1 : IntervalIntegrable (fun t ↦ |TauCeti.angleDeriv (deriv γ) t|) volume 0 T :=
      hc.abs.intervalIntegrable 0 T
    have h2 : IntervalIntegrable (fun t ↦ s * TauCeti.angleDeriv (deriv γ) t) volume 0 T :=
      (continuous_const.mul hc).intervalIntegrable 0 T
    calc ∫ t in (0 : ℝ)..T, g t
        = (∫ t in (0 : ℝ)..T, |TauCeti.angleDeriv (deriv γ) t|) -
            ∫ t in (0 : ℝ)..T, s * TauCeti.angleDeriv (deriv γ) t :=
          intervalIntegral.integral_sub h1 h2
      _ = 2 * Real.pi - s * ∫ t in (0 : ℝ)..T, TauCeti.angleDeriv (deriv γ) t := by
          rw [heq, intervalIntegral.integral_const_mul]
      _ = 2 * Real.pi - s * (2 * Real.pi * s) := by rw [hturn]
      _ = 2 * Real.pi - 2 * Real.pi * (s * s) := by ring
      _ = 0 := by rw [hs_sq]; ring
  have hg_zero_Icc : ∀ t ∈ Icc 0 T, g t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < g t := lt_of_le_of_ne (hg_nonneg t) (Ne.symm hne)
    have hzero_ae : g =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
      have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] g :=
        Filter.Eventually.of_forall hg_nonneg
      rw [intervalIntegral.integral_of_le hT.le] at hg_int_zero
      exact (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae
        (hg_cont.integrableOn_Ioc)).mp hg_int_zero
    have hopen : IsOpen {x : ℝ | 0 < g x} := isOpen_lt continuous_const hg_cont
    have hne_inter : ({x : ℝ | 0 < g x} ∩ Ioo 0 T).Nonempty := by
      have hmem : t ∈ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact ht
      exact mem_closure_iff.mp hmem {x : ℝ | 0 < g x} hopen hpos
    obtain ⟨x₀, hx₀_pos, hx₀_ioo⟩ := hne_inter
    have hsub_open : IsOpen ({x : ℝ | 0 < g x} ∩ Ioo 0 T) := hopen.inter isOpen_Ioo
    have hvol_pos : 0 < volume ({x : ℝ | 0 < g x} ∩ Ioo 0 T) :=
      hsub_open.measure_pos volume ⟨x₀, hx₀_pos, hx₀_ioo⟩
    have hvol_zero : volume ({x : ℝ | 0 < g x} ∩ Ioo 0 T) = 0 := by
      have hsub : {x : ℝ | 0 < g x} ∩ Ioo 0 T ⊆ {x : ℝ | g x ≠ 0} ∩ Ioc 0 T :=
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx1.ne', Ioo_subset_Ioc_self hx2⟩
      have h0 : volume.restrict (Ioc 0 T) {x : ℝ | g x ≠ 0} = 0 :=
        ae_iff.mp hzero_ae
      rw [Measure.restrict_apply' measurableSet_Ioc] at h0
      exact measure_mono_null hsub h0
    exact hvol_pos.ne' hvol_zero
  intro t
  have hper_ang := periodic_angleDeriv_deriv hγ hper
  let k : ℤ := ⌊t / T⌋
  let u : ℝ := t - (k : ℝ) * T
  have hu_mem : u ∈ Icc 0 T := by
    have h1 : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
    have h2 : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    rw [le_div_iff₀ hT] at h1
    rw [div_lt_iff₀ hT] at h2
    exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hteq : TauCeti.angleDeriv (deriv γ) t = TauCeti.angleDeriv (deriv γ) u := by
    have hadd : t = u + (k : ℝ) * T := by dsimp [u]; ring
    conv_lhs => rw [hadd]
    exact hper_ang.int_mul k u
  have hgu := hg_zero_Icc u hu_mem
  dsimp only [g] at hgu
  rw [hteq]
  linarith [abs_nonneg (TauCeti.angleDeriv (deriv γ) u)]

/-- If `γ` is `T`-periodic `C²` regular with `angleDeriv (deriv γ) ≥ 0` and total turning
integral `2π`, then the curve lies in the closed left half-plane of every tangent line:
`Im(conj(u t₀) * (γ t - γ t₀)) ≥ 0` where `u t₀ = ‖deriv γ t₀‖⁻¹ • deriv γ t₀`. -/
private theorem tangent_halfPlane_nonneg_of_nonneg_angleDeriv {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T) (hreg : ∀ t, deriv γ t ≠ 0)
    (hnonneg : ∀ t, 0 ≤ TauCeti.angleDeriv (deriv γ) t)
    (hturn : ∫ t in (0 : ℝ)..T, TauCeti.angleDeriv (deriv γ) t = 2 * Real.pi)
    (t₀ t : ℝ) :
    0 ≤ (starRingEnd ℂ ((‖deriv γ t₀‖⁻¹ : ℝ) • deriv γ t₀) * (γ t - γ t₀)).im := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  have hang_cont := continuous_angleDeriv_deriv hγ hreg
  have hang_per := periodic_angleDeriv_deriv hγ hper
  let θ : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..x, TauCeti.angleDeriv (deriv γ) τ
  have hθ_d : ∀ x : ℝ, HasDerivAt θ (TauCeti.angleDeriv (deriv γ) x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hang_cont.intervalIntegrable 0 x)
      (hang_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hang_cont.continuousAt
  have hθ_mono : Monotone θ := monotone_of_deriv_nonneg
    (fun x ↦ (hθ_d x).differentiableAt) (fun x ↦ by rw [(hθ_d x).deriv]; exact hnonneg x)
  have hθ_add_T : θ (t₀ + T) = θ t₀ + 2 * Real.pi := by
    have hsplit : θ t₀ + (∫ τ in t₀..(t₀ + T), TauCeti.angleDeriv (deriv γ) τ) = θ (t₀ + T) :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hang_cont.intervalIntegrable 0 t₀) (hang_cont.intervalIntegrable t₀ (t₀ + T))
    have hshift := hang_per.intervalIntegral_add_eq t₀ 0
    rw [zero_add] at hshift
    linarith
  let u : ℝ → ℂ := fun x ↦ (‖deriv γ x‖⁻¹ : ℝ) • deriv γ x
  have hu_norm : ‖u t₀‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hreg t₀))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hreg t₀))]
  have hu_exp : ∀ x : ℝ, t₀ ≤ x →
      Complex.exp (Complex.I * ((θ x - θ t₀ : ℝ) : ℂ)) * u t₀ = u x := fun x hle ↦ by
    have hsub : θ x - θ t₀ = ∫ τ in t₀..x, TauCeti.angleDeriv (deriv γ) τ := by
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hang_cont.intervalIntegrable 0 t₀) (hang_cont.intervalIntegrable t₀ x)
      linarith
    rw [hsub]
    exact TauCeti.exp_I_mul_integral_angleDeriv hle (fun τ _ ↦ hdγ1.differentiable one_ne_zero τ)
      (hdγ1.continuous_deriv le_rfl).continuousOn (fun τ _ ↦ hreg τ)
  let k : ℤ := ⌊(t - t₀) / T⌋
  let s : ℝ := t - (k : ℝ) * T
  have hs_mem : s ∈ Icc t₀ (t₀ + T) := by
    have h1 := (le_div_iff₀ hT).mp (Int.floor_le ((t - t₀) / T))
    have h2 := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((t - t₀) / T))
    exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hγs : γ t = γ s := by
    conv_lhs => rw [show t = s + (k : ℝ) * T by dsimp [s]; ring]
    exact hper.int_mul k s
  rw [hγs]
  let ψ : ℝ → ℝ := fun x ↦ (starRingEnd ℂ (u t₀) * (γ x - γ t₀)).im
  have hψ_d : ∀ x ∈ Icc t₀ (t₀ + T),
      HasDerivAt ψ (‖deriv γ x‖ * Real.sin (θ x - θ t₀)) x := fun x hx ↦ by
    have hd := ((hγ1.differentiable one_ne_zero x).hasDerivAt.sub_const (γ t₀)).const_mul
      (starRingEnd ℂ (u t₀))
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv ?_
    have hdv : deriv γ x = (‖deriv γ x‖ : ℝ) • u x := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hreg x)), one_smul]
    have hcu : starRingEnd ℂ (u t₀) * u t₀ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
    have hprod : starRingEnd ℂ (u t₀) * deriv γ x =
        (‖deriv γ x‖ : ℝ) • Complex.exp (Complex.I * ((θ x - θ t₀ : ℝ) : ℂ)) := by
      have hstep : starRingEnd ℂ (u t₀) * deriv γ x =
          (‖deriv γ x‖ : ℝ) • (starRingEnd ℂ (u t₀) * u x) := by
        conv_lhs => rw [hdv]; rw [mul_smul_comm]
      rw [hstep, ← hu_exp x hx.1]
      congr 1
      calc starRingEnd ℂ (u t₀) * (Complex.exp (Complex.I * ((θ x - θ t₀ : ℝ) : ℂ)) * u t₀)
          = Complex.exp (Complex.I * ((θ x - θ t₀ : ℝ) : ℂ)) *
              (starRingEnd ℂ (u t₀) * u t₀) := by ring
        _ = Complex.exp (Complex.I * ((θ x - θ t₀ : ℝ) : ℂ)) := by rw [hcu, mul_one]
    have hexp_im : (Complex.exp (Complex.I * ((θ x - θ t₀ : ℝ) : ℂ))).im =
        Real.sin (θ x - θ t₀) := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rw [Complex.imCLM_apply, hprod, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, hexp_im]
  have hψ_cont : Continuous ψ :=
    Complex.continuous_im.comp (continuous_const.mul (hγ1.continuous.sub continuous_const))
  have hψ0 : ψ t₀ = 0 := by simp [ψ]
  have hψT : ψ (t₀ + T) = 0 := by simp [ψ, hper t₀]
  rcases le_total (θ s - θ t₀) Real.pi with hle_pi | hge_pi
  · have hmono : MonotoneOn ψ (Icc t₀ s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₀ s) hψ_cont.continuousOn
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hψ_d x ⟨hx.1.le, hx.2.le.trans hs_mem.2⟩).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hψ_d x ⟨hx.1.le, hx.2.le.trans hs_mem.2⟩).deriv]
          exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
            (sub_nonneg.mpr (hθ_mono hx.1.le))
            ((sub_le_sub_right (hθ_mono hx.2.le) _).trans hle_pi)))
    linarith [hmono (left_mem_Icc.mpr hs_mem.1) (right_mem_Icc.mpr hs_mem.1) hs_mem.1]
  · have hanti : AntitoneOn ψ (Icc s (t₀ + T)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc s (t₀ + T)) hψ_cont.continuousOn
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hψ_d x ⟨hs_mem.1.trans hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hψ_d x ⟨hs_mem.1.trans hx.1.le, hx.2.le⟩).deriv]
          have h1 : Real.pi ≤ θ x - θ t₀ := hge_pi.trans (sub_le_sub_right (hθ_mono hx.1.le) _)
          have h2 : θ x - θ t₀ ≤ 2 * Real.pi := by linarith [hθ_mono hx.2.le, hθ_add_T]
          have hsin : Real.sin (θ x - θ t₀) ≤ 0 := by
            rw [show Real.sin (θ x - θ t₀) = -Real.sin (θ x - θ t₀ - Real.pi) by
              rw [← Real.sin_add_pi (θ x - θ t₀ - Real.pi), sub_add_cancel]]
            linarith [Real.sin_nonneg_of_nonneg_of_le_pi
              (by linarith : 0 ≤ θ x - θ t₀ - Real.pi)
              (by linarith : θ x - θ t₀ - Real.pi ≤ Real.pi)]
          exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsin)
    linarith [hanti (left_mem_Icc.mpr hs_mem.2) (right_mem_Icc.mpr hs_mem.2) hs_mem.2]

/-- Auxiliary convexity lemma in the positively oriented case (`jordanSign = 1`,
`angleDeriv (deriv γ) ≥ 0`). -/
private theorem convex_filledHull_sdiff_of_nonneg_angleDeriv {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hreg : ∀ t, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 T))
    (hsign : TauCeti.Contour.jordanSign γ 0 T = 1)
    (hnonneg : ∀ t, 0 ≤ TauCeti.angleDeriv (deriv γ) t) :
    Convex ℝ (TauCeti.filledHull (γ '' Icc 0 T) \ (γ '' Icc 0 T)) := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hcl : γ 0 = γ T := by simpa using (hper 0).symm
  have hC : TauCeti.IsJordanCurve (γ '' Icc 0 T) :=
    TauCeti.isJordanCurve_image_Icc hT hγ1.continuous.continuousOn hcl hinj
  have hturn : ∫ t in (0 : ℝ)..T, TauCeti.angleDeriv (deriv γ) t = 2 * Real.pi := by
    have h := TauCeti.turningIntegral_eq_two_pi_mul_jordanSign hT hγ hper hreg hinj
    rw [TauCeti.turningIntegral_def, hsign] at h; simpa using h
  let u : ℝ → ℂ := fun t ↦ (‖deriv γ t‖⁻¹ : ℝ) • deriv γ t
  have hu_norm : ∀ t : ℝ, ‖u t‖ = 1 := fun t ↦ by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hreg t))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hreg t))]
  let φ : ℝ → ℂ → ℝ := fun t₀ z ↦ (starRingEnd ℂ (u t₀) * (z - γ t₀)).im
  have hlin_im : ∀ t₀ : ℝ, IsLinearMap ℝ (fun z : ℂ ↦ (starRingEnd ℂ (u t₀) * z).im) :=
    fun t₀ ↦ ⟨fun x y ↦ by simp [mul_add], fun c x ↦ by simp [Complex.real_smul, mul_left_comm]⟩
  have hφ_curve : ∀ t₀ t : ℝ, 0 ≤ φ t₀ (γ t) :=
    tangent_halfPlane_nonneg_of_nonneg_angleDeriv hT hγ hper hreg hnonneg hturn
  let H : Set ℂ := ⋂ t₀ : ℝ, {z : ℂ | 0 < φ t₀ z}
  have hH_convex : Convex ℝ H := convex_iInter fun t₀ ↦ by
    have heq : {z : ℂ | 0 < φ t₀ z} =
        {z : ℂ | (starRingEnd ℂ (u t₀) * γ t₀).im < (starRingEnd ℂ (u t₀) * z).im} := by
      ext z; simp only [mem_ofPred_eq, φ, mul_sub, Complex.sub_im, sub_pos]
    rw [heq]; exact convex_halfSpace_gt (hlin_im t₀) _
  have hfill_nonneg : ∀ t₀ : ℝ, ∀ z ∈ TauCeti.filledHull (γ '' Icc 0 T), 0 ≤ φ t₀ z := by
    intro t₀ z hz
    have hclosed : IsClosed {w : ℂ | 0 ≤ φ t₀ w} :=
      isClosed_le continuous_const
        (Complex.continuous_im.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    have hconv : Convex ℝ {w : ℂ | 0 ≤ φ t₀ w} := by
      have heq : {w : ℂ | 0 ≤ φ t₀ w} =
          {w : ℂ | (starRingEnd ℂ (u t₀) * γ t₀).im ≤ (starRingEnd ℂ (u t₀) * w).im} := by
        ext w; simp only [mem_ofPred_eq, φ, mul_sub, Complex.sub_im, sub_nonneg]
      rw [heq]; exact convex_halfSpace_ge (hlin_im t₀) _
    have hne : (γ '' Icc 0 T).Nonempty := ⟨γ 0, 0, left_mem_Icc.mpr hT.le, rfl⟩
    exact closedConvexHull_min (by rintro _ ⟨t, _, rfl⟩; exact hφ_curve t₀ t) hconv hclosed
      (TauCeti.filledHull_subset_closedConvexHull hne hz)
  set Ω : Set ℂ := TauCeti.filledHull (γ '' Icc 0 T) \ (γ '' Icc 0 T)
  have hΩ_sub_H : Ω ⊆ H := fun z hz ↦ mem_iInter.mpr fun t₀ ↦
    lt_of_le_of_ne (hfill_nonneg t₀ z hz.1) fun h0 ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_filledHull_sdiff z hz
      let w : ℂ := z - (r / 2 : ℝ) • (Complex.I * u t₀)
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm,
          show w - z = -((r / 2 : ℝ) • (Complex.I * u t₀)) by dsimp [w]; ring,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2),
          norm_mul, Complex.norm_I, one_mul, hu_norm t₀, mul_one]
        linarith
      have hcu : starRingEnd ℂ (u t₀) * u t₀ = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm t₀]; norm_num
      have hw_val : φ t₀ w = -(r / 2) := by
        have hcalc : starRingEnd ℂ (u t₀) * (w - γ t₀) =
            starRingEnd ℂ (u t₀) * (z - γ t₀) - ((r / 2 : ℝ) : ℂ) * Complex.I := by
          dsimp only [w]; rw [Complex.real_smul]
          calc starRingEnd ℂ (u t₀) * (z - ((r / 2 : ℝ) : ℂ) * (Complex.I * u t₀) - γ t₀)
              = starRingEnd ℂ (u t₀) * (z - γ t₀) -
                  ((r / 2 : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ (u t₀) * u t₀) := by ring
            _ = starRingEnd ℂ (u t₀) * (z - γ t₀) - ((r / 2 : ℝ) : ℂ) * Complex.I := by
                  rw [hcu, mul_one]
        dsimp only [φ] at h0 ⊢; rw [hcalc, Complex.sub_im, ← h0]; simp
      linarith [hfill_nonneg t₀ w (hr_sub hw_ball).1]
  have hH_sub_Ω : H ⊆ Ω := by
    obtain ⟨z₀, hz₀⟩ := hC.nonempty_filledHull_sdiff
    have hdisj : Disjoint H (γ '' Icc 0 T) := Set.disjoint_left.mpr fun w hw ⟨t₀, _, hwt⟩ ↦ by
      have hw' : 0 < φ t₀ (γ t₀) := hwt ▸ mem_iInter.mp hw t₀
      simp [φ] at hw'
    intro z hz
    exact ⟨hH_convex.isPreconnected.subset_filledHull hdisj ⟨z₀, hΩ_sub_H hz₀, hz₀.1⟩ hz,
      Set.disjoint_left.mp hdisj hz⟩
  rw [Subset.antisymm hΩ_sub_H hH_sub_Ω]
  exact hH_convex

/-- **2D Fenchel–Borsuk convexity theorem (open interior)**: if a `T`-periodic (`T > 0`) `C²`
regular simple closed planar curve `γ : ℝ → ℂ` has total absolute turning curvature equal to `2π`,
then its bounded interior `TauCeti.filledHull (γ '' Icc 0 T) \ (γ '' Icc 0 T)` is convex. -/
theorem convex_filledHull_sdiff_of_totalAbsCurvature_eq_two_pi {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hreg : ∀ t, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 T))
    (heq : ∫ t in (0 : ℝ)..T, |TauCeti.angleDeriv (deriv γ) t| = 2 * Real.pi) :
    Convex ℝ (TauCeti.filledHull (γ '' Icc 0 T) \ (γ '' Icc 0 T)) := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T := contDiff_one_ac hγ1
  have hcl : γ 0 = γ T := by simpa using (hper 0).symm
  have hsign_nonneg := sign_mul_angleDeriv_nonneg_of_totalAbsCurvature_eq_two_pi
    hT hγ hper hreg hinj heq
  rcases hγ_ac.jordanSign_eq_one_or_neg_one hT hcl hinj with hpos | hneg
  · refine convex_filledHull_sdiff_of_nonneg_angleDeriv hT hγ hper hreg hinj hpos fun t ↦ ?_
    simpa [hpos] using hsign_nonneg t
  · -- Reverse the orientation via `η t = γ (T - t)`.
    let η : ℝ → ℂ := fun t ↦ γ (T - t)
    have hη_cd : ContDiff ℝ 2 η := hγ.comp (contDiff_const.sub contDiff_id)
    have hη_per : Function.Periodic η T := fun t ↦ by
      dsimp only [η]
      have h : T - t = (T - (t + T)) + T := by ring
      conv_rhs => rw [h]
      exact (hper _).symm
    have hη_d : ∀ t, deriv η t = -deriv γ (T - t) :=
      deriv_comp_sub_eq (hγ1.differentiable one_ne_zero) T
    have hη_reg : ∀ t, deriv η t ≠ 0 :=
      fun t ↦ by rw [hη_d]; exact neg_ne_zero.mpr (hreg _)
    have hη_inj : InjOn η (Ico 0 T) := by
      intro x hx y hy hxy
      rcases hx.1.eq_or_lt with hx0 | hxpos
      · rcases hy.1.eq_or_lt with hy0 | hypos
        · linarith
        · exfalso
          have h0 : γ 0 = γ (T - y) := by
            dsimp only [η] at hxy
            rwa [← hx0, sub_zero, ← hcl] at hxy
          have := hinj ⟨le_rfl, hT⟩ ⟨by linarith [hy.2], by linarith⟩ h0
          linarith [hy.2]
      · rcases hy.1.eq_or_lt with hy0 | hypos
        · exfalso
          have h0 : γ (T - x) = γ 0 := by
            dsimp only [η] at hxy
            rwa [← hy0, sub_zero, ← hcl] at hxy
          have := hinj ⟨by linarith [hx.2], by linarith⟩ ⟨le_rfl, hT⟩ h0
          linarith [hx.2]
        · have := hinj ⟨by linarith [hx.2], by linarith⟩
            ⟨by linarith [hy.2], by linarith⟩ hxy
          linarith
    have hη_sign : TauCeti.Contour.jordanSign η 0 T = 1 := by
      have hrev : TauCeti.Contour.jordanSign η 0 T = -TauCeti.Contour.jordanSign γ 0 T := by
        simpa [η, zero_add] using hγ_ac.jordanSign_comp_sub
      rw [hrev, hneg]; norm_num
    have hη_ang : ∀ t, TauCeti.angleDeriv (deriv η) t = -TauCeti.angleDeriv (deriv γ) (T - t) := by
      have hdγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
      have hdd_rev : deriv (deriv η) = fun t ↦ deriv (deriv γ) (T - t) := by
        rw [show deriv η = fun t ↦ -deriv γ (T - t) from funext hη_d]
        refine funext fun t ↦ ?_
        have hlin : HasDerivAt (fun x : ℝ ↦ T - x) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub T
        have h := ((hdγ1.differentiable one_ne_zero (T - t)).hasDerivAt.scomp t hlin).neg
        rw [neg_one_smul, neg_neg] at h
        exact h.deriv
      intro t
      rw [TauCeti.angleDeriv_apply, TauCeti.angleDeriv_apply, hdd_rev, hη_d]
      simp only [map_neg, neg_mul, Complex.neg_im, norm_neg, neg_div]
    have hη_nonneg : ∀ t, 0 ≤ TauCeti.angleDeriv (deriv η) t := fun t ↦ by
      rw [hη_ang t]
      have h := hsign_nonneg (T - t)
      rw [hneg] at h
      simpa using h
    have himg : η '' Icc 0 T = γ '' Icc 0 T := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [η]⟩
    rw [← himg]
    exact convex_filledHull_sdiff_of_nonneg_angleDeriv hT hη_cd hη_per hη_reg hη_inj hη_sign
      hη_nonneg

/-- **2D Fenchel–Borsuk convexity theorem (closed filled hull)**: if a `T`-periodic (`T > 0`) `C²`
regular simple closed planar curve `γ : ℝ → ℂ` has total absolute turning curvature equal to `2π`,
then its closed filled hull `TauCeti.filledHull (γ '' Icc 0 T)` is convex. -/
theorem convex_filledHull_of_totalAbsCurvature_eq_two_pi {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hreg : ∀ t, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 T))
    (heq : ∫ t in (0 : ℝ)..T, |TauCeti.angleDeriv (deriv γ) t| = 2 * Real.pi) :
    Convex ℝ (TauCeti.filledHull (γ '' Icc 0 T)) := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hcl : γ 0 = γ T := by simpa using (hper 0).symm
  have hC : TauCeti.IsJordanCurve (γ '' Icc 0 T) :=
    TauCeti.isJordanCurve_image_Icc hT hγ1.continuous.continuousOn hcl hinj
  rw [← hC.closure_filledHull_sdiff]
  exact (convex_filledHull_sdiff_of_totalAbsCurvature_eq_two_pi hT hγ hper hreg hinj heq).closure

/-- A planar subset `C ⊆ ℂ` is a **convex simple closed curve** if it is a Jordan curve whose
bounded open interior `TauCeti.filledHull C \ C` is convex. -/
def IsConvexSimpleClosedCurve (C : Set ℂ) : Prop :=
  TauCeti.IsJordanCurve C ∧ Convex ℝ (TauCeti.filledHull C \ C)

theorem isConvexSimpleClosedCurve_def (C : Set ℂ) :
    IsConvexSimpleClosedCurve C ↔
      TauCeti.IsJordanCurve C ∧ Convex ℝ (TauCeti.filledHull C \ C) :=
  Iff.rfl

@[simp, grind =]
theorem isConvexSimpleClosedCurve_iff {C : Set ℂ} :
    IsConvexSimpleClosedCurve C ↔
      TauCeti.IsJordanCurve C ∧ Convex ℝ (TauCeti.filledHull C \ C) :=
  Iff.rfl

theorem IsConvexSimpleClosedCurve.isJordanCurve {C : Set ℂ}
    (hC : IsConvexSimpleClosedCurve C) : TauCeti.IsJordanCurve C :=
  hC.1

theorem IsConvexSimpleClosedCurve.convex_filledHull_sdiff {C : Set ℂ}
    (hC : IsConvexSimpleClosedCurve C) : Convex ℝ (TauCeti.filledHull C \ C) :=
  hC.2

theorem IsConvexSimpleClosedCurve.convex_filledHull {C : Set ℂ}
    (hC : IsConvexSimpleClosedCurve C) : Convex ℝ (TauCeti.filledHull C) := by
  rw [← hC.1.closure_filledHull_sdiff]
  exact hC.2.closure

/-- Any circle of positive radius in `ℂ` is a convex simple closed curve. -/
theorem isConvexSimpleClosedCurve_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConvexSimpleClosedCurve (Metric.sphere c r) := by
  refine ⟨TauCeti.isJordanCurve_sphere c hr, ?_⟩
  rw [TauCeti.filledHull_sphere c hr.le, Metric.closedBall_sdiff_sphere]
  exact convex_ball c r

/-- Non-vacuity positive witness: the unit circle `Metric.sphere (0 : ℂ) 1` is a convex simple
closed curve. -/
theorem exists_isConvexSimpleClosedCurve : ∃ C : Set ℂ, IsConvexSimpleClosedCurve C :=
  ⟨Metric.sphere (0 : ℂ) 1, isConvexSimpleClosedCurve_sphere 0 one_pos⟩

/-- Non-tautology negative witness: there exists a planar Jordan curve whose bounded interior is
not convex (obtained by bending the unit circle via the shear homeomorphism
`z ↦ z + (2 * z.im ^ 2 : ℝ)`). -/
theorem exists_isJordanCurve_not_isConvexSimpleClosedCurve :
    ∃ C : Set ℂ, TauCeti.IsJordanCurve C ∧ ¬ IsConvexSimpleClosedCurve C := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ z + ((2 * z.im ^ 2 : ℝ) : ℂ)
      invFun := fun z ↦ z - ((2 * z.im ^ 2 : ℝ) : ℂ)
      left_inv := fun z ↦ by
        have him : (z + ((2 * z.im ^ 2 : ℝ) : ℂ)).im = z.im := by
          rw [Complex.add_im, Complex.ofReal_im, add_zero]
        dsimp only
        rw [him, add_sub_cancel_right]
      right_inv := fun z ↦ by
        have him : (z - ((2 * z.im ^ 2 : ℝ) : ℂ)).im = z.im := by
          rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        dsimp only
        rw [him, sub_add_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he_re : ∀ z : ℂ, (e z).re = z.re + 2 * z.im ^ 2 := fun z ↦ by
    change (z + ((2 * z.im ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.add_re, Complex.ofReal_re]
  have he_im : ∀ z : ℂ, (e z).im = z.im := fun z ↦ by
    change (z + ((2 * z.im ^ 2 : ℝ) : ℂ)).im = _
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  set C : Set ℂ := e '' Metric.sphere (0 : ℂ) 1
  have hC : TauCeti.IsJordanCurve C :=
    (TauCeti.isJordanCurve_sphere 0 one_pos).image_homeomorph e
  refine ⟨C, hC, fun hconv ↦ ?_⟩
  -- Check that `e '' ball 0 1` equals `filledHull C \ C`.
  have hopen : IsOpen (e '' Metric.ball (0 : ℂ) 1) := e.isOpenMap _ Metric.isOpen_ball
  have hfr : frontier (e '' Metric.ball (0 : ℂ) 1) = C := by
    rw [← e.image_frontier, frontier_ball (0 : ℂ) one_ne_zero]
  have hbdd : Bornology.IsBounded (e '' Metric.ball (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image e.continuous).isBounded.subset
      (Set.image_mono Metric.ball_subset_closedBall)
  have hinside : e '' Metric.ball (0 : ℂ) 1 = TauCeti.filledHull C \ C := by
    have hJ : TauCeti.IsJordanCurve (frontier (e '' Metric.ball (0 : ℂ) 1)) := by
      rwa [hfr]
    have h := hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hopen hbdd
    rwa [hfr] at h
  -- Take `p = e (0, 3/4)` and `q = e (0, -3/4)`, both in `e '' ball 0 1`.
  have hp_ball : (⟨0, (3 : ℝ) / 4⟩ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_def, Complex.normSq_apply]
    have hsq : (0 : ℝ) * 0 + (3 / 4 : ℝ) * (3 / 4) < 1 ^ 2 := by norm_num
    rw [Real.sqrt_lt' one_pos]; exact hsq
  have hq_ball : (⟨0, -(3 : ℝ) / 4⟩ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_def, Complex.normSq_apply]
    have hsq : (0 : ℝ) * 0 + (-(3 : ℝ) / 4) * (-(3 : ℝ) / 4) < 1 ^ 2 := by norm_num
    rw [Real.sqrt_lt' one_pos]; exact hsq
  have hp : e ⟨0, 3 / 4⟩ ∈ TauCeti.filledHull C \ C := hinside ▸ ⟨_, hp_ball, rfl⟩
  have hq : e ⟨0, -(3 : ℝ) / 4⟩ ∈ TauCeti.filledHull C \ C := hinside ▸ ⟨_, hq_ball, rfl⟩
  -- Their midpoint `m = (9/8, 0)` must lie in `filledHull C \ C = e '' ball 0 1`,
  -- but `e.symm m = (9/8, 0)` has norm `9/8 > 1`, contradiction!
  have hmid : (1 / 2 : ℝ) • e ⟨0, 3 / 4⟩ + (1 / 2 : ℝ) • e ⟨0, -(3 : ℝ) / 4⟩ ∈
      TauCeti.filledHull C \ C :=
    hconv.2 hp hq (by norm_num) (by norm_num) (by norm_num)
  rw [← hinside] at hmid
  obtain ⟨z, hz_ball, hz_eq⟩ := hmid
  have hz_im : z.im = 0 := by
    have him := congrArg Complex.im hz_eq
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, he_im] at him
    linarith
  have hz_re : z.re = 9 / 8 := by
    have hre := congrArg Complex.re hz_eq
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, he_re, hz_im] at hre
    linarith
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  rw [hz_re, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)] at hre_le
  linarith

end PlanarConvexCurve

/-! ### Part 3: Strict Perimeter Monotonicity for Nested Convex Bodies -/

section NestedConvexPerimeter

section ConvexProjHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nearest-point projection onto a nonempty compact convex set `K` in a real inner product space,
defined via `exists_norm_eq_iInf_of_complete_convex`. -/
private noncomputable def convexProj {K : Set E} (hne : K.Nonempty) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (x : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hKc.isComplete hKconv x)

private theorem convexProj_mem {K : Set E} (hne : K.Nonempty) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (x : E) : convexProj hne hKc hKconv x ∈ K :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hKc.isComplete hKconv x)).1

private theorem convexProj_inner_le_zero {K : Set E} (hne : K.Nonempty) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (x : E) :
    ∀ w ∈ K, ⟪x - convexProj hne hKc hKconv x, w - convexProj hne hKc hKconv x⟫ ≤ 0 := by
  have hspec :=
    Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hKc.isComplete hKconv x)
  exact (norm_eq_iInf_iff_real_inner_le_zero hKconv hspec.1).mp hspec.2

private theorem lipschitzWith_convexProj {K : Set E} (hne : K.Nonempty) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) : LipschitzWith 1 (convexProj hne hKc hKconv) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set px := convexProj hne hKc hKconv x
  set py := convexProj hne hKc hKconv y
  have h1 : ⟪x - px, py - px⟫ ≤ 0 :=
    convexProj_inner_le_zero hne hKc hKconv x py (convexProj_mem hne hKc hKconv y)
  have h2 : ⟪y - py, px - py⟫ ≤ 0 :=
    convexProj_inner_le_zero hne hKc hKconv y px (convexProj_mem hne hKc hKconv x)
  have hsq : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫ := by
    have hid : ⟪px - py, px - py⟫ - ⟪x - y, px - py⟫ =
        ⟪x - px, py - px⟫ + ⟪y - py, px - py⟫ := by
      have hrewrite : (px - py) - (x - y) = -(x - px) + (y - py) := by abel
      calc ⟪px - py, px - py⟫ - ⟪x - y, px - py⟫
          = ⟪(px - py) - (x - y), px - py⟫ := (inner_sub_left _ _ _).symm
        _ = ⟪-(x - px) + (y - py), px - py⟫ := by rw [hrewrite]
        _ = -⟪x - px, px - py⟫ + ⟪y - py, px - py⟫ := by
            rw [inner_add_left, inner_neg_left]
        _ = ⟪x - px, -(px - py)⟫ + ⟪y - py, px - py⟫ := by rw [inner_neg_right]
        _ = ⟪x - px, py - px⟫ + ⟪y - py, px - py⟫ := by rw [neg_sub]
    rw [real_inner_self_eq_norm_sq] at hid
    linarith
  have hcs : ⟪x - y, px - py⟫ ≤ ‖x - y‖ * ‖px - py‖ := real_inner_le_norm (x - y) (px - py)
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith [sq_nonneg ‖px - py‖]

private theorem convexProj_eq_self_of_inner_le_zero {K : Set E} (hne : K.Nonempty)
    (hKc : IsCompact K) (hKconv : Convex ℝ K) {x y : E} (hy : y ∈ K)
    (hsupp : ∀ w ∈ K, ⟪x - y, w - y⟫ ≤ 0) :
    convexProj hne hKc hKconv x = y := by
  set p := convexProj hne hKc hKconv x
  have h1 : ⟪x - p, y - p⟫ ≤ 0 := convexProj_inner_le_zero hne hKc hKconv x y hy
  have h2 : ⟪x - y, p - y⟫ ≤ 0 := hsupp p (convexProj_mem hne hKc hKconv x)
  have hsq : ‖p - y‖ ^ 2 ≤ 0 := by
    have hid : ⟪p - y, p - y⟫ = ⟪x - y, p - y⟫ + ⟪x - p, y - p⟫ := by
      have hrw : p - y = (x - y) - (x - p) := by abel
      calc ⟪p - y, p - y⟫ = ⟪(x - y) - (x - p), p - y⟫ := by rw [hrw]
        _ = ⟪x - y, p - y⟫ - ⟪x - p, p - y⟫ := inner_sub_left _ _ _
        _ = ⟪x - y, p - y⟫ + ⟪x - p, -(p - y)⟫ := by rw [inner_neg_right]; ring
        _ = ⟪x - y, p - y⟫ + ⟪x - p, y - p⟫ := by rw [neg_sub]
    rw [real_inner_self_eq_norm_sq] at hid
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- If `K₁` is compact and `K₁ ⊆ U` with `U` open, then `∃ α > 1, α • K₁ ⊆ U`. -/
private theorem exists_one_lt_smul_subset_open {K₁ U : Set E} (hK₁ : IsCompact K₁)
    (hU : IsOpen U) (hsub : K₁ ⊆ U) :
    ∃ α : ℝ, 1 < α ∧ α • K₁ ⊆ U := by
  let f : ℝ × E → E := fun p ↦ p.1 • p.2
  have hf_cont : Continuous f := continuous_fst.smul continuous_snd
  have hopen : IsOpen (f ⁻¹' U) := hU.preimage hf_cont
  have hprod : ({1} : Set ℝ) ×ˢ K₁ ⊆ f ⁻¹' U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [mem_singleton_iff] at ht
    subst ht
    simpa [f] using hsub hx
  obtain ⟨V, W, hVo, _, h1V, hK₁W, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK₁ hopen hprod
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hVo 1 (h1V (mem_singleton 1))
  refine ⟨1 + ε / 2, by linarith, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmem : (1 + ε / 2, x) ∈ V ×ˢ W := by
    refine ⟨hball ?_, hK₁W hx⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : |(1 + ε / 2) - 1| = ε / 2 := by rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  exact hVW hmem

end ConvexProjHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Strict perimeter monotonicity for nested convex bodies**: if `K₁, K₂` are compact convex sets
in a finite-dimensional real inner product space with `(interior K₁).Nonempty`, `K₁ ⊆ interior K₂`,
`0 < μH[1] (frontier K₂)`, and `μH[1] (frontier K₂) ≠ ∞`, then
`μH[1] (frontier K₁) < μH[1] (frontier K₂)`. -/
theorem hausdorffMeasure_frontier_lt_of_subset_interior {K₁ K₂ : Set E}
    (hK₁c : IsCompact K₁) (hK₁conv : Convex ℝ K₁) (hK₁int : (interior K₁).Nonempty)
    (hK₂c : IsCompact K₂) (hK₂conv : Convex ℝ K₂) (hsub : K₁ ⊆ interior K₂)
    (hpos : 0 < μH[1] (frontier K₂)) (hfin : μH[1] (frontier K₂) ≠ ∞) :
    μH[1] (frontier K₁) < μH[1] (frontier K₂) := by
  -- Translate so `0 ∈ interior K₁`.
  obtain ⟨c, hc⟩ := hK₁int
  let τ : E ≃ᵢ E := IsometryEquiv.addLeft (-c)
  let L₁ : Set E := τ '' K₁
  let L₂ : Set E := τ '' K₂
  have hL₁_fr : μH[1] (frontier L₁) = μH[1] (frontier K₁) := by
    change μH[1] (frontier (τ.toHomeomorph '' K₁)) = μH[1] (frontier K₁)
    rw [← τ.toHomeomorph.image_frontier]
    exact τ.hausdorffMeasure_image 1 (frontier K₁)
  have hL₂_fr : μH[1] (frontier L₂) = μH[1] (frontier K₂) := by
    change μH[1] (frontier (τ.toHomeomorph '' K₂)) = μH[1] (frontier K₂)
    rw [← τ.toHomeomorph.image_frontier]
    exact τ.hausdorffMeasure_image 1 (frontier K₂)
  rw [← hL₁_fr, ← hL₂_fr]
  rw [← hL₂_fr] at hpos hfin
  have hL₁c : IsCompact L₁ := hK₁c.image τ.continuous
  have hL₂c : IsCompact L₂ := hK₂c.image τ.continuous
  have hL₁conv : Convex ℝ L₁ := hK₁conv.translate (-c)
  have hL₂conv : Convex ℝ L₂ := hK₂conv.translate (-c)
  have h0_int : (0 : E) ∈ interior L₁ := by
    change (0 : E) ∈ interior (τ.toHomeomorph '' K₁)
    rw [← τ.toHomeomorph.image_interior]
    exact ⟨c, hc, by simp [τ]⟩
  have hLsub : L₁ ⊆ interior L₂ := by
    change τ '' K₁ ⊆ interior (τ.toHomeomorph '' K₂)
    rw [← τ.toHomeomorph.image_interior]
    exact Set.image_mono hsub
  -- Find `α > 1` with `α • L₁ ⊆ interior L₂`, so `L₁ ⊆ lam • L₂` for `lam = α⁻¹ ∈ (0, 1)`.
  obtain ⟨α, hα_gt, hα_sub⟩ := exists_one_lt_smul_subset_open hL₁c isOpen_interior hLsub
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  set lam : ℝ := α⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr hα_pos
  have hlam_lt : lam < 1 := inv_lt_one_of_one_lt₀ hα_gt
  have hL₁_sub_lam : L₁ ⊆ lam • L₂ := by
    intro x hx
    have hαx : α • x ∈ interior L₂ := hα_sub ⟨x, hx, rfl⟩
    refine ⟨α • x, interior_subset hαx, ?_⟩
    simp [lam, smul_smul, inv_mul_cancel₀ hα_pos.ne']
  -- Nearest-point projection `π` onto `L₁` is `1`-Lipschitz and maps `frontier (lam • L₂)` onto
  -- `frontier L₁`.
  have hL₁_ne : L₁.Nonempty := ⟨0, interior_subset h0_int⟩
  let π : E → E := convexProj hL₁_ne hL₁c hL₁conv
  have hπ_lip : LipschitzWith 1 π := lipschitzWith_convexProj hL₁_ne hL₁c hL₁conv
  have hsurj : frontier L₁ ⊆ π '' frontier (lam • L₂) := by
    intro y hy
    have hy_mem : y ∈ L₁ := hL₁c.isClosed.frontier_subset hy
    have hy_not_int : y ∉ interior L₁ := hy.2
    -- Supporting functional at `y` separating `y` from `interior L₁`.
    obtain ⟨f, hf_lt⟩ :=
      geometric_hahn_banach_open_point hL₁conv.interior isOpen_interior hy_not_int
    have hf_le : ∀ w ∈ L₁, f w ≤ f y := by
      intro w hw
      have hw_cl : w ∈ closure (interior L₁) := by
        rw [hL₁conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩]
        exact subset_closure hw
      exact isClosed_le f.continuous continuous_const |>.closure_subset_iff.mpr
        (fun x hx ↦ (hf_lt x hx).le) hw_cl
    -- Represent `f` by a nonzero outward normal `u` via Riesz representation.
    let u : E := (InnerProductSpace.toDual ℝ E).symm f
    have hu_inner : ∀ x : E, ⟪u, x⟫ = f x := fun x ↦ by
      simp [u]
    have hu_ne : u ≠ 0 := by
      intro hu0
      have h0 := hf_lt 0 h0_int
      have hfy : f y = 0 := by rw [← hu_inner, hu0, inner_zero_left]
      have hf0 : f 0 = 0 := map_zero f
      linarith
    -- Along the ray `t ↦ y + t • u` (`t ≥ 0`), `y ∈ lam • L₂` is bounded, so find the exit time
    -- `t₀ = sSup {t ≥ 0 | y + t • u ∈ lam • L₂}`.
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ y + t • u ∈ lam • L₂}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hL₁_sub_lam hy_mem⟩
    have hlamL₂_cpt : IsCompact (lam • L₂) := hL₂c.image (continuous_const_smul lam)
    have hS_bdd : BddAbove S := by
      obtain ⟨R, hR⟩ := hlamL₂_cpt.isBounded.subset_closedBall y
      refine ⟨R / ‖u‖, fun t ht ↦ ?_⟩
      have hmem : y + t • u ∈ Metric.closedBall y R := hR ht.2
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht.1] at hmem
      exact (le_div_iff₀ (norm_pos_iff.mpr hu_ne)).mpr hmem
    have hS_closed : IsClosed S :=
      (isClosed_le continuous_const continuous_id).inter
        (hlamL₂_cpt.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    set t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    set x : E := y + t₀ • u
    have hx_fr : x ∈ frontier (lam • L₂) := by
      refine ⟨subset_closure ht₀_mem.2, ?_⟩
      intro hx_int
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
      let δ : ℝ := ε / (2 * ‖u‖)
      have hδ_pos : 0 < δ := by positivity
      have hxδ : y + (t₀ + δ) • u ∈ lam • L₂ := by
        refine interior_subset (hε_ball ?_)
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : y + (t₀ + δ) • u - x = δ • u := by dsimp [x]; rw [add_smul]; abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        have : δ * ‖u‖ = ε / 2 := by dsimp [δ]; field_simp [hnorm_pos.ne']
        linarith
      have hle : t₀ + δ ≤ t₀ := le_csSup hS_bdd ⟨by linarith [ht₀_mem.1], hxδ⟩
      linarith
    refine ⟨x, hx_fr, ?_⟩
    -- Show `π x = y` via `convexProj_eq_self_of_inner_le_zero`.
    refine convexProj_eq_self_of_inner_le_zero hL₁_ne hL₁c hL₁conv hy_mem fun w hw ↦ ?_
    have hxy : x - y = t₀ • u := by dsimp [x]; abel
    rw [hxy, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hu_inner, hu_inner]
    exact mul_nonpos_of_nonneg_of_nonpos ht₀_mem.1 (sub_nonpos.mpr (hf_le w hw))
  -- Compute Hausdorff measure bound and strict scaling inequality.
  have hfr_smul : frontier (lam • L₂) = lam • frontier L₂ := by
    let e : E ≃ₜ E := Homeomorph.smulOfNeZero lam hlam_pos.ne'
    exact (e.image_frontier L₂).symm
  have hle_fr : μH[1] (frontier L₁) ≤ μH[1] (frontier (lam • L₂)) := by
    calc μH[1] (frontier L₁)
        ≤ μH[1] (π '' frontier (lam • L₂)) := measure_mono hsurj
      _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (frontier (lam • L₂)) :=
          hπ_lip.hausdorffMeasure_image_le zero_le_one (frontier (lam • L₂))
      _ = μH[1] (frontier (lam • L₂)) := by simp
  have hscale : μH[1] (frontier (lam • L₂)) = μH[1] (frontier L₂) * ENNReal.ofReal lam := by
    rw [hfr_smul, Measure.hausdorffMeasure_smul₀ zero_le_one hlam_pos.ne' (frontier L₂)]
    simp [ENNReal.smul_def, Real.nnNorm_of_nonneg hlam_pos.le,
      ENNReal.ofReal_eq_coe_nnreal hlam_pos.le, mul_comm]
  have hlam_enn_lt : ENNReal.ofReal lam < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hlam_lt
  calc μH[1] (frontier L₁)
      ≤ μH[1] (frontier L₂) * ENNReal.ofReal lam := hscale ▸ hle_fr
    _ < μH[1] (frontier L₂) * 1 :=
        ENNReal.mul_lt_mul_right hpos.ne' hfin hlam_enn_lt
    _ = μH[1] (frontier L₂) := mul_one _

end NestedConvexPerimeter

end Geometry
