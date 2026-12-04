module

public import PaperLib.Dynamics.WeakKAM.LaxOleinik

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.Topology.VectorBundle.Smul

/-!
# Bundle Tonelli Lagrangians, Lipschitz Minimizers, and Smooth Action Density

This module develops classical $C^2$ Tonelli Lagrangians on `TangentBundle I M`, Lipschitz
regularity of action-minimizing curves for `Dynamics.minimalAction`, and coincidence of minimal
action with the infimum of `Dynamics.curveAction` over $C^1$ curves on `[0, t]` and globally
$C^\infty$ curves on compact finite-dimensional smooth Riemannian manifolds without boundary,
proved under standard Lean axioms.

## Main declarations

- `Dynamics.IsBundleTonelliLagrangian`, `Dynamics.isBundleTonelliLagrangian_def`,
  `Dynamics.isBundleTonelliLagrangian_iff`: $C^2$ Lagrangians on `TangentBundle I M` that are
  fiberwise superlinear and have positive-definite vertical Hessian on every tangent fiber.
- `Dynamics.IsBundleTonelliLagrangian.contDiff_fiber`,
  `Dynamics.IsBundleTonelliLagrangian.strictConvexOn_fiber`,
  `Dynamics.IsBundleTonelliLagrangian.isFiberConvex`,
  `Dynamics.isBundleTonelliLagrangian_kinetic`,
  `Dynamics.not_isBundleTonelliLagrangian_zero`: vertical $C^2$ regularity, strict fiberwise
  convexity, fiberwise convexity, and positive/negative kinetic and zero witnesses.
- `Dynamics.lipschitz_of_minimizer_minimalAction`,
  `Dynamics.exists_lipschitz_minimizer_minimalAction`: every action minimizer of
  `Dynamics.minimalAction` on a compact smooth Riemannian manifold without boundary has
  essentially bounded speed and is Lipschitz on `Icc 0 t`.
- `Dynamics.isActionAdmissibleOn_of_contMDiffOn`,
  `Dynamics.minimalAction_eq_sInf_contMDiff`,
  `Dynamics.minimalAction_eq_sInf_contMDiffOn`: admissibility of $C^1$ curves on compact
  intervals and density of $C^\infty$ and $C^1$ curves in `Dynamics.minimalAction`.
- `Dynamics.witness_circle_smoothAction`,
  `Dynamics.not_isBundleTonelliLagrangian_quartic_real`: concrete non-vacuity and sharpness
  witnesses on the unit circle and the real line.
-/

public section

open Bundle ContinuousLinearMap Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff Convolution ENNReal Manifold NNReal

noncomputable section

namespace Dynamics

/-! ### Classical $C^2$ bundle Tonelli Lagrangians and strict fiberwise convexity -/

section BundleTonelli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A Lagrangian `L : TangentBundle I M → ℝ` is a **bundle Tonelli Lagrangian** if it is $C^2$
on `TangentBundle I M`, fiberwise superlinear, and has strictly positive-definite vertical
second Fréchet derivative on every tangent fiber `TangentSpace I x`. -/
def IsBundleTonelliLagrangian (L : TangentBundle I M → ℝ) : Prop :=
  ContMDiff I.tangent 𝓘(ℝ) 2 L ∧
    IsFiberSuperlinearLagrangian I L ∧
    ∀ (x : M) (v w : TangentSpace I x), w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun u : TangentSpace I x ↦ L (TotalSpace.mk' E x u))) v w w

lemma isBundleTonelliLagrangian_def (L : TangentBundle I M → ℝ) :
    IsBundleTonelliLagrangian I L =
      (ContMDiff I.tangent 𝓘(ℝ) 2 L ∧
        IsFiberSuperlinearLagrangian I L ∧
        ∀ (x : M) (v w : TangentSpace I x), w ≠ 0 →
          0 < fderiv ℝ (fderiv ℝ (fun u : TangentSpace I x ↦ L (TotalSpace.mk' E x u))) v w w) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

variable {I}

@[simp, grind =]
lemma isBundleTonelliLagrangian_iff {L : TangentBundle I M → ℝ} :
    IsBundleTonelliLagrangian I L ↔
      ContMDiff I.tangent 𝓘(ℝ) 2 L ∧
        IsFiberSuperlinearLagrangian I L ∧
        ∀ (x : M) (v w : TangentSpace I x), w ≠ 0 →
          0 < fderiv ℝ (fderiv ℝ (fun u : TangentSpace I x ↦ L (TotalSpace.mk' E x u))) v w w :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Every bundle Tonelli Lagrangian is $C^2$ on `TangentBundle I M`. -/
lemma IsBundleTonelliLagrangian.contMDiff {L : TangentBundle I M → ℝ}
    (hL : IsBundleTonelliLagrangian I L) : ContMDiff I.tangent 𝓘(ℝ) 2 L := hL.1

/-- Every bundle Tonelli Lagrangian is continuous on `TangentBundle I M`. -/
lemma IsBundleTonelliLagrangian.continuous {L : TangentBundle I M → ℝ}
    (hL : IsBundleTonelliLagrangian I L) : Continuous L := hL.1.continuous

/-- Every bundle Tonelli Lagrangian is fiberwise superlinear. -/
lemma IsBundleTonelliLagrangian.isFiberSuperlinear {L : TangentBundle I M → ℝ}
    (hL : IsBundleTonelliLagrangian I L) : IsFiberSuperlinearLagrangian I L := hL.2.1

/-- Positive-definiteness of the vertical Hessian of a bundle Tonelli Lagrangian. -/
lemma IsBundleTonelliLagrangian.pos_hessian {L : TangentBundle I M → ℝ}
    (hL : IsBundleTonelliLagrangian I L) (x : M) (v w : TangentSpace I x) (hw : w ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (fun u : TangentSpace I x ↦ L (TotalSpace.mk' E x u))) v w w :=
  hL.2.2 x v w hw

/-- The restriction of a bundle Tonelli Lagrangian to any tangent fiber `TangentSpace I x` is
$C^2$ in the Fréchet sense. -/
theorem IsBundleTonelliLagrangian.contDiff_fiber {L : TangentBundle I M → ℝ}
    (hL : IsBundleTonelliLagrangian I L) (x : M) :
    ContDiff ℝ 2 (fun u : TangentSpace I x ↦ L (TotalSpace.mk' E x u)) :=
  contMDiff_iff_contDiff.mp <| hL.contMDiff.comp
    (TauCeti.Manifold.contMDiff_totalSpaceMk (n := 2) (𝕜 := ℝ) (F := E) (E := TangentSpace I)
      (IB := I) x)

/-- Every bundle Tonelli Lagrangian is **strictly convex** on each tangent fiber
`TangentSpace I x`. -/
theorem IsBundleTonelliLagrangian.strictConvexOn_fiber {L : TangentBundle I M → ℝ}
    (hL : IsBundleTonelliLagrangian I L) (x : M) :
    StrictConvexOn ℝ Set.univ (fun u : TangentSpace I x ↦ L (TotalSpace.mk' E x u)) := by
  let f : TangentSpace I x → ℝ := fun u ↦ L (TotalSpace.mk' E x u)
  have hf : ContDiff ℝ 2 f := hL.contDiff_fiber x
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hdf_diff : Differentiable ℝ (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp hf).2.2.differentiable one_ne_zero
  refine ⟨convex_univ, fun u₁ _ u₂ _ hu₁₂ a b ha hb hab ↦ ?_⟩
  let d : TangentSpace I x := u₂ - u₁
  have hd : d ≠ 0 := sub_ne_zero.mpr hu₁₂.symm
  let γ : ℝ → TangentSpace I x := fun s ↦ u₁ + s • d
  let g : ℝ → ℝ := fun s ↦ f (γ s)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ d s := fun s ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id s).smul_const d).const_add u₁
  have hg'_eq : deriv g = fun s ↦ fderiv ℝ f (γ s) d :=
    funext fun s ↦ ((hf_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).deriv
  have hg''_deriv : ∀ s : ℝ, HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ f) (γ s) d d) s := fun s ↦ by
    rw [hg'_eq]
    have hclm := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt (x := fderiv ℝ f (γ s))
    simpa [Function.comp_def] using
      (hclm.comp (γ s) (hdf_diff (γ s)).hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
  have hg_cont : Continuous g := hf.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hg_strict : StrictConvexOn ℝ Set.univ g := by
    refine strictConvexOn_of_deriv2_pos' convex_univ hg_cont.continuousOn fun s _ ↦ ?_
    rw [Function.iterate_succ_apply', Function.iterate_one, (hg''_deriv s).deriv]
    exact hL.pos_hessian x (γ s) d hd
  have h01 := hg_strict.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  have hγb : γ (a * 0 + b * 1) = a • u₁ + b • u₂ := by
    simp only [γ, d, mul_zero, mul_one, zero_add]
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  simpa only [g, smul_eq_mul, hγb, show γ 0 = u₁ by simp [γ], show γ 1 = u₂ by simp [γ, d]]
    using h01

/-- Every bundle Tonelli Lagrangian is fiberwise convex (`Dynamics.IsFiberConvexLagrangian`). -/
theorem IsBundleTonelliLagrangian.isFiberConvex {L : TangentBundle I M → ℝ}
    (hL : IsBundleTonelliLagrangian I L) : IsFiberConvexLagrangian I L :=
  fun x ↦ (hL.strictConvexOn_fiber x).convexOn

/-- On any $C^1$ manifold whose tangent bundle carries a $C^2$ Riemannian metric, the kinetic
Lagrangian `z ↦ (1 / 2) * ‖z.2‖ ^ 2` is a bundle Tonelli Lagrangian. -/
theorem isBundleTonelliLagrangian_kinetic
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)] :
    IsBundleTonelliLagrangian I (fun z : TangentBundle I M ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2) := by
  refine ⟨?_, isFiberSuperlinearLagrangian_half_norm_sq I, fun x v w hw ↦ ?_⟩
  · have hinner : ContMDiff I.tangent 𝓘(ℝ) 2
        (fun z : TangentBundle I M ↦ @inner ℝ (TangentSpace I z.proj) _ z.2 z.2) :=
      ContMDiff.inner_bundle (IM := I.tangent) (IB := I) (F := E) (E := TangentSpace I)
        (b := TotalSpace.proj) (v := fun z ↦ z.2) (w := fun z ↦ z.2) contMDiff_id contMDiff_id
    have heq : (fun z : TangentBundle I M ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * @inner ℝ (TangentSpace I z.proj) _ z.2 z.2 := by
      ext z; rw [real_inner_self_eq_norm_sq]
    exact heq ▸ contMDiff_const.mul hinner
  · have hfd1 : fderiv ℝ (fun u : TangentSpace I x ↦
        (1 / 2 : ℝ) * ‖(TotalSpace.mk' E x u).2‖ ^ 2) = (innerSL ℝ (E := TangentSpace I x)) := by
      funext u; ext z
      have hns : HasFDerivAt (fun u : TangentSpace I x ↦ ‖u‖ ^ 2) (2 • innerSL ℝ u) u := by
        have hd : DifferentiableAt ℝ (fun u : TangentSpace I x ↦ ‖u‖ ^ 2) u :=
          differentiableAt_id.norm_sq ℝ
        simpa [fderiv_norm_sq_apply] using hd.hasFDerivAt
      change fderiv ℝ (fun u : TangentSpace I x ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) u z = innerSL ℝ u z
      rw [(hns.const_mul (1 / 2 : ℝ)).fderiv]
      simp only [smul_apply, smul_eq_mul]; ring
    rw [hfd1, ContinuousLinearMap.fderiv]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw)

/-- On a nonempty manifold modeled on a nontrivial normed space, the identically zero Lagrangian
is not a bundle Tonelli Lagrangian. -/
theorem not_isBundleTonelliLagrangian_zero [Nonempty M] [Nontrivial E] :
    ¬ IsBundleTonelliLagrangian I (fun _ : TangentBundle I M ↦ (0 : ℝ)) :=
  fun h ↦ not_isFiberSuperlinearLagrangian_zero I h.isFiberSuperlinear

end BundleTonelli

/-! ### General curve-action splitting and measure helpers -/

section ActionHelpers

private lemma ae_nonpos_of_forall_integral_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hle : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∫ r in s..t, f r ≤ 0) :
    ∀ᵐ r ∂(volume.restrict (Icc a b)), f r ≤ 0 := by
  rcases le_or_gt b a with hba | hab
  · have hmeas : volume (Icc a b) = 0 := by
      rcases hba.eq_or_lt with rfl | hlt
      · simp
      · simp [Icc_eq_empty_of_lt hlt]
    simp [Measure.restrict_eq_zero.2 hmeas]
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hf.ae_hasDerivAt_integral] with r hr hrIoo
    have hr_uIcc : r ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hrIoo
    have hderiv : HasDerivAt (fun x ↦ ∫ s in a..x, f s) (f r) r := hr hr_uIcc a left_mem_uIcc
    have hlim : Tendsto (slope (fun x ↦ ∫ s in a..x, f s) r) (𝓝[>] r) (𝓝 (f r)) :=
      (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left (nhdsWithin_mono r fun _ hx ↦ ne_of_gt hx)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hrIoo.2] with t ht
    have hsub₁ : uIcc a r ⊆ uIcc a b := by
      rw [uIcc_of_le hrIoo.1.le, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hrIoo.2.le
    have hsub₂ : uIcc r t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hab.le]; exact Icc_subset_Icc hrIoo.1.le ht.2.le
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set hsub₁) (hf.mono_set hsub₂)
    rw [slope_def_field, show (∫ s in a..t, f s) - ∫ s in a..r, f s = ∫ s in r..t, f s by linarith]
    exact div_nonpos_of_nonpos_of_nonneg (hle r t hrIoo.1.le ht.1.le ht.2.le) (sub_pos.2 ht.1).le

private lemma ae_comp_mul_add_Ioo {P : ℝ → Prop} {m d α β : ℝ} (hm : 0 < m) (hαβ : α < β)
    (hP : ∀ᵐ u ∂(volume.restrict (Ioc (m * α + d) (m * β + d))), P u) :
    ∀ᵐ s ∂(volume.restrict (Ioo α β)), P (m * s + d) := by
  obtain ⟨N, hSN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have h0 : ∫⁻ u in uIoc (m * α + d) (m * β + d), N.indicator 1 u = 0 := by
    rw [uIoc_of_le (by nlinarith), MeasureTheory.lintegral_indicator_one hN_meas, hN_zero]
  have hcomp := TauCeti.setLIntegral_comp_mul_add_uIoc (N.indicator 1) hm.ne' d α β
  rw [h0, mul_zero, uIoc_of_le hαβ.le] at hcomp
  let N' : Set ℝ := (fun s : ℝ ↦ m * s + d) ⁻¹' N
  have hN'_meas : MeasurableSet N' := hN_meas.preimage ((measurable_id.const_mul m).add_const d)
  have h_ind_eq : (fun s ↦ (N.indicator (1 : ℝ → ℝ≥0∞)) (m * s + d)) = N'.indicator 1 :=
    funext fun s ↦ by by_cases hs : m * s + d ∈ N <;> simp [N', hs]
  rw [h_ind_eq, MeasureTheory.lintegral_indicator_one hN'_meas] at hcomp
  have hnull : ∀ᵐ s ∂(volume.restrict (Ioc α β)), P (m * s + d) :=
    ae_iff.mpr (measure_mono_null (fun s (hs : ¬ P (m * s + d)) ↦ @hSN (m * s + d) hs) hcomp)
  exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hnull

private lemma curveAction_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]
    {L : TangentBundle I M → ℝ} {γ : ℝ → M} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hγ : IsActionAdmissibleOn I L γ a c) :
    curveAction I L γ a c = curveAction I L γ a b + curveAction I L γ b c := by
  have hγ_int := ((isActionAdmissibleOn_iff I).mp hγ).2
  have hac : a ≤ c := hab.trans hbc
  have hsub1 : uIcc a b ⊆ uIcc a c := by
    rw [uIcc_of_le hab, uIcc_of_le hac]; exact Icc_subset_Icc le_rfl hbc
  have hsub2 : uIcc b c ⊆ uIcc a c := by
    rw [uIcc_of_le hbc, uIcc_of_le hac]; exact Icc_subset_Icc hab le_rfl
  simp only [curveAction_apply]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hγ_int.mono_set hsub1) (hγ_int.mono_set hsub2)).symm

private lemma curveVelocityLift_eq_of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    {γ₁ γ₂ : ℝ → M} {s : ℝ} (h : γ₁ =ᶠ[𝓝 s] γ₂) :
    curveVelocityLift I γ₁ s = curveVelocityLift I γ₂ s := by
  rw [← curveVelocityLiftWithin_univ, ← curveVelocityLiftWithin_univ]
  exact (show γ₁ =ᶠ[𝓝[univ] s] γ₂ by simpa using h).curveVelocityLiftWithin_eq h.eq_of_nhds

private lemma exists_max_abs_tangentBundle_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [Nonempty M]
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L) {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : TangentBundle I M, ‖z.2‖ ≤ r → |L z| ≤ B := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (⊤ : ℕ∞))
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hcomp : IsCompact {z : TangentBundle I M | ‖z.2‖ ≤ r} := by
    convert (isCompact_univ (X := M)).norm_le_bundle (F := E)
      (E := fun x : M ↦ TangentSpace I x) r using 1
    ext; simp
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨z₀, -, hz₀⟩ := hcomp.exists_isMaxOn ⟨TotalSpace.mk' E x₀ 0, by simp [hr]⟩
    hL_cont.abs.continuousOn
  exact ⟨|L z₀|, abs_nonneg _, fun z hz ↦ hz₀ hz⟩

end ActionHelpers

/-! ### Lipschitz regularity of minimalAction minimizers -/

section MinimizerLipschitz

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma lipschitzOnWith_of_ae_norm_curveVelocity_le
    {γ : ℝ → M} {a b R : ℝ} (hR : 0 ≤ R) (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval γ a b)
    (hae : ∀ᵐ r ∂(volume.restrict (Icc a b)), ‖curveVelocity I γ r‖ ≤ R) :
    LipschitzOnWith R.toNNReal γ (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [Real.coe_toNNReal R hR]
  have hordered : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      dist (γ p) (γ q) ≤ R * (q - p) := fun {p q} hp hq hpq ↦ by
    have hsub : uIcc p q ⊆ uIcc a b := by
      rw [uIcc_of_le hpq, uIcc_of_le hab]; exact Icc_subset_Icc hp.1 hq.2
    have hAC_pq := hAC.mono hsub
    have hdist := dist_le_integral_norm_curveVelocity (I := I) hpq hAC_pq
    have hint_vel := (hAC_pq.intervalIntegrable_norm_curveVelocity (I := I)).1
    have hae_pq : ∀ᵐ r ∂(volume.restrict (Ioc p q)), ‖curveVelocity I γ r‖ ≤ R :=
      ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hp.1 hq.2)) hae
    have hint_le : ∫ r in p..q, ‖curveVelocity I γ r‖ ≤ ∫ _ in p..q, R := by
      rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
      exact integral_mono_ae hint_vel (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hae_pq
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (q - p) R] at hint_le
    exact hdist.trans hint_le
  rcases le_total s t with hst | hts
  · have h := hordered hs ht hst
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  · have h := hordered ht hs hts
    rwa [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hts)]

private lemma ae_speed_and_lipschitz_of_subinterval_action_bound
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {γ : ℝ → M} {p q K_x K_t : ℝ}
    (hpq : p ≤ q) (hKx : 0 ≤ K_x) (hγ : IsActionAdmissibleOn I L γ p q)
    (hact : ∀ a b : ℝ, p ≤ a → a ≤ b → b ≤ q →
      curveAction I L γ a b ≤ K_x * dist (γ a) (γ b) + K_t * (b - a)) :
    ∃ R : ℝ, 0 < R ∧
      (∀ᵐ r ∂(volume.restrict (Icc p q)), ‖curveVelocity I γ r‖ ≤ R) ∧
      LipschitzOnWith R.toNNReal γ (Icc p q) := by
  have hγ_iff := (isActionAdmissibleOn_iff I).mp hγ
  obtain ⟨C, hC⟩ := hL_sup.exists_bound hL_cont (K_x + 1)
  let R : ℝ := max (C + K_t) 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let f : ℝ → ℝ := fun r ↦ L (curveVelocityLift I γ r) - K_x * ‖curveVelocity I γ r‖ - K_t
  have hf_int : IntervalIntegrable f volume p q :=
    (hγ_iff.2.sub ((hγ_iff.1.intervalIntegrable_norm_curveVelocity (I := I)).const_mul K_x)).sub
      intervalIntegrable_const
  have hf_le : ∀ a b : ℝ, p ≤ a → a ≤ b → b ≤ q → ∫ r in a..b, f r ≤ 0 := by
    intro a b hpa hab hbq
    have hsub : uIcc a b ⊆ uIcc p q := by
      rw [uIcc_of_le hab, uIcc_of_le hpq]; exact Icc_subset_Icc hpa hbq
    have hadm_ab_iff := (isActionAdmissibleOn_iff I).mp (isActionAdmissibleOn_mono hγ hsub)
    have hint_L := hadm_ab_iff.2
    have hint_v := hadm_ab_iff.1.intervalIntegrable_norm_curveVelocity (I := I)
    have hdist := dist_le_integral_norm_curveVelocity (I := I) hab hadm_ab_iff.1
    have h1 : ∫ r in a..b, f r =
        curveAction I L γ a b - K_x * (∫ r in a..b, ‖curveVelocity I γ r‖) - K_t * (b - a) := by
      dsimp only [f]
      rw [intervalIntegral.integral_sub (hint_L.sub (hint_v.const_mul K_x))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hint_L (hint_v.const_mul K_x),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        mul_comm (b - a) K_t, ← curveAction_apply]
    rw [h1]; nlinarith [hact a b hpa hab hbq]
  have hae_R : ∀ᵐ r ∂(volume.restrict (Icc p q)), ‖curveVelocity I γ r‖ ≤ R := by
    filter_upwards [ae_nonpos_of_forall_integral_nonpos hf_int hf_le] with r hr
    have hlb : (K_x + 1) * ‖curveVelocity I γ r‖ - C ≤ L (curveVelocityLift I γ r) := by
      have h0 : (K_x + 1) * ‖curveVelocity I γ r‖ - C ≤
          L (TotalSpace.mk' E (γ r) (curveVelocity I γ r)) :=
        hC (TotalSpace.mk' E (γ r) (curveVelocity I γ r))
      rwa [← curveVelocityLift_apply] at h0
    dsimp only [f] at hr
    exact (by linarith : ‖curveVelocity I γ r‖ ≤ C + K_t).trans (le_max_left _ _)
  exact ⟨R, hR_pos, hae_R, lipschitzOnWith_of_ae_norm_curveVelocity_le hR_pos.le hpq hγ_iff.1 hae_R⟩

private lemma curveAction_prefix_eq_minimalAction
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t) {x y : M}
    {γ : ℝ → M} (hγ : IsActionAdmissibleOn I L γ 0 t) (h0 : γ 0 = x) (ht_eq : γ t = y)
    (hmin : curveAction I L γ 0 t = minimalAction I L t x y) {b : ℝ} (hb0 : 0 < b)
    (hbt : b ≤ t) :
    curveAction I L γ 0 b = minimalAction I L b x (γ b) := by
  have hsub1 : uIcc 0 b ⊆ uIcc 0 t := by
    rw [uIcc_of_le hb0.le, uIcc_of_le ht.le]; exact Icc_subset_Icc le_rfl hbt
  have hle := minimalAction_le_curveAction hL_cont hL_sup hb0.le
    (isActionAdmissibleOn_mono hγ hsub1) h0 rfl
  rcases hbt.eq_or_lt with rfl | hblt
  · rw [ht_eq, hmin]
  · have hsub2 : uIcc b t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hblt.le, uIcc_of_le ht.le]; exact Icc_subset_Icc hb0.le le_rfl
    have hadm2 : IsActionAdmissibleOn I L (fun s ↦ γ (s + b)) 0 (t - b) := by
      apply isActionAdmissibleOn_comp_add_right
      simpa [sub_add_cancel] using isActionAdmissibleOn_mono hγ hsub2
    have hle2 : minimalAction I L (t - b) (γ b) y ≤ curveAction I L γ b t := by
      have h := minimalAction_le_curveAction hL_cont hL_sup (sub_pos.2 hblt).le hadm2
        (congrArg γ (zero_add b)) ((congrArg γ (sub_add_cancel t b)).trans ht_eq)
      rwa [curveAction_comp_add_right, zero_add, sub_add_cancel] at h
    have hdp : minimalAction I L t x y ≤
        minimalAction I L b x (γ b) + minimalAction I L (t - b) (γ b) y := by
      have h := minimalAction_add_le hL_cont hL_sup hb0 (sub_pos.2 hblt) x y (γ b)
      rwa [add_sub_cancel] at h
    linarith [curveAction_split hb0.le hblt.le hγ]

private lemma curveAction_suffix_eq_minimalAction
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t) {x y : M}
    {γ : ℝ → M} (hγ : IsActionAdmissibleOn I L γ 0 t) (h0 : γ 0 = x) (ht_eq : γ t = y)
    (hmin : curveAction I L γ 0 t = minimalAction I L t x y) {a : ℝ} (ha0 : 0 ≤ a)
    (hat : a < t) :
    curveAction I L γ a t = minimalAction I L (t - a) (γ a) y := by
  have hsub2 : uIcc a t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hat.le, uIcc_of_le ht.le]; exact Icc_subset_Icc ha0 le_rfl
  have hadm2 : IsActionAdmissibleOn I L (fun s ↦ γ (s + a)) 0 (t - a) := by
    apply isActionAdmissibleOn_comp_add_right
    simpa [sub_add_cancel] using isActionAdmissibleOn_mono hγ hsub2
  have hle : minimalAction I L (t - a) (γ a) y ≤ curveAction I L γ a t := by
    have h := minimalAction_le_curveAction hL_cont hL_sup (sub_pos.2 hat).le hadm2
      (congrArg γ (zero_add a)) ((congrArg γ (sub_add_cancel t a)).trans ht_eq)
    rwa [curveAction_comp_add_right, zero_add, sub_add_cancel] at h
  rcases ha0.eq_or_lt with rfl | hapos
  · rwa [sub_zero, h0]
  · have hsub1 : uIcc 0 a ⊆ uIcc 0 t := by
      rw [uIcc_of_le hapos.le, uIcc_of_le ht.le]; exact Icc_subset_Icc le_rfl hat.le
    have hle1 := minimalAction_le_curveAction hL_cont hL_sup hapos.le
      (isActionAdmissibleOn_mono hγ hsub1) h0 rfl
    have hdp : minimalAction I L t x y ≤
        minimalAction I L a x (γ a) + minimalAction I L (t - a) (γ a) y := by
      have h := minimalAction_add_le hL_cont hL_sup hapos (sub_pos.2 hat) x y (γ a)
      rwa [add_sub_cancel] at h
    linarith [curveAction_split hapos.le hat.le hγ]

/-- **Lipschitz regularity of minimal-action minimizers.** On a compact finite-dimensional smooth
Riemannian manifold without boundary, for any continuous fiberwise convex superlinear Lagrangian
`L`, time `t > 0`, endpoints `x y : M`, and action-admissible curve `γ` joining `x` to `y` with
`curveAction I L γ 0 t = minimalAction I L t x y`, `γ` has essentially bounded speed and is
Lipschitz on `Icc 0 t`. -/
theorem lipschitz_of_minimizer_minimalAction {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t) {x y : M}
    {γ : ℝ → M} (hγ : IsActionAdmissibleOn I L γ 0 t) (h0 : γ 0 = x) (ht_eq : γ t = y)
    (hmin : curveAction I L γ 0 t = minimalAction I L t x y) :
    ∃ K : ℝ≥0, (∀ᵐ r ∂(volume.restrict (Icc 0 t)), ‖curveVelocity I γ r‖ ≤ (K : ℝ)) ∧
      LipschitzOnWith K γ (Icc 0 t) := by
  have ht2_pos : 0 < t / 2 := half_pos ht
  have ht2_le : t / 2 ≤ t := half_le_self ht.le
  obtain ⟨K_snd, hK_snd⟩ :=
    exists_lipschitzWith_minimalAction_snd hL_conv hL_cont hL_sup ht2_pos ht2_le
  obtain ⟨K_fst, hK_fst⟩ :=
    exists_lipschitzWith_minimalAction_fst hL_conv hL_cont hL_sup ht2_pos ht2_le
  obtain ⟨K_time, hK_time⟩ :=
    exists_lipschitzOnWith_minimalAction_time hL_conv hL_cont hL_sup ht2_pos ht2_le
  have hadm_right := isActionAdmissibleOn_mono hγ (by
    rw [uIcc_of_le ht2_le, uIcc_of_le ht.le]; exact Icc_subset_Icc ht2_pos.le le_rfl)
  have hadm_left := isActionAdmissibleOn_mono hγ (by
    rw [uIcc_of_le ht2_pos.le, uIcc_of_le ht.le]; exact Icc_subset_Icc le_rfl ht2_le)
  obtain ⟨R₂, hR₂_pos, hae₂, -⟩ :=
    ae_speed_and_lipschitz_of_subinterval_action_bound hL_cont hL_sup ht2_le K_snd.coe_nonneg
      hadm_right fun a b ha hab hb ↦ by
        have ha_pos : 0 < a := ht2_pos.trans_le ha
        have hb_pos : 0 < b := ha_pos.trans_le hab
        have hpa := curveAction_prefix_eq_minimalAction hL_cont hL_sup ht hγ h0 ht_eq hmin ha_pos
          (hab.trans hb)
        have hpb := curveAction_prefix_eq_minimalAction hL_cont hL_sup ht hγ h0 ht_eq hmin hb_pos hb
        have hsp := curveAction_split ha_pos.le hab (isActionAdmissibleOn_mono hγ (by
          rw [uIcc_of_le hb_pos.le, uIcc_of_le ht.le]; exact Icc_subset_Icc le_rfl hb))
        have hsnd := (hK_snd b ⟨ha.trans hab, hb⟩ x).dist_le_mul (γ b) (γ a)
        rw [Real.dist_eq, dist_comm (γ b) (γ a)] at hsnd
        have htm := (hK_time x (γ a)).dist_le_mul b ⟨ha.trans hab, hb⟩ a ⟨ha, hab.trans hb⟩
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)] at htm
        linarith [le_abs_self (minimalAction I L b x (γ b) - minimalAction I L b x (γ a)),
          le_abs_self (minimalAction I L b x (γ a) - minimalAction I L a x (γ a))]
  obtain ⟨R₁, hR₁_pos, hae₁, -⟩ :=
    ae_speed_and_lipschitz_of_subinterval_action_bound hL_cont hL_sup ht2_pos.le K_fst.coe_nonneg
      hadm_left fun a b ha hab hb ↦ by
        have hb_lt : b < t := hb.trans_lt (half_lt_self ht)
        have ha_lt : a < t := hab.trans_lt hb_lt
        have hsa := curveAction_suffix_eq_minimalAction hL_cont hL_sup ht hγ h0 ht_eq hmin ha ha_lt
        have hsb := curveAction_suffix_eq_minimalAction hL_cont hL_sup ht hγ h0 ht_eq hmin
          (ha.trans hab) hb_lt
        have hsp := curveAction_split hab hb_lt.le (isActionAdmissibleOn_mono hγ (by
          rw [uIcc_of_le ha_lt.le, uIcc_of_le ht.le]; exact Icc_subset_Icc ha le_rfl))
        have hta_mem : t - a ∈ Icc (t / 2) t := ⟨by linarith, by linarith⟩
        have htb_mem : t - b ∈ Icc (t / 2) t := ⟨by linarith, by linarith⟩
        have hfst := (hK_fst (t - a) hta_mem y).dist_le_mul (γ a) (γ b)
        rw [Real.dist_eq] at hfst
        have htm := (hK_time (γ b) y).dist_le_mul (t - a) hta_mem (t - b) htb_mem
        rw [Real.dist_eq, Real.dist_eq, show (t - a) - (t - b) = b - a by ring,
          abs_of_nonneg (sub_nonneg.2 hab)] at htm
        linarith [le_abs_self
            (minimalAction I L (t - a) (γ a) y - minimalAction I L (t - a) (γ b) y),
          le_abs_self
            (minimalAction I L (t - a) (γ b) y - minimalAction I L (t - b) (γ b) y)]
  let R : ℝ := max R₁ R₂
  have hR_nn : 0 ≤ R := hR₁_pos.le.trans (le_max_left _ _)
  have hae : ∀ᵐ r ∂(volume.restrict (Icc 0 t)), ‖curveVelocity I γ r‖ ≤ R := by
    rw [(Icc_union_Icc_eq_Icc ht2_pos.le ht2_le).symm, ae_restrict_union_iff]
    exact ⟨hae₁.mono fun _ hr ↦ hr.trans (le_max_left _ _),
      hae₂.mono fun _ hr ↦ hr.trans (le_max_right _ _)⟩
  refine ⟨R.toNNReal, ?_, lipschitzOnWith_of_ae_norm_curveVelocity_le hR_nn ht.le
    ((isActionAdmissibleOn_iff I).mp hγ).1 hae⟩
  simpa [Real.coe_toNNReal R hR_nn] using hae

/-- **Tonelli existence with Lipschitz regularity.** For a continuous fiberwise convex superlinear
Lagrangian `L` on a compact finite-dimensional smooth Riemannian manifold without boundary, and
for any `t > 0` and `x y : M`, there exist a curve `γ : ℝ → M` and `K : ℝ≥0` such that `γ` is
action-admissible and `K`-Lipschitz on `Icc 0 t`, joins `x` to `y`, and attains
`minimalAction I L t x y`. -/
theorem exists_lipschitz_minimizer_minimalAction {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t) (x y : M) :
    ∃ (γ : ℝ → M) (K : ℝ≥0), IsActionAdmissibleOn I L γ 0 t ∧
      LipschitzOnWith K γ (Icc 0 t) ∧ γ 0 = x ∧ γ t = y ∧
      curveAction I L γ 0 t = minimalAction I L t x y := by
  obtain ⟨γ, hγ, h0, ht_eq, hmin⟩ :=
    exists_minimizer_minimalAction hL_conv hL_cont hL_sup ht x y
  obtain ⟨K, -, hLip⟩ :=
    lipschitz_of_minimizer_minimalAction hL_conv hL_cont hL_sup ht hγ h0 ht_eq hmin
  exact ⟨γ, K, hγ, hLip, h0, ht_eq, hmin⟩

end MinimizerLipschitz

/-! ### Plateau reparametrization, chart mollification, and $C^1$ / $C^\infty$ action density -/

section PlateauHelpers

private def plateauMap (a b δ : ℝ) (s : ℝ) : ℝ :=
  max a (min b (a + ((b - a) / (b - a - 2 * δ)) * (s - (a + δ))))

private lemma plateauMap_mem_Icc {a b δ : ℝ} (hab : a ≤ b) (s : ℝ) :
    plateauMap a b δ s ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma plateauMap_of_le {a b δ s : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hδ4 : δ < (b - a) / 4) (hs : s ≤ a + δ) :
    plateauMap a b δ s = a := by
  unfold plateauMap
  have hm_pos : 0 < (b - a) / (b - a - 2 * δ) := div_pos (by linarith) (by linarith)
  have hle_a : a + ((b - a) / (b - a - 2 * δ)) * (s - (a + δ)) ≤ a := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm_pos.le (sub_nonpos.2 hs)]
  rw [min_eq_right (hle_a.trans hab.le), max_eq_left hle_a]

private lemma plateauMap_of_ge {a b δ s : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hδ4 : δ < (b - a) / 4) (hs : b - δ ≤ s) :
    plateauMap a b δ s = b := by
  unfold plateauMap
  have hden : 0 < b - a - 2 * δ := by linarith
  have hm_pos : 0 < (b - a) / (b - a - 2 * δ) := div_pos (by linarith) hden
  have hge_b : b ≤ a + ((b - a) / (b - a - 2 * δ)) * (s - (a + δ)) := by
    have h2 : b - a ≤ ((b - a) / (b - a - 2 * δ)) * (s - (a + δ)) := by
      calc b - a = ((b - a) / (b - a - 2 * δ)) * (b - a - 2 * δ) :=
            (div_mul_cancel₀ _ hden.ne').symm
        _ ≤ ((b - a) / (b - a - 2 * δ)) * (s - (a + δ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    linarith
  rw [min_eq_left hge_b, max_eq_right hab.le]

private lemma plateauMap_of_mem_Icc {a b δ s : ℝ} (hδ : 0 < δ)
    (hδ4 : δ < (b - a) / 4) (hs : s ∈ Icc (a + δ) (b - δ)) :
    plateauMap a b δ s = a + ((b - a) / (b - a - 2 * δ)) * (s - (a + δ)) := by
  unfold plateauMap
  have hden : 0 < b - a - 2 * δ := by linarith
  have hm_pos : 0 < (b - a) / (b - a - 2 * δ) := div_pos (by linarith) hden
  have hlo : a ≤ a + ((b - a) / (b - a - 2 * δ)) * (s - (a + δ)) := by
    nlinarith [mul_nonneg hm_pos.le (sub_nonneg.2 hs.1)]
  have hhi : a + ((b - a) / (b - a - 2 * δ)) * (s - (a + δ)) ≤ b := by
    have h2 : ((b - a) / (b - a - 2 * δ)) * (s - (a + δ)) ≤ b - a := by
      calc ((b - a) / (b - a - 2 * δ)) * (s - (a + δ))
          ≤ ((b - a) / (b - a - 2 * δ)) * (b - a - 2 * δ) :=
            mul_le_mul_of_nonneg_left (by linarith [hs.2]) hm_pos.le
        _ = b - a := div_mul_cancel₀ _ hden.ne'
    linarith
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma lipschitzWith_plateauMap {a b δ : ℝ} (hδ : 0 < δ)
    (hδ4 : δ < (b - a) / 4) :
    LipschitzWith (2 : ℝ≥0) (plateauMap a b δ) := by
  have hden : 0 < b - a - 2 * δ := by linarith
  have hm_nn : 0 ≤ (b - a) / (b - a - 2 * δ) := div_nonneg (by linarith) hden.le
  have hm_le : (b - a) / (b - a - 2 * δ) ≤ 2 := (div_le_iff₀ hden).2 (by linarith)
  have haff : LipschitzWith (2 : ℝ≥0)
      (fun s : ℝ ↦ a + ((b - a) / (b - a - 2 * δ)) * (s - (a + δ))) := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    rw [show (a + (b - a) / (b - a - 2 * δ) * (s₁ - (a + δ))) -
        (a + (b - a) / (b - a - 2 * δ) * (s₂ - (a + δ))) =
        ((b - a) / (b - a - 2 * δ)) * (s₁ - s₂) by ring, abs_mul, abs_of_nonneg hm_nn]
    exact mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)
  unfold plateauMap
  simpa [Function.comp_def] using
    ((LipschitzWith.id.const_max a).comp (LipschitzWith.id.const_min b)).comp haff

private lemma exists_lipschitzOnWith_of_contMDiffOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun s₀ hs₀ ↦ ?_
  obtain ⟨r, hr, C₁, -, hLip_symm⟩ := exists_lipschitzOnWith_extChartAt_symm (I := I) (γ s₀)
  have hwithin : ContMDiffWithinAt 𝓘(ℝ, ℝ) I 1 γ (Icc a b) s₀ := hγ s₀ hs₀
  have hsrc_mem : γ ⁻¹' (extChartAt I (γ s₀)).source ∈ 𝓝[Icc a b] s₀ :=
    hwithin.continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) (γ s₀))
  have hcd_w : ContDiffWithinAt ℝ 1 (extChartAt I (γ s₀) ∘ γ) (Icc a b) s₀ := by
    simpa [Function.comp_def] using (contMDiffWithinAt_iff.mp hwithin).2
  obtain ⟨C₂, U₁, hU₁, hLip_coord⟩ := hcd_w.exists_lipschitzOnWith (convex_Icc a b)
  have hU₂ : (extChartAt I (γ s₀) ∘ γ) ⁻¹' closedBall (extChartAt I (γ s₀) (γ s₀)) r ∈
      𝓝[Icc a b] s₀ :=
    hcd_w.continuousWithinAt.preimage_mem_nhdsWithin (closedBall_mem_nhds _ hr)
  let U : Set ℝ := U₁ ∩ (γ ⁻¹' (extChartAt I (γ s₀)).source ∩
    (extChartAt I (γ s₀) ∘ γ) ⁻¹' closedBall (extChartAt I (γ s₀) (γ s₀)) r)
  refine ⟨C₁ * C₂, U, Filter.inter_mem hU₁ (Filter.inter_mem hsrc_mem hU₂), ?_⟩
  have hcomp : LipschitzOnWith (C₁ * C₂)
      ((extChartAt I (γ s₀)).symm ∘ (extChartAt I (γ s₀) ∘ γ)) U :=
    hLip_symm.comp (hLip_coord.mono inter_subset_left) fun s hs ↦ hs.2.2
  intro s hs t ht
  have heq_s : ((extChartAt I (γ s₀)).symm ∘ (extChartAt I (γ s₀) ∘ γ)) s = γ s :=
    (extChartAt I (γ s₀)).left_inv hs.2.1
  have heq_t : ((extChartAt I (γ s₀)).symm ∘ (extChartAt I (γ s₀) ∘ γ)) t = γ t :=
    (extChartAt I (γ s₀)).left_inv ht.2.1
  rw [← heq_s, ← heq_t]
  exact hcomp hs ht

end PlateauHelpers

section SmoothActionDensity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Any curve `γ : ℝ → M` that is $C^1$ on `[a, b]` (`a ≤ b`) is Lipschitz and action-admissible
on `[a, b]` for every continuous Lagrangian `L`. -/
theorem isActionAdmissibleOn_of_contMDiffOn {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    IsActionAdmissibleOn I L γ a b := by
  obtain ⟨K, hLip⟩ := exists_lipschitzOnWith_of_contMDiffOn_Icc hγ
  exact isActionAdmissibleOn_of_lipschitzOnWith hL_cont hab hLip

private lemma exists_plateau_reparam_action_le
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    {γ : ℝ → M} {a b : ℝ} {K : ℝ≥0} (hab : a < b)
    (hLip : LipschitzOnWith K γ (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (b - a) / 4 ∧
      LipschitzOnWith (2 * K) (fun s ↦ γ (plateauMap a b δ s)) (Icc a b) ∧
      curveAction I L (fun s ↦ γ (plateauMap a b δ s)) a b ≤
        curveAction I L γ a b + ε := by
  have : Nonempty M := ⟨γ a⟩
  let δseq : ℕ → ℝ := fun k ↦ (b - a) / (8 * ((k : ℝ) + 1))
  have hδ_pos : ∀ k, 0 < δseq k := fun k ↦ div_pos (sub_pos.2 hab) (by positivity)
  have hδ_lt4 : ∀ k, δseq k < (b - a) / 4 := fun k ↦ by
    dsimp [δseq]
    exact div_lt_div_of_pos_left (sub_pos.2 hab) (by norm_num : (0 : ℝ) < 4)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδ_tendsto : Tendsto δseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((b - a) / 8) * ((k : ℝ) + 1)⁻¹) atTop
        (𝓝 (((b - a) / 8) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [mul_zero] at h1
    exact h1.congr fun k ↦ by dsimp [δseq]; field_simp
  let mseq : ℕ → ℝ := fun k ↦ (b - a) / (b - a - 2 * δseq k)
  have hm_pos : ∀ k, 0 < mseq k := fun k ↦ div_pos (sub_pos.2 hab) (by linarith [hδ_lt4 k])
  have hm_le2 : ∀ k, mseq k ≤ 2 := fun k ↦
    (div_le_iff₀ (by linarith [hδ_lt4 k])).2 (by linarith [hδ_lt4 k])
  have hm_tendsto : Tendsto mseq atTop (𝓝 1) := by
    have hden : Tendsto (fun k ↦ b - a - 2 * δseq k) atTop (𝓝 (b - a - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hδ_tendsto)
    have hdiv := (tendsto_const_nhds (x := b - a)).div hden (by linarith : b - a - 2 * 0 ≠ 0)
    simpa [mseq, Pi.div_def, div_self (sub_pos.2 hab).ne'] using hdiv
  have hLip_k : ∀ k, LipschitzOnWith (2 * K) (fun s ↦ γ (plateauMap a b (δseq k) s)) (Icc a b) :=
    fun k ↦ by
      rw [mul_comm (2 : ℝ≥0) K]
      exact hLip.comp ((lipschitzWith_plateauMap (hδ_pos k) (hδ_lt4 k)).lipschitzOnWith)
        fun s _ ↦ plateauMap_mem_Icc hab.le s
  obtain ⟨B, -, hB⟩ := exists_max_abs_tangentBundle_norm_le (I := I) hL_cont
    (r := 2 * (K : ℝ) + 1) (by positivity)
  have hγ_ac := ((isActionAdmissibleOn_iff I).mp
    (isActionAdmissibleOn_of_lipschitzOnWith hL_cont hab.le hLip)).1
  have hact_eq : ∀ k, curveAction I L (fun s ↦ γ (plateauMap a b (δseq k) s)) a b =
      δseq k * (L (TotalSpace.mk' E (γ a) 0) + L (TotalSpace.mk' E (γ b) 0)) +
        (mseq k)⁻¹ * ∫ u in a..b,
          L (TotalSpace.mk' E (γ u) (mseq k • curveVelocity I γ u)) := by
    intro k
    let δ := δseq k
    let m := mseq k
    let γk : ℝ → M := fun s ↦ γ (plateauMap a b δ s)
    have hadm_k := isActionAdmissibleOn_of_lipschitzOnWith hL_cont hab.le (hLip_k k)
    have haδ : a ≤ a + δ := by linarith [hδ_pos k]
    have hδb : a + δ ≤ b - δ := by linarith [hδ_lt4 k]
    have hbδ : b - δ ≤ b := by linarith [hδ_pos k]
    have hsp1 := curveAction_split haδ (hδb.trans hbδ) hadm_k
    have hsp2 := curveAction_split hδb hbδ (isActionAdmissibleOn_mono hadm_k (by
      rw [uIcc_of_le (hδb.trans hbδ), uIcc_of_le hab.le]; exact Icc_subset_Icc haδ le_rfl))
    have hleft : curveAction I L γk a (a + δ) = δ * L (TotalSpace.mk' E (γ a) 0) := by
      rw [curveAction_apply, intervalIntegral.integral_of_le haδ,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hae : ∀ᵐ s ∂(volume.restrict (Ioo a (a + δ))),
          L (curveVelocityLift I γk s) = L (TotalSpace.mk' E (γ a) 0) := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun s hs ↦ ?_
        have heq : γk =ᶠ[𝓝 s] fun _ ↦ γ a := by
          filter_upwards [Iio_mem_nhds hs.2] with r hr
          exact congrArg γ (plateauMap_of_le hab (hδ_pos k) (hδ_lt4 k) hr.le)
        rw [curveVelocityLift_eq_of_eventuallyEq heq, curveVelocityLift_apply, curveVelocity_const]
      rw [integral_congr_ae hae, setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [hδ_pos k]), smul_eq_mul]; ring
    have hright : curveAction I L γk (b - δ) b = δ * L (TotalSpace.mk' E (γ b) 0) := by
      rw [curveAction_apply, intervalIntegral.integral_of_le hbδ,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hae : ∀ᵐ s ∂(volume.restrict (Ioo (b - δ) b)),
          L (curveVelocityLift I γk s) = L (TotalSpace.mk' E (γ b) 0) := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun s hs ↦ ?_
        have heq : γk =ᶠ[𝓝 s] fun _ ↦ γ b := by
          filter_upwards [Ioi_mem_nhds hs.1] with r hr
          exact congrArg γ (plateauMap_of_ge hab (hδ_pos k) (hδ_lt4 k) hr.le)
        rw [curveVelocityLift_eq_of_eventuallyEq heq, curveVelocityLift_apply, curveVelocity_const]
      rw [integral_congr_ae hae, setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [hδ_pos k]), smul_eq_mul]; ring
    have hmid : curveAction I L γk (a + δ) (b - δ) =
        m⁻¹ * ∫ u in a..b, L (TotalSpace.mk' E (γ u) (m • curveVelocity I γ u)) := by
      let d₀ : ℝ := a - m * (a + δ)
      have hma : m * (a + δ) + d₀ = a := by dsimp [d₀]; ring
      have hmb : m * (b - δ) + d₀ = b := by
        have hden : b - a - 2 * δ ≠ 0 := by linarith [hδ_lt4 k]
        dsimp [d₀, m, mseq]
        calc (b - a) / (b - a - 2 * δ) * (b - δ) + (a - (b - a) / (b - a - 2 * δ) * (a + δ))
            = a + (b - a) / (b - a - 2 * δ) * (b - a - 2 * δ) := by ring
          _ = a + (b - a) := by rw [div_mul_cancel₀ _ hden]
          _ = b := by ring
      have hae_diff_mid : ∀ᵐ s ∂(volume.restrict (Ioo (a + δ) (b - δ))),
          MDifferentiableAt 𝓘(ℝ, ℝ) I γ (m * s + d₀) := by
        refine ae_comp_mul_add_Ioo (hm_pos k) (by linarith [hδ_lt4 k]) ?_
        rw [hma, hmb]
        exact hγ_ac.ae_mdifferentiableAt (I := I)
      rw [curveAction_apply]
      have hcongr : ∫ s in (a + δ)..(b - δ), L (curveVelocityLift I γk s) =
          ∫ s in (a + δ)..(b - δ),
            L (TotalSpace.mk' E (γ (m * s + d₀)) (m • curveVelocity I γ (m * s + d₀))) := by
        rw [intervalIntegral.integral_of_le hδb, intervalIntegral.integral_of_le hδb,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [hae_diff_mid, ae_restrict_mem measurableSet_Ioo] with s hmd hs
        have heq : γk =ᶠ[𝓝 s] fun r ↦ γ (m * r + d₀) := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          have hp := plateauMap_of_mem_Icc (hδ_pos k) (hδ_lt4 k) (Ioo_subset_Icc_self hr)
          exact congrArg γ (hp.trans (by dsimp [d₀]; ring))
        have hphi : HasDerivAt (fun r : ℝ ↦ m * r + d₀) m s := by
          simpa using ((hasDerivAt_id s).const_mul m).add_const d₀
        rw [curveVelocityLift_eq_of_eventuallyEq heq, curveVelocityLift_apply]
        exact congrArg (fun v ↦ L (TotalSpace.mk' E (γ (m * s + d₀)) v))
          (TauCeti.Manifold.curveVelocity_comp (φ := fun r ↦ m * r + d₀) hphi hmd)
      rw [hcongr, intervalIntegral.integral_comp_mul_add
        (fun u ↦ L (TotalSpace.mk' E (γ u) (m • curveVelocity I γ u))) (hm_pos k).ne' d₀,
        hma, hmb, smul_eq_mul]
    rw [hsp1, hsp2, hleft, hmid, hright]; ring
  have hint_lim : Tendsto (fun k ↦ ∫ u in a..b,
      L (TotalSpace.mk' E (γ u) (mseq k • curveVelocity I γ u))) atTop
      (𝓝 (curveAction I L γ a b)) := by
    rw [curveAction_apply]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun k ↦ ?_
      have hscale_cont : Continuous (fun z : TangentBundle I M ↦
          TotalSpace.mk' E z.proj (mseq k • z.2)) :=
        (TauCeti.VectorBundle.continuous_smul ℝ E (TangentSpace I)).comp
          (continuous_const.prodMk continuous_id)
      rw [uIoc_of_le hab.le]
      have hm_comp := (hL_cont.comp hscale_cont).comp_aestronglyMeasurable
        (hγ_ac.aestronglyMeasurable_curveVelocityLift (I := I))
      exact hm_comp.congr (Eventually.of_forall fun u ↦ by simp [curveVelocityLift_apply])
    · refine Eventually.of_forall fun k ↦ ?_
      rw [uIoc_of_le hab.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
          (hLip.ae_norm_curveVelocity_le (I := I))]
        with u hu hu_mem
      rw [Real.norm_eq_abs]
      refine hB _ ?_
      change ‖mseq k • curveVelocity I γ u‖ ≤ 2 * (K : ℝ) + 1
      rw [norm_smul, Real.norm_of_nonneg (hm_pos k).le]
      nlinarith [hu hu_mem, hm_le2 k, norm_nonneg (curveVelocity I γ u)]
    · rw [uIoc_of_le hab.le]
      refine Eventually.of_forall fun u _ ↦ ?_
      have hcont_u : Continuous (fun r : ℝ ↦
          L (TotalSpace.mk' E (γ u) (r • curveVelocity I γ u))) :=
        hL_cont.comp ((TauCeti.Manifold.contMDiff_totalSpaceMk (n := 0) (𝕜 := ℝ) (F := E)
          (E := TangentSpace I) (IB := I) (γ u)).continuous.comp
          (continuous_id.smul continuous_const))
      simpa [Function.comp_def, one_smul, curveVelocityLift_apply] using
        (hcont_u.tendsto 1).comp hm_tendsto
  have htot_lim : Tendsto (fun k ↦ curveAction I L (fun s ↦ γ (plateauMap a b (δseq k) s)) a b)
      atTop (𝓝 (curveAction I L γ a b)) := by
    have h := (hδ_tendsto.mul_const
        (L (TotalSpace.mk' E (γ a) 0) + L (TotalSpace.mk' E (γ b) 0))).add
      ((hm_tendsto.inv₀ one_ne_zero).mul hint_lim)
    simp only [zero_mul, zero_add, inv_one, one_mul] at h
    exact h.congr fun k ↦ (hact_eq k).symm
  obtain ⟨k, hk⟩ := (htot_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨δseq k, hδ_pos k, hδ_lt4 k, hLip_k k, hk.le⟩

private lemma exists_smooth_plateau_chart_approx
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    {γ : ℝ → M} {a b : ℝ} {K : ℝ≥0} (hab : a < b)
    (hLip : LipschitzOnWith K γ (Icc a b)) {p : M} {r_E : ℝ} {C₁ C₂ : ℝ≥0}
    (hr_E : 0 < r_E)
    (hsrc : ∀ s ∈ Icc a b, γ s ∈ (extChartAt I p).source)
    (hLip_φ : LipschitzOnWith C₁ (extChartAt I p) (γ '' Icc a b))
    (hball : ∀ s ∈ Icc a b, extChartAt I p (γ s) ∈ ball (extChartAt I p p) (r_E / 2))
    (htgt : closedBall (extChartAt I p p) r_E ⊆ (extChartAt I p).target)
    (hLip_symm : LipschitzOnWith C₂ (extChartAt I p).symm (closedBall (extChartAt I p p) r_E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : ℝ → M) (δ₀ : ℝ), 0 < δ₀ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ σ ∧
      (∀ s ≤ a + δ₀, σ s = γ a) ∧
      (∀ s ≥ b - δ₀, σ s = γ b) ∧
      curveAction I L σ a b ≤ curveAction I L γ a b + ε := by
  have : Nonempty M := ⟨p⟩
  obtain ⟨δ, hδ_pos, hδ_lt4, -, hact_δ⟩ :=
    exists_plateau_reparam_action_le hL_cont hab hLip (half_pos hε)
  let γ_δ : ℝ → M := fun s ↦ γ (plateauMap a b δ s)
  let φ := extChartAt I p
  let c₀ : E := φ p
  let K_z : ℝ≥0 := C₁ * (K * 2)
  let z_δ : ℝ → E := fun s ↦ φ (γ_δ s)
  have hz_lip : LipschitzWith K_z z_δ := by
    rw [← lipschitzOnWith_univ]
    have hτ_lip : LipschitzOnWith (K * 2) γ_δ univ :=
      hLip.comp (lipschitzWith_plateauMap hδ_pos hδ_lt4).lipschitzOnWith
        fun s _ ↦ plateauMap_mem_Icc hab.le s
    exact hLip_φ.comp hτ_lip fun s _ ↦ ⟨plateauMap a b δ s, plateauMap_mem_Icc hab.le s, rfl⟩
  have hz_ball : ∀ s : ℝ, dist (z_δ s) c₀ ≤ r_E / 2 := fun s ↦
    (mem_ball.1 (hball (plateauMap a b δ s) (plateauMap_mem_Icc hab.le s))).le
  have hz_left : ∀ s ≤ a + δ, z_δ s = φ (γ a) := fun s hs ↦
    congrArg (φ ∘ γ) (plateauMap_of_le hab hδ_pos hδ_lt4 hs)
  have hz_right : ∀ s ≥ b - δ, z_δ s = φ (γ b) := fun s hs ↦
    congrArg (φ ∘ γ) (plateauMap_of_ge hab hδ_pos hδ_lt4 hs)
  let R₀ : ℝ := min (δ / 2) ((r_E / 2) / ((K_z : ℝ) + 1))
  have hR₀_pos : 0 < R₀ := lt_min (half_pos hδ_pos) (div_pos (half_pos hr_E) (by positivity))
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun n ↦ ContDiffBump.shrinking hR₀_pos n
  have hρ_le_R₀ : ∀ n, (ρ n).rOut ≤ R₀ := fun n ↦ by
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_self hR₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hρ_rOut : ∀ n, (ρ n).rOut ≤ δ / 2 := fun n ↦ (hρ_le_R₀ n).trans (min_le_left _ _)
  have hρ_tendsto : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hR₀_pos
  let w : ℕ → ℝ → E := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] z_δ
  have hw_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (w n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (L := lsmul ℝ ℝ)
      (ρ n).contDiff_normed hz_lip.continuous.locallyIntegrable
  have hw_lip : ∀ n, LipschitzWith K_z (w n) := fun n ↦ hz_lip.normed_convolution (ρ n)
  have hw_ball : ∀ n s, w n s ∈ closedBall c₀ r_E := by
    intro n s
    have hd_conv : dist (w n s) (z_δ s) ≤ r_E / 2 := by
      refine (ρ n).dist_normed_convolution_le hz_lip.continuous.aestronglyMeasurable fun r hr ↦ ?_
      calc dist (z_δ r) (z_δ s) ≤ (K_z : ℝ) * dist r s := hz_lip.dist_le_mul r s
        _ ≤ ((K_z : ℝ) + 1) * (ρ n).rOut := by
            have hrs : dist r s ≤ (ρ n).rOut := (mem_ball.1 hr).le
            nlinarith [dist_nonneg (x := r) (y := s), K_z.coe_nonneg]
        _ ≤ ((K_z : ℝ) + 1) * ((r_E / 2) / ((K_z : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left ((hρ_le_R₀ n).trans (min_le_right _ _)) (by positivity)
        _ = r_E / 2 := mul_div_cancel₀ _ (by positivity)
    rw [mem_closedBall]
    calc dist (w n s) c₀ ≤ dist (w n s) (z_δ s) + dist (z_δ s) c₀ := dist_triangle _ _ _
      _ ≤ r_E / 2 + r_E / 2 := add_le_add hd_conv (hz_ball s)
      _ = r_E := add_halves _
  have hw_in_tgt : ∀ n s, w n s ∈ φ.target := fun n s ↦ htgt (hw_ball n s)
  have hw_left : ∀ n, ∀ s ≤ a + δ / 2, w n s = φ (γ a) := fun n s hs ↦ by
    have hs_eq : z_δ s = φ (γ a) := hz_left s (by linarith)
    rw [← hs_eq]
    refine (ρ n).normed_convolution_eq_right fun r hr ↦ ?_
    rw [Real.ball_eq_Ioo] at hr
    rw [hz_left r (by linarith [hr.2, hρ_rOut n]), hs_eq]
  have hw_right : ∀ n, ∀ s ≥ b - δ / 2, w n s = φ (γ b) := fun n s hs ↦ by
    have hs_eq : z_δ s = φ (γ b) := hz_right s (by linarith)
    rw [← hs_eq]
    refine (ρ n).normed_convolution_eq_right fun r hr ↦ ?_
    rw [Real.ball_eq_Ioo] at hr
    rw [hz_right r (by linarith [hr.1, hρ_rOut n]), hs_eq]
  let σ : ℕ → ℝ → M := fun n ↦ φ.symm ∘ w n
  have hσ_smooth : ∀ n, ContMDiff 𝓘(ℝ, ℝ) I ∞ (σ n) := fun n s ↦
    ((contMDiffOn_extChartAt_symm p (w n s) (hw_in_tgt n s)).contMDiffAt
      (extChartAt_target_mem_nhds' (hw_in_tgt n s))).comp s
      (contMDiff_iff_contDiff.mpr (hw_smooth n) s)
  have hσ_lip : ∀ n, LipschitzOnWith (C₂ * K_z) (σ n) (Icc a b) := fun n ↦
    hLip_symm.comp (hw_lip n).lipschitzOnWith fun s _ ↦ hw_ball n s
  have hw_tendsto : ∀ s, Tendsto (fun n ↦ w n s) atTop (𝓝 (z_δ s)) := fun s ↦
    ContDiffBump.convolution_tendsto_right_of_continuous hρ_tendsto hz_lip.continuous s
  have hderiv_tendsto : ∀ᵐ s ∂volume, Tendsto (fun n ↦ deriv (w n) s) atTop (𝓝 (deriv z_δ s)) := by
    have hweak : HasWeakFDerivOn volume ⊤ z_δ (fderiv ℝ z_δ) :=
      hz_lip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
    have hloc : LocallyIntegrable (fderiv ℝ z_δ) volume := by
      simpa [locallyIntegrableOn_univ] using hweak.locallyIntegrableOn_deriv
    have hfd_eq : ∀ n s, fderiv ℝ (w n) s =
        ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ z_δ) s := fun n s ↦ by
      have hfd := hweak.fderiv_convolution_right hz_lip.continuous.locallyIntegrable hloc
        ((ρ n).normed volume) (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed s
        (fun _ _ ↦ trivial)
      rwa [convolution_flip (L := lsmul ℝ ℝ), convolution_flip (L := lsmul ℝ ℝ)] at hfd
    have hae_fd := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (K := 2) hρ_tendsto
      (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hR₀_pos n).le) hloc
    filter_upwards [hae_fd] with s hs
    have h1 := ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous.tendsto _).comp hs
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
    rw [deriv, hfd_eq n s]
  have hz_ae_diff : ∀ᵐ s ∂volume, DifferentiableAt ℝ z_δ s := by
    simpa using hz_lip.locallyLipschitz.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ
  obtain ⟨B, -, hB⟩ := exists_max_abs_tangentBundle_norm_le (I := I) hL_cont
    (r := ((C₂ * K_z : ℝ≥0) : ℝ)) (C₂ * K_z).coe_nonneg
  have hact_lim : Tendsto (fun n ↦ curveAction I L (σ n) a b) atTop
      (𝓝 (curveAction I L γ_δ a b)) := by
    rw [curveAction_apply]
    simp_rw [curveAction_apply]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hadm_n := isActionAdmissibleOn_of_lipschitzOnWith hL_cont hab.le (hσ_lip n)
      rw [uIoc_of_le hab.le]
      exact ((isActionAdmissibleOn_iff I).mp hadm_n).2.1.aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ ?_
      rw [uIoc_of_le hab.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
        ((hσ_lip n).ae_norm_curveVelocity_le (I := I))] with s hs hs_mem
      rw [Real.norm_eq_abs, curveVelocityLift_apply]; exact hB _ (hs hs_mem)
    · rw [uIoc_of_le hab.le]
      filter_upwards [hderiv_tendsto, hz_ae_diff] with s hds hzs _
      let Ψ : TangentBundle 𝓘(ℝ, E) E → TangentBundle I M := tangentMap 𝓘(ℝ, E) I φ.symm
      have hz_tgt : z_δ s ∈ φ.target :=
        htgt (closedBall_subset_closedBall (half_le_self hr_E.le) (hz_ball s))
      have hφ_at : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (z_δ s) :=
        (contMDiffOn_extChartAt_symm p (z_δ s) hz_tgt).contMDiffAt
          (extChartAt_target_mem_nhds' hz_tgt)
      have hΨ_cont : ContinuousAt Ψ (TotalSpace.mk' E (z_δ s) (deriv z_δ s)) :=
        hφ_at.continuousAt_tangentMap (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
      have hlift_n : ∀ n, curveVelocityLift I (σ n) s =
          Ψ (TotalSpace.mk' E (w n s) (deriv (w n) s)) := fun n ↦ by
        have hφ_md : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (w n s) :=
          ((contMDiffOn_extChartAt_symm p (w n s) (hw_in_tgt n s)).contMDiffAt
            (extChartAt_target_mem_nhds' (hw_in_tgt n s))).mdifferentiableAt
            (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0)
        have hw_hd := ((hw_smooth n).differentiable (by simp) s).hasDerivAt
        rw [curveVelocityLift_apply]
        exact congrArg (TotalSpace.mk' E (φ.symm (w n s)))
          (hφ_md.curveVelocity_comp_mfderiv hw_hd)
      have hlift_z : curveVelocityLift I γ_δ s =
          Ψ (TotalSpace.mk' E (z_δ s) (deriv z_δ s)) := by
        have hγ_eq : γ_δ = φ.symm ∘ z_δ :=
          funext fun r ↦ (φ.left_inv (hsrc _ (plateauMap_mem_Icc hab.le r))).symm
        rw [hγ_eq, curveVelocityLift_apply]
        exact congrArg (TotalSpace.mk' E (φ.symm (z_δ s)))
          ((hφ_at.mdifferentiableAt (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0)).curveVelocity_comp_mfderiv
            hzs.hasDerivAt)
      have hmk_tendsto : Tendsto
          (fun n ↦ (TotalSpace.mk' E (w n s) (deriv (w n) s) : TangentBundle 𝓘(ℝ, E) E)) atTop
          (𝓝 (TotalSpace.mk' E (z_δ s) (deriv z_δ s) : TangentBundle 𝓘(ℝ, E) E)) := by
        have hhomeo := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous
        have hprod : Tendsto (fun n ↦ ((w n s, deriv (w n) s) : ModelProd E E)) atTop
            (𝓝 (z_δ s, deriv z_δ s)) := (hw_tendsto s).prodMk_nhds hds
        have hsymm_eq : ∀ q : ModelProd E E,
            (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm q =
              (TotalSpace.mk' E q.1 q.2 : TangentBundle 𝓘(ℝ, E) E) :=
          fun q ↦ Bundle.TotalSpace.ext (by simp [tangentBundleModelSpaceHomeomorph_coe_symm])
            (by simp [tangentBundleModelSpaceHomeomorph_coe_symm]; rfl)
        have hcomp_t := (hhomeo.tendsto (z_δ s, deriv z_δ s)).comp hprod
        rw [hsymm_eq] at hcomp_t
        exact hcomp_t.congr fun n ↦ hsymm_eq (w n s, deriv (w n) s)
      rw [hlift_z]
      exact ((hL_cont.continuousAt.comp hΨ_cont).tendsto.comp hmk_tendsto).congr
        fun n ↦ congrArg L (hlift_n n).symm
  obtain ⟨n, hn⟩ :=
    (hact_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))).exists
  refine ⟨σ n, δ / 2, half_pos hδ_pos, hσ_smooth n,
    fun s hs ↦ by
      dsimp [σ, Function.comp_def]; rw [hw_left n s hs]
      exact φ.left_inv (hsrc a (left_mem_Icc.2 hab.le)),
    fun s hs ↦ by
      dsimp [σ, Function.comp_def]; rw [hw_right n s hs]
      exact φ.left_inv (hsrc b (right_mem_Icc.2 hab.le)),
    by linarith⟩

private lemma glue_smooth_plateau_curves
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    {σ₁ σ₂ : ℝ → M} {a b c δ₁ δ₂ : ℝ} (hab : a < b) (hbc : b < c)
    (hσ₁ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ₁) (hσ₂ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ₂)
    (hδ : 0 < δ₁ ∧ 0 < δ₂)
    (h₁_left : ∀ s ≤ a + δ₁, σ₁ s = σ₁ a) (h₁_right : ∀ s ≥ b - δ₁, σ₁ s = σ₁ b)
    (h₂_left : ∀ s ≤ b + δ₂, σ₂ s = σ₁ b) (h₂_right : ∀ s ≥ c - δ₂, σ₂ s = σ₂ c) :
    let σ : ℝ → M := fun s ↦ if s ≤ b then σ₁ s else σ₂ s
    ContMDiff 𝓘(ℝ, ℝ) I ∞ σ ∧
      (∀ s ≤ a + min δ₁ ((b - a) / 2), σ s = σ₁ a) ∧
      (∀ s ≥ c - min δ₂ ((c - b) / 2), σ s = σ₂ c) ∧
      curveAction I L σ a c = curveAction I L σ₁ a b + curveAction I L σ₂ b c := by
  intro σ
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := fun s₀ ↦ by
    by_cases hs₀ : s₀ < b + δ₂
    · refine (hσ₁ s₀).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs₀] with s hs
      dsimp [σ]; split_ifs with hsb
      · rfl
      · rw [h₂_left s hs.le, h₁_right s (by linarith [hδ.1])]
    · refine (hσ₂ s₀).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by linarith [hδ.1, hδ.2] : b - δ₁ < s₀)] with s hs
      dsimp [σ]; split_ifs with hsb
      · rw [h₁_right s hs.le, (h₂_left s (by linarith [hδ.2])).symm]
      · rfl
  have hadm₁ := isActionAdmissibleOn_of_contMDiffOn hL_cont hab.le
    ((hσ₁.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contMDiffOn)
  have hadm₂ := isActionAdmissibleOn_of_contMDiffOn hL_cont hbc.le
    ((hσ₂.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contMDiffOn)
  refine ⟨hσ_smooth, ?_, ?_,
    curveAction_piecewise hab.le hbc.le hadm₁ hadm₂ (h₂_left b (by linarith [hδ.2])).symm⟩
  · intro s hs
    dsimp [σ]; split_ifs with hsb
    · exact h₁_left s (by linarith [min_le_left δ₁ ((b - a) / 2)])
    · exfalso; linarith [min_le_right δ₁ ((b - a) / 2)]
  · intro s hs
    dsimp [σ]; split_ifs with hsb
    · exfalso; linarith [min_le_right δ₂ ((c - b) / 2)]
    · exact h₂_right s (by linarith [min_le_left δ₂ ((c - b) / 2)])

private lemma exists_contMDiff_curveAction_le_add
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    {γ : ℝ → M} {t : ℝ} {K : ℝ≥0} (ht : 0 < t)
    (hLip : LipschitzOnWith K γ (Icc 0 t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ σ ∧ σ 0 = γ 0 ∧ σ t = γ t ∧
      curveAction I L σ 0 t ≤ curveAction I L γ 0 t + ε := by
  have hchart_at : ∀ p : M, ∃ (r_M r_E : ℝ) (C₁ C₂ : ℝ≥0),
      0 < r_M ∧ 0 < r_E ∧ closedBall p r_M ⊆ (extChartAt I p).source ∧
      LipschitzOnWith C₁ (extChartAt I p) (closedBall p r_M) ∧
      (∀ q ∈ ball p r_M, extChartAt I p q ∈ ball (extChartAt I p p) (r_E / 2)) ∧
      closedBall (extChartAt I p p) r_E ⊆ (extChartAt I p).target ∧
      LipschitzOnWith C₂ (extChartAt I p).symm (closedBall (extChartAt I p p) r_E) := fun p ↦ by
    obtain ⟨r₁, hr₁, C₁, hsrc₁, hLip₁⟩ := exists_lipschitzOnWith_extChartAt (I := I) p
    obtain ⟨r₂, hr₂, C₂, htgt₂, hLip₂⟩ := exists_lipschitzOnWith_extChartAt_symm (I := I) p
    let r_M : ℝ := min r₁ ((r₂ / 2) / ((C₁ : ℝ) + 1))
    refine ⟨r_M, r₂, C₁, C₂, lt_min hr₁ (div_pos (half_pos hr₂) (by positivity)), hr₂,
      (closedBall_subset_closedBall (min_le_left _ _)).trans (by rwa [extChartAt_source]),
      hLip₁.mono (closedBall_subset_closedBall (min_le_left _ _)), fun q hq ↦ ?_, htgt₂, hLip₂⟩
    rw [mem_ball] at hq ⊢
    calc dist (extChartAt I p q) (extChartAt I p p)
        ≤ (C₁ : ℝ) * dist q p := hLip₁.dist_le_mul q
            (mem_closedBall.2 (hq.le.trans (min_le_left _ _))) p (mem_closedBall_self hr₁.le)
      _ < ((C₁ : ℝ) + 1) * r_M := by nlinarith [dist_nonneg (x := q) (y := p), C₁.coe_nonneg]
      _ ≤ ((C₁ : ℝ) + 1) * ((r₂ / 2) / ((C₁ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = r₂ / 2 := mul_div_cancel₀ _ (by positivity)
  choose r_M r_E C₁ C₂ hr_M hr_E hsrc_p hLip1_p hball_p htgt_p hLip2_p using hchart_at
  have hK_img : IsCompact (γ '' Icc 0 t) := isCompact_Icc.image_of_continuousOn hLip.continuousOn
  obtain ⟨F, -, hF_cover⟩ := hK_img.elim_nhds_subcover (fun p ↦ ball p (r_M p / 2))
    fun p _ ↦ ball_mem_nhds p (half_pos (hr_M p))
  have hF_ne : F.Nonempty := by
    obtain ⟨p, hpF, -⟩ := mem_iUnion₂.1 (hF_cover ⟨0, left_mem_Icc.2 ht.le, rfl⟩)
    exact ⟨p, hpF⟩
  let r_min : ℝ := F.inf' hF_ne (fun p ↦ r_M p / 2)
  have hr_min : 0 < r_min := (Finset.lt_inf'_iff hF_ne).2 fun p _ ↦ half_pos (hr_M p)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((K : ℝ) * t) / r_min)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hmesh : (K : ℝ) * (t / (N : ℝ)) < r_min := by
    have h1 : ((K : ℝ) * t) / r_min < (N : ℝ) := hN₀.trans_le (Nat.cast_le.2 (Nat.le_succ N₀))
    rw [div_lt_iff₀ hr_min] at h1
    rw [← mul_div_assoc, div_lt_iff₀ hN_real]; linarith
  let s_pt : ℕ → ℝ := fun k ↦ (k : ℝ) * (t / (N : ℝ))
  have hs_lt : ∀ k < N, s_pt k < s_pt (k + 1) := fun k _ ↦
    mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) (div_pos ht hN_real)
  have hs_sub : ∀ k < N, Icc (s_pt k) (s_pt (k + 1)) ⊆ Icc 0 t := fun k hk r hr ↦ by
    refine ⟨le_trans (by positivity) hr.1, hr.2.trans ?_⟩
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    calc ((k + 1 : ℕ) : ℝ) * (t / (N : ℝ)) ≤ (N : ℝ) * (t / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (div_nonneg ht.le hN_real.le)
      _ = t := mul_div_cancel₀ t hN_real.ne'
  have hpiece : ∀ k < N, ∃ (σ : ℝ → M) (δ : ℝ), 0 < δ ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ σ ∧
      (∀ s ≤ s_pt k + δ, σ s = γ (s_pt k)) ∧ (∀ s ≥ s_pt (k + 1) - δ, σ s = γ (s_pt (k + 1))) ∧
      curveAction I L σ (s_pt k) (s_pt (k + 1)) ≤
        curveAction I L γ (s_pt k) (s_pt (k + 1)) + ε / (N : ℝ) := fun k hk ↦ by
    have hsk_mem : s_pt k ∈ Icc 0 t := hs_sub k hk (left_mem_Icc.2 (hs_lt k hk).le)
    obtain ⟨p, hpF, hp_ball⟩ := mem_iUnion₂.1 (hF_cover ⟨s_pt k, hsk_mem, rfl⟩)
    have hsub_ball : ∀ s ∈ Icc (s_pt k) (s_pt (k + 1)), γ s ∈ ball p (r_M p) := fun s hs ↦ by
      have hd1 : dist (γ s) (γ (s_pt k)) ≤ (K : ℝ) * (t / (N : ℝ)) := by
        have hlen : dist s (s_pt k) ≤ t / (N : ℝ) := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
          have : ((k + 1 : ℕ) : ℝ) * (t / (N : ℝ)) - (k : ℝ) * (t / (N : ℝ)) = t / (N : ℝ) := by
            push_cast; ring
          linarith [hs.2]
        exact (hLip.dist_le_mul s (hs_sub k hk hs) (s_pt k) hsk_mem).trans
          (mul_le_mul_of_nonneg_left hlen K.coe_nonneg)
      have hd2 := hd1.trans_lt (hmesh.trans_le (Finset.inf'_le _ hpF))
      rw [mem_ball] at hp_ball ⊢
      calc dist (γ s) p ≤ dist (γ s) (γ (s_pt k)) + dist (γ (s_pt k)) p := dist_triangle _ _ _
        _ < r_M p / 2 + r_M p / 2 := add_lt_add hd2 hp_ball
        _ = r_M p := add_halves _
    exact exists_smooth_plateau_chart_approx hL_cont (hs_lt k hk) (hLip.mono (hs_sub k hk))
      (hr_E p) (fun s hs ↦ hsrc_p p (ball_subset_closedBall (hsub_ball s hs)))
      ((hLip1_p p).mono (by rintro _ ⟨s, hs, rfl⟩; exact ball_subset_closedBall (hsub_ball s hs)))
      (fun s hs ↦ hball_p p _ (hsub_ball s hs)) (htgt_p p) (hLip2_p p) (div_pos hε hN_real)
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ N → ∃ (σ : ℝ → M) (δ : ℝ), 0 < δ ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ σ ∧
      (∀ s ≤ 0 + δ, σ s = γ 0) ∧ (∀ s ≥ s_pt m - δ, σ s = γ (s_pt m)) ∧
      curveAction I L σ 0 (s_pt m) ≤ curveAction I L γ 0 (s_pt m) + (m : ℝ) * (ε / (N : ℝ)) := by
    intro m hm1 hmN
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · obtain ⟨σ, δ, hδ, hsm, hl, hr, hact⟩ := hpiece 0 hmN
        have hs0 : s_pt 0 = 0 := by simp [s_pt]
        rw [hs0] at hl hact
        exact ⟨σ, δ, hδ, hsm, hl, hr, by simpa using hact⟩
      · obtain ⟨σ₁, δ₁, hδ₁, hsm₁, hl₁, hr₁, hact₁⟩ := ih hk_pos (Nat.le_of_succ_le hmN)
        obtain ⟨σ₂, δ₂, hδ₂, hsm₂, hl₂, hr₂, hact₂⟩ := hpiece k hmN
        have h0k : 0 < s_pt k := mul_pos (Nat.cast_pos.2 hk_pos) (div_pos ht hN_real)
        have hkk1 : s_pt k < s_pt (k + 1) := hs_lt k hmN
        have h10 : σ₁ 0 = γ 0 := hl₁ 0 (by linarith)
        have h1k : σ₁ (s_pt k) = γ (s_pt k) := hr₁ (s_pt k) (by linarith)
        have h2k1 : σ₂ (s_pt (k + 1)) = γ (s_pt (k + 1)) := hr₂ (s_pt (k + 1)) (by linarith)
        have hglue := glue_smooth_plateau_curves hL_cont h0k hkk1 hsm₁ hsm₂ ⟨hδ₁, hδ₂⟩
          (fun s hs ↦ (hl₁ s hs).trans h10.symm) (fun s hs ↦ (hr₁ s hs).trans h1k.symm)
          (fun s hs ↦ (hl₂ s hs).trans h1k.symm) (fun s hs ↦ (hr₂ s hs).trans h2k1.symm)
        have hγ_adm_0k1 := isActionAdmissibleOn_of_lipschitzOnWith hL_cont (h0k.trans hkk1).le
          (hLip.mono fun r hr ↦ ⟨hr.1, hr.2.trans (hs_sub k hmN (right_mem_Icc.2 hkk1.le)).2⟩)
        have hsp_γ := curveAction_split h0k.le hkk1.le hγ_adm_0k1
        refine ⟨fun s ↦ if s ≤ s_pt k then σ₁ s else σ₂ s,
          min (min δ₁ (s_pt k / 2)) (min δ₂ ((s_pt (k + 1) - s_pt k) / 2)),
          by positivity, hglue.1, ?_, ?_, ?_⟩
        · intro s hs
          refine (hglue.2.1 s ?_).trans h10
          rw [sub_zero]
          linarith [min_le_left (min δ₁ (s_pt k / 2)) (min δ₂ ((s_pt (k + 1) - s_pt k) / 2))]
        · intro s hs
          refine (hglue.2.2.1 s ?_).trans h2k1
          linarith [min_le_right (min δ₁ (s_pt k / 2)) (min δ₂ ((s_pt (k + 1) - s_pt k) / 2))]
        · rw [hglue.2.2.2, hsp_γ]; push_cast; linarith
  obtain ⟨σ, δ, hδ, hσ_sm, hσ_0, hσ_N, hσ_act⟩ := hind N hN_pos le_rfl
  have hsN : s_pt N = t := mul_div_cancel₀ t hN_real.ne'
  rw [hsN] at hσ_N hσ_act
  rw [mul_div_cancel₀ _ hN_real.ne'] at hσ_act
  exact ⟨σ, hσ_sm, hσ_0 0 (by linarith), hσ_N t (by linarith), hσ_act⟩

/-- **Smooth ($C^\infty$) curve density for `Dynamics.minimalAction`.** On a compact
finite-dimensional smooth Riemannian manifold without boundary, for a continuous fiberwise convex
superlinear Lagrangian `L`, time `t > 0`, and endpoints `x y : M`, `minimalAction I L t x y`
coincides with the infimum of `curveAction I L γ 0 t` over globally $C^\infty$ curves `γ : ℝ → M`
joining `x` to `y`. -/
theorem minimalAction_eq_sInf_contMDiff {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t) (x y : M) :
    minimalAction I L t x y =
      sInf {a : ℝ | ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
        γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t} := by
  let S_sm : Set ℝ := {a : ℝ | ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
    γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t}
  have hsub : S_sm ⊆ {a : ℝ | ∃ γ : ℝ → M, IsActionAdmissibleOn I L γ 0 t ∧
      γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t} := by
    rintro _ ⟨γ, hγ, h0, ht_eq, rfl⟩
    exact ⟨γ, isActionAdmissibleOn_of_contMDiffOn hL_cont ht.le
      ((hγ.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contMDiffOn), h0, ht_eq, rfl⟩
  obtain ⟨γ_min, K, -, hLip_min, h0_min, ht_min, hact_min⟩ :=
    exists_lipschitz_minimizer_minimalAction hL_conv hL_cont hL_sup ht x y
  have hS_ne : S_sm.Nonempty := by
    obtain ⟨σ, hσ_sm, hσ0, hσt, -⟩ :=
      exists_contMDiff_curveAction_le_add hL_cont ht hLip_min one_pos
    exact ⟨curveAction I L σ 0 t, σ, hσ_sm, hσ0.trans h0_min, hσt.trans ht_min, rfl⟩
  have hS_bdd : BddBelow S_sm := (bddBelow_curveAction_set hL_cont hL_sup ht.le x y).mono hsub
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rw [minimalAction_apply]
    exact csInf_le_csInf (bddBelow_curveAction_set hL_cont hL_sup ht.le x y) hS_ne hsub
  · obtain ⟨σ, hσ_sm, hσ0, hσt, hσ_le⟩ :=
      exists_contMDiff_curveAction_le_add hL_cont ht hLip_min hε
    exact (csInf_le hS_bdd ⟨σ, hσ_sm, hσ0.trans h0_min, hσt.trans ht_min, rfl⟩).trans
      (hact_min ▸ hσ_le)

/-- **$C^1$ curve density for `Dynamics.minimalAction`.** On a compact finite-dimensional smooth
Riemannian manifold without boundary, for a continuous fiberwise convex superlinear Lagrangian
`L`, time `t > 0`, and endpoints `x y : M`, `minimalAction I L t x y` coincides with the infimum
of `curveAction I L γ 0 t` over curves `γ : ℝ → M` that are $C^1$ on `Icc 0 t` and join `x` to
`y`. -/
theorem minimalAction_eq_sInf_contMDiffOn {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t) (x y : M) :
    minimalAction I L t x y =
      sInf {a : ℝ | ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 t) ∧
        γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t} := by
  let S_c1 : Set ℝ := {a : ℝ | ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 t) ∧
    γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t}
  let S_sm : Set ℝ := {a : ℝ | ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
    γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t}
  have hsub_sm_c1 : S_sm ⊆ S_c1 := by
    rintro _ ⟨γ, hγ, h0, ht_eq, rfl⟩
    exact ⟨γ, (hγ.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contMDiffOn, h0, ht_eq, rfl⟩
  have hsub_c1_adm : S_c1 ⊆ {a : ℝ | ∃ γ : ℝ → M, IsActionAdmissibleOn I L γ 0 t ∧
      γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t} := by
    rintro _ ⟨γ, hγ, h0, ht_eq, rfl⟩
    exact ⟨γ, isActionAdmissibleOn_of_contMDiffOn hL_cont ht.le hγ, h0, ht_eq, rfl⟩
  obtain ⟨γ_min, K, -, hLip_min, h0_min, ht_min, -⟩ :=
    exists_lipschitz_minimizer_minimalAction hL_conv hL_cont hL_sup ht x y
  obtain ⟨σ, hσ_sm, hσ0, hσt, -⟩ :=
    exists_contMDiff_curveAction_le_add hL_cont ht hLip_min one_pos
  have hS_sm_ne : S_sm.Nonempty :=
    ⟨curveAction I L σ 0 t, σ, hσ_sm, hσ0.trans h0_min, hσt.trans ht_min, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [minimalAction_apply]
    exact csInf_le_csInf (bddBelow_curveAction_set hL_cont hL_sup ht.le x y)
      (hS_sm_ne.mono hsub_sm_c1) hsub_c1_adm
  · rw [minimalAction_eq_sInf_contMDiff hL_conv hL_cont hL_sup ht x y]
    exact csInf_le_csInf
      ((bddBelow_curveAction_set hL_cont hL_sup ht.le x y).mono hsub_c1_adm)
      hS_sm_ne hsub_sm_c1

end SmoothActionDensity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma fderiv_fderiv_quartic_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (w : F) :
    fderiv ℝ (fderiv ℝ (fun u : F ↦ (1 / 4 : ℝ) * ‖u‖ ^ 4)) 0 w w = 0 := by
  have hfd1 : fderiv ℝ (fun u : F ↦ (1 / 4 : ℝ) * ‖u‖ ^ 4) =
      fun u : F ↦ ‖u‖ ^ 2 • innerSL ℝ u := by
    funext u; ext z
    have hns : HasFDerivAt (fun u : F ↦ ‖u‖ ^ 2) (2 • innerSL ℝ u) u := by
      have hd : DifferentiableAt ℝ (fun u : F ↦ ‖u‖ ^ 2) u := differentiableAt_id.norm_sq ℝ
      simpa [fderiv_norm_sq_apply] using hd.hasFDerivAt
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ‖u‖ ^ 2) (‖u‖ ^ 2) := by
      simpa using hasDerivAt_pow 2 (‖u‖ ^ 2)
    have hsq := ((hp.comp_hasFDerivAt u hns).const_mul (1 / 4 : ℝ))
    have heq : (fun u : F ↦ (1 / 4 : ℝ) * ‖u‖ ^ 4) =
        fun y ↦ (1 / 4 : ℝ) * ((fun r : ℝ ↦ r ^ 2) ∘ fun u : F ↦ ‖u‖ ^ 2) y := by
      funext y; dsimp; ring
    rw [heq, hsq.fderiv]
    simp only [smul_apply, smul_eq_mul]; ring
  rw [hfd1]
  have hns0 : HasFDerivAt (fun u : F ↦ ‖u‖ ^ 2) (0 : F →L[ℝ] ℝ) (0 : F) := by
    have hd : DifferentiableAt ℝ (fun u : F ↦ ‖u‖ ^ 2) (0 : F) := differentiableAt_id.norm_sq ℝ
    simpa [fderiv_norm_sq_apply] using hd.hasFDerivAt
  have hd2 := HasFDerivAt.fun_smul hns0 ((innerSL ℝ (E := F)).hasFDerivAt (x := (0 : F)))
  rw [hd2.fderiv]
  simp

/-- Concrete non-vacuity witness on the unit circle `Metric.sphere (0 : ℂ) 1`: the kinetic
Lagrangian `L(z) = (1 / 2) * ‖z.2‖ ^ 2` is a bundle Tonelli Lagrangian (whereas the zero
Lagrangian is not), admits a Lipschitz action minimizer, and its `minimalAction` coincides with
the infima over $C^1$ and $C^\infty$ curves. -/
theorem witness_circle_smoothAction :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : RiemannianBundle fun x : M ↦ TangentSpace (𝓡 1) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M) (_ : CompactSpace M)
      (L : TangentBundle (𝓡 1) M → ℝ) (x₀ : M),
      IsBundleTonelliLagrangian (𝓡 1) L ∧
      ¬ IsBundleTonelliLagrangian (𝓡 1) (fun _ : TangentBundle (𝓡 1) M ↦ (0 : ℝ)) ∧
      (∃ (γ : ℝ → M) (K : ℝ≥0), IsActionAdmissibleOn (𝓡 1) L γ 0 1 ∧
        LipschitzOnWith K γ (Icc 0 1) ∧ γ 0 = x₀ ∧ γ 1 = x₀ ∧
        curveAction (𝓡 1) L γ 0 1 = minimalAction (𝓡 1) L 1 x₀ x₀) ∧
      minimalAction (𝓡 1) L 1 x₀ x₀ =
        sInf {a : ℝ | ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) 1 γ (Icc 0 1) ∧
          γ 0 = x₀ ∧ γ 1 = x₀ ∧ a = curveAction (𝓡 1) L γ 0 1} ∧
      minimalAction (𝓡 1) L 1 x₀ x₀ =
        sInf {a : ℝ | ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ ∧
          γ 0 = x₀ ∧ γ 1 = x₀ ∧ a = curveAction (𝓡 1) L γ 0 1} := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (IsConnected.isPreconnected (isConnected_sphere hrank (0 : ℂ) zero_le_one))
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hBdl : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le
      (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ω)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 1) (n := (⊤ : ℕ∞))
    (F := EuclideanSpace ℝ (Fin 1)) (V := fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x)
  let : MetricSpace (Metric.sphere (0 : ℂ) 1) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (Metric.sphere (0 : ℂ) 1)
  let x₀ : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  have : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨x₀⟩
  let L : TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hTon : IsBundleTonelliLagrangian (𝓡 1) L := isBundleTonelliLagrangian_kinetic
  exact ⟨Metric.sphere (0 : ℂ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    hBdl, inferInstance, inferInstance, L, x₀, hTon, not_isBundleTonelliLagrangian_zero,
    exists_lipschitz_minimizer_minimalAction hTon.isFiberConvex hTon.continuous
      hTon.isFiberSuperlinear one_pos x₀ x₀,
    minimalAction_eq_sInf_contMDiffOn hTon.isFiberConvex hTon.continuous
      hTon.isFiberSuperlinear one_pos x₀ x₀,
    minimalAction_eq_sInf_contMDiff hTon.isFiberConvex hTon.continuous
      hTon.isFiberSuperlinear one_pos x₀ x₀⟩

/-- **Sharpness of positive-definite vertical Hessian**: on `M = ℝ`, the quartic Lagrangian
`L(z) = (1 / 4) * ‖z.2‖ ^ 4` is $C^\infty$, fiberwise superlinear, and strictly convex on every
tangent fiber, yet fails `IsBundleTonelliLagrangian` because its vertical Hessian vanishes at
`v = 0`. -/
theorem not_isBundleTonelliLagrangian_quartic_real :
    let L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z.2‖ ^ 4
    ContMDiff (𝓘(ℝ, ℝ).tangent) 𝓘(ℝ) ∞ L ∧
      IsFiberSuperlinearLagrangian 𝓘(ℝ, ℝ) L ∧
      (∀ x : ℝ, StrictConvexOn ℝ Set.univ
        (fun u : TangentSpace 𝓘(ℝ, ℝ) x ↦ L (TotalSpace.mk' ℝ x u))) ∧
      ¬ IsBundleTonelliLagrangian 𝓘(ℝ, ℝ) L := by
  intro L
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hinner : ContMDiff (𝓘(ℝ, ℝ).tangent) 𝓘(ℝ) ∞
        (fun z : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦
          @inner ℝ (TangentSpace 𝓘(ℝ, ℝ) z.proj) _ z.2 z.2) :=
      ContMDiff.inner_bundle (IM := 𝓘(ℝ, ℝ).tangent) (IB := 𝓘(ℝ, ℝ)) (F := ℝ)
        (E := TangentSpace 𝓘(ℝ, ℝ)) (b := TotalSpace.proj) (v := fun z ↦ z.2)
        (w := fun z ↦ z.2) contMDiff_id contMDiff_id
    have heq : L = fun z ↦ (1 / 4 : ℝ) *
        (@inner ℝ (TangentSpace 𝓘(ℝ, ℝ) z.proj) _ z.2 z.2) ^ 2 := by
      ext z; dsimp [L]; rw [real_inner_self_eq_norm_sq]; ring
    exact heq ▸ contMDiff_const.mul (hinner.pow 2)
  · refine fun K ↦ ⟨max 1 (4 * max K 0 + 1), lt_of_lt_of_le one_pos (le_max_left _ _),
      fun z hz ↦ ?_⟩
    have hv1 : 1 ≤ ‖z.2‖ := (le_max_left _ _).trans hz
    have hvK : 4 * max K 0 + 1 ≤ ‖z.2‖ := (le_max_right _ _).trans hz
    have hcube : 1 ≤ ‖z.2‖ ^ 2 := by nlinarith
    have h4 : 4 * max K 0 * ‖z.2‖ ≤ ‖z.2‖ ^ 4 := by
      calc 4 * max K 0 * ‖z.2‖ ≤ ‖z.2‖ * ‖z.2‖ := by nlinarith [le_max_right K 0]
        _ ≤ ‖z.2‖ * (‖z.2‖ * ‖z.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
        _ = ‖z.2‖ ^ 4 := by ring
    dsimp [L]; nlinarith [le_max_left K 0, norm_nonneg z.2]
  · intro x
    let F := TangentSpace 𝓘(ℝ, ℝ) x
    refine ⟨convex_univ, fun u₁ _ u₂ _ hu₁₂ a b ha hb hab ↦ ?_⟩
    have hsq2 : (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) ^ 2 ≤ a * ‖u₁‖ ^ 4 + b * ‖u₂‖ ^ 4 := by
      have : a * ‖u₁‖ ^ 4 + b * ‖u₂‖ ^ 4 - (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) ^ 2 =
          a * b * (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) ^ 2 := by
        rw [← one_mul (a * ‖u₁‖ ^ 4 + b * ‖u₂‖ ^ 4), ← hab]; ring
      nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2))]
    have hstrict : ‖a • u₁ + b • u₂‖ ^ 2 < a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
      have hexp : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - ‖a • u₁ + b • u₂‖ ^ 2 =
          a * b * ‖u₁ - u₂‖ ^ 2 := by
        have h1 : ‖a • u₁ + b • u₂‖ ^ 2 =
            a ^ 2 * ‖u₁‖ ^ 2 + 2 * a * b * @inner ℝ F _ u₁ u₂ + b ^ 2 * ‖u₂‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq (a • u₁ + b • u₂), inner_add_left, inner_add_right,
            inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_comm u₂ u₁,
            real_inner_self_eq_norm_sq u₁, real_inner_self_eq_norm_sq u₂]
          ring
        have h2 : ‖u₁ - u₂‖ ^ 2 = ‖u₁‖ ^ 2 - 2 * @inner ℝ F _ u₁ u₂ + ‖u₂‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq (u₁ - u₂), inner_sub_left, inner_sub_right,
            inner_sub_right, real_inner_comm u₂ u₁, real_inner_self_eq_norm_sq u₁,
            real_inner_self_eq_norm_sq u₂]
          ring
        rw [h1, h2, show a ^ 2 = a * (1 - b) by rw [← hab]; ring,
          show b ^ 2 = b * (1 - a) by rw [← hab]; ring]
        ring
      have hpos : 0 < a * b * ‖u₁ - u₂‖ ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu₁₂)))
      linarith
    have hlt4 : (‖a • u₁ + b • u₂‖ ^ 2) ^ 2 < (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) ^ 2 :=
      sq_lt_sq' (by nlinarith [sq_nonneg ‖a • u₁ + b • u₂‖]) hstrict
    dsimp only [L]; simp only [smul_eq_mul]; nlinarith
  · intro hTon
    let e := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)).continuousLinearEquivAt ℝ (0 : ℝ)
      (FiberBundle.mem_baseSet_trivializationAt' (0 : ℝ))
    have hw₀ : e.symm (1 : ℝ) ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr one_ne_zero
    have hpos := hTon.pos_hessian (0 : ℝ) 0 (e.symm 1) hw₀
    have hzero := fderiv_fderiv_quartic_zero (e.symm 1)
    exact (hzero ▸ hpos).false

end Witnesses

end Dynamics

end
