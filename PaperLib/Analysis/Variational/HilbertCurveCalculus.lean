/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SqrtDissipation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Infinite-Dimensional Hilbert Curve Calculus, AC Comparison, and Hessian Chain Rules

This module develops fundamental theorem of calculus (FTC) and Bochner absolute continuity results
for Lipschitz and locally Lipschitz curves valued in arbitrary (possibly infinite-dimensional) real
Hilbert spaces `H` under standard Lean axioms, together with scalar AC integral comparison,
inner-product calculus, and second-order Hessian chain rules along Lipschitz curves:

1. **Infinite-dimensional Hilbert Lipschitz FTC and AC extraction** (without `[FiniteDimensional]`):
   given `a ≤ b` and `LipschitzOnWith K γ (Set.Icc a b)` (`γ : ℝ → H`), clamping `γ` via
   `Set.projIcc a b hab`, restricting to the closed separable Hilbert subspace spanned by
   rational-time samples, building a countable `HilbertBasis` via Gram–Schmidt orthonormalization,
   applying scalar FTC to each coordinate `t ↦ ⟪b i, γ̃ t⟫_ℝ`, and bounding coordinate derivatives
   via Bessel's inequality yields a Bochner velocity `v ∈ L¹([a, b]; H)` with `‖v t‖ ≤ K`,
   establishing `ODE.IsAbsolutelyContinuousOn γ a b`, `HasDerivAt γ (deriv γ t) t` almost
   everywhere, `IntervalIntegrable (deriv γ) volume a b`, `∫ s in a..b, deriv γ s = γ b - γ a`,
   and `‖deriv γ t‖ ≤ K` almost everywhere. The same full suite extends to `LocallyLipschitzOn`
   curves on sets containing `Set.Icc a b` via compact Lipschitz extraction.
2. **Scalar AC monotonicity and integral comparison**:
   `ODE.IsAbsolutelyContinuousOn.le_add_integral_of_ae_deriv_le` (`φ b ≤ φ a + ∫ s in a..b, g s`
   when `deriv φ ≤ g` a.e.), `ODE.IsAbsolutelyContinuousOn.antitoneOn_of_ae_deriv_nonpos` on
   `Set.Icc a b`, and its local half-line extension `ODE.antitoneOn_Ici_of_ae_deriv_nonpos` on
   `Set.Ici t₀`.
3. **Hilbert AC inner-product, potential, and Hessian gradient-composition calculus**:
   `ODE.isAbsolutelyContinuousOn_inner`, `ODE.ae_hasDerivAt_inner`, and
   `ODE.integral_inner_deriv_add_eq_sub` for pairs of AC curves;
   `ODE.isAbsolutelyContinuousOn_comp_contDiff`,
   `ODE.ae_hasDerivAt_comp_hasGradientAt`, and `ODE.integral_inner_gradient_deriv_eq_sub` for
   `C¹` scalar potentials along AC curves; and
   `ContDiff.isAbsolutelyContinuousOn_gradient_comp_of_lipschitzOnWith`,
   `ContDiff.ae_hasDerivAt_gradient_comp_of_lipschitzOnWith`,
   `ContDiff.integral_hessianOperator_deriv_eq_sub_of_lipschitzOnWith`, and
   `HasDerivAt.comp_gradient_hessian` for the `C²` gradient-Hessian composition `t ↦ ∇ f (x t)`
   along Lipschitz curves in infinite-dimensional Hilbert spaces.
4. **Infinite-dimensional witnesses**:
   explicit non-differentiable Lipschitz curves in `lp (fun _ : ℕ ↦ ℝ) 2` witnessing the
   infinite-dimensional FTC, AC inner-product identity, `C¹` potential chain rule, and `C²`
   gradient-Hessian composition (`ODE.exists_lp_two_lipschitz_nonSmooth_curve_ftc`,
   `ODE.exists_hilbert_inner_product_ac_witness`).

## Main declarations

* `LipschitzOnWith.isAbsolutelyContinuousOn_hilbert`,
  `LipschitzOnWith.ae_hasDerivAt_deriv_hilbert`,
  `LipschitzOnWith.intervalIntegrable_deriv_hilbert`,
  `LipschitzOnWith.integral_deriv_eq_sub_hilbert`,
  `LipschitzOnWith.ae_norm_deriv_le_hilbert`.
* `LocallyLipschitzOn.exists_lipschitzOnWith_Icc`,
  `LocallyLipschitzOn.isAbsolutelyContinuousOn_hilbert`,
  `LocallyLipschitzOn.intervalIntegrable_deriv_hilbert`,
  `LocallyLipschitzOn.integral_deriv_eq_sub_hilbert`,
  `LocallyLipschitzOn.ae_hasDerivAt_deriv_hilbert`.
* `ODE.IsAbsolutelyContinuousOn.le_add_integral_of_ae_deriv_le`,
  `ODE.IsAbsolutelyContinuousOn.antitoneOn_of_ae_deriv_nonpos`,
  `ODE.antitoneOn_Ici_of_ae_deriv_nonpos`.
* `ODE.isAbsolutelyContinuousOn_inner`, `ODE.ae_hasDerivAt_inner`,
  `ODE.integral_inner_deriv_add_eq_sub`,
  `ODE.isAbsolutelyContinuousOn_comp_contDiff`, `ODE.ae_hasDerivAt_comp_hasGradientAt`,
  `ODE.integral_inner_gradient_deriv_eq_sub`,
  `HasDerivAt.comp_gradient_hessian`,
  `ContDiff.isAbsolutelyContinuousOn_gradient_comp_of_lipschitzOnWith`,
  `ContDiff.ae_hasDerivAt_gradient_comp_of_lipschitzOnWith`,
  `ContDiff.integral_hessianOperator_deriv_eq_sub_of_lipschitzOnWith`.
* `ODE.exists_lp_two_lipschitz_nonSmooth_curve_ftc`,
  `ODE.exists_hilbert_inner_product_ac_witness`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped Gradient NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Infinite-Dimensional Hilbert Lipschitz FTC and AC Extraction -/

section HilbertLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Helper: right-sided difference quotient tends to the derivative `v` at `t`. -/
private lemma tendsto_right_slope {γ : ℝ → H} {v : H} {t : ℝ} (hγ : HasDerivAt γ v t) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t)) (𝓝[>] 0) (𝓝 v) := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp hγ
  have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [add_zero] using (tendsto_const_nhds (x := t)).add h0,
      eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦
        ne_of_gt (lt_add_of_pos_right t hh)⟩
  exact (h1.comp h2).congr fun h ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left]

/-- Every Lipschitz curve `γ : ℝ → H` on `[a, b]` (`a ≤ b`) valued in a real Hilbert space
`H` (not necessarily finite-dimensional) is Bochner-integral absolutely continuous on `[a, b]`,
i.e. satisfies `ODE.IsAbsolutelyContinuousOn γ a b`. -/
theorem LipschitzOnWith.isAbsolutelyContinuousOn_hilbert {γ : ℝ → H} {K : ℝ≥0} {a b : ℝ}
    (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ODE.IsAbsolutelyContinuousOn γ a b := by
  classical
  let γc : ℝ → H := fun t ↦ γ (Set.projIcc a b hab t)
  have hγc_lip : LipschitzWith K γc := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    calc dist (γc s) (γc t)
        ≤ K * dist (Set.projIcc a b hab s) (Set.projIcc a b hab t) :=
          hγ.to_restrict.dist_le_mul _ _
      _ ≤ K * (1 * dist s t) := by
          gcongr
          exact (LipschitzWith.projIcc hab).dist_le_mul s t
      _ = K * dist s t := by rw [one_mul]
  have hγc_eq : ∀ t ∈ Icc a b, γc t = γ t := fun t ht ↦ by
    simp only [γc, Set.projIcc_of_mem hab ht]
  let f : ℕ → H := fun n ↦ γc (Denumerable.ofNat ℚ n : ℝ)
  let M : Submodule ℝ H := (Submodule.span ℝ (Set.range f)).topologicalClosure
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have hγc_mem : ∀ t : ℝ, γc t ∈ M := by
    intro t
    have ht_clos : t ∈ closure (Set.range fun n : ℕ ↦ ((Denumerable.ofNat ℚ n : ℚ) : ℝ)) := by
      have hrange : (Set.range fun n : ℕ ↦ ((Denumerable.ofNat ℚ n : ℚ) : ℝ)) =
          Set.range ((↑) : ℚ → ℝ) := by
        ext x; simp only [Set.mem_range]
        constructor
        · rintro ⟨n, rfl⟩; exact ⟨Denumerable.ofNat ℚ n, rfl⟩
        · rintro ⟨q, rfl⟩
          exact ⟨Denumerable.eqv ℚ q,
            congrArg ((↑) : ℚ → ℝ) ((Denumerable.eqv ℚ).symm_apply_apply q)⟩
      rw [hrange, Rat.denseRange_cast.closure_eq]
      exact mem_univ t
    have hmem_clos : γc t ∈ closure (Set.range f) := by
      have himg : γc '' Set.range (fun n : ℕ ↦ ((Denumerable.ofNat ℚ n : ℚ) : ℝ)) =
          Set.range f := by
        ext y; simp [f]
      rw [← himg]
      exact mem_closure_image hγc_lip.continuous.continuousAt ht_clos
    exact closure_minimal
      (Set.range_subset_iff.mpr fun n ↦ Submodule.le_topologicalClosure _
        (Submodule.subset_span (Set.mem_range_self n))) hM_closed hmem_clos
  let γcM : ℝ → M := fun t ↦ ⟨γc t, hγc_mem t⟩
  have hγcM_lip : LipschitzWith K γcM := hγc_lip.subtype_mk hγc_mem
  let fM : ℕ → M := fun n ↦ ⟨f n, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self n))⟩
  let ι := {n : ℕ // gramSchmidtNormed ℝ fM n ≠ 0}
  let u : ι → M := fun i ↦ gramSchmidtNormed ℝ fM i.1
  have hu_ortho : Orthonormal ℝ u := gramSchmidtNormed_orthonormal' fM
  have hu_dense : (⊤ : Submodule ℝ M) ≤ (Submodule.span ℝ (Set.range u)).topologicalClosure := by
    have hspan_u : Submodule.span ℝ (Set.range u) =
        Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ fM)) := by
      refine le_antisymm ?_ ?_
      · exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ Set.mem_range_self i.1)
      · rw [Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        by_cases hn : gramSchmidtNormed ℝ fM n = 0
        · rw [hn]; exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
    have hspan_fM : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range fM) := by
      rw [hspan_u, span_gramSchmidtNormed_range, span_gramSchmidt]
    rw [hspan_fM]
    intro x _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hx_clos : (x : H) ∈ closure (Submodule.span ℝ (Set.range f) : Set H) := by
      change (x : H) ∈ (M : Set H)
      exact x.2
    obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx_clos ε hε
    have hmap_span : Submodule.span ℝ (Set.range f) =
        (Submodule.span ℝ (Set.range fM)).map M.subtype := by
      rw [Submodule.map_span]
      congr 1
      ext z; simp [fM]
    rw [hmap_span, SetLike.mem_coe, Submodule.mem_map] at hy_span
    obtain ⟨z, hz_span, hz_eq⟩ := hy_span
    have hz_eq' : (z : H) = y := hz_eq
    exact ⟨z, hz_span, by simpa only [Subtype.dist_eq, hz_eq'] using hy_dist⟩
  let hb : HilbertBasis ι ℝ M := HilbertBasis.mk hu_ortho hu_dense
  let φ : ι → ℝ → ℝ := fun i t ↦ ⟪hb i, γcM t⟫_ℝ
  have hφ_lip : ∀ i : ι, LipschitzWith K (φ i) := fun i ↦ by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.dist_eq, ← inner_sub_right]
    calc |⟪hb i, γcM s - γcM t⟫_ℝ|
        ≤ ‖hb i‖ * ‖γcM s - γcM t‖ := abs_real_inner_le_norm _ _
      _ = 1 * dist (γcM s) (γcM t) := by rw [hb.orthonormal.norm_eq_one i, dist_eq_norm]
      _ = dist (γcM s) (γcM t) := one_mul _
      _ ≤ K * dist s t := hγcM_lip.dist_le_mul s t
  have hae_diff : ∀ᵐ t ∂volume, ∀ i : ι, DifferentiableAt ℝ (φ i) t :=
    ae_all_iff.mpr fun i ↦ (hφ_lip i).ae_differentiableAt_real
  let S_diff : Set ℝ := {t : ℝ | ∀ i : ι, DifferentiableAt ℝ (φ i) t}
  have hS_diff_ae : ∀ᵐ t ∂volume, t ∈ S_diff := hae_diff
  have hfin_bessel : ∀ t ∈ S_diff, ∀ s : Finset ι, ∑ i ∈ s, (deriv (φ i) t) ^ 2 ≤ (K : ℝ) ^ 2 := by
    intro t ht s
    let q : ℝ → M := fun h ↦ h⁻¹ • (γcM (t + h) - γcM t)
    have hlim_i : ∀ i : ι, Tendsto (fun h : ℝ ↦ ‖⟪hb i, q h⟫_ℝ‖ ^ 2) (𝓝[>] 0)
        (𝓝 ((deriv (φ i) t) ^ 2)) := fun i ↦ by
      have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ i (t + h) - φ i t)) (𝓝[>] 0)
          (𝓝 (deriv (φ i) t)) := by
        simpa [smul_eq_mul] using tendsto_right_slope (ht i).hasDerivAt
      have heq : (fun h : ℝ ↦ ‖⟪hb i, q h⟫_ℝ‖ ^ 2) =
          fun h : ℝ ↦ (h⁻¹ * (φ i (t + h) - φ i t)) ^ 2 := by
        ext h
        simp only [q, φ, inner_smul_right, inner_sub_right, Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact hslope.pow 2
    have hlim_sum : Tendsto (fun h : ℝ ↦ ∑ i ∈ s, ‖⟪hb i, q h⟫_ℝ‖ ^ 2) (𝓝[>] 0)
        (𝓝 (∑ i ∈ s, (deriv (φ i) t) ^ 2)) :=
      tendsto_finsetSum s fun i _ ↦ hlim_i i
    refine le_of_tendsto hlim_sum ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hq_norm : ‖q h‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
      have hnorm : ‖q h‖ ≤ K := by
        dsimp only [q]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, ← dist_eq_norm]
        have hdist := hγcM_lip.dist_le_mul (t + h) t
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh] at hdist
        calc h⁻¹ * dist (γcM (t + h)) (γcM t) ≤ h⁻¹ * ((K : ℝ) * h) :=
              mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hh.le)
          _ = K := by field_simp [hh.ne']
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact (hb.orthonormal.sum_inner_products_le (q h)).trans hq_norm
  have hmemℓp : ∀ t ∈ S_diff, Memℓp (fun i : ι ↦ deriv (φ i) t) 2 := by
    intro t ht
    refine memℓp_gen' (C := (K : ℝ) ^ 2) fun s ↦ ?_
    simpa [Real.norm_eq_abs, sq_abs] using hfin_bessel t ht s
  let vM : ℝ → M := fun t ↦ if ht : t ∈ S_diff then
    hb.repr.symm ⟨fun i ↦ deriv (φ i) t, hmemℓp t ht⟩ else 0
  let s_N : ℕ → Finset ι := fun N ↦
    (Finset.range N).subtype (fun n ↦ gramSchmidtNormed ℝ fM n ≠ 0)
  have hs_N_tendsto : Tendsto s_N atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro F
    rw [Filter.eventually_atTop]
    refine ⟨F.sup (fun i ↦ i.1 + 1), fun N hN i hi ↦ ?_⟩
    dsimp only [s_N]
    rw [Finset.mem_subtype, Finset.mem_range]
    have hle : i.1 + 1 ≤ F.sup (fun j ↦ j.1 + 1) := Finset.le_sup (f := fun j : ι ↦ j.1 + 1) hi
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i.1) (hle.trans hN)
  let vM_N : ℕ → ℝ → M := fun N t ↦ ∑ i ∈ s_N N, deriv (φ i) t • hb i
  have hvM_N_meas : ∀ N : ℕ, AEStronglyMeasurable (vM_N N) volume := fun N ↦ by
    refine StronglyMeasurable.aestronglyMeasurable ?_
    refine Finset.stronglyMeasurable_fun_sum (s_N N) fun i _ ↦ ?_
    exact (measurable_deriv (φ i)).stronglyMeasurable.smul_const (hb i)
  have hvM_lim : ∀ᵐ t ∂volume, Tendsto (fun N ↦ vM_N N t) atTop (𝓝 (vM t)) := by
    filter_upwards [hS_diff_ae] with t ht
    let c : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ deriv (φ i) t, hmemℓp t ht⟩
    have hsum : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, c i • hb i) atTop (𝓝 (hb.repr.symm c)) :=
      hb.hasSum_repr_symm c
    have hcomp : Tendsto (fun N ↦ ∑ i ∈ s_N N, c i • hb i) atTop (𝓝 (hb.repr.symm c)) :=
      hsum.comp hs_N_tendsto
    simpa only [vM, dite_eq_left ht, vM_N, c] using hcomp
  have hvM_meas : AEStronglyMeasurable vM volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hvM_N_meas hvM_lim
  have hvM_norm : ∀ t : ℝ, ‖vM t‖ ≤ K := by
    intro t
    by_cases ht : t ∈ S_diff
    · simp only [vM, dite_eq_left ht]
      let c : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ deriv (φ i) t, hmemℓp t ht⟩
      change ‖hb.repr.symm c‖ ≤ K
      rw [hb.repr.symm.norm_map]
      have hsq : ‖c‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, lp.inner_eq_tsum]
        refine (lp.summable_inner c c).tsum_le_of_sum_le fun s ↦ ?_
        simpa [c, real_inner_self_eq_norm_sq, sq] using hfin_bessel t ht s
      exact le_of_sq_le_sq hsq K.coe_nonneg
    · simp only [vM, dite_eq_right ht, norm_zero]
      exact K.coe_nonneg
  have hvM_int : IntervalIntegrable vM volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact Integrable.of_bound hvM_meas.restrict (K : ℝ) (ae_of_all _ hvM_norm)
  let v : ℝ → H := fun t ↦ (vM t : H)
  have hv_int : IntervalIntegrable v volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact M.subtypeL.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hvM_int)
  refine ⟨v, hv_int, fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2
  have hvM_at : IntervalIntegrable vM volume a t := hvM_int.mono_set hsub
  have hM_eq : ∫ s in a..t, vM s = γcM t - γcM a := by
    apply hb.repr.injective
    ext i
    have hinner_comm := (innerSL ℝ (hb i)).intervalIntegral_comp_comm hvM_at
    simp only [innerSL_apply_apply] at hinner_comm
    rw [hb.repr_apply_apply, hb.repr_apply_apply, ← hinner_comm]
    have hae_coord : ∀ᵐ s ∂volume.restrict (uIoc a t), ⟪hb i, vM s⟫_ℝ = deriv (φ i) s := by
      filter_upwards [ae_mono (Measure.restrict_le_self) hS_diff_ae] with s hs
      simp only [vM, dite_eq_left hs, ← hb.repr_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    have hcongr : ∫ s in a..t, ⟪hb i, vM s⟫_ℝ = ∫ s in a..t, deriv (φ i) s :=
      intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mp hae_coord)
    have hftc : ∫ s in a..t, deriv (φ i) s = φ i t - φ i a :=
      ((hφ_lip i).lipschitzOnWith
        (s := uIcc a t)).absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [hcongr, hftc, inner_sub_right]
  have hH_eq : ∫ s in a..t, v s = γc t - γc a := by
    have hcomm := M.subtypeL.intervalIntegral_comp_comm hvM_at
    change ∫ s in a..t, M.subtypeL (vM s) = γc t - γc a
    rw [hcomm, hM_eq]
    rfl
  rw [hH_eq, hγc_eq t ht, hγc_eq a (left_mem_Icc.mpr hab), add_sub_cancel]

/-- Every Lipschitz curve `γ : ℝ → H` on `[a, b]` (`a ≤ b`) valued in a real Hilbert space `H`
satisfies `HasDerivAt γ (deriv γ t) t` almost everywhere on `Set.Icc a b`. -/
theorem LipschitzOnWith.ae_hasDerivAt_deriv_hilbert {γ : ℝ → H} {K : ℝ≥0} {a b : ℝ}
    (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (deriv γ t) t :=
  (hγ.isAbsolutelyContinuousOn_hilbert hab).ae_hasDerivAt_deriv hab

/-- Every Lipschitz curve `γ : ℝ → H` on `[a, b]` (`a ≤ b`) valued in a real Hilbert space `H`
has interval-integrable derivative `deriv γ` on `a..b`. -/
theorem LipschitzOnWith.intervalIntegrable_deriv_hilbert {γ : ℝ → H} {K : ℝ≥0} {a b : ℝ}
    (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    IntervalIntegrable (deriv γ) volume a b := by
  obtain ⟨v, hv, hrep⟩ := hγ.isAbsolutelyContinuousOn_hilbert hab
  have hae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep
  refine hv.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae] with t ht htmem
  rw [uIoc_of_le hab] at htmem
  exact (ht (Ioc_subset_Icc_self htmem)).deriv.symm

/-- Fundamental theorem of calculus for Lipschitz curves in arbitrary real Hilbert spaces:
`∫ s in a..b, deriv γ s = γ b - γ a`. -/
theorem LipschitzOnWith.integral_deriv_eq_sub_hilbert {γ : ℝ → H} {K : ℝ≥0} {a b : ℝ}
    (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∫ s in a..b, deriv γ s = γ b - γ a := by
  obtain ⟨v, hv, hrep⟩ := hγ.isAbsolutelyContinuousOn_hilbert hab
  have hae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep
  have hcongr : ∫ s in a..b, deriv γ s = ∫ s in a..b, v s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with t ht htmem
    rw [uIoc_of_le hab] at htmem
    exact (ht (Ioc_subset_Icc_self htmem)).deriv
  have hb := hrep b (right_mem_Icc.mpr hab)
  exact hcongr.trans (eq_sub_of_add_eq' hb.symm)

/-- Almost-everywhere derivative norm bound for Lipschitz curves in arbitrary real Hilbert spaces:
if `LipschitzOnWith K γ (Icc a b)` (`a ≤ b`), then `‖deriv γ t‖ ≤ K` a.e. on `Icc a b`. -/
theorem LipschitzOnWith.ae_norm_deriv_le_hilbert {γ : ℝ → H} {K : ℝ≥0} {a b : ℝ}
    (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ‖deriv γ t‖ ≤ K := by
  have hae_ne : ∀ᵐ t ∂volume.restrict (Icc a b), t ≠ b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t ht _
    exact ht
  filter_upwards [hγ.ae_hasDerivAt_deriv_hilbert hab, ae_restrict_mem measurableSet_Icc, hae_ne]
    with t hdt htmem htb
  refine le_of_tendsto (tendsto_right_slope hdt).norm ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (htmem.2.lt_of_ne htb))] with h ⟨hh0, hhb⟩
  have hth : t + h ∈ Icc a b := ⟨htmem.1.trans (by linarith), by linarith⟩
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hγ) (t + h) hth t htmem
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh0, ← dist_eq_norm]
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0] at hdist
  calc h⁻¹ * dist (γ (t + h)) (γ t) ≤ h⁻¹ * ((K : ℝ) * h) :=
        mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hh0.le)
    _ = K := by field_simp [hh0.ne']

/-- Every map locally Lipschitz on a set `s ⊆ ℝ` containing `Set.Icc a b` is globally Lipschitz on
`Set.Icc a b`. -/
theorem LocallyLipschitzOn.exists_lipschitzOnWith_Icc {X : Type*} [PseudoMetricSpace X]
    {s : Set ℝ} {γ : ℝ → X} (hγ : LocallyLipschitzOn s γ) {a b : ℝ} (hsub : Icc a b ⊆ s) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) :=
  (hγ.mono hsub).exists_lipschitzOnWith_of_compact isCompact_Icc

/-- Every curve `γ : ℝ → H` locally Lipschitz on `s ⊇ Icc a b` (`a ≤ b`) into a real Hilbert space
is Bochner-integral absolutely continuous on `[a, b]`. -/
theorem LocallyLipschitzOn.isAbsolutelyContinuousOn_hilbert
    {s : Set ℝ} {γ : ℝ → H} (hγ : LocallyLipschitzOn s γ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ s) :
    ODE.IsAbsolutelyContinuousOn γ a b := by
  obtain ⟨K, hK⟩ := hγ.exists_lipschitzOnWith_Icc hsub
  exact hK.isAbsolutelyContinuousOn_hilbert hab

/-- Every curve `γ : ℝ → H` locally Lipschitz on `s ⊇ Icc a b` (`a ≤ b`) into a real Hilbert space
satisfies `HasDerivAt γ (deriv γ t) t` almost everywhere on `Set.Icc a b`. -/
theorem LocallyLipschitzOn.ae_hasDerivAt_deriv_hilbert
    {s : Set ℝ} {γ : ℝ → H} (hγ : LocallyLipschitzOn s γ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ s) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (deriv γ t) t := by
  obtain ⟨K, hK⟩ := hγ.exists_lipschitzOnWith_Icc hsub
  exact hK.ae_hasDerivAt_deriv_hilbert hab

/-- Every curve `γ : ℝ → H` locally Lipschitz on `s ⊇ Icc a b` (`a ≤ b`) into a real Hilbert space
has interval-integrable derivative `deriv γ` on `a..b`. -/
theorem LocallyLipschitzOn.intervalIntegrable_deriv_hilbert
    {s : Set ℝ} {γ : ℝ → H} (hγ : LocallyLipschitzOn s γ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ s) :
    IntervalIntegrable (deriv γ) volume a b := by
  obtain ⟨K, hK⟩ := hγ.exists_lipschitzOnWith_Icc hsub
  exact hK.intervalIntegrable_deriv_hilbert hab

/-- Fundamental theorem of calculus for locally Lipschitz curves in arbitrary real Hilbert spaces:
`∫ s in a..b, deriv γ s = γ b - γ a`. -/
theorem LocallyLipschitzOn.integral_deriv_eq_sub_hilbert
    {s : Set ℝ} {γ : ℝ → H} (hγ : LocallyLipschitzOn s γ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ s) :
    ∫ s in a..b, deriv γ s = γ b - γ a := by
  obtain ⟨K, hK⟩ := hγ.exists_lipschitzOnWith_Icc hsub
  exact hK.integral_deriv_eq_sub_hilbert hab

end HilbertLipschitz

/-! ### 2. Scalar AC Monotonicity and Integral Comparison -/

section ScalarComparison

/-- **AC integral comparison**: if `φ : ℝ → ℝ` is Bochner-integral absolutely continuous on `[a, b]`
(`a ≤ b`), `g : ℝ → ℝ` is interval integrable on `a..b`, and `deriv φ t ≤ g t` almost everywhere on
`Set.Icc a b`, then `φ b ≤ φ a + ∫ s in a..b, g s`. -/
theorem ODE.IsAbsolutelyContinuousOn.le_add_integral_of_ae_deriv_le {φ g : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hφ : ODE.IsAbsolutelyContinuousOn φ a b)
    (hg : IntervalIntegrable g volume a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv φ t ≤ g t) :
    φ b ≤ φ a + ∫ s in a..b, g s := by
  obtain ⟨v, hv, hrep⟩ := hφ
  have hv_le : ∀ᵐ t ∂volume.restrict (Icc a b), v t ≤ g t := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep, hderiv] with t hdt hle
    rwa [← hdt.deriv]
  have hint_le : ∫ s in a..b, v s ≤ ∫ s in a..b, g s :=
    intervalIntegral.integral_mono_ae_restrict hab hv hg hv_le
  linarith [hrep b (right_mem_Icc.mpr hab)]

/-- **AC interval monotonicity**: if `φ : ℝ → ℝ` is Bochner-integral absolutely continuous on
`[a, b]` and `deriv φ t ≤ 0` almost everywhere on `Set.Icc a b`, then `φ` is antitone on
`Set.Icc a b`. -/
theorem ODE.IsAbsolutelyContinuousOn.antitoneOn_of_ae_deriv_nonpos {φ : ℝ → ℝ}
    {a b : ℝ} (hφ : ODE.IsAbsolutelyContinuousOn φ a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv φ t ≤ 0) :
    AntitoneOn φ (Icc a b) := by
  intro c hc d hd hcd
  have hφ_cd := hφ.mono hc.1 hcd hd.2
  have hderiv_cd : ∀ᵐ t ∂volume.restrict (Icc c d), deriv φ t ≤ 0 :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hc.1 hd.2) hderiv
  have hle := hφ_cd.le_add_integral_of_ae_deriv_le hcd intervalIntegrable_const hderiv_cd
  simpa only [intervalIntegral.integral_zero, add_zero] using hle

/-- **Half-line AC monotonicity**: if `φ : ℝ → ℝ` is Bochner-integral absolutely continuous on every
compact subinterval `[a, b]` with `t₀ ≤ a ≤ b` and `deriv φ t ≤ 0` almost everywhere on
`Set.Ioi t₀`, then `φ` is antitone on `Set.Ici t₀`. -/
theorem ODE.antitoneOn_Ici_of_ae_deriv_nonpos {φ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn φ a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ioi t₀), deriv φ t ≤ 0) :
    AntitoneOn φ (Ici t₀) := by
  intro a ha b hb hab
  have hderiv_ab : ∀ᵐ t ∂volume.restrict (Icc a b), deriv φ t ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Ioi] at hderiv
    have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
    filter_upwards [hderiv, hne] with t hdt htne htmem
    exact hdt ((ha.trans htmem.1).lt_of_ne' htne)
  exact (hφ a b ha hab).antitoneOn_of_ae_deriv_nonpos hderiv_ab
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

end ScalarComparison

/-! ### 3. Hilbert AC Inner Product, Potential, and Hessian Gradient-Composition Calculus -/

section HilbertACCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real inner product `t ↦ ⟪u t, v t⟫_ℝ` of two Bochner-integral absolutely continuous curves
on `[a, b]` (`a ≤ b`) in a real inner product space is Bochner-integral absolutely continuous on
`[a, b]`. -/
theorem ODE.isAbsolutelyContinuousOn_inner {u v : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hu : ODE.IsAbsolutelyContinuousOn u a b) (hv : ODE.IsAbsolutelyContinuousOn v a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ ⟪u t, v t⟫_ℝ) a b := by
  have hprod := ((hu.absolutelyContinuousOnInterval hab).prodMk
    (hv.absolutelyContinuousOnInterval hab)).comp_of_contDiffAt
    (φ := fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) fun _ _ ↦ contDiff_inner.contDiffAt
  exact ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab hprod

/-- Composing a `C¹` scalar potential `f : E → ℝ` with a Bochner-integral absolutely continuous
curve `x : ℝ → E` on `[a, b]` (`a ≤ b`) yields a Bochner-integral absolutely continuous function
`f ∘ x`. -/
theorem ODE.isAbsolutelyContinuousOn_comp_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) (hx : ODE.IsAbsolutelyContinuousOn x a b) :
    ODE.IsAbsolutelyContinuousOn (f ∘ x) a b :=
  ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
    ((hx.absolutelyContinuousOnInterval hab).comp_of_contDiffAt fun _ _ ↦ hf.contDiffAt)

variable [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper: replace an integrand `w` by `deriv g` on `a..b` from a.e. `HasDerivAt g (w t) t`
on `Icc a b`. -/
private lemma intervalIntegral_eq_of_ae_hasDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g w : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt g (w t) t) :
    ∫ t in a..b, w t = ∫ t in a..b, deriv g t := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae] with t ht htmem
  rw [uIoc_of_le hab] at htmem
  exact (ht (Ioc_subset_Icc_self htmem)).deriv.symm

/-- Helper: `t ↦ ∇ f (x t)` is Lipschitz on `Icc a b` when `f` is `C²` and `x` is Lipschitz on
`Icc a b`. -/
private lemma exists_lipschitzOnWith_gradient_comp {f : H → ℝ} {x : ℝ → H} {K : ℝ≥0}
    {a b : ℝ} (hf : ContDiff ℝ 2 f) (hx : LipschitzOnWith K x (Icc a b)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun t ↦ ∇ f (x t)) (Icc a b) := by
  have hgrad_c1 : ContDiff ℝ 1 (∇ f) := hf.gradient_right (m := 1) le_rfl
  have hcomp_img : IsCompact (x '' Icc a b) := isCompact_Icc.image_of_continuousOn hx.continuousOn
  obtain ⟨L, hL⟩ := hgrad_c1.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hcomp_img
  exact ⟨L * K, hL.comp hx (mapsTo_image x (Icc a b))⟩

/-- Almost-everywhere product rule for the inner product of two Bochner-integral absolutely
continuous curves `u, v : ℝ → H` on `[a, b]` (`a ≤ b`) in a real Hilbert space. -/
theorem ODE.ae_hasDerivAt_inner {u v : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hu : ODE.IsAbsolutelyContinuousOn u a b) (hv : ODE.IsAbsolutelyContinuousOn v a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s ↦ ⟪u s, v s⟫_ℝ) (⟪deriv u t, v t⟫_ℝ + ⟪u t, deriv v t⟫_ℝ) t := by
  filter_upwards [hu.ae_hasDerivAt_deriv hab, hv.ae_hasDerivAt_deriv hab] with t hdu hdv
  simpa only [add_comm] using hdu.inner ℝ hdv

/-- Integration by parts for the inner product of two Bochner-integral absolutely continuous curves
`u, v : ℝ → H` on `[a, b]` (`a ≤ b`) in a real Hilbert space. -/
theorem ODE.integral_inner_deriv_add_eq_sub {u v : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hu : ODE.IsAbsolutelyContinuousOn u a b) (hv : ODE.IsAbsolutelyContinuousOn v a b) :
    ∫ t in a..b, (⟪deriv u t, v t⟫_ℝ + ⟪u t, deriv v t⟫_ℝ) =
      ⟪u b, v b⟫_ℝ - ⟪u a, v a⟫_ℝ :=
  (intervalIntegral_eq_of_ae_hasDerivAt hab (ODE.ae_hasDerivAt_inner hab hu hv)).trans
    ((ODE.isAbsolutelyContinuousOn_inner hab hu hv).integral_deriv_eq_sub hab)

/-- Almost-everywhere chain rule for `f ∘ x` along a Bochner-integral absolutely continuous curve
`x : ℝ → H` in a real Hilbert space when `f : H → ℝ` is `C¹`. -/
theorem ODE.ae_hasDerivAt_comp_hasGradientAt {f : H → ℝ} {x : ℝ → H} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ 1 f) (hx : ODE.IsAbsolutelyContinuousOn x a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (f ∘ x) ⟪∇ f (x t), deriv x t⟫_ℝ t := by
  filter_upwards [hx.ae_hasDerivAt_deriv hab] with t hdx
  have hgrad := (hf.differentiable one_ne_zero (x t)).hasGradientAt
  simpa only [InnerProductSpace.toDual_apply_apply] using hgrad.hasFDerivAt.comp_hasDerivAt t hdx

/-- Fundamental theorem of calculus for `f ∘ x` along a Bochner-integral absolutely continuous curve
`x : ℝ → H` in a real Hilbert space when `f : H → ℝ` is `C¹`:
`∫ t in a..b, ⟪∇ f (x t), deriv x t⟫_ℝ = f (x b) - f (x a)`. -/
theorem ODE.integral_inner_gradient_deriv_eq_sub {f : H → ℝ} {x : ℝ → H} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ 1 f) (hx : ODE.IsAbsolutelyContinuousOn x a b) :
    ∫ t in a..b, ⟪∇ f (x t), deriv x t⟫_ℝ = f (x b) - f (x a) :=
  (intervalIntegral_eq_of_ae_hasDerivAt hab
    (ODE.ae_hasDerivAt_comp_hasGradientAt hab hf hx)).trans
    ((ODE.isAbsolutelyContinuousOn_comp_contDiff hab hf hx).integral_deriv_eq_sub hab)

/-- Receiver-first chain rule differentiating `t ↦ ∇ f (γ t)` via `TauCeti.hessianOperator` when
`γ` is differentiable at `s` and `f` is `C²` at `γ s`. -/
theorem HasDerivAt.comp_gradient_hessian {f : H → ℝ} {γ : ℝ → H} {s : ℝ} {v : H}
    (hγ : HasDerivAt γ v s) (hf : ContDiffAt ℝ 2 f (γ s)) :
    HasDerivAt (fun t ↦ ∇ f (γ t)) (hessianOperator f (γ s) v) s :=
  hf.hasDerivAt_gradient_comp hγ

/-- Along any Lipschitz curve `x : ℝ → H` on `[a, b]` (`a ≤ b`) in a real Hilbert space `H`
(possibly infinite-dimensional) and any `C²` function `f : H → ℝ`, the gradient curve
`t ↦ ∇ f (x t)` is Bochner-integral absolutely continuous on `[a, b]`. -/
theorem ContDiff.isAbsolutelyContinuousOn_gradient_comp_of_lipschitzOnWith {f : H → ℝ}
    {x : ℝ → H} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b) (hf : ContDiff ℝ 2 f)
    (hx : LipschitzOnWith K x (Icc a b)) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ ∇ f (x t)) a b := by
  obtain ⟨L, hgrad_lip⟩ := exists_lipschitzOnWith_gradient_comp hf hx
  exact hgrad_lip.isAbsolutelyContinuousOn_hilbert hab

/-- Along any Lipschitz curve `x : ℝ → H` on `[a, b]` (`a ≤ b`) in a real Hilbert space `H` and
any `C²` function `f : H → ℝ`, the gradient composition `s ↦ ∇ f (x s)` has derivative
`TauCeti.hessianOperator f (x t) (deriv x t)` almost everywhere on `Set.Icc a b`. -/
theorem ContDiff.ae_hasDerivAt_gradient_comp_of_lipschitzOnWith {f : H → ℝ}
    {x : ℝ → H} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b) (hf : ContDiff ℝ 2 f)
    (hx : LipschitzOnWith K x (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s ↦ ∇ f (x s)) (hessianOperator f (x t) (deriv x t)) t := by
  filter_upwards [hx.ae_hasDerivAt_deriv_hilbert hab] with t hdx
  exact hdx.comp_gradient_hessian hf.contDiffAt

/-- Fundamental theorem of calculus for `t ↦ ∇ f (x t)` along a Lipschitz curve `x : ℝ → H` on
`[a, b]` (`a ≤ b`) in an arbitrary real Hilbert space `H` when `f : H → ℝ` is `C²`:
`∫ t in a..b, TauCeti.hessianOperator f (x t) (deriv x t) = ∇ f (x b) - ∇ f (x a)`. -/
theorem ContDiff.integral_hessianOperator_deriv_eq_sub_of_lipschitzOnWith {f : H → ℝ}
    {x : ℝ → H} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b) (hf : ContDiff ℝ 2 f)
    (hx : LipschitzOnWith K x (Icc a b)) :
    ∫ t in a..b, hessianOperator f (x t) (deriv x t) = ∇ f (x b) - ∇ f (x a) := by
  obtain ⟨L, hgrad_lip⟩ := exists_lipschitzOnWith_gradient_comp hf hx
  exact (intervalIntegral_eq_of_ae_hasDerivAt hab
    (hf.ae_hasDerivAt_gradient_comp_of_lipschitzOnWith hab hx)).trans
    (hgrad_lip.integral_deriv_eq_sub_hilbert hab)

end HilbertACCalculus

/-! ### 4. Infinite-Dimensional Non-Smooth Witnesses -/

section Witnesses

/-- Helper: `lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional over `ℝ`. -/
private lemma not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  have hli : LinearIndependent ℝ (fun i : ℕ ↦ (lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h0 : ((∑ j ∈ s, g j • (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) :
        lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) i = 0 := by
      rw [hg]; rfl
    rw [lp.coeFn_sum, Finset.sum_apply] at h0
    have hsum : (∑ j ∈ s, ((g j • (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) :
        lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) i) = g i := by
      rw [Finset.sum_eq_single i]
      · simp [lp.coeFn_smul, lp.single_apply]
      · intro j _ hji
        simp [lp.coeFn_smul, lp.single_apply, hji.symm]
      · intro hi_not
        exact absurd hi hi_not
    linarith
  exact Infinite.not_finite hli.finite

namespace ODE

/-- Infinite-dimensional non-smooth FTC witness: in `lp (fun _ : ℕ ↦ ℝ) 2`, the `1`-Lipschitz
curve `γ t = |t - 1 / 2| • lp.single 2 0 (1 : ℝ)` is Bochner-integral absolutely continuous on
`[0, 1]`, satisfies `∫ s in (0 : ℝ)..1, deriv γ s = 0`, and fails to be differentiable at
`t = 1 / 2`. -/
theorem exists_lp_two_lipschitz_nonSmooth_curve_ftc :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ γ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
      LipschitzOnWith 1 γ (Icc 0 1) ∧
      ODE.IsAbsolutelyContinuousOn γ 0 1 ∧
      IntervalIntegrable (deriv γ) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, deriv γ s = 0 ∧
      ¬ DifferentiableAt ℝ γ (1 / 2) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : H := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  let γ : ℝ → H := fun t ↦ |t - 1 / 2| • e₀
  have hγ_lip : LipschitzOnWith 1 γ (Icc 0 1) := by
    refine LipschitzOnWith.mk_one fun s _ t _ ↦ ?_
    rw [dist_eq_norm, show γ s - γ t = (|s - 1 / 2| - |t - 1 / 2|) • e₀ from by
      simp only [γ, sub_smul], norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, Real.dist_eq]
    calc |(|s - 1 / 2| - |t - 1 / 2|)| ≤ |(s - 1 / 2) - (t - 1 / 2)| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |s - t| := by ring_nf
  have hγ_ac := hγ_lip.isAbsolutelyContinuousOn_hilbert zero_le_one
  have hγ_int := hγ_lip.intervalIntegrable_deriv_hilbert zero_le_one
  have hγ_ftc : ∫ s in (0 : ℝ)..1, deriv γ s = 0 := by
    rw [hγ_lip.integral_deriv_eq_sub_hilbert zero_le_one]
    simp only [γ]
    norm_num
  have hnot_diff : ¬ DifferentiableAt ℝ γ (1 / 2) := by
    intro hdiff
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ ⟪e₀, γ t⟫_ℝ) (1 / 2) :=
      ((innerSL ℝ e₀).differentiableAt.comp (1 / 2) hdiff)
    have heq : (fun t : ℝ ↦ ⟪e₀, γ t⟫_ℝ) = fun t : ℝ ↦ |t - 1 / 2| := by
      ext t
      simp only [γ, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
    rw [heq] at hcomp
    have habs0 : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have hadd : DifferentiableAt ℝ (fun u : ℝ ↦ u + 1 / 2) 0 :=
        ((hasDerivAt_id (0 : ℝ)).add_const (1 / 2)).differentiableAt
      have hcomp' : DifferentiableAt ℝ (fun t : ℝ ↦ |t - 1 / 2|) ((0 : ℝ) + 1 / 2) := by
        simpa only [zero_add] using hcomp
      have hshift : DifferentiableAt ℝ ((fun t : ℝ ↦ |t - 1 / 2|) ∘ fun u : ℝ ↦ u + 1 / 2) 0 :=
        hcomp'.comp (0 : ℝ) hadd
      exact hshift.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp)
    exact not_differentiableAt_abs_zero habs0
  exact ⟨not_finiteDimensional_lp_two, γ, hγ_lip, hγ_ac, hγ_int, hγ_ftc, hnot_diff⟩

/-- Infinite-dimensional AC inner product, `C¹` potential, and `C²` gradient-Hessian witness on
`lp (fun _ : ℕ ↦ ℝ) 2`: for `f z = (1 / 2) * ‖z‖ ^ 2 + ⟪e₀, z⟫_ℝ ^ 2`, the non-smooth
Lipschitz curve `u t = |t - 1 / 2| • e₀ + t • e₁`, and `v t = t • e₀ + e₁` on `[0, 1]`, all
product, potential, and gradient-Hessian chain rules hold with non-zero boundary differences
`3 / 2` and `1 / 2`. -/
theorem exists_hilbert_inner_product_ac_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (u v : ℝ → lp (fun _ : ℕ ↦ ℝ) 2),
      ContDiff ℝ 2 f ∧
      ODE.IsAbsolutelyContinuousOn u 0 1 ∧
      ODE.IsAbsolutelyContinuousOn v 0 1 ∧
      ODE.IsAbsolutelyContinuousOn (fun t ↦ ⟪u t, v t⟫_ℝ) 0 1 ∧
      ∫ t in (0 : ℝ)..1, (⟪deriv u t, v t⟫_ℝ + ⟪u t, deriv v t⟫_ℝ) =
        ⟪u 1, v 1⟫_ℝ - ⟪u 0, v 0⟫_ℝ ∧
      ⟪u 1, v 1⟫_ℝ - ⟪u 0, v 0⟫_ℝ = 3 / 2 ∧
      ODE.IsAbsolutelyContinuousOn (f ∘ u) 0 1 ∧
      ∫ t in (0 : ℝ)..1, ⟪∇ f (u t), deriv u t⟫_ℝ = f (u 1) - f (u 0) ∧
      f (u 1) - f (u 0) = 1 / 2 ∧
      ODE.IsAbsolutelyContinuousOn (fun t ↦ ∇ f (u t)) 0 1 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 1),
        HasDerivAt (fun s ↦ ∇ f (u s)) (hessianOperator f (u t) (deriv u t)) t) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : H := lp.single 2 0 (1 : ℝ)
  let e₁ : H := lp.single 2 1 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  have he₁_norm : ‖e₁‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  have he₀e₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    change ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ),
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)⟫_ℝ = 0
    rw [lp.inner_single_left]
    simp
  have he₁e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀e₁]
  let f : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + ⟪e₀, z⟫_ℝ ^ 2
  have hf_c2 : ContDiff ℝ 2 f := by
    have h1 : ContDiff ℝ 2 (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
      contDiff_const.mul (contDiff_norm_sq ℝ)
    have h2 : ContDiff ℝ 2 (fun z : H ↦ ⟪e₀, z⟫_ℝ ^ 2) :=
      (innerSL ℝ e₀).contDiff.pow 2
    exact h1.add h2
  let u : ℝ → H := fun t ↦ |t - 1 / 2| • e₀ + t • e₁
  let v : ℝ → H := fun t ↦ t • e₀ + e₁
  have hu_lip : LipschitzOnWith 2 u (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ ?_
    rw [dist_eq_norm, show u s - u t = (|s - 1 / 2| - |t - 1 / 2|) • e₀ + (s - t) • e₁ from by
      simp only [u]; module]
    calc ‖(|s - 1 / 2| - |t - 1 / 2|) • e₀ + (s - t) • e₁‖
        ≤ ‖(|s - 1 / 2| - |t - 1 / 2|) • e₀‖ + ‖(s - t) • e₁‖ := norm_add_le _ _
      _ = |(|s - 1 / 2| - |t - 1 / 2|)| + |s - t| := by
          rw [norm_smul, norm_smul, he₀_norm, he₁_norm, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |(s - 1 / 2) - (t - 1 / 2)| + |s - t| := by
          linarith [abs_abs_sub_abs_le_abs_sub (s - 1 / 2) (t - 1 / 2)]
      _ = ((2 : ℝ≥0) : ℝ) * dist s t := by
          rw [Real.dist_eq, show (s - 1 / 2) - (t - 1 / 2) = s - t by ring,
            NNReal.coe_ofNat, two_mul]
  have hv_lip : LipschitzOnWith 1 v (Icc 0 1) := by
    refine LipschitzOnWith.mk_one fun s _ t _ ↦ ?_
    rw [dist_eq_norm, show v s - v t = (s - t) • e₀ from by simp only [v]; module,
      norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, Real.dist_eq]
  have hu_ac := hu_lip.isAbsolutelyContinuousOn_hilbert zero_le_one
  have hv_ac := hv_lip.isAbsolutelyContinuousOn_hilbert zero_le_one
  have huv_ac := ODE.isAbsolutelyContinuousOn_inner zero_le_one hu_ac hv_ac
  have huv_int := ODE.integral_inner_deriv_add_eq_sub zero_le_one hu_ac hv_ac
  have huv_val : ⟪u 1, v 1⟫_ℝ - ⟪u 0, v 0⟫_ℝ = 3 / 2 := by
    have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [he₀_norm]
    have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by simp [he₁_norm]
    simp only [u, v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      h00, h11, he₀e₁, he₁e₀]
    norm_num
  have hfu_ac := ODE.isAbsolutelyContinuousOn_comp_contDiff zero_le_one (hf_c2.of_le (by norm_num))
    hu_ac
  have hfu_int := ODE.integral_inner_gradient_deriv_eq_sub zero_le_one (hf_c2.of_le (by norm_num))
    hu_ac
  have hfu_val : f (u 1) - f (u 0) = 1 / 2 := by
    have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [he₀_norm]
    have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by simp [he₁_norm]
    have hnorm_u1 : ‖u 1‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        h00, h11, he₀e₁, he₁e₀]
      norm_num
    have hnorm_u0 : ‖u 0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        h00, h11, he₀e₁, he₁e₀]
      norm_num
    have he0_u1 : ⟪e₀, u 1⟫_ℝ = 1 / 2 := by
      simp only [u, inner_add_right, inner_smul_right, h00, he₀e₁]
      norm_num
    have he0_u0 : ⟪e₀, u 0⟫_ℝ = 1 / 2 := by
      simp only [u, inner_add_right, inner_smul_right, h00, he₀e₁]
      norm_num
    simp only [f, hnorm_u1, hnorm_u0, he0_u1, he0_u0]
    norm_num
  have hgrad_ac :=
    hf_c2.isAbsolutelyContinuousOn_gradient_comp_of_lipschitzOnWith zero_le_one hu_lip
  have hgrad_ae := hf_c2.ae_hasDerivAt_gradient_comp_of_lipschitzOnWith zero_le_one hu_lip
  exact ⟨not_finiteDimensional_lp_two, f, u, v, hf_c2, hu_ac, hv_ac, huv_ac, huv_int, huv_val,
    hfu_ac, hfu_int, hfu_val, hgrad_ac, hgrad_ae⟩

end ODE

end Witnesses

end
