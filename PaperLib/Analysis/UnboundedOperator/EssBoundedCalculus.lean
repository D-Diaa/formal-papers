/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.JointSpectral

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Essentially Bounded Borel Functional Calculus and Joint Spectral Criteria

This module develops two complementary components of unbounded spectral theory on a complex Hilbert
space `H`:
1. **Essential boundedness and Closed-Graph boundedness for projection-valued measures
   (`TauCeti.ProjValMeasure`)**:
   A function `ψ : X → ℂ` is `P`-essentially bounded (`TauCeti.ProjValMeasure.IsEssBounded`) when a
   single nonnegative bound holds `P.diag ξ`-almost everywhere for all `ξ : H` (equivalently along
   `P.ae`, and for measurable `ψ` iff `ψ` agrees `P.ae`-almost everywhere with a bounded Borel
   function). Symbols agreeing along `P.ae` define identical unbounded Borel functional calculus
   operators (`borelCalculus_congr_ae`), so restricting to `P.support` on a second-countable space
   leaves `P.borelCalculus` unchanged (`borelCalculus_indicator_support`). Via the Closed Graph
   Theorem, `(P.borelCalculus ψ hψ).domain = ⊤` and boundedness by a continuous linear operator both
   hold if and only if `P.IsEssBounded ψ`. In addition, `P.integral.range` is commutative and every
   operator in `P.integral.range` is `⋆`-normal.
2. **Coordinate uniqueness, sharp joint-spectrum product criteria, and counterexamples
   (`LinearPMap`)**:
   For `hV : PairwiseStronglyCommute V` (`V : Fin m → H →ₗ.[ℂ] H`), `jointSpectralPVM hV` is the
   unique Borel projection-valued measure on `Fin m → ℝ` whose coordinate unbounded Borel functional
   calculus recovers each `V j` (`existsUnique_jointSpectralPVM`). Its topological support equals
   the Cartesian product `∏_j (σ(V_j) ∩ ℝ)` if and only if every open rectangle meeting each
   marginal real spectrum has nonzero joint spectral projection
   (`support_jointSpectralPVM_eq_pi_spectrum_iff`), whereas unconditional equality fails both in
   finite dimension and for genuinely unbounded diagonal tuples on `lp (fun _ : ℕ ↦ ℂ) 2`
   (`not_forall_support_jointSpectralPVM_eq_pi_spectrum`,
   `not_forall_infiniteDim_support_jointSpectralPVM_eq_pi_spectrum`).

## Main declarations

* `TauCeti.ProjValMeasure.IsEssBounded`, `TauCeti.ProjValMeasure.isEssBounded_def`,
  `TauCeti.ProjValMeasure.isEssBounded_iff_ae`,
  `TauCeti.ProjValMeasure.isEssBounded_congr_ae`,
  `TauCeti.ProjValMeasure.isEssBounded_iff_exists_boundedBorelFunction`,
  `TauCeti.ProjValMeasure.isEssBounded_indicator_support_iff`,
  `TauCeti.ProjValMeasure.isEssBounded_of_norm_le_on_support`.
* `TauCeti.ProjValMeasure.borelCalculus_congr_ae`,
  `TauCeti.ProjValMeasure.borelCalculus_indicator_support`,
  `TauCeti.ProjValMeasure.borelCalculus_domain_eq_top_iff_isEssBounded`,
  `TauCeti.ProjValMeasure.exists_clm_borelCalculus_iff_isEssBounded`,
  `TauCeti.ProjValMeasure.instIsMulCommutativeIntegralRange`,
  `TauCeti.ProjValMeasure.isStarNormal_of_mem_integral_range`.
* `LinearPMap.eq_jointSpectralPVM_of_borelCalculus_eval`,
  `LinearPMap.existsUnique_jointSpectralPVM`,
  `LinearPMap.support_jointSpectralPVM_eq_pi_spectrum_iff`,
  `LinearPMap.support_jointSpectralPVM_eq_pi_spectrum_of_proj_pi_ne_zero`,
  `LinearPMap.jointFunctionalCalculus_normal_and_bounded_iff`.
* `LinearPMap.not_forall_support_jointSpectralPVM_eq_pi_spectrum`,
  `LinearPMap.not_forall_infiniteDim_support_jointSpectralPVM_eq_pi_spectrum`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics, Vol. I*, Academic Press (1980),
  Chapter VIII.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265 (2012),
  Chapters 4–5.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal

namespace TauCeti.ProjValMeasure

/-! ### 1. Essential Boundedness and Closed-Graph Functional Calculus -/

private lemma eq_zero_of_forall_inner_self_eq_zero_on_dense {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    (hD : Dense (D : Set H)) (L : D →ₗ[ℂ] H) (h0 : ∀ u : D, ⟪(u : H), L u⟫_ℂ = 0) (y : D) :
    L y = 0 := by
  have horth : ∀ x : D, ⟪(x : H), L y⟫_ℂ = 0 := fun x ↦ by
    have hxy1 := h0 (x + y); have hxy2 := h0 (x + Complex.I • y)
    simp only [Submodule.coe_add, map_add, inner_add_left, inner_add_right, h0 x, h0 y,
      zero_add, add_zero] at hxy1
    simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I, h0 x, h0 y,
      neg_mul, zero_add] at hxy2
    have h2 := mul_left_cancel₀ Complex.I_ne_zero (show Complex.I * (⟪(x : H), L y⟫_ℂ -
      ⟪(y : H), L x⟫_ℂ) = Complex.I * 0 by linear_combination hxy2)
    exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination hxy1 + h2)
  have hall : ∀ z : H, ⟪z, L y⟫_ℂ = 0 := fun z ↦
    Dense.induction hD (x := z) (P := fun w ↦ ⟪w, L y⟫_ℂ = 0) (fun w hw ↦ horth ⟨w, hw⟩)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  exact inner_self_eq_zero.mp (hall (L y))

section EssBoundedCalculus
variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A complex-valued function `ψ : X → ℂ` is **essentially bounded** with respect to a
projection-valued measure `P : ProjValMeasure X H` if there exists a uniform nonnegative bound `M`
holding `P.diag ξ`-almost everywhere for every vector `ξ : H`. -/
def IsEssBounded (P : ProjValMeasure X H) (ψ : X → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : H, ∀ᵐ x ∂P.diag ξ, ‖ψ x‖ ≤ M

/-- Definitional unfolding of `ProjValMeasure.IsEssBounded`. -/
theorem isEssBounded_def (P : ProjValMeasure X H) (ψ : X → ℂ) :
    P.IsEssBounded ψ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : H, ∀ᵐ x ∂P.diag ξ, ‖ψ x‖ ≤ M := Iff.rfl

/-- Essential boundedness with respect to `P` is equivalent to eventual boundedness along the joint
filter `P.ae`. -/
@[simp, grind =]
theorem isEssBounded_iff_ae (P : ProjValMeasure X H) (ψ : X → ℂ) :
    P.IsEssBounded ψ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in P.ae, ‖ψ x‖ ≤ M := by
  simp only [isEssBounded_def, P.eventually_ae_iff]

/-- Essential boundedness with respect to `P` is invariant under `P.ae`-eventual equality. -/
theorem isEssBounded_congr_ae (P : ProjValMeasure X H) {φ ψ : X → ℂ} (h : φ =ᶠ[P.ae] ψ) :
    P.IsEssBounded φ ↔ P.IsEssBounded ψ := by
  simp only [isEssBounded_iff_ae]
  exact ⟨fun ⟨M, hM, hφ⟩ ↦ ⟨M, hM, hφ.mp (h.mono fun _ hx hle ↦ hx ▸ hle)⟩,
    fun ⟨M, hM, hψ⟩ ↦ ⟨M, hM, hψ.mp (h.symm.mono fun _ hx hle ↦ hx ▸ hle)⟩⟩

/-- A measurable symbol `ψ : X → ℂ` is `P`-essentially bounded if and only if it agrees along
`P.ae` with some bounded Borel function `g : BoundedBorelFunction X`. -/
theorem isEssBounded_iff_exists_boundedBorelFunction (P : ProjValMeasure X H)
    {ψ : X → ℂ} (hψ : Measurable ψ) :
    P.IsEssBounded ψ ↔ ∃ g : BoundedBorelFunction X, ψ =ᶠ[P.ae] ⇑g := by
  rw [P.isEssBounded_iff_ae]
  refine ⟨fun ⟨M, hM, hae⟩ ↦ ?_, fun ⟨g, hfg⟩ ↦ ⟨‖g‖, norm_nonneg g, ?_⟩⟩
  · let S : Set X := {x : X | ‖ψ x‖ ≤ M}
    have hS : MeasurableSet S := measurableSet_le hψ.norm measurable_const
    refine ⟨BoundedBorelFunction.ofFunction (S.indicator ψ) (hψ.indicator hS) ⟨M, hM, fun x ↦ by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]; exact hx
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact hM⟩, ?_⟩
    filter_upwards [hae] with x hx
    rw [BoundedBorelFunction.ofFunction_apply, Set.indicator_of_mem (show x ∈ S from hx)]
  · filter_upwards [hfg] with x hx; rw [hx]; exact g.norm_coe_le_norm x

/-- On a second-countable space whose open sets are measurable, `P.support.indicator ψ` is
`P`-essentially bounded if and only if `ψ` is `P`-essentially bounded. -/
theorem isEssBounded_indicator_support_iff [TopologicalSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (P : ProjValMeasure X H) (ψ : X → ℂ) :
    P.IsEssBounded (P.support.indicator ψ) ↔ P.IsEssBounded ψ :=
  P.isEssBounded_congr_ae (P.ae_mem_support.mono fun _ hx ↦ Set.indicator_of_mem hx ψ)

/-- On a second-countable space whose open sets are measurable, any function `ψ : X → ℂ` uniformly
bounded by `M ≥ 0` on `P.support` is `P`-essentially bounded. -/
theorem isEssBounded_of_norm_le_on_support [TopologicalSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (P : ProjValMeasure X H) {ψ : X → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ x ∈ P.support, ‖ψ x‖ ≤ M) : P.IsEssBounded ψ :=
  (P.isEssBounded_iff_ae ψ).mpr ⟨M, hM, P.ae_mem_support.mono hψ⟩

/-- Measurable symbols that agree along `P.ae` define identical unbounded Borel functional calculus
operators (both in domain and in operator action). -/
theorem borelCalculus_congr_ae (P : ProjValMeasure X H) {φ ψ : X → ℂ}
    (hφ : Measurable φ) (hψ : Measurable ψ) (h : φ =ᶠ[P.ae] ψ) :
    P.borelCalculus φ hφ = P.borelCalculus ψ hψ := by
  have hdom : (P.borelCalculus φ hφ).domain = (P.borelCalculus ψ hψ).domain := by
    ext ξ; rw [mem_borelCalculus_domain_iff, mem_borelCalculus_domain_iff]
    exact integrable_congr ((P.ae_diag_of_ae ξ h).mono fun x hx ↦ by dsimp only; rw [hx])
  set D := (P.borelCalculus ψ hψ).domain
  have hval (u : D) : ⟪(u : H), P.borelCalculus φ hφ ⟨(u : H), hdom.symm ▸ u.2⟩⟫_ℂ =
      ⟪(u : H), P.borelCalculus ψ hψ u⟫_ℂ := by
    rw [inner_borelCalculus_eq_integral, inner_borelCalculus_eq_integral,
      integral_polarizedComplexMeasure_self, integral_polarizedComplexMeasure_self]
    exact MeasureTheory.integral_congr_ae (P.ae_diag_of_ae (u : H) h)
  let L : D →ₗ[ℂ] H :=
    { toFun := fun u ↦ P.borelCalculus φ hφ ⟨(u : H), hdom.symm ▸ u.2⟩ - P.borelCalculus ψ hψ u
      map_add' := fun u v ↦ by
        have hs : (⟨((u + v : D) : H), hdom.symm ▸ (u + v).2⟩ :
            (P.borelCalculus φ hφ).domain) =
            ⟨(u : H), hdom.symm ▸ u.2⟩ + ⟨(v : H), hdom.symm ▸ v.2⟩ := rfl
        rw [hs, LinearPMap.map_add, LinearPMap.map_add, add_sub_add_comm]
      map_smul' := fun c u ↦ by
        have hs : (⟨((c • u : D) : H), hdom.symm ▸ (c • u).2⟩ :
            (P.borelCalculus φ hφ).domain) = c • ⟨(u : H), hdom.symm ▸ u.2⟩ := rfl
        rw [hs, LinearPMap.map_smul, LinearPMap.map_smul, RingHom.id_apply, smul_sub] }
  have hL0 : ∀ u : D, ⟪(u : H), L u⟫_ℂ = 0 := fun u ↦ by
    change ⟪(u : H), P.borelCalculus φ hφ ⟨(u : H), hdom.symm ▸ u.2⟩ - P.borelCalculus ψ hψ u⟫_ℂ = 0
    rw [inner_sub_right]; exact sub_eq_zero.mpr (hval u)
  exact LinearPMap.ext hdom fun x _ hx2 ↦ sub_eq_zero.mp
    (eq_zero_of_forall_inner_self_eq_zero_on_dense (P.dense_borelCalculus_domain hψ) L hL0 ⟨x, hx2⟩)

/-- **Support restriction for the unbounded Borel functional calculus**: on a second-countable
space `X` whose open sets are measurable, restricting a measurable symbol `ψ` to the topological
support `P.support` leaves `P.borelCalculus ψ hψ` unchanged. -/
theorem borelCalculus_indicator_support [TopologicalSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (P : ProjValMeasure X H) {ψ : X → ℂ} (hψ : Measurable ψ) :
    P.borelCalculus (P.support.indicator ψ) (hψ.indicator P.isClosed_support.measurableSet) =
      P.borelCalculus ψ hψ := by
  refine P.borelCalculus_congr_ae (hψ.indicator P.isClosed_support.measurableSet) hψ ?_
  filter_upwards [P.ae_mem_support] with x hx; exact Set.indicator_of_mem hx ψ

/-- **Full-domain characterization via the Closed Graph Theorem**: for any measurable symbol
`ψ : X → ℂ`, `(P.borelCalculus ψ hψ).domain = ⊤` if and only if `ψ` is `P`-essentially bounded. -/
theorem borelCalculus_domain_eq_top_iff_isEssBounded (P : ProjValMeasure X H)
    {ψ : X → ℂ} (hψ : Measurable ψ) :
    (P.borelCalculus ψ hψ).domain = ⊤ ↔ P.IsEssBounded ψ := by
  refine ⟨fun hdom ↦ ?_, fun hess ↦ ?_⟩
  · have hmem (x : H) : x ∈ (P.borelCalculus ψ hψ).domain := hdom.symm ▸ Submodule.mem_top
    let L : H →ₗ[ℂ] H :=
      { toFun := fun x ↦ P.borelCalculus ψ hψ ⟨x, hmem x⟩
        map_add' := fun x y ↦ by
          have hs : (⟨x + y, hmem (x + y)⟩ : (P.borelCalculus ψ hψ).domain) =
              ⟨x, hmem x⟩ + ⟨y, hmem y⟩ := rfl
          rw [hs, LinearPMap.map_add]
        map_smul' := fun c x ↦ by
          have hs : (⟨c • x, hmem (c • x)⟩ : (P.borelCalculus ψ hψ).domain) =
              c • ⟨x, hmem x⟩ := rfl
          rw [hs, LinearPMap.map_smul, RingHom.id_apply] }
    have hgraph : (L.graph : Set (H × H)) = ((P.borelCalculus ψ hψ).graph : Set (H × H)) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff, L,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun hy ↦ ⟨⟨x, hmem x⟩, rfl, hy.symm⟩, fun ⟨u, hu1, hu2⟩ ↦ by subst hu1; exact hu2.symm⟩
    have hcl : _root_.IsClosed ((P.borelCalculus ψ hψ).graph : Set (H × H)) :=
      P.isClosed_borelCalculus hψ
    rw [← hgraph] at hcl
    let T : H →L[ℂ] H := { L with cont := L.continuous_of_isClosed_graph hcl }
    set M : ℝ := ‖T‖
    refine ⟨M, norm_nonneg T, fun ξ ↦ ?_⟩
    rw [MeasureTheory.ae_iff]
    have hunion : {x : X | ¬ ‖ψ x‖ ≤ M} =
        ⋃ k : ℕ, {x : X | M + 1 / ((k : ℝ) + 1) ≤ ‖ψ x‖} := by
      ext x; simp only [Set.mem_ofPred_eq, not_le, Set.mem_iUnion]
      refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨k, by linarith⟩
      · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [hunion]; refine measure_iUnion_null fun k ↦ ?_
    set c : ℝ := M + 1 / ((k : ℝ) + 1)
    have hc_pos : 0 < c := add_pos_of_nonneg_of_pos (norm_nonneg T) (by positivity)
    have hMc : M < c := lt_add_of_pos_right M (by positivity)
    set S : Set X := {x : X | c ≤ ‖ψ x‖}
    have hS : MeasurableSet S := measurableSet_le measurable_const hψ.norm
    set y : H := P.proj S hS ξ
    have hcompl_y : P.proj Sᶜ hS.compl y = 0 := by
      change (P.proj Sᶜ hS.compl * P.proj S hS) ξ = 0
      rw [P.proj_inter Sᶜ S hS.compl hS,
        P.proj_congr (Set.compl_inter_self S) (hS.compl.inter hS) MeasurableSet.empty,
        P.proj_empty, _root_.zero_apply]
    have hdiag_compl : (P.diag y) Sᶜ = 0 := by
      have h0 := P.norm_sq_proj_apply Sᶜ hS.compl y
      rw [hcompl_y, norm_zero, zero_pow two_ne_zero] at h0
      exact (ENNReal.toReal_eq_zero_iff ((P.diag y) Sᶜ)).mp h0.symm |>.resolve_right
        (measure_ne_top (P.diag y) Sᶜ)
    have hae_y : ∀ᵐ x ∂P.diag y, c ^ 2 ≤ ‖ψ x‖ ^ 2 := by
      have hmem_ae : S ∈ MeasureTheory.ae (P.diag y) := by rwa [MeasureTheory.mem_ae_iff]
      filter_upwards [hmem_ae] with x hx; exact pow_le_pow_left₀ hc_pos.le hx 2
    have hy_int : Integrable (fun x ↦ ‖ψ x‖ ^ 2) (P.diag y) :=
      (P.mem_borelCalculus_domain_iff hψ y).mp (hmem y)
    have hint_le : c ^ 2 * ‖y‖ ^ 2 ≤ ‖T y‖ ^ 2 := by
      have hmono := integral_mono_ae (integrable_const (c ^ 2)) hy_int hae_y
      rwa [integral_const, smul_eq_mul, P.diag_real_univ y, mul_comm,
        ← P.norm_sq_borelCalculus_apply hψ ⟨y, hmem y⟩] at hmono
    have hTy_le : ‖T y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm y) 2).trans_eq (mul_pow M ‖y‖ 2)
    have hsq_lt : M ^ 2 < c ^ 2 := (sq_lt_sq₀ (norm_nonneg T) hc_pos.le).mpr hMc
    have hy_norm_zero : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖, hint_le, hTy_le, hsq_lt]
    exact (ENNReal.toReal_eq_zero_iff ((P.diag ξ) S)).mp
      ((P.norm_sq_proj_apply S hS ξ).symm.trans hy_norm_zero) |>.resolve_right
      (measure_ne_top (P.diag ξ) S)
  · obtain ⟨g, hfg⟩ := (P.isEssBounded_iff_exists_boundedBorelFunction hψ).mp hess
    rw [P.borelCalculus_congr_ae hψ g.measurable hfg, P.borelCalculus_ofBoundedBorel g]; rfl

/-- **Bounded operator characterization of the Borel functional calculus**: for any measurable
symbol `ψ : X → ℂ`, `P.borelCalculus ψ hψ` equals `(T : H →ₗ[ℂ] H).toPMap ⊤` for some bounded
operator `T : H →L[ℂ] H` if and only if `ψ` is `P`-essentially bounded. -/
theorem exists_clm_borelCalculus_iff_isEssBounded (P : ProjValMeasure X H)
    {ψ : X → ℂ} (hψ : Measurable ψ) :
    (∃ T : H →L[ℂ] H, (T : H →ₗ[ℂ] H).toPMap ⊤ = P.borelCalculus ψ hψ) ↔ P.IsEssBounded ψ := by
  refine ⟨fun ⟨T, hT⟩ ↦ (P.borelCalculus_domain_eq_top_iff_isEssBounded hψ).mp (by rw [← hT]; rfl),
    fun hess ↦ ?_⟩
  obtain ⟨g, hfg⟩ := (P.isEssBounded_iff_exists_boundedBorelFunction hψ).mp hess
  exact ⟨P.integral g, by
    rw [P.borelCalculus_congr_ae hψ g.measurable hfg, P.borelCalculus_ofBoundedBorel g]⟩

/-- The `C⋆`-subalgebra range `P.integral.range` of bounded spectral integrals of any
projection-valued measure `P` is commutative. -/
instance instIsMulCommutativeIntegralRange (P : ProjValMeasure X H) :
    IsMulCommutative P.integral.range :=
  ⟨⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨f, hf⟩ := a.2; obtain ⟨g, hg⟩ := b.2
    change (a : H →L[ℂ] H) * (b : H →L[ℂ] H) = (b : H →L[ℂ] H) * (a : H →L[ℂ] H)
    rw [← hf, ← hg, ← map_mul, mul_comm f g, map_mul]⟩⟩

/-- Every bounded operator in `P.integral.range` is `⋆`-normal (`IsStarNormal`). -/
theorem isStarNormal_of_mem_integral_range (P : ProjValMeasure X H) {T : H →L[ℂ] H}
    (hT : T ∈ P.integral.range) : IsStarNormal T := by
  obtain ⟨f, hf⟩ := hT; have hfeq : T = P.integral f := hf.symm; rw [hfeq]
  exact ⟨by rw [Commute, SemiconjBy, ← map_star, ← map_mul, mul_comm (star f) f, map_mul]⟩

end EssBoundedCalculus
end TauCeti.ProjValMeasure

namespace LinearPMap

/-! ### 2. Coordinate Uniqueness and Sharp Joint-Spectrum Criteria -/

section JointSpectralCriteria
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Uniqueness of the joint spectral measure from coordinate functional calculus**: any Borel
projection-valued measure `Q` on `Fin m → ℝ` whose coordinate Borel functional calculus recovers
every operator `V j` of a pairwise strongly commuting tuple coincides with `jointSpectralPVM hV`. -/
theorem eq_jointSpectralPVM_of_borelCalculus_eval {m : ℕ} {V : Fin m → H →ₗ.[ℂ] H}
    (hV : PairwiseStronglyCommute V) {Q : ProjValMeasure (Fin m → ℝ) H}
    (hQ : ∀ j : Fin m, Q.borelCalculus (fun η : Fin m → ℝ ↦ (η j : ℂ))
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)) = V j) :
    Q = jointSpectralPVM hV := by
  have hmap (j : Fin m) :
      Q.map (fun η : Fin m → ℝ ↦ η j) (measurable_pi_apply j) =
        (V j).realSpectralPVM (hV.isSelfAdjoint j) := by
    refine eq_realSpectralPVM_of_borelCalculus_ofReal (hV.isSelfAdjoint j) ?_
    rw [Q.borelCalculus_map (fun η : Fin m → ℝ ↦ η j) (measurable_pi_apply j)
      Complex.continuous_ofReal.measurable]
    exact hQ j
  refine eq_jointSpectralPVM_of_proj_Iic hV fun b ↦ ?_
  let cyl (j : Fin m) : Set (Fin m → ℝ) := (fun η : Fin m → ℝ ↦ η j) ⁻¹' Set.Iic (b j)
  have hcyl (j : Fin m) : MeasurableSet (cyl j) := measurable_pi_apply j measurableSet_Iic
  let projCyl (j : Fin m) : H →L[ℂ] H := Q.proj (cyl j) (hcyl j)
  have hcomm (s : Finset (Fin m)) : (s : Set (Fin m)).Pairwise (Commute on projCyl) :=
    fun ⦃i⦄ _ ⦃j⦄ _ _ ↦ Q.proj_mul_comm (cyl i) (cyl j) (hcyl i) (hcyl j)
  have hfin (s : Finset (Fin m)) :
      Q.proj (⋂ j ∈ s, cyl j) (MeasurableSet.biInter s.countable_toSet fun j _ ↦ hcyl j) =
        s.noncommProd projCyl (hcomm s) := by
    induction s using Finset.cons_induction with
    | empty =>
      have hemp : (⋂ j ∈ (∅ : Finset (Fin m)), cyl j) = Set.univ := by simp
      rw [Q.proj_congr hemp _ MeasurableSet.univ, Q.proj_univ, Finset.noncommProd_empty,
        ContinuousLinearMap.one_def]
    | cons a s ha ih =>
      have hcons : (⋂ j ∈ Finset.cons a s ha, cyl j) = cyl a ∩ ⋂ j ∈ s, cyl j := by ext η; simp
      have hms : MeasurableSet (⋂ j ∈ s, cyl j) :=
        MeasurableSet.biInter s.countable_toSet fun j _ ↦ hcyl j
      rw [Q.proj_congr hcons _ ((hcyl a).inter hms), ← Q.proj_inter (cyl a) _ (hcyl a) hms, ih,
        Finset.noncommProd_cons]
  have hIic : (Set.Iic b : Set (Fin m → ℝ)) = ⋂ j ∈ (Finset.univ : Finset (Fin m)), cyl j := by
    ext η; simp [cyl, Pi.le_def]
  rw [Q.proj_congr hIic measurableSet_Iic
    (MeasurableSet.biInter Finset.univ.countable_toSet fun j _ ↦ hcyl j), hfin Finset.univ]
  refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
  change Q.proj (cyl j) (hcyl j) = _; rw [← hmap j, ProjValMeasure.map_proj]

/-- **Joint Spectral Theorem**: for every pairwise strongly commuting `m`-tuple
`V : Fin m → H →ₗ.[ℂ] H` of self-adjoint operators on a complex Hilbert space `H`, there exists a
unique Borel projection-valued measure `E : ProjValMeasure (Fin m → ℝ) H` whose coordinate
unbounded Borel functional calculus recovers each `V j`. Its unique witness is
`jointSpectralPVM hV`. -/
theorem existsUnique_jointSpectralPVM {m : ℕ} {V : Fin m → H →ₗ.[ℂ] H}
    (hV : PairwiseStronglyCommute V) :
    ∃! E : ProjValMeasure (Fin m → ℝ) H,
      ∀ j : Fin m, E.borelCalculus (fun η : Fin m → ℝ ↦ (η j : ℂ))
        (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)) = V j :=
  ⟨jointSpectralPVM hV, jointSpectralPVM_borelCalculus_eval hV,
    fun _ hQ ↦ eq_jointSpectralPVM_of_borelCalculus_eval hV hQ⟩

/-- **Sharp characterization of Cartesian-product joint spectrum**: for a pairwise strongly
commuting `m`-tuple `V`, `(jointSpectralPVM hV).support` equals
`Set.univ.pi fun j ↦ {t : ℝ | (t : ℂ) ∈ (V j).spectrum}` if and only if every open rectangle
`Set.univ.pi B` meeting each marginal real spectrum has nonzero joint spectral projection. -/
theorem support_jointSpectralPVM_eq_pi_spectrum_iff {m : ℕ} {V : Fin m → H →ₗ.[ℂ] H}
    (hV : PairwiseStronglyCommute V) :
    ((jointSpectralPVM hV).support =
        Set.univ.pi fun j ↦ {t : ℝ | (t : ℂ) ∈ (V j).spectrum}) ↔
      ∀ (B : Fin m → Set ℝ) (hB : ∀ j : Fin m, IsOpen (B j)),
        (∀ j : Fin m, (B j ∩ {t : ℝ | (t : ℂ) ∈ (V j).spectrum}).Nonempty) →
        (jointSpectralPVM hV).proj (Set.univ.pi B)
          (MeasurableSet.univ_pi fun j ↦ (hB j).measurableSet) ≠ 0 := by
  refine ⟨fun heq B hB hne ↦ ?_, fun hrect ↦ ?_⟩
  · choose η hηB hηS using hne
    have hη_mem : η ∈ (jointSpectralPVM hV).support := by rw [heq]; exact fun j _ ↦ hηS j
    have hU_open : IsOpen (Set.univ.pi B) := isOpen_set_pi Set.finite_univ fun j _ ↦ hB j
    have hproj :=
      ((jointSpectralPVM hV).mem_support_iff η).mp hη_mem (Set.univ.pi B) hU_open (fun j _ ↦ hηB j)
    rwa [(jointSpectralPVM hV).proj_congr rfl
      (MeasurableSet.univ_pi fun j ↦ (hB j).measurableSet) hU_open.measurableSet]
  · refine Subset.antisymm (support_jointSpectralPVM_subset_pi_spectrum hV) fun η hη ↦ ?_
    rw [ProjValMeasure.mem_support_iff]; intro U hU hηU hprojU
    obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hU η hηU
    let B : Fin m → Set ℝ := fun j ↦ if j ∈ I then u j else Set.univ
    have hB_open (j : Fin m) : IsOpen (B j) := by
      dsimp only [B]; split_ifs with hj; exacts [(hu j hj).1, isOpen_univ]
    have hηB (j : Fin m) : η j ∈ B j := by
      dsimp only [B]; split_ifs with hj; exacts [(hu j hj).2, trivial]
    have hsub : Set.univ.pi B ⊆ U := fun x hx ↦ hIU fun j hj ↦ by
      have hxj := hx j (Set.mem_univ j); dsimp only [B] at hxj
      split_ifs at hxj with hj'; exacts [hxj, absurd hj hj']
    exact hrect B hB_open (fun j ↦ ⟨η j, hηB j, hη j (Set.mem_univ j)⟩)
      ((jointSpectralPVM hV).proj_eq_zero_of_subset hsub
        (MeasurableSet.univ_pi fun j ↦ (hB_open j).measurableSet) hU.measurableSet hprojU)

/-- **Sufficient condition for Cartesian-product joint spectrum**: if every open rectangle meeting
each individual real spectrum has nonzero joint spectral projection, then
`(jointSpectralPVM hV).support = Set.univ.pi fun j ↦ {t : ℝ | (t : ℂ) ∈ (V j).spectrum}`. -/
theorem support_jointSpectralPVM_eq_pi_spectrum_of_proj_pi_ne_zero
    {m : ℕ} {V : Fin m → H →ₗ.[ℂ] H} (hV : PairwiseStronglyCommute V)
    (hrect : ∀ (B : Fin m → Set ℝ) (hB : ∀ j : Fin m, IsOpen (B j)),
      (∀ j : Fin m, (B j ∩ {t : ℝ | (t : ℂ) ∈ (V j).spectrum}).Nonempty) →
      (jointSpectralPVM hV).proj (Set.univ.pi B)
        (MeasurableSet.univ_pi fun j ↦ (hB j).measurableSet) ≠ 0) :
    (jointSpectralPVM hV).support =
      Set.univ.pi fun j ↦ {t : ℝ | (t : ℂ) ∈ (V j).spectrum} :=
  (support_jointSpectralPVM_eq_pi_spectrum_iff hV).mpr hrect

/-- **Multivariate functional calculus**: for any pairwise strongly commuting `m`-tuple `V` and any
Borel measurable symbol `ψ : (Fin m → ℝ) → ℂ`, `(jointSpectralPVM hV).borelCalculus ψ hψ` is
normal, coincides with its restriction to `(jointSpectralPVM hV).support`, has full domain `⊤` iff
`ψ` is `(jointSpectralPVM hV)`-essentially bounded, and arises from a bounded operator `T : H →L[ℂ]
H` iff `ψ` is `(jointSpectralPVM hV)`-essentially bounded. -/
theorem jointFunctionalCalculus_normal_and_bounded_iff {m : ℕ} {V : Fin m → H →ₗ.[ℂ] H}
    (hV : PairwiseStronglyCommute V) {ψ : (Fin m → ℝ) → ℂ} (hψ : Measurable ψ) :
    ((jointSpectralPVM hV).borelCalculus ψ hψ).IsNormal ∧
      (jointSpectralPVM hV).borelCalculus ((jointSpectralPVM hV).support.indicator ψ)
        (hψ.indicator (jointSpectralPVM hV).isClosed_support.measurableSet) =
        (jointSpectralPVM hV).borelCalculus ψ hψ ∧
      (((jointSpectralPVM hV).borelCalculus ψ hψ).domain = ⊤ ↔
        (jointSpectralPVM hV).IsEssBounded ψ) ∧
      ((∃ T : H →L[ℂ] H, (T : H →ₗ[ℂ] H).toPMap ⊤ = (jointSpectralPVM hV).borelCalculus ψ hψ) ↔
        (jointSpectralPVM hV).IsEssBounded ψ) :=
  ⟨(jointSpectralPVM hV).isNormal_borelCalculus hψ,
    (jointSpectralPVM hV).borelCalculus_indicator_support hψ,
    (jointSpectralPVM hV).borelCalculus_domain_eq_top_iff_isEssBounded hψ,
    (jointSpectralPVM hV).exists_clm_borelCalculus_iff_isEssBounded hψ⟩

end JointSpectralCriteria

/-! ### 3. Counterexamples to Unconditional Joint-Spectrum Product Equality -/

section JointSpectrumCounterexamples

/-- **Disproof of unconditional joint-spectrum product equality**: it is false that every pairwise
strongly commuting `m`-tuple of self-adjoint operators on a nontrivial separable complex Hilbert
space has joint spectrum equal to the Cartesian product of its marginal real spectra. -/
theorem not_forall_support_jointSpectralPVM_eq_pi_spectrum :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [Nontrivial H]
      (m : ℕ) (V : Fin m → H →ₗ.[ℂ] H) (hV : PairwiseStronglyCommute V),
      (jointSpectralPVM hV).support =
        Set.univ.pi fun j ↦ {t : ℝ | (t : ℂ) ∈ (V j).spectrum} := fun hall ↦ by
  obtain ⟨_, V, hV, _, hssub⟩ := exists_support_jointSpectralPVM_ssubset_euclideanSpace
  exact hssub.ne (hall (EuclideanSpace ℂ (Fin 2)) 2 V hV)

/-- **Infinite-dimensional unbounded disproof of unconditional joint-spectrum product equality**:
it is false that every pairwise strongly commuting `m`-tuple of genuinely unbounded (`domain ≠ ⊤`)
self-adjoint operators on an infinite-dimensional separable complex Hilbert space has joint spectrum
equal to the Cartesian product of its marginal real spectra (refuted on `lp (fun _ : ℕ ↦ ℂ) 2` by
`V₀ = V₁ = MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))`). -/
theorem not_forall_infiniteDim_support_jointSpectralPVM_eq_pi_spectrum :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
      (m : ℕ) (V : Fin m → H →ₗ.[ℂ] H) (hV : PairwiseStronglyCommute V),
      ¬ FiniteDimensional ℂ H →
      (∀ j : Fin m, (V j).domain ≠ ⊤) →
      (jointSpectralPVM hV).support =
        Set.univ.pi fun j ↦ {t : ℝ | (t : ℂ) ∈ (V j).spectrum} := fun hall ↦ by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  have hsep : TopologicalSpace.SeparableSpace H := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hinf : ¬ FiniteDimensional ℂ H := fun hfd ↦ by
    have := hfd
    exact Infinite.not_finite
      (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite_of_isNoetherian
  let A : H →ₗ.[ℂ] H := MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))
  have hA : IsSelfAdjoint A := MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ ↦ (n : ℝ))
  let V : Fin 2 → H →ₗ.[ℂ] H := fun _ ↦ A
  have hV : PairwiseStronglyCommute V :=
    MeasureTheory.pairwiseStronglyCommute_lpDiagonalOp_ofReal (fun _ : Fin 2 ↦ fun n : ℕ ↦ (n : ℝ))
  have hunb : ∀ j : Fin 2, (V j).domain ≠ ⊤ := fun _ htop ↦ by
    let invSucc (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    have hmem : Memℓp (fun n : ℕ ↦ (invSucc n : ℂ)) 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr
        fun n ↦ ?_
      have hn0 : 0 ≤ invSucc n := by dsimp [invSucc]; positivity
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_of_nonneg hn0,
        invSucc, inv_pow, Nat.cast_add, Nat.cast_one]
    let a : H := ⟨fun n : ℕ ↦ (invSucc n : ℂ), hmem⟩
    have ha : a ∈ A.domain := htop.symm ▸ Submodule.mem_top
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at ha
    have hge : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) ≤ ‖(n : ℂ)‖ ^ 2 * ‖(a : ℕ → ℂ) n‖ ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hna : ‖(a : ℕ → ℂ) n‖ = ((n : ℝ) + 1)⁻¹ := by
        change ‖(invSucc n : ℂ)‖ = ((n : ℝ) + 1)⁻¹
        rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [invSucc]; positivity)]
      rw [Complex.norm_natCast, hna, ← mul_pow]
      have : (1 / 2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ two_pos hn_pos]; linarith
      nlinarith
    have hle : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto ha.tendsto_atTop_zero hge
    norm_num at hle
  have hspec (k : ℕ) : ((k : ℝ) : ℂ) ∈ A.spectrum := by
    rw [A.mem_spectrum_iff]; intro hres
    let ek : A.domain :=
      ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1, MeasureTheory.lpDiagonalOp_single_mem _ k 1⟩
    have heq : ((k : ℝ) : ℂ) • (ek : H) - A ek = ((k : ℝ) : ℂ) • ((0 : A.domain) : H) - A 0 := by
      rw [Submodule.coe_zero, LinearPMap.map_zero, smul_zero, sub_zero]
      have h1 := MeasureTheory.lpDiagonalOp_single (fun n : ℕ ↦ (n : ℂ)) k 1
      change ((k : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 - A ek = 0
      rw [h1, Complex.ofReal_natCast, sub_self]
    have h0 := congrArg (fun u : A.domain ↦ (u : H) k)
      ((isResolventAt_resolvent hres).smul_sub_injective heq)
    simp [ek, lp.single_apply] at h0
  let B : Fin 2 → Set ℝ := ![Set.Iio (1 / 2 : ℝ), Set.Ioi (1 / 2 : ℝ)]
  have hB_open : ∀ j : Fin 2, IsOpen (B j) := fun j ↦ by
    fin_cases j <;> simp [B, isOpen_Iio, isOpen_Ioi]
  have hB_ne : ∀ j : Fin 2, (B j ∩ {t : ℝ | (t : ℂ) ∈ (V j).spectrum}).Nonempty := fun j ↦ by
    fin_cases j
    · exact ⟨0, by norm_num [B], by simpa using hspec 0⟩
    · exact ⟨1, by norm_num [B], by simpa using hspec 1⟩
  refine (support_jointSpectralPVM_eq_pi_spectrum_iff hV).mp
    (hall H 2 V hV hinf hunb) B hB_open hB_ne ?_
  have hB_meas : ∀ j : Fin 2, MeasurableSet (B j) := fun j ↦ (hB_open j).measurableSet
  rw [jointSpectralPVM_proj_pi hV B hB_meas]
  have hfin2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hcomm2 : (({0, 1} : Finset (Fin 2)) : Set (Fin 2)).Pairwise
      (Commute on fun j : Fin 2 ↦
        ((V j).realSpectralPVM (hV.isSelfAdjoint j)).proj (B j) (hB_meas j)) :=
    fun ⦃i⦄ _ ⦃j⦄ _ _ ↦ hV.commute_realSpectralPVM_proj i j (hB_meas i) (hB_meas j)
  rw [Finset.noncommProd_congr hfin2 (fun _ _ ↦ rfl) hcomm2,
    Finset.noncommProd_insert_of_notMem {1} 0 _ hcomm2 (by decide), Finset.noncommProd_singleton]
  exact (A.realSpectralPVM hA).proj_mul_eq_zero_of_disjoint (hB_meas 0) (hB_meas 1)
    (Set.disjoint_left.mpr fun t ht0 ht1 ↦ lt_asymm ht0 ht1)

end JointSpectrumCounterexamples
end LinearPMap

end
