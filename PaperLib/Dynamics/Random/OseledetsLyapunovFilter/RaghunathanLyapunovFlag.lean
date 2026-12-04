module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Trace
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Raghunathan's Deterministic Multiplicative Ergodic Filtration

This module proves Raghunathan's deterministic theorem constructing the Lyapunov filtration
`⊤ = V₀ > V₁ > ⋯ > V_r = ⊥` and exact directional exponential growth rates for any sequence
of invertible real operators `P n = B (n - 1) ∘ ⋯ ∘ B 0` with subexponential step growth and
convergent normalized logarithmic singular values.

## Main results

- `Dynamics.LivsicOseledetsBSG.raghunathan_deterministic_filtration`: existence of a strictly
  decreasing flag `V_sub` and strictly decreasing Lyapunov exponents `lamExp` with exact
  directional growth rates and singular-value multiplicities.
-/

public section

namespace Dynamics.LivsicOseledetsBSG

open Filter
open scoped Topology BigOperators RealInnerProductSpace

private lemma starProjection_congr
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K₁ K₂ : Submodule ℝ V} (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection := by
  subst h; rfl

private lemma spanIndices_univ
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) : b.spanIndices Set.univ = ⊤ := by
  rw [b.spanIndices_eq_span, Set.image_univ]
  exact Submodule.eq_top_iff'.mpr fun x ↦ by
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma starProjection_spanIndices_union
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) {s t : Set ι} (hst : Disjoint s t) :
    (b.spanIndices (s ∪ t)).starProjection =
      (b.spanIndices s).starProjection + (b.spanIndices t).starProjection := by
  ext x
  let p := (b.spanIndices s).starProjection x + (b.spanIndices t).starProjection x
  have hp_mem : p ∈ b.spanIndices (s ∪ t) :=
    add_mem (b.spanIndices_mono Set.subset_union_left (Submodule.starProjection_apply_mem _ _))
      (b.spanIndices_mono Set.subset_union_right (Submodule.starProjection_apply_mem _ _))
  have hxo : x - p ∈ (b.spanIndices (s ∪ t))ᗮ := by
    rw [b.orthogonal_spanIndices, b.mem_spanIndices_iff]
    intro i hi; rw [Set.notMem_compl_iff] at hi
    simp only [p, map_sub, map_add, PiLp.sub_apply, PiLp.add_apply, b.repr_apply_apply]
    rcases hi with his | hit
    · have hbs := b.mem_spanIndices_of_mem his
      have hbt : b i ∈ (b.spanIndices t)ᗮ :=
        b.orthogonal_spanIndices t ▸ b.mem_spanIndices_of_mem (hst.notMem_of_mem_left his)
      have hzero : ⟪b i, (b.spanIndices t).starProjection x⟫ = 0 := by
        rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.starProjection_apply_mem _ _) hbt
      rw [← (b.spanIndices s).inner_starProjection_left_eq_right (b i) x,
        Submodule.starProjection_eq_self_iff.mpr hbs, hzero]; ring
    · have hbt := b.mem_spanIndices_of_mem hit
      have hbs : b i ∈ (b.spanIndices s)ᗮ :=
        b.orthogonal_spanIndices s ▸ b.mem_spanIndices_of_mem (hst.notMem_of_mem_right hit)
      have hzero : ⟪b i, (b.spanIndices s).starProjection x⟫ = 0 := by
        rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.starProjection_apply_mem _ _) hbs
      rw [← (b.spanIndices t).inner_starProjection_left_eq_right (b i) x,
        Submodule.starProjection_eq_self_iff.mpr hbt, hzero]; ring
  change _ = p; exact Submodule.eq_starProjection_of_mem_orthogonal' hp_mem hxo (by dsimp [p]; abel)

private lemma starProjection_spanIndices_biUnion
    {V ι α : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (S : Finset α) (f : α → Set ι)
    (hdisj : (S : Set α).PairwiseDisjoint f) :
    (b.spanIndices (⋃ a ∈ S, f a)).starProjection =
      ∑ a ∈ S, (b.spanIndices (f a)).starProjection := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hbot : b.spanIndices (⋃ a ∈ (∅ : Finset α), f a) = ⊥ := by
      rw [b.spanIndices_eq_span]; simp
    rw [hbot, Submodule.starProjection_bot]
  | @insert a S ha ih =>
    have ha_disj : Disjoint (f a) (⋃ x ∈ S, f x) := by
      rw [Set.disjoint_iUnion₂_right]; intro x hx
      exact hdisj (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hx) (fun h ↦ ha (h ▸ hx))
    have hsub : (⋃ x ∈ insert a S, f x) = f a ∪ ⋃ x ∈ S, f x := by ext y; simp [Finset.mem_insert]
    rw [hsub, starProjection_spanIndices_union b ha_disj,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a S))), Finset.sum_insert ha]

private lemma starProjection_orthogonal_eq_sum
    {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : Set ι) (S : Finset κ)
    (f : κ → Set ι) (hdisj : Set.PairwiseDisjoint (S : Set κ) f) (hcompl : sᶜ = ⋃ k ∈ S, f k) :
    (b.spanIndices s)ᗮ.starProjection = ∑ k ∈ S, (b.spanIndices (f k)).starProjection := by
  classical
  rw [← starProjection_spanIndices_biUnion b S f hdisj]
  exact starProjection_congr (by rw [b.orthogonal_spanIndices, hcompl])

private lemma norm_starProjection_sub_starProjection_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (U W : Submodule ℝ V) (hdim : Module.finrank ℝ U = Module.finrank ℝ W)
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ u ∈ U, ‖Wᗮ.starProjection u‖ ≤ c * ‖u‖) :
    ‖U.starProjection - W.starProjection‖ ≤ 2 * c := by
  have hnorm_le_one : ∀ K : Submodule ℝ V, ‖K.starProjection‖ ≤ 1 := fun K ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      (K.norm_starProjection_apply_le x).trans (by rw [one_mul])
  have hpyth : ∀ (K : Submodule ℝ V) (x : V),
      ‖K.starProjection x‖ ^ 2 + ‖Kᗮ.starProjection x‖ ^ 2 = ‖x‖ ^ 2 := fun K x ↦ by
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_real (Submodule.inner_right_of_mem_orthogonal
      (Submodule.starProjection_apply_mem K x) (Submodule.starProjection_apply_mem Kᗮ x))
    rw [K.starProjection_add_starProjection_orthogonal x] at hadd; simpa [sq] using hadd.symm
  by_cases hc1 : 1 ≤ c
  · calc ‖U.starProjection - W.starProjection‖ ≤ ‖U.starProjection‖ + ‖W.starProjection‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hnorm_le_one U) (hnorm_le_one W)
      _ = 2 := by norm_num
      _ ≤ 2 * c := by linarith
  · push Not at hc1
    have hW_low : ∀ w ∈ W, ‖Uᗮ.starProjection w‖ ≤ c * ‖w‖ := by
      have hk_U : ∀ u ∈ U, (1 - c ^ 2) * ‖u‖ ^ 2 ≤ ‖W.starProjection u‖ ^ 2 := fun u hu ↦ by
        have hpy := hpyth W u
        have hbu : ‖Wᗮ.starProjection u‖ ^ 2 ≤ (c * ‖u‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (Wᗮ.starProjection u), mul_nonneg hc (norm_nonneg u)])
            (hbound u hu)
        nlinarith [mul_pow c ‖u‖ 2]
      intro w hw
      have hlow := Submodule.mul_norm_sq_le_norm_starProjection_sq_of_finrank_le U W hdim.ge hk_U hw
      have hpy := hpyth U w
      have hsq : ‖Uᗮ.starProjection w‖ ^ 2 ≤ (c * ‖w‖) ^ 2 := by nlinarith [mul_pow c ‖w‖ 2]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp hsq
    have hid_eq : U.starProjection - W.starProjection =
        U.starProjection ∘L Wᗮ.starProjection - Uᗮ.starProjection ∘L W.starProjection := by
      ext x; have h1 := W.starProjection_add_starProjection_orthogonal x
      have h2 := U.starProjection_add_starProjection_orthogonal (W.starProjection x)
      simp only [sub_apply, ContinuousLinearMap.comp_apply]
      have h3 : U.starProjection x =
          U.starProjection (W.starProjection x) + U.starProjection (Wᗮ.starProjection x) := by
        rw [← map_add, h1]
      have h4 : U.starProjection (W.starProjection x) =
          W.starProjection x - Uᗮ.starProjection (W.starProjection x) := eq_sub_of_add_eq h2
      rw [h3, h4]; abel
    have h1 : ‖U.starProjection ∘L Wᗮ.starProjection‖ ≤ c := by
      rw [Submodule.norm_starProjection_comp_starProjection_comm]
      exact ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ (hbound _
        (U.starProjection_apply_mem x)).trans (mul_le_mul_of_nonneg_left
          (U.norm_starProjection_apply_le x) hc)
    have h2 : ‖Uᗮ.starProjection ∘L W.starProjection‖ ≤ c :=
      ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ (hW_low _
        (W.starProjection_apply_mem x)).trans (mul_le_mul_of_nonneg_left
          (W.norm_starProjection_apply_le x) hc)
    rw [hid_eq]; exact (norm_sub_le _ _).trans (by linarith)

private lemma singularValues_block_starProjection_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] V) (s : Set (Fin (Module.finrank ℝ V)))
    {i_min i_max : Fin (Module.finrank ℝ V)}
    (hi : ∀ i ∈ s, i_min ≤ i ∧ i ≤ i_max) (x : V) :
    L.singularValues i_max ^ 2 * ‖(L.rightSingularBasis.spanIndices s).starProjection x‖ ≤
      L.singularValues i_min * ‖L x‖ := by
  classical
  let b := L.rightSingularBasis; let E := b.spanIndices s; let w := E.starProjection x
  have hw_mem : w ∈ E := Submodule.starProjection_apply_mem E x
  have hrepr_mem : ∀ i ∈ s, b.repr w i = b.repr x i := fun i his ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, ← E.inner_starProjection_left_eq_right (b i) x,
      Submodule.starProjection_eq_self_iff.mpr (b.mem_spanIndices_of_mem his)]
  have hrepr_nmem : ∀ i ∉ s, b.repr w i = 0 :=
    fun i hi_n ↦ b.repr_eq_zero_of_mem_spanIndices hw_mem hi_n
  have hw_sum : w = ∑ i : Fin (Module.finrank ℝ V), b.repr w i • b i := (b.sum_repr w).symm
  have hinner_ge : L.singularValues i_max ^ 2 * ‖w‖ ^ 2 ≤ ⟪L w, L x⟫ := by
    have hLinner : ⟪L w, L x⟫ =
        ∑ i : Fin (Module.finrank ℝ V), L.singularValues i ^ 2 * (b.repr w i) ^ 2 := by
      conv_lhs => rw [hw_sum, map_sum]; rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, real_inner_smul_left, L.inner_apply_rightSingularBasis i x,
        ← b.repr_apply_apply x i]
      change (b.repr w).ofLp i * (L.singularValues i ^ 2 * (b.repr x).ofLp i) = _
      by_cases his : i ∈ s
      · rw [hrepr_mem i his]; ring
      · rw [hrepr_nmem i his]; ring
    have hnorm_w : ‖w‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ V), (b.repr w i) ^ 2 := by
      rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hLinner, hnorm_w, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases his : i ∈ s
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (L.singularValues_nonneg _)
        (L.singularValues_antitone (hi i his).2) 2) (sq_nonneg _)
    · simp [hrepr_nmem i his]
  have hLw : ‖L w‖ ≤ L.singularValues i_min * ‖w‖ := L.norm_apply_le_singularValues_mul_norm
    (b.spanIndices_mono (fun i his ↦ show (i_min : ℕ) ≤ i from (hi i his).1) hw_mem)
  have hupper : ⟪L w, L x⟫ ≤ L.singularValues i_min * ‖w‖ * ‖L x‖ :=
    (real_inner_le_norm (L w) (L x)).trans (mul_le_mul_of_nonneg_right hLw (norm_nonneg _))
  rcases (norm_nonneg w).eq_or_lt with hw0 | hw_pos
  · change L.singularValues i_max ^ 2 * ‖w‖ ≤ _; rw [← hw0, mul_zero]
    exact mul_nonneg (L.singularValues_nonneg _) (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by linarith [hinner_ge, hupper] :
      L.singularValues i_max ^ 2 * ‖w‖ * ‖w‖ ≤ L.singularValues i_min * ‖L x‖ * ‖w‖) hw_pos

private lemma symmetric_idempotent_eq_starProjection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →L[ℝ] V) (h_idem : Q.comp Q = Q) (h_symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) :
    Q = (LinearMap.range (Q : V →ₗ[ℝ] V)).starProjection := by
  ext x; refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range.mpr ⟨x, rfl⟩) ?_).symm
  rintro _ ⟨z, rfl⟩; change ⟪x - Q x, Q z⟫ = 0
  rw [← h_symm, map_sub, ← ContinuousLinearMap.comp_apply, h_idem, sub_self, inner_zero_left]

private lemma continuous_linearMap_trace
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Continuous (fun T : V →L[ℝ] V ↦ LinearMap.trace ℝ V (T : V →ₗ[ℝ] V)) := by
  let tr : (V →L[ℝ] V) →ₗ[ℝ] ℝ :=
    { toFun := fun T ↦ LinearMap.trace ℝ V (T : V →ₗ[ℝ] V)
      map_add' := fun T₁ T₂ ↦ by simp [map_add]
      map_smul' := fun c T ↦ by simp [map_smul] }
  exact tr.continuous_of_finiteDimensional

private lemma pos_norm_of_equiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] (e : V ≃L[ℝ] V) :
    0 < ‖(e : V →L[ℝ] V)‖ := by
  refine norm_pos_iff.mpr fun h ↦ ?_; obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hev : (e : V →L[ℝ] V) v = 0 := by simpa using congrArg (fun f : V →L[ℝ] V ↦ f v) h
  exact hv (e.injective (hev.trans e.map_zero.symm))

private lemma exp_posLog_ge_norm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] (e : V ≃L[ℝ] V) :
    ‖(e : V →L[ℝ] V)‖ ≤ Real.exp (Real.posLog ‖(e : V →L[ℝ] V)‖) := by
  calc ‖(e : V →L[ℝ] V)‖ = Real.exp (Real.log ‖(e : V →L[ℝ] V)‖) :=
        (Real.exp_log (pos_norm_of_equiv e)).symm
    _ ≤ Real.exp (Real.posLog ‖(e : V →L[ℝ] V)‖) :=
        Real.exp_le_exp.mpr (by rw [Real.posLog_def]; exact le_max_right _ _)

private lemma eventually_log_singularValues_and_step_bounds
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] (B P : ℕ → V ≃L[ℝ] V) (μ : Fin (Module.finrank ℝ V) → ℝ)
    (hB_subexp : Tendsto (fun n : ℕ ↦ (Real.posLog ‖(B n : V →L[ℝ] V)‖ +
      Real.posLog ‖((B n).symm : V →L[ℝ] V)‖) / (n : ℝ)) atTop (𝓝 0))
    (hσ_lim : ∀ i : Fin (Module.finrank ℝ V),
      Tendsto (fun n : ℕ ↦ Real.log (((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
        (n : ℝ)) atTop (𝓝 (μ i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      (‖(B k : V →L[ℝ] V)‖ ≤ Real.exp (δ * (k : ℝ)) ∧
       ‖((B k).symm : V →L[ℝ] V)‖ ≤ Real.exp (δ * (k : ℝ))) ∧
      ∀ i : Fin (Module.finrank ℝ V),
        0 < ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i ∧
        Real.exp ((μ i - δ) * (k : ℝ)) ≤
          ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i ∧
        ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i ≤ Real.exp ((μ i + δ) * (k : ℝ)) := by
  have hB_ev : ∀ᶠ k : ℕ in atTop,
      ‖(B k : V →L[ℝ] V)‖ ≤ Real.exp (δ * (k : ℝ)) ∧
      ‖((B k).symm : V →L[ℝ] V)‖ ≤ Real.exp (δ * (k : ℝ)) := by
    filter_upwards [(tendsto_order.mp hB_subexp).2 δ hδ, eventually_ge_atTop (1 : ℕ)] with k hk hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hsum_le : Real.posLog ‖(B k : V →L[ℝ] V)‖ +
        Real.posLog ‖((B k).symm : V →L[ℝ] V)‖ ≤ δ * (k : ℝ) := ((div_lt_iff₀ hk_pos).mp hk).le
    exact ⟨(exp_posLog_ge_norm (B k)).trans (Real.exp_le_exp.mpr
        (by linarith [Real.posLog_nonneg (x := ‖((B k).symm : V →L[ℝ] V)‖)])),
      (exp_posLog_ge_norm (B k).symm).trans (Real.exp_le_exp.mpr
        (by linarith [Real.posLog_nonneg (x := ‖(B k : V →L[ℝ] V)‖)]))⟩
  have hσ_ev : ∀ i : Fin (Module.finrank ℝ V), ∀ᶠ k : ℕ in atTop,
      0 < ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i ∧
      Real.exp ((μ i - δ) * (k : ℝ)) ≤ ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i ∧
      ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i ≤ Real.exp ((μ i + δ) * (k : ℝ)) := by
    intro i; filter_upwards [(tendsto_order.mp (hσ_lim i)).1 (μ i - δ) (by linarith),
      (tendsto_order.mp (hσ_lim i)).2 (μ i + δ) (by linarith),
      eventually_ge_atTop (1 : ℕ)] with k hlo hhi hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hpos : 0 < ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i :=
      ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).injective_iff_forall_lt_finrank_singularValues_pos.mp
        (P k).injective i.1 i.2
    have hlog := Real.exp_log hpos
    refine ⟨hpos, ?_, ?_⟩
    · rw [← hlog]; exact Real.exp_le_exp.mpr ((lt_div_iff₀ hk_pos).mp hlo).le
    · rw [← hlog]; exact Real.exp_le_exp.mpr ((div_lt_iff₀ hk_pos).mp hhi).le
  obtain ⟨(K : ℕ), hK⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℕ)).and (hB_ev.and (eventually_all.mpr hσ_ev)))
  exact ⟨max K 1, le_max_right _ _, fun k hk ↦ (hK k (le_trans (le_max_left _ _) hk)).2⟩

private lemma singularValues_angle_of_exp_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] V) (s_t : Set (Fin (Module.finrank ℝ V)))
    {i_min i_max : Fin (Module.finrank ℝ V)}
    (hi_t : ∀ i ∈ s_t, i_min ≤ i ∧ i ≤ i_max) {a_lo a_hi a_u : ℝ}
    (hs_lo : 0 < L.singularValues i_max ∧ Real.exp a_lo ≤ L.singularValues i_max)
    (hs_hi : L.singularValues i_min ≤ Real.exp a_hi)
    {u : V} (hLu : ‖L u‖ ≤ Real.exp a_u * ‖u‖) :
    ‖(L.rightSingularBasis.spanIndices s_t).starProjection u‖ ≤
      Real.exp (a_hi + a_u - 2 * a_lo) * ‖u‖ := by
  have h1 := (singularValues_block_starProjection_bound L s_t hi_t u).trans
    (mul_le_mul_of_nonneg_left hLu (L.singularValues_nonneg _))
  have hdiv : ‖(L.rightSingularBasis.spanIndices s_t).starProjection u‖ ≤
      (L.singularValues i_min * Real.exp a_u / L.singularValues i_max ^ 2) * ‖u‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hs_lo.1 2)]; linarith
  refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  have hnum : L.singularValues i_min * Real.exp a_u ≤ Real.exp (a_hi + a_u) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hs_hi (Real.exp_pos _).le
  have hden : Real.exp (2 * a_lo) ≤ L.singularValues i_max ^ 2 := by
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le hs_lo.2 2
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at hp
  exact (div_le_div₀ (by positivity) hnum (Real.exp_pos _) hden).trans
    (by rw [← Real.exp_sub])

private lemma singularValues_forward_block_angle_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (B P : ℕ → V ≃L[ℝ] V)
    (hP_succ : ∀ n, (P (n + 1) : V →L[ℝ] V) = (B n : V →L[ℝ] V).comp (P n : V →L[ℝ] V))
    (k : ℕ) (δ lam_t lam_s L_max : ℝ) (hL_t : -lam_t ≤ L_max)
    (i_t_min i_t_max i_s_min : Fin (Module.finrank ℝ V))
    (s_t : Set (Fin (Module.finrank ℝ V))) (hi_t : ∀ i ∈ s_t, i_t_min ≤ i ∧ i ≤ i_t_max)
    (hB_le : ‖(B k : V →L[ℝ] V)‖ ≤ Real.exp (δ * (k : ℝ)))
    (hs_t_lo : 0 < ((P (k + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_t_max ∧
      Real.exp ((lam_t - δ) * ((k : ℝ) + 1)) ≤
        ((P (k + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_t_max)
    (hs_t_hi : ((P (k + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_t_min ≤
      Real.exp ((lam_t + δ) * ((k : ℝ) + 1)))
    (hs_s_hi : ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_s_min ≤
      Real.exp ((lam_s + δ) * (k : ℝ)))
    {u : V} (hu : ‖(P k : V →L[ℝ] V) u‖ ≤
      ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_s_min * ‖u‖) :
    ‖(((P (k + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).rightSingularBasis.spanIndices s_t).starProjection
        u‖ ≤ Real.exp ((lam_s - lam_t + 5 * δ) * (k : ℝ) + (3 * δ + L_max)) * ‖u‖ := by
  have hLu : ‖((P (k + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V) u‖ ≤
      Real.exp (δ * (k : ℝ) + (lam_s + δ) * (k : ℝ)) * ‖u‖ := by
    change ‖(P (k + 1) : V →L[ℝ] V) u‖ ≤ _; rw [hP_succ k, ContinuousLinearMap.comp_apply]
    have h1 := ((B k : V →L[ℝ] V).le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    rw [← mul_assoc] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    rw [Real.exp_add]
    exact mul_le_mul hB_le hs_s_hi ((P k : V →L[ℝ] V).toLinearMap.singularValues_nonneg _)
      (Real.exp_pos _).le
  refine (singularValues_angle_of_exp_bound ((P (k + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V) s_t hi_t
    hs_t_lo hs_t_hi hLu).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg u))
  linarith

private lemma singularValues_backward_block_angle_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (B P : ℕ → V ≃L[ℝ] V)
    (hP_succ : ∀ n, (P (n + 1) : V →L[ℝ] V) = (B n : V →L[ℝ] V).comp (P n : V →L[ℝ] V))
    (k : ℕ) (δ lam_t lam_s L_max : ℝ) (hL_s : lam_s ≤ L_max)
    (i_t_min i_t_max i_s_min : Fin (Module.finrank ℝ V))
    (s_t : Set (Fin (Module.finrank ℝ V))) (hi_t : ∀ i ∈ s_t, i_t_min ≤ i ∧ i ≤ i_t_max)
    (hB_inv_le : ‖((B k).symm : V →L[ℝ] V)‖ ≤ Real.exp (δ * (k : ℝ)))
    (hs_t_lo : 0 < ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_t_max ∧
      Real.exp ((lam_t - δ) * (k : ℝ)) ≤ ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_t_max)
    (hs_t_hi : ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_t_min ≤
      Real.exp ((lam_t + δ) * (k : ℝ)))
    (hs_s_hi : ((P (k + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_s_min ≤
      Real.exp ((lam_s + δ) * ((k : ℝ) + 1)))
    {u : V} (hu : ‖(P (k + 1) : V →L[ℝ] V) u‖ ≤
      ((P (k + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i_s_min * ‖u‖) :
    ‖(((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).rightSingularBasis.spanIndices s_t).starProjection u‖ ≤
      Real.exp ((lam_s - lam_t + 5 * δ) * (k : ℝ) + (δ + L_max)) * ‖u‖ := by
  have hLu : ‖((P k : V →L[ℝ] V) : V →ₗ[ℝ] V) u‖ ≤
      Real.exp (δ * (k : ℝ) + (lam_s + δ) * ((k : ℝ) + 1)) * ‖u‖ := by
    have heq : (P k : V →L[ℝ] V) u = ((B k).symm : V →L[ℝ] V) ((P (k + 1) : V →L[ℝ] V) u) := by
      rw [hP_succ k, ContinuousLinearMap.comp_apply]; simp
    change ‖(P k : V →L[ℝ] V) u‖ ≤ _; rw [heq]
    have h1 := (((B k).symm : V →L[ℝ] V).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    rw [← mul_assoc] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    rw [Real.exp_add]
    exact mul_le_mul hB_inv_le hs_s_hi
      ((P (k + 1) : V →L[ℝ] V).toLinearMap.singularValues_nonneg _) (Real.exp_pos _).le
  refine (singularValues_angle_of_exp_bound ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V) s_t hi_t
    hs_t_lo hs_t_hi hLu).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg u))
  linarith

private theorem raghunathan_backward_upper_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] (B P : ℕ → V ≃L[ℝ] V)
    (hP_succ : ∀ n, (P (n + 1) : V →L[ℝ] V) = (B n : V →L[ℝ] V).comp (P n : V →L[ℝ] V))
    (μ : Fin (Module.finrank ℝ V) → ℝ)
    (hB_subexp : Tendsto (fun n : ℕ ↦ (Real.posLog ‖(B n : V →L[ℝ] V)‖ +
      Real.posLog ‖((B n).symm : V →L[ℝ] V)‖) / (n : ℝ)) atTop (𝓝 0))
    (hσ_lim : ∀ i : Fin (Module.finrank ℝ V),
      Tendsto (fun n : ℕ ↦ Real.log (((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
        (n : ℝ)) atTop (𝓝 (μ i)))
    {r : ℕ} (lamExp : Fin r → ℝ) (hlam_anti : StrictAnti lamExp)
    (B_set : Fin r → Set (Fin (Module.finrank ℝ V)))
    (I_set : Fin (r + 1) → Set (Fin (Module.finrank ℝ V)))
    (i_min i_max : Fin r → Fin (Module.finrank ℝ V))
    (hi_block : ∀ t, ∀ i ∈ B_set t, i_min t ≤ i ∧ i ≤ i_max t)
    (hI_min_le : ∀ j : Fin r, ∀ i ∈ I_set j.castSucc, i_min j ≤ i)
    (hi_min_mem : ∀ t, μ (i_min t) = lamExp t) (hi_max_mem : ∀ t, μ (i_max t) = lamExp t)
    (hB_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin r)) B_set)
    (hI_compl : ∀ j : Fin r,
      (I_set j.castSucc)ᶜ = ⋃ t ∈ Finset.univ.filter (fun t : Fin r ↦ t < j), B_set t)
    (Q : Fin (r + 1) → V →L[ℝ] V)
    (hQ_lim : ∀ j : Fin (r + 1), Tendsto (fun n ↦
      ((((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).rightSingularBasis.spanIndices (I_set j)).starProjection))
      atTop (𝓝 (Q j)))
    (j : Fin r) (hj_pos : 0 < j.1) (v : V) (hv : Q j.castSucc v = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ‖(P k : V →L[ℝ] V) v‖ ≤ C * Real.exp ((lamExp j + ε / 2) * (k : ℝ)) * ‖v‖ := by
  classical
  let d := Module.finrank ℝ V
  let b : ℕ → OrthonormalBasis (Fin d) ℝ V :=
    fun n ↦ ((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).rightSingularBasis
  let U : ℕ → Fin (r + 1) → Submodule ℝ V := fun n k_j ↦ (b n).spanIndices (I_set k_j)
  let Q_n : ℕ → Fin (r + 1) → V →L[ℝ] V := fun n k_j ↦ (U n k_j).starProjection
  let E_n : ℕ → Fin r → Submodule ℝ V := fun n t ↦ (b n).spanIndices (B_set t)
  let π_n : ℕ → Fin r → V →L[ℝ] V := fun n t ↦ (E_n n t).starProjection
  have hr_pos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) j.2
  let T_lt : Finset (Fin r) := Finset.univ.filter (fun t : Fin r ↦ t < j)
  have hT_ne : T_lt.Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos⟩⟩
  let S_pairs : Finset (Fin r × Fin r) := Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2)
  have hS_ne : S_pairs.Nonempty :=
    ⟨(⟨0, hr_pos⟩, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos⟩⟩
  let gap_pair : ℝ := S_pairs.inf' hS_ne (fun p ↦ lamExp p.1 - lamExp p.2)
  have hgap_pair_pos : 0 < gap_pair := by
    rw [Finset.lt_inf'_iff]; intro p hp; exact sub_pos.mpr (hlam_anti (Finset.mem_filter.mp hp).2)
  have hgap_pair_le : ∀ a c : Fin r, a < c → gap_pair ≤ lamExp a - lamExp c := fun a c hac ↦
    Finset.inf'_le (f := fun p : Fin r × Fin r ↦ lamExp p.1 - lamExp p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, c), hac⟩)
  let L_max : ℝ := (Finset.univ.image (fun t : Fin r ↦ |lamExp t|)).max'
    ⟨|lamExp ⟨0, hr_pos⟩|, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hL_max : ∀ t : Fin r, -lamExp t ≤ L_max ∧ lamExp t ≤ L_max := fun t ↦ by
    have h : |lamExp t| ≤ L_max := Finset.le_max' (Finset.univ.image (fun s : Fin r ↦ |lamExp s|))
      |lamExp t| (Finset.mem_image_of_mem (fun s : Fin r ↦ |lamExp s|) (Finset.mem_univ t))
    exact ⟨neg_le.mp (abs_le.mp h).1, (abs_le.mp h).2⟩
  let δ : ℝ := min (ε / (20 * ((r : ℝ) + 1))) (gap_pair / (20 * ((r : ℝ) + 1)))
  have hδ_pos : 0 < δ := by positivity
  let α : ℝ := 10 * δ; let ε_t : Fin r → ℝ := fun t ↦ ((r : ℝ) - (t.1 : ℝ)) * α
  have hε_t_bounds : ∀ t ∈ T_lt, 10 * δ ≤ ε_t t ∧ (δ + ε_t t ≤ ε / 2 ∧ ε_t t ≤ gap_pair / 2) := by
    intro t ht
    have ht_lt : t.1 < r := lt_trans (Finset.mem_filter.mp ht).2 j.2
    have hr_sub : (1 : ℝ) ≤ (r : ℝ) - (t.1 : ℝ) := by
      have h : (1 : ℝ) + (t.1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 + t.1 ≤ r by omega)
      linarith
    have hlo : 10 * δ ≤ ε_t t := by dsimp only [ε_t, α]; nlinarith
    have hup_r : ε_t t ≤ 10 * (r : ℝ) * δ := by
      dsimp only [ε_t, α]
      have hrt : (r : ℝ) - (t.1 : ℝ) ≤ (r : ℝ) := by
        linarith [show (0 : ℝ) ≤ (t.1 : ℝ) by positivity]
      nlinarith
    have hδ_eps : 20 * ((r : ℝ) + 1) * δ ≤ ε := (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
    have hδ_gap : 20 * ((r : ℝ) + 1) * δ ≤ gap_pair :=
      (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    exact ⟨hlo, by linarith, by linarith⟩
  let η : ℝ := gap_pair / 2; let η₀ : ℝ := 5 * δ; let C₁ : ℝ := Real.exp (3 * δ + L_max)
  have hη₀_pos : 0 < η₀ := by positivity
  have hexp_lt_one : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by dsimp only [η]; linarith)
  let β : ℝ := Real.exp (-η) + (1 - Real.exp (-η)) / 2
  have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith [Real.exp_pos (-η)]
  let M_c : ℝ := C₁ / (1 - β)
  have hM_c_pos : 0 < M_c := div_pos (Real.exp_pos _) (by dsimp only [β]; linarith)
  let w : Fin r → ℕ → ℝ := fun t k ↦ Real.exp ((lamExp t - lamExp j - ε_t t) * (k : ℝ))
  have hw_pos : ∀ t k, 0 < w t k := fun t k ↦ Real.exp_pos _
  have hw_diag : ∀ t ∈ T_lt, ∀ n : ℕ, w t n ≤ Real.exp (-η) * w t (n + 1) := by
    intro t ht n; dsimp only [w]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hgap_tj : gap_pair ≤ lamExp t - lamExp j := hgap_pair_le t j (Finset.mem_filter.mp ht).2
    have hη_le : η ≤ lamExp t - lamExp j - ε_t t := by
      have := (hε_t_bounds t ht).2.2; dsimp only [η]; linarith
    push_cast; linarith
  obtain ⟨K₀, _, hK₀⟩ := eventually_log_singularValues_and_step_bounds B P μ hB_subexp hσ_lim hδ_pos
  have hstep_ineq : ∀ n : ℕ, K₀ ≤ n → ∀ u : V, ∀ t ∈ T_lt,
      w t n * ‖π_n n t u‖ ≤ Real.exp (-η) * (w t (n + 1) * ‖π_n (n + 1) t u‖) +
          ∑ s ∈ T_lt.erase t, C₁ * Real.exp (-η₀ * (n : ℝ)) * (w s (n + 1) * ‖π_n (n + 1) s u‖) +
          C₁ * ‖u‖ := by
    intro n hn u t ht; have hn0 := hK₀ n hn; have hn1 := hK₀ (n + 1) (by omega)
    have hcomp_eq : (U (n + 1) j.castSucc)ᗮ.starProjection = ∑ s ∈ T_lt, π_n (n + 1) s :=
      starProjection_orthogonal_eq_sum (b (n + 1)) (I_set j.castSucc) T_lt B_set
        (hB_disj.subset (Set.subset_univ _)) (hI_compl j)
    have hu_decomp : u = Q_n (n + 1) j.castSucc u + ∑ s ∈ T_lt, π_n (n + 1) s u := by
      have h1 := (U (n + 1) j.castSucc).starProjection_add_starProjection_orthogonal u
      rw [hcomp_eq, FunLike.coe_sum, Finset.sum_apply] at h1; exact h1.symm
    have hnorm_sum : ‖π_n n t u‖ ≤ ‖π_n n t (π_n (n + 1) t u)‖ +
        ∑ s ∈ T_lt.erase t, ‖π_n n t (π_n (n + 1) s u)‖ + ‖π_n n t (Q_n (n + 1) j.castSucc u)‖ := by
      have hmap : π_n n t u = (π_n n t (π_n (n + 1) t u) +
          ∑ s ∈ T_lt.erase t, π_n n t (π_n (n + 1) s u)) + π_n n t (Q_n (n + 1) j.castSucc u) := by
        conv_lhs => rw [hu_decomp, map_add, map_sum, ← Finset.add_sum_erase T_lt _ ht]
        abel
      rw [hmap]; exact (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) le_rfl)
    have hmul_sum : w t n * ‖π_n n t u‖ ≤ w t n * ‖π_n n t (π_n (n + 1) t u)‖ +
        ∑ s ∈ T_lt.erase t, w t n * ‖π_n n t (π_n (n + 1) s u)‖ +
        w t n * ‖π_n n t (Q_n (n + 1) j.castSucc u)‖ := by
      simpa only [mul_add, Finset.mul_sum] using mul_le_mul_of_nonneg_left hnorm_sum (hw_pos t n).le
    have hdiag : w t n * ‖π_n n t (π_n (n + 1) t u)‖ ≤
        Real.exp (-η) * (w t (n + 1) * ‖π_n (n + 1) t u‖) := by
      have h1 := mul_le_mul_of_nonneg_left
        ((E_n n t).norm_starProjection_apply_le (π_n (n + 1) t u)) (hw_pos t n).le
      have h2 := mul_le_mul_of_nonneg_right (hw_diag t ht n) (norm_nonneg (π_n (n + 1) t u))
      linarith
    have htail : w t n * ‖π_n n t (Q_n (n + 1) j.castSucc u)‖ ≤ C₁ * ‖u‖ := by
      have e1 := hn0.2 (i_max t); rw [hi_max_mem t] at e1
      have e2 := (hn0.2 (i_min t)).2.2; rw [hi_min_mem t] at e2
      have e3 := (hn1.2 (i_min j)).2.2; rw [hi_min_mem j] at e3
      have hPQ : ‖(P (n + 1) : V →L[ℝ] V) (Q_n (n + 1) j.castSucc u)‖ ≤
          ((P (n + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues (i_min j) *
            ‖Q_n (n + 1) j.castSucc u‖ :=
        ((P (n + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).norm_apply_le_singularValues_mul_norm
          ((b (n + 1)).spanIndices_mono (fun i hi ↦ show (i_min j : ℕ) ≤ i from hI_min_le j i hi)
            (Submodule.starProjection_apply_mem (U (n + 1) j.castSucc) u))
      have hbk := singularValues_backward_block_angle_le B P hP_succ n δ (lamExp t) (lamExp j)
        L_max (hL_max j).2 (i_min t) (i_max t) (i_min j) (B_set t) (hi_block t) hn0.1.2
        ⟨e1.1, e1.2.1⟩ e2 (by push_cast at e3; exact e3) hPQ
      have hQu : ‖Q_n (n + 1) j.castSucc u‖ ≤ ‖u‖ :=
        (U (n + 1) j.castSucc).norm_starProjection_apply_le u
      have hwt : w t n * Real.exp ((lamExp j - lamExp t + 5 * δ) * (n : ℝ) + (δ + L_max)) ≤ C₁ := by
        dsimp only [w, C₁]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hnn : (5 * δ - ε_t t) * (n : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [(hε_t_bounds t ht).1]) (Nat.cast_nonneg n)
        linarith
      have h1 := mul_le_mul_of_nonneg_left hbk (hw_pos t n).le
      rw [← mul_assoc] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hQu
        (mul_nonneg (hw_pos t n).le (Real.exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_right hwt (norm_nonneg u)))
    have hoff : ∀ s ∈ T_lt.erase t, w t n * ‖π_n n t (π_n (n + 1) s u)‖ ≤
        C₁ * Real.exp (-η₀ * (n : ℝ)) * (w s (n + 1) * ‖π_n (n + 1) s u‖) := by
      intro s hs; have hs_mem : s ∈ T_lt := (Finset.mem_erase.mp hs).2
      have hne : s ≠ t := (Finset.mem_erase.mp hs).1
      have hw_ratio : w t n / w s (n + 1) ≤
          Real.exp ((lamExp t - lamExp s + ε_t s - ε_t t) * (n : ℝ)) := by
        dsimp only [w]; rw [← Real.exp_sub]; apply Real.exp_le_exp.mpr
        have hgap_sj : gap_pair ≤ lamExp s - lamExp j :=
          hgap_pair_le s j (Finset.mem_filter.mp hs_mem).2
        have hs_pos : 0 ≤ lamExp s - lamExp j - ε_t s := by linarith [(hε_t_bounds s hs_mem).2.2]
        push_cast; linarith
      have hwrap : w t n * ‖π_n n t (π_n (n + 1) s u)‖ ≤
          C₁ * Real.exp (-η₀ * (n : ℝ)) * (w s (n + 1) * ‖π_n (n + 1) s u‖) ↔
          (w t n / w s (n + 1)) * ‖π_n n t (π_n (n + 1) s u)‖ ≤
            C₁ * Real.exp (-η₀ * (n : ℝ)) * ‖π_n (n + 1) s u‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hw_pos s (n + 1))]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hwrap]; rcases lt_or_gt_of_ne hne with hst | hts
      · have hπ_idem : π_n (n + 1) s (π_n (n + 1) s u) = π_n (n + 1) s u :=
          Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
        have hcomm : ‖(π_n n t).comp (π_n (n + 1) s)‖ = ‖(π_n (n + 1) s).comp (π_n n t)‖ :=
          Submodule.norm_starProjection_comp_starProjection_comm (E_n n t) (E_n (n + 1) s)
        have hcomp_bound : ‖(π_n (n + 1) s).comp (π_n n t)‖ ≤
            Real.exp ((lamExp t - lamExp s + 5 * δ) * (n : ℝ) + (3 * δ + L_max)) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun z ↦ ?_
          have e1 := hn1.2 (i_max s); rw [hi_max_mem s] at e1
          have e2 := (hn1.2 (i_min s)).2.2; rw [hi_min_mem s] at e2
          have e3 := (hn0.2 (i_min t)).2.2; rw [hi_min_mem t] at e3
          have hPz : ‖(P n : V →L[ℝ] V) (π_n n t z)‖ ≤
              ((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues (i_min t) * ‖π_n n t z‖ :=
            ((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).norm_apply_le_singularValues_mul_norm
              ((b n).spanIndices_mono (fun i hi ↦ show (i_min t : ℕ) ≤ i from (hi_block t i hi).1)
                (Submodule.starProjection_apply_mem (E_n n t) z))
          have hfwd := singularValues_forward_block_angle_le B P hP_succ n δ (lamExp s) (lamExp t)
            L_max (hL_max s).1 (i_min s) (i_max s) (i_min t) (B_set s) (hi_block s) hn0.1.1
            ⟨e1.1, by push_cast at e1; exact e1.2.1⟩ (by push_cast at e2; exact e2) e3 hPz
          exact hfwd.trans (mul_le_mul_of_nonneg_left ((E_n n t).norm_starProjection_apply_le z)
            (Real.exp_pos _).le)
        have hnorm_st : ‖π_n n t (π_n (n + 1) s u)‖ ≤
            Real.exp ((lamExp t - lamExp s + 5 * δ) * (n : ℝ) + (3 * δ + L_max)) *
              ‖π_n (n + 1) s u‖ := by
          conv_lhs => rw [← hπ_idem]
          change ‖((π_n n t).comp (π_n (n + 1) s)) (π_n (n + 1) s u)‖ ≤ _
          exact (((π_n n t).comp (π_n (n + 1) s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hcomm ▸ hcomp_bound) (norm_nonneg _))
        have hexp_st : (w t n / w s (n + 1)) *
              Real.exp ((lamExp t - lamExp s + 5 * δ) * (n : ℝ) + (3 * δ + L_max)) ≤
            C₁ * Real.exp (-η₀ * (n : ℝ)) := by
          refine (mul_le_mul_of_nonneg_right hw_ratio (Real.exp_pos _).le).trans ?_
          dsimp only [C₁]; rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hgap_st : gap_pair ≤ lamExp s - lamExp t := hgap_pair_le s t hst
          have hs_le : ε_t s ≤ gap_pair / 2 := (hε_t_bounds s hs_mem).2.2
          have hη₀_gap : η₀ ≤ gap_pair / 2 := by
            have h2 : 20 * ((r : ℝ) + 1) * δ ≤ gap_pair :=
              (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
            have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
            dsimp only [η₀]; nlinarith
          have ht_nn : 0 ≤ ε_t t := by linarith [(hε_t_bounds t ht).1]
          have hcoeff : 2 * (lamExp t - lamExp s) + (5 * δ + ε_t s - ε_t t) ≤ -η₀ := by
            dsimp only [η₀] at *; linarith
          linarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)]
        have h1 := mul_le_mul_of_nonneg_left hnorm_st
          (div_nonneg (hw_pos t n).le (hw_pos s (n + 1)).le)
        rw [← mul_assoc] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hexp_st (norm_nonneg _))
      · have e1 := hn0.2 (i_max t); rw [hi_max_mem t] at e1
        have e2 := (hn0.2 (i_min t)).2.2; rw [hi_min_mem t] at e2
        have e3 := (hn1.2 (i_min s)).2.2; rw [hi_min_mem s] at e3
        have hPs : ‖(P (n + 1) : V →L[ℝ] V) (π_n (n + 1) s u)‖ ≤
            ((P (n + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues (i_min s) * ‖π_n (n + 1) s u‖ :=
          ((P (n + 1) : V →L[ℝ] V) : V →ₗ[ℝ] V).norm_apply_le_singularValues_mul_norm
            ((b (n + 1)).spanIndices_mono
              (fun i hi ↦ show (i_min s : ℕ) ≤ i from (hi_block s i hi).1)
              (Submodule.starProjection_apply_mem (E_n (n + 1) s) u))
        have hbk := singularValues_backward_block_angle_le B P hP_succ n δ (lamExp t) (lamExp s)
          L_max (hL_max s).2 (i_min t) (i_max t) (i_min s) (B_set t) (hi_block t) hn0.1.2
          ⟨e1.1, e1.2.1⟩ e2 (by push_cast at e3; exact e3) hPs
        have hexp_ts : (w t n / w s (n + 1)) *
              Real.exp ((lamExp s - lamExp t + 5 * δ) * (n : ℝ) + (δ + L_max)) ≤
            C₁ * Real.exp (-η₀ * (n : ℝ)) := by
          refine (mul_le_mul_of_nonneg_right hw_ratio (Real.exp_pos _).le).trans ?_
          dsimp only [C₁]; rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hdiff_ε : ε_t s - ε_t t ≤ -α := by
            dsimp only [ε_t]
            have hst1 : (1 : ℝ) + (t.1 : ℝ) ≤ (s.1 : ℝ) := by
              have hts' : 1 + t.1 ≤ s.1 := by have : t.1 < s.1 := hts; omega
              exact_mod_cast hts'
            nlinarith
          have hcoeff : 5 * δ + ε_t s - ε_t t ≤ -η₀ := by dsimp only [η₀, α] at *; linarith
          linarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)]
        have h1 := mul_le_mul_of_nonneg_left hbk (div_nonneg (hw_pos t n).le (hw_pos s (n + 1)).le)
        rw [← mul_assoc] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hexp_ts (norm_nonneg _))
    exact hmul_sum.trans (add_le_add (add_le_add hdiag (Finset.sum_le_sum hoff)) htail)
  have hK₁_exists : ∃ K₁ : ℕ, ∀ n : ℕ, K₁ ≤ n →
      K₀ ≤ n ∧ (T_lt.card : ℝ) * C₁ * Real.exp (-η₀ * (n : ℝ)) < (1 - Real.exp (-η)) / 2 := by
    have hkill : Tendsto (fun n : ℕ ↦ (T_lt.card : ℝ) * C₁ * Real.exp (-η₀ * (n : ℝ)))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ -η₀ * (n : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη₀_pos) tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (T_lt.card : ℝ) * C₁)).mul
        (Real.tendsto_exp_atBot.comp hmul)
    exact eventually_atTop.mp ((eventually_ge_atTop K₀).and
      ((tendsto_order.mp hkill).2 ((1 - Real.exp (-η)) / 2) (by linarith)))
  obtain ⟨K₁, hK₁⟩ := hK₁_exists
  have hΦ_bound : ∀ m k : ℕ, K₁ ≤ k → k ≤ m → ∀ t ∈ T_lt,
      w t k * ‖π_n k t (Q_n m j.castSucc v)‖ ≤ M_c * ‖v‖ := by
    intro m k hk hkm
    let Φ : ℕ → ℝ := fun n ↦ T_lt.sup' hT_ne fun t ↦ w t n * ‖π_n n t (Q_n m j.castSucc v)‖
    have hΦ_m : Φ m = 0 := by
      dsimp only [Φ]
      have hzero : ∀ t ∈ T_lt, w t m * ‖π_n m t (Q_n m j.castSucc v)‖ = 0 := fun t ht ↦ by
        have hdisj_t : Disjoint (I_set j.castSucc) (B_set t) := by
          rw [Set.disjoint_left]; intro i hi1 hi2
          exact (by rw [hI_compl j]; exact Set.mem_biUnion ht hi2 : i ∈ (I_set j.castSucc)ᶜ) hi1
        have hU_orth : U m j.castSucc ≤ (E_n m t)ᗮ := by
          dsimp only [U, E_n]; rw [(b m).orthogonal_spanIndices]
          exact (b m).spanIndices_mono (Set.subset_compl_iff_disjoint_right.mpr hdisj_t)
        have hq_mem : Q_n m j.castSucc v ∈ (E_n m t)ᗮ :=
          hU_orth (Submodule.starProjection_apply_mem (U m j.castSucc) v)
        have hπ0 : π_n m t (Q_n m j.castSucc v) = 0 :=
          Submodule.eq_starProjection_of_mem_orthogonal' (Submodule.zero_mem (E_n m t)) hq_mem
            (zero_add _).symm
        simp [hπ0]
      have h1 : T_lt.sup' hT_ne (fun t ↦ w t m * ‖π_n m t (Q_n m j.castSucc v)‖) ≤ 0 :=
        Finset.sup'_le hT_ne _ fun t ht ↦ (hzero t ht).le
      have h2 : 0 ≤ T_lt.sup' hT_ne (fun t ↦ w t m * ‖π_n m t (Q_n m j.castSucc v)‖) :=
        le_trans (mul_nonneg (hw_pos _ _).le (norm_nonneg _))
          (Finset.le_sup' (fun t ↦ w t m * ‖π_n m t (Q_n m j.castSucc v)‖) hT_ne.choose_spec)
      linarith
    have hΦ_step : ∀ n : ℕ, K₁ ≤ n → Φ n ≤ β * Φ (n + 1) + C₁ * ‖v‖ := fun n hn ↦ by
      have hn0 : K₀ ≤ n := le_trans (hK₁ n hn).1 le_rfl
      have hcard_le : (T_lt.card : ℝ) * C₁ * Real.exp (-η₀ * (n : ℝ)) ≤
          (1 - Real.exp (-η)) / 2 := (hK₁ n hn).2.le
      have hΦ_nn : 0 ≤ Φ (n + 1) := le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (Finset.le_sup' (fun t ↦ w t (n + 1) * ‖π_n (n + 1) t (Q_n m j.castSucc v)‖)
          hT_ne.choose_spec)
      refine Finset.sup'_le hT_ne _ fun t ht ↦ ?_
      have hstep := hstep_ineq n hn0 (Q_n m j.castSucc v) t ht
      have hdiag_le : Real.exp (-η) * (w t (n + 1) * ‖π_n (n + 1) t (Q_n m j.castSucc v)‖) ≤
          Real.exp (-η) * Φ (n + 1) := mul_le_mul_of_nonneg_left (Finset.le_sup'
        (f := fun s ↦ w s (n + 1) * ‖π_n (n + 1) s (Q_n m j.castSucc v)‖) ht) (Real.exp_pos _).le
      have hoff_sum : ∑ s ∈ T_lt.erase t, C₁ * Real.exp (-η₀ * (n : ℝ)) *
            (w s (n + 1) * ‖π_n (n + 1) s (Q_n m j.castSucc v)‖) ≤
          ((1 - Real.exp (-η)) / 2) * Φ (n + 1) := by
        calc ∑ s ∈ T_lt.erase t, C₁ * Real.exp (-η₀ * (n : ℝ)) *
                (w s (n + 1) * ‖π_n (n + 1) s (Q_n m j.castSucc v)‖)
            ≤ ∑ _s ∈ T_lt.erase t, C₁ * Real.exp (-η₀ * (n : ℝ)) * Φ (n + 1) :=
              Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (Finset.le_sup'
                (f := fun q ↦ w q (n + 1) * ‖π_n (n + 1) q (Q_n m j.castSucc v)‖)
                (Finset.mem_erase.mp hs).2) (by positivity)
          _ = ((T_lt.erase t).card : ℝ) * C₁ * Real.exp (-η₀ * (n : ℝ)) * Φ (n + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (T_lt.card : ℝ) * C₁ * Real.exp (-η₀ * (n : ℝ)) * Φ (n + 1) := by
              gcongr; exact Finset.erase_subset t T_lt
          _ ≤ ((1 - Real.exp (-η)) / 2) * Φ (n + 1) := mul_le_mul_of_nonneg_right hcard_le hΦ_nn
      have hQ_le : C₁ * ‖Q_n m j.castSucc v‖ ≤ C₁ * ‖v‖ :=
        mul_le_mul_of_nonneg_left ((U m j.castSucc).norm_starProjection_apply_le v) (by positivity)
      dsimp only [β]; linarith
    have hΦ_ind : ∀ d_m : ℕ, ∀ n : ℕ, K₁ ≤ n → n + d_m = m → Φ n ≤ M_c * ‖v‖ := by
      intro d_m; induction d_m with
      | zero =>
        intro n _ hnm; subst hnm; simpa using (by rw [hΦ_m]; positivity : Φ (n + 0) ≤ M_c * ‖v‖)
      | succ d_m ih =>
        intro n hn hnm
        have hih := ih (n + 1) (by omega) (by omega); have hst := hΦ_step n hn
        have hcalc : β * (M_c * ‖v‖) + C₁ * ‖v‖ = M_c * ‖v‖ := by
          dsimp only [M_c]; have h1β : 1 - β ≠ 0 := by dsimp only [β]; linarith
          field_simp; ring
        have hbm : β * Φ (n + 1) ≤ β * (M_c * ‖v‖) := mul_le_mul_of_nonneg_left hih hβ_nn
        linarith
    intro t ht; exact le_trans
      (Finset.le_sup' (f := fun s ↦ w s k * ‖π_n k s (Q_n m j.castSucc v)‖) ht)
      (hΦ_ind (m - k) k hk (Nat.add_sub_of_le hkm))
  have hπ_v : ∀ k : ℕ, K₁ ≤ k → ∀ t ∈ T_lt, w t k * ‖π_n k t v‖ ≤ M_c * ‖v‖ := by
    intro k hk t ht
    have hlim_m : Tendsto (fun m : ℕ ↦ w t k * ‖π_n k t (Q_n m j.castSucc v)‖)
        atTop (𝓝 (w t k * ‖π_n k t v‖)) := by
      have h1 : Tendsto (fun m : ℕ ↦ Q_n m j.castSucc v) atTop (𝓝 v) := by
        simpa [hv, Q_n, U, b, Function.comp_def] using
          ((ContinuousLinearMap.apply ℝ V v).continuous.tendsto _).comp (hQ_lim j.castSucc)
      exact tendsto_const_nhds.mul ((π_n k t).continuous.norm.tendsto _ |>.comp h1)
    exact le_of_tendsto hlim_m (eventually_atTop.mpr ⟨k, fun m hm ↦ hΦ_bound m k hk hm t ht⟩)
  refine ⟨(T_lt.card : ℝ) * M_c + 1, by positivity, K₁, fun k hk ↦ ?_⟩
  have hk0 := hK₀ k (le_trans (hK₁ k hk).1 le_rfl)
  have hv_decomp : v = ∑ t ∈ T_lt, π_n k t v + Q_n k j.castSucc v := by
    have hcomp_eq : (U k j.castSucc)ᗮ.starProjection = ∑ t ∈ T_lt, π_n k t := by
      have hsub_eq : ((b k).spanIndices (I_set j.castSucc))ᗮ =
          (b k).spanIndices (⋃ t ∈ T_lt, B_set t) := by
        rw [(b k).orthogonal_spanIndices, hI_compl j]
      rw [← starProjection_spanIndices_biUnion (b k) T_lt B_set
        (hB_disj.subset (Set.subset_univ _))]
      exact starProjection_congr hsub_eq
    have h1 := (U k j.castSucc).starProjection_add_starProjection_orthogonal v
    rw [add_comm, hcomp_eq, FunLike.coe_sum, Finset.sum_apply] at h1; exact h1.symm
  have hPv_le : ‖(P k : V →L[ℝ] V) v‖ ≤
      ∑ t ∈ T_lt, ‖(P k : V →L[ℝ] V) (π_n k t v)‖ + ‖(P k : V →L[ℝ] V) (Q_n k j.castSucc v)‖ := by
    conv_lhs => rw [hv_decomp, map_add, map_sum]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
  have hterm_t : ∀ t ∈ T_lt, ‖(P k : V →L[ℝ] V) (π_n k t v)‖ ≤
      M_c * Real.exp ((lamExp j + ε / 2) * (k : ℝ)) * ‖v‖ := fun t ht ↦ by
    have hPt : ‖(P k : V →L[ℝ] V) (π_n k t v)‖ ≤
        ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues (i_min t) * ‖π_n k t v‖ :=
      ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).norm_apply_le_singularValues_mul_norm
        ((b k).spanIndices_mono (fun i hi ↦ show (i_min t : ℕ) ≤ i from (hi_block t i hi).1)
          (Submodule.starProjection_apply_mem (E_n k t) v))
    have e_t := (hk0.2 (i_min t)).2.2; rw [hi_min_mem t] at e_t
    have hw_inv : ‖π_n k t v‖ ≤
        M_c * Real.exp (-(lamExp t - lamExp j - ε_t t) * (k : ℝ)) * ‖v‖ := by
      have h1 := hπ_v k hk t ht
      have hex : -(lamExp t - lamExp j - ε_t t) * (k : ℝ) +
          (lamExp t - lamExp j - ε_t t) * (k : ℝ) = 0 := by ring
      have he_eq : Real.exp (-(lamExp t - lamExp j - ε_t t) * (k : ℝ)) * w t k = 1 := by
        dsimp only [w]; rw [← Real.exp_add, hex, Real.exp_zero]
      calc ‖π_n k t v‖
          = Real.exp (-(lamExp t - lamExp j - ε_t t) * (k : ℝ)) * (w t k * ‖π_n k t v‖) := by
            rw [← mul_assoc, he_eq, one_mul]
        _ ≤ Real.exp (-(lamExp t - lamExp j - ε_t t) * (k : ℝ)) * (M_c * ‖v‖) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = _ := by ring
    have hprod_le : Real.exp ((lamExp t + δ) * (k : ℝ)) *
          Real.exp (-(lamExp t - lamExp j - ε_t t) * (k : ℝ)) ≤
        Real.exp ((lamExp j + ε / 2) * (k : ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hεt := (hε_t_bounds t ht).2.1
      have hcoeff : (lamExp t + δ) + -(lamExp t - lamExp j - ε_t t) ≤ lamExp j + ε / 2 := by
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg k)]
    calc ‖(P k : V →L[ℝ] V) (π_n k t v)‖ ≤ Real.exp ((lamExp t + δ) * (k : ℝ)) *
          (M_c * Real.exp (-(lamExp t - lamExp j - ε_t t) * (k : ℝ)) * ‖v‖) :=
          hPt.trans (mul_le_mul e_t hw_inv (norm_nonneg _) (Real.exp_pos _).le)
      _ = M_c * (Real.exp ((lamExp t + δ) * (k : ℝ)) *
            Real.exp (-(lamExp t - lamExp j - ε_t t) * (k : ℝ))) * ‖v‖ := by ring
      _ ≤ M_c * Real.exp ((lamExp j + ε / 2) * (k : ℝ)) * ‖v‖ := by gcongr
  have hQ_term : ‖(P k : V →L[ℝ] V) (Q_n k j.castSucc v)‖ ≤
      Real.exp ((lamExp j + ε / 2) * (k : ℝ)) * ‖v‖ := by
    have hPQ : ‖(P k : V →L[ℝ] V) (Q_n k j.castSucc v)‖ ≤
        ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues (i_min j) * ‖Q_n k j.castSucc v‖ :=
      ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).norm_apply_le_singularValues_mul_norm
        ((b k).spanIndices_mono (fun i hi ↦ show (i_min j : ℕ) ≤ i from hI_min_le j i hi)
          (Submodule.starProjection_apply_mem (U k j.castSucc) v))
    have e_j := (hk0.2 (i_min j)).2.2; rw [hi_min_mem j] at e_j
    have hQn_le : ‖Q_n k j.castSucc v‖ ≤ ‖v‖ := (U k j.castSucc).norm_starProjection_apply_le v
    have hje : Real.exp ((lamExp j + δ) * (k : ℝ)) ≤ Real.exp ((lamExp j + ε / 2) * (k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h0mem : ⟨0, hr_pos⟩ ∈ T_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos⟩
      have hεt := (hε_t_bounds ⟨0, hr_pos⟩ h0mem).2.1
      have hε0_nn : 0 ≤ ε_t ⟨0, hr_pos⟩ := by linarith [(hε_t_bounds ⟨0, hr_pos⟩ h0mem).1]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : lamExp j + δ ≤ lamExp j + ε / 2)
        (Nat.cast_nonneg k)]
    calc ‖(P k : V →L[ℝ] V) (Q_n k j.castSucc v)‖
        ≤ Real.exp ((lamExp j + δ) * (k : ℝ)) * ‖v‖ :=
          hPQ.trans (mul_le_mul e_j hQn_le (norm_nonneg _) (Real.exp_pos _).le)
      _ ≤ Real.exp ((lamExp j + ε / 2) * (k : ℝ)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hje (norm_nonneg v)
  calc ‖(P k : V →L[ℝ] V) v‖
      ≤ ∑ _t ∈ T_lt, M_c * Real.exp ((lamExp j + ε / 2) * (k : ℝ)) * ‖v‖ +
          Real.exp ((lamExp j + ε / 2) * (k : ℝ)) * ‖v‖ :=
        hPv_le.trans (add_le_add (Finset.sum_le_sum hterm_t) hQ_term)
    _ = ((T_lt.card : ℝ) * M_c + 1) * Real.exp ((lamExp j + ε / 2) * (k : ℝ)) * ‖v‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private theorem raghunathan_projection_limit
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] (B P : ℕ → V ≃L[ℝ] V)
    (hP_succ : ∀ n, (P (n + 1) : V →L[ℝ] V) = (B n : V →L[ℝ] V).comp (P n : V →L[ℝ] V))
    (μ : Fin (Module.finrank ℝ V) → ℝ)
    (hB_subexp : Tendsto (fun n : ℕ ↦ (Real.posLog ‖(B n : V →L[ℝ] V)‖ +
      Real.posLog ‖((B n).symm : V →L[ℝ] V)‖) / (n : ℝ)) atTop (𝓝 0))
    (hσ_lim : ∀ i : Fin (Module.finrank ℝ V),
      Tendsto (fun n : ℕ ↦ Real.log (((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
        (n : ℝ)) atTop (𝓝 (μ i)))
    {r : ℕ} (hr_pos : 0 < r) (lamExp : Fin r → ℝ) (hlam_anti : StrictAnti lamExp)
    (B_set : Fin r → Set (Fin (Module.finrank ℝ V)))
    (I_set : Fin (r + 1) → Set (Fin (Module.finrank ℝ V)))
    (i_min i_max : Fin r → Fin (Module.finrank ℝ V))
    (hi_block : ∀ t, ∀ i ∈ B_set t, i_min t ≤ i ∧ i ≤ i_max t)
    (hI_min_le : ∀ j : Fin r, ∀ i ∈ I_set j.castSucc, i_min j ≤ i)
    (hi_min_mem : ∀ t, μ (i_min t) = lamExp t) (hi_max_mem : ∀ t, μ (i_max t) = lamExp t)
    (hB_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin r)) B_set)
    (hI_zero : I_set 0 = Set.univ) (hI_last : I_set (Fin.last r) = ∅)
    (hI_compl : ∀ j : Fin r,
      (I_set j.castSucc)ᶜ = ⋃ t ∈ Finset.univ.filter (fun t : Fin r ↦ t < j), B_set t)
    (j : Fin (r + 1)) :
    ∃ Q : V →L[ℝ] V, Tendsto (fun n ↦
      ((((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).rightSingularBasis.spanIndices (I_set j)).starProjection))
      atTop (𝓝 Q) := by
  classical
  let d := Module.finrank ℝ V
  let b : ℕ → OrthonormalBasis (Fin d) ℝ V :=
    fun n ↦ ((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).rightSingularBasis
  let U : ℕ → Submodule ℝ V := fun n ↦ (b n).spanIndices (I_set j)
  let Q_n : ℕ → V →L[ℝ] V := fun n ↦ (U n).starProjection
  let π_n : ℕ → Fin r → V →L[ℝ] V := fun n t ↦ ((b n).spanIndices (B_set t)).starProjection
  change ∃ Q : V →L[ℝ] V, Tendsto (fun n ↦ Q_n n) atTop (𝓝 Q)
  by_cases hj0 : j = 0
  · subst hj0
    have htop : ∀ n, Q_n n = ContinuousLinearMap.id ℝ V := fun n ↦ by
      have hUt : U n = ⊤ := by dsimp [U]; rw [hI_zero]; exact spanIndices_univ (b n)
      dsimp [Q_n]; rw [hUt, Submodule.starProjection_top]
    exact ⟨ContinuousLinearMap.id ℝ V, by simp_rw [htop]; exact tendsto_const_nhds⟩
  · by_cases hjr : j = Fin.last r
    · subst hjr
      have hbot : ∀ n, Q_n n = 0 := fun n ↦ by
        have hUb : U n = ⊥ := by dsimp [U]; rw [hI_last, (b n).spanIndices_eq_span]; simp
        dsimp [Q_n]; rw [hUb, Submodule.starProjection_bot]
      exact ⟨0, by simp_rw [hbot]; exact tendsto_const_nhds⟩
    · have hj_lt : j.1 < r := by
        have := j.2; by_contra hge; exact hjr (Fin.ext (by simp only [Fin.val_last]; omega))
      let j' : Fin r := ⟨j.1, hj_lt⟩
      have hj'_pos : (0 : ℕ) < j'.1 := Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0)
      let T_lt := Finset.univ.filter (fun t : Fin r ↦ t < j')
      have hT_ne : T_lt.Nonempty :=
        ⟨⟨0, hr_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'_pos⟩⟩
      let gap : ℝ := T_lt.inf' hT_ne (fun t ↦ lamExp t - lamExp j')
      have hgap_pos : 0 < gap := by
        rw [Finset.lt_inf'_iff]; intro t ht
        exact sub_pos.mpr (hlam_anti (Finset.mem_filter.mp ht).2)
      let L_max : ℝ := (Finset.univ.image (fun t : Fin r ↦ |lamExp t|)).max'
        ⟨|lamExp ⟨0, hr_pos⟩|, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hL_max : ∀ t : Fin r, -lamExp t ≤ L_max := fun t ↦ by
        have h : |lamExp t| ≤ L_max := Finset.le_max'
          (Finset.univ.image (fun s : Fin r ↦ |lamExp s|)) |lamExp t|
          (Finset.mem_image_of_mem (fun s : Fin r ↦ |lamExp s|) (Finset.mem_univ t))
        exact neg_le.mp (abs_le.mp h).1
      let δ := gap / 10; have hδ_pos : 0 < δ := by positivity
      obtain ⟨K, _, hK⟩ :=
        eventually_log_singularValues_and_step_bounds B P μ hB_subexp hσ_lim hδ_pos
      have hQ_step : ∀ k : ℕ, K ≤ k → ‖Q_n (k + 1) - Q_n k‖ ≤
          (2 * (T_lt.card : ℝ) * Real.exp (3 * δ + L_max)) * (Real.exp (-5 * δ)) ^ k :=
        fun k hk ↦ by
        have hk0 := hK k hk; have hk1 := hK (k + 1) (by omega)
        have hdim : Module.finrank ℝ (U k) = Module.finrank ℝ (U (k + 1)) := by
          dsimp [U]; rw [(b k).finrank_spanIndices_set, (b (k + 1)).finrank_spanIndices_set]
        have hU_ortho : ∀ u ∈ U k, ‖(U (k + 1))ᗮ.starProjection u‖ ≤
            ((T_lt.card : ℝ) * Real.exp (3 * δ + L_max) * (Real.exp (-5 * δ)) ^ k) * ‖u‖ :=
          fun u hu ↦ by
            have hcomp_eq : (U (k + 1))ᗮ.starProjection = ∑ t ∈ T_lt, π_n (k + 1) t := by
              have hjj' : j = j'.castSucc := Fin.ext rfl
              have hsub_eq : (U (k + 1))ᗮ = (b (k + 1)).spanIndices (⋃ t ∈ T_lt, B_set t) := by
                dsimp only [U]; rw [hjj', (b (k + 1)).orthogonal_spanIndices, hI_compl j']
              rw [← starProjection_spanIndices_biUnion (b (k + 1)) T_lt B_set
                (hB_disj.subset (Set.subset_univ _))]
              exact starProjection_congr hsub_eq
            rw [hcomp_eq, FunLike.coe_sum, Finset.sum_apply]; refine (norm_sum_le _ _).trans ?_
            have hterm : ∀ t ∈ T_lt, ‖π_n (k + 1) t u‖ ≤
                Real.exp (3 * δ + L_max) * (Real.exp (-5 * δ)) ^ k * ‖u‖ := fun t ht ↦ by
              have hgap_le : gap ≤ lamExp t - lamExp j' := Finset.inf'_le _ ht
              have e1 := hk1.2 (i_max t); rw [hi_max_mem t] at e1
              have e2 := (hk1.2 (i_min t)).2.2; rw [hi_min_mem t] at e2
              have e3 := (hk0.2 (i_min j')).2.2; rw [hi_min_mem j'] at e3
              have hPku : ‖(P k : V →L[ℝ] V) u‖ ≤
                  ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues (i_min j') * ‖u‖ :=
                ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).norm_apply_le_singularValues_mul_norm
                  ((b k).spanIndices_mono (fun i hi ↦ show (i_min j' : ℕ) ≤ i from
                    hI_min_le j' i (by simpa [j'] using hi)) hu)
              have hfwd := singularValues_forward_block_angle_le B P hP_succ k δ (lamExp t)
                (lamExp j') L_max (hL_max t) (i_min t) (i_max t) (i_min j') (B_set t)
                (hi_block t) hk0.1.1 ⟨e1.1, by push_cast at e1; exact e1.2.1⟩
                (by push_cast at e2; exact e2) e3 hPku
              refine hfwd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
              rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
              have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have hcoeff : lamExp j' - lamExp t + 5 * δ ≤ -5 * δ := by dsimp only [δ]; linarith
              calc (lamExp j' - lamExp t + 5 * δ) * (k : ℝ) + (3 * δ + L_max)
                  ≤ (-5 * δ) * (k : ℝ) + (3 * δ + L_max) := by
                    linarith [mul_le_mul_of_nonneg_right hcoeff hk_nn]
                _ = 3 * δ + L_max + (k : ℝ) * (-5 * δ) := by ring
            calc ∑ t ∈ T_lt, ‖π_n (k + 1) t u‖
                ≤ ∑ _t ∈ T_lt, Real.exp (3 * δ + L_max) * (Real.exp (-5 * δ)) ^ k * ‖u‖ :=
                  Finset.sum_le_sum hterm
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        calc ‖Q_n (k + 1) - Q_n k‖ = ‖Q_n k - Q_n (k + 1)‖ := norm_sub_rev _ _
          _ ≤ 2 * ((T_lt.card : ℝ) * Real.exp (3 * δ + L_max) * (Real.exp (-5 * δ)) ^ k) :=
              norm_starProjection_sub_starProjection_le _ _ hdim (by positivity) hU_ortho
          _ = (2 * (T_lt.card : ℝ) * Real.exp (3 * δ + L_max)) * (Real.exp (-5 * δ)) ^ k := by ring
      let M_norm : ℝ := 2 * (T_lt.card : ℝ) * Real.exp (3 * δ + L_max)
      have hstep_all : ∃ C_g : ℝ, ∀ n : ℕ,
          dist (Q_n n) (Q_n (n + 1)) ≤ C_g * (Real.exp (-5 * δ)) ^ n := by
        let S_err := (Finset.range K).image
          (fun n ↦ dist (Q_n n) (Q_n (n + 1)) / (Real.exp (-5 * δ)) ^ n)
        let C_fin : ℝ := if h : S_err.Nonempty then S_err.max' h else 0
        refine ⟨max M_norm C_fin, fun n ↦ ?_⟩
        by_cases hn : K ≤ n
        · rw [dist_comm, dist_eq_norm]; change ‖Q_n (n + 1) - Q_n n‖ ≤ _
          exact (hQ_step n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · push Not at hn
          have hmem : dist (Q_n n) (Q_n (n + 1)) / (Real.exp (-5 * δ)) ^ n ∈ S_err :=
            Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)
          have hle : dist (Q_n n) (Q_n (n + 1)) / (Real.exp (-5 * δ)) ^ n ≤ max M_norm C_fin := by
            dsimp only [C_fin]; split_ifs with hne
            · exact (Finset.le_max' _ _ hmem).trans (le_max_right _ _)
            · exact absurd ⟨_, hmem⟩ hne
          exact (div_le_iff₀ (pow_pos (Real.exp_pos _) n)).mp hle
      obtain ⟨C_g, hC_g⟩ := hstep_all
      have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
      exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (Real.exp (-5 * δ)) C_g
        (Real.exp_lt_one_iff.mpr (by linarith)) hC_g)

private theorem raghunathan_growth_limit
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] (B P : ℕ → V ≃L[ℝ] V)
    (hP_succ : ∀ n, (P (n + 1) : V →L[ℝ] V) = (B n : V →L[ℝ] V).comp (P n : V →L[ℝ] V))
    (μ : Fin (Module.finrank ℝ V) → ℝ)
    (hB_subexp : Tendsto (fun n : ℕ ↦ (Real.posLog ‖(B n : V →L[ℝ] V)‖ +
      Real.posLog ‖((B n).symm : V →L[ℝ] V)‖) / (n : ℝ)) atTop (𝓝 0))
    (hσ_lim : ∀ i : Fin (Module.finrank ℝ V),
      Tendsto (fun n : ℕ ↦ Real.log (((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
        (n : ℝ)) atTop (𝓝 (μ i)))
    {r : ℕ} (lamExp : Fin r → ℝ) (hlam_anti : StrictAnti lamExp)
    (B_set : Fin r → Set (Fin (Module.finrank ℝ V)))
    (I_set : Fin (r + 1) → Set (Fin (Module.finrank ℝ V)))
    (i_min i_max : Fin r → Fin (Module.finrank ℝ V))
    (hi_block : ∀ t, ∀ i ∈ B_set t, i_min t ≤ i ∧ i ≤ i_max t)
    (hI_min_le : ∀ j : Fin r, ∀ i ∈ I_set j.castSucc, i_min j ≤ i)
    (hi_min_mem : ∀ t, μ (i_min t) = lamExp t) (hi_max_mem : ∀ t, μ (i_max t) = lamExp t)
    (hB_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin r)) B_set)
    (hI_zero : I_set 0 = Set.univ) (hI_last : I_set (Fin.last r) = ∅)
    (hI_compl : ∀ j : Fin r,
      (I_set j.castSucc)ᶜ = ⋃ t ∈ Finset.univ.filter (fun t : Fin r ↦ t < j), B_set t)
    (hI_succ_union : ∀ j : Fin r, I_set j.castSucc = B_set j ∪ I_set j.succ ∧
      Disjoint (B_set j) (I_set j.succ))
    (Q : Fin (r + 1) → V →L[ℝ] V)
    (hQ_lim : ∀ j : Fin (r + 1), Tendsto (fun n ↦
      ((((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).rightSingularBasis.spanIndices (I_set j)).starProjection))
      atTop (𝓝 (Q j)))
    (hQ_idem : ∀ j, (Q j).comp (Q j) = Q j)
    (hQ_comp_mono : ∀ {a b_i : Fin (r + 1)}, a ≤ b_i → (Q a).comp (Q b_i) = Q b_i)
    (V_sub : Fin (r + 1) → Submodule ℝ V)
    (hQ_starProj : ∀ j, Q j = (V_sub j).starProjection)
    (j : Fin r) (v : V) (hv1 : v ∈ V_sub j.castSucc) (hv2 : v ∉ V_sub j.succ) :
    Tendsto (fun n : ℕ ↦ Real.log ‖(P n : V →L[ℝ] V) v‖ / (n : ℝ)) atTop (𝓝 (lamExp j)) := by
  classical
  let d := Module.finrank ℝ V
  let b : ℕ → OrthonormalBasis (Fin d) ℝ V :=
    fun n ↦ ((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).rightSingularBasis
  let U : ℕ → Fin (r + 1) → Submodule ℝ V := fun n k_j ↦ (b n).spanIndices (I_set k_j)
  let Q_n : ℕ → Fin (r + 1) → V →L[ℝ] V := fun n k_j ↦ (U n k_j).starProjection
  let E_n : ℕ → Fin r → Submodule ℝ V := fun n t ↦ (b n).spanIndices (B_set t)
  let π_n : ℕ → Fin r → V →L[ℝ] V := fun n t ↦ (E_n n t).starProjection
  have hv_ne : v ≠ 0 := fun h0 ↦ hv2 (h0 ▸ Submodule.zero_mem _)
  have hQ_v : Q j.castSucc v = v := by
    rw [hQ_starProj j.castSucc, Submodule.starProjection_eq_self_iff]; exact hv1
  have hupper : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.log ‖(P n : V →L[ℝ] V) v‖ / (n : ℝ) ≤ lamExp j + ε := by
    intro ε hε
    have hC_bound : ∃ C > 0, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ‖(P k : V →L[ℝ] V) v‖ ≤ C * Real.exp ((lamExp j + ε / 2) * (k : ℝ)) * ‖v‖ := by
      by_cases hj0 : j.1 = 0
      · obtain ⟨K, _, hK⟩ := eventually_log_singularValues_and_step_bounds B P μ hB_subexp hσ_lim
          (by positivity : 0 < ε / 2)
        refine ⟨1, zero_lt_one, K, fun k hk ↦ ?_⟩
        have hall : {i : Fin d | (i_min j : ℕ) ≤ (i : ℕ)} = Set.univ := by
          ext i; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact hI_min_le j i (by rw [show j.castSucc = 0 from Fin.ext hj0, hI_zero]; trivial)
        have hv_mem : v ∈ (b k).spanIndices {i : Fin d | (i_min j : ℕ) ≤ (i : ℕ)} := by
          rw [hall, spanIndices_univ (b k)]; trivial
        have hPv := ((P k : V →L[ℝ] V) : V →ₗ[ℝ] V).norm_apply_le_singularValues_mul_norm hv_mem
        have he := (hK k hk).2 (i_min j); rw [hi_min_mem j] at he
        exact (hPv.trans (mul_le_mul_of_nonneg_right he.2.2 (norm_nonneg v))).trans_eq
          (by rw [one_mul])
      · exact raghunathan_backward_upper_bound B P hP_succ μ hB_subexp hσ_lim lamExp hlam_anti
          B_set I_set i_min i_max hi_block hI_min_le hi_min_mem hi_max_mem hB_disj hI_compl
          Q hQ_lim j (Nat.pos_of_ne_zero hj0) v hQ_v hε
    obtain ⟨C, hC_pos, K, hK⟩ := hC_bound
    have hlog_tendsto : Tendsto (fun n : ℕ ↦ Real.log (C * ‖v‖) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (max K 1),
      (tendsto_order.mp hlog_tendsto).2 (ε / 2) (by positivity)] with n hn hlog_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
    have hPn_pos : 0 < ‖(P n : V →L[ℝ] V) v‖ :=
      norm_pos_iff.mpr fun h0 ↦ hv_ne ((P n).injective (by simpa using h0))
    have hle := hK n (le_trans (le_max_left _ _) hn)
    have hlog_le : Real.log ‖(P n : V →L[ℝ] V) v‖ ≤
        Real.log (C * ‖v‖) + (lamExp j + ε / 2) * (n : ℝ) := by
      calc Real.log ‖(P n : V →L[ℝ] V) v‖
          ≤ Real.log ((C * ‖v‖) * Real.exp ((lamExp j + ε / 2) * (n : ℝ))) :=
            Real.log_le_log hPn_pos (by simpa [mul_assoc, mul_comm, mul_left_comm] using hle)
        _ = Real.log (C * ‖v‖) + (lamExp j + ε / 2) * (n : ℝ) := by
            rw [Real.log_mul (mul_pos hC_pos (norm_pos_iff.mpr hv_ne)).ne'
              (Real.exp_pos _).ne', Real.log_exp]
    have hdiv_le : Real.log ‖(P n : V →L[ℝ] V) v‖ / (n : ℝ) ≤
        Real.log (C * ‖v‖) / (n : ℝ) + (lamExp j + ε / 2) :=
      (div_le_div_of_nonneg_right hlog_le hn_pos.le).trans_eq
        (by rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne'])
    linarith
  have hlower : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      lamExp j - ε ≤ Real.log ‖(P n : V →L[ℝ] V) v‖ / (n : ℝ) := by
    intro ε hε; let w := v - Q j.succ v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv2 (by
      have hveq : v = Q j.succ v := sub_eq_zero.mp h0
      have hmem : Q j.succ v ∈ V_sub j.succ := by
        rw [hQ_starProj j.succ]; exact Submodule.starProjection_apply_mem _ _
      rwa [← hveq] at hmem)
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hQ_w : (Q j.castSucc - Q j.succ) w = w := by
      have h1 : Q j.castSucc (Q j.succ v) = Q j.succ v := by
        rw [← ContinuousLinearMap.comp_apply, hQ_comp_mono (Fin.castSucc_le_succ j)]
      have h2 : Q j.succ (Q j.succ v) = Q j.succ v := by
        rw [← ContinuousLinearMap.comp_apply, hQ_idem j.succ]
      simp only [sub_apply, w, map_sub, hQ_v, h1, h2, sub_self, sub_zero]
    have hπ_eq : ∀ n, π_n n j w = (Q_n n j.castSucc - Q_n n j.succ) w := fun n ↦ by
      have hproj_eq : Q_n n j.castSucc = π_n n j + Q_n n j.succ := by
        have hsub_eq : U n j.castSucc = (b n).spanIndices (B_set j ∪ I_set j.succ) := by
          dsimp only [U]; rw [(hI_succ_union j).1]
        dsimp only [Q_n, π_n, E_n]
        rw [← starProjection_spanIndices_union (b n) (hI_succ_union j).2]
        exact starProjection_congr hsub_eq
      rw [hproj_eq, add_sub_cancel_right]
    have hπ_lim : Tendsto (fun n ↦ ‖π_n n j w‖) atTop (𝓝 ‖w‖) := by
      have h1 : Tendsto (fun n ↦ (Q_n n j.castSucc - Q_n n j.succ) w) atTop (𝓝 w) := by
        dsimp only [Q_n, U, b]; simpa [hQ_w, Function.comp_def] using
          ((ContinuousLinearMap.apply ℝ V w).continuous.tendsto _).comp
            ((hQ_lim j.castSucc).sub (hQ_lim j.succ))
      simpa [hπ_eq] using h1.norm
    have hπ_norm_ev : ∀ᶠ n : ℕ in atTop, ‖w‖ / 2 ≤ ‖π_n n j w‖ :=
      ((tendsto_order.mp hπ_lim).1 (‖w‖ / 2) (by linarith)).mono fun _ h ↦ h.le
    have hPw_ge : ∀ n : ℕ, ((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues (i_max j) *
        ‖π_n n j w‖ ≤ ‖(P n : V →L[ℝ] V) w‖ := fun n ↦ by
      let y := π_n n j w; let z := w - y
      have hy_mem : y ∈ E_n n j := Submodule.starProjection_apply_mem (E_n n j) w
      have hz_orth : z ∈ (E_n n j)ᗮ := by
        have hz_eq : z = (E_n n j)ᗮ.starProjection w := by
          have := congrArg (fun T : V →L[ℝ] V ↦ T w) (E_n n j).starProjection_orthogonal
          dsimp [z, y, π_n]; rw [this]; rfl
        rw [hz_eq]; exact Submodule.starProjection_apply_mem _ _
      have hinner0 : ⟪(P n : V →L[ℝ] V) y, (P n : V →L[ℝ] V) z⟫ = 0 := by
        let L : V →ₗ[ℝ] V := ((P n : V →L[ℝ] V) : V →ₗ[ℝ] V)
        have hy_sum : y = ∑ i : Fin d, (b n).repr y i • (b n) i := ((b n).sum_repr y).symm
        change ⟪L y, L z⟫ = 0; conv_lhs => rw [hy_sum, map_sum]; rw [sum_inner]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, real_inner_smul_left, L.inner_apply_rightSingularBasis i z]
        by_cases hi : i ∈ B_set j
        · have hz_i : ⟪L.rightSingularBasis i, z⟫ = 0 :=
            Submodule.inner_right_of_mem_orthogonal ((b n).mem_spanIndices_of_mem hi) hz_orth
          simp [hz_i]
        · rw [(b n).repr_eq_zero_of_mem_spanIndices hy_mem hi]; simp
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real hinner0
      rw [← map_add, show y + z = w by dsimp [y, z]; abel] at hpyth
      have hsq : ‖(P n : V →L[ℝ] V) y‖ ^ 2 ≤ ‖(P n : V →L[ℝ] V) w‖ ^ 2 := by
        simpa [sq] using (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
          hpyth.symm.le
      have hPy_le : ‖(P n : V →L[ℝ] V) y‖ ≤ ‖(P n : V →L[ℝ] V) w‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact (((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues_mul_norm_le_norm_apply
        (((b n).spanIndices_mono (fun i hi ↦ show (i : ℕ) ≤ i_max j from (hi_block j i hi).2))
          hy_mem)).trans hPy_le
    have hQv_small : ∃ δ₀ > 0, δ₀ ≤ ε / 2 ∧ ∀ᶠ n : ℕ in atTop,
        ‖(P n : V →L[ℝ] V) (Q j.succ v)‖ ≤ (‖w‖ / 4) * Real.exp ((lamExp j - δ₀) * (n : ℝ)) := by
      by_cases hjr : j.1 + 1 = r
      · have hj_last : j.succ = Fin.last r := Fin.ext (by simp [hjr])
        have hQr : Q j.succ = 0 := by
          have hbot : ∀ n, Q_n n j.succ = 0 := fun n ↦ by
            have hUb : U n j.succ = ⊥ := by
              dsimp [U]; rw [hj_last, hI_last, (b n).spanIndices_eq_span]; simp
            dsimp [Q_n]; rw [hUb, Submodule.starProjection_bot]
          have hQ_lim_s : Tendsto (fun n ↦ Q_n n j.succ) atTop (𝓝 (Q j.succ)) := hQ_lim j.succ
          exact tendsto_nhds_unique hQ_lim_s (by simp_rw [hbot]; exact tendsto_const_nhds)
        refine ⟨ε / 2, by positivity, le_rfl, Eventually.of_forall fun n ↦ ?_⟩
        rw [hQr, zero_apply, map_zero, norm_zero]; positivity
      · have hj1_lt : j.1 + 1 < r := by have := j.2; omega
        let j1 : Fin r := ⟨j.1 + 1, hj1_lt⟩
        have hgap1 : 0 < lamExp j - lamExp j1 :=
          sub_pos.mpr (hlam_anti (Fin.lt_def.mpr (by simp [j1])))
        let δ₀ : ℝ := min (ε / 2) ((lamExp j - lamExp j1) / 4)
        have hδ₀_pos : 0 < δ₀ := by positivity
        have hQv : Q j1.castSucc (Q j.succ v) = Q j.succ v := by
          rw [show j1.castSucc = j.succ from Fin.ext rfl, ← ContinuousLinearMap.comp_apply,
            hQ_idem j.succ]
        obtain ⟨C', _, K', hK'⟩ := raghunathan_backward_upper_bound B P hP_succ μ
          hB_subexp hσ_lim lamExp hlam_anti B_set I_set i_min i_max hi_block hI_min_le hi_min_mem
          hi_max_mem hB_disj hI_compl Q hQ_lim j1 (by simp [j1]) (Q j.succ v) hQv (hε := hδ₀_pos)
        have hkill : Tendsto (fun n : ℕ ↦ C' * ‖Q j.succ v‖ * Real.exp (-δ₀ * (n : ℝ)))
            atTop (𝓝 0) := by
          have hmul : Tendsto (fun n : ℕ ↦ -δ₀ * (n : ℝ)) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ₀_pos) tendsto_natCast_atTop_atTop
          simpa using (tendsto_const_nhds (x := C' * ‖Q j.succ v‖)).mul
            (Real.tendsto_exp_atBot.comp hmul)
        refine ⟨δ₀, hδ₀_pos, min_le_left _ _, ?_⟩
        filter_upwards [eventually_ge_atTop K',
          (tendsto_order.mp hkill).2 (‖w‖ / 4) (by positivity)] with n hn hkn
        have hexp_split : Real.exp ((lamExp j1 + δ₀ / 2) * (n : ℝ)) ≤
            Real.exp (-δ₀ * (n : ℝ)) * Real.exp ((lamExp j - δ₀) * (n : ℝ)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hcoeff : lamExp j1 + δ₀ / 2 ≤ -δ₀ + (lamExp j - δ₀) := by
            linarith [min_le_right (ε / 2) ((lamExp j - lamExp j1) / 4)]
          calc (lamExp j1 + δ₀ / 2) * (n : ℝ) ≤ (-δ₀ + (lamExp j - δ₀)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
            _ = -δ₀ * (n : ℝ) + (lamExp j - δ₀) * (n : ℝ) := by ring
        calc ‖(P n : V →L[ℝ] V) (Q j.succ v)‖ ≤ C' * Real.exp ((lamExp j1 + δ₀ / 2) * (n : ℝ)) *
              ‖Q j.succ v‖ := hK' n hn
          _ ≤ C' * (Real.exp (-δ₀ * (n : ℝ)) * Real.exp ((lamExp j - δ₀) * (n : ℝ))) *
                ‖Q j.succ v‖ := by gcongr
          _ = (C' * ‖Q j.succ v‖ * Real.exp (-δ₀ * (n : ℝ))) *
                Real.exp ((lamExp j - δ₀) * (n : ℝ)) := by ring
          _ ≤ (‖w‖ / 4) * Real.exp ((lamExp j - δ₀) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hkn.le (Real.exp_pos _).le
    obtain ⟨δ₀, hδ₀_pos, _, hQv_ev⟩ := hQv_small
    let δ' : ℝ := min δ₀ (ε / 2); have hδ'_pos : 0 < δ' := by positivity
    obtain ⟨K', _, hK'⟩ :=
      eventually_log_singularValues_and_step_bounds B P μ hB_subexp hσ_lim hδ'_pos
    have hlog_tendsto : Tendsto (fun n : ℕ ↦ Real.log (‖w‖ / 4) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (max K' 1), hπ_norm_ev, hQv_ev,
      (tendsto_order.mp hlog_tendsto).1 (-ε / 2) (by linarith)] with n hn hπn hQvn hlog_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
    have he_max := (hK' n (le_trans (le_max_left _ _) hn)).2 (i_max j); rw [hi_max_mem j] at he_max
    have hPw_low : (‖w‖ / 2) * Real.exp ((lamExp j - δ') * (n : ℝ)) ≤ ‖(P n : V →L[ℝ] V) w‖ := by
      calc (‖w‖ / 2) * Real.exp ((lamExp j - δ') * (n : ℝ))
          = Real.exp ((lamExp j - δ') * (n : ℝ)) * (‖w‖ / 2) := by ring
        _ ≤ ((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).singularValues (i_max j) * ‖π_n n j w‖ :=
            mul_le_mul he_max.2.1 hπn (by positivity) he_max.1.le
        _ ≤ ‖(P n : V →L[ℝ] V) w‖ := hPw_ge n
    have hQ_le : ‖(P n : V →L[ℝ] V) (Q j.succ v)‖ ≤
        (‖w‖ / 4) * Real.exp ((lamExp j - δ') * (n : ℝ)) := by
      refine hQvn.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      exact mul_le_mul_of_nonneg_right
        (show (lamExp j - δ₀) ≤ (lamExp j - δ') by linarith [min_le_left δ₀ (ε / 2)])
        (Nat.cast_nonneg n)
    have hv_add : (P n : V →L[ℝ] V) w + (P n : V →L[ℝ] V) (Q j.succ v) = (P n : V →L[ℝ] V) v := by
      rw [← map_add]; dsimp [w]; rw [sub_add_cancel]
    have hPv_low : (‖w‖ / 4) * Real.exp ((lamExp j - δ') * (n : ℝ)) ≤ ‖(P n : V →L[ℝ] V) v‖ := by
      have hsub : (P n : V →L[ℝ] V) w = (P n : V →L[ℝ] V) v - (P n : V →L[ℝ] V) (Q j.succ v) :=
        eq_sub_of_add_eq hv_add
      have htri : ‖(P n : V →L[ℝ] V) w‖ ≤
          ‖(P n : V →L[ℝ] V) v‖ + ‖(P n : V →L[ℝ] V) (Q j.succ v)‖ := by
        simpa [hsub] using norm_sub_le ((P n : V →L[ℝ] V) v) ((P n : V →L[ℝ] V) (Q j.succ v))
      linarith
    have hlog_ge : Real.log (‖w‖ / 4) + (lamExp j - δ') * (n : ℝ) ≤
        Real.log ‖(P n : V →L[ℝ] V) v‖ := by
      calc Real.log (‖w‖ / 4) + (lamExp j - δ') * (n : ℝ)
          = Real.log ((‖w‖ / 4) * Real.exp ((lamExp j - δ') * (n : ℝ))) := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ Real.log ‖(P n : V →L[ℝ] V) v‖ := Real.log_le_log (by positivity) hPv_low
    have hdiv_ge : Real.log (‖w‖ / 4) / (n : ℝ) + (lamExp j - δ') ≤
        Real.log ‖(P n : V →L[ℝ] V) v‖ / (n : ℝ) :=
      (by rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne'] :
          Real.log (‖w‖ / 4) / (n : ℝ) + (lamExp j - δ') =
            (Real.log (‖w‖ / 4) + (lamExp j - δ') * (n : ℝ)) / (n : ℝ)).trans_le
        (div_le_div_of_nonneg_right hlog_ge hn_pos.le)
    have hδ'_le : δ' ≤ ε / 2 := min_le_right _ _; linarith
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [hlower ((lamExp j - a) / 2) (by linarith)] with n hn; linarith
  · filter_upwards [hupper ((b - lamExp j) / 2) (by linarith)] with n hn; linarith

/-- Raghunathan's deterministic multiplicative ergodic theorem: if a sequence of invertible
operators `B n` on a finite-dimensional real inner product space has subexponential step growth and
the normalized log singular values of `P n = B (n-1) ∘ ⋯ ∘ B 0` converge to `μ i`, then there
exists a strictly decreasing Lyapunov filtration `V_sub` with strictly decreasing exponents
`lamExp` matching `μ` in spectrum and multiplicity. -/
theorem raghunathan_deterministic_filtration
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] (B : ℕ → V ≃L[ℝ] V)
    (hB_subexp : Tendsto (fun n : ℕ ↦ (Real.posLog ‖(B n : V →L[ℝ] V)‖ +
      Real.posLog ‖((B n).symm : V →L[ℝ] V)‖) / (n : ℝ)) atTop (𝓝 0))
    (μ : Fin (Module.finrank ℝ V) → ℝ) (hμ_anti : Antitone μ)
    (hσ_lim : ∀ i : Fin (Module.finrank ℝ V), Tendsto (fun n : ℕ ↦
      Real.log (((Nat.rec (ContinuousLinearEquiv.refl ℝ V)
        (fun k acc ↦ acc.trans (B k)) n : V ≃L[ℝ] V) : V →ₗ[ℝ] V).singularValues i) /
        (n : ℝ)) atTop (𝓝 (μ i))) :
    let P : ℕ → V ≃L[ℝ] V := fun n ↦ Nat.rec (ContinuousLinearEquiv.refl ℝ V)
      (fun k acc ↦ acc.trans (B k)) n
    ∃ (r : ℕ) (lamExp : Fin r → ℝ) (V_sub : Fin (r + 1) → Submodule ℝ V),
      StrictAnti lamExp ∧ V_sub 0 = ⊤ ∧ V_sub (Fin.last r) = ⊥ ∧ StrictAnti V_sub ∧
      (∀ (j : Fin r) (v : V), v ∈ V_sub j.castSucc → v ∉ V_sub j.succ →
        Tendsto (fun n : ℕ ↦ Real.log ‖P n v‖ / (n : ℝ)) atTop (𝓝 (lamExp j))) ∧
      Set.range lamExp = Set.range μ ∧
      ∀ j : Fin r, Module.finrank ℝ (V_sub j.castSucc) - Module.finrank ℝ (V_sub j.succ) =
        (Finset.univ.filter fun i : Fin (Module.finrank ℝ V) ↦ μ i = lamExp j).card := by
  classical
  intro P
  have hP_succ : ∀ n, (P (n + 1) : V →L[ℝ] V) = (B n : V →L[ℝ] V).comp (P n : V →L[ℝ] V) :=
    fun n ↦ by ext x; rfl
  let d := Module.finrank ℝ V; have hd_pos : 0 < d := Module.finrank_pos
  let S : Finset ℝ := Finset.univ.image μ
  have hS_ne : S.Nonempty := ⟨μ ⟨0, hd_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let r := S.card; have hr_pos : 0 < r := Finset.card_pos.mpr hS_ne
  let eS : Fin r ≃o S := S.orderIsoOfFin rfl; let lamExp : Fin r → ℝ := fun t ↦ (eS (Fin.rev t)).1
  have hlam_anti : StrictAnti lamExp := fun a b hab ↦ eS.strictMono (Fin.rev_lt_rev.mpr hab)
  have hlam_range : Set.range lamExp = Set.range μ := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (eS (Fin.rev t)).2; exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.rev (eS.symm
        ⟨μ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩), by simp [lamExp]⟩
  let B_fin : Fin r → Finset (Fin d) := fun t ↦ Finset.univ.filter fun i ↦ μ i = lamExp t
  let B_set : Fin r → Set (Fin d) := fun t ↦ (B_fin t : Set (Fin d))
  have hB_ne : ∀ t : Fin r, (B_fin t).Nonempty := fun t ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (eS (Fin.rev t)).2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i_min : Fin r → Fin d := fun t ↦ (B_fin t).min' (hB_ne t)
  let i_max : Fin r → Fin d := fun t ↦ (B_fin t).max' (hB_ne t)
  have hi_min_mem : ∀ t, μ (i_min t) = lamExp t :=
    fun t ↦ (Finset.mem_filter.mp (Finset.min'_mem _ (hB_ne t))).2
  have hi_max_mem : ∀ t, μ (i_max t) = lamExp t :=
    fun t ↦ (Finset.mem_filter.mp (Finset.max'_mem _ (hB_ne t))).2
  have hi_block : ∀ t, ∀ i ∈ B_set t, i_min t ≤ i ∧ i ≤ i_max t := fun t i hi ↦
    ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
  let I_set : Fin (r + 1) → Set (Fin d) := fun j ↦
    if h : j.1 < r then {i : Fin d | μ i ≤ lamExp ⟨j.1, h⟩} else ∅
  have hI_zero : I_set 0 = Set.univ := by
    ext i; simp only [Set.mem_univ, iff_true]; dsimp only [I_set]
    split_ifs with h0
    · have hμi : μ i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hmem : (⟨μ i, hμi⟩ : S) ≤ eS (Fin.rev ⟨0, hr_pos⟩) := by
        rw [← eS.apply_symm_apply ⟨μ i, hμi⟩, eS.le_iff_le]
        change (eS.symm ⟨μ i, hμi⟩).1 ≤ (Fin.rev ⟨0, hr_pos⟩).1
        rw [Fin.val_rev]; change _ ≤ r - (0 + 1)
        exact Nat.le_sub_one_of_lt (eS.symm ⟨μ i, hμi⟩).2
      exact hmem
    · exact absurd hr_pos h0
  have hI_last : I_set (Fin.last r) = ∅ := by simp [I_set]
  have hB_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin r)) B_set := fun a _ b _ hab ↦ by
    change Disjoint (B_set a) (B_set b); rw [Set.disjoint_left]; intro i ha hb
    exact hab (hlam_anti.injective
      ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  have hI_eq_biUnion : ∀ j : Fin (r + 1),
      I_set j = ⋃ t ∈ Finset.univ.filter (fun t : Fin r ↦ j.1 ≤ t.1), B_set t := by
    intro j; ext i; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    by_cases hj : j.1 < r
    · simp only [I_set, hj, ↓reduceDIte, Set.mem_ofPred_eq]; constructor
      · intro hi; obtain ⟨t, ht⟩ := hlam_range.symm.subset ⟨i, rfl⟩
        refine ⟨t, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm⟩⟩
        by_contra hlt; push Not at hlt; linarith [hlam_anti (show t < ⟨j.1, hj⟩ from hlt)]
      · rintro ⟨t, hjt, hit⟩; rw [(Finset.mem_filter.mp hit).2]; exact hlam_anti.antitone hjt
    · simp only [I_set, hj, ↓reduceDIte, Set.mem_empty_iff_false, false_iff, not_exists, not_and]
      intro t hjt; omega
  have hI_compl : ∀ j : Fin r,
      (I_set j.castSucc)ᶜ = ⋃ t ∈ Finset.univ.filter (fun t : Fin r ↦ t < j), B_set t := by
    intro j; ext i; simp only [Set.mem_compl_iff, hI_eq_biUnion, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop, not_exists, not_and, Fin.val_castSucc]; constructor
    · intro hnot; obtain ⟨t, ht⟩ := hlam_range.symm.subset ⟨i, rfl⟩
      have hit : i ∈ B_set t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm⟩
      refine ⟨t, ?_, hit⟩; by_contra hge; push Not at hge; exact hnot t (Fin.le_def.mp hge) hit
    · rintro ⟨t, htj, hit⟩ s _ his
      exact Set.disjoint_left.mp (hB_disj trivial trivial (fun h ↦ by omega : t ≠ s)) hit his
  have hI_succ_union : ∀ j : Fin r, I_set j.castSucc = B_set j ∪ I_set j.succ ∧
      Disjoint (B_set j) (I_set j.succ) := fun j ↦ ⟨by
    ext i; rw [hI_eq_biUnion j.castSucc, hI_eq_biUnion j.succ]
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, Fin.val_castSucc, Fin.val_succ]; constructor
    · rintro ⟨t, hjt, hit⟩; rcases eq_or_lt_of_le hjt with heq | hlt
      · exact Or.inl (by simpa [Fin.ext heq] using hit)
      · exact Or.inr ⟨t, hlt, hit⟩
    · rintro (hit | ⟨t, hjt, hit⟩)
      · exact ⟨j, le_rfl, hit⟩
      · exact ⟨t, Nat.le_of_succ_le hjt, hit⟩, by
    rw [hI_eq_biUnion j.succ, Set.disjoint_iUnion₂_right]; intro t ht
    exact hB_disj trivial trivial (fun h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at ht; omega)⟩
  have hI_min_le : ∀ j : Fin r, ∀ i ∈ I_set j.castSucc, i_min j ≤ i := by
    intro j i hi; by_contra hlt; push Not at hlt
    have hmu1 : μ i ≤ lamExp j := by
      dsimp only [I_set] at hi; split_ifs at hi with hj_lt
      · exact hi
      · exact absurd j.2 hj_lt
    have hmu2 : lamExp j ≤ μ i := by rw [← hi_min_mem j]; exact hμ_anti hlt.le
    have hi_mem : i ∈ B_fin j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hmu1 hmu2⟩
    exact not_le_of_gt hlt (Finset.min'_le (B_fin j) i hi_mem)
  have hI_strictAnti : StrictAnti I_set := fun a b hab ↦ by
    rw [Set.ssubset_iff_subset_ne]; constructor
    · intro i hi; rw [hI_eq_biUnion] at hi ⊢
      rcases Set.mem_iUnion₂.mp hi with ⟨t, ht, hit⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hit⟩
    · intro heq; let a' : Fin r := ⟨a.1, by omega⟩; obtain ⟨i₀, hi₀⟩ := hB_ne a'
      have hmem_a : i₀ ∈ I_set a := by
        rw [hI_eq_biUnion]; exact Set.mem_iUnion₂.mpr ⟨a', by simp [a'], hi₀⟩
      rw [← heq, hI_eq_biUnion] at hmem_a; rcases Set.mem_iUnion₂.mp hmem_a with ⟨t, ht, hit⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hne : a' ≠ t := fun h ↦ by
        have h1 : a'.1 = t.1 := congrArg Fin.val h; dsimp only [a'] at h1
        have h2 : a.1 < b.1 := hab; omega
      exact Set.disjoint_left.mp (hB_disj trivial trivial hne) hi₀ hit
  let b : ℕ → OrthonormalBasis (Fin d) ℝ V :=
    fun n ↦ ((P n : V →L[ℝ] V) : V →ₗ[ℝ] V).rightSingularBasis
  let U : ℕ → Fin (r + 1) → Submodule ℝ V := fun n j ↦ (b n).spanIndices (I_set j)
  let Q_n : ℕ → Fin (r + 1) → V →L[ℝ] V := fun n j ↦ (U n j).starProjection
  have hQ_exists : ∀ j : Fin (r + 1), ∃ Q : V →L[ℝ] V, Tendsto (fun n ↦ Q_n n j) atTop (𝓝 Q) :=
    fun j ↦ raghunathan_projection_limit B P hP_succ μ hB_subexp hσ_lim hr_pos lamExp hlam_anti
      B_set I_set i_min i_max hi_block hI_min_le hi_min_mem hi_max_mem hB_disj hI_zero hI_last
      hI_compl j
  choose Q hQ_lim using hQ_exists
  let V_sub : Fin (r + 1) → Submodule ℝ V := fun j ↦ LinearMap.range ((Q j : V →L[ℝ] V) : V →ₗ[ℝ] V)
  have hQ_idem : ∀ j, (Q j).comp (Q j) = Q j := fun j ↦ by
    have hcomp_n : ∀ n, (Q_n n j).comp (Q_n n j) = Q_n n j := fun n ↦ by
      ext x; exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    have hlim_comp : Tendsto (fun n ↦ (Q_n n j).comp (Q_n n j)) atTop (𝓝 ((Q j).comp (Q j))) :=
      (ContinuousLinearMap.compL ℝ V V V).continuous₂.tendsto (Q j, Q j) |>.comp
        ((hQ_lim j).prodMk_nhds (hQ_lim j))
    exact tendsto_nhds_unique (by simp_rw [hcomp_n]; exact hQ_lim j) hlim_comp |>.symm
  have hQ_symm : ∀ j x y, ⟪Q j x, y⟫ = ⟪x, Q j y⟫ := fun j x y ↦ by
    have hs_n : ∀ n, ⟪Q_n n j x, y⟫ = ⟪x, Q_n n j y⟫ :=
      fun n ↦ (U n j).inner_starProjection_left_eq_right x y
    have h1 : Tendsto (fun n ↦ ⟪Q_n n j x, y⟫) atTop (𝓝 ⟪Q j x, y⟫) :=
      ((ContinuousLinearMap.apply ℝ V x).continuous.inner continuous_const).tendsto _ |>.comp
        (hQ_lim j)
    have h2 : Tendsto (fun n ↦ ⟪x, Q_n n j y⟫) atTop (𝓝 ⟪x, Q j y⟫) :=
      (continuous_const.inner (ContinuousLinearMap.apply ℝ V y).continuous).tendsto _ |>.comp
        (hQ_lim j)
    exact tendsto_nhds_unique h1 (by simp_rw [hs_n]; exact h2)
  have hQ_starProj : ∀ j, Q j = (V_sub j).starProjection :=
    fun j ↦ symmetric_idempotent_eq_starProjection (Q j) (hQ_idem j) (hQ_symm j)
  have hV_finrank : ∀ j, Module.finrank ℝ (V_sub j) = (I_set j).ncard := fun j ↦ by
    have htr_lim : Tendsto (fun n ↦ LinearMap.trace ℝ V ((Q_n n j : V →L[ℝ] V) : V →ₗ[ℝ] V))
        atTop (𝓝 (LinearMap.trace ℝ V ((Q j : V →L[ℝ] V) : V →ₗ[ℝ] V))) :=
      continuous_linearMap_trace.tendsto _ |>.comp (hQ_lim j)
    have htr_n : ∀ n, LinearMap.trace ℝ V ((Q_n n j : V →L[ℝ] V) : V →ₗ[ℝ] V) =
        ((I_set j).ncard : ℝ) := fun n ↦ by
      dsimp only [Q_n]; rw [(U n j).trace_starProjection]; dsimp only [U]
      rw [(b n).finrank_spanIndices_set]
    have htr_eq : LinearMap.trace ℝ V ((Q j : V →L[ℝ] V) : V →ₗ[ℝ] V) = ((I_set j).ncard : ℝ) :=
      tendsto_nhds_unique htr_lim (by simp_rw [htr_n]; exact tendsto_const_nhds)
    rw [hQ_starProj j, (V_sub j).trace_starProjection] at htr_eq; exact_mod_cast htr_eq
  have hV_zero : V_sub 0 = ⊤ := by
    have hQ0 : Q 0 = ContinuousLinearMap.id ℝ V := by
      have htop : ∀ n, Q_n n 0 = ContinuousLinearMap.id ℝ V := fun n ↦ by
        have hUt : U n 0 = ⊤ := by dsimp [U]; rw [hI_zero]; exact spanIndices_univ (b n)
        dsimp [Q_n]; rw [hUt, Submodule.starProjection_top]
      exact tendsto_nhds_unique (hQ_lim 0) (by simp_rw [htop]; exact tendsto_const_nhds)
    dsimp only [V_sub]; rw [hQ0]; simp
  have hV_last : V_sub (Fin.last r) = ⊥ := by
    have hQr : Q (Fin.last r) = 0 := by
      have hbot : ∀ n, Q_n n (Fin.last r) = 0 := fun n ↦ by
        have hUb : U n (Fin.last r) = ⊥ := by
          dsimp [U]; rw [hI_last, (b n).spanIndices_eq_span]; simp
        dsimp [Q_n]; rw [hUb, Submodule.starProjection_bot]
      exact tendsto_nhds_unique (hQ_lim (Fin.last r)) (by simp_rw [hbot]; exact tendsto_const_nhds)
    dsimp only [V_sub]; rw [hQr]; simp
  have hQ_comp_mono : ∀ {a b_i : Fin (r + 1)}, a ≤ b_i → (Q a).comp (Q b_i) = Q b_i :=
    fun {a b_i} hab ↦ by
      have hcn : ∀ n, (Q_n n a).comp (Q_n n b_i) = Q_n n b_i := fun n ↦ by
        ext x; have hsub : U n b_i ≤ U n a := (b n).spanIndices_mono (hI_strictAnti.antitone hab)
        exact Submodule.starProjection_eq_self_iff.mpr
          (hsub (Submodule.starProjection_apply_mem (U n b_i) x))
      have hl : Tendsto (fun n ↦ (Q_n n a).comp (Q_n n b_i)) atTop (𝓝 ((Q a).comp (Q b_i))) :=
        (ContinuousLinearMap.compL ℝ V V V).continuous₂.tendsto (Q a, Q b_i) |>.comp
          ((hQ_lim a).prodMk_nhds (hQ_lim b_i))
      exact tendsto_nhds_unique (by simp_rw [hcn]; exact hQ_lim b_i) hl |>.symm
  have hV_mono : Antitone V_sub := fun a b_i hab ↦ by
    rintro v ⟨x, rfl⟩; exact ⟨Q b_i x, congrArg (fun T : V →L[ℝ] V ↦ T x) (hQ_comp_mono hab)⟩
  have hV_strictAnti : StrictAnti V_sub := fun a b_i hab ↦ by
    refine lt_of_le_of_ne (hV_mono hab.le) fun heq ↦ ?_
    have hlt : (I_set b_i).ncard < (I_set a).ncard :=
      Set.ncard_lt_ncard (hI_strictAnti hab) (Set.toFinite _)
    have hfeq := congrArg (fun K : Submodule ℝ V ↦ Module.finrank ℝ K) heq
    rw [hV_finrank, hV_finrank] at hfeq; omega
  refine ⟨r, lamExp, V_sub, hlam_anti, hV_zero, hV_last, hV_strictAnti, ?_, hlam_range, fun j ↦ ?_⟩
  · exact fun j v hv1 hv2 ↦ raghunathan_growth_limit B P hP_succ μ hB_subexp hσ_lim lamExp hlam_anti
      B_set I_set i_min i_max hi_block hI_min_le hi_min_mem hi_max_mem hB_disj hI_zero hI_last
      hI_compl hI_succ_union Q hQ_lim hQ_idem hQ_comp_mono V_sub hQ_starProj j v hv1 hv2
  · rw [hV_finrank, hV_finrank]
    have hne : (I_set j.succ).ncard + (B_set j).ncard = (I_set j.castSucc).ncard := by
      rw [← Set.ncard_union_eq (hI_succ_union j).2.symm (Set.toFinite _) (Set.toFinite _),
        Set.union_comm, ← (hI_succ_union j).1]
    have hcard : (B_set j).ncard = (B_fin j).card := Set.ncard_coe_finset _
    change (I_set j.castSucc).ncard - (I_set j.succ).ncard = (B_fin j).card; omega

end Dynamics.LivsicOseledetsBSG
