module

public import PaperLib.Probability.VariationalSPDE.SteklovQuadVar

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Steklov Drift-Square Convergence in Measure

This module proves convergence in measure of the Steklov squared drift increments
`h_n⁻¹ ∫_0^{t - h_n} ‖b(r + h_n) - b(r)‖² dr → 0` for variational SPDE processes `Y = b + I`
using orthogonal projections onto finite-dimensional subspaces of `ι(V)`:

* `ProbabilityTheory.tendsto_steklov_drift_sq_inMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 3: CHECK 3B — Steklov squared drift increments converge to `0` in measure -/

section SteklovDriftSquare

variable {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
  {e : HilbertBasis κ ℝ U} {T : ℝ≥0}

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- Exact Hilbert-space orthogonal projection inequality: for `P = W.starProjection` and
`Q = id - P`, `‖c‖² ≤ 2 ⟪c + d, c⟫ - 2 ⟪P c, d⟫ + ‖Q d‖²`. -/
private lemma norm_sq_le_of_starProjection (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (c d : H) :
    let P_W : H →L[ℝ] H := W.starProjection
    let Q_W : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - P_W
    ‖c‖ ^ 2 ≤ 2 * ⟪c + d, c⟫_ℝ - 2 * ⟪P_W c, d⟫_ℝ + ‖Q_W d‖ ^ 2 := by
  intro P_W Q_W
  have horth (x y : H) : ⟪P_W x, Q_W y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact W.starProjection_inner_eq_zero y (P_W x) (W.starProjection_apply_mem x)
  have hdecomp (x : H) : x = P_W x + Q_W x := by
    simp [Q_W]
  have hnorm_c : ‖c‖ ^ 2 = ‖P_W c‖ ^ 2 + ‖Q_W c‖ ^ 2 := by
    conv_lhs => rw [hdecomp c]
    rw [norm_add_sq_real, horth c c]; ring
  have hinner_dc : ⟪d, c⟫_ℝ = ⟪P_W d, P_W c⟫_ℝ + ⟪Q_W d, Q_W c⟫_ℝ := by
    conv_lhs => rw [hdecomp d, hdecomp c]
    rw [inner_add_left, inner_add_right, inner_add_right, horth d c,
      real_inner_comm (P_W c) (Q_W d), horth c d]; ring
  have hinner_Pc_d : ⟪P_W c, d⟫_ℝ = ⟪P_W d, P_W c⟫_ℝ := by
    conv_lhs => rw [hdecomp d]
    rw [inner_add_right, horth c d, add_zero, real_inner_comm]
  have hinner_cd : ⟪c + d, c⟫_ℝ = ‖c‖ ^ 2 + ⟪d, c⟫_ℝ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq]
  have hQ_sq : ‖Q_W c + Q_W d‖ ^ 2 = ‖Q_W c‖ ^ 2 + 2 * ⟪Q_W d, Q_W c⟫_ℝ + ‖Q_W d‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm (Q_W c) (Q_W d)]
  nlinarith [sq_nonneg ‖P_W c‖, sq_nonneg ‖Q_W c + Q_W d‖]

/-- Finite-dimensional subspace spanned by the first `m` images `ι (v 0), ..., ι (v (m - 1))`. -/
private def spanImage (ι : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun i : Fin m ↦ ι (v i))

private instance instFiniteDimensionalSpanImage (ι : V →L[ℝ] H) (v : ℕ → V) (m : ℕ) :
    FiniteDimensional ℝ (spanImage ι v m) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- Continuity of the time-increment map `r ↦ J (r + h).toNNReal ω - J r.toNNReal ω` on
`[0, t - h]` for a process `J` continuous on `[0, T]`. -/
private lemma continuousOn_increment_Icc {J : ℝ≥0 → Ω → H} {t : ℝ≥0} (htT : t ≤ T)
    {h : ℝ} (hh : 0 < h) {ω : Ω} (hJ : ContinuousOn (fun s ↦ J s ω) (Set.Iic T)) :
    ContinuousOn (fun r : ℝ ↦ J (r + h).toNNReal ω - J r.toNNReal ω)
      (Set.Icc (0 : ℝ) ((t : ℝ) - h)) :=
  (hJ.comp (continuous_real_toNNReal.comp (continuous_id.add continuous_const)).continuousOn
    fun _ hr ↦ (Real.toNNReal_le_iff_le_coe.mpr (by dsimp; linarith [hr.2])).trans htT).sub
    (hJ.comp continuous_real_toNNReal.continuousOn
      fun _ hr ↦ (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh])).trans htT)

omit [TopologicalSpace.SeparableSpace V] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- Contraction and vanishing of orthogonal complement projections `Q_m = id - W_m.starProjection`
along an exhausting finite-dimensional sequence `W_m = span {ι (v 0), ..., ι (v (m - 1))}`. -/
private lemma starProjection_complement_properties {ι : V →L[ℝ] H}
    (hι_dense : DenseRange ι) {v : ℕ → V} (hv_dense : DenseRange v) :
    let Q (m : ℕ) : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - (spanImage ι v m).starProjection
    (∀ m, ‖Q m‖ ≤ 1) ∧ ∀ x : H, Tendsto (fun m ↦ ‖Q m x‖) atTop (𝓝 0) := by
  intro Q
  have hQ_le (m : ℕ) (x : H) : ‖Q m x‖ ≤ ‖x‖ := by
    have horth : ⟪(spanImage ι v m).starProjection x, Q m x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (spanImage ι v m).starProjection_inner_eq_zero x _
        ((spanImage ι v m).starProjection_apply_mem x)
    have hsq : ‖x‖ ^ 2 = ‖(spanImage ι v m).starProjection x‖ ^ 2 + ‖Q m x‖ ^ 2 := by
      conv_lhs => rw [show x = (spanImage ι v m).starProjection x + Q m x by simp [Q]]
      rw [norm_add_sq_real, horth]; ring
    nlinarith [norm_nonneg x, norm_nonneg (Q m x), sq_nonneg ‖(spanImage ι v m).starProjection x‖]
  refine ⟨fun m ↦ ContinuousLinearMap.opNorm_le_bound (Q m) zero_le_one fun x ↦ by
      rw [one_mul]; exact hQ_le m x, fun x ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp (hι_dense x) (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hι_cont⟩ := Metric.continuous_iff.mp ι.continuous u (ε / 2) (by positivity)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hv_dense u) δ hδ
  have hk' : dist (ι u) (ι (v k)) < ε / 2 := by
    rw [dist_comm]; exact hι_cont (v k) (by rwa [dist_comm])
  have hdist : ‖x - ι (v k)‖ < ε := by
    rw [← dist_eq_norm]
    linarith [dist_triangle x (ι u) (ι (v k))]
  refine ⟨k + 1, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hmem : ι (v k) ∈ spanImage ι v m :=
    Submodule.subset_span ⟨⟨k, Nat.lt_of_succ_le hm⟩, rfl⟩
  have hsub_mem : (spanImage ι v m).starProjection x - ι (v k) ∈ spanImage ι v m :=
    (spanImage ι v m).sub_mem ((spanImage ι v m).starProjection_apply_mem x) hmem
  have horth : ⟪Q m x, (spanImage ι v m).starProjection x - ι (v k)⟫_ℝ = 0 :=
    (spanImage ι v m).starProjection_inner_eq_zero x _ hsub_mem
  have hpyth : ‖x - ι (v k)‖ ^ 2 =
      ‖Q m x‖ ^ 2 + ‖(spanImage ι v m).starProjection x - ι (v k)‖ ^ 2 := by
    have heq : x - ι (v k) = Q m x + ((spanImage ι v m).starProjection x - ι (v k)) := by
      simp [Q]
    rw [heq, norm_add_sq_real, horth]; ring
  have hle : ‖Q m x‖ ≤ ‖x - ι (v k)‖ := by
    nlinarith [norm_nonneg (Q m x), norm_nonneg (x - ι (v k)),
      sq_nonneg ‖(spanImage ι v m).starProjection x - ι (v k)‖]
  exact hle.trans_lt hdist

omit [TopologicalSpace.SeparableSpace V] in
/-- Tail Hilbert–Schmidt energy of `Q_m ∘ Φ` vanishes as `m → ∞` by dominated convergence. -/
private lemma tendsto_integral_hilbertSchmidtNorm_sq_comp_complement
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {ι : V →L[ℝ] H} (hι_dense : DenseRange ι) {v : ℕ → V} (hv_dense : DenseRange v)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) {t : ℝ≥0} (htT : t ≤ T) :
    let Q (m : ℕ) : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - (spanImage ι v m).starProjection
    Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        ((Q m).comp (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro Q
  have hQ_props := starProjection_complement_properties hι_dense hv_dense
  have hQ_norm (m : ℕ) : ‖Q m‖ ≤ 1 := hQ_props.1 m
  have hQ_lim (x : H) : Tendsto (fun m ↦ ‖Q m x‖) atTop (𝓝 0) := hQ_props.2 x
  have hQ_pt (m : ℕ) (x : H) : ‖Q m x‖ ≤ ‖x‖ :=
    ((Q m).le_opNorm x).trans (by nlinarith [hQ_norm m, norm_nonneg x])
  have hL_lim {L : U →L[ℝ] H} (hL : L.IsHilbertSchmidt) :
      Tendsto (fun m ↦ ((Q m).comp L).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
    classical
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum := hL.summable_norm_sq_apply e
    obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hsum.hasSum (ε / 2) (by positivity))
    have htail_lt : (∑' k : κ, ‖L (e k)‖ ^ 2) - ∑ k ∈ F, ‖L (e k)‖ ^ 2 < ε / 2 := by
      have h0 := hF F le_rfl
      rw [Real.dist_eq, abs_sub_comm] at h0
      exact (le_abs_self _).trans_lt h0
    have hF_lim : Tendsto (fun m ↦ ∑ k ∈ F, ‖Q m (L (e k))‖ ^ 2) atTop (𝓝 0) := by
      have h := tendsto_finsetSum F fun k (_ : k ∈ F) ↦
        (by simpa only [zero_pow two_ne_zero] using (hQ_lim (L (e k))).pow 2 :
          Tendsto (fun m ↦ ‖Q m (L (e k))‖ ^ 2) atTop (𝓝 0))
      rwa [Finset.sum_const_zero] at h
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hF_lim (ε / 2) (by positivity)
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _),
      ← (hL.comp_left (Q m)).tsum_norm_sq_apply e]
    have hsum_m := (hL.comp_left (Q m)).summable_norm_sq_apply e
    have hsplit (f : κ → ℝ) (hf : Summable f) :
        (∑' k : κ, f k) = (∑ k ∈ F, f k) + ∑' k : κ, if k ∈ F then 0 else f k := by
      have hsum_ite : Summable (fun k : κ ↦ if k ∈ F then f k else 0) :=
        summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hk]
      have hsum_rest : Summable (fun k : κ ↦ if k ∈ F then 0 else f k) := by
        have hrew : (fun k : κ ↦ if k ∈ F then 0 else f k) =
            fun k ↦ f k - if k ∈ F then f k else 0 := by
          ext k; by_cases hk : k ∈ F <;> simp [hk]
        rw [hrew]; exact hf.sub hsum_ite
      have hadd : (∑' k : κ, f k) =
          (∑' k : κ, if k ∈ F then f k else 0) + ∑' k : κ, if k ∈ F then 0 else f k := by
        rw [← hsum_ite.tsum_add hsum_rest]
        exact tsum_congr fun k ↦ by by_cases hk : k ∈ F <;> simp [hk]
      rw [hadd, tsum_eq_sum (s := F) (fun k hk ↦ by simp [hk])]
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    have hrest_le : (∑' k : κ, if k ∈ F then 0 else ‖((Q m).comp L) (e k)‖ ^ 2) ≤
        ∑' k : κ, if k ∈ F then 0 else ‖L (e k)‖ ^ 2 := by
      have hsum_r1 : Summable (fun k : κ ↦ if k ∈ F then 0 else ‖((Q m).comp L) (e k)‖ ^ 2) := by
        have hrew : (fun k : κ ↦ if k ∈ F then 0 else ‖((Q m).comp L) (e k)‖ ^ 2) =
            fun k ↦ ‖((Q m).comp L) (e k)‖ ^ 2 -
              if k ∈ F then ‖((Q m).comp L) (e k)‖ ^ 2 else 0 := by
          ext k; by_cases hk : k ∈ F <;> simp [hk]
        rw [hrew]
        exact hsum_m.sub (summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hk])
      have hsum_r2 : Summable (fun k : κ ↦ if k ∈ F then 0 else ‖L (e k)‖ ^ 2) := by
        have hrew : (fun k : κ ↦ if k ∈ F then 0 else ‖L (e k)‖ ^ 2) =
            fun k ↦ ‖L (e k)‖ ^ 2 - if k ∈ F then ‖L (e k)‖ ^ 2 else 0 := by
          ext k; by_cases hk : k ∈ F <;> simp [hk]
        rw [hrew]
        exact hsum.sub (summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hk])
      refine hsum_r1.tsum_le_tsum (fun k ↦ ?_) hsum_r2
      by_cases hk : k ∈ F
      · simp [hk]
      · simp only [hk, ↓reduceIte, ContinuousLinearMap.comp_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (hQ_pt m (L (e k))) 2
    have hhead_lt : ∑ k ∈ F, ‖((Q m).comp L) (e k)‖ ^ 2 < ε / 2 := by
      have h0 := hM m hm
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h0
      exact h0
    have h1 := hsplit _ hsum_m
    have h2 := hsplit _ hsum
    linarith
  have hQ_hs_le (m : ℕ) (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      ((Q m).comp (Φ s ω)).hilbertSchmidtNorm ^ 2 ≤ (Φ s ω).hilbertSchmidtNorm ^ 2 := by
    have hle : ((Q m).comp (Φ s ω)).hilbertSchmidtNorm ≤ (Φ s ω).hilbertSchmidtNorm :=
      (hilbertSchmidtNorm_comp_left_le (hI.isHilbertSchmidt hs ω) (Q m)).trans
        (by nlinarith [hQ_norm m, ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ s ω)])
    exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hle 2
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT)
  have hI_comp (m : ℕ) := hI.comp_clm hβ (Q m)
  have hsm_outer (m : ℕ) : AEStronglyMeasurable (fun ω ↦
      ∫ s in Set.Icc (0 : ℝ) t, ((Q m).comp (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P :=
    (integrable_setIntegral_Icc_le htT
      (hs_norm_sq_isStronglyProgressiveOn e (hI_comp m).isStronglyProgressiveOn
        (fun s hs ω ↦ (hI_comp m).isHilbertSchmidt hs ω))
      (fun _ _ _ ↦ sq_nonneg _) (hI_comp m).ae_integrableOn_hilbertSchmidtNorm_sq
      (hI_comp m).integrable_integral_hilbertSchmidtNorm_sq).aestronglyMeasurable
  have hinner_lim : ∀ᵐ ω ∂P, Tendsto (fun m ↦
      ∫ s in Set.Icc (0 : ℝ) t, ((Q m).comp (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
      atTop (𝓝 0) := by
    filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (fun m ↦ by
        have hprog := (hs_norm_sq_isStronglyProgressiveOn e (hI_comp m).isStronglyProgressiveOn
          (fun s hs ω ↦ (hI_comp m).isHilbertSchmidt hs ω)).stronglyMeasurable_indicator_Icc
        exact ((hprog.comp_measurable
          (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsub_t le_rfl)).congr
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            simp [Set.indicator_of_mem (hsub_t hs)]))
      (hω.mono_set hsub_t)
      (fun m ↦ (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hQ_hs_le m s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hsub_t hs).2) ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        hL_lim (hI.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr (hsub_t hs).2) ω))
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
    hsm_outer hI.integrable_integral_hilbertSchmidtNorm_sq
    (fun m ↦ by
      filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq,
        (hI_comp m).ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω hωm
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      exact (setIntegral_mono_on (hωm.mono_set hsub_t) (hω.mono_set hsub_t) measurableSet_Icc
        fun s hs ↦ hQ_hs_le m s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hsub_t hs).2) ω).trans
        (setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hs ↦ hsub_t hs)))
    hinner_lim

/-- **CHECK 3B (Convergence in measure of Steklov squared drift increments to `0`)**:
for a variational process `Y = b + I` satisfying the weak equation against `Ystar ∈ L^q(0, T; V*)`
and `Y = ι w` with `w ∈ L^p(0, T; V)`,
`h_n⁻¹ ∫_0^{t - h_n} ‖b(r + h_n) - b(r)‖² dr → 0` in probability as `h_n → 0⁺`. -/
theorem tendsto_steklov_drift_sq_inMeasure
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {ι : V →L[ℝ] H} (hι_dense : DenseRange ι)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I Y b : ℝ≥0 → Ω → H}
    {w : ℝ≥0 → Ω → V} {Ystar : ℝ≥0 → Ω → StrongDual ℝ V}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hY : HasContinuousSupMoment ℱ P T 2 Y)
    (hb_eq : ∀ s ≤ T, ∀ ω, b s ω = Y s ω - I s ω)
    (hw_mem : ∀ᵐ ω ∂P,
      MemLp (fun s : ℝ ↦ w s.toNNReal ω) (ENNReal.ofReal p) (volume.restrict (Set.Icc 0 T)))
    (hYstar_weak : ∀ᵐ ω ∂P, ∀ v : V,
      AEStronglyMeasurable (fun s : ℝ ↦ Ystar s.toNNReal ω v) (volume.restrict (Set.Icc 0 T)))
    (hYstar_norm : ∀ᵐ ω ∂P,
      MemLp (fun s : ℝ ↦ ‖Ystar s.toNNReal ω‖) (ENNReal.ofReal q) (volume.restrict (Set.Icc 0 T)))
    (hY_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      Y s.toNNReal ω = ι (w s.toNNReal ω))
    (hweak : ∀ᵐ ω ∂P, ∀ v : V, ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ (T : ℝ) →
      ⟪ι v, b s.toNNReal ω - b r.toNNReal ω⟫_ℝ =
        ∫ u in Set.Icc r s, Ystar u.toNNReal ω v)
    {t : ℝ≥0} (htT : t ≤ T)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_lt : ∀ n, h n < (t : ℝ))
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
        ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2)
      atTop (fun _ ↦ (0 : ℝ)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have ht_pos : 0 < (t : ℝ) := (hh_pos 0).trans (hh_lt 0)
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT)
  have hb_cont (ω : Ω) : ContinuousOn (fun s : ℝ≥0 ↦ b s ω) (Set.Iic T) :=
    ((hY.continuousOn_path ω).sub (hI.hasContinuousSupMoment.continuousOn_path ω)).congr
      fun s hs ↦ hb_eq s hs ω
  have hb_adapt (s : ℝ≥0) (hs : s ≤ T) : StronglyMeasurable[ℱ s] (b s) := by
    have heq : b s = fun ω ↦ Y s ω - I s ω := funext fun ω ↦ hb_eq s hs ω
    rw [heq]
    exact (hY.stronglyAdapted hs).sub (hI.hasContinuousSupMoment.stronglyAdapted hs)
  obtain ⟨v, hv_dense⟩ := TopologicalSpace.exists_dense_seq V
  let P_W (m : ℕ) : H →L[ℝ] H := (spanImage ι v m).starProjection
  let Q_W (m : ℕ) : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - P_W m
  have hQ_tail := tendsto_integral_hilbertSchmidtNorm_sq_comp_complement hβ hι_dense hv_dense hI htT
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hQ_tail ((ε / 3) * (δ / 3)) (by positivity)
  have hQm_lt : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
      ((Q_W m).comp (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P < (ε / 3) * (δ / 3) := by
    have h0 := hm m le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)] at h0
  let bm := stdOrthonormalBasis ℝ (spanImage ι v m)
  have hW_le_range : spanImage ι v m ≤ LinearMap.range ι.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  have hex_pre (j : Fin (Module.finrank ℝ (spanImage ι v m))) : ∃ u : V, ι u = (bm j : H) :=
    hW_le_range (bm j).2
  choose wm hwm using hex_pre
  let Cm : ℝ := ∑ j, ‖wm j‖
  have hCm_nn : 0 ≤ Cm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hPW_norm_le (x : H) : ‖P_W m x‖ ≤ ∑ j, |⟪ι (wm j), x⟫_ℝ| := by
    have hmem : P_W m x ∈ spanImage ι v m := (spanImage ι v m).starProjection_apply_mem x
    have hrepr := congrArg (Subtype.val : spanImage ι v m → H) (bm.sum_repr' ⟨P_W m x, hmem⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
    rw [← hrepr]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hnorm_b : ‖(bm j : H)‖ = 1 := bm.orthonormal.1 j
    rw [norm_smul, hnorm_b, mul_one, Real.norm_eq_abs, hwm j]
    have hinner_eq : ⟪bm j, (⟨P_W m x, hmem⟩ : spanImage ι v m)⟫_ℝ = ⟪(bm j : H), x⟫_ℝ := by
      change ⟪(bm j : H), P_W m x⟫_ℝ = ⟪(bm j : H), x⟫_ℝ
      have h0 : ⟪x - P_W m x, (bm j : H)⟫_ℝ = 0 :=
        (spanImage ι v m).starProjection_inner_eq_zero x (bm j : H) (bm j).2
      rw [real_inner_comm (P_W m x) (bm j : H), real_inner_comm x (bm j : H)]
      linarith [inner_sub_left (𝕜 := ℝ) x (P_W m x) (bm j : H)]
    rw [hinner_eq]
  let A_n (n : ℕ) (ω : Ω) : ℝ :=
    2 * (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
      ⟪Y (r + h n).toNNReal ω - Y r.toNNReal ω, b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ
  let B_n (n : ℕ) (ω : Ω) : ℝ :=
    2 * (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
      |⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
        I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ|
  let C_n (n : ℕ) (ω : Ω) : ℝ :=
    (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
      ‖Q_W m (I (r + h n).toNNReal ω - I r.toNNReal ω)‖ ^ 2
  let D_n (n : ℕ) (ω : Ω) : ℝ :=
    (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
      ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2
  have hA_sm (n : ℕ) : AEStronglyMeasurable (A_n n) P := by
    refine AEStronglyMeasurable.const_mul ?_ (2 * (h n)⁻¹)
    refine aestronglyMeasurable_setIntegral_Icc_of_continuousOn (sub_pos.mpr (hh_lt n))
      (fun r hr ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · have h1 : (r + h n).toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
      have h2 : r.toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
      exact (((hY.stronglyAdapted h1).mono (ℱ.le _)).sub
        ((hY.stronglyAdapted h2).mono (ℱ.le _))).inner
        (((hb_adapt _ h1).mono (ℱ.le _)).sub ((hb_adapt _ h2).mono (ℱ.le _)))
    · exact (continuousOn_increment_Icc htT (hh_pos n) (hY.continuousOn_path ω)).inner
        (continuousOn_increment_Icc htT (hh_pos n) (hb_cont ω))
  have hB_sm (n : ℕ) : AEStronglyMeasurable (B_n n) P := by
    refine AEStronglyMeasurable.const_mul ?_ (2 * (h n)⁻¹)
    refine aestronglyMeasurable_setIntegral_Icc_of_continuousOn (sub_pos.mpr (hh_lt n))
      (fun r hr ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · have h1 : (r + h n).toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
      have h2 : r.toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
      exact continuous_abs.comp_stronglyMeasurable
        (((P_W m).continuous.comp_stronglyMeasurable
          (((hb_adapt _ h1).mono (ℱ.le _)).sub ((hb_adapt _ h2).mono (ℱ.le _)))).inner
          (((hI.hasContinuousSupMoment.stronglyAdapted h1).mono (ℱ.le _)).sub
            ((hI.hasContinuousSupMoment.stronglyAdapted h2).mono (ℱ.le _))))
    · exact continuous_abs.comp_continuousOn
        (((P_W m).continuous.comp_continuousOn
            (continuousOn_increment_Icc htT (hh_pos n) (hb_cont ω))).inner
          (continuousOn_increment_Icc htT (hh_pos n)
            (hI.hasContinuousSupMoment.continuousOn_path ω)))
  have hA_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A_n n ω) atTop (𝓝 0) := by
    have hh_nhds : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim
        (Eventually.of_forall hh_pos)
    filter_upwards [hw_mem, hYstar_weak, hYstar_norm, hY_ae, hweak]
      with ω hωw hωYw hωYn hωY hωwk
    have hres : Measure.restrict volume (Set.Icc (0 : ℝ) t) ≤
        Measure.restrict volume (Set.Icc (0 : ℝ) T) := Measure.restrict_mono hsub_t le_rfl
    have hdrift := tendsto_steklov_drift_error hpq ht_pos
      (hωw.mono_measure hres) (fun u ↦ (hωYw u).mono_measure hres)
      (hωYn.mono_measure hres) (ae_mono hres hωY)
      (fun u r s hr hrs hst ↦ hωwk u r s hr hrs (hst.trans (NNReal.coe_le_coe.mpr htT)))
    have hcomp := (hdrift.comp hh_nhds).const_mul 2
    simpa only [A_n, Function.comp_apply, mul_zero, mul_assoc] using hcomp
  have hB_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ B_n n ω) atTop (𝓝 0) := by
    filter_upwards [hYstar_weak, hYstar_norm, hweak] with ω hωYw hωYn hωwk
    have hres : Measure.restrict volume (Set.Icc (0 : ℝ) t) ≤
        Measure.restrict volume (Set.Icc (0 : ℝ) T) := Measure.restrict_mono hsub_t le_rfl
    have hμt_fin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) t)) :=
      ⟨by simp [Real.volume_Icc]⟩
    have hq_gt : 1 < q := by
      have h1 : q⁻¹ < 1 := by linarith [hpq.inv_add_inv_eq_one, inv_pos.mpr hpq.pos]
      have h2 := mul_lt_mul_of_pos_right h1 hpq.symm.pos
      rwa [inv_mul_cancel₀ hpq.symm.pos.ne', one_mul] at h2
    have hYn_int : IntegrableOn (fun s : ℝ ↦ ‖Ystar s.toNNReal ω‖) (Set.Icc (0 : ℝ) t) :=
      (hωYn.mono_measure hres).integrable (ENNReal.one_le_ofReal.mpr hq_gt.le)
    set J_ω : ℝ := ∫ s in Set.Icc (0 : ℝ) t, ‖Ystar s.toNNReal ω‖
    have hJ_nn : 0 ≤ J_ω := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
    have hc : IsCompact (Set.Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
    have huc := hc.uniformContinuousOn_of_continuous
      (hI.hasContinuousSupMoment.continuousOn_path ω)
    rw [Metric.tendsto_atTop]
    intro η hη
    let η' : ℝ := η / (2 * (Cm * J_ω + 1))
    have hη' : 0 < η' := by positivity
    obtain ⟨δ_ω, hδ_ω, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc η' hη'
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh_lim δ_ω hδ_ω
    refine ⟨N, fun n hn ↦ ?_⟩
    have hhn_pos : 0 < h n := hh_pos n
    have hhn_lt : h n < δ_ω := by
      have h0 := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos hhn_pos] at h0
    have hI_small (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :
        ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ≤ η' := by
      have h1 : (r + h n).toNNReal ∈ Set.Iic T :=
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
      have h2 : r.toNNReal ∈ Set.Iic T :=
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hhn_pos])).trans htT
      have hdist : dist (r + h n).toNNReal r.toNNReal < δ_ω := by
        rw [NNReal.dist_eq, Real.coe_toNNReal _ (by linarith [hr.1, hhn_pos]),
          Real.coe_toNNReal _ hr.1, add_sub_cancel_left, abs_of_pos hhn_pos]
        exact hhn_lt
      rw [← dist_eq_norm]
      exact (hmod _ h1 _ h2 hdist).le
    have hPW_bd (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :
        ‖P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω)‖ ≤
          Cm * ∫ u in Set.Icc r (r + h n), ‖Ystar u.toNNReal ω‖ := by
      have hsub_r : Set.Icc r (r + h n) ⊆ Set.Icc (0 : ℝ) t :=
        Set.Icc_subset_Icc hr.1 (by linarith [hr.2])
      refine (hPW_norm_le _).trans ?_
      dsimp only [Cm]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hωwk (wm j) r (r + h n) hr.1 (by linarith [hhn_pos])
        (by linarith [hr.2, NNReal.coe_le_coe.mpr htT]), ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (setIntegral_mono_on ?_ ((hYn_int.mono_set hsub_r).const_mul ‖wm j‖)
          measurableSet_Icc fun u _ ↦ ?_)
      · refine ((hYn_int.mono_set hsub_r).const_mul ‖wm j‖).mono'
          (continuous_abs.comp_aestronglyMeasurable ((hωYw (wm j)).mono_measure
            (Measure.restrict_mono (hsub_r.trans hsub_t) le_rfl)))
          ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs, mul_comm]
        exact (Ystar u.toNNReal ω).le_opNorm (wm j)
      · rw [mul_comm]; exact (Ystar u.toNNReal ω).le_opNorm (wm j)
    have hrect := steklov_rectangle_integral_le (sub_nonneg.mpr (hh_lt n).le) hhn_pos
      (g := fun s ↦ ‖Ystar s.toNNReal ω‖) (fun _ _ ↦ norm_nonneg _)
      (by simpa only [sub_add_cancel] using hYn_int)
    have hB_nn : 0 ≤ B_n n ω :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hB_nn]
    have hcont_B : ContinuousOn (fun r : ℝ ↦
        |⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
          I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ|) (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
      continuous_abs.comp_continuousOn
        (((P_W m).continuous.comp_continuousOn
            (continuousOn_increment_Icc htT hhn_pos (hb_cont ω))).inner
          (continuousOn_increment_Icc htT hhn_pos
            (hI.hasContinuousSupMoment.continuousOn_path ω)))
    have hint_le : ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
        |⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
          I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ| ≤
        (η' * Cm) * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          (∫ u in Set.Icc r (r + h n), ‖Ystar u.toNNReal ω‖) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hcont_B.integrableOn_Icc (hrect.1.const_mul (η' * Cm))
        measurableSet_Icc fun r hr ↦ ?_
      calc |⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
              I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ|
          ≤ ‖P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω)‖ *
              ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ := abs_real_inner_le_norm _ _
        _ ≤ (Cm * ∫ u in Set.Icc r (r + h n), ‖Ystar u.toNNReal ω‖) * η' :=
            mul_le_mul (hPW_bd r hr) (hI_small r hr) (norm_nonneg _)
              (mul_nonneg hCm_nn (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _))
        _ = (η' * Cm) * ∫ u in Set.Icc r (r + h n), ‖Ystar u.toNNReal ω‖ := by ring
    have hrect_le : (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
        (∫ u in Set.Icc r (r + h n), ‖Ystar u.toNNReal ω‖) ≤ J_ω := by
      simpa only [sub_add_cancel, J_ω] using hrect.2
    have hB_le : B_n n ω ≤ 2 * η' * (Cm * J_ω) := by
      dsimp only [B_n]
      calc 2 * (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
              |⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
                I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ|
          ≤ 2 * (h n)⁻¹ * ((η' * Cm) * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
              (∫ u in Set.Icc r (r + h n), ‖Ystar u.toNNReal ω‖)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (2 * η' * Cm) * ((h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
              (∫ u in Set.Icc r (r + h n), ‖Ystar u.toNNReal ω‖)) := by ring
        _ ≤ (2 * η' * Cm) * J_ω := mul_le_mul_of_nonneg_left hrect_le (by positivity)
        _ = 2 * η' * (Cm * J_ω) := by ring
    have hlt_η : 2 * η' * (Cm * J_ω) < η := by
      have h1 : Cm * J_ω < Cm * J_ω + 1 := lt_add_one _
      calc 2 * η' * (Cm * J_ω)
          < 2 * η' * (Cm * J_ω + 1) := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = η := by dsimp only [η']; field_simp [show Cm * J_ω + 1 ≠ 0 by positivity]
    exact hB_le.trans_lt hlt_η
  have hA_im := tendstoInMeasure_of_tendsto_ae hA_sm hA_ae
  have hB_im := tendstoInMeasure_of_tendsto_ae hB_sm hB_ae
  rw [tendstoInMeasure_iff_measureReal_norm] at hA_im hB_im
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (hA_im (ε / 3) (by positivity)) (δ / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (hB_im (ε / 3) (by positivity)) (δ / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hI_Q := hI.comp_clm hβ (Q_W m)
  have hCn_int := integral_steklov_norm_sq_wiener_le hβ hI_Q htT (hh_pos n) (hh_lt n)
  have hCn_eq (ω : Ω) : C_n n ω = (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
      ‖Q_W m (I (r + h n).toNNReal ω) - Q_W m (I r.toNNReal ω)‖ ^ 2 := by
    dsimp only [C_n]; congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun r _ ↦ by rw [(Q_W m).map_sub]
  have hbadC : P.real {ω | ε / 3 ≤ C_n n ω} < δ / 3 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ mul_nonneg (inv_nonneg.mpr (hh_pos n).le)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))
      (hCn_int.1.congr (Eventually.of_forall fun ω ↦ (hCn_eq ω).symm)) (ε / 3)
    have hint_lt : ∫ ω, C_n n ω ∂P < (ε / 3) * (δ / 3) := by
      simpa only [hCn_eq] using hCn_int.2.trans_lt hQm_lt
    exact lt_of_mul_lt_mul_left (hmarkov.trans_lt hint_lt) (by positivity)
  have hbadA : P.real {ω | ε / 3 ≤ |A_n n ω|} < δ / 3 := by
    have h0 := hN₁ n ((le_max_left N₁ N₂).trans hn)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
      using h0
  have hbadB : P.real {ω | ε / 3 ≤ |B_n n ω|} < δ / 3 := by
    have h0 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
      using h0
  have hD_le (ω : Ω) : 0 ≤ D_n n ω ∧ D_n n ω ≤ |A_n n ω| + |B_n n ω| + C_n n ω := by
    have hD_nn : 0 ≤ D_n n ω :=
      mul_nonneg (inv_nonneg.mpr (hh_pos n).le)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
    refine ⟨hD_nn, ?_⟩
    have hcb := continuousOn_increment_Icc htT (hh_pos n) (hb_cont ω)
    have hcY := continuousOn_increment_Icc htT (hh_pos n) (hY.continuousOn_path ω)
    have hcI := continuousOn_increment_Icc htT (hh_pos n)
      (hI.hasContinuousSupMoment.continuousOn_path ω)
    let sI := Set.Icc (0 : ℝ) ((t : ℝ) - h n)
    have hiD : IntegrableOn (fun r : ℝ ↦
        ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2) sI :=
      (((continuous_pow 2).comp continuous_norm).comp_continuousOn hcb).integrableOn_Icc
    have hiA : IntegrableOn (fun r : ℝ ↦
        ⟪Y (r + h n).toNNReal ω - Y r.toNNReal ω,
          b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ) sI :=
      (hcY.inner (𝕜 := ℝ) hcb).integrableOn_Icc
    have hiB : IntegrableOn (fun r : ℝ ↦
        |⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
          I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ|) sI :=
      (continuous_abs.comp_continuousOn
        (((P_W m).continuous.comp_continuousOn hcb).inner (𝕜 := ℝ) hcI)).integrableOn_Icc
    have hiC : IntegrableOn (fun r : ℝ ↦
        ‖Q_W m (I (r + h n).toNNReal ω - I r.toNNReal ω)‖ ^ 2) sI :=
      (((continuous_pow 2).comp continuous_norm).comp_continuousOn
        ((Q_W m).continuous.comp_continuousOn hcI)).integrableOn_Icc
    have hiAB : IntegrableOn (fun r : ℝ ↦
        2 * ⟪Y (r + h n).toNNReal ω - Y r.toNNReal ω,
          b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ +
        2 * |⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
          I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ|) sI :=
      (hiA.const_mul 2).add (hiB.const_mul 2)
    have hint_mono : ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
        ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2 ≤
        2 * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ⟪Y (r + h n).toNNReal ω - Y r.toNNReal ω,
              b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ) +
        2 * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            |⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
              I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ|) +
        ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ‖Q_W m (I (r + h n).toNNReal ω - I r.toNNReal ω)‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hiA.const_mul 2) (hiB.const_mul 2), ← integral_add hiAB hiC]
      refine setIntegral_mono_on hiD (hiAB.add hiC) measurableSet_Icc fun r hr ↦ ?_
      have h1 : (r + h n).toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
      have h2 : r.toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
      have hcd : (b (r + h n).toNNReal ω - b r.toNNReal ω) +
          (I (r + h n).toNNReal ω - I r.toNNReal ω) =
          Y (r + h n).toNNReal ω - Y r.toNNReal ω := by
        rw [hb_eq _ h1 ω, hb_eq _ h2 ω]; abel
      have hineq := norm_sq_le_of_starProjection (spanImage ι v m)
        (b (r + h n).toNNReal ω - b r.toNNReal ω) (I (r + h n).toNNReal ω - I r.toNNReal ω)
      rw [hcd] at hineq
      linarith [neg_abs_le ⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
        I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ]
    have hmul := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr (hh_pos n).le)
    have hrew : (h n)⁻¹ * (2 * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ⟪Y (r + h n).toNNReal ω - Y r.toNNReal ω,
              b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ) +
        2 * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            |⟪P_W m (b (r + h n).toNNReal ω - b r.toNNReal ω),
              I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ|) +
        ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ‖Q_W m (I (r + h n).toNNReal ω - I r.toNNReal ω)‖ ^ 2) =
        A_n n ω + B_n n ω + C_n n ω := by dsimp only [A_n, B_n, C_n]; ring
    rw [hrew] at hmul
    linarith [le_abs_self (A_n n ω), le_abs_self (B_n n ω)]
  have hcover : {ω | ε ≤ ‖D_n n ω - 0‖} ⊆
      {ω | ε / 3 ≤ |A_n n ω|} ∪ ({ω | ε / 3 ≤ |B_n n ω|} ∪ {ω | ε / 3 ≤ C_n n ω}) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg (hD_le ω).1] at hω
    linarith [(hD_le ω).2]
  calc P.real {ω | ε ≤ ‖D_n n ω - 0‖}
      ≤ P.real ({ω | ε / 3 ≤ |A_n n ω|} ∪
          ({ω | ε / 3 ≤ |B_n n ω|} ∪ {ω | ε / 3 ≤ C_n n ω})) := measureReal_mono hcover
    _ ≤ P.real {ω | ε / 3 ≤ |A_n n ω|} +
          P.real ({ω | ε / 3 ≤ |B_n n ω|} ∪ {ω | ε / 3 ≤ C_n n ω}) := measureReal_union_le _ _
    _ ≤ P.real {ω | ε / 3 ≤ |A_n n ω|} +
          (P.real {ω | ε / 3 ≤ |B_n n ω|} + P.real {ω | ε / 3 ≤ C_n n ω}) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ < δ := by linarith

end SteklovDriftSquare

end ProbabilityTheory
