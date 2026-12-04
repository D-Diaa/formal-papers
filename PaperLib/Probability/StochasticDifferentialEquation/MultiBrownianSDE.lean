module

public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.Martingale.Semimartingale.PredictableVanishing
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Analysis.ODE.Gronwall

/-!
# Time-Inhomogeneous and Stopped Multi-Brownian Itô SDEs

This module extends the autonomous globally Lipschitz multi-Brownian SDE theory in
`PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz` to time-inhomogeneous,
stopped, finite-horizon, and path-dependent predictable multivariate Itô stochastic differential
equations driven by filtered pre-Brownian motions $W = (W^{(1)}, \dots, W^{(m)})$ on a raw
filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$:
$$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t, \qquad X_0 = \xi_0.$$

## Main declarations

- Stopping-time closure for $L^2$ Itô processes:
  `ProbabilityTheory.IsMultiItoProcess.stoppedProcess`,
  `ProbabilityTheory.IsVectorMultiItoProcess.stoppedProcess`.
- Global time-inhomogeneous multi-Brownian SDE solutions:
  `ProbabilityTheory.IsTimeInhomogMultiSDESolution` (`_def`, `_iff`), projection API,
  synchronous-coupling stability (`integral_norm_sq_sub_le_exp`,
  `integral_norm_sq_sub_le_exp_frobenius`), and pathwise uniqueness (`indist_of_ae_eq_init`,
  `indist_of_ae_eq_init_frobenius`).
- Stopped and finite-horizon time-inhomogeneous SDE solutions:
  `ProbabilityTheory.IsStoppedTimeInhomogMultiSDESolution` (`_def`, `_iff`), `.mono_le`,
  `.min_stoppingTime`, `indist_stopped_of_ae_eq_init*`, `indist_stopped_of_eqOn*`;
  `ProbabilityTheory.IsTimeInhomogMultiSDESolutionOn` (`_def`, `_iff`), `.ae_continuousOn_Icc`,
  `.ae_eq_of_le`, `.indistOn_Icc*`.
- Predictable path-dependent SDE solutions on `[0, T]`:
  `ProbabilityTheory.IsPredictableVectorSDESolutionOn` (`_def`, `_iff`), `.stoppedProcess`,
  `.ae_continuousOn_Icc`, `.ae_eq_of_le`, `.indist_stopped_of_lip*`.
- Positive and negative witnesses on `MultiWienerSpace (Fin 2)`:
  `ProbabilityTheory.exists_isTimeInhomogMultiSDESolution_contraction_fin_two`,
  `ProbabilityTheory.exists_not_isTimeInhomogMultiSDESolution_of_mismatch`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Private Helpers for Stopping and Time-Horizon Grönwall Uniqueness -/

section Helpers

private lemma ae_continuous_setIntegral_Ioc_multi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ (by
    filter_upwards [((hH.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
      with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
      Function.uncurry_apply_pair] using hω :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (k : ℝ≥0)) nnvolume)] with ω hω
  exact continuous_integral_Ioc_of_forall_integrable fun T ↦
    let ⟨k, hk⟩ := exists_nat_ge T
    (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)

private lemma setIntegral_Ioc_ite_le_withTop (a : ℝ≥0 → ℝ) (t : ℝ≥0) (u : WithTop ℝ≥0) :
    ∫ r in Set.Ioc 0 t, (if (r : WithTop ℝ≥0) ≤ u then a r else 0) ∂nnvolume =
      ∫ r in Set.Ioc 0 (min (t : WithTop ℝ≥0) u).untopA, a r ∂nnvolume := by
  cases u with
  | top =>
    have hmin : (min (t : WithTop ℝ≥0) ⊤).untopA = t := by
      rw [min_eq_left le_top]; rfl
    simp only [le_top, ↓reduceIte, hmin]
  | coe v =>
    have hmin : (min (t : WithTop ℝ≥0) (v : WithTop ℝ≥0)).untopA = min t v := by
      rw [← WithTop.coe_min]; rfl
    have hind : (fun r : ℝ≥0 ↦ if (r : WithTop ℝ≥0) ≤ (v : WithTop ℝ≥0) then a r else 0) =
        (Set.Iic v).indicator a := by
      ext r; by_cases hr : r ≤ v
      · rw [ite_eq_left (WithTop.coe_le_coe.mpr hr), Set.indicator_of_mem (Set.mem_Iic.mpr hr)]
      · rw [ite_eq_right (mt WithTop.coe_le_coe.mp hr),
          Set.indicator_of_notMem (Set.mem_Iic.not.mpr hr)]
    rw [hind, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, hmin]

private lemma stoppedProcess_min_const_eq {Ω E : Type*}
    (X : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) :
    MeasureTheory.stoppedProcess
        (MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))) τ =
      MeasureTheory.stoppedProcess X (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) := by
  ext t ω
  simp only [MeasureTheory.stoppedProcess]
  cases hτ : τ ω with
  | top =>
    rw [min_eq_left le_top, min_eq_right le_top]
    rfl
  | coe u =>
    have h1 : (min (t : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA = min t u := by
      rw [← WithTop.coe_min]; rfl
    have h2 : (min ((min t u : ℝ≥0) : WithTop ℝ≥0) (T : WithTop ℝ≥0)).untopA =
        min (min t u) T := by
      rw [← WithTop.coe_min]; rfl
    have h3 : min (u : WithTop ℝ≥0) (T : WithTop ℝ≥0) = ((min u T : ℝ≥0) : WithTop ℝ≥0) := by
      rw [← WithTop.coe_min]
    have h4 : (min (t : WithTop ℝ≥0) ((min u T : ℝ≥0) : WithTop ℝ≥0)).untopA =
        min t (min u T) := by
      rw [← WithTop.coe_min]; rfl
    rw [h1, h2, h3, h4, min_assoc]

private lemma integrable_inner_euc {Ω n : Type*} [Fintype n] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → EuclideanSpace ℝ n} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  rw [show (fun ω ↦ ⟪f ω, g ω⟫_ℝ) = fun ω ↦ ∑ i : n, (g ω).ofLp i * (f ω).ofLp i by
    ext ω; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_two_euclidean_iff.mp hg) i).integrable_mul ((memLp_two_euclidean_iff.mp hf) i)

private lemma setIntegral_Ioc_nnvolume_eq_interval {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, f s ∂nnvolume = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← show ((↑) : ℝ≥0 → ℝ) ⁻¹'
      Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T by ext s; simp [Set.mem_Ioc],
    show (fun s : ℝ≥0 ↦ f s) = fun s : ℝ≥0 ↦ f (s : ℝ).toNNReal by ext s; simp,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
      (fun r : ℝ ↦ f r.toNNReal) (Set.Ioc 0 (T : ℝ)), map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]

private lemma ae_fst_le_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (T : ℝ≥0) : ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ≤ T := by
  refine (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T)
    (ν := P)).tendsto_ae.eventually (p := fun s : ℝ≥0 ↦ s ≤ T) ?_
  rw [timeMeasure_eq_nnvolume_restrict]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2

private lemma setIntegral_Ioc_sub_nn {f : ℝ≥0 → ℝ} {s₁ s₂ : ℝ≥0} (hs : s₁ ≤ s₂)
    (hf : IntegrableOn f (Set.Ioc 0 s₂) nnvolume) :
    (∫ s in Set.Ioc 0 s₂, f s ∂nnvolume) - (∫ s in Set.Ioc 0 s₁, f s ∂nnvolume) =
      ∫ s in Set.Ioc s₁ s₂, f s ∂nnvolume := by
  have hsplit : ∫ s in Set.Ioc 0 s₂, f s ∂nnvolume =
      (∫ s in Set.Ioc 0 s₁, f s ∂nnvolume) + ∫ s in Set.Ioc s₁ s₂, f s ∂nnvolume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hs,
      setIntegral_union (Set.disjoint_left.mpr fun _ (hx1 : _ ∈ Set.Ioc 0 s₁)
        (hx2 : _ ∈ Set.Ioc s₁ s₂) ↦ not_lt.mpr hx1.2 hx2.1)
        measurableSet_Ioc (hf.mono_set (Set.Ioc_subset_Ioc_right hs))
        (hf.mono_set (Set.Ioc_subset_Ioc_left zero_le))]
  linarith

private lemma le_mul_exp_of_continuousOn_integral_sub_le {D : ℝ → ℝ} {α t : ℝ}
    (ht : 0 ≤ t) (hD_cont : ContinuousOn D (Set.Icc 0 t))
    (hineq : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ t → D u₂ - D u₁ ≤ α * ∫ s in u₁..u₂, D s) :
    D t ≤ Real.exp (α * t) * D 0 := by
  have hint_all : IntegrableOn D (Set.Icc 0 t) volume := hD_cont.integrableOn_Icc
  let Ψ (z : ℝ) : ℝ := α * ∫ s in (0 : ℝ)..z, D s
  have hΨ_deriv (x : ℝ) (hx : x ∈ Set.Ico 0 t) : HasDerivWithinAt Ψ (α * D x) (Set.Ici x) x := by
    have hmem : Set.Icc 0 t ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hx
    simpa only [Ψ] using (intervalIntegral.integral_hasDerivWithinAt_right
      (hint_all.mono_set (Set.uIcc_of_le hx.1 ▸
        Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable
      ((hD_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
        (nhdsWithin_le_of_mem hmem))
      ((hD_cont x (Set.Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem)).const_mul α
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (δ := D 0) (K := α) (ε := 0) hD_cont
    (fun x hx r hr ↦ by
      refine ((by simpa only [slope_def_field, div_eq_inv_mul] using
        (hΨ_deriv x hx).Ioi_of_Ici.limsup_slope_le' (lt_irrefl x) hr :
          ∀ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (Ψ z - Ψ x) < r).and
        (Ioc_mem_nhdsGT hx.2)).frequently.mono fun z ⟨hz_lt, hz_mem⟩ ↦ ?_
      have hsub_int : ∫ s in x..z, D s = (∫ s in (0 : ℝ)..z, D s) - ∫ s in (0 : ℝ)..x, D s := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le hz_mem.1.le]
            exact Set.Icc_subset_Icc hx.1 hz_mem.2)).intervalIntegrable]
      exact (mul_le_mul_of_nonneg_left ((hineq x z hx.1 hz_mem.1.le hz_mem.2).trans_eq
        (by dsimp only [Ψ]; rw [hsub_int]; ring))
        (inv_nonneg.mpr (sub_pos.mpr hz_mem.1).le)).trans_lt hz_lt)
    le_rfl (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, mul_comm] at hgr; exact hgr

private lemma vector_ito_inner_sq_integrand_props_multi
    {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    let g (s : ℝ≥0) : ℝ := 2 * ∫ ω, ⟪X s ω, a s ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖b j s ω‖ ^ 2 ∂P
    (∀ᵐ s ∂(timeMeasure T),
      (∫ ω, (2 * ⟪X s ω, a s ω⟫_ℝ + ∑ j : ι, ‖b j s ω‖ ^ 2) ∂P) = g s) ∧
      IntegrableOn g (Set.Ioc 0 T) nnvolume := by
  intro g
  have ha_mem := ((forall_brownianIntegrable_ofLp_iff.mp
    fun i ↦ (hX i).brownianIntegrable_drift).2 T).ae_memLp_prod_right
  have hb_mem (j : ι) := ((forall_brownianIntegrable_ofLp_iff.mp
    fun i ↦ (hX i).brownianIntegrable_diff j).2 T).ae_memLp_prod_right
  have hcongr : ∀ᵐ s ∂(timeMeasure T),
      (∫ ω, (2 * ⟪X s ω, a s ω⟫_ℝ + ∑ j : ι, ‖b j s ω‖ ^ 2) ∂P) = g s := by
    filter_upwards [ha_mem, ae_all_iff.mpr hb_mem] with s has hbs
    have has' : MemLp (a s) 2 P := has
    have hbs' (j : ι) : MemLp (b j s) 2 P := hbs j
    have hb_int (j : ι) :=
      (memLp_two_iff_integrable_sq_norm (hbs' j).aestronglyMeasurable).mp (hbs' j)
    dsimp only [g]
    rw [integral_add ((integrable_inner_euc (hX.memLp s) has').const_mul 2)
        (integrable_finsetSum Finset.univ fun j _ ↦ hb_int j),
      integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hb_int j]
  refine ⟨hcongr, ?_⟩
  rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    ((hX i).integrable_ibp_integrand hW_cont (hX i) T).integral_prod_left).congr ?_
  filter_upwards [ha_mem, ae_all_iff.mpr hb_mem, hcongr] with s has hbs hcs
  have has' : MemLp (a s) 2 P := has
  have hbs' (j : ι) : MemLp (b j s) 2 P := hbs j
  have hX_i (i : n) : MemLp (fun ω ↦ (X s ω).ofLp i) 2 P :=
    (memLp_two_euclidean_iff.mp (hX.memLp s)) i
  have ha_i (i : n) : MemLp (fun ω ↦ (a s ω).ofLp i) 2 P := (memLp_two_euclidean_iff.mp has') i
  have hb_ji (j : ι) (i : n) : MemLp (fun ω ↦ (b j s ω).ofLp i) 2 P :=
    (memLp_two_euclidean_iff.mp (hbs' j)) i
  rw [← hcs, ← integral_finsetSum Finset.univ
      (f := fun i ω ↦ (X s ω).ofLp i * (a s ω).ofLp i + (X s ω).ofLp i * (a s ω).ofLp i +
        ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp i)
      (fun i _ ↦ (((hX_i i).integrable_mul (ha_i i)).add ((hX_i i).integrable_mul (ha_i i))).add
        (integrable_finsetSum Finset.univ fun j _ ↦ (hb_ji j i).integrable_mul (hb_ji j i)))]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hinner : ⟪X s ω, a s ω⟫_ℝ = ∑ i : n, (X s ω).ofLp i * (a s ω).ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hb_sq : (∑ j : ι, ‖b j s ω‖ ^ 2) =
      ∑ i : n, ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp i := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [Finset.sum_add_distrib]; rw [hinner, hb_sq]; ring

private lemma vector_multiIto_integral_norm_sq_le_exp
    {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n} {Z₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {d_diff : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ a d_diff) {T : ℝ≥0} {α : ℝ}
    (hmon : ∀ s ≤ T, ∀ ω,
      2 * ⟪a s ω, Z s ω⟫_ℝ + ∑ j : ι, ‖d_diff j s ω‖ ^ 2 ≤ α * ‖Z s ω‖ ^ 2)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤ Real.exp (α * (t : ℝ)) * ∫ ω, ‖Z₀ ω‖ ^ 2 ∂P := by
  let D (r : ℝ) : ℝ := ∫ ω, ‖Z r.toNNReal ω‖ ^ 2 ∂P
  let g (s : ℝ≥0) : ℝ := 2 * ∫ ω, ⟪Z s ω, a s ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖d_diff j s ω‖ ^ 2 ∂P
  have hD_cont : ContinuousOn D (Set.Icc 0 (t : ℝ)) :=
    (hZ.continuous_integral_norm_sq hW_cont).continuousOn
  have hineq : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ (t : ℝ) →
      D u₂ - D u₁ ≤ α * ∫ r in u₁..u₂, D r := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂
    let s₁ : ℝ≥0 := u₁.toNNReal; let s₂ : ℝ≥0 := u₂.toNNReal
    have hs₁_coe : (s₁ : ℝ) = u₁ := Real.coe_toNNReal u₁ hu₁
    have hs₂_coe : (s₂ : ℝ) = u₂ := Real.coe_toNNReal u₂ (hu₁.trans hu₁₂)
    have hs₁₂ : s₁ ≤ s₂ := by rw [← NNReal.coe_le_coe, hs₁_coe, hs₂_coe]; exact hu₁₂
    have hs₂T : s₂ ≤ T := by
      rw [← NNReal.coe_le_coe, hs₂_coe]; exact hu₂.trans (NNReal.coe_le_coe.mpr ht)
    have hg_int := (vector_ito_inner_sq_integrand_props_multi hW_cont hZ s₂).2
    have hD_int_s₂ : IntegrableOn (fun s : ℝ≥0 ↦ D (s : ℝ)) (Set.Ioc 0 s₂) nnvolume :=
      (((hZ.continuous_integral_norm_sq hW_cont).comp
        NNReal.continuous_coe).continuousOn (s := Set.Icc 0 s₂)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have ha_mem := ((forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ (hZ i).brownianIntegrable_drift).2 s₂).ae_memLp_prod_right
    have hd_mem (j : ι) := ((forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ (hZ i).brownianIntegrable_diff j).2 s₂).ae_memLp_prod_right
    have hae_le : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc s₁ s₂)), g s ≤ α * D (s : ℝ) := by
      have hsub_m : nnvolume.restrict (Set.Ioc s₁ s₂) ≤ timeMeasure s₂ := by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl
      filter_upwards [Measure.absolutelyContinuous_of_le hsub_m ha_mem,
        Measure.absolutelyContinuous_of_le hsub_m (ae_all_iff.mpr hd_mem),
        ae_restrict_mem measurableSet_Ioc] with s has hds hs_mem
      have has' : MemLp (a s) 2 P := has
      have hds' (j : ι) : MemLp (d_diff j s) 2 P := hds j
      have hxa_int := integrable_inner_euc (hZ.memLp s) has'
      have hd_int (j : ι) :=
        (memLp_two_iff_integrable_sq_norm (hds' j).aestronglyMeasurable).mp (hds' j)
      have hZ_int :=
        (memLp_two_iff_integrable_sq_norm (hZ.memLp s).aestronglyMeasurable).mp (hZ.memLp s)
      dsimp only [g, D]
      rw [Real.toNNReal_coe, ← integral_finsetSum Finset.univ fun j _ ↦ hd_int j,
        ← integral_const_mul, ← integral_add (hxa_int.const_mul 2)
          (integrable_finsetSum Finset.univ fun j _ ↦ hd_int j), ← integral_const_mul]
      exact integral_mono_ae
        ((hxa_int.const_mul 2).add (integrable_finsetSum Finset.univ fun j _ ↦ hd_int j))
        (hZ_int.const_mul α) (.of_forall fun ω ↦ by
          dsimp only; rw [real_inner_comm]; exact hmon s (hs_mem.2.trans hs₂T) ω)
    rw [show D u₂ - D u₁ = ∫ s in Set.Ioc s₁ s₂, g s ∂nnvolume by
        change (∫ ω, ‖Z s₂ ω‖ ^ 2 ∂P) - (∫ ω, ‖Z s₁ ω‖ ^ 2 ∂P) = _
        linarith [hZ.integral_norm_sq_sub_eq hW_cont hW_orth s₁,
          hZ.integral_norm_sq_sub_eq hW_cont hW_orth s₂, setIntegral_Ioc_sub_nn hs₁₂ hg_int],
      ← show ∫ s in Set.Ioc s₁ s₂, D (s : ℝ) ∂nnvolume = ∫ r in u₁..u₂, D r by
        have hD_idem (r : ℝ) : D (r.toNNReal : ℝ) = D r := by simp only [D, Real.toNNReal_coe]
        linarith [setIntegral_Ioc_sub_nn hs₁₂ hD_int_s₂,
          (setIntegral_Ioc_nnvolume_eq_interval (f := fun s : ℝ≥0 ↦ D (s : ℝ)) s₁).trans
            (by simp_rw [hD_idem]; rw [hs₁_coe]),
          (setIntegral_Ioc_nnvolume_eq_interval (f := fun s : ℝ≥0 ↦ D (s : ℝ)) s₂).trans
            (by simp_rw [hD_idem]; rw [hs₂_coe]),
          intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hD_cont.mono (by
              rw [Set.uIcc_of_le hu₁]
              exact Set.Icc_subset_Icc_right (hu₁₂.trans hu₂))).intervalIntegrable
            (hD_cont.mono (by
              rw [Set.uIcc_of_le hu₁₂]; exact Set.Icc_subset_Icc hu₁ hu₂)).intervalIntegrable],
      ← integral_const_mul]
    exact setIntegral_mono_ae_restrict (hg_int.mono_set (Set.Ioc_subset_Ioc_left zero_le))
      ((hD_int_s₂.mono_set (Set.Ioc_subset_Ioc_left zero_le)).const_mul α) hae_le
  have hgr := le_mul_exp_of_continuousOn_integral_sub_le t.coe_nonneg hD_cont hineq
  have hD0 : D 0 = ∫ ω, ‖Z₀ ω‖ ^ 2 ∂P := by
    dsimp only [D]; rw [Real.toNNReal_zero]
    exact integral_congr_ae ((hZ.zero_ae_eq hW_cont).mono fun ω hω ↦ by simp only [hω])
  simpa only [D, Real.toNNReal_coe] using
    hgr.trans_eq (congrArg (Real.exp (α * (t : ℝ)) * ·)
      (by simpa only [D, Real.toNNReal_zero] using hD0))

private lemma vector_multiIto_ae_zero_on_Icc
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Z₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {d_diff : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ a d_diff)
    (hZ₀ : Z₀ =ᵐ[P] 0) {T : ℝ≥0} {L_b L_σ : ℝ}
    (ha_ae : ∀ᵐ p ∂((timeMeasure T).prod P), ‖a p.1 p.2‖ ≤ L_b * ‖Z p.1 p.2‖)
    (hd_ae : ∀ᵐ p ∂((timeMeasure T).prod P),
      ∑ k : Fin m, ‖d_diff k p.1 p.2‖ ^ 2 ≤ L_σ ^ 2 * ‖Z p.1 p.2‖ ^ 2) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = 0 := by
  let φ (r : ℝ) : ℝ := ∫ ω, ‖Z r.toNNReal ω‖ ^ 2 ∂P
  let K : ℝ := 3 * (T : ℝ) * L_b ^ 2 + 3 * (m : ℝ) * L_σ ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hZ0_int : ∫ ω, ‖Z₀ ω‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (hZ₀.mono fun ω hω ↦ show ‖Z₀ ω‖ ^ 2 = (0 : ℝ) by
      rw [hω, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]), integral_zero]
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (c := 0)
    (hZ.continuous_integral_norm_sq hW_cont).continuousOn hK_nn (fun r hr ↦ by
      let s : ℝ≥0 := r.toNNReal; have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
      have hsT : s ≤ T := by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2
      let μ := (timeMeasure s).prod P
      have hμ_le : μ ≤ (timeMeasure T).prod P := by
        refine Measure.prod_mono ?_ le_rfl
        rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl
      have ha_s := Measure.absolutelyContinuous_of_le hμ_le ha_ae
      have hd_s := Measure.absolutelyContinuous_of_le hμ_le hd_ae
      have hZ_lp := hZ.memLp_timeMeasure hW_cont s
      have hZ_tm := (memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp
      have ha_int (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ ((a p.1 p.2).ofLp i) ^ 2) μ :=
        ((hZ i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq
      have hd_int (j : Fin m) (i : Fin d) :
          Integrable (fun p : ℝ≥0 × Ω ↦ ((d_diff j p.1 p.2).ofLp i) ^ 2) μ :=
        (((hZ i).brownianIntegrable_diff j).memLp_timeMeasure s).integrable_sq
      have hnorm_vec (v : EuclideanSpace ℝ (Fin d)) : ∑ i : Fin d, (v.ofLp i) ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have ha_le : (∑ i : Fin d, ∫ p, ((a p.1 p.2).ofLp i) ^ 2 ∂μ) ≤
          L_b ^ 2 * ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂μ := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ ha_int i, ← integral_const_mul]
        exact integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ ha_int i)
          (hZ_tm.const_mul (L_b ^ 2)) (by
            filter_upwards [ha_s] with p hp
            rw [hnorm_vec]
            exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (mul_pow _ _ _))
      have hinner_sum (j : Fin m) :
          (∑ i : Fin d, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2 ∂μ) =
            ∫ p, ∑ i : Fin d, ((d_diff j p.1 p.2).ofLp i) ^ 2 ∂μ :=
        (integral_finsetSum Finset.univ fun i _ ↦ hd_int j i).symm
      have hd_le : (∑ i : Fin d, ∑ j : Fin m, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2 ∂μ) ≤
          L_σ ^ 2 * ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂μ := by
        rw [Finset.sum_comm]; simp_rw [hinner_sum]
        rw [← integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ
            fun i _ ↦ hd_int j i, ← integral_const_mul]
        exact integral_mono_ae (integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum
            Finset.univ fun i _ ↦ hd_int j i)
          (hZ_tm.const_mul (L_σ ^ 2)) (by
            filter_upwards [hd_s] with p hp; simp_rw [hnorm_vec]; exact hp)
      have hsum_combine : ∑ i : Fin d, ∫ ω, ((Z s ω).ofLp i) ^ 2 ∂P ≤
          3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) +
            (3 * (s : ℝ) * L_b ^ 2 + 3 * (m : ℝ) * L_σ ^ 2) * ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂μ := by
        have h1 : ∑ i : Fin d, ∫ ω, ((Z s ω).ofLp i) ^ 2 ∂P ≤
            3 * (∑ i : Fin d, ∫ ω, ((Z₀ ω).ofLp i) ^ 2 ∂P) +
              3 * (s : ℝ) * (∑ i : Fin d, ∫ p, ((a p.1 p.2).ofLp i) ^ 2 ∂μ) +
              3 * (m : ℝ) * (∑ i : Fin d, ∑ j : Fin m,
                ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2 ∂μ) := by
          refine (Finset.sum_le_sum fun i _ ↦ by
            simpa only [Fintype.card_fin] using (hZ i).integral_sq_le_of_le hW_cont le_rfl).trans_eq
            ?_
          dsimp only [μ]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [← integral_norm_sq_euclidean_eq hZ.memLp_init] at h1
        linarith [mul_le_mul_of_nonneg_left ha_le (by positivity : (0 : ℝ) ≤ 3 * (s : ℝ)),
          mul_le_mul_of_nonneg_left hd_le (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ))]
      rw [← integral_norm_sq_euclidean_eq (hZ.memLp s), hZ0_int, mul_zero, zero_add] at hsum_combine
      have hZ_fub : ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂μ = ∫ u in (0 : ℝ)..r, φ u := by
        rw [integral_prod (fun p : ℝ≥0 × Ω ↦ ‖Z p.1 p.2‖ ^ 2) hZ_tm,
          timeMeasure_eq_nnvolume_restrict, setIntegral_Ioc_nnvolume_eq_interval
            (f := fun x : ℝ≥0 ↦ ∫ y, ‖Z x y‖ ^ 2 ∂P) s, hs_coe]
      have hZ_nn : 0 ≤ ∫ u in (0 : ℝ)..r, φ u := hZ_fub ▸ integral_nonneg fun _ ↦ sq_nonneg _
      have hs_le : (s : ℝ) ≤ (T : ℝ) := hs_coe.symm ▸ hr.2
      rw [hZ_fub] at hsum_combine
      calc ∫ ω, ‖Z s ω‖ ^ 2 ∂P
          ≤ (3 * (s : ℝ) * L_b ^ 2 + 3 * (m : ℝ) * L_σ ^ 2) *
              ∫ u in (0 : ℝ)..r, φ u := hsum_combine
        _ ≤ 0 + K * ∫ u in (0 : ℝ)..r, φ u := by
            rw [zero_add]; dsimp only [K]; gcongr)
  have hzero_eval (t : ℝ≥0) (ht : t ≤ T) : Z t =ᵐ[P] 0 := by
    have hgt := hgr (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    change ∫ ω, ‖Z (t : ℝ).toNNReal ω‖ ^ 2 ∂P ≤ 0 * _ at hgt
    rw [Real.toNNReal_coe, zero_mul] at hgt
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm (hZ.memLp t).aestronglyMeasurable).mp (hZ.memLp t))).mp
      (le_antisymm hgt (integral_nonneg fun _ ↦ sq_nonneg _))] with ω hω
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  filter_upwards [hZ.ae_continuous, (ae_ball_iff hDc).2 fun d _ ↦ hzero_eval d.1 d.2.2]
    with ω hωc hωd t ht
  have heq : Set.EqOn (fun s : Set.Icc (0 : ℝ≥0) T ↦ Z s.1 ω) (fun _ ↦ 0) D :=
    fun d hd ↦ hωd d hd
  exact funext_iff.mp (Continuous.ext_on hDd (hωc.comp continuous_subtype_val) continuous_const heq)
    ⟨t, ⟨zero_le, ht⟩⟩

end Helpers

/-! ### 2. Stopping-Time Closure for $L^2$ Multi-Brownian Itô Processes -/

section StoppedItoProcess

variable {Ω n ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

/-- Stopping a scalar $L^2$ multi-Brownian Itô process `X` at any `ℱ`-stopping time `τ` yields
a scalar $L^2$ multi-Brownian Itô process with drift and dispersion cut off after `τ`. -/
theorem IsMultiItoProcess.stoppedProcess
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsMultiItoProcess ℱ W P hW (MeasureTheory.stoppedProcess X τ) X₀
      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then a s ω else 0)
      (fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then b k s ω else 0) := by
  have hpred_stop :=
    PaperLib.ProbabilityTheory.isStronglyPredictable_stoppedProcess hX.isStronglyPredictable_X hτ
  have ha_bi := hX.brownianIntegrable_drift.ite_le hτ
  have hb_bi (k : ι) := (hX.brownianIntegrable_diff k).ite_le hτ
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦
    X₀ ω + (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) + ∑ k : ι, (hW k).itoIntegral (b k) t ω
  have hR_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω) := by
    filter_upwards [ae_continuous_setIntegral_Ioc_multi hX.brownianIntegrable_drift,
      ae_all_iff.mpr fun k : ι ↦ (hW k).ae_continuous_itoIntegral (hW_cont k)
        (hX.brownianIntegrable_diff k)] with ω hA hI
    exact (continuous_const.add hA).add (continuous_finsetSum Finset.univ fun k _ ↦ hI k)
  have hXR : X ≡ᵐ[P] R := (indist_iff_forall_ae_eq hX.ae_continuous_X hR_cont).mpr hX.ae_eq
  rw [isMultiItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init, hX.memLp_init, hpred_stop,
    hX.ae_continuous_X.mono fun _ hω ↦ continuous_stoppedProcess hω τ, fun t ↦ ?_,
    ha_bi, hb_bi, fun t ↦ ?_⟩
  · refine (hX.memLp_sSup_abs_Icc hW_cont t).mono
      ((hpred_stop.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (hX.ae_continuous_X.mono fun ω hω ↦ ?_)
    have hbdd : BddAbove ((fun s ↦ |X s ω|) '' Set.Icc 0 t) :=
      (isCompact_Icc.image hω.abs).bddAbove
    have hs_mem : (min (t : WithTop ℝ≥0) (τ ω)).untopA ∈ Set.Icc 0 t := by
      refine ⟨zero_le, ?_⟩
      cases hτw : τ ω with
      | top => rw [min_eq_left le_top]; exact le_rfl
      | coe u =>
        have hm : (min (t : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA = min t u := by
          rw [← WithTop.coe_min]; rfl
        rw [hm]; exact min_le_left t u
    have hle := le_csSup hbdd ⟨(min (t : WithTop ℝ≥0) (τ ω)).untopA, hs_mem, rfl⟩
    have hsup_nn : 0 ≤ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 t) := (abs_nonneg _).trans hle
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg hsup_nn]
  · filter_upwards [hXR, ae_all_iff.mpr fun k : ι ↦
      ((hW k).stoppedProcess_itoIntegral_indist (hW_cont k)
        (hX.brownianIntegrable_diff k) hτ).ae_eq_eval t] with ω hωR hωI
    let s₀ : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
    have hX_st : MeasureTheory.stoppedProcess X τ t ω = X s₀ ω := rfl
    have hI_sum : ∑ k : ι, (hW k).itoIntegral (b k) s₀ ω =
        ∑ k : ι, (hW k).itoIntegral
          (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then b k s ω' else 0) t ω :=
      Finset.sum_congr rfl fun k _ ↦ hωI k
    dsimp only [R] at hωR
    rw [hX_st, hωR s₀, setIntegral_Ioc_ite_le_withTop (fun s ↦ a s ω) t (τ ω), hI_sum]

/-- Stopping a vector $L^2$ multi-Brownian Itô process `X` at any `ℱ`-stopping time `τ` yields
a vector $L^2$ multi-Brownian Itô process with drift and dispersion cut off after `τ`. -/
theorem IsVectorMultiItoProcess.stoppedProcess
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsVectorMultiItoProcess ℱ W P hW (MeasureTheory.stoppedProcess X τ) X₀
      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then a s ω else 0)
      (fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then b k s ω else 0) := by
  intro i
  have h1 : (fun (s : ℝ≥0) ω ↦ (if (s : WithTop ℝ≥0) ≤ τ ω then a s ω else 0).ofLp i) =
      fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then (a s ω).ofLp i else 0 := by
    ext s ω; split_ifs <;> rfl
  have h2 : (fun k (s : ℝ≥0) ω ↦ (if (s : WithTop ℝ≥0) ≤ τ ω then b k s ω else 0).ofLp i) =
      fun k (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then (b k s ω).ofLp i else 0 := by
    ext k s ω; split_ifs <;> rfl
  rw [h1, h2]
  exact (hX i).stoppedProcess hW_cont hτ

end StoppedItoProcess

/-! ### 3. Global Time-Inhomogeneous Multi-Brownian Itô SDEs -/

section TimeInhomogSDE

variable {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}

/-- `IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀` states that
`X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)` is a global strong $L^2$ solution of
$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t$, $X_0 = X_0$. -/
def IsTimeInhomogMultiSDESolution
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW X X₀
    (fun s ω ↦ b s (X s ω)) (fun k s ω ↦ matrixColVec (σ s (X s ω)) k)

/-- Definitional unfolding of `ProbabilityTheory.IsTimeInhomogMultiSDESolution`. -/
theorem isTimeInhomogMultiSDESolution_def
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀ =
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦ b s (X s ω)) (fun k s ω ↦ matrixColVec (σ s (X s ω)) k) := rfl

/-- Characterization of `ProbabilityTheory.IsTimeInhomogMultiSDESolution`. -/
@[simp, grind =] theorem isTimeInhomogMultiSDESolution_iff :
    IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀ ↔
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦ b s (X s ω)) (fun k s ω ↦ matrixColVec (σ s (X s ω)) k) := Iff.rfl

section Projections

variable (hX : IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀)
include hX

/-- Extract the underlying `IsVectorMultiItoProcess` from `IsTimeInhomogMultiSDESolution`. -/
theorem IsTimeInhomogMultiSDESolution.isVectorMultiItoProcess :
    IsVectorMultiItoProcess ℱ W P hW X X₀
      (fun s ω ↦ b s (X s ω)) (fun k s ω ↦ matrixColVec (σ s (X s ω)) k) := hX

/-- Initial condition `X₀` of a time-inhomogeneous SDE solution is `ℱ 0`-strongly measurable. -/
theorem IsTimeInhomogMultiSDESolution.stronglyMeasurable_init : StronglyMeasurable[ℱ 0] X₀ :=
  hX.isVectorMultiItoProcess.stronglyMeasurable_init

/-- Initial condition `X₀` of a time-inhomogeneous SDE solution belongs to `L²(P)`. -/
theorem IsTimeInhomogMultiSDESolution.memLp_init : MemLp X₀ 2 P :=
  hX.isVectorMultiItoProcess.memLp_init

/-- Solution process `X` of a time-inhomogeneous SDE is strongly predictable. -/
theorem IsTimeInhomogMultiSDESolution.isStronglyPredictable : IsStronglyPredictable ℱ X :=
  hX.isVectorMultiItoProcess.isStronglyPredictable

/-- Almost every sample path `t ↦ X t ω` is continuous. -/
theorem IsTimeInhomogMultiSDESolution.ae_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.isVectorMultiItoProcess.ae_continuous

/-- At every time `t : ℝ≥0`, `X t` belongs to `L²(P; EuclideanSpace ℝ (Fin d))`. -/
theorem IsTimeInhomogMultiSDESolution.memLp (t : ℝ≥0) : MemLp (X t) 2 P :=
  hX.isVectorMultiItoProcess.memLp t

/-- At `t = 0`, `X 0 =ᵐ[P] X₀`. -/
theorem IsTimeInhomogMultiSDESolution.zero_ae_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) : X 0 =ᵐ[P] X₀ :=
  hX.isVectorMultiItoProcess.zero_ae_eq hW_cont

/-- Every coordinate of the drift `s, ω ↦ b s (X s ω)` is `BrownianIntegrable ℱ P`. -/
theorem IsTimeInhomogMultiSDESolution.brownianIntegrable_drift (i : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦ (b s (X s ω)).ofLp i) := (hX i).brownianIntegrable_drift

/-- Every entry `(i, k)` of dispersion `s, ω ↦ σ s (X s ω)` is `BrownianIntegrable ℱ P`. -/
theorem IsTimeInhomogMultiSDESolution.brownianIntegrable_diff (k : Fin m) (i : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦ (σ s (X s ω)) i k) := (hX i).brownianIntegrable_diff k

/-- Running supremum `ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)` belongs to `L²(P)`. -/
theorem IsTimeInhomogMultiSDESolution.memLp_sSup_norm_Icc [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)) 2 P :=
  hX.isVectorMultiItoProcess.memLp_sSup_norm_Icc hW_cont T

/-- On `[0, T]`, `Function.uncurry X` belongs to `L²((timeMeasure T).prod P)`. -/
theorem IsTimeInhomogMultiSDESolution.memLp_timeMeasure [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) :=
  hX.isVectorMultiItoProcess.memLp_timeMeasure hW_cont T

end Projections

section StabilityAndUniqueness

variable [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}

/-- **Synchronous-coupling exponential $L^2$ Grönwall stability** for time-inhomogeneous SDEs:
under time-uniform Lipschitz bounds on `[0, T]` with pairwise cross-orthogonal continuous filtered
Brownian drivers `W`,
$\mathbb{E}[\|X_t - Y_t\|^2] \le e^{(2 L_b + L_\sigma^2) t}\,\mathbb{E}[\|X_0 - Y_0\|^2]$
for all $t \le T$. -/
theorem IsTimeInhomogMultiSDESolution.integral_norm_sq_sub_le_exp
    (hX : IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY : IsTimeInhomogMultiSDESolution ℱ W P hW b σ Y Y₀)
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb_lip : ∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ s ≤ T, ∀ x y,
      ∑ k : Fin m, ‖matrixColVec (σ s x) k - matrixColVec (σ s y) k‖ ^ 2 ≤ L_σ ^ 2 * ‖x - y‖ ^ 2)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤
      Real.exp ((2 * L_b + L_σ ^ 2) * (t : ℝ)) * ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P := by
  have hZ := hX.isVectorMultiItoProcess.sub hW_cont hY.isVectorMultiItoProcess
  refine vector_multiIto_integral_norm_sq_le_exp hW_cont hW_orth hZ (T := T)
    (α := 2 * L_b + L_σ ^ 2) (fun s hs ω ↦ ?_) ht
  have hcs : ⟪b s (X s ω) - b s (Y s ω), X s ω - Y s ω⟫_ℝ ≤ L_b * ‖X s ω - Y s ω‖ ^ 2 :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hb_lip s hs _ _) (norm_nonneg _)).trans_eq (by ring))
  have hs_sig := hσ_lip s hs (X s ω) (Y s ω)
  dsimp only [Pi.sub_apply]
  linarith

/-- **Global pathwise uniqueness up to indistinguishability** for time-inhomogeneous
locally-in-time Lipschitz SDEs (without requiring cross-orthogonality of `W`): if `X₀ =ᵐ[P] Y₀`,
then `X ≡ᵐ[P] Y`. -/
theorem IsTimeInhomogMultiSDESolution.indist_of_ae_eq_init
    (hX : IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hlip : ∀ T : ℝ≥0, ∃ L_b L_σ : ℝ,
      (∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L_b * ‖x - y‖) ∧
      (∀ s ≤ T, ∀ x y,
        ∑ k : Fin m, ‖matrixColVec (σ s x) k - matrixColVec (σ s y) k‖ ^ 2 ≤
          L_σ ^ 2 * ‖x - y‖ ^ 2))
    (hX₀ : X₀ =ᵐ[P] Y₀) (hY : IsTimeInhomogMultiSDESolution ℱ W P hW b σ Y Y₀) :
    X ≡ᵐ[P] Y := by
  refine (indist_iff_forall_ae_eq hX.ae_continuous hY.ae_continuous).mpr fun T ↦ ?_
  obtain ⟨L_b, L_σ, hb_lip, hσ_lip⟩ := hlip T
  have hZ := hX.isVectorMultiItoProcess.sub hW_cont hY.isVectorMultiItoProcess
  have hts := ae_fst_le_timeMeasure (P := P) T
  have hae := vector_multiIto_ae_zero_on_Icc hW_cont hZ
    (hX₀.mono fun ω hω ↦ show (X₀ - Y₀) ω = 0 by simp [hω])
    (hts.mono fun p hp ↦ (hb_lip p.1 hp _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 L_b) (norm_nonneg _)))
    (hts.mono fun p hp ↦ hσ_lip p.1 hp _ _)
  exact hae.mono fun ω hω ↦ sub_eq_zero.mp (hω T le_rfl)

end StabilityAndUniqueness

end TimeInhomogSDE

/-! ### 4. Stopped, Finite-Horizon, and Predictable Path-Dependent SDEs -/

section StoppedAndHorizonSDE

variable {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
  {τ : Ω → WithTop ℝ≥0}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}

/-- `IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ X X₀` states that the stopped process
`stoppedProcess X τ` is an $L^2$ vector multi-Brownian Itô process solving
$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t$ up to the stopping time `τ`. -/
def IsStoppedTimeInhomogMultiSDESolution
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (τ : Ω → WithTop ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW (MeasureTheory.stoppedProcess X τ) X₀
    (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then b s (X s ω) else 0)
    (fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then matrixColVec (σ s (X s ω)) k else 0)

/-- Definitional unfolding of `ProbabilityTheory.IsStoppedTimeInhomogMultiSDESolution`. -/
theorem isStoppedTimeInhomogMultiSDESolution_def
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (τ : Ω → WithTop ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ X X₀ =
      IsVectorMultiItoProcess ℱ W P hW (MeasureTheory.stoppedProcess X τ) X₀
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then b s (X s ω) else 0)
        (fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then matrixColVec (σ s (X s ω)) k else 0) := rfl

/-- Characterization of `ProbabilityTheory.IsStoppedTimeInhomogMultiSDESolution`. -/
@[simp, grind =] theorem isStoppedTimeInhomogMultiSDESolution_iff :
    IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ X X₀ ↔
      IsVectorMultiItoProcess ℱ W P hW (MeasureTheory.stoppedProcess X τ) X₀
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then b s (X s ω) else 0)
        (fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then matrixColVec (σ s (X s ω)) k else 0) :=
  Iff.rfl

/-- Any global `IsTimeInhomogMultiSDESolution` restricts to an
`IsStoppedTimeInhomogMultiSDESolution` for any `ℱ`-stopping time `τ`. -/
theorem IsTimeInhomogMultiSDESolution.isStoppedTimeInhomogMultiSDESolution
    [IsProbabilityMeasure P] (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ X X₀ :=
  hX.isVectorMultiItoProcess.stoppedProcess hW_cont hτ

/-- Stopping an `IsStoppedTimeInhomogMultiSDESolution` at a further `ℱ`-stopping time `τ'`
yields a stopped solution at `fun ω ↦ min (τ ω) (τ' ω)`. -/
theorem IsStoppedTimeInhomogMultiSDESolution.min_stoppingTime [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ X X₀)
    {τ' : Ω → WithTop ℝ≥0} (hτ' : IsStoppingTime ℱ τ') :
    IsStoppedTimeInhomogMultiSDESolution ℱ W P hW (fun ω ↦ min (τ ω) (τ' ω)) b σ X X₀ := by
  have hstop := hX.stoppedProcess hW_cont hτ'
  have hproc : MeasureTheory.stoppedProcess (MeasureTheory.stoppedProcess X τ) τ' =
      MeasureTheory.stoppedProcess X (fun ω ↦ min (τ ω) (τ' ω)) := by
    funext t ω; simp only [MeasureTheory.stoppedProcess]
    cases h1 : τ ω with
    | top =>
      cases h2 : τ' ω with
      | top => rw [min_eq_left le_top, min_eq_left le_top]; rfl
      | coe v => rw [min_eq_left le_top, min_eq_right le_top]; rfl
    | coe u =>
      cases h2 : τ' ω with
      | top => rw [min_eq_left le_top, min_eq_left le_top]; rfl
      | coe v =>
        have ha (p q : ℝ≥0) : (min (p : WithTop ℝ≥0) (q : WithTop ℝ≥0)).untopA = min p q := by
          rw [← WithTop.coe_min]; rfl
        rw [ha, ha, ← WithTop.coe_min, ha, min_comm u v, min_assoc]
  have hdr : (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ' ω then
        (if (s : WithTop ℝ≥0) ≤ τ ω then b s (X s ω) else 0) else 0) =
      fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ min (τ ω) (τ' ω) then b s (X s ω) else 0 := by
    funext s ω
    by_cases h1 : (s : WithTop ℝ≥0) ≤ τ' ω
    · by_cases h2 : (s : WithTop ℝ≥0) ≤ τ ω
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (le_min h2 h1)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right
          (fun h ↦ h2 (le_trans h (min_le_left _ _)))]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (le_trans h (min_le_right _ _)))]
  have hdf : (fun k (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ' ω then
        (if (s : WithTop ℝ≥0) ≤ τ ω then matrixColVec (σ s (X s ω)) k else 0) else 0) =
      fun k (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ min (τ ω) (τ' ω) then
        matrixColVec (σ s (X s ω)) k else 0 := by
    funext k s ω
    by_cases h1 : (s : WithTop ℝ≥0) ≤ τ' ω
    · by_cases h2 : (s : WithTop ℝ≥0) ≤ τ ω
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (le_min h2 h1)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right
          (fun h ↦ h2 (le_trans h (min_le_left _ _)))]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (le_trans h (min_le_right _ _)))]
  simpa only [isStoppedTimeInhomogMultiSDESolution_iff, hproc, hdr, hdf] using hstop

/-- Restricting an `IsStoppedTimeInhomogMultiSDESolution` from `τ` to a smaller `ℱ`-stopping time
`τ' ≤ τ` preserves `IsStoppedTimeInhomogMultiSDESolution`. -/
theorem IsStoppedTimeInhomogMultiSDESolution.mono_le [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ X X₀)
    {τ' : Ω → WithTop ℝ≥0} (hτ' : IsStoppingTime ℱ τ') (hle : ∀ ω, τ' ω ≤ τ ω) :
    IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ' b σ X X₀ := by
  simpa only [show (fun ω ↦ min (τ ω) (τ' ω)) = τ' from
    funext fun ω ↦ min_eq_right (hle ω)] using hX.min_stoppingTime hW_cont hτ'

section StoppedUniqueness

variable [IsProbabilityMeasure P]
  {b₂ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ₂ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
  {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}

/-- **Stopped pathwise uniqueness** for `IsStoppedTimeInhomogMultiSDESolution` when both stopped
processes satisfy the same locally-in-time Lipschitz SDE up to `τ` with `X₀ =ᵐ[P] Y₀`. -/
theorem IsStoppedTimeInhomogMultiSDESolution.indist_stopped_of_ae_eq_init
    (hX : IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hlip : ∀ T : ℝ≥0, ∃ L_b L_σ : ℝ,
      (∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L_b * ‖x - y‖) ∧
      (∀ s ≤ T, ∀ x y,
        ∑ k : Fin m, ‖matrixColVec (σ s x) k - matrixColVec (σ s y) k‖ ^ 2 ≤
          L_σ ^ 2 * ‖x - y‖ ^ 2))
    (hX₀ : X₀ =ᵐ[P] Y₀) (hY : IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ Y Y₀) :
    MeasureTheory.stoppedProcess X τ ≡ᵐ[P] MeasureTheory.stoppedProcess Y τ := by
  refine (indist_iff_forall_ae_eq hX.ae_continuous hY.ae_continuous).mpr fun T ↦ ?_
  obtain ⟨L_b, L_σ, hb_lip, hσ_lip⟩ := hlip T
  have hZ := hX.sub hW_cont hY
  have hts := ae_fst_le_timeMeasure (P := P) T
  have hae := vector_multiIto_ae_zero_on_Icc hW_cont hZ
    (hX₀.mono fun ω hω ↦ show (X₀ - Y₀) ω = 0 by simp [hω])
    (hts.mono fun p hp ↦ by
      dsimp only [Pi.sub_apply]
      by_cases hτp : (p.1 : WithTop ℝ≥0) ≤ τ p.2
      · rw [ite_eq_left hτp, ite_eq_left hτp,
          show X p.1 p.2 = MeasureTheory.stoppedProcess X τ p.1 p.2 from
            (stoppedProcess_eq_of_le hτp).symm,
          show Y p.1 p.2 = MeasureTheory.stoppedProcess Y τ p.1 p.2 from
            (stoppedProcess_eq_of_le hτp).symm]
        exact (hb_lip p.1 hp _ _).trans
          (mul_le_mul_of_nonneg_right (le_max_right 0 L_b) (norm_nonneg _))
      · rw [ite_eq_right hτp, ite_eq_right hτp, sub_self, norm_zero]
        exact mul_nonneg (le_max_left 0 L_b) (norm_nonneg _))
    (hts.mono fun p hp ↦ by
      dsimp only [Pi.sub_apply]
      by_cases hτp : (p.1 : WithTop ℝ≥0) ≤ τ p.2
      · simp_rw [ite_eq_left hτp]
        rw [show X p.1 p.2 = MeasureTheory.stoppedProcess X τ p.1 p.2 from
            (stoppedProcess_eq_of_le hτp).symm,
          show Y p.1 p.2 = MeasureTheory.stoppedProcess Y τ p.1 p.2 from
            (stoppedProcess_eq_of_le hτp).symm]
        exact hσ_lip p.1 hp _ _
      · simp_rw [ite_eq_right hτp, sub_self, norm_zero, zero_pow two_ne_zero, sum_const_zero]
        positivity)
  exact hae.mono fun ω hω ↦ sub_eq_zero.mp (hω T le_rfl)

/-- **Local stopped agreement**: if `X` solves `(b, σ)` and `Y` solves `(b₂, σ₂)` up to `τ`,
`(b₂, σ₂)` are locally-in-time Lipschitz, `b s = b₂ s` and `σ s = σ₂ s` on `U`, and
`X s ω ∈ U` for all `(s : WithTop ℝ≥0) ≤ τ ω` almost surely, then `X₀ =ᵐ[P] Y₀` implies
`stoppedProcess X τ ≡ᵐ[P] stoppedProcess Y τ`. -/
theorem IsStoppedTimeInhomogMultiSDESolution.indist_stopped_of_eqOn
    (hX : IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hlip₂ : ∀ T : ℝ≥0, ∃ L_b L_σ : ℝ,
      (∀ s ≤ T, ∀ x y, ‖b₂ s x - b₂ s y‖ ≤ L_b * ‖x - y‖) ∧
      (∀ s ≤ T, ∀ x y,
        ∑ k : Fin m, ‖matrixColVec (σ₂ s x) k - matrixColVec (σ₂ s y) k‖ ^ 2 ≤
          L_σ ^ 2 * ‖x - y‖ ^ 2))
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (heq_b : ∀ s, Set.EqOn (b s) (b₂ s) U) (heq_σ : ∀ s, Set.EqOn (σ s) (σ₂ s) U)
    (hX_in : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ U)
    (hX₀ : X₀ =ᵐ[P] Y₀) (hY : IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b₂ σ₂ Y Y₀) :
    MeasureTheory.stoppedProcess X τ ≡ᵐ[P] MeasureTheory.stoppedProcess Y τ := by
  refine (indist_iff_forall_ae_eq hX.ae_continuous hY.ae_continuous).mpr fun T ↦ ?_
  obtain ⟨L_b, L_σ, hb_lip, hσ_lip⟩ := hlip₂ T
  have hZ := hX.sub hW_cont hY
  have hts : ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ≤ T ∧
      (∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ p.2 → X s p.2 ∈ U) := by
    have h1 : ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ≤ T := by
      refine (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T)
        (ν := P)).tendsto_ae.eventually (p := fun s : ℝ≥0 ↦ s ≤ T) ?_
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
    have h2 : ∀ᵐ p ∂((timeMeasure T).prod P),
        ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ p.2 → X s p.2 ∈ U :=
      (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T)
        (ν := P)).tendsto_ae.eventually hX_in
    exact h1.and h2
  have hae := vector_multiIto_ae_zero_on_Icc hW_cont hZ
    (hX₀.mono fun ω hω ↦ show (X₀ - Y₀) ω = 0 by simp [hω])
    (hts.mono fun p ⟨hp, hUp⟩ ↦ by
      dsimp only [Pi.sub_apply]
      by_cases hτp : (p.1 : WithTop ℝ≥0) ≤ τ p.2
      · rw [ite_eq_left hτp, ite_eq_left hτp, heq_b p.1 (hUp p.1 hτp),
          show X p.1 p.2 = MeasureTheory.stoppedProcess X τ p.1 p.2 from
            (stoppedProcess_eq_of_le hτp).symm,
          show Y p.1 p.2 = MeasureTheory.stoppedProcess Y τ p.1 p.2 from
            (stoppedProcess_eq_of_le hτp).symm]
        exact (hb_lip p.1 hp _ _).trans
          (mul_le_mul_of_nonneg_right (le_max_right 0 L_b) (norm_nonneg _))
      · rw [ite_eq_right hτp, ite_eq_right hτp, sub_self, norm_zero]
        exact mul_nonneg (le_max_left 0 L_b) (norm_nonneg _))
    (hts.mono fun p ⟨hp, hUp⟩ ↦ by
      dsimp only [Pi.sub_apply]
      by_cases hτp : (p.1 : WithTop ℝ≥0) ≤ τ p.2
      · simp_rw [ite_eq_left hτp]
        rw [heq_σ p.1 (hUp p.1 hτp),
          show X p.1 p.2 = MeasureTheory.stoppedProcess X τ p.1 p.2 from
            (stoppedProcess_eq_of_le hτp).symm,
          show Y p.1 p.2 = MeasureTheory.stoppedProcess Y τ p.1 p.2 from
            (stoppedProcess_eq_of_le hτp).symm]
        exact hσ_lip p.1 hp _ _
      · simp_rw [ite_eq_right hτp, sub_self, norm_zero, zero_pow two_ne_zero, sum_const_zero]
        positivity)
  exact hae.mono fun ω hω ↦ sub_eq_zero.mp (hω T le_rfl)

end StoppedUniqueness

/-- `IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ X X₀` states that `X` solves the
time-inhomogeneous multi-Brownian Itô SDE $(b, \sigma)$ on the finite horizon `[0, T]`, defined as
`IsStoppedTimeInhomogMultiSDESolution` at deterministic time `T`. -/
def IsTimeInhomogMultiSDESolutionOn
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsStoppedTimeInhomogMultiSDESolution ℱ W P hW (fun _ ↦ (T : WithTop ℝ≥0)) b σ X X₀

/-- Definitional unfolding of `ProbabilityTheory.IsTimeInhomogMultiSDESolutionOn`. -/
theorem isTimeInhomogMultiSDESolutionOn_def
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ X X₀ =
      IsStoppedTimeInhomogMultiSDESolution ℱ W P hW (fun _ ↦ (T : WithTop ℝ≥0)) b σ X X₀ := rfl

/-- Characterization of `ProbabilityTheory.IsTimeInhomogMultiSDESolutionOn`. -/
@[simp, grind =] theorem isTimeInhomogMultiSDESolutionOn_iff {T : ℝ≥0} :
    IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ X X₀ ↔
      IsStoppedTimeInhomogMultiSDESolution ℱ W P hW (fun _ ↦ (T : WithTop ℝ≥0)) b σ X X₀ :=
  Iff.rfl

section HorizonResults

variable {T : ℝ≥0}

/-- A global `IsTimeInhomogMultiSDESolution` restricts to `IsTimeInhomogMultiSDESolutionOn` on
any horizon `T : ℝ≥0`. -/
theorem IsTimeInhomogMultiSDESolution.isTimeInhomogMultiSDESolutionOn [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀) (T : ℝ≥0) :
    IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ X X₀ :=
  hX.isStoppedTimeInhomogMultiSDESolution hW_cont (isStoppingTime_const ℱ T)

/-- Restricting a finite-horizon solution on `[0, T]` at an `ℱ`-stopping time `τ` yields a
stopped solution at `min (τ ω) T`. -/
theorem IsTimeInhomogMultiSDESolutionOn.isStoppedTimeInhomogMultiSDESolution_min
    [IsProbabilityMeasure P] (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ X X₀)
    {τ' : Ω → WithTop ℝ≥0} (hτ' : IsStoppingTime ℱ τ') :
    IsStoppedTimeInhomogMultiSDESolution ℱ W P hW
      (fun ω ↦ min (T : WithTop ℝ≥0) (τ' ω)) b σ X X₀ :=
  hX.min_stoppingTime hW_cont hτ'

/-- Almost every sample path of `IsTimeInhomogMultiSDESolutionOn ... T` is continuous on
`[0, T]`. -/
theorem IsTimeInhomogMultiSDESolutionOn.ae_continuousOn_Icc
    (hX : IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ X X₀) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) :=
  hX.ae_continuous.mono fun _ hω ↦ hω.continuousOn.congr fun _ ht ↦
    (stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr ht.2)).symm

/-- Almost-sure integral equation on `[0, T]` for `IsTimeInhomogMultiSDESolutionOn`. -/
theorem IsTimeInhomogMultiSDESolutionOn.ae_eq_of_le
    (hX : IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ X X₀) {t : ℝ≥0} (ht : t ≤ T) (i : Fin d) :
    (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X₀ ω).ofLp i +
      (∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume) +
      ∑ k : Fin m, (hW k).itoIntegral
        (fun s ω' ↦ if s ≤ T then (matrixColVec (σ s (X s ω')) k).ofLp i else 0) t ω := by
  have heq : (fun ω ↦ (X t ω).ofLp i) =
      fun ω ↦ (MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω).ofLp i := by
    ext ω
    rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr ht)]
  rw [heq]
  filter_upwards [(hX i).ae_eq t] with ω hω
  have hint : ∫ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
      b s (X s ω) else 0).ofLp i ∂nnvolume = ∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [ite_eq_left (WithTop.coe_le_coe.mpr (hs.2.trans ht))]
  have hsum : ∑ k : Fin m, (hW k).itoIntegral
      (fun s ω' ↦ (if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
        matrixColVec (σ s (X s ω')) k else 0).ofLp i) t ω =
      ∑ k : Fin m, (hW k).itoIntegral
        (fun s ω' ↦ if s ≤ T then (matrixColVec (σ s (X s ω')) k).ofLp i else 0) t ω := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; ext s ω'; simp only [WithTop.coe_le_coe]
    by_cases h : s ≤ T <;> simp [h]
  exact hω.trans (by rw [hint, hsum])

/-- Pathwise uniqueness on `[0, T]` for `IsTimeInhomogMultiSDESolutionOn`. -/
theorem IsTimeInhomogMultiSDESolutionOn.indistOn_Icc [IsProbabilityMeasure P]
    (hX : IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {L_b L_σ : ℝ}
    (hb_lip : ∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ s ≤ T, ∀ x y,
      ∑ k : Fin m, ‖matrixColVec (σ s x) k - matrixColVec (σ s y) k‖ ^ 2 ≤ L_σ ^ 2 * ‖x - y‖ ^ 2)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : X₀ =ᵐ[P] Y₀) (hY : IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ Y Y₀) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω := by
  have hZ := hX.sub hW_cont hY
  have hts := ae_fst_le_timeMeasure (P := P) T
  have hae := vector_multiIto_ae_zero_on_Icc hW_cont hZ
    (hX₀.mono fun ω hω ↦ show (X₀ - Y₀) ω = 0 by simp [hω])
    (hts.mono fun p hp ↦ by
      have hτp : (p.1 : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hp
      dsimp only [Pi.sub_apply]
      rw [ite_eq_left hτp, ite_eq_left hτp,
        show X p.1 p.2 = MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) p.1 p.2 from
          (stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) hτp).symm,
        show Y p.1 p.2 = MeasureTheory.stoppedProcess Y (fun _ ↦ (T : WithTop ℝ≥0)) p.1 p.2 from
          (stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) hτp).symm]
      exact (hb_lip p.1 hp _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 L_b) (norm_nonneg _)))
    (hts.mono fun p hp ↦ by
      have hτp : (p.1 : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hp
      dsimp only [Pi.sub_apply]
      simp_rw [ite_eq_left hτp]
      rw [show X p.1 p.2 = MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) p.1 p.2 from
          (stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) hτp).symm,
        show Y p.1 p.2 = MeasureTheory.stoppedProcess Y (fun _ ↦ (T : WithTop ℝ≥0)) p.1 p.2 from
          (stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) hτp).symm]
      exact hσ_lip p.1 hp _ _)
  refine hae.mono fun ω hω t ht ↦ ?_
  have hτt : (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr ht
  have hst := sub_eq_zero.mp (hω t ht)
  rwa [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) hτt,
    stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) hτt] at hst

end HorizonResults

end StoppedAndHorizonSDE

section PredictablePathSDE

variable {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
  {T : ℝ≥0}
  {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}

/-- `IsPredictableVectorSDESolutionOn ℱ W P hW T b σ X X₀` states that the stopped process
`stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))` is an $L^2$ vector multi-Brownian Itô process
solving $dX_t = b(t, \omega)\,dt + \sigma(t, \omega)\,dW_t$ on `[0, T]` for predictable random
drift and dispersion processes `b, σ` (covering causal/path-dependent feedback controls). -/
def IsPredictableVectorSDESolutionOn
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (T : ℝ≥0)
    (b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW
    (MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))) X₀
    (fun s ω ↦ if s ≤ T then b s ω else 0)
    (fun k s ω ↦ if s ≤ T then matrixColVec (σ s ω) k else 0)

/-- Definitional unfolding of `ProbabilityTheory.IsPredictableVectorSDESolutionOn`. -/
theorem isPredictableVectorSDESolutionOn_def
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (T : ℝ≥0)
    (b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsPredictableVectorSDESolutionOn ℱ W P hW T b σ X X₀ =
      IsVectorMultiItoProcess ℱ W P hW
        (MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))) X₀
        (fun s ω ↦ if s ≤ T then b s ω else 0)
        (fun k s ω ↦ if s ≤ T then matrixColVec (σ s ω) k else 0) := rfl

/-- Characterization of `ProbabilityTheory.IsPredictableVectorSDESolutionOn`. -/
@[simp, grind =] theorem isPredictableVectorSDESolutionOn_iff :
    IsPredictableVectorSDESolutionOn ℱ W P hW T b σ X X₀ ↔
      IsVectorMultiItoProcess ℱ W P hW
        (MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))) X₀
        (fun s ω ↦ if s ≤ T then b s ω else 0)
        (fun k s ω ↦ if s ≤ T then matrixColVec (σ s ω) k else 0) :=
  Iff.rfl

/-- Extract the underlying `IsVectorMultiItoProcess` from `IsPredictableVectorSDESolutionOn`. -/
theorem IsPredictableVectorSDESolutionOn.isVectorMultiItoProcess
    (hX : IsPredictableVectorSDESolutionOn ℱ W P hW T b σ X X₀) :
    IsVectorMultiItoProcess ℱ W P hW
      (MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))) X₀
      (fun s ω ↦ if s ≤ T then b s ω else 0)
      (fun k s ω ↦ if s ≤ T then matrixColVec (σ s ω) k else 0) :=
  hX

/-- Stopping a predictable vector SDE solution on `[0, T]` at an `ℱ`-stopping time `τ` yields
a stopped $L^2$ vector multi-Brownian Itô process up to `min (τ ω) T`. -/
theorem IsPredictableVectorSDESolutionOn.stoppedProcess [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsPredictableVectorSDESolutionOn ℱ W P hW T b σ X X₀)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsVectorMultiItoProcess ℱ W P hW
      (MeasureTheory.stoppedProcess X (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0))) X₀
      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) then b s ω else 0)
      (fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) then
        matrixColVec (σ s ω) k else 0) := by
  have hstop := hX.isVectorMultiItoProcess.stoppedProcess hW_cont hτ
  have hdr : (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
        (if s ≤ T then b s ω else 0) else 0) =
      fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) then b s ω else 0 := by
    funext s ω
    by_cases h1 : (s : WithTop ℝ≥0) ≤ τ ω
    · by_cases h2 : s ≤ T
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (le_min h1 (WithTop.coe_le_coe.mpr h2))]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right
          (fun h ↦ h2 (WithTop.coe_le_coe.mp (le_trans h (min_le_right _ _))))]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (le_trans h (min_le_left _ _)))]
  have hdf : (fun k (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
        (if s ≤ T then matrixColVec (σ s ω) k else 0) else 0) =
      fun k (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) then
        matrixColVec (σ s ω) k else 0 := by
    funext k s ω
    by_cases h1 : (s : WithTop ℝ≥0) ≤ τ ω
    · by_cases h2 : s ≤ T
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (le_min h1 (WithTop.coe_le_coe.mpr h2))]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right
          (fun h ↦ h2 (WithTop.coe_le_coe.mp (le_trans h (min_le_right _ _))))]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (le_trans h (min_le_left _ _)))]
  simpa only [stoppedProcess_min_const_eq, hdr, hdf] using hstop

/-- Almost every sample path of `IsPredictableVectorSDESolutionOn ... T` is continuous on
`[0, T]`. -/
theorem IsPredictableVectorSDESolutionOn.ae_continuousOn_Icc
    (hX : IsPredictableVectorSDESolutionOn ℱ W P hW T b σ X X₀) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) :=
  hX.isVectorMultiItoProcess.ae_continuous.mono fun _ hω ↦ hω.continuousOn.congr fun _ ht ↦
    (stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr ht.2)).symm

/-- Almost-sure integral equation on `[0, T]` for `IsPredictableVectorSDESolutionOn`. -/
theorem IsPredictableVectorSDESolutionOn.ae_eq_of_le
    (hX : IsPredictableVectorSDESolutionOn ℱ W P hW T b σ X X₀) {t : ℝ≥0} (ht : t ≤ T) (i : Fin d) :
    (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X₀ ω).ofLp i +
      (∫ s in Set.Ioc 0 t, (b s ω).ofLp i ∂nnvolume) +
      ∑ k : Fin m, (hW k).itoIntegral
        (fun s ω' ↦ if s ≤ T then (matrixColVec (σ s ω') k).ofLp i else 0) t ω := by
  have heq : (fun ω ↦ (X t ω).ofLp i) =
      fun ω ↦ (MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω).ofLp i := by
    ext ω
    rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr ht)]
  rw [heq]
  filter_upwards [(hX i).ae_eq t] with ω hω
  have hint : ∫ s in Set.Ioc 0 t, (if s ≤ T then b s ω else 0).ofLp i ∂nnvolume =
      ∫ s in Set.Ioc 0 t, (b s ω).ofLp i ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [ite_eq_left (hs.2.trans ht)]
  have hsum : ∑ k : Fin m, (hW k).itoIntegral
      (fun s ω' ↦ (if s ≤ T then matrixColVec (σ s ω') k else 0).ofLp i) t ω =
      ∑ k : Fin m, (hW k).itoIntegral
        (fun s ω' ↦ if s ≤ T then (matrixColVec (σ s ω') k).ofLp i else 0) t ω := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; ext s ω'; by_cases h : s ≤ T <;> simp [h]
  exact hω.trans (by rw [hint, hsum])

/-- Stopped pathwise uniqueness for predictable path-dependent vector SDEs up to `min (τ ω) T`. -/
theorem IsPredictableVectorSDESolutionOn.indist_stopped_of_lip [IsProbabilityMeasure P]
    {b₁ b₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {σ₁ σ₂ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsPredictableVectorSDESolutionOn ℱ W P hW T b₁ σ₁ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY : IsPredictableVectorSDESolutionOn ℱ W P hW T b₂ σ₂ Y Y₀)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {L_b L_σ : ℝ}
    (hb_lip : ∀ᵐ ω ∂P, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω →
      ‖b₁ s ω - b₂ s ω‖ ≤ L_b * ‖X s ω - Y s ω‖)
    (hσ_lip : ∀ᵐ ω ∂P, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω →
      ∑ k : Fin m, ‖matrixColVec (σ₁ s ω) k - matrixColVec (σ₂ s ω) k‖ ^ 2 ≤
        L_σ ^ 2 * ‖X s ω - Y s ω‖ ^ 2)
    (hX₀ : X₀ =ᵐ[P] Y₀) :
    MeasureTheory.stoppedProcess X (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) ≡ᵐ[P]
      MeasureTheory.stoppedProcess Y (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) := by
  have hXs := hX.stoppedProcess hW_cont hτ
  have hYs := hY.stoppedProcess hW_cont hτ
  have hZ := hXs.sub hW_cont hYs
  have hts : ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ≤ T ∧
      (∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ p.2 → ‖b₁ s p.2 - b₂ s p.2‖ ≤ L_b * ‖X s p.2 - Y s p.2‖) ∧
      (∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ p.2 →
        ∑ k : Fin m, ‖matrixColVec (σ₁ s p.2) k - matrixColVec (σ₂ s p.2) k‖ ^ 2 ≤
          L_σ ^ 2 * ‖X s p.2 - Y s p.2‖ ^ 2) := by
    have h1 := ae_fst_le_timeMeasure (P := P) T
    have h2 : ∀ᵐ p ∂((timeMeasure T).prod P),
        ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ p.2 → ‖b₁ s p.2 - b₂ s p.2‖ ≤ L_b * ‖X s p.2 - Y s p.2‖ :=
      (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T)
        (ν := P)).tendsto_ae.eventually hb_lip
    have h3 : ∀ᵐ p ∂((timeMeasure T).prod P),
        ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ p.2 →
          ∑ k : Fin m, ‖matrixColVec (σ₁ s p.2) k - matrixColVec (σ₂ s p.2) k‖ ^ 2 ≤
            L_σ ^ 2 * ‖X s p.2 - Y s p.2‖ ^ 2 :=
      (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T)
        (ν := P)).tendsto_ae.eventually hσ_lip
    exact h1.and (h2.and h3)
  have hae := vector_multiIto_ae_zero_on_Icc hW_cont hZ
    (hX₀.mono fun ω hω ↦ show (X₀ - Y₀) ω = 0 by simp [hω])
    (hts.mono fun p ⟨hp, hbp, _⟩ ↦ by
      dsimp only [Pi.sub_apply]
      by_cases hτp : (p.1 : WithTop ℝ≥0) ≤ min (τ p.2) (T : WithTop ℝ≥0)
      · rw [ite_eq_left hτp, ite_eq_left hτp,
          stoppedProcess_eq_of_le (τ := fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) hτp,
          stoppedProcess_eq_of_le (τ := fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) hτp]
        exact (hbp p.1 hp (le_min_iff.mp hτp).1).trans
          (mul_le_mul_of_nonneg_right (le_max_right 0 L_b) (norm_nonneg _))
      · rw [ite_eq_right hτp, ite_eq_right hτp, sub_self, norm_zero]
        exact mul_nonneg (le_max_left 0 L_b) (norm_nonneg _))
    (hts.mono fun p ⟨hp, _, hσp⟩ ↦ by
      dsimp only [Pi.sub_apply]
      by_cases hτp : (p.1 : WithTop ℝ≥0) ≤ min (τ p.2) (T : WithTop ℝ≥0)
      · simp_rw [ite_eq_left hτp]
        rw [stoppedProcess_eq_of_le (τ := fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) hτp,
          stoppedProcess_eq_of_le (τ := fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) hτp]
        exact hσp p.1 hp (le_min_iff.mp hτp).1
      · simp_rw [ite_eq_right hτp, sub_self, norm_zero, zero_pow two_ne_zero, sum_const_zero]
        positivity)
  refine (indist_iff_forall_ae_eq hXs.ae_continuous hYs.ae_continuous).mpr fun t ↦ ?_
  by_cases htl : t ≤ T
  · exact hae.mono fun ω hω ↦ sub_eq_zero.mp (hω t htl)
  · have htl' : T ≤ t := le_of_not_ge htl
    filter_upwards [hae] with ω hω
    have hT0 := sub_eq_zero.mp (hω T le_rfl)
    rcases le_or_gt (τ ω) (T : WithTop ℝ≥0) with hτT | hTτ
    · have hm1 : min (t : WithTop ℝ≥0) (min (τ ω) (T : WithTop ℝ≥0)) = τ ω := by
        rw [min_eq_left hτT, min_eq_right (hτT.trans (WithTop.coe_le_coe.mpr htl'))]
      have hm2 : min (T : WithTop ℝ≥0) (min (τ ω) (T : WithTop ℝ≥0)) = τ ω := by
        rw [min_eq_left hτT, min_eq_right hτT]
      change X (min (t : WithTop ℝ≥0) (min (τ ω) (T : WithTop ℝ≥0))).untopA ω =
          Y (min (t : WithTop ℝ≥0) (min (τ ω) (T : WithTop ℝ≥0))).untopA ω
      rw [hm1, ← hm2]; exact hT0
    · have hm1 : min (t : WithTop ℝ≥0) (min (τ ω) (T : WithTop ℝ≥0)) = (T : WithTop ℝ≥0) := by
        rw [min_eq_right hTτ.le, min_eq_right (WithTop.coe_le_coe.mpr htl')]
      have hm2 : min (T : WithTop ℝ≥0) (min (τ ω) (T : WithTop ℝ≥0)) = (T : WithTop ℝ≥0) := by
        rw [min_eq_right hTτ.le, min_self]
      change X (min (t : WithTop ℝ≥0) (min (τ ω) (T : WithTop ℝ≥0))).untopA ω =
          Y (min (t : WithTop ℝ≥0) (min (τ ω) (T : WithTop ℝ≥0))).untopA ω
      rw [hm1, ← hm2]; exact hT0

end PredictablePathSDE

/-! ### 5. Frobenius-Norm Corollaries (Isolated Scoped Norm Section) -/

section FrobeniusCorollaries

open scoped Matrix.Norms.Frobenius

variable {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
  {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin d)}

/-- **Synchronous-coupling exponential $L^2$ Grönwall stability** under Frobenius matrix norms. -/
theorem IsTimeInhomogMultiSDESolution.integral_norm_sq_sub_le_exp_frobenius
    (hX : IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY : IsTimeInhomogMultiSDESolution ℱ W P hW b σ Y Y₀)
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb_lip : ∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ s ≤ T, ∀ x y, ‖σ s x - σ s y‖ ≤ L_σ * ‖x - y‖)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤
      Real.exp ((2 * L_b + L_σ ^ 2) * (t : ℝ)) * ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P :=
  hX.integral_norm_sq_sub_le_exp hW_cont hY hW_orth hb_lip
    (fun s hs x y ↦ sum_norm_matrixColVec_sub_sq_le_of_frobenius_lip (hσ_lip s hs) x y) ht

/-- **Global pathwise uniqueness** for time-inhomogeneous SDEs under Frobenius-norm Lipschitz
bounds. -/
theorem IsTimeInhomogMultiSDESolution.indist_of_ae_eq_init_frobenius
    (hX : IsTimeInhomogMultiSDESolution ℱ W P hW b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hlip : ∀ T : ℝ≥0, ∃ L_b L_σ : ℝ,
      (∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L_b * ‖x - y‖) ∧
      (∀ s ≤ T, ∀ x y, ‖σ s x - σ s y‖ ≤ L_σ * ‖x - y‖))
    (hX₀ : X₀ =ᵐ[P] Y₀) (hY : IsTimeInhomogMultiSDESolution ℱ W P hW b σ Y Y₀) :
    X ≡ᵐ[P] Y :=
  hX.indist_of_ae_eq_init hW_cont
    (fun T ↦ let ⟨L_b, L_σ, hb, hσ⟩ := hlip T
      ⟨L_b, L_σ, hb, fun s hs ↦ sum_norm_matrixColVec_sub_sq_le_of_frobenius_lip (hσ s hs)⟩)
    hX₀ hY

/-- **Stopped pathwise uniqueness** for `IsStoppedTimeInhomogMultiSDESolution` under
Frobenius-norm Lipschitz bounds. -/
theorem IsStoppedTimeInhomogMultiSDESolution.indist_stopped_of_ae_eq_init_frobenius
    {τ : Ω → WithTop ℝ≥0}
    (hX : IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hlip : ∀ T : ℝ≥0, ∃ L_b L_σ : ℝ,
      (∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L_b * ‖x - y‖) ∧
      (∀ s ≤ T, ∀ x y, ‖σ s x - σ s y‖ ≤ L_σ * ‖x - y‖))
    (hX₀ : X₀ =ᵐ[P] Y₀) (hY : IsStoppedTimeInhomogMultiSDESolution ℱ W P hW τ b σ Y Y₀) :
    MeasureTheory.stoppedProcess X τ ≡ᵐ[P] MeasureTheory.stoppedProcess Y τ :=
  hX.indist_stopped_of_ae_eq_init hW_cont
    (fun T ↦ let ⟨L_b, L_σ, hb, hσ⟩ := hlip T
      ⟨L_b, L_σ, hb, fun s hs ↦ sum_norm_matrixColVec_sub_sq_le_of_frobenius_lip (hσ s hs)⟩)
    hX₀ hY

/-- **Finite-horizon pathwise uniqueness** on `[0, T]` under Frobenius-norm Lipschitz bounds. -/
theorem IsTimeInhomogMultiSDESolutionOn.indistOn_Icc_frobenius {T : ℝ≥0}
    (hX : IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {L_b L_σ : ℝ}
    (hb_lip : ∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ s ≤ T, ∀ x y, ‖σ s x - σ s y‖ ≤ L_σ * ‖x - y‖)
    (hX₀ : X₀ =ᵐ[P] Y₀) (hY : IsTimeInhomogMultiSDESolutionOn ℱ W P hW T b σ Y Y₀) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω :=
  hX.indistOn_Icc hW_cont hb_lip
    (fun s hs ↦ sum_norm_matrixColVec_sub_sq_le_of_frobenius_lip (hσ_lip s hs)) hX₀ hY

/-- **Stopped pathwise uniqueness for predictable vector SDEs** under Frobenius-norm Lipschitz
bounds. -/
theorem IsPredictableVectorSDESolutionOn.indist_stopped_of_lip_frobenius {T : ℝ≥0}
    {b₁ b₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {σ₁ σ₂ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ}
    (hX : IsPredictableVectorSDESolutionOn ℱ W P hW T b₁ σ₁ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY : IsPredictableVectorSDESolutionOn ℱ W P hW T b₂ σ₂ Y Y₀)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {L_b L_σ : ℝ}
    (hb_lip : ∀ᵐ ω ∂P, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω →
      ‖b₁ s ω - b₂ s ω‖ ≤ L_b * ‖X s ω - Y s ω‖)
    (hσ_lip : ∀ᵐ ω ∂P, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω →
      ‖σ₁ s ω - σ₂ s ω‖ ≤ L_σ * ‖X s ω - Y s ω‖)
    (hX₀ : X₀ =ᵐ[P] Y₀) :
    MeasureTheory.stoppedProcess X (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) ≡ᵐ[P]
      MeasureTheory.stoppedProcess Y (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) :=
  hX.indist_stopped_of_lip hW_cont hY hτ hb_lip
    (hσ_lip.mono fun ω hω s hs hτs ↦ by
      rw [← frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hω s hs hτs) 2).trans_eq (mul_pow _ _ _))
    hX₀

end FrobeniusCorollaries

/-! ### 6. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- **Time-inhomogeneous 2D nonlinear synchronous-coupling contraction witness**: on
`MultiWienerSpace (Fin 2)`, shifting the nonlinear contracting solution pair by $(t, 0)^\top$
yields genuine time-inhomogeneous strong solutions ($b(0, 0) \neq b(1, 0)$) satisfying the
exponential separation bound $\mathbb{E}[\|X_t - Y_t\|^2] \le 2 e^{-2 t}$ for all $t \ge 0$. -/
theorem exists_isTimeInhomogMultiSDESolution_contraction_fin_two :
    let ℱ := multiWienerFiltration (Fin 2); let W := multiWienerCoord (κ := Fin 2)
    let P := multiWienerMeasure (Fin 2)
    let hW := fun k : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k
    let φ : ℝ≥0 → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![(t : ℝ), 0]
    let b : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦
      WithLp.toLp 2 ![(-2) * ((x - φ t).ofLp 0) + Real.sin ((x - φ t).ofLp 1) + 1,
        (-2) * ((x - φ t).ofLp 1)]
    let σ : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun t x ↦
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then (x - φ t).ofLp 0 / 2 else 0)
        else (if i = 1 then (x - φ t).ofLp 1 / 2 else 0)
    let ξ₀ : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let η₀ : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
    ∃ X Y : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsTimeInhomogMultiSDESolution ℱ W P hW b σ X ξ₀ ∧
      IsTimeInhomogMultiSDESolution ℱ W P hW b σ Y η₀ ∧
      b 0 0 ≠ b 1 0 ∧
      ∀ t : ℝ≥0, ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤ 2 * Real.exp (-2 * (t : ℝ)) := by
  intro ℱ W P hW φ b σ ξ₀ η₀
  obtain ⟨X₀, Y₀, hX₀, hY₀, hsep⟩ := exists_multidimItoSDESolution_contraction_fin_two
  let b_aut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![(-2) * x.ofLp 0 + Real.sin (x.ofLp 1), (-2) * x.ofLp 1]
  let σ_aut : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    Fin.cons (fun x ↦ WithLp.toLp 2 ![x.ofLp 0 / 2, 0])
      (Fin.cons (fun x ↦ WithLp.toLp 2 ![0, x.ofLp 1 / 2]) finZeroElim)
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hφ_vec : IsVectorMultiItoProcess ℱ W P hW
      (fun t (_ : MultiWienerSpace (Fin 2)) ↦ φ t) (fun _ ↦ 0) (fun _ _ ↦ e₀) (fun _ _ _ ↦ 0) :=
    fun i ↦ by
      rw [isMultiItoProcess_iff]
      refine ⟨stronglyMeasurable_const, memLp_const _,
        StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const) ?_,
        .of_forall ?_, fun _ ↦ memLp_const _,
        (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
        fun _ ↦ (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const,
          memLp_const _⟩,
        fun t ↦ ?_⟩
      · fin_cases i
        · simpa [φ] using NNReal.continuous_coe
        · simpa [φ] using continuous_const
      · fin_cases i
        · simpa [φ] using NNReal.continuous_coe
        · simpa [φ] using continuous_const
      · have hz (k : Fin 2) : (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) t =ᵐ[P] 0 :=
          ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval t
        filter_upwards [hz 0, hz 1] with ω hz0 hz1
        fin_cases i
        · have hint : ∫ _ in Set.Ioc 0 t, (e₀.ofLp 0) ∂nnvolume = (t : ℝ) := by
            rw [setIntegral_Ioc_nnvolume_eq_interval]
            simp [e₀]
          simp [φ, hint, hz0, hz1]
        · have hint : ∫ _ in Set.Ioc 0 t, (e₀.ofLp 1) ∂nnvolume = 0 := by
            simp [e₀]
          simp [φ, hint, hz0, hz1]
  have hshift {U : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)}
      {u₀ : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)}
      (hU : IsMultidimItoSDESolution ℱ W P hW b_aut σ_aut U u₀) :
      IsTimeInhomogMultiSDESolution ℱ W P hW b σ (fun t ω ↦ U t ω + φ t) u₀ := by
    have hsum := hU.isVectorMultiItoProcess.add hW_cont hφ_vec
    have hX_eq : U + (fun t _ ↦ φ t) = fun t ω ↦ U t ω + φ t := rfl
    have hinit_eq : u₀ + (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) = u₀ := by
      ext ω i; simp
    have hb_eq : (fun s ω ↦ b_aut (U s ω)) + (fun _ _ ↦ e₀) =
        fun s ω ↦ b s (U s ω + φ s) := by
      ext s ω i; fin_cases i <;> simp [b, b_aut, e₀, add_sub_cancel_right]
    have hσ_eq : (fun k s ω ↦ σ_aut k (U s ω)) + (fun _ _ _ ↦ 0) =
        fun k s ω ↦ matrixColVec (σ s (U s ω + φ s)) k := by
      ext k s ω i; fin_cases i <;> fin_cases k <;>
        simp [σ, σ_aut, matrixColVec_apply, add_sub_cancel_right]
    rw [isTimeInhomogMultiSDESolution_iff]
    rwa [hX_eq, hinit_eq, hb_eq, hσ_eq] at hsum
  refine ⟨_, _, hshift hX₀, hshift hY₀, ?_, fun t ↦ ?_⟩
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    norm_num [b, φ] at h0
  · simpa only [add_sub_add_right_eq_sub] using hsep t

/-- **Negative mismatch witness**: on `MultiWienerSpace (Fin 2)`, the process
$X_t = (W^{(0)}_t, 0)^\top$ cannot solve the zero-drift, zero-dispersion time-inhomogeneous
multi-Brownian Itô SDE starting at $0$. -/
theorem exists_not_isTimeInhomogMultiSDESolution_of_mismatch :
    let ℱ := multiWienerFiltration (Fin 2); let W := multiWienerCoord (κ := Fin 2)
    let P := multiWienerMeasure (Fin 2)
    let hW := fun k : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k
    ¬ IsTimeInhomogMultiSDESolution ℱ W P hW
        (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun t ω ↦ WithLp.toLp 2 ![W 0 t ω, 0]) 0 := by
  intro ℱ W P hW hsol
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have h0 := (hsol 0).ae_eq 1
  have hz (k : Fin 2) : (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) 1 =ᵐ[P] 0 :=
    ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval 1
  have hW0_ae : (fun ω ↦ W 0 1 ω) =ᵐ[P] 0 := by
    filter_upwards [h0, hz 0, hz 1] with ω hω hz0 hz1
    have hL : (WithLp.toLp 2 ![W 0 1 ω, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = W 0 1 ω := rfl
    simp only [Pi.zero_apply, WithLp.ofLp_zero, Matrix.cons_val_zero, Fin.sum_univ_two,
      matrixColVec_apply, Matrix.zero_apply, integral_zero, zero_add] at hω hz0 hz1
    exact hL.symm.trans (hω.trans (by simp [hz0, hz1]))
  have hsq0 : (fun ω ↦ (W 0 1 ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
    hW0_ae.mono fun ω hω ↦ show (W 0 1 ω) ^ 2 = 0 by simp [hω]
  have hint0 : ∫ ω, (W 0 1 ω) ^ 2 ∂P = 0 := by
    rw [integral_congr_ae hsq0, integral_zero]
  have hint1 : ∫ ω, (W 0 1 ω) ^ 2 ∂P = 1 := by
    simpa [W, multiWienerCoord_zero] using
      integral_pow_two_mul_sub_multiWienerCoord (κ := Fin 2) 0 (zero_le : (0 : ℝ≥0) ≤ 1) 1
  linarith

end Witnesses

end ProbabilityTheory

end
end
