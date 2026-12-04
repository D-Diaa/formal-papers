module

public import PaperLib.Probability.Combinatorics.RandomPermutation.LinearStat
public import PaperLib.Probability.SteinMethod.ExchangeablePair.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.SteinMethod.ExchangeablePair.NormalBound
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Bolthausen–Stein $W_1$ Normal Approximation and Hoeffding's Combinatorial Central Limit Theorem

Quantitative normal approximation and asymptotic Gaussian limit theory for linear permutation
statistics on `Equiv.Perm (Fin n)`:

1. **Slutsky perturbation across varying probability spaces**: weak-limit preservation under
   asymptotically negligible in-probability and $L^2$ perturbations across general sample-space
   sequences $(\Omega_i, P_i)$.
2. **Bolthausen–Stein exchangeable pair and quantitative $1$-Wasserstein bound**: random
   transposition coupling on $\mathrm{Perm}(\mathrm{Fin}\,n) \times \mathrm{Fin}\,n \times
   \mathrm{Fin}\,n$, exact conditional quadratic variation, cubic-increment control, and explicit
   $W_1$ bound against `gaussianReal 0 1`.
3. **Hoeffding's combinatorial central limit theorem, rescaled Gaussian corollary, and sharpness**:
   standard normal convergence under Hoeffding's max-to-sum Lindeberg condition, rescaled Gaussian
   limit theorem for pulled-back uniform random permutations, and failure of Gaussian convergence
   for single-coordinate spike weights.

## Main declarations

- `ProbabilityTheory.tendstoInDistribution_of_measureReal_norm_sub_tendsto_zero`,
  `ProbabilityTheory.tendstoInDistribution_of_integral_sq_sub_le`.
- `ProbabilityTheory.isLinearSteinPair_linearStat_swap`,
  `ProbabilityTheory.wassersteinEDist_one_linearStat_gaussianReal_le`.
- `ProbabilityTheory.tendstoInDistribution_linearStat_std_gaussianReal_of_le`,
  `ProbabilityTheory.tendstoInDistribution_linearStat_std_gaussianReal`,
  `ProbabilityTheory.tendstoInDistribution_mul_linearStat_sub_gaussianReal`.
- `ProbabilityTheory.spikeWeight`, `ProbabilityTheory.sum_sq_spikeWeight_sub_mean_pos`,
  `ProbabilityTheory.not_tendsto_linearStat_spike_gaussianReal`.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Slutsky Perturbation Lemmas Across Varying Sample Spaces -/

section SlutskyVaryingSampleSpace

/-- **In-probability Slutsky perturbation across varying sample spaces**: if $U_i : \Omega_i \to E$
converges in distribution to $Z : \Omega' \to E$ along $l$, each $V_i : \Omega_i \to E$ is
$P_i$-almost-everywhere measurable, and $P_i(\|V_i - U_i\| \ge \varepsilon) \to 0$ for every
$\varepsilon > 0$, then $V_i$ also converges in distribution to $Z$ along $l$. -/
theorem tendstoInDistribution_of_measureReal_norm_sub_tendsto_zero
    {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {U V : ∀ i, Ω i → E} {Z : Ω' → E} {l : Filter ι} [l.IsCountablyGenerated]
    (hUZ : TendstoInDistribution U l Z P Q)
    (hV : ∀ i, AEMeasurable (V i) (P i))
    (hdiff : ∀ ε > 0, Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖V i ω - U i ω‖}) l (𝓝 0)) :
    TendstoInDistribution V l Z P Q := by
  have hZ : AEMeasurable Z Q := hUZ.aemeasurable_limit
  have hU : ∀ i, AEMeasurable (U i) (P i) := hUZ.forall_aemeasurable
  refine ⟨hV, hZ, ?_⟩
  change Tendsto (fun i ↦ ((P i).map (V i)).toProbabilityMeasure) l
    (𝓝 (Q.map Z).toProbabilityMeasure)
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  have hM0 : 0 ≤ M := (dist_nonneg (x := F 0) (y := F 0)).trans (hF_bdd 0 0)
  obtain rfl | hL := eq_zero_or_pos L
  · have hconst : ∀ x : E, F x = F 0 := fun x ↦ by
      have hd := hF_lip.dist_le_mul x 0
      simpa using hd
    simp only [Measure.coe_toProbabilityMeasure, hconst, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    exact tendsto_const_nhds
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (L : ℝ))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have h_le (i : ι) :
      |∫ x, F x ∂((P i).map (V i)) - ∫ x, F x ∂(Q.map Z)| ≤
        ε / 2 + M * (P i).real {ω | δ ≤ ‖V i ω - U i ω‖} +
          |∫ x, F x ∂((P i).map (U i)) - ∫ x, F x ∂(Q.map Z)| := by
    refine (abs_sub_le (∫ x, F x ∂((P i).map (V i))) (∫ x, F x ∂((P i).map (U i)))
      (∫ x, F x ∂(Q.map Z))).trans (add_le_add_left ?_ _)
    have h_int_V : Integrable (fun ω ↦ F (V i ω)) (P i) := by
      refine Integrable.of_bound (hF_cont.measurable.comp_aemeasurable (hV i)).aestronglyMeasurable
        (‖F 0‖ + M) (ae_of_all _ fun ω ↦ ?_)
      have hb := hF_bdd (V i ω) 0
      rw [Real.dist_eq] at hb
      rw [Real.norm_eq_abs, ← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (V i ω)) (F 0)).trans hb
    have h_int_U : Integrable (fun ω ↦ F (U i ω)) (P i) := by
      refine Integrable.of_bound (hF_cont.measurable.comp_aemeasurable (hU i)).aestronglyMeasurable
        (‖F 0‖ + M) (ae_of_all _ fun ω ↦ ?_)
      have hb := hF_bdd (U i ω) 0
      rw [Real.dist_eq] at hb
      rw [Real.norm_eq_abs, ← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (U i ω)) (F 0)).trans hb
    have h_int_sub : Integrable (fun ω ↦ ‖F (V i ω) - F (U i ω)‖) (P i) :=
      (h_int_V.sub h_int_U).norm
    have h_nms : NullMeasurableSet {ω | ‖V i ω - U i ω‖ < δ} (P i) :=
      nullMeasurableSet_lt ((hV i).sub (hU i)).norm aemeasurable_const
    rw [integral_map (hV i) hF_cont.aestronglyMeasurable,
      integral_map (hU i) hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_V h_int_U, ← Real.norm_eq_abs]
    calc
      ‖∫ ω, (F (V i ω) - F (U i ω)) ∂(P i)‖
        ≤ ∫ ω, ‖F (V i ω) - F (U i ω)‖ ∂(P i) := norm_integral_le_integral_norm _
      _ = (∫ ω in {x | ‖V i x - U i x‖ < δ}, ‖F (V i ω) - F (U i ω)‖ ∂(P i)) +
            ∫ ω in {x | δ ≤ ‖V i x - U i x‖}, ‖F (V i ω) - F (U i ω)‖ ∂(P i) := by
          symm
          simp_rw [← not_lt]
          exact integral_add_compl₀ h_nms h_int_sub
      _ ≤ (∫ _ω in {x | ‖V i x - U i x‖ < δ}, (L : ℝ) * δ ∂(P i)) +
            ∫ _ω in {x | δ ≤ ‖V i x - U i x‖}, M ∂(P i) := by
          refine add_le_add
            (setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const h_nms
              fun ω hω ↦ hF_lip.norm_sub_le_of_le hω.le)
            (setIntegral_mono h_int_sub.integrableOn integrableOn_const fun ω ↦ ?_)
          rw [← dist_eq_norm]
          exact hF_bdd (V i ω) (U i ω)
      _ = ((L : ℝ) * δ) * (P i).real {x | ‖V i x - U i x‖ < δ} +
            M * (P i).real {ω | δ ≤ ‖V i ω - U i ω‖} := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, smul_eq_mul]
          ring
      _ ≤ (L : ℝ) * δ + M * (P i).real {ω | δ ≤ ‖V i ω - U i ω‖} := by
          have hprob : (P i).real {x | ‖V i x - U i x‖ < δ} ≤ 1 := measureReal_le_one
          nlinarith [mul_pos hL_pos hδ_pos]
      _ = ε / 2 + M * (P i).real {ω | δ ≤ ‖V i ω - U i ω‖} := by
          dsimp only [δ]; field_simp [hL_pos.ne']
  have hU_lim : Tendsto (fun i ↦ |∫ x, F x ∂((P i).map (U i)) - ∫ x, F x ∂(Q.map Z)|)
      l (𝓝 0) := by
    have h1 := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hUZ.tendsto)
      F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp h1
  have hrhs : Tendsto (fun i ↦ ε / 2 + M * (P i).real {ω | δ ≤ ‖V i ω - U i ω‖} +
      |∫ x, F x ∂((P i).map (U i)) - ∫ x, F x ∂(Q.map Z)|) l (𝓝 (ε / 2)) := by
    simpa using (tendsto_const_nhds.add ((hdiff δ hδ_pos).const_mul M)).add hU_lim
  filter_upwards [hrhs.eventually_lt_const (half_lt_self hε)] with i hi
  rw [Real.dist_eq]
  exact (h_le i).trans_lt hi

/-- **$L^2$ Slutsky perturbation across varying sample spaces**: if real random variables
$U_i : \Omega_i \to \mathbb{R}$ converge in distribution to $Z : \Omega' \to \mathbb{R}$ along $l$,
each $V_i$ is $P_i$-almost-everywhere measurable, $(V_i - U_i)^2$ is eventually $P_i$-integrable,
and $\mathbb{E}_{P_i}[(V_i - U_i)^2] \le M_i$ eventually with $M_i \to 0$, then $V_i$ converges in
distribution to $Z$ along $l$. -/
theorem tendstoInDistribution_of_integral_sq_sub_le
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {U V : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hUZ : TendstoInDistribution U l Z P Q)
    (hV : ∀ i, AEMeasurable (V i) (P i))
    (hInt : ∀ᶠ i in l, Integrable (fun ω ↦ (V i ω - U i ω) ^ 2) (P i))
    (hL2 : ∃ M : ι → ℝ, Tendsto M l (𝓝 0) ∧
      ∀ᶠ i in l, ∫ ω, (V i ω - U i ω) ^ 2 ∂(P i) ≤ M i) :
    TendstoInDistribution V l Z P Q := by
  obtain ⟨M, hM_lim, hM_ev⟩ := hL2
  refine tendstoInDistribution_of_measureReal_norm_sub_tendsto_zero hUZ hV fun ε hε ↦ ?_
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hbound : ∀ᶠ i in l,
      (P i).real {ω | ε ≤ ‖V i ω - U i ω‖} ≤ (ε ^ 2)⁻¹ * max (M i) 0 := by
    filter_upwards [hInt, hM_ev] with i hInt_i hM_i
    have hD_ae : AEMeasurable (fun ω ↦ V i ω - U i ω) (P i) :=
      (hV i).sub (hUZ.forall_aemeasurable i)
    let D₀ : Ω i → ℝ := hD_ae.mk (fun ω ↦ V i ω - U i ω)
    have hD₀_meas : Measurable D₀ := hD_ae.measurable_mk
    have hD_eq : (fun ω ↦ V i ω - U i ω) =ᵐ[P i] D₀ := hD_ae.ae_eq_mk
    let S₀ : Set (Ω i) := {ω | ε ≤ |D₀ ω|}
    have hS₀_meas : MeasurableSet S₀ :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hD₀_meas)
    have hS_ae : ({ω | ε ≤ ‖V i ω - U i ω‖} : Set (Ω i)) =ᵐ[P i] S₀ := by
      filter_upwards [hD_eq] with ω hω
      change V i ω - U i ω = D₀ ω at hω
      simp [S₀, Real.norm_eq_abs, hω]
    have hD₀_sq_int : Integrable (fun ω ↦ (D₀ ω) ^ 2) (P i) :=
      hInt_i.congr (hD_eq.mono fun ω hω ↦ by
        change V i ω - U i ω = D₀ ω at hω
        dsimp only; rw [hω])
    have hpt (ω : Ω i) : S₀.indicator (fun _ ↦ ε ^ 2) ω ≤ (D₀ ω) ^ 2 := by
      by_cases hω : ω ∈ S₀
      · rw [Set.indicator_of_mem hω, ← sq_abs (D₀ ω)]
        exact pow_le_pow_left₀ hε.le hω 2
      · rw [Set.indicator_of_notMem hω]
        exact sq_nonneg _
    have hint_le : ε ^ 2 * (P i).real S₀ ≤ ∫ ω, (V i ω - U i ω) ^ 2 ∂(P i) := by
      calc
        ε ^ 2 * (P i).real S₀
          = ∫ ω, S₀.indicator (fun _ ↦ ε ^ 2) ω ∂(P i) := by
              rw [integral_indicator_const _ hS₀_meas, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, (D₀ ω) ^ 2 ∂(P i) :=
              integral_mono ((integrable_const (ε ^ 2)).indicator hS₀_meas) hD₀_sq_int hpt
        _ = ∫ ω, (V i ω - U i ω) ^ 2 ∂(P i) :=
              integral_congr_ae (hD_eq.symm.mono fun ω hω ↦ by
                change D₀ ω = V i ω - U i ω at hω
                dsimp only; rw [hω])
    rw [measureReal_congr hS_ae]
    have hM_le : ∫ ω, (V i ω - U i ω) ^ 2 ∂(P i) ≤ max (M i) 0 :=
      hM_i.trans (le_max_left _ _)
    calc
      (P i).real S₀ = (ε ^ 2)⁻¹ * (ε ^ 2 * (P i).real S₀) := by field_simp [hε2.ne']
      _ ≤ (ε ^ 2)⁻¹ * max (M i) 0 :=
            mul_le_mul_of_nonneg_left (hint_le.trans hM_le) (by positivity)
  have hlim_rhs : Tendsto (fun i ↦ (ε ^ 2)⁻¹ * max (M i) 0) l (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ (ε ^ 2)⁻¹ * max (M i) 0) l (𝓝 ((ε ^ 2)⁻¹ * max 0 0)) :=
      (hM_lim.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (ε ^ 2)⁻¹
    simpa using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

end SlutskyVaryingSampleSpace

/-! ### 2. Bolthausen–Stein Exchangeable Pair and Quantitative $1$-Wasserstein Normal Bound -/

section BolthausenStein

private lemma uniformOn_univ_prod_map_fst {α β : Type*} [Finite α] [Finite β] [Nonempty β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] :
    (uniformOn (Set.univ : Set (α × β))).map Prod.fst = uniformOn (Set.univ : Set α) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rcases isEmpty_or_nonempty α with hα | hα
  · ext s _; simp [Set.eq_empty_of_isEmpty s]
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    ← Finset.coe_univ (α := α × β), Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply, Finset.card_univ, Fintype.card_prod,
    ← Finset.coe_univ (α := α), Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply, Finset.card_univ]
  have hcard : #(Finset.univ.filter fun p : α × β ↦ p ∈ Prod.fst ⁻¹' s) =
      #(Finset.univ.filter fun a : α ↦ a ∈ s) * Fintype.card β := by
    have : (Finset.univ.filter fun p : α × β ↦ p ∈ Prod.fst ⁻¹' s) =
        (Finset.univ.filter fun a : α ↦ a ∈ s) ×ˢ (Finset.univ : Finset β) := by
      ext ⟨a, b⟩; simp
    rw [this, Finset.card_product, Finset.card_univ]
  rw [hcard, Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

private lemma condExp_comap_fst_uniformOn_univ {α β : Type*} [Finite α] [Fintype β]
    [Nonempty α] [Nonempty β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (f : α × β → ℝ) :
    ((uniformOn (Set.univ : Set (α × β)))[f | MeasurableSpace.comap Prod.fst inferInstance]) =ᵐ[
        uniformOn (Set.univ : Set (α × β))]
      fun p ↦ (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f (p.1, b) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let P : Measure (α × β) := uniformOn (Set.univ : Set (α × β))
  have hm : MeasurableSpace.comap (Prod.fst : α × β → α) inferInstance ≤
      (inferInstance : MeasurableSpace (α × β)) :=
    measurable_fst.comap_le
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let g : α × β → ℝ := fun p ↦ (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f (p.1, b)
  have hf_int : Integrable f P := by
    rw [show P = uniformOn ((Finset.univ : Finset (α × β)) : Set (α × β)) by simp [P]]
    exact Finset.integrable_uniformOn_finset Finset.univ f
  have hg_int : Integrable g P := by
    rw [show P = uniformOn ((Finset.univ : Finset (α × β)) : Set (α × β)) by simp [P]]
    exact Finset.integrable_uniformOn_finset Finset.univ g
  have hgm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : α × β → α) inferInstance] g :=
    (measurable_of_finite (fun a : α ↦ (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f (a, b))).comp
      (Measurable.of_comap_le le_rfl) |>.stronglyMeasurable
  have hsetEq : ∀ s : Set (α × β),
      MeasurableSet[MeasurableSpace.comap (Prod.fst : α × β → α) inferInstance] s → P s < ∞ →
      ∫ p in s, g p ∂P = ∫ p in s, f p ∂P := by
    intro s hs _
    rcases hs with ⟨A, _, rfl⟩
    have hP_int (h : α × β → ℝ) :
        ∫ p in Prod.fst ⁻¹' A, h p ∂P =
          ((Fintype.card α * Fintype.card β : ℕ) : ℝ)⁻¹ *
            ∑ a : α, if a ∈ A then ∑ b : β, h (a, b) else 0 := by
      have hind : (Prod.fst ⁻¹' A).indicator h =
          fun p : α × β ↦ if p.1 ∈ A then h p else 0 := by
        ext p; by_cases hp : p.1 ∈ A <;> simp [hp]
      rw [← integral_indicator (measurable_fst (MeasurableSet.of_discrete (s := A))), hind,
        TauCeti.Probability.integral_uniformOn_univ, Fintype.card_prod, smul_eq_mul,
        Fintype.sum_prod_type]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ A <;> simp [ha]
    rw [hP_int g, hP_int f]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · dsimp only [g]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
    · rfl
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) hsetEq hgm.aestronglyMeasurable).symm

/-- **Bolthausen–Stein exchangeable pair for centered linear permutation statistics**:
on $\Omega_n = \mathrm{Perm}(\mathrm{Fin}\,n) \times \mathrm{Fin}\,n \times \mathrm{Fin}\,n$
equipped with the uniform probability measure and the $\sigma$-algebra generated by the first
coordinate, coupling $W(\sigma, i, j) = \sigma.\mathrm{linearStat}\ a\ b$ with
$W'(\sigma, i, j) = (\sigma \cdot \mathrm{swap}\,i\,j).\mathrm{linearStat}\ a\ b$ yields a
$(2 / n)$-linear Stein exchangeable pair whenever $n \ge 2$ and
$\sum_i a(i) = \sum_j b(j) = 0$. -/
theorem isLinearSteinPair_linearStat_swap {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin n → ℝ} (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0) :
    IsLinearSteinPair
      (MeasurableSpace.comap (Prod.fst : Equiv.Perm (Fin n) × Fin n × Fin n → Equiv.Perm (Fin n))
        inferInstance)
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n)))
      (2 / (n : ℝ))
      (fun ω ↦ ω.1.linearStat a b)
      (fun ω ↦ (ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b) := by
  let Ω := Equiv.Perm (Fin n) × Fin n × Fin n
  let P : Measure Ω := uniformOn (Set.univ : Set Ω)
  let W : Ω → ℝ := fun ω ↦ ω.1.linearStat a b
  let W' : Ω → ℝ := fun ω ↦ (ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hWm : Measurable[MeasurableSpace.comap
      (Prod.fst : Ω → Equiv.Perm (Fin n)) inferInstance] W :=
    (measurable_of_finite (fun σ : Equiv.Perm (Fin n) ↦ σ.linearStat a b)).comp
      (Measurable.of_comap_le le_rfl)
  have hW_int : Integrable W P := by
    rw [show P = uniformOn ((Finset.univ : Finset Ω) : Set Ω) by simp [P]]
    exact Finset.integrable_uniformOn_finset Finset.univ W
  have hW'_int : Integrable W' P := by
    rw [show P = uniformOn ((Finset.univ : Finset Ω) : Set Ω) by simp [P]]
    exact Finset.integrable_uniformOn_finset Finset.univ W'
  have hexch : IsExchangeablePair P W W' := by
    refine isExchangeablePair_iff.mpr ⟨measurable_of_finite W, measurable_of_finite W', ?_⟩
    let Φ : Ω ≃ Ω :=
      { toFun := fun ω ↦ (ω.1 * Equiv.swap ω.2.1 ω.2.2, ω.2)
        invFun := fun ω ↦ (ω.1 * Equiv.swap ω.2.1 ω.2.2, ω.2)
        left_inv := fun ⟨σ, i, j⟩ ↦ by simp [mul_assoc]
        right_inv := fun ⟨σ, i, j⟩ ↦ by simp [mul_assoc] }
    have hΦ : P.map Φ = P := Φ.map_uniformOn_univ
    conv_rhs => rw [← hΦ]
    rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
    congr 1; funext ⟨σ, i, j⟩; simp [W, W', Φ]
  have hreg : P[fun ω ↦ W' ω - W ω | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P]
      fun ω ↦ -(2 / (n : ℝ)) * W ω := by
    filter_upwards [condExp_comap_fst_uniformOn_univ (fun ω : Ω ↦ W' ω - W ω)] with ω hω
    rw [hω]
    have hsum : (∑ p : Fin n × Fin n, (W' (ω.1, p) - W (ω.1, p))) = -2 * (n : ℝ) * W ω := by
      simp_rw [W, W', Equiv.Perm.linearStat_mul_swap_sub]
      rw [Fintype.sum_prod_type]
      have hexp (i j : Fin n) : -(a i - a j) * (b (ω.1 i) - b (ω.1 j)) =
          -(a i * b (ω.1 i)) + a i * b (ω.1 j) + a j * b (ω.1 i) - a j * b (ω.1 j) := by ring
      have hsb : ∑ j : Fin n, b (ω.1 j) = 0 := by rw [Equiv.sum_comp ω.1 b, hb]
      simp_rw [hexp]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hsb, ha, mul_zero, zero_mul, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib]
      rw [← Equiv.Perm.linearStat_def]; ring
    rw [hsum, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp [hn_pos.ne']
  exact isLinearSteinPair_iff.mpr
    ⟨measurable_fst.comap_le, by positivity, hWm, hW_int, hW'_int, hexch, hreg⟩

private lemma condQuadVar_linearStat_eq {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin n → ℝ} (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0)
    (hvar : (((n : ℝ) - 1)⁻¹) * (∑ i, a i ^ 2) * (∑ j, b j ^ 2) = 1) (σ : Equiv.Perm (Fin n)) :
    (1 / (2 * (2 / (n : ℝ)))) * (((Fintype.card (Fin n × Fin n) : ℝ)⁻¹) *
        ∑ p : Fin n × Fin n, ((σ * Equiv.swap p.1 p.2).linearStat a b - σ.linearStat a b) ^ 2) =
      ((n : ℝ) - 1) / (2 * (n : ℝ)) +
        (1 / 2) * (∑ i, a i ^ 2 * b (σ i) ^ 2) + (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hprod_sum : (∑ i, a i ^ 2) * (∑ j, b j ^ 2) = (n : ℝ) - 1 := by
    have h2 : ((n : ℝ) - 1) * (((n : ℝ) - 1)⁻¹ * (∑ i, a i ^ 2) * (∑ j, b j ^ 2)) =
        (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by field_simp [hn1_ne]
    nlinarith
  simp_rw [Equiv.Perm.linearStat_mul_swap_sub]
  rw [Fintype.sum_prod_type]
  have hexp (i j : Fin n) : (-(a i - a j) * (b (σ i) - b (σ j))) ^ 2 =
      a i ^ 2 * b (σ i) ^ 2 + a i ^ 2 * b (σ j) ^ 2 + a j ^ 2 * b (σ i) ^ 2 +
        a j ^ 2 * b (σ j) ^ 2 - 2 * a i ^ 2 * b (σ i) * b (σ j) -
        2 * a j ^ 2 * b (σ i) * b (σ j) - 2 * a i * a j * b (σ i) ^ 2 -
        2 * a i * a j * b (σ j) ^ 2 + 4 * (a i * b (σ i)) * (a j * b (σ j)) := by ring
  have hsum_b : ∑ j : Fin n, b (σ j) = 0 := by rw [Equiv.sum_comp σ b, hb]
  have hsum_b2 : ∑ j : Fin n, b (σ j) ^ 2 = ∑ j : Fin n, b j ^ 2 :=
    Equiv.sum_comp σ (fun j ↦ b j ^ 2)
  have h1 : ∑ i : Fin n, ∑ _j : Fin n, a i ^ 2 * b (σ i) ^ 2 =
      (n : ℝ) * ∑ i : Fin n, a i ^ 2 * b (σ i) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, a i ^ 2 * b (σ j) ^ 2 = (n : ℝ) - 1 := by
    simp_rw [← Finset.mul_sum, hsum_b2, ← Finset.sum_mul, hprod_sum]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, a j ^ 2 * b (σ i) ^ 2 = (n : ℝ) - 1 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hsum_b2, ← Finset.sum_mul, hprod_sum]
  have h4 : ∑ _i : Fin n, ∑ j : Fin n, a j ^ 2 * b (σ j) ^ 2 =
      (n : ℝ) * ∑ i : Fin n, a i ^ 2 * b (σ i) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h5 : ∑ i : Fin n, ∑ j : Fin n, 2 * a i ^ 2 * b (σ i) * b (σ j) = 0 := by
    simp_rw [← Finset.mul_sum, hsum_b, mul_zero, Finset.sum_const_zero]
  have h6 : ∑ i : Fin n, ∑ j : Fin n, 2 * a j ^ 2 * b (σ i) * b (σ j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hr : (∑ i : Fin n, 2 * a j ^ 2 * b (σ i) * b (σ j)) =
        (2 * a j ^ 2 * b (σ j)) * ∑ i : Fin n, b (σ i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hr, hsum_b, mul_zero]
  have h7 : ∑ i : Fin n, ∑ j : Fin n, 2 * a i * a j * b (σ i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hr : (∑ j : Fin n, 2 * a i * a j * b (σ i) ^ 2) =
        (2 * a i * b (σ i) ^ 2) * ∑ j : Fin n, a j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hr, ha, mul_zero]
  have h8 : ∑ i : Fin n, ∑ j : Fin n, 2 * a i * a j * b (σ j) ^ 2 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hr : (∑ i : Fin n, 2 * a i * a j * b (σ j) ^ 2) =
        (2 * a j * b (σ j) ^ 2) * ∑ i : Fin n, a i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hr, ha, mul_zero]
  have h9 : ∑ i : Fin n, ∑ j : Fin n, 4 * (a i * b (σ i)) * (a j * b (σ j)) =
      4 * (σ.linearStat a b) ^ 2 := by
    have hr (i : Fin n) : (∑ j : Fin n, 4 * (a i * b (σ i)) * (a j * b (σ j))) =
        4 * (a i * b (σ i)) * σ.linearStat a b := by
      rw [← Finset.mul_sum, Equiv.Perm.linearStat_def]
    simp_rw [hr, ← Finset.sum_mul, ← Finset.mul_sum, ← Equiv.Perm.linearStat_def]; ring
  have hsum_all : (∑ i : Fin n, ∑ j : Fin n, (-(a i - a j) * (b (σ i) - b (σ j))) ^ 2) =
      2 * ((n : ℝ) - 1) + 2 * (n : ℝ) * (∑ i : Fin n, a i ^ 2 * b (σ i) ^ 2) +
        4 * (σ.linearStat a b) ^ 2 := by
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; ring
  rw [hsum_all, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp [hn_pos.ne']; ring

private lemma integral_abs_sub_le_sqrt_variance_add_abs_mean_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P) (c : ℝ) :
    ∫ ω, |Z ω - c| ∂P ≤ Real.sqrt (variance Z P) + |∫ ω, Z ω ∂P - c| := by
  have hZ1 : Integrable Z P := hZ2.integrable one_le_two
  set μZ : ℝ := ∫ ω, Z ω ∂P
  have hpt (ω : Ω) : |Z ω - c| ≤ |Z ω - μZ| + |μZ - c| := by
    simpa [sub_add_sub_cancel] using abs_add_le (Z ω - μZ) (μZ - c)
  have h1 : ∫ ω, |Z ω - c| ∂P ≤ (∫ ω, |Z ω - μZ| ∂P) + |μZ - c| := by
    calc ∫ ω, |Z ω - c| ∂P
        ≤ ∫ ω, (|Z ω - μZ| + |μZ - c|) ∂P :=
          integral_mono (hZ1.sub (integrable_const c)).abs
            ((hZ1.sub (integrable_const μZ)).abs.add (integrable_const _)) hpt
      _ = (∫ ω, |Z ω - μZ| ∂P) + ∫ _ω, |μZ - c| ∂P :=
          integral_add (hZ1.sub (integrable_const μZ)).abs (integrable_const _)
      _ = (∫ ω, |Z ω - μZ| ∂P) + |μZ - c| := by simp [probReal_univ]
  have hcs : ∫ ω, |Z ω - μZ| ∂P ≤ Real.sqrt (variance Z P) := by
    set s := Real.sqrt (variance Z P)
    have hvar : variance Z P = ∫ ω, (Z ω - μZ) ^ 2 ∂P := variance_eq_integral hZ2.aemeasurable
    by_cases hs0 : s = 0
    · have hae : ∀ᵐ ω ∂P, Z ω = μZ :=
        ae_eq_integral_of_variance_eq_zero hZ2 ((Real.sqrt_eq_zero (variance_nonneg Z P)).mp hs0)
      have hzero : ∫ ω, |Z ω - μZ| ∂P = 0 :=
        (integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω, sub_self, abs_zero])).trans
          (integral_zero Ω ℝ)
      linarith [Real.sqrt_nonneg (variance Z P)]
    · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have hs_sq : s ^ 2 = variance Z P := Real.sq_sqrt (variance_nonneg Z P)
      have hsq_int : Integrable (fun ω ↦ (Z ω - μZ) ^ 2) P :=
        (hZ2.sub (memLp_const μZ)).integrable_sq
      have hpt2 (ω : Ω) : |Z ω - μZ| ≤ (s ^ 2 + (Z ω - μZ) ^ 2) / (2 * s) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : |Z ω - μZ| ^ 2 = (Z ω - μZ) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|Z ω - μZ| - s)]
      calc ∫ ω, |Z ω - μZ| ∂P
          ≤ ∫ ω, (s ^ 2 + (Z ω - μZ) ^ 2) / (2 * s) ∂P :=
            integral_mono (hZ1.sub (integrable_const μZ)).abs
              (((integrable_const (s ^ 2)).add hsq_int).div_const (2 * s)) hpt2
        _ = (s ^ 2 + variance Z P) / (2 * s) := by
            rw [integral_div, integral_add (integrable_const _) hsq_int, integral_const, hvar]
            simp [probReal_univ]
        _ = s := by rw [← hs_sq]; field_simp [hs_pos.ne']; ring
  linarith

private lemma integral_cube_swap_diff_le {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin n → ℝ} (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0)
    (hvar : (((n : ℝ) - 1)⁻¹) * (∑ i, a i ^ 2) * (∑ j, b j ^ 2) = 1)
    {A B : ℝ} (hA : ∀ i, |a i| ≤ A) (hB : ∀ j, |b j| ≤ B) :
    ((n : ℝ) / 4) *
        ∫ ω : Equiv.Perm (Fin n) × Fin n × Fin n,
          |(ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b| ^ 3
          ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))) ≤
      4 * (A * B) := by
  let Ω := Equiv.Perm (Fin n) × Fin n × Fin n
  let P : Measure Ω := uniformOn (Set.univ : Set Ω)
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hpt (ω : Ω) :
      |(ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b| ^ 3 ≤
        4 * (A * B) *
          ((ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b) ^ 2 := by
    have hdiff : |(ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b| ≤
        4 * (A * B) := by
      rw [Equiv.Perm.linearStat_mul_swap_sub, abs_mul, abs_neg]
      have ha2 : |a ω.2.1 - a ω.2.2| ≤ 2 * A := by
        linarith [abs_sub (a ω.2.1) (a ω.2.2), hA ω.2.1, hA ω.2.2]
      have hb2 : |b (ω.1 ω.2.1) - b (ω.1 ω.2.2)| ≤ 2 * B := by
        linarith [abs_sub (b (ω.1 ω.2.1)) (b (ω.1 ω.2.2)), hB (ω.1 ω.2.1), hB (ω.1 ω.2.2)]
      calc |a ω.2.1 - a ω.2.2| * |b (ω.1 ω.2.1) - b (ω.1 ω.2.2)|
          ≤ (2 * A) * (2 * B) := mul_le_mul ha2 hb2 (abs_nonneg _)
            (by linarith [abs_nonneg (a ω.2.1), hA ω.2.1])
        _ = 4 * (A * B) := by ring
    have hsq : |(ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b| ^ 3 =
        |(ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b| *
          ((ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b) ^ 2 := by
      rw [pow_succ', sq_abs]
    rw [hsq]; exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
  have hstein := isLinearSteinPair_linearStat_swap hn ha hb
  have hW_sq : ∫ ω : Ω, (ω.1.linearStat a b) ^ 2 ∂P = 1 := by
    have hmap : P.map Prod.fst = Equiv.Perm.uniformMeasure (Fin n) := by
      rw [Equiv.Perm.uniformMeasure_def]; exact uniformOn_univ_prod_map_fst
    rw [show ∫ ω : Ω, (ω.1.linearStat a b) ^ 2 ∂P =
        ∫ σ : Equiv.Perm (Fin n), (σ.linearStat a b) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) from by
      rw [← hmap, integral_map measurable_fst.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]]
    have hmean : ∫ σ : Equiv.Perm (Fin n), σ.linearStat a b ∂Equiv.Perm.uniformMeasure (Fin n) =
        0 := by rw [Equiv.Perm.integral_linearStat_uniformMeasure, ha, mul_zero, zero_mul]
    have hv := Equiv.Perm.variance_linearStat_uniformMeasure_of_sum_eq_zero
      (α := Fin n) (by simpa using hn) ha hb
    rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hmean] at hv
    simp only [sub_zero, Fintype.card_fin] at hv
    exact hv.trans hvar
  have hsq_eq : ∫ ω : Ω, ((ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b) ^ 2
      ∂P = 4 / (n : ℝ) := by
    rw [hstein.integral_sub_sq_eq (MemLp.of_discrete : MemLp (fun ω : Ω ↦ ω.1.linearStat a b) 2 P),
      hW_sq]
    ring
  have hint1 : Integrable
      (fun ω : Ω ↦ |(ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b| ^ 3) P := by
    rw [show P = uniformOn ((Finset.univ : Finset Ω) : Set Ω) by simp [P]]
    exact Finset.integrable_uniformOn_finset Finset.univ _
  have hint2 : Integrable
      (fun ω : Ω ↦ ((ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b) ^ 2) P := by
    rw [show P = uniformOn ((Finset.univ : Finset Ω) : Set Ω) by simp [P]]
    exact Finset.integrable_uniformOn_finset Finset.univ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    ((n : ℝ) / 4) * ∫ ω : Ω,
        |(ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b| ^ 3 ∂P
      ≤ ((n : ℝ) / 4) * ∫ ω : Ω, 4 * (A * B) *
          ((ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b - ω.1.linearStat a b) ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono hint1 (hint2.const_mul _) hpt) (by positivity)
    _ = ((n : ℝ) / 4) * (4 * (A * B) * (4 / (n : ℝ))) := by rw [integral_const_mul, hsq_eq]
    _ = 4 * (A * B) := by field_simp [hn_pos.ne']

/-- **Bolthausen–Stein quantitative $1$-Wasserstein normal approximation bound** for a standardized
linear permutation statistic: when $n \ge 2$, $\sum_i a(i) = \sum_j b(j) = 0$,
$(n - 1)^{-1} (\sum_i a(i)^2)(\sum_j b(j)^2) = 1$, $|a(i)| \le A$, and $|b(j)| \le B$, the
$1$-Wasserstein distance between the law of `σ.linearStat a b` under `Equiv.Perm.uniformMeasure`
and `gaussianReal 0 1` is at most
$\sqrt{2/\pi} (2 / n + (1 / 2) A B) + 4 A B$. -/
theorem wassersteinEDist_one_linearStat_gaussianReal_le {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin n → ℝ} (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0)
    (hvar : (((n : ℝ) - 1)⁻¹) * (∑ i, a i ^ 2) * (∑ j, b j ^ 2) = 1)
    {A B : ℝ} (hA : ∀ i, |a i| ≤ A) (hB : ∀ j, |b j| ≤ B) :
    TauCeti.wassersteinEDist 1
        ((Equiv.Perm.uniformMeasure (Fin n)).map (fun σ : Equiv.Perm (Fin n) ↦ σ.linearStat a b))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (2 / (n : ℝ) + (1 / 2) * (A * B)) +
        4 * (A * B)) := by
  let Ω := Equiv.Perm (Fin n) × Fin n × Fin n
  let P : Measure Ω := uniformOn (Set.univ : Set Ω)
  let W : Ω → ℝ := fun ω ↦ ω.1.linearStat a b
  let W' : Ω → ℝ := fun ω ↦ (ω.1 * Equiv.swap ω.2.1 ω.2.2).linearStat a b
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hP_fst : P.map Prod.fst = Equiv.Perm.uniformMeasure (Fin n) := by
    rw [Equiv.Perm.uniformMeasure_def]; exact uniformOn_univ_prod_map_fst
  have hPW : P.map W = (Equiv.Perm.uniformMeasure (Fin n)).map
      (fun σ : Equiv.Perm (Fin n) ↦ σ.linearStat a b) := by
    rw [← hP_fst, Measure.map_map (measurable_of_finite _) measurable_fst]; rfl
  rw [← hPW]
  have hstein := isLinearSteinPair_linearStat_swap hn ha hb
  refine (hstein.wassersteinEDist_map_gaussianReal_le (MemLp.of_discrete : MemLp W 3 P)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hcoeff : 1 / (2 * (2 / (n : ℝ))) = (n : ℝ) / 4 := by field_simp [hn_ne]; ring
  have hcube : (1 / (2 * (2 / (n : ℝ)))) * ∫ ω : Ω, |W' ω - W ω| ^ 3 ∂P ≤ 4 * (A * B) := by
    rw [hcoeff]; exact integral_cube_swap_diff_le hn ha hb hvar hA hB
  set V : Ω → ℝ := fun ω ↦ (1 / (2 * (2 / (n : ℝ)))) *
    (P[fun y ↦ (W' y - W y) ^ 2 | MeasurableSpace.comap Prod.fst inferInstance]) ω
  have hV_ae : V =ᵐ[P] fun ω : Ω ↦
      ((n : ℝ) - 1) / (2 * (n : ℝ)) +
        (1 / 2) * (ω.1.linearStat (fun i ↦ a i ^ 2) (fun j ↦ b j ^ 2)) +
        (1 / (n : ℝ)) * (W ω) ^ 2 := by
    filter_upwards [condExp_comap_fst_uniformOn_univ (fun y : Ω ↦ (W' y - W y) ^ 2)] with ω hω
    dsimp only [V]
    rw [hω, condQuadVar_linearStat_eq hn ha hb hvar ω.1]; rfl
  have h1V_eq : ∫ ω, |1 - V ω| ∂P =
      ∫ σ : Equiv.Perm (Fin n),
        |1 - (((n : ℝ) - 1) / (2 * (n : ℝ)) +
          (1 / 2) * (σ.linearStat (fun i ↦ a i ^ 2) (fun j ↦ b j ^ 2)) +
          (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2)| ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [integral_congr_ae (hV_ae.mono fun ω hω ↦ by rw [hω]), ← hP_fst,
      integral_map measurable_fst.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  have h1V_bound : ∫ ω, |1 - V ω| ∂P ≤ 2 / (n : ℝ) + (1 / 2) * (A * B) := by
    rw [h1V_eq]
    let Q : Equiv.Perm (Fin n) → ℝ := fun σ ↦ σ.linearStat (fun i ↦ a i ^ 2) (fun j ↦ b j ^ 2)
    have hprod_sum : (∑ i, a i ^ 2) * (∑ j, b j ^ 2) = (n : ℝ) - 1 := by
      have h2 : ((n : ℝ) - 1) * (((n : ℝ) - 1)⁻¹ * (∑ i, a i ^ 2) * (∑ j, b j ^ 2)) =
          (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by field_simp [hn1_pos.ne']
      nlinarith
    have hpt (σ : Equiv.Perm (Fin n)) :
        |1 - (((n : ℝ) - 1) / (2 * (n : ℝ)) + (1 / 2) * Q σ +
            (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2)| ≤
          (1 / 2) * |Q σ - ((n : ℝ) - 1) / (n : ℝ)| +
            (1 / (n : ℝ)) + (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2 := by
      have hrew : 1 - (((n : ℝ) - 1) / (2 * (n : ℝ)) + (1 / 2) * Q σ +
          (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2) =
          -((1 / 2) * (Q σ - ((n : ℝ) - 1) / (n : ℝ))) +
            (1 / (n : ℝ) - (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2) := by
        field_simp [hn_ne]; ring
      rw [hrew]
      have h1 := abs_add_le (-((1 / 2) * (Q σ - ((n : ℝ) - 1) / (n : ℝ))))
        (1 / (n : ℝ) - (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2)
      have h2 : |-((1 / 2) * (Q σ - ((n : ℝ) - 1) / (n : ℝ)))| =
          (1 / 2) * |Q σ - ((n : ℝ) - 1) / (n : ℝ)| := by
        rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
      have h3 : |1 / (n : ℝ) - (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2| ≤
          1 / (n : ℝ) + (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
      linarith
    have hmeanQ : ∫ σ, Q σ ∂Equiv.Perm.uniformMeasure (Fin n) = ((n : ℝ) - 1) / (n : ℝ) := by
      dsimp only [Q]
      rw [Equiv.Perm.integral_linearStat_uniformMeasure, Fintype.card_fin, mul_assoc, hprod_sum,
        inv_mul_eq_div]
    have hvarQ_le : variance Q (Equiv.Perm.uniformMeasure (Fin n)) ≤ (A * B) ^ 2 := by
      dsimp only [Q]
      rw [Equiv.Perm.variance_linearStat_uniformMeasure_uncentered (by simpa using hn),
        Fintype.card_fin]
      have hsum_a4 : ∑ i, (a i ^ 2) ^ 2 ≤ A ^ 2 * ∑ i, a i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hai : a i ^ 2 ≤ A ^ 2 := by
          rw [← sq_abs (a i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hA i) 2
        nlinarith [sq_nonneg (a i)]
      have hsum_b4 : ∑ j, (b j ^ 2) ^ 2 ≤ B ^ 2 * ∑ j, b j ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hbj : b j ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs (b j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hB j) 2
        nlinarith [sq_nonneg (b j)]
      have hfb_nn : 0 ≤ (n : ℝ) * ∑ j, (b j ^ 2) ^ 2 - (∑ j, b j ^ 2) ^ 2 := by
        have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (b i ^ 2 - b j ^ 2) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hid : (∑ i : Fin n, ∑ j : Fin n, (b i ^ 2 - b j ^ 2) ^ 2) =
            2 * ((n : ℝ) * ∑ j, (b j ^ 2) ^ 2 - (∑ j, b j ^ 2) ^ 2) := by
          have hexp (i j : Fin n) : (b i ^ 2 - b j ^ 2) ^ 2 =
              (b i ^ 2) ^ 2 - 2 * (b i ^ 2 * b j ^ 2) + (b j ^ 2) ^ 2 := by ring
          simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        linarith
      have hmul_le : ((n : ℝ) * ∑ i, (a i ^ 2) ^ 2 - (∑ i, a i ^ 2) ^ 2) *
            ((n : ℝ) * ∑ j, (b j ^ 2) ^ 2 - (∑ j, b j ^ 2) ^ 2) ≤
          ((n : ℝ) * (A ^ 2 * ∑ i, a i ^ 2)) * ((n : ℝ) * (B ^ 2 * ∑ j, b j ^ 2)) :=
        mul_le_mul (by nlinarith [sq_nonneg (∑ i : Fin n, a i ^ 2)])
          (by nlinarith [sq_nonneg (∑ j : Fin n, b j ^ 2)]) hfb_nn (by positivity)
      calc
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1))⁻¹ *
            ((n : ℝ) * ∑ i, (a i ^ 2) ^ 2 - (∑ i, a i ^ 2) ^ 2) *
            ((n : ℝ) * ∑ j, (b j ^ 2) ^ 2 - (∑ j, b j ^ 2) ^ 2)
          = ((n : ℝ) ^ 2 * ((n : ℝ) - 1))⁻¹ *
              (((n : ℝ) * ∑ i, (a i ^ 2) ^ 2 - (∑ i, a i ^ 2) ^ 2) *
                ((n : ℝ) * ∑ j, (b j ^ 2) ^ 2 - (∑ j, b j ^ 2) ^ 2)) := by ring
        _ ≤ ((n : ℝ) ^ 2 * ((n : ℝ) - 1))⁻¹ *
              (((n : ℝ) * (A ^ 2 * ∑ i, a i ^ 2)) * ((n : ℝ) * (B ^ 2 * ∑ j, b j ^ 2))) :=
            mul_le_mul_of_nonneg_left hmul_le (by positivity)
        _ = (A * B) ^ 2 := by
            have hstep : ((n : ℝ) * (A ^ 2 * ∑ i, a i ^ 2)) * ((n : ℝ) * (B ^ 2 * ∑ j, b j ^ 2)) =
                (n : ℝ) ^ 2 * ((n : ℝ) - 1) * (A * B) ^ 2 := by
              calc
                ((n : ℝ) * (A ^ 2 * ∑ i, a i ^ 2)) * ((n : ℝ) * (B ^ 2 * ∑ j, b j ^ 2))
                  = (n : ℝ) ^ 2 * ((∑ i, a i ^ 2) * (∑ j, b j ^ 2)) * (A * B) ^ 2 := by ring
                _ = (n : ℝ) ^ 2 * ((n : ℝ) - 1) * (A * B) ^ 2 := by rw [hprod_sum]
            rw [hstep]; field_simp [hn_ne, hn1_pos.ne']
    have hAB_nn : 0 ≤ A * B := mul_nonneg ((abs_nonneg _).trans (hA ⟨0, by omega⟩))
      ((abs_nonneg _).trans (hB ⟨0, by omega⟩))
    have hQ_int : ∫ σ, |Q σ - ((n : ℝ) - 1) / (n : ℝ)| ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        A * B := by
      have hcs := integral_abs_sub_le_sqrt_variance_add_abs_mean_sub
        (P := Equiv.Perm.uniformMeasure (Fin n)) (MemLp.of_discrete : MemLp Q 2 _)
        (((n : ℝ) - 1) / (n : ℝ))
      rw [hmeanQ, sub_self, abs_zero, add_zero] at hcs
      exact hcs.trans ((Real.sqrt_le_sqrt hvarQ_le).trans_eq (Real.sqrt_sq hAB_nn))
    have hW_sq : ∫ σ : Equiv.Perm (Fin n), (σ.linearStat a b) ^ 2
        ∂Equiv.Perm.uniformMeasure (Fin n) = 1 := by
      have hmean : ∫ σ : Equiv.Perm (Fin n), σ.linearStat a b
          ∂Equiv.Perm.uniformMeasure (Fin n) = 0 := by
        rw [Equiv.Perm.integral_linearStat_uniformMeasure, ha, mul_zero, zero_mul]
      have hv := Equiv.Perm.variance_linearStat_uniformMeasure_of_sum_eq_zero
        (α := Fin n) (by simpa using hn) ha hb
      rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hmean] at hv
      simp only [sub_zero, Fintype.card_fin] at hv
      exact hv.trans hvar
    calc
      ∫ σ : Equiv.Perm (Fin n),
          |1 - (((n : ℝ) - 1) / (2 * (n : ℝ)) + (1 / 2) * Q σ +
            (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2)| ∂Equiv.Perm.uniformMeasure (Fin n)
        ≤ ∫ σ : Equiv.Perm (Fin n),
            ((1 / 2) * |Q σ - ((n : ℝ) - 1) / (n : ℝ)| +
              1 / (n : ℝ) + (1 / (n : ℝ)) * (σ.linearStat a b) ^ 2)
            ∂Equiv.Perm.uniformMeasure (Fin n) :=
          integral_mono (Equiv.Perm.integrable_uniformMeasure _)
            (Equiv.Perm.integrable_uniformMeasure _) hpt
      _ = (1 / 2) * (∫ σ, |Q σ - ((n : ℝ) - 1) / (n : ℝ)| ∂Equiv.Perm.uniformMeasure (Fin n)) +
            1 / (n : ℝ) + (1 / (n : ℝ)) *
              ∫ σ : Equiv.Perm (Fin n), (σ.linearStat a b) ^ 2
              ∂Equiv.Perm.uniformMeasure (Fin n) := by
          rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _),
            integral_add (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _),
            integral_const_mul, integral_const_mul, integral_const]
          simp [probReal_univ]
      _ ≤ (1 / 2) * (A * B) + 1 / (n : ℝ) + (1 / (n : ℝ)) * 1 := by rw [hW_sq]; linarith
      _ = 2 / (n : ℝ) + (1 / 2) * (A * B) := by ring
  exact add_le_add (mul_le_mul_of_nonneg_left h1V_bound (Real.sqrt_nonneg _)) hcube

end BolthausenStein

/-! ### 3. Hoeffding's Combinatorial Central Limit Theorem, Rescaled Corollary, and Sharpness -/

section CombinatorialCLT

private lemma tendsto_probabilityMeasure_of_tendsto_wassersteinEDist_one
    {ι X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι}
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hW : Tendsto (fun i ↦ TauCeti.wassersteinEDist 1 (μ i) ν) l (𝓝 0)) :
    Tendsto (fun i ↦ (μ i).toProbabilityMeasure) l (𝓝 ν.toProbabilityMeasure) := by
  let f : ι → LevyProkhorov (ProbabilityMeasure X) :=
    fun i ↦ LevyProkhorov.ofMeasure (μ i).toProbabilityMeasure
  suffices Tendsto f l (𝓝 (LevyProkhorov.ofMeasure ν.toProbabilityMeasure)) from
    (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp this
  rw [Metric.tendsto_nhds]
  intro ε hε
  set r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  have hr2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal r * ENNReal.ofReal r :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr_pos).ne' (ENNReal.ofReal_pos.mpr hr_pos).ne'
  filter_upwards [hW.eventually (Iio_mem_nhds hr2_pos)] with i hi
  have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
    measurable_edist le_rfl hi
  rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLP).trans_lt
    (by simpa only [ENNReal.toReal_ofReal hr_pos.le] using half_lt_self hε)

private lemma two_le_of_sum_sq_sub_mean_pos {n : ℕ} {u : Fin n → ℝ}
    (hpos : 0 < ∑ i : Fin n, (u i - (n : ℝ)⁻¹ * ∑ k, u k) ^ 2) : 2 ≤ n := by
  by_contra hlt
  interval_cases n <;> simp at hpos

/-- **Hoeffding's combinatorial central limit theorem (dominating-sequence form)**: for triangular
weight arrays $a_n, b_n : \mathrm{Fin}\,n \to \mathbb{R}$ whose centered sums of squares are
eventually positive and whose pairwise squared centered weights are dominated by a vanishing
multiple $\delta_n \to 0$ of the exact variance
$(n - 1)^{-1} (\sum_k (a_n(k) - \bar{a}_n)^2)(\sum_k (b_n(k) - \bar{b}_n)^2)$, the standardized
linear permutation statistics converge in distribution under `Equiv.Perm.uniformMeasure (Fin n)`
to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_linearStat_std_gaussianReal_of_le
    {a b : ∀ n, Fin n → ℝ}
    (hpos_a : ∀ᶠ n in atTop, 0 < ∑ i : Fin n, (a n i - (n : ℝ)⁻¹ * ∑ k, a n k) ^ 2)
    (hpos_b : ∀ᶠ n in atTop, 0 < ∑ j : Fin n, (b n j - (n : ℝ)⁻¹ * ∑ k, b n k) ^ 2)
    (hlind : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ i j : Fin n,
      (a n i - (n : ℝ)⁻¹ * ∑ k, a n k) ^ 2 * (b n j - (n : ℝ)⁻¹ * ∑ k, b n k) ^ 2 ≤
        δ n * (((n : ℝ) - 1)⁻¹ * (∑ k, (a n k - (n : ℝ)⁻¹ * ∑ l, a n l) ^ 2) *
          (∑ k, (b n k - (n : ℝ)⁻¹ * ∑ l, b n l) ^ 2))) :
    TendstoInDistribution
      (fun n (σ : Equiv.Perm (Fin n)) ↦
        (σ.linearStat (a n) (b n) - (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j)) /
          Real.sqrt (variance
            (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (a n) (b n))
            (Equiv.Perm.uniformMeasure (Fin n))))
      atTop (id : ℝ → ℝ) (fun n ↦ Equiv.Perm.uniformMeasure (Fin n)) (gaussianReal 0 1) := by
  obtain ⟨δ, hδ_lim, hδ_ev⟩ := hlind
  set Z : ∀ n, Equiv.Perm (Fin n) → ℝ := fun n σ ↦
    (σ.linearStat (a n) (b n) - (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j)) /
      Real.sqrt (variance (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (a n) (b n))
        (Equiv.Perm.uniformMeasure (Fin n)))
  refine ⟨fun n ↦ (measurable_of_finite (Z n)).aemeasurable, aemeasurable_id, ?_⟩
  have hlim_prob : Tendsto
      (fun n ↦ ((Equiv.Perm.uniformMeasure (Fin n)).map (Z n)).toProbabilityMeasure)
      atTop (𝓝 ((gaussianReal 0 1).map (id : ℝ → ℝ)).toProbabilityMeasure) := by
    have hid_map : ((gaussianReal 0 1).map (id : ℝ → ℝ)).toProbabilityMeasure =
        (gaussianReal 0 1).toProbabilityMeasure := by
      apply (Measure.toProbabilityMeasure_inj _ _).mpr
      exact Measure.map_id
    rw [hid_map]
    apply tendsto_probabilityMeasure_of_tendsto_wassersteinEDist_one
    set B : ℕ → ℝ := fun n ↦
      Real.sqrt (2 / Real.pi) * (2 / (n : ℝ) + (1 / 2) * Real.sqrt (max (δ n) 0)) +
        4 * Real.sqrt (max (δ n) 0)
    have hsqrt_δ : Tendsto (fun n ↦ Real.sqrt (max (δ n) 0)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ max (δ n) 0) atTop (𝓝 (max 0 0)) :=
        hδ_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
      rw [max_self] at h0
      have hc := (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Real.sqrt_zero] at hc
      exact hc
    have h2n : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (2 / Real.pi) *
          (2 / (n : ℝ) + (1 / 2) * Real.sqrt (max (δ n) 0)) + 4 * Real.sqrt (max (δ n) 0))
          atTop (𝓝 (Real.sqrt (2 / Real.pi) * (0 + (1 / 2) * 0) + 4 * 0)) :=
        ((h2n.add (hsqrt_δ.const_mul (1 / 2))).const_mul (Real.sqrt (2 / Real.pi))).add
          (hsqrt_δ.const_mul 4)
      simpa [B] using h1
    have hB_ennreal : Tendsto (fun n ↦ ENNReal.ofReal (B n)) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hB_lim
      rw [ENNReal.ofReal_zero] at hc
      exact hc
    have hW_ev : ∀ᶠ n in atTop,
        TauCeti.wassersteinEDist 1 ((Equiv.Perm.uniformMeasure (Fin n)).map (Z n))
          (gaussianReal 0 1) ≤ ENNReal.ofReal (B n) := by
      filter_upwards [hpos_a, hpos_b, hδ_ev] with n ha_pos hb_pos hδn
      have hn2 : 2 ≤ n := two_le_of_sum_sq_sub_mean_pos ha_pos
      have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
        linarith
      let a' : Fin n → ℝ := fun i ↦ a n i - (n : ℝ)⁻¹ * ∑ k, a n k
      let b' : Fin n → ℝ := fun j ↦ b n j - (n : ℝ)⁻¹ * ∑ k, b n k
      set SA : ℝ := ∑ i, a' i ^ 2
      set SB : ℝ := ∑ j, b' j ^ 2
      set vn : ℝ := variance (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (a n) (b n))
        (Equiv.Perm.uniformMeasure (Fin n))
      have hvn_eq : vn = ((n : ℝ) - 1)⁻¹ * SA * SB := by
        have hv := Equiv.Perm.variance_linearStat_uniformMeasure
          (α := Fin n) (by simpa using hn2) (a n) (b n)
        simpa [vn, SA, SB, a', b', Fintype.card_fin] using hv
      have hvn_pos : 0 < vn := by
        rw [hvn_eq]
        exact mul_pos (mul_pos (inv_pos.mpr hn1_pos) ha_pos) hb_pos
      set sA : ℝ := Real.sqrt SA
      set sB : ℝ := Real.sqrt (((n : ℝ) - 1)⁻¹ * SB)
      have hsA_pos : 0 < sA := Real.sqrt_pos.mpr ha_pos
      have hsB_pos : 0 < sB := Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hn1_pos) hb_pos)
      have hsAB : sA * sB = Real.sqrt vn := by
        rw [← Real.sqrt_mul ha_pos.le, hvn_eq]
        congr 1; ring
      let α_w : Fin n → ℝ := fun i ↦ a' i / sA
      let β_w : Fin n → ℝ := fun j ↦ b' j / sB
      have hZ_eq : Z n = fun σ : Equiv.Perm (Fin n) ↦ σ.linearStat α_w β_w := by
        funext σ
        have hsub := Equiv.Perm.linearStat_sub_mean (a n) (b n) σ
        simp only [Fintype.card_fin] at hsub
        dsimp only [Z, α_w, β_w]
        rw [← hsAB, ← hsub, Equiv.Perm.linearStat_def, Equiv.Perm.linearStat_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a', b']
        ring
      have hsum_zero (v : Fin n → ℝ) : ∑ i, (v i - (n : ℝ)⁻¹ * ∑ k, v k) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]
      have hα_sum : ∑ i, α_w i = 0 := by
        dsimp only [α_w, a']
        rw [← Finset.sum_div, hsum_zero (a n), zero_div]
      have hβ_sum : ∑ j, β_w j = 0 := by
        dsimp only [β_w, b']
        rw [← Finset.sum_div, hsum_zero (b n), zero_div]
      have hαβ_var : (((n : ℝ) - 1)⁻¹) * (∑ i, α_w i ^ 2) * (∑ j, β_w j ^ 2) = 1 := by
        have hα2 : ∑ i, α_w i ^ 2 = 1 := by
          have h1 : (∑ i, α_w i ^ 2) = SA / sA ^ 2 := by
            dsimp only [α_w, SA]; simp_rw [div_pow]; rw [← Finset.sum_div]
          rw [h1, Real.sq_sqrt ha_pos.le, div_self ha_pos.ne']
        have hβ2 : ∑ j, β_w j ^ 2 = (n : ℝ) - 1 := by
          have h1 : (∑ j, β_w j ^ 2) = SB / sB ^ 2 := by
            dsimp only [β_w, SB]; simp_rw [div_pow]; rw [← Finset.sum_div]
          rw [h1, Real.sq_sqrt (mul_pos (inv_pos.mpr hn1_pos) hb_pos).le]
          field_simp [hn1_pos.ne', hb_pos.ne']
        rw [hα2, hβ2, mul_one, inv_mul_cancel₀ hn1_pos.ne']
      let MA : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ a' i ^ 2
      let MB : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ b' j ^ 2
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ a' i ^ 2)
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ b' j ^ 2)
      set Abnd : ℝ := Real.sqrt MA / sA
      set Bbnd : ℝ := Real.sqrt MB / sB
      have hα_bdd : ∀ i, |α_w i| ≤ Abnd := fun i ↦ by
        dsimp only [α_w, Abnd]
        rw [abs_div, abs_of_pos hsA_pos, ← Real.sqrt_sq_eq_abs]
        exact div_le_div_of_nonneg_right
          (Real.sqrt_le_sqrt (Finset.le_sup' (fun k ↦ a' k ^ 2) (Finset.mem_univ i))) hsA_pos.le
      have hβ_bdd : ∀ j, |β_w j| ≤ Bbnd := fun j ↦ by
        dsimp only [β_w, Bbnd]
        rw [abs_div, abs_of_pos hsB_pos, ← Real.sqrt_sq_eq_abs]
        exact div_le_div_of_nonneg_right
          (Real.sqrt_le_sqrt (Finset.le_sup' (fun k ↦ b' k ^ 2) (Finset.mem_univ j))) hsB_pos.le
      have hAB_le : Abnd * Bbnd ≤ Real.sqrt (max (δ n) 0) := by
        have hprod_le : MA * MB ≤ max (δ n) 0 * vn := by
          dsimp only [MA, MB]
          rw [hi₀, hj₀, hvn_eq]
          exact (hδn i₀ j₀).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by rw [← hvn_eq]; exact hvn_pos.le))
        have hMA_nn : 0 ≤ MA := by dsimp only [MA]; rw [hi₀]; exact sq_nonneg _
        calc
          Abnd * Bbnd = (Real.sqrt MA * Real.sqrt MB) / (sA * sB) := div_mul_div_comm _ _ _ _
          _ = Real.sqrt (MA * MB) / Real.sqrt vn := by rw [← Real.sqrt_mul hMA_nn, hsAB]
          _ ≤ Real.sqrt (max (δ n) 0 * vn) / Real.sqrt vn :=
                div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hprod_le) (Real.sqrt_nonneg _)
          _ = (Real.sqrt (max (δ n) 0) * Real.sqrt vn) / Real.sqrt vn := by
                rw [Real.sqrt_mul (le_max_right _ _)]
          _ = Real.sqrt (max (δ n) 0) :=
                mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hvn_pos).ne'
      rw [hZ_eq]
      refine (wassersteinEDist_one_linearStat_gaussianReal_le hn2 hα_sum hβ_sum hαβ_var
        hα_bdd hβ_bdd).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [B]
      have hrt : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
      nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_ennreal
      (Eventually.of_forall fun _ ↦ bot_le) hW_ev
  exact hlim_prob

/-- **Hoeffding's combinatorial central limit theorem (max-to-sum ratio form)**: if the centered
sums of squares of $a_n, b_n : \mathrm{Fin}\,n \to \mathbb{R}$ are eventually positive and
Hoeffding's max-to-sum ratio
$\frac{(\sup_i (a_n(i) - \bar{a}_n)^2)(\sup_j (b_n(j) - \bar{b}_n)^2)}
{(n - 1)^{-1} (\sum_k (a_n(k) - \bar{a}_n)^2)(\sum_k (b_n(k) - \bar{b}_n)^2)}$
tends to $0$ as $n \to \infty$, then the standardized linear permutation statistics converge in
distribution under `Equiv.Perm.uniformMeasure (Fin n)` to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_linearStat_std_gaussianReal
    {a b : ∀ n, Fin n → ℝ}
    (hpos_a : ∀ᶠ n in atTop, 0 < ∑ i : Fin n, (a n i - (n : ℝ)⁻¹ * ∑ k, a n k) ^ 2)
    (hpos_b : ∀ᶠ n in atTop, 0 < ∑ j : Fin n, (b n j - (n : ℝ)⁻¹ * ∑ k, b n k) ^ 2)
    (hratio : Tendsto
      (fun n ↦
        ((⨆ i : Fin n, (a n i - (n : ℝ)⁻¹ * ∑ k, a n k) ^ 2) *
          (⨆ j : Fin n, (b n j - (n : ℝ)⁻¹ * ∑ k, b n k) ^ 2)) /
          (((n : ℝ) - 1)⁻¹ * (∑ k, (a n k - (n : ℝ)⁻¹ * ∑ l, a n l) ^ 2) *
            (∑ k, (b n k - (n : ℝ)⁻¹ * ∑ l, b n l) ^ 2)))
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n (σ : Equiv.Perm (Fin n)) ↦
        (σ.linearStat (a n) (b n) - (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j)) /
          Real.sqrt (variance
            (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (a n) (b n))
            (Equiv.Perm.uniformMeasure (Fin n))))
      atTop (id : ℝ → ℝ) (fun n ↦ Equiv.Perm.uniformMeasure (Fin n)) (gaussianReal 0 1) := by
  refine tendstoInDistribution_linearStat_std_gaussianReal_of_le hpos_a hpos_b ⟨_, hratio, ?_⟩
  filter_upwards [hpos_a, hpos_b] with n ha_pos hb_pos i j
  have hn2 : 2 ≤ n := two_le_of_sum_sq_sub_mean_pos ha_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    linarith
  have hden_pos : 0 < ((n : ℝ) - 1)⁻¹ * (∑ k, (a n k - (n : ℝ)⁻¹ * ∑ l, a n l) ^ 2) *
      (∑ k, (b n k - (n : ℝ)⁻¹ * ∑ l, b n l) ^ 2) :=
    mul_pos (mul_pos (inv_pos.mpr hn1_pos) ha_pos) hb_pos
  rw [div_mul_cancel₀ _ hden_pos.ne']
  have hai := le_ciSup (f := fun k : Fin n ↦ (a n k - (n : ℝ)⁻¹ * ∑ l, a n l) ^ 2)
    (Finite.bddAbove_range _) i
  have hbj := le_ciSup (f := fun k : Fin n ↦ (b n k - (n : ℝ)⁻¹ * ∑ l, b n l) ^ 2)
    (Finite.bddAbove_range _) j
  exact mul_le_mul hai hbj (sq_nonneg _) ((sq_nonneg _).trans hai)

/-- **Rescaled Hoeffding combinatorial central limit theorem on arbitrary probability spaces**:
given weight arrays $a_n, b_n : \mathrm{Fin}\,n \to \mathbb{R}$ satisfying Hoeffding's conditions,
almost-everywhere measurable random permutations $\pi_n : \Omega_n \to
\mathrm{Perm}(\mathrm{Fin}\,n)$ eventually distributed as `Equiv.Perm.uniformMeasure (Fin n)` under
$P_n$, and eventually positive rescaling factors $s_n > 0$ such that
$s_n^2\,\mathrm{Var}(L_{a_n, b_n}) \to v \in \mathbb{R}_{\ge 0}$, the rescaled centered statistics
$s_n\bigl(L_{a_n, b_n}(\pi_n) - n^{-1}(\sum_i a_n(i))(\sum_j b_n(j))\bigr)$ converge in
distribution to `gaussianReal 0 v`. -/
theorem tendstoInDistribution_mul_linearStat_sub_gaussianReal
    {a b : ∀ n, Fin n → ℝ}
    (hpos_a : ∀ᶠ n in atTop, 0 < ∑ i : Fin n, (a n i - (n : ℝ)⁻¹ * ∑ k, a n k) ^ 2)
    (hpos_b : ∀ᶠ n in atTop, 0 < ∑ j : Fin n, (b n j - (n : ℝ)⁻¹ * ∑ k, b n k) ^ 2)
    (hlind : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ i j : Fin n,
      (a n i - (n : ℝ)⁻¹ * ∑ k, a n k) ^ 2 * (b n j - (n : ℝ)⁻¹ * ∑ k, b n k) ^ 2 ≤
        δ n * (((n : ℝ) - 1)⁻¹ * (∑ k, (a n k - (n : ℝ)⁻¹ * ∑ l, a n l) ^ 2) *
          (∑ k, (b n k - (n : ℝ)⁻¹ * ∑ l, b n l) ^ 2)))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {π : ∀ n, Ω n → Equiv.Perm (Fin n)} (hπ_meas : ∀ n, AEMeasurable (π n) (P n))
    (hπ_law : ∀ᶠ n in atTop, HasLaw (π n) (Equiv.Perm.uniformMeasure (Fin n)) (P n))
    {s : ℕ → ℝ} (hs_pos : ∀ᶠ n in atTop, 0 < s n) {v : ℝ≥0}
    (hvar : Tendsto
      (fun n ↦ (s n) ^ 2 * variance
        (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (a n) (b n))
        (Equiv.Perm.uniformMeasure (Fin n)))
      atTop (𝓝 (v : ℝ))) :
    TendstoInDistribution
      (fun n ω ↦ s n * ((π n ω).linearStat (a n) (b n) -
        (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j)))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 v) := by
  set vn : ℕ → ℝ := fun n ↦ variance
    (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (a n) (b n))
    (Equiv.Perm.uniformMeasure (Fin n))
  set σn : ℕ → ℝ := fun n ↦ Real.sqrt (vn n)
  let Zperm : ∀ n, Equiv.Perm (Fin n) → ℝ := fun n τ ↦
    (τ.linearStat (a n) (b n) - (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j)) / σn n
  have hZperm : TendstoInDistribution Zperm atTop (id : ℝ → ℝ)
      (fun n ↦ Equiv.Perm.uniformMeasure (Fin n)) (gaussianReal 0 1) :=
    tendstoInDistribution_linearStat_std_gaussianReal_of_le hpos_a hpos_b hlind
  let U₀ : ∀ n, Ω n → ℝ := fun n ω ↦ Zperm n (π n ω)
  have hU₀_meas : ∀ n, AEMeasurable (U₀ n) (P n) :=
    fun n ↦ (measurable_of_finite (Zperm n)).comp_aemeasurable (hπ_meas n)
  have hU₀ : TendstoInDistribution U₀ atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
    refine ⟨hU₀_meas, aemeasurable_id, hZperm.tendsto.congr' ?_⟩
    filter_upwards [hπ_law] with n hlaw
    have hmap : (P n).map (U₀ n) = (Equiv.Perm.uniformMeasure (Fin n)).map (Zperm n) := by
      have hm : AEMeasurable (Zperm n) ((P n).map (π n)) := by
        rw [hlaw.map_eq]; exact (measurable_of_finite _).aemeasurable
      rw [← hlaw.map_eq, AEMeasurable.map_map_of_aemeasurable hm (hπ_meas n)]
      rfl
    exact ProbabilityMeasure.toMeasure_injective hmap.symm
  let U : ∀ n, Ω n → ℝ := fun n ↦ (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x) ∘ U₀ n
  have hU : TendstoInDistribution U atTop (id : ℝ → ℝ) P (gaussianReal 0 v) := by
    have hcomp := hU₀.continuous_comp (g := fun x : ℝ ↦ Real.sqrt (v : ℝ) * x)
      (continuous_const.mul continuous_id)
    have hgauss : ((gaussianReal 0 1).map ((fun x : ℝ ↦ Real.sqrt (v : ℝ) * x) ∘ id)) =
        (gaussianReal 0 v).map (id : ℝ → ℝ) := by
      rw [Function.comp_id, Measure.map_id, gaussianReal_map_const_mul (Real.sqrt (v : ℝ))]
      congr 1
      · ring
      · ext; simp [Real.sq_sqrt v.coe_nonneg]
    refine ⟨hcomp.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hlim := hcomp.tendsto
    have heq_target : ((gaussianReal 0 1).map
        ((fun x : ℝ ↦ Real.sqrt (v : ℝ) * x) ∘ id)).toProbabilityMeasure =
        ((gaussianReal 0 v).map (id : ℝ → ℝ)).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective hgauss
    exact hlim.trans (le_of_eq (congrArg nhds heq_target))
  let V : ∀ n, Ω n → ℝ := fun n ω ↦
    s n * ((π n ω).linearStat (a n) (b n) - (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j))
  have hV_meas : ∀ n, AEMeasurable (V n) (P n) := fun n ↦ by
    have hm : Measurable (fun τ : Equiv.Perm (Fin n) ↦
        s n * (τ.linearStat (a n) (b n) - (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j))) :=
      measurable_of_finite _
    exact hm.comp_aemeasurable (hπ_meas n)
  have hDiff_int : ∀ n, Integrable (fun ω ↦ (V n ω - U n ω) ^ 2) (P n) := fun n ↦ by
    let g : Equiv.Perm (Fin n) → ℝ := fun τ ↦
      (s n * (τ.linearStat (a n) (b n) - (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j)) -
        Real.sqrt (v : ℝ) * Zperm n τ) ^ 2
    obtain ⟨C, hC⟩ := Finite.exists_le (fun τ ↦ ‖g τ‖)
    exact Integrable.of_bound
      ((measurable_of_finite g).comp_aemeasurable (hπ_meas n)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hC (π n ω))
  have hsσ_lim : Tendsto (fun n ↦ s n * σn n) atTop (𝓝 (Real.sqrt (v : ℝ))) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt ((s n) ^ 2 * vn n)) atTop (𝓝 (Real.sqrt (v : ℝ))) :=
      (Real.continuous_sqrt.tendsto (v : ℝ)).comp hvar
    refine h1.congr' ?_
    filter_upwards [hs_pos] with n hs
    rw [Real.sqrt_mul (sq_nonneg (s n)), Real.sqrt_sq hs.le]
  have hM_lim : Tendsto (fun n ↦ (s n * σn n - Real.sqrt (v : ℝ)) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (s n * σn n - Real.sqrt (v : ℝ)) ^ 2) atTop
        (𝓝 ((Real.sqrt (v : ℝ) - Real.sqrt (v : ℝ)) ^ 2)) :=
      (hsσ_lim.sub tendsto_const_nhds).pow 2
    simpa using h0
  refine tendstoInDistribution_of_integral_sq_sub_le hU hV_meas
    (Eventually.of_forall hDiff_int) ⟨fun n ↦ (s n * σn n - Real.sqrt (v : ℝ)) ^ 2, hM_lim, ?_⟩
  filter_upwards [hpos_a, hpos_b, hπ_law] with n ha_pos hb_pos hlaw
  have hn2 : 2 ≤ n := two_le_of_sum_sq_sub_mean_pos ha_pos
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    linarith
  have hvn_pos : 0 < vn n := by
    have hv := Equiv.Perm.variance_linearStat_uniformMeasure
      (α := Fin n) (by simpa using hn2) (a n) (b n)
    simp only [Fintype.card_fin] at hv
    dsimp only [vn]; rw [hv]
    exact mul_pos (mul_pos (inv_pos.mpr hn1_pos) ha_pos) hb_pos
  have hσn_pos : 0 < σn n := Real.sqrt_pos.mpr hvn_pos
  have hpt (ω : Ω n) : (V n ω - U n ω) ^ 2 =
      (s n * σn n - Real.sqrt (v : ℝ)) ^ 2 * (Zperm n (π n ω)) ^ 2 := by
    dsimp only [V, U, U₀, Zperm, Function.comp_apply]
    field_simp [hσn_pos.ne']
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
  have hZ_sq : ∫ ω, (Zperm n (π n ω)) ^ 2 ∂(P n) = 1 := by
    have hcomp := hlaw.integral_comp (f := fun τ : Equiv.Perm (Fin n) ↦ (Zperm n τ) ^ 2)
      (measurable_of_finite _).aestronglyMeasurable
    dsimp only [Function.comp_def] at hcomp
    rw [hcomp]
    have hmean : ∫ τ : Equiv.Perm (Fin n), τ.linearStat (a n) (b n)
        ∂Equiv.Perm.uniformMeasure (Fin n) = (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j) := by
      rw [Equiv.Perm.integral_linearStat_uniformMeasure, Fintype.card_fin]
    have hvar_int : vn n = ∫ τ : Equiv.Perm (Fin n),
        (τ.linearStat (a n) (b n) - (n : ℝ)⁻¹ * (∑ i, a n i) * (∑ j, b n j)) ^ 2
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
      dsimp only [vn]
      rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hmean]
    dsimp only [Zperm]
    simp_rw [div_pow]
    rw [integral_div, ← hvar_int, Real.sq_sqrt hvn_pos.le, div_self hvn_pos.ne']
  rw [hZ_sq, mul_one]

/-- Single-coordinate spike weight vector $w_n(i) = \mathbf{1}_{i = 0}$ on $\mathrm{Fin}\,n$, used
to witness the necessity of Hoeffding's max-to-sum condition in the combinatorial central limit
theorem. -/
def spikeWeight (n : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.spikeWeight`. -/
theorem spikeWeight_def (n : ℕ) (i : Fin n) :
    spikeWeight n i = if (i : ℕ) = 0 then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.spikeWeight`. -/
@[simp, grind =]
theorem spikeWeight_apply (n : ℕ) (i : Fin n) :
    spikeWeight n i = if (i : ℕ) = 0 then 1 else 0 :=
  rfl

private lemma sum_spikeWeight {n : ℕ} (hn : 1 ≤ n) : ∑ i : Fin n, spikeWeight n i = 1 := by
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro j _ hj
    have hne : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · simp

private lemma sum_sq_spikeWeight_sub_mean_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, (spikeWeight n i - (n : ℝ)⁻¹ * ∑ k, spikeWeight n k) ^ 2 =
      ((n : ℝ) - 1) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_spikeWeight (by omega), mul_one]
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hi₀ : spikeWeight n i₀ = 1 := by simp [i₀]
  have hrest : ∀ j ∈ Finset.univ.erase i₀,
      (spikeWeight n j - (n : ℝ)⁻¹) ^ 2 = ((n : ℝ)⁻¹) ^ 2 := by
    intro j hj
    have hne : (j : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [hne]
  rw [hi₀, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp [hn_ne]
  ring

/-- For every $n \ge 2$, `spikeWeight n` has strictly positive centered sum of squares
$(n - 1) / n > 0$ (satisfying the variance-positivity hypotheses of Hoeffding's CLT while violating
only the max-to-sum Lindeberg condition). -/
theorem sum_sq_spikeWeight_sub_mean_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < ∑ i : Fin n, (spikeWeight n i - (n : ℝ)⁻¹ * ∑ k, spikeWeight n k) ^ 2 := by
  rw [sum_sq_spikeWeight_sub_mean_eq hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  exact div_pos hn1_pos hn_pos

/-- **Sharpness of Hoeffding's max-to-sum condition**: for the single-coordinate spike weights
`spikeWeight n`, both weight arrays have strictly positive centered sums of squares for all
$n \ge 2$, yet the standardized linear permutation statistic concentrates at $0$ in probability and
therefore fails to converge in distribution to `gaussianReal 0 1`. -/
theorem not_tendsto_linearStat_spike_gaussianReal :
    ¬ TendstoInDistribution
        (fun n (σ : Equiv.Perm (Fin n)) ↦
          (σ.linearStat (spikeWeight n) (spikeWeight n) -
              (n : ℝ)⁻¹ * (∑ i, spikeWeight n i) * (∑ j, spikeWeight n j)) /
            Real.sqrt (variance
              (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (spikeWeight n) (spikeWeight n))
              (Equiv.Perm.uniformMeasure (Fin n))))
        atTop (id : ℝ → ℝ) (fun n ↦ Equiv.Perm.uniformMeasure (Fin n)) (gaussianReal 0 1) := by
  intro hclt
  set Z : ∀ n, Equiv.Perm (Fin n) → ℝ := fun n σ ↦
    (σ.linearStat (spikeWeight n) (spikeWeight n) -
        (n : ℝ)⁻¹ * (∑ i, spikeWeight n i) * (∑ j, spikeWeight n j)) /
      Real.sqrt (variance
        (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (spikeWeight n) (spikeWeight n))
        (Equiv.Perm.uniformMeasure (Fin n)))
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ min |x| 1, continuous_abs.min continuous_const⟩ 1
    (fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [min_le_right |x| 1, le_min (abs_nonneg y) zero_le_one],
        by linarith [min_le_right |y| 1, le_min (abs_nonneg x) zero_le_one]⟩)
  have hf_lim : Tendsto (fun n ↦ ∫ σ, f (Z n σ) ∂Equiv.Perm.uniformMeasure (Fin n))
      atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
    have hiff := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (measurable_of_finite (Z n)).aemeasurable) aemeasurable_id).mp hclt f
    simpa using hiff
  have hf_zero : Tendsto (fun n ↦ ∫ σ, f (Z n σ) ∂Equiv.Perm.uniformMeasure (Fin n))
      atTop (𝓝 0) := by
    have h_ev : ∀ᶠ n : ℕ in atTop,
        ∫ σ, f (Z n σ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
          (n : ℝ)⁻¹ + 1 / Real.sqrt ((n : ℝ) - 1) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      let i₀ : Fin n := ⟨0, by omega⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
        linarith
      have hvar_eq : variance
          (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (spikeWeight n) (spikeWeight n))
          (Equiv.Perm.uniformMeasure (Fin n)) = ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
        rw [Equiv.Perm.variance_linearStat_uniformMeasure (α := Fin n) (by simpa using hn),
          Fintype.card_fin, sum_sq_spikeWeight_sub_mean_eq hn]
        field_simp [hn_pos.ne', hn1_pos.ne']
      have hsqrt_var : Real.sqrt (variance
          (fun τ : Equiv.Perm (Fin n) ↦ τ.linearStat (spikeWeight n) (spikeWeight n))
          (Equiv.Perm.uniformMeasure (Fin n))) = Real.sqrt ((n : ℝ) - 1) / (n : ℝ) := by
        rw [hvar_eq, Real.sqrt_div hn1_pos.le, Real.sqrt_sq hn_pos.le]
      have hpt (σ : Equiv.Perm (Fin n)) :
          f (Z n σ) ≤ (if σ i₀ = i₀ then (1 : ℝ) else 0) + 1 / Real.sqrt ((n : ℝ) - 1) := by
        have hf_apply (x : ℝ) : f x = min |x| 1 := rfl
        by_cases hσ : σ i₀ = i₀
        · rw [hf_apply]
          simp only [hσ, ↓reduceIte]
          linarith [min_le_right |Z n σ| 1, div_pos zero_lt_one (Real.sqrt_pos.mpr hn1_pos)]
        · rw [hf_apply]
          simp only [hσ, ↓reduceIte, zero_add]
          have hlin : σ.linearStat (spikeWeight n) (spikeWeight n) = 0 := by
            rw [Equiv.Perm.linearStat_def, Finset.sum_eq_single i₀]
            · have hne : (σ i₀ : ℕ) ≠ 0 := fun h ↦ hσ (Fin.ext h)
              simp [i₀, hne]
            · intro j _ hj
              have hne : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
              simp [hne]
            · simp
          have hZ_val : Z n σ = -1 / Real.sqrt ((n : ℝ) - 1) := by
            dsimp only [Z]
            rw [hlin, sum_spikeWeight (by omega), hsqrt_var]
            have hrt_ne : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
            field_simp [hn_pos.ne', hrt_ne]
            ring
          refine (min_le_left _ _).trans ?_
          rw [hZ_val, neg_div, abs_neg,
            abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr hn1_pos))]
      have hint_ite : ∫ σ : Equiv.Perm (Fin n), (if σ i₀ = i₀ then (1 : ℝ) else 0)
          ∂Equiv.Perm.uniformMeasure (Fin n) = (n : ℝ)⁻¹ := by
        have heq : (fun σ : Equiv.Perm (Fin n) ↦ if σ i₀ = i₀ then (1 : ℝ) else 0) =
            {σ : Equiv.Perm (Fin n) | σ i₀ = i₀}.indicator 1 := by
          ext σ; by_cases h : σ i₀ = i₀ <;> simp [h]
        rw [heq, integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _)),
          Equiv.Perm.uniformMeasure_real_apply_eq i₀ i₀, Fintype.card_fin]
      calc
        ∫ σ, f (Z n σ) ∂Equiv.Perm.uniformMeasure (Fin n)
          ≤ ∫ σ : Equiv.Perm (Fin n),
              ((if σ i₀ = i₀ then (1 : ℝ) else 0) + 1 / Real.sqrt ((n : ℝ) - 1))
              ∂Equiv.Perm.uniformMeasure (Fin n) :=
            integral_mono (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _) hpt
        _ = (n : ℝ)⁻¹ + 1 / Real.sqrt ((n : ℝ) - 1) := by
            rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _), hint_ite, integral_const]
            simp [probReal_univ]
    have hrhs_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ + 1 / Real.sqrt ((n : ℝ) - 1))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hsub)
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
      (Eventually.of_forall fun n ↦ integral_nonneg fun σ ↦ le_min (abs_nonneg _) zero_le_one)
      h_ev
  have hf_pos : 0 < ∫ x, f x ∂gaussianReal 0 1 := by
    have htail_pos : 0 < (gaussianReal 0 1).real (Set.Ioi (1 : ℝ)) :=
      TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (l := ((1 : ℝ) : EReal)) (r := ⊤) (EReal.coe_lt_top 1)
        (fun x hx ↦ EReal.coe_lt_coe_iff.mp hx.1)
    have hpt (x : ℝ) : (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) x ≤ f x := by
      have hf_apply : f x = min |x| 1 := rfl
      rw [hf_apply]
      by_cases hx : 1 < x
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact le_min (le_trans (by linarith) (le_abs_self x)) le_rfl
      · rw [Set.indicator_of_notMem hx]
        exact le_min (abs_nonneg x) zero_le_one
    calc
      0 < (gaussianReal 0 1).real (Set.Ioi (1 : ℝ)) := htail_pos
      _ = ∫ x, (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) x ∂gaussianReal 0 1 :=
            (integral_indicator_one measurableSet_Ioi).symm
      _ ≤ ∫ x, f x ∂gaussianReal 0 1 :=
            integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
              (f.integrable (gaussianReal 0 1)) hpt
  linarith [tendsto_nhds_unique hf_lim hf_zero]

end CombinatorialCLT

end ProbabilityTheory
