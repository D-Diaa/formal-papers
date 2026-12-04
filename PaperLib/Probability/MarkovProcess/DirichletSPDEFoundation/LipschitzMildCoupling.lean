module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildMomentFactorization

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildConvolutionFactorization
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildKernel
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Globally Lipschitz SPDE Coupling and Pathwise Uniqueness

Unconditional proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
pathwise contraction, pathwise indistinguishability, and path-law uniqueness on the same filtered
probability space for weak mild solutions of globally state-Lipschitz Burgers-type Hilbert SPDEs.

## Main results

- `PaperLib.ProbabilityTheory.sub_weighted_sSup_zero_of_lipschitz`: stopped exponentially weighted
  $L^p$-supremum contraction and zero-integral identity without linear-growth extra hypotheses.
- `PaperLib.ProbabilityTheory.ae_eq_of_isBurgersWeakMildSolution_sameFilteredSpace`: pathwise
  indistinguishability on the same filtered probability space.
- `PaperLib.ProbabilityTheory.hasSamePathLaw_of_isBurgersWeakMildSolution_sameFilteredSpace`:
  path-law equality on the same filtered probability space.

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed.,
  Cambridge University Press, 2014, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

section SameSpaceUniqueness

private abbrev lmcC1 (p L : ℝ) : ℝ :=
  (((p / (p - 1)) * L) ^ (-1 : ℝ) * Real.Gamma 1) ^ (p - 1)

private abbrev lmcCTheta (p L ϑ : ℝ) : ℝ :=
  ((ϑ / Real.exp 1) ^ ϑ) ^ p *
    (((p / (p - 1)) * L) ^ (ϑ * (p / (p - 1)) - 1) *
      Real.Gamma (1 - ϑ * (p / (p - 1)))) ^ (p - 1)

private abbrev lmcCEta (p L η : ℝ) : ℝ :=
  (((p / (p - 1)) * L) ^ ((1 - η) * (p / (p - 1)) - 1) *
    Real.Gamma (1 - (1 - η) * (p / (p - 1)))) ^ (p - 1)

private abbrev lmcK₀ (T η r : ℝ) : ℝ := T ^ (1 - (2 * η + r)) / (1 - (2 * η + r))

private abbrev lmcCZ (M₀ p η r C₀ C_bdg T : ℝ) : ℝ :=
  C_bdg * (C₀ * M₀ ^ 2) ^ (p / 2) * (lmcK₀ T η r) ^ (p / 2 - 1)

private lemma lmcConvExponents {p ϑ η : ℝ} (hp : 1 < p) (hϑ : ϑ < 1)
    (hpϑ : 1 / (1 - ϑ) < p) (hη : 1 / p < η) :
    0 < p / (p - 1) ∧ ϑ * (p / (p - 1)) < 1 ∧ (1 - η) * (p / (p - 1)) < 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  let q := p / (p - 1); have hq : 0 < q := div_pos hp0 hp_sub
  have h1p : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp [hp0.ne', hp_sub.ne']
  have h2 := (div_lt_iff₀ (sub_pos.mpr hϑ)).mp hpϑ
  have h3 : 1 / p < 1 - ϑ := (div_lt_iff₀ hp0).mpr (by linarith)
  exact ⟨hq, (mul_lt_mul_of_pos_right (by rw [← h1p]; linarith) hq).trans_eq
    (one_div_mul_cancel hq.ne'),
    (mul_lt_mul_of_pos_right (by rw [← h1p]; linarith) hq).trans_eq (one_div_mul_cancel hq.ne')⟩

private lemma lmcConvConsts_nonneg {p L ϑ η : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hpϑ : 1 / (1 - ϑ) < p) (hη : 1 / p < η) :
    0 ≤ lmcC1 p L ∧ 0 ≤ lmcCTheta p L ϑ ∧ 0 ≤ lmcCEta p L η := by
  obtain ⟨_, hϑq, hηq⟩ := lmcConvExponents hp hϑ.2 hpϑ hη
  have hC1 : 0 ≤ lmcC1 p L := by dsimp only [lmcC1]; rw [Real.Gamma_one]; positivity
  exact ⟨hC1, mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (div_nonneg hϑ.1.le
    (Real.exp_pos _).le) _) _) (Real.rpow_nonneg (mul_nonneg (by positivity)
    (Real.Gamma_pos_of_pos (sub_pos.mpr hϑq)).le) _),
    Real.rpow_nonneg (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (sub_pos.mpr hηq)).le) _⟩

private lemma exists_large_lam_diff_absorption {η₀ M₀ ϑ L_lip T p η r C₀ C_bdg : ℝ}
    (hp2 : 2 < p) (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hpϑ : 1 / (1 - ϑ) < p)
    (hη : η ∈ Ioo (1 / p) (η₀ / 2)) :
    ∃ lam_damp ≥ (1 : ℝ),
      4 ^ (p - 1) * (lmcC1 p lam_damp + lmcCTheta p lam_damp ϑ +
        |Real.sin (η * Real.pi) / Real.pi| ^ p * lmcCEta p lam_damp η *
        lmcCZ M₀ p η r C₀ C_bdg T * lmcK₀ T η r) * (T * L_lip ^ p) ≤ 1 / 2 := by
  have hp1 := one_lt_two.trans hp2; have hp_sub := sub_pos.mpr hp1; let q := p / (p - 1)
  obtain ⟨hq, hϑq, hηq⟩ := lmcConvExponents hp1 hϑ.2 hpϑ hη.1
  have h_pow : ∀ {γ : ℝ}, γ < 1 → Tendsto
      (fun lam : ℝ ↦ ((q * lam) ^ (γ - 1) * Real.Gamma (1 - γ)) ^ (p - 1)) atTop (𝓝 0) :=
    fun {γ} hγ ↦ by
      have h1 : Tendsto (fun lam : ℝ ↦ (q * lam) ^ (γ - 1)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp
          (tendsto_id.const_mul_atTop hq)).congr fun lam ↦ by dsimp; rw [neg_sub]
      simpa [Real.zero_rpow hp_sub.ne'] using
        (h1.mul_const (Real.Gamma (1 - γ))).rpow_const (Or.inr hp_sub.le)
  let c_η := |Real.sin (η * Real.pi) / Real.pi| ^ p
  have hsum : Tendsto (fun lam ↦ lmcC1 p lam + lmcCTheta p lam ϑ +
      c_η * lmcCEta p lam η * lmcCZ M₀ p η r C₀ C_bdg T * lmcK₀ T η r) atTop (𝓝 0) := by
    have h3 := ((h_pow (γ := 0) zero_lt_one).add ((h_pow hϑq).const_mul (((ϑ / Real.exp 1) ^ ϑ) ^
      p))).add ((((h_pow hηq).const_mul c_η).mul_const (lmcCZ M₀ p η r C₀ C_bdg T)).mul_const
      (lmcK₀ T η r))
    simp only [mul_zero, zero_mul, add_zero] at h3
    exact h3.congr fun lam ↦ by dsimp [lmcC1, lmcCTheta, lmcCEta, q]; rw [zero_sub, sub_zero]
  have hΦ_t : Tendsto (fun lam ↦ 4 ^ (p - 1) * (lmcC1 p lam + lmcCTheta p lam ϑ +
      c_η * lmcCEta p lam η * lmcCZ M₀ p η r C₀ C_bdg T * lmcK₀ T η r) * (T * L_lip ^ p))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hsum.const_mul (4 ^ (p - 1))).mul_const (T * L_lip ^ p)
  obtain ⟨N, hN⟩ := (tendsto_atTop_nhds.mp hΦ_t) (Iio (1 / 2)) (by norm_num) isOpen_Iio
  exact ⟨max N 1, le_max_right _ _, (hN (max N 1) (le_max_left _ _)).le⟩

private lemma integrableOn_rpow_sub_const {r C ϑ : ℝ} (hr : 0 ≤ r) (hϑ : ϑ < 1) :
    IntegrableOn (fun s ↦ C * (r - s) ^ (-ϑ)) (Ioo 0 r) volume := by
  have hi := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
    (by linarith : -1 < -ϑ)).comp_sub_left r).symm
  rw [sub_self, sub_zero] at hi
  exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp hi).mono_set
    Ioo_subset_Ioc_self).const_mul C

private lemma integrableOn_spectralSemigroup_of_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {r T C : ℝ} (hrT : r ≤ T) {g : ℝ → H}
    (hg_sm : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖g s‖ ≤ C) :
    IntegrableOn (fun s ↦ b.spectralSemigroupOp ev hev (r - s) (g s)) (Ioo 0 r) volume :=
  (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C)).mono'
    ((continuous_spectralSemigroupOp_joint b ev hev).comp_aestronglyMeasurable
      ((by fun_prop : Measurable fun s : ℝ ↦ r - s).aestronglyMeasurable.prodMk
        (hg_sm.mono_set (Ioo_subset_Ioo_right hrT))))
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (b.norm_spectralSemigroupOp_le_one ev hev _) (norm_nonneg _))).trans
        (by rw [one_mul]; exact hg_bd s ⟨hs.1, hs.2.trans_le hrT⟩))

private lemma aestronglyMeasurable_comp_uncurry_Ioo {Ω H : Type*} [NormedAddCommGroup H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {T : ℝ} {f : ℝ → H → H} (hf : Measurable (Function.uncurry f))
    {X : ℝ≥0 → Ω → H} (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω)) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s (X s.toNNReal ω)) (volume.restrict (Ioo 0 T)) :=
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  (hf.comp (measurable_id.prodMk
    ((hX_cont ω).comp continuous_real_toNNReal).measurable)).stronglyMeasurable.aestronglyMeasurable

private lemma aestronglyMeasurable_spectralWeightedSemigroup_Ioo {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {ϑ q T : ℝ} (hϑ : 0 ≤ ϑ) (hqT : q ≤ T) {f : ℝ → H}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (fun s ↦ if hs : s < q then
      b.spectralWeightedSemigroup ev hev ϑ (q - s) (sub_pos.mpr hs) (f s) else 0)
      (volume.restrict (Ioo 0 q)) := by
  let G : ℕ → ℝ → H := fun N s ↦
    ∑ k ∈ Finset.range N, ((ev k) ^ ϑ * Real.exp (-ev k * (q - s)) * b.repr (f s) k) • b k
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := G) (fun N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ((Measurable.aestronglyMeasurable
      (by fun_prop)).mul (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
        (hf_m.mono_set (Ioo_subset_Ioo_right hqT))).congr (Eventually.of_forall fun s ↦ by
          simp [innerSL_apply_apply, b.repr_apply_apply]))).smul aestronglyMeasurable_const) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simp only [hs.2, ↓reduceDIte]; refine (b.tendsto_galerkinProj _).congr fun N ↦ ?_
  dsimp only [G]; rw [b.galerkinProj_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ (q - s) (sub_pos.mpr hs.2) _ k]

private lemma integrableOn_spectralWeightedSemigroup_of_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {ϑ r T C : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hr0 : 0 ≤ r) (hrT : r ≤ T)
    {f : ℝ → H} (hf_sm : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖f s‖ ≤ C) :
    IntegrableOn (fun s ↦ if hs : s < r then
      b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs) (f s) else 0)
      (Ioo 0 r) volume := by
  refine (integrableOn_rpow_sub_const (C := (ϑ / Real.exp 1) ^ ϑ * C) hr0 hϑ.2).mono'
    (aestronglyMeasurable_spectralWeightedSemigroup_Ioo b hev hϑ.1.le hrT hf_sm)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  have hsr := sub_pos.mpr hs.2; simp only [hs.2, ↓reduceDIte]
  exact (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_spectralWeightedSemigroup_le_exact b hev hϑ hsr) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (hf_bd s ⟨hs.1, hs.2.trans_le hrT⟩)
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_pos _).le) _)
        (Real.rpow_nonneg hsr.le _)))).trans_eq (by ring)

private lemma stoppedHitStop_measurableSet {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → H}
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    (T : ℝ≥0) (R : ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    MeasurableSet[ℱ t]
      {ω | (if ‖X 0 ω‖ ≤ R then boundedHitStop T R X hX_cont ω else 0) ≤ t} := by
  have heq : {ω | (if ‖X 0 ω‖ ≤ R then boundedHitStop T R X hX_cont ω else 0) ≤ t} =
      ({ω | ‖X 0 ω‖ ≤ R} ∩ {ω | boundedHitStop T R X hX_cont ω ≤ t}) ∪ {ω | R < ‖X 0 ω‖} := by
    ext ω; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]; split_ifs with h0
    · exact ⟨fun h ↦ Or.inl ⟨h0, h⟩, fun h ↦ h.elim (·.2) (fun hgt ↦ absurd h0 (not_le_of_gt hgt))⟩
    · exact ⟨fun _ ↦ Or.inr (lt_of_not_ge h0), fun _ ↦ bot_le⟩
  have hX0_m : Measurable[ℱ t] (fun ω ↦ ‖X 0 ω‖) :=
    ((hX_adapt 0).mono (ℱ.mono bot_le)).norm.measurable
  rw [heq]; exact ((measurableSet_Iic.preimage hX0_m).inter
    (boundedHitStop_measurableSet hX_adapt hX_cont T R ht)).union (measurableSet_Ioi.preimage hX0_m)

private lemma isStronglyProgressiveOn_stopped_sigma_sub {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {σ : ℝ → H → (H₀ →L[ℝ] H)} {e₀ : ℕ → H₀}
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    {X₁ X₂ : ℝ≥0 → Ω → H} (hX₁_a : StronglyAdapted ℱ X₁) (hX₂_a : StronglyAdapted ℱ X₂)
    (hX₁_c : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X₁ s ω))
    (hX₂_c : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X₂ s ω))
    {τ : Ω → ℝ≥0} (hτ_m : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) (j : ℕ) :
    IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ (if s ≤ τ ω then σ (s : ℝ) (X₁ s ω) - σ (s : ℝ) (X₂ s ω) else 0) (e₀ j)) := by
  rw [isStronglyProgressiveOn_iff]; intro u hu
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hfst : @Measurable (Iic u × Ω) ℝ (Subtype.instMeasurableSpace.prod (ℱ u)) _
      (fun p ↦ ((p.1 : ℝ≥0) : ℝ)) := NNReal.continuous_coe.measurable.comp
    (measurable_subtype_coe.comp (@measurable_fst (Iic u) Ω Subtype.instMeasurableSpace (ℱ u)))
  have hσ_of : ∀ {X : ℝ≥0 → Ω → H}, StronglyAdapted ℱ X → (∀ ω, Continuous (X · ω)) →
      StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ u)]
        (fun p : Iic u × Ω ↦ σ ((p.1 : ℝ≥0) : ℝ) (X p.1.1 p.2) (e₀ j)) := fun hXa hXc ↦
    ((hσ_meas j).comp (hfst.prodMk
      ((hXa.isStronglyProgressive_of_continuous hXc) u).measurable)).stronglyMeasurable
  rw [show (fun p : Iic u × Ω ↦ (if (p.1 : ℝ≥0) ≤ τ p.2 then
      σ ((p.1 : ℝ≥0) : ℝ) (X₁ p.1.1 p.2) - σ ((p.1 : ℝ≥0) : ℝ) (X₂ p.1.1 p.2) else 0) (e₀ j)) =
      fun p : Iic u × Ω ↦ if (p.1 : ℝ≥0) ≤ τ p.2 then
        σ ((p.1 : ℝ≥0) : ℝ) (X₁ p.1.1 p.2) (e₀ j) -
        σ ((p.1 : ℝ≥0) : ℝ) (X₂ p.1.1 p.2) (e₀ j) else 0 from funext fun p ↦ by split_ifs <;> simp]
  exact ((hσ_of hX₁_a hX₁_c).sub (hσ_of hX₂_a hX₂_c)).ite
    (measurableSet_le_stopping_prod hu hτ_m) stronglyMeasurable_zero

private lemma aestronglyMeasurable_stopped_diff {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ} (L_lip : ℝ)
    {X₁ X₂ : ℝ≥0 → Ω → H} (hX₁_a : StronglyAdapted ℱ X₁) (hX₂_a : StronglyAdapted ℱ X₂)
    (hX₁_c : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X₁ s ω))
    (hX₂_c : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X₂ s ω))
    {τ : Ω → ℝ≥0} (hτ_m : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ if s.toNNReal ≤ τ ω then
        L_lip * ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ else 0) (volume.restrict (Ioo 0 T))) ∧
    AEStronglyMeasurable (fun q : ℝ × Ω ↦ if q.1.toNNReal ≤ τ q.2 then
        L_lip * ‖X₁ q.1.toNNReal q.2 - X₂ q.1.toNNReal q.2‖ else 0)
      ((volume.restrict (Ioo 0 T)).prod P) := by
  refine ⟨fun ω ↦ ((continuous_const.mul (((hX₁_c ω).sub (hX₂_c ω)).comp
    continuous_real_toNNReal).norm).measurable.ite
    ((measurableSet_Iic (a := τ ω)).preimage continuous_real_toNNReal.measurable)
    measurable_const).aestronglyMeasurable, ?_⟩
  let F₀ : Iic T.toNNReal × Ω → ℝ := fun p ↦
    if (p.1 : ℝ≥0) ≤ τ p.2 then L_lip * ‖X₁ p.1.1 p.2 - X₂ p.1.1 p.2‖ else 0
  have hF₀_m : @Measurable (Iic T.toNNReal × Ω) ℝ (Subtype.instMeasurableSpace.prod mΩ) _ F₀ :=
    ((stronglyMeasurable_const.mul (((hX₁_a.isStronglyProgressive_of_continuous hX₁_c)
      T.toNNReal).sub ((hX₂_a.isStronglyProgressive_of_continuous hX₂_c)
      T.toNNReal)).norm).ite (measurableSet_le_stopping_prod le_rfl hτ_m)
      stronglyMeasurable_zero).measurable.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T.toNNReal))
      le_rfl
  have hmap : @Measurable (ℝ × Ω) (Iic T.toNNReal × Ω) ((borel ℝ).prod mΩ)
      (Subtype.instMeasurableSpace.prod mΩ)
      (fun q ↦ (⟨min T.toNNReal q.1.toNNReal, min_le_left _ _⟩, q.2)) :=
    (measurable_const.min
      (continuous_real_toNNReal.measurable.comp measurable_fst)).subtype_mk.prodMk measurable_snd
  refine (hF₀_m.comp hmap).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with q hq1; simp [F₀, min_eq_right (Real.toNNReal_le_toNNReal hq1.2.le)]

private lemma integral_Ioo_sub_rpow_exp_le {δ₁ p lam T s : ℝ}
    (hδ₁ : δ₁ < 1) (hp : 0 ≤ p) (hlam : 0 ≤ lam) (hs : s ∈ Ioo (0 : ℝ) T) :
    ∫ t in Ioo s T, (t - s) ^ (-δ₁) * Real.exp (-p * lam * (t - s)) ≤
      T ^ (1 - δ₁) / (1 - δ₁) := by
  have h1δ := sub_pos.mpr hδ₁; have hsT := hs.2.le
  have hint_ker : IntegrableOn (fun t ↦ (t - s) ^ (-δ₁)) (Ioo s T) volume := by
    have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T - s)
      (by linarith : -1 < -δ₁)).comp_sub_right s); rw [zero_add, sub_add_cancel] at h1
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mp h1).mono_set Ioo_subset_Ioc_self
  have hbd : ∀ t ∈ Ioo s T, (t - s) ^ (-δ₁) * Real.exp (-p * lam * (t - s)) ≤ (t - s) ^ (-δ₁) :=
    fun t ht ↦ mul_le_of_le_one_right (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hp) hlam) (sub_nonneg.mpr ht.1.le)))
  have hint_lhs : IntegrableOn (fun t ↦ (t - s) ^ (-δ₁) * Real.exp (-p * lam * (t - s)))
      (Ioo s T) volume := hint_ker.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _)
        (Real.exp_nonneg _))]; exact hbd t ht)
  have heq : ∫ t in Ioo s T, (t - s) ^ (-δ₁) = (T - s) ^ (1 - δ₁) / (1 - δ₁) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsT,
      intervalIntegral.integral_comp_sub_right (fun r : ℝ ↦ r ^ (-δ₁)) s, sub_self,
      integral_rpow (Or.inl (by linarith : -1 < -δ₁)), Real.zero_rpow (by linarith), sub_zero]
    ring_nf
  exact (setIntegral_mono_on hint_lhs hint_ker measurableSet_Ioo hbd).trans
    (heq.symm ▸ div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr hsT) (sub_le_self T hs.1.le) h1δ.le) h1δ.le)

private lemma norm_sub_integral_le_of_diff_integrableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {s : Set ℝ} {f₁ f₂ : ℝ → E}
    (hdiff : IntegrableOn (fun x ↦ f₁ x - f₂ x) s μ) :
    ‖(∫ x in s, f₁ x ∂μ) - (∫ x in s, f₂ x ∂μ)‖ ≤ ‖∫ x in s, (f₁ x - f₂ x) ∂μ‖ := by
  by_cases hf₁ : IntegrableOn f₁ s μ
  · rw [integral_sub hf₁ ((show f₂ = fun x ↦ f₁ x - (f₁ x - f₂ x) from funext fun _ ↦ by abel) ▸
      hf₁.sub hdiff)]
  · have hf₂ : ¬ IntegrableOn f₂ s μ := fun hf₂ ↦ hf₁
      ((show f₁ = fun x ↦ (f₁ x - f₂ x) + f₂ x from funext fun _ ↦ by abel) ▸ hdiff.add hf₂)
    rw [integral_undef hf₁, integral_undef hf₂, sub_self, norm_zero]; exact norm_nonneg _

private lemma integrableOn_exp_weighted_rpow_const {T L_lip R p lam_damp : ℝ}
    (hp0 : 0 < p) (hlam : 0 ≤ lam_damp) {g : ℝ → ℝ}
    (hg_nn : ∀ s, 0 ≤ g s) (hg_sm : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bd : ∀ s ∈ Ioo (0 : ℝ) T, g s ≤ L_lip * R) :
    IntegrableOn (fun s ↦ (Real.exp (-lam_damp * s) * g s) ^ p) (Ioo 0 T) volume :=
  (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (L_lip * R) ^ p)).mono'
    ((((by fun_prop : Measurable fun s : ℝ ↦ Real.exp (-lam_damp * s)).aestronglyMeasurable.mul
      hg_sm).aemeasurable.pow_const p).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (hg_nn s)) _)]
      exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (hg_nn s))
        ((mul_le_of_le_one_left (hg_nn s) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans
          (hg_bd s hs)) hp0.le)

private lemma ae_x0_eq_of_isBurgersWeakMildSolution {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k} {e₀ : ℕ → H₀} {ϑ : ℝ}
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)} {x₀ : H} {X : ℝ≥0 → Ω → H}
    (hsol : IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ x₀ X) :
    ∀ᵐ ω ∂P, X 0 ω = x₀ := by
  obtain ⟨_, _, _, I, hIc, hXeq⟩ := isBurgersWeakMildSolution_iff.mp hsol
  filter_upwards [hXeq 0] with ω hω
  simpa [Ioo_self, (isMildStochasticConv_iff.mp hIc).2.2.1 ω] using hω

private lemma stopped_diff_weighted_sSup_pw_le {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k}
    {ϑ L_lip T p η lam_damp : ℝ}
    (hp : 2 < p) (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hpϑ : 1 / (1 - ϑ) < p)
    (hη : η ∈ Ioo (1 / p) 1) (hL_lip : 0 ≤ L_lip) (hT : 0 < T) (hlam : 0 < lam_damp)
    {bDrift FDrift : ℝ → H → H} (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb_lip : IsGloballyLipschitzInState L_lip bDrift)
    (hF_lip : IsGloballyLipschitzInState L_lip FDrift)
    {Ω : Type v} {x₀ : H} {X₁ X₂ I₁ I₂ I_n Z_n : ℝ≥0 → Ω → H}
    (hX₁_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X₁ s ω))
    (hX₂_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X₂ s ω))
    (τ : Ω → ℝ≥0) (hτ_le : ∀ ω, τ ω ≤ T.toNNReal) (R : ℝ) (hR_nn : 0 ≤ R)
    (hg_X_bd : ∀ s ∈ Ioc (0 : ℝ) T, ∀ ω, s.toNNReal ≤ τ ω →
      ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ≤ R)
    (hZ_n_s_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z_n s.toNNReal ω)
      (volume.restrict (Ioo 0 T))) (ω : Ω)
    (hg_sm_ω : AEStronglyMeasurable
      (fun s : ℝ ↦ if s.toNNReal ≤ τ ω then L_lip * ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ else 0)
      (volume.restrict (Ioo 0 T)))
    (hω_0 : X₁ 0 ω = x₀ ∧ X₂ 0 ω = x₀)
    (hω_q : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T →
      X₁ (q : ℝ).toNNReal ω = b.spectralSemigroupOp ev hev (q : ℝ) x₀ +
        (∫ s in Ioo (0 : ℝ) (q : ℝ),
          b.spectralSemigroupOp ev hev ((q : ℝ) - s) (bDrift s (X₁ s.toNNReal ω))) +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₁ s.toNNReal ω)) (q : ℝ) +
        I₁ (q : ℝ).toNNReal ω)
    (hω_q₂ : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T →
      X₂ (q : ℝ).toNNReal ω = b.spectralSemigroupOp ev hev (q : ℝ) x₀ +
        (∫ s in Ioo (0 : ℝ) (q : ℝ),
          b.spectralSemigroupOp ev hev ((q : ℝ) - s) (bDrift s (X₂ s.toNNReal ω))) +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₂ s.toNNReal ω)) (q : ℝ) +
        I₂ (q : ℝ).toNNReal ω)
    (hω_I : ∀ t ≤ τ ω, I₁ t ω - I₂ t ω = I_n t ω)
    (hω_fac : ∀ t ∈ Icc (0 : ℝ) T, I_n t.toNNReal ω = (Real.sin (η * Real.pi) / Real.pi) •
      factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) t)
    (hω_Zint : IntegrableOn (fun s : ℝ ↦ ‖Z_n s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) :
    let S_ω := sSup ((fun s : ℝ≥0 ↦ Real.exp (-lam_damp * s) * ‖X₁ s ω - X₂ s ω‖) '' Iic (τ ω))
    let g_ω : ℝ → ℝ := fun s ↦
      if s.toNNReal ≤ τ ω then L_lip * ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ else 0
    S_ω ^ p ≤ 4 ^ (p - 1) * ((lmcC1 p lam_damp + lmcCTheta p lam_damp ϑ) *
      (∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * g_ω s) ^ p) +
      |Real.sin (η * Real.pi) / Real.pi| ^ p * lmcCEta p lam_damp η *
      (∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * ‖Z_n s.toNNReal ω‖) ^ p)) := by
  intro S_ω g_ω
  have hp1 : 1 < p := one_lt_two.trans hp; have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨hC1_nn, hCϑ_nn, hCη_nn⟩ := lmcConvConsts_nonneg hp1 hlam hϑ hpϑ hη.1
  let c_η := |Real.sin (η * Real.pi) / Real.pi| ^ p
  let b_ω : ℝ → H := fun s ↦
    if s.toNNReal ≤ τ ω then bDrift s (X₁ s.toNNReal ω) - bDrift s (X₂ s.toNNReal ω) else 0
  let F_ω : ℝ → H := fun s ↦
    if s.toNNReal ≤ τ ω then FDrift s (X₁ s.toNNReal ω) - FDrift s (X₂ s.toNNReal ω) else 0
  have hg_nn : ∀ s, 0 ≤ g_ω s := fun s ↦ by dsimp [g_ω]; split_ifs <;> positivity
  have hg_bd : ∀ s ∈ Ioo (0 : ℝ) T, g_ω s ≤ L_lip * R := fun s hs ↦ by
    dsimp [g_ω]; split_ifs with hle
    · exact mul_le_mul_of_nonneg_left (hg_X_bd s ⟨hs.1, hs.2.le⟩ ω hle) hL_lip
    · exact mul_nonneg hL_lip hR_nn
  have hIg_ω := integrableOn_exp_weighted_rpow_const hp0 hlam.le hg_nn hg_sm_ω hg_bd
  have hZ_lp_T : IntegrableOn (fun s ↦ (Real.exp (-lam_damp * s) * ‖Z_n s.toNNReal ω‖) ^ p)
      (Ioo 0 T) volume :=
    hω_Zint.mono' ((((by fun_prop : Measurable fun s : ℝ ↦
        Real.exp (-lam_damp * s)).aestronglyMeasurable.mul
        (hZ_n_s_meas ω).norm).aemeasurable.pow_const p).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        have hnn : 0 ≤ (Real.exp (-lam_damp * s) * ‖Z_n s.toNNReal ω‖) ^ p :=
          Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) _
        rw [Real.norm_of_nonneg hnn]
        exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])))
          hp0.le)
  have hcomp : IsCompact (Iic (τ ω)) := by simpa only [← Icc_bot] using isCompact_Icc
  have hcont : Continuous fun s : ℝ≥0 ↦ Real.exp (-lam_damp * s) * ‖X₁ s ω - X₂ s ω‖ :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      ((hX₁_cont ω).sub (hX₂_cont ω)).norm
  obtain ⟨t_star, ht_star, ht_eq⟩ := (hcomp.image hcont).sSup_mem ⟨_, 0, by simp, rfl⟩
  dsimp only at ht_eq
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t_star) with h0 | ht_pos
  · have hS0 : S_ω = 0 := by
      dsimp only [S_ω]
      rw [← ht_eq, ← h0, NNReal.bot_eq_zero, hω_0.1, hω_0.2, sub_self, norm_zero, mul_zero]
    rw [hS0, Real.zero_rpow hp0.ne']
    exact mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (add_nonneg hC1_nn hCϑ_nn)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity))
      (mul_nonneg (mul_nonneg (by positivity : 0 ≤ c_η) hCη_nn)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)))
  · have ht_coe : (t_star : ℝ) ≤ T := by
      simpa only [Real.coe_toNNReal T hT.le] using NNReal.coe_le_coe.mpr (ht_star.trans (hτ_le ω))
    have hsm_ind : ∀ {f : ℝ → H → H}, Measurable (Function.uncurry f) →
        AEStronglyMeasurable (fun s ↦ if s.toNNReal ≤ τ ω then
          f s (X₁ s.toNNReal ω) - f s (X₂ s.toNNReal ω) else 0) (volume.restrict (Ioo 0 T)) :=
      fun hf ↦ (((aestronglyMeasurable_comp_uncurry_Ioo (T := T) hf hX₁_cont ω).sub
        (aestronglyMeasurable_comp_uncurry_Ioo (T := T) hf hX₂_cont ω)).indicator
        ((measurableSet_Iic (a := τ ω)).preimage continuous_real_toNNReal.measurable)).congr
        (Eventually.of_forall fun s ↦ by by_cases h : s.toNNReal ≤ τ ω <;> simp [Set.indicator, h])
    have hb_m := hsm_ind hb_meas; have hF_m := hsm_ind hF_meas
    have h_lip_bd : ∀ {f : ℝ → H → H}, IsGloballyLipschitzInState L_lip f →
        ∀ s ∈ Ioo (0 : ℝ) T,
          ‖if s.toNNReal ≤ τ ω then f s (X₁ s.toNNReal ω) - f s (X₂ s.toNNReal ω) else 0‖ ≤
            g_ω s := fun hfl s hs ↦ by
      dsimp only [g_ω]; split_ifs
      · exact (isGloballyLipschitzInState_iff.mp hfl).2 s hs.1 _ _
      · rw [norm_zero]
    have hb_bd := h_lip_bd hb_lip; have hF_bd := h_lip_bd hF_lip
    have hIg_mono_q : ∀ {f : ℝ → H} {q : ℝ}, 0 ≤ q → q ≤ T →
        AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
        (∀ s ∈ Ioo (0 : ℝ) T, ‖f s‖ ≤ g_ω s) →
        IntegrableOn (fun s ↦ (Real.exp (-lam_damp * s) * ‖f s‖) ^ p) (Ioo 0 q) volume ∧
        ∫ s in Ioo 0 q, (Real.exp (-lam_damp * s) * ‖f s‖) ^ p ≤
          ∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * g_ω s) ^ p := fun {f q} _ hqT hf_m hf_bd ↦ by
      have hf_lp := integrableOn_exp_weighted_rpow_const hp0 hlam.le
        (fun _ ↦ norm_nonneg _) hf_m.norm (fun s hs ↦ (hf_bd s hs).trans (hg_bd s hs))
      refine ⟨hf_lp.mono_set (Ioo_subset_Ioo_right hqT),
        (setIntegral_mono_set hf_lp (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall (Ioo_subset_Ioo_right hqT))).trans
          (setIntegral_mono_on hf_lp hIg_ω measurableSet_Ioo fun s hs ↦ Real.rpow_le_rpow
            (by positivity) (mul_le_mul_of_nonneg_left (hf_bd s hs) (Real.exp_nonneg _)) hp0.le)⟩
    have hq_bound : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) ≤ (t_star : ℝ) →
        (Real.exp (-lam_damp * (q : ℝ)) * ‖X₁ (q : ℝ).toNNReal ω - X₂ (q : ℝ).toNNReal ω‖) ^ p ≤
          4 ^ (p - 1) * ((lmcC1 p lam_damp + lmcCTheta p lam_damp ϑ) *
            (∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * g_ω s) ^ p) +
            c_η * lmcCEta p lam_damp η *
            (∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * ‖Z_n s.toNNReal ω‖) ^ p)) := by
      intro q hq0 hq_t
      have hqT : (q : ℝ) ≤ T := hq_t.trans ht_coe
      have hq_nn : (q : ℝ).toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe.mpr hq_t).trans ht_star
      let S_op := fun s : ℝ ↦ b.spectralSemigroupOp ev hev ((q : ℝ) - s)
      have hb_diff_int : IntegrableOn (fun s ↦
          S_op s (bDrift s (X₁ s.toNNReal ω)) - S_op s (bDrift s (X₂ s.toNNReal ω)))
          (Ioo 0 (q : ℝ)) volume :=
        (integrableOn_spectralSemigroup_of_bound b hev hqT hb_m fun s hs ↦
          (hb_bd s hs).trans (hg_bd s hs)).congr_fun (fun s hs ↦ by
            simp [S_op, (Real.toNNReal_le_toNNReal hs.2.le).trans hq_nn, map_sub]) measurableSet_Ioo
      have hb_eq_fac : (∫ s in Ioo (0 : ℝ) (q : ℝ),
          S_op s (bDrift s (X₁ s.toNNReal ω)) - S_op s (bDrift s (X₂ s.toNNReal ω))) =
          factorizationOp b ev hev 1 0 b_ω (q : ℝ) := by
        rw [factorizationOp_apply]; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp [S_op, b_ω, (Real.toNNReal_le_toNNReal hs.2.le).trans hq_nn, map_sub]
      let F_term : (ℝ≥0 → Ω → H) → ℝ → H := fun X s ↦ if hs : s < (q : ℝ) then
        b.spectralWeightedSemigroup ev hev ϑ ((q : ℝ) - s) (sub_pos.mpr hs)
          (FDrift s (X s.toNNReal ω)) else 0
      have hF_diff_int : IntegrableOn (fun s ↦ F_term X₁ s - F_term X₂ s)
          (Ioo 0 (q : ℝ)) volume :=
        (integrableOn_spectralWeightedSemigroup_of_bound b hev hϑ hq0.le hqT hF_m fun s hs ↦
          (hF_bd s hs).trans (hg_bd s hs)).congr_fun (fun s hs ↦ by
            simp [F_term, hs.2, (Real.toNNReal_le_toNNReal hs.2.le).trans hq_nn, map_sub])
          measurableSet_Ioo
      have hF_eq_conv : (∫ s in Ioo (0 : ℝ) (q : ℝ), F_term X₁ s - F_term X₂ s) =
          burgersConvOp b ev hev ϑ 0 F_ω (q : ℝ) := by
        rw [burgersConvOp_apply]; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp [F_term, F_ω, hs.2, (Real.toNNReal_le_toNNReal hs.2.le).trans hq_nn, map_sub]
      have hI_q : I₁ (q : ℝ).toNNReal ω - I₂ (q : ℝ).toNNReal ω =
          (Real.sin (η * Real.pi) / Real.pi) •
            factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) (q : ℝ) := by
        rw [hω_I (q : ℝ).toNNReal hq_nn]; simpa [Real.toNNReal_coe] using hω_fac (q : ℝ) ⟨hq0.le,
          hqT⟩
      have hb_le : ‖(∫ s in Ioo (0 : ℝ) (q : ℝ), S_op s (bDrift s (X₁ s.toNNReal ω))) -
          (∫ s in Ioo (0 : ℝ) (q : ℝ), S_op s (bDrift s (X₂ s.toNNReal ω)))‖ ≤
          ‖factorizationOp b ev hev 1 0 b_ω (q : ℝ)‖ :=
        (norm_sub_integral_le_of_diff_integrableOn hb_diff_int).trans_eq (congrArg norm hb_eq_fac)
      have hF_le : ‖burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₁ s.toNNReal ω)) (q : ℝ) -
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₂ s.toNNReal ω)) (q : ℝ)‖ ≤
          ‖burgersConvOp b ev hev ϑ 0 F_ω (q : ℝ)‖ := by
        rw [burgersConvOp_apply, burgersConvOp_apply, ← hF_eq_conv]
        simpa only [F_term, neg_zero, zero_mul, Real.exp_zero, one_smul] using
          norm_sub_integral_le_of_diff_integrableOn hF_diff_int
      have hnorm_sum : ‖X₁ (q : ℝ).toNNReal ω - X₂ (q : ℝ).toNNReal ω‖ ≤
          0 + ‖factorizationOp b ev hev 1 0 b_ω (q : ℝ)‖ +
          ‖burgersConvOp b ev hev ϑ 0 F_ω (q : ℝ)‖ +
            ‖I₁ (q : ℝ).toNNReal ω - I₂ (q : ℝ).toNNReal ω‖ := by
        rw [show X₁ (q : ℝ).toNNReal ω - X₂ (q : ℝ).toNNReal ω =
          ((∫ s in Ioo (0 : ℝ) (q : ℝ), S_op s (bDrift s (X₁ s.toNNReal ω))) -
          (∫ s in Ioo (0 : ℝ) (q : ℝ), S_op s (bDrift s (X₂ s.toNNReal ω)))) +
          (burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₁ s.toNNReal ω)) (q : ℝ) -
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₂ s.toNNReal ω)) (q : ℝ)) +
          (I₁ (q : ℝ).toNNReal ω - I₂ (q : ℝ).toNNReal ω) from by
            rw [hω_q q hq0.le hqT, hω_q₂ q hq0.le hqT]; abel]
        have htri1 := norm_add_le
          (((∫ s in Ioo (0 : ℝ) (q : ℝ), S_op s (bDrift s (X₁ s.toNNReal ω))) -
            (∫ s in Ioo (0 : ℝ) (q : ℝ), S_op s (bDrift s (X₂ s.toNNReal ω)))) +
            (burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₁ s.toNNReal ω)) (q : ℝ) -
            burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₂ s.toNNReal ω)) (q : ℝ)))
          (I₁ (q : ℝ).toNNReal ω - I₂ (q : ℝ).toNNReal ω)
        have htri2 := norm_add_le
          ((∫ s in Ioo (0 : ℝ) (q : ℝ), S_op s (bDrift s (X₁ s.toNNReal ω))) -
            (∫ s in Ioo (0 : ℝ) (q : ℝ), S_op s (bDrift s (X₂ s.toNNReal ω))))
          (burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₁ s.toNNReal ω)) (q : ℝ) -
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X₂ s.toNNReal ω)) (q : ℝ))
        linarith
      have hexp_mul := mul_le_mul_of_nonneg_left hnorm_sum (Real.exp_nonneg (-lam_damp * (q : ℝ)))
      simp only [mul_add, mul_zero] at hexp_mul
      have hq_pow := Real.rpow_le_rpow (by positivity) hexp_mul hp0.le
      obtain ⟨hb_lp_q, hb_int_le⟩ := hIg_mono_q hq0.le hqT hb_m hb_bd
      obtain ⟨hF_lp_q, hF_int_le⟩ := hIg_mono_q hq0.le hqT hF_m hF_bd
      have ht2 : (Real.exp (-lam_damp * (q : ℝ)) *
          ‖factorizationOp b ev hev 1 0 b_ω (q : ℝ)‖) ^ p ≤
          lmcC1 p lam_damp * ∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * g_ω s) ^ p := by
        have hconv := exp_neg_mul_norm_factorizationOp_rpow_le b hev (α := 1) hp1
          (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1) hlam hq0.le
          (hb_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hqT) le_rfl)) hb_lp_q
        simp only [sub_self, zero_mul, zero_sub, sub_zero] at hconv
        exact hconv.trans (mul_le_mul_of_nonneg_left hb_int_le hC1_nn)
      have ht3 : (Real.exp (-lam_damp * (q : ℝ)) *
          ‖burgersConvOp b ev hev ϑ 0 F_ω (q : ℝ)‖) ^ p ≤
          lmcCTheta p lam_damp ϑ * ∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * g_ω s) ^ p :=
        (exp_neg_mul_norm_burgersConvOp_rpow_le b hev hϑ hpϑ hlam hq0.le
          (hF_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hqT) le_rfl))
          hF_lp_q).trans (mul_le_mul_of_nonneg_left hF_int_le hCϑ_nn)
      have ht4 : (Real.exp (-lam_damp * (q : ℝ)) * ‖I₁ (q : ℝ).toNNReal ω -
          I₂ (q : ℝ).toNNReal ω‖) ^ p ≤ c_η * lmcCEta p lam_damp η *
          ∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * ‖Z_n s.toNNReal ω‖) ^ p := by
        have hZ_int_le := setIntegral_mono_set hZ_lp_T (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall (Ioo_subset_Ioo_right hqT))
        have hconv := exp_neg_mul_norm_factorizationOp_rpow_le b hev (α := η) hp1 hη.1 hlam hq0.le
          ((hZ_n_s_meas ω).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hqT) le_rfl))
          (hZ_lp_T.mono_set (Ioo_subset_Ioo_right hqT))
        rw [hI_q, norm_smul, Real.norm_eq_abs, show Real.exp (-lam_damp * (q : ℝ)) *
            (|Real.sin (η * Real.pi) / Real.pi| *
              ‖factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) (q : ℝ)‖) =
            |Real.sin (η * Real.pi) / Real.pi| * (Real.exp (-lam_damp * (q : ℝ)) *
              ‖factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) (q : ℝ)‖) by ring,
          Real.mul_rpow (abs_nonneg _) (by positivity)]
        exact (mul_le_mul_of_nonneg_left
          (hconv.trans (mul_le_mul_of_nonneg_left hZ_int_le hCη_nn))
          (by positivity : 0 ≤ c_η)).trans_eq (by ring)
      refine hq_pow.trans ((rpow_add_four_le hp1.le le_rfl (by positivity) (by positivity)
        (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [Real.zero_rpow hp0.ne', zero_add, add_mul]; linarith [ht2, ht3, ht4]
    have hex : ∀ n : ℕ, ∃ q : ℚ,
        max 0 ((t_star : ℝ) - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < (t_star : ℝ) :=
      fun n ↦ exists_rat_btwn (max_lt (NNReal.coe_pos.mpr ht_pos) (sub_lt_self _ (by positivity)))
    choose q hq1 hq2 using hex
    have hlo : Tendsto (fun n : ℕ ↦ (t_star : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t_star : ℝ)) := by
      simpa only [one_div, sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 (t_star : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun n ↦ (le_max_right _ _).trans (hq1 n).le) (fun n ↦ (hq2 n).le)
    have hq_nn_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ).toNNReal) atTop (𝓝 t_star) := by
      simpa only [Function.comp_def, Real.toNNReal_coe] using
        (continuous_real_toNNReal.tendsto (t_star : ℝ)).comp hq_lim
    have hval_lim : Tendsto (fun n : ℕ ↦ (Real.exp (-lam_damp * (q n : ℝ)) *
        ‖X₁ (q n : ℝ).toNNReal ω - X₂ (q n : ℝ).toNNReal ω‖) ^ p) atTop (𝓝 (S_ω ^ p)) := by
      dsimp only [S_ω]; rw [← ht_eq]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto
        (t_star : ℝ) |>.comp hq_lim).mul
        ((((hX₁_cont ω).sub (hX₂_cont ω)).norm.tendsto t_star).comp hq_nn_lim)).rpow_const
        (Or.inr hp0.le)
    exact le_of_tendsto hval_lim (Eventually.of_forall fun n ↦
      hq_bound (q n) ((le_max_left _ _).trans_lt (hq1 n)) (hq2 n).le)

/-- **Stopped weighted supremum contraction and zero-integral theorem** for two weak mild
solutions of a globally state-Lipschitz Burgers-type SPDE on the same filtered probability space,
proved unconditionally under standard Lean axioms without extra linear-growth hypotheses. -/
theorem sub_weighted_sSup_zero_of_lipschitz {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ L_lip T R p : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hL_lip : 0 ≤ L_lip) (hT : 0 < T) (hR : 0 < R)
    (hp : max (2 / η₀) (1 / (1 - ϑ)) < p)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb_lip : IsGloballyLipschitzInState L_lip bDrift)
    (hF_lip : IsGloballyLipschitzInState L_lip FDrift)
    (hσ_lip : IsGloballyLipschitzInState L_lip σ)
    (hσ_symm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hX₁_sol : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X₁)
    (hX₂_sol : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X₂) :
    let hdiff_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X₁ t ω - X₂ t ω) := fun ω ↦
      ((isBurgersWeakMildSolution_iff.mp hX₁_sol).2.2.1 ω).sub
        ((isBurgersWeakMildSolution_iff.mp hX₂_sol).2.2.1 ω)
    let τ : Ω → ℝ≥0 := fun ω ↦ if ‖X₁ 0 ω - X₂ 0 ω‖ ≤ R then
      boundedHitStop T.toNNReal R (fun t ω ↦ X₁ t ω - X₂ t ω) hdiff_cont ω else 0
    ∃ lam_damp : ℝ, 1 ≤ lam_damp ∧
      let S : Ω → ℝ := fun ω ↦
        sSup ((fun s : ℝ≥0 ↦ Real.exp (-lam_damp * s) * ‖X₁ s ω - X₂ s ω‖) '' Iic (τ ω))
      Integrable (fun ω ↦ S ω ^ p) P ∧
        ∫ ω, S ω ^ p ∂P ≤ (1 / 2 : ℝ) * ∫ ω, S ω ^ p ∂P ∧
        ∫ ω, S ω ^ p ∂P = 0 ∧
        ∀ᵐ ω ∂P, ∀ t ≤ τ ω, X₁ t ω = X₂ t ω := by
  intro hdiff_cont τ
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hη₀_pos : 0 < η₀ := ((hasSpectralSummabilityGap_iff ev c η₀).mp hgap).2.1
  have hη₀_lt1 : η₀ < 1 := ((hasSpectralSummabilityGap_iff ev c η₀).mp hgap).2.2.1
  have hp2η : 2 / η₀ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpϑ : 1 / (1 - ϑ) < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 < p := ((lt_div_iff₀ hη₀_pos).mpr (by nlinarith) : (2 : ℝ) < 2 / η₀).trans hp2η
  have hp1 : 1 < p := one_lt_two.trans hp2; have hp0 : 0 < p := zero_lt_one.trans hp1
  have hη_gap : 1 / p < η₀ / 2 := (div_lt_div_iff₀ hp0 zero_lt_two).mpr
    (by linarith [(div_lt_iff₀ hη₀_pos).mp hp2η])
  let η : ℝ := (1 / p + η₀ / 2) / 2
  have hη : η ∈ Ioo (1 / p) (η₀ / 2) := ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
  have hη_lt1 : η < 1 := by linarith [hη₀_lt1, hη.2]
  obtain ⟨r, _, C₀, hC₀, h2ηr, htr⟩ :=
    exists_uniform_damped_trace_bound hgap ⟨(lt_trans (by positivity) hη.1).le, hη.2⟩
  obtain ⟨C_bdg, hC_bdg, hfac⟩ :=
    mildConvFactorizationStop_of_isSpectralEmbedding.{u, v} hemb hp2.le
  obtain ⟨lam_damp, hlam1, hκ⟩ := exists_large_lam_diff_absorption (η₀ := η₀) (M₀ := M₀) (ϑ := ϑ)
    (L_lip := L_lip) (T := T) (p := p) (η := η) (r := r) (C₀ := C₀) (C_bdg := C_bdg)
    hp2 hϑ hpϑ hη
  have hlam : 0 < lam_damp := lt_of_lt_of_le zero_lt_one hlam1
  obtain ⟨hβ, hX₁_adapt, hX₁_cont, I₁, hI₁_conv, hX₁_eq⟩ := isBurgersWeakMildSolution_iff.mp hX₁_sol
  obtain ⟨_, hX₂_adapt, hX₂_cont, I₂, hI₂_conv, hX₂_eq⟩ := isBurgersWeakMildSolution_iff.mp hX₂_sol
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hτ_le : ∀ ω, τ ω ≤ T.toNNReal := fun ω ↦ by
    dsimp [τ]; split_ifs; exacts [boundedHitStop_le _ _ _ _ _, bot_le]
  have hτ_meas : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t} := fun t ht ↦
    stoppedHitStop_measurableSet (fun s ↦ (hX₁_adapt s).sub (hX₂_adapt s))
      hdiff_cont T.toNNReal R ht
  let S : Ω → ℝ := fun ω ↦
    sSup ((fun s : ℝ≥0 ↦ Real.exp (-lam_damp * s) * ‖X₁ s ω - X₂ s ω‖) '' Iic (τ ω))
  have hcont_w : ∀ ω, Continuous fun s : ℝ≥0 ↦ Real.exp (-lam_damp * s) * ‖X₁ s ω - X₂ s ω‖ :=
    fun ω ↦ (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (hdiff_cont ω).norm
  have hcomp_τ : ∀ ω, IsCompact (Iic (τ ω)) := fun _ ↦ by simpa only [← Icc_bot] using isCompact_Icc
  have hS_meas : Measurable S :=
    (measurable_sSup_Iic_stopped (fun s ↦ (hX₁_adapt s).sub (hX₂_adapt s)) hdiff_cont
      T.toNNReal hτ_le hτ_meas lam_damp).mono (ℱ.le T.toNNReal) le_rfl
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans
    (le_csSup ((hcomp_τ ω).image (hcont_w ω)).bddAbove ⟨0, by simp, rfl⟩)
  have hX₁0 := ae_x0_eq_of_isBurgersWeakMildSolution hX₁_sol
  have hX₂0 := ae_x0_eq_of_isBurgersWeakMildSolution hX₂_sol
  have hS_int : Integrable (fun ω ↦ S ω ^ p) P :=
    (integrable_const (R ^ p)).mono' (hS_meas.pow_const p).aestronglyMeasurable
      (hX₁0.mp (hX₂0.mono fun ω h2 h1 ↦ by
        have h0 : ‖X₁ 0 ω - X₂ 0 ω‖ ≤ R := by rw [h1, h2, sub_self, norm_zero]; exact hR.le
        have hS_bd : S ω ≤ R := csSup_le ⟨_, 0, by simp, rfl⟩ (by
          rintro _ ⟨s, hs, rfl⟩
          exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hlam.le) s.coe_nonneg)) (norm_le_of_le_boundedHitStop T.toNNReal R _
            hdiff_cont h0 (by simpa [τ, h0] using hs)) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul R))
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn ω) _)]
        exact Real.rpow_le_rpow (hS_nn ω) hS_bd hp0.le))
  let Φ_n : ℝ≥0 → Ω → (H₀ →L[ℝ] H) := fun s ω ↦
    if s ≤ τ ω then σ (s : ℝ) (X₁ s ω) - σ (s : ℝ) (X₂ s ω) else 0
  let g_n : ℝ → Ω → ℝ := fun s ω ↦
    if s.toNNReal ≤ τ ω then L_lip * ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ else 0
  have hg_nn : ∀ s ω, 0 ≤ g_n s ω := fun s ω ↦ by dsimp [g_n]; split_ifs <;> positivity
  have hg_X_bd : ∀ s ∈ Ioc (0 : ℝ) T, ∀ ω,
      s.toNNReal ≤ τ ω → ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ≤ R := fun s hs ω hle ↦ by
    have hτ_ne : τ ω ≠ 0 := ne_of_gt (lt_of_lt_of_le (Real.toNNReal_pos.mpr hs.1) hle)
    have h0 : ‖X₁ 0 ω - X₂ 0 ω‖ ≤ R := by by_contra hnot; exact hτ_ne (by simp [τ, hnot])
    exact norm_le_of_le_boundedHitStop T.toNNReal R _ hdiff_cont h0 (by simpa [τ, h0] using hle)
  have hΦ_prog := isStronglyProgressiveOn_stopped_sigma_sub hσ_meas hX₁_adapt hX₂_adapt hX₁_cont
    hX₂_cont hτ_meas
  have hΦ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ_n s ω) :=
    fun s ω hs _ ↦ by
      dsimp [Φ_n]; split_ifs
      · exact (hσ_symm s hs (X₁ s ω)).sub (hσ_symm s hs (X₂ s ω))
      · simp [isSymmetricOnBasis_iff]
  obtain ⟨⟨I_n, Z_n, hI_n_conv, _, hZ_n_s_meas, hZ_n_ae_int, hZ_n_prod_int, hI_n_fac, hZ_n_bdg⟩,
      _⟩ := hfac hβ hη.1 hη.2 le_rfl hT (Φ := Φ_n) (M_Φ := fun _ ↦ L_lip * R) hΦ_prog hΦ_symm
      (fun _ ↦ mul_nonneg hL_lip hR.le) (integrable_const _) (Eventually.of_forall fun ω s hs ↦ by
        dsimp only [Φ_n]; split_ifs with hle
        · rw [Real.coe_toNNReal s hs.1.le]
          exact ((isGloballyLipschitzInState_iff.mp hσ_lip).2 s hs.1 _ _).trans
            (mul_le_mul_of_nonneg_left (hg_X_bd s hs ω hle) hL_lip)
        · rw [norm_zero]; exact mul_nonneg hL_lip hR.le)
  have hI_eq := isMildStochasticConv_ae_eq_stopped hβ hT hτ_le hτ_meas
    (isMildStochasticConv_sub hβ hI₁_conv hI₂_conv) hI_n_conv
  have hg_sm := aestronglyMeasurable_stopped_diff (P := P) (T := T) L_lip
    hX₁_adapt hX₂_adapt hX₁_cont hX₂_cont hτ_meas
  have hbdg_int := weighted_bdg_trace_rpow_integral_le hemb hp2 hT hlam.le hC_bdg hC₀ h2ηr
    (fun {u} hu ↦ by simpa only [add_zero] using htr le_rfl hu)
    (fun s hs ↦ integral_Ioo_sub_rpow_exp_le h2ηr hp0.le hlam.le hs)
    hΦ_prog hΦ_symm hg_nn hg_sm.1 hg_sm.2 (integrable_const _)
    (Eventually.of_forall fun ω s hs ↦ by
      dsimp [g_n]; split_ifs with hle
      · exact mul_le_mul_of_nonneg_left (hg_X_bd s ⟨hs.1, hs.2.le⟩ ω hle) hL_lip
      · exact mul_nonneg hL_lip hR.le)
    (fun s hs ω ↦ by
      dsimp only [Φ_n, g_n]; split_ifs
      · rw [Real.coe_toNNReal s hs.1.le]
        exact (isGloballyLipschitzInState_iff.mp hσ_lip).2 s hs.1 (X₁ s.toNNReal ω)
          (X₂ s.toNNReal ω)
      · rw [norm_zero]) hZ_n_prod_int hZ_n_bdg
  have hZ_exp_prod_int : Integrable
      (fun q : ℝ × Ω ↦ (Real.exp (-lam_damp * q.1) * ‖Z_n q.1.toNNReal q.2‖) ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) :=
    hZ_n_prod_int.mono' ((((by fun_prop : Measurable fun q : ℝ × Ω ↦
        Real.exp (-lam_damp * q.1)).aestronglyMeasurable.mul
        ((hZ_n_prod_int.aestronglyMeasurable.aemeasurable.pow_const
          (1 / p)).aestronglyMeasurable.congr
          (Eventually.of_forall fun q ↦ by
            dsimp; rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne',
              Real.rpow_one]))).aemeasurable.pow_const p).aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)).mono fun q hq1 ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hq1.1]))) hp0.le)
  let I_g : Ω → ℝ := fun ω ↦ ∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * g_n s ω) ^ p
  let I_Z : Ω → ℝ := fun ω ↦ ∫ s in Ioo 0 T, (Real.exp (-lam_damp * s) * ‖Z_n s.toNNReal ω‖) ^ p
  have hIg_int : Integrable I_g P := hbdg_int.1.integral_prod_right
  have hIZ_int : Integrable I_Z P := hZ_exp_prod_int.integral_prod_right
  have hq_all : ∀ {X : ℝ≥0 → Ω → H} {I : ℝ≥0 → Ω → H},
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = b.spectralSemigroupOp ev hgap.nonneg_at (t : ℝ) x₀ +
        (∫ s in Ioo (0 : ℝ) (t : ℝ), b.spectralSemigroupOp ev hgap.nonneg_at ((t : ℝ) - s)
          (bDrift s (X s.toNNReal ω))) +
        burgersConvOp b ev hgap.nonneg_at ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) (t : ℝ) + I t ω) →
      ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T → X (q : ℝ).toNNReal ω =
        b.spectralSemigroupOp ev hgap.nonneg_at (q : ℝ) x₀ +
        (∫ s in Ioo (0 : ℝ) (q : ℝ), b.spectralSemigroupOp ev hgap.nonneg_at ((q : ℝ) - s)
          (bDrift s (X s.toNNReal ω))) +
        burgersConvOp b ev hgap.nonneg_at ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) (q : ℝ) +
        I (q : ℝ).toNNReal ω := fun hXeq ↦ by
    rw [ae_all_iff]; intro q; filter_upwards [hXeq (q : ℝ).toNNReal] with ω hω hq0 _
    simpa [Real.coe_toNNReal _ hq0] using hω
  have hS_pw_ae : ∀ᵐ ω ∂P, S ω ^ p ≤ 4 ^ (p - 1) * ((lmcC1 p lam_damp + lmcCTheta p lam_damp ϑ) *
      I_g ω + |Real.sin (η * Real.pi) / Real.pi| ^ p * lmcCEta p lam_damp η * I_Z ω) := by
    filter_upwards [hX₁0, hX₂0, hq_all hX₁_eq, hq_all hX₂_eq, hI_eq, hI_n_fac, hZ_n_ae_int] with
      ω h01 h02 hq1 hq2 hω_I hω_fac hω_Zint
    exact stopped_diff_weighted_sSup_pw_le hp2 hϑ hpϑ ⟨hη.1, hη_lt1⟩ hL_lip hT hlam
      hb_meas hF_meas hb_lip hF_lip hX₁_cont hX₂_cont τ hτ_le R hR.le hg_X_bd hZ_n_s_meas
      ω (hg_sm.1 ω) ⟨h01, h02⟩ hq1 hq2 hω_I hω_fac hω_Zint
  obtain ⟨hC1_nn, hCϑ_nn, hCη_nn⟩ := lmcConvConsts_nonneg hp1 hlam hϑ hpϑ hη.1
  have hcη_nn : 0 ≤ |Real.sin (η * Real.pi) / Real.pi| ^ p := by positivity
  have hK0_nn : 0 ≤ lmcK₀ T η r := div_nonneg (Real.rpow_nonneg hT.le _) (by linarith)
  have hCZ_nn : 0 ≤ lmcCZ M₀ p η r C₀ C_bdg T := by positivity
  have h_outer : ∫ ω, S ω ^ p ∂P ≤ 4 ^ (p - 1) *
      ((lmcC1 p lam_damp + lmcCTheta p lam_damp ϑ) * ∫ ω, I_g ω ∂P +
        |Real.sin (η * Real.pi) / Real.pi| ^ p * lmcCEta p lam_damp η * ∫ ω, I_Z ω ∂P) := by
    simpa only [integral_const_mul, Pi.add_apply,
      integral_add (hIg_int.const_mul _) (hIZ_int.const_mul _)] using
      integral_mono_ae hS_int (((hIg_int.const_mul _).add (hIZ_int.const_mul _)).const_mul _)
        hS_pw_ae
  have hIg_le_ω : ∀ ω, I_g ω ≤ T * L_lip ^ p * S ω ^ p := fun ω ↦ by
    have hIg_ω := integrableOn_exp_weighted_rpow_const hp0 hlam.le
      (fun s ↦ hg_nn s ω) (hg_sm.1 ω) fun s hs ↦ by
        dsimp [g_n]; split_ifs with hle
        · exact mul_le_mul_of_nonneg_left (hg_X_bd s ⟨hs.1, hs.2.le⟩ ω hle) hL_lip
        · exact mul_nonneg hL_lip hR.le
    refine (setIntegral_mono_on hIg_ω
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := L_lip ^ p * S ω ^ p))
      measurableSet_Ioo fun s hs ↦ ?_).trans_eq ?_
    · dsimp [g_n]; split_ifs with hle
      · have hS_le : Real.exp (-lam_damp * s) * ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ≤ S ω := by
          simpa only [Real.coe_toNNReal s hs.1.le] using
            le_csSup ((hcomp_τ ω).image (hcont_w ω)).bddAbove ⟨s.toNNReal, hle, rfl⟩
        exact (Real.rpow_le_rpow (by positivity) ((by ring : _ = L_lip * (Real.exp (-lam_damp * s) *
            ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖)).le.trans
            (mul_le_mul_of_nonneg_left hS_le hL_lip)) hp0.le).trans_eq
          (Real.mul_rpow hL_lip (hS_nn ω))
      · rw [mul_zero, Real.zero_rpow hp0.ne']
        exact mul_nonneg (Real.rpow_nonneg hL_lip _) (Real.rpow_nonneg (hS_nn ω) _)
    · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le]; ring
  have hIg_total : ∫ ω, I_g ω ∂P ≤ T * L_lip ^ p * ∫ ω, S ω ^ p ∂P := by
    simpa only [integral_const_mul] using integral_mono hIg_int (hS_int.const_mul _) hIg_le_ω
  have hS_le : ∫ ω, S ω ^ p ∂P ≤ 4 ^ (p - 1) * (lmcC1 p lam_damp + lmcCTheta p lam_damp ϑ +
      |Real.sin (η * Real.pi) / Real.pi| ^ p * lmcCEta p lam_damp η *
      lmcCZ M₀ p η r C₀ C_bdg T * lmcK₀ T η r) * (T * L_lip ^ p) * ∫ ω, S ω ^ p ∂P := by
    calc ∫ ω, S ω ^ p ∂P
        ≤ 4 ^ (p - 1) * ((lmcC1 p lam_damp + lmcCTheta p lam_damp ϑ) * ∫ ω, I_g ω ∂P +
            |Real.sin (η * Real.pi) / Real.pi| ^ p * lmcCEta p lam_damp η *
            (lmcCZ M₀ p η r C₀ C_bdg T * lmcK₀ T η r * ∫ ω, I_g ω ∂P)) :=
          h_outer.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            hbdg_int.2 (mul_nonneg hcη_nn hCη_nn))) (by positivity))
      _ = (4 ^ (p - 1) * (lmcC1 p lam_damp + lmcCTheta p lam_damp ϑ +
            |Real.sin (η * Real.pi) / Real.pi| ^ p * lmcCEta p lam_damp η *
            lmcCZ M₀ p η r C₀ C_bdg T * lmcK₀ T η r)) * ∫ ω, I_g ω ∂P := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hIg_total (by positivity)).trans_eq (by ring)
  have hInt_nn : 0 ≤ ∫ ω, S ω ^ p ∂P := integral_nonneg fun ω ↦ Real.rpow_nonneg (hS_nn ω) _
  have hhalf : ∫ ω, S ω ^ p ∂P ≤ (1 / 2 : ℝ) * ∫ ω, S ω ^ p ∂P :=
    hS_le.trans (mul_le_mul_of_nonneg_right hκ hInt_nn)
  have hzero : ∫ ω, S ω ^ p ∂P = 0 := by linarith
  refine ⟨lam_damp, hlam1, hS_int, hhalf, hzero,
    ((integral_eq_zero_iff_of_nonneg (fun ω ↦ Real.rpow_nonneg (hS_nn ω) _)
      hS_int).mp hzero).mono fun ω hω t ht ↦ ?_⟩
  have hS0 : S ω = 0 := by
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hS_nn ω) (Ne.symm hne)) _).ne' hω
  have hle0 : Real.exp (-lam_damp * (t : ℝ)) * ‖X₁ t ω - X₂ t ω‖ ≤ 0 :=
    (le_csSup ((hcomp_τ ω).image (hcont_w ω)).bddAbove ⟨t, ht, rfl⟩).trans_eq hS0
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hle0
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))).resolve_left (Real.exp_pos _).ne'))

/-- **Pathwise indistinguishability on the same filtered probability space** for two weak mild
solutions of a globally state-Lipschitz Burgers-type SPDE sharing the same initial datum `x₀`. -/
theorem ae_eq_of_isBurgersWeakMildSolution_sameFilteredSpace {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ L_lip : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hL_lip : 0 ≤ L_lip)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb_lip : IsGloballyLipschitzInState L_lip bDrift)
    (hF_lip : IsGloballyLipschitzInState L_lip FDrift)
    (hσ_lip : IsGloballyLipschitzInState L_lip σ)
    (hσ_symm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hX₁_sol : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X₁)
    (hX₂_sol : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X₂) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X₁ t ω = X₂ t ω := by
  have _ : IsProbabilityMeasure P :=
    (isBurgersWeakMildSolution_iff.mp hX₁_sol).1.isProbabilityMeasure
  have hX₁_cont := (isBurgersWeakMildSolution_iff.mp hX₁_sol).2.2.1
  have hX₂_cont := (isBurgersWeakMildSolution_iff.mp hX₂_sol).2.2.1
  have hp : max (2 / η₀) (1 / (1 - ϑ)) < max (2 / η₀) (1 / (1 - ϑ)) + 1 := by linarith
  have hnm : ∀ nm : ℕ × ℕ, ∀ᵐ ω ∂P,
      ∀ t ≤ (if ‖X₁ 0 ω - X₂ 0 ω‖ ≤ (nm.2 : ℝ) + 1 then
        boundedHitStop (((nm.1 : ℝ) + 1).toNNReal) ((nm.2 : ℝ) + 1)
          (fun t ω ↦ X₁ t ω - X₂ t ω) (fun ω ↦ (hX₁_cont ω).sub (hX₂_cont ω)) ω else 0),
        X₁ t ω = X₂ t ω := fun nm ↦
    (sub_weighted_sSup_zero_of_lipschitz hemb hϑ hL_lip (by positivity : 0 < (nm.1 : ℝ) + 1)
      (by positivity : 0 < (nm.2 : ℝ) + 1) hp hb_meas hF_meas hσ_meas hb_lip hF_lip hσ_lip
      hσ_symm hX₁_sol hX₂_sol).choose_spec.2.2.2.2
  filter_upwards [ae_x0_eq_of_isBurgersWeakMildSolution hX₁_sol,
    ae_x0_eq_of_isBurgersWeakMildSolution hX₂_sol, ae_all_iff.mpr hnm] with ω h01 h02 hω t
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  let Tn : ℝ≥0 := ((n : ℝ) + 1).toNNReal
  have htT : t ≤ Tn := (Real.le_toNNReal_iff_coe_le (by positivity)).mpr (by linarith)
  have hcomp : IsCompact (Iic Tn) := by simpa only [← Icc_bot] using isCompact_Icc
  obtain ⟨m, hm⟩ := exists_nat_gt (sSup ((fun s ↦ ‖X₁ s ω - X₂ s ω‖) '' Iic Tn))
  have h0_le : ‖X₁ 0 ω - X₂ 0 ω‖ ≤ (m : ℝ) + 1 := by rw [h01, h02, sub_self, norm_zero]; positivity
  have hτ_eq : (if ‖X₁ 0 ω - X₂ 0 ω‖ ≤ (m : ℝ) + 1 then
      boundedHitStop Tn ((m : ℝ) + 1) (fun s ω ↦ X₁ s ω - X₂ s ω)
        (fun ω ↦ (hX₁_cont ω).sub (hX₂_cont ω)) ω else 0) = Tn := by
    simp only [h0_le, ↓reduceIte]
    exact boundedHitStop_eq_of_forall_lt Tn ((m : ℝ) + 1) _ _ fun s hs ↦
      (le_csSup (hcomp.image ((hX₁_cont ω).sub (hX₂_cont ω)).norm).bddAbove ⟨s, hs, rfl⟩).trans_lt
        (lt_trans hm (by linarith))
  exact hω (n, m) t (htT.trans_eq hτ_eq.symm)

/-- **Path-law equality on the same filtered probability space** for two weak mild solutions of a
globally state-Lipschitz Burgers-type SPDE sharing the same initial datum `x₀`. -/
theorem hasSamePathLaw_of_isBurgersWeakMildSolution_sameFilteredSpace {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ L_lip : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hL_lip : 0 ≤ L_lip)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb_lip : IsGloballyLipschitzInState L_lip bDrift)
    (hF_lip : IsGloballyLipschitzInState L_lip FDrift)
    (hσ_lip : IsGloballyLipschitzInState L_lip σ)
    (hσ_symm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hX₁_sol : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X₁)
    (hX₂_sol : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X₂) :
    HasSamePathLaw P X₁ (isBurgersWeakMildSolution_iff.mp hX₁_sol).2.2.1
      P X₂ (isBurgersWeakMildSolution_iff.mp hX₂_sol).2.2.1 := by
  rw [hasSamePathLaw_iff, pathLaw_def, pathLaw_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_eq_of_isBurgersWeakMildSolution_sameFilteredSpace hemb hϑ hL_lip
    hb_meas hF_meas hσ_meas hb_lip hF_lip hσ_lip hσ_symm hX₁_sol hX₂_sol] with ω hω
  exact ContinuousMap.ext fun t ↦ hω t

end SameSpaceUniqueness

/-- Non-degenerate $\ell^2(\mathbb{N}, \mathbb{R})$ witness verifying pathwise contraction and
path-law agreement for nontrivial globally Lipschitz weak mild solutions. -/
private theorem witness_lipschitzMildCoupling_l2 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H),
      let ev := fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
      ∃ (hemb : IsSpectralEmbedding b ev (Real.pi ^ 2) (1 / 2)
          (ContinuousLinearMap.id ℝ H) (fun k ↦ b k) 1)
        (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
        (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℕ → ℝ≥0 → Ω → ℝ)
        (X₁ X₂ : ℝ≥0 → Ω → H) (lam_damp : ℝ),
        1 ≤ lam_damp ∧
        IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          (fun k ↦ b k) (1 / 2) 0 0
          (fun t _ ↦ if t ≤ 1 then ContinuousLinearMap.id ℝ H else 0) (b 0) X₁ ∧
        IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          (fun k ↦ b k) (1 / 2) 0 0
          (fun t _ ↦ if t ≤ 1 then ContinuousLinearMap.id ℝ H else 0) (b 0) X₂ ∧
        0 < ∫ ω, ⟪X₁ 1 ω -
          b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at 1 (b 0),
          b 0⟫_ℝ ^ 2 ∂P ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X₁ t ω = X₂ t ω) := by
  obtain ⟨H, inst1, inst2, inst3, instN, b, hemb⟩ := isSpectralEmbedding_dirichlet_l2
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian.{0} ℕ
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  let ev : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
  have hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
  have hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ (1 : ℝ).toNNReal
      (fun _ (_ : Ω) ↦ (ContinuousLinearMap.id ℝ H) (b j)) := fun _ _ _ ↦
    stronglyMeasurable_const
  have hsymm : ∀ (s : ℝ≥0) (_ : Ω), 0 < (s : ℝ) → (s : ℝ) ≤ 1 →
      IsSymmetricOnBasis b (fun k ↦ b k) (ContinuousLinearMap.id ℝ H) := by
    intro _ _ _ _; simp [isSymmetricOnBasis_iff]
  obtain ⟨I, _, hI_conv, _⟩ :=
    mildConvFactorization_of_isSpectralEmbedding hemb (p := 8) (by norm_num) hβ
      (α := 3 / 16) (lam := 0) (T := 1) (by norm_num) (by norm_num) le_rfl one_pos
      (Φ := fun _ _ ↦ ContinuousLinearMap.id ℝ H) (M_Φ := fun _ ↦ 1)
      hprog hsymm (fun _ ↦ zero_le_one) (integrable_const _)
      (Eventually.of_forall fun _ _ _ ↦ ContinuousLinearMap.norm_id_le)
  obtain ⟨J, hJ, hae⟩ := (isMildStochasticConv_iff.mp hI_conv).2.2.2 1 0
  have hpos_I : 0 < ∫ ω, ⟪I 1 ω, b 0⟫_ℝ ^ 2 ∂P := by
    have heq_lhs : (fun ω ↦ ⟪I 1 ω, b 0⟫_ℝ ^ 2) =ᵐ[P] fun ω ↦ ‖J 1 ω‖ ^ 2 :=
      hae.mono fun ω hω ↦ by simp [hω, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae heq_lhs, hJ.integral_norm_sq_eq le_rfl]
    simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
      one_mul, NNReal.coe_one, ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs,
      sq_abs, mul_pow, Nat.cast_zero, zero_add, add_zero]
    have hcongr : ∫ s in Icc (0 : ℝ) 1, Real.exp (-Real.pi ^ 2 * (1 - (s.toNNReal : ℝ))) ^ 2 *
        (innerSL ℝ ((if (s.toNNReal : ℝ) ≤ 1 then ContinuousLinearMap.id ℝ H else 0)
          (b 0))).hilbertSchmidtNorm ^ 2 =
        ∫ s in Icc (0 : ℝ) 1, Real.exp (-Real.pi ^ 2 * (1 - s)) ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [Real.coe_toNNReal s hs.1]
        simp only [hs.2, ↓reduceIte, ContinuousLinearMap.id_apply, hilbertSchmidtNorm_innerSL_sq,
          b.orthonormal.norm_eq_one 0, one_pow, mul_one]
    rw [hcongr]
    have hc : Continuous fun s : ℝ ↦ Real.exp (-Real.pi ^ 2 * (1 - s)) ^ 2 := by fun_prop
    refine (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_mul]; exact Real.exp_pos _ :
      0 < ∫ _ in Icc (0 : ℝ) 1, Real.exp (-2 * Real.pi ^ 2)).trans_le
      (setIntegral_mono_on (integrableOn_const (by simp)) hc.continuousOn.integrableOn_Icc
        measurableSet_Icc fun s hs ↦ by
          rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith [Real.pi_pos, hs.1])
  let mH : MeasurableSpace H := borel H
  have hBorel : BorelSpace H := ⟨rfl⟩
  let σ : ℝ → H → (H →L[ℝ] H) := fun t _ ↦ if t ≤ 1 then ContinuousLinearMap.id ℝ H else 0
  have hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (b j)) := fun j ↦ by
    have heq : (fun q : ℝ × H ↦ σ q.1 q.2 (b j)) = fun q ↦ if q.1 ≤ 1 then b j else 0 := by
      ext q; dsimp [σ]; split_ifs <;> simp
    exact heq ▸ Measurable.ite (measurableSet_Iic.preimage measurable_fst)
      measurable_const measurable_const
  have hzero_lip : IsGloballyLipschitzInState (0 : ℝ) (0 : ℝ → H → H) :=
    isGloballyLipschitzInState_iff.mpr ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩
  have hσ_lip : IsGloballyLipschitzInState (0 : ℝ) σ :=
    isGloballyLipschitzInState_iff.mpr ⟨le_rfl, fun _ _ _ _ ↦ by simp [σ]⟩
  have hσ_symm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b (fun k ↦ b k) (σ t x) := fun t _ x ↦ by
    dsimp [σ]; split_ifs <;> simp [isSymmetricOnBasis_iff]
  let X : ℝ≥0 → Ω → H := fun t ω ↦ b.spectralSemigroupOp ev hev (t : ℝ) (b 0) + I t ω
  have hX_adapt : StronglyAdapted ℱ X := fun t ↦
    stronglyMeasurable_const.add ((isMildStochasticConv_iff.mp hI_conv).1 t)
  have hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω) := fun ω ↦
    (((continuous_spectralSemigroupOp_joint b ev hev).comp
      (continuous_id.prodMk continuous_const)).comp NNReal.continuous_coe).add
      ((isMildStochasticConv_iff.mp hI_conv).2.1 ω)
  have hX_sol : IsBurgersWeakMildSolution ℱ P β b ev hev (fun k ↦ b k) (1 / 2) 0 0 σ (b 0) X :=
    isBurgersWeakMildSolution_iff.mpr ⟨hβ, hX_adapt, hX_cont, I, hI_conv, fun t ↦
      ae_of_all _ fun ω ↦ by simp [X, burgersConvOp_apply]⟩
  obtain ⟨lam_damp, hlam1, _⟩ := sub_weighted_sSup_zero_of_lipschitz hemb (ϑ := 1 / 2)
    (L_lip := 0) (T := 1) (R := 1) (p := 8) (by norm_num) le_rfl one_pos one_pos (by norm_num)
    measurable_const measurable_const hσ_meas hzero_lip hzero_lip hσ_lip hσ_symm hX_sol hX_sol
  have hae_eq := ae_eq_of_isBurgersWeakMildSolution_sameFilteredSpace hemb (ϑ := 1 / 2)
    (L_lip := 0) (by norm_num) le_rfl measurable_const measurable_const hσ_meas
    hzero_lip hzero_lip hσ_lip hσ_symm hX_sol hX_sol
  have hpos_sub : 0 < ∫ ω, ⟪X 1 ω - b.spectralSemigroupOp ev hev 1 (b 0), b 0⟫_ℝ ^ 2 ∂P := by
    simpa [X] using hpos_I
  exact ⟨H, inst1, inst2, inst3, mH, hBorel, instN, b, hemb, Ω, mΩ, hNontriv, ℱ, P, β,
    X, X, lam_damp, hlam1, hX_sol, hX_sol, hpos_sub, hae_eq⟩

end PaperLib.ProbabilityTheory

end
