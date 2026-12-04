module

public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Passive.Basic
public import PaperLib.Probability.Distributions.CountConvergence

import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum

/-!
# Passive Random Intersection Graphs: Compound Poisson Degree Limit Law

Asymptotic vertex-degree theory for the passive random intersection graph $G^*(n, m, P)$
(Bloznelis 2013, Theorem 3.1; Bloznelis 2019, Theorem B):

1. **Canonical compound Poisson limit law (`ProbabilityTheory.passiveRIGLimitLaw`)**:
   $$\mathrm{CP}\!\left(\beta^{-1} \mathbb{E}[Z],\; \mathrm{shiftedNatSizeBias}(P_Z)\right),$$
   with normalization (`isProbabilityMeasure_passiveRIGLimitLaw`), closed-form generating function
   on $[-1, 1]$ (`pgf_passiveRIGLimitLaw_of_abs_le_one`), random-sum realization
   (`iIndepFun.hasLaw_sum_range_passiveRIGLimitLaw`), and weak continuity in $(P_Z, \beta)$
   (`tendsto_passiveRIGLimitLaw`).
2. **Finite-sample overlap bound and i.i.d. surrogate generating function**:
   for any realization `IsPassiveRIG n m P D μ` and vertex `w : Fin m`, the exact surrogate sum
   $$S(\omega) = \sum_{j : \mathrm{Fin}\,n} \mathbf{1}_{w \in D_j(\omega)} (|D_j(\omega)| - 1)$$
   agrees with $\deg(w)$ off the overlap event
   $$B = \{\exists j_1 \ne j_2,\, w \in D_{j_1} \cap D_{j_2} \land \exists u \ne w,\,
     u \in D_{j_1} \cap D_{j_2}\},$$
   whose probability satisfies the sharp $4/3$-moment bound (`probReal_passiveRIG_overlap_le`)
   $$\mu(B) \le \frac{n^2}{m^2 (m - 1)^{1/3}} \bigl(\mathbb{E}[X_1^{4/3}]\bigr)^2 \quad (m \ge 2),$$
   while the generating function of $S$ admits the exact product formula
   (`pgf_passiveRIG_surrogateSum_eq`).
3. **Compound Poisson degree limit theorems (Bloznelis 2013, Theorem 3.1)**:
   for $n, m \to \infty$ with $m / n \to \beta > 0$, singleton mass and positive-mean convergence
   $P_i \to P_Z$, and bounded (or convergent) $4/3$-th moments of $P_i$, the degree law
   `SimpleGraph.passiveRIGDegreeLaw` converges to `passiveRIGLimitLaw P_Z β` weakly in
   `ProbabilityMeasure ℕ`, in total variation distance, in singleton PMFs, in upper tails, and
   in distribution (`TendstoInDistribution`) for arbitrary `IsPassiveRIG` realizations, including
   an automatic-normalization tightness corollary
   (`isProbabilityMeasure_of_passiveRIGSizeLaw_tendsto`) and explicit Dirac and Poisson witnesses.

## Main declarations

- `ProbabilityTheory.passiveRIGLimitLaw`, `ProbabilityTheory.passiveRIGLimitLaw_def`,
  `ProbabilityTheory.isProbabilityMeasure_passiveRIGLimitLaw`,
  `ProbabilityTheory.pgf_passiveRIGLimitLaw_of_abs_le_one`,
  `ProbabilityTheory.iIndepFun.hasLaw_sum_range_passiveRIGLimitLaw`,
  `ProbabilityTheory.tendsto_passiveRIGLimitLaw`.
- `ProbabilityTheory.probReal_passiveRIG_overlap_le`,
  `ProbabilityTheory.abs_pgf_passiveRIG_degree_sub_surrogateSum_le`,
  `ProbabilityTheory.pgf_passiveRIG_surrogateSum_eq`.
- `ProbabilityTheory.tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds_le`,
  `ProbabilityTheory.tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds`,
  `ProbabilityTheory.tendsto_tvDist_passiveRIGDegreeLaw_of_rpow_four_thirds`,
  `ProbabilityTheory.tendsto_passiveRIGDegree_of_rpow_four_thirds`,
  `ProbabilityTheory.tendsto_passiveRIGDegree_real_singleton_of_rpow_four_thirds`,
  `ProbabilityTheory.tendsto_passiveRIGDegree_real_Ici_of_rpow_four_thirds`,
  `ProbabilityTheory.tendstoInDistribution_passiveRIGDegree_of_rpow_four_thirds`,
  `ProbabilityTheory.tendstoInDistribution_passiveRIGDegree_compoundSum_of_rpow_four_thirds`.
- `ProbabilityTheory.isProbabilityMeasure_of_passiveRIGSizeLaw_tendsto`,
  `ProbabilityTheory.integrable_rpow_four_thirds_of_passiveRIGSizeLaw_tendsto`,
  `ProbabilityTheory.tendsto_integral_natCast_of_rpow_four_thirds_le`,
  `ProbabilityTheory.tendsto_passiveRIGDegreeLaw_of_isFiniteMeasure_of_rpow_four_thirds_le`.
- `ProbabilityTheory.passiveRIGLimitLaw_dirac_two_eq_compoundPoisson_dirac_one`,
  `ProbabilityTheory.passiveRIGLimitLaw_dirac_two_eq_poissonMeasure`,
  `ProbabilityTheory.passiveRIGLimitLaw_poissonMeasure_one`,
  `ProbabilityTheory.passiveRIGLimitLaw_dirac_zero`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Canonical Compound Poisson Limit Law for Passive RIGs -/

section LimitLaw

/-- Canonical compound Poisson limiting degree distribution of the passive random intersection
graph $G^*(n, m, P)$ with $m / n \to \beta > 0$ and limiting subset-size distribution $P_Z$:
$\mathrm{CP}(\beta^{-1} \mathbb{E}[Z],\, \mathrm{shiftedNatSizeBias}(P_Z))$. -/
noncomputable def passiveRIGLimitLaw (P_Z : Measure ℕ) (β : ℝ) : Measure ℕ :=
  TauCeti.Probability.compoundPoissonMeasure
    (Real.toNNReal (β⁻¹ * ∫ k : ℕ, (k : ℝ) ∂P_Z)) (shiftedNatSizeBias P_Z)

/-- Definitional unfolding of `ProbabilityTheory.passiveRIGLimitLaw`. -/
theorem passiveRIGLimitLaw_def (P_Z : Measure ℕ) (β : ℝ) :
    passiveRIGLimitLaw P_Z β =
      TauCeti.Probability.compoundPoissonMeasure
        (Real.toNNReal (β⁻¹ * ∫ k : ℕ, (k : ℝ) ∂P_Z)) (shiftedNatSizeBias P_Z) := rfl

/-- When `P_Z` has a positive finite first moment, `passiveRIGLimitLaw P_Z β` is a probability
measure on `ℕ` for every `β : ℝ`. -/
theorem isProbabilityMeasure_passiveRIGLimitLaw {P_Z : Measure ℕ}
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z) (β : ℝ) :
    IsProbabilityMeasure (passiveRIGLimitLaw P_Z β) := by
  have _ : IsProbabilityMeasure (shiftedNatSizeBias P_Z) :=
    isProbabilityMeasure_shiftedNatSizeBias_of_integrable hZ1 hZpos
  rw [passiveRIGLimitLaw_def]
  infer_instance

/-- Closed-form probability-generating function of `passiveRIGLimitLaw P_Z β` on `[-1, 1]` when
`P_Z` has positive finite mean and `β > 0`. -/
theorem pgf_passiveRIGLimitLaw_of_abs_le_one {P_Z : Measure ℕ}
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    {β t : ℝ} (hβ : 0 < β) (ht : |t| ≤ 1) :
    TauCeti.Probability.pgf id (passiveRIGLimitLaw P_Z β) t =
      Real.exp (β⁻¹ * (∫ k : ℕ, (k : ℝ) ∂P_Z) *
        (TauCeti.Probability.pgf id (shiftedNatSizeBias P_Z) t - 1)) := by
  have _ : IsProbabilityMeasure (shiftedNatSizeBias P_Z) :=
    isProbabilityMeasure_shiftedNatSizeBias_of_integrable hZ1 hZpos
  rw [passiveRIGLimitLaw_def, pgf_compoundPoissonMeasure_of_abs_le_one _ _ ht,
    Real.coe_toNNReal _ (by positivity)]

/-- Random-sum realization of `passiveRIGLimitLaw P_Z β`: a Poisson number of independent
`shiftedNatSizeBias P_Z`-distributed jumps, independent of the Poisson count, has law
`passiveRIGLimitLaw P_Z β`. -/
theorem iIndepFun.hasLaw_sum_range_passiveRIGLimitLaw {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {P_Z : Measure ℕ} {β : ℝ} {N : Ω' → ℕ} {Ztilde : ℕ → Ω' → ℕ}
    (hZ_indep : iIndepFun Ztilde P')
    (hZ_law : ∀ j : ℕ, HasLaw (Ztilde j) (shiftedNatSizeBias P_Z) P')
    (hN : HasLaw N (poissonMeasure (Real.toNNReal (β⁻¹ * ∫ k : ℕ, (k : ℝ) ∂P_Z))) P')
    (hNZ : IndepFun N (fun ω' j ↦ Ztilde j ω') P') :
    HasLaw (fun ω' ↦ ∑ j ∈ Finset.range (N ω'), Ztilde j ω') (passiveRIGLimitLaw P_Z β) P' := by
  rw [passiveRIGLimitLaw_def]
  exact hZ_indep.hasLaw_sum_range_compoundPoissonMeasure hZ_law hN hNZ

/-- Weak continuity of `passiveRIGLimitLaw` in `ProbabilityMeasure ℕ` under singleton mass
convergence, positive-mean convergence, and convergence of `β` to a nonzero limit `β₀`. -/
theorem tendsto_passiveRIGLimitLaw {ι : Type*} {l : Filter ι}
    {P : ι → Measure ℕ} {P_Z : Measure ℕ} {β : ι → ℝ} {β₀ : ℝ}
    (hP1 : ∀ i, Integrable (fun k : ℕ ↦ (k : ℝ)) (P i))
    (hPpos : ∀ i, 0 < ∫ k : ℕ, (k : ℝ) ∂P i)
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hβ₀ : β₀ ≠ 0)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)))
    (hβ : Tendsto β l (𝓝 β₀)) :
    Tendsto (β := ProbabilityMeasure ℕ)
      (fun i ↦ ⟨passiveRIGLimitLaw (P i) (β i),
        isProbabilityMeasure_passiveRIGLimitLaw (hP1 i) (hPpos i) (β i)⟩) l
      (𝓝 ⟨passiveRIGLimitLaw P_Z β₀,
        isProbabilityMeasure_passiveRIGLimitLaw hZ1 hZpos β₀⟩) := by
  have hr : Tendsto (fun i ↦ Real.toNNReal ((β i)⁻¹ * ∫ k : ℕ, (k : ℝ) ∂P i)) l
      (𝓝 (Real.toNNReal (β₀⁻¹ * ∫ k : ℕ, (k : ℝ) ∂P_Z))) :=
    (continuous_real_toNNReal.tendsto _).comp ((hβ.inv₀ hβ₀).mul hmean)
  have hξ := tendsto_shiftedNatSizeBias hP1 hPpos hZ1 hZpos hmass hmean
  simpa only [passiveRIGLimitLaw_def, Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk] using
    tendsto_compoundPoissonMeasure hr hξ

end LimitLaw

/-! ### 2. Private Analytic and Combinatorial Helpers -/

section PrivateHelpers

private lemma min_le_rpow_two_thirds_mul_one_third {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ a ^ (2 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    rcases ha.eq_or_lt with rfl | ha_pos
    · positivity
    · calc a = a ^ ((2 / 3 : ℝ) + (1 / 3 : ℝ)) := by norm_num
        _ = a ^ (2 / 3 : ℝ) * a ^ (1 / 3 : ℝ) := Real.rpow_add ha_pos _ _
        _ ≤ a ^ (2 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := by
          gcongr
  · rw [min_eq_right hba]
    rcases hb.eq_or_lt with rfl | hb_pos
    · positivity
    · calc b = b ^ ((2 / 3 : ℝ) + (1 / 3 : ℝ)) := by norm_num
        _ = b ^ (2 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := Real.rpow_add hb_pos _ _
        _ ≤ a ^ (2 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := by
          gcongr

private lemma natCast_mul_rpow_one_third (k : ℕ) :
    (k : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) = (k : ℝ) ^ (4 / 3 : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    calc (k : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)
        = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (k : ℝ) ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add hk_pos _ _).symm
      _ = (k : ℝ) ^ (4 / 3 : ℝ) := by norm_num

private lemma natCast_le_rpow_four_thirds (k : ℕ) :
    (k : ℝ) ≤ (k : ℝ) ^ (4 / 3 : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  · have h1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 : ℝ) ≤ 4 / 3)

private lemma sum_filter_mem_passiveSubsetLaw_mul {m : ℕ} (P : Measure ℕ)
    (w : Fin m) (f : ℕ → ℝ) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) ↦ w ∈ A),
        (passiveSubsetLaw m P).real {A} * f A.card =
      ∑ k ∈ Finset.range (m + 1), P.real {k} * ((k : ℝ) / (m : ℝ)) * f k := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun A : Finset (Fin m) ↦ w ∈ A)
    (t := Finset.range (m + 1)) (g := Finset.card) (fun A _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A)))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let S : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard k
  have hfib : (Finset.univ.filter fun A : Finset (Fin m) ↦ w ∈ A).filter (fun A ↦ A.card = k) =
      S.filter (fun A ↦ w ∈ A) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_powersetCard,
      Finset.subset_univ]; exact and_comm
  rw [hfib]
  have hterm : ∀ A ∈ S.filter (fun A : Finset (Fin m) ↦ w ∈ A),
      (passiveSubsetLaw m P).real {A} * f A.card =
        (m.choose k : ℝ)⁻¹ * (P.real {k} * f k) := fun A hA ↦ by
    have hcard : A.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    rw [passiveSubsetLaw_real_singleton, hcard]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hU : (∑ _A ∈ S.filter (fun A : Finset (Fin m) ↦ w ∈ A), (m.choose k : ℝ)⁻¹) =
      (k : ℝ) / (m : ℝ) := by
    have hdirac := passiveSubsetLaw_real_mem (isPassiveRIGSizeLaw_dirac_iff.mpr hkm) w
    rw [integral_dirac] at hdirac
    have hset : {A : Finset (Fin m) | w ∈ A} =
        ((Finset.univ.filter fun A : Finset (Fin m) ↦ w ∈ A : Finset (Finset (Fin m))) :
          Set (Finset (Fin m))) := by ext A; simp
    rw [hset, ← sum_measureReal_singleton] at hdirac
    rw [← hdirac]
    symm
    calc ∑ A ∈ Finset.univ.filter fun A : Finset (Fin m) ↦ w ∈ A,
            (passiveSubsetLaw m (Measure.dirac k)).real {A}
        = ∑ A ∈ Finset.univ.filter fun A : Finset (Fin m) ↦ w ∈ A,
            if A.card = k then (m.choose k : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [passiveSubsetLaw_real_singleton, measureReal_def,
            Measure.dirac_apply' _ (measurableSet_singleton A.card)]
          by_cases hAk : A.card = k <;> simp [hAk]
      _ = ∑ _A ∈ (Finset.univ.filter fun A : Finset (Fin m) ↦ w ∈ A).filter
            (fun A ↦ A.card = k), (m.choose k : ℝ)⁻¹ := by
          rw [← Finset.sum_filter]
      _ = ∑ _A ∈ S.filter (fun A : Finset (Fin m) ↦ w ∈ A), (m.choose k : ℝ)⁻¹ := by rw [hfib]
  rw [hU]; ring

private lemma tendsto_one_add_div_pow_exp {ι : Type*} {l : Filter ι} {n : ι → ℕ} {u : ι → ℝ}
    {u₀ : ℝ} (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i ↦ (1 + u i / (n i : ℝ)) ^ n i) l (𝓝 (Real.exp u₀)) := by
  have hnR : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hdiv : Tendsto (fun i ↦ u i / (n i : ℝ)) l (𝓝 0) := hu.div_atTop hnR
  have hpos_den : ∀ᶠ i in l, 0 < 1 + u i / (n i : ℝ) := by
    filter_upwards [hdiv.eventually (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
    linarith [hi.1]
  have hn_pos : ∀ᶠ i in l, (0 : ℝ) < (n i : ℝ) := hnR.eventually_gt_atTop 0
  have hlog : Tendsto (fun i ↦ (n i : ℝ) * Real.log (1 + u i / (n i : ℝ))) l (𝓝 u₀) := by
    have h1add : Tendsto (fun i ↦ 1 + u i / (n i : ℝ)) l (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    have hlow : Tendsto (fun i ↦ u i / (1 + u i / (n i : ℝ))) l (𝓝 u₀) := by
      have hdiv' : Tendsto (fun i ↦ u i / (1 + u i / (n i : ℝ))) l (𝓝 (u₀ / 1)) :=
        hu.div h1add one_ne_zero
      simpa only [div_one] using hdiv'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu ?_ ?_
    · filter_upwards [hpos_den, hn_pos] with i h1 hn0
      have hlog_ge := Real.one_sub_inv_le_log_of_pos h1
      have hrew : (1 : ℝ) - (1 + u i / (n i : ℝ))⁻¹ =
          (u i / (n i : ℝ)) / (1 + u i / (n i : ℝ)) := by
        have h1ne : 1 + u i / (n i : ℝ) ≠ 0 := h1.ne'
        apply mul_right_cancel₀ h1ne
        rw [sub_mul, one_mul, inv_mul_cancel₀ h1ne, div_mul_cancel₀ _ h1ne]
        ring
      rw [hrew] at hlog_ge
      calc u i / (1 + u i / (n i : ℝ))
          = (n i : ℝ) * ((u i / (n i : ℝ)) / (1 + u i / (n i : ℝ))) := by
            field_simp [hn0.ne', h1.ne']
        _ ≤ (n i : ℝ) * Real.log (1 + u i / (n i : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_ge hn0.le
    · filter_upwards [hpos_den, hn_pos] with i h1 hn0
      have hlog_le : Real.log (1 + u i / (n i : ℝ)) ≤ u i / (n i : ℝ) := by
        simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos h1
      calc (n i : ℝ) * Real.log (1 + u i / (n i : ℝ))
          ≤ (n i : ℝ) * (u i / (n i : ℝ)) := mul_le_mul_of_nonneg_left hlog_le hn0.le
        _ = u i := mul_div_cancel₀ _ hn0.ne'
  refine ((Real.continuous_exp.tendsto u₀).comp hlog).congr' ?_
  filter_upwards [hpos_den] with i h1
  dsimp only [Function.comp_apply]
  rw [← Real.log_pow, Real.exp_log (pow_pos h1 _)]

private lemma passiveRIGGraph_degree_eq_surrogateSum_of_not_overlap {n m : ℕ}
    (D : Fin n → Finset (Fin m)) (w : Fin m)
    (hno : ¬ ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ w ∈ D j₁ ∧ w ∈ D j₂ ∧
      ∃ u : Fin m, u ≠ w ∧ u ∈ D j₁ ∧ u ∈ D j₂) :
    (SimpleGraph.passiveRIGGraph D).degree w =
      ∑ j : Fin n, if w ∈ D j then (D j).card - 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.passiveRIGGraph_neighborFinset_eq_biUnion]
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ.filter fun j : Fin n ↦ w ∈ D j : Finset (Fin n)) : Set (Fin n))
      (fun j ↦ (D j).erase w) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    simp only [Finset.mem_erase] at hu₁ hu₂
    exact hno ⟨j₁, j₂, hne, hj₁, hj₂, u, hu₁.1, hu₁.2, hu₂.2⟩
  rw [Finset.card_biUnion hdisj, ← Finset.sum_filter]
  exact Finset.sum_congr rfl fun j hj ↦
    Finset.card_erase_of_mem (Finset.mem_filter.mp hj).2

end PrivateHelpers

/-! ### 3. Finite-Sample Overlap Bound and Surrogate PGF Formula -/

section FiniteSample

private lemma uniformOn_powersetCard_real_overlap_le {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m)
    (w : Fin m) (A₁ : Finset (Fin m)) :
    (uniformOn ((Finset.univ : Finset (Fin m)).powersetCard k : Set (Finset (Fin m)))).real
        {A₂ : Finset (Fin m) | w ∈ A₂ ∧ ∃ u ∈ A₁.erase w, u ∈ A₂} ≤
      (A₁.card : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ) /
        ((m : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
  let U : Measure (Finset (Fin m)) :=
    uniformOn ((Finset.univ : Finset (Fin m)).powersetCard k : Set (Finset (Fin m)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle1 : U.real {A₂ : Finset (Fin m) | w ∈ A₂ ∧ ∃ u ∈ A₁.erase w, u ∈ A₂} ≤
      (k : ℝ) / (m : ℝ) := by
    rw [← Finset.uniformOn_powersetCard_real_mem_of_le hk w]
    exact measureReal_mono fun A₂ hA₂ ↦ hA₂.1
  have hle2 : U.real {A₂ : Finset (Fin m) | w ∈ A₂ ∧ ∃ u ∈ A₁.erase w, u ∈ A₂} ≤
      (A₁.card : ℝ) * (k : ℝ) ^ 2 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
    have hsub : {A₂ : Finset (Fin m) | w ∈ A₂ ∧ ∃ u ∈ A₁.erase w, u ∈ A₂} ⊆
        ⋃ u ∈ A₁.erase w, {A₂ : Finset (Fin m) | w ∈ A₂ ∧ u ∈ A₂} := by
      rintro A₂ ⟨hw, u, hu, huA₂⟩
      exact Set.mem_iUnion₂.mpr ⟨u, hu, hw, huA₂⟩
    refine (measureReal_mono hsub (measure_ne_top U _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    have hterm : ∀ u ∈ A₁.erase w,
        U.real {A₂ : Finset (Fin m) | w ∈ A₂ ∧ u ∈ A₂} =
          ((k * (k - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ) := fun u hu ↦
      Finset.uniformOn_powersetCard_real_mem_two_of_le hk (Finset.ne_of_mem_erase hu).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((A₁.erase w).card : ℝ) ≤ (A₁.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_erase_le)
    have hk_le : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [sq, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le k 1)) (Nat.cast_nonneg k)
    have hden_eq : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := Nat.cast_mul m (m - 1)
    rw [hden_eq]
    calc ((A₁.erase w).card : ℝ) * (((k * (k - 1) : ℕ) : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)))
        ≤ (A₁.card : ℝ) * ((k : ℝ) ^ 2 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) := by gcongr
      _ = (A₁.card : ℝ) * (k : ℝ) ^ 2 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by ring
  have hmin := (le_min hle1 hle2).trans
    (min_le_rpow_two_thirds_mul_one_third (by positivity) (by positivity))
  refine hmin.trans_eq ?_
  rw [Real.div_rpow (Nat.cast_nonneg k) hm_pos.le,
    Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
    Real.mul_rpow hm_pos.le hm1_pos.le,
    ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg k)]
  have hmul_k : (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ ((2 : ℕ) * (1 / 3 : ℝ)) =
      (k : ℝ) ^ (4 / 3 : ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · norm_num
    · rw [← Real.rpow_add (Nat.cast_pos.mpr hk_pos)]; norm_num
  have hmul_m : (m : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) = (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]; norm_num
  calc (k : ℝ) ^ (2 / 3 : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ) *
        ((A₁.card : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ ((2 : ℕ) * (1 / 3 : ℝ)) /
          ((m : ℝ) ^ (1 / 3 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)))
      = (A₁.card : ℝ) ^ (1 / 3 : ℝ) *
          ((k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ ((2 : ℕ) * (1 / 3 : ℝ))) /
          (((m : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ)) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
        ring
    _ = (A₁.card : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ) /
          ((m : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by rw [hmul_k, hmul_m]

private lemma prod_passiveSubsetLaw_real_overlap_le {m : ℕ} {P : Measure ℕ}
    (hP : IsPassiveRIGSizeLaw m P) (hm : 2 ≤ m) (w : Fin m) :
    ((passiveSubsetLaw m P).prod (passiveSubsetLaw m P)).real
        {p : Finset (Fin m) × Finset (Fin m) |
          w ∈ p.1 ∧ w ∈ p.2 ∧ ∃ u : Fin m, u ≠ w ∧ u ∈ p.1 ∧ u ∈ p.2} ≤
      (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) ^ 2 /
        ((m : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
  let ν := passiveSubsetLaw m P
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_passiveSubsetLaw hP
  let T : Finset (Fin m) → Set (Finset (Fin m)) :=
    fun A₁ ↦ {A₂ : Finset (Fin m) | w ∈ A₂ ∧ ∃ u ∈ A₁.erase w, u ∈ A₂}
  have hS : {p : Finset (Fin m) × Finset (Fin m) |
      w ∈ p.1 ∧ w ∈ p.2 ∧ ∃ u : Fin m, u ≠ w ∧ u ∈ p.1 ∧ u ∈ p.2} =
      ⋃ A₁ ∈ Finset.univ.filter (fun A : Finset (Fin m) ↦ w ∈ A),
        ({A₁} : Set (Finset (Fin m))) ×ˢ T A₁ := by
    ext ⟨A₁, A₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_prod, Set.mem_singleton_iff, T, Finset.mem_erase, exists_prop]
    exact ⟨fun ⟨h1, h2, u, hne, hu1, hu2⟩ ↦ ⟨A₁, h1, rfl, h2, u, ⟨hne, hu1⟩, hu2⟩,
      fun ⟨_, h1, hEq, h2, u, ⟨hne, hu1⟩, hu2⟩ ↦ ⟨hEq ▸ h1, h2, u, hne, hEq ▸ hu1, hu2⟩⟩
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ.filter fun A : Finset (Fin m) ↦ w ∈ A : Finset (Finset (Fin m))) :
        Set (Finset (Fin m)))
      (fun A₁ ↦ ({A₁} : Set (Finset (Fin m))) ×ˢ T A₁) := by
    intro A₁ _ A₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨B₁, B₂⟩ ⟨h1, _⟩ ⟨h2, _⟩
    exact hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
  have hmeas (A₁ : Finset (Fin m)) : MeasurableSet (({A₁} : Set (Finset (Fin m))) ×ˢ T A₁) :=
    (measurableSet_singleton A₁).prod (Set.toFinite _).measurableSet
  rw [hS, measureReal_biUnion_finset hdisj (fun A₁ _ ↦ hmeas A₁)]
  have hprod_term (A₁ : Finset (Fin m)) :
      ((passiveSubsetLaw m P).prod (passiveSubsetLaw m P)).real
          (({A₁} : Set (Finset (Fin m))) ×ˢ T A₁) =
        ν.real {A₁} * ν.real (T A₁) := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  simp_rw [hprod_term]
  have hT_le (A₁ : Finset (Fin m)) :
      ν.real (T A₁) ≤
        (A₁.card : ℝ) ^ (1 / 3 : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) *
          (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) := by
    rw [passiveSubsetLaw_real_apply hP, hP.integral_eq_sum_range, hP.integral_eq_sum_range,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [smul_eq_mul]
    calc P.real {k} *
          (uniformOn ((Finset.univ : Finset (Fin m)).powersetCard k :
            Set (Finset (Fin m)))).real (T A₁)
        ≤ P.real {k} *
            ((A₁.card : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ) /
              ((m : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (uniformOn_powersetCard_real_overlap_le hm hkm w A₁)
            measureReal_nonneg
      _ = (A₁.card : ℝ) ^ (1 / 3 : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) *
            (P.real {k} * (k : ℝ) ^ (4 / 3 : ℝ)) := by ring
  calc ∑ A₁ ∈ Finset.univ.filter (fun A : Finset (Fin m) ↦ w ∈ A), ν.real {A₁} * ν.real (T A₁)
      ≤ ∑ A₁ ∈ Finset.univ.filter (fun A : Finset (Fin m) ↦ w ∈ A),
          ν.real {A₁} * ((A₁.card : ℝ) ^ (1 / 3 : ℝ) /
            ((m : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) *
            (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P)) :=
        Finset.sum_le_sum fun A₁ _ ↦ mul_le_mul_of_nonneg_left (hT_le A₁) measureReal_nonneg
    _ = (∑ A₁ ∈ Finset.univ.filter (fun A : Finset (Fin m) ↦ w ∈ A),
            ν.real {A₁} * (A₁.card : ℝ) ^ (1 / 3 : ℝ)) *
          ((∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) /
            ((m : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ k ∈ Finset.range (m + 1),
            P.real {k} * ((k : ℝ) / (m : ℝ)) * (k : ℝ) ^ (1 / 3 : ℝ)) *
          ((∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) /
            ((m : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))) := by
        rw [sum_filter_mem_passiveSubsetLaw_mul P w (fun k ↦ (k : ℝ) ^ (1 / 3 : ℝ))]
    _ = (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) ^ 2 /
          ((m : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
        have hsum_eq : ∑ k ∈ Finset.range (m + 1),
            P.real {k} * ((k : ℝ) / (m : ℝ)) * (k : ℝ) ^ (1 / 3 : ℝ) =
            (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) / (m : ℝ) := by
          rw [hP.integral_eq_sum_range, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_eq_mul, ← natCast_mul_rpow_one_third k]; ring
        rw [hsum_eq]; ring

/-- **Finite-sample $4/3$-moment overlap bound**: for any passive random intersection graph
realization `IsPassiveRIG n m P D μ` with `2 ≤ m` and any vertex `w : Fin m`, the probability that
two distinct attribute subsets both contain `w` and share a second vertex `u ≠ w` is bounded by
`n ^ 2 / (m ^ 2 * (m - 1) ^ (1 / 3)) * (∫ k, k ^ (4 / 3) ∂P) ^ 2`. -/
theorem probReal_passiveRIG_overlap_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure ℕ} {D : Fin n → Ω → Finset (Fin m)} {μ : Measure Ω}
    (h : IsPassiveRIG n m P D μ) (hm : 2 ≤ m) (w : Fin m) :
    μ.real {ω | ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ w ∈ D j₁ ω ∧ w ∈ D j₂ ω ∧
        ∃ u : Fin m, u ≠ w ∧ u ∈ D j₁ ω ∧ u ∈ D j₂ ω} ≤
      (n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) *
        (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) ^ 2 := by
  let _ := h.isProbabilityMeasure
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  have hsub : {ω | ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ w ∈ D j₁ ω ∧ w ∈ D j₂ ω ∧
      ∃ u : Fin m, u ≠ w ∧ u ∈ D j₁ ω ∧ u ∈ D j₂ ω} ⊆
      ⋃ p ∈ pairs, {ω | w ∈ D p.1 ω ∧ w ∈ D p.2 ω ∧
        ∃ u : Fin m, u ≠ w ∧ u ∈ D p.1 ω ∧ u ∈ D p.2 ω} := by
    rintro ω ⟨j₁, j₂, hne, h1, h2, u, hu⟩
    exact Set.mem_iUnion₂.mpr ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      h1, h2, u, hu⟩
  have hpair (p : Fin n × Fin n) (hp : p ∈ pairs) :
      μ.real {ω | w ∈ D p.1 ω ∧ w ∈ D p.2 ω ∧
          ∃ u : Fin m, u ≠ w ∧ u ∈ D p.1 ω ∧ u ∈ D p.2 ω} ≤
        (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) ^ 2 /
          ((m : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hmap : μ.map (fun ω ↦ (D p.1 ω, D p.2 ω)) =
        (passiveSubsetLaw m P).prod (passiveSubsetLaw m P) := by
      rw [(h.iIndepFun.indepFun hne).map_prod_eq_prod_map_map
        (h.aemeasurable p.1) (h.aemeasurable p.2), (h.hasLaw p.1).map_eq, (h.hasLaw p.2).map_eq]
    have hlaw : HasLaw (fun ω ↦ (D p.1 ω, D p.2 ω))
        ((passiveSubsetLaw m P).prod (passiveSubsetLaw m P)) μ :=
      ⟨(h.aemeasurable p.1).prodMk (h.aemeasurable p.2), hmap⟩
    rw [hlaw.measureReal_eq
      (p := fun q : Finset (Fin m) × Finset (Fin m) ↦
        w ∈ q.1 ∧ w ∈ q.2 ∧ ∃ u : Fin m, u ≠ w ∧ u ∈ q.1 ∧ u ∈ q.2)
      (Set.toFinite _).measurableSet]
    exact prod_passiveSubsetLaw_real_overlap_le h.isPassiveRIGSizeLaw hm w
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hpair).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : pairs.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hle
  have hterm_nn : 0 ≤ (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) ^ 2 /
      ((m : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by positivity
  calc (pairs.card : ℝ) * ((∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) ^ 2 /
          ((m : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)))
      ≤ (n : ℝ) ^ 2 * ((∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) ^ 2 /
          ((m : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard hterm_nn
    _ = (n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) *
          (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P) ^ 2 := by ring

/-- **PGF comparison between exact degree and i.i.d. surrogate sum**: on `[-1, 1]`, the generating
functions of the vertex degree and the surrogate sum differ by at most twice the overlap event
probability. -/
theorem abs_pgf_passiveRIG_degree_sub_surrogateSum_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure ℕ} {D : Fin n → Ω → Finset (Fin m)} {μ : Measure Ω}
    (h : IsPassiveRIG n m P D μ) (w : Fin m) {t : ℝ} (ht : |t| ≤ 1) :
    |TauCeti.Probability.pgf
        (fun ω ↦ (SimpleGraph.passiveRIGGraph (fun j ↦ D j ω)).degree w) μ t -
      TauCeti.Probability.pgf
        (fun ω ↦ ∑ j : Fin n, if w ∈ D j ω then (D j ω).card - 1 else 0) μ t| ≤
      2 * μ.real {ω | ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ w ∈ D j₁ ω ∧ w ∈ D j₂ ω ∧
        ∃ u : Fin m, u ≠ w ∧ u ∈ D j₁ ω ∧ u ∈ D j₂ ω} := by
  let μPi : Measure (Fin n → Finset (Fin m)) := Measure.pi fun _ : Fin n ↦ passiveSubsetLaw m P
  have _ : IsProbabilityMeasure (passiveSubsetLaw m P) :=
    isProbabilityMeasure_passiveSubsetLaw h.isPassiveRIGSizeLaw
  have hpi : HasLaw (fun ω j ↦ D j ω) μPi μ := h.iIndepFun.hasLaw_pi h.hasLaw
  let dC : (Fin n → Finset (Fin m)) → ℕ := fun A ↦ (SimpleGraph.passiveRIGGraph A).degree w
  let sC : (Fin n → Finset (Fin m)) → ℕ :=
    fun A ↦ ∑ j : Fin n, if w ∈ A j then (A j).card - 1 else 0
  let B : Set (Fin n → Finset (Fin m)) :=
    {A | ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ w ∈ A j₁ ∧ w ∈ A j₂ ∧
      ∃ u : Fin m, u ≠ w ∧ u ∈ A j₁ ∧ u ∈ A j₂}
  have hd_eq : TauCeti.Probability.pgf
      (fun ω ↦ (SimpleGraph.passiveRIGGraph (fun j ↦ D j ω)).degree w) μ t =
      TauCeti.Probability.pgf dC μPi t := by
    rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def, ← hpi.map_eq,
      integral_map hpi.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hs_eq : TauCeti.Probability.pgf
      (fun ω ↦ ∑ j : Fin n, if w ∈ D j ω then (D j ω).card - 1 else 0) μ t =
      TauCeti.Probability.pgf sC μPi t := by
    rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def, ← hpi.map_eq,
      integral_map hpi.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hB_eq : μ.real {ω | ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ w ∈ D j₁ ω ∧ w ∈ D j₂ ω ∧
      ∃ u : Fin m, u ≠ w ∧ u ∈ D j₁ ω ∧ u ∈ D j₂ ω} = μPi.real B :=
    hpi.measureReal_eq (p := fun A ↦ A ∈ B) (Set.toFinite B).measurableSet
  rw [hd_eq, hs_eq, hB_eq, TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  have hpt (A : Fin n → Finset (Fin m)) :
      ‖t ^ dC A - t ^ sC A‖ ≤ Set.indicator B (fun _ ↦ (2 : ℝ)) A := by
    by_cases hA : A ∈ B
    · rw [Set.indicator_of_mem hA, Real.norm_eq_abs]
      have h1 : |t ^ dC A| ≤ 1 := by simpa only [abs_pow] using pow_le_one₀ (abs_nonneg t) ht
      have h2 : |t ^ sC A| ≤ 1 := by simpa only [abs_pow] using pow_le_one₀ (abs_nonneg t) ht
      linarith [abs_sub (t ^ dC A) (t ^ sC A)]
    · rw [Set.indicator_of_notMem hA]
      have heq : dC A = sC A := passiveRIGGraph_degree_eq_surrogateSum_of_not_overlap A w hA
      rw [heq, sub_self, norm_zero]
  calc |∫ A, (t ^ dC A - t ^ sC A) ∂μPi|
      ≤ ∫ A, ‖t ^ dC A - t ^ sC A‖ ∂μPi := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ A, Set.indicator B (fun _ ↦ (2 : ℝ)) A ∂μPi :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = 2 * μPi.real B := by
        rw [integral_indicator_const _ (Set.toFinite B).measurableSet, smul_eq_mul, mul_comm]

/-- **Exact PGF of the i.i.d. passive RIG surrogate sum**: for any realization
`IsPassiveRIG n m P D μ`, vertex `w : Fin m`, and `|t| ≤ 1`,
$$\mathrm{pgf}(S, \mu, t) = \left(1 + \frac{\mathbb{E}[X_1]}{m}
  \bigl(\mathrm{pgf}(\mathrm{shiftedNatSizeBias}(P), t) - 1\bigr)\right)^n.$$ -/
theorem pgf_passiveRIG_surrogateSum_eq {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure ℕ} {D : Fin n → Ω → Finset (Fin m)} {μ : Measure Ω}
    (h : IsPassiveRIG n m P D μ) (w : Fin m) {t : ℝ} (ht : |t| ≤ 1) :
    TauCeti.Probability.pgf
        (fun ω ↦ ∑ j : Fin n, if w ∈ D j ω then (D j ω).card - 1 else 0) μ t =
      (1 + (∫ k : ℕ, (k : ℝ) ∂P) / (m : ℝ) *
        (TauCeti.Probability.pgf id (shiftedNatSizeBias P) t - 1)) ^ n := by
  let g : Finset (Fin m) → ℕ := fun A ↦ if w ∈ A then A.card - 1 else 0
  let Y : Fin n → Ω → ℕ := fun j ω ↦ g (D j ω)
  have hsum_eq : (fun ω ↦ ∑ j : Fin n, if w ∈ D j ω then (D j ω).card - 1 else 0) =
      ∑ j : Fin n, Y j := by funext ω; simp [Y, g]
  have hY_indep : iIndepFun Y μ :=
    h.iIndepFun.comp (fun _ ↦ g) (fun _ ↦ measurable_of_countable _)
  have hY_meas (j : Fin n) : AEMeasurable (Y j) μ :=
    (measurable_of_countable g).comp_aemeasurable (h.aemeasurable j)
  rw [hsum_eq, TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hY_indep Finset.univ
    (fun j _ ↦ hY_meas j) ht]
  have hfactor (j : Fin n) :
      TauCeti.Probability.pgf (Y j) μ t =
        1 + (∫ k : ℕ, (k : ℝ) ∂P) / (m : ℝ) *
          (TauCeti.Probability.pgf id (shiftedNatSizeBias P) t - 1) := by
    have _ : IsProbabilityMeasure (passiveSubsetLaw m P) :=
      isProbabilityMeasure_passiveSubsetLaw h.isPassiveRIGSizeLaw
    have hlawY : TauCeti.Probability.pgf (Y j) μ t =
        ∫ A : Finset (Fin m), t ^ g A ∂passiveSubsetLaw m P := by
      rw [TauCeti.Probability.pgf_def, ← (h.hasLaw j).map_eq,
        integral_map (h.aemeasurable j) (measurable_of_countable _).aestronglyMeasurable]
    suffices hdiff : (∫ A : Finset (Fin m), (t ^ g A - 1) ∂passiveSubsetLaw m P) =
        (∫ k : ℕ, (k : ℝ) ∂P) / (m : ℝ) *
          (TauCeti.Probability.pgf id (shiftedNatSizeBias P) t - 1) by
      rw [integral_sub Integrable.of_finite (integrable_const 1), integral_const,
        probReal_univ, one_smul] at hdiff
      linarith
    have hfin : (∫ A : Finset (Fin m), (t ^ g A - 1) ∂passiveSubsetLaw m P) =
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) ↦ w ∈ A),
          (passiveSubsetLaw m P).real {A} * (t ^ (A.card - 1) - 1) := by
      rw [integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hw : w ∈ A <;> simp [g, hw]
    rw [hfin, sum_filter_mem_passiveSubsetLaw_mul P w (fun k ↦ t ^ (k - 1) - 1),
      Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hmean_nn : 0 ≤ ∫ k : ℕ, (k : ℝ) ∂P := integral_nonneg fun k ↦ Nat.cast_nonneg k
    rcases hmean_nn.eq_or_lt with hmean0 | hmean_pos
    · rw [← hmean0, zero_div, zero_mul]
      have hsum0 : ∑ k ∈ Finset.range (m + 1), P.real {k} * (k : ℝ) = 0 := by
        simpa only [smul_eq_mul] using
          (h.isPassiveRIGSizeLaw.integral_eq_sum_range (fun k : ℕ ↦ (k : ℝ))).symm.trans hmean0.symm
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg measureReal_nonneg (Nat.cast_nonneg k)).mp hsum0
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr' : r + 1 ∈ Finset.range (m + 1) :=
        Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hr) 1)
      have hterm0 : P.real {r + 1} * ((r + 1 : ℕ) : ℝ) = 0 := hzero (r + 1) hr'
      calc P.real {r + 1} * (((r + 1 : ℕ) : ℝ) / (m : ℝ)) * (t ^ r - 1)
          = (P.real {r + 1} * ((r + 1 : ℕ) : ℝ)) / (m : ℝ) * (t ^ r - 1) := by ring
        _ = 0 := by rw [hterm0, zero_div, zero_mul]
    · have _ : IsProbabilityMeasure (shiftedNatSizeBias P) :=
        isProbabilityMeasure_shiftedNatSizeBias_of_integrable
          h.isPassiveRIGSizeLaw.integrable_natCast hmean_pos
      have hsupp : ∀ r : ℕ, r ∉ Finset.range m → (shiftedNatSizeBias P).real {r} = 0 := by
        intro r hr
        rw [shiftedNatSizeBias_real_singleton_of_integrable
          h.isPassiveRIGSizeLaw.integrable_natCast r]
        have hlt : m < r + 1 := by simp only [Finset.mem_range, not_lt] at hr; omega
        rw [h.isPassiveRIGSizeLaw.real_singleton_eq_zero_of_lt hlt, mul_zero, zero_div]
      have hpgf_sum : TauCeti.Probability.pgf id (shiftedNatSizeBias P) t =
          ∑ r ∈ Finset.range m, (shiftedNatSizeBias P).real {r} * t ^ r := by
        rw [TauCeti.Probability.pgf_eq_tsum (shiftedNatSizeBias P) ht,
          tsum_eq_sum fun r hr ↦ by rw [hsupp r hr, zero_mul]]
      have hone_sum : (1 : ℝ) = ∑ r ∈ Finset.range m, (shiftedNatSizeBias P).real {r} := by
        have h1 := TauCeti.Probability.pgf_eq_tsum (shiftedNatSizeBias P) (t := 1) (by norm_num)
        rw [TauCeti.Probability.pgf_one, probReal_univ,
          tsum_eq_sum fun r hr ↦ by rw [hsupp r hr, zero_mul]] at h1
        simpa only [one_pow, mul_one] using h1
      have hsub_pgf : TauCeti.Probability.pgf id (shiftedNatSizeBias P) t - 1 =
          ∑ r ∈ Finset.range m, (shiftedNatSizeBias P).real {r} * (t ^ r - 1) := by
        calc TauCeti.Probability.pgf id (shiftedNatSizeBias P) t - 1
            = (∑ r ∈ Finset.range m, (shiftedNatSizeBias P).real {r} * t ^ r) -
                ∑ r ∈ Finset.range m, (shiftedNatSizeBias P).real {r} := by
              rw [hpgf_sum, ← hone_sum]
          _ = ∑ r ∈ Finset.range m, (shiftedNatSizeBias P).real {r} * (t ^ r - 1) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsub_pgf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [shiftedNatSizeBias_real_singleton_of_integrable
        h.isPassiveRIGSizeLaw.integrable_natCast r]
      have hmean_ne : (∫ k : ℕ, (k : ℝ) ∂P) ≠ 0 := hmean_pos.ne'
      field_simp [hmean_ne]
  rw [Finset.prod_congr rfl fun j _ ↦ hfactor j, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end FiniteSample

/-! ### 4. Theorem B (Bloznelis 2013, Theorem 3.1): Compound Poisson Degree Limit -/

section DegreeLimit

/-- **Theorem B (bounded $4/3$-moment form)**: if $n_i, m_i \to \infty$ with
$m_i / n_i \to \beta > 0$, each $P_i$ is a bounded-support size law on `m i` attributes with
singleton masses and first moments converging to those of $P_Z$ ($0 < \mathbb{E}[Z] < \infty$),
and the $4/3$-th moments of $P_i$ are eventually uniformly bounded, then the canonical passive RIG
degree distribution converges weakly in `ProbabilityMeasure ℕ` to `passiveRIGLimitLaw P_Z β`. -/
theorem tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds_le {ι : Type*} {l : Filter ι}
    {n m : ι → ℕ} {P : ι → Measure ℕ} {P_Z : Measure ℕ} {β C : ℝ}
    (w : ∀ i, Fin (m i))
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hP : ∀ i, IsPassiveRIGSizeLaw (m i) (P i))
    (hβ : 0 < β) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)))
    (h43 : ∀ᶠ i in l, ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i ≤ C) :
    Tendsto (β := ProbabilityMeasure ℕ)
      (fun i ↦ ⟨SimpleGraph.passiveRIGDegreeLaw (n i) (m i) (P i) (w i),
        SimpleGraph.isProbabilityMeasure_passiveRIGDegreeLaw (n i) (hP i) (w i)⟩) l
      (𝓝 ⟨passiveRIGLimitLaw P_Z β, isProbabilityMeasure_passiveRIGLimitLaw hZ1 hZpos β⟩) := by
  refine tendsto_probabilityMeasure_nat_of_tendsto_pgf_Ioo ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  simp only [ProbabilityMeasure.coe_mk]
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  have hnm : Tendsto (fun i ↦ (n i : ℝ) / (m i : ℝ)) l (𝓝 β⁻¹) := by
    have hinv := hmn.inv₀ hβ.ne'
    refine hinv.congr fun i ↦ inv_div (m i : ℝ) (n i : ℝ)
  have htv_sb : Tendsto (fun i ↦ tvDist (shiftedNatSizeBias (P i)) (shiftedNatSizeBias P_Z)) l
      (𝓝 0) :=
    tendsto_tvDist_shiftedNatSizeBias
      (Eventually.of_forall fun i ↦ (hP i).integrable_natCast) hZ1 hZpos hmass hmean
  have hpgf_sb : Tendsto (fun i ↦ TauCeti.Probability.pgf id (shiftedNatSizeBias (P i)) t) l
      (𝓝 (TauCeti.Probability.pgf id (shiftedNatSizeBias P_Z) t)) := by
    have _ : IsProbabilityMeasure (shiftedNatSizeBias P_Z) :=
      isProbabilityMeasure_shiftedNatSizeBias_of_integrable hZ1 hZpos
    rw [Metric.tendsto_nhds] at htv_sb ⊢
    intro ε hε
    filter_upwards [htv_sb ε hε] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hi
    rw [Real.dist_eq]
    exact (abs_pgf_sub_pgf_le_tvDist (shiftedNatSizeBias (P i)) (shiftedNatSizeBias P_Z)
      ht_abs).trans_lt hi
  let u : ι → ℝ := fun i ↦
    (n i : ℝ) / (m i : ℝ) * (∫ k : ℕ, (k : ℝ) ∂P i) *
      (TauCeti.Probability.pgf id (shiftedNatSizeBias (P i)) t - 1)
  let u₀ : ℝ := β⁻¹ * (∫ k : ℕ, (k : ℝ) ∂P_Z) *
    (TauCeti.Probability.pgf id (shiftedNatSizeBias P_Z) t - 1)
  have hu : Tendsto u l (𝓝 u₀) := (hnm.mul hmean).mul (hpgf_sb.sub_const 1)
  have hsurr : Tendsto (fun i ↦
      (1 + (∫ k : ℕ, (k : ℝ) ∂P i) / (m i : ℝ) *
        (TauCeti.Probability.pgf id (shiftedNatSizeBias (P i)) t - 1)) ^ n i) l
      (𝓝 (TauCeti.Probability.pgf id (passiveRIGLimitLaw P_Z β) t)) := by
    rw [pgf_passiveRIGLimitLaw_of_abs_le_one hZ1 hZpos hβ ht_abs]
    refine (tendsto_one_add_div_pow_exp hn hu).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hni
    have hniR : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hni.ne'
    dsimp only [u]
    congr 1
    field_simp [hniR]
  let err : ι → ℝ := fun i ↦
    2 * ((n i : ℝ) ^ 2 / ((m i : ℝ) ^ 2 * ((m i - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) *
      (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) ^ 2)
  have herr_zero : Tendsto err l (𝓝 0) := by
    have hm1 : Tendsto (fun i ↦ ((m i - 1 : ℕ) : ℝ)) l atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat 1).comp hm)
    have hrpow : Tendsto (fun i ↦ ((m i - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) l atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hm1
    have hbound_zero : Tendsto (fun i ↦
        2 * (((n i : ℝ) / (m i : ℝ)) ^ 2 * (max C 0) ^ 2 /
          ((m i - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))) l (𝓝 0) := by
      simpa only [mul_zero] using
        (((hnm.pow 2).mul_const ((max C 0) ^ 2)).div_atTop hrpow).const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
      (Eventually.of_forall fun i ↦ by dsimp only [err]; positivity) ?_
    filter_upwards [h43] with i hi
    have hint_nn : 0 ≤ ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i :=
      integral_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hint_le : ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i ≤ max C 0 := hi.trans (le_max_left C 0)
    have hsq : (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) ^ 2 ≤ (max C 0) ^ 2 := by gcongr
    have heq : err i = 2 * (((n i : ℝ) / (m i : ℝ)) ^ 2 *
        (∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) ^ 2 / ((m i - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
      dsimp only [err]; ring
    rw [heq]
    gcongr
  rw [Metric.tendsto_nhds] at hsurr herr_zero ⊢
  intro ε hε
  filter_upwards [hsurr (ε / 2) (half_pos hε), herr_zero (ε / 2) (half_pos hε),
    hm.eventually_ge_atTop 2] with i his hie him
  rw [Real.dist_eq] at his ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp only [err]; positivity)] at hie
  have hrig := isPassiveRIG_pi (n := n i) (hP i)
  have hpgf_deg :
      TauCeti.Probability.pgf id (SimpleGraph.passiveRIGDegreeLaw (n i) (m i) (P i) (w i)) t =
        TauCeti.Probability.pgf
          (fun ω : Fin (n i) → Finset (Fin (m i)) ↦ (SimpleGraph.passiveRIGGraph ω).degree (w i))
          (Measure.pi fun _ : Fin (n i) ↦ passiveSubsetLaw (m i) (P i)) t :=
    (TauCeti.Probability.HasLaw.pgf_eq (hrig.hasLaw_degree (w i)) t).symm
  have hdiff := (abs_pgf_passiveRIG_degree_sub_surrogateSum_le hrig (w i) ht_abs).trans
    (mul_le_mul_of_nonneg_left (probReal_passiveRIG_overlap_le hrig him (w i)) zero_le_two)
  rw [pgf_passiveRIG_surrogateSum_eq hrig (w i) ht_abs, ← hpgf_deg] at hdiff
  have htri := abs_sub_le
    (TauCeti.Probability.pgf id (SimpleGraph.passiveRIGDegreeLaw (n i) (m i) (P i) (w i)) t)
    ((1 + (∫ k : ℕ, (k : ℝ) ∂P i) / (m i : ℝ) *
      (TauCeti.Probability.pgf id (shiftedNatSizeBias (P i)) t - 1)) ^ n i)
    (TauCeti.Probability.pgf id (passiveRIGLimitLaw P_Z β) t)
  linarith

/-- **Theorem B (Bloznelis 2013, Theorem 3.1)**: canonical degree-law weak convergence in
`ProbabilityMeasure ℕ` under $n_i, m_i \to \infty$, $m_i / n_i \to \beta > 0$, singleton mass and
positive-mean convergence $P_i \to P_Z$, and convergence of the $4/3$-th moments of $P_i$. -/
theorem tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds {ι : Type*} {l : Filter ι}
    {n m : ι → ℕ} {P : ι → Measure ℕ} {P_Z : Measure ℕ} {β L : ℝ}
    (w : ∀ i, Fin (m i))
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hP : ∀ i, IsPassiveRIGSizeLaw (m i) (P i))
    (hβ : 0 < β) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)))
    (h43 : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) l (𝓝 L)) :
    Tendsto (β := ProbabilityMeasure ℕ)
      (fun i ↦ ⟨SimpleGraph.passiveRIGDegreeLaw (n i) (m i) (P i) (w i),
        SimpleGraph.isProbabilityMeasure_passiveRIGDegreeLaw (n i) (hP i) (w i)⟩) l
      (𝓝 ⟨passiveRIGLimitLaw P_Z β, isProbabilityMeasure_passiveRIGLimitLaw hZ1 hZpos β⟩) :=
  tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds_le (C := L + 1) w hn hm hP hβ hmn hZ1 hZpos
    hmass hmean ((h43.eventually (Iio_mem_nhds (lt_add_one L))).mono fun _ hi ↦ hi.le)

/-- Total-variation convergence of `SimpleGraph.passiveRIGDegreeLaw` to `passiveRIGLimitLaw P_Z β`
under the hypotheses of Theorem B. -/
theorem tendsto_tvDist_passiveRIGDegreeLaw_of_rpow_four_thirds {ι : Type*} {l : Filter ι}
    {n m : ι → ℕ} {P : ι → Measure ℕ} {P_Z : Measure ℕ} {β L : ℝ}
    (w : ∀ i, Fin (m i))
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hP : ∀ i, IsPassiveRIGSizeLaw (m i) (P i))
    (hβ : 0 < β) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)))
    (h43 : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) l (𝓝 L)) :
    Tendsto (fun i ↦
        tvDist (SimpleGraph.passiveRIGDegreeLaw (n i) (m i) (P i) (w i))
          (passiveRIGLimitLaw P_Z β)) l (𝓝 0) :=
  ((tfae_tendsto_probabilityMeasure_nat
    (fun i ↦ ⟨SimpleGraph.passiveRIGDegreeLaw (n i) (m i) (P i) (w i),
      SimpleGraph.isProbabilityMeasure_passiveRIGDegreeLaw (n i) (hP i) (w i)⟩)
    ⟨passiveRIGLimitLaw P_Z β, isProbabilityMeasure_passiveRIGLimitLaw hZ1 hZpos β⟩ l).out 1 2).mp
      (tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds w hn hm hP hβ hmn hZ1 hZpos hmass hmean h43)

section RealizationCorollaries

variable {ι : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {l : Filter ι}
  {n m : ι → ℕ} {P : ι → Measure ℕ} {D : ∀ i, Fin (n i) → Ω i → Finset (Fin (m i))}
  {μ : ∀ i, Measure (Ω i)} {P_Z : Measure ℕ} {β L : ℝ}

/-- Weak convergence in `ProbabilityMeasure ℕ` of vertex-degree laws for an arbitrary family of
`IsPassiveRIG` realizations under the hypotheses of Theorem B. -/
theorem tendsto_passiveRIGDegree_of_rpow_four_thirds
    (w : ∀ i, Fin (m i))
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hrig : ∀ i, IsPassiveRIG (n i) (m i) (P i) (D i) (μ i))
    (hβ : 0 < β) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)))
    (h43 : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) l (𝓝 L)) :
    Tendsto (β := ProbabilityMeasure ℕ)
      (fun i ↦
        ⟨(μ i).map fun ω ↦ (SimpleGraph.passiveRIGGraph (fun j ↦ D i j ω)).degree (w i),
          ((hrig i).hasLaw_degree (w i)).map_eq.symm ▸
            SimpleGraph.isProbabilityMeasure_passiveRIGDegreeLaw (n i)
              (hrig i).isPassiveRIGSizeLaw (w i)⟩) l
      (𝓝 ⟨passiveRIGLimitLaw P_Z β, isProbabilityMeasure_passiveRIGLimitLaw hZ1 hZpos β⟩) := by
  have hlaw := tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds w hn hm
    (fun i ↦ (hrig i).isPassiveRIGSizeLaw) hβ hmn hZ1 hZpos hmass hmean h43
  refine hlaw.congr fun i ↦ Subtype.ext ?_
  exact ((hrig i).hasLaw_degree (w i)).map_eq.symm

/-- Pointwise PMF convergence of vertex degrees for arbitrary `IsPassiveRIG` realizations under
the hypotheses of Theorem B. -/
theorem tendsto_passiveRIGDegree_real_singleton_of_rpow_four_thirds
    (w : ∀ i, Fin (m i))
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hrig : ∀ i, IsPassiveRIG (n i) (m i) (P i) (D i) (μ i))
    (hβ : 0 < β) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)))
    (h43 : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) l (𝓝 L)) (k : ℕ) :
    Tendsto (fun i ↦ (μ i).real
        {ω | (SimpleGraph.passiveRIGGraph (fun j ↦ D i j ω)).degree (w i) = k}) l
      (𝓝 ((passiveRIGLimitLaw P_Z β).real {k})) := by
  have hlaw := tendsto_iff_forall_tendsto_singleton_anyFilter.mp
    (tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds w hn hm
      (fun i ↦ (hrig i).isPassiveRIGSizeLaw) hβ hmn hZ1 hZpos hmass hmean h43) k
  refine hlaw.congr fun i ↦ ?_
  exact (((hrig i).hasLaw_degree (w i)).measureReal_eq (measurableSet_singleton k)).symm

/-- Upper-tail probability convergence `P(k ≤ deg(w))` for arbitrary `IsPassiveRIG` realizations
under the hypotheses of Theorem B. -/
theorem tendsto_passiveRIGDegree_real_Ici_of_rpow_four_thirds
    (w : ∀ i, Fin (m i))
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hrig : ∀ i, IsPassiveRIG (n i) (m i) (P i) (D i) (μ i))
    (hβ : 0 < β) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)))
    (h43 : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) l (𝓝 L)) (k : ℕ) :
    Tendsto (fun i ↦ (μ i).real
        {ω | k ≤ (SimpleGraph.passiveRIGGraph (fun j ↦ D i j ω)).degree (w i)}) l
      (𝓝 ((passiveRIGLimitLaw P_Z β).real (Set.Ici k))) := by
  let laws : ι → ProbabilityMeasure ℕ := fun i ↦
    ⟨SimpleGraph.passiveRIGDegreeLaw (n i) (m i) (P i) (w i),
      SimpleGraph.isProbabilityMeasure_passiveRIGDegreeLaw (n i)
        (hrig i).isPassiveRIGSizeLaw (w i)⟩
  let limLaw : ProbabilityMeasure ℕ :=
    ⟨passiveRIGLimitLaw P_Z β, isProbabilityMeasure_passiveRIGLimitLaw hZ1 hZpos β⟩
  have hlaw : ∀ r : ℕ, Tendsto (fun i ↦ (laws i : Measure ℕ).real (Set.Ici r)) l
      (𝓝 ((limLaw : Measure ℕ).real (Set.Ici r))) :=
    ((tfae_tendsto_probabilityMeasure_nat laws limLaw l).out 1 4).mp
      (tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds w hn hm
        (fun i ↦ (hrig i).isPassiveRIGSizeLaw) hβ hmn hZ1 hZpos hmass hmean h43)
  refine (hlaw k).congr fun i ↦ ?_
  exact (((hrig i).hasLaw_degree (w i)).measureReal_eq measurableSet_Ici).symm

/-- Convergence in distribution (`MeasureTheory.TendstoInDistribution`) of vertex degrees in
arbitrary `IsPassiveRIG` realizations to any random variable `dStar` with law
`passiveRIGLimitLaw P_Z β`. -/
theorem tendstoInDistribution_passiveRIGDegree_of_rpow_four_thirds
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [∀ i, IsProbabilityMeasure (μ i)] {dStar : Ω' → ℕ}
    (w : ∀ i, Fin (m i))
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hrig : ∀ i, IsPassiveRIG (n i) (m i) (P i) (D i) (μ i))
    (hβ : 0 < β) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)))
    (h43 : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) l (𝓝 L))
    (hdStar : HasLaw dStar (passiveRIGLimitLaw P_Z β) μ') :
    TendstoInDistribution
      (fun i ω ↦ (SimpleGraph.passiveRIGGraph (fun j ↦ D i j ω)).degree (w i)) l dStar μ μ' := by
  refine (tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton
    (fun i ↦ ((hrig i).hasLaw_degree (w i)).aemeasurable) hdStar.aemeasurable).mpr fun k ↦ ?_
  have hZeq : μ'.real (dStar ⁻¹' {k}) = (passiveRIGLimitLaw P_Z β).real {k} :=
    hdStar.measureReal_eq (measurableSet_singleton k)
  rw [hZeq]
  exact tendsto_passiveRIGDegree_real_singleton_of_rpow_four_thirds w hn hm hrig hβ hmn hZ1 hZpos
    hmass hmean h43 k

/-- Convergence in distribution of vertex degrees in arbitrary `IsPassiveRIG` realizations directly
to a compound Poisson random sum `∑ j ∈ Finset.range (N ω'), Ztilde j ω'`. -/
theorem tendstoInDistribution_passiveRIGDegree_compoundSum_of_rpow_four_thirds
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [∀ i, IsProbabilityMeasure (μ i)] {N : Ω' → ℕ} {Ztilde : ℕ → Ω' → ℕ}
    (w : ∀ i, Fin (m i))
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hrig : ∀ i, IsPassiveRIG (n i) (m i) (P i) (D i) (μ i))
    (hβ : 0 < β) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    (hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z) (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)))
    (h43 : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i) l (𝓝 L))
    (hZ_indep : iIndepFun Ztilde μ')
    (hZ_law : ∀ j : ℕ, HasLaw (Ztilde j) (shiftedNatSizeBias P_Z) μ')
    (hN : HasLaw N (poissonMeasure (Real.toNNReal (β⁻¹ * ∫ k : ℕ, (k : ℝ) ∂P_Z))) μ')
    (hNZ : IndepFun N (fun ω' j ↦ Ztilde j ω') μ') :
    TendstoInDistribution
      (fun i ω ↦ (SimpleGraph.passiveRIGGraph (fun j ↦ D i j ω)).degree (w i)) l
      (fun ω' ↦ ∑ j ∈ Finset.range (N ω'), Ztilde j ω') μ μ' :=
  tendstoInDistribution_passiveRIGDegree_of_rpow_four_thirds w hn hm hrig hβ hmn hZ1 hZpos hmass
    hmean h43 (hZ_indep.hasLaw_sum_range_passiveRIGLimitLaw hZ_law hN hNZ)

end RealizationCorollaries

end DegreeLimit

/-! ### 5. Automatic Normalization and Moment Tightness under $4/3$-Moment Bounds -/

section Tightness

/-- Automatic normalization of the limit size law `P_Z`: if `P_i` are passive RIG size laws with
eventually uniformly bounded first moments converging masswise along a nontrivial filter `l` to a
finite measure `P_Z`, then `P_Z` is automatically a probability measure. -/
theorem isProbabilityMeasure_of_passiveRIGSizeLaw_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {m : ι → ℕ} {P : ι → Measure ℕ} {P_Z : Measure ℕ} [IsFiniteMeasure P_Z] {C : ℝ}
    (hP : ∀ i, IsPassiveRIGSizeLaw (m i) (P i))
    (hC : ∀ᶠ i in l, ∫ k : ℕ, (k : ℝ) ∂P i ≤ C)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k}))) :
    IsProbabilityMeasure P_Z := by
  have _ : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ (hP i).isProbabilityMeasure
  exact isProbabilityMeasure_of_tendsto_real_singleton_of_integral_le
    (fun i ↦ (hP i).integrable_natCast) hC hmass

/-- Uniformly bounded $4/3$-th moments of passive RIG size laws imply $4/3$-th moment integrability
and the corresponding moment bound for any finite masswise limit `P_Z` along a nontrivial filter
`l`. -/
theorem integrable_rpow_four_thirds_of_passiveRIGSizeLaw_tendsto {ι : Type*} {l : Filter ι}
    [l.NeBot] {m : ι → ℕ} {P : ι → Measure ℕ} {P_Z : Measure ℕ} [IsFiniteMeasure P_Z] {C : ℝ}
    (hP : ∀ i, IsPassiveRIGSizeLaw (m i) (P i))
    (h43 : ∀ᶠ i in l, ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i ≤ C)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k}))) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ (4 / 3 : ℝ)) P_Z ∧
      ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P_Z ≤ C := by
  have hpart (N : ℕ) : ∑ k ∈ Finset.range N, P_Z.real {k} * (k : ℝ) ^ (4 / 3 : ℝ) ≤ C := by
    refine le_of_tendsto
      (tendsto_finsetSum (Finset.range N) fun k _ ↦ (hmass k).mul_const ((k : ℝ) ^ (4 / 3 : ℝ))) ?_
    filter_upwards [h43] with i hi
    have _ : IsProbabilityMeasure (P i) := (hP i).isProbabilityMeasure
    have hfin : ∑ k ∈ Finset.range N, (P i).real {k} * (k : ℝ) ^ (4 / 3 : ℝ) =
        ∫ k in (Finset.range N : Set ℕ), (k : ℝ) ^ (4 / 3 : ℝ) ∂P i := by
      rw [setIntegral_finset (Finset.range N) IntegrableOn.finset]
      exact Finset.sum_congr rfl fun k _ ↦ smul_eq_mul _ _
    rw [hfin]
    exact (setIntegral_le_integral ((hP i).integrable_rpow_natCast (4 / 3))
      (ae_of_all _ fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hi
  have hsumm : Summable (fun k : ℕ ↦ P_Z.real {k} * (k : ℝ) ^ (4 / 3 : ℝ)) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg measureReal_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)) hpart
  have hlin_lt : ∫⁻ k : ℕ, ENNReal.ofReal ((k : ℝ) ^ (4 / 3 : ℝ)) ∂P_Z < ∞ := by
    rw [lintegral_countable']
    have hterm_eq (k : ℕ) :
        ENNReal.ofReal ((k : ℝ) ^ (4 / 3 : ℝ)) * P_Z {k} =
          ENNReal.ofReal (P_Z.real {k} * (k : ℝ) ^ (4 / 3 : ℝ)) := by
      rw [mul_comm, measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top P_Z {k})]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg measureReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)) hsumm]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ (4 / 3 : ℝ)) P_Z := by
    refine ⟨AEStronglyMeasurable.of_discrete, ?_⟩
    rw [HasFiniteIntegral]
    simpa only [Real.eNorm_eq_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hlin_lt
  refine ⟨hint, ?_⟩
  rw [integral_countable hint]
  simp_rw [smul_eq_mul]
  exact hsumm.tsum_le_of_sum_range_le hpart

/-- Uniformly bounded $4/3$-th moments of passive RIG size laws give uniform integrability of the
first moments: masswise convergence to a finite measure `P_Z` along a nontrivial filter `l`
automatically implies `Integrable (fun k ↦ (k : ℝ)) P_Z` and convergence of first moments. -/
theorem tendsto_integral_natCast_of_rpow_four_thirds_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {m : ι → ℕ} {P : ι → Measure ℕ} {P_Z : Measure ℕ} [IsFiniteMeasure P_Z] {C : ℝ}
    (hP : ∀ i, IsPassiveRIGSizeLaw (m i) (P i))
    (h43 : ∀ᶠ i in l, ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i ≤ C)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k}))) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z ∧
      Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂P i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂P_Z)) := by
  have ⟨hZ43, hZ43_le⟩ := integrable_rpow_four_thirds_of_passiveRIGSizeLaw_tendsto hP h43 hmass
  have hZ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z :=
    hZ43.mono' AEStronglyMeasurable.of_discrete (ae_of_all _ fun k ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
      exact natCast_le_rpow_four_thirds k)
  refine ⟨hZ1, ?_⟩
  have hC_nn : 0 ≤ C := (integral_nonneg fun k ↦
    Real.rpow_nonneg (Nat.cast_nonneg k) _).trans hZ43_le
  have htail (μ : Measure ℕ) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
      (hμ43 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ (4 / 3 : ℝ)) μ)
      (hμC : ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂μ ≤ C) {N : ℕ} (hN : 0 < N) :
      ∫ k in Set.Ici N, (k : ℝ) ∂μ ≤ C / (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    have hle : (N : ℝ) ^ (1 / 3 : ℝ) * ∫ k in Set.Ici N, (k : ℝ) ∂μ ≤
        ∫ k in Set.Ici N, (k : ℝ) ^ (4 / 3 : ℝ) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hμ1.integrableOn.const_mul _) hμ43.integrableOn
        measurableSet_Ici fun k hk ↦ ?_
      calc (N : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ)
          ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) := by
            gcongr; exact Nat.cast_le.mpr hk
        _ = (k : ℝ) ^ (4 / 3 : ℝ) := by rw [mul_comm, natCast_mul_rpow_one_third]
    exact (le_div_iff₀' hN_pos).mpr (hle.trans ((setIntegral_le_integral hμ43
      (ae_of_all _ fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hμC))
  have hsplit (μ : Measure ℕ) [IsFiniteMeasure μ] (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
      (N : ℕ) :
      ∫ k : ℕ, (k : ℝ) ∂μ =
        (∑ k ∈ Finset.range N, μ.real {k} * (k : ℝ)) + ∫ k in Set.Ici N, (k : ℝ) ∂μ := by
    have hcompl : (Finset.range N : Set ℕ)ᶜ = Set.Ici N := by ext k; simp
    rw [← integral_add_compl (Finset.measurableSet (Finset.range N)) hμ1, hcompl,
      setIntegral_finset (Finset.range N) IntegrableOn.finset]
    simp_rw [smul_eq_mul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim_tail : Tendsto (fun N : ℕ ↦ C / (N : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim_tail) (ε / 3) (by positivity))
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hCN : C / (N : ℝ) ^ (1 / 3 : ℝ) < ε / 3 := by
    have h := hN₀ N (le_max_left N₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hhead : Tendsto (fun i ↦ ∑ k ∈ Finset.range N, (P i).real {k} * (k : ℝ)) l
      (𝓝 (∑ k ∈ Finset.range N, P_Z.real {k} * (k : ℝ))) :=
    tendsto_finsetSum (Finset.range N) fun k _ ↦ (hmass k).mul_const (k : ℝ)
  filter_upwards [(Metric.tendsto_nhds.mp hhead) (ε / 3) (by positivity), h43] with i hiH hi43
  have _ : IsProbabilityMeasure (P i) := (hP i).isProbabilityMeasure
  rw [Real.dist_eq] at hiH ⊢
  rw [hsplit (P i) (hP i).integrable_natCast N, hsplit P_Z hZ1 N]
  have ht1 : ∫ k in Set.Ici N, (k : ℝ) ∂P i ≤ C / (N : ℝ) ^ (1 / 3 : ℝ) :=
    htail (P i) (hP i).integrable_natCast ((hP i).integrable_rpow_natCast (4 / 3)) hi43 hN_pos
  have ht2 : ∫ k in Set.Ici N, (k : ℝ) ∂P_Z ≤ C / (N : ℝ) ^ (1 / 3 : ℝ) :=
    htail P_Z hZ1 hZ43 hZ43_le hN_pos
  have ht1_nn : 0 ≤ ∫ k in Set.Ici N, (k : ℝ) ∂P i :=
    setIntegral_nonneg measurableSet_Ici fun k _ ↦ Nat.cast_nonneg k
  have ht2_nn : 0 ≤ ∫ k in Set.Ici N, (k : ℝ) ∂P_Z :=
    setIntegral_nonneg measurableSet_Ici fun k _ ↦ Nat.cast_nonneg k
  rw [abs_lt] at hiH ⊢
  constructor <;> linarith

/-- **Automatic-normalization companion to Theorem B**: assuming only `[IsFiniteMeasure P_Z]`,
`[l.NeBot]`, masswise convergence `P i → P_Z`, positive mean of `P_Z`, and uniformly bounded
$4/3$-th moments of `P i`, both `IsProbabilityMeasure P_Z` and first-moment convergence are deduced
automatically, yielding weak convergence of `SimpleGraph.passiveRIGDegreeLaw` to
`passiveRIGLimitLaw P_Z β`. -/
theorem tendsto_passiveRIGDegreeLaw_of_isFiniteMeasure_of_rpow_four_thirds_le
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {n m : ι → ℕ} {P : ι → Measure ℕ} {P_Z : Measure ℕ} [IsFiniteMeasure P_Z] {β C : ℝ}
    (w : ∀ i, Fin (m i))
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hP : ∀ i, IsPassiveRIGSizeLaw (m i) (P i))
    (hβ : 0 < β) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    (hZpos : 0 < ∫ k : ℕ, (k : ℝ) ∂P_Z)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (P i).real {k}) l (𝓝 (P_Z.real {k})))
    (h43 : ∀ᶠ i in l, ∫ k : ℕ, (k : ℝ) ^ (4 / 3 : ℝ) ∂P i ≤ C) :
    IsProbabilityMeasure P_Z ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) P_Z ∧
      Tendsto (β := ProbabilityMeasure ℕ)
        (fun i ↦ ⟨SimpleGraph.passiveRIGDegreeLaw (n i) (m i) (P i) (w i),
          SimpleGraph.isProbabilityMeasure_passiveRIGDegreeLaw (n i) (hP i) (w i)⟩) l
        (𝓝 ⟨passiveRIGLimitLaw P_Z β, isProbabilityMeasure_passiveRIGLimitLaw
          (tendsto_integral_natCast_of_rpow_four_thirds_le hP h43 hmass).1 hZpos β⟩) := by
  have hC1 : ∀ᶠ i in l, ∫ k : ℕ, (k : ℝ) ∂P i ≤ C :=
    h43.mono fun i hi ↦ (integral_mono (hP i).integrable_natCast
      ((hP i).integrable_rpow_natCast (4 / 3)) natCast_le_rpow_four_thirds).trans hi
  have hprob : IsProbabilityMeasure P_Z :=
    isProbabilityMeasure_of_passiveRIGSizeLaw_tendsto hP hC1 hmass
  have ⟨hZ1, hmean⟩ := tendsto_integral_natCast_of_rpow_four_thirds_le hP h43 hmass
  exact ⟨hprob, hZ1,
    tendsto_passiveRIGDegreeLaw_of_rpow_four_thirds_le w hn hm hP hβ hmn hZ1 hZpos hmass hmean h43⟩

end Tightness

/-! ### 6. Explicit Positive and Degenerate Witnesses -/

section Witnesses

/-- Nontrivial witness: for deterministic 2-element attributes (`P_Z = Measure.dirac 2`) and
`β = 1`, `passiveRIGLimitLaw` equals `compoundPoissonMeasure 2 (Measure.dirac 1)`. -/
theorem passiveRIGLimitLaw_dirac_two_eq_compoundPoisson_dirac_one :
    passiveRIGLimitLaw (Measure.dirac 2) 1 =
      TauCeti.Probability.compoundPoissonMeasure 2 (Measure.dirac 1) := by
  rw [passiveRIGLimitLaw_def, shiftedNatSizeBias_dirac_two]
  simp

/-- Nontrivial witness: for deterministic 2-element attributes (`P_Z = Measure.dirac 2`) and
`β = 1`, `passiveRIGLimitLaw` recovers `poissonMeasure 2` (matching Erdős–Rényi random graphs
with average degree `2`). -/
theorem passiveRIGLimitLaw_dirac_two_eq_poissonMeasure :
    passiveRIGLimitLaw (Measure.dirac 2) 1 = poissonMeasure 2 := by
  rw [passiveRIGLimitLaw_dirac_two_eq_compoundPoisson_dirac_one,
    TauCeti.Probability.compoundPoissonMeasure_dirac]
  have hid : (fun n : ℕ ↦ n • (1 : ℕ)) = id := by funext n; simp
  rw [hid, Measure.map_id]

/-- Fixed-point witness: for `P_Z = poissonMeasure 1` and `β = 1`, `passiveRIGLimitLaw` equals
the Neyman Type A compound Poisson law `compoundPoissonMeasure 1 (poissonMeasure 1)`. -/
theorem passiveRIGLimitLaw_poissonMeasure_one :
    passiveRIGLimitLaw (poissonMeasure 1) 1 =
      TauCeti.Probability.compoundPoissonMeasure 1 (poissonMeasure 1) := by
  rw [passiveRIGLimitLaw_def, shiftedNatSizeBias_poissonMeasure_one,
    TauCeti.Probability.integral_natCast_poissonMeasure]
  simp

/-- Degenerate boundary witness: for `P_Z = Measure.dirac 0`, `passiveRIGLimitLaw` collapses to
`Measure.dirac 0` for every `β : ℝ`. -/
@[simp]
theorem passiveRIGLimitLaw_dirac_zero (β : ℝ) :
    passiveRIGLimitLaw (Measure.dirac 0) β = Measure.dirac 0 := by
  rw [passiveRIGLimitLaw_def]
  simp

end Witnesses

end ProbabilityTheory
