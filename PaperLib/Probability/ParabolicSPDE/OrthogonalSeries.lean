module

public import PaperLib.Probability.ParabolicSPDE.MartingaleIntegral

/-!
# Orthogonal Continuous $L^2$-Martingale Series

This module constructs the continuous $L^2$-martingale limit of an orthogonal series
$\sum_{n=0}^{\infty} X_n$ of continuous $L^2$ `ℱ`-martingales with bracket densities `q n`
on `[0, T]` and summable total expected bracket energy, proving:

1. `ProbabilityTheory.isStronglyPredictable_tsum_nonneg`: countable sums of nonnegative strongly
   predictable processes remain strongly predictable.
2. `ProbabilityTheory.integrable_tsum_nonneg_of_summable_integral`: Tonelli integrability and
   a.e. summability of a series of nonnegative integrable functions with summable integrals.
3. `ProbabilityTheory.exists_orthogonalMartingaleSeries`: the continuous $L^2$-martingale limit `S`
   with bracket density `∑' n, q n` and summed cross-variation density against any $L^2$ martingale
   `K` whose covariation densities `c n` are absolutely summable in $L^1$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section OrthogonalMartingaleSeries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma ennreal_toReal_tsum_ofReal {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (∑' n, ENNReal.ofReal (f n)).toReal = ∑' n, f n := by
  by_cases hs : Summable f
  · rw [← ENNReal.ofReal_tsum_of_nonneg hf hs, ENNReal.toReal_ofReal (tsum_nonneg hf)]
  · have htop : ∑' n, ENNReal.ofReal (f n) = ⊤ := by
      by_contra hne
      have hsumm := ENNReal.summable_toReal hne
      have heq : (fun n ↦ (ENNReal.ofReal (f n)).toReal) = f :=
        funext fun n ↦ ENNReal.toReal_ofReal (hf n)
      rw [heq] at hsumm
      exact hs hsumm
    rw [htop, ENNReal.toReal_top, tsum_eq_zero_of_not_summable hs]

/-- A countable sum of nonnegative strongly predictable processes is strongly predictable. -/
theorem isStronglyPredictable_tsum_nonneg {ℱ : Filtration ℝ≥0 mΩ}
    {q : ℕ → ℝ≥0 → Ω → ℝ} (hq_sp : ∀ n, IsStronglyPredictable ℱ (q n))
    (hq_nn : ∀ n s ω, 0 ≤ q n s ω) :
    IsStronglyPredictable ℱ (fun s ω ↦ ∑' n, q n s ω) := by
  have heq : (Function.uncurry fun s ω ↦ ∑' n, q n s ω) =
      fun p : ℝ≥0 × Ω ↦ (∑' n, ENNReal.ofReal (q n p.1 p.2)).toReal :=
    funext fun p ↦ (ennreal_toReal_tsum_ofReal (fun n ↦ hq_nn n p.1 p.2)).symm
  have hm_enn : Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ ∑' n, ENNReal.ofReal (q n p.1 p.2)) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun N ↦
      Finset.measurable_sum (range N) fun n _ ↦ ENNReal.measurable_ofReal.comp (hq_sp n).measurable
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry fun s ω ↦ ∑' n, q n s ω)
  rw [heq]
  exact hm_enn.ennreal_toReal.stronglyMeasurable

/-- Tonelli integrability and a.e. summability for a series of nonnegative integrable functions
whose integrals are summable. -/
theorem integrable_tsum_nonneg_of_summable_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf_int : ∀ n, Integrable (f n) μ)
    (hf_nn : ∀ n x, 0 ≤ f n x) (hsum : Summable (fun n ↦ ∫ x, f n x ∂μ)) :
    Integrable (fun x ↦ ∑' n, f n x) μ ∧
      (∀ᵐ x ∂μ, Summable (fun n ↦ f n x)) ∧
      ∫ x, (∑' n, f n x) ∂μ = ∑' n, ∫ x, f n x ∂μ := by
  have htsum_eq (x : α) : (∑' n, ENNReal.ofReal (f n x)).toReal = ∑' n, f n x :=
    ennreal_toReal_tsum_ofReal (fun n ↦ hf_nn n x)
  have hmeas_n (n : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (f n x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hf_int n).aemeasurable
  have hmeas : AEMeasurable (fun x ↦ ∑' n, ENNReal.ofReal (f n x)) μ := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact AEMeasurable.iSup fun N ↦ Finset.aemeasurable_fun_sum (range N) fun n _ ↦ hmeas_n n
  have hlint : ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ =
      ENNReal.ofReal (∑' n, ∫ x, f n x ∂μ) := by
    rw [lintegral_tsum hmeas_n]
    have hterm (n : ℕ) : ∫⁻ x, ENNReal.ofReal (f n x) ∂μ = ENNReal.ofReal (∫ x, f n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hf_int n) (.of_forall (hf_nn n))).symm
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg (hf_nn n)) hsum).symm
  have hfin : ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ < ⊤ := hlint ▸ ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ x ∂μ, ∑' n, ENNReal.ofReal (f n x) < ⊤ := ae_lt_top' hmeas hfin.ne
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun n ↦ f n x) := hae_lt.mono fun x hx ↦ by
    have hs := ENNReal.summable_toReal hx.ne
    simpa only [ENNReal.toReal_ofReal (hf_nn _ x)] using hs
  have hint : Integrable (fun x ↦ ∑' n, f n x) μ := by
    have hsm : AEStronglyMeasurable (fun x ↦ ∑' n, f n x) μ := by
      have : (fun x ↦ ∑' n, f n x) = fun x ↦ (∑' n, ENNReal.ofReal (f n x)).toReal :=
        funext fun x ↦ (htsum_eq x).symm
      rw [this]; exact hmeas.ennreal_toReal.aestronglyMeasurable
    refine ⟨hsm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : ∫⁻ x, ‖∑' n, f n x‖ₑ ∂μ ≤ ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal (tsum_nonneg fun n ↦ hf_nn n x), ← htsum_eq x]
      exact ENNReal.ofReal_toReal_le
    exact hle.trans_lt hfin
  have heq_int : ∫ x, (∑' n, f n x) ∂μ = ∑' n, ∫ x, f n x ∂μ := by
    have h1 : ENNReal.ofReal (∫ x, (∑' n, f n x) ∂μ) = ∫⁻ x, ENNReal.ofReal (∑' n, f n x) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ tsum_nonneg fun n ↦ hf_nn n x)
    have h2 : ∫⁻ x, ENNReal.ofReal (∑' n, f n x) ∂μ = ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ := by
      refine lintegral_congr_ae (hae_sum.mono fun x hx ↦ ?_)
      exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nn n x) hx
    have h3 : ENNReal.ofReal (∫ x, (∑' n, f n x) ∂μ) = ENNReal.ofReal (∑' n, ∫ x, f n x ∂μ) :=
      h1.trans (h2.trans hlint)
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ tsum_nonneg fun n ↦ hf_nn n x)
      (tsum_nonneg fun n ↦ integral_nonneg (hf_nn n))).mp h3
  exact ⟨hint, hae_sum, heq_int⟩

/-- Finite sums of strongly predictable processes remain strongly predictable. -/
theorem isStronglyPredictable_finsetSum {ι : Type*} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι)
    {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i ∈ s, IsStronglyPredictable ℱ (X i)) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∑ i ∈ s, X i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry fun t ω ↦ ∑ i ∈ ∅, X i t ω)
    have h0 : (Function.uncurry fun t ω ↦ ∑ i ∈ (∅ : Finset ι), X i t ω) =
        fun _ : ℝ≥0 × Ω ↦ (0 : ℝ) := by ext ⟨t, ω⟩; simp
    rw [h0]; exact stronglyMeasurable_const
  | insert a s ha ih =>
    have h1 : IsStronglyPredictable ℱ (X a) := hX a (Finset.mem_insert_self a s)
    have h2 : IsStronglyPredictable ℱ (fun t ω ↦ ∑ i ∈ s, X i t ω) :=
      ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    have heq : (fun t ω ↦ ∑ i ∈ insert a s, X i t ω) =
        fun t ω ↦ X a t ω + ∑ i ∈ s, X i t ω := by
      ext t ω; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

/-- Finite sums of martingales remain martingales. -/
theorem martingale_finset_sum {ι : Type*} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (s : Finset ι) {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i ∈ s, Martingale (X i) ℱ P) :
    Martingale (fun t ω ↦ ∑ i ∈ s, X i t ω) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun (t : ℝ≥0) (ω : Ω) ↦ ∑ i ∈ (∅ : Finset ι), X i t ω) = 0 := by ext t ω; simp
    rw [h0]; exact martingale_zero ℝ ℱ P
  | insert a s ha ih =>
    have h1 : Martingale (X a) ℱ P := hX a (Finset.mem_insert_self a s)
    have h2 : Martingale (fun t ω ↦ ∑ i ∈ s, X i t ω) ℱ P :=
      ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    have heq : (fun t ω ↦ ∑ i ∈ insert a s, X i t ω) =
        fun t ω ↦ X a t ω + ∑ i ∈ s, X i t ω := by
      ext t ω; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

/-- **Orthogonal $L^2$-martingale series**: given pairwise orthogonal continuous $L^2$
`ℱ`-martingales `X n` with bracket densities `q n` on `[0, T]` whose expected energies
`∫ q n d(timeMeasure T × P)` are summable, the partial sums converge in $L^2(P)$ (and a.s.
uniformly along a subsequence) to a continuous $L^2$ `ℱ`-martingale `S` with bracket density
`∑' n, q n`, satisfying the exact summed cross-variation density law against every $L^2$
martingale `K` whose covariation densities `c n` are absolutely summable in $L^1$. -/
theorem exists_orthogonalMartingaleSeries {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {X q : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ n, HasBracketDensity ℱ P T (X n) (q n))
    (horth : ∀ m n, m ≠ n → Martingale (fun t ω ↦ X m t ω * X n t ω) ℱ P)
    (hsum : Summable (fun n ↦ ∫ p, q n p.1 p.2 ∂((timeMeasure T).prod P))) :
    ∃ S : ℝ≥0 → Ω → ℝ,
      Martingale S ℱ P ∧ IsStronglyPredictable ℱ S ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω)) ∧ (S 0 =ᵐ[P] 0) ∧
      (∀ t : ℝ≥0, MemLp (S t) 2 P) ∧ (∀ t : ℝ≥0, S t =ᵐ[P] S (min t T)) ∧
      IsStronglyPredictable ℱ (fun s ω ↦ ∑' n, q n s ω) ∧
      Integrable (Function.uncurry fun s ω ↦ ∑' n, q n s ω) ((timeMeasure T).prod P) ∧
      Martingale (fun t ω ↦ S t ω ^ 2 - ∫ r in Set.Ioc 0 t, (∑' n, q n r ω) ∂nnvolume) ℱ P ∧
      ∀ (K : ℝ≥0 → Ω → ℝ) (c : ℕ → ℝ≥0 → Ω → ℝ) (c_tot : ℝ≥0 → Ω → ℝ),
        Martingale K ℱ P → (∀ t : ℝ≥0, MemLp (K t) 2 P) →
        (∀ n, HasCovariationDensity ℱ P T (X n) K (c n)) →
        Summable (fun n ↦ ∫ p, |c n p.1 p.2| ∂((timeMeasure T).prod P)) →
        IsStronglyPredictable ℱ c_tot → (∀ s ω, T < s → c_tot s ω = 0) →
        (∀ᵐ p ∂((timeMeasure T).prod P), HasSum (fun n ↦ c n p.1 p.2) (c_tot p.1 p.2)) →
        HasCovariationDensity ℱ P T S K c_tot := by
  let Sm (N : ℕ) : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ n ∈ range N, X n t ω
  let Qm (N : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ n ∈ range N, q n s ω
  let q_tot : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑' n, q n s ω
  have hSm_mart (N : ℕ) : Martingale (Sm N) ℱ P :=
    martingale_finset_sum (range N) fun n _ ↦ (hX n).1
  have hSm_cont (N : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ Sm N t ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, Continuous (fun t ↦ X n t ω) :=
      ae_all_iff.mpr fun n ↦ (hX n).2.2.1
    filter_upwards [hall] with ω hω
    dsimp only [Sm]
    fun_prop
  have hSm_mem (N : ℕ) (t : ℝ≥0) : MemLp (Sm N t) 2 P :=
    memLp_finsetSum (range N) fun n _ ↦ (hX n).2.2.2.1 t
  have hSm_zero (N : ℕ) (ω : Ω) : Sm N 0 ω = 0 := by
    simp [Sm, fun n ↦ (hX n).2.1 ω]
  have hSm_frozen (N : ℕ) (t : ℝ≥0) (ω : Ω) : Sm N t ω = Sm N (min t T) ω := by
    simp only [Sm]; refine Finset.sum_congr rfl fun n _ ↦ congrFun ((hX n).2.2.2.2.1 t) ω
  have hcross_int_zero (m n : ℕ) (hmn : m ≠ n) (t : ℝ≥0) : ∫ ω, X m t ω * X n t ω ∂P = 0 := by
    have hm := (horth m n hmn).setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hm
    rw [← hm]; simp [(hX m).2.1]
  have hIco_sq (M N : ℕ) (hMN : M ≤ N) (t : ℝ≥0) :
      ∫ ω, (Sm N t ω - Sm M t ω) ^ 2 ∂P ≤
        ∑ n ∈ Finset.Ico M N, ∫ p, q n p.1 p.2 ∂((timeMeasure T).prod P) := by
    have hdiff_eq (ω : Ω) : Sm N t ω - Sm M t ω = ∑ n ∈ Finset.Ico M N, X n t ω := by
      simp only [Sm]; exact (Finset.sum_Ico_eq_sub _ hMN).symm
    have hsq_exp (ω : Ω) : (Sm N t ω - Sm M t ω) ^ 2 =
        ∑ m ∈ Finset.Ico M N, ∑ n ∈ Finset.Ico M N, X m t ω * X n t ω := by
      rw [hdiff_eq, sq, Finset.sum_mul_sum]
    simp_rw [hsq_exp]
    have hinner (m : ℕ) : Integrable (fun ω ↦ ∑ n ∈ Finset.Ico M N, X m t ω * X n t ω) P :=
      integrable_finsetSum _ fun n _ ↦ ((hX m).2.2.2.1 t).integrable_mul ((hX n).2.2.2.1 t)
    rw [integral_finsetSum _ fun m _ ↦ hinner m]
    calc ∑ m ∈ Finset.Ico M N, ∫ ω, (∑ n ∈ Finset.Ico M N, X m t ω * X n t ω) ∂P
        = ∑ m ∈ Finset.Ico M N, ∑ n ∈ Finset.Ico M N, ∫ ω, X m t ω * X n t ω ∂P :=
          Finset.sum_congr rfl fun m _ ↦ integral_finsetSum _ fun n _ ↦
            ((hX m).2.2.2.1 t).integrable_mul ((hX n).2.2.2.1 t)
      _ = ∑ m ∈ Finset.Ico M N, ∫ ω, X m t ω ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.sum_eq_single m (fun n _ hnm ↦ hcross_int_zero m n hnm.symm t)
            (fun h ↦ absurd hm h)]
          simp only [sq]
      _ ≤ ∑ m ∈ Finset.Ico M N, ∫ p, q m p.1 p.2 ∂((timeMeasure T).prod P) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [(hX m).integral_sq_eq t]
          have hq_int := (hX m).2.2.2.2.2.2.2.2.1
          have hq_0 := (hX m).2.2.2.2.2.2.2.1
          have hq_nn := (hX m).2.2.2.2.2.2.1
          calc ∫ ω, (∫ r in Set.Ioc 0 t, q m r ω ∂nnvolume) ∂P
              ≤ ∫ ω, (∫ r in Set.Ioc 0 T, q m r ω ∂nnvolume) ∂P := by
                refine integral_mono_ae
                  (integrable_Ioc_of_integrable_prod hq_0 hq_int t)
                  (integrable_Ioc_of_integrable_prod hq_0 hq_int T) ?_
                filter_upwards [(hq_int.swap).prod_right_ae] with ω hω
                rw [timeMeasure_eq_nnvolume_restrict] at hω
                dsimp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair]
                  at hω
                rw [integral_Ioc_eq_of_eq_zero_gt hq_0 t ω]
                exact setIntegral_mono_set hω (.of_forall fun r ↦ hq_nn r ω)
                  (.of_forall (Set.Ioc_subset_Ioc_right (min_le_right t T)))
            _ = ∫ p, q m p.1 p.2 ∂((timeMeasure T).prod P) := by
                have hq_int' : Integrable (fun p : ℝ≥0 × Ω ↦ q m p.1 p.2)
                    ((timeMeasure T).prod P) := hq_int
                simpa only [timeMeasure_eq_nnvolume_restrict] using
                  (MeasureTheory.integral_prod_symm _ hq_int').symm
  have hcau (t : ℝ≥0) : CauchySeq (fun N ↦ (hSm_mem N t).toLp (Sm N t)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcau_sum :
        CauchySeq (fun N ↦ ∑ n ∈ range N, ∫ p, q n p.1 p.2 ∂((timeMeasure T).prod P)) :=
      hsum.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hcau_sum (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hsq_lt : ∫ ω, (Sm m t ω - Sm n t ω) ^ 2 ∂P < ε ^ 2 := by
      wlog hmn : m ≤ n generalizing m n
      · have hsym : (fun ω ↦ (Sm m t ω - Sm n t ω) ^ 2) = fun ω ↦ (Sm n t ω - Sm m t ω) ^ 2 := by
          ext ω; ring
        rw [hsym]; exact this n hn m hm (le_of_not_ge hmn)
      have hsym : (fun ω ↦ (Sm m t ω - Sm n t ω) ^ 2) = fun ω ↦ (Sm n t ω - Sm m t ω) ^ 2 := by
        ext ω; ring
      rw [hsym]
      refine (hIco_sq m n hmn t).trans_lt ?_
      have hd := hN₀ n hn m hm
      rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hmn] at hd
      exact (le_abs_self _).trans_lt hd
    have hcoe : eLpNorm (⇑((hSm_mem m t).toLp (Sm m t) - (hSm_mem n t).toLp (Sm n t))) 2 P =
        eLpNorm (Sm m t - Sm n t) 2 P :=
      eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
        ((hSm_mem m t).coeFn_toLp.sub (hSm_mem n t).coeFn_toLp))
    rw [hcoe]
    have h1 := eLpNorm_two_sq_eq_ofReal_integral_sq ((hSm_mem m t).sub (hSm_mem n t))
    have hsq_toReal : (eLpNorm (Sm m t - Sm n t) 2 P).toReal ^ 2 =
        ∫ ω, (Sm m t ω - Sm n t ω) ^ 2 ∂P := by
      have htr := congrArg ENNReal.toReal h1
      rw [← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htr
      simpa only [Real.rpow_two, Pi.sub_apply] using htr
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (Sm m t - Sm n t) 2 P)]
  obtain ⟨S, hS_mart, hS_sp, hS_lim, _, _, _, hS_path⟩ :=
    exists_continuous_martingale_of_cauchySeq_Lp (hp := ⟨one_le_two⟩)
      hSm_mart hSm_cont hSm_mem hcau
  have hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω) := hS_path.mono fun _ h ↦ h.1
  have hS_mem (t : ℝ≥0) : MemLp (S t) 2 P := (hS_lim t).1
  have hS_eLp (t : ℝ≥0) : Tendsto (fun N ↦ eLpNorm (Sm N t - S t) 2 P) atTop (𝓝 0) := (hS_lim t).2
  have hS_zero : S 0 =ᵐ[P] 0 := by
    have heq (N : ℕ) : eLpNorm (Sm N 0 - S 0) 2 P = eLpNorm (S 0) 2 P := by
      have h0 : Sm N 0 - S 0 = -S 0 := by ext ω; simp [hSm_zero]
      rw [h0, eLpNorm_neg]
    have hconst : Tendsto (fun _ : ℕ ↦ eLpNorm (S 0) 2 P) atTop (𝓝 0) := by
      simpa only [heq] using hS_eLp 0
    have hz : eLpNorm (S 0) 2 P = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    exact (eLpNorm_eq_zero_iff two_ne_zero).mp hz
  have hS_frozen (t : ℝ≥0) : S t =ᵐ[P] S (min t T) := by
    have hle (N : ℕ) : eLpNorm (S t - S (min t T)) 2 P ≤
        eLpNorm (Sm N t - S t) 2 P + eLpNorm (Sm N (min t T) - S (min t T)) 2 P := by
      have hsub : S t - S (min t T) = -(Sm N t - S t) + (Sm N (min t T) - S (min t T)) := by
        ext ω; simp [hSm_frozen N t ω]
      rw [hsub]
      refine (eLpNorm_add_le one_le_two).trans_eq ?_
      rw [eLpNorm_neg]
    have htend : Tendsto (fun N ↦ eLpNorm (Sm N t - S t) 2 P +
        eLpNorm (Sm N (min t T) - S (min t T)) 2 P) atTop (𝓝 0) := by
      simpa only [add_zero] using (hS_eLp t).add (hS_eLp (min t T))
    have hz : eLpNorm (S t - S (min t T)) 2 P = 0 :=
      le_antisymm (ge_of_tendsto htend (.of_forall hle)) bot_le
    have hdiff := (eLpNorm_eq_zero_iff two_ne_zero).mp hz
    exact hdiff.mono fun ω hω ↦ sub_eq_zero.mp hω
  have hqtot_sp : IsStronglyPredictable ℱ q_tot :=
    isStronglyPredictable_tsum_nonneg (fun n ↦ (hX n).2.2.2.2.2.1) (fun n ↦ (hX n).2.2.2.2.2.2.1)
  have hqtot_0 : ∀ s ω, T < s → q_tot s ω = 0 := fun s ω hs ↦ by
    simp [q_tot, fun n ↦ (hX n).2.2.2.2.2.2.2.1 s ω hs]
  obtain ⟨hqtot_int, hq_ae_sum, hqtot_int_eq⟩ := integrable_tsum_nonneg_of_summable_integral
    (fun n ↦ (hX n).2.2.2.2.2.2.2.2.1) (fun n p ↦ (hX n).2.2.2.2.2.2.1 p.1 p.2) hsum
  have hQm_int (N : ℕ) : Integrable (Function.uncurry (Qm N)) ((timeMeasure T).prod P) :=
    integrable_finsetSum (range N) fun n _ ↦ (hX n).2.2.2.2.2.2.2.2.1
  have hQm_0 (N : ℕ) : ∀ s ω, T < s → Qm N s ω = 0 := fun s ω hs ↦ by
    simp [Qm, fun n ↦ (hX n).2.2.2.2.2.2.2.1 s ω hs]
  have hS_bracket :
      Martingale (fun t ω ↦ S t ω ^ 2 - ∫ r in Set.Ioc 0 t, q_tot r ω ∂nnvolume) ℱ P := by
    have hY_sa : StronglyAdapted ℱ
        (fun t ω ↦ S t ω ^ 2 - ∫ r in Set.Ioc 0 t, q_tot r ω ∂nnvolume) := fun t ↦
      ((hS_mart.stronglyAdapted t).pow 2).sub
        ((hqtot_sp.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t)
    have hXm (N : ℕ) :
        Martingale (fun t ω ↦ Sm N t ω ^ 2 - ∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume) ℱ P := by
      have hdiag : Martingale (fun t ω ↦ ∑ n ∈ range N,
          (X n t ω ^ 2 - ∫ r in Set.Ioc 0 t, q n r ω ∂nnvolume)) ℱ P :=
        martingale_finset_sum (range N) fun n _ ↦ (hX n).2.2.2.2.2.2.2.2.2
      have hoff : Martingale (fun t ω ↦ ∑ m ∈ range N, ∑ n ∈ (range N).erase m,
          X m t ω * X n t ω) ℱ P :=
        martingale_finset_sum (range N) fun m _ ↦
          martingale_finset_sum _ fun n hn ↦ horth m n (Finset.ne_of_mem_erase hn).symm
      have hsum_mart := hdiag.add hoff
      have hsa_N : StronglyAdapted ℱ
          (fun t ω ↦ Sm N t ω ^ 2 - ∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume) := fun t ↦
        ((hSm_mart N).stronglyAdapted t |>.pow 2).sub
          (((isStronglyPredictable_finsetSum (range N) fun n _ ↦
            (hX n).2.2.2.2.2.1).isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t)
      refine hsum_mart.congr hsa_N fun t ↦ ?_
      have hall : ∀ᵐ ω ∂P, ∀ n ∈ range N, Integrable (fun r ↦ q n r ω) (timeMeasure T) :=
        ae_ball_iff (Finset.countable_toSet _) |>.mpr fun n _ ↦
          ((hX n).2.2.2.2.2.2.2.2.1.swap).prod_right_ae
      filter_upwards [hall] with ω hω
      have hint_sum : ∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume =
          ∑ n ∈ range N, ∫ r in Set.Ioc 0 t, q n r ω ∂nnvolume := by
        rw [integral_Ioc_eq_of_eq_zero_gt (hQm_0 N) t ω]
        simp_rw [fun n ↦ integral_Ioc_eq_of_eq_zero_gt (hX n).2.2.2.2.2.2.2.1 t ω]
        exact integral_finsetSum (range N) fun n hn ↦ by
          have hn' := hω n hn
          rw [timeMeasure_eq_nnvolume_restrict] at hn'
          exact hn'.mono_measure
            (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl)
      have hsq_split : Sm N t ω ^ 2 =
          (∑ n ∈ range N, X n t ω ^ 2) + ∑ m ∈ range N, ∑ n ∈ (range N).erase m,
            X m t ω * X n t ω := by
        simp only [Sm, sq, Finset.sum_mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [← Finset.add_sum_erase _ _ hm]
      dsimp only [Pi.add_apply]
      rw [hsq_split, hint_sum, Finset.sum_sub_distrib]; ring
    refine martingale_of_tendsto_eLpNorm_one hXm hY_sa fun t ↦ ?_
    have hterm1 : Tendsto (fun N ↦ eLpNorm (fun ω ↦ Sm N t ω ^ 2 - S t ω ^ 2) 1 P) atTop (𝓝 0) := by
      have hle (N : ℕ) : eLpNorm (fun ω ↦ Sm N t ω ^ 2 - S t ω ^ 2) 1 P ≤
          eLpNorm (Sm N t - S t) 2 P * (eLpNorm (Sm N t - S t) 2 P + 2 * eLpNorm (S t) 2 P) := by
        have hfac : (fun ω ↦ Sm N t ω ^ 2 - S t ω ^ 2) =
            (Sm N t - S t) • ((Sm N t - S t) + (2 : ℝ) • S t) := by
          ext ω; simp [smul_eq_mul]; ring
        rw [hfac]
        refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (r := 1)
          one_pos).trans (mul_le_mul_right ?_ _)
        refine (eLpNorm_add_le one_le_two).trans_eq ?_
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal two_pos.le, ENNReal.ofReal_ofNat]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ bot_le) hle
      have hsum' : Tendsto (fun N ↦ eLpNorm (Sm N t - S t) 2 P + 2 * eLpNorm (S t) 2 P)
          atTop (𝓝 (0 + 2 * eLpNorm (S t) 2 P)) := (hS_eLp t).add tendsto_const_nhds
      have hne : (0 : ℝ≥0∞) + 2 * eLpNorm (S t) 2 P ≠ ⊤ := by
        rw [zero_add]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hS_mem t).eLpNorm_ne_top
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul (hS_eLp t) (Or.inr hne) hsum' (Or.inr ENNReal.zero_ne_top)
    have hterm2_real : Tendsto (fun N ↦ ∫ p, |Qm N p.1 p.2 - q_tot p.1 p.2|
        ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
      have heq (N : ℕ) : ∫ p, |Qm N p.1 p.2 - q_tot p.1 p.2| ∂((timeMeasure T).prod P) =
          (∑' n, ∫ p, q n p.1 p.2 ∂((timeMeasure T).prod P)) -
            ∑ n ∈ range N, ∫ p, q n p.1 p.2 ∂((timeMeasure T).prod P) := by
        have hae : (fun p : ℝ≥0 × Ω ↦ |Qm N p.1 p.2 - q_tot p.1 p.2|) =ᵐ[(timeMeasure T).prod P]
            fun p ↦ q_tot p.1 p.2 - Qm N p.1 p.2 :=
          hq_ae_sum.mono fun p hp ↦ by
            have hle : Qm N p.1 p.2 ≤ q_tot p.1 p.2 :=
              hp.sum_le_tsum (range N) fun n _ ↦ (hX n).2.2.2.2.2.2.1 p.1 p.2
            dsimp only
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hqtot_int' : Integrable (fun p : ℝ≥0 × Ω ↦ q_tot p.1 p.2) ((timeMeasure T).prod P) :=
          hqtot_int
        have hQm_int' : Integrable (fun p : ℝ≥0 × Ω ↦ Qm N p.1 p.2) ((timeMeasure T).prod P) :=
          hQm_int N
        have hqtot_eq' : ∫ p, q_tot p.1 p.2 ∂((timeMeasure T).prod P) =
            ∑' n, ∫ p, q n p.1 p.2 ∂((timeMeasure T).prod P) := hqtot_int_eq
        have hq_int_n (n : ℕ) : Integrable (fun p : ℝ≥0 × Ω ↦ q n p.1 p.2)
            ((timeMeasure T).prod P) := (hX n).2.2.2.2.2.2.2.2.1
        rw [integral_congr_ae hae, integral_sub hqtot_int' hQm_int', hqtot_eq']
        dsimp only [Qm]
        rw [integral_finsetSum (range N) fun n _ ↦ hq_int_n n]
      simp_rw [heq]
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' n, ∫ p, q n p.1 p.2 ∂((timeMeasure T).prod P))).sub
          hsum.hasSum.tendsto_sum_nat
    have hterm2 : Tendsto (fun N ↦ eLpNorm (fun ω ↦
        (∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume) -
        (∫ r in Set.Ioc 0 t, q_tot r ω ∂nnvolume)) 1 P) atTop (𝓝 0) := by
      have hle (N : ℕ) : eLpNorm (fun ω ↦
          (∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 t, q_tot r ω ∂nnvolume)) 1 P ≤
          ENNReal.ofReal (∫ p, |Qm N p.1 p.2 - q_tot p.1 p.2| ∂((timeMeasure T).prod P)) := by
        have h0_sub : ∀ s ω, T < s → Qm N s ω - q_tot s ω = 0 := fun s ω hs ↦ by
          simp [hQm_0 N s ω hs, hqtot_0 s ω hs]
        have hae : (fun ω ↦ (∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume) -
            (∫ r in Set.Ioc 0 t, q_tot r ω ∂nnvolume)) =ᵐ[P]
            fun ω ↦ ∫ r in Set.Ioc 0 t, (Qm N r ω - q_tot r ω) ∂nnvolume := by
          filter_upwards [((hQm_int N).swap).prod_right_ae,
            (hqtot_int.swap).prod_right_ae] with ω h1 h2
          rw [timeMeasure_eq_nnvolume_restrict] at h1 h2
          dsimp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair] at h1 h2
          have hsub_m : nnvolume.restrict (Set.Ioc 0 (min t T)) ≤
              nnvolume.restrict (Set.Ioc 0 T) :=
            Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl
          rw [integral_Ioc_eq_of_eq_zero_gt (hQm_0 N) t ω,
            integral_Ioc_eq_of_eq_zero_gt hqtot_0 t ω,
            integral_Ioc_eq_of_eq_zero_gt h0_sub t ω,
            ← integral_sub (h1.mono_measure hsub_m) (h2.mono_measure hsub_m)]
        rw [eLpNorm_congr_ae hae]
        exact eLpNorm_one_integral_Ioc_le h0_sub ((hQm_int N).sub hqtot_int) t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hterm2_real)
        (fun _ ↦ bot_le) hle
    have hsplit (N : ℕ) : eLpNorm
        ((fun ω ↦ Sm N t ω ^ 2 - ∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume) -
          (fun ω ↦ S t ω ^ 2 - ∫ r in Set.Ioc 0 t, q_tot r ω ∂nnvolume)) 1 P ≤
        eLpNorm (fun ω ↦ Sm N t ω ^ 2 - S t ω ^ 2) 1 P +
        eLpNorm (fun ω ↦ (∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 t, q_tot r ω ∂nnvolume)) 1 P := by
      have heq :
          (fun ω ↦ Sm N t ω ^ 2 - ∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume) -
            (fun ω ↦ S t ω ^ 2 - ∫ r in Set.Ioc 0 t, q_tot r ω ∂nnvolume) =
          (fun ω ↦ Sm N t ω ^ 2 - S t ω ^ 2) -
            (fun ω ↦ (∫ r in Set.Ioc 0 t, Qm N r ω ∂nnvolume) -
              (∫ r in Set.Ioc 0 t, q_tot r ω ∂nnvolume)) := by ext ω; simp; ring
      rw [heq]
      exact eLpNorm_sub_le le_rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hterm1.add hterm2) (fun _ ↦ bot_le) hsplit
  refine ⟨S, hS_mart, hS_sp, hS_cont, hS_zero, hS_mem, hS_frozen, hqtot_sp, hqtot_int,
    hS_bracket, ?_⟩
  intro K c c_tot hK hK₂ hcov hcsum hctot_sp hctot_0 hctot_sum
  obtain ⟨habs_int, habs_ae_sum, habs_int_eq⟩ := integrable_tsum_nonneg_of_summable_integral
    (fun n ↦ (hcov n).2.2.1.norm) (fun n p ↦ abs_nonneg (c n p.1 p.2)) hcsum
  have hctot_int : Integrable (Function.uncurry c_tot) ((timeMeasure T).prod P) := by
    refine habs_int.mono' (hctot_sp.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
    filter_upwards [habs_ae_sum, hctot_sum] with ⟨s, ω⟩ h1 h2
    dsimp only [Function.uncurry_apply_pair] at h1 ⊢
    rw [← h2.tsum_eq]
    exact norm_tsum_le_tsum_norm h1
  refine ⟨hctot_sp, hctot_0, hctot_int, ?_⟩
  let Cm (N : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ n ∈ range N, c n s ω
  have hCm_int (N : ℕ) : Integrable (Function.uncurry (Cm N)) ((timeMeasure T).prod P) :=
    integrable_finsetSum (range N) fun n _ ↦ (hcov n).2.2.1
  have hCm_0 (N : ℕ) : ∀ s ω, T < s → Cm N s ω = 0 := fun s ω hs ↦ by
    simp [Cm, fun n ↦ (hcov n).2.1 s ω hs]
  have hY_sa : StronglyAdapted ℱ
      (fun t ω ↦ S t ω * K t ω - ∫ r in Set.Ioc 0 t, c_tot r ω ∂nnvolume) := fun t ↦
    ((hS_mart.stronglyAdapted t).mul (hK.stronglyAdapted t)).sub
      ((hctot_sp.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t)
  have hXm (N : ℕ) :
      Martingale (fun t ω ↦ Sm N t ω * K t ω - ∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume) ℱ P := by
    have hsum_mart := martingale_finset_sum (range N) fun n _ ↦ (hcov n).2.2.2
    have hsa_N : StronglyAdapted ℱ
        (fun t ω ↦ Sm N t ω * K t ω - ∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume) := fun t ↦
      (((hSm_mart N).stronglyAdapted t).mul (hK.stronglyAdapted t)).sub
        (((isStronglyPredictable_finsetSum (range N) fun n _ ↦
          (hcov n).1).isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t)
    refine hsum_mart.congr hsa_N fun t ↦ ?_
    have hall : ∀ᵐ ω ∂P, ∀ n ∈ range N, Integrable (fun r ↦ c n r ω) (timeMeasure T) :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun n _ ↦ ((hcov n).2.2.1.swap).prod_right_ae
    filter_upwards [hall] with ω hω
    have hint_sum : ∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume =
        ∑ n ∈ range N, ∫ r in Set.Ioc 0 t, c n r ω ∂nnvolume := by
      rw [integral_Ioc_eq_of_eq_zero_gt (hCm_0 N) t ω]
      simp_rw [fun n ↦ integral_Ioc_eq_of_eq_zero_gt (hcov n).2.1 t ω]
      exact integral_finsetSum (range N) fun n hn ↦ by
        have hn' := hω n hn
        rw [timeMeasure_eq_nnvolume_restrict] at hn'
        exact hn'.mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl)
    rw [hint_sum, show Sm N t ω * K t ω = ∑ n ∈ range N, X n t ω * K t ω from
      Finset.sum_mul _ _ _, Finset.sum_sub_distrib]
  refine martingale_of_tendsto_eLpNorm_one hXm hY_sa fun t ↦ ?_
  have hterm1 : Tendsto (fun N ↦ eLpNorm (fun ω ↦ Sm N t ω * K t ω - S t ω * K t ω) 1 P)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        simpa only [zero_mul] using
          ENNReal.Tendsto.mul_const (hS_eLp t) (Or.inr (hK₂ t).eLpNorm_ne_top))
      (fun _ ↦ bot_le) (fun _ ↦ eLpNorm_one_mul_sub_le)
  have hterm2_real : Tendsto (fun N ↦ ∫ p, |Cm N p.1 p.2 - c_tot p.1 p.2|
      ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
    have hle (N : ℕ) : ∫ p, |Cm N p.1 p.2 - c_tot p.1 p.2| ∂((timeMeasure T).prod P) ≤
        (∑' n, ∫ p, |c n p.1 p.2| ∂((timeMeasure T).prod P)) -
          ∑ n ∈ range N, ∫ p, |c n p.1 p.2| ∂((timeMeasure T).prod P) := by
      have hc_abs_int (n : ℕ) : Integrable (fun p : ℝ≥0 × Ω ↦ |c n p.1 p.2|)
          ((timeMeasure T).prod P) := (hcov n).2.2.1.norm
      have hint_sum_abs : Integrable
          (fun p : ℝ≥0 × Ω ↦ ∑ n ∈ range N, |c n p.1 p.2|) ((timeMeasure T).prod P) :=
        integrable_finsetSum (range N) fun n _ ↦ hc_abs_int n
      have habs_int' : Integrable (fun p : ℝ≥0 × Ω ↦ ∑' n, |c n p.1 p.2|)
          ((timeMeasure T).prod P) := habs_int
      have habs_eq' : ∫ p, (∑' n, |c n p.1 p.2|) ∂((timeMeasure T).prod P) =
          ∑' n, ∫ p, |c n p.1 p.2| ∂((timeMeasure T).prod P) := habs_int_eq
      have hint_rhs : Integrable (fun p : ℝ≥0 × Ω ↦ (∑' n, |c n p.1 p.2|) -
          ∑ n ∈ range N, |c n p.1 p.2|) ((timeMeasure T).prod P) := habs_int'.sub hint_sum_abs
      calc ∫ p, |Cm N p.1 p.2 - c_tot p.1 p.2| ∂((timeMeasure T).prod P)
          ≤ ∫ p, ((∑' n, |c n p.1 p.2|) - ∑ n ∈ range N, |c n p.1 p.2|)
              ∂((timeMeasure T).prod P) := by
            refine integral_mono_ae ((hCm_int N).sub hctot_int).norm hint_rhs ?_
            filter_upwards [habs_ae_sum, hctot_sum] with p h1 h2
            have h1' : Summable (fun n ↦ |c n p.1 p.2|) := h1
            have htail : c_tot p.1 p.2 - Cm N p.1 p.2 = ∑' k, c (k + N) p.1 p.2 := by
              rw [← h2.tsum_eq, ← h2.summable.sum_add_tsum_nat_add N]; dsimp only [Cm]; ring
            have htail_abs : (∑' n, |c n p.1 p.2|) - ∑ n ∈ range N, |c n p.1 p.2| =
                ∑' k, |c (k + N) p.1 p.2| := by
              rw [← h1'.sum_add_tsum_nat_add N]; ring
            rw [abs_sub_comm, htail, htail_abs]
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (f := fun k ↦ c (k + N) p.1 p.2)
                (by simpa only [Real.norm_eq_abs] using (summable_nat_add_iff N).mpr h1')
        _ = (∑' n, ∫ p, |c n p.1 p.2| ∂((timeMeasure T).prod P)) -
            ∑ n ∈ range N, ∫ p, |c n p.1 p.2| ∂((timeMeasure T).prod P) := by
            rw [integral_sub habs_int' hint_sum_abs, habs_eq',
              integral_finsetSum (range N) fun n _ ↦ hc_abs_int n]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' n, ∫ p, |c n p.1 p.2| ∂((timeMeasure T).prod P))).sub
            hcsum.hasSum.tendsto_sum_nat)
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hle
  have hterm2 : Tendsto (fun N ↦ eLpNorm (fun ω ↦
      (∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume) -
      (∫ r in Set.Ioc 0 t, c_tot r ω ∂nnvolume)) 1 P) atTop (𝓝 0) := by
    have hle (N : ℕ) : eLpNorm (fun ω ↦
        (∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume) -
        (∫ r in Set.Ioc 0 t, c_tot r ω ∂nnvolume)) 1 P ≤
        ENNReal.ofReal (∫ p, |Cm N p.1 p.2 - c_tot p.1 p.2| ∂((timeMeasure T).prod P)) := by
      have h0_sub : ∀ s ω, T < s → Cm N s ω - c_tot s ω = 0 := fun s ω hs ↦ by
        simp [hCm_0 N s ω hs, hctot_0 s ω hs]
      have hae : (fun ω ↦ (∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 t, c_tot r ω ∂nnvolume)) =ᵐ[P]
          fun ω ↦ ∫ r in Set.Ioc 0 t, (Cm N r ω - c_tot r ω) ∂nnvolume := by
        filter_upwards [((hCm_int N).swap).prod_right_ae,
          (hctot_int.swap).prod_right_ae] with ω h1 h2
        rw [timeMeasure_eq_nnvolume_restrict] at h1 h2
        dsimp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair] at h1 h2
        have hsub_m : nnvolume.restrict (Set.Ioc 0 (min t T)) ≤
            nnvolume.restrict (Set.Ioc 0 T) :=
          Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl
        rw [integral_Ioc_eq_of_eq_zero_gt (hCm_0 N) t ω,
          integral_Ioc_eq_of_eq_zero_gt hctot_0 t ω,
          integral_Ioc_eq_of_eq_zero_gt h0_sub t ω,
          ← integral_sub (h1.mono_measure hsub_m) (h2.mono_measure hsub_m)]
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_one_integral_Ioc_le h0_sub ((hCm_int N).sub hctot_int) t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hterm2_real)
      (fun _ ↦ bot_le) hle
  have hsplit (N : ℕ) : eLpNorm
      ((fun ω ↦ Sm N t ω * K t ω - ∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume) -
        (fun ω ↦ S t ω * K t ω - ∫ r in Set.Ioc 0 t, c_tot r ω ∂nnvolume)) 1 P ≤
      eLpNorm (fun ω ↦ Sm N t ω * K t ω - S t ω * K t ω) 1 P +
      eLpNorm (fun ω ↦ (∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume) -
        (∫ r in Set.Ioc 0 t, c_tot r ω ∂nnvolume)) 1 P := by
    have heq :
        (fun ω ↦ Sm N t ω * K t ω - ∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume) -
          (fun ω ↦ S t ω * K t ω - ∫ r in Set.Ioc 0 t, c_tot r ω ∂nnvolume) =
        (fun ω ↦ Sm N t ω * K t ω - S t ω * K t ω) -
          (fun ω ↦ (∫ r in Set.Ioc 0 t, Cm N r ω ∂nnvolume) -
            (∫ r in Set.Ioc 0 t, c_tot r ω ∂nnvolume)) := by ext ω; simp; ring
    rw [heq]
    exact eLpNorm_sub_le le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hterm1.add hterm2) (fun _ ↦ bot_le) hsplit

end OrthogonalMartingaleSeries

end ProbabilityTheory
