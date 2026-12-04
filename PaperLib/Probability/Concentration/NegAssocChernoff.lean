module

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.Independence.MultinomialNegativeAssociation
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Dubhashi–Ranjan Chernoff Bounds for Negatively Associated Sums and Multinomial Blocks

This module develops the Dubhashi–Ranjan (1998) moment-generating product majorization and
multiplicative and additive Chernoff concentration bounds for negatively associated random families
(`ProbabilityTheory.IsNegAssociated`), additive Chernoff counterparts for `Bin(n, p)`,
disjoint-block monotone and antitone indicator Chernoff corollaries for general negatively
associated families and multinomial distributions (`TauCeti.Probability.multinomialMeasure`), and a
non-vacuity witness on `multinomialMeasure 2` for `Fin 2`.

## Main declarations

- `ProbabilityTheory.IsNegAssociated.integral_prod_le_prod_integral_of_nonneg`,
  `ProbabilityTheory.IsNegAssociated.integral_prod_le_prod_integral_of_ae_mem_Icc`,
  `ProbabilityTheory.IsNegAssociated.integrable_prod_of_nonneg`:
  product integrability and expectation majorization for nonnegative negatively associated families.
- `ProbabilityTheory.IsNegAssociated.integrable_exp_mul_sum_of_ae_mem_Icc`,
  `ProbabilityTheory.IsNegAssociated.mgf_sum_le_prod_mgf_of_ae_mem_Icc`,
  `ProbabilityTheory.IsNegAssociated.mgf_sum_le_exp_mul_exp_sub_one`:
  exponential integrability, MGF product majorization, and Poissonian MGF bound across all
  real tilts `t : ℝ`.
- `ProbabilityTheory.IsNegAssociated.measureReal_sum_ge_one_add_mul_le_exp_bennettRate`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_ge_one_add_mul_le_exp`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_ge_one_add_mul_le_exp_div_three`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_le_one_sub_mul_le_exp_bennettRate`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_le_zero_le_exp_neg`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_le_one_sub_mul_le_exp`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_ge_add_le_exp`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_le_sub_le_exp`:
  Dubhashi–Ranjan multiplicative and additive Chernoff bounds for negatively associated `[0, 1]`
  sums.
- `ProbabilityTheory.binomial_real_ge_add_le_exp`,
  `ProbabilityTheory.binomial_real_le_sub_le_exp`,
  `ProbabilityTheory.measureReal_ge_add_le_exp_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_le_sub_le_exp_of_hasLaw_binomial`:
  additive Chernoff bounds for `Bin(n, p)` and binomial random variables.
- `ProbabilityTheory.IsNegAssociated.measureReal_sum_disjoint_ge_of_monotone`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_disjoint_le_of_monotone`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_disjoint_ge_of_antitone`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_disjoint_le_of_antitone`,
  `ProbabilityTheory.multinomialMeasure_real_sum_disjoint_ge_of_monotone`,
  `ProbabilityTheory.multinomialMeasure_real_sum_disjoint_le_of_monotone`,
  `ProbabilityTheory.multinomialMeasure_real_sum_disjoint_ge_of_antitone`,
  `ProbabilityTheory.multinomialMeasure_real_sum_disjoint_le_of_antitone`,
  `ProbabilityTheory.multinomialMeasure_real_sum_upperSet_ge`,
  `ProbabilityTheory.multinomialMeasure_real_sum_upperSet_le`,
  `ProbabilityTheory.multinomialMeasure_real_sum_lowerSet_ge`,
  `ProbabilityTheory.multinomialMeasure_real_sum_lowerSet_le`:
  disjoint-block monotone and antitone indicator Chernoff corollaries.
- `ProbabilityTheory.exists_nontrivial_multinomial_negAssoc_chernoff_witness`:
  non-vacuity witness on `multinomialMeasure 2` for `Fin 2`.
-/

public section

open Filter Finset Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### Product expectation and MGF majorization for negatively associated families -/

namespace IsNegAssociated

section ProductAndMGF

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}

/-- **Product expectation majorization for nonnegative negatively associated families**: if `X` is
negatively associated on a probability space `(Ω, P)`, `X i ≥ 0` a.e. for `i ∈ s`, and every subset
product `∏ i ∈ t, X i` (`t ⊆ s`) belongs to `L²(P)`, then
`∫ ω, ∏ i ∈ s, X i ω ∂P ≤ ∏ i ∈ s, ∫ ω, X i ω ∂P`. -/
theorem integral_prod_le_prod_integral_of_nonneg [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι}
    (hnn : ∀ i ∈ s, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    (h2 : ∀ t ⊆ s, MemLp (fun ω ↦ ∏ i ∈ t, X i ω) 2 P) :
    ∫ ω, ∏ i ∈ s, X i ω ∂P ≤ ∏ i ∈ s, ∫ ω, X i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha_nn : ∀ᵐ ω ∂P, 0 ≤ X a ω := hnn a (Finset.mem_insert_self a t)
    have ht_nn : ∀ i ∈ t, ∀ᵐ ω ∂P, 0 ≤ X i ω := fun i hi ↦ hnn i (Finset.mem_insert_of_mem hi)
    have ht_2 : ∀ u ⊆ t, MemLp (fun ω ↦ ∏ i ∈ u, X i ω) 2 P :=
      fun u hu ↦ h2 u (hu.trans (Finset.subset_insert a t))
    have hXa2 : MemLp (X a) 2 P := by
      simpa using h2 {a} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a t))
    have hXt2 : MemLp (fun ω ↦ ∏ i ∈ t, X i ω) 2 P := h2 t (Finset.subset_insert a t)
    let pt : ({a} : Finset ι) := ⟨a, Finset.mem_singleton_self a⟩
    let f : ((u : ({a} : Finset ι)) → ℝ) → ℝ := fun x ↦ max (x pt) 0
    let g : ((v : t) → ℝ) → ℝ := fun y ↦ ∏ v : t, max (y v) 0
    have hf_mono : Monotone f := fun _ _ hxy ↦ max_le_max_right 0 (hxy pt)
    have hg_mono : Monotone g := fun _ _ hxy ↦
      Finset.prod_le_prod₀ (fun _ _ ↦ le_max_right _ _) fun v _ ↦ max_le_max_right 0 (hxy v)
    have hf_meas : Measurable f := (measurable_pi_apply pt).max measurable_const
    have hg_meas : Measurable g :=
      Finset.measurable_prod Finset.univ fun v _ ↦ (measurable_pi_apply v).max measurable_const
    have hf_ae : (fun ω ↦ f (fun u ↦ X u.1 ω)) =ᵐ[P] X a :=
      ha_nn.mono fun _ hω ↦ max_eq_left hω
    have hg_ae : (fun ω ↦ g (fun v ↦ X v.1 ω)) =ᵐ[P] fun ω ↦ ∏ i ∈ t, X i ω := by
      filter_upwards [(Filter.eventually_all_finset t).2 ht_nn] with ω hω
      dsimp only [g]
      calc
        ∏ v : t, max (X v.1 ω) 0 = ∏ v : t, X v.1 ω :=
          Finset.prod_congr rfl fun v _ ↦ max_eq_left (hω v.1 v.2)
        _ = ∏ i ∈ t, X i ω := Finset.prod_coe_sort t fun i ↦ X i ω
    have hf2 : MemLp (fun ω ↦ f (fun u ↦ X u.1 ω)) 2 P := hXa2.ae_eq hf_ae.symm
    have hg2 : MemLp (fun ω ↦ g (fun v ↦ X v.1 ω)) 2 P := hXt2.ae_eq hg_ae.symm
    have hcov := hX.covariance_comp_disjoint_nonpos (Finset.disjoint_singleton_left.mpr hat)
      hf_mono hg_mono hf_meas hg_meas hf2 hg2
    rw [covariance_eq_sub hf2 hg2, integral_congr_ae (hf_ae.mul hg_ae),
      integral_congr_ae hf_ae, integral_congr_ae hg_ae] at hcov
    have h_mul_le : ∫ ω, X a ω * ∏ i ∈ t, X i ω ∂P ≤
        (∫ ω, X a ω ∂P) * ∫ ω, ∏ i ∈ t, X i ω ∂P := sub_nonpos.mp hcov
    have hEa_nn : 0 ≤ ∫ ω, X a ω ∂P := integral_nonneg_of_ae ha_nn
    simp_rw [Finset.prod_insert hat]
    exact h_mul_le.trans (mul_le_mul_of_nonneg_left (ih ht_nn ht_2) hEa_nn)

/-- **Product expectation majorization for a.e. bounded nonnegative negatively associated
families**: if `X` is negatively associated on `(Ω, P)` and for each `i ∈ s`, `X i` is a.e.
measurable and a.e. valued in `[0, M]` for some `M : ℝ`, then
`∫ ω, ∏ i ∈ s, X i ω ∂P ≤ ∏ i ∈ s, ∫ ω, X i ω ∂P`. -/
theorem integral_prod_le_prod_integral_of_ae_mem_Icc [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (hbdd : ∀ i ∈ s, ∃ M : ℝ, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) M) :
    ∫ ω, ∏ i ∈ s, X i ω ∂P ≤ ∏ i ∈ s, ∫ ω, X i ω ∂P := by
  classical
  have hM : ∀ i : ι, ∃ M : ℝ, i ∈ s → ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) M := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨M, hMi⟩ := hbdd i hi; exact ⟨M, fun _ ↦ hMi⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose M hM using hM
  have hnn : ∀ i ∈ s, ∀ᵐ ω ∂P, 0 ≤ X i ω := fun i hi ↦ (hM i hi).mono fun _ hω ↦ hω.1
  refine hX.integral_prod_le_prod_integral_of_nonneg hnn fun t ht ↦ ?_
  refine MemLp.of_bound
    ((Finset.aemeasurable_fun_prod t fun i hi ↦ hMeas i (ht hi)).aestronglyMeasurable)
    (∏ i ∈ t, max (M i) 0) ?_
  filter_upwards [(Filter.eventually_all_finset t).2 fun i hi ↦ hM i (ht hi)] with ω hω
  have hprod_nn : 0 ≤ ∏ i ∈ t, X i ω := Finset.prod_nonneg fun i hi ↦ (hω i hi).1
  rw [Real.norm_of_nonneg hprod_nn]
  exact Finset.prod_le_prod₀ (fun i hi ↦ (hω i hi).1) fun i hi ↦
    (hω i hi).2.trans (le_max_left (M i) 0)

/-- **Product integrability for nonnegative integrable negatively associated families**: if `X` is
negatively associated on `(Ω, P)` and for each `i ∈ s`, `X i` is a.e. measurable, nonnegative
a.e., and `P`-integrable, then `ω ↦ ∏ i ∈ s, X i ω` is `P`-integrable. -/
theorem integrable_prod_of_nonneg [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (hnn : ∀ i ∈ s, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    (hInt : ∀ i ∈ s, Integrable (X i) P) :
    Integrable (fun ω ↦ ∏ i ∈ s, X i ω) P := by
  let Y : ℕ → ι → Ω → ℝ := fun n i ω ↦ min (max (X i ω) 0) (n : ℝ)
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (∏ i ∈ s, Y n i ω)
  have hYn_na (n : ℕ) : IsNegAssociated (Y n) P :=
    hX.comp_monotone_coord (fun _ x ↦ min (max x 0) (n : ℝ))
      (fun _ _ _ hxy ↦ min_le_min_right _ (max_le_max_right _ hxy))
      fun _ ↦ (measurable_id.max measurable_const).min measurable_const
  have hYn_meas (n : ℕ) (i : ι) (hi : i ∈ s) : AEMeasurable (Y n i) P :=
    ((hMeas i hi).sup aemeasurable_const).inf aemeasurable_const
  have hYn_0n (n : ℕ) (i : ι) (ω : Ω) : Y n i ω ∈ Set.Icc (0 : ℝ) n :=
    ⟨le_min (le_max_right _ _) (Nat.cast_nonneg n), min_le_right _ _⟩
  have hYn_int (n : ℕ) (i : ι) (hi : i ∈ s) : Integrable (Y n i) P :=
    Integrable.of_mem_Icc 0 n (hYn_meas n i hi) (Eventually.of_forall (hYn_0n n i))
  have hYn_prod_int (n : ℕ) : Integrable (fun ω ↦ ∏ i ∈ s, Y n i ω) P :=
    Integrable.of_mem_Icc 0 ((n : ℝ) ^ s.card) (Finset.aemeasurable_fun_prod s (hYn_meas n))
      (Eventually.of_forall fun ω ↦
        ⟨Finset.prod_nonneg fun i _ ↦ (hYn_0n n i ω).1, by
          simpa using Finset.prod_le_prod₀ (fun i _ ↦ (hYn_0n n i ω).1)
            fun i _ ↦ (hYn_0n n i ω).2⟩)
  have hbound (n : ℕ) :
      ∫⁻ ω, F n ω ∂P ≤ ENNReal.ofReal (∏ i ∈ s, ∫ ω, X i ω ∂P) := by
    have h1 : ∫⁻ ω, F n ω ∂P = ENNReal.ofReal (∫ ω, ∏ i ∈ s, Y n i ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hYn_prod_int n)
        (Eventually.of_forall fun ω ↦ Finset.prod_nonneg fun i _ ↦ (hYn_0n n i ω).1)).symm
    have h2 := (hYn_na n).integral_prod_le_prod_integral_of_ae_mem_Icc (hYn_meas n)
      fun i _ ↦ ⟨n, Eventually.of_forall (hYn_0n n i)⟩
    have h3 : ∏ i ∈ s, ∫ ω, Y n i ω ∂P ≤ ∏ i ∈ s, ∫ ω, X i ω ∂P :=
      Finset.prod_le_prod₀
        (fun i _ ↦ integral_nonneg fun ω ↦ (hYn_0n n i ω).1)
        fun i hi ↦ integral_mono_ae (hYn_int n i hi) (hInt i hi)
          ((hnn i hi).mono fun ω hω ↦ (min_le_left _ _).trans (max_eq_left hω).le)
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (h2.trans h3)
  have hF_meas (n : ℕ) : AEMeasurable (F n) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Finset.aemeasurable_fun_prod s (hYn_meas n))
  have hF_mono : Monotone F := fun m n hmn ω ↦
    ENNReal.ofReal_le_ofReal <| Finset.prod_le_prod₀ (fun i _ ↦ (hYn_0n m i ω).1) fun i _ ↦
      min_le_min_left _ (Nat.cast_le.mpr hmn)
  have hF_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ F n ω) atTop (𝓝 (ENNReal.ofReal (∏ i ∈ s, X i ω))) := by
    filter_upwards [(Filter.eventually_all_finset s).2 hnn] with ω hω
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (∑ i ∈ s, X i ω)) fun n hn ↦ ?_
    have hsum_le : ∑ i ∈ s, X i ω ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    dsimp only [F]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hxi_le : X i ω ≤ (n : ℝ) :=
      (Finset.single_le_sum (fun j hj ↦ hω j hj) hi).trans hsum_le
    dsimp only [Y]
    rw [max_eq_left (hω i hi), min_eq_left hxi_le]
  have hlint_le :
      ∫⁻ ω, ENNReal.ofReal (∏ i ∈ s, X i ω) ∂P ≤ ENNReal.ofReal (∏ i ∈ s, ∫ ω, X i ω ∂P) :=
    le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone hF_meas
      (Eventually.of_forall fun ω _ _ hmn ↦ hF_mono hmn ω) hF_tendsto)
      (Eventually.of_forall hbound)
  refine ⟨(Finset.aemeasurable_fun_prod s hMeas).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have henorm : (fun ω ↦ ‖∏ i ∈ s, X i ω‖ₑ) =ᵐ[P] fun ω ↦ ENNReal.ofReal (∏ i ∈ s, X i ω) := by
    filter_upwards [(Filter.eventually_all_finset s).2 hnn] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Finset.prod_nonneg fun i hi ↦ hω i hi)]
  rw [lintegral_congr_ae henorm]
  exact hlint_le.trans_lt ENNReal.ofReal_lt_top

private lemma isNegAssociated_exp_mul (hX : IsNegAssociated X P) (t : ℝ) :
    IsNegAssociated (fun i ω ↦ Real.exp (t * X i ω)) P := by
  rcases le_or_gt 0 t with ht | ht
  · exact hX.comp_monotone_coord (fun _ x ↦ Real.exp (t * x))
      (fun _ _ _ hxy ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy ht))
      fun _ ↦ (measurable_id.const_mul t).exp
  · exact hX.comp_antitone_coord (fun _ x ↦ Real.exp (t * x))
      (fun _ _ _ hxy ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy ht.le))
      fun _ ↦ (measurable_id.const_mul t).exp

/-- **Exponential integrability of negatively associated `[0, 1]` sums across `ℝ`**: if `X` is
negatively associated on a probability space `(Ω, P)` and each `X i` (`i ∈ s`) is a.e. measurable
with `X i ω ∈ [0, 1]` a.e., then `ω ↦ exp (t * ∑ i ∈ s, X i ω)` is `P`-integrable for every
`t : ℝ`. -/
theorem integrable_exp_mul_sum_of_ae_mem_Icc [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P := by
  simpa only [Finset.mul_sum, Real.exp_sum] using
    (isNegAssociated_exp_mul hX t).integrable_prod_of_nonneg
      (fun i hi ↦ ((hMeas i hi).const_mul t).exp)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (fun i hi ↦ integrable_exp_mul_of_mem_Icc (hMeas i hi) (h01 i hi))

/-- **MGF product majorization for negatively associated `[0, 1]` sums**: for all `t : ℝ` (both
`t ≥ 0` and `t < 0`), `mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ ∏ i ∈ s, mgf (X i) P t`. -/
theorem mgf_sum_le_prod_mgf_of_ae_mem_Icc [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ ∏ i ∈ s, mgf (X i) P t := by
  have hE_bdd : ∀ i ∈ s, ∃ M : ℝ, ∀ᵐ ω ∂P, Real.exp (t * X i ω) ∈ Set.Icc (0 : ℝ) M :=
    fun i hi ↦ ⟨Real.exp (max t 0), (h01 i hi).mono fun ω hω ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr <| by
        rcases le_total 0 t with ht | ht
        · rw [max_eq_left ht]; exact mul_le_of_le_one_right ht hω.2
        · rw [max_eq_right ht]; exact mul_nonpos_of_nonpos_of_nonneg ht hω.1⟩⟩
  have hprod := (isNegAssociated_exp_mul hX t).integral_prod_le_prod_integral_of_ae_mem_Icc
    (fun i hi ↦ ((hMeas i hi).const_mul t).exp) hE_bdd
  simpa only [mgf, Finset.mul_sum, Real.exp_sum] using hprod

/-- **Dubhashi–Ranjan Poissonian MGF bound for negatively associated `[0, 1]` sums**: across all
real tilts `t : ℝ`,
`mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ exp ((∑ i ∈ s, P[X i]) * (exp t - 1))`. -/
theorem mgf_sum_le_exp_mul_exp_sub_one [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤
      Real.exp ((∑ i ∈ s, P[X i]) * (Real.exp t - 1)) := by
  refine (hX.mgf_sum_le_prod_mgf_of_ae_mem_Icc hMeas h01 t).trans ?_
  rw [Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦
    mgf_le_exp_integral_mul_exp_sub_one (hMeas i hi) (h01 i hi) t

end ProductAndMGF

/-! ### Dubhashi–Ranjan multiplicative and additive Chernoff bounds -/

section MultiplicativeAndAdditiveChernoff

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}

private lemma sum_integral_nonneg_of_ae_mem_Icc {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ i ∈ s, P[X i] :=
  Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)

/-- **Upper-tail Bennett-rate multiplicative Chernoff bound for negatively associated `[0, 1]`
sums** (`0 ≤ δ`). -/
theorem measureReal_sum_ge_one_add_mul_le_exp_bennettRate [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι} {δ : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * (∑ i ∈ s, P[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * bennettRate δ) := by
  set m : ℝ := ∑ i ∈ s, P[X i]
  have h1d : 0 < 1 + δ := by linarith
  set t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  calc
    P.real {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ((1 + δ) * m)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
        measure_ge_le_exp_mul_mgf ((1 + δ) * m) ht
          (hX.integrable_exp_mul_sum_of_ae_mem_Icc hMeas h01 t)
    _ ≤ Real.exp (-t * ((1 + δ) * m)) * Real.exp (m * (Real.exp t - 1)) := by
        gcongr; exact hX.mgf_sum_le_exp_mul_exp_sub_one hMeas h01 t
    _ = Real.exp (-m * bennettRate δ) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]; rw [Real.exp_log h1d, bennettRate_def]; ring

private lemma exp_neg_mul_bennettRate_le_exp_neg_mul_div {m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) :
    Real.exp (-m * bennettRate δ) ≤ Real.exp (-m * δ ^ 2 / (2 + 2 * δ / 3)) := by
  have hrate := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hδ) hm
  have halg : m * (δ ^ 2 / (2 * (1 + δ / 3))) = m * δ ^ 2 / (2 + 2 * δ / 3) := by
    have h1 : (2 * (1 + δ / 3) : ℝ) ≠ 0 := by positivity
    have h2 : (2 + 2 * δ / 3 : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  rw [halg] at hrate
  exact Real.exp_le_exp.mpr (by linarith [show -(m * δ ^ 2 / (2 + 2 * δ / 3)) =
    -m * δ ^ 2 / (2 + 2 * δ / 3) by ring])

/-- **Upper-tail rational multiplicative Chernoff bound for negatively associated `[0, 1]` sums**
(`0 ≤ δ`, denominator `2 + 2 * δ / 3`). -/
theorem measureReal_sum_ge_one_add_mul_le_exp [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι} {δ : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * (∑ i ∈ s, P[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / (2 + 2 * δ / 3)) :=
  (hX.measureReal_sum_ge_one_add_mul_le_exp_bennettRate hMeas h01 hδ).trans
    (exp_neg_mul_bennettRate_le_exp_neg_mul_div (sum_integral_nonneg_of_ae_mem_Icc h01) hδ)

/-- **Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for negatively associated `[0, 1]`
sums** (`δ ∈ [0, 1]`). -/
theorem measureReal_sum_ge_one_add_mul_le_exp_div_three [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι} {δ : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * (∑ i ∈ s, P[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / 3) := by
  refine (hX.measureReal_sum_ge_one_add_mul_le_exp hMeas h01 hδ0).trans ?_
  set m : ℝ := ∑ i ∈ s, P[X i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_ae_mem_Icc h01
  have hdiv : m * δ ^ 2 / 3 ≤ m * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact Real.exp_le_exp.mpr (by
    linarith [show -(m * δ ^ 2 / (2 + 2 * δ / 3)) = -m * δ ^ 2 / (2 + 2 * δ / 3) by ring,
      show -(m * δ ^ 2 / 3) = -m * δ ^ 2 / 3 by ring])

/-- **Lower-tail Bennett-rate multiplicative Chernoff bound for negatively associated `[0, 1]`
sums** (`δ ∈ [0, 1)`). -/
theorem measureReal_sum_le_one_sub_mul_le_exp_bennettRate [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι} {δ : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, P[X i])} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * bennettRate (-δ)) := by
  set m : ℝ := ∑ i ∈ s, P[X i]
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  set t : ℝ := Real.log (1 - δ)
  have ht : t ≤ 0 := Real.log_nonpos h1d.le (by linarith)
  calc
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m}
      ≤ Real.exp (-t * ((1 - δ) * m)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
        measure_le_le_exp_mul_mgf ((1 - δ) * m) ht
          (hX.integrable_exp_mul_sum_of_ae_mem_Icc hMeas h01 t)
    _ ≤ Real.exp (-t * ((1 - δ) * m)) * Real.exp (m * (Real.exp t - 1)) := by
        gcongr; exact hX.mgf_sum_le_exp_mul_exp_sub_one hMeas h01 t
    _ = Real.exp (-m * bennettRate (-δ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]
        have harg : 1 + -δ = 1 - δ := (sub_eq_add_neg 1 δ).symm
        rw [Real.exp_log h1d, bennettRate_def (-δ), harg]; ring

/-- **Zero-hit lower-tail bound for negatively associated `[0, 1]` sums**:
`P.real {ω | ∑ i ∈ s, X i ω ≤ 0} ≤ exp (-(∑ i ∈ s, P[X i]))`. -/
theorem measureReal_sum_le_zero_le_exp_neg [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ 0} ≤ Real.exp (-(∑ i ∈ s, P[X i])) := by
  set m : ℝ := ∑ i ∈ s, P[X i]
  have hstep : ∀ k : ℕ,
      P.real {ω | ∑ i ∈ s, X i ω ≤ 0} ≤ Real.exp (m * (Real.exp (-(k : ℝ)) - 1)) := fun k ↦ by
    have hk : -(k : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
    calc
      P.real {ω | ∑ i ∈ s, X i ω ≤ 0}
        ≤ Real.exp (-(-(k : ℝ)) * 0) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-(k : ℝ)) :=
          measure_le_le_exp_mul_mgf 0 hk
            (hX.integrable_exp_mul_sum_of_ae_mem_Icc hMeas h01 (-(k : ℝ)))
      _ ≤ 1 * Real.exp (m * (Real.exp (-(k : ℝ)) - 1)) := by
          rw [mul_zero, Real.exp_zero]; gcongr
          exact hX.mgf_sum_le_exp_mul_exp_sub_one hMeas h01 (-(k : ℝ))
      _ = Real.exp (m * (Real.exp (-(k : ℝ)) - 1)) := one_mul _
  have hexp0 : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlin : Filter.Tendsto (fun k : ℕ ↦ m * (Real.exp (-(k : ℝ)) - 1))
      Filter.atTop (nhds (-m)) := by
    have h := (hexp0.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul m
    rwa [show m * ((0 : ℝ) - 1) = -m by ring] at h
  exact ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hlin)
    (Filter.Eventually.of_forall hstep)

/-- **Universal quadratic lower-tail multiplicative Chernoff bound for negatively associated
`[0, 1]` sums** (valid for every `δ ≥ 0`). -/
theorem measureReal_sum_le_one_sub_mul_le_exp [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι} {δ : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, P[X i])} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / 2) := by
  set m : ℝ := ∑ i ∈ s, P[X i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_ae_mem_Icc h01
  rcases lt_trichotomy δ 1 with hδ_lt | rfl | hδ_gt
  · refine (hX.measureReal_sum_le_one_sub_mul_le_exp_bennettRate hMeas h01 hδ hδ_lt).trans ?_
    have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ hδ_lt) hm
    exact Real.exp_le_exp.mpr (by linarith [show -(m * (δ ^ 2 / 2)) = -m * δ ^ 2 / 2 by ring])
  · simp only [sub_self, zero_mul, one_pow, mul_one]
    exact (hX.measureReal_sum_le_zero_le_exp_neg hMeas h01).trans
      (Real.exp_le_exp.mpr (by linarith))
  · rcases hm.eq_or_lt with hm0 | hm_pos
    · rw [← hm0]; simp only [mul_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
      exact measureReal_le_one
    · have hneg : (1 - δ) * m < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hδ_gt) hm_pos
      have hae_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ s, X i ω := by
        filter_upwards [(Filter.eventually_all_finset s).2 h01] with ω hω
        exact Finset.sum_nonneg fun i hi ↦ (hω i hi).1
      have hnull : P {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_nn)
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le

private lemma add_mul_div_eq_sub_sq {m r : ℝ} (hm : m ≠ 0) (hr : 0 ≤ r) (hm0 : 0 ≤ m) :
    (1 + r / m) * m = m + r ∧
      -m * (r / m) ^ 2 / (2 + 2 * (r / m) / 3) = -r ^ 2 / (2 * (m + r / 3)) := by
  refine ⟨by field_simp [hm], ?_⟩
  have h1 : (2 + 2 * (r / m) / 3 : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (m + r / 3) : ℝ) ≠ 0 := by positivity
  field_simp [hm, h1, h2]

private lemma sub_mul_div_eq_sub_sq {m r : ℝ} (hm : m ≠ 0) :
    (1 - r / m) * m = m - r ∧ -m * (r / m) ^ 2 / 2 = -r ^ 2 / (2 * m) := by
  refine ⟨by field_simp [hm], ?_⟩
  field_simp [hm]

/-- **Upper-tail additive Chernoff bound for negatively associated `[0, 1]` sums**: for all
`r ≥ 0` (including `∑ i ∈ s, P[X i] = 0`),
`P.real {ω | (∑ i ∈ s, P[X i]) + r ≤ ∑ i ∈ s, X i ω} ≤
  exp (-r ^ 2 / (2 * (∑ i ∈ s, P[X i] + r / 3)))`. -/
theorem measureReal_sum_ge_add_le_exp [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι} {r : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    P.real {ω | (∑ i ∈ s, P[X i]) + r ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-r ^ 2 / (2 * (∑ i ∈ s, P[X i] + r / 3))) := by
  set m : ℝ := ∑ i ∈ s, P[X i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_ae_mem_Icc h01
  rcases hm.eq_or_lt with hm0 | hm_pos
  · rw [← hm0]
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero]
      exact measureReal_le_one
    · have hXi0 : ∀ i ∈ s, P[X i] = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
          integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)).mp hm0.symm
      have hae_zero : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 := fun i hi ↦
        (integral_eq_zero_iff_of_nonneg_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
          (Integrable.of_mem_Icc 0 1 (hMeas i hi) (h01 i hi))).mp (hXi0 i hi)
      have hsum_zero : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω = 0 := by
        filter_upwards [(Filter.eventually_all_finset s).2 hae_zero] with ω hω
        exact Finset.sum_eq_zero hω
      have hnull : P {ω | 0 + r ≤ ∑ i ∈ s, X i ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hsum_zero)
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · obtain ⟨hthresh, hexp⟩ := add_mul_div_eq_sub_sq hm_pos.ne' hr hm_pos.le
    have hbound := hX.measureReal_sum_ge_one_add_mul_le_exp hMeas h01 (div_nonneg hr hm_pos.le)
    rwa [hthresh, hexp] at hbound

/-- **Lower-tail additive Chernoff bound for negatively associated `[0, 1]` sums**: for all
`r ≥ 0` (returning `exp 0 = 1` at `∑ i ∈ s, P[X i] = 0` via `0 / 0 = 0`, where the tail at
`0 < r` actually vanishes),
`P.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, P[X i]) - r} ≤
  exp (-r ^ 2 / (2 * ∑ i ∈ s, P[X i]))`. -/
theorem measureReal_sum_le_sub_le_exp [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) {s : Finset ι} {r : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, P[X i]) - r} ≤
      Real.exp (-r ^ 2 / (2 * ∑ i ∈ s, P[X i])) := by
  set m : ℝ := ∑ i ∈ s, P[X i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_ae_mem_Icc h01
  rcases hm.eq_or_lt with hm0 | hm_pos
  · rw [← hm0]; simp only [mul_zero, div_zero, Real.exp_zero]; exact measureReal_le_one
  · obtain ⟨hthresh, hexp⟩ := sub_mul_div_eq_sub_sq (r := r) hm_pos.ne'
    have hbound := hX.measureReal_sum_le_one_sub_mul_le_exp hMeas h01 (div_nonneg hr hm_pos.le)
    rwa [hthresh, hexp] at hbound

end MultiplicativeAndAdditiveChernoff

end IsNegAssociated

section BinomialAdditive

/-- **Additive upper-tail Chernoff bound for `Bin(n, p)`**: for all `n : ℕ`, `p : unitInterval`,
and `r ≥ 0` (including `(p : ℝ) * n = 0`),
`Bin(n, p).real {k : ℕ | (p : ℝ) * n + r ≤ (k : ℝ)} ≤
  exp (-r ^ 2 / (2 * ((p : ℝ) * n + r / 3)))`. -/
theorem binomial_real_ge_add_le_exp (n : ℕ) (p : unitInterval) {r : ℝ} (hr : 0 ≤ r) :
    Bin(n, p).real {k : ℕ | (p : ℝ) * n + r ≤ (k : ℝ)} ≤
      Real.exp (-r ^ 2 / (2 * ((p : ℝ) * n + r / 3))) := by
  set m : ℝ := (p : ℝ) * n
  have hm : 0 ≤ m := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  rcases hm.eq_or_lt with hm0 | hm_pos
  · rw [← hm0]
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero]
      exact measureReal_le_one
    · have hzero : Bin(n, p).real {0} = 1 := by
        rw [binomial_real_zero]
        rcases mul_eq_zero.mp hm0.symm with hp0 | hn0
        · rw [hp0]; simp
        · rw [Nat.cast_eq_zero.mp hn0]; simp
      have hcompl : Bin(n, p).real ({0} : Set ℕ)ᶜ = 0 := by
        rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), hzero, sub_self]
      have hsub : {k : ℕ | 0 + r ≤ (k : ℝ)} ⊆ ({0} : Set ℕ)ᶜ := fun k hk h0 ↦ by
        simp only [Set.mem_singleton_iff] at h0
        simp only [Set.mem_ofPred_eq, h0, Nat.cast_zero, zero_add] at hk
        linarith
      exact (measureReal_mono hsub).trans (hcompl.le.trans (Real.exp_pos _).le)
  · have hδ : 0 ≤ r / m := div_nonneg hr hm_pos.le
    have hthresh : (1 + r / m) * m = m + r := by field_simp [hm_pos.ne']
    have hexp : -m * (r / m) ^ 2 / (2 + 2 * (r / m) / 3) = -r ^ 2 / (2 * (m + r / 3)) := by
      have h1 : (2 + 2 * (r / m) / 3 : ℝ) ≠ 0 := by positivity
      have h2 : (2 * (m + r / 3) : ℝ) ≠ 0 := by positivity
      field_simp [hm_pos.ne', h1, h2]
    have hbound := binomial_real_ge_one_add_mul_le_exp n p hδ
    rwa [hthresh, hexp] at hbound

/-- **Additive lower-tail Chernoff bound for `Bin(n, p)`**: for all `n : ℕ`, `p : unitInterval`,
and `r ≥ 0` (taking `exp 0 = 1` via `0 / 0 = 0` when `(p : ℝ) * n = 0`),
`Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (p : ℝ) * n - r} ≤
  exp (-r ^ 2 / (2 * ((p : ℝ) * n)))`. -/
theorem binomial_real_le_sub_le_exp (n : ℕ) (p : unitInterval) {r : ℝ} (hr : 0 ≤ r) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (p : ℝ) * n - r} ≤
      Real.exp (-r ^ 2 / (2 * ((p : ℝ) * n))) := by
  set m : ℝ := (p : ℝ) * n
  have hm : 0 ≤ m := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  rcases hm.eq_or_lt with hm0 | hm_pos
  · rw [← hm0]; simp only [mul_zero, div_zero, Real.exp_zero]; exact measureReal_le_one
  · have hδ : 0 ≤ r / m := div_nonneg hr hm_pos.le
    have hthresh : (1 - r / m) * m = m - r := by field_simp [hm_pos.ne']
    have hexp : -m * (r / m) ^ 2 / 2 = -r ^ 2 / (2 * m) := by field_simp [hm_pos.ne']
    have hbound := binomial_real_le_one_sub_mul_le_exp n p hδ
    rwa [hthresh, hexp] at hbound

/-- **Additive upper-tail Chernoff bound for `HasLaw X Bin(n, p) P`**. -/
theorem measureReal_ge_add_le_exp_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {r : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hr : 0 ≤ r) :
    P.real {ω | (p : ℝ) * n + r ≤ (X ω : ℝ)} ≤
      Real.exp (-r ^ 2 / (2 * ((p : ℝ) * n + r / 3))) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (p : ℝ) * n + r ≤ (k : ℝ)) MeasurableSet.of_discrete]
  exact binomial_real_ge_add_le_exp n p hr

/-- **Additive lower-tail Chernoff bound for `HasLaw X Bin(n, p) P`**. -/
theorem measureReal_le_sub_le_exp_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {r : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hr : 0 ≤ r) :
    P.real {ω | (X ω : ℝ) ≤ (p : ℝ) * n - r} ≤
      Real.exp (-r ^ 2 / (2 * ((p : ℝ) * n))) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (p : ℝ) * n - r) MeasurableSet.of_discrete]
  exact binomial_real_le_sub_le_exp n p hr

end BinomialAdditive

end ProbabilityTheory

/-! ### Disjoint-block monotone and antitone indicator Chernoff corollaries -/

namespace ProbabilityTheory.IsNegAssociated

section DisjointBlockCorollaries

variable {Ω ι κ : Type*} {α : ι → Type*} [MeasurableSpace Ω] [∀ i, Preorder (α i)]
  [∀ i, MeasurableSpace (α i)] {P : Measure Ω} {X : ∀ i, Ω → α i}

private lemma isNegAssociated_subblock_monotone (hX : IsNegAssociated X P) {T : Finset κ}
    {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → α i.1) → ℝ) (hh_mono : ∀ k ∈ T, Monotone (h k))
    (hh_meas : ∀ k ∈ T, Measurable (h k)) :
    IsNegAssociated (fun (k : T) ω ↦ h k.1 (fun i ↦ X i.1 ω)) P :=
  hX.comp_disjoint_monotone (S := fun k : T ↦ S k.1)
    (fun u v huv ↦ hS u.2 v.2 (fun heq ↦ huv (Subtype.ext heq)))
    (fun k x ↦ h k.1 x) (fun k ↦ hh_mono k.1 k.2) (fun k ↦ hh_meas k.1 k.2)

private lemma isNegAssociated_subblock_antitone (hX : IsNegAssociated X P) {T : Finset κ}
    {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → α i.1) → ℝ) (hh_anti : ∀ k ∈ T, Antitone (h k))
    (hh_meas : ∀ k ∈ T, Measurable (h k)) :
    IsNegAssociated (fun (k : T) ω ↦ h k.1 (fun i ↦ X i.1 ω)) P :=
  hX.comp_disjoint_antitone (S := fun k : T ↦ S k.1)
    (fun u v huv ↦ hS u.2 v.2 (fun heq ↦ huv (Subtype.ext heq)))
    (fun k x ↦ h k.1 x) (fun k ↦ hh_anti k.1 k.2) (fun k ↦ hh_meas k.1 k.2)

omit [∀ i, Preorder (α i)] in
private lemma measureReal_sum_disjoint_ge_aux [IsProbabilityMeasure P]
    {T : Finset κ} {S : κ → Finset ι} (hX_meas : ∀ i, AEMeasurable (X i) P)
    {h : ∀ k, ((i : S k) → α i.1) → ℝ}
    (hY : IsNegAssociated (fun (k : T) ω ↦ h k.1 (fun i ↦ X i.1 ω)) P)
    (hh_meas : ∀ k ∈ T, Measurable (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | (∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)]) + r ≤
        ∑ k ∈ T, h k (fun i ↦ X i.1 ω)} ≤
      Real.exp (-r ^ 2 / (2 * ((∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)]) + r / 3))) := by
  have hYm : ∀ k ∈ (Finset.univ : Finset T),
      AEMeasurable (fun ω ↦ h k.1 (fun i ↦ X i.1 ω)) P := fun k _ ↦
    (hh_meas k.1 k.2).comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦ hX_meas i.1)
  have hY01 : ∀ k ∈ (Finset.univ : Finset T),
      ∀ᵐ ω ∂P, h k.1 (fun i ↦ X i.1 ω) ∈ Set.Icc (0 : ℝ) 1 :=
    fun k _ ↦ Eventually.of_forall fun ω ↦ h01 k.1 k.2 _
  have hbound := hY.measureReal_sum_ge_add_le_exp hYm hY01 hr
  have hsum1 (ω : Ω) : (∑ k : T, h k.1 (fun i ↦ X i.1 ω)) = ∑ k ∈ T, h k (fun i ↦ X i.1 ω) :=
    Finset.sum_coe_sort T fun k ↦ h k (fun i ↦ X i.1 ω)
  have hsum2 : (∑ k : T, P[fun ω ↦ h k.1 (fun i ↦ X i.1 ω)]) =
      ∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)] :=
    Finset.sum_coe_sort T fun k ↦ P[fun ω ↦ h k (fun i ↦ X i.1 ω)]
  simpa only [hsum1, hsum2] using hbound

omit [∀ i, Preorder (α i)] in
private lemma measureReal_sum_disjoint_le_aux [IsProbabilityMeasure P]
    {T : Finset κ} {S : κ → Finset ι} (hX_meas : ∀ i, AEMeasurable (X i) P)
    {h : ∀ k, ((i : S k) → α i.1) → ℝ}
    (hY : IsNegAssociated (fun (k : T) ω ↦ h k.1 (fun i ↦ X i.1 ω)) P)
    (hh_meas : ∀ k ∈ T, Measurable (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | ∑ k ∈ T, h k (fun i ↦ X i.1 ω) ≤
        (∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)]) - r} ≤
      Real.exp (-r ^ 2 / (2 * ∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)])) := by
  have hYm : ∀ k ∈ (Finset.univ : Finset T),
      AEMeasurable (fun ω ↦ h k.1 (fun i ↦ X i.1 ω)) P := fun k _ ↦
    (hh_meas k.1 k.2).comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦ hX_meas i.1)
  have hY01 : ∀ k ∈ (Finset.univ : Finset T),
      ∀ᵐ ω ∂P, h k.1 (fun i ↦ X i.1 ω) ∈ Set.Icc (0 : ℝ) 1 :=
    fun k _ ↦ Eventually.of_forall fun ω ↦ h01 k.1 k.2 _
  have hbound := hY.measureReal_sum_le_sub_le_exp hYm hY01 hr
  have hsum1 (ω : Ω) : (∑ k : T, h k.1 (fun i ↦ X i.1 ω)) = ∑ k ∈ T, h k (fun i ↦ X i.1 ω) :=
    Finset.sum_coe_sort T fun k ↦ h k (fun i ↦ X i.1 ω)
  have hsum2 : (∑ k : T, P[fun ω ↦ h k.1 (fun i ↦ X i.1 ω)]) =
      ∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)] :=
    Finset.sum_coe_sort T fun k ↦ P[fun ω ↦ h k (fun i ↦ X i.1 ω)]
  simpa only [hsum1, hsum2] using hbound

/-- **Disjoint-block monotone additive upper-tail Chernoff bound** for negatively associated
families and `[0, 1]`-valued monotone measurable block observables on `T : Finset κ`. -/
theorem measureReal_sum_disjoint_ge_of_monotone [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → α i.1) → ℝ) (hh_mono : ∀ k ∈ T, Monotone (h k))
    (hh_meas : ∀ k ∈ T, Measurable (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | (∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)]) + r ≤
        ∑ k ∈ T, h k (fun i ↦ X i.1 ω)} ≤
      Real.exp (-r ^ 2 / (2 * ((∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)]) + r / 3))) :=
  measureReal_sum_disjoint_ge_aux hX_meas
    (hX.isNegAssociated_subblock_monotone hS h hh_mono hh_meas) hh_meas h01 hr

/-- **Disjoint-block monotone additive lower-tail Chernoff bound** for negatively associated
families and `[0, 1]`-valued monotone measurable block observables on `T : Finset κ`. -/
theorem measureReal_sum_disjoint_le_of_monotone [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → α i.1) → ℝ) (hh_mono : ∀ k ∈ T, Monotone (h k))
    (hh_meas : ∀ k ∈ T, Measurable (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | ∑ k ∈ T, h k (fun i ↦ X i.1 ω) ≤
        (∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)]) - r} ≤
      Real.exp (-r ^ 2 / (2 * ∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)])) :=
  measureReal_sum_disjoint_le_aux hX_meas
    (hX.isNegAssociated_subblock_monotone hS h hh_mono hh_meas) hh_meas h01 hr

/-- **Disjoint-block antitone additive upper-tail Chernoff bound** for negatively associated
families and `[0, 1]`-valued antitone measurable block observables on `T : Finset κ`. -/
theorem measureReal_sum_disjoint_ge_of_antitone [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → α i.1) → ℝ) (hh_anti : ∀ k ∈ T, Antitone (h k))
    (hh_meas : ∀ k ∈ T, Measurable (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | (∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)]) + r ≤
        ∑ k ∈ T, h k (fun i ↦ X i.1 ω)} ≤
      Real.exp (-r ^ 2 / (2 * ((∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)]) + r / 3))) :=
  measureReal_sum_disjoint_ge_aux hX_meas
    (hX.isNegAssociated_subblock_antitone hS h hh_anti hh_meas) hh_meas h01 hr

/-- **Disjoint-block antitone additive lower-tail Chernoff bound** for negatively associated
families and `[0, 1]`-valued antitone measurable block observables on `T : Finset κ`. -/
theorem measureReal_sum_disjoint_le_of_antitone [IsProbabilityMeasure P]
    (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → α i.1) → ℝ) (hh_anti : ∀ k ∈ T, Antitone (h k))
    (hh_meas : ∀ k ∈ T, Measurable (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | ∑ k ∈ T, h k (fun i ↦ X i.1 ω) ≤
        (∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)]) - r} ≤
      Real.exp (-r ^ 2 / (2 * ∑ k ∈ T, P[fun ω ↦ h k (fun i ↦ X i.1 ω)])) :=
  measureReal_sum_disjoint_le_aux hX_meas
    (hX.isNegAssociated_subblock_antitone hS h hh_anti hh_meas) hh_meas h01 hr

end DisjointBlockCorollaries

end ProbabilityTheory.IsNegAssociated

namespace ProbabilityTheory

open TauCeti.Probability

section MultinomialDisjointCorollaries

variable {ι κ : Type*} [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι)

private lemma monotone_indicator_upperSet_pi {β : Type*} [Preorder β] {U : Set β}
    (hU : IsUpperSet U) : Monotone (U.indicator (fun _ : β ↦ (1 : ℝ))) := fun x y hxy ↦ by
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hU hxy hx)]
  · by_cases hy : y ∈ U <;> simp [hx, hy]

private lemma antitone_indicator_lowerSet_pi {β : Type*} [Preorder β] {L : Set β}
    (hL : IsLowerSet L) : Antitone (L.indicator (fun _ : β ↦ (1 : ℝ))) := fun x y hxy ↦ by
  by_cases hy : y ∈ L
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hL hxy hy)]
  · by_cases hx : x ∈ L <;> simp [hx, hy]

private lemma indicator_one_mem_Icc {β : Type*} (E : Set β) (x : β) :
    E.indicator (fun _ ↦ (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ E <;> simp [hx]

private lemma integral_indicator_block_multinomialMeasure
    {S : Finset ι} (E : Set ((i : S) → ℕ)) :
    (∫ k : ι → ℕ, E.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ k i.1) ∂(multinomialMeasure n p)) =
      (multinomialMeasure n p).real {k : ι → ℕ | (fun i : S ↦ k i.1) ∈ E} := by
  have hmeas : MeasurableSet {k : ι → ℕ | (fun i : S ↦ k i.1) ∈ E} :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (MeasurableSet.of_discrete)
  have hind : (fun k : ι → ℕ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ k i.1)) =
      ({k : ι → ℕ | (fun i : S ↦ k i.1) ∈ E} : Set (ι → ℕ)).indicator (1 : (ι → ℕ) → ℝ) := by
    ext k; by_cases hk : (fun i : S ↦ k i.1) ∈ E <;> simp [hk]
  rw [hind, integral_indicator_one hmeas]

/-- **Multinomial disjoint-block monotone additive upper-tail Chernoff bound**. -/
theorem multinomialMeasure_real_sum_disjoint_ge_of_monotone
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → ℕ) → ℝ) (hh_mono : ∀ k ∈ T, Monotone (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    (multinomialMeasure n p).real
        {m : ι → ℕ | (∑ k ∈ T, ∫ q, h k (fun i ↦ q i.1) ∂(multinomialMeasure n p)) + r ≤
          ∑ k ∈ T, h k (fun i ↦ m i.1)} ≤
      Real.exp (-r ^ 2 / (2 *
        ((∑ k ∈ T, ∫ q, h k (fun i ↦ q i.1) ∂(multinomialMeasure n p)) + r / 3))) := by
  let _ : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  exact (isNegAssociated_multinomialMeasure n p).measureReal_sum_disjoint_ge_of_monotone
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hS h hh_mono
    (fun _ _ ↦ measurable_of_countable _) h01 hr

/-- **Multinomial disjoint-block monotone additive lower-tail Chernoff bound**. -/
theorem multinomialMeasure_real_sum_disjoint_le_of_monotone
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → ℕ) → ℝ) (hh_mono : ∀ k ∈ T, Monotone (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    (multinomialMeasure n p).real
        {m : ι → ℕ | ∑ k ∈ T, h k (fun i ↦ m i.1) ≤
          (∑ k ∈ T, ∫ q, h k (fun i ↦ q i.1) ∂(multinomialMeasure n p)) - r} ≤
      Real.exp (-r ^ 2 / (2 *
        ∑ k ∈ T, ∫ q, h k (fun i ↦ q i.1) ∂(multinomialMeasure n p))) := by
  let _ : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  exact (isNegAssociated_multinomialMeasure n p).measureReal_sum_disjoint_le_of_monotone
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hS h hh_mono
    (fun _ _ ↦ measurable_of_countable _) h01 hr

/-- **Multinomial disjoint-block antitone additive upper-tail Chernoff bound**. -/
theorem multinomialMeasure_real_sum_disjoint_ge_of_antitone
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → ℕ) → ℝ) (hh_anti : ∀ k ∈ T, Antitone (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    (multinomialMeasure n p).real
        {m : ι → ℕ | (∑ k ∈ T, ∫ q, h k (fun i ↦ q i.1) ∂(multinomialMeasure n p)) + r ≤
          ∑ k ∈ T, h k (fun i ↦ m i.1)} ≤
      Real.exp (-r ^ 2 / (2 *
        ((∑ k ∈ T, ∫ q, h k (fun i ↦ q i.1) ∂(multinomialMeasure n p)) + r / 3))) := by
  let _ : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  exact (isNegAssociated_multinomialMeasure n p).measureReal_sum_disjoint_ge_of_antitone
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hS h hh_anti
    (fun _ _ ↦ measurable_of_countable _) h01 hr

/-- **Multinomial disjoint-block antitone additive lower-tail Chernoff bound**. -/
theorem multinomialMeasure_real_sum_disjoint_le_of_antitone
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (h : ∀ k, ((i : S k) → ℕ) → ℝ) (hh_anti : ∀ k ∈ T, Antitone (h k))
    (h01 : ∀ k ∈ T, ∀ x, h k x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    (multinomialMeasure n p).real
        {m : ι → ℕ | ∑ k ∈ T, h k (fun i ↦ m i.1) ≤
          (∑ k ∈ T, ∫ q, h k (fun i ↦ q i.1) ∂(multinomialMeasure n p)) - r} ≤
      Real.exp (-r ^ 2 / (2 *
        ∑ k ∈ T, ∫ q, h k (fun i ↦ q i.1) ∂(multinomialMeasure n p))) := by
  let _ : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  exact (isNegAssociated_multinomialMeasure n p).measureReal_sum_disjoint_le_of_antitone
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hS h hh_anti
    (fun _ _ ↦ measurable_of_countable _) h01 hr

/-- **Multinomial disjoint-block upper-set indicator upper-tail Chernoff bound**. -/
theorem multinomialMeasure_real_sum_upperSet_ge
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (U : ∀ k, Set ((i : S k) → ℕ)) (hU : ∀ k ∈ T, IsUpperSet (U k)) {r : ℝ} (hr : 0 ≤ r) :
    (multinomialMeasure n p).real
        {m : ι → ℕ | (∑ k ∈ T, (multinomialMeasure n p).real
            {q : ι → ℕ | (fun i : S k ↦ q i.1) ∈ U k}) + r ≤
          ∑ k ∈ T, (U k).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ m i.1)} ≤
      Real.exp (-r ^ 2 / (2 * ((∑ k ∈ T, (multinomialMeasure n p).real
        {q : ι → ℕ | (fun i : S k ↦ q i.1) ∈ U k}) + r / 3))) := by
  have hb := multinomialMeasure_real_sum_disjoint_ge_of_monotone n p hS
    (fun k x ↦ (U k).indicator (fun _ ↦ (1 : ℝ)) x)
    (fun k hk ↦ monotone_indicator_upperSet_pi (hU k hk))
    (fun k _ x ↦ indicator_one_mem_Icc (U k) x) hr
  simpa only [integral_indicator_block_multinomialMeasure] using hb

/-- **Multinomial disjoint-block upper-set indicator lower-tail Chernoff bound**. -/
theorem multinomialMeasure_real_sum_upperSet_le
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (U : ∀ k, Set ((i : S k) → ℕ)) (hU : ∀ k ∈ T, IsUpperSet (U k)) {r : ℝ} (hr : 0 ≤ r) :
    (multinomialMeasure n p).real
        {m : ι → ℕ | ∑ k ∈ T, (U k).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ m i.1) ≤
          (∑ k ∈ T, (multinomialMeasure n p).real
            {q : ι → ℕ | (fun i : S k ↦ q i.1) ∈ U k}) - r} ≤
      Real.exp (-r ^ 2 / (2 * ∑ k ∈ T, (multinomialMeasure n p).real
        {q : ι → ℕ | (fun i : S k ↦ q i.1) ∈ U k})) := by
  have hb := multinomialMeasure_real_sum_disjoint_le_of_monotone n p hS
    (fun k x ↦ (U k).indicator (fun _ ↦ (1 : ℝ)) x)
    (fun k hk ↦ monotone_indicator_upperSet_pi (hU k hk))
    (fun k _ x ↦ indicator_one_mem_Icc (U k) x) hr
  simpa only [integral_indicator_block_multinomialMeasure] using hb

/-- **Multinomial disjoint-block lower-set indicator upper-tail Chernoff bound**. -/
theorem multinomialMeasure_real_sum_lowerSet_ge
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (L : ∀ k, Set ((i : S k) → ℕ)) (hL : ∀ k ∈ T, IsLowerSet (L k)) {r : ℝ} (hr : 0 ≤ r) :
    (multinomialMeasure n p).real
        {m : ι → ℕ | (∑ k ∈ T, (multinomialMeasure n p).real
            {q : ι → ℕ | (fun i : S k ↦ q i.1) ∈ L k}) + r ≤
          ∑ k ∈ T, (L k).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ m i.1)} ≤
      Real.exp (-r ^ 2 / (2 * ((∑ k ∈ T, (multinomialMeasure n p).real
        {q : ι → ℕ | (fun i : S k ↦ q i.1) ∈ L k}) + r / 3))) := by
  have hb := multinomialMeasure_real_sum_disjoint_ge_of_antitone n p hS
    (fun k x ↦ (L k).indicator (fun _ ↦ (1 : ℝ)) x)
    (fun k hk ↦ antitone_indicator_lowerSet_pi (hL k hk))
    (fun k _ x ↦ indicator_one_mem_Icc (L k) x) hr
  simpa only [integral_indicator_block_multinomialMeasure] using hb

/-- **Multinomial disjoint-block lower-set indicator lower-tail Chernoff bound**. -/
theorem multinomialMeasure_real_sum_lowerSet_le
    {T : Finset κ} {S : κ → Finset ι} (hS : (T : Set κ).PairwiseDisjoint S)
    (L : ∀ k, Set ((i : S k) → ℕ)) (hL : ∀ k ∈ T, IsLowerSet (L k)) {r : ℝ} (hr : 0 ≤ r) :
    (multinomialMeasure n p).real
        {m : ι → ℕ | ∑ k ∈ T, (L k).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ m i.1) ≤
          (∑ k ∈ T, (multinomialMeasure n p).real
            {q : ι → ℕ | (fun i : S k ↦ q i.1) ∈ L k}) - r} ≤
      Real.exp (-r ^ 2 / (2 * ∑ k ∈ T, (multinomialMeasure n p).real
        {q : ι → ℕ | (fun i : S k ↦ q i.1) ∈ L k})) := by
  have hb := multinomialMeasure_real_sum_disjoint_le_of_antitone n p hS
    (fun k x ↦ (L k).indicator (fun _ ↦ (1 : ℝ)) x)
    (fun k hk ↦ antitone_indicator_lowerSet_pi (hL k hk))
    (fun k _ x ↦ indicator_one_mem_Icc (L k) x) hr
  simpa only [integral_indicator_block_multinomialMeasure] using hb

end MultinomialDisjointCorollaries

/-! ### Non-vacuity witness on `multinomialMeasure 2` for `Fin 2` -/

section Witness

private noncomputable def finTwoUniformSimplex : Convexity.StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (2 : ℝ≥0)⁻¹
  nonneg := fun _ ↦ bot_le
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; norm_num

private lemma coe_finTwoUniformSimplex_weights (i : Fin 2) :
    (finTwoUniformSimplex.weights i : ℝ) = (1 / 2 : ℝ) := by
  simp [finTwoUniformSimplex]

/-- **Non-vacuity witness on `multinomialMeasure 2` for `Fin 2`**: throwing `2` balls uniformly
into `2` bins (`μ = multinomialMeasure 2 p₀` with `p₀ = (1/2, 1/2)`) gives a `[Nontrivial]`
negatively associated family with strictly negative off-diagonal count covariance `-1 / 2 < 0`,
non-independent monotone indicators `X i k = 1_{2 ≤ k i}` (`P(X₀ = 1 ∧ X₁ = 1) = 0 ≠ 1 / 16`),
mean sum `1 / 2`, and strictly positive upper-tail probability `1 / 2 ∈ (0, 1)` strictly separated
below the Bennett-rate, rational Bernstein, and `δ ^ 2 / 3` Chernoff bounds. -/
theorem exists_nontrivial_multinomial_negAssoc_chernoff_witness :
    ∃ p₀ : Convexity.StdSimplex ℝ≥0 (Fin 2),
      p₀.weights 0 = 1 / 2 ∧ p₀.weights 1 = 1 / 2 ∧
      let μ : Measure (Fin 2 → ℕ) := multinomialMeasure 2 p₀
      let X : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i k ↦ if 2 ≤ k i then 1 else 0
      Nontrivial (Fin 2) ∧ Nontrivial (Fin 2 → ℕ) ∧
        IsNegAssociated (fun i (k : Fin 2 → ℕ) ↦ (k i : ℝ)) μ ∧
        cov[fun k : Fin 2 → ℕ ↦ (k 0 : ℝ), fun k ↦ (k 1 : ℝ); μ] = -(1 / 2 : ℝ) ∧
        IsNegAssociated X μ ∧
        μ.real {k | X 0 k = 1 ∧ X 1 k = 1} ≠ μ.real {k | X 0 k = 1} * μ.real {k | X 1 k = 1} ∧
        (∑ i : Fin 2, μ[X i]) = 1 / 2 ∧
        μ.real {k | (1 + 1) * (∑ i : Fin 2, μ[X i]) ≤ ∑ i : Fin 2, X i k} = 1 / 2 ∧
        0 < μ.real {k | (1 + 1) * (∑ i : Fin 2, μ[X i]) ≤ ∑ i : Fin 2, X i k} ∧
        μ.real {k | (1 + 1) * (∑ i : Fin 2, μ[X i]) ≤ ∑ i : Fin 2, X i k} <
          Real.exp (-(∑ i : Fin 2, μ[X i]) * bennettRate 1) ∧
        Real.exp (-(∑ i : Fin 2, μ[X i]) * bennettRate 1) <
          Real.exp (-(∑ i : Fin 2, μ[X i]) * 1 ^ 2 / (2 + 2 * 1 / 3)) ∧
        Real.exp (-(∑ i : Fin 2, μ[X i]) * 1 ^ 2 / (2 + 2 * 1 / 3)) <
          Real.exp (-(∑ i : Fin 2, μ[X i]) * 1 ^ 2 / 3) ∧
        Real.exp (-(∑ i : Fin 2, μ[X i]) * 1 ^ 2 / 3) < 1 := by
  refine ⟨finTwoUniformSimplex, by simp [finTwoUniformSimplex],
    by simp [finTwoUniformSimplex], ?_⟩
  let μ : Measure (Fin 2 → ℕ) := multinomialMeasure 2 finTwoUniformSimplex
  let X : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i k ↦ if 2 ≤ k i then 1 else 0
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure 2 finTwoUniformSimplex
  have hcov : cov[fun k : Fin 2 → ℕ ↦ (k 0 : ℝ), fun k ↦ (k 1 : ℝ); μ] = -(1 / 2 : ℝ) := by
    rw [covariance_cast_apply_multinomialMeasure]
    simp [coe_finTwoUniformSimplex_weights]
  have hNA_X : IsNegAssociated X μ :=
    (isNegAssociated_multinomialMeasure 2 finTwoUniformSimplex).comp_monotone_coord
      (fun _ m ↦ if 2 ≤ m then (1 : ℝ) else 0)
      (fun _ m₁ m₂ hm ↦ by dsimp only; split_ifs <;> linarith)
      (fun _ ↦ Measurable.of_discrete)
  have h_ae_sum : ∀ᵐ k ∂μ, k 0 + k 1 = 2 := by
    have h1 : μ {k : Fin 2 → ℕ | ∑ i, k i = 2} = 1 :=
      multinomialMeasure_sum_eq 2 finTwoUniformSimplex
    have h0 : μ ({k : Fin 2 → ℕ | ∑ i, k i = 2}ᶜ) = 0 := by
      rw [measure_compl (MeasurableSet.of_discrete) (measure_ne_top _ _), h1]; simp
    filter_upwards [ae_iff.mpr (by simpa [Fin.sum_univ_two, Set.compl_def] using h0)] with k hk
    exact hk
  have h_sing (a b : ℕ) (hab : a + b = 2) :
      μ.real {![a, b]} =
        ((2 : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ))) * (1 / 4 : ℝ) := by
    rw [multinomialMeasure_real_singleton]
    have hsum : ∑ i : Fin 2, ![a, b] i = 2 := by simpa [Fin.sum_univ_two] using hab
    simp only [hsum, ↓reduceIte, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      coe_finTwoUniformSimplex_weights, Nat.cast_ofNat, Nat.factorial_two]
    rw [← pow_add, hab]; norm_num
  have h20 : μ.real {![2, 0]} = 1 / 4 := by
    rw [h_sing 2 0 rfl]; norm_num [Nat.factorial]
  have h02 : μ.real {![0, 2]} = 1 / 4 := by
    rw [h_sing 0 2 rfl]; norm_num [Nat.factorial]
  have hX0_set : ({k : Fin 2 → ℕ | X 0 k = 1} : Set (Fin 2 → ℕ)) =ᵐ[μ] {![2, 0]} := by
    filter_upwards [h_ae_sum] with k hk
    simp only [X, Set.mem_singleton_iff]
    constructor
    · intro hX0
      have hk0 : 2 ≤ k 0 := by by_contra hlt; simp [hlt] at hX0
      ext i; fin_cases i <;> simp <;> omega
    · rintro rfl; simp
  have hX1_set : ({k : Fin 2 → ℕ | X 1 k = 1} : Set (Fin 2 → ℕ)) =ᵐ[μ] {![0, 2]} := by
    filter_upwards [h_ae_sum] with k hk
    simp only [X, Set.mem_singleton_iff]
    constructor
    · intro hX1
      have hk1 : 2 ≤ k 1 := by by_contra hlt; simp [hlt] at hX1
      ext i; fin_cases i <;> simp <;> omega
    · rintro rfl; simp
  have hp0 : μ.real {k | X 0 k = 1} = 1 / 4 := by rw [measureReal_congr hX0_set, h20]
  have hp1 : μ.real {k | X 1 k = 1} = 1 / 4 := by rw [measureReal_congr hX1_set, h02]
  have hboth0 : μ.real {k | X 0 k = 1 ∧ X 1 k = 1} = 0 := by
    have hcongr : ({k : Fin 2 → ℕ | X 0 k = 1 ∧ X 1 k = 1} : Set (Fin 2 → ℕ)) =ᵐ[μ] ∅ := by
      filter_upwards [h_ae_sum] with k hk
      simp only [X, Set.mem_empty_iff_false, iff_false, not_and]
      intro h0 h1
      have hk0 : 2 ≤ k 0 := by by_contra hlt; simp [hlt] at h0
      have hk1 : 2 ≤ k 1 := by by_contra hlt; simp [hlt] at h1
      omega
    rw [measureReal_congr hcongr, measureReal_empty]
  have hind_ne : μ.real {k | X 0 k = 1 ∧ X 1 k = 1} ≠
      μ.real {k | X 0 k = 1} * μ.real {k | X 1 k = 1} := by
    rw [hboth0, hp0, hp1]; norm_num
  have hmean0 : μ[X 0] = 1 / 4 := by
    have heq : X 0 = ({k : Fin 2 → ℕ | X 0 k = 1} : Set (Fin 2 → ℕ)).indicator
        (1 : (Fin 2 → ℕ) → ℝ) := by
      ext k; by_cases h : 2 ≤ k 0 <;> simp [X, Set.indicator, h] <;> omega
    rw [heq, integral_indicator_one (MeasurableSet.of_discrete), hp0]
  have hmean1 : μ[X 1] = 1 / 4 := by
    have heq : X 1 = ({k : Fin 2 → ℕ | X 1 k = 1} : Set (Fin 2 → ℕ)).indicator
        (1 : (Fin 2 → ℕ) → ℝ) := by
      ext k; by_cases h : 2 ≤ k 1 <;> simp [X, Set.indicator, h] <;> omega
    rw [heq, integral_indicator_one (MeasurableSet.of_discrete), hp1]
  have hmean_sum : (∑ i : Fin 2, μ[X i]) = 1 / 2 := by
    rw [Fin.sum_univ_two, hmean0, hmean1]; norm_num
  have htail_set :
      ({k : Fin 2 → ℕ | (1 + 1) * (∑ i : Fin 2, μ[X i]) ≤ ∑ i : Fin 2, X i k} :
        Set (Fin 2 → ℕ)) =ᵐ[μ] ({![2, 0]} ∪ {![0, 2]}) := by
    filter_upwards [h_ae_sum] with k hk
    rw [hmean_sum, Fin.sum_univ_two]
    simp only [X, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hle
      by_cases hk0 : 2 ≤ k 0
      · left; ext i; fin_cases i <;> simp <;> omega
      · by_cases hk1 : 2 ≤ k 1
        · right; ext i; fin_cases i <;> simp <;> omega
        · simp [hk0, hk1] at hle; norm_num at hle
    · rintro (rfl | rfl) <;> norm_num
  have htail :
      μ.real {k | (1 + 1) * (∑ i : Fin 2, μ[X i]) ≤ ∑ i : Fin 2, X i k} = 1 / 2 := by
    have hdisj : Disjoint ({![2, 0]} : Set (Fin 2 → ℕ)) {![0, 2]} :=
      Set.disjoint_singleton.mpr (by decide)
    rw [measureReal_congr htail_set, measureReal_def,
      measure_union hdisj (MeasurableSet.singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def, h20, h02]
    norm_num
  have hhalf_lt_bennett : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ) * bennettRate 1) := by
    have hben : Real.exp (-(1 / 2 : ℝ) * bennettRate 1) = Real.exp (1 / 2 : ℝ) / 2 := by
      rw [bennettRate_def]
      have h2 : (1 + 1 : ℝ) = 2 := by norm_num
      rw [h2, show -(1 / 2 : ℝ) * (2 * Real.log 2 - 1) = (1 / 2 : ℝ) - Real.log 2 by ring,
        Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hben]
    have h1 : (1 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  refine ⟨inferInstance, inferInstance, isNegAssociated_cast_multinomialMeasure 2 _, hcov,
    hNA_X, hind_ne, hmean_sum, htail, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htail]; norm_num
  · rwa [htail, hmean_sum]
  · rw [hmean_sum]
    exact ProbabilityTheory.exp_neg_mul_bennettRate_lt_exp_neg_mul_div
      (by norm_num) zero_lt_one
  · rw [hmean_sum]
    exact ProbabilityTheory.exp_neg_mul_div_lt_exp_neg_mul_div_three
      (by norm_num) zero_lt_one le_rfl
  · rw [hmean_sum, Real.exp_lt_one_iff]; norm_num

end Witness

end ProbabilityTheory
