module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleTailCLT

import PaperLib.Probability.CentralLimitTheorem.MartingaleTailSeries
import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Non-Vacuity and Sharpness Witnesses for the Conditional Martingale Tail CLT

Non-vacuity and sharpness counterexamples for the conditional martingale tail central limit theorem
(`PaperLib.Probability.CentralLimitTheorem.MartingaleTailCLT`), constructed on
$\mathbb{R}^{\mathbb{N}}$ with infinite product laws:

1. **Non-vacuity witness** (`ProbabilityTheory.exists_martingaleTailCLT_witness`): an $L^2$-bounded
   martingale with non-constant asymptotic conditional variance $V(\omega) \in \{1, 4\}$
   satisfying all hypotheses and conclusion of the conditional martingale tail CLT.
2. **Sharpness of dominated jumps**
   (`ProbabilityTheory.exists_not_martingaleTailCLT_of_unbounded_jumps`): an $L^2$-bounded
   martingale with tail quadratic variation converging to $0$ almost surely that violates the
   dominated jump envelope and fails conditional Gaussian convergence.
3. **Sharpness of tail quadratic variation convergence**
   (`ProbabilityTheory.exists_not_martingaleTailCLT_of_non_convergent_qv`): a uniformly bounded
   martingale with $\sup_n \sqrt{n+1}|M_{n+1} - M_n| \le 2$ whose oscillating lacunary jumps
   prevent almost sure conditional convergence to any limit kernel.

## Main declarations

* `ProbabilityTheory.exists_martingaleTailCLT_witness`
* `ProbabilityTheory.exists_not_martingaleTailCLT_of_unbounded_jumps`
* `ProbabilityTheory.exists_not_martingaleTailCLT_of_non_convergent_qv`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma tendsto_nat_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine h1.congr fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]; ring

section Witnesses

private lemma coord_sm : ∀ i : ℕ, StronglyMeasurable (fun ω : ℕ → ℝ ↦ ω i) :=
  fun i ↦ (measurable_pi_apply i).stronglyMeasurable

private noncomputable def coordFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  Filtration.natural (fun i (ω : ℕ → ℝ) ↦ ω i) coord_sm

private lemma measurable_coord_le {i n : ℕ} (hi : i ≤ n) :
    Measurable[coordFiltration n] (fun ω : ℕ → ℝ ↦ ω i) :=
  measurable_iff_comap_le.mpr (le_iSup₂ (f := fun j (_ : j ≤ n) ↦
    MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω j) inferInstance) i hi)

private lemma rademacher_ae_abs_eq_one {P : Measure (ℕ → ℝ)}
    (hmap : ∀ k, Measure.map (fun ω : ℕ → ℝ ↦ ω k) P = TauCeti.Probability.rademacherMeasure)
    (k : ℕ) : ∀ᵐ ω ∂P, |ω k| = 1 :=
  (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap k)).mono
    fun _ h ↦ by rcases h with h | h <;> simp [h]

private lemma aemeasurable_sqrt_mul_sub_limitProcess {P : Measure (ℕ → ℝ)}
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ))}
    {M : ℕ → (ℕ → ℝ) → ℝ} (hM : Martingale M ℱ P) (n : ℕ) :
    AEMeasurable (fun ω ↦ Real.sqrt n * (M n ω - ℱ.limitProcess M P ω)) P :=
  ((((hM.stronglyAdapted n).mono (ℱ.le n)).measurable.sub
    ((Filtration.stronglyMeasurable_limitProcess (𝓕 := ℱ) (X := M) (P := P)).mono
      (iSup_le ℱ.le)).measurable).const_mul _).aemeasurable

private lemma lintegral_iSup_sub_lt_top_of_ae_le {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {M : ℕ → (ℕ → ℝ) → ℝ} (K : ℝ)
    (hbd : ∀ᵐ ω ∂P, ∀ n : ℕ, Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω| ≤ K) :
    ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤ :=
  (lintegral_mono_ae (hbd.mono fun _ hω ↦ iSup_le fun n ↦
    ENNReal.ofReal_le_ofReal (hω n))).trans_lt <| by
      rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top

private lemma coord_sum_martingale_l2 {ν : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hmean : ∀ k, ∫ x, x ∂(ν (k + 1)) = 0)
    (hvar : ∀ k, ∃ B : ℝ, ∀ᵐ x ∂(ν (k + 1)), |x| ≤ B)
    {c : ℕ → (ℕ → ℝ) → ℝ} (hc_meas : ∀ k, Measurable[coordFiltration k] (c k))
    (hc_bd : ∀ k, ∃ C : ℝ, ∀ᵐ ω ∂(Measure.infinitePi ν), |c k ω| ≤ C)
    (hsum : Summable (fun k : ℕ ↦ ∫ ω, (c k ω * ω (k + 1)) ^ 2 ∂(Measure.infinitePi ν))) :
    let P := Measure.infinitePi ν
    let M : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, c k ω * ω (k + 1)
    Martingale M coordFiltration P ∧ ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C := by
  intro P M
  have hmap (i : ℕ) : Measure.map (fun ω : ℕ → ℝ ↦ ω i) P = ν i :=
    (measurePreserving_eval_infinitePi ν i).map_eq
  have hmem_coord (k : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ ω (k + 1)) 2 P := by
    obtain ⟨B, hB⟩ := hvar k
    refine MemLp.of_bound (measurable_pi_apply (k + 1)).aestronglyMeasurable B ?_
    rw [ae_iff, show {ω : ℕ → ℝ | ¬‖ω (k + 1)‖ ≤ B} =
      (fun ω : ℕ → ℝ ↦ ω (k + 1)) ⁻¹' {x | |x| ≤ B}ᶜ by ext; simp [Real.norm_eq_abs],
      ← Measure.map_apply (measurable_pi_apply (k + 1))
      (measurableSet_le continuous_abs.measurable measurable_const).compl, hmap (k + 1)]
    exact ae_iff.mp hB
  have hΔ_sm (k : ℕ) : StronglyMeasurable[coordFiltration (k + 1)] (fun ω ↦ c k ω * ω (k + 1)) :=
    ((hc_meas k).mono (coordFiltration.mono (Nat.le_succ k)) le_rfl).stronglyMeasurable.mul
      (measurable_coord_le (le_refl (k + 1))).stronglyMeasurable
  have hΔ_mem (k : ℕ) : MemLp (fun ω ↦ c k ω * ω (k + 1)) 2 P :=
    let ⟨C, hC⟩ := hc_bd k
    (memLp_top_of_bound ((hc_meas k).mono (coordFiltration.le k) le_rfl).aestronglyMeasurable
      C (hC.mono fun _ h ↦ by rwa [Real.norm_eq_abs])).mul (hmem_coord k)
  have hM_sm (n : ℕ) : StronglyMeasurable[coordFiltration n] (M n) :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      (hΔ_sm k).mono (coordFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hM_mem (n : ℕ) : MemLp (M n) 2 P := by
    dsimp only [M]; induction Finset.range n using Finset.induction_on with
    | empty => simp
    | insert k _ hk ih => simp_rw [Finset.sum_insert hk]; exact (hΔ_mem k).add ih
  have hM_int (n : ℕ) : Integrable (M n) P := (hM_mem n).integrable one_le_two
  have hM_mart : Martingale M coordFiltration P := by
    refine martingale_of_condExp_sub_eq_zero_nat hM_sm hM_int fun n ↦ ?_
    have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi ν).indep_comap_natural_of_lt
      coord_sm (Nat.lt_succ_self n)
    have hdiff : M (n + 1) - M n = fun ω ↦ (fun p : ℝ × ℝ ↦ p.1 * p.2) (c n ω, ω (n + 1)) := by
      ext ω; simp [M, Finset.sum_range_succ]
    have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (μ := P) (coordFiltration.le n) (hc_meas n) (measurable_pi_apply (n + 1)) hind
      (Continuous.stronglyMeasurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2))
      (hdiff ▸ (hM_int (n + 1)).sub (hM_int n))
    rw [hdiff]; filter_upwards [hce] with ω hω
    change P[fun ω' ↦ c n ω' * ω' (n + 1) | coordFiltration n] ω = 0
    rw [hω, hmap (n + 1), integral_const_mul, hmean n, mul_zero]
  have hξ_mda : IsMartingaleDiffArray (fun _ k ω ↦ M (k + 1) ω - M k ω)
      (fun _ ↦ coordFiltration) id (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun _ k _ ↦ ⟨(hM_sm (k + 1)).sub
      ((hM_sm k).mono (coordFiltration.mono (Nat.le_succ k))), (hM_mem (k + 1)).sub (hM_mem k),
      (hM_int (k + 1)).sub (hM_int k), (condExp_sub (hM_int (k + 1)) (hM_int k)
        (coordFiltration k)).trans <| by
        rw [condExp_of_stronglyMeasurable (coordFiltration.le k) (hM_sm k) (hM_int k)]
        exact (hM_mart.condExp_ae_eq (Nat.le_succ k)).mono fun _ h1 ↦ by simp [h1]⟩
  refine ⟨hM_mart, Real.toNNReal (Real.sqrt (∑' k : ℕ, ∫ ω, (c k ω * ω (k + 1)) ^ 2 ∂P)),
    fun n ↦ ?_⟩
  have hsq_le : ∫ ω, M n ω ^ 2 ∂P ≤ ∑' k : ℕ, ∫ ω, (c k ω * ω (k + 1)) ^ 2 ∂P := by
    have hid := hξ_mda.integral_sum_sq_eq n; simp only [id_eq] at hid
    have htel : (fun ω ↦ (∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω)) ^ 2) =
        fun ω ↦ M n ω ^ 2 := by ext ω; rw [Finset.sum_range_sub (fun k ↦ M k ω) n]; simp [M]
    rw [← htel, hid]; simp only [rowPredictableQuadVar_def]
    rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
    have hcongr : ∑ k ∈ Finset.range n, ∫ ω, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 |
        coordFiltration k] ω ∂P = ∑ k ∈ Finset.range n, ∫ ω, (c k ω * ω (k + 1)) ^ 2 ∂P :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_condExp (coordFiltration.le k)]; simp [M, Finset.sum_range_succ]
    change ∑ k ∈ Finset.range n, ∫ ω, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 |
        coordFiltration k] ω ∂P ≤ ∑' k : ℕ, ∫ ω, (c k ω * ω (k + 1)) ^ 2 ∂P
    exact hcongr ▸ hsum.sum_le_tsum _ fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [(hM_mem n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [← one_div, ← Real.sqrt_eq_rpow, ← Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_le_coe]
  exact Real.toNNReal_le_toNNReal (Real.sqrt_le_sqrt hsq_le)

private noncomputable def tentBCF (center radius : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (radius - |x - center|), by fun_prop⟩ (max radius 0) fun x y ↦ by
      have h0 (z : ℝ) : 0 ≤ max 0 (radius - |z - center|) ∧
          max 0 (radius - |z - center|) ≤ max radius 0 :=
        ⟨le_max_left _ _, max_le (le_max_right _ _)
          ((sub_le_self _ (abs_nonneg _)).trans (le_max_left _ _))⟩
      rw [Real.dist_eq, abs_le]; simp only [ContinuousMap.coe_mk]
      constructor <;> linarith [h0 x, h0 y]

private lemma not_almostSureCondConverges_of_subseq_gap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    {hℱ : ∀ n, ℱ n ≤ mΩ} {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    {κ : Ω → ProbabilityMeasure ℝ} (f : BoundedContinuousFunction ℝ ℝ) {a b : ℝ} (hab : a < b)
    {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : Tendsto φ₁ atTop atTop) (hφ₂ : Tendsto φ₂ atTop atTop)
    (h1 : ∀ᵐ ω ∂P, ∀ m, b ≤ P[fun ω' ↦ f (X (φ₁ m) ω') | ℱ (φ₁ m)] ω)
    (h2 : ∀ᵐ ω ∂P, ∀ m, P[fun ω' ↦ f (X (φ₂ m) ω') | ℱ (φ₂ m)] ω ≤ a) :
    ¬ AlmostSureCondConverges P ℱ hℱ X κ := by
  intro hasc
  have hfalse : ∀ᵐ _ ∂P, False := by
    filter_upwards [hasc.tendsto_ae_condExp_boundedContinuous hX f, h1, h2] with ω hall h1ω h2ω
    linarith [ge_of_tendsto (hall.comp hφ₁) (.of_forall h1ω),
      le_of_tendsto (hall.comp hφ₂) (.of_forall h2ω)]
  exact absurd (ae_iff.mp hfalse) (by simp)

private lemma sum_filter_lac_le {Nseq : ℕ → ℕ} (hN : StrictMono Nseq) {f : ℕ → ℝ}
    (hf_nn : ∀ m, 0 ≤ f m) (hf_sum : Summable f) (n : ℕ)
    (g : ℕ → ℝ) (hg_eq : ∀ m, g (Nseq m) = f m) :
    ∑ k ∈ (Finset.range n).filter (fun k ↦ ∃ m ≤ k, k = Nseq m), g k ≤ ∑' m : ℕ, f m := by
  classical
  have hsub : (Finset.range n).filter (fun k ↦ ∃ m ≤ k, k = Nseq m) ⊆
      (Finset.range n).image Nseq := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨m, hmk, rfl⟩ := hk.2
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (lt_of_le_of_lt hmk hk.1), rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk; exact (hg_eq m).symm ▸ hf_nn m).trans ?_
  rw [Finset.sum_image fun _ _ _ _ h ↦ hN.injective h]
  exact (Finset.sum_le_sum fun m _ ↦ (hg_eq m).le).trans (hf_sum.sum_le_tsum _ fun _ _ ↦ hf_nn _)

/-- **Non-vacuity witness for the conditional martingale tail CLT**: on $\mathbb{R}^{\mathbb{N}}$
with the infinite product of symmetric Rademacher laws and its natural coordinate filtration
$(\mathcal{F}_n)$, the martingale $M_n(\omega) = \sum_{k=0}^{n-1} \sigma(\omega)\omega_{k+1}/(k+1)$
with $\sigma(\omega) = 2$ if $\omega_0 = 1$ and $1$ otherwise is $L^2$-bounded, converges almost
surely to $M_\infty$, satisfies $\int^- \sup_n \sqrt{n+1}|M_{n+1} - M_n| < \infty$, and has
non-constant tail quadratic variation $V(\omega) = \sigma(\omega)^2 \in \{1, 4\}$ such that
$\sqrt{n}(M_n - M_\infty)$ converges almost surely conditionally to $\mathcal{N}(0, V)$. -/
theorem exists_martingaleTailCLT_witness :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (M : ℕ → (ℕ → ℝ) → ℝ) (Mlim V : (ℕ → ℝ) → ℝ),
      Martingale M ℱ P ∧ (∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω))) ∧
      (∫⁻ ω, (⨆ n : ℕ,
        ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (n : ℝ) * ∑' k : ℕ, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω))) ∧
      (∀ ω, 1 ≤ V ω) ∧ (∃ ω₁ ω₂, V ω₁ ≠ V ω₂) ∧
      AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
        (fun n ω ↦ Real.sqrt n * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) := by
  let ν : ℕ → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi ν
  let ℱ := coordFiltration
  let σ : (ℕ → ℝ) → ℝ := fun ω ↦ if ω 0 = 1 then 2 else 1
  let c : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ σ ω / ((k : ℝ) + 1)
  let M : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, c k ω * ω (k + 1)
  let V : (ℕ → ℝ) → ℝ := fun ω ↦ σ ω ^ 2
  have hσ_bd (ω : ℕ → ℝ) : 1 ≤ σ ω ∧ σ ω ≤ 2 := by dsimp only [σ]; split_ifs <;> norm_num
  have hrad := rademacher_ae_abs_eq_one fun i ↦ (measurePreserving_eval_infinitePi ν i).map_eq
  have hinv_sum : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun _ ↦ by push_cast; ring
  have hvar_sum : Summable (fun k : ℕ ↦ ∫ ω, (c k ω * ω (k + 1)) ^ 2 ∂P) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦
      (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const (4 * (1 / ((k : ℝ) + 1) ^ 2))) ((hrad (k + 1)).mono fun ω hω ↦ by
          dsimp only [c]; rw [mul_pow, div_pow, ← sq_abs (ω (k + 1)), hω, one_pow, mul_one,
            mul_one_div]
          exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by linarith [(hσ_bd ω).1])
            (hσ_bd ω).2 2).trans_eq (by norm_num)) (sq_nonneg _))).trans_eq (by simp))
      (hinv_sum.mul_left 4)
  have hc_meas (k : ℕ) : Measurable[ℱ k] (c k) :=
    (Measurable.ite (measurableSet_eq_fun (measurable_coord_le (Nat.zero_le k)) measurable_const)
      measurable_const measurable_const).div_const _
  obtain ⟨hM_mart, hM_L2⟩ := coord_sum_martingale_l2
    (fun _ ↦ by simp [ν, TauCeti.Probability.integral_rademacherMeasure])
    (fun k ↦ ⟨1, by rw [ae_iff]; simp [ν, TauCeti.Probability.rademacherMeasure_eq]⟩)
    hc_meas (fun k ↦ ⟨2 / ((k : ℝ) + 1), .of_forall fun ω ↦ by
      rw [abs_div, abs_of_nonneg (by linarith [(hσ_bd ω).1] : 0 ≤ σ ω),
        abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
      exact div_le_div_of_nonneg_right (hσ_bd ω).2 (by positivity)⟩) hvar_sum
  let Mlim : (ℕ → ℝ) → ℝ := ℱ.limitProcess M P
  have hM_lim := hM_mart.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hM_L2.choose_spec
  have hdom : ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤ :=
    lintegral_iSup_sub_lt_top_of_ae_le 2 ((ae_all_iff.mpr hrad).mono fun ω hω n ↦ by
      rw [show M (n + 1) ω - M n ω = c n ω * ω (n + 1) by simp [M, Finset.sum_range_succ],
        abs_mul, hω (n + 1), mul_one, abs_div,
        abs_of_nonneg (by linarith [(hσ_bd ω).1] : 0 ≤ σ ω),
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), mul_div_assoc']
      have hle1 : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := le_of_sq_le_sq
        (by rw [Real.sq_sqrt (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
        (by positivity)
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr <| by
        nlinarith [(hσ_bd ω).2, hle1, Real.sqrt_nonneg ((n : ℝ) + 1)])
  have hqv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω)) := by
    filter_upwards [ae_all_iff.mpr hrad] with ω hω
    have h0 := tendsto_mul_tsum_one_div_add_sq.const_mul (V ω); rw [mul_one] at h0
    refine h0.congr fun n ↦ ?_
    rw [← mul_assoc, mul_comm (V ω), mul_assoc, ← tsum_mul_left]
    refine congrArg ((n : ℝ) * ·) (tsum_congr fun k ↦ ?_)
    rw [show M (n + k + 1) ω - M (n + k) ω = c (n + k) ω * ω (n + k + 1) by
        simp [M, Finset.sum_range_succ],
      mul_pow, ← sq_abs (ω (n + k + 1)), hω (n + k + 1), one_pow, mul_one]
    dsimp only [c, V]; rw [div_pow, mul_one_div]; simp only [Nat.cast_add, add_assoc]
  exact ⟨P, inferInstance, ℱ, M, Mlim, V, hM_mart, hM_L2, hM_lim, hdom, hqv,
    fun ω ↦ by nlinarith [(hσ_bd ω).1], ⟨fun _ ↦ 1, fun _ ↦ -1, by norm_num [V, σ]⟩,
    Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian hM_mart hM_L2 hM_lim hdom hqv⟩

private lemma bernoulli_tail_martingale_data :
    let q : ℕ → ℝ := fun k ↦ (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2))⁻¹
    let b : ℕ → ℝ := fun k ↦ (Real.sqrt ((k : ℝ) + 1))⁻¹ - (Real.sqrt ((k : ℝ) + 2))⁻¹
    (∀ k, 0 < q k ∧ q k < 1) ∧ (∀ k, 0 < b k ∧ b k ≤ (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹) ∧
      Summable q ∧ Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, b (n + k) ^ 2) atTop (𝓝 0) := by
  intro q b
  have hq (k : ℕ) : 0 < q k ∧ q k < 1 := ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ <| by
    have h2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [Real.sqrt_le_sqrt h2.le, Real.sqrt_one]⟩
  have hb (k : ℕ) : 0 < b k ∧ b k ≤ (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    set s1 := Real.sqrt ((k : ℝ) + 1); set s2 := Real.sqrt ((k : ℝ) + 2)
    have hs1 : 0 < s1 := by positivity
    have hs2 : 0 < s2 := by positivity
    refine ⟨sub_pos.mpr (inv_strictAnti₀ hs1 (Real.sqrt_lt_sqrt (by positivity) (by linarith))), ?_⟩
    have hconj : (s2 - s1) * (s2 + s1) = 1 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 2),
        Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1)]
    have hnum : s2 - s1 ≤ s1⁻¹ := by
      rw [le_inv_comm₀ (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith))) hs1]
      linarith [inv_eq_of_mul_eq_one_right hconj]
    rw [show b k = (s2 - s1) / (s1 * s2) from inv_sub_inv hs1.ne' hs2.ne']
    refine (div_le_div₀ (inv_pos.mpr hs1).le hnum (mul_pos hs1 hs1)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hs1.le)).trans_eq ?_
    rw [div_eq_mul_inv, ← mul_inv, Real.mul_self_sqrt (by positivity), mul_comm]
  have hsq_dom : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))).congr
      fun _ ↦ by push_cast; rfl
  have hsum_q : Summable q := ((summable_nat_add_iff 1).mpr hsq_dom).congr fun k ↦ by
    dsimp only [q]
    have hx : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
      show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, Real.sqrt_eq_rpow,
      ← Real.rpow_one_add' hx.le (by norm_num), show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      Real.rpow_neg hx.le]
  have hinv_sum : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun _ ↦ by push_cast; ring
  have hb_sq_sum : Summable (fun m : ℕ ↦ b m ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦
      (pow_le_pow_left₀ (hb m).1.le (hb m).2 2).trans <| by
        rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity), one_div]
        exact inv_anti₀ (by positivity)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg ((m : ℝ) + 1)])) hinv_sum
  refine ⟨hq, hb, hsum_q, hsq_dom, squeeze_zero
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun _ ↦ sq_nonneg _)) (fun n ↦ ?_) (by
      simpa [one_div] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).mul
          tendsto_mul_tsum_one_div_add_sq)⟩
  have htsum_le : (∑' k : ℕ, b (n + k) ^ 2) ≤
      ((n : ℝ) + 1)⁻¹ * ∑' k : ℕ, 1 / ((n : ℝ) + (k : ℝ) + 1) ^ 2 := by
    refine ((((summable_nat_add_iff n).mpr hb_sq_sum).congr
      (fun k ↦ by rw [Nat.add_comm])).tsum_le_tsum
      (fun k ↦ ?_) (((summable_one_div_add_sq ((n : ℝ) + 1) (by positivity)).congr
        fun _ ↦ by ring).mul_left _)).trans_eq tsum_mul_left
    calc b (n + k) ^ 2
        ≤ (((((n + k : ℕ) : ℝ) + 1) * Real.sqrt (((n + k : ℕ) : ℝ) + 1))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (hb _).1.le (hb _).2 2
      _ = (((n : ℝ) + (k : ℝ) + 1) ^ 2 * ((n : ℝ) + (k : ℝ) + 1))⁻¹ := by
          rw [Nat.cast_add, inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ ((n : ℝ) + 1)⁻¹ * (1 / ((n : ℝ) + (k : ℝ) + 1) ^ 2) := by
          rw [one_div, ← mul_inv, mul_comm ((n : ℝ) + 1)]
          exact inv_anti₀ (by positivity) (by
            nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k,
              sq_nonneg ((n : ℝ) + k + 1)])
  rw [mul_comm (((n : ℝ) + 1)⁻¹)]
  exact (mul_le_mul_of_nonneg_left htsum_le (Nat.cast_nonneg n)).trans_eq (by
    simp only [one_div]; rw [← mul_assoc, mul_comm (n : ℝ), mul_assoc, mul_comm ((n : ℝ) + 1)⁻¹])

/-- **Sharpness of the dominated jump condition**: there exists an $L^2$-bounded martingale $(M_n)$
converging almost surely to $M_\infty$ whose conditional tail quadratic variation
$n \sum_{k=0}^\infty (M_{n+k+1} - M_{n+k})^2$ converges almost surely to $V \equiv 0$, yet
$\sqrt{n}(M_n - M_\infty)$ fails to converge almost surely conditionally to $\mathcal{N}(0, V)$
because $\sup_n \sqrt{n + 1}\,|M_{n+1} - M_n|$ is not integrable. -/
theorem exists_not_martingaleTailCLT_of_unbounded_jumps :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (M : ℕ → (ℕ → ℝ) → ℝ) (Mlim V : (ℕ → ℝ) → ℝ),
      Martingale M ℱ P ∧ (∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (n : ℝ) * ∑' k : ℕ, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω))) ∧
      ¬ AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
        (fun n ω ↦ Real.sqrt n * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) := by
  let q : ℕ → ℝ := fun k ↦ (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2))⁻¹
  let b : ℕ → ℝ := fun k ↦ (Real.sqrt ((k : ℝ) + 1))⁻¹ - (Real.sqrt ((k : ℝ) + 2))⁻¹
  obtain ⟨hq, hb, hsum_q, hsq_dom, hb_sq_zero⟩ := bernoulli_tail_martingale_data
  let pI : ℕ → unitInterval := fun k ↦ ⟨q k, (hq k).1.le, (hq k).2.le⟩
  let a : ℕ → ℝ := fun k ↦ (1 - q k) / q k * b k
  let μ : ℕ → Measure ℝ := fun k ↦ bernoulliMeasure (a k) (-b k) (pI k)
  let ν : ℕ → Measure ℝ := fun i ↦ if i = 0 then Measure.dirac 0 else μ (i - 1)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi ν
  let ℱ := coordFiltration
  let M : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, (1 : ℝ) * ω (k + 1)
  have hmap_k (k : ℕ) : Measure.map (fun ω : ℕ → ℝ ↦ ω (k + 1)) P = μ k := by
    simpa [ν] using (measurePreserving_eval_infinitePi ν (k + 1)).map_eq
  have hvar_sum : Summable (fun k : ℕ ↦ ∫ ω, ((1 : ℝ) * ω (k + 1)) ^ 2 ∂P) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hsq_dom.mul_left 4)
    have hint : ∫ ω, ((1 : ℝ) * ω (k + 1)) ^ 2 ∂P = ∫ x, x ^ 2 ∂(μ k) := by
      simp_rw [one_mul]; rw [← hmap_k k]
      exact (integral_map (μ := P) (φ := fun ω : ℕ → ℝ ↦ ω (k + 1))
        (measurable_pi_apply (k + 1)).aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable).symm
    rw [hint, integral_bernoulliMeasure]; simp only [pI, smul_eq_mul, a, neg_sq]
    have hq0 : q k ≠ 0 := (hq k).1.ne'
    have hs : Real.sqrt ((k : ℝ) + 2) ≤ 2 * Real.sqrt ((k : ℝ) + 1) :=
      (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k] :
        (k : ℝ) + 2 ≤ 4 * ((k : ℝ) + 1))).trans_eq (by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)])
    have hratio : ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) ≤
        4 * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
      nlinarith [Real.sqrt_nonneg ((k : ℝ) + 1), Real.sqrt_nonneg ((k : ℝ) + 2),
        Nat.cast_nonneg (α := ℝ) k]
    calc q k * ((1 - q k) / q k * b k) ^ 2 + (1 - q k) * b k ^ 2
        = (1 - q k) * (b k ^ 2 / q k) := by field_simp [hq0]; ring
      _ ≤ b k ^ 2 * (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2)) := by
          rw [div_eq_mul_inv, inv_inv]
          exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (by positivity))
            (by linarith [(hq k).1])
      _ ≤ ((((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 2 *
            (4 * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (hb k).1.le (hb k).2 2) hratio (by positivity)
            (by positivity)
      _ = 4 * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
            (by norm_num), show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.rpow_neg (by positivity)]
          have hrpos : ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≠ 0 :=
            (Real.rpow_pos_of_pos (by positivity) _).ne'
          field_simp [hrpos]
  obtain ⟨hM_mart, hM_L2⟩ := coord_sum_martingale_l2
    (fun k ↦ by
      simp only [ν, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [integral_bernoulliMeasure]; dsimp only [pI, a]; simp only [smul_eq_mul]
      have hq0 : q k ≠ 0 := (hq k).1.ne'; field_simp [hq0]; ring)
    (fun k ↦ ⟨max |a k| |b k|, by
      rw [ae_iff]; simp only [ν, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact bernoulliMeasure_apply_of_notMem_of_notMem (pI k)
        (measurableSet_le continuous_abs.measurable measurable_const).compl (by simp) (by simp)⟩)
    (fun _ ↦ measurable_const) (fun _ ↦ ⟨1, .of_forall fun _ ↦ by norm_num⟩) hvar_sum
  let Mlim : (ℕ → ℝ) → ℝ := ℱ.limitProcess M P
  have hM_lim := hM_mart.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hM_L2.choose_spec
  have hev_neg_b : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω (k + 1) = -b k := by
    let E : ℕ → Set (ℕ → ℝ) := fun k ↦ {ω | ω (k + 1) ≠ -b k}
    have htsum_ne_top : (∑' k : ℕ, P (E k)) ≠ ⊤ := by
      have hEp (k : ℕ) : P (E k) = ENNReal.ofReal (q k) := by
        have hne : a k ≠ -b k := by
          have : 0 < a k := mul_pos (div_pos (sub_pos.mpr (hq k).2) (hq k).1) (hb k).1
          linarith [(hb k).1]
        rw [show E k = (fun ω : ℕ → ℝ ↦ ω (k + 1)) ⁻¹' ({-b k}ᶜ) from rfl,
          ← Measure.map_apply (measurable_pi_apply (k + 1)) (measurableSet_singleton _).compl,
          hmap_k k, bernoulliMeasure_apply_of_mem_of_notMem (pI k)
            (measurableSet_singleton _).compl hne (by simp)]
        exact (ENNReal.ofReal_eq_coe_nnreal (hq k).1.le).symm
      simp_rw [hEp]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hq k).1.le) hsum_q]
      exact ENNReal.ofReal_ne_top
    rw [ae_iff]; convert measure_limsup_atTop_eq_zero (μ := P) htsum_ne_top using 2; ext ω
    simp [limsup_eq_iInf_iSup_of_nat, eventually_atTop, E]
  have hqv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards [hev_neg_b] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    refine hb_sq_zero.congr' ((eventually_ge_atTop N).mono fun n hn ↦ congrArg ((n : ℝ) * ·) <|
      tsum_congr fun k ↦ by
        rw [show M (n + k + 1) ω - M (n + k) ω = ω (n + k + 1) by simp [M, Finset.sum_range_succ],
          hN (n + k) (hn.trans (Nat.le_add_right n k)), neg_sq])
  refine ⟨P, inferInstance, ℱ, M, Mlim, fun _ ↦ 0, hM_mart, hM_L2, hM_lim, hqv, fun hasc ↦ ?_⟩
  have hX_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.sqrt n * (M n ω - Mlim ω)) atTop (𝓝 1) := by
    filter_upwards [hev_neg_b, hM_lim] with ω hω hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    have htail (n : ℕ) (hn : N ≤ n) : M n ω - Mlim ω = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
      have htel (m : ℕ) : M n ω - M (n + m) ω =
          (Real.sqrt ((n : ℝ) + 1))⁻¹ - (Real.sqrt (((n + m : ℕ) : ℝ) + 1))⁻¹ := by
        induction m with
        | zero => simp
        | succ m ih =>
          have hstep : M (n + m + 1) ω - M (n + m) ω = -b (n + m) := by
            simpa [M, Finset.sum_range_succ] using hN (n + m) (hn.trans (Nat.le_add_right n m))
          rw [show n + (m + 1) = n + m + 1 by omega, show M n ω - M (n + m + 1) ω =
            (M n ω - M (n + m) ω) - (M (n + m + 1) ω - M (n + m) ω) by ring, ih, hstep]
          dsimp only [b]
          have hnm1 : ((n + m : ℕ) : ℝ) + 1 = (n : ℝ) + (m : ℝ) + 1 := by push_cast; ring
          have hnm2 : ((n + m + 1 : ℕ) : ℝ) + 1 = ((n + m : ℕ) : ℝ) + 2 := by push_cast; ring
          rw [hnm2, hnm1]; ring
      have hrhs : Tendsto (fun m : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹ -
          (Real.sqrt (((n + m : ℕ) : ℝ) + 1))⁻¹) atTop (𝓝 ((Real.sqrt ((n : ℝ) + 1))⁻¹ - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp <|
          (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat n)).atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))).congr fun m ↦ by simp [Nat.add_comm]))
      have hlhs : Tendsto (fun m ↦ M n ω - M (n + m) ω) atTop (𝓝 (M n ω - Mlim ω)) :=
        tendsto_const_nhds.sub (((tendsto_add_atTop_iff_nat n).mpr hlim).congr fun m ↦ by
          dsimp only [M]; rw [Nat.add_comm])
      simpa using tendsto_nhds_unique hlhs (hrhs.congr fun m ↦ (htel m).symm)
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have h1 := (Real.continuous_sqrt.tendsto 1).comp tendsto_nat_div_succ
      simpa only [Function.comp_def, Real.sqrt_one] using h1
    refine hsqrt_lim.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    dsimp only; rw [htail n hn, Real.sqrt_div (Nat.cast_nonneg n), div_eq_mul_inv]
  let f : BoundedContinuousFunction ℝ ℝ := tentBCF 1 (1 / 2)
  have hX_meas := aemeasurable_sqrt_mul_sub_limitProcess hM_mart
  have hce2 := ae_tendsto_condExp_sub_of_dominated P (fun _ _ h ↦ ℱ.mono h) ℱ.le
    (fun n ↦ (f.continuous.measurable.comp_aemeasurable (hX_meas n)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _) (integrable_const ‖f‖)
    (hX_lim.mono fun _ hω ↦ (f.continuous.tendsto 1).comp hω)
  have hfalse : ∀ᵐ _ ∂P, False := by
    filter_upwards [hasc.tendsto_ae_condExp_boundedContinuous hX_meas f, hce2] with ω h1 h2
    have h2' : Tendsto (fun n ↦ P[fun ω' ↦ f (Real.sqrt n * (M n ω' - Mlim ω')) | ℱ n] ω)
        atTop (𝓝 (f 1)) := by
      simpa using (h2.add (tendsto_const_nhds (x := f 1))).congr fun n ↦ by
        change P[⇑f ∘ fun ω' ↦ Real.sqrt n * (M n ω' - Mlim ω') | ℱ n] ω -
          P[fun _ ↦ f 1 | ℱ n] ω + f 1 = _
        rw [congrFun (condExp_const (ℱ.le n) (f 1)) ω, sub_add_cancel]; rfl
    have heq : f 0 = f 1 := tendsto_nhds_unique (by simpa [gaussianKernel_toMeasure] using h1) h2'
    norm_num [f, tentBCF] at heq
  exact absurd (ae_iff.mp hfalse) (by simp)

private lemma lacunary_tail_bound {M : ℕ → ℝ} {c : ℕ → ℝ} {ω : ℕ → ℝ}
    (hM_diff : ∀ j, M (j + 1) - M j = c j * ω (j + 1)) (hω : ∀ i, |ω i| = 1)
    {Nseq : ℕ → ℕ} (hN_strict : StrictMono Nseq) (hc_eq : ∀ j, |c j| =
      if (∃ m ≤ j, j = Nseq m) then (Real.sqrt j)⁻¹ else 0)
    (hsqrt_Nseq : ∀ m, Real.sqrt (Nseq m : ℝ) = (8 : ℝ) ^ m)
    {Mlim : ℝ} (hlim : Tendsto M atTop (𝓝 Mlim)) (m : ℕ) :
    |M (Nseq m + 1) - Mlim| ≤ 1 / (7 * (8 : ℝ) ^ m) := by
  have hfin (L : ℕ) : |M (Nseq m + 1) - M (Nseq m + 1 + L)| ≤ 1 / (7 * (8 : ℝ) ^ m) := by
    rw [abs_sub_comm, show M (Nseq m + 1 + L) - M (Nseq m + 1) =
      ∑ j ∈ Finset.range L, c (Nseq m + 1 + j) * ω (Nseq m + 1 + j + 1) by
        induction L with
        | zero => simp
        | succ L ih =>
          rw [show Nseq m + 1 + (L + 1) = Nseq m + 1 + L + 1 by omega, Finset.sum_range_succ,
            ← ih, ← hM_diff]; ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun j ↦
      if (∃ s ≤ Nseq m + 1 + j, Nseq m + 1 + j = Nseq s) then
        (Real.sqrt ((Nseq m + 1 + j : ℕ) : ℝ))⁻¹ else 0) fun j _ ↦ by
      rw [abs_mul, hω _, mul_one, hc_eq]).trans ?_)
    rw [← Finset.sum_filter]
    have hsub : (Finset.range L).filter (fun j ↦ ∃ s ≤ Nseq m + 1 + j, Nseq m + 1 + j = Nseq s) ⊆
        (Finset.range L).image (fun r ↦ Nseq (m + 1 + r) - (Nseq m + 1)) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨s, _, hs⟩ := hj.2
      have hlt : m < s := by
        by_contra hle; push Not at hle; have := hN_strict.monotone hle; omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hmono (r : ℕ) : Nseq (m + 1) + r ≤ Nseq (m + 1 + r) := by
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [show m + 1 + (r + 1) = m + 1 + r + 1 by omega]
          exact (Nat.add_le_add_right ihr 1).trans (Nat.succ_le_of_lt
            (hN_strict (Nat.lt_succ_self (m + 1 + r))))
      have hadd : Nseq m + 1 + r ≤ Nseq (m + 1 + r) :=
        le_trans (Nat.add_le_add_right (Nat.succ_le_of_lt (hN_strict (Nat.lt_succ_self m))) r)
          (hmono r)
      have h_eq : Nseq (m + 1 + r) = Nseq m + 1 + j := by
        rw [show m + 1 + r = m + r + 1 by omega, ← hs]
      exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr
        (lt_of_le_of_lt (Nat.le_sub_of_add_le' hadd) (by omega)),
        Nat.sub_eq_of_eq_add (h_eq.trans (by omega))⟩
    have himg : ∑ j ∈ (Finset.range L).filter
        (fun j ↦ ∃ s ≤ Nseq m + 1 + j, Nseq m + 1 + j = Nseq s),
        (Real.sqrt ((Nseq m + 1 + j : ℕ) : ℝ))⁻¹ ≤
        ∑ r ∈ Finset.range L, (Real.sqrt (Nseq (m + 1 + r) : ℝ))⁻¹ := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_image]
      · refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [Nat.add_sub_cancel' (Nat.succ_le_of_lt (hN_strict (by omega : m < m + 1 + r)))]
      · intro r₁ _ r₂ _ heq
        have h1 := Nat.succ_le_of_lt (hN_strict (by omega : m < m + 1 + r₁))
        have h2 := Nat.succ_le_of_lt (hN_strict (by omega : m < m + 1 + r₂))
        have heq' : Nseq (m + 1 + r₁) = Nseq (m + 1 + r₂) := by dsimp only at heq; omega
        exact Nat.add_left_cancel (hN_strict.injective heq')
    refine himg.trans ((Finset.sum_le_sum (g := fun r ↦ ((8 : ℝ) ^ (m + 1))⁻¹ * (1 / 8 : ℝ) ^ r)
      fun r _ ↦ le_of_eq <| by
        rw [hsqrt_Nseq (m + 1 + r), pow_add 8 (m + 1) r, mul_inv, one_div, inv_pow]).trans ?_)
    rw [← Finset.mul_sum]
    have hgeom : ∑ r ∈ Finset.range L, (1 / 8 : ℝ) ^ r ≤ 8 / 7 :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
        fun _ _ ↦ by positivity).trans_eq <| by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc ((8 : ℝ) ^ (m + 1))⁻¹ * ∑ r ∈ Finset.range L, (1 / 8 : ℝ) ^ r
        ≤ ((8 : ℝ) ^ (m + 1))⁻¹ * (8 / 7) := by gcongr
      _ = 1 / (7 * (8 : ℝ) ^ m) := by rw [pow_succ]; ring
  exact le_of_tendsto' ((tendsto_const_nhds.sub (by
    simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat (Nseq m + 1)).mpr hlim)).abs) hfin

/-- **Sharpness of tail quadratic variation convergence**: there exists a uniformly bounded
martingale $(M_n)$ converging almost surely to $M_\infty$ with uniformly bounded scaled jumps
$\sup_n \sqrt{n + 1}\,|M_{n+1} - M_n| \le 2$ almost surely such that $\sqrt{n}(M_n - M_\infty)$
fails to converge almost surely conditionally to any limit kernel $\kappa$ because its conditional
tail quadratic variation oscillates rather than converging. -/
theorem exists_not_martingaleTailCLT_of_non_convergent_qv :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (M : ℕ → (ℕ → ℝ) → ℝ) (Mlim : (ℕ → ℝ) → ℝ),
      Martingale M ℱ P ∧ (∃ C : ℝ, ∀ n, ∀ᵐ ω ∂P, |M n ω| ≤ C) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω))) ∧
      (∫⁻ ω, (⨆ n : ℕ,
        ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤) ∧
      ∀ κ : (ℕ → ℝ) → ProbabilityMeasure ℝ,
        ¬ AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
          (fun n ω ↦ Real.sqrt n * (M n ω - Mlim ω)) κ := by
  let ν : ℕ → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi ν
  let ℱ := coordFiltration
  let Nseq : ℕ → ℕ := fun m ↦ 64 ^ m
  have hN_strict : StrictMono Nseq := fun _ _ hij ↦ Nat.pow_lt_pow_right (by norm_num) hij
  let isLac : ℕ → Prop := fun k ↦ ∃ m ≤ k, k = Nseq m
  classical
  let c : ℕ → (ℕ → ℝ) → ℝ := fun k _ ↦ if isLac k then (Real.sqrt k)⁻¹ else 0
  let M : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, c k ω * ω (k + 1)
  have hrad := rademacher_ae_abs_eq_one fun i ↦ (measurePreserving_eval_infinitePi ν i).map_eq
  have hsqrt_Nseq (m : ℕ) : Real.sqrt (Nseq m : ℝ) = (8 : ℝ) ^ m := by
    dsimp only [Nseq]; push_cast
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hisLac_N (m : ℕ) : isLac (Nseq m) :=
    ⟨m, Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 64)), rfl⟩
  have hinv_sqrt_sum : Summable (fun m : ℕ ↦ (Real.sqrt (Nseq m : ℝ))⁻¹) := by
    simpa [hsqrt_Nseq, one_div, inv_pow] using
      summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
  have hinv_sq_sum : Summable (fun m : ℕ ↦ (Nseq m : ℝ)⁻¹) := by
    simpa [Nseq, one_div, inv_pow] using
      summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num)
  have hvar_sum : Summable (fun k : ℕ ↦ ∫ ω, (c k ω * ω (k + 1)) ^ 2 ∂P) := by
    let g : ℕ → ℝ := fun k ↦ if isLac k then (k : ℝ)⁻¹ else 0
    have hg_sum : Summable g := summable_of_sum_range_le
      (fun k ↦ by dsimp only [g]; split_ifs <;> positivity) fun n ↦ by
        rw [show ∑ k ∈ Finset.range n, g k = ∑ k ∈ (Finset.range n).filter isLac, (k : ℝ)⁻¹ by
          simp [g, Finset.sum_filter]]
        exact sum_filter_lac_le hN_strict (fun _ ↦ by positivity) hinv_sq_sum n _ fun _ ↦ rfl
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const (g k))
        ((hrad (k + 1)).mono fun ω hω ↦ by
          dsimp only [c, g]; split_ifs
          · rw [mul_pow, ← sq_abs (ω (k + 1)), hω, one_pow, mul_one, inv_pow,
              Real.sq_sqrt (Nat.cast_nonneg k)]
          · simp)).trans_eq (by simp)) hg_sum
  obtain ⟨hM_mart, hM_L2⟩ := coord_sum_martingale_l2
    (fun _ ↦ by simp [ν, TauCeti.Probability.integral_rademacherMeasure])
    (fun k ↦ ⟨1, by rw [ae_iff]; simp [ν, TauCeti.Probability.rademacherMeasure_eq]⟩)
    (fun _ ↦ measurable_const) (fun k ↦ ⟨|c k (fun _ ↦ 0)|, .of_forall fun _ ↦ le_rfl⟩) hvar_sum
  let C_bd : ℝ := ∑' m : ℕ, (Real.sqrt (Nseq m : ℝ))⁻¹
  have hM_bdd (n : ℕ) : ∀ᵐ ω ∂P, |M n ω| ≤ C_bd := by
    filter_upwards [ae_all_iff.mpr hrad] with ω hω
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun k ↦
        if isLac k then (Real.sqrt (k : ℝ))⁻¹ else 0) fun k _ ↦ by
      rw [abs_mul, hω (k + 1), mul_one]; dsimp only [c]; split_ifs
      · exact (abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).le
      · simp).trans ?_)
    rw [← Finset.sum_filter]
    exact sum_filter_lac_le hN_strict (fun _ ↦ by positivity) hinv_sqrt_sum n _ fun _ ↦ rfl
  let Mlim : (ℕ → ℝ) → ℝ := ℱ.limitProcess M P
  have hM_lim := hM_mart.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hM_L2.choose_spec
  have hdom : ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤ :=
    lintegral_iSup_sub_lt_top_of_ae_le 2 ((ae_all_iff.mpr hrad).mono fun ω hω n ↦ by
      rw [show M (n + 1) ω - M n ω = c n ω * ω (n + 1) by simp [M, Finset.sum_range_succ],
        abs_mul, hω (n + 1), mul_one]
      dsimp only [c]; split_ifs with hn
      · obtain ⟨m, _, rfl⟩ := hn
        have hpos : (1 : ℝ) ≤ (Nseq m : ℝ) := by
          exact_mod_cast (Nat.one_le_pow m 64 (by norm_num) : 1 ≤ Nseq m)
        rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← div_eq_mul_inv,
          ← Real.sqrt_div (by positivity)]
        have hdiv : ((Nseq m : ℝ) + 1) / (Nseq m : ℝ) ≤ 4 :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (Nseq m : ℝ))).mpr (by linarith)
        exact (Real.sqrt_le_sqrt hdiv).trans_eq <| by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      · simp)
  refine ⟨P, inferInstance, ℱ, M, Mlim, hM_mart, ⟨C_bd, hM_bdd⟩, hM_lim, hdom, fun κ ↦ ?_⟩
  have htail_bd (m : ℕ) : ∀ᵐ ω ∂P, |M (Nseq m + 1) ω - Mlim ω| ≤ 1 / (7 * (8 : ℝ) ^ m) := by
    filter_upwards [ae_all_iff.mpr hrad, hM_lim] with ω hω hlim
    exact lacunary_tail_bound (c := fun j ↦ c j (fun _ ↦ 0))
      (fun j ↦ by simp [Finset.sum_range_succ]) hω hN_strict
      (fun j ↦ by
        dsimp only [c]; split_ifs
        · exact abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        · simp)
      hsqrt_Nseq hlim m
  let f : BoundedContinuousFunction ℝ ℝ := tentBCF 0 (3 / 4)
  have hX_meas := aemeasurable_sqrt_mul_sub_limitProcess hM_mart
  have hf_int (n : ℕ) : Integrable (fun ω ↦ f (Real.sqrt n * (M n ω - Mlim ω))) P :=
    Integrable.mono' (integrable_const ‖f‖)
      ((f.continuous.measurable.comp_aemeasurable (hX_meas n)).aestronglyMeasurable)
      (.of_forall fun ω ↦ f.norm_coe_le_norm _)
  have hsub1 : ∀ᵐ ω ∂P, ∀ m : ℕ, 1 / 4 ≤ P[fun ω' ↦ f (Real.sqrt (Nseq m + 1 : ℕ) *
      (M (Nseq m + 1) ω' - Mlim ω')) | ℱ (Nseq m + 1)] ω := by
    rw [ae_all_iff]; intro m
    refine (condExp_mono (μ := P) (m := ℱ (Nseq m + 1)) (integrable_const (1 / 4 : ℝ))
      (hf_int (Nseq m + 1)) ?_).mono fun ω hω ↦
        (congrFun (condExp_const (μ := P) (ℱ.le (Nseq m + 1)) (1 / 4 : ℝ)) ω) ▸ hω
    filter_upwards [htail_bd m] with ω hbd
    have hs_le : Real.sqrt ((Nseq m + 1 : ℕ) : ℝ) ≤ 2 * (8 : ℝ) ^ m := by
      rw [← hsqrt_Nseq m, show (2 : ℝ) = Real.sqrt (2 ^ 2) by
        rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
      have : 1 ≤ (Nseq m : ℝ) := by exact_mod_cast (Nat.one_le_pow m 64 (by norm_num) : 1 ≤ Nseq m)
      exact Real.sqrt_le_sqrt (by push_cast; linarith)
    have hX_bd : |Real.sqrt ((Nseq m + 1 : ℕ) : ℝ) * (M (Nseq m + 1) ω - Mlim ω)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h8 : (8 : ℝ) ^ m ≠ 0 := by positivity
      calc Real.sqrt ((Nseq m + 1 : ℕ) : ℝ) * |M (Nseq m + 1) ω - Mlim ω|
          ≤ (2 * (8 : ℝ) ^ m) * (1 / (7 * (8 : ℝ) ^ m)) :=
            mul_le_mul hs_le hbd (abs_nonneg _) (by positivity)
        _ = 2 / 7 := by field_simp [h8]
        _ ≤ 1 / 2 := by norm_num
    dsimp only [f, tentBCF]; simp only [BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk, sub_zero, le_max_iff]; right; linarith
  have hsub2 : ∀ᵐ ω ∂P, ∀ m : ℕ, P[fun ω' ↦ f (Real.sqrt (Nseq m) *
      (M (Nseq m) ω' - Mlim ω')) | ℱ (Nseq m)] ω ≤ 0 := by
    rw [ae_all_iff]; intro m
    refine ((condExp_congr_ae ?_).trans (EventuallyEq.of_eq condExp_zero)).mono fun _ h ↦ h.le
    filter_upwards [hrad (Nseq m + 1), htail_bd m] with ω hω hbd
    have hΔN : c (Nseq m) ω * ω (Nseq m + 1) = ω (Nseq m + 1) / (8 : ℝ) ^ m := by
      simp [c, hisLac_N m, hsqrt_Nseq m, div_eq_mul_inv, mul_comm]
    have hstep : M (Nseq m) ω - Mlim ω =
        -(ω (Nseq m + 1) / (8 : ℝ) ^ m) + (M (Nseq m + 1) ω - Mlim ω) := by
      rw [← hΔN]; simp [M, Finset.sum_range_succ]; ring
    have hX_ge : 3 / 4 ≤ |Real.sqrt (Nseq m : ℝ) * (M (Nseq m) ω - Mlim ω)| := by
      have h8 : (8 : ℝ) ^ m ≠ 0 := by positivity
      rw [hsqrt_Nseq m, hstep, mul_add, mul_neg,
        show (8 : ℝ) ^ m * (ω (Nseq m + 1) / (8 : ℝ) ^ m) = ω (Nseq m + 1) by field_simp [h8]]
      have h1 : |(8 : ℝ) ^ m * (M (Nseq m + 1) ω - Mlim ω)| ≤ 1 / 7 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by field_simp [h8])
      have hneg := abs_sub_abs_le_abs_sub (ω (Nseq m + 1))
        ((8 : ℝ) ^ m * (M (Nseq m + 1) ω - Mlim ω))
      rw [show ω (Nseq m + 1) - (8 : ℝ) ^ m * (M (Nseq m + 1) ω - Mlim ω) =
        -(-ω (Nseq m + 1) + (8 : ℝ) ^ m * (M (Nseq m + 1) ω - Mlim ω)) by ring, abs_neg] at hneg
      linarith [hneg, h1, hω]
    dsimp only [f, tentBCF]; simp only [BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk, Pi.zero_apply, sub_zero, max_eq_left_iff]; linarith
  exact not_almostSureCondConverges_of_subseq_gap hX_meas f (by norm_num : (0 : ℝ) < 1 / 4)
    (StrictMono.tendsto_atTop fun _ _ hij ↦ Nat.add_lt_add_right (hN_strict hij) 1)
    hN_strict.tendsto_atTop hsub1 hsub2

end Witnesses

end ProbabilityTheory
