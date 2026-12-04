module

public import PaperLib.Probability.ParabolicSPDE.ShigaConvergence

/-!
# Pre-Limit Asymptotic Martingale and Cross-Variation Identities

This module bridges the exact discrete identities of `ShigaMartingale` and the `L¹` Riemann-sum
convergence of `ShigaConvergence` to the canonical continuous-time processes `shigaCanMart`,
`shigaWalkBeta`, `shigaWalkW`, `shigaCanModeB`, and `shigaCanModeH`:

1. `tendsto_integral_mul_shigaCanMart_sub`: asymptotic martingale property.
2. `tendsto_integral_mul_shigaCanMart_mul_walkBeta_sub` and
   `tendsto_integral_mul_shigaCanMart_mul_walkW_sub`: asymptotic cross-variations.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

section CrossHelpers

lemma shiga_integrable_mul_of_bdd {f g : ShigaCoin → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C)
    (hg : Integrable g shigaCoinMeasure) :
    Integrable (fun ω ↦ f ω * g ω) shigaCoinMeasure := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ ↦ false))
  refine (hg.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul (hC ω) le_rfl (abs_nonneg _) hC0

lemma shiga_integrable_of_bdd_meas {f : ShigaCoin → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f shigaCoinMeasure :=
  (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hC ω)

lemma shiga_integrable_sq_of_bdd {f : ShigaCoin → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable (fun ω ↦ (f ω) ^ 2) shigaCoinMeasure := by
  refine shiga_integrable_of_bdd_meas (hf.pow_const 2) (C := C ^ 2) fun ω ↦ ?_
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2

lemma shiga_integrable_add {f g : ShigaCoin → ℝ}
    (hf : Integrable f shigaCoinMeasure) (hg : Integrable g shigaCoinMeasure) :
    Integrable (fun ω ↦ f ω + g ω) shigaCoinMeasure := hf.add hg

lemma shiga_integrable_sub {f g : ShigaCoin → ℝ}
    (hf : Integrable f shigaCoinMeasure) (hg : Integrable g shigaCoinMeasure) :
    Integrable (fun ω ↦ f ω - g ω) shigaCoinMeasure := hf.sub hg

lemma shiga_integrable_prod_of_bdd {f g : ShigaCoin → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ}
    (hCf : ∀ ω, |f ω| ≤ Cf) (hCg : ∀ ω, |g ω| ≤ Cg) :
    Integrable (fun ω ↦ f ω * g ω) shigaCoinMeasure := by
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf (fun _ ↦ false))
  refine shiga_integrable_of_bdd_meas (hf.mul hg) (C := Cf * Cg) fun ω ↦ ?_
  rw [abs_mul]
  exact mul_le_mul (hCf ω) (hCg ω) (abs_nonneg _) hCf0

lemma shiga_abs_integral_mul_le {f g : ShigaCoin → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C)
    (hg : Integrable g shigaCoinMeasure) :
    |∫ ω, f ω * g ω ∂shigaCoinMeasure| ≤ C * ∫ ω, |g ω| ∂shigaCoinMeasure := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ ↦ false))
  calc |∫ ω, f ω * g ω ∂shigaCoinMeasure|
      ≤ ∫ ω, |f ω * g ω| ∂shigaCoinMeasure := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ f ω * g ω)
    _ ≤ ∫ ω, C * |g ω| ∂shigaCoinMeasure := by
        refine integral_mono (shiga_integrable_mul_of_bdd hf hC hg).abs
          (hg.abs.const_mul C) fun ω ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hC ω) le_rfl (abs_nonneg _) hC0
    _ = C * ∫ ω, |g ω| ∂shigaCoinMeasure := integral_const_mul _ _

lemma shiga_abs_integral_mul_sub_le {f g h : ShigaCoin → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C)
    (hg : Integrable g shigaCoinMeasure) (hh : Integrable h shigaCoinMeasure) :
    |(∫ ω, f ω * g ω ∂shigaCoinMeasure) - ∫ ω, f ω * h ω ∂shigaCoinMeasure| ≤
      C * ∫ ω, |g ω - h ω| ∂shigaCoinMeasure := by
  have hfg := shiga_integrable_mul_of_bdd hf hC hg
  have hfh := shiga_integrable_mul_of_bdd hf hC hh
  rw [← integral_sub hfg hfh]
  have hrew : (fun ω ↦ f ω * g ω - f ω * h ω) = fun ω ↦ f ω * (g ω - h ω) := by
    ext ω; ring
  rw [hrew]
  exact shiga_abs_integral_mul_le hf hC (shiga_integrable_sub hg hh)

lemma shiga_tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
      have h1 : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a s)
      have h2 : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert ha, add_zero] using h1.add h2

private lemma integral_abs_le_sqrt_sq {g : ShigaCoin → ℝ}
    (hg1 : Integrable (fun ω ↦ |g ω|) shigaCoinMeasure)
    (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) shigaCoinMeasure) :
    ∫ ω, |g ω| ∂shigaCoinMeasure ≤ √(∫ ω, (g ω) ^ 2 ∂shigaCoinMeasure) := by
  set m : ℝ := ∫ ω, |g ω| ∂shigaCoinMeasure
  have hnn : 0 ≤ ∫ ω, (|g ω| - m) ^ 2 ∂shigaCoinMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h12 : Integrable (fun ω ↦ (g ω) ^ 2 - 2 * m * |g ω|) shigaCoinMeasure :=
    hg2.sub (hg1.const_mul (2 * m))
  have hexp : (fun ω ↦ (|g ω| - m) ^ 2) =
      fun ω ↦ ((g ω) ^ 2 - 2 * m * |g ω|) + m ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  rw [hexp, integral_add h12 (integrable_const (m ^ 2)),
    integral_sub hg2 (hg1.const_mul (2 * m)), integral_const_mul, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnn
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma integral_abs_mul_le_sqrt_mul_sqrt {g h : ShigaCoin → ℝ}
    (hgh : Integrable (fun ω ↦ |g ω * h ω|) shigaCoinMeasure)
    (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) shigaCoinMeasure)
    (hh2 : Integrable (fun ω ↦ (h ω) ^ 2) shigaCoinMeasure) :
    ∫ ω, |g ω * h ω| ∂shigaCoinMeasure ≤
      √(∫ ω, (g ω) ^ 2 ∂shigaCoinMeasure) *
        √(∫ ω, (h ω) ^ 2 ∂shigaCoinMeasure) := by
  set A : ℝ := ∫ ω, (g ω) ^ 2 ∂shigaCoinMeasure
  set B : ℝ := ∫ ω, (h ω) ^ 2 ∂shigaCoinMeasure
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hamgm : ∀ c : ℝ, 0 < c →
      ∫ ω, |g ω * h ω| ∂shigaCoinMeasure ≤ (c / 2) * A + (2 * c)⁻¹ * B := by
    intro c hc
    have hpt : ∀ ω, |g ω * h ω| ≤ (c / 2) * (g ω) ^ 2 + (2 * c)⁻¹ * (h ω) ^ 2 := by
      intro ω
      rw [abs_mul]
      have hsq : 0 ≤ (c * |g ω| - |h ω|) ^ 2 := sq_nonneg _
      have h2c : (0 : ℝ) < 2 * c := by positivity
      have hdiv : 0 ≤ (c * |g ω| - |h ω|) ^ 2 / (2 * c) := div_nonneg hsq h2c.le
      have hrew : (c * |g ω| - |h ω|) ^ 2 / (2 * c) =
          (c / 2) * (g ω) ^ 2 + (2 * c)⁻¹ * (h ω) ^ 2 - |g ω| * |h ω| := by
        have hga : |g ω| ^ 2 = (g ω) ^ 2 := sq_abs _
        have hha : |h ω| ^ 2 = (h ω) ^ 2 := sq_abs _
        field_simp [hc.ne']
        nlinarith [hga, hha]
      linarith
    calc ∫ ω, |g ω * h ω| ∂shigaCoinMeasure
        ≤ ∫ ω, ((c / 2) * (g ω) ^ 2 + (2 * c)⁻¹ * (h ω) ^ 2) ∂shigaCoinMeasure :=
          integral_mono hgh ((hg2.const_mul _).add (hh2.const_mul _)) hpt
      _ = (c / 2) * A + (2 * c)⁻¹ * B := by
          rw [integral_add (hg2.const_mul _) (hh2.const_mul _),
            integral_const_mul, integral_const_mul]
  by_cases hA : A = 0
  · rw [hA, sqrt_zero, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set c : ℝ := (B + 1) / (2 * ε)
    have hc : 0 < c := by positivity
    have h1 := hamgm c hc
    rw [hA, mul_zero, zero_add] at h1
    have h2 : (2 * c)⁻¹ * B = ε * (B / (B + 1)) := by
      have hB1 : B + 1 ≠ 0 := by linarith
      dsimp only [c]; field_simp [hε.ne', hB1]
    have h3 : B / (B + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  · by_cases hB : B = 0
    · rw [hB, sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      set c : ℝ := 2 * ε / (A + 1)
      have hc : 0 < c := by positivity
      have h1 := hamgm c hc
      rw [hB, mul_zero, add_zero] at h1
      have h2 : (c / 2) * A = ε * (A / (A + 1)) := by
        have hA1 : A + 1 ≠ 0 := by linarith
        dsimp only [c]; field_simp [hA1]
      have h3 : A / (A + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      nlinarith
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
      set c : ℝ := √B / √A
      have hc : 0 < c := div_pos (sqrt_pos.2 hBpos) (sqrt_pos.2 hApos)
      have h1 := hamgm c hc
      have hval : (c / 2) * A + (2 * c)⁻¹ * B = √A * √B := by
        have hsA : √A ≠ 0 := (sqrt_pos.2 hApos).ne'
        have hsB : √B ≠ 0 := (sqrt_pos.2 hBpos).ne'
        dsimp only [c]
        field_simp [hsA, hsB]
        nlinarith [Real.mul_self_sqrt hApos.le, Real.mul_self_sqrt hBpos.le]
      linarith

lemma measurable_shigaCanMart {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n : ℕ) (φ : ℝ → ℝ) (t : ℝ≥0) :
    Measurable (shigaCanMart γ u₀ b h M_h n φ t) ∧
      ∃ C : ℝ, ∀ ω, |shigaCanMart γ u₀ b h M_h n φ t ω| ≤ C := by
  set T : ℕ := ⌈(t : ℝ)⌉₊
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  obtain ⟨G, hG⟩ := shigaCanMart_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
    n T φ htT
  have heq : shigaCanMart γ u₀ b h M_h n φ t =
      G ∘ shigaCoinPrefix (n + 1) ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) :=
    funext hG
  rw [heq]
  refine ⟨(measurable_of_finite G).comp (measurable_shigaCoinPrefix _ _), ?_⟩
  obtain ⟨C, hC⟩ := Finite.exists_le (fun v ↦ |G v|)
  exact ⟨C, fun ω ↦ hC _⟩

lemma floor_succ_le_mul_stepsPerUnit
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ)
    {t : ℝ≥0} {T : ℕ} (htT : (t : ℝ) ≤ (T : ℝ)) (n : ℕ) :
    ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1 ≤
      (T + 1) * shigaStepsPerUnit b M_h n := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  have h1 : ⌊(N : ℝ) * (t : ℝ)⌋₊ ≤ T * N := by
    refine Nat.floor_le_of_le ?_
    rw [Nat.cast_mul, mul_comm (T : ℝ)]
    exact mul_le_mul_of_nonneg_left htT (Nat.cast_nonneg N)
  have hN : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  calc ⌊(N : ℝ) * (t : ℝ)⌋₊ + 1 ≤ T * N + N := Nat.add_le_add h1 hN
    _ = (T + 1) * N := by ring

lemma integrable_setIntegral_canMode_prefix
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {s t : ℝ≥0} (T : ℕ) (htT : (t : ℝ) ≤ (T : ℝ)) (n : ℕ)
    {G : ℝ≥0 → ShigaCoin → ℝ}
    (hG : ∀ (u : ℝ≥0), (u : ℝ) ≤ (T : ℝ) + 1 → ∀ ω₁ ω₂,
      (∀ x, shigaCanU γ u₀ b h M_h n u ω₁ x = shigaCanU γ u₀ b h M_h n u ω₂ x) →
      G u ω₁ = G u ω₂) :
    Integrable (fun ω ↦ ∫ u in Set.Ioc s t, G u ω ∂nnvolume) shigaCoinMeasure := by
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, _, _⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  rw [show (fun ω ↦ ∫ u in Set.Ioc s t, G u ω ∂nnvolume) =
      fun ω ↦ ∫ u in Set.Ioc s t, G u (ω_rep (shigaCoinPrefix (n + 1) r ω)) ∂nnvolume from
    funext fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
      hG u (by have := (NNReal.coe_le_coe.2 hu.2).trans htT; linarith) ω _ (hC_rep u
        (by have := (NNReal.coe_le_coe.2 hu.2).trans htT; linarith) ω)]
  exact integrable_comp_shigaCoinPrefix (n + 1) r
    (fun v ↦ ∫ u in Set.Ioc s t, G u (ω_rep v) ∂nnvolume)

private lemma tendsto_integral_abs_shigaCanMart_sub_shigaDiscMart
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (t : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, |shigaCanMart γ u₀ b h M_h n φ t ω -
        shigaDiscMart γ u₀ b h M_h n φ
          (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω|
        ∂shigaCoinMeasure) atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  have hl2 := tendsto_integral_sq_shigaCanMart_sub_shigaDiscMart hγ₁ hγ₂ hu₀_cont hu₀_nn
    hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp t
  have hsqrt : Tendsto (fun n ↦ √(∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω -
      shigaDiscMart γ u₀ b h M_h n φ
        (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω) ^ 2 ∂shigaCoinMeasure))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hl2
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hsqrt
  set m : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1
  obtain ⟨hmC, CC, hCC⟩ :=
    measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
    n φ t
  have hmD := (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ m).measurable
  obtain ⟨CD, hCD⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ m
  have hdiff_bdd : ∀ ω, |shigaCanMart γ u₀ b h M_h n φ t ω -
      shigaDiscMart γ u₀ b h M_h n φ m ω| ≤ CC + CD := fun ω ↦
    (abs_sub _ _).trans (add_le_add (hCC ω) (hCD ω))
  have hdiff_int1 : Integrable (fun ω ↦ |shigaCanMart γ u₀ b h M_h n φ t ω -
      shigaDiscMart γ u₀ b h M_h n φ m ω|) shigaCoinMeasure :=
    (shiga_integrable_of_bdd_meas (hmC.sub hmD) hdiff_bdd).abs
  have hdiff_int2 : Integrable (fun ω ↦ (shigaCanMart γ u₀ b h M_h n φ t ω -
      shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2) shigaCoinMeasure :=
    shiga_integrable_sq_of_bdd (hmC.sub hmD) hdiff_bdd
  exact integral_abs_le_sqrt_sq hdiff_int1 hdiff_int2

lemma tendsto_integral_abs_shigaCanMart_sq_sub_shigaDiscMart_sq
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (t : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, |(shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ
          (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω) ^ 2|
        ∂shigaCoinMeasure) atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set T : ℕ := ⌈(t : ℝ)⌉₊
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  obtain ⟨CM, _, hCM⟩ := shigaCanMart_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ hsupp T (p := 1) le_rfl
  obtain ⟨CDM, _, hCDM⟩ := shigaDiscMart_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn
    hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp (T + 1) (p := 1) le_rfl
  have hl2 := tendsto_integral_sq_shigaCanMart_sub_shigaDiscMart hγ₁ hγ₂ hu₀_cont hu₀_nn
    hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp t
  have hlim : Tendsto (fun n ↦ √(∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω -
      shigaDiscMart γ u₀ b h M_h n φ
        (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω) ^ 2 ∂shigaCoinMeasure) *
      √(2 * CM + 2 * CDM)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp hl2).mul_const (√(2 * CM + 2 * CDM))
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hlim
  set m : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1
  obtain ⟨hmC, CC, hCC⟩ :=
    measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
    n φ t
  have hmD := (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ m).measurable
  obtain ⟨CD, hCD⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ m
  have hfac : ∀ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
      (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2 =
      (shigaCanMart γ u₀ b h M_h n φ t ω - shigaDiscMart γ u₀ b h M_h n φ m ω) *
      (shigaCanMart γ u₀ b h M_h n φ t ω + shigaDiscMart γ u₀ b h M_h n φ m ω) :=
    fun ω ↦ by ring
  simp_rw [hfac]
  have h1_bdd : ∀ ω, |shigaCanMart γ u₀ b h M_h n φ t ω -
      shigaDiscMart γ u₀ b h M_h n φ m ω| ≤ CC + CD := fun ω ↦
    (abs_sub _ _).trans (add_le_add (hCC ω) (hCD ω))
  have h2_bdd : ∀ ω, |shigaCanMart γ u₀ b h M_h n φ t ω +
      shigaDiscMart γ u₀ b h M_h n φ m ω| ≤ CC + CD := fun ω ↦
    (abs_add_le _ _).trans (add_le_add (hCC ω) (hCD ω))
  have hprod_int : Integrable (fun ω ↦ |(shigaCanMart γ u₀ b h M_h n φ t ω -
      shigaDiscMart γ u₀ b h M_h n φ m ω) *
      (shigaCanMart γ u₀ b h M_h n φ t ω + shigaDiscMart γ u₀ b h M_h n φ m ω)|)
      shigaCoinMeasure :=
    (shiga_integrable_prod_of_bdd (hmC.sub hmD) (hmC.add hmD) h1_bdd h2_bdd).abs
  have hsq1_int := shiga_integrable_sq_of_bdd (hmC.sub hmD) h1_bdd
  have hsq2_int := shiga_integrable_sq_of_bdd (hmC.add hmD) h2_bdd
  have hCsq_int := shiga_integrable_sq_of_bdd hmC hCC
  have hDsq_int := shiga_integrable_sq_of_bdd hmD hCD
  have hm_le := floor_succ_le_mul_stepsPerUnit b M_h htT n
  have hsum_le : ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω +
      shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2 ∂shigaCoinMeasure ≤ 2 * CM + 2 * CDM := by
    calc ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω +
            shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2 ∂shigaCoinMeasure
        ≤ ∫ ω, (2 * (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 +
            2 * (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2) ∂shigaCoinMeasure :=
          integral_mono hsq2_int ((hCsq_int.const_mul 2).add (hDsq_int.const_mul 2)) fun ω ↦ by
            nlinarith [sq_nonneg (shigaCanMart γ u₀ b h M_h n φ t ω -
              shigaDiscMart γ u₀ b h M_h n φ m ω)]
      _ = 2 * ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 ∂shigaCoinMeasure +
          2 * ∫ ω, (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2 ∂shigaCoinMeasure := by
          rw [integral_add (hCsq_int.const_mul 2) (hDsq_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * CM + 2 * CDM := add_le_add
          (mul_le_mul_of_nonneg_left (by simpa using hCM n t htT) zero_le_two)
          (mul_le_mul_of_nonneg_left (by simpa using hCDM n m hm_le) zero_le_two)
  exact (integral_abs_mul_le_sqrt_mul_sqrt hprod_int hsq1_int hsq2_int).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (Real.sqrt_nonneg _))

end CrossHelpers

section MartingaleAndCrossVariation

/-- Pre-limit asymptotic martingale property for `shigaCanMart` against uniformly bounded past
test functionals `F n` factoring through `shigaPastSet (⌊N_n * s⌋ + 1)`. -/
theorem tendsto_integral_mul_shigaCanMart_sub
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t)
    {F : ℕ → ShigaCoin → ℝ} {CF : ℝ}
    (hF : ∀ n, FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) (F n))
    (hCF : ∀ n ω, |F n ω| ≤ CF) :
    Tendsto (fun n ↦ ∫ ω, F n ω *
        (shigaCanMart γ u₀ b h M_h n φ t ω - shigaCanMart γ u₀ b h M_h n φ s ω)
        ∂shigaCoinMeasure) atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0 (fun _ ↦ false))
  have ht_lim := tendsto_integral_abs_shigaCanMart_sub_shigaDiscMart hγ₁ hγ₂ hu₀_cont
    hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp t
  have hs_lim := tendsto_integral_abs_shigaCanMart_sub_shigaDiscMart hγ₁ hγ₂ hu₀_cont
    hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp s
  have hsum_lim : Tendsto (fun n ↦ CF * (∫ ω, |shigaCanMart γ u₀ b h M_h n φ t ω -
      shigaDiscMart γ u₀ b h M_h n φ
        (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω| ∂shigaCoinMeasure +
      ∫ ω, |shigaCanMart γ u₀ b h M_h n φ s ω -
        shigaDiscMart γ u₀ b h M_h n φ
          (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1) ω| ∂shigaCoinMeasure))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (ht_lim.add hs_lim).const_mul CF
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_lim
  rw [Real.norm_eq_abs]
  set ms : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1
  set mt : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1
  have hms_le : ms ≤ mt := Nat.add_le_add_right (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) (Nat.cast_nonneg _))) 1
  obtain ⟨hmCt, CCt, hCCt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas
    hh_bdd n φ t
  obtain ⟨hmCs, CCs, hCCs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas
    hh_bdd n φ s
  have hmDt := (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ mt).measurable
  have hmDs := (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ ms).measurable
  obtain ⟨CDt, hCDt⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ mt
  obtain ⟨CDs, hCDs⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ ms
  have hCt_int := shiga_integrable_of_bdd_meas hmCt hCCt
  have hCs_int := shiga_integrable_of_bdd_meas hmCs hCCs
  have hDt_int := shiga_integrable_of_bdd_meas hmDt hCDt
  have hDs_int := shiga_integrable_of_bdd_meas hmDs hCDs
  have hdt_int := shiga_integrable_sub hCt_int hDt_int
  have hds_int := shiga_integrable_sub hCs_int hDs_int
  have h0 := integral_mul_shigaDiscMart_sub γ u₀ b h M_h n φ hms_le (hF n) (hCF n)
  have hsub := shiga_abs_integral_mul_sub_le (hF n).measurable (hCF n)
    (shiga_integrable_sub hCt_int hCs_int) (shiga_integrable_sub hDt_int hDs_int)
  rw [h0, sub_zero] at hsub
  refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hCF0)
  rw [← integral_add hdt_int.abs hds_int.abs]
  refine integral_mono
    (shiga_integrable_sub (shiga_integrable_sub hCt_int hCs_int)
      (shiga_integrable_sub hDt_int hDs_int)).abs
    (hdt_int.abs.add hds_int.abs) fun ω ↦ ?_
  have hrew : shigaCanMart γ u₀ b h M_h n φ t ω - shigaCanMart γ u₀ b h M_h n φ s ω -
      (shigaDiscMart γ u₀ b h M_h n φ mt ω - shigaDiscMart γ u₀ b h M_h n φ ms ω) =
      (shigaCanMart γ u₀ b h M_h n φ t ω - shigaDiscMart γ u₀ b h M_h n φ mt ω) -
      (shigaCanMart γ u₀ b h M_h n φ s ω - shigaDiscMart γ u₀ b h M_h n φ ms ω) := by ring
  rw [hrew]; exact abs_sub _ _

private lemma tendsto_integral_abs_mart_mul_walk_sub
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {W : ℕ → ℝ≥0 → ShigaCoin → ℝ} (hW_meas : ∀ n u, Measurable (W n u))
    (hW_bdd : ∀ n u, ∃ CW : ℝ, ∀ ω, |W n u ω| ≤ CW)
    (hW_shift : ∀ n (u : ℝ≥0) ω,
      |W n (shigaGridTime b M_h n (⌊(shigaStepsPerUnit b M_h n : ℝ) * (u : ℝ)⌋₊ + 1)) ω -
        W n u ω| ≤ √(shigaStepSize b M_h n))
    (hW_mom : ∀ n u,
      ∫ ω, (W n u ω) ^ 2 ∂shigaCoinMeasure ≤ rademacherBdgConst 1 * ((u : ℝ) + 1))
    (u : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, |shigaCanMart γ u₀ b h M_h n φ u ω * W n u ω -
        shigaDiscMart γ u₀ b h M_h n φ
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (u : ℝ)⌋₊ + 1) ω *
          W n (shigaGridTime b M_h n
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (u : ℝ)⌋₊ + 1)) ω|
        ∂shigaCoinMeasure) atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set T : ℕ := ⌈(u : ℝ)⌉₊
  have huT : (u : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  obtain ⟨CDM, _, hCDM⟩ := shigaDiscMart_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn
    hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp (T + 1) (p := 1) le_rfl
  have hl2 := tendsto_integral_sq_shigaCanMart_sub_shigaDiscMart hγ₁ hγ₂ hu₀_cont hu₀_nn
    hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp u
  have hδ_lim : Tendsto (fun n : ℕ ↦ √(shigaStepSize b M_h n)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hδ0 : Tendsto (fun n ↦ shigaStepSize b M_h n) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (shigaStepSize_pos b M_h n).le) (shigaStepSize_le_inv b M_h) hinv
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hδ0
  have hlim : Tendsto (fun n ↦
      √(∫ ω, (shigaCanMart γ u₀ b h M_h n φ u ω -
          shigaDiscMart γ u₀ b h M_h n φ
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (u : ℝ)⌋₊ + 1) ω) ^ 2
        ∂shigaCoinMeasure) * √(rademacherBdgConst 1 * ((u : ℝ) + 1)) +
      √(shigaStepSize b M_h n) * √CDM) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ √(∫ ω, (shigaCanMart γ u₀ b h M_h n φ u ω -
        shigaDiscMart γ u₀ b h M_h n φ
          (⌊(shigaStepsPerUnit b M_h n : ℝ) * (u : ℝ)⌋₊ + 1) ω) ^ 2
        ∂shigaCoinMeasure) * √(rademacherBdgConst 1 * ((u : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
        ((Real.continuous_sqrt.tendsto 0).comp hl2).mul_const _
    have h2 : Tendsto (fun n ↦ √(shigaStepSize b M_h n) * √CDM) atTop (𝓝 0) := by
      simpa only [zero_mul] using hδ_lim.mul_const (√CDM)
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hlim
  set m : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (u : ℝ)⌋₊ + 1
  set ug : ℝ≥0 := shigaGridTime b M_h n m
  obtain ⟨hmC, CC, hCC⟩ :=
    measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
    n φ u
  have hmD := (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ m).measurable
  obtain ⟨CD, hCD⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ m
  obtain ⟨CW, hCW⟩ := hW_bdd n u
  obtain ⟨CWg, hCWg⟩ := hW_bdd n ug
  have h1_int : Integrable (fun ω ↦ |(shigaCanMart γ u₀ b h M_h n φ u ω -
      shigaDiscMart γ u₀ b h M_h n φ m ω) * W n u ω|) shigaCoinMeasure :=
    (shiga_integrable_prod_of_bdd (hmC.sub hmD) (hW_meas n u)
      (fun ω ↦ (abs_sub _ _).trans (add_le_add (hCC ω) (hCD ω))) hCW).abs
  have h2_int : Integrable (fun ω ↦ |shigaDiscMart γ u₀ b h M_h n φ m ω *
      (W n u ω - W n ug ω)|) shigaCoinMeasure :=
    (shiga_integrable_prod_of_bdd hmD ((hW_meas n u).sub (hW_meas n ug)) hCD
      (fun ω ↦ (abs_sub _ _).trans (add_le_add (hCW ω) (hCWg ω)))).abs
  have hlhs_int : Integrable (fun ω ↦ |shigaCanMart γ u₀ b h M_h n φ u ω * W n u ω -
      shigaDiscMart γ u₀ b h M_h n φ m ω * W n ug ω|) shigaCoinMeasure :=
    ((shiga_integrable_prod_of_bdd hmC (hW_meas n u) hCC hCW).sub
      (shiga_integrable_prod_of_bdd hmD (hW_meas n ug) hCD hCWg)).abs
  have hdiff_sq := shiga_integrable_sq_of_bdd (hmC.sub hmD)
    (fun ω ↦ (abs_sub _ _).trans (add_le_add (hCC ω) (hCD ω)))
  have hW_sq := shiga_integrable_sq_of_bdd (hW_meas n u) hCW
  have hD_abs := (shiga_integrable_of_bdd_meas hmD hCD).abs
  have hD_sq := shiga_integrable_sq_of_bdd hmD hCD
  have hm_le := floor_succ_le_mul_stepsPerUnit b M_h huT n
  have hterm1 : ∫ ω, |(shigaCanMart γ u₀ b h M_h n φ u ω -
        shigaDiscMart γ u₀ b h M_h n φ m ω) * W n u ω| ∂shigaCoinMeasure ≤
      √(∫ ω, (shigaCanMart γ u₀ b h M_h n φ u ω -
          shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2
        ∂shigaCoinMeasure) * √(rademacherBdgConst 1 * ((u : ℝ) + 1)) :=
    (integral_abs_mul_le_sqrt_mul_sqrt h1_int hdiff_sq hW_sq).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hW_mom n u)) (Real.sqrt_nonneg _))
  have hterm2 : ∫ ω, |shigaDiscMart γ u₀ b h M_h n φ m ω * (W n u ω - W n ug ω)|
      ∂shigaCoinMeasure ≤ √(shigaStepSize b M_h n) * √CDM := by
    have hCDM_m :
        ∫ ω, (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2 ∂shigaCoinMeasure ≤ CDM := by
      simpa using hCDM n m hm_le
    calc ∫ ω, |shigaDiscMart γ u₀ b h M_h n φ m ω * (W n u ω - W n ug ω)|
            ∂shigaCoinMeasure
        ≤ ∫ ω, √(shigaStepSize b M_h n) * |shigaDiscMart γ u₀ b h M_h n φ m ω|
            ∂shigaCoinMeasure := by
          refine integral_mono h2_int (hD_abs.const_mul _) fun ω ↦ ?_
          rw [abs_mul, mul_comm, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hW_shift n u ω) (abs_nonneg _)
      _ = √(shigaStepSize b M_h n) * ∫ ω, |shigaDiscMart γ u₀ b h M_h n φ m ω|
            ∂shigaCoinMeasure := integral_const_mul _ _
      _ ≤ √(shigaStepSize b M_h n) * √(∫ ω, (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2
            ∂shigaCoinMeasure) :=
          mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_sq hD_abs hD_sq) (Real.sqrt_nonneg _)
      _ ≤ √(shigaStepSize b M_h n) * √CDM :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hCDM_m) (Real.sqrt_nonneg _)
  calc ∫ ω, |shigaCanMart γ u₀ b h M_h n φ u ω * W n u ω -
          shigaDiscMart γ u₀ b h M_h n φ m ω * W n ug ω| ∂shigaCoinMeasure
      ≤ ∫ ω, (|(shigaCanMart γ u₀ b h M_h n φ u ω -
            shigaDiscMart γ u₀ b h M_h n φ m ω) * W n u ω| +
          |shigaDiscMart γ u₀ b h M_h n φ m ω * (W n u ω - W n ug ω)|)
            ∂shigaCoinMeasure := by
        refine integral_mono hlhs_int (h1_int.add h2_int) fun ω ↦ ?_
        have hrew : shigaCanMart γ u₀ b h M_h n φ u ω * W n u ω -
            shigaDiscMart γ u₀ b h M_h n φ m ω * W n ug ω =
            (shigaCanMart γ u₀ b h M_h n φ u ω -
              shigaDiscMart γ u₀ b h M_h n φ m ω) * W n u ω +
            shigaDiscMart γ u₀ b h M_h n φ m ω * (W n u ω - W n ug ω) := by ring
        rw [hrew]; exact abs_add_le _ _
    _ = (∫ ω, |(shigaCanMart γ u₀ b h M_h n φ u ω -
            shigaDiscMart γ u₀ b h M_h n φ m ω) * W n u ω| ∂shigaCoinMeasure) +
        ∫ ω, |shigaDiscMart γ u₀ b h M_h n φ m ω * (W n u ω - W n ug ω)|
            ∂shigaCoinMeasure :=
        integral_add h1_int h2_int
    _ ≤ _ := add_le_add hterm1 hterm2

private lemma tendsto_integral_mul_cross_sub
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (k : ℕ)
    {F : ℕ → ShigaCoin → ℝ} {CF : ℝ}
    (hF : ∀ n, FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) (F n))
    (hCF : ∀ n ω, |F n ω| ≤ CF)
    {W : ℕ → ℝ≥0 → ShigaCoin → ℝ} (hW_meas : ∀ n u, Measurable (W n u))
    (hW_bdd : ∀ n u, ∃ CW : ℝ, ∀ ω, |W n u ω| ≤ CW)
    (hW_shift : ∀ n (u : ℝ≥0) ω,
      |W n (shigaGridTime b M_h n (⌊(shigaStepsPerUnit b M_h n : ℝ) * (u : ℝ)⌋₊ + 1)) ω -
        W n u ω| ≤ √(shigaStepSize b M_h n))
    (hW_mom : ∀ n u,
      ∫ ω, (W n u ω) ^ 2 ∂shigaCoinMeasure ≤ rademacherBdgConst 1 * ((u : ℝ) + 1))
    {D : ℕ → ℕ → ShigaCoin → ℝ} {G : ℕ → ℝ≥0 → ShigaCoin → ℝ}
    (hD_int : ∀ n j, Integrable (D n j) shigaCoinMeasure)
    (hG_int : ∀ n,
      Integrable (fun ω ↦ ∫ r in Set.Ioc s t, G n r ω ∂nnvolume) shigaCoinMeasure)
    (hdisc_eq : ∀ n ≥ k,
      ∫ ω, F n ω *
        (shigaDiscMart γ u₀ b h M_h n φ
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω *
          W n (shigaGridTime b M_h n
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1)) ω -
        shigaDiscMart γ u₀ b h M_h n φ
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1) ω *
          W n (shigaGridTime b M_h n
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) ω)
        ∂shigaCoinMeasure =
      ∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
          (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
        shigaStepSize b M_h n * ∫ ω, F n ω * D n j ω ∂shigaCoinMeasure)
    (hriem : Tendsto (fun n ↦
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * D n j ω -
          ∫ r in Set.Ioc s t, G n r ω ∂nnvolume| ∂shigaCoinMeasure) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, F n ω *
        (shigaCanMart γ u₀ b h M_h n φ t ω * W n t ω -
         shigaCanMart γ u₀ b h M_h n φ s ω * W n s ω -
         ∫ r in Set.Ioc s t, G n r ω ∂nnvolume) ∂shigaCoinMeasure) atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0 (fun _ ↦ false))
  have ht_lim := tendsto_integral_abs_mart_mul_walk_sub hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ hsupp hW_meas hW_bdd hW_shift hW_mom t
  have hs_lim := tendsto_integral_abs_mart_mul_walk_sub hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ hsupp hW_meas hW_bdd hW_shift hW_mom s
  have hsum_lim : Tendsto (fun n ↦ CF * ((∫ ω,
      |shigaCanMart γ u₀ b h M_h n φ t ω * W n t ω -
        shigaDiscMart γ u₀ b h M_h n φ
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω *
          W n (shigaGridTime b M_h n
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1)) ω| ∂shigaCoinMeasure +
      ∫ ω, |shigaCanMart γ u₀ b h M_h n φ s ω * W n s ω -
        shigaDiscMart γ u₀ b h M_h n φ
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1) ω *
          W n (shigaGridTime b M_h n
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) ω| ∂shigaCoinMeasure) +
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * D n j ω -
          ∫ r in Set.Ioc s t, G n r ω ∂nnvolume| ∂shigaCoinMeasure)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((ht_lim.add hs_lim).add hriem).const_mul CF
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.2 ⟨k, fun n hnk ↦ ?_⟩) hsum_lim
  rw [Real.norm_eq_abs]
  set ms : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1
  set mt : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1
  set sg : ℝ≥0 := shigaGridTime b M_h n ms
  set tg : ℝ≥0 := shigaGridTime b M_h n mt
  set δ : ℝ := shigaStepSize b M_h n
  obtain ⟨hmCt, CCt, hCCt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas
    hh_bdd n φ t
  obtain ⟨hmCs, CCs, hCCs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas
    hh_bdd n φ s
  have hmDt := (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ mt).measurable
  have hmDs := (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ ms).measurable
  obtain ⟨CDt, hCDt⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ mt
  obtain ⟨CDs, hCDs⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ ms
  obtain ⟨CWt, hCWt⟩ := hW_bdd n t
  obtain ⟨CWs, hCWs⟩ := hW_bdd n s
  obtain ⟨CWtg, hCWtg⟩ := hW_bdd n tg
  obtain ⟨CWsg, hCWsg⟩ := hW_bdd n sg
  have hCtWt := shiga_integrable_prod_of_bdd hmCt (hW_meas n t) hCCt hCWt
  have hCsWs := shiga_integrable_prod_of_bdd hmCs (hW_meas n s) hCCs hCWs
  have hDtWtg := shiga_integrable_prod_of_bdd hmDt (hW_meas n tg) hCDt hCWtg
  have hDsWsg := shiga_integrable_prod_of_bdd hmDs (hW_meas n sg) hCDs hCWsg
  have hR_int :
      Integrable (fun ω ↦ ∑ j ∈ Finset.Ico ms mt, δ * D n j ω) shigaCoinMeasure :=
    integrable_finsetSum _ fun j _ ↦ (hD_int n j).const_mul δ
  have hdisc_rew : ∫ ω, F n ω * (shigaDiscMart γ u₀ b h M_h n φ mt ω * W n tg ω -
        shigaDiscMart γ u₀ b h M_h n φ ms ω * W n sg ω) ∂shigaCoinMeasure =
      ∫ ω, F n ω * (∑ j ∈ Finset.Ico ms mt, δ * D n j ω) ∂shigaCoinMeasure := by
    rw [hdisc_eq n hnk]
    have hsum : ∑ j ∈ Finset.Ico ms mt, δ * ∫ ω, F n ω * D n j ω ∂shigaCoinMeasure =
        ∑ j ∈ Finset.Ico ms mt, ∫ ω, F n ω * (δ * D n j ω) ∂shigaCoinMeasure := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    have hterm_int : ∀ j ∈ Finset.Ico ms mt,
        Integrable (fun ω ↦ F n ω * (δ * D n j ω)) shigaCoinMeasure := fun j _ ↦
      shiga_integrable_mul_of_bdd (hF n).measurable (hCF n) ((hD_int n j).const_mul δ)
    rw [hsum, ← integral_finsetSum _ hterm_int]
    exact integral_congr_ae (.of_forall fun ω ↦ (Finset.mul_sum _ _ _).symm)
  have hA_int : Integrable (fun ω ↦ shigaCanMart γ u₀ b h M_h n φ t ω * W n t ω -
      shigaCanMart γ u₀ b h M_h n φ s ω * W n s ω -
      ∫ r in Set.Ioc s t, G n r ω ∂nnvolume) shigaCoinMeasure :=
    (hCtWt.sub hCsWs).sub (hG_int n)
  have hB_int : Integrable (fun ω ↦ shigaDiscMart γ u₀ b h M_h n φ mt ω * W n tg ω -
      shigaDiscMart γ u₀ b h M_h n φ ms ω * W n sg ω -
      ∑ j ∈ Finset.Ico ms mt, δ * D n j ω) shigaCoinMeasure :=
    (hDtWtg.sub hDsWsg).sub hR_int
  have hB_zero : ∫ ω, F n ω * (shigaDiscMart γ u₀ b h M_h n φ mt ω * W n tg ω -
      shigaDiscMart γ u₀ b h M_h n φ ms ω * W n sg ω -
      ∑ j ∈ Finset.Ico ms mt, δ * D n j ω) ∂shigaCoinMeasure = 0 := by
    have h1 := shiga_integrable_mul_of_bdd (hF n).measurable (hCF n)
      (shiga_integrable_sub hDtWtg hDsWsg)
    have h2 := shiga_integrable_mul_of_bdd (hF n).measurable (hCF n) hR_int
    have hrew : (fun ω ↦ F n ω * (shigaDiscMart γ u₀ b h M_h n φ mt ω * W n tg ω -
          shigaDiscMart γ u₀ b h M_h n φ ms ω * W n sg ω -
          ∑ j ∈ Finset.Ico ms mt, δ * D n j ω)) =
        fun ω ↦ F n ω * (shigaDiscMart γ u₀ b h M_h n φ mt ω * W n tg ω -
            shigaDiscMart γ u₀ b h M_h n φ ms ω * W n sg ω) -
          F n ω * (∑ j ∈ Finset.Ico ms mt, δ * D n j ω) := by ext ω; ring
    rw [hrew, integral_sub h1 h2, hdisc_rew, sub_self]
  have hsub := shiga_abs_integral_mul_sub_le (hF n).measurable (hCF n) hA_int hB_int
  rw [hB_zero, sub_zero] at hsub
  refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hCF0)
  have hdt_abs : Integrable (fun ω ↦ |shigaCanMart γ u₀ b h M_h n φ t ω * W n t ω -
      shigaDiscMart γ u₀ b h M_h n φ mt ω * W n tg ω|) shigaCoinMeasure :=
    (hCtWt.sub hDtWtg).abs
  have hds_abs : Integrable (fun ω ↦ |shigaCanMart γ u₀ b h M_h n φ s ω * W n s ω -
      shigaDiscMart γ u₀ b h M_h n φ ms ω * W n sg ω|) shigaCoinMeasure :=
    (hCsWs.sub hDsWsg).abs
  have hrg_abs : Integrable (fun ω ↦ |∑ j ∈ Finset.Ico ms mt, δ * D n j ω -
      ∫ r in Set.Ioc s t, G n r ω ∂nnvolume|) shigaCoinMeasure :=
    (hR_int.sub (hG_int n)).abs
  have hpair_abs : Integrable (fun ω ↦ |shigaCanMart γ u₀ b h M_h n φ t ω * W n t ω -
      shigaDiscMart γ u₀ b h M_h n φ mt ω * W n tg ω| +
      |shigaCanMart γ u₀ b h M_h n φ s ω * W n s ω -
      shigaDiscMart γ u₀ b h M_h n φ ms ω * W n sg ω|) shigaCoinMeasure :=
    hdt_abs.add hds_abs
  rw [← integral_add hdt_abs hds_abs, ← integral_add hpair_abs hrg_abs]
  refine integral_mono (hA_int.sub hB_int).abs (hpair_abs.add hrg_abs) fun ω ↦ ?_
  have hrew : (shigaCanMart γ u₀ b h M_h n φ t ω * W n t ω -
        shigaCanMart γ u₀ b h M_h n φ s ω * W n s ω -
        ∫ r in Set.Ioc s t, G n r ω ∂nnvolume) -
      (shigaDiscMart γ u₀ b h M_h n φ mt ω * W n tg ω -
        shigaDiscMart γ u₀ b h M_h n φ ms ω * W n sg ω -
        ∑ j ∈ Finset.Ico ms mt, δ * D n j ω) =
      ((shigaCanMart γ u₀ b h M_h n φ t ω * W n t ω -
          shigaDiscMart γ u₀ b h M_h n φ mt ω * W n tg ω) -
        (shigaCanMart γ u₀ b h M_h n φ s ω * W n s ω -
          shigaDiscMart γ u₀ b h M_h n φ ms ω * W n sg ω)) +
      (∑ j ∈ Finset.Ico ms mt, δ * D n j ω -
        ∫ r in Set.Ioc s t, G n r ω ∂nnvolume) := by ring
  rw [hrew]
  exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)

/-- Pre-limit asymptotic cross-variation between `shigaCanMart` and `shigaWalkBeta`. -/
theorem tendsto_integral_mul_shigaCanMart_mul_walkBeta_sub
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t) (k : ℕ)
    {F : ℕ → ShigaCoin → ℝ} {CF : ℝ}
    (hF : ∀ n, FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) (F n))
    (hCF : ∀ n ω, |F n ω| ≤ CF) :
    Tendsto (fun n ↦ ∫ ω, F n ω *
        (shigaCanMart γ u₀ b h M_h n φ t ω * shigaWalkBeta b M_h n k t ω -
         shigaCanMart γ u₀ b h M_h n φ s ω * shigaWalkBeta b M_h n k s ω -
         ∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume)
        ∂shigaCoinMeasure) atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set T : ℕ := ⌈(t : ℝ)⌉₊
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  refine tendsto_integral_mul_cross_sub hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ hsupp k hF hCF
    (fun n u ↦ measurable_shigaWalkBeta b M_h n k u)
    (fun n u ↦ ⟨_, abs_shigaWalkBeta_le b M_h n k u⟩)
    (fun n u ω ↦ abs_shigaWalkBeta_sub_grid_succ_le b M_h n k u ω)
    (fun n u ↦ by simpa using shigaWalkBeta_moment_bound b M_h n k u (p := 1) le_rfl)
    (fun n j ↦ by
      obtain ⟨C, hC⟩ := exists_abs_le_shigaDiscA γ u₀ b h M_h n φ j k
      exact shiga_integrable_of_bdd_meas
        (factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ le_rfl k).measurable hC)
    (fun n ↦ integrable_setIntegral_canMode_prefix hu₀_cont hu₀_nn b hh_meas hh_bdd T htT n
      fun u _ ω₁ ω₂ hU ↦ by
        rw [shigaCanModeB_def, shigaCanModeB_def]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hU y]))
    (fun n hnk ↦ by
      have hms_le : ⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1 ≤
          ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1 :=
        Nat.add_le_add_right (Nat.floor_mono
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) (Nat.cast_nonneg _))) 1
      have h := integral_mul_shigaDiscMart_mul_walkBeta_sub γ u₀ b h M_h n φ k hms_le
        (hF n) (hCF n)
      have hlt : k < n + 1 := Nat.lt_succ_of_le hnk
      simpa only [hlt, ↓reduceIte] using h)
    (tendsto_riemannSum_shigaDiscA_sub_modeB hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ hsupp hst T htT k)

/-- Pre-limit asymptotic cross-variation between `shigaCanMart` and `shigaWalkW`. -/
theorem tendsto_integral_mul_shigaCanMart_mul_walkW_sub
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t) (k : ℕ)
    {F : ℕ → ShigaCoin → ℝ} {CF : ℝ}
    (hF : ∀ n, FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) (F n))
    (hCF : ∀ n ω, |F n ω| ≤ CF) :
    Tendsto (fun n ↦ ∫ ω, F n ω *
        (shigaCanMart γ u₀ b h M_h n φ t ω * shigaWalkW b M_h n k t ω -
         shigaCanMart γ u₀ b h M_h n φ s ω * shigaWalkW b M_h n k s ω -
         ∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume)
        ∂shigaCoinMeasure) atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set T : ℕ := ⌈(t : ℝ)⌉₊
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  refine tendsto_integral_mul_cross_sub hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ hsupp k hF hCF
    (fun n u ↦ measurable_shigaWalkW b M_h n k u)
    (fun n u ↦ ⟨_, abs_shigaWalkW_le b M_h n k u⟩)
    (fun n u ω ↦ abs_shigaWalkW_sub_grid_succ_le b M_h n k u ω)
    (fun n u ↦ by simpa using shigaWalkW_moment_bound b M_h n k u (p := 1) le_rfl)
    (fun n j ↦ by
      obtain ⟨C, hC⟩ := exists_abs_le_shigaDiscB γ u₀ b h M_h n φ j k
      exact shiga_integrable_of_bdd_meas
        (factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ le_rfl k).measurable hC)
    (fun n ↦ integrable_setIntegral_canMode_prefix hu₀_cont hu₀_nn b hh_meas hh_bdd T htT n
      fun u _ ω₁ ω₂ hU ↦ by
        rw [shigaCanModeH_def, shigaCanModeH_def]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hU y]))
    (fun n hnk ↦ by
      have hms_le : ⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1 ≤
          ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1 :=
        Nat.add_le_add_right (Nat.floor_mono
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) (Nat.cast_nonneg _))) 1
      have h := integral_mul_shigaDiscMart_mul_walkW_sub γ u₀ b h M_h n φ k hms_le
        (hF n) (hCF n)
      have hlt : k < n + 1 := Nat.lt_succ_of_le hnk
      simpa only [hlt, ↓reduceIte] using h)
    (tendsto_riemannSum_shigaDiscB_sub_modeH hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ hsupp hst T htT k)

end MartingaleAndCrossVariation

end ProbabilityTheory.Shiga
