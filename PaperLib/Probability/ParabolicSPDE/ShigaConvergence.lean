module

public import PaperLib.Probability.ParabolicSPDE.ShigaProx

@[expose] public section

namespace ProbabilityTheory.Shiga

open MeasureTheory ProbabilityTheory Filter Topology Real Finset Set
open scoped NNReal ENNReal
open TauCeti

/-! ### `L¹` Riemann-sum convergence of discrete bracket and cross-variation sums -/

section RiemannConvergence

private lemma shigaDiscA_modeB_prefix
    {γ : ℝ} (hγ0 : 0 < γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T k n : ℕ) :
    ∃ (r : ℕ) (Ψ : (Fin r → Bool) → ℝ≥0 → ℝ)
      (Φ : (Fin r → Bool) → ℕ → ℝ),
      (∀ v, Continuous (Ψ v)) ∧
      (∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
        ∀ ω, shigaCanModeB γ u₀ b h M_h n φ k u ω =
          Ψ (shigaCoinPrefix (n + 1) r ω) u) ∧
      (∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n, ∀ ω,
        shigaDiscA γ u₀ b h M_h n φ j k ω =
          Φ (shigaCoinPrefix (n + 1) r ω) j) := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, _, hD_rep⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  refine ⟨r, fun v u ↦ shigaCanModeB γ u₀ b h M_h n φ k u (ω_rep v),
    fun v j ↦ shigaDiscA γ u₀ b h M_h n φ j k (ω_rep v), ?_, ?_, ?_⟩
  · intro v
    exact continuous_shigaCanModeB hγ0 hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd hφ hsupp n k
      (ω_rep v)
  · intro u hu ω
    dsimp only
    rw [shigaCanModeB_def, shigaCanModeB_def]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hC_rep u hu ω y])
  · intro j hj ω
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hD_rep j hj ω y])

private lemma shigaDiscB_modeH_prefix
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T k n : ℕ) :
    ∃ (r : ℕ) (Ψ : (Fin r → Bool) → ℝ≥0 → ℝ)
      (Φ : (Fin r → Bool) → ℕ → ℝ),
      (∀ v, Continuous (Ψ v)) ∧
      (∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
        ∀ ω, shigaCanModeH γ u₀ b h M_h n φ k u ω =
          Ψ (shigaCoinPrefix (n + 1) r ω) u) ∧
      (∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n, ∀ ω,
        shigaDiscB γ u₀ b h M_h n φ j k ω =
          Φ (shigaCoinPrefix (n + 1) r ω) j) := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, _, hD_rep⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  refine ⟨r, fun v u ↦ shigaCanModeH γ u₀ b h M_h n φ k u (ω_rep v),
    fun v j ↦ shigaDiscB γ u₀ b h M_h n φ j k (ω_rep v), ?_, ?_, ?_⟩
  · intro v
    exact continuous_shigaCanModeH (γ := γ) hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd hφ hsupp
      n k (ω_rep v)
  · intro u hu ω
    dsimp only
    rw [shigaCanModeH_def, shigaCanModeH_def]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hC_rep u hu ω y])
  · intro j hj ω
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hD_rep j hj ω y])

private lemma shigaDiscQuad_canQuad_prefix
    {γ : ℝ} (hγ0 : 0 < γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T n : ℕ) :
    ∃ (r : ℕ) (Ψ : (Fin r → Bool) → ℝ≥0 → ℝ)
      (Φ : (Fin r → Bool) → ℕ → ℝ),
      (∀ v, Continuous (Ψ v)) ∧
      (∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
        ∀ ω, shigaCanQuad γ u₀ b h M_h n φ u ω =
          Ψ (shigaCoinPrefix (n + 1) r ω) u) ∧
      (∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n, ∀ ω,
        shigaDiscQuad γ u₀ b h M_h n φ j ω =
          Φ (shigaCoinPrefix (n + 1) r ω) j) := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, _, hD_rep⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  refine ⟨r, fun v u ↦ shigaCanQuad γ u₀ b h M_h n φ u (ω_rep v),
    fun v j ↦ shigaDiscQuad γ u₀ b h M_h n φ j (ω_rep v), ?_, ?_, ?_⟩
  · intro v
    exact continuous_shigaCanQuad hγ0 hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd hφ hsupp
      n (ω_rep v)
  · intro u hu ω
    dsimp only
    rw [shigaCanQuad_def, shigaCanQuad_def]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hC_rep u hu ω y])
  · intro j hj ω
    dsimp only
    rw [shigaDiscQuad_def, shigaDiscQuad_def]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hD_rep j hj ω y])

private lemma integral_abs_le_one_add_pow4 {f : ShigaCoin → ℝ}
    (hf1 : Integrable (fun ω ↦ |f ω|) shigaCoinMeasure)
    (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) shigaCoinMeasure) :
    ∫ ω, |f ω| ∂shigaCoinMeasure ≤ 1 + ∫ ω, (f ω) ^ 4 ∂shigaCoinMeasure := by
  calc ∫ ω, |f ω| ∂shigaCoinMeasure
      ≤ ∫ ω, (1 + (f ω) ^ 4) ∂shigaCoinMeasure :=
        integral_mono hf1 ((integrable_const 1).add hf4) fun ω ↦ by
          by_cases hle : |f ω| ≤ 1
          · linarith [pow_nonneg (sq_nonneg (f ω)) 2]
          · have hgt : 1 < |f ω| := lt_of_not_ge hle
            have hp : |f ω| ^ 1 ≤ |f ω| ^ 4 := pow_le_pow_right₀ hgt.le (by decide)
            have h4e : |f ω| ^ 4 = (f ω) ^ 4 := Even.pow_abs (by decide : Even 4) _
            rw [pow_one, h4e] at hp; linarith
    _ = 1 + ∫ ω, (f ω) ^ 4 ∂shigaCoinMeasure := by
        rw [integral_add (integrable_const 1) hf4, integral_const]; simp [Measure.real]

private lemma integral_sq_le_one_add_pow4 {f : ShigaCoin → ℝ}
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) shigaCoinMeasure)
    (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) shigaCoinMeasure) :
    ∫ ω, (f ω) ^ 2 ∂shigaCoinMeasure ≤ 1 + ∫ ω, (f ω) ^ 4 ∂shigaCoinMeasure := by
  calc ∫ ω, (f ω) ^ 2 ∂shigaCoinMeasure
      ≤ ∫ ω, (1 + (f ω) ^ 4) ∂shigaCoinMeasure :=
        integral_mono hf2 ((integrable_const 1).add hf4) fun ω ↦ by
          nlinarith [sq_nonneg ((f ω) ^ 2 - 1)]
    _ = 1 + ∫ ω, (f ω) ^ 4 ∂shigaCoinMeasure := by
        rw [integral_add (integrable_const 1) hf4, integral_const]; simp [Measure.real]

private lemma riemannSum_L1_of_pow4_l2_prox
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (T : ℕ) (htT : (t : ℝ) ≤ (T : ℝ))
    {G : ℕ → ℝ≥0 → ShigaCoin → ℝ} {D : ℕ → ℕ → ShigaCoin → ℝ}
    (hcont : ∀ n ω, Continuous (fun u ↦ G n u ω))
    (hpref : ∀ n, ∃ (r : ℕ) (Ψ : (Fin r → Bool) → ℝ≥0 → ℝ)
      (Φ : (Fin r → Bool) → ℕ → ℝ),
      (∀ v, Continuous (Ψ v)) ∧
      (∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
        ∀ ω, G n u ω = Ψ (shigaCoinPrefix (n + 1) r ω) u) ∧
      (∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n, ∀ ω,
        D n j ω = Φ (shigaCoinPrefix (n + 1) r ω) j))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hpow4 : ∀ n, ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      ∫ ω, (G n u ω) ^ 4 ∂shigaCoinMeasure ≤ C)
    (hl2 : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, (D n j ω - G n u ω) ^ 2 ∂shigaCoinMeasure ≤ ε) :
    Tendsto (fun n ↦
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * D n j ω -
          ∫ r in Set.Ioc s t, G n r ω ∂nnvolume|
        ∂shigaCoinMeasure)
      atTop (𝓝 0) := by
  refine riemannSum_L1_tendsto b M_h hst T htT hcont hpref ?_ ?_
  · refine ⟨1 + C, by positivity, fun n u hu ↦ ?_⟩
    obtain ⟨r, Ψ, _, _, hΨ_eq, _⟩ := hpref n
    have h1 : Integrable (fun ω ↦ |G n u ω|) shigaCoinMeasure := by
      rw [show (fun ω ↦ |G n u ω|) = fun ω ↦ |Ψ (shigaCoinPrefix (n + 1) r ω) u| from
        funext fun ω ↦ by rw [hΨ_eq u hu ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ |Ψ v u|)
    have h4 : Integrable (fun ω ↦ (G n u ω) ^ 4) shigaCoinMeasure := by
      rw [show (fun ω ↦ (G n u ω) ^ 4) =
          fun ω ↦ (Ψ (shigaCoinPrefix (n + 1) r ω) u) ^ 4 from
        funext fun ω ↦ by rw [hΨ_eq u hu ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Ψ v u) ^ 4)
    exact (integral_abs_le_one_add_pow4 h1 h4).trans (add_le_add le_rfl (hpow4 n u hu))
  · refine l1_prox_of_l2_prox b M_h T (fun n j hj u hu ↦ ?_) hl2
    obtain ⟨r, Ψ, Φ, _, hΨ_eq, hΦ_eq⟩ := hpref n
    refine ⟨?_, ?_⟩
    · rw [show (fun ω ↦ |D n j ω - G n u ω|) =
          fun ω ↦ |Φ (shigaCoinPrefix (n + 1) r ω) j -
            Ψ (shigaCoinPrefix (n + 1) r ω) u| from
        funext fun ω ↦ by rw [hΦ_eq j hj ω, hΨ_eq u hu ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ |Φ v j - Ψ v u|)
    · rw [show (fun ω ↦ (D n j ω - G n u ω) ^ 2) =
          fun ω ↦ (Φ (shigaCoinPrefix (n + 1) r ω) j -
            Ψ (shigaCoinPrefix (n + 1) r ω) u) ^ 2 from
        funext fun ω ↦ by rw [hΦ_eq j hj ω, hΨ_eq u hu ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Φ v j - Ψ v u) ^ 2)

private lemma riemannSum_L1_sq_of_pow4_l2_prox
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (T : ℕ) (htT : (t : ℝ) ≤ (T : ℝ))
    {G : ℕ → ℝ≥0 → ShigaCoin → ℝ} {D : ℕ → ℕ → ShigaCoin → ℝ}
    (hcont : ∀ n ω, Continuous (fun u ↦ G n u ω))
    (hpref0 : ∀ n, ∃ (r : ℕ) (Ψ : (Fin r → Bool) → ℝ≥0 → ℝ)
      (Φ : (Fin r → Bool) → ℕ → ℝ),
      (∀ v, Continuous (Ψ v)) ∧
      (∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
        ∀ ω, G n u ω = Ψ (shigaCoinPrefix (n + 1) r ω) u) ∧
      (∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n, ∀ ω,
        D n j ω = Φ (shigaCoinPrefix (n + 1) r ω) j))
    {C_G C_D : ℝ} (hCG0 : 0 ≤ C_G)
    (hpow4 : ∀ n, ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      ∫ ω, (G n u ω) ^ 4 ∂shigaCoinMeasure ≤ C_G)
    (hD2 : ∀ n, ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∫ ω, (D n j ω) ^ 2 ∂shigaCoinMeasure ≤ C_D)
    (hl2 : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, (D n j ω - G n u ω) ^ 2 ∂shigaCoinMeasure ≤ ε) :
    Tendsto (fun n ↦
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * (D n j ω) ^ 2 -
          ∫ r in Set.Ioc s t, (G n r ω) ^ 2 ∂nnvolume|
        ∂shigaCoinMeasure)
      atTop (𝓝 0) := by
  have hpref : ∀ n, ∃ (r : ℕ) (Ψ : (Fin r → Bool) → ℝ≥0 → ℝ)
      (Φ : (Fin r → Bool) → ℕ → ℝ),
      (∀ v, Continuous (Ψ v)) ∧
      (∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
        ∀ ω, (G n u ω) ^ 2 = Ψ (shigaCoinPrefix (n + 1) r ω) u) ∧
      (∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n, ∀ ω,
        (D n j ω) ^ 2 = Φ (shigaCoinPrefix (n + 1) r ω) j) := by
    intro n
    obtain ⟨r, Ψ, Φ, hΨc, hΨe, hΦe⟩ := hpref0 n
    exact ⟨r, fun v u ↦ (Ψ v u) ^ 2, fun v j ↦ (Φ v j) ^ 2,
      fun v ↦ (hΨc v).pow 2,
      fun u hu ω ↦ by rw [hΨe u hu ω],
      fun j hj ω ↦ by rw [hΦe j hj ω]⟩
  have hG2 : ∀ n, ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      ∫ ω, (G n u ω) ^ 2 ∂shigaCoinMeasure ≤ 1 + C_G := by
    intro n u hu
    obtain ⟨r, Ψ, _, _, hΨ_eq, _⟩ := hpref0 n
    have h2 : Integrable (fun ω ↦ (G n u ω) ^ 2) shigaCoinMeasure := by
      rw [show (fun ω ↦ (G n u ω) ^ 2) =
          fun ω ↦ (Ψ (shigaCoinPrefix (n + 1) r ω) u) ^ 2 from
        funext fun ω ↦ by rw [hΨ_eq u hu ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Ψ v u) ^ 2)
    have h4 : Integrable (fun ω ↦ (G n u ω) ^ 4) shigaCoinMeasure := by
      rw [show (fun ω ↦ (G n u ω) ^ 4) =
          fun ω ↦ (Ψ (shigaCoinPrefix (n + 1) r ω) u) ^ 4 from
        funext fun ω ↦ by rw [hΨ_eq u hu ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Ψ v u) ^ 4)
    exact (integral_sq_le_one_add_pow4 h2 h4).trans (add_le_add le_rfl (hpow4 n u hu))
  refine riemannSum_L1_tendsto b M_h hst T htT
    (G := fun n u ω ↦ (G n u ω) ^ 2) (D := fun n j ω ↦ (D n j ω) ^ 2)
    (fun n ω ↦ (hcont n ω).pow 2) hpref ?_ ?_
  · refine ⟨1 + C_G, by positivity, fun n u hu ↦ ?_⟩
    rw [show (fun ω ↦ |(G n u ω) ^ 2|) = fun ω ↦ (G n u ω) ^ 2 from
      funext fun ω ↦ abs_of_nonneg (sq_nonneg (G n u ω))]
    exact hG2 n u hu
  · set CM : ℝ := max C_D (1 + C_G)
    refine l1_sq_prox_of_l2_prox b M_h T (fun n j hj u hu ↦ ?_) (by positivity : 0 ≤ CM)
      (fun n j hj ↦ (hD2 n j hj).trans (le_max_left _ _))
      (fun n u hu ↦ (hG2 n u hu).trans (le_max_right _ _)) hl2
    obtain ⟨r, Ψ, Φ, _, hΨ_eq, hΦ_eq⟩ := hpref0 n
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (fun ω ↦ |(D n j ω) ^ 2 - (G n u ω) ^ 2|) =
          fun ω ↦ |(Φ (shigaCoinPrefix (n + 1) r ω) j) ^ 2 -
            (Ψ (shigaCoinPrefix (n + 1) r ω) u) ^ 2| from
        funext fun ω ↦ by rw [hΦ_eq j hj ω, hΨ_eq u hu ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ |(Φ v j) ^ 2 - (Ψ v u) ^ 2|)
    · rw [show (fun ω ↦ (D n j ω - G n u ω) ^ 2) =
          fun ω ↦ (Φ (shigaCoinPrefix (n + 1) r ω) j -
            Ψ (shigaCoinPrefix (n + 1) r ω) u) ^ 2 from
        funext fun ω ↦ by rw [hΦ_eq j hj ω, hΨ_eq u hu ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Φ v j - Ψ v u) ^ 2)
    · rw [show (fun ω ↦ (D n j ω) ^ 2) =
          fun ω ↦ (Φ (shigaCoinPrefix (n + 1) r ω) j) ^ 2 from
        funext fun ω ↦ by rw [hΦ_eq j hj ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Φ v j) ^ 2)
    · rw [show (fun ω ↦ (G n u ω) ^ 2) =
          fun ω ↦ (Ψ (shigaCoinPrefix (n + 1) r ω) u) ^ 2 from
        funext fun ω ↦ by rw [hΨ_eq u hu ω]]
      exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Ψ v u) ^ 2)

/-- Theorem 1: `L¹` Riemann-sum convergence for the `b`-mode cross-variation drift
`∑_{j} δ * shigaDiscA j k → ∫_{Ioc s t} shigaCanModeB k`. -/
theorem tendsto_riemannSum_shigaDiscA_sub_modeB
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t) (T : ℕ) (htT : (t : ℝ) ≤ (T : ℝ)) (k : ℕ) :
    Tendsto (fun n ↦
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * shigaDiscA γ u₀ b h M_h n φ j k ω -
          ∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume|
        ∂shigaCoinMeasure)
      atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C_B, hCB0, hCB⟩ :=
    shigaCanModeB_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ.continuous hsupp (T + 1)
  exact riemannSum_L1_of_pow4_l2_prox b M_h hst T htT
    (fun n ω ↦ continuous_shigaCanModeB (by linarith) hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
      hφ.continuous hsupp n k ω)
    (fun n ↦ shigaDiscA_modeB_prefix (by linarith) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
      hφ.continuous hsupp T k n)
    hCB0 (fun n u hu ↦ hCB n k u (by exact_mod_cast hu))
    (tendsto_sup_integral_sq_shigaDiscA_sub_modeB hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ hsupp T k)

/-- Theorem 2: `L¹` Riemann-sum convergence for the `h`-mode cross-variation drift
`∑_{j} δ * shigaDiscB j k → ∫_{Ioc s t} shigaCanModeH k`. -/
theorem tendsto_riemannSum_shigaDiscB_sub_modeH
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t) (T : ℕ) (htT : (t : ℝ) ≤ (T : ℝ)) (k : ℕ) :
    Tendsto (fun n ↦
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * shigaDiscB γ u₀ b h M_h n φ j k ω -
          ∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume|
        ∂shigaCoinMeasure)
      atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C_H, hCH0, hCH⟩ :=
    shigaCanModeH_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ.continuous hsupp (T + 1)
  exact riemannSum_L1_of_pow4_l2_prox b M_h hst T htT
    (fun n ω ↦ continuous_shigaCanModeH (γ := γ) hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
      hφ.continuous hsupp n k ω)
    (fun n ↦ shigaDiscB_modeH_prefix (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
      hφ.continuous hsupp T k n)
    hCH0 (fun n u hu ↦ hCH n k u (by exact_mod_cast hu))
    (tendsto_sup_integral_sq_shigaDiscB_sub_modeH hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ hsupp T k)

/-- Theorem 3: `L¹` Riemann-sum convergence for squared `b`-mode coefficients
`∑_{j} δ * (shigaDiscA j k)² → ∫_{Ioc s t} (shigaCanModeB k)²`. -/
theorem tendsto_riemannSum_shigaDiscA_sq_sub_modeB_sq
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t) (T : ℕ) (htT : (t : ℝ) ≤ (T : ℝ)) (k : ℕ) :
    Tendsto (fun n ↦
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 -
          ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
        ∂shigaCoinMeasure)
      atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C_B, hCB0, hCB⟩ :=
    shigaCanModeB_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ.continuous hsupp (T + 1)
  obtain ⟨C_A, _, hCA⟩ :=
    shigaDiscA_sq_L1_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ.continuous hsupp (T + 1)
  exact riemannSum_L1_sq_of_pow4_l2_prox b M_h hst T htT
    (fun n ω ↦ continuous_shigaCanModeB (by linarith) hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
      hφ.continuous hsupp n k ω)
    (fun n ↦ shigaDiscA_modeB_prefix (by linarith) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
      hφ.continuous hsupp T k n)
    hCB0 (fun n u hu ↦ hCB n k u (by exact_mod_cast hu)) (fun n j hj ↦ hCA n k j hj)
    (tendsto_sup_integral_sq_shigaDiscA_sub_modeB hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ hsupp T k)

/-- Theorem 4: `L¹` Riemann-sum convergence for squared `h`-mode coefficients
`∑_{j} δ * (shigaDiscB j k)² → ∫_{Ioc s t} (shigaCanModeH k)²`. -/
theorem tendsto_riemannSum_shigaDiscB_sq_sub_modeH_sq
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t) (T : ℕ) (htT : (t : ℝ) ≤ (T : ℝ)) (k : ℕ) :
    Tendsto (fun n ↦
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
          ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
        ∂shigaCoinMeasure)
      atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C_H, hCH0, hCH⟩ :=
    shigaCanModeH_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ.continuous hsupp (T + 1)
  obtain ⟨C_B, _, hCB⟩ :=
    shigaDiscB_sq_L1_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ.continuous hsupp (T + 1)
  exact riemannSum_L1_sq_of_pow4_l2_prox b M_h hst T htT
    (fun n ω ↦ continuous_shigaCanModeH (γ := γ) hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
      hφ.continuous hsupp n k ω)
    (fun n ↦ shigaDiscB_modeH_prefix (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
      hφ.continuous hsupp T k n)
    hCH0 (fun n u hu ↦ hCH n k u (by exact_mod_cast hu)) (fun n j hj ↦ hCB n k j hj)
    (tendsto_sup_integral_sq_shigaDiscB_sub_modeH hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ hsupp T k)

/-- Theorem 5: `L¹` Riemann-sum convergence for the full quadratic variation functional
`∑_{j} δ * shigaDiscQuad j → ∫_{Ioc s t} shigaCanQuad`. -/
theorem tendsto_riemannSum_shigaDiscQuad_sub_canQuad
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t) (T : ℕ) (htT : (t : ℝ) ≤ (T : ℝ)) :
    Tendsto (fun n ↦
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * shigaDiscQuad γ u₀ b h M_h n φ j ω -
          ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume|
        ∂shigaCoinMeasure)
      atTop (𝓝 0) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C_Q, hCQ0, hCQ⟩ :=
    shigaCanQuad_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ.continuous hsupp (T + 1)
  have hγ0 : 0 < γ := by linarith
  have hpref := fun n ↦ shigaDiscQuad_canQuad_prefix hγ0 hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_bdd hφ.continuous hsupp T n
  refine riemannSum_L1_tendsto b M_h hst T htT
    (G := fun n u ω ↦ shigaCanQuad γ u₀ b h M_h n φ u ω)
    (D := fun n j ω ↦ shigaDiscQuad γ u₀ b h M_h n φ j ω)
    (fun n ω ↦ continuous_shigaCanQuad hγ0 hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
      hφ.continuous hsupp n ω)
    hpref ?_
    (tendsto_sup_integral_abs_shigaDiscQuad_sub_canQuad hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ hsupp T)
  refine ⟨1 + C_Q, by positivity, fun n u hu ↦ ?_⟩
  obtain ⟨r, Ψ, _, _, hΨ_eq, _⟩ := hpref n
  have h1 : Integrable (fun ω ↦ shigaCanQuad γ u₀ b h M_h n φ u ω) shigaCoinMeasure := by
    rw [show (fun ω ↦ shigaCanQuad γ u₀ b h M_h n φ u ω) =
        fun ω ↦ Ψ (shigaCoinPrefix (n + 1) r ω) u from
      funext fun ω ↦ by rw [hΨ_eq u hu ω]]
    exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ Ψ v u)
  have h2 : Integrable (fun ω ↦ (shigaCanQuad γ u₀ b h M_h n φ u ω) ^ 2)
      shigaCoinMeasure := by
    rw [show (fun ω ↦ (shigaCanQuad γ u₀ b h M_h n φ u ω) ^ 2) =
        fun ω ↦ (Ψ (shigaCoinPrefix (n + 1) r ω) u) ^ 2 from
      funext fun ω ↦ by rw [hΨ_eq u hu ω]]
    exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Ψ v u) ^ 2)
  have heq_abs : (fun ω ↦ |shigaCanQuad γ u₀ b h M_h n φ u ω|) =
      fun ω ↦ shigaCanQuad γ u₀ b h M_h n φ u ω :=
    funext fun ω ↦ abs_of_nonneg (shigaCanQuad_nonneg γ u₀ b h M_h n φ u ω)
  rw [heq_abs]
  calc ∫ ω, shigaCanQuad γ u₀ b h M_h n φ u ω ∂shigaCoinMeasure
      ≤ ∫ ω, (1 + (shigaCanQuad γ u₀ b h M_h n φ u ω) ^ 2) ∂shigaCoinMeasure :=
        integral_mono h1 ((integrable_const 1).add h2) fun ω ↦ by
          nlinarith [sq_nonneg (shigaCanQuad γ u₀ b h M_h n φ u ω - 1)]
    _ = 1 + ∫ ω, (shigaCanQuad γ u₀ b h M_h n φ u ω) ^ 2 ∂shigaCoinMeasure := by
        rw [integral_add (integrable_const 1) h2, integral_const]; simp [Measure.real]
    _ ≤ 1 + C_Q := add_le_add le_rfl (hCQ n u (by exact_mod_cast hu))

end RiemannConvergence

end ProbabilityTheory.Shiga
