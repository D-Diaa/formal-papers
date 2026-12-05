module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.PosErrorBridge

/-!
# Positive-Time Narrow-Wedge Martingale Proximity

Proves that shifted discrete martingales `M_t - M_ε` and compensated quadratic
martingales `(M_t - M_ε)^2 - (A_t - A_ε)` are `IsAeMartingaleOn` on `[ε, T]`, and establishes
`L^2` proximity between `shePosLinearMartingale` and the shifted discrete martingale difference
`M_t - M_ε`.

## Main results

* `rescaledHeatMartBox_diff_isAeMartingaleOn`: the shifted discrete martingale `M_t - M_ε` is
  `IsAeMartingaleOn` on `[ε, T]`.
* `rescaledQuadBox_diff_isAeMartingaleOn`: the shifted compensated quadratic martingale
  `(M_t - M_ε)^2 - (A_t - A_ε)` is `IsAeMartingaleOn` on `[ε, T]`.
* `tendsto_shePosLinearMartingale_sub_rescaledHeatMartBox_diff_L2`: `L^2` convergence of the
  difference between `shePosLinearMartingale` and the shifted discrete martingale `M_t - M_ε`
  to `0`.
-/

@[expose] public section

open Filter MeasureTheory Set Real PaperLib.ProbabilityTheory.MicroscopicLimit
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section PosShiftedMartingales

private lemma rescaledHeatMartBox_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (φ : ℝ → ℝ) (K₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    StronglyMeasurable[rescaledFiltration N 𝒢 t] (rescaledHeatMartBox α N φ K₀ Z' D' t) := by
  intro 𝒢
  have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  exact StronglyMeasurable.const_mul
    (Finset.stronglyMeasurable_fun_sum _ fun x _ ↦ (hU.M'_sm _ htN x).const_mul _) _

private lemma rescaledQuadBox_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (φ : ℝ → ℝ) (K₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    StronglyMeasurable[rescaledFiltration N 𝒢 t]
      (fun om ↦ rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
        rescaledCovIntegralBox lam N φ K₀ Z' E' t om) := by
  intro 𝒢
  have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  have heq : (fun om ↦ rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
        rescaledCovIntegralBox lam N φ K₀ Z' E' t om) =
      fun om ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        ∑ y ∈ DiscreteHeat.latticeBox L,
          (φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ))) *
            microscopicBracketMartingale α lam N Z' D' E' x y ((N : ℝ) ^ 2 * t) om := by
    ext om
    rw [rescaledHeatMartBox_def, rescaledCovIntegralBox_def]
    simp_rw [microscopicBracketMartingale_def]
    rw [mul_pow, inv_pow,
      sq (∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2), _),
      Finset.sum_mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [mul_sub]
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [heq]
  exact StronglyMeasurable.const_mul
    (Finset.stronglyMeasurable_fun_sum _ fun x _ ↦
      Finset.stronglyMeasurable_fun_sum _ fun y _ ↦ (hU.B'_sm _ htN x y).const_mul _) _

lemma rescaledHeatMartBox_diff_isAeMartingaleOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ}
    {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (φ : ℝ → ℝ) (K₀ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hεT : ε ≤ T) :
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    IsAeMartingaleOn μ (rescaledFiltration N 𝒢) ε T
      (fun t om ↦ rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' ε om) := by
  intro 𝒢
  let ℋ := rescaledFiltration N 𝒢
  have hM := rescaledHeatMartBox_memLp_and_martingale hU φ K₀
  have hε : ε ∈ Icc (0 : ℝ) T := ⟨hε0, hεT⟩
  have hMε_int : Integrable (rescaledHeatMartBox α N φ K₀ Z' D' ε) μ :=
    (hM.1 ε hε).integrable one_le_two
  have hMε_sm : StronglyMeasurable[ℋ ε] (rescaledHeatMartBox α N φ K₀ Z' D' ε) :=
    rescaledHeatMartBox_stronglyMeasurable hU φ K₀ hε
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε0.trans ht.1, ht.2⟩
    exact ((hM.1 t ht0).integrable one_le_two).sub hMε_int
  · have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε0.trans ht.1, ht.2⟩
    have hMt_sm := rescaledHeatMartBox_stronglyMeasurable hU φ K₀ ht0
    exact ⟨_, (hMt_sm.sub (hMε_sm.mono (ℋ.mono ht.1))).measurable, EventuallyEq.rfl⟩
  · have hs0 : s ∈ Icc (0 : ℝ) T := ⟨hε0.trans hs.1, hs.2⟩
    have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε0.trans ht.1, ht.2⟩
    have hMt_int : Integrable (rescaledHeatMartBox α N φ K₀ Z' D' t) μ :=
      (hM.1 t ht0).integrable one_le_two
    have hsub := condExp_sub hMt_int hMε_int (ℋ s)
    have hce1 := hM.2.2.2 s hs0 t ht0 hst
    have hce2 : μ[rescaledHeatMartBox α N φ K₀ Z' D' ε | ℋ s] =
        rescaledHeatMartBox α N φ K₀ Z' D' ε :=
      condExp_of_stronglyMeasurable (ℋ.le s) (hMε_sm.mono (ℋ.mono hs.1)) hMε_int
    filter_upwards [hsub, hce1] with om h1 h2
    have h1' : (μ[fun om ↦ rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' ε om | ℋ s]) om =
        (μ[rescaledHeatMartBox α N φ K₀ Z' D' t | ℋ s]) om -
          (μ[rescaledHeatMartBox α N φ K₀ Z' D' ε | ℋ s]) om := h1
    rw [h1', hce2, h2]

lemma rescaledQuadBox_diff_isAeMartingaleOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ}
    {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (φ : ℝ → ℝ) (K₀ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hεT : ε ≤ T) :
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    IsAeMartingaleOn μ (rescaledFiltration N 𝒢) ε T
      (fun t om ↦
        (rescaledHeatMartBox α N φ K₀ Z' D' t om -
          rescaledHeatMartBox α N φ K₀ Z' D' ε om) ^ 2 -
        (rescaledCovIntegralBox lam N φ K₀ Z' E' t om -
          rescaledCovIntegralBox lam N φ K₀ Z' E' ε om)) := by
  intro 𝒢
  let ℋ := rescaledFiltration N 𝒢
  let M : ℝ → Ω → ℝ := rescaledHeatMartBox α N φ K₀ Z' D'
  let A : ℝ → Ω → ℝ := rescaledCovIntegralBox lam N φ K₀ Z' E'
  let Q : ℝ → Ω → ℝ := fun t om ↦ M t om ^ 2 - A t om
  have hM := rescaledHeatMartBox_memLp_and_martingale hU φ K₀
  have hQ := rescaledQuadBox_isAeMartingaleOn hU φ K₀
  have hε : ε ∈ Icc (0 : ℝ) T := ⟨hε0, hεT⟩
  have hMε_lp2 : MemLp (M ε) 2 μ := hM.1 ε hε
  have hMε_sq_int : Integrable (fun om ↦ M ε om ^ 2) μ := hMε_lp2.integrable_sq
  have hMε_sm : StronglyMeasurable[ℋ ε] (M ε) :=
    rescaledHeatMartBox_stronglyMeasurable hU φ K₀ hε
  have hQε_int : Integrable (Q ε) μ := hQ.1 ε hε
  have hQε_sm : StronglyMeasurable[ℋ ε] (Q ε) :=
    rescaledQuadBox_stronglyMeasurable hU φ K₀ hε
  have heq : (fun t om ↦ (M t om - M ε om) ^ 2 - (A t om - A ε om)) =
      fun t om ↦ (Q t om - Q ε om) - 2 * (M ε om * M t om) + 2 * (M ε om ^ 2) := by
    ext t om; dsimp only [Q]; ring
  rw [heq]
  have hprod_int : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun om ↦ M ε om * M t om) μ :=
    fun t ht ↦ hMε_lp2.integrable_mul (hM.1 t ht)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε0.trans ht.1, ht.2⟩
    exact (((hQ.1 t ht0).sub hQε_int).sub ((hprod_int t ht0).const_mul 2)).add
      (hMε_sq_int.const_mul 2)
  · have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε0.trans ht.1, ht.2⟩
    have hQt_sm := rescaledQuadBox_stronglyMeasurable hU φ K₀ ht0
    have hMt_sm := rescaledHeatMartBox_stronglyMeasurable hU φ K₀ ht0
    have hMε_t : StronglyMeasurable[ℋ t] (M ε) := hMε_sm.mono (ℋ.mono ht.1)
    have hQε_t : StronglyMeasurable[ℋ t] (Q ε) := hQε_sm.mono (ℋ.mono ht.1)
    refine ⟨_, (((hQt_sm.sub hQε_t).sub ((hMε_t.mul hMt_sm).const_mul 2)).add
      ((hMε_t.pow 2).const_mul 2)).measurable, EventuallyEq.rfl⟩
  · have hs0 : s ∈ Icc (0 : ℝ) T := ⟨hε0.trans hs.1, hs.2⟩
    have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε0.trans ht.1, ht.2⟩
    have hQt_int : Integrable (Q t) μ := hQ.1 t ht0
    have hMt_int : Integrable (M t) μ := (hM.1 t ht0).integrable one_le_two
    have hMε_s : StronglyMeasurable[ℋ s] (M ε) := hMε_sm.mono (ℋ.mono hs.1)
    have hQε_s : StronglyMeasurable[ℋ s] (Q ε) := hQε_sm.mono (ℋ.mono hs.1)
    have hce_add := condExp_add
      ((hQt_int.sub hQε_int).sub ((hprod_int t ht0).const_mul 2)) (hMε_sq_int.const_mul 2)
      (ℋ s)
    have hce_sub1 := condExp_sub (hQt_int.sub hQε_int) ((hprod_int t ht0).const_mul 2) (ℋ s)
    have hce_sub2 := condExp_sub hQt_int hQε_int (ℋ s)
    have hce_smul := condExp_smul (μ := μ) (2 : ℝ) (fun om ↦ M ε om * M t om) (ℋ s)
    have hce_mul := condExp_mul_of_stronglyMeasurable_left hMε_s (hprod_int t ht0) hMt_int
    have hce_Q := hQ.2.2 s hs0 t ht0 hst
    have hce_M := hM.2.2.2 s hs0 t ht0 hst
    have hce_Qε : μ[Q ε | ℋ s] = Q ε :=
      condExp_of_stronglyMeasurable (ℋ.le s) hQε_s hQε_int
    have hce_Mε2 : μ[fun om ↦ 2 * M ε om ^ 2 | ℋ s] = fun om ↦ 2 * M ε om ^ 2 :=
      condExp_of_stronglyMeasurable (ℋ.le s) ((hMε_s.pow 2).const_mul 2)
        (hMε_sq_int.const_mul 2)
    filter_upwards [hce_add, hce_sub1, hce_sub2, hce_smul, hce_mul, hce_Q, hce_M] with
      om ha hs1 hs2 hsm hm hq hme
    have hha : (μ[fun om' ↦ (Q t om' - Q ε om') - 2 * (M ε om' * M t om') +
        2 * M ε om' ^ 2 | ℋ s]) om =
        (μ[fun om' ↦ Q t om' - Q ε om' - 2 * (M ε om' * M t om') | ℋ s]) om +
          (μ[fun om' ↦ 2 * M ε om' ^ 2 | ℋ s]) om := ha
    have hhs1 : (μ[fun om' ↦ Q t om' - Q ε om' - 2 * (M ε om' * M t om') | ℋ s]) om =
        (μ[fun om' ↦ Q t om' - Q ε om' | ℋ s]) om -
          (μ[(2 : ℝ) • fun om' ↦ M ε om' * M t om' | ℋ s]) om := hs1
    have hhs2 : (μ[fun om' ↦ Q t om' - Q ε om' | ℋ s]) om =
        (μ[Q t | ℋ s]) om - (μ[Q ε | ℋ s]) om := hs2
    have hhm : (μ[fun om' ↦ M ε om' * M t om' | ℋ s]) om =
        M ε om * (μ[M t | ℋ s]) om := hm
    rw [hha, hhs1, hhs2, hce_Qε, hce_Mε2, hsm]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hhm, hq, hme]

end PosShiftedMartingales

section PosLinearMartingaleProximity

private lemma aemeasurable_Z'_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (x : ℤ) :
    AEMeasurable (fun om ↦ Z' ((N : ℝ) ^ 2 * r) x om) μ := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) hr.1, mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩
  exact ((hU.Z'_sm _ hrN x).measurable.mono (𝒢.le _) le_rfl).aemeasurable

private lemma abs_sum_latticeBox_L2_le_of_mem_pos
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} (hN : 1 ≤ N) {K₀ C : ℝ} (hK₀ : 1 ≤ K₀) (hC : 0 ≤ C)
    {u : ℤ → Ω → ℝ}
    (hum : ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      AEMeasurable (u x) μ)
    (hu2 : ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      Integrable (fun om ↦ |u x om| ^ 2) μ ∧ ∫ om, |u x om| ^ 2 ∂μ ≤ C) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    AEMeasurable (fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) μ ∧
    Integrable (fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 2) μ ∧
    ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 2 ∂μ ≤
      ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C := by
  intro L
  let v : ℤ → Ω → ℝ := fun x om ↦
    if x ∈ DiscreteHeat.latticeBox L then u x om else 0
  have hvm : ∀ x : ℤ, AEMeasurable (v x) μ := fun x ↦ by
    by_cases hx : x ∈ DiscreteHeat.latticeBox L
    · simp only [v, hx, ↓reduceIte]; exact hum x hx
    · simp only [v, hx, ↓reduceIte]; exact aemeasurable_const
  have hv2 : ∀ x : ℤ, Integrable (fun om ↦ |v x om| ^ 2) μ ∧
      ∫ om, |v x om| ^ 2 ∂μ ≤ C := fun x ↦ by
    by_cases hx : x ∈ DiscreteHeat.latticeBox L
    · simp only [v, hx, ↓reduceIte]; exact hu2 x hx
    · simp only [v, hx, ↓reduceIte, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact ⟨integrable_zero _ _ μ, by simpa using hC⟩
  have hv := abs_sum_latticeBox_L2_le hN hK₀ hC hvm hv2
  have heq : (fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox L, |v x om|) =
      fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox L, |u x om| := by
    ext om; refine Finset.sum_congr rfl fun x hx ↦ ?_; simp only [v, hx, ↓reduceIte]
  have heq2 : (fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, |v x om|) ^ 2) =
      fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 2 := by
    ext om; rw [congr_fun heq om]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [L, heq] using hv.1.aemeasurable
  · simpa only [L, heq2] using hv.2.1
  · simpa only [L, heq2] using hv.2.2

lemma tendsto_shePosLinearMartingale_sub_rescaledHeatMartBox_diff_L2
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    {ε : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (hErr : HasMicroscopicErrorVanishingOn ε T P D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    (N₀ : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      (∀ z : ℝ, K₀ ≤ |z| → φ z = 0 ∧ deriv (deriv φ) z = 0) ∧
      ∀ t ∈ Icc ε T,
        Tendsto (fun N : ℕ ↦ ∫ om,
          (shePosLinearMartingale α ε
              (patchedNarrowTimeInterpUpgraded hT (Z' N) N₀ N) φ t om -
            (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
              rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om)) ^ 2 ∂P N)
          atTop (𝓝 0) := by
  obtain ⟨K₀, C₃, hK₀, hC₃, hout₂, hderiv2⟩ :=
    abs_lineSpatialPairing_deriv2_sub_discreteLaplacian_le hφ hsupp
  obtain ⟨_, C₀, C₁, C₂, _, _, hC₀, hC₁, hC₂, _, _, hda, hbd, h0lip, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨C_val, C_sp, C_tm, hCval, _, hCtm, hZ'_L2⟩ :=
    narrowWedge_Z'_L2_bounds hα hT hSemi hMom Good Z' D' E' hU_ev hε hεT hK₀
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  have hsupp2 : HasCompactSupport (deriv (deriv φ)) := (hsupp.deriv).deriv
  refine ⟨K₀, hK₀, hout₂, fun t ht ↦ ?_⟩
  have hdrift := tendsto_pos_upgraded_drift_L2_zero hT hMom hε hεT hErr hCD
    Good Z' D' E' hU_ev hφ hsupp ht
  let C_grid : ℝ := 2 * C_val + 8 * C_tm
  let A_lin : ℝ := (2 * C₁ * (2 * K₀ + 7)) ^ 2 * C_grid
  let B_lin : ℝ := (C₀ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm)
  let A_lap : ℝ := (|α| / 2 * (T - ε)) ^ 2 * (2 * ((3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid +
    (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm)))
  have hA_lin : 0 ≤ A_lin := by dsimp only [A_lin, C_grid]; positivity
  have hB_lin : 0 ≤ B_lin := by dsimp only [B_lin]; positivity
  have hA_lap : 0 ≤ A_lap := by dsimp only [A_lap, C_grid]; positivity
  obtain ⟨κ₂, hκ₂, C₂', hC₂', hM4_ev⟩ := hMom 2 (by omega)
  let C_p4 : ℝ := C₂' * ((ε / 2) ^ 2)⁻¹ * Real.exp (4 * κ₂ * (K₀ + 3))
  have hCp4 : 0 ≤ C_p4 := by dsimp only [C_p4]; positivity
  let N_thr : ℕ := max N₀ (Nat.ceil (2 * T / ε))
  have h_pt : ∀ᶠ N : ℕ in atTop,
      Integrable (fun om ↦
        (shePosLinearMartingale α ε
            (patchedNarrowTimeInterpUpgraded hT (Z' N) N₀ N) φ t om -
          (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
            rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om)) ^ 2) (P N) ∧
      ∫ om, (shePosLinearMartingale α ε
            (patchedNarrowTimeInterpUpgraded hT (Z' N) N₀ N) φ t om -
          (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
            rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om)) ^ 2 ∂P N ≤
        4 * (2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
        4 * (2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
        4 * (A_lap * (((N : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
        4 * ∫ om, |∫ r in ε..t,
          microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2 ∂P N := by
    filter_upwards [eventually_ge_atTop N_thr, hU_ev, hZ'_L2, hM4_ev] with
      N hNthr ⟨hN, hU⟩ ⟨_, h_val, _, h_tm⟩ hM4
    have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hNthr
    have hN_ceil : 2 * T / ε ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hNthr)
    have haN_half : posStartTime T N ≤ ε / 2 := posStartTime_le_half hT hε hN_ceil
    have hstep_half : (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2 :=
      posTimeStep_le_half hT hε hN_ceil
    have haN_le_ε : posStartTime T N ≤ ε := haN_half.trans (by linarith)
    have haN_pos := posStartTime_pos hT N
    have haN_lt := posStartTime_lt hT N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    let Z'c : Ω N → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
      patchedNarrowTimeInterpUpgraded hT (Z' N) N₀ N
    have hZ'c_eq : ∀ om (r : Icc ε T),
        Z'c om ⟨r.1, hε.trans_le r.2.1, r.2.2⟩ =
          spatialLinearInterp N (posUpgradedGridVal T N (Z' N) r.1 · om) := fun om r ↦ by
      dsimp only [Z'c]
      rw [patchedNarrowTimeInterpUpgraded_def, ite_eq_left hN₀]
      exact piecewiseTimeInterpPos_spatialLinearInterp_eq_gridVal hT hN (Z' N) om
        ⟨r.1, hε.trans_le r.2.1, r.2.2⟩ (haN_le_ε.trans r.2.1)
    have hZ'c_m : Measurable Z'c := measurable_patchedNarrowTimeInterp_upgraded hT hU N₀
    have hm_grid_pt : ∀ (s : Icc ε T) (x : ℤ),
        AEMeasurable (fun om ↦ posUpgradedGridVal T N (Z' N) s.1 x om) (P N) := fun s x ↦
      Finset.aemeasurable_fun_sum _ fun k _ ↦ by
        have hk := timeGridPt_mem_Icc haN_lt.le (by omega : 1 ≤ N ^ 3 + 1)
          (Nat.le_of_lt_succ k.2)
        exact (aemeasurable_Z'_of_upgraded hU ⟨haN_pos.le.trans hk.1, hk.2⟩ x).const_mul _
    have hlin_pt : ∀ (s : Icc ε T),
        Integrable (fun om ↦
          (lineSpatialPairing (Z'c om ⟨s.1, hε.trans_le s.2.1, s.2.2⟩) φ -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * s.1) x om) ^ 2) (P N) ∧
        ∫ om, (lineSpatialPairing (Z'c om ⟨s.1, hε.trans_le s.2.1, s.2.2⟩) φ -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * s.1) x om) ^ 2 ∂P N ≤
          2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ))) := fun s ↦ by
      have hs0 : s.1 ∈ Icc (0 : ℝ) T := ⟨hε.le.trans s.2.1, s.2.2⟩
      let f₁ : Ω N → ℝ := fun om ↦
        lineSpatialPairing (Z'c om ⟨s.1, hε.trans_le s.2.1, s.2.2⟩) φ -
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * s.1) x om
      have hm_f1 : AEMeasurable f₁ (P N) := by
        dsimp only [f₁]
        exact (((continuous_lineSpatialPairing_eval
            (⟨s.1, hε.trans_le s.2.1, s.2.2⟩ : Ioc (0 : ℝ) T)
            hφ.continuous hsupp).measurable.comp hZ'c_m).aemeasurable).sub
          ((Finset.aemeasurable_fun_sum _ fun x _ ↦
            (aemeasurable_Z'_of_upgraded hU hs0 x).const_mul _).const_mul _)
      have hgrid_bd := abs_sum_latticeBox_L2_le_of_mem_pos hN hK₀ (by positivity : 0 ≤ C_grid)
        (fun x _ ↦ hm_grid_pt s x)
        (fun x hx ↦ posUpgradedGridVal_L2_le hT hN hU hε hCval hCtm x haN_half hstep_half
          (h_val · · x hx) (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) s.2)
      have hdiff_bd := abs_sum_latticeBox_L2_le_of_mem_pos hN hK₀
        (by positivity : 0 ≤ 4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))
        (fun x _ ↦ (hm_grid_pt s x).sub (aemeasurable_Z'_of_upgraded hU hs0 x))
        (fun x hx ↦ posZ'Grid_sub_Z'_L2_le hT hN hU hε hCtm x haN_half hstep_half
          (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) s.2)
      let c₁ : ℝ := 2 * C₁ * ((N : ℝ) ^ 2)⁻¹
      let c₂ : ℝ := C₀ * (N : ℝ)⁻¹
      have hpt : ∀ om : Ω N, f₁ om ^ 2 ≤
          2 * (c₁ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om|) ^ 2) +
          2 * (c₂ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om -
              Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2) := fun om ↦ by
        have hsli := abs_lineSpatialPairing_spatialLinearInterp_sub_le hK₀ hC₁ hφ.continuous
          (fun z hz ↦ (hout₂ z hz).1) h0lip hN (posUpgradedGridVal T N (Z' N) s.1 · om)
        rw [← hZ'c_eq om s] at hsli
        have hsum_bd : |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) *
                (posUpgradedGridVal T N (Z' N) s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om)| ≤
            c₂ * ∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
          dsimp only [c₂]; rw [mul_comm C₀ (N : ℝ)⁻¹, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (inv_nonneg.mpr hN_pos.le)
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hbd _).1) (abs_nonneg _)
        have hsplit : f₁ om =
            (lineSpatialPairing (Z'c om ⟨s.1, hε.trans_le s.2.1, s.2.2⟩) φ - (N : ℝ)⁻¹ *
              ∑ x ∈ DiscreteHeat.latticeBox L,
                φ ((x : ℝ) / (N : ℝ)) * posUpgradedGridVal T N (Z' N) s.1 x om) +
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) *
              (posUpgradedGridVal T N (Z' N) s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om) := by
          dsimp only [f₁]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]; ring
        have htri : |f₁ om| ≤ c₁ * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) s.1 x om|) +
            c₂ * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|) := by
          rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hsli hsum_bd)
        have hpow := (sq_abs (f₁ om)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) htri 2)
        let u₁ : ℝ := c₁ * ∑ x ∈ DiscreteHeat.latticeBox L,
          |posUpgradedGridVal T N (Z' N) s.1 x om|
        let u₂ : ℝ := c₂ * ∑ x ∈ DiscreteHeat.latticeBox L,
          |posUpgradedGridVal T N (Z' N) s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|
        have hid : 2 * u₁ ^ 2 + 2 * u₂ ^ 2 - (u₁ + u₂) ^ 2 = (u₁ - u₂) ^ 2 := by ring
        linarith only [hpow, sq_nonneg (u₁ - u₂), hid]
      have hmaj : Integrable (fun om ↦
          2 * (c₁ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om|) ^ 2) +
          2 * (c₂ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om -
              Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2)) (P N) :=
        ((hgrid_bd.2.1.const_mul _).const_mul 2).add
          ((hdiff_bd.2.1.const_mul _).const_mul 2)
      have hint : Integrable (fun om ↦ f₁ om ^ 2) (P N) :=
        hmaj.mono' (hm_f1.pow_const 2).aestronglyMeasurable (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
      have h1i : Integrable (fun om ↦ 2 * (c₁ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om|) ^ 2)) (P N) :=
        (hgrid_bd.2.1.const_mul (c₁ ^ 2)).const_mul 2
      have h2i : Integrable (fun om ↦ 2 * (c₂ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2))
            (P N) :=
        (hdiff_bd.2.1.const_mul (c₂ ^ 2)).const_mul 2
      have h_add : ∫ om, (2 * (c₁ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om|) ^ 2) +
          2 * (c₂ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om -
              Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2)) ∂P N =
          2 * (c₁ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om|) ^ 2 ∂P N) +
          2 * (c₂ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om -
              Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2 ∂P N) := by
        rw [integral_add h1i h2i, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul]
      have h_mono := (integral_mono hint hmaj hpt).trans_eq h_add
      refine ⟨hint, h_mono.trans ?_⟩
      have h1_le : c₁ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om|) ^ 2 ∂P N ≤
          c₁ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_grid) :=
        mul_le_mul_of_nonneg_left hgrid_bd.2.2 (by positivity)
      have hc1 : c₁ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_grid) =
          A_lin * ((N : ℝ) ^ 2)⁻¹ := by dsimp only [c₁, A_lin]; field_simp [hN_pos.ne']
      have h2' : c₂ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
            |posUpgradedGridVal T N (Z' N) s.1 x om -
              Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2 ∂P N ≤
          c₂ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 *
            (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hdiff_bd.2.2 (by positivity)
      have hc2 : c₂ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 *
            (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))) =
          B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        dsimp only [c₂, B_lin]; field_simp [hN_pos.ne']
      linarith only [h1_le, hc1, h2', hc2]
    let F_lap : ℝ → Ω N → ℝ := fun r om ↦
      (if hr : r ∈ Icc ε T then
        lineSpatialPairing (Z'c om ⟨r, hε.trans_le hr.1, hr.2⟩) (deriv (deriv φ)) else 0) -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
          Z' N ((N : ℝ) ^ 2 * r) x om
    have hFlap_jm : Measurable (fun p : Icc ε T × Ω N ↦ F_lap p.1.1 p.2) := by
      have h_eq : (fun p : Icc ε T × Ω N ↦ F_lap p.1.1 p.2) =
          fun p : Icc ε T × Ω N ↦
            lineSpatialPairing
              (piecewiseTimeInterpPos haN_pos haN_lt (N ^ 3 + 1)
                (fun k ↦ spatialLinearInterp N
                  (Z' N ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · p.2))
                ⟨p.1.1, hε.trans_le p.1.2.1, p.1.2.2⟩)
              (deriv (deriv φ)) -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              ((N : ℝ) ^ 2 *
                DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2 := by
        ext ⟨r, om⟩
        dsimp only [F_lap, Z'c]
        rw [dite_eq_left r.2, patchedNarrowTimeInterpUpgraded_def, ite_eq_left hN₀]
      rw [h_eq]
      have hm1 := lineSpatialPairing_pos_joint_measurable hT hN hU (deriv (deriv φ))
        h2.continuous hsupp2 hε hεT.le haN_le_ε
      have hscale : Measurable (fun p : Icc ε T × Ω N ↦
          ((⟨(N : ℝ) ^ 2 * p.1.1, mul_nonneg (sq_nonneg _) (hε.le.trans p.1.2.1),
            mul_le_mul_of_nonneg_left p.1.2.2 (sq_nonneg _)⟩ :
            Icc (0 : ℝ) ((N : ℝ) ^ 2 * T)), p.2)) := by
        have hc : Continuous (fun r : Icc ε T ↦
            (⟨(N : ℝ) ^ 2 * r.1, mul_nonneg (sq_nonneg _) (hε.le.trans r.2.1),
              mul_le_mul_of_nonneg_left r.2.2 (sq_nonneg _)⟩ :
              Icc (0 : ℝ) ((N : ℝ) ^ 2 * T))) :=
          (continuous_const.mul continuous_subtype_val).subtype_mk _
        exact (hc.measurable.comp measurable_fst).prodMk measurable_snd
      have hm2_x : ∀ x : ℤ, Measurable (fun p : Icc ε T × Ω N ↦
          ((N : ℝ) ^ 2 *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2) := fun x ↦ by
        have hcomp : Measurable (fun p : Icc ε T × Ω N ↦ Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2) :=
          (jointMeasurable_Z'_of_upgraded hU (mul_nonneg (sq_nonneg _) hT.le)
            le_rfl le_rfl x).comp hscale
        exact hcomp.const_mul _
      have hm2 : Measurable (fun p : Icc ε T × Ω N ↦
          (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 *
              DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
              Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2) :=
        (Finset.measurable_fun_sum _ fun x _ ↦ hm2_x x).const_mul _
      exact hm1.sub hm2
    have hFlap_cad : ∀ om, IsCadlag (fun r : Icc ε T ↦ F_lap r.1 om) := fun om ↦ by
      have heq : (fun r : Icc ε T ↦ F_lap r.1 om) =
          fun r : Icc ε T ↦
            lineSpatialPairing
              (piecewiseTimeInterpPos haN_pos haN_lt (N ^ 3 + 1)
                (fun k ↦ spatialLinearInterp N
                  (Z' N ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
                ⟨r.1, hε.trans_le r.2.1, r.2.2⟩)
              (deriv (deriv φ)) -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              ((N : ℝ) ^ 2 *
                DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                Z' N ((N : ℝ) ^ 2 * r.1) x om := by
        ext r; dsimp only [F_lap, Z'c]
        rw [dite_eq_left r.2, patchedNarrowTimeInterpUpgraded_def, ite_eq_left hN₀]
      rw [heq]
      refine (lineSpatialPairing_pos_cadlag_grid hT (Z' N) _ h2.continuous hsupp2
        hε hεT.le haN_le_ε om).sub ?_
      exact isCadlag_const_mul _ (isCadlag_finset_sum _ fun x _ ↦
        isCadlag_const_mul _ (isCadlag_restrict_Icc (Icc_subset_Icc hε.le le_rfl)
          (fun r ↦ Z' N ((N : ℝ) ^ 2 * r) x om)
          (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl
            (fun u ↦ Z' N u x om) (hU.Z'_cad om x))))
    have hFlap_L2 : ∀ r ∈ Icc ε T,
        Integrable (fun om ↦ |F_lap r om| ^ 2) (P N) ∧
        ∫ om, |F_lap r om| ^ 2 ∂P N ≤
          2 * ((3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid * ((N : ℝ) ^ 2)⁻¹ +
            (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))) :=
      fun r hr ↦ by
        have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hε.le.trans hr.1, hr.2⟩
        have hm_F : AEMeasurable (F_lap r) (P N) :=
          (hFlap_jm.comp
            ((measurable_const (a := (⟨r, hr⟩ : Icc ε T))).prodMk measurable_id)).aemeasurable
        have hgrid_bd := abs_sum_latticeBox_L2_le_of_mem_pos hN hK₀ (by positivity : 0 ≤ C_grid)
          (fun x _ ↦ hm_grid_pt ⟨r, hr⟩ x)
          (fun x hx ↦ posUpgradedGridVal_L2_le hT hN hU hε hCval hCtm x haN_half hstep_half
            (h_val · · x hx) (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) hr)
        have hdiff_bd := abs_sum_latticeBox_L2_le_of_mem_pos hN hK₀
          (by positivity : 0 ≤ 4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))
          (fun x _ ↦ (hm_grid_pt ⟨r, hr⟩ x).sub (aemeasurable_Z'_of_upgraded hU hr0 x))
          (fun x hx ↦ posZ'Grid_sub_Z'_L2_le hT hN hU hε hCtm x haN_half hstep_half
            (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) hr)
        let c₃ : ℝ := 3 * C₃ * ((N : ℝ) ^ 2)⁻¹
        let c₄ : ℝ := 2 * C₂ * (N : ℝ)⁻¹
        have hpt : ∀ om : Ω N, |F_lap r om| ^ 2 ≤
            2 * (c₃ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om|) ^ 2) +
            2 * (c₄ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om -
                Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2) := fun om ↦ by
          have hd2 := hderiv2 hN (posUpgradedGridVal T N (Z' N) r · om)
          rw [← hZ'c_eq om ⟨r, hr⟩] at hd2
          have hsum2 : |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                ((N : ℝ) ^ 2 *
                  DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                  (posUpgradedGridVal T N (Z' N) r x om -
                    Z' N ((N : ℝ) ^ 2 * r) x om)| ≤
              c₄ * ∑ x ∈ DiscreteHeat.latticeBox L,
                |posUpgradedGridVal T N (Z' N) r x om - Z' N ((N : ℝ) ^ 2 * r) x om| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
            dsimp only [c₄]; rw [mul_comm (2 * C₂) (N : ℝ)⁻¹, mul_assoc]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
              (inv_nonneg.mpr hN_pos.le)
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (discreteLaplacian_phi_abs_le hC₂ (fun z ↦ ⟨(hda z).1, (hda z).2.1⟩)
                (fun z ↦ (hbd z).2.2.1) hN x)
              (abs_nonneg _)
          have hsplit : F_lap r om =
              (lineSpatialPairing (Z'c om ⟨r, hε.trans_le hr.1, hr.2⟩) (deriv (deriv φ)) -
                (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                  ((N : ℝ) ^ 2 *
                    DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                    posUpgradedGridVal T N (Z' N) r x om) +
              (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                ((N : ℝ) ^ 2 *
                  DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                  (posUpgradedGridVal T N (Z' N) r x om - Z' N ((N : ℝ) ^ 2 * r) x om) := by
            dsimp only [F_lap]; rw [dite_eq_left hr]
            simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]; ring
          have htri : |F_lap r om| ≤ c₃ * (∑ x ∈ DiscreteHeat.latticeBox L,
                |posUpgradedGridVal T N (Z' N) r x om|) +
              c₄ * (∑ x ∈ DiscreteHeat.latticeBox L,
                |posUpgradedGridVal T N (Z' N) r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) := by
            rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hd2 hsum2)
          have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 2
          have h2ab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
            have hid : 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 = (a - b) ^ 2 := by ring
            linarith only [sq_nonneg (a - b), hid]
          exact hpow.trans ((h2ab _ _).trans_eq (by ring))
        have hmaj : Integrable (fun om ↦
            2 * (c₃ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om|) ^ 2) +
            2 * (c₄ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2))
              (P N) :=
          ((hgrid_bd.2.1.const_mul _).const_mul 2).add
            ((hdiff_bd.2.1.const_mul _).const_mul 2)
        have hint : Integrable (fun om ↦ |F_lap r om| ^ 2) (P N) :=
          hmaj.mono' ((continuous_abs.measurable.comp_aemeasurable hm_F).pow_const 2
            ).aestronglyMeasurable (.of_forall fun om ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
        have h1i : Integrable (fun om ↦ 2 * (c₃ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om|) ^ 2)) (P N) :=
          (hgrid_bd.2.1.const_mul (c₃ ^ 2)).const_mul 2
        have h2i : Integrable (fun om ↦ 2 * (c₄ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om -
                Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2)) (P N) :=
          (hdiff_bd.2.1.const_mul (c₄ ^ 2)).const_mul 2
        have h_add : ∫ om, (2 * (c₃ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om|) ^ 2) +
            2 * (c₄ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om -
                Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2)) ∂P N =
            2 * (c₃ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om|) ^ 2 ∂P N) +
            2 * (c₄ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om -
                Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2 ∂P N) := by
          rw [integral_add h1i h2i, integral_const_mul, integral_const_mul,
            integral_const_mul, integral_const_mul]
        have h_mono := (integral_mono hint hmaj hpt).trans_eq h_add
        refine ⟨hint, h_mono.trans ?_⟩
        have h1_le : c₃ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om|) ^ 2 ∂P N ≤
            (3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid * ((N : ℝ) ^ 2)⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left hgrid_bd.2.2 (by positivity : 0 ≤ c₃ ^ 2)
          have heq : c₃ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_grid) =
              (3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid * ((N : ℝ) ^ 2)⁻¹ := by
            dsimp only [c₃]; field_simp [hN_pos.ne']
          dsimp only [L] at h1
          exact h1.trans_eq heq
        have h2_le : c₄ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
              |posUpgradedGridVal T N (Z' N) r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2 ∂P N ≤
            (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left hdiff_bd.2.2 (by positivity : 0 ≤ c₄ ^ 2)
          have heq : c₄ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 *
                (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))) =
              (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
            dsimp only [c₄]; field_simp [hN_pos.ne']
          dsimp only [L] at h1
          exact h1.trans_eq heq
        dsimp only [L] at h1_le h2_le
        linarith only [h1_le, h2_le]
    have hlap_int := measurable_and_integral_intervalIntegral_sq_le hεT.le hFlap_jm hFlap_cad
      (by positivity) hFlap_L2 ht
    have hε_mem : ε ∈ Icc ε T := ⟨le_rfl, hεT.le⟩
    have ht_bd := hlin_pt ⟨t, ht⟩
    have hε_bd := hlin_pt ⟨ε, hε_mem⟩
    have hdrift_N : Integrable (fun om ↦ |∫ r in ε..t,
          microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2) (P N) := by
      have hZ'_p4 : ∀ r ∈ Icc (ε / 2) T, ∀ x : ℤ,
          |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
          Integrable (fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 4) (P N) ∧
          ∫ om, |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂P N ≤ C_p4 :=
        fun _ hr _ hx ↦
          pos_z_rpow4_bd_of_upgraded hN hU (half_pos hε) hK₀ hκ₂ hC₂' hM4 hr hx
      have hdr := driftPairing_L4_le_of_upgraded_on_Icc hN hCD hT hU hK₀ hC₀
        (fun z hz ↦ (hout₂ z hz).1) (fun z ↦ (hbd z).1)
        (half_pos hε).le (by linarith) hCp4 hZ'_p4 ht
      let Y : Ω N → ℝ := fun om ↦ ∫ r in ε..t,
        microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)
      have hmaj : Integrable (fun om ↦ 1 + |Y om| ^ 4) (P N) :=
        (integrable_const _).add hdr.2.1
      refine hmaj.mono' ((continuous_abs.measurable.comp_aemeasurable hdr.1).pow_const 2
        ).aestronglyMeasurable (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hid : 1 + |Y om| ^ 4 - |Y om| ^ 2 = (|Y om| ^ 2 - 1 / 2) ^ 2 + 3 / 4 := by ring
      linarith only [sq_nonneg (|Y om| ^ 2 - 1 / 2), hid]
    let D₁ : Ω N → ℝ := fun om ↦
      lineSpatialPairing (Z'c om ⟨t, hε.trans_le ht.1, ht.2⟩) φ -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * t) x om
    let D₂ : Ω N → ℝ := fun om ↦
      lineSpatialPairing (Z'c om ⟨ε, hε, hεT.le⟩) φ -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * ε) x om
    let D₃ : Ω N → ℝ := fun om ↦ (α / 2) * ∫ r in ε..t, F_lap r om
    let D₄ : Ω N → ℝ := fun om ↦ ∫ r in ε..t,
      microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)
    have hD_eq : ∀ om, shePosLinearMartingale α ε Z'c φ t om -
        (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
          rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om) =
        D₁ om - D₂ om - D₃ om + D₄ om := fun om ↦ by
      have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε.le.trans ht.1, ht.2⟩
      have hε0 : ε ∈ Icc (0 : ℝ) T := ⟨hε.le, hεT.le⟩
      have hdecomp_t := rescaledHeatMartBox_eq_discrete_decomp hN hU hK₀
        (fun z hz ↦ (hout₂ z hz).1) ht0 om
      have hdecomp_ε := rescaledHeatMartBox_eq_discrete_decomp hN hU hK₀
        (fun z hz ↦ (hout₂ z hz).1) hε0 om
      rw [shePosLinearMartingale_of_mem α ε Z'c φ ⟨hε, ht.1, ht.2⟩ om]
      have hii1 : IntervalIntegrable (fun r ↦
          lineSpatialPairing (if hr : r ∈ Ioc (0 : ℝ) T then Z'c om ⟨r, hr⟩ else 0)
            (deriv (deriv φ))) volume ε t := by
        have hcad_p := lineSpatialPairing_pos_cadlag_grid hT (N := N) (Z' N) _ h2.continuous
          hsupp2 hε hεT.le haN_le_ε om
        have hc_eq : (fun r : Icc ε T ↦ lineSpatialPairing
            (if hr : r.1 ∈ Ioc (0 : ℝ) T then Z'c om ⟨r.1, hr⟩ else 0)
              (deriv (deriv φ))) = fun r : Icc ε T ↦
            lineSpatialPairing
              (piecewiseTimeInterpPos haN_pos haN_lt (N ^ 3 + 1)
                (fun k ↦ spatialLinearInterp N
                  (Z' N ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
                ⟨r.1, hε.trans_le r.2.1, r.2.2⟩)
              (deriv (deriv φ)) := by
          ext r; dsimp only [Z'c]
          rw [dite_eq_left ⟨hε.trans_le r.2.1, r.2.2⟩, patchedNarrowTimeInterpUpgraded_def,
            ite_eq_left hN₀]
        rw [← hc_eq] at hcad_p
        exact DiscreteHeat.intervalIntegrable_of_isCadlag hcad_p hε_mem ht
      have hii2_all : IntervalIntegrable (fun r ↦ (N : ℝ)⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L,
          ((N : ℝ) ^ 2 *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' N ((N : ℝ) ^ 2 * r) x om) volume 0 T := by
        have hcad2 : IsCadlag (fun r : Icc (0 : ℝ) T ↦ (N : ℝ)⁻¹ *
            ∑ x ∈ DiscreteHeat.latticeBox L,
              ((N : ℝ) ^ 2 *
                DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                Z' N ((N : ℝ) ^ 2 * r.1) x om) :=
          isCadlag_const_mul _ (isCadlag_finset_sum _ fun x _ ↦
            isCadlag_const_mul _ (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl
              (fun u ↦ Z' N u x om) (hU.Z'_cad om x)))
        exact DiscreteHeat.intervalIntegrable_of_isCadlag hcad2
          ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
      have hii2_0ε : IntervalIntegrable (fun r ↦ (N : ℝ)⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L,
          ((N : ℝ) ^ 2 *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' N ((N : ℝ) ^ 2 * r) x om) volume 0 ε :=
        hii2_all.mono_set (by
          rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hε0.1]
          exact Icc_subset_Icc le_rfl hε0.2)
      have hii2_εt : IntervalIntegrable (fun r ↦ (N : ℝ)⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L,
          ((N : ℝ) ^ 2 *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' N ((N : ℝ) ^ 2 * r) x om) volume ε t :=
        hii2_all.mono_set (by
          rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ht.1]
          exact Icc_subset_Icc hε0.1 ht0.2)
      have hsplit_l : ∫ r in ε..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 *
              DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
              Z' N ((N : ℝ) ^ 2 * r) x om =
          (∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 *
              DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
              Z' N ((N : ℝ) ^ 2 * r) x om) -
          ∫ r in (0 : ℝ)..ε, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 *
              DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
              Z' N ((N : ℝ) ^ 2 * r) x om :=
        (intervalIntegral.integral_add_adjacent_intervals hii2_0ε hii2_εt).symm ▸ by ring
      have hii_dr : ∀ s ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun r ↦
          microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)) volume 0 s :=
        fun s hs ↦ by
          have hsN : (N : ℝ) ^ 2 * s ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
            ⟨mul_nonneg (sq_nonneg _) hs.1, mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)⟩
          have hS_trunc : ∀ x : ℤ, x ∉ DiscreteHeat.latticeBox L →
              φ ((x : ℝ) / (N : ℝ)) = 0 := fun x hx ↦
            phi_eq_zero_of_notMem_box (by linarith) (fun z hz ↦ (hout₂ z hz).1) hN hx
          have hN0 : N ≠ 0 := by omega
          have heq_d : (fun r ↦ microscopicDriftPairing N φ
                (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)) =
              fun r ↦ (N : ℝ) * ∑ x ∈ DiscreteHeat.latticeBox L,
                φ ((x : ℝ) / (N : ℝ)) * D' N ((N : ℝ) ^ 2 * r) x om := by
            ext r; rw [microscopicDriftPairing_def]; simp only [hN0, ↓reduceIte]
            rw [tsum_eq_sum (s := DiscreteHeat.latticeBox L) fun x hx ↦ by
              rw [hS_trunc x hx, zero_mul]]
          rw [heq_d]
          have hres_x : ∀ x : ℤ,
              IntervalIntegrable (fun u ↦ D' N u x om) volume 0 ((N : ℝ) ^ 2 * s) :=
            fun x ↦ by
              have hL_cad : IsCadlag (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦
                  (α / 2) * DiscreteHeat.discreteLaplacian (Z' N u.1 · om) x) := by
                simp only [DiscreteHeat.discreteLaplacian_def]
                exact isCadlag_const_mul (α / 2)
                  (((hU.Z'_cad om (x + 1)).add (hU.Z'_cad om (x - 1))).sub
                    (isCadlag_const_mul 2 (hU.Z'_cad om x)))
              have hiL : IntervalIntegrable
                  (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' N u · om) x)
                  volume 0 ((N : ℝ) ^ 2 * s) :=
                DiscreteHeat.intervalIntegrable_of_isCadlag
                  (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl hsN.2)
                    (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' N u · om) x) hL_cad)
                  ⟨le_rfl, hsN.1⟩ ⟨hsN.1, le_rfl⟩
              have hiSum := hU.drift_int om x ((N : ℝ) ^ 2 * s) hsN
              have heq_diff : (fun u ↦ D' N u x om) = fun u ↦
                  ((α / 2) * DiscreteHeat.discreteLaplacian (Z' N u · om) x + D' N u x om) -
                    (α / 2) * DiscreteHeat.discreteLaplacian (Z' N u · om) x := by ext u; ring
              rw [heq_diff]; exact hiSum.sub hiL
          have hsum_ii : IntervalIntegrable (∑ x ∈ DiscreteHeat.latticeBox L, fun r ↦
              φ ((x : ℝ) / (N : ℝ)) * D' N ((N : ℝ) ^ 2 * r) x om) volume 0 s :=
            IntervalIntegrable.sum _ fun x _ ↦ by
              have hcomp := (hres_x x).comp_mul_left (c := (N : ℝ) ^ 2)
              rw [zero_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_pos.ne')] at hcomp
              exact hcomp.const_mul _
          have hsum_ii' : IntervalIntegrable (fun r ↦
              ∑ x ∈ DiscreteHeat.latticeBox L,
                φ ((x : ℝ) / (N : ℝ)) * D' N ((N : ℝ) ^ 2 * r) x om) volume 0 s := by
            convert hsum_ii using 1; ext r; simp only [Finset.sum_apply]
          exact hsum_ii'.const_mul _
      have hii_dr_εt : IntervalIntegrable (fun r ↦
          microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)) volume ε t :=
        (hii_dr t ht0).mono_set (by
          rw [Set.uIcc_of_le ht0.1, Set.uIcc_of_le ht.1]
          exact Icc_subset_Icc hε0.1 le_rfl)
      have hsplit_d : ∫ r in ε..t,
            microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om) =
          (∫ r in (0 : ℝ)..t,
            microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)) -
          ∫ r in (0 : ℝ)..ε,
            microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om) :=
        (intervalIntegral.integral_add_adjacent_intervals (hii_dr ε hε0) hii_dr_εt).symm ▸
          by ring
      have hFlap_int : D₃ om = (α / 2) *
          ((∫ r in ε..t, lineSpatialPairing
            (if hr : r ∈ Ioc (0 : ℝ) T then Z'c om ⟨r, hr⟩ else 0) (deriv (deriv φ))) -
          ∫ r in ε..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 *
              DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
              Z' N ((N : ℝ) ^ 2 * r) x om) := by
        dsimp only [D₃, F_lap]
        rw [← intervalIntegral.integral_sub hii1 hii2_εt]
        congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hr
        have hrεT : r ∈ Icc ε T := ⟨hr.1, hr.2.trans ht.2⟩
        have hrioc : r ∈ Ioc (0 : ℝ) T := ⟨hε.trans_le hr.1, hr.2.trans ht.2⟩
        simp only [hrεT, hrioc, ↓reduceDIte]
      dsimp only [D₁, D₂, D₄]
      rw [hdecomp_t, hdecomp_ε, hFlap_int, hsplit_l, hsplit_d]
      ring
    have hD3_int : Integrable (fun om ↦ D₃ om ^ 2) (P N) := by
      have heq : (fun om ↦ D₃ om ^ 2) =
          fun om ↦ (α / 2) ^ 2 * (∫ r in ε..t, F_lap r om) ^ 2 := by
        ext om; dsimp only [D₃]; ring
      rw [heq]; exact hlap_int.2.1.const_mul _
    have hD4_int : Integrable (fun om ↦ D₄ om ^ 2) (P N) := by
      simpa only [sq_abs] using hdrift_N
    have hsq4 : ∀ a b c d : ℝ,
        (a - b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d ↦ by
      have hid : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a - b - c + d) ^ 2 =
          2 * (a + b) ^ 2 + 2 * (c + d) ^ 2 + (a - b + c - d) ^ 2 := by ring
      linarith only [sq_nonneg (a + b), sq_nonneg (c + d), sq_nonneg (a - b + c - d), hid]
    have hpt_bd : ∀ om, (shePosLinearMartingale α ε Z'c φ t om -
          (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
            rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om)) ^ 2 ≤
        4 * (D₁ om ^ 2 + D₂ om ^ 2 + D₃ om ^ 2 + D₄ om ^ 2) := fun om ↦ by
      rw [hD_eq om]; exact hsq4 _ _ _ _
    have hm_diff : AEMeasurable (fun om ↦
        shePosLinearMartingale α ε Z'c φ t om -
          (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
            rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om)) (P N) :=
      ((continuous_shePosLinearMartingale α ε hφ hsupp ⟨hε, ht.1, ht.2⟩).measurable.comp
        hZ'c_m).aemeasurable.sub
        (((rescaledHeatMartBox_memLp_and_martingale hU φ K₀).1 t
          ⟨hε.le.trans ht.1, ht.2⟩).aestronglyMeasurable.aemeasurable.sub
          ((rescaledHeatMartBox_memLp_and_martingale hU φ K₀).1 ε
            ⟨hε.le, hεT.le⟩).aestronglyMeasurable.aemeasurable)
    have hD1_int : Integrable (fun om ↦ D₁ om ^ 2) (P N) := ht_bd.1
    have hD2_int : Integrable (fun om ↦ D₂ om ^ 2) (P N) := hε_bd.1
    have hmaj : Integrable (fun om ↦
        4 * (D₁ om ^ 2 + D₂ om ^ 2 + D₃ om ^ 2 + D₄ om ^ 2)) (P N) :=
      (((hD1_int.add hD2_int).add hD3_int).add hD4_int).const_mul 4
    have hint : Integrable (fun om ↦ (shePosLinearMartingale α ε Z'c φ t om -
        (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
          rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om)) ^ 2) (P N) :=
      hmaj.mono' (hm_diff.pow_const 2).aestronglyMeasurable (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_bd om)
    have h_int_bd := integral_mono hint hmaj hpt_bd
    have h_cm : ∫ om, 4 * (D₁ om ^ 2 + D₂ om ^ 2 + D₃ om ^ 2 + D₄ om ^ 2) ∂P N =
        4 * ((∫ om, D₁ om ^ 2 ∂P N + ∫ om, D₂ om ^ 2 ∂P N) +
          ∫ om, D₃ om ^ 2 ∂P N + ∫ om, D₄ om ^ 2 ∂P N) := by
      rw [integral_const_mul, integral_add (μ := P N)
        (f := fun om ↦ D₁ om ^ 2 + D₂ om ^ 2 + D₃ om ^ 2) (g := fun om ↦ D₄ om ^ 2)
        ((hD1_int.add hD2_int).add hD3_int) hD4_int,
        integral_add (μ := P N)
          (f := fun om ↦ D₁ om ^ 2 + D₂ om ^ 2) (g := fun om ↦ D₃ om ^ 2)
          (hD1_int.add hD2_int) hD3_int,
        integral_add (μ := P N) (f := fun om ↦ D₁ om ^ 2) (g := fun om ↦ D₂ om ^ 2)
        hD1_int hD2_int]
    have hD3_bd : ∫ om, D₃ om ^ 2 ∂P N ≤
        A_lap * (((N : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
      have heq : (fun om ↦ D₃ om ^ 2) =
          fun om ↦ (α / 2) ^ 2 * (∫ r in ε..t, F_lap r om) ^ 2 := by
        ext om; dsimp only [D₃]; ring
      rw [heq, integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hlap_int.2.2 (sq_nonneg (α / 2))
      let x₁ : ℝ := (3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid
      let x₂ : ℝ := (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm)
      let a : ℝ := ((N : ℝ) ^ 2)⁻¹
      let b : ℝ := (N : ℝ) ^ (-(3 / 4 : ℝ))
      have hcross : x₁ * a + x₂ * b ≤ (x₁ + x₂) * (a + b) := by
        have hdiff : (x₁ + x₂) * (a + b) - (x₁ * a + x₂ * b) =
            x₁ * b + x₂ * a := by ring
        linarith only [mul_nonneg (by dsimp only [x₁]; positivity : 0 ≤ x₁)
          (by dsimp only [b]; positivity : 0 ≤ b),
          mul_nonneg (by dsimp only [x₂]; positivity : 0 ≤ x₂)
          (by dsimp only [a]; positivity : 0 ≤ a), hdiff]
      have hsq_eq : (α / 2) ^ 2 = (|α| / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
      have houter : (α / 2) ^ 2 * ((T - ε) ^ 2 * (2 * (x₁ * a + x₂ * b))) ≤
          (|α| / 2 * (T - ε)) ^ 2 * (2 * ((x₁ + x₂) * (a + b))) := by
        rw [hsq_eq, mul_pow]
        have hmul := mul_le_mul_of_nonneg_left hcross
          (by positivity : 0 ≤ (|α| / 2) ^ 2 * (T - ε) ^ 2 * 2)
        linarith only [hmul]
      exact h1.trans ((le_of_eq (by dsimp only [x₁, x₂, a, b]; ring)).trans
        (houter.trans_eq (by dsimp only [A_lap, x₁, x₂, a, b]; ring)))
    have hD4_eq : ∫ om, D₄ om ^ 2 ∂P N = ∫ om, |∫ r in ε..t,
        microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2 ∂P N :=
      integral_congr_ae (.of_forall fun om ↦ by dsimp only [D₄]; rw [sq_abs])
    refine ⟨hint, ?_⟩
    linarith only [h_int_bd, h_cm, ht_bd.2, hε_bd.2, hD3_bd, hD4_eq]
  have hinv2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hrp34 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      tendsto_natCast_atTop_atTop
  have h_rhs : Tendsto (fun N : ℕ ↦
      4 * (2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
      4 * (2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
      4 * (A_lap * (((N : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
      4 * ∫ om, |∫ r in ε..t,
        microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2 ∂P N)
      atTop (𝓝 0) := by
    have h0 := ((((hinv2.const_mul A_lin).add (hrp34.const_mul B_lin)).const_mul 2).const_mul 4).add
      ((((hinv2.const_mul A_lin).add (hrp34.const_mul B_lin)).const_mul 2).const_mul 4) |>.add
      (((hinv2.add hrp34).const_mul A_lap).const_mul 4) |>.add (hdrift.const_mul 4)
    simpa using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
    (Eventually.of_forall fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (h_pt.mono fun _ h ↦ h.2)

end PosLinearMartingaleProximity

/-- `rescaledHeatMartBox` vanishes at initial time $t = 0$. -/
@[simp] lemma rescaledHeatMartBox_zero_time {Ω : Type*} (α : ℝ) (N : ℕ) (φ : ℝ → ℝ)
    (K₀ : ℝ) (Z' D' : ℝ → ℤ → Ω → ℝ) (om : Ω) :
    rescaledHeatMartBox α N φ K₀ Z' D' 0 om = 0 := by
  simp [rescaledHeatMartBox_def]

end ProbabilityTheory.MicroscopicLimit
