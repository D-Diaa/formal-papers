module

public import PaperLib.Probability.VariationalSPDE.CylindricalBdg

/-!
# Cylindrical Scalar Inner Stochastic Integrals

Builds on `ProbabilityTheory.IsCylindricalHSWienerIntegral` and the elementary $p = 1$ BDG bound
(`CylindricalBdg`) to establish unconditional existence, indistinguishability uniqueness, and the
$p = 1$ Burkholder–Davis–Gundy inequality for cylindrical scalar inner stochastic integrals
`M_t = ∫_0^t ⟪X_s, Φ_s dW_s⟫_H`:

1. `IsNormalCylindricalBrownian.exists_isCylindricalInnerIntegral`: existence via radial ball
   clamping, $p = 1$ BDG Cauchy bounds, fast-subsequence Borel–Cantelli uniform convergence, and
   Fatou's lemma.
2. `IsCylindricalInnerIntegral.ae_forall_eq`: pathwise indistinguishability on `[0, T]`.
3. `IsCylindricalInnerIntegral.integral_sSup_abs_le_bdg`:
   `E[sup_{t ≤ T} |M_t|] ≤ 9 E[(sup_{t ≤ T} ‖X_t‖) (∫_0^T ‖Φ_s‖_HS^2 ds)^{1/2}]`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

section ScalarInnerIntegral

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sSup_norm_image_Iic_nonneg {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (f : ℝ≥0 → E) : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma sSup_abs_image_Iic_nonneg {T : ℝ≥0} (f : ℝ≥0 → ℝ) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ |f t|) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

private lemma norm_innerSL_eq (x : H) : ‖innerSL ℝ x‖ = ‖x‖ := by
  have heq : innerSL ℝ x = InnerProductSpace.toDual ℝ H x := rfl
  rw [heq, (InnerProductSpace.toDual ℝ H).norm_map]

private lemma continuous_innerSL : Continuous (innerSL ℝ : H → (H →L[ℝ] ℝ)) :=
  (InnerProductSpace.toDual ℝ H).continuous

omit [CompleteSpace H] in
private lemma norm_clampBall_le_self {r : ℝ} (hr : 0 ≤ r) (x : H) :
    ‖clampBall r x‖ ≤ ‖x‖ := by
  rw [clampBall_def]
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hr (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ _ hpos.ne']
    exact le_of_not_ge h

private lemma aestronglyMeasurable_slice_Icc {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  have hmap : Measurable (fun s : ℝ ↦ (s, ω)) := measurable_id.prodMk measurable_const
  refine ((hf.stronglyMeasurable_indicator_Icc.comp_measurable
    hmap).aestronglyMeasurable.restrict).congr
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  change (Icc (0 : ℝ) T).indicator (fun r ↦ f r.toNNReal ω) s = f s.toNNReal ω
  exact Set.indicator_of_mem hs _

omit [TopologicalSpace.SeparableSpace U] [CompleteSpace H] in
/-- Integrability of `(sup_{t ≤ T} ‖X_t‖) * (∫_0^T ‖Φ_s‖_HS^2 ds)^{1/2}` when `X` has
`HasContinuousSupMoment ℱ P T 2 X` and `Φ` is HS-`L^2`. -/
theorem integrable_sSup_mul_sqrt_hs {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hΦ_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) *
      Real.sqrt (∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)) P := by
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)
  let A : Ω → ℝ := fun ω ↦
    ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hS_nonneg (ω : Ω) : 0 ≤ S ω := sSup_norm_image_Iic_nonneg _
  have hA_nonneg (ω : Ω) : 0 ≤ A ω :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  refine (hX.memLp_sSup_norm.integrable_sq.add hΦ_int).mono'
    (hX.memLp_sSup_norm.aestronglyMeasurable.mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hΦ_int.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hS_nonneg ω) (Real.sqrt_nonneg _))]
  dsimp only [Pi.add_apply]
  have hsq : Real.sqrt (A ω) ^ 2 = A ω := Real.sq_sqrt (hA_nonneg ω)
  nlinarith [sq_nonneg (S ω - Real.sqrt (A ω)), hsq, hS_nonneg ω, Real.sqrt_nonneg (A ω)]

/-- **Existence of cylindrical scalar inner stochastic integrals**
`M_t = ∫_0^t ⟪X_s, Φ_s dW_s⟫_H` for any state process `X` with
`HasContinuousSupMoment ℱ P T 2 X` and strongly progressive HS-`L^2` diffusion `Φ`. -/
theorem IsNormalCylindricalBrownian.exists_isCylindricalInnerIntegral
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → H} (hX : HasContinuousSupMoment ℱ P T 2 X)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T))
    (hΦ_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsCylindricalInnerIntegral ℱ P β e T X Φ M := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)
  let A : Ω → ℝ := fun ω ↦
    ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hS_nonneg (ω : Ω) : 0 ≤ S ω := sSup_norm_image_Iic_nonneg _
  have hS_le {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) : ‖X t ω‖ ≤ S ω :=
    norm_le_sSup_image_Iic ht (hX.continuousOn_path ω)
  have hS_meas : Measurable S := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ (hX.stronglyAdapted ht).mono (ℱ.le t)) hX.continuousOn_path
  have hSA_int : Integrable (fun ω ↦ S ω * Real.sqrt (A ω)) P :=
    integrable_sSup_mul_sqrt_hs hX hΦ_int
  let Ψ : ℕ → ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun n s ω ↦
    (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp (Φ s ω)
  have hX_prog : IsStronglyProgressiveOn ℱ T X := hX.isStronglyProgressiveOn
  have hΨ_prog (n : ℕ) : IsStronglyProgressiveOn ℱ T (Ψ n) := by
    intro t ht
    have hclamp : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun p : Iic t × Ω ↦ innerSL ℝ (clampBall (n : ℝ) (X p.1 p.2))) :=
      (continuous_innerSL.comp (continuous_clampBall (Nat.cast_nonneg n))).comp_stronglyMeasurable
        (hX_prog t ht)
    exact isBoundedBilinearMap_comp.continuous.comp_stronglyMeasurable
      (hclamp.prodMk (hΦ_prog t ht))
  have hΨ_hs (n : ℕ) (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) : (Ψ n s ω).IsHilbertSchmidt :=
    (hΦ_hs s hs ω).comp_left _
  have hΨ_bd (n : ℕ) {s : ℝ≥0} (hs : s ≤ T) (ω : Ω) :
      (Ψ n s ω).hilbertSchmidtNorm ^ 2 ≤ (n : ℝ) ^ 2 * (Φ s ω).hilbertSchmidtNorm ^ 2 := by
    have h1 := hilbertSchmidtNorm_comp_left_le (hΦ_hs s hs ω)
      (innerSL ℝ (clampBall (n : ℝ) (X s ω)))
    rw [norm_innerSL_eq] at h1
    have h2 : ‖clampBall (n : ℝ) (X s ω)‖ ≤ (n : ℝ) :=
      norm_clampBall_le (Nat.cast_nonneg n) _
    have h3 : (Ψ n s ω).hilbertSchmidtNorm ≤ (n : ℝ) * (Φ s ω).hilbertSchmidtNorm :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    simpa [mul_pow] using pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h3 2
  have hΨ_ae (n : ℕ) : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Ψ n s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Icc 0 T) volume := by
    have hprog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e (hΨ_prog n) (hΨ_hs n)
    filter_upwards [hΦ_ae] with ω hω
    refine (hω.const_mul ((n : ℝ) ^ 2)).mono' (aestronglyMeasurable_slice_Icc hprog ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hΨ_bd n (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have hΨ_int (n : ℕ) : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ n s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hprog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e (hΨ_prog n) (hΨ_hs n)
    have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hΦ_int.const_mul ((n : ℝ) ^ 2)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hΦ_ae, hΨ_ae n] with ω hω hΨω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
      ← integral_const_mul]
    exact setIntegral_mono_on hΨω (hω.const_mul _) measurableSet_Icc fun s hs ↦
      hΨ_bd n (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  choose Mn hMn _ _ _ using fun n ↦ hβ.exists_isCylindricalHSWienerIntegral e T
    (hΨ_prog n) (hΨ_hs n) (hΨ_ae n) (hΨ_int n)
  let tail : ℕ → ℝ := fun m ↦
    18 * ∫ ω, (if (m : ℝ) < S ω then S ω * Real.sqrt (A ω) else 0) ∂P
  have htail_ind_int (m : ℕ) :
      Integrable (fun ω ↦ if (m : ℝ) < S ω then S ω * Real.sqrt (A ω) else 0) P := by
    have heq : (fun ω ↦ if (m : ℝ) < S ω then S ω * Real.sqrt (A ω) else 0) =
        {ω | (m : ℝ) < S ω}.indicator (fun ω ↦ S ω * Real.sqrt (A ω)) := by
      funext ω; by_cases h : (m : ℝ) < S ω <;> simp [h]
    rw [heq]; exact hSA_int.indicator (hS_meas measurableSet_Ioi)
  have hdiff_le {m n : ℕ} (hmn : m ≤ n) :
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - Mn m t ω|) '' Iic T) ∂P ≤ tail m := by
    have hsub := (hMn n).wSub hβ (hMn m)
    have hbdg := hsub.integral_sSup_norm_le_bdg hβ
    have hnorm_abs :
        (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Mn n t ω - Mn m t ω‖) '' Iic T)) =
          fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - Mn m t ω|) '' Iic T) := by
      funext ω; simp [Real.norm_eq_abs]
    rw [hnorm_abs] at hbdg
    refine hbdg.trans ?_
    dsimp only [tail]
    rw [show (18 : ℝ) * ∫ ω, (if (m : ℝ) < S ω then S ω * Real.sqrt (A ω) else 0) ∂P =
        9 * ∫ ω, (if (m : ℝ) < S ω then 2 * S ω * Real.sqrt (A ω) else 0) ∂P by
      have : (fun ω ↦ if (m : ℝ) < S ω then 2 * S ω * Real.sqrt (A ω) else 0) =
          fun ω ↦ 2 * (if (m : ℝ) < S ω then S ω * Real.sqrt (A ω) else 0) := by
        funext ω; split_ifs <;> ring
      rw [this, integral_const_mul]; ring]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae ?_ ?_ ?_) (by norm_num)
    · exact integrable_sqrt_of_integrable hsub.integrable_integral_hilbertSchmidtNorm_sq
        fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    · have heq : (fun ω ↦ if (m : ℝ) < S ω then 2 * S ω * Real.sqrt (A ω) else 0) =
          fun ω ↦ 2 * (if (m : ℝ) < S ω then S ω * Real.sqrt (A ω) else 0) := by
        funext ω; split_ifs <;> ring
      rw [heq]; exact (htail_ind_int m).const_mul 2
    · filter_upwards [hΦ_ae, hsub.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω hsubω
      by_cases hmS : (m : ℝ) < S ω
      · simp only [hmS, ↓reduceIte]
        have hle_pt : ∀ s ∈ Icc (0 : ℝ) T,
            (Ψ n s.toNNReal ω - Ψ m s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
              (2 * S ω) ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
          intro s hs
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
          have hsub_op : Ψ n s.toNNReal ω - Ψ m s.toNNReal ω =
              (innerSL ℝ (clampBall (n : ℝ) (X s.toNNReal ω) -
                clampBall (m : ℝ) (X s.toNNReal ω))).comp (Φ s.toNNReal ω) := by
            ext u; simp [Ψ, map_sub]
          rw [hsub_op]
          have h1 := hilbertSchmidtNorm_comp_left_le (hΦ_hs s.toNNReal hsT ω)
            (innerSL ℝ (clampBall (n : ℝ) (X s.toNNReal ω) -
              clampBall (m : ℝ) (X s.toNNReal ω)))
          rw [norm_innerSL_eq] at h1
          have hnc : ‖clampBall (n : ℝ) (X s.toNNReal ω) -
              clampBall (m : ℝ) (X s.toNNReal ω)‖ ≤ 2 * S ω := by
            calc ‖clampBall (n : ℝ) (X s.toNNReal ω) - clampBall (m : ℝ) (X s.toNNReal ω)‖
                ≤ ‖clampBall (n : ℝ) (X s.toNNReal ω)‖ +
                  ‖clampBall (m : ℝ) (X s.toNNReal ω)‖ := norm_sub_le _ _
              _ ≤ ‖X s.toNNReal ω‖ + ‖X s.toNNReal ω‖ :=
                  add_le_add (norm_clampBall_le_self (Nat.cast_nonneg n) _)
                    (norm_clampBall_le_self (Nat.cast_nonneg m) _)
              _ ≤ S ω + S ω := add_le_add (hS_le hsT ω) (hS_le hsT ω)
              _ = 2 * S ω := by ring
          have h2 := h1.trans (mul_le_mul_of_nonneg_right hnc
            (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
          simpa [mul_pow] using
            pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h2 2
        have hint_le : ∫ s in Icc (0 : ℝ) T,
            (Ψ n s.toNNReal ω - Ψ m s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
            (2 * S ω) ^ 2 * A ω := by
          rw [← integral_const_mul]
          exact setIntegral_mono_on hsubω (hΦω.const_mul _) measurableSet_Icc hle_pt
        calc Real.sqrt (∫ s in Icc (0 : ℝ) T,
                (Ψ n s.toNNReal ω - Ψ m s.toNNReal ω).hilbertSchmidtNorm ^ 2)
            ≤ Real.sqrt ((2 * S ω) ^ 2 * A ω) := Real.sqrt_le_sqrt hint_le
          _ = 2 * S ω * Real.sqrt (A ω) := by
              rw [Real.sqrt_mul (sq_nonneg _),
                Real.sqrt_sq (mul_nonneg (by norm_num) (hS_nonneg ω))]
      · simp only [hmS, ↓reduceIte]
        have hS_le_m : S ω ≤ (m : ℝ) := le_of_not_gt hmS
        have hzero : ∫ s in Icc (0 : ℝ) T,
            (Ψ n s.toNNReal ω - Ψ m s.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
          have hxm : ‖X s.toNNReal ω‖ ≤ (m : ℝ) := (hS_le hsT ω).trans hS_le_m
          have hxn : ‖X s.toNNReal ω‖ ≤ (n : ℝ) := hxm.trans (Nat.cast_le.mpr hmn)
          have hcm : clampBall (m : ℝ) (X s.toNNReal ω) = X s.toNNReal ω := by
            simp [clampBall_def, hxm]
          have hcn : clampBall (n : ℝ) (X s.toNNReal ω) = X s.toNNReal ω := by
            simp [clampBall_def, hxn]
          simp [Ψ, hcm, hcn]
        rw [hzero, Real.sqrt_zero]
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have hlim : Tendsto (fun m : ℕ ↦
        ∫ ω, (if (m : ℝ) < S ω then S ω * Real.sqrt (A ω) else 0) ∂P)
        atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ S ω * Real.sqrt (A ω))
        (fun m ↦ (htail_ind_int m).aestronglyMeasurable) hSA_int
        (fun m ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
      · by_cases h : (m : ℝ) < S ω
        · simp only [h, ↓reduceIte,
            Real.norm_of_nonneg (mul_nonneg (hS_nonneg ω) (Real.sqrt_nonneg _))]
          exact le_rfl
        · simp only [h, ↓reduceIte, norm_zero]
          exact mul_nonneg (hS_nonneg ω) (Real.sqrt_nonneg _)
      · obtain ⟨m₀, hm₀⟩ := exists_nat_gt (S ω)
        refine tendsto_const_nhds.congr'
          (Eventually.mono (eventually_ge_atTop m₀) fun m hm ↦ ?_)
        have hnot : ¬ (m : ℝ) < S ω := not_lt.mpr (hm₀.le.trans (Nat.cast_le.mpr hm))
        simp [hnot]
    rw [integral_zero] at hlim
    simpa [tail] using hlim.const_mul 18
  have hsubseq_step (j : ℕ) : ∃ K : ℕ, tail K < (1 / 2 : ℝ) ^ j := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_tendsto) ((1 / 2 : ℝ) ^ j) hpos
    refine ⟨K, ?_⟩
    have := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    exact this.2
  choose K0 hK0 using hsubseq_step
  let k : ℕ → ℕ := Nat.rec (K0 0) (fun j prev ↦ max (prev + 1) (K0 (j + 1)))
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_self (k j)) (le_max_left _ _)
  have hk_tail (j : ℕ) : tail (k j) < (1 / 2 : ℝ) ^ j := by
    have htail_anti : Antitone tail := fun a b hab ↦ by
      refine mul_le_mul_of_nonneg_left
        (integral_mono (htail_ind_int b) (htail_ind_int a) fun ω ↦ ?_) (by norm_num)
      by_cases hb : (b : ℝ) < S ω
      · have ha : (a : ℝ) < S ω := (Nat.cast_le.mpr hab).trans_lt hb
        simp [hb, ha]
      · simp only [hb, ↓reduceIte]
        split_ifs
        · exact mul_nonneg (hS_nonneg ω) (Real.sqrt_nonneg _)
        · exact le_rfl
    cases j with
    | zero => exact hK0 0
    | succ j => exact (htail_anti (le_max_right _ _)).trans_lt (hK0 (j + 1))
  let D : ℕ → Ω → ℝ := fun j ω ↦
    sSup ((fun t : ℝ≥0 ↦ |Mn (k (j + 1)) t ω - Mn (k j) t ω|) '' Iic T)
  have hD_nonneg (j : ℕ) (ω : Ω) : 0 ≤ D j ω := sSup_abs_image_Iic_nonneg _
  have hD_meas (j : ℕ) : Measurable (D j) := measurable_sSup_abs_image_Iic (T := T)
    (fun t ht ↦ (((hMn (k (j + 1))).hasContinuousSupMoment.stronglyAdapted ht).sub
      ((hMn (k j)).hasContinuousSupMoment.stronglyAdapted ht)).mono (ℱ.le t))
    (fun ω ↦ ((hMn (k (j + 1))).hasContinuousSupMoment.continuousOn_path ω).sub
      ((hMn (k j)).hasContinuousSupMoment.continuousOn_path ω))
  have hD_int (j : ℕ) : Integrable (D j) P :=
    integrable_sSup_abs_sub
      (fun t ht ↦ (hMn (k (j + 1))).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hMn (k (j + 1))).hasContinuousSupMoment.continuousOn_path ω)
      (((hMn (k (j + 1))).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
        one_le_two).integrable le_rfl)
      (fun t ht ↦ (hMn (k j)).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hMn (k j)).hasContinuousSupMoment.continuousOn_path ω)
      (((hMn (k j)).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
        one_le_two).integrable le_rfl)
  have hD_sum_meas : Measurable (fun ω ↦ ∑' j : ℕ, ENNReal.ofReal (D j ω)) := by
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun j _ ↦
      ENNReal.continuous_ofReal.measurable.comp (hD_meas j)
  have hD_sum_lt : ∫⁻ ω, ∑' j : ℕ, ENNReal.ofReal (D j ω) ∂P < ⊤ := by
    rw [lintegral_tsum (f := fun j ω ↦ ENNReal.ofReal (D j ω)) fun j ↦
      (ENNReal.continuous_ofReal.measurable.comp (hD_meas j)).aemeasurable]
    have hterm (j : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (D j ω) ∂P ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hD_int j) (Eventually.of_forall (hD_nonneg j))]
      exact ENNReal.ofReal_le_ofReal
        ((hdiff_le (hk_mono (Nat.lt_succ_self j)).le).trans (hk_tail j).le)
    refine (tsum_le_tsum hterm).trans_lt ?_
    have hgeom : (∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) =
        ENNReal.ofReal (∑' j : ℕ, (1 / 2 : ℝ) ^ j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    rw [hgeom]; exact ENNReal.ofReal_lt_top
  let N : Set Ω := {ω | ∑' j : ℕ, ENNReal.ofReal (D j ω) = ⊤}
  have hN_meas : MeasurableSet N := hD_sum_meas (measurableSet_singleton ⊤)
  have hN_zero : P N = 0 := by
    have hlt := ae_iff.mp (ae_lt_top hD_sum_meas hD_sum_lt.ne)
    have heq : N = {ω | ¬ (∑' j : ℕ, ENNReal.ofReal (D j ω)) < ⊤} := by
      ext ω; simp [N, lt_top_iff_ne_top]
    rwa [heq]
  have hN_F0 : MeasurableSet[ℱ 0] N := hβ.measurableSet_zero_of_null hN_meas hN_zero
  have hD_summable {ω : Ω} (hω : ω ∉ N) : Summable (fun j : ℕ ↦ D j ω) :=
    (ENNReal.summable_toReal hω).congr fun j ↦ ENNReal.toReal_ofReal (hD_nonneg j ω)
  have hD_le {ω : Ω} {j : ℕ} {t : ℝ≥0} (ht : t ≤ T) :
      |Mn (k (j + 1)) t ω - Mn (k j) t ω| ≤ D j ω :=
    abs_le_sSup_image_Iic ht (((hMn (k (j + 1))).hasContinuousSupMoment.continuousOn_path ω).sub
      ((hMn (k j)).hasContinuousSupMoment.continuousOn_path ω))
  have hMn_cauchy {ω : Ω} (hω : ω ∉ N) {t : ℝ≥0} (ht : t ≤ T) :
      CauchySeq (fun j ↦ Mn (k j) t ω) :=
    cauchySeq_of_dist_le_of_summable (fun j ↦ D j ω)
      (fun j ↦ by rw [Real.dist_eq, abs_sub_comm]; exact hD_le ht) (hD_summable hω)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if ω ∈ N then 0 else limUnder atTop (fun j ↦ Mn (k j) t ω)
  have hM_tendsto {ω : Ω} (hω : ω ∉ N) {t : ℝ≥0} (ht : t ≤ T) :
      Tendsto (fun j ↦ Mn (k j) t ω) atTop (𝓝 (M t ω)) := by
    simp only [M, hω, ↓reduceIte]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hMn_cauchy hω ht))
  have hM_unif {ω : Ω} (hω : ω ∉ N) :
      TendstoUniformlyOn (fun j t ↦ Mn (k j) t ω) (fun t ↦ M t ω) atTop (Iic T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp
      (_root_.tendsto_sum_nat_add (fun j ↦ D j ω))) ε hε
    refine eventually_atTop.mpr ⟨J, fun j hj t ht ↦ ?_⟩
    have hdist_le (m : ℕ) (hjm : j ≤ m) : |Mn (k m) t ω - Mn (k j) t ω| ≤
        ∑ i ∈ Finset.Ico j m, D i ω := by
      induction m, hjm using Nat.le_induction with
      | base => simp
      | succ m hjm ih =>
        rw [Finset.sum_Ico_succ_top hjm]
        calc |Mn (k (m + 1)) t ω - Mn (k j) t ω|
            ≤ |Mn (k (m + 1)) t ω - Mn (k m) t ω| + |Mn (k m) t ω - Mn (k j) t ω| := by
              simpa [sub_add_sub_cancel] using
                abs_add_le (Mn (k (m + 1)) t ω - Mn (k m) t ω) (Mn (k m) t ω - Mn (k j) t ω)
          _ ≤ D m ω + ∑ i ∈ Finset.Ico j m, D i ω := add_le_add (hD_le ht) ih
          _ = (∑ i ∈ Finset.Ico j m, D i ω) + D m ω := add_comm _ _
    have hle_tsum : |M t ω - Mn (k j) t ω| ≤ ∑' i : ℕ, D (i + j) ω := by
      have hlim1 : Tendsto (fun m ↦ |Mn (k m) t ω - Mn (k j) t ω|) atTop
          (𝓝 |M t ω - Mn (k j) t ω|) :=
        ((hM_tendsto hω ht).sub_const _).abs
      refine le_of_tendsto hlim1 (eventually_atTop.mpr ⟨j, fun m hjm ↦ ?_⟩)
      refine (hdist_le m hjm).trans ?_
      have hrew :
          ∑ i ∈ Finset.Ico j m, D i ω = ∑ i ∈ Finset.range (m - j), D (i + j) ω := by
        induction m, hjm using Nat.le_induction with
        | base => simp
        | succ m hjm ih =>
          rw [Finset.sum_Ico_succ_top hjm, Nat.succ_sub hjm, Finset.sum_range_succ, ih,
            Nat.sub_add_cancel hjm]
      rw [hrew]
      exact Summable.sum_le_tsum (Finset.range (m - j)) (fun i _ ↦ hD_nonneg (i + j) ω)
        ((summable_nat_add_iff j).mpr (hD_summable hω))
    have hlt_eps : ∑' i : ℕ, D (i + j) ω < ε := by
      have h1 := hJ j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun i ↦ hD_nonneg (i + j) ω)] at h1
      exact h1
    rw [Real.dist_eq]
    exact hle_tsum.trans_lt hlt_eps
  have hM_cont (ω : Ω) : ContinuousOn (fun t ↦ M t ω) (Iic T) := by
    by_cases hω : ω ∈ N
    · have heq : (fun t ↦ M t ω) = fun _ ↦ 0 := funext fun t ↦ by simp [M, hω]
      rw [heq]; exact continuousOn_const
    · exact (hM_unif hω).continuousOn
        ((Eventually.of_forall fun j ↦
          (hMn (k j)).hasContinuousSupMoment.continuousOn_path ω).frequently)
  have hM_zero (ω : Ω) : M 0 ω = 0 := by
    by_cases hω : ω ∈ N
    · simp [M, hω]
    · have h0 : Tendsto (fun j ↦ Mn (k j) 0 ω) atTop (𝓝 (0 : ℝ)) := by
        simp_rw [(hMn _).eval_zero ω]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (hM_tendsto hω zero_le) h0
  have hM_adapt (t : ℝ≥0) (ht : t ≤ T) : StronglyMeasurable[ℱ t] (M t) := by
    have hlim_pt : ∀ ω,
        Tendsto (fun j ↦ Nᶜ.indicator (Mn (k j) t) ω) atTop (𝓝 (M t ω)) := by
      intro ω
      by_cases hω : ω ∈ N
      · simp only [M, hω, ↓reduceIte]
        have hnot : ω ∉ Nᶜ := not_not.mpr hω
        simp_rw [Set.indicator_of_notMem hnot]; exact tendsto_const_nhds
      · have hmem : ω ∈ Nᶜ := hω
        simp_rw [Set.indicator_of_mem hmem]
        exact hM_tendsto hω ht
    refine stronglyMeasurable_of_tendsto atTop (fun j ↦ ?_) (tendsto_pi_nhds.mpr hlim_pt)
    exact ((hMn (k j)).hasContinuousSupMoment.stronglyAdapted ht).indicator
      (ℱ.mono zero_le _ hN_F0.compl)
  have hM_approx_le (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal
        (sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T)) ∂P ≤
        ENNReal.ofReal (tail n) := by
    have hpt {ω : Ω} (hω : ω ∉ N) :
        Tendsto (fun j ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - Mn (k j) t ω|) '' Iic T)) atTop
          (𝓝 (sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T))) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨J, hJ⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp (hM_unif hω)) (ε / 2) (half_pos hε))
      refine ⟨J, fun j hj ↦ ?_⟩
      have h1 : sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - Mn (k j) t ω|) '' Iic T) ≤
          sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T) + ε / 2 := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hlt := hJ j hj t ht
        rw [Real.dist_eq] at hlt
        have htri : |Mn n t ω - Mn (k j) t ω| ≤
            |Mn n t ω - M t ω| + |M t ω - Mn (k j) t ω| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (Mn n t ω - M t ω) (M t ω - Mn (k j) t ω)
        have hle := abs_le_sSup_image_Iic ht
          (((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub (hM_cont ω))
        dsimp only [Pi.sub_apply] at hle
        linarith
      have h2 : sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T) ≤
          sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - Mn (k j) t ω|) '' Iic T) + ε / 2 := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hlt := hJ j hj t ht
        rw [Real.dist_eq] at hlt
        have htri : |Mn n t ω - M t ω| ≤
            |Mn n t ω - Mn (k j) t ω| + |Mn (k j) t ω - M t ω| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (Mn n t ω - Mn (k j) t ω) (Mn (k j) t ω - M t ω)
        rw [abs_sub_comm (Mn (k j) t ω) (M t ω)] at htri
        have hle := abs_le_sSup_image_Iic ht
          (((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub
            ((hMn (k j)).hasContinuousSupMoment.continuousOn_path ω))
        dsimp only [Pi.sub_apply] at hle
        linarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hae_notN : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa [N] using hN_zero
    have hliminf_eq : ∀ᵐ ω ∂P,
        ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T)) =
          liminf (fun j ↦ ENNReal.ofReal
            (sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - Mn (k j) t ω|) '' Iic T))) atTop :=
      hae_notN.mono fun ω hω ↦ (((ENNReal.continuous_ofReal.tendsto _).comp
        (hpt hω)).liminf_eq).symm
    rw [lintegral_congr_ae hliminf_eq]
    have hmeas_j (j : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal
        (sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - Mn (k j) t ω|) '' Iic T))) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_sSup_abs_image_Iic (T := T)
        (fun t ht ↦ (((hMn n).hasContinuousSupMoment.stronglyAdapted ht).sub
          ((hMn (k j)).hasContinuousSupMoment.stronglyAdapted ht)).mono (ℱ.le t))
        (fun ω ↦ ((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub
          ((hMn (k j)).hasContinuousSupMoment.continuousOn_path ω)))
    refine (lintegral_liminf_le hmeas_j).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    refine eventually_atTop.mpr ⟨n, fun j hj ↦ ?_⟩
    have hnk : n ≤ k j := hj.trans (hk_mono.id_le j)
    have hint_j : Integrable
        (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - Mn (k j) t ω|) '' Iic T)) P :=
      integrable_sSup_abs_sub
        (fun t ht ↦ (hMn n).hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ (hMn n).hasContinuousSupMoment.continuousOn_path ω)
        (((hMn n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
          one_le_two).integrable le_rfl)
        (fun t ht ↦ (hMn (k j)).hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ (hMn (k j)).hasContinuousSupMoment.continuousOn_path ω)
        (((hMn (k j)).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
          one_le_two).integrable le_rfl)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_j
      (Eventually.of_forall fun _ ↦ sSup_abs_image_Iic_nonneg _)]
    have heq_abs : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - Mn (k j) t ω|) '' Iic T)) =
        fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn (k j) t ω - Mn n t ω|) '' Iic T) := by
      funext ω; congr 1; ext x; simp [abs_sub_comm]
    rw [heq_abs]
    exact ENNReal.ofReal_le_ofReal (hdiff_le hnk)
  have hM_diff_int (n : ℕ) :
      Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T)) P := by
    have hmeas :
        Measurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T)) :=
      measurable_sSup_abs_image_Iic (T := T)
        (fun t ht ↦ (((hMn n).hasContinuousSupMoment.stronglyAdapted ht).sub
          (hM_adapt t ht)).mono (ℱ.le t))
        (fun ω ↦ ((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub (hM_cont ω))
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun ω ↦ ‖sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T)) := by
      funext ω; rw [← ofReal_norm, Real.norm_of_nonneg (sSup_abs_image_Iic_nonneg _)]
    rw [heq]
    exact (hM_approx_le n).trans_lt ENNReal.ofReal_lt_top
  have hM_approx_int_le (n : ℕ) :
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T) ∂P ≤ tail n := by
    have htail_nn : 0 ≤ tail n := mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ by
      split_ifs
      · exact mul_nonneg (hS_nonneg ω) (Real.sqrt_nonneg _)
      · exact le_rfl)
    have hle := hM_approx_le n
    rw [← ofReal_integral_eq_lintegral_ofReal (hM_diff_int n)
      (Eventually.of_forall fun _ ↦ sSup_abs_image_Iic_nonneg _)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff htail_nn).mp hle
  have hM_approx_lim :
      Tendsto (fun n ↦ ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T) ∂P)
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sSup_abs_image_Iic_nonneg _)
      hM_approx_int_le htail_tendsto
  have hM_sup : HasContinuousSupMoment ℱ P T 1 M := by
    refine ⟨hM_adapt, hM_cont, ?_⟩
    have hM0_int :
        Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Mn 0 t ω‖) '' Iic T)) P :=
      ((hMn 0).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
    have hmeas : Measurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Iic T)) :=
      measurable_sSup_norm_image_Iic (T := T)
        (fun t ht ↦ (hM_adapt t ht).mono (ℱ.le t)) hM_cont
    have hint : Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Iic T)) P := by
      refine (hM0_int.add (hM_diff_int 0)).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg _)]
      dsimp only [Pi.add_apply]
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := norm_le_sSup_image_Iic ht ((hMn 0).hasContinuousSupMoment.continuousOn_path ω)
      have h2 := abs_le_sSup_image_Iic ht
        (((hMn 0).hasContinuousSupMoment.continuousOn_path ω).sub (hM_cont ω))
      dsimp only [Pi.sub_apply] at h2 ⊢
      rw [Real.norm_eq_abs] at h1 ⊢
      have htri : |M t ω| ≤ |Mn 0 t ω| + |Mn 0 t ω - M t ω| := by
        simpa [sub_sub_cancel] using abs_sub (Mn 0 t ω) (Mn 0 t ω - M t ω)
      linarith
    exact memLp_one_iff_integrable.mpr hint
  have hM_mean (t : ℝ≥0) (ht : t ≤ T) : ∫ ω, M t ω ∂P = 0 := by
    have hL1 : Tendsto (fun n ↦ ∫ ω, |Mn n t ω - M t ω| ∂P) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
        hM_approx_lim
      refine integral_mono (((((hMn n).hasContinuousSupMoment.memLp_eval ht).mono_exponent
        one_le_two).integrable le_rfl).sub ((hM_sup.memLp_eval ht).integrable le_rfl)).abs
        (hM_diff_int n) fun ω ↦ abs_le_sSup_image_Iic ht
          (((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub (hM_cont ω))
    have hbound (n : ℕ) : |∫ ω, M t ω ∂P| ≤ ∫ ω, |Mn n t ω - M t ω| ∂P := by
      have hsub_eq : ∫ ω, M t ω ∂P = ∫ ω, (M t ω - Mn n t ω) ∂P := by
        rw [integral_sub ((hM_sup.memLp_eval ht).integrable le_rfl)
          ((((hMn n).hasContinuousSupMoment.memLp_eval ht).mono_exponent
            one_le_two).integrable le_rfl), (hMn n).integral_eq_zero ht, sub_zero]
      rw [hsub_eq]
      calc |∫ ω, (M t ω - Mn n t ω) ∂P|
          ≤ ∫ ω, |M t ω - Mn n t ω| ∂P := abs_integral_le_integral_abs
        _ = ∫ ω, |Mn n t ω - M t ω| ∂P := by simp_rw [abs_sub_comm]
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hL1 hbound) (abs_nonneg _))
  exact ⟨M, hX, hΦ_prog, hΦ_hs, hΦ_ae, hΦ_int, hM_sup, hM_zero, hM_mean, Mn, hMn,
    hM_approx_lim⟩

omit [CompleteSpace H] in
/-- **Uniqueness (indistinguishability)** of cylindrical scalar inner stochastic integrals on
`[0, T]`. -/
theorem IsCylindricalInnerIntegral.ae_forall_eq
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    {M₁ M₂ : ℝ≥0 → Ω → ℝ}
    (hM₁ : IsCylindricalInnerIntegral ℱ P β e T X Φ M₁)
    (hM₂ : IsCylindricalInnerIntegral ℱ P β e T X Φ M₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, M₁ t ω = M₂ t ω := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨Mn₁, hMn₁, hlim₁⟩ := hM₁.exists_approx
  obtain ⟨Mn₂, hMn₂, hlim₂⟩ := hM₂.exists_approx
  have hMn_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, Mn₁ n t ω = Mn₂ n t ω :=
    (hMn₁ n).ae_forall_eq_of_ae_eq hβ (hMn₂ n)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  let D : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |M₁ t ω - M₂ t ω|) '' Iic T)
  have hD_nonneg (ω : Ω) : 0 ≤ D ω := sSup_abs_image_Iic_nonneg _
  have hD_int : Integrable D P :=
    integrable_sSup_abs_sub
      (fun t ht ↦ hM₁.hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ hM₁.hasContinuousSupMoment.continuousOn_path ω)
      (hM₁.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
      (fun t ht ↦ hM₂.hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ hM₂.hasContinuousSupMoment.continuousOn_path ω)
      (hM₂.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
  have hD_zero : ∫ ω, D ω ∂P = 0 := by
    have hle (n : ℕ) : ∫ ω, D ω ∂P ≤
        (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₁ n t ω - M₁ t ω|) '' Iic T) ∂P) +
        (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₂ n t ω - M₂ t ω|) '' Iic T) ∂P) := by
      have hi1 := integrable_sSup_abs_sub
        (fun t ht ↦ (hMn₁ n).hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ (hMn₁ n).hasContinuousSupMoment.continuousOn_path ω)
        (((hMn₁ n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
          one_le_two).integrable le_rfl)
        (fun t ht ↦ hM₁.hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ hM₁.hasContinuousSupMoment.continuousOn_path ω)
        (hM₁.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
      have hi2 := integrable_sSup_abs_sub
        (fun t ht ↦ (hMn₂ n).hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ (hMn₂ n).hasContinuousSupMoment.continuousOn_path ω)
        (((hMn₂ n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
          one_le_two).integrable le_rfl)
        (fun t ht ↦ hM₂.hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ hM₂.hasContinuousSupMoment.continuousOn_path ω)
        (hM₂.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
      rw [← integral_add hi1 hi2]
      refine integral_mono_ae hD_int (hi1.fun_add hi2) ((hMn_eq n).mono fun ω hω ↦ ?_)
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1' := abs_le_sSup_image_Iic ht
        (((hMn₁ n).hasContinuousSupMoment.continuousOn_path ω).sub
          (hM₁.hasContinuousSupMoment.continuousOn_path ω))
      have h2' := abs_le_sSup_image_Iic ht
        (((hMn₂ n).hasContinuousSupMoment.continuousOn_path ω).sub
          (hM₂.hasContinuousSupMoment.continuousOn_path ω))
      dsimp only [Pi.sub_apply] at h1' h2' ⊢
      have htri : |M₁ t ω - M₂ t ω| ≤
          |Mn₁ n t ω - M₁ t ω| + |Mn₂ n t ω - M₂ t ω| := by
        rw [← hω t ht]
        have hsum := abs_add_le (M₁ t ω - Mn₁ n t ω) (Mn₁ n t ω - M₂ t ω)
        rw [sub_add_sub_cancel, abs_sub_comm (M₁ t ω) (Mn₁ n t ω)] at hsum
        exact hsum
      linarith
    exact le_antisymm (ge_of_tendsto' (by simpa using hlim₁.add hlim₂) hle)
      (integral_nonneg hD_nonneg)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hD_nonneg)
    hD_int).mp hD_zero] with ω hω t ht
  have hle0 : |M₁ t ω - M₂ t ω| ≤ 0 := (abs_le_sSup_image_Iic ht
    ((hM₁.hasContinuousSupMoment.continuousOn_path ω).sub
      (hM₂.hasContinuousSupMoment.continuousOn_path ω))).trans_eq hω
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))

/-- **$p = 1$ BDG bound for cylindrical scalar inner stochastic integrals**:
`E[sup_{t ≤ T} |M t|] ≤ 9 E[(sup_{t ≤ T} ‖X t‖) (∫_0^T ‖Φ s‖_HS^2 ds)^{1/2}]`. -/
theorem IsCylindricalInnerIntegral.integral_sSup_abs_le_bdg
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    {M : ℝ≥0 → Ω → ℝ}
    (hM : IsCylindricalInnerIntegral ℱ P β e T X Φ M) :
    ∫ ω, sSup ((fun t : ℝ≥0 ↦ |M t ω|) '' Iic T) ∂P ≤
      9 * ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) *
        Real.sqrt (∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨Mn, hMn, hlim⟩ := hM.exists_approx
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)
  let A : Ω → ℝ := fun ω ↦
    ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hS_nonneg (ω : Ω) : 0 ≤ S ω := sSup_norm_image_Iic_nonneg _
  have hS_le {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) : ‖X t ω‖ ≤ S ω :=
    norm_le_sSup_image_Iic ht (hM.hasContinuousSupMoment_state.continuousOn_path ω)
  have hSA_int := integrable_sSup_mul_sqrt_hs hM.hasContinuousSupMoment_state
    hM.integrable_integral_hilbertSchmidtNorm_sq
  have hMn_bd (n : ℕ) :
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω|) '' Iic T) ∂P ≤
        9 * ∫ ω, S ω * Real.sqrt (A ω) ∂P := by
    have hbdg := (hMn n).integral_sSup_norm_le_bdg hβ
    have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Mn n t ω‖) '' Iic T)) =
        fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω|) '' Iic T) := by
      funext ω; simp [Real.norm_eq_abs]
    rw [heq] at hbdg
    refine hbdg.trans (mul_le_mul_of_nonneg_left (integral_mono_ae ?_ hSA_int ?_) (by norm_num))
    · exact integrable_sqrt_of_integrable (hMn n).integrable_integral_hilbertSchmidtNorm_sq
        fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    · filter_upwards [hM.ae_integrableOn_hilbertSchmidtNorm_sq,
        (hMn n).ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω hMnω
      have hle_pt : ∀ s ∈ Icc (0 : ℝ) T,
          ((innerSL ℝ (clampBall (n : ℝ) (X s.toNNReal ω))).comp
            (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2 ≤
            S ω ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
        intro s hs
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have h1 := hilbertSchmidtNorm_comp_left_le (hM.isHilbertSchmidt_diffusion hsT ω)
          (innerSL ℝ (clampBall (n : ℝ) (X s.toNNReal ω)))
        rw [norm_innerSL_eq] at h1
        have hclamp_le : ‖clampBall (n : ℝ) (X s.toNNReal ω)‖ ≤ S ω :=
          (norm_clampBall_le_self (Nat.cast_nonneg n) _).trans (hS_le hsT ω)
        have h2 := h1.trans (mul_le_mul_of_nonneg_right hclamp_le
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
        simpa [mul_pow] using
          pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h2 2
      have hint_le : ∫ s in Icc (0 : ℝ) T,
          ((innerSL ℝ (clampBall (n : ℝ) (X s.toNNReal ω))).comp
            (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2 ≤ S ω ^ 2 * A ω := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hMnω (hΦω.const_mul _) measurableSet_Icc hle_pt
      calc Real.sqrt (∫ s in Icc (0 : ℝ) T,
              ((innerSL ℝ (clampBall (n : ℝ) (X s.toNNReal ω))).comp
                (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
          ≤ Real.sqrt (S ω ^ 2 * A ω) := Real.sqrt_le_sqrt hint_le
        _ = S ω * Real.sqrt (A ω) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hS_nonneg ω)]
  have hle_n (n : ℕ) :
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |M t ω|) '' Iic T) ∂P ≤
        9 * ∫ ω, S ω * Real.sqrt (A ω) ∂P +
        ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T) ∂P := by
    have hM_int : Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |M t ω|) '' Iic T)) P := by
      have h1 := hM.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl
      have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Iic T)) =
          fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |M t ω|) '' Iic T) := by
        funext ω; simp [Real.norm_eq_abs]
      rwa [heq] at h1
    have hMn_int : Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω|) '' Iic T)) P := by
      have h1 := ((hMn n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
        one_le_two).integrable le_rfl
      have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Mn n t ω‖) '' Iic T)) =
          fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω|) '' Iic T) := by
        funext ω; simp [Real.norm_eq_abs]
      rwa [heq] at h1
    have hdiff_int := integrable_sSup_abs_sub
      (fun t ht ↦ (hMn n).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hMn n).hasContinuousSupMoment.continuousOn_path ω)
      (((hMn n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
        one_le_two).integrable le_rfl)
      (fun t ht ↦ hM.hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ hM.hasContinuousSupMoment.continuousOn_path ω)
      (hM.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
    have htri : ∫ ω, sSup ((fun t : ℝ≥0 ↦ |M t ω|) '' Iic T) ∂P ≤
        (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω|) '' Iic T) ∂P) +
        (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T) ∂P) := by
      rw [← integral_add hMn_int hdiff_int]
      refine integral_mono hM_int (hMn_int.fun_add hdiff_int) fun ω ↦ ?_
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := abs_le_sSup_image_Iic ht ((hMn n).hasContinuousSupMoment.continuousOn_path ω)
      have h2 := abs_le_sSup_image_Iic ht
        (((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub
          (hM.hasContinuousSupMoment.continuousOn_path ω))
      dsimp only [Pi.sub_apply] at h2 ⊢
      have ht' : |M t ω| ≤ |Mn n t ω| + |Mn n t ω - M t ω| := by
        simpa [sub_sub_cancel] using abs_sub (Mn n t ω) (Mn n t ω - M t ω)
      linarith
    linarith [hMn_bd n]
  exact ge_of_tendsto' (by simpa using tendsto_const_nhds.add hlim) hle_n

end ScalarInnerIntegral

end ProbabilityTheory
