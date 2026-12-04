module

public import PaperLib.Probability.VariationalSPDE.GalerkinApriori

/-!
# Mollified Galerkin Weak-Limit Extraction

Extracts a weakly convergent subsequence from the regularized mollified finite-dimensional
Galerkin SDE solutions via progressive weak compactness and upgrades the limiting path to a
continuous `S^2` semimartingale.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section GalerkinLimit

theorem galerkin_mollified_weak_limit {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {CS2 CV Cq Cσ : ℝ} (hCS2_nn : 0 ≤ CS2) (hCV_nn : 0 ≤ CV) (hCq_nn : 0 ≤ Cq) (hCσ_nn : 0 ≤ Cσ)
    (Xm Im : ℕ → ℝ≥0 → Ω → galerkinHilbert ι d n)
    (hXm_sup : ∀ m, HasContinuousSupMoment ℱ P T 2 (Xm m))
    (hbm_prog : ∀ m, IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f m s ω (Xm m s ω)))
    (hIm : ∀ m, IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ regMollDiff e ι hadm.injective_embed d n B f m s ω (Xm m s ω)) (Im m))
    (hbm_ae : ∀ m, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (Xm m s.toNNReal ω))
      (Icc (0 : ℝ) T))
    (hrep_m : ∀ m, ∀ᵐ ω ∂P, ∀ t ≤ T,
      Xm m t ω = (galerkinHilbert ι d n).orthogonalProjectionOnto (X₀ ω) +
        (∫ s in Icc (0 : ℝ) t,
          regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (Xm m s.toNNReal ω)) +
        Im m t ω)
    (hXm_S2 : ∀ m, ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Xm m t ω‖) '' Iic T)) ^ 2 ∂P ≤ CS2)
    (hjXm_ae : ∀ m, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      ‖galerkinLift ι hadm.injective_embed d n (Xm m s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T))
    (hjXm_int : ∀ m, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖galerkinLift ι hadm.injective_embed d n (Xm m s.toNNReal ω)‖ ^ p) P)
    (hjXm_le : ∀ m, ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖galerkinLift ι hadm.injective_embed d n (Xm m s.toNNReal ω)‖ ^ p) ∂P ≤ CV)
    (hbmq_ae : ∀ m, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (Xm m s.toNNReal ω)‖ ^
        (p / (p - 1))) (Icc (0 : ℝ) T))
    (hbmq_int : ∀ m, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (Xm m s.toNNReal ω)‖ ^
        (p / (p - 1))) P)
    (hbmq_le : ∀ m, ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (Xm m s.toNNReal ω)‖ ^
        (p / (p - 1))) ∂P ≤ Cq)
    (hσm_le : ∀ m, ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (regMollDiff e ι hadm.injective_embed d n B f m s.toNNReal ω
        (Xm m s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤ Cσ) :
    ∃ (φ : ℕ → ℕ) (Xlim blim : ℝ≥0 → Ω → galerkinHilbert ι d n)
      (σlim : ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n))
      (Ilim : ℝ≥0 → Ω → galerkinHilbert ι d n),
      StrictMono φ ∧
      HasContinuousSupMoment ℱ P T 2 Xlim ∧
      IsStronglyProgressiveOn ℱ T blim ∧
      (∀ ω, IntegrableOn (fun s : ℝ ↦ blim s.toNNReal ω) (Icc (0 : ℝ) T)) ∧
      IsCylindricalHSWienerIntegral ℱ P β e T σlim Ilim ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        Xlim t ω = (galerkinHilbert ι d n).orthogonalProjectionOnto (X₀ ω) +
          (∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω) + Ilim t ω) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Xlim s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Xlim s.toNNReal ω‖ ^ p) P ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        ‖galerkinLift ι hadm.injective_embed d n (Xlim s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        ‖galerkinLift ι hadm.injective_embed d n (Xlim s.toNNReal ω)‖ ^ p) P ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖blim s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ ^ (p / (p - 1))) P ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |⟪blim s.toNNReal ω, Xlim s.toNNReal ω⟫_ℝ|) P ∧
      (∀ (ψ : Set.Iic T × Ω → StrongDual ℝ (galerkinHilbert ι d n)),
        MemLp ψ (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T) →
        Tendsto (fun k ↦ ∫ r, ψ r (Xm (φ k) r.1.1 r.2) ∂(prodAmbMeasure P T)) atTop
          (𝓝 (∫ r, ψ r (Xlim r.1.1 r.2) ∂(prodAmbMeasure P T)))) ∧
      (∀ (ψ : Set.Iic T × Ω → StrongDual ℝ (galerkinHilbert ι d n)),
        MemLp ψ 2 (prodAmbMeasure P T) →
        Tendsto (fun k ↦ ∫ r, ψ r (Xm (φ k) r.1.1 r.2) ∂(prodAmbMeasure P T)) atTop
          (𝓝 (∫ r, ψ r (Xlim r.1.1 r.2) ∂(prodAmbMeasure P T)))) ∧
      (∀ (ψ : Set.Iic T × Ω → StrongDual ℝ (galerkinHilbert ι d n)),
        MemLp ψ (ENNReal.ofReal p) (prodAmbMeasure P T) →
        Tendsto (fun k ↦ ∫ r, ψ r (regMollDrift ι hadm.injective_embed d n A p θ f (φ k)
            r.1.1 r.2 (Xm (φ k) r.1.1 r.2)) ∂(prodAmbMeasure P T)) atTop
          (𝓝 (∫ r, ψ r (blim r.1.1 r.2) ∂(prodAmbMeasure P T)))) ∧
      (∀ (Ψ : ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n)),
        IsStronglyProgressiveOn ℱ T Ψ →
        (∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt) →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
        Tendsto (fun k ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
            ⟪hsToColumns e (regMollDiff e ι hadm.injective_embed d n B f (φ k) s.toNNReal ω
              (Xm (φ k) s.toNNReal ω)), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P) atTop
          (𝓝 (∫ ω, (∫ s in Icc (0 : ℝ) T,
            ⟪hsToColumns e (σlim s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P))) ∧
      (∀ (Y : Ω → galerkinHilbert ι d n), MemLp Y 2 P →
        Tendsto (fun k ↦ ∫ ω, ⟪Xm (φ k) T ω, Y ω⟫_ℝ ∂P) atTop
          (𝓝 (∫ ω, ⟪Xlim T ω, Y ω⟫_ℝ ∂P))) := by
  classical
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  let ξ : Ω → Hn := fun ω ↦ Hn.orthogonalProjectionOnto (X₀ ω)
  have hξ_meas : StronglyMeasurable[ℱ 0] ξ :=
    Hn.orthogonalProjectionOnto.continuous.comp_stronglyMeasurable hX₀_meas
  have hξ_lp : MemLp ξ 2 P := hX₀_lp.continuousLinearMap_comp Hn.orthogonalProjectionOnto
  let bm : ℕ → ℝ≥0 → Ω → Hn :=
    fun m s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f m s ω (Xm m s ω)
  let σm : ℕ → ℝ≥0 → Ω → (U →L[ℝ] Hn) :=
    fun m s ω ↦ regMollDiff e ι hadm.injective_embed d n B f m s ω (Xm m s ω)
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  have hp : 1 < p := hadm.one_lt_exp
  have hp_pos : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q := by linarith
  have hq_conj : q / (q - 1) = p := by
    dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring
  have hXmp_prog (m : ℕ) : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖Xm m s ω‖ ^ p) :=
    fun r hr ↦ (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
      ((hXm_sup m).isStronglyProgressiveOn r hr)
  have hXmp_ae (m : ℕ) : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Xm m s.toNNReal ω‖ ^ p)
      (Icc (0 : ℝ) T) :=
    (hjXm_ae m).mono fun ω hω ↦ (hω.const_mul (‖ι‖ ^ p)).mono'
      (stronglyMeasurable_eval_of_progressive (hXmp_prog m) ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
          ← Real.mul_rpow (norm_nonneg ι) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (norm_le_mul_norm_galerkinLift ι hadm.injective_embed d n _) hp_pos.le)
  have hXmp_int (m : ℕ) : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Xm m s.toNNReal ω‖ ^ p) P := by
    have hsm := ((hXmp_prog m).stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((hjXm_int m).const_mul (‖ι‖ ^ p)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hjXm_ae m, hXmp_ae m] with ω hjω hXω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p), ← integral_const_mul]
    refine setIntegral_mono_on hXω (hjω.const_mul (‖ι‖ ^ p)) measurableSet_Icc fun s _ ↦ ?_
    rw [← Real.mul_rpow (norm_nonneg ι) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_le_mul_norm_galerkinLift ι hadm.injective_embed d n _) hp_pos.le
  let Mp : ℝ := ‖ι‖ * CV ^ (1 / p)
  have hMp_nn : 0 ≤ Mp := mul_nonneg (norm_nonneg ι) (Real.rpow_nonneg hCV_nn _)
  have hXmp_bd (m : ℕ) :
      ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖Xm m s.toNNReal ω‖ ^ p) ∂P ≤ Mp ^ p := by
    have hMp_pow : Mp ^ p = ‖ι‖ ^ p * CV := by
      dsimp only [Mp]
      rw [Real.mul_rpow (norm_nonneg ι) (Real.rpow_nonneg hCV_nn _),
        ← Real.rpow_mul hCV_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hMp_pow]
    calc ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖Xm m s.toNNReal ω‖ ^ p) ∂P
        ≤ ∫ ω, ‖ι‖ ^ p * (∫ s in Icc (0 : ℝ) T, ‖j (Xm m s.toNNReal ω)‖ ^ p) ∂P := by
          refine integral_mono_ae (hXmp_int m) ((hjXm_int m).const_mul _) ?_
          filter_upwards [hjXm_ae m, hXmp_ae m] with ω hjω hXω
          rw [← integral_const_mul]
          refine setIntegral_mono_on hXω (hjω.const_mul _) measurableSet_Icc fun s _ ↦ ?_
          rw [← Real.mul_rpow (norm_nonneg ι) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _)
            (norm_le_mul_norm_galerkinLift ι hadm.injective_embed d n _) hp_pos.le
      _ = ‖ι‖ ^ p * ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j (Xm m s.toNNReal ω)‖ ^ p) ∂P :=
          integral_const_mul _ _
      _ ≤ ‖ι‖ ^ p * CV := mul_le_mul_of_nonneg_left (hjXm_le m) (Real.rpow_nonneg (norm_nonneg _) _)
  have hXm2_ae (m : ℕ) : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Xm m s.toNNReal ω‖ ^ (2 : ℝ))
      (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦ by
      have h1 : IntegrableOn (fun s : ℝ ↦ ‖Xm m s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) :=
        ((continuous_norm.pow 2).comp_continuousOn (((hXm_sup m).continuousOn_path ω).comp
          continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
            Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
      exact h1.congr_fun (fun _ _ ↦ (Real.rpow_two _).symm) measurableSet_Icc
  have hXm2_int (m : ℕ) :
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Xm m s.toNNReal ω‖ ^ (2 : ℝ)) P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖Xm m r ω‖ ^ (2 : ℝ)) := fun r hr ↦
      (continuous_norm.rpow_const fun _ ↦ Or.inr zero_le_two).comp_stronglyMeasurable
        ((hXm_sup m).isStronglyProgressiveOn r hr)
    have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (((hXm_sup m).memLp_sSup_norm.integrable_sq).const_mul (T : ℝ)).mono'
      hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hle : ∫ s in Icc (0 : ℝ) T, ‖Xm m s.toNNReal ω‖ ^ (2 : ℝ) ≤
        ∫ _ in Icc (0 : ℝ) T, (sSup ((fun r : ℝ≥0 ↦ ‖Xm m r ω‖) '' Iic T)) ^ 2 := by
      have hint_ω : IntegrableOn (fun s : ℝ ↦ ‖Xm m s.toNNReal ω‖ ^ (2 : ℝ)) (Icc (0 : ℝ) T) :=
        ((continuous_norm.pow 2).comp_continuousOn (((hXm_sup m).continuousOn_path ω).comp
          continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
            Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc.congr_fun
          (fun _ _ ↦ (Real.rpow_two _).symm) measurableSet_Icc
      refine setIntegral_mono_on hint_ω (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc fun s hs ↦ ?_
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
          ((hXm_sup m).continuousOn_path ω)) 2
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  let M2 : ℝ := Real.sqrt ((T : ℝ) * CS2)
  have hM2_nn : 0 ≤ M2 := Real.sqrt_nonneg _
  have hXm2_bd (m : ℕ) :
      ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖Xm m s.toNNReal ω‖ ^ (2 : ℝ)) ∂P ≤ M2 ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.sq_sqrt (mul_nonneg (NNReal.coe_nonneg T) hCS2_nn)]
    calc ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖Xm m s.toNNReal ω‖ ^ (2 : ℝ)) ∂P
        ≤ ∫ ω, (T : ℝ) * (sSup ((fun r : ℝ≥0 ↦ ‖Xm m r ω‖) '' Iic T)) ^ 2 ∂P := by
          refine integral_mono (hXm2_int m)
            (((hXm_sup m).memLp_sSup_norm.integrable_sq).const_mul (T : ℝ)) fun ω ↦ ?_
          have hint_ω : IntegrableOn (fun s : ℝ ↦ ‖Xm m s.toNNReal ω‖ ^ (2 : ℝ))
              (Icc (0 : ℝ) T) :=
            ((continuous_norm.pow 2).comp_continuousOn (((hXm_sup m).continuousOn_path ω).comp
              continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
                Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc.congr_fun
              (fun _ _ ↦ (Real.rpow_two _).symm) measurableSet_Icc
          have hle : ∫ s in Icc (0 : ℝ) T, ‖Xm m s.toNNReal ω‖ ^ (2 : ℝ) ≤
              ∫ _ in Icc (0 : ℝ) T, (sSup ((fun r : ℝ≥0 ↦ ‖Xm m r ω‖) '' Iic T)) ^ 2 :=
            setIntegral_mono_on hint_ω (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc fun s hs ↦ by
                rw [Real.rpow_two]
                exact pow_le_pow_left₀ (norm_nonneg _)
                  (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
                    ((hXm_sup m).continuousOn_path ω)) 2
          refine hle.trans_eq ?_
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
      _ = (T : ℝ) * ∫ ω, (sSup ((fun r : ℝ≥0 ↦ ‖Xm m r ω‖) '' Iic T)) ^ 2 ∂P :=
          integral_const_mul _ _
      _ ≤ (T : ℝ) * CS2 := mul_le_mul_of_nonneg_left (hXm_S2 m) (NNReal.coe_nonneg T)
  -- Step 1: Extract nested subsequences for Xm (L^p, L^2), bm (L^q), σm (L^2 HS), Xm T (L^2 P)
  obtain ⟨φ₁, Xbar, hφ₁, hXbar_prog, hXbar_ae, hXbar_int, _, hXbar_weak⟩ :=
    exists_subseq_tendsto_weak_bochner_prog (E := Hn) surjective_inclusionInDoubleDual_hilbert
      hp hMp_nn (fun m ↦ (hXm_sup m).isStronglyProgressiveOn) hXmp_ae hXmp_int hXmp_bd
  obtain ⟨φ₂, Xbar2, hφ₂, hXbar2_prog, hXbar2_ae, hXbar2_int, _, hXbar2_weak⟩ :=
    exists_subseq_tendsto_weak_bochner_prog (E := Hn) surjective_inclusionInDoubleDual_hilbert
      one_lt_two hM2_nn (fun k ↦ (hXm_sup (φ₁ k)).isStronglyProgressiveOn)
      (fun k ↦ hXm2_ae (φ₁ k)) (fun k ↦ hXm2_int (φ₁ k)) (fun k ↦ hXm2_bd (φ₁ k))
  let φ₁₂ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ₁₂ : StrictMono φ₁₂ := hφ₁.comp hφ₂
  let Mq : ℝ := Cq ^ (1 / q)
  have hMq_nn : 0 ≤ Mq := Real.rpow_nonneg hCq_nn _
  have hMq_pow : Mq ^ q = Cq := by
    dsimp only [Mq]; rw [← Real.rpow_mul hCq_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  obtain ⟨φ₃, bbar, hφ₃, hbbar_prog, hbbar_ae, hbbar_int, _, hbbar_weak⟩ :=
    exists_subseq_tendsto_weak_bochner_prog (E := Hn) surjective_inclusionInDoubleDual_hilbert
      hq hMq_nn (fun k ↦ hbm_prog (φ₁₂ k)) (fun k ↦ hbmq_ae (φ₁₂ k))
      (fun k ↦ hbmq_int (φ₁₂ k)) (fun k ↦ (hbmq_le (φ₁₂ k)).trans_eq hMq_pow.symm)
  let φ₁₃ : ℕ → ℕ := φ₁₂ ∘ φ₃
  have hφ₁₃ : StrictMono φ₁₃ := hφ₁₂.comp hφ₃
  obtain ⟨φ₄, σbar, hφ₄, hσbar_prog, hσbar_hs, hσbar_ae, hσbar_int, _, hσbar_weak, hσbar_I⟩ :=
    exists_subseq_tendsto_weak_hs hβ e (Real.sqrt_nonneg Cσ)
      (fun k ↦ (hIm (φ₁₃ k)).isStronglyProgressiveOn)
      (fun k t ht ω ↦ (hIm (φ₁₃ k)).isHilbertSchmidt ht ω)
      (fun k ↦ (hIm (φ₁₃ k)).ae_integrableOn_hilbertSchmidtNorm_sq)
      (fun k ↦ (hIm (φ₁₃ k)).integrable_integral_hilbertSchmidtNorm_sq)
      (fun k ↦ (hσm_le (φ₁₃ k)).trans_eq (Real.sq_sqrt hCσ_nn).symm)
  let φ₁₄ : ℕ → ℕ := φ₁₃ ∘ φ₄
  have hφ₁₄ : StrictMono φ₁₄ := hφ₁₃.comp hφ₄
  let XT_lp : ℕ → Lp Hn 2 P := fun k ↦ ((hXm_sup (φ₁₄ k)).memLp_eval le_rfl).toLp _
  have hXT_bd (k : ℕ) : ‖XT_lp k‖ ≤ Real.sqrt CS2 := by
    have hsq : ‖XT_lp k‖ ^ 2 ≤ CS2 := by
      have h1 : ‖XT_lp k‖ ^ 2 = ∫ ω, ‖Xm (φ₁₄ k) T ω‖ ^ 2 ∂P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [((hXm_sup (φ₁₄ k)).memLp_eval le_rfl).coeFn_toLp] with ω hω
        rw [hω, real_inner_self_eq_norm_sq]
      rw [h1]
      refine (integral_mono ((hXm_sup (φ₁₄ k)).memLp_eval le_rfl).norm.integrable_sq
        ((hXm_sup (φ₁₄ k)).memLp_sSup_norm.integrable_sq) fun ω ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_sSup_image_Iic le_rfl ((hXm_sup (φ₁₄ k)).continuousOn_path ω)) 2).trans
        (hXm_S2 (φ₁₄ k))
    exact Real.le_sqrt_of_sq_le hsq
  obtain ⟨φ₅, ξT_lp, hφ₅, _, hξT_weak⟩ :=
    exists_subseq_tendsto_weak_lp_of_uniformConvex (E := Hn) (p := 2)
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hXT_bd
  let φ : ℕ → ℕ := φ₁₄ ∘ φ₅
  have hφ : StrictMono φ := hφ₁₄.comp hφ₅
  have hXbar_weak_φ : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ Hn),
      MemLp ψ (ENNReal.ofReal q) μa →
      Tendsto (fun k ↦ ∫ r, ψ r (Xm (φ k) r.1.1 r.2) ∂μa) atTop
        (𝓝 (∫ r, ψ r (Xbar r.1.1 r.2) ∂μa)) := fun ψ hψ ↦
    (hXbar_weak ψ hψ).comp (hφ₂.comp (hφ₃.comp (hφ₄.comp hφ₅))).tendsto_atTop
  have hXbar2_weak_φ : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ Hn),
      MemLp ψ 2 μa →
      Tendsto (fun k ↦ ∫ r, ψ r (Xm (φ k) r.1.1 r.2) ∂μa) atTop
        (𝓝 (∫ r, ψ r (Xbar2 r.1.1 r.2) ∂μa)) := fun ψ hψ ↦ by
    have h2 : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 := by
      rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num]; simp
    exact (hXbar2_weak ψ (h2 ▸ hψ)).comp (hφ₃.comp (hφ₄.comp hφ₅)).tendsto_atTop
  have hbbar_weak_φ : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ Hn),
      MemLp ψ (ENNReal.ofReal p) μa →
      Tendsto (fun k ↦ ∫ r, ψ r (bm (φ k) r.1.1 r.2) ∂μa) atTop
        (𝓝 (∫ r, ψ r (bbar r.1.1 r.2) ∂μa)) := fun ψ hψ ↦
    (hbbar_weak ψ (hq_conj.symm ▸ hψ)).comp (hφ₄.comp hφ₅).tendsto_atTop
  have hσbar_weak_φ : ∀ (Ψ : ℝ≥0 → Ω → (U →L[ℝ] Hn)),
      IsStronglyProgressiveOn ℱ T Ψ → (∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt) →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
      Tendsto (fun k ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪hsToColumns e (σm (φ k) s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P) atTop
        (𝓝 (∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪hsToColumns e (σbar s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P)) :=
    fun Ψ h1 h2 h3 h4 ↦ (hσbar_weak Ψ h1 h2 h3 h4).comp hφ₅.tendsto_atTop
  obtain ⟨Ibar, hIbar, _, _, _⟩ :=
    hβ.exists_isCylindricalHSWienerIntegral e T hσbar_prog hσbar_hs hσbar_ae hσbar_int
  have hIbar_weak_φ : ∀ t ≤ T, ∀ Y : Ω → Hn, MemLp Y 2 P →
      Tendsto (fun k ↦ ∫ ω, ⟪Im (φ k) t ω, Y ω⟫_ℝ ∂P) atTop
        (𝓝 (∫ ω, ⟪Ibar t ω, Y ω⟫_ℝ ∂P)) := fun t ht Y hY ↦
    (hσbar_I (fun k ↦ Im (φ₁₃ k)) Ibar (fun k ↦ hIm (φ₁₃ k)) hIbar t ht Y hY).comp
      hφ₅.tendsto_atTop
  have hξT_weak_φ : ∀ Y : Ω → Hn, MemLp Y 2 P →
      Tendsto (fun k ↦ ∫ ω, ⟪Xm (φ k) T ω, Y ω⟫_ℝ ∂P) atTop
        (𝓝 (∫ ω, ⟪(ξT_lp : Ω → Hn) ω, Y ω⟫_ℝ ∂P)) := fun Y hY ↦ by
    have hlim := (tendsto_toWeakSpace_iff_forall_dual.mp hξT_weak) (innerSL ℝ (hY.toLp Y))
    have hEq_lim : ((innerSL ℝ (hY.toLp Y)) ξT_lp) =
        ∫ ω, ⟪(ξT_lp : Ω → Hn) ω, Y ω⟫_ℝ ∂P := by
      rw [innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hY.coeFn_toLp] with ω h2
      rw [h2, real_inner_comm]
    rw [hEq_lim] at hlim
    refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((hXm_sup (φ k)).memLp_eval le_rfl).coeFn_toLp, hY.coeFn_toLp] with ω h1 h2
    dsimp only [XT_lp, φ, Function.comp_apply] at h1 ⊢
    rw [h1, h2, real_inner_comm]
  -- Step 2: Build everywhere-integrable drift blim and continuous modification Xlim
  have hbbar_L1_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ bbar s.toNNReal ω) (Icc (0 : ℝ) T) :=
    hbbar_ae.mono fun ω hω ↦ ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hω).mono'
      (stronglyMeasurable_eval_of_progressive hbbar_prog ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦
        self_le_one_add_rpow hq (norm_nonneg _))
  let badB : Set Ω := {ω | ¬ IntegrableOn (fun s : ℝ ↦ bbar s.toNNReal ω) (Icc (0 : ℝ) T)}
  let Nb : Set Ω := toMeasurable P badB
  have hPNb : P Nb = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hbbar_L1_ae
  have hNb0 : MeasurableSet[ℱ 0] Nb :=
    hβ.measurableSet_zero_of_null (measurableSet_toMeasurable P badB) hPNb
  let blim : ℝ≥0 → Ω → Hn := fun s ω ↦ if ω ∈ Nb then 0 else bbar s ω
  have hblim_prog : IsStronglyProgressiveOn ℱ T blim := fun t ht ↦ by
    have hm : @MeasurableSet (Iic t × Ω) (Subtype.instMeasurableSpace.prod (ℱ t))
        {r | r.2 ∈ Nb} :=
      (@measurable_snd (Iic t) Ω Subtype.instMeasurableSpace (ℱ t)) (ℱ.mono zero_le _ hNb0)
    exact StronglyMeasurable.ite hm stronglyMeasurable_const (hbbar_prog t ht)
  have hblim_int_all : ∀ ω,
      IntegrableOn (fun s : ℝ ↦ blim s.toNNReal ω) (Icc (0 : ℝ) T) := fun ω ↦ by
    by_cases hω : ω ∈ Nb
    · simp only [blim, hω, ↓reduceIte]; exact integrableOn_zero
    · simp only [blim, hω, ↓reduceIte]
      by_contra hnot
      exact hω (subset_toMeasurable P badB hnot)
  have hblim_eq_bbar_ae : ∀ᵐ ω ∂P, ∀ s, blim s ω = bbar s ω := by
    filter_upwards [compl_mem_ae_iff.mpr hPNb] with ω hω s
    have hω' : ω ∉ Nb := hω
    simp [blim, hω']
  have hblim_q_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖blim s.toNNReal ω‖ ^ q) (Icc (0 : ℝ) T) := by
    filter_upwards [hbbar_ae, hblim_eq_bbar_ae] with ω hω heq
    exact hω.congr (Eventually.of_forall fun s ↦ by dsimp only; rw [heq s.toNNReal])
  have hblim_q_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ ^ q) P :=
    hbbar_int.congr (hblim_eq_bbar_ae.mono fun ω heq ↦
      setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by rw [heq s.toNNReal])
  let Xlim : ℝ≥0 → Ω → Hn := fun t ω ↦ ξ ω + (∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω) + Ibar t ω
  have hXlim_cont : ∀ ω, ContinuousOn (fun t ↦ Xlim t ω) (Iic T) := fun ω ↦
    (continuousOn_const.add (continuousOn_setIntegral_Icc_nnreal_sde (hblim_int_all ω))).add
      (hIbar.hasContinuousSupMoment.continuousOn_path ω)
  have hXlim_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Xlim t) := fun t ht ↦
    ((hξ_meas.mono (ℱ.mono zero_le)).add
      (hblim_prog.stronglyMeasurable_setIntegral_Icc ht)).add
      (hIbar.hasContinuousSupMoment.stronglyAdapted ht)
  have hXlim_prog : IsStronglyProgressiveOn ℱ T Xlim :=
    isStronglyProgressiveOn_of_continuousOn hXlim_adapt hXlim_cont
  -- Step 3: Weak convergence of Xm (φ k) t to Xlim t for bounded measurable Y
  have hbm_lp : ∀ m, MemLp (fun r : Set.Iic T × Ω ↦ bm m r.1.1 r.2) (ENNReal.ofReal q) μa :=
    fun m ↦ (memLp_prog_and_amb_of_iterated_rpow hq_pos (hbm_prog m) (hbmq_ae m) (hbmq_int m)).2
  have hblim_lp : MemLp (fun r : Set.Iic T × Ω ↦ blim r.1.1 r.2) (ENNReal.ofReal q) μa :=
    (memLp_prog_and_amb_of_iterated_rpow hq_pos hblim_prog hblim_q_ae hblim_q_int).2
  have hblim_weak_φ : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ Hn),
      MemLp ψ (ENNReal.ofReal p) μa →
      Tendsto (fun k ↦ ∫ r, ψ r (bm (φ k) r.1.1 r.2) ∂μa) atTop
        (𝓝 (∫ r, ψ r (blim r.1.1 r.2) ∂μa)) := fun ψ hψ ↦ by
    have heq_int : ∫ r, ψ r (bbar r.1.1 r.2) ∂μa = ∫ r, ψ r (blim r.1.1 r.2) ∂μa := by
      refine integral_congr_ae ?_
      have hm : MeasurableSet {r : Set.Iic T × Ω | blim r.1.1 r.2 = bbar r.1.1 r.2} := by
        have hsm_n : StronglyMeasurable
            (fun r : Set.Iic T × Ω ↦ ‖blim r.1.1 r.2 - bbar r.1.1 r.2‖) :=
          continuous_norm.comp_stronglyMeasurable
            ((hblim_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)).sub
              (hbbar_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)))
        have heq_set : {r : Set.Iic T × Ω | blim r.1.1 r.2 = bbar r.1.1 r.2} =
            (fun r : Set.Iic T × Ω ↦ ‖blim r.1.1 r.2 - bbar r.1.1 r.2‖) ⁻¹' {0} := by
          ext r; simp [sub_eq_zero]
        rw [heq_set]
        exact hsm_n.measurable (measurableSet_singleton 0)
      filter_upwards [ae_prodAmbMeasure_of_ae_ae hm (hblim_eq_bbar_ae.mono fun ω hω ↦
        Eventually.of_forall fun s ↦ hω _)] with r hr
      rw [hr]
    rw [← heq_int]
    exact hbbar_weak_φ ψ hψ
  have hXlim_weak_bdd : ∀ t ≤ T, ∀ Y : Ω → Hn, StronglyMeasurable Y → (∀ ω, ‖Y ω‖ ≤ 1) →
      Tendsto (fun k ↦ ∫ ω, ⟪Xm (φ k) t ω, Y ω⟫_ℝ ∂P) atTop
        (𝓝 (∫ ω, ⟪Xlim t ω, Y ω⟫_ℝ ∂P)) := by
    intro t ht Y hY_sm hY_bd
    have hY_top : MemLp Y ∞ P := memLp_top_of_bound hY_sm.aestronglyMeasurable 1
      (Eventually.of_forall hY_bd)
    have hY_p : MemLp Y (ENNReal.ofReal p) P := hY_top.mono_exponent le_top
    have hY_2 : MemLp Y 2 P := hY_top.mono_exponent le_top
    have hterm2 := tendsto_integral_setIntegral_inner_of_weak hp
      (fun k ↦ hbm_ae (φ k)) (Eventually.of_forall hblim_int_all)
      (fun k ↦ (hbm_prog (φ k)).stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))
      (hblim_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))
      (fun k ↦ hbm_lp (φ k)) hblim_lp hblim_weak_φ ht hY_p
    have hterm3 := hIbar_weak_φ t ht Y hY_2
    have hsum := ((tendsto_const_nhds (x := ∫ ω, ⟪ξ ω, Y ω⟫_ℝ ∂P)).add hterm2).add hterm3
    have hξY : Integrable (fun ω ↦ ⟪ξ ω, Y ω⟫_ℝ) P := integrable_inner_of_memLp_two hξ_lp hY_2
    have hblimY : Integrable (fun ω ↦ ⟪∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω, Y ω⟫_ℝ) P := by
      have hsm : StronglyMeasurable
          (fun ω ↦ ⟪∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω, Y ω⟫_ℝ) :=
        ((hblim_prog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)).inner (𝕜 := ℝ) hY_sm
      have hbd_int :
          Integrable (fun ω ↦ (T : ℝ) + ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ ^ q) P :=
        (integrable_const _).fun_add hblim_q_int
      refine hbd_int.mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hblim_q_ae] with ω hω
      rw [Real.norm_eq_abs]
      calc |⟪∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω, Y ω⟫_ℝ|
          ≤ ‖∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω‖ * ‖Y ω‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω‖ * 1 :=
            mul_le_mul_of_nonneg_left (hY_bd ω) (norm_nonneg _)
        _ ≤ ∫ s in Icc (0 : ℝ) t, ‖blim s.toNNReal ω‖ := by
            rw [mul_one]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ :=
            setIntegral_mono_set (hblim_int_all ω).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))
        _ ≤ ∫ s in Icc (0 : ℝ) T, (1 + ‖blim s.toNNReal ω‖ ^ q) :=
            setIntegral_mono_on (hblim_int_all ω).norm
              ((integrableOn_const (hs := measure_Icc_lt_top.ne)).fun_add hω) measurableSet_Icc
              fun s _ ↦ self_le_one_add_rpow hq (norm_nonneg _)
        _ = (T : ℝ) + ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ ^ q := by
            rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hω,
              setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
    have hIbarY : Integrable (fun ω ↦ ⟪Ibar t ω, Y ω⟫_ℝ) P :=
      integrable_inner_of_memLp_two (hIbar.hasContinuousSupMoment.memLp_eval ht) hY_2
    have hrhs : (∫ ω, ⟪ξ ω, Y ω⟫_ℝ ∂P) +
        (∫ ω, ⟪∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω, Y ω⟫_ℝ ∂P) +
        (∫ ω, ⟪Ibar t ω, Y ω⟫_ℝ ∂P) = ∫ ω, ⟪Xlim t ω, Y ω⟫_ℝ ∂P := by
      rw [← integral_add hξY hblimY, ← integral_add (hξY.fun_add hblimY) hIbarY]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [Xlim, inner_add_left]
    rw [hrhs] at hsum
    refine hsum.congr' (Eventually.of_forall fun k ↦ ?_)
    have hbmY : Integrable (fun ω ↦ ⟪∫ s in Icc (0 : ℝ) t, bm (φ k) s.toNNReal ω, Y ω⟫_ℝ) P := by
      have hsm : StronglyMeasurable
          (fun ω ↦ ⟪∫ s in Icc (0 : ℝ) t, bm (φ k) s.toNNReal ω, Y ω⟫_ℝ) :=
        (((hbm_prog (φ k)).stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)).inner
          (𝕜 := ℝ) hY_sm
      have hbd_int : Integrable (fun ω ↦ (T : ℝ) +
          ∫ s in Icc (0 : ℝ) T, ‖bm (φ k) s.toNNReal ω‖ ^ q) P :=
        (integrable_const _).fun_add (hbmq_int (φ k))
      refine hbd_int.mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hbm_ae (φ k), hbmq_ae (φ k)] with ω hbω hqω
      rw [Real.norm_eq_abs]
      calc |⟪∫ s in Icc (0 : ℝ) t, bm (φ k) s.toNNReal ω, Y ω⟫_ℝ|
          ≤ ‖∫ s in Icc (0 : ℝ) t, bm (φ k) s.toNNReal ω‖ * ‖Y ω‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖∫ s in Icc (0 : ℝ) t, bm (φ k) s.toNNReal ω‖ * 1 :=
            mul_le_mul_of_nonneg_left (hY_bd ω) (norm_nonneg _)
        _ ≤ ∫ s in Icc (0 : ℝ) t, ‖bm (φ k) s.toNNReal ω‖ := by
            rw [mul_one]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ s in Icc (0 : ℝ) T, ‖bm (φ k) s.toNNReal ω‖ :=
            setIntegral_mono_set hbω.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))
        _ ≤ ∫ s in Icc (0 : ℝ) T, (1 + ‖bm (φ k) s.toNNReal ω‖ ^ q) :=
            setIntegral_mono_on hbω.norm
              ((integrableOn_const (hs := measure_Icc_lt_top.ne)).fun_add hqω) measurableSet_Icc
              fun s _ ↦ self_le_one_add_rpow hq (norm_nonneg _)
        _ = (T : ℝ) + ∫ s in Icc (0 : ℝ) T, ‖bm (φ k) s.toNNReal ω‖ ^ q := by
            rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hqω,
              setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
    have hImY : Integrable (fun ω ↦ ⟪Im (φ k) t ω, Y ω⟫_ℝ) P :=
      integrable_inner_of_memLp_two ((hIm (φ k)).hasContinuousSupMoment.memLp_eval ht) hY_2
    rw [← integral_add hξY hbmY, ← integral_add (hξY.fun_add hbmY) hImY]
    refine integral_congr_ae ?_
    filter_upwards [hrep_m (φ k)] with ω hω
    rw [hω t ht, inner_add_left, inner_add_left]
  -- Step 4: Identify ξT_lp =ᵐ[P] Xlim T, Xbar2 =ᵐ[μa] Xbar, and Xbar =ᵐ[μa] Xlim
  have hXlim_int_eval (t : ℝ≥0) (ht : t ≤ T) : Integrable (Xlim t) P := by
    refine ((hξ_lp.integrable one_le_two).fun_add ?_).fun_add
      ((hIbar.hasContinuousSupMoment.memLp_eval ht).integrable one_le_two)
    have hsm := (hblim_prog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)
    refine ((integrable_const (T : ℝ)).fun_add hblim_q_int).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hblim_q_ae] with ω hω
    calc ‖∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω‖
        ≤ ∫ s in Icc (0 : ℝ) t, ‖blim s.toNNReal ω‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ :=
          setIntegral_mono_set (hblim_int_all ω).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))
      _ ≤ ∫ s in Icc (0 : ℝ) T, (1 + ‖blim s.toNNReal ω‖ ^ q) :=
          setIntegral_mono_on (hblim_int_all ω).norm
            ((integrableOn_const (hs := measure_Icc_lt_top.ne)).fun_add hω) measurableSet_Icc
            fun s _ ↦ self_le_one_add_rpow hq (norm_nonneg _)
      _ = (T : ℝ) + ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ ^ q := by
          rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hω,
            setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  have hξT_eq_XlimT : (ξT_lp : Ω → Hn) =ᵐ[P] Xlim T := by
    refine ae_eq_of_forall_setIntegral_inner_onb ((Lp.memLp ξT_lp).integrable one_le_two)
      (hXlim_int_eval T le_rfl) fun i W hW ↦ ?_
    let b := stdOrthonormalBasis ℝ Hn
    let Y : Ω → Hn := W.indicator (fun _ ↦ b i)
    have hY_sm : StronglyMeasurable Y := stronglyMeasurable_const.indicator hW
    have hY_bd : ∀ ω, ‖Y ω‖ ≤ 1 := fun ω ↦ by
      by_cases hω : ω ∈ W
      · simp [Y, hω, b.orthonormal.1 i]
      · simp [Y, hω]
    have hY_2 : MemLp Y 2 P :=
      (memLp_top_of_bound hY_sm.aestronglyMeasurable 1 (Eventually.of_forall hY_bd)).mono_exponent
        le_top
    have h1 := hξT_weak_φ Y hY_2
    have h2 := hXlim_weak_bdd T le_rfl Y hY_sm hY_bd
    have heq := tendsto_nhds_unique h1 h2
    have hW1 : ∫ ω, ⟪(ξT_lp : Ω → Hn) ω, Y ω⟫_ℝ ∂P = ∫ ω in W, ⟪(ξT_lp : Ω → Hn) ω, b i⟫_ℝ ∂P := by
      rw [← integral_indicator hW]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ W <;> simp [Y, hω]
    have hW2 : ∫ ω, ⟪Xlim T ω, Y ω⟫_ℝ ∂P = ∫ ω in W, ⟪Xlim T ω, b i⟫_ℝ ∂P := by
      rw [← integral_indicator hW]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ W <;> simp [Y, hω]
    rw [← hW1, ← hW2, heq]
  have hXbar_lp : MemLp (fun r : Set.Iic T × Ω ↦ Xbar r.1.1 r.2) (ENNReal.ofReal p) μa :=
    (memLp_prog_and_amb_of_iterated_rpow hp_pos hXbar_prog hXbar_ae hXbar_int).2
  have hXbar2_lp : MemLp (fun r : Set.Iic T × Ω ↦ Xbar2 r.1.1 r.2) 2 μa := by
    have h := (memLp_prog_and_amb_of_iterated_rpow zero_lt_two hXbar2_prog hXbar2_ae hXbar2_int).2
    simpa using h
  have hXbar2_eq_Xbar : (fun r : Set.Iic T × Ω ↦ Xbar2 r.1.1 r.2) =ᵐ[μa]
      fun r : Set.Iic T × Ω ↦ Xbar r.1.1 r.2 := by
    have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      exact (ENNReal.ofReal_le_ofReal_iff hp_pos.le).mpr hp.le
    refine ae_eq_of_forall_setIntegral_inner_onb (hXbar2_lp.integrable one_le_two)
      (hXbar_lp.integrable hpE_ge) fun i W hW ↦ ?_
    let b := stdOrthonormalBasis ℝ Hn
    let ψ : Set.Iic T × Ω → StrongDual ℝ Hn := W.indicator (fun _ ↦ innerSL ℝ (b i))
    have hψ_sm : StronglyMeasurable ψ := stronglyMeasurable_const.indicator hW
    have hψ_top : MemLp ψ ∞ μa := memLp_top_of_bound hψ_sm.aestronglyMeasurable 1
      (Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ W
        · simp only [ψ, Set.indicator_of_mem hr]
          exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
            rw [innerSL_apply_apply, Real.norm_eq_abs, one_mul]
            exact (abs_real_inner_le_norm _ _).trans
              (by rw [b.orthonormal.1 i, one_mul]))
        · simp [ψ, hr])
    have heq := tendsto_nhds_unique (hXbar2_weak_φ ψ (hψ_top.mono_exponent le_top))
      (hXbar_weak_φ ψ (hψ_top.mono_exponent le_top))
    have hW1 : ∫ r, ψ r (Xbar2 r.1.1 r.2) ∂μa = ∫ r in W, ⟪Xbar2 r.1.1 r.2, b i⟫_ℝ ∂μa := by
      rw [← integral_indicator hW]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ W <;> simp [ψ, hr, real_inner_comm]
    have hW2 : ∫ r, ψ r (Xbar r.1.1 r.2) ∂μa = ∫ r in W, ⟪Xbar r.1.1 r.2, b i⟫_ℝ ∂μa := by
      rw [← integral_indicator hW]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ W <;> simp [ψ, hr, real_inner_comm]
    rw [← hW1, ← hW2, heq]
  have hXlim_int_amb : Integrable (fun r : Set.Iic T × Ω ↦ Xlim r.1.1 r.2) μa := by
    have hsm : StronglyMeasurable (fun r : Set.Iic T × Ω ↦ Xlim r.1.1 r.2) :=
      hXlim_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
    have hbd_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |‖Xlim s.toNNReal ω‖|) (Icc (0 : ℝ) T) :=
      Eventually.of_forall fun ω ↦
        (continuous_norm.comp_continuousOn ((hXlim_cont ω).comp
          continuous_real_toNNReal.continuousOn
          fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
            Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc.norm
    have hbd_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |‖Xlim s.toNNReal ω‖|) P := by
      have hnp : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |‖Xlim r ω‖|) := fun r hr ↦
        (continuous_abs.comp continuous_norm).comp_stronglyMeasurable (hXlim_prog r hr)
      have hsm_i := (hnp.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
      have hdom : Integrable (fun ω ↦ (T : ℝ) * (‖ξ ω‖ + ((T : ℝ) +
          ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ ^ q) +
          sSup ((fun r : ℝ≥0 ↦ ‖Ibar r ω‖) '' Iic T))) P :=
        ((((hξ_lp.integrable one_le_two).norm.fun_add
          ((integrable_const (T : ℝ)).fun_add hblim_q_int)).fun_add
          (hIbar.hasContinuousSupMoment.memLp_sSup_norm.integrable one_le_two)).const_mul (T : ℝ))
      refine hdom.mono' hsm_i.aestronglyMeasurable ?_
      filter_upwards [hblim_q_ae] with ω hω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
      have hle : ∫ s in Icc (0 : ℝ) T, |‖Xlim s.toNNReal ω‖| ≤
          ∫ _ in Icc (0 : ℝ) T, (‖ξ ω‖ + ((T : ℝ) + ∫ r in Icc (0 : ℝ) T, ‖blim r.toNNReal ω‖ ^ q) +
            sSup ((fun r : ℝ≥0 ↦ ‖Ibar r ω‖) '' Iic T)) := by
        have hpath : IntegrableOn (fun s : ℝ ↦ |‖Xlim s.toNNReal ω‖|) (Icc (0 : ℝ) T) :=
          (continuous_abs.comp continuous_norm).comp_continuousOn ((hXlim_cont ω).comp
            continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
              Real.toNNReal_le_iff_le_coe.mpr hs.2) |>.integrableOn_Icc
        refine setIntegral_mono_on hpath (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun s hs ↦ ?_
        rw [abs_of_nonneg (norm_nonneg _)]
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have h1 : ‖Xlim s.toNNReal ω‖ ≤ ‖ξ ω‖ + ‖∫ r in Icc (0 : ℝ) s.toNNReal, blim r.toNNReal ω‖ +
            ‖Ibar s.toNNReal ω‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have h2 : ‖∫ r in Icc (0 : ℝ) s.toNNReal, blim r.toNNReal ω‖ ≤
            (T : ℝ) + ∫ r in Icc (0 : ℝ) T, ‖blim r.toNNReal ω‖ ^ q := by
          calc ‖∫ r in Icc (0 : ℝ) s.toNNReal, blim r.toNNReal ω‖
              ≤ ∫ r in Icc (0 : ℝ) s.toNNReal, ‖blim r.toNNReal ω‖ :=
                  norm_integral_le_integral_norm _
            _ ≤ ∫ r in Icc (0 : ℝ) T, ‖blim r.toNNReal ω‖ :=
                setIntegral_mono_set (hblim_int_all ω).norm
                  (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hsT)))
            _ ≤ ∫ r in Icc (0 : ℝ) T, (1 + ‖blim r.toNNReal ω‖ ^ q) :=
                setIntegral_mono_on (hblim_int_all ω).norm
                  ((integrableOn_const (hs := measure_Icc_lt_top.ne)).fun_add hω) measurableSet_Icc
                  fun r _ ↦ self_le_one_add_rpow hq (norm_nonneg _)
            _ = (T : ℝ) + ∫ r in Icc (0 : ℝ) T, ‖blim r.toNNReal ω‖ ^ q := by
                rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hω,
                  setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, sub_zero,
                  ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
        have h3 : ‖Ibar s.toNNReal ω‖ ≤ sSup ((fun r : ℝ≥0 ↦ ‖Ibar r ω‖) '' Iic T) :=
          norm_le_sSup_image_Iic hsT (hIbar.hasContinuousSupMoment.continuousOn_path ω)
        linarith
      refine hle.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
    have hn_int := (integrable_prodAmb_of_iterated_abs (g := fun r ω ↦ ‖Xlim r ω‖)
      (fun r hr ↦ continuous_norm.comp_stronglyMeasurable (hXlim_prog r hr)) hbd_ae hbd_int).1
    exact (integrable_norm_iff hsm.aestronglyMeasurable).mp hn_int
  have hXbar_eq_Xlim : (fun r : Set.Iic T × Ω ↦ Xbar r.1.1 r.2) =ᵐ[μa]
      fun r : Set.Iic T × Ω ↦ Xlim r.1.1 r.2 :=
    ae_eq_prodAmb_of_weak_eval hp (fun k ↦ hXm_sup (φ k)) (fun k ↦ hXm_S2 (φ k))
      hXbar_lp hXlim_prog hXlim_int_amb hXbar_weak_φ hXlim_weak_bdd
  -- Step 5: Transfer L^p integrability and upgrade Xlim to HasContinuousSupMoment ℱ P T 2 Xlim
  have hXlim_ae_eq : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)),
      Xbar s.toNNReal ω = Xlim s.toNNReal ω := by
    filter_upwards [ae_ae_of_ae_prodAmbMeasure hXbar_eq_Xlim] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Icc, hω] with s hs heq
    rwa [toIic_val_of_mem hs] at heq
  have hXlim_p_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖Xlim s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) := by
    filter_upwards [hXbar_ae, hXlim_ae_eq] with ω hω heq
    exact hω.congr (heq.mono fun s hs ↦ by dsimp only; rw [hs])
  have hXlim_p_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Xlim s.toNNReal ω‖ ^ p) P :=
    hXbar_int.congr (hXlim_ae_eq.mono fun ω heq ↦
      integral_congr_ae (heq.mono fun s hs ↦ by dsimp only; rw [hs]))
  have hjXlim_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖j (Xlim r ω)‖ ^ p) := fun r hr ↦
    (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
      (j.continuous.comp_stronglyMeasurable (hXlim_prog r hr))
  have hjXlim_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖j (Xlim s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T) :=
    hXlim_p_ae.mono fun ω hω ↦ (hω.const_mul (‖j‖ ^ p)).mono'
      (stronglyMeasurable_eval_of_progressive hjXlim_prog ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
          ← Real.mul_rpow (norm_nonneg j) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm _) hp_pos.le)
  have hjXlim_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖j (Xlim s.toNNReal ω)‖ ^ p) P := by
    have hsm := (hjXlim_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hXlim_p_int.const_mul (‖j‖ ^ p)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hXlim_p_ae, hjXlim_ae] with ω hXω hjω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p), ← integral_const_mul]
    refine setIntegral_mono_on hjω (hXω.const_mul (‖j‖ ^ p)) measurableSet_Icc fun s _ ↦ ?_
    rw [← Real.mul_rpow (norm_nonneg j) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm _) hp_pos.le
  have hblimXlim_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |⟪blim s.toNNReal ω, Xlim s.toNNReal ω⟫_ℝ|) P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |⟪blim r ω, Xlim r ω⟫_ℝ|) := fun r hr ↦
      continuous_abs.comp_stronglyMeasurable ((hblim_prog r hr).inner (hXlim_prog r hr))
    have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    have hconj : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp, by
      dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
    refine ((hXlim_p_int.div_const p).fun_add (hblim_q_int.div_const q)).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [hXlim_p_ae, hblim_q_ae] with ω hXω hbω
    have habs_ω :=
      (integrableOn_inner_of_continuousOn_sde (b := fun r ↦ blim r ω)
        (hblim_int_all ω) (hXlim_cont ω)).abs
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_div, ← integral_div, ← integral_add (hXω.div_const p) (hbω.div_const q)]
    refine setIntegral_mono_on habs_ω ((hXω.div_const p).fun_add (hbω.div_const q))
      measurableSet_Icc fun s _ ↦ ?_
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [mul_comm]
      exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hconj)
  have hXlim_sup : HasContinuousSupMoment ℱ P T 2 Xlim :=
    (hasContinuousSupMoment_of_hilbert_semimartingale hβ hξ_meas hξ_lp hXlim_prog hXlim_cont
      hblim_prog (Eventually.of_forall hblim_int_all) hIbar (Eventually.of_forall fun _ _ _ ↦ rfl)
      (g := fun ω ↦ ∫ s in Icc (0 : ℝ) T, |⟪blim s.toNNReal ω, Xlim s.toNNReal ω⟫_ℝ|)
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
      hblimXlim_int (Eventually.of_forall fun ω t ht ↦ by
        have hi : IntegrableOn (fun s : ℝ ↦ ⟪blim s.toNNReal ω, Xlim s.toNNReal ω⟫_ℝ)
            (Icc (0 : ℝ) T) :=
          integrableOn_inner_of_continuousOn_sde (b := fun r ↦ blim r ω)
            (hblim_int_all ω) (hXlim_cont ω)
        have hi_abs : IntegrableOn (fun s : ℝ ↦ |⟪blim s.toNNReal ω, Xlim s.toNNReal ω⟫_ℝ|)
            (Icc (0 : ℝ) T) := by
          simpa only [IntegrableOn, Real.norm_eq_abs] using hi.norm
        have hsub : Icc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) (T : ℝ) :=
          Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
        calc ∫ s in Icc (0 : ℝ) t, ⟪blim s.toNNReal ω, Xlim s.toNNReal ω⟫_ℝ
            ≤ ∫ s in Icc (0 : ℝ) t, |⟪blim s.toNNReal ω, Xlim s.toNNReal ω⟫_ℝ| :=
                setIntegral_mono_on (hi.mono_set hsub) (hi_abs.mono_set hsub) measurableSet_Icc
                  fun _ _ ↦ le_abs_self _
          _ ≤ ∫ s in Icc (0 : ℝ) T, |⟪blim s.toNNReal ω, Xlim s.toNNReal ω⟫_ℝ| :=
                setIntegral_mono_set hi_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  (Eventually.of_forall hsub))).1
  refine ⟨φ, Xlim, blim, σbar, Ibar, hφ, hXlim_sup, hblim_prog, hblim_int_all, hIbar,
    Eventually.of_forall (fun _ _ _ ↦ rfl), hXlim_p_ae, hXlim_p_int, hjXlim_ae, hjXlim_int,
    hblim_q_ae, hblim_q_int, hblimXlim_int, ?_, ?_, hblim_weak_φ, hσbar_weak_φ, ?_⟩
  · intro ψ hψ
    have heq : (∫ r, ψ r (Xbar r.1.1 r.2) ∂μa) = ∫ r, ψ r (Xlim r.1.1 r.2) ∂μa :=
      integral_congr_ae (hXbar_eq_Xlim.mono fun r hr ↦ congrArg (ψ r) hr)
    rw [← heq]; exact hXbar_weak_φ ψ hψ
  · intro ψ hψ
    have heq : (∫ r, ψ r (Xbar2 r.1.1 r.2) ∂μa) = ∫ r, ψ r (Xlim r.1.1 r.2) ∂μa :=
      integral_congr_ae ((hXbar2_eq_Xbar.trans hXbar_eq_Xlim).mono fun r hr ↦ congrArg (ψ r) hr)
    rw [← heq]; exact hXbar2_weak_φ ψ hψ
  · intro Y hY
    have heq : (∫ ω, ⟪(ξT_lp : Ω → Hn) ω, Y ω⟫_ℝ ∂P) = ∫ ω, ⟪Xlim T ω, Y ω⟫_ℝ ∂P :=
      integral_congr_ae (hξT_eq_XlimT.mono fun ω hω ↦ congrArg (fun x ↦ ⟪x, Y ω⟫_ℝ) hω)
    rw [← heq]; exact hξT_weak_φ Y hY

theorem tendsto_zero_of_abs_le_young {a b : ℕ → ℝ} {p q C : ℝ}
    (hp : 1 < p) (hq : q = p / (p - 1)) (hC : 0 ≤ C)
    (ha_nn : ∀ k, 0 ≤ a k) (ha_lim : Tendsto a atTop (𝓝 0))
    (hbound : ∀ k, ∀ δ : ℝ, 0 < δ → |b k| ≤ (δ ^ (-q) / q) * a k + (δ ^ p / p) * C) :
    Tendsto b atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by rw [hq]; positivity
  let δ : ℝ := (ε * p / (2 * (C + 1))) ^ (1 / p)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδp : δ ^ p = ε * p / (2 * (C + 1)) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hC_term : (δ ^ p / p) * C < ε / 2 := by
    rw [hδp]
    have h1 : ε * p / (2 * (C + 1)) / p * C = (ε / 2) * (C / (C + 1)) := by
      field_simp [hp_pos.ne', (show (0 : ℝ) < C + 1 by linarith).ne']
    rw [h1]
    have hlt : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  have hfac_pos : 0 < δ ^ (-q) / q := by
    exact div_pos (Real.rpow_pos_of_pos hδ_pos _) hq_pos
  have hlim' : Tendsto (fun k ↦ (δ ^ (-q) / q) * a k) atTop (𝓝 0) := by
    simpa using ha_lim.const_mul (δ ^ (-q) / q)
  obtain ⟨N, hN⟩ :=
    (hlim'.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))).exists_forall_of_atTop
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have _ := ha_nn k
  linarith [hbound k δ hδ_pos, hN k hk]

/-- Strong progressivity of the Galerkin drift vector evaluated along any strongly progressive
process `ψ : ℝ≥0 → Ω → galerkinHilbert ι d n`, proved via `galerkinBasis` expansion and
`inner_galerkinDriftVec` without unfolding `galerkinDriftVec`. -/
theorem isStronglyProgressiveOn_galerkinDriftVec_comp {Ω κ U V H : Type*}
    {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (d : ℕ → V) (n : ℕ)
    {ψ : ℝ≥0 → Ω → galerkinHilbert ι d n} (hψ_prog : IsStronglyProgressiveOn ℱ T ψ) :
    IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (ψ s ω)) := by
  let j := galerkinLift ι hadm.injective_embed d n
  let b := stdOrthonormalBasis ℝ (galerkinHilbert ι d n)
  have hjψ : IsStronglyProgressiveOn ℱ T (fun s ω ↦ j (ψ s ω)) := fun r hr ↦
    j.continuous.comp_stronglyMeasurable (hψ_prog r hr)
  intro t ht
  have heq : (fun q : Set.Iic t × Ω ↦
      galerkinDriftVec ι hadm.injective_embed d n (A q.1.1 q.2) (ψ q.1.1 q.2)) =
      fun q ↦ ∑ i, (A q.1.1 q.2 (j (ψ q.1.1 q.2)) (j (b i))) • b i := by
    funext q
    rw [← b.sum_repr' (galerkinDriftVec ι hadm.injective_embed d n (A q.1.1 q.2) (ψ q.1.1 q.2))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, inner_galerkinDriftVec]
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  exact (hadm.isStronglyProgressiveOn_drift_comp hjψ (j (b i)) t ht).smul stronglyMeasurable_const

/-- Strong `L^q`/`L^2` convergence and uniform dominating bounds for the mollified Galerkin drift
and diffusion evaluated along a test process `ψ`. -/
theorem galerkin_mollified_psi_approx {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ψ : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hψ_prog : IsStronglyProgressiveOn ℱ T ψ)
    (hψ_p_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hψ_p_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ p) P)
    (hψ_2_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T))
    (hψ_2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ 2) P) :
    let j := galerkinLift ι hadm.injective_embed d n
    let eK : Set.Iic T × Ω → ℝ := fun r ↦ Real.exp (-K * (r.1.1 : ℝ))
    let bhat : ℕ → ℝ≥0 → Ω → galerkinHilbert ι d n :=
      fun k s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f (φ k) s ω (ψ s ω)
    let σhat : ℕ → ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n) :=
      fun k s ω ↦ regMollDiff e ι hadm.injective_embed d n B f (φ k) s ω (ψ s ω)
    let bstar : ℝ≥0 → Ω → galerkinHilbert ι d n :=
      fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (ψ s ω)
    let σstar : ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n) :=
      fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (ψ s ω)
    let μa := prodAmbMeasure P T
    ∃ Cq0 Cs0 : ℝ, 0 ≤ Cq0 ∧ 0 ≤ Cs0 ∧
      (∀ k, IsStronglyProgressiveOn ℱ T (bhat k)) ∧
      (∀ k, IsStronglyProgressiveOn ℱ T (σhat k)) ∧
      IsStronglyProgressiveOn ℱ T bstar ∧
      IsStronglyProgressiveOn ℱ T σstar ∧
      Integrable (fun r : Set.Iic T × Ω ↦ f r.1.1 r.2) μa ∧
      Integrable (fun r : Set.Iic T × Ω ↦ ‖ψ r.1.1 r.2‖ ^ p) μa ∧
      Integrable (fun r : Set.Iic T × Ω ↦ ‖ψ r.1.1 r.2‖ ^ 2) μa ∧
      Integrable (fun r : Set.Iic T × Ω ↦
        Cq0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + 1)) μa ∧
      Integrable (fun r : Set.Iic T × Ω ↦
        Cs0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + ‖ψ r.1.1 r.2‖ ^ 2 + 1)) μa ∧
      (∀ k (r : Set.Iic T × Ω), ‖bhat k r.1.1 r.2‖ ^ (p / (p - 1)) ≤
        Cq0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + 1)) ∧
      (∀ r : Set.Iic T × Ω, ‖bstar r.1.1 r.2‖ ^ (p / (p - 1)) ≤
        Cq0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + 1)) ∧
      (∀ k (r : Set.Iic T × Ω), ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 ≤
        Cs0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + ‖ψ r.1.1 r.2‖ ^ 2 + 1)) ∧
      (∀ r : Set.Iic T × Ω, ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ≤
        Cs0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + ‖ψ r.1.1 r.2‖ ^ 2 + 1)) ∧
      Tendsto (fun k ↦ ∫ r, ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ (p / (p - 1)) ∂μa)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ r, ‖hsToColumns e (σhat k r.1.1 r.2) -
        hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ∂μa) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ r, eK r * ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 ∂μa) atTop
        (𝓝 (∫ r, eK r * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ∂μa)) ∧
      Integrable (fun r : Set.Iic T × Ω ↦ ‖bstar r.1.1 r.2‖ ^ (p / (p - 1))) μa ∧
      (∀ k, Integrable (fun r : Set.Iic T × Ω ↦ ‖bhat k r.1.1 r.2‖ ^ (p / (p - 1))) μa) ∧
      Integrable (fun r : Set.Iic T × Ω ↦ ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2) μa ∧
      (∀ k, Integrable (fun r : Set.Iic T × Ω ↦ ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2) μa) := by
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  have hp : 1 < p := hadm.one_lt_exp
  have hp_pos : 0 < p := by linarith
  have hK : 0 ≤ K := hadm.monotonicityConst_nonneg
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q := by linarith
  let eK : Set.Iic T × Ω → ℝ := fun r ↦ Real.exp (-K * (r.1.1 : ℝ))
  have heK_pos (r : Set.Iic T × Ω) : 0 < eK r := Real.exp_pos _
  have heK_le (r : Set.Iic T × Ω) : eK r ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg r.1.1])
  have heK_prog : IsStronglyProgressiveOn ℱ T (fun r _ ↦ Real.exp (-K * (r : ℝ))) := fun t _ ↦
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).comp
      continuous_subtype_val).measurable.comp
        (@measurable_fst (Set.Iic t) Ω Subtype.instMeasurableSpace (ℱ t))).stronglyMeasurable
  have heK_sm : StronglyMeasurable eK :=
    heK_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
  let bhat : ℕ → ℝ≥0 → Ω → Hn :=
    fun k s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f (φ k) s ω (ψ s ω)
  let σhat : ℕ → ℝ≥0 → Ω → (U →L[ℝ] Hn) :=
    fun k s ω ↦ regMollDiff e ι hadm.injective_embed d n B f (φ k) s ω (ψ s ω)
  let bstar : ℝ≥0 → Ω → Hn :=
    fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (ψ s ω)
  let σstar : ℝ≥0 → Ω → (U →L[ℝ] Hn) :=
    fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (ψ s ω)
  obtain ⟨_, Cq0, Cs0, _, hCq0_nn, hCs0_nn, hest⟩ := regMoll_and_regCut_estimates hadm e d n
  have hbhat_prog (k : ℕ) : IsStronglyProgressiveOn ℱ T (bhat k) := by
    have hrc := regMoll_continuous_and_progressive hadm e d n (φ k)
    exact isStronglyProgressiveOn_comp_caratheodory
      (fun x ↦ (hrc.1 x).1) (fun t ht ω ↦ (hrc.2 t ht ω).1) hψ_prog
  have hσhat_prog (k : ℕ) : IsStronglyProgressiveOn ℱ T (σhat k) := by
    have hrc := regMoll_continuous_and_progressive hadm e d n (φ k)
    exact isStronglyProgressiveOn_comp_caratheodory
      (fun x ↦ (hrc.1 x).2) (fun t ht ω ↦ (hrc.2 t ht ω).2) hψ_prog
  have hσhat_hs (k : ℕ) (t : ℝ≥0) (_ : t ≤ T) (ω : Ω) : (σhat k t ω).IsHilbertSchmidt :=
    isHilbertSchmidt_columnOperator e _
  have hbstar_prog : IsStronglyProgressiveOn ℱ T bstar :=
    isStronglyProgressiveOn_galerkinDriftVec_comp hadm d n hψ_prog
  have hσstar_prog : IsStronglyProgressiveOn ℱ T σstar := fun t ht ↦ by
    have hjψ : IsStronglyProgressiveOn ℱ T (fun s ω ↦ j (ψ s ω)) := fun r hr ↦
      j.continuous.comp_stronglyMeasurable (hψ_prog r hr)
    let L : (U →L[ℝ] H) →L[ℝ] (U →L[ℝ] Hn) :=
      ContinuousLinearMap.compL ℝ U H Hn Hn.orthogonalProjectionOnto
    exact L.continuous.comp_stronglyMeasurable
      (hadm.isStronglyProgressiveOn_diffusion_comp hjψ t ht)
  have hσstar_hs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (σstar t ω).IsHilbertSchmidt :=
    isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n
      ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
  have hf_prod : Integrable (fun r : Set.Iic T × Ω ↦ f r.1.1 r.2) μa := by
    have hnn : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |f s.toNNReal ω|) (Icc (0 : ℝ) T) :=
      hadm.ae_integrableOn_forcing.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦
        (abs_of_nonneg (hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm)
        measurableSet_Icc
    have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |f s.toNNReal ω|) P :=
      hadm.integrable_integral_forcing.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦
          (abs_of_nonneg (hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm)
    exact (integrable_prodAmb_of_iterated_abs hadm.isStronglyProgressiveOn_forcing hnn hint).1
  have hψp_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖ψ r.1.1 r.2‖ ^ p) μa := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖ψ s ω‖ ^ p) := fun r hr ↦
      (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable (hψ_prog r hr)
    exact (integrable_prodAmb_of_iterated_abs hprog
      (hψ_p_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
        (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm) measurableSet_Icc)
      (hψ_p_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun _ _ ↦ (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm))).1
  have hψ2_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖ψ r.1.1 r.2‖ ^ 2) μa := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖ψ s ω‖ ^ 2) := fun r hr ↦
      (continuous_norm.pow 2).comp_stronglyMeasurable (hψ_prog r hr)
    exact (integrable_prodAmb_of_iterated_abs hprog
      (hψ_2_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
        (abs_of_nonneg (sq_nonneg _)).symm) measurableSet_Icc)
      (hψ_2_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun _ _ ↦ (abs_of_nonneg (sq_nonneg _)).symm))).1
  have hbhat_bd (k : ℕ) (r : Set.Iic T × Ω) :
      ‖bhat k r.1.1 r.2‖ ^ q ≤ Cq0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + 1) := by
    have h1 := (hest (φ k) r.1.1 r.1.2 r.2 (ψ r.1.1 r.2)).2.2.1
    have hjle : ‖j (ψ r.1.1 r.2)‖ ^ p ≤ ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p := by
      rw [← Real.mul_rpow (norm_nonneg j) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm _) hp_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCq0_nn)
  have hbstar_bd (r : Set.Iic T × Ω) :
      ‖bstar r.1.1 r.2‖ ^ q ≤ Cq0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + 1) := by
    have hpt := ((regMoll_tendsto_pointwise hadm e d n r.1.2 r.2 (ψ r.1.1 r.2)).1.comp
      hφ.tendsto_atTop).norm.rpow_const (p := q) (Or.inr hq_pos.le)
    exact le_of_tendsto hpt (Eventually.of_forall fun k ↦ hbhat_bd k r)
  have hσhat_bd (k : ℕ) (r : Set.Iic T × Ω) :
      ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 ≤
        Cs0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + ‖ψ r.1.1 r.2‖ ^ 2 + 1) := by
    rw [norm_hsToColumns e (hσhat_hs k r.1.1 r.1.2 r.2)]
    have h1 := (hest (φ k) r.1.1 r.1.2 r.2 (ψ r.1.1 r.2)).2.2.2
    have hjle : ‖j (ψ r.1.1 r.2)‖ ^ p ≤ ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p := by
      rw [← Real.mul_rpow (norm_nonneg j) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm _) hp_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCs0_nn)
  have hσstar_bd (r : Set.Iic T × Ω) :
      ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ≤
        Cs0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + ‖ψ r.1.1 r.2‖ ^ 2 + 1) := by
    have hpt : Tendsto (fun k ↦ ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2) atTop
        (𝓝 (‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2)) := by
      have h1 := ((regMoll_tendsto_pointwise hadm e d n r.1.2 r.2 (ψ r.1.1 r.2)).2.comp
        hφ.tendsto_atTop).norm.pow 2
      exact h1.congr fun k ↦ by
        dsimp only [σhat, Function.comp_apply]; rw [← hsToColumns_regMollDiff]
    exact le_of_tendsto hpt (Eventually.of_forall fun k ↦ hσhat_bd k r)
  have hdom_b : Integrable (fun r : Set.Iic T × Ω ↦
      Cq0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + 1)) μa :=
    ((hf_prod.fun_add (hψp_prod.const_mul (‖j‖ ^ p))).fun_add (integrable_const 1)).const_mul Cq0
  have hdom_σ : Integrable (fun r : Set.Iic T × Ω ↦
      Cs0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + ‖ψ r.1.1 r.2‖ ^ 2 + 1)) μa :=
    (((hf_prod.fun_add (hψp_prod.const_mul (‖j‖ ^ p))).fun_add hψ2_prod).fun_add
      (integrable_const 1)).const_mul Cs0
  have hbhat_L_q : Tendsto (fun k ↦ ∫ r, ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q ∂μa)
      atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (fun r ↦ (2 : ℝ) ^ q * (2 * (Cq0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + 1))))
      (fun k ↦ ((continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable
        (((hbhat_prog k).stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)).sub
          (hbstar_prog.stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)))).aestronglyMeasurable)
      ((hdom_b.const_mul 2).const_mul (2 ^ q))
      (fun k ↦ Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have h1 : ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q ≤
            (2 : ℝ) ^ q * (‖bhat k r.1.1 r.2‖ ^ q + ‖bstar r.1.1 r.2‖ ^ q) :=
          (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq_pos.le).trans
            (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq_pos.le)
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hbhat_bd k r, hbstar_bd r])
          (by positivity)))
      (Eventually.of_forall fun r ↦ by
        have hpt := (((regMoll_tendsto_pointwise hadm e d n r.1.2 r.2 (ψ r.1.1 r.2)).1.comp
          hφ.tendsto_atTop).sub_const (bstar r.1.1 r.2)).norm.rpow_const (p := q) (Or.inr hq_pos.le)
        simpa [bhat, bstar, Real.zero_rpow hq_pos.ne'] using hpt)
    simpa using hlim
  have hσhat_L2 : Tendsto (fun k ↦ ∫ r, ‖hsToColumns e (σhat k r.1.1 r.2) -
      hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ∂μa) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (fun r ↦ 4 * (Cs0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + ‖ψ r.1.1 r.2‖ ^ 2 + 1)))
      (fun k ↦ ((continuous_norm.pow 2).comp_stronglyMeasurable
        ((((hσhat_prog k).comp_hsToColumns e (hσhat_hs k)).stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)).sub
          ((hσstar_prog.comp_hsToColumns e hσstar_hs).stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)))).aestronglyMeasurable)
      (hdom_σ.const_mul 4)
      (fun k ↦ Eventually.of_forall fun r ↦ by
        change ‖‖hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)‖ ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ≤
            2 * ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 +
              2 * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 := by
          have htri := norm_sub_le (hsToColumns e (σhat k r.1.1 r.2))
            (hsToColumns e (σstar r.1.1 r.2))
          nlinarith [sq_nonneg (‖hsToColumns e (σhat k r.1.1 r.2)‖ -
            ‖hsToColumns e (σstar r.1.1 r.2)‖),
            norm_nonneg (hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)),
            norm_nonneg (hsToColumns e (σhat k r.1.1 r.2)),
            norm_nonneg (hsToColumns e (σstar r.1.1 r.2))]
        linarith [hσhat_bd k r, hσstar_bd r])
      (Eventually.of_forall fun r ↦ by
        have hpt := (((regMoll_tendsto_pointwise hadm e d n r.1.2 r.2 (ψ r.1.1 r.2)).2.comp
          hφ.tendsto_atTop).sub_const (hsToColumns e (σstar r.1.1 r.2))).norm.pow 2
        have hpt' : Tendsto (fun k ↦ ‖hsToColumns e (σhat k r.1.1 r.2) -
            hsToColumns e (σstar r.1.1 r.2)‖ ^ 2) atTop (𝓝 0) := by
          simpa [σstar] using hpt.congr fun k ↦ by
            dsimp only [σhat, Function.comp_apply]; rw [← hsToColumns_regMollDiff]
        exact hpt')
    simpa using hlim
  have hσhat_norm_lim : Tendsto (fun k ↦ ∫ r, eK r * ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 ∂μa)
      atTop (𝓝 (∫ r, eK r * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ∂μa)) :=
    tendsto_integral_of_dominated_convergence
      (fun r ↦ Cs0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖ψ r.1.1 r.2‖ ^ p + ‖ψ r.1.1 r.2‖ ^ 2 + 1))
      (fun k ↦ (heK_sm.mul ((continuous_norm.pow 2).comp_stronglyMeasurable
        (((hσhat_prog k).comp_hsToColumns e (hσhat_hs k)).stronglyMeasurable_prog.mono
          (progMeasurableSpace_le ℱ T)))).aestronglyMeasurable)
      hdom_σ
      (fun k ↦ Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (heK_pos r).le (sq_nonneg _))]
        exact (mul_le_of_le_one_left (sq_nonneg _) (heK_le r)).trans (hσhat_bd k r))
      (Eventually.of_forall fun r ↦ by
        have hpt := ((regMoll_tendsto_pointwise hadm e d n r.1.2 r.2 (ψ r.1.1 r.2)).2.comp
          hφ.tendsto_atTop).norm.pow 2
        have hpt' : Tendsto (fun k ↦ ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2) atTop
            (𝓝 (‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2)) := by
          simpa [σstar] using hpt.congr fun k ↦ by
            dsimp only [σhat, Function.comp_apply]; rw [← hsToColumns_regMollDiff]
        exact hpt'.const_mul (eK r))
  have hbstar_q : Integrable (fun r : Set.Iic T × Ω ↦ ‖bstar r.1.1 r.2‖ ^ q) μa :=
    hdom_b.mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable
      (hbstar_prog.stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T))).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hbstar_bd r)
  have hbhat_q (k : ℕ) : Integrable (fun r : Set.Iic T × Ω ↦ ‖bhat k r.1.1 r.2‖ ^ q) μa :=
    hdom_b.mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable
      ((hbhat_prog k).stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T))).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hbhat_bd k r)
  have hσstar_2 : Integrable (fun r : Set.Iic T × Ω ↦ ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2) μa :=
    hdom_σ.mono' ((continuous_norm.pow 2).comp_stronglyMeasurable
      ((hσstar_prog.comp_hsToColumns e hσstar_hs).stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T))).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hσstar_bd r)
  have hσhat_2 (k : ℕ) :
      Integrable (fun r : Set.Iic T × Ω ↦ ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2) μa :=
    hdom_σ.mono' ((continuous_norm.pow 2).comp_stronglyMeasurable
      (((hσhat_prog k).comp_hsToColumns e (hσhat_hs k)).stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T))).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hσhat_bd k r)
  exact ⟨Cq0, Cs0, hCq0_nn, hCs0_nn, hbhat_prog, hσhat_prog, hbstar_prog, hσstar_prog,
    hf_prod, hψp_prod, hψ2_prod, hdom_b, hdom_σ, hbhat_bd, hbstar_bd, hσhat_bd, hσstar_bd,
    hbhat_L_q, hσhat_L2, hσhat_norm_lim, hbstar_q, hbhat_q, hσstar_2, hσhat_2⟩

end GalerkinLimit

end ProbabilityTheory
