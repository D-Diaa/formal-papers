module

public import PaperLib.Probability.VariationalSPDE.GalerkinApriori
import PaperLib.Probability.VariationalSPDE.GalerkinMinty

/-!
# Exact Finite-Dimensional Galerkin SDE Solutions

Constructs exact finite-dimensional Galerkin SDE solutions `(X^n, I^n)` on
`H_n = galerkinHilbert ι d n` for every coercive-monotone variational SPDE by passing to the
mollification limit `m → ∞` in `exists_galerkin_mollified_solution` via progressive weak
compactness, the Hilbert semimartingale `S^2` upgrade, and the exponentially weighted Minty
monotonicity trick, and pairs them with the uniform-in-`n` a priori bounds from
`galerkin_exp_apriori_bounds`.

## Main declarations

* `ProbabilityTheory.exists_galerkin_sde_solution`: existence of exact strong continuous
  `S^2`-solutions `(X^n, I^n)` to the finite-dimensional Galerkin SDE for all `n : ℕ`,
  together with uniform-in-`n` energy, `L^p(V)`, `L^q(V*)`, and Hilbert–Schmidt bounds.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section GalerkinSdeLimit

private lemma galerkin_mollified_minty {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ)
    {Xlim blim : ℝ≥0 → Ω → galerkinHilbert ι d n}
    {σlim : ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n)}
    (hXlim_sup : HasContinuousSupMoment ℱ P T 2 Xlim)
    (hblim_prog : IsStronglyProgressiveOn ℱ T blim)
    (hσlim_prog : IsStronglyProgressiveOn ℱ T σlim)
    (hσlim_hs : ∀ t ≤ T, ∀ ω, (σlim t ω).IsHilbertSchmidt)
    (hXlim_p_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Xlim s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hXlim_p_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Xlim s.toNNReal ω‖ ^ p) P)
    (hblim_q_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖blim s.toNNReal ω‖ ^ (p / (p - 1)))
      (Icc (0 : ℝ) T))
    (hblim_q_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hσlim_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (σlim s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Icc (0 : ℝ) T))
    (hσlim_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (σlim s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    (hminty : ∀ (ψ : ℝ≥0 → Ω → galerkinHilbert ι d n),
      IsStronglyProgressiveOn ℱ T ψ →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ p) P →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ 2) P →
      ∫ r : Set.Iic T × Ω, Real.exp (-K * (r.1.1 : ℝ)) *
          (2 * ⟪blim r.1.1 r.2 -
                galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) (ψ r.1.1 r.2),
              Xlim r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ +
            ‖hsToColumns e (σlim r.1.1 r.2) -
              hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
                (ψ r.1.1 r.2))‖ ^ 2 -
            K * ‖Xlim r.1.1 r.2 - ψ r.1.1 r.2‖ ^ 2)
        ∂(prodAmbMeasure P T) ≤ 0) :
    (∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)),
      blim s.toNNReal ω =
        galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (Xlim s.toNNReal ω)) ∧
    (∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)),
      σlim s.toNNReal ω =
        galerkinDiffOp ι hadm.injective_embed d n (B s.toNNReal ω) (Xlim s.toNNReal ω)) := by
  let _ : IsProbabilityMeasure P := hadm.isNormalCylindricalBrownian.isProbabilityMeasure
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
  have hXlim_2_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Xlim s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦
      ((continuous_norm.pow 2).comp_continuousOn ((hXlim_sup.continuousOn_path ω).comp
        continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
          Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
  have hXlim_2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Xlim s.toNNReal ω‖ ^ 2) P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖Xlim s ω‖ ^ 2) := fun r hr ↦
      (continuous_norm.pow 2).comp_stronglyMeasurable (hXlim_sup.isStronglyProgressiveOn r hr)
    have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hXlim_sup.memLp_sSup_norm.integrable_sq.const_mul (T : ℝ)).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [hXlim_2_ae] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    have hle : ∫ s in Icc (0 : ℝ) T, ‖Xlim s.toNNReal ω‖ ^ 2 ≤
        ∫ _ in Icc (0 : ℝ) T, (sSup ((fun r : ℝ≥0 ↦ ‖Xlim r ω‖) '' Iic T)) ^ 2 :=
      setIntegral_mono_on hω (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
        fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
            (hXlim_sup.continuousOn_path ω)) 2
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  -- Step 1: Plug ψ = Xlim to identify σlim =ᵐ σ_n(Xlim)
  have hσ_eq : ∀ᵐ r : Set.Iic T × Ω ∂μa,
      σlim r.1.1 r.2 =
        galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2) (Xlim r.1.1 r.2) := by
    have hm0 := hminty Xlim hXlim_sup.isStronglyProgressiveOn hXlim_p_ae hXlim_p_int
      hXlim_2_ae hXlim_2_int
    have hsimp : ∫ r, eK r * ‖hsToColumns e (σlim r.1.1 r.2) -
        hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
          (Xlim r.1.1 r.2))‖ ^ 2 ∂μa ≤ 0 := by
      simpa [eK] using hm0
    have hσX_prog : IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (Xlim s ω)) := fun t ht ↦ by
      have hjX : IsStronglyProgressiveOn ℱ T (fun s ω ↦ j (Xlim s ω)) := fun r hr ↦
        j.continuous.comp_stronglyMeasurable (hXlim_sup.isStronglyProgressiveOn r hr)
      let L : (U →L[ℝ] H) →L[ℝ] (U →L[ℝ] Hn) :=
        ContinuousLinearMap.compL ℝ U H Hn Hn.orthogonalProjectionOnto
      exact L.continuous.comp_stronglyMeasurable
        (hadm.isStronglyProgressiveOn_diffusion_comp hjX t ht)
    have hσX_hs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
        (galerkinDiffOp ι hadm.injective_embed d n (B t ω) (Xlim t ω)).IsHilbertSchmidt :=
      isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n
        ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
    have hσlim2_prod : Integrable (fun r : Set.Iic T × Ω ↦
        ‖hsToColumns e (σlim r.1.1 r.2)‖ ^ 2) μa := by
      have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖hsToColumns e (σlim s ω)‖ ^ 2) :=
        fun r hr ↦ (continuous_norm.pow 2).comp_stronglyMeasurable
          ((hσlim_prog.comp_hsToColumns e hσlim_hs) r hr)
      exact (integrable_prodAmb_of_iterated_abs hprog
        (hσlim_ae.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦ by
          rw [abs_of_nonneg (sq_nonneg _),
            norm_hsToColumns e (hσlim_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)])
          measurableSet_Icc)
        (hσlim_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
          fun s hs ↦ by
            rw [abs_of_nonneg (sq_nonneg _),
              norm_hsToColumns e
                (hσlim_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]))).1
    obtain ⟨_, _, Cs0, _, _, hCs0_nn, hest⟩ := regMoll_and_regCut_estimates hadm e d n
    have hσX_bd (r : Set.Iic T × Ω) :
        ‖hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
          (Xlim r.1.1 r.2))‖ ^ 2 ≤
          Cs0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖Xlim r.1.1 r.2‖ ^ p + ‖Xlim r.1.1 r.2‖ ^ 2 + 1) := by
      have hpt := (regMoll_tendsto_pointwise hadm e d n r.1.2 r.2 (Xlim r.1.1 r.2)).2.norm.pow 2
      refine le_of_tendsto hpt (Eventually.of_forall fun m ↦ ?_)
      have hhs : (regMollDiff e ι hadm.injective_embed d n B f m r.1.1 r.2
          (Xlim r.1.1 r.2)).IsHilbertSchmidt := isHilbertSchmidt_columnOperator e _
      rw [← hsToColumns_regMollDiff, norm_hsToColumns e hhs]
      have h1 := (hest m r.1.1 r.1.2 r.2 (Xlim r.1.1 r.2)).2.2.2
      have hjle : ‖j (Xlim r.1.1 r.2)‖ ^ p ≤ ‖j‖ ^ p * ‖Xlim r.1.1 r.2‖ ^ p := by
        rw [← Real.mul_rpow (norm_nonneg j) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm _) hp_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCs0_nn)
    have hf_prod : Integrable (fun r : Set.Iic T × Ω ↦ f r.1.1 r.2) μa :=
      (integrable_prodAmb_of_iterated_abs hadm.isStronglyProgressiveOn_forcing
        (hadm.ae_integrableOn_forcing.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦
          (abs_of_nonneg (hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm)
          measurableSet_Icc)
        (hadm.integrable_integral_forcing.congr (Eventually.of_forall fun ω ↦
          setIntegral_congr_fun measurableSet_Icc fun s hs ↦
            (abs_of_nonneg (hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm))).1
    have hXp_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖Xlim r.1.1 r.2‖ ^ p) μa :=
      (integrable_prodAmb_of_iterated_abs (g := fun s ω ↦ ‖Xlim s ω‖ ^ p) (fun r hr ↦
          (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
            (hXlim_sup.isStronglyProgressiveOn r hr))
        (hXlim_p_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
          (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm) measurableSet_Icc)
        (hXlim_p_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
          fun _ _ ↦ (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm))).1
    have hX2_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖Xlim r.1.1 r.2‖ ^ 2) μa :=
      (integrable_prodAmb_of_iterated_abs (g := fun s ω ↦ ‖Xlim s ω‖ ^ 2) (fun r hr ↦
          (continuous_norm.pow 2).comp_stronglyMeasurable (hXlim_sup.isStronglyProgressiveOn r hr))
        (hXlim_2_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
          (abs_of_nonneg (sq_nonneg _)).symm) measurableSet_Icc)
        (hXlim_2_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
          fun _ _ ↦ (abs_of_nonneg (sq_nonneg _)).symm))).1
    have hσX2_prod : Integrable (fun r : Set.Iic T × Ω ↦
        ‖hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
          (Xlim r.1.1 r.2))‖ ^ 2) μa :=
      ((((hf_prod.fun_add (hXp_prod.const_mul (‖j‖ ^ p))).fun_add hX2_prod).fun_add
        (integrable_const 1)).const_mul Cs0).mono'
        ((continuous_norm.pow 2).comp_stronglyMeasurable
          ((hσX_prog.comp_hsToColumns e hσX_hs).stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T))).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hσX_bd r)
    have hint_diff : Integrable (fun r : Set.Iic T × Ω ↦ eK r *
        ‖hsToColumns e (σlim r.1.1 r.2) -
          hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
            (Xlim r.1.1 r.2))‖ ^ 2) μa := by
      refine ((hσlim2_prod.fun_add hσX2_prod).const_mul 2).mono'
        (heK_sm.mul ((continuous_norm.pow 2).comp_stronglyMeasurable
          (((hσlim_prog.comp_hsToColumns e hσlim_hs).stronglyMeasurable_prog.mono
              (progMeasurableSpace_le ℱ T)).sub
            ((hσX_prog.comp_hsToColumns e hσX_hs).stronglyMeasurable_prog.mono
              (progMeasurableSpace_le ℱ T))))).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (heK_pos r).le (sq_nonneg _))]
      have h1 := mul_le_of_le_one_left (sq_nonneg
        ‖hsToColumns e (σlim r.1.1 r.2) -
          hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
            (Xlim r.1.1 r.2))‖) (heK_le r)
      have htri := norm_sub_le (hsToColumns e (σlim r.1.1 r.2))
        (hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2) (Xlim r.1.1 r.2)))
      nlinarith [sq_nonneg (‖hsToColumns e (σlim r.1.1 r.2)‖ -
        ‖hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2) (Xlim r.1.1 r.2))‖),
        norm_nonneg (hsToColumns e (σlim r.1.1 r.2)),
        norm_nonneg (hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
          (Xlim r.1.1 r.2))),
        norm_nonneg (hsToColumns e (σlim r.1.1 r.2) -
          hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
            (Xlim r.1.1 r.2)))]
    have hzero : ∫ r, eK r * ‖hsToColumns e (σlim r.1.1 r.2) -
        hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
          (Xlim r.1.1 r.2))‖ ^ 2 ∂μa = 0 :=
      le_antisymm hsimp (integral_nonneg fun r ↦ mul_nonneg (heK_pos r).le (sq_nonneg _))
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun r ↦ mul_nonneg (heK_pos r).le (sq_nonneg _)) hint_diff).mp hzero]
      with r hr
    have hcol_eq : hsToColumns e (σlim r.1.1 r.2) =
        hsToColumns e
          (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2) (Xlim r.1.1 r.2)) := by
      have hsq0 : ‖hsToColumns e (σlim r.1.1 r.2) -
          hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
            (Xlim r.1.1 r.2))‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hr).resolve_left (heK_pos r).ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    rw [← columnOperator_hsToColumns e (hσlim_hs r.1.1 r.1.2 r.2),
      ← columnOperator_hsToColumns e (hσX_hs r.1.1 r.1.2 r.2), hcol_eq]
  -- Step 2: Plug ψ_m = Xlim - (1/(m+1)) • v for bounded v to identify blim =ᵐ b_n(Xlim)
  have hb_eq : ∀ᵐ r : Set.Iic T × Ω ∂μa,
      blim r.1.1 r.2 =
        galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) (Xlim r.1.1 r.2) := by
    let bX : ℝ≥0 → Ω → Hn :=
      fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (Xlim s ω)
    have hbX_prog : IsStronglyProgressiveOn ℱ T bX :=
      isStronglyProgressiveOn_galerkinDriftVec_comp hadm d n hXlim_sup.isStronglyProgressiveOn
    let v : ℝ≥0 → Ω → Hn :=
      fun s ω ↦ (1 / (1 + ‖blim s ω - bX s ω‖)) • (blim s ω - bX s ω)
    have hv_prog : IsStronglyProgressiveOn ℱ T v := fun t ht ↦ by
      have hdiff := (hblim_prog t ht).sub (hbX_prog t ht)
      have hsc : Continuous (fun x : Hn ↦ (1 / (1 + ‖x‖)) • x) :=
        (continuous_const.div (continuous_const.add continuous_norm)
          fun x ↦ ne_of_gt (by dsimp only [Pi.add_apply]; linarith [norm_nonneg x])).smul
            continuous_id
      exact hsc.comp_stronglyMeasurable hdiff
    have hv_bd (s : ℝ≥0) (ω : Ω) : ‖v s ω‖ ≤ 1 := by
      dsimp only [v]
      have hpos : 0 < 1 + ‖blim s ω - bX s ω‖ := by linarith [norm_nonneg (blim s ω - bX s ω)]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hpos, mul_one]
      linarith
    have hinner_v (s : ℝ≥0) (ω : Ω) :
        ⟪blim s ω - bX s ω, v s ω⟫_ℝ = ‖blim s ω - bX s ω‖ ^ 2 / (1 + ‖blim s ω - bX s ω‖) := by
      dsimp only [v]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hf_prod : Integrable (fun r : Set.Iic T × Ω ↦ f r.1.1 r.2) μa :=
      (integrable_prodAmb_of_iterated_abs hadm.isStronglyProgressiveOn_forcing
        (hadm.ae_integrableOn_forcing.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦
          (abs_of_nonneg (hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm)
          measurableSet_Icc)
        (hadm.integrable_integral_forcing.congr (Eventually.of_forall fun ω ↦
          setIntegral_congr_fun measurableSet_Icc fun s hs ↦
            (abs_of_nonneg (hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm))).1
    have hXp_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖Xlim r.1.1 r.2‖ ^ p) μa :=
      (integrable_prodAmb_of_iterated_abs (g := fun s ω ↦ ‖Xlim s ω‖ ^ p) (fun r hr ↦
          (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
            (hXlim_sup.isStronglyProgressiveOn r hr))
        (hXlim_p_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
          (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm) measurableSet_Icc)
        (hXlim_p_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
          fun _ _ ↦ (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm))).1
    have hbq_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖blim r.1.1 r.2‖ ^ q) μa :=
      (integrable_prodAmb_of_iterated_abs (g := fun s ω ↦ ‖blim s ω‖ ^ q) (fun r hr ↦
          (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable
            (hblim_prog r hr))
        (hblim_q_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
          (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm) measurableSet_Icc)
        (hblim_q_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
          fun _ _ ↦ (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm))).1
    let g_m : ℕ → Set.Iic T × Ω → ℝ := fun m r ↦
      let ε : ℝ := 1 / (m + 1 : ℝ)
      eK r * (2 * ⟪blim r.1.1 r.2 - galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2)
          (Xlim r.1.1 r.2 - ε • v r.1.1 r.2), v r.1.1 r.2⟫_ℝ - K * ε * ‖v r.1.1 r.2‖ ^ 2)
    have hg_le_zero (m : ℕ) : ∫ r, g_m m r ∂μa ≤ 0 := by
      let ε : ℝ := 1 / (m + 1 : ℝ)
      have hε_pos : 0 < ε := by positivity
      have hε_le : ε ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
      let ψm : ℝ≥0 → Ω → Hn := fun s ω ↦ Xlim s ω - ε • v s ω
      have hψm_prog : IsStronglyProgressiveOn ℱ T ψm := fun t ht ↦
        (hXlim_sup.isStronglyProgressiveOn t ht).sub ((hv_prog t ht).const_smul ε)
      have hψm_norm_le (s : ℝ≥0) (ω : Ω) : ‖ψm s ω‖ ≤ ‖Xlim s ω‖ + 1 := by
        calc ‖Xlim s ω - ε • v s ω‖ ≤ ‖Xlim s ω‖ + ‖ε • v s ω‖ := norm_sub_le _ _
          _ = ‖Xlim s ω‖ + ε * ‖v s ω‖ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
          _ ≤ ‖Xlim s ω‖ + 1 := by nlinarith [hv_bd s ω]
      have hψm_p_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψm s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) :=
        hXlim_p_ae.mono fun ω hω ↦
          ((hω.fun_add (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))).const_mul
            (2 ^ p)).mono'
            (stronglyMeasurable_eval_of_progressive (f := fun s ω ↦ ‖ψm s ω‖ ^ p) (fun r hr ↦
              (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
                (hψm_prog r hr)) ω)
            ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              have h1 := (Real.rpow_le_rpow (norm_nonneg _) (hψm_norm_le s.toNNReal ω)
                hp_pos.le).trans (add_rpow_le_two_rpow_mul (norm_nonneg _) zero_le_one
                  hp_pos.le)
              simpa only [Real.one_rpow] using h1)
      have hψm_p_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψm s.toNNReal ω‖ ^ p) P := by
        have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖ψm s ω‖ ^ p) := fun r hr ↦
          (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
            (hψm_prog r hr)
        have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
        refine ((hXlim_p_int.fun_add (integrable_const (T : ℝ))).const_mul (2 ^ p)).mono'
          hsm.aestronglyMeasurable ?_
        filter_upwards [hXlim_p_ae, hψm_p_ae] with ω hXω hψω
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _)]
        have hrhs : 2 ^ p * ((∫ s in Icc (0 : ℝ) T, ‖Xlim s.toNNReal ω‖ ^ p) + (T : ℝ)) =
            ∫ s in Icc (0 : ℝ) T, 2 ^ p * (‖Xlim s.toNNReal ω‖ ^ p + 1) := by
          rw [integral_const_mul,
            integral_add hXω (integrableOn_const (hs := measure_Icc_lt_top.ne)),
            setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
        rw [hrhs]
        refine setIntegral_mono_on hψω
          ((hXω.fun_add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul (2 ^ p))
          measurableSet_Icc fun s _ ↦ ?_
        have h1 := (Real.rpow_le_rpow (norm_nonneg _) (hψm_norm_le s.toNNReal ω)
          hp_pos.le).trans (add_rpow_le_two_rpow_mul (norm_nonneg _) zero_le_one hp_pos.le)
        simpa [Real.one_rpow] using h1
      have hψm_2_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψm s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) :=
        hXlim_2_ae.mono fun ω hω ↦
          ((hω.fun_add (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))).const_mul
            2).mono'
            (stronglyMeasurable_eval_of_progressive (f := fun s ω ↦ ‖ψm s ω‖ ^ 2) (fun r hr ↦
              (continuous_norm.pow 2).comp_stronglyMeasurable (hψm_prog r hr)) ω)
            ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              nlinarith [hψm_norm_le s.toNNReal ω, norm_nonneg (ψm s.toNNReal ω),
                norm_nonneg (Xlim s.toNNReal ω), sq_nonneg (‖Xlim s.toNNReal ω‖ - 1)])
      have hψm_2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψm s.toNNReal ω‖ ^ 2) P := by
        have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖ψm s ω‖ ^ 2) := fun r hr ↦
          (continuous_norm.pow 2).comp_stronglyMeasurable (hψm_prog r hr)
        have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
        refine ((hXlim_2_int.fun_add (integrable_const (T : ℝ))).const_mul 2).mono'
          hsm.aestronglyMeasurable ?_
        filter_upwards [hXlim_2_ae, hψm_2_ae] with ω hXω hψω
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        have hrhs : 2 * ((∫ s in Icc (0 : ℝ) T, ‖Xlim s.toNNReal ω‖ ^ 2) + (T : ℝ)) =
            ∫ s in Icc (0 : ℝ) T, 2 * (‖Xlim s.toNNReal ω‖ ^ 2 + 1) := by
          rw [integral_const_mul,
            integral_add hXω (integrableOn_const (hs := measure_Icc_lt_top.ne)),
            setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
        rw [hrhs]
        refine setIntegral_mono_on hψω
          ((hXω.fun_add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul 2)
          measurableSet_Icc fun s _ ↦ by
            nlinarith [hψm_norm_le s.toNNReal ω, norm_nonneg (ψm s.toNNReal ω),
              norm_nonneg (Xlim s.toNNReal ω), sq_nonneg (‖Xlim s.toNNReal ω‖ - 1)]
      have hm := hminty ψm hψm_prog hψm_p_ae hψm_p_int hψm_2_ae hψm_2_int
      have hbm_prog : IsStronglyProgressiveOn ℱ T
          (fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (ψm s ω)) :=
        isStronglyProgressiveOn_galerkinDriftVec_comp hadm d n hψm_prog
      have hg_int : Integrable (g_m m) μa := by
        let M_b : Set.Iic T × Ω → ℝ := fun r ↦
          2 * (1 + ‖blim r.1.1 r.2‖ ^ q + 1 + ‖j‖ ^ q * (f r.1.1 r.2 +
            Cgrow * (2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1)))) + K
        have hM_int : Integrable M_b μa := by
          have h1 := ((integrable_const (1 : ℝ)).fun_add hbq_prod).fun_add (integrable_const 1)
          have h2 := hf_prod.fun_add (((hXp_prod.fun_add (integrable_const 1)).const_mul
            (2 ^ p * ‖j‖ ^ p)).const_mul Cgrow)
          exact ((h1.fun_add (h2.const_mul (‖j‖ ^ q))).const_mul 2).fun_add (integrable_const K)
        refine hM_int.mono' (heK_sm.mul ((((hblim_prog.stronglyMeasurable_prog.mono
          (progMeasurableSpace_le ℱ T)).sub (hbm_prog.stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T))).inner (hv_prog.stronglyMeasurable_prog.mono
              (progMeasurableSpace_le ℱ T))).const_mul 2 |>.sub
            (((continuous_norm.pow 2).comp_stronglyMeasurable
              (hv_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))).const_mul
              (K * ε)))).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heK_pos r).le]
        refine (mul_le_of_le_one_left (abs_nonneg _) (heK_le r)).trans ?_
        have hbv_le :
            ‖galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) (ψm r.1.1 r.2)‖ ^ q ≤
            ‖j‖ ^ q * (f r.1.1 r.2 + Cgrow * (2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1))) := by
          have hn :=
            norm_galerkinDriftVec_le ι hadm.injective_embed d n (A r.1.1 r.2) (ψm r.1.1 r.2)
          have hnq := Real.rpow_le_rpow (norm_nonneg _) hn hq_pos.le
          rw [Real.mul_rpow (norm_nonneg j) (norm_nonneg _)] at hnq
          have hgr := hadm.growth_bound r.1.2 r.2 (j (ψm r.1.1 r.2))
          have hjp : ‖j (ψm r.1.1 r.2)‖ ^ p ≤ 2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1) := by
            have hle1 : ‖j (ψm r.1.1 r.2)‖ ≤ ‖j‖ * (‖Xlim r.1.1 r.2‖ + 1) :=
              (j.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hψm_norm_le r.1.1 r.2) (norm_nonneg j))
            have hle2 := Real.rpow_le_rpow (norm_nonneg _) hle1 hp_pos.le
            rw [Real.mul_rpow (norm_nonneg j) (by linarith [norm_nonneg (Xlim r.1.1 r.2)])] at hle2
            have hle3 := add_rpow_le_two_rpow_mul (norm_nonneg (Xlim r.1.1 r.2)) zero_le_one
              hp_pos.le
            rw [Real.one_rpow] at hle3
            calc ‖j (ψm r.1.1 r.2)‖ ^ p ≤ ‖j‖ ^ p * (2 ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1)) :=
                  hle2.trans (mul_le_mul_of_nonneg_left hle3 (by positivity))
              _ = 2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1) := by ring
          exact hnq.trans (mul_le_mul_of_nonneg_left
            (hgr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hjp hadm.growthConst_nonneg)))
            (by positivity))
        have htri := abs_sub (2 * ⟪blim r.1.1 r.2 - galerkinDriftVec ι hadm.injective_embed d n
          (A r.1.1 r.2) (ψm r.1.1 r.2), v r.1.1 r.2⟫_ℝ) (K * ε * ‖v r.1.1 r.2‖ ^ 2)
        have hinner_le : |2 * ⟪blim r.1.1 r.2 - galerkinDriftVec ι hadm.injective_embed d n
            (A r.1.1 r.2) (ψm r.1.1 r.2), v r.1.1 r.2⟫_ℝ| ≤
            2 * (‖blim r.1.1 r.2‖ +
              ‖galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) (ψm r.1.1 r.2)‖) := by
          rw [abs_mul, abs_of_nonneg zero_le_two]
          have h2 := (abs_real_inner_le_norm
              (blim r.1.1 r.2 - galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2)
                (ψm r.1.1 r.2)) (v r.1.1 r.2)).trans
            (mul_le_of_le_one_right (norm_nonneg _) (hv_bd r.1.1 r.2))
          linarith [norm_sub_le (blim r.1.1 r.2)
            (galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) (ψm r.1.1 r.2))]
        have hK_le : |K * ε * ‖v r.1.1 r.2‖ ^ 2| ≤ K := by
          rw [abs_of_nonneg (by positivity)]
          have hv2 : ‖v r.1.1 r.2‖ ^ 2 ≤ 1 := by
            nlinarith [hv_bd r.1.1 r.2, norm_nonneg (v r.1.1 r.2)]
          exact (mul_le_of_le_one_right (mul_nonneg hK hε_pos.le) hv2).trans
            (mul_le_of_le_one_right hK hε_le)
        have hs1 := self_le_one_add_rpow hq (norm_nonneg (blim r.1.1 r.2))
        have hs2 := self_le_one_add_rpow hq
          (norm_nonneg (galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) (ψm r.1.1 r.2)))
        dsimp only [M_b]; linarith
      have hfull_int : Integrable (fun r : Set.Iic T × Ω ↦ eK r *
          (2 * ⟪blim r.1.1 r.2 - galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2)
              (ψm r.1.1 r.2), Xlim r.1.1 r.2 - ψm r.1.1 r.2⟫_ℝ +
            ‖hsToColumns e (σlim r.1.1 r.2) -
              hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
                (ψm r.1.1 r.2))‖ ^ 2 -
            K * ‖Xlim r.1.1 r.2 - ψm r.1.1 r.2‖ ^ 2)) μa := by
        have hσψ_prog : IsStronglyProgressiveOn ℱ T
            (fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (ψm s ω)) := fun t ht ↦ by
          have hjψ : IsStronglyProgressiveOn ℱ T (fun s ω ↦ j (ψm s ω)) := fun r hr ↦
            j.continuous.comp_stronglyMeasurable (hψm_prog r hr)
          let L : (U →L[ℝ] H) →L[ℝ] (U →L[ℝ] Hn) :=
            ContinuousLinearMap.compL ℝ U H Hn Hn.orthogonalProjectionOnto
          exact L.continuous.comp_stronglyMeasurable
            (hadm.isStronglyProgressiveOn_diffusion_comp hjψ t ht)
        have hσψ_hs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
            (galerkinDiffOp ι hadm.injective_embed d n (B t ω) (ψm t ω)).IsHilbertSchmidt :=
          isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n
            ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
        obtain ⟨_, _, Cs0, _, _, hCs0_nn, hest⟩ := regMoll_and_regCut_estimates hadm e d n
        have hσlim2_prod : Integrable (fun r : Set.Iic T × Ω ↦
            ‖hsToColumns e (σlim r.1.1 r.2)‖ ^ 2) μa :=
          (integrable_prodAmb_of_iterated_abs (g := fun s ω ↦ ‖hsToColumns e (σlim s ω)‖ ^ 2)
            (fun r hr ↦
              (continuous_norm.pow 2).comp_stronglyMeasurable
                ((hσlim_prog.comp_hsToColumns e hσlim_hs) r hr))
            (hσlim_ae.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦ by
              rw [abs_of_nonneg (sq_nonneg _),
                norm_hsToColumns e (hσlim_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)])
              measurableSet_Icc)
            (hσlim_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
              fun s hs ↦ by
                rw [abs_of_nonneg (sq_nonneg _),
                  norm_hsToColumns e (hσlim_hs s.toNNReal
                    (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]))).1
        have hψm_p_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖ψm r.1.1 r.2‖ ^ p) μa :=
          (integrable_prodAmb_of_iterated_abs (g := fun s ω ↦ ‖ψm s ω‖ ^ p) (fun r hr ↦
              (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
                (hψm_prog r hr))
            (hψm_p_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
              (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm) measurableSet_Icc)
            (hψm_p_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
              fun _ _ ↦ (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm))).1
        have hψm_2_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖ψm r.1.1 r.2‖ ^ 2) μa :=
          (integrable_prodAmb_of_iterated_abs (g := fun s ω ↦ ‖ψm s ω‖ ^ 2) (fun r hr ↦
              (continuous_norm.pow 2).comp_stronglyMeasurable (hψm_prog r hr))
            (hψm_2_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
              (abs_of_nonneg (sq_nonneg _)).symm) measurableSet_Icc)
            (hψm_2_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
              fun _ _ ↦ (abs_of_nonneg (sq_nonneg _)).symm))).1
        have hσψ2_prod : Integrable (fun r : Set.Iic T × Ω ↦
            ‖hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
              (ψm r.1.1 r.2))‖ ^ 2) μa := by
          refine ((((hf_prod.fun_add (hψm_p_prod.const_mul (‖j‖ ^ p))).fun_add
            hψm_2_prod).fun_add (integrable_const 1)).const_mul Cs0).mono'
            ((continuous_norm.pow 2).comp_stronglyMeasurable
              ((hσψ_prog.comp_hsToColumns e hσψ_hs).stronglyMeasurable_prog.mono
                (progMeasurableSpace_le ℱ T))).aestronglyMeasurable
            (Eventually.of_forall fun r ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hpt := (regMoll_tendsto_pointwise hadm e d n r.1.2 r.2 (ψm r.1.1 r.2)).2.norm.pow 2
          refine le_of_tendsto hpt (Eventually.of_forall fun k' ↦ ?_)
          have hhs : (regMollDiff e ι hadm.injective_embed d n B f k' r.1.1 r.2
              (ψm r.1.1 r.2)).IsHilbertSchmidt := isHilbertSchmidt_columnOperator e _
          rw [← hsToColumns_regMollDiff, norm_hsToColumns e hhs]
          have h1 := (hest k' r.1.1 r.1.2 r.2 (ψm r.1.1 r.2)).2.2.2
          have hjle : ‖j (ψm r.1.1 r.2)‖ ^ p ≤ ‖j‖ ^ p * ‖ψm r.1.1 r.2‖ ^ p := by
            rw [← Real.mul_rpow (norm_nonneg j) (norm_nonneg _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm _) hp_pos.le
          exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCs0_nn)
        have hsq_int : Integrable (fun r : Set.Iic T × Ω ↦ eK r *
            ‖hsToColumns e (σlim r.1.1 r.2) -
              hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
                (ψm r.1.1 r.2))‖ ^ 2) μa := by
          refine ((hσlim2_prod.fun_add hσψ2_prod).const_mul 2).mono'
            (heK_sm.mul ((continuous_norm.pow 2).comp_stronglyMeasurable
              (((hσlim_prog.comp_hsToColumns e hσlim_hs).stronglyMeasurable_prog.mono
                  (progMeasurableSpace_le ℱ T)).sub
                ((hσψ_prog.comp_hsToColumns e hσψ_hs).stronglyMeasurable_prog.mono
                  (progMeasurableSpace_le ℱ T))))).aestronglyMeasurable
            (Eventually.of_forall fun r ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (heK_pos r).le (sq_nonneg _))]
          have h1 := mul_le_of_le_one_left (sq_nonneg
            ‖hsToColumns e (σlim r.1.1 r.2) -
              hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
                (ψm r.1.1 r.2))‖) (heK_le r)
          have htri := norm_sub_le (hsToColumns e (σlim r.1.1 r.2))
            (hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2) (ψm r.1.1 r.2)))
          nlinarith [sq_nonneg (‖hsToColumns e (σlim r.1.1 r.2)‖ -
            ‖hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
              (ψm r.1.1 r.2))‖),
            norm_nonneg (hsToColumns e (σlim r.1.1 r.2)),
            norm_nonneg (hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
              (ψm r.1.1 r.2))),
            norm_nonneg (hsToColumns e (σlim r.1.1 r.2) -
              hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
                (ψm r.1.1 r.2)))]
        refine ((hg_int.const_mul ε).fun_add hsq_int).congr (Eventually.of_forall fun r ↦ ?_)
        dsimp only
        have hdiff : Xlim r.1.1 r.2 - ψm r.1.1 r.2 = ε • v r.1.1 r.2 := by
          dsimp only [ψm]; abel
        rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow]
        dsimp only [g_m, ε]; ring
      have hmul_le : ε * ∫ r, g_m m r ∂μa ≤ 0 := by
        rw [← integral_const_mul]
        refine (integral_mono (hg_int.const_mul ε) hfull_int fun r ↦ ?_).trans hm
        have hdiff : Xlim r.1.1 r.2 - ψm r.1.1 r.2 = ε • v r.1.1 r.2 := by
          dsimp only [ψm]; abel
        rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow]
        have hsq_nn : 0 ≤ eK r * ‖hsToColumns e (σlim r.1.1 r.2) -
            hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
              (ψm r.1.1 r.2))‖ ^ 2 := mul_nonneg (heK_pos r).le (sq_nonneg _)
        dsimp only [g_m, ε]; linarith
      nlinarith
    -- Dominated convergence as m → ∞ in g_m
    let M_b : Set.Iic T × Ω → ℝ := fun r ↦
      2 * (1 + ‖blim r.1.1 r.2‖ ^ q + 1 + ‖j‖ ^ q * (f r.1.1 r.2 +
        Cgrow * (2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1)))) + K
    have hM_int : Integrable M_b μa := by
      have h1 := ((integrable_const (1 : ℝ)).fun_add hbq_prod).fun_add (integrable_const 1)
      have h2 := hf_prod.fun_add (((hXp_prod.fun_add (integrable_const 1)).const_mul
        (2 ^ p * ‖j‖ ^ p)).const_mul Cgrow)
      exact ((h1.fun_add (h2.const_mul (‖j‖ ^ q))).const_mul 2).fun_add (integrable_const K)
    have hgm_lim : Tendsto (fun m ↦ ∫ r, g_m m r ∂μa) atTop
        (𝓝 (∫ r, eK r * (2 * ⟪blim r.1.1 r.2 - bX r.1.1 r.2, v r.1.1 r.2⟫_ℝ) ∂μa)) := by
      refine tendsto_integral_of_dominated_convergence M_b (fun m ↦ ?_) hM_int (fun m ↦ ?_) ?_
      · let ε : ℝ := 1 / (m + 1 : ℝ)
        let ψm : ℝ≥0 → Ω → Hn := fun s ω ↦ Xlim s ω - ε • v s ω
        have hψm_prog : IsStronglyProgressiveOn ℱ T ψm := fun t ht ↦
          (hXlim_sup.isStronglyProgressiveOn t ht).sub ((hv_prog t ht).const_smul ε)
        have hbm_prog : IsStronglyProgressiveOn ℱ T
            (fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (ψm s ω)) :=
          isStronglyProgressiveOn_galerkinDriftVec_comp hadm d n hψm_prog
        exact (heK_sm.mul ((((hblim_prog.stronglyMeasurable_prog.mono
          (progMeasurableSpace_le ℱ T)).sub (hbm_prog.stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T))).inner (hv_prog.stronglyMeasurable_prog.mono
              (progMeasurableSpace_le ℱ T))).const_mul 2 |>.sub
            (((continuous_norm.pow 2).comp_stronglyMeasurable
              (hv_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))).const_mul
              (K * ε)))).aestronglyMeasurable
      · refine Eventually.of_forall fun r ↦ ?_
        let ε : ℝ := 1 / (m + 1 : ℝ)
        have hε_pos : 0 < ε := by positivity
        have hε_le : ε ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
        let x : Hn := Xlim r.1.1 r.2 - ε • v r.1.1 r.2
        have hx_le : ‖x‖ ≤ ‖Xlim r.1.1 r.2‖ + 1 := by
          calc ‖Xlim r.1.1 r.2 - ε • v r.1.1 r.2‖ ≤ ‖Xlim r.1.1 r.2‖ + ‖ε • v r.1.1 r.2‖ :=
                norm_sub_le _ _
            _ = ‖Xlim r.1.1 r.2‖ + ε * ‖v r.1.1 r.2‖ := by
                rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
            _ ≤ ‖Xlim r.1.1 r.2‖ + 1 := by nlinarith [hv_bd r.1.1 r.2]
        have hbv_le : ‖galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) x‖ ^ q ≤
            ‖j‖ ^ q * (f r.1.1 r.2 + Cgrow * (2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1))) := by
          have hn := norm_galerkinDriftVec_le ι hadm.injective_embed d n (A r.1.1 r.2) x
          have hnq := Real.rpow_le_rpow (norm_nonneg _) hn hq_pos.le
          rw [Real.mul_rpow (norm_nonneg j) (norm_nonneg _)] at hnq
          have hgr := hadm.growth_bound r.1.2 r.2 (j x)
          have hjp : ‖j x‖ ^ p ≤ 2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1) := by
            have hle1 : ‖j x‖ ≤ ‖j‖ * (‖Xlim r.1.1 r.2‖ + 1) :=
              (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx_le (norm_nonneg j))
            have hle2 := Real.rpow_le_rpow (norm_nonneg _) hle1 hp_pos.le
            rw [Real.mul_rpow (norm_nonneg j) (by linarith [norm_nonneg (Xlim r.1.1 r.2)])] at hle2
            have hle3 := add_rpow_le_two_rpow_mul (norm_nonneg (Xlim r.1.1 r.2)) zero_le_one
              hp_pos.le
            rw [Real.one_rpow] at hle3
            calc ‖j x‖ ^ p ≤ ‖j‖ ^ p * (2 ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1)) :=
                  hle2.trans (mul_le_mul_of_nonneg_left hle3 (by positivity))
              _ = 2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1) := by ring
          exact hnq.trans (mul_le_mul_of_nonneg_left
            (hgr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hjp hadm.growthConst_nonneg)))
            (by positivity))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heK_pos r).le]
        refine (mul_le_of_le_one_left (abs_nonneg _) (heK_le r)).trans ?_
        have htri := abs_sub (2 * ⟪blim r.1.1 r.2 - galerkinDriftVec ι hadm.injective_embed d n
          (A r.1.1 r.2) x, v r.1.1 r.2⟫_ℝ) (K * ε * ‖v r.1.1 r.2‖ ^ 2)
        have hinner_le : |2 * ⟪blim r.1.1 r.2 - galerkinDriftVec ι hadm.injective_embed d n
            (A r.1.1 r.2) x, v r.1.1 r.2⟫_ℝ| ≤
            2 * (‖blim r.1.1 r.2‖ +
              ‖galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) x‖) := by
          rw [abs_mul, abs_of_nonneg zero_le_two]
          have h2 := (abs_real_inner_le_norm
              (blim r.1.1 r.2 - galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) x)
              (v r.1.1 r.2)).trans
            (mul_le_of_le_one_right (norm_nonneg _) (hv_bd r.1.1 r.2))
          linarith [norm_sub_le (blim r.1.1 r.2)
            (galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) x)]
        have hK_le : |K * ε * ‖v r.1.1 r.2‖ ^ 2| ≤ K := by
          rw [abs_of_nonneg (by positivity)]
          have hv2 : ‖v r.1.1 r.2‖ ^ 2 ≤ 1 := by
            nlinarith [hv_bd r.1.1 r.2, norm_nonneg (v r.1.1 r.2)]
          exact (mul_le_of_le_one_right (mul_nonneg hK hε_pos.le) hv2).trans
            (mul_le_of_le_one_right hK hε_le)
        have hs1 := self_le_one_add_rpow hq (norm_nonneg (blim r.1.1 r.2))
        have hs2 := self_le_one_add_rpow hq
          (norm_nonneg (galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) x))
        dsimp only [M_b]; linarith
      · refine Eventually.of_forall fun r ↦ ?_
        have hb_cont := continuous_galerkinDriftVec ι hadm.injective_embed d n hp
          (hadm.forcing_nonneg r.1.2 r.2) hadm.growthConst_nonneg
          (hadm.isHemicontinuous r.1.2 r.2) (hadm.isVariationalMonotone r.1.2 r.2)
          (hadm.growth_bound r.1.2 r.2)
        have hε_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hx_lim : Tendsto (fun m : ℕ ↦ Xlim r.1.1 r.2 - ((1 : ℝ) / (m + 1 : ℝ)) • v r.1.1 r.2)
            atTop (𝓝 (Xlim r.1.1 r.2)) := by
          simpa only [zero_smul, sub_zero] using
            (tendsto_const_nhds (x := Xlim r.1.1 r.2)).sub
              (hε_lim.smul (tendsto_const_nhds (x := v r.1.1 r.2)))
        have h1 := (((tendsto_const_nhds (x := blim r.1.1 r.2)).sub
          (hb_cont.continuousAt.tendsto.comp hx_lim)).inner
          (tendsto_const_nhds (x := v r.1.1 r.2))).const_mul (2 : ℝ)
        have h2 : Tendsto (fun m : ℕ ↦ K * ((1 : ℝ) / (m + 1 : ℝ)) * ‖v r.1.1 r.2‖ ^ 2) atTop
            (𝓝 0) := by
          simpa using (hε_lim.const_mul K).mul_const (‖v r.1.1 r.2‖ ^ 2)
        simpa [g_m] using (h1.sub h2).const_mul (eK r)
    have hlim_le : ∫ r, eK r * (2 * ⟪blim r.1.1 r.2 - bX r.1.1 r.2, v r.1.1 r.2⟫_ℝ) ∂μa ≤ 0 :=
      le_of_tendsto hgm_lim (Eventually.of_forall hg_le_zero)
    have hlim_int : Integrable (fun r : Set.Iic T × Ω ↦
        eK r * (2 * ⟪blim r.1.1 r.2 - bX r.1.1 r.2, v r.1.1 r.2⟫_ℝ)) μa := by
      refine hM_int.mono' (heK_sm.mul ((((hblim_prog.stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T)).sub (hbX_prog.stronglyMeasurable_prog.mono
          (progMeasurableSpace_le ℱ T))).inner (hv_prog.stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T))).const_mul 2)).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heK_pos r).le]
      refine (mul_le_of_le_one_left (abs_nonneg _) (heK_le r)).trans ?_
      rw [abs_mul, abs_of_nonneg zero_le_two]
      have h2 := (abs_real_inner_le_norm (blim r.1.1 r.2 - bX r.1.1 r.2) (v r.1.1 r.2)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hv_bd r.1.1 r.2))
      have htri := norm_sub_le (blim r.1.1 r.2) (bX r.1.1 r.2)
      have hbX_le : ‖bX r.1.1 r.2‖ ^ q ≤
          ‖j‖ ^ q * (f r.1.1 r.2 + Cgrow * (2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1))) := by
        have hn :=
          norm_galerkinDriftVec_le ι hadm.injective_embed d n (A r.1.1 r.2) (Xlim r.1.1 r.2)
        have hnq := Real.rpow_le_rpow (norm_nonneg _) hn hq_pos.le
        rw [Real.mul_rpow (norm_nonneg j) (norm_nonneg _)] at hnq
        have hgr := hadm.growth_bound r.1.2 r.2 (j (Xlim r.1.1 r.2))
        have hjp : ‖j (Xlim r.1.1 r.2)‖ ^ p ≤ 2 ^ p * ‖j‖ ^ p * (‖Xlim r.1.1 r.2‖ ^ p + 1) := by
          have h1 : ‖j (Xlim r.1.1 r.2)‖ ^ p ≤ ‖j‖ ^ p * ‖Xlim r.1.1 r.2‖ ^ p := by
            rw [← Real.mul_rpow (norm_nonneg j) (norm_nonneg _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm _) hp_pos.le
          have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow one_le_two hp_pos.le
          have hnn : 0 ≤ ‖j‖ ^ p * ‖Xlim r.1.1 r.2‖ ^ p := by positivity
          nlinarith [show (0 : ℝ) ≤ 2 ^ p * ‖j‖ ^ p by positivity]
        exact hnq.trans (mul_le_mul_of_nonneg_left
          (hgr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hjp hadm.growthConst_nonneg)))
          (by positivity))
      have hs1 := self_le_one_add_rpow hq (norm_nonneg (blim r.1.1 r.2))
      have hs2 := self_le_one_add_rpow hq (norm_nonneg (bX r.1.1 r.2))
      dsimp only [M_b]; linarith
    have hnn_f : ∀ r : Set.Iic T × Ω,
        0 ≤ eK r * (2 * ⟪blim r.1.1 r.2 - bX r.1.1 r.2, v r.1.1 r.2⟫_ℝ) := fun r ↦ by
      rw [hinner_v]
      have : 0 ≤ ‖blim r.1.1 r.2 - bX r.1.1 r.2‖ ^ 2 / (1 + ‖blim r.1.1 r.2 - bX r.1.1 r.2‖) := by
        positivity
      exact mul_nonneg (heK_pos r).le (by linarith)
    have hzero : ∫ r, eK r * (2 * ⟪blim r.1.1 r.2 - bX r.1.1 r.2, v r.1.1 r.2⟫_ℝ) ∂μa = 0 :=
      le_antisymm hlim_le (integral_nonneg hnn_f)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn_f) hlim_int).mp
      hzero] with r hr
    rw [hinner_v] at hr
    have h0 : ‖blim r.1.1 r.2 - bX r.1.1 r.2‖ ^ 2 / (1 + ‖blim r.1.1 r.2 - bX r.1.1 r.2‖) = 0 := by
      have h2 := (mul_eq_zero.mp hr).resolve_left (heK_pos r).ne'
      linarith
    have hpos : 0 < 1 + ‖blim r.1.1 r.2 - bX r.1.1 r.2‖ := by
      linarith [norm_nonneg (blim r.1.1 r.2 - bX r.1.1 r.2)]
    have hsq0 : ‖blim r.1.1 r.2 - bX r.1.1 r.2‖ ^ 2 = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hpos.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  refine ⟨(ae_ae_of_ae_prodAmbMeasure hb_eq).mono fun ω hω ↦ ?_,
    (ae_ae_of_ae_prodAmbMeasure hσ_eq).mono fun ω hω ↦ ?_⟩
  · filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s h hs
    rwa [toIic_val_of_mem hs] at h
  · filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s h hs
    rwa [toIic_val_of_mem hs] at h

/-- **Existence of exact finite-dimensional Galerkin SDE solutions with uniform-in-`n` bounds**
on `H_n = galerkinHilbert ι d n` for every coercive-monotone variational SPDE. -/
theorem exists_galerkin_sde_solution {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    let E₀ : ℝ := ∫ ω, ‖X₀ ω‖ ^ 2 ∂P
    let Ef : ℝ := ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P
    let CH : ℝ := Real.exp (K * (T : ℝ)) * (E₀ + Ef)
    let CV : ℝ := Real.exp (K * (T : ℝ)) * (E₀ + Ef) / θ
    let CA : ℝ := Ef + Cgrow * CV
    let CB : ℝ := K * (T : ℝ) * CH + 3 * Ef + (2 * Cgrow + 2) * CV
    ∃ (X I : ℝ≥0 → Ω → galerkinHilbert ι d n),
      HasContinuousSupMoment ℱ P T 2 X ∧
      IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (X s ω)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (X s.toNNReal ω))
        (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        |⟪galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (X s.toNNReal ω),
          X s.toNNReal ω⟫_ℝ|) P ∧
      IsCylindricalHSWienerIntegral ℱ P β e T
        (fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (X s ω)) I ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        X t ω = (galerkinHilbert ι d n).orthogonalProjectionOnto (X₀ ω) +
          (∫ s in Icc (0 : ℝ) t,
            galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (X s.toNNReal ω)) +
          I t ω) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) P ∧
      (∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ CH) ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) ∂P ≤ CV) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        ‖A s.toNNReal ω (galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω))‖ ^
          (p / (p - 1))) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        ‖A s.toNNReal ω (galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω))‖ ^
          (p / (p - 1))) P ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖A s.toNNReal ω (galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω))‖ ^
          (p / (p - 1))) ∂P ≤ CA) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        (B s.toNNReal ω (galerkinLift ι hadm.injective_embed d n
          (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        (B s.toNNReal ω (galerkinLift ι hadm.injective_embed d n
          (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) P ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T,
        (B s.toNNReal ω (galerkinLift ι hadm.injective_embed d n
          (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) ∂P ≤ CB) := by
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  obtain ⟨CS2, CVm, Cqm, Cσm, hCS2_nn, hCVm_nn, hCqm_nn, hCσm_nn, hmoll⟩ :=
    exists_galerkin_mollified_solution hadm e d n hX₀_meas hX₀_lp
  choose Xm Im hXm_sup hbm_prog hIm hbm_ae hbmX_int hrep_m hXm_S2 hjXm_ae hjXm_int hjXm_le
    hbmq_ae hbmq_int hbmq_le hσm_le using hmoll
  obtain ⟨φ, Xlim, blim, σlim, Ilim, hφ, hXlim_sup, hblim_prog, hblim_int_all, hIlim, hrep_lim,
    hXlim_p_ae, hXlim_p_int, hjXlim_ae, hjXlim_int, hblim_q_ae, hblim_q_int, hblimXlim_int,
    hX_weak_p, hX_weak_2, hb_weak, hσ_weak, hXT_weak⟩ :=
    galerkin_mollified_weak_limit hadm e d n hX₀_meas hX₀_lp hCS2_nn hCVm_nn hCqm_nn hCσm_nn
      Xm Im hXm_sup hbm_prog hIm hbm_ae hrep_m hXm_S2 hjXm_ae hjXm_int hjXm_le hbmq_ae hbmq_int
      hbmq_le hσm_le
  obtain ⟨hb_eq, hσ_eq⟩ := galerkin_mollified_minty hadm e d n hXlim_sup hblim_prog
    hIlim.isStronglyProgressiveOn (fun _ ht ω ↦ hIlim.isHilbertSchmidt ht ω)
    hXlim_p_ae hXlim_p_int hblim_q_ae hblim_q_int hIlim.ae_integrableOn_hilbertSchmidtNorm_sq
    hIlim.integrable_integral_hilbertSchmidtNorm_sq (fun ψ hψp hψpae hψpint hψ2ae hψ2int ↦
      galerkin_mollified_minty_ineq hadm e d n hX₀_lp hCVm_nn hCσm_nn hXm_sup hbm_prog hIm
        hbm_ae hbmX_int hrep_m hjXm_ae hjXm_int hjXm_le hσm_le hφ hXlim_sup hblim_prog
        hblim_int_all hIlim hrep_lim hXlim_p_ae hXlim_p_int hblim_q_ae hblim_q_int hblimXlim_int
        hX_weak_p hX_weak_2 hb_weak hσ_weak hXT_weak hψp hψpae hψpint hψ2ae hψ2int)
  have hbX_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (Xlim s ω)) :=
    isStronglyProgressiveOn_galerkinDriftVec_comp hadm d n hXlim_sup.isStronglyProgressiveOn
  have hσX_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (Xlim s ω)) := fun t ht ↦ by
    have hjX : IsStronglyProgressiveOn ℱ T (fun s ω ↦ j (Xlim s ω)) := fun r hr ↦
      j.continuous.comp_stronglyMeasurable (hXlim_sup.isStronglyProgressiveOn r hr)
    let L : (U →L[ℝ] H) →L[ℝ] (U →L[ℝ] Hn) :=
      ContinuousLinearMap.compL ℝ U H Hn Hn.orthogonalProjectionOnto
    exact L.continuous.comp_stronglyMeasurable
      (hadm.isStronglyProgressiveOn_diffusion_comp hjX t ht)
  have hσX_hs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      (galerkinDiffOp ι hadm.injective_embed d n (B t ω) (Xlim t ω)).IsHilbertSchmidt :=
    isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n
      ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
  have hbX_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (Xlim s.toNNReal ω))
      (Icc (0 : ℝ) T) :=
    hb_eq.mono fun ω hω ↦ (hblim_int_all ω).congr hω
  have hbXX_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |⟪galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (Xlim s.toNNReal ω),
        Xlim s.toNNReal ω⟫_ℝ|) P :=
    hblimXlim_int.congr (hb_eq.mono fun ω hω ↦
      integral_congr_ae (hω.mono fun s hs ↦ by dsimp only at hs ⊢; rw [hs]))
  have hIX : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (Xlim s ω)) Ilim :=
    hIlim.congr_integrand_ae hσX_prog hσX_hs hσ_eq
  have hrepX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Xlim t ω = Hn.orthogonalProjectionOnto (X₀ ω) +
        (∫ s in Icc (0 : ℝ) t,
          galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (Xlim s.toNNReal ω)) +
        Ilim t ω := by
    filter_upwards [hrep_lim, hb_eq] with ω hω hbω t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have heq_t : (∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω) =
        ∫ s in Icc (0 : ℝ) t,
          galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (Xlim s.toNNReal ω) :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hbω)
    rw [← heq_t]; exact hω t ht
  obtain ⟨hH, hV, hA_ae, hA_int, hA_le, hB_ae, hB_int, hB_le⟩ :=
    galerkin_exp_apriori_bounds hadm e d n hX₀_lp hXlim_sup hbX_prog hbX_ae hbXX_int hIX hrepX
      hjXlim_ae hjXlim_int
  exact ⟨Xlim, Ilim, hXlim_sup, hbX_prog, hbX_ae, hbXX_int, hIX, hrepX, hjXlim_ae, hjXlim_int,
    hH, hV, hA_ae, hA_int, hA_le, hB_ae, hB_int, hB_le⟩

end GalerkinSdeLimit

end ProbabilityTheory
