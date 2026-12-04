module

public import PaperLib.Probability.VariationalSPDE.GalerkinLimit

/-!
# Mollified Galerkin Exponential Minty Inequality

Derives the exponentially weighted finite-dimensional Minty inequality for the weak limit of
regularized mollified Galerkin SDE solutions.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section GalerkinMinty

private lemma galerkin_mollified_minty_terms {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ)
    {CV Cσ : ℝ} (hCV_nn : 0 ≤ CV) (hCσ_nn : 0 ≤ Cσ)
    {Xm Im : ℕ → ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hXm_sup : ∀ m, HasContinuousSupMoment ℱ P T 2 (Xm m))
    (hbm_prog : ∀ m, IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f m s ω (Xm m s ω)))
    (hIm : ∀ m, IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ regMollDiff e ι hadm.injective_embed d n B f m s ω (Xm m s ω)) (Im m))
    (hjXm_ae : ∀ m, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      ‖galerkinLift ι hadm.injective_embed d n (Xm m s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T))
    (hjXm_int : ∀ m, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖galerkinLift ι hadm.injective_embed d n (Xm m s.toNNReal ω)‖ ^ p) P)
    (hjXm_le : ∀ m, ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖galerkinLift ι hadm.injective_embed d n (Xm m s.toNNReal ω)‖ ^ p) ∂P ≤ CV)
    (hσm_le : ∀ m, ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (regMollDiff e ι hadm.injective_embed d n B f m s.toNNReal ω
        (Xm m s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤ Cσ)
    {φ : ℕ → ℕ} {Xlim blim : ℝ≥0 → Ω → galerkinHilbert ι d n}
    {σlim : ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n)}
    {Ilim : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hφ : StrictMono φ)
    (hXlim_sup : HasContinuousSupMoment ℱ P T 2 Xlim)
    (hblim_prog : IsStronglyProgressiveOn ℱ T blim)
    (hIlim : IsCylindricalHSWienerIntegral ℱ P β e T σlim Ilim)
    (hXlim_p_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Xlim s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hXlim_p_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Xlim s.toNNReal ω‖ ^ p) P)
    (hblim_q_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖blim s.toNNReal ω‖ ^ (p / (p - 1)))
      (Icc (0 : ℝ) T))
    (hblim_q_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hX_weak_p : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ (galerkinHilbert ι d n)),
      MemLp ψ (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ r, ψ r (Xm (φ k) r.1.1 r.2) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ r, ψ r (Xlim r.1.1 r.2) ∂(prodAmbMeasure P T))))
    (hX_weak_2 : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ (galerkinHilbert ι d n)),
      MemLp ψ 2 (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ r, ψ r (Xm (φ k) r.1.1 r.2) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ r, ψ r (Xlim r.1.1 r.2) ∂(prodAmbMeasure P T))))
    (hb_weak : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ (galerkinHilbert ι d n)),
      MemLp ψ (ENNReal.ofReal p) (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ r, ψ r (regMollDrift ι hadm.injective_embed d n A p θ f (φ k)
          r.1.1 r.2 (Xm (φ k) r.1.1 r.2)) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ r, ψ r (blim r.1.1 r.2) ∂(prodAmbMeasure P T))))
    (hσ_weak : ∀ (Ψ : ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n)),
      IsStronglyProgressiveOn ℱ T Ψ →
      (∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt) →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
      Tendsto (fun k ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪hsToColumns e (regMollDiff e ι hadm.injective_embed d n B f (φ k) s.toNNReal ω
            (Xm (φ k) s.toNNReal ω)), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P) atTop
        (𝓝 (∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪hsToColumns e (σlim s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P)))
    {ψ : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hψ_prog : IsStronglyProgressiveOn ℱ T ψ)
    (hψ_p_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hψ_p_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ p) P)
    (hψ_2_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T))
    (hψ_2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ 2) P) :
    let eK : Set.Iic T × Ω → ℝ := fun r ↦ Real.exp (-K * (r.1.1 : ℝ))
    let bhat : ℕ → ℝ≥0 → Ω → galerkinHilbert ι d n :=
      fun k s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f (φ k) s ω (ψ s ω)
    let σhat : ℕ → ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n) :=
      fun k s ω ↦ regMollDiff e ι hadm.injective_embed d n B f (φ k) s ω (ψ s ω)
    let bstar : ℝ≥0 → Ω → galerkinHilbert ι d n :=
      fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (ψ s ω)
    let σstar : ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n) :=
      fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (ψ s ω)
    let bk : ℕ → ℝ≥0 → Ω → galerkinHilbert ι d n :=
      fun k s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f (φ k) s ω (Xm (φ k) s ω)
    let σk : ℕ → ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n) :=
      fun k s ω ↦ regMollDiff e ι hadm.injective_embed d n B f (φ k) s ω (Xm (φ k) s ω)
    let μa := prodAmbMeasure P T
    Tendsto (fun k ↦ ∫ r, eK r * ⟪bk k r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) atTop
      (𝓝 (∫ r, eK r * ⟪blim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa)) ∧
    Tendsto (fun k ↦ ∫ r, eK r * ⟪Xm (φ k) r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) atTop
      (𝓝 (∫ r, eK r * ⟪Xlim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa)) ∧
    Tendsto (fun k ↦ ∫ r, eK r * ⟪bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2⟫_ℝ ∂μa) atTop
      (𝓝 (∫ r, eK r * ⟪bstar r.1.1 r.2, Xlim r.1.1 r.2⟫_ℝ ∂μa)) ∧
    Tendsto (fun k ↦ ∫ r, eK r * ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2,
        Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ ∂μa) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ r, eK r * ⟪hsToColumns e (σk k r.1.1 r.2),
        hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa) atTop
      (𝓝 (∫ r, eK r * ⟪hsToColumns e (σlim r.1.1 r.2),
        hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa)) ∧
    Tendsto (fun k ↦ ∫ r, eK r * ⟪hsToColumns e (σk k r.1.1 r.2),
        hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa)
      atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ r, eK r * ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 ∂μa) atTop
      (𝓝 (∫ r, eK r * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ∂μa)) ∧
    (∀ k, IsStronglyProgressiveOn ℱ T (bhat k)) ∧
    (∀ k, IsStronglyProgressiveOn ℱ T (σhat k)) ∧
    IsStronglyProgressiveOn ℱ T bstar ∧
    IsStronglyProgressiveOn ℱ T σstar ∧
    Integrable (fun r : Set.Iic T × Ω ↦ ‖ψ r.1.1 r.2‖ ^ p) μa ∧
    Integrable (fun r : Set.Iic T × Ω ↦ ‖ψ r.1.1 r.2‖ ^ 2) μa ∧
    Integrable (fun r : Set.Iic T × Ω ↦ ‖Xlim r.1.1 r.2‖ ^ p) μa ∧
    Integrable (fun r : Set.Iic T × Ω ↦ ‖Xlim r.1.1 r.2‖ ^ 2) μa ∧
    Integrable (fun r : Set.Iic T × Ω ↦ ‖blim r.1.1 r.2‖ ^ (p / (p - 1))) μa ∧
    Integrable (fun r : Set.Iic T × Ω ↦ ‖hsToColumns e (σlim r.1.1 r.2)‖ ^ 2) μa ∧
    (∀ k, Integrable (fun r : Set.Iic T × Ω ↦ ‖Xm (φ k) r.1.1 r.2‖ ^ p) μa) ∧
    (∀ k, Integrable (fun r : Set.Iic T × Ω ↦ ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2) μa) ∧
    (∀ k, Integrable (fun r : Set.Iic T × Ω ↦ ‖bk k r.1.1 r.2‖ ^ (p / (p - 1))) μa) ∧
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
  have hconj : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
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
  let bk : ℕ → ℝ≥0 → Ω → Hn :=
    fun k s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f (φ k) s ω (Xm (φ k) s ω)
  let σk : ℕ → ℝ≥0 → Ω → (U →L[ℝ] Hn) :=
    fun k s ω ↦ regMollDiff e ι hadm.injective_embed d n B f (φ k) s ω (Xm (φ k) s ω)
  obtain ⟨_, Cq0, _, _, hCq0_nn, _, hest⟩ := regMoll_and_regCut_estimates hadm e d n
  have hcol_smul : ∀ {c : ℝ} {Φ : U →L[ℝ] Hn}, Φ.IsHilbertSchmidt →
      hsToColumns e (c • Φ) = c • hsToColumns e Φ := fun {c Φ} hΦ ↦
    e.columnOperator_injective (by
      rw [columnOperator_hsToColumns e (hΦ.smul c), map_smul, columnOperator_hsToColumns e hΦ])
  have hcol_sub : ∀ {Φ₁ Φ₂ : U →L[ℝ] Hn}, Φ₁.IsHilbertSchmidt → Φ₂.IsHilbertSchmidt →
      hsToColumns e (Φ₁ - Φ₂) = hsToColumns e Φ₁ - hsToColumns e Φ₂ := fun {Φ₁ Φ₂} h₁ h₂ ↦
    e.columnOperator_injective (by
      rw [columnOperator_hsToColumns e (h₁.sub h₂), map_sub, columnOperator_hsToColumns e h₁,
        columnOperator_hsToColumns e h₂])
  obtain ⟨_, Cs0, _, _, hbhat_prog, hσhat_prog, hbstar_prog, hσstar_prog,
    hf_prod, hψp_prod, hψ2_prod, hdom_b, hdom_σ, hbhat_bd, hbstar_bd, hσhat_bd, hσstar_bd,
    hbhat_L_q, hσhat_L2, hσhat_norm_lim, hbstar_q, hbhat_q, hσstar_2, hσhat_2⟩ :=
    galerkin_mollified_psi_approx hadm e d n hφ hψ_prog hψ_p_ae hψ_p_int hψ_2_ae hψ_2_int
  have hσhat_hs (k : ℕ) (t : ℝ≥0) (_ : t ≤ T) (ω : Ω) : (σhat k t ω).IsHilbertSchmidt :=
    isHilbertSchmidt_columnOperator e _
  have hσstar_hs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (σstar t ω).IsHilbertSchmidt :=
    isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n
      ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
  -- Product-measure integrability of ‖Xlim‖^p, ‖Xlim‖^2, ‖blim‖^q, ‖σlim‖^2
  have hXp_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖Xlim r.1.1 r.2‖ ^ p) μa := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖Xlim s ω‖ ^ p) := fun r hr ↦
      (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
        (hXlim_sup.isStronglyProgressiveOn r hr)
    exact (integrable_prodAmb_of_iterated_abs hprog
      (hXlim_p_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
        (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm) measurableSet_Icc)
      (hXlim_p_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun _ _ ↦ (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm))).1
  have hX2_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖Xlim r.1.1 r.2‖ ^ 2) μa := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖Xlim s ω‖ ^ 2) := fun r hr ↦
      (continuous_norm.pow 2).comp_stronglyMeasurable (hXlim_sup.isStronglyProgressiveOn r hr)
    have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |‖Xlim s.toNNReal ω‖ ^ 2|) (Icc (0 : ℝ) T) :=
      Eventually.of_forall fun ω ↦
        (((continuous_norm.pow 2).comp_continuousOn ((hXlim_sup.continuousOn_path ω).comp
          continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
            Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc).abs
    have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |‖Xlim s.toNNReal ω‖ ^ 2|) P := by
      have hpa : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |‖Xlim r ω‖ ^ 2|) := fun r hr ↦
        continuous_abs.comp_stronglyMeasurable (hprog r hr)
      have hsm := (hpa.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
      refine (hXlim_sup.memLp_sSup_norm.integrable_sq.const_mul (T : ℝ)).mono'
        hsm.aestronglyMeasurable ?_
      filter_upwards [hae] with ω hω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
      have hle : ∫ s in Icc (0 : ℝ) T, |‖Xlim s.toNNReal ω‖ ^ 2| ≤
          ∫ _ in Icc (0 : ℝ) T, (sSup ((fun r : ℝ≥0 ↦ ‖Xlim r ω‖) '' Iic T)) ^ 2 :=
        setIntegral_mono_on hω (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun s hs ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
                (hXlim_sup.continuousOn_path ω)) 2
      refine hle.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
    exact (integrable_prodAmb_of_iterated_abs hprog hae hint).1
  have hbq_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖blim r.1.1 r.2‖ ^ q) μa := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖blim s ω‖ ^ q) := fun r hr ↦
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable
        (hblim_prog r hr)
    exact (integrable_prodAmb_of_iterated_abs hprog
      (hblim_q_ae.mono fun ω hω ↦ hω.congr_fun (fun _ _ ↦
        (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm) measurableSet_Icc)
      (hblim_q_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun _ _ ↦ (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm))).1
  have hσlim2_prod : Integrable (fun r : Set.Iic T × Ω ↦
      ‖hsToColumns e (σlim r.1.1 r.2)‖ ^ 2) μa := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖hsToColumns e (σlim s ω)‖ ^ 2) :=
      fun r hr ↦ (continuous_norm.pow 2).comp_stronglyMeasurable
        ((hIlim.isStronglyProgressiveOn.comp_hsToColumns e (fun s hs ω ↦
          hIlim.isHilbertSchmidt hs ω)) r hr)
    have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        |‖hsToColumns e (σlim s.toNNReal ω)‖ ^ 2|) (Icc (0 : ℝ) T) :=
      hIlim.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦ by
        rw [abs_of_nonneg (sq_nonneg _),
          norm_hsToColumns e (hIlim.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)])
        measurableSet_Icc
    have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        |‖hsToColumns e (σlim s.toNNReal ω)‖ ^ 2|) P :=
      hIlim.integrable_integral_hilbertSchmidtNorm_sq.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [abs_of_nonneg (sq_nonneg _),
            norm_hsToColumns e (hIlim.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)])
    exact (integrable_prodAmb_of_iterated_abs hprog hae hint).1
  -- Weak limits for the cross terms
  have hterm_bkψ : Tendsto (fun k ↦ ∫ r, eK r * ⟪bk k r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) atTop
      (𝓝 (∫ r, eK r * ⟪blim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa)) := by
    let test : Set.Iic T × Ω → StrongDual ℝ Hn := fun r ↦ eK r • innerSL ℝ (ψ r.1.1 r.2)
    have htest_lp : MemLp test (ENNReal.ofReal p) μa := by
      have hsm_t : AEStronglyMeasurable test μa :=
        (heK_sm.smul ((innerSL ℝ (E := Hn)).continuous.comp_stronglyMeasurable
          (hψ_prog.stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)))).aestronglyMeasurable
      refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (by positivity) ENNReal.ofReal_ne_top hsm_t).mpr ?_
      rw [ENNReal.toReal_ofReal hp_pos.le]
      refine lt_of_le_of_lt (lintegral_mono fun r ↦ ?_) hψp_prod.2
      rw [← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (test r)) hp_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le)
      dsimp only [test]
      rw [norm_smul, Real.norm_of_nonneg (heK_pos r).le, innerSL_apply_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) (heK_le r)
    have hlim := hb_weak test htest_lp
    have hcongr (g : ℝ≥0 → Ω → Hn) :
        (∫ r, test r (g r.1.1 r.2) ∂μa) = ∫ r, eK r * ⟪g r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa :=
      integral_congr_ae (Eventually.of_forall fun r ↦ by
        dsimp only [test]; rw [smul_apply, smul_eq_mul, innerSL_apply_apply,
          real_inner_comm])
    change Tendsto (fun k ↦ ∫ r, test r (bk k r.1.1 r.2) ∂μa) atTop
      (𝓝 (∫ r, test r (blim r.1.1 r.2) ∂μa)) at hlim
    simpa only [hcongr] using hlim
  have hterm_Xkψ : Tendsto (fun k ↦ ∫ r, eK r * ⟪Xm (φ k) r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) atTop
      (𝓝 (∫ r, eK r * ⟪Xlim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa)) := by
    let test : Set.Iic T × Ω → StrongDual ℝ Hn := fun r ↦ eK r • innerSL ℝ (ψ r.1.1 r.2)
    have htest_lp : MemLp test 2 μa := by
      have hsm_t : AEStronglyMeasurable test μa :=
        (heK_sm.smul ((innerSL ℝ (E := Hn)).continuous.comp_stronglyMeasurable
          (hψ_prog.stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)))).aestronglyMeasurable
      refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        two_ne_zero ENNReal.ofNat_ne_top hsm_t).mpr ?_
      refine lt_of_le_of_lt (lintegral_mono fun r ↦ ?_) hψ2_prod.2
      rw [ENNReal.toReal_ofNat, ← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (test r)) zero_le_two, Real.rpow_two,
        Real.norm_of_nonneg (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      dsimp only [test]
      rw [norm_smul, Real.norm_of_nonneg (heK_pos r).le, innerSL_apply_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) (heK_le r)
    have hlim := hX_weak_2 test htest_lp
    have hcongr (g : ℝ≥0 → Ω → Hn) :
        (∫ r, test r (g r.1.1 r.2) ∂μa) = ∫ r, eK r * ⟪g r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa :=
      integral_congr_ae (Eventually.of_forall fun r ↦ by
        dsimp only [test]; rw [smul_apply, smul_eq_mul, innerSL_apply_apply,
          real_inner_comm])
    change Tendsto (fun k ↦ ∫ r, test r (Xm (φ k) r.1.1 r.2) ∂μa) atTop
      (𝓝 (∫ r, test r (Xlim r.1.1 r.2) ∂μa)) at hlim
    simpa only [hcongr] using hlim
  have hterm_bstarXk : Tendsto (fun k ↦ ∫ r, eK r * ⟪bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2⟫_ℝ ∂μa)
      atTop (𝓝 (∫ r, eK r * ⟪bstar r.1.1 r.2, Xlim r.1.1 r.2⟫_ℝ ∂μa)) := by
    let test : Set.Iic T × Ω → StrongDual ℝ Hn := fun r ↦ eK r • innerSL ℝ (bstar r.1.1 r.2)
    have htest_lp : MemLp test (ENNReal.ofReal q) μa := by
      have hsm_t : AEStronglyMeasurable test μa :=
        (heK_sm.smul ((innerSL ℝ (E := Hn)).continuous.comp_stronglyMeasurable
          (hbstar_prog.stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)))).aestronglyMeasurable
      refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (by positivity) ENNReal.ofReal_ne_top hsm_t).mpr ?_
      rw [ENNReal.toReal_ofReal hq_pos.le]
      refine lt_of_le_of_lt (lintegral_mono fun r ↦ ?_) hdom_b.2
      rw [← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (test r)) hq_pos.le,
        Real.norm_of_nonneg (by have := hadm.forcing_nonneg r.1.2 r.2; positivity)]
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le).trans
        (hbstar_bd r))
      dsimp only [test]
      rw [norm_smul, Real.norm_of_nonneg (heK_pos r).le, innerSL_apply_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) (heK_le r)
    have hlim := hX_weak_p test htest_lp
    have hcongr (g : ℝ≥0 → Ω → Hn) :
        (∫ r, test r (g r.1.1 r.2) ∂μa) = ∫ r, eK r * ⟪bstar r.1.1 r.2, g r.1.1 r.2⟫_ℝ ∂μa :=
      integral_congr_ae (Eventually.of_forall fun r ↦ by
        dsimp only [test]; rw [smul_apply, smul_eq_mul, innerSL_apply_apply])
    change Tendsto (fun k ↦ ∫ r, test r (Xm (φ k) r.1.1 r.2) ∂μa) atTop
      (𝓝 (∫ r, test r (Xlim r.1.1 r.2) ∂μa)) at hlim
    simpa only [hcongr] using hlim
  -- Convergence of ∫ eK * ⟪bhat k - bstar, Xk - ψ⟫ → 0 via Young + hbhat_L_q
  have hXmp_prod (m : ℕ) : Integrable (fun r : Set.Iic T × Ω ↦ ‖Xm m r.1.1 r.2‖ ^ p) μa ∧
      ∫ r, ‖Xm m r.1.1 r.2‖ ^ p ∂μa ≤ ‖ι‖ ^ p * CV := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖Xm m s ω‖ ^ p) := fun r hr ↦
      (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
        ((hXm_sup m).isStronglyProgressiveOn r hr)
    have hle_pt (s : ℝ≥0) (ω : Ω) : ‖Xm m s ω‖ ^ p ≤ ‖ι‖ ^ p * ‖j (Xm m s ω)‖ ^ p := by
      have h1 : ‖Xm m s ω‖ ≤ ‖ι‖ * ‖j (Xm m s ω)‖ :=
        norm_le_mul_norm_galerkinLift ι hadm.injective_embed d n (Xm m s ω)
      rw [← Real.mul_rpow (norm_nonneg ι) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le
    have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |‖Xm m s.toNNReal ω‖ ^ p|) (Icc (0 : ℝ) T) :=
      (hjXm_ae m).mono fun ω hω ↦ (hω.const_mul (‖ι‖ ^ p)).mono'
        (stronglyMeasurable_eval_of_progressive (f := fun r ω ↦ |‖Xm m r ω‖ ^ p|)
          (fun r hr ↦ continuous_abs.comp_stronglyMeasurable (hprog r hr)) ω)
        ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _),
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact hle_pt s.toNNReal ω)
    have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |‖Xm m s.toNNReal ω‖ ^ p|) P := by
      have hpa : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |‖Xm m r ω‖ ^ p|) := fun r hr ↦
        continuous_abs.comp_stronglyMeasurable (hprog r hr)
      have hsm := (hpa.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
      refine ((hjXm_int m).const_mul (‖ι‖ ^ p)).mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hjXm_ae m, hae] with ω hjω hXω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
        ← integral_const_mul]
      refine setIntegral_mono_on hXω (hjω.const_mul (‖ι‖ ^ p)) measurableSet_Icc fun s _ ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hle_pt s.toNNReal ω
    have hprod := integrable_prodAmb_of_iterated_abs hprog hae hint
    refine ⟨hprod.1, ?_⟩
    rw [hprod.2]
    have hint2 : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Xm m s.toNNReal ω‖ ^ p) P :=
      hint.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun _ _ ↦
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
    refine (integral_mono_ae hint2 ((hjXm_int m).const_mul (‖ι‖ ^ p)) ?_).trans ?_
    · filter_upwards [hjXm_ae m, hae] with ω hjω hXω
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hXω.congr_fun (fun _ _ ↦
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)) measurableSet_Icc)
        (hjω.const_mul (‖ι‖ ^ p)) measurableSet_Icc fun s _ ↦ hle_pt s.toNNReal ω
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hjXm_le m) (by positivity)
  have hterm_bdiff : Tendsto (fun k ↦ ∫ r, eK r *
      ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ ∂μa)
      atTop (𝓝 0) := by
    let CX : ℝ := 2 ^ p * (‖ι‖ ^ p * CV + ∫ r, ‖ψ r.1.1 r.2‖ ^ p ∂μa)
    have hCX_nn : 0 ≤ CX := by
      dsimp only [CX]
      exact mul_nonneg (by positivity) (add_nonneg (by positivity)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    refine tendsto_zero_of_abs_le_young hp rfl hCX_nn
      (fun k ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hbhat_L_q ?_
    intro k δ hδ
    have hbdiff_q : Integrable (fun r : Set.Iic T × Ω ↦
        ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q) μa := by
      refine ((hdom_b.const_mul 2).const_mul (2 ^ q)).mono'
        (((continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable
          (((hbhat_prog k).stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)).sub
            (hbstar_prog.stronglyMeasurable_prog.mono
              (progMeasurableSpace_le ℱ T)))).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact ((Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq_pos.le).trans
        (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq_pos.le)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hbhat_bd k r, hbstar_bd r]) (by positivity))
    have hXdiff_p : Integrable (fun r : Set.Iic T × Ω ↦
        ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ p) μa := by
      refine (((hXmp_prod (φ k)).1.fun_add hψp_prod).const_mul (2 ^ p)).mono'
        (((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
          ((((hXm_sup (φ k)).isStronglyProgressiveOn.stronglyMeasurable_prog.mono
              (progMeasurableSpace_le ℱ T)).sub
            (hψ_prog.stronglyMeasurable_prog.mono
              (progMeasurableSpace_le ℱ T))))).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
        (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)
    have hmaj : Integrable (fun r : Set.Iic T × Ω ↦
        (δ ^ (-q) / q) * ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q +
          (δ ^ p / p) * ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ p) μa :=
      (hbdiff_q.const_mul _).fun_add (hXdiff_p.const_mul _)
    have hpt (r : Set.Iic T × Ω) :
        |eK r * ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ| ≤
          (δ ^ (-q) / q) * ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q +
            (δ ^ p / p) * ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ p := by
      rw [abs_mul, abs_of_nonneg (heK_pos r).le]
      have h1 := (mul_le_of_le_one_left (abs_nonneg _) (heK_le r)).trans
        (abs_real_inner_le_norm (bhat k r.1.1 r.2 - bstar r.1.1 r.2)
          (Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2))
      have h2 : ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ * ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ =
          (δ * ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖) *
            (δ⁻¹ * ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖) := by
        field_simp [hδ.ne']
      rw [h2] at h1
      have hy := Real.young_inequality_of_nonneg
        (mul_nonneg hδ.le (norm_nonneg (Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2)))
        (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg (bhat k r.1.1 r.2 - bstar r.1.1 r.2)))
        hconj
      rw [Real.mul_rpow hδ.le (norm_nonneg _),
        Real.mul_rpow (inv_nonneg.mpr hδ.le) (norm_nonneg _), Real.inv_rpow hδ.le,
        ← Real.rpow_neg hδ.le] at hy
      have hring : δ ^ p * ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ p / p +
          δ ^ (-q) * ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q / q =
          (δ ^ (-q) / q) * ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q +
            (δ ^ p / p) * ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ p := by ring
      linarith
    have hint_l : Integrable (fun r : Set.Iic T × Ω ↦ eK r *
        ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ) μa := by
      refine hmaj.mono' (heK_sm.mul ((((hbhat_prog k).stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T)).sub (hbstar_prog.stronglyMeasurable_prog.mono
          (progMeasurableSpace_le ℱ T))).inner
        ((((hXm_sup (φ k)).isStronglyProgressiveOn.stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)).sub
          (hψ_prog.stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)))))).aestronglyMeasurable
        (Eventually.of_forall hpt)
    have hXdiff_le : ∫ r, ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ p ∂μa ≤ CX := by
      refine (integral_mono hXdiff_p (((hXmp_prod (φ k)).1.fun_add hψp_prod).const_mul (2 ^ p))
        fun r ↦ (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
          (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)).trans ?_
      rw [integral_const_mul, integral_add (hXmp_prod (φ k)).1 hψp_prod]
      exact mul_le_mul_of_nonneg_left (add_le_add (hXmp_prod (φ k)).2 le_rfl) (by positivity)
    calc |∫ r, eK r * ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2,
            Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ ∂μa|
        ≤ ∫ r, |eK r * ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2,
            Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ| ∂μa := abs_integral_le_integral_abs
      _ ≤ ∫ r, ((δ ^ (-q) / q) * ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q +
            (δ ^ p / p) * ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ p) ∂μa :=
          integral_mono hint_l.abs hmaj hpt
      _ = (δ ^ (-q) / q) * (∫ r, ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q ∂μa) +
            (δ ^ p / p) * (∫ r, ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ p ∂μa) := by
          rw [integral_add (hbdiff_q.const_mul _) (hXdiff_p.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (δ ^ (-q) / q) * (∫ r, ‖bhat k r.1.1 r.2 - bstar r.1.1 r.2‖ ^ q ∂μa) +
            (δ ^ p / p) * CX := by
          gcongr
  -- Convergence of ∫ eK * ⟪col(σk), col(σstar)⟫ → ∫ eK * ⟪col(σlim), col(σstar)⟫ via hσ_weak
  have hterm_σstar : Tendsto (fun k ↦ ∫ r, eK r *
      ⟪hsToColumns e (σk k r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa) atTop
      (𝓝 (∫ r, eK r *
        ⟪hsToColumns e (σlim r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa)) := by
    let Ψ : ℝ≥0 → Ω → (U →L[ℝ] Hn) := fun s ω ↦ Real.exp (-K * (s : ℝ)) • σstar s ω
    have hΨ_prog : IsStronglyProgressiveOn ℱ T Ψ := fun t ht ↦
      (heK_prog t ht).smul (hσstar_prog t ht)
    have hΨ_hs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (Ψ t ω).IsHilbertSchmidt :=
      (hσstar_hs t ht ω).smul _
    have hσstar_ae_int : (∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ ↦ (σstar s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          (σstar s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
      have hdom_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
          Cs0 * (f s.toNNReal ω + ‖j‖ ^ p * ‖ψ s.toNNReal ω‖ ^ p + ‖ψ s.toNNReal ω‖ ^ 2 + 1))
          (Icc (0 : ℝ) T) := by
        filter_upwards [hadm.ae_integrableOn_forcing, hψ_p_ae, hψ_2_ae] with ω hfω hpω h2ω
        exact (((hfω.fun_add (hpω.const_mul _)).fun_add h2ω).fun_add
          (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul Cs0
      have hdom_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          Cs0 * (f s.toNNReal ω + ‖j‖ ^ p * ‖ψ s.toNNReal ω‖ ^ p +
            ‖ψ s.toNNReal ω‖ ^ 2 + 1)) P := by
        have h1 := (((hadm.integrable_integral_forcing.fun_add
          (hψ_p_int.const_mul (‖j‖ ^ p))).fun_add hψ_2_int).fun_add
          (integrable_const (T : ℝ))).const_mul Cs0
        refine h1.congr ?_
        filter_upwards [hadm.ae_integrableOn_forcing, hψ_p_ae, hψ_2_ae] with ω hfω hpω h2ω
        rw [integral_const_mul, integral_add ((hfω.fun_add (hpω.const_mul _)).fun_add h2ω)
          (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          integral_add (hfω.fun_add (hpω.const_mul _)) h2ω,
          integral_add hfω (hpω.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul,
          mul_one, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
      have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (σstar s ω).hilbertSchmidtNorm ^ 2) :=
        isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hσstar_prog hσstar_hs
      have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (σstar s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Icc (0 : ℝ) T) := by
        filter_upwards [hdom_ae] with ω hdω
        refine hdω.mono' (stronglyMeasurable_eval_of_progressive hprog ω)
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _),
          ← norm_hsToColumns e (hσstar_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
        exact hσstar_bd (⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, ω)
      refine ⟨hae, ?_⟩
      have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
      refine hdom_int.mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hdom_ae, hae] with ω hdω hsω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      refine setIntegral_mono_on hsω hdω measurableSet_Icc fun s hs ↦ ?_
      rw [← norm_hsToColumns e (hσstar_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
      exact hσstar_bd (⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, ω)
    have hΨ_hs_le (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
        (Ψ s ω).hilbertSchmidtNorm ^ 2 ≤ (σstar s ω).hilbertSchmidtNorm ^ 2 := by
      dsimp only [Ψ]
      rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_pow]
      have hle1 : Real.exp (-K * (s : ℝ)) ^ 2 ≤ 1 := by
        have hle_exp : Real.exp (-K * (s : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hK, NNReal.coe_nonneg s])
        nlinarith [Real.exp_pos (-K * (s : ℝ))]
      exact mul_le_of_le_one_left (sq_nonneg _) hle1
    have hΨ_prog_sq := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΨ_prog hΨ_hs
    have hΨ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Icc (0 : ℝ) T) :=
      hσstar_ae_int.1.mono fun ω hω ↦ hω.mono' (stronglyMeasurable_eval_of_progressive hΨ_prog_sq ω)
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hΨ_hs_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
    have hΨ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
      have hsm := (hΨ_prog_sq.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
      refine hσstar_ae_int.2.mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hσstar_ae_int.1, hΨ_ae] with ω hsω hΨω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      exact setIntegral_mono_on hΨω hsω measurableSet_Icc fun s hs ↦
        hΨ_hs_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
    have hlim := hσ_weak Ψ hΨ_prog hΨ_hs hΨ_ae hΨ_int
    have hprod_eq : ∀ {Φ : ℝ≥0 → Ω → (U →L[ℝ] Hn)},
        IsStronglyProgressiveOn ℱ T Φ → (∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
        (∫ r, eK r * ⟪hsToColumns e (Φ r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa) =
          ∫ ω, (∫ s in Icc (0 : ℝ) T,
            ⟪hsToColumns e (Φ s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P := by
      intro Φ hΦp hΦhs hΦae hΦint
      let g : ℝ≥0 → Ω → ℝ := fun s ω ↦ ⟪hsToColumns e (Φ s ω), hsToColumns e (Ψ s ω)⟫_ℝ
      have hg_prog : IsStronglyProgressiveOn ℱ T g := fun t ht ↦
        ((hΦp.comp_hsToColumns e hΦhs) t ht).inner ((hΨ_prog.comp_hsToColumns e hΨ_hs) t ht)
      have hg_abs_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ |g s ω|) := fun t ht ↦
        continuous_abs.comp_stronglyMeasurable (hg_prog t ht)
      have hpt_g (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
          |g s ω| ≤ (Φ s ω).hilbertSchmidtNorm ^ 2 + (Ψ s ω).hilbertSchmidtNorm ^ 2 := by
        have h1 := abs_real_inner_le_norm (hsToColumns e (Φ s ω)) (hsToColumns e (Ψ s ω))
        rw [norm_hsToColumns e (hΦhs s hs ω), norm_hsToColumns e (hΨ_hs s hs ω)] at h1
        nlinarith [sq_nonneg ((Φ s ω).hilbertSchmidtNorm - (Ψ s ω).hilbertSchmidtNorm)]
      have hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |g s.toNNReal ω|) (Icc (0 : ℝ) T) := by
        filter_upwards [hΦae, hΨ_ae] with ω h1 h2
        refine (h1.fun_add h2).mono' (stronglyMeasurable_eval_of_progressive hg_abs_prog ω)
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact hpt_g s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
      have hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω|) P := by
        have hsm := (hg_abs_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
        refine (hΦint.fun_add hΨ_int).mono' hsm.aestronglyMeasurable ?_
        filter_upwards [hΦae, hΨ_ae, hg_ae] with ω h1 h2 hgω
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
          ← integral_add h1 h2]
        exact setIntegral_mono_on hgω (h1.fun_add h2) measurableSet_Icc fun s hs ↦
          hpt_g s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
      rw [← (integrable_prodAmb_of_iterated_abs hg_prog hg_ae hg_int).2]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      dsimp only [g, Ψ, eK]
      rw [hcol_smul (hσstar_hs r.1.1 r.1.2 r.2), real_inner_smul_right]
    have hEq_lim := hprod_eq hIlim.isStronglyProgressiveOn
      (fun _ ht ω ↦ hIlim.isHilbertSchmidt ht ω)
      hIlim.ae_integrableOn_hilbertSchmidtNorm_sq hIlim.integrable_integral_hilbertSchmidtNorm_sq
    rw [hEq_lim]
    refine hlim.congr fun k ↦ (hprod_eq (hIm (φ k)).isStronglyProgressiveOn
      (fun _ ht ω ↦ (hIm (φ k)).isHilbertSchmidt ht ω)
      (hIm (φ k)).ae_integrableOn_hilbertSchmidtNorm_sq
      (hIm (φ k)).integrable_integral_hilbertSchmidtNorm_sq).symm
  -- Convergence of ∫ eK * ⟪col(σk), col(σhat k) - col(σstar)⟫ → 0 via Young + hσhat_L2
  have hσk_prod (k : ℕ) : Integrable (fun r : Set.Iic T × Ω ↦
      ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2) μa ∧
      ∫ r, ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2 ∂μa ≤ Cσ := by
    have hI := hIm (φ k)
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖hsToColumns e (σk k s ω)‖ ^ 2) :=
      fun r hr ↦ (continuous_norm.pow 2).comp_stronglyMeasurable
        ((hI.isStronglyProgressiveOn.comp_hsToColumns e
          (fun _ hs ω ↦ hI.isHilbertSchmidt hs ω)) r hr)
    have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        |‖hsToColumns e (σk k s.toNNReal ω)‖ ^ 2|) (Icc (0 : ℝ) T) :=
      hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦ by
        rw [abs_of_nonneg (sq_nonneg _),
          norm_hsToColumns e (hI.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)])
        measurableSet_Icc
    have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        |‖hsToColumns e (σk k s.toNNReal ω)‖ ^ 2|) P :=
      hI.integrable_integral_hilbertSchmidtNorm_sq.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [abs_of_nonneg (sq_nonneg _),
            norm_hsToColumns e (hI.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)])
    have hprod := integrable_prodAmb_of_iterated_abs hprog hae hint
    refine ⟨hprod.1, ?_⟩
    rw [hprod.2]
    refine (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦
        norm_hsToColumns e (hI.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω) ▸
          rfl))).trans (hσm_le (φ k))
  have hterm_σdiff : Tendsto (fun k ↦ ∫ r, eK r *
      ⟪hsToColumns e (σk k r.1.1 r.2),
        hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa)
      atTop (𝓝 0) := by
    refine tendsto_zero_of_abs_le_young (p := 2) (q := 2) (by norm_num) (by norm_num) hCσ_nn
      (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hσhat_L2 ?_
    intro k δ hδ
    have hσdiff_2 : Integrable (fun r : Set.Iic T × Ω ↦
        ‖hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)‖ ^ 2) μa := by
      refine (hdom_σ.const_mul 4).mono' ((continuous_norm.pow 2).comp_stronglyMeasurable
        ((((hσhat_prog k).comp_hsToColumns e (hσhat_hs k)).stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)).sub
          ((hσstar_prog.comp_hsToColumns e hσstar_hs).stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)))).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_sub_le (hsToColumns e (σhat k r.1.1 r.2)) (hsToColumns e (σstar r.1.1 r.2))
      nlinarith [hσhat_bd k r, hσstar_bd r,
        norm_nonneg (hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)),
        sq_nonneg (‖hsToColumns e (σhat k r.1.1 r.2)‖ - ‖hsToColumns e (σstar r.1.1 r.2)‖),
        norm_nonneg (hsToColumns e (σhat k r.1.1 r.2)),
        norm_nonneg (hsToColumns e (σstar r.1.1 r.2))]
    have hmaj : Integrable (fun r : Set.Iic T × Ω ↦
        (δ ^ (-(2 : ℝ)) / 2) *
          ‖hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 +
        (δ ^ (2 : ℝ) / 2) * ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2) μa :=
      (hσdiff_2.const_mul _).fun_add ((hσk_prod k).1.const_mul _)
    have hpt (r : Set.Iic T × Ω) :
        |eK r * ⟪hsToColumns e (σk k r.1.1 r.2),
            hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ| ≤
          (δ ^ (-(2 : ℝ)) / 2) *
            ‖hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 +
          (δ ^ (2 : ℝ) / 2) * ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (heK_pos r).le]
      have h1 := (mul_le_of_le_one_left (abs_nonneg _) (heK_le r)).trans
        (abs_real_inner_le_norm (hsToColumns e (σk k r.1.1 r.2))
          (hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)))
      have hδ2 : δ ^ (2 : ℝ) = δ ^ 2 := Real.rpow_two δ
      have hδm2 : δ ^ (-(2 : ℝ)) = (δ⁻¹) ^ 2 := by
        rw [Real.rpow_neg hδ.le, Real.rpow_two, inv_pow]
      rw [hδ2, hδm2]
      have hsq : 0 ≤ (δ * ‖hsToColumns e (σk k r.1.1 r.2)‖ -
          δ⁻¹ * ‖hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)‖) ^ 2 :=
        sq_nonneg _
      have hmul : (δ * ‖hsToColumns e (σk k r.1.1 r.2)‖) *
          (δ⁻¹ * ‖hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)‖) =
          ‖hsToColumns e (σk k r.1.1 r.2)‖ *
            ‖hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)‖ := by
        field_simp [hδ.ne']
      nlinarith
    have hint_l : Integrable (fun r : Set.Iic T × Ω ↦ eK r *
        ⟪hsToColumns e (σk k r.1.1 r.2),
          hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ) μa :=
      hmaj.mono' (heK_sm.mul ((((hIm (φ k)).isStronglyProgressiveOn.comp_hsToColumns e
        (fun _ hs ω ↦ (hIm (φ k)).isHilbertSchmidt hs ω)).stronglyMeasurable_prog.mono
          (progMeasurableSpace_le ℱ T)).inner
        ((((hσhat_prog k).comp_hsToColumns e (hσhat_hs k)).stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T)).sub
          ((hσstar_prog.comp_hsToColumns e hσstar_hs).stronglyMeasurable_prog.mono
            (progMeasurableSpace_le ℱ T))))).aestronglyMeasurable (Eventually.of_forall hpt)
    calc |∫ r, eK r * ⟪hsToColumns e (σk k r.1.1 r.2),
            hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa|
        ≤ ∫ r, |eK r * ⟪hsToColumns e (σk k r.1.1 r.2),
            hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ| ∂μa :=
          abs_integral_le_integral_abs
      _ ≤ ∫ r, ((δ ^ (-(2 : ℝ)) / 2) *
            ‖hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 +
          (δ ^ (2 : ℝ) / 2) * ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2) ∂μa :=
          integral_mono hint_l.abs hmaj hpt
      _ = (δ ^ (-(2 : ℝ)) / 2) * (∫ r, ‖hsToColumns e (σhat k r.1.1 r.2) -
            hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ∂μa) +
          (δ ^ (2 : ℝ) / 2) * (∫ r, ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2 ∂μa) := by
          rw [integral_add (hσdiff_2.const_mul _) ((hσk_prod k).1.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (δ ^ (-(2 : ℝ)) / 2) * (∫ r, ‖hsToColumns e (σhat k r.1.1 r.2) -
            hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ∂μa) +
          (δ ^ (2 : ℝ) / 2) * Cσ := by gcongr; exact (hσk_prod k).2
  have hbk_q (k : ℕ) : Integrable (fun r : Set.Iic T × Ω ↦ ‖bk k r.1.1 r.2‖ ^ q) μa := by
    have hdom_k : Integrable (fun r : Set.Iic T × Ω ↦
        Cq0 * (f r.1.1 r.2 + ‖j‖ ^ p * ‖Xm (φ k) r.1.1 r.2‖ ^ p + 1)) μa :=
      ((hf_prod.fun_add ((hXmp_prod (φ k)).1.const_mul (‖j‖ ^ p))).fun_add
        (integrable_const 1)).const_mul Cq0
    refine hdom_k.mono'
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable
      ((hbm_prog (φ k)).stronglyMeasurable_prog.mono
        (progMeasurableSpace_le ℱ T))).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 := (hest (φ k) r.1.1 r.1.2 r.2 (Xm (φ k) r.1.1 r.2)).2.2.1
    have hjle : ‖j (Xm (φ k) r.1.1 r.2)‖ ^ p ≤ ‖j‖ ^ p * ‖Xm (φ k) r.1.1 r.2‖ ^ p := by
      rw [← Real.mul_rpow (norm_nonneg j) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm _) hp_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCq0_nn)
  exact ⟨hterm_bkψ, hterm_Xkψ, hterm_bstarXk, hterm_bdiff, hterm_σstar, hterm_σdiff,
    hσhat_norm_lim, hbhat_prog, hσhat_prog, hbstar_prog, hσstar_prog,
    hψp_prod, hψ2_prod, hXp_prod, hX2_prod, hbq_prod, hσlim2_prod,
    fun k ↦ (hXmp_prod (φ k)).1, fun k ↦ (hσk_prod k).1,
    hbk_q, hbstar_q, hbhat_q, hσstar_2, hσhat_2⟩

theorem galerkin_mollified_minty_ineq {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ)
    {X₀ : Ω → H} (hX₀_lp : MemLp X₀ 2 P)
    {CV Cσ : ℝ} (hCV_nn : 0 ≤ CV) (hCσ_nn : 0 ≤ Cσ)
    {Xm Im : ℕ → ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hXm_sup : ∀ m, HasContinuousSupMoment ℱ P T 2 (Xm m))
    (hbm_prog : ∀ m, IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f m s ω (Xm m s ω)))
    (hIm : ∀ m, IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ regMollDiff e ι hadm.injective_embed d n B f m s ω (Xm m s ω)) (Im m))
    (hbm_ae : ∀ m, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (Xm m s.toNNReal ω))
      (Icc (0 : ℝ) T))
    (hbmX_int : ∀ m, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |⟪regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (Xm m s.toNNReal ω),
        Xm m s.toNNReal ω⟫_ℝ|) P)
    (hrep_m : ∀ m, ∀ᵐ ω ∂P, ∀ t ≤ T,
      Xm m t ω = (galerkinHilbert ι d n).orthogonalProjectionOnto (X₀ ω) +
        (∫ s in Icc (0 : ℝ) t,
          regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (Xm m s.toNNReal ω)) +
        Im m t ω)
    (hjXm_ae : ∀ m, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      ‖galerkinLift ι hadm.injective_embed d n (Xm m s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T))
    (hjXm_int : ∀ m, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖galerkinLift ι hadm.injective_embed d n (Xm m s.toNNReal ω)‖ ^ p) P)
    (hjXm_le : ∀ m, ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖galerkinLift ι hadm.injective_embed d n (Xm m s.toNNReal ω)‖ ^ p) ∂P ≤ CV)
    (hσm_le : ∀ m, ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (regMollDiff e ι hadm.injective_embed d n B f m s.toNNReal ω
        (Xm m s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤ Cσ)
    {φ : ℕ → ℕ} {Xlim blim : ℝ≥0 → Ω → galerkinHilbert ι d n}
    {σlim : ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n)}
    {Ilim : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hφ : StrictMono φ)
    (hXlim_sup : HasContinuousSupMoment ℱ P T 2 Xlim)
    (hblim_prog : IsStronglyProgressiveOn ℱ T blim)
    (hblim_int_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ blim s.toNNReal ω) (Icc (0 : ℝ) T))
    (hIlim : IsCylindricalHSWienerIntegral ℱ P β e T σlim Ilim)
    (hrep_lim : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Xlim t ω = (galerkinHilbert ι d n).orthogonalProjectionOnto (X₀ ω) +
        (∫ s in Icc (0 : ℝ) t, blim s.toNNReal ω) + Ilim t ω)
    (hXlim_p_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Xlim s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hXlim_p_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖Xlim s.toNNReal ω‖ ^ p) P)
    (hblim_q_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖blim s.toNNReal ω‖ ^ (p / (p - 1)))
      (Icc (0 : ℝ) T))
    (hblim_q_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖blim s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hblimXlim_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |⟪blim s.toNNReal ω, Xlim s.toNNReal ω⟫_ℝ|) P)
    (hX_weak_p : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ (galerkinHilbert ι d n)),
      MemLp ψ (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ r, ψ r (Xm (φ k) r.1.1 r.2) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ r, ψ r (Xlim r.1.1 r.2) ∂(prodAmbMeasure P T))))
    (hX_weak_2 : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ (galerkinHilbert ι d n)),
      MemLp ψ 2 (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ r, ψ r (Xm (φ k) r.1.1 r.2) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ r, ψ r (Xlim r.1.1 r.2) ∂(prodAmbMeasure P T))))
    (hb_weak : ∀ (ψ : Set.Iic T × Ω → StrongDual ℝ (galerkinHilbert ι d n)),
      MemLp ψ (ENNReal.ofReal p) (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ r, ψ r (regMollDrift ι hadm.injective_embed d n A p θ f (φ k)
          r.1.1 r.2 (Xm (φ k) r.1.1 r.2)) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ r, ψ r (blim r.1.1 r.2) ∂(prodAmbMeasure P T))))
    (hσ_weak : ∀ (Ψ : ℝ≥0 → Ω → (U →L[ℝ] galerkinHilbert ι d n)),
      IsStronglyProgressiveOn ℱ T Ψ →
      (∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt) →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
      Tendsto (fun k ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪hsToColumns e (regMollDiff e ι hadm.injective_embed d n B f (φ k) s.toNNReal ω
            (Xm (φ k) s.toNNReal ω)), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P) atTop
        (𝓝 (∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪hsToColumns e (σlim s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P)))
    (hXT_weak : ∀ (Y : Ω → galerkinHilbert ι d n), MemLp Y 2 P →
      Tendsto (fun k ↦ ∫ ω, ⟪Xm (φ k) T ω, Y ω⟫_ℝ ∂P) atTop
        (𝓝 (∫ ω, ⟪Xlim T ω, Y ω⟫_ℝ ∂P)))
    {ψ : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hψ_prog : IsStronglyProgressiveOn ℱ T ψ)
    (hψ_p_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hψ_p_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ p) P)
    (hψ_2_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T))
    (hψ_2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ 2) P) :
    ∫ r : Set.Iic T × Ω, Real.exp (-K * (r.1.1 : ℝ)) *
        (2 * ⟪blim r.1.1 r.2 -
              galerkinDriftVec ι hadm.injective_embed d n (A r.1.1 r.2) (ψ r.1.1 r.2),
            Xlim r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ +
          ‖hsToColumns e (σlim r.1.1 r.2) -
            hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B r.1.1 r.2)
              (ψ r.1.1 r.2))‖ ^ 2 -
          K * ‖Xlim r.1.1 r.2 - ψ r.1.1 r.2‖ ^ 2)
      ∂(prodAmbMeasure P T) ≤ 0 := by
  have _ := hX₀_lp
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  have hp : 1 < p := hadm.one_lt_exp
  have hp_pos : 0 < p := by linarith
  have hK : 0 ≤ K := hadm.monotonicityConst_nonneg
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q := by linarith
  have hconj : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  let ξ : Ω → Hn := fun ω ↦ Hn.orthogonalProjectionOnto (X₀ ω)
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
  let bk : ℕ → ℝ≥0 → Ω → Hn :=
    fun k s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f (φ k) s ω (Xm (φ k) s ω)
  let σk : ℕ → ℝ≥0 → Ω → (U →L[ℝ] Hn) :=
    fun k s ω ↦ regMollDiff e ι hadm.injective_embed d n B f (φ k) s ω (Xm (φ k) s ω)
  have hcol_sub : ∀ {Φ₁ Φ₂ : U →L[ℝ] Hn}, Φ₁.IsHilbertSchmidt → Φ₂.IsHilbertSchmidt →
      hsToColumns e (Φ₁ - Φ₂) = hsToColumns e Φ₁ - hsToColumns e Φ₂ := fun {Φ₁ Φ₂} h₁ h₂ ↦
    e.columnOperator_injective (by
      rw [columnOperator_hsToColumns e (h₁.sub h₂), map_sub, columnOperator_hsToColumns e h₁,
        columnOperator_hsToColumns e h₂])
  have hσhat_hs (k : ℕ) (t : ℝ≥0) (_ : t ≤ T) (ω : Ω) : (σhat k t ω).IsHilbertSchmidt :=
    isHilbertSchmidt_columnOperator e _
  have hσstar_hs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (σstar t ω).IsHilbertSchmidt :=
    isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n
      ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
  obtain ⟨hterm_bkψ, hterm_Xkψ, hterm_bstarXk, hterm_bdiff, hterm_σstar, hterm_σdiff,
      hσhat_norm_lim, hbhat_prog, hσhat_prog, hbstar_prog, hσstar_prog,
      hψp_prod, hψ2_prod, hXp_prod, hX2_prod, hbq_prod, hσlim2_prod,
      hXmp_prod, hσk_prod, hbk_q, hbstar_q, hbhat_q, hσstar_2, hσhat_2⟩ :=
    galerkin_mollified_minty_terms hadm e d n hCV_nn hCσ_nn hXm_sup hbm_prog hIm hjXm_ae
      hjXm_int hjXm_le hσm_le hφ hXlim_sup hblim_prog hIlim hXlim_p_ae hXlim_p_int
      hblim_q_ae hblim_q_int hX_weak_p hX_weak_2 hb_weak hσ_weak hψ_prog hψ_p_ae hψ_p_int
      hψ_2_ae hψ_2_int
  -- Exponential Itô identities for Xk and Xlim + pointwise monotonicity
  have hIto_k (k : ℕ) := integral_exp_neg_mul_norm_sq_prodAmb hβ (e := e) K (hXm_sup (φ k))
    (hbm_prog (φ k)) (hbm_ae (φ k)) (hbmX_int (φ k)) (hIm (φ k))
    ((hrep_m (φ k)).mono fun ω hω r hr ↦ by
      have h0 : Xm (φ k) 0 ω = ξ ω := by
        simpa [Icc_self, (hIm (φ k)).eval_zero ω] using hω 0 zero_le
      rw [h0]; exact hω r hr)
  have hIto_lim := integral_exp_neg_mul_norm_sq_prodAmb hβ (e := e) K hXlim_sup hblim_prog
    (Eventually.of_forall hblim_int_all) hblimXlim_int hIlim
    (hrep_lim.mono fun ω hω r hr ↦ by
      have h0 : Xlim 0 ω = ξ ω := by
        simpa [Icc_self, hIlim.eval_zero ω] using hω 0 zero_le
      rw [h0]; exact hω r hr)
  -- Integrability helpers on μa for regrouping
  have hpair_pq : ∀ {f1 f2 : Set.Iic T × Ω → Hn},
      StronglyMeasurable f1 → StronglyMeasurable f2 →
      Integrable (fun r ↦ ‖f1 r‖ ^ q) μa → Integrable (fun r ↦ ‖f2 r‖ ^ p) μa →
      Integrable (fun r ↦ eK r * ⟪f1 r, f2 r⟫_ℝ) μa := by
    intro f1 f2 hf1 hf2 h1 h2
    refine ((h2.div_const p).fun_add (h1.div_const q)).mono'
      (heK_sm.mul (hf1.inner hf2)).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heK_pos r).le]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (heK_le r)).trans
      (abs_real_inner_le_norm _ _)).trans (by
        rw [mul_comm]
        exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hconj)
  have hpair_22_H : ∀ {f1 f2 : Set.Iic T × Ω → Hn},
      StronglyMeasurable f1 → StronglyMeasurable f2 →
      Integrable (fun r ↦ ‖f1 r‖ ^ 2) μa → Integrable (fun r ↦ ‖f2 r‖ ^ 2) μa →
      Integrable (fun r ↦ eK r * ⟪f1 r, f2 r⟫_ℝ) μa := by
    intro f1 f2 hf1 hf2 h1 h2
    refine (h1.fun_add h2).mono' (heK_sm.mul (hf1.inner hf2)).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heK_pos r).le]
    have hle := (mul_le_of_le_one_left (abs_nonneg _) (heK_le r)).trans
      (abs_real_inner_le_norm (f1 r) (f2 r))
    nlinarith [sq_nonneg (‖f1 r‖ - ‖f2 r‖)]
  have hpair_22_col : ∀ {f1 f2 : Set.Iic T × Ω → lp (fun _ : κ ↦ Hn) 2},
      StronglyMeasurable f1 → StronglyMeasurable f2 →
      Integrable (fun r ↦ ‖f1 r‖ ^ 2) μa → Integrable (fun r ↦ ‖f2 r‖ ^ 2) μa →
      Integrable (fun r ↦ eK r * ⟪f1 r, f2 r⟫_ℝ) μa := by
    intro f1 f2 hf1 hf2 h1 h2
    refine (h1.fun_add h2).mono' (heK_sm.mul (hf1.inner hf2)).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heK_pos r).le]
    have hle := (mul_le_of_le_one_left (abs_nonneg _) (heK_le r)).trans
      (abs_real_inner_le_norm (f1 r) (f2 r))
    nlinarith [sq_nonneg (‖f1 r‖ - ‖f2 r‖)]
  -- For each k, bound LHS(k) ≤ RHS(k)
  let LHS : ℕ → ℝ := fun k ↦
    Real.exp (-K * (T : ℝ)) *
        (2 * (∫ ω, ⟪Xm (φ k) T ω, Xlim T ω⟫_ℝ ∂P) - ∫ ω, ‖Xlim T ω‖ ^ 2 ∂P) -
      ∫ ω, ‖ξ ω‖ ^ 2 ∂P
  let RHS : ℕ → ℝ := fun k ↦
    2 * (∫ r, eK r * ⟪bk k r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) +
    2 * (∫ r, eK r * ⟪bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2⟫_ℝ ∂μa) -
    2 * (∫ r, eK r * ⟪bstar r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) +
    2 * (∫ r, eK r * ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2,
      Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ ∂μa) +
    2 * (∫ r, eK r * ⟪hsToColumns e (σk k r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa) +
    2 * (∫ r, eK r * ⟪hsToColumns e (σk k r.1.1 r.2),
      hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa) -
    (∫ r, eK r * ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 ∂μa) -
    2 * K * (∫ r, eK r * ⟪Xm (φ k) r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) +
    K * (∫ r, eK r * ‖ψ r.1.1 r.2‖ ^ 2 ∂μa)
  have hLHS_le_RHS (k : ℕ) : LHS k ≤ RHS k := by
    have hXk0 : (∫ ω, ‖Xm (φ k) 0 ω‖ ^ 2 ∂P) = ∫ ω, ‖ξ ω‖ ^ 2 ∂P :=
      integral_congr_ae ((hrep_m (φ k)).mono fun ω hω ↦ by
        have h0 : Xm (φ k) 0 ω = ξ ω := by
          simpa [Icc_self, (hIm (φ k)).eval_zero ω] using hω 0 zero_le
        dsimp only; rw [h0])
    have hT_le : 2 * (∫ ω, ⟪Xm (φ k) T ω, Xlim T ω⟫_ℝ ∂P) - ∫ ω, ‖Xlim T ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖Xm (φ k) T ω‖ ^ 2 ∂P := by
      have h1 := ((hXm_sup (φ k)).memLp_eval le_rfl).norm.integrable_sq
      have h2 := (hXlim_sup.memLp_eval le_rfl).norm.integrable_sq
      have h12 := integrable_inner_of_memLp_two ((hXm_sup (φ k)).memLp_eval le_rfl)
        (hXlim_sup.memLp_eval le_rfl)
      have hnn : 0 ≤ ∫ ω, ‖Xm (φ k) T ω - Xlim T ω‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (∫ ω, ‖Xm (φ k) T ω - Xlim T ω‖ ^ 2 ∂P) =
          (∫ ω, ‖Xm (φ k) T ω‖ ^ 2 ∂P) - 2 * (∫ ω, ⟪Xm (φ k) T ω, Xlim T ω⟫_ℝ ∂P) +
            (∫ ω, ‖Xlim T ω‖ ^ 2 ∂P) := by
        have hsub : Integrable (fun ω ↦ ‖Xm (φ k) T ω‖ ^ 2 - 2 * ⟪Xm (φ k) T ω, Xlim T ω⟫_ℝ) P :=
          (h1.sub (h12.const_mul 2)).congr (Eventually.of_forall fun _ ↦ rfl)
        rw [← integral_const_mul, ← integral_sub h1 (h12.const_mul 2), ← integral_add hsub h2]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ norm_sub_sq_real _ _)
      linarith
    have hLHS_ito : LHS k ≤ ∫ r, eK r * (2 * ⟪bk k r.1.1 r.2, Xm (φ k) r.1.1 r.2⟫_ℝ +
        (σk k r.1.1 r.2).hilbertSchmidtNorm ^ 2 - K * ‖Xm (φ k) r.1.1 r.2‖ ^ 2) ∂μa := by
      rw [← (hIto_k k).2, hXk0]
      dsimp only [LHS]
      nlinarith [Real.exp_pos (-K * (T : ℝ))]
    -- Integrability of every RHS piece at index k
    have hXk2_prod : Integrable (fun r : Set.Iic T × Ω ↦ ‖Xm (φ k) r.1.1 r.2‖ ^ 2) μa := by
      have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖Xm (φ k) s ω‖ ^ 2) := fun r hr ↦
        (continuous_norm.pow 2).comp_stronglyMeasurable
          ((hXm_sup (φ k)).isStronglyProgressiveOn r hr)
      have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |‖Xm (φ k) s.toNNReal ω‖ ^ 2|)
          (Icc (0 : ℝ) T) :=
        Eventually.of_forall fun ω ↦
          (((continuous_norm.pow 2).comp_continuousOn (((hXm_sup (φ k)).continuousOn_path ω).comp
            continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
              Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc).abs
      have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |‖Xm (φ k) s.toNNReal ω‖ ^ 2|) P := by
        have hpa : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |‖Xm (φ k) r ω‖ ^ 2|) := fun r hr ↦
          continuous_abs.comp_stronglyMeasurable (hprog r hr)
        have hsm := (hpa.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
        refine (((hXm_sup (φ k)).memLp_sSup_norm.integrable_sq).const_mul (T : ℝ)).mono'
          hsm.aestronglyMeasurable ?_
        filter_upwards [hae] with ω hω
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
        have hle : ∫ s in Icc (0 : ℝ) T, |‖Xm (φ k) s.toNNReal ω‖ ^ 2| ≤
            ∫ _ in Icc (0 : ℝ) T, (sSup ((fun r : ℝ≥0 ↦ ‖Xm (φ k) r ω‖) '' Iic T)) ^ 2 :=
          setIntegral_mono_on hω (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc fun s hs ↦ by
              rw [abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _)
                (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
                  ((hXm_sup (φ k)).continuousOn_path ω)) 2
        refine hle.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
      exact (integrable_prodAmb_of_iterated_abs hprog hae hint).1
    have hsm_Xk := (hXm_sup (φ k)).isStronglyProgressiveOn.stronglyMeasurable_prog.mono
      (progMeasurableSpace_le ℱ T)
    have hsm_ψ := hψ_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
    have hsm_bk := (hbm_prog (φ k)).stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
    have hsm_bstar := hbstar_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
    have hsm_bhat := (hbhat_prog k).stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
    have hsm_σk := ((hIm (φ k)).isStronglyProgressiveOn.comp_hsToColumns e
      (fun _ hs ω ↦ (hIm (φ k)).isHilbertSchmidt hs ω)).stronglyMeasurable_prog.mono
      (progMeasurableSpace_le ℱ T)
    have hsm_σstar := (hσstar_prog.comp_hsToColumns e hσstar_hs).stronglyMeasurable_prog.mono
      (progMeasurableSpace_le ℱ T)
    have hsm_σhat := ((hσhat_prog k).comp_hsToColumns e (hσhat_hs k)).stronglyMeasurable_prog.mono
      (progMeasurableSpace_le ℱ T)
    have hi1 := hpair_pq hsm_bk hsm_ψ (hbk_q k) hψp_prod
    have hi2 := hpair_pq hsm_bstar hsm_Xk hbstar_q (hXmp_prod k)
    have hi3 := hpair_pq hsm_bstar hsm_ψ hbstar_q hψp_prod
    have hi4 : Integrable (fun r : Set.Iic T × Ω ↦ eK r *
        ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ) μa :=
      hpair_pq (hsm_bhat.sub hsm_bstar) (hsm_Xk.sub hsm_ψ)
        (((hbhat_q k).fun_add hbstar_q).const_mul (2 ^ q) |>.mono'
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable
            (hsm_bhat.sub hsm_bstar)).aestronglyMeasurable
          (Eventually.of_forall fun r ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq_pos.le).trans
              (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq_pos.le)))
        (((hXmp_prod k).fun_add hψp_prod).const_mul (2 ^ p) |>.mono'
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
            (hsm_Xk.sub hsm_ψ)).aestronglyMeasurable
          (Eventually.of_forall fun r ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
              (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)))
    have hi5 := hpair_22_col hsm_σk hsm_σstar (hσk_prod k) hσstar_2
    have hi6 : Integrable (fun r : Set.Iic T × Ω ↦ eK r *
        ⟪hsToColumns e (σk k r.1.1 r.2),
          hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ) μa :=
      hpair_22_col hsm_σk (hsm_σhat.sub hsm_σstar) (hσk_prod k)
        ((((hσhat_2 k).fun_add hσstar_2).const_mul 2).mono'
          ((continuous_norm.pow 2).comp_stronglyMeasurable
            (hsm_σhat.sub hsm_σstar)).aestronglyMeasurable
          (Eventually.of_forall fun r ↦ by
            dsimp only [Pi.sub_apply]
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have htri := norm_sub_le (hsToColumns e (σhat k r.1.1 r.2))
              (hsToColumns e (σstar r.1.1 r.2))
            nlinarith [sq_nonneg (‖hsToColumns e (σhat k r.1.1 r.2)‖ -
              ‖hsToColumns e (σstar r.1.1 r.2)‖),
              norm_nonneg (hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)),
              norm_nonneg (hsToColumns e (σhat k r.1.1 r.2)),
              norm_nonneg (hsToColumns e (σstar r.1.1 r.2))]))
    have hi7 : Integrable (fun r : Set.Iic T × Ω ↦ eK r * ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2)
        μa :=
      (hσhat_2 k).mono' (heK_sm.mul ((continuous_norm.pow 2).comp_stronglyMeasurable
        hsm_σhat)).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (heK_pos r).le (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) (heK_le r))
    have hi8 := hpair_22_H hsm_Xk hsm_ψ hXk2_prod hψ2_prod
    have hi9 : Integrable (fun r : Set.Iic T × Ω ↦ eK r * ‖ψ r.1.1 r.2‖ ^ 2) μa :=
      hψ2_prod.mono' (heK_sm.mul ((continuous_norm.pow 2).comp_stronglyMeasurable
        hsm_ψ)).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (heK_pos r).le (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) (heK_le r))
    have hRHS_eq : RHS k = ∫ r, (2 * (eK r * ⟪bk k r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
        2 * (eK r * ⟪bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2⟫_ℝ) -
        2 * (eK r * ⟪bstar r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
        2 * (eK r * ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2,
          Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ) +
        2 * (eK r * ⟪hsToColumns e (σk k r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ) +
        2 * (eK r * ⟪hsToColumns e (σk k r.1.1 r.2),
          hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ) -
        (eK r * ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2) -
        2 * K * (eK r * ⟪Xm (φ k) r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
        K * (eK r * ‖ψ r.1.1 r.2‖ ^ 2)) ∂μa := by
      dsimp only [RHS]
      have hsub_int : ∀ {f g : Set.Iic T × Ω → ℝ}, Integrable f μa → Integrable g μa →
          Integrable (fun r ↦ f r - g r) μa := fun hf hg ↦ hf.sub hg
      have ha1 := (hi1.const_mul 2).fun_add (hi2.const_mul 2)
      have ha2 := hsub_int ha1 (hi3.const_mul 2)
      have ha3 := ha2.fun_add (hi4.const_mul 2)
      have ha4 := ha3.fun_add (hi5.const_mul 2)
      have ha5 := ha4.fun_add (hi6.const_mul 2)
      have ha6 := hsub_int ha5 hi7
      have ha7 := hsub_int ha6 (hi8.const_mul (2 * K))
      rw [integral_add ha7 (hi9.const_mul K), integral_sub ha6 (hi8.const_mul (2 * K)),
        integral_sub ha5 hi7, integral_add ha4 (hi6.const_mul 2),
        integral_add ha3 (hi5.const_mul 2), integral_add ha2 (hi4.const_mul 2),
        integral_sub ha1 (hi3.const_mul 2), integral_add (hi1.const_mul 2) (hi2.const_mul 2),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    refine hLHS_ito.trans (hRHS_eq ▸ integral_mono (hIto_k k).1 ?_ fun r ↦ ?_)
    · have hsub_int : ∀ {f g : Set.Iic T × Ω → ℝ}, Integrable f μa → Integrable g μa →
          Integrable (fun r ↦ f r - g r) μa := fun hf hg ↦ hf.sub hg
      have ha1 := (hi1.const_mul 2).fun_add (hi2.const_mul 2)
      have ha2 := hsub_int ha1 (hi3.const_mul 2)
      have ha3 := ha2.fun_add (hi4.const_mul 2)
      have ha4 := ha3.fun_add (hi5.const_mul 2)
      have ha5 := ha4.fun_add (hi6.const_mul 2)
      have ha6 := hsub_int ha5 hi7
      have ha7 := hsub_int ha6 (hi8.const_mul (2 * K))
      exact ha7.fun_add (hi9.const_mul K)
    · have hmon := regMoll_monotone hadm e d n (φ k) r.1.2 r.2 (Xm (φ k) r.1.1 r.2) (ψ r.1.1 r.2)
      have hhs_k : (σk k r.1.1 r.2).IsHilbertSchmidt := (hIm (φ k)).isHilbertSchmidt r.1.2 r.2
      have hhs_h : (σhat k r.1.1 r.2).IsHilbertSchmidt := hσhat_hs k r.1.1 r.1.2 r.2
      have hhs_sub : (σk k r.1.1 r.2 - σhat k r.1.1 r.2).hilbertSchmidtNorm ^ 2 =
          ‖hsToColumns e (σk k r.1.1 r.2) - hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 := by
        rw [← norm_hsToColumns e (hhs_k.sub hhs_h), hcol_sub hhs_k hhs_h]
      have hhs_kn : (σk k r.1.1 r.2).hilbertSchmidtNorm ^ 2 =
          ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2 := by
        rw [norm_hsToColumns e hhs_k]
      rw [hhs_sub] at hmon
      rw [hhs_kn]
      have hexp1 : ⟪bk k r.1.1 r.2 - bhat k r.1.1 r.2, Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ =
          ⟪bk k r.1.1 r.2, Xm (φ k) r.1.1 r.2⟫_ℝ - ⟪bk k r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ -
            ⟪bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2⟫_ℝ + ⟪bstar r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ -
            ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right,
          inner_sub_right]
        ring
      have hexp2 : ‖hsToColumns e (σk k r.1.1 r.2) - hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 =
          ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2 -
            2 * ⟪hsToColumns e (σk k r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ -
            2 * ⟪hsToColumns e (σk k r.1.1 r.2),
              hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ +
            ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_right]; ring
      have hexp3 : ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ 2 =
          ‖Xm (φ k) r.1.1 r.2‖ ^ 2 - 2 * ⟪Xm (φ k) r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ +
            ‖ψ r.1.1 r.2‖ ^ 2 := norm_sub_sq_real _ _
      have hineq : 2 * ⟪bk k r.1.1 r.2, Xm (φ k) r.1.1 r.2⟫_ℝ +
          ‖hsToColumns e (σk k r.1.1 r.2)‖ ^ 2 - K * ‖Xm (φ k) r.1.1 r.2‖ ^ 2 ≤
          2 * ⟪bk k r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ +
          2 * ⟪bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2⟫_ℝ -
          2 * ⟪bstar r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ +
          2 * ⟪bhat k r.1.1 r.2 - bstar r.1.1 r.2, Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ +
          2 * ⟪hsToColumns e (σk k r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ +
          2 * ⟪hsToColumns e (σk k r.1.1 r.2),
            hsToColumns e (σhat k r.1.1 r.2) - hsToColumns e (σstar r.1.1 r.2)⟫_ℝ -
          ‖hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 -
          2 * K * ⟪Xm (φ k) r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ +
          K * ‖ψ r.1.1 r.2‖ ^ 2 := by
        change 2 * ⟪bk k r.1.1 r.2 - bhat k r.1.1 r.2, Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2⟫_ℝ +
            ‖hsToColumns e (σk k r.1.1 r.2) - hsToColumns e (σhat k r.1.1 r.2)‖ ^ 2 ≤
          K * ‖Xm (φ k) r.1.1 r.2 - ψ r.1.1 r.2‖ ^ 2 at hmon
        rw [hexp1, hexp2, hexp3] at hmon
        linarith
      have hmul := mul_le_mul_of_nonneg_left hineq (heK_pos r).le
      linarith
  -- Pass k → ∞
  have hLHS_lim : Tendsto LHS atTop
      (𝓝 (∫ r, eK r * (2 * ⟪blim r.1.1 r.2, Xlim r.1.1 r.2⟫_ℝ +
        (σlim r.1.1 r.2).hilbertSchmidtNorm ^ 2 - K * ‖Xlim r.1.1 r.2‖ ^ 2) ∂μa)) := by
    have hXlim0 : (∫ ω, ‖Xlim 0 ω‖ ^ 2 ∂P) = ∫ ω, ‖ξ ω‖ ^ 2 ∂P :=
      integral_congr_ae (hrep_lim.mono fun ω hω ↦ by
        have h0 : Xlim 0 ω = ξ ω := by
          simpa [Icc_self, hIlim.eval_zero ω] using hω 0 zero_le
        dsimp only; rw [h0])
    rw [← hIto_lim.2, hXlim0]
    have h1 := ((hXT_weak (Xlim T) (hXlim_sup.memLp_eval le_rfl)).const_mul 2).sub_const
      (∫ ω, ‖Xlim T ω‖ ^ 2 ∂P)
    have h2 := (h1.const_mul (Real.exp (-K * (T : ℝ)))).sub_const (∫ ω, ‖ξ ω‖ ^ 2 ∂P)
    have heq_t : 2 * (∫ ω, ⟪Xlim T ω, Xlim T ω⟫_ℝ ∂P) - ∫ ω, ‖Xlim T ω‖ ^ 2 ∂P =
        ∫ ω, ‖Xlim T ω‖ ^ 2 ∂P := by
      have : (∫ ω, ⟪Xlim T ω, Xlim T ω⟫_ℝ ∂P) = ∫ ω, ‖Xlim T ω‖ ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq _)
      linarith
    simpa only [LHS, heq_t] using h2
  have hRHS_lim : Tendsto RHS atTop
      (𝓝 (2 * (∫ r, eK r * ⟪blim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) +
        2 * (∫ r, eK r * ⟪bstar r.1.1 r.2, Xlim r.1.1 r.2⟫_ℝ ∂μa) -
        2 * (∫ r, eK r * ⟪bstar r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) +
        2 * (0 : ℝ) +
        2 * (∫ r, eK r * ⟪hsToColumns e (σlim r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa) +
        2 * (0 : ℝ) -
        (∫ r, eK r * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ∂μa) -
        2 * K * (∫ r, eK r * ⟪Xlim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) +
        K * (∫ r, eK r * ‖ψ r.1.1 r.2‖ ^ 2 ∂μa))) := by
    exact (((((((((hterm_bkψ.const_mul 2).add (hterm_bstarXk.const_mul 2)).sub
      tendsto_const_nhds).add (hterm_bdiff.const_mul 2)).add
      (hterm_σstar.const_mul 2)).add (hterm_σdiff.const_mul 2)).sub
      hσhat_norm_lim).sub (hterm_Xkψ.const_mul (2 * K))).add tendsto_const_nhds)
  have hle_lim := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hLHS_le_RHS)
  -- Reassemble the final Minty integral
  have hsm_Xlim := hXlim_sup.isStronglyProgressiveOn.stronglyMeasurable_prog.mono
    (progMeasurableSpace_le ℱ T)
  have hsm_ψ := hψ_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
  have hsm_blim := hblim_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
  have hsm_bstar := hbstar_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
  have hsm_σlim := (hIlim.isStronglyProgressiveOn.comp_hsToColumns e
    (fun _ hs ω ↦ hIlim.isHilbertSchmidt hs ω)).stronglyMeasurable_prog.mono
    (progMeasurableSpace_le ℱ T)
  have hsm_σstar := (hσstar_prog.comp_hsToColumns e hσstar_hs).stronglyMeasurable_prog.mono
    (progMeasurableSpace_le ℱ T)
  have hj1 := hpair_pq hsm_blim hsm_ψ hbq_prod hψp_prod
  have hj2 := hpair_pq hsm_bstar hsm_Xlim hbstar_q hXp_prod
  have hj3 := hpair_pq hsm_bstar hsm_ψ hbstar_q hψp_prod
  have hj4 := hpair_22_col hsm_σlim hsm_σstar hσlim2_prod hσstar_2
  have hj5 : Integrable (fun r : Set.Iic T × Ω ↦ eK r * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2) μa :=
    hσstar_2.mono' (heK_sm.mul ((continuous_norm.pow 2).comp_stronglyMeasurable
      hsm_σstar)).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (heK_pos r).le (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (heK_le r))
  have hj6 := hpair_22_H hsm_Xlim hsm_ψ hX2_prod hψ2_prod
  have hj7 : Integrable (fun r : Set.Iic T × Ω ↦ eK r * ‖ψ r.1.1 r.2‖ ^ 2) μa :=
    hψ2_prod.mono' (heK_sm.mul ((continuous_norm.pow 2).comp_stronglyMeasurable
      hsm_ψ)).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (heK_pos r).le (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (heK_le r))
  have hRHS_comb : 2 * (∫ r, eK r * ⟪blim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) +
      2 * (∫ r, eK r * ⟪bstar r.1.1 r.2, Xlim r.1.1 r.2⟫_ℝ ∂μa) -
      2 * (∫ r, eK r * ⟪bstar r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) + 2 * (0 : ℝ) +
      2 * (∫ r, eK r * ⟪hsToColumns e (σlim r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ ∂μa) +
      2 * (0 : ℝ) -
      (∫ r, eK r * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2 ∂μa) -
      2 * K * (∫ r, eK r * ⟪Xlim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ ∂μa) +
      K * (∫ r, eK r * ‖ψ r.1.1 r.2‖ ^ 2 ∂μa) =
      ∫ r, (2 * (eK r * ⟪blim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
        2 * (eK r * ⟪bstar r.1.1 r.2, Xlim r.1.1 r.2⟫_ℝ) -
        2 * (eK r * ⟪bstar r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
        2 * (eK r * ⟪hsToColumns e (σlim r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ) -
        (eK r * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2) -
        2 * K * (eK r * ⟪Xlim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
        K * (eK r * ‖ψ r.1.1 r.2‖ ^ 2)) ∂μa := by
    have hsub_int : ∀ {f g : Set.Iic T × Ω → ℝ}, Integrable f μa → Integrable g μa →
        Integrable (fun r ↦ f r - g r) μa := fun hf hg ↦ hf.sub hg
    have ha1 := (hj1.const_mul 2).fun_add (hj2.const_mul 2)
    have ha2 := hsub_int ha1 (hj3.const_mul 2)
    have ha3 := ha2.fun_add (hj4.const_mul 2)
    have ha4 := hsub_int ha3 hj5
    have ha5 := hsub_int ha4 (hj6.const_mul (2 * K))
    rw [integral_add ha5 (hj7.const_mul K), integral_sub ha4 (hj6.const_mul (2 * K)),
      integral_sub ha3 hj5, integral_add ha2 (hj4.const_mul 2),
      integral_sub ha1 (hj3.const_mul 2), integral_add (hj1.const_mul 2) (hj2.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    ring
  rw [hRHS_comb] at hle_lim
  have hRHS_int : Integrable (fun r : Set.Iic T × Ω ↦
      2 * (eK r * ⟪blim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
      2 * (eK r * ⟪bstar r.1.1 r.2, Xlim r.1.1 r.2⟫_ℝ) -
      2 * (eK r * ⟪bstar r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
      2 * (eK r * ⟪hsToColumns e (σlim r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ) -
      (eK r * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2) -
      2 * K * (eK r * ⟪Xlim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
      K * (eK r * ‖ψ r.1.1 r.2‖ ^ 2)) μa := by
    have hsub_int : ∀ {f g : Set.Iic T × Ω → ℝ}, Integrable f μa → Integrable g μa →
        Integrable (fun r ↦ f r - g r) μa := fun hf hg ↦ hf.sub hg
    have ha1 := (hj1.const_mul 2).fun_add (hj2.const_mul 2)
    have ha2 := hsub_int ha1 (hj3.const_mul 2)
    have ha3 := ha2.fun_add (hj4.const_mul 2)
    have ha4 := hsub_int ha3 hj5
    have ha5 := hsub_int ha4 (hj6.const_mul (2 * K))
    exact ha5.fun_add (hj7.const_mul K)
  have hsub_le : ∫ r, (eK r * (2 * ⟪blim r.1.1 r.2, Xlim r.1.1 r.2⟫_ℝ +
      (σlim r.1.1 r.2).hilbertSchmidtNorm ^ 2 - K * ‖Xlim r.1.1 r.2‖ ^ 2) -
      (2 * (eK r * ⟪blim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
        2 * (eK r * ⟪bstar r.1.1 r.2, Xlim r.1.1 r.2⟫_ℝ) -
        2 * (eK r * ⟪bstar r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
        2 * (eK r * ⟪hsToColumns e (σlim r.1.1 r.2), hsToColumns e (σstar r.1.1 r.2)⟫_ℝ) -
        (eK r * ‖hsToColumns e (σstar r.1.1 r.2)‖ ^ 2) -
        2 * K * (eK r * ⟪Xlim r.1.1 r.2, ψ r.1.1 r.2⟫_ℝ) +
        K * (eK r * ‖ψ r.1.1 r.2‖ ^ 2))) ∂μa ≤ 0 := by
    rw [integral_sub hIto_lim.1 hRHS_int]; linarith
  refine (le_of_eq ?_).trans hsub_le
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only [eK, bstar, σstar]
  rw [← norm_hsToColumns e (hIlim.isHilbertSchmidt r.1.2 r.2),
    inner_sub_left, inner_sub_right, inner_sub_right, norm_sub_sq_real, norm_sub_sq_real]
  ring


end GalerkinMinty

end ProbabilityTheory
